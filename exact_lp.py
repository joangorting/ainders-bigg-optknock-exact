"""Exact rational (Q) LP certification engine for genome-scale metabolic networks.

Uses HiGHS (floating-point simplex with presolve off) purely as an untrusted
basis oracle, then reconstructs exact primal fluxes v in Q^n and exact dual
multipliers y in Q^m via O(nnz) singleton peeling + FLINT Dixon p-adic rational
linear system solving, and independently verifies exact primal feasibility,
exact dual feasibility, and exact strong duality in gmpy2.mpq arithmetic.

For infeasible LPs (e.g., lethal knockouts violating ATPM maintenance), solves
a Phase-I slack LP on bounds where 0 not in [l_j, u_j] to obtain an exact-Q
Farkas ray y in Q^m with U(y; c=0) < 0.
"""
from __future__ import annotations

import json
import re
from collections import defaultdict, deque
from dataclasses import dataclass
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

import gmpy2
import highspy
from flint import fmpz_mat
from gmpy2 import mpq, mpz


def mpq_to_str(q: mpq) -> str:
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def str_to_mpq(s: str) -> mpq:
    return mpq(s)


def parse_gpr_dnf(s: str) -> List[frozenset[str]]:
    """Deterministically parse a BiGG Boolean GPR string into minimal DNF."""
    tokens = re.findall(r"\(|\)|\b(?:and|or)\b|[A-Za-z0-9_.\-]+", s)
    if not tokens:
        return []
    pos = [0]

    def parse_or() -> List[frozenset[str]]:
        res = parse_and()
        while pos[0] < len(tokens) and tokens[pos[0]] == "or":
            pos[0] += 1
            res = res + parse_and()
        return res

    def parse_and() -> List[frozenset[str]]:
        res = parse_atom()
        while pos[0] < len(tokens) and tokens[pos[0]] == "and":
            pos[0] += 1
            rhs = parse_atom()
            res = [a | b for a in res for b in rhs]
        return res

    def parse_atom() -> List[frozenset[str]]:
        if pos[0] >= len(tokens):
            raise ValueError(f"Unexpected end of GPR: {s!r}")
        if tokens[pos[0]] == "(":
            pos[0] += 1
            res = parse_or()
            if pos[0] >= len(tokens) or tokens[pos[0]] != ")":
                raise ValueError(f"Unclosed parenthesis in GPR: {s!r}")
            pos[0] += 1
            return res
        g = tokens[pos[0]]
        if g in ("and", "or", ")"):
            raise ValueError(f"Unexpected token {g!r} in GPR: {s!r}")
        pos[0] += 1
        return [frozenset([g])]

    dnf = parse_or()
    if pos[0] != len(tokens):
        raise ValueError(f"Trailing tokens in GPR: {s!r}")
    uniq: List[frozenset[str]] = []
    for c in sorted(set(dnf), key=lambda x: (len(x), sorted(x))):
        if not any(u.issubset(c) for u in uniq):
            uniq.append(c)
    return uniq


@dataclass
class ExactMetabolicModel:
    model_id: str
    sha256: str
    met_ids: List[str]
    rxn_ids: List[str]
    cols_q: List[Dict[int, mpq]]
    lbs_q: List[mpq]
    ubs_q: List[mpq]
    bio_idx: int
    gprs: List[str]
    knockable_rxns: List[int]
    bound_overrides: Dict[str, Tuple[str, str]]

    @property
    def m(self) -> int:
        return len(self.met_ids)

    @property
    def n(self) -> int:
        return len(self.rxn_ids)


def load_exact_bigg_model(
    json_path: str,
    sha256_hex: str,
    bound_overrides: Optional[Dict[str, Tuple[str, str]]] = None,
) -> ExactMetabolicModel:
    with open(json_path, "r", encoding="utf-8") as f:
        data = json.load(f, parse_float=str, parse_int=str)
    met_ids = [m["id"] for m in data["metabolites"]]
    m_idx = {mid: i for i, mid in enumerate(met_ids)}
    rxns = data["reactions"]
    rxn_ids = [r["id"] for r in rxns]
    r_idx = {rid: j for j, rid in enumerate(rxn_ids)}

    lbs_q = [mpq(str(r["lower_bound"])) for r in rxns]
    ubs_q = [mpq(str(r["upper_bound"])) for r in rxns]
    overrides_clean: Dict[str, Tuple[str, str]] = {}
    if bound_overrides:
        for rid, (lb_s, ub_s) in bound_overrides.items():
            j = r_idx[rid]
            lbs_q[j] = mpq(lb_s)
            ubs_q[j] = mpq(ub_s)
            overrides_clean[rid] = (mpq_to_str(lbs_q[j]), mpq_to_str(ubs_q[j]))

    bio_candidates = [
        j for j, r in enumerate(rxns) if mpq(str(r.get("objective_coefficient", "0"))) != 0
    ]
    if len(bio_candidates) != 1:
        raise ValueError(f"Expected 1 biomass objective reaction, found {bio_candidates}")
    bio_idx = bio_candidates[0]

    cols_q: List[Dict[int, mpq]] = []
    gprs: List[str] = []
    knockable: List[int] = []
    for j, r in enumerate(rxns):
        col: Dict[int, mpq] = {}
        for mid, val in r["metabolites"].items():
            q = mpq(str(val))
            if q != 0:
                col[m_idx[mid]] = q
        cols_q.append(col)
        gpr = r.get("gene_reaction_rule", "").strip()
        gprs.append(gpr)
        rid = r["id"]
        if not rid.startswith(("EX_", "DM_", "SK_", "BIOMASS", "ATPM")) and gpr:
            knockable.append(j)

    return ExactMetabolicModel(
        model_id=data["id"],
        sha256=sha256_hex,
        met_ids=met_ids,
        rxn_ids=rxn_ids,
        cols_q=cols_q,
        lbs_q=lbs_q,
        ubs_q=ubs_q,
        bio_idx=bio_idx,
        gprs=gprs,
        knockable_rxns=knockable,
        bound_overrides=overrides_clean,
    )


def exact_dual_upper_bound(
    cols_q: List[Dict[int, mpq]],
    lbs_q: List[mpq],
    ubs_q: List[mpq],
    c_dict: Dict[int, mpq],
    y: List[mpq],
) -> mpq:
    """Compute exact weak-duality upper bound U(y) for max c^T v s.t. Sv=0, l<=v<=u."""
    total = mpq(0)
    for j, col in enumerate(cols_q):
        sty = mpq(0)
        for i, q in col.items():
            yi = y[i]
            if yi != 0:
                sty += q * yi
        rj = c_dict.get(j, mpq(0)) - sty
        if rj > 0:
            total += rj * ubs_q[j]
        elif rj < 0:
            total += rj * lbs_q[j]
    return total


def verify_exact_primal(
    cols_q: List[Dict[int, mpq]],
    lbs_q: List[mpq],
    ubs_q: List[mpq],
    v: List[mpq],
    m: int,
) -> bool:
    for j, vj in enumerate(v):
        if vj < lbs_q[j] or vj > ubs_q[j]:
            return False
    res = [mpq(0)] * m
    for j, vj in enumerate(v):
        if vj != 0:
            for i, q in cols_q[j].items():
                res[i] += q * vj
    return all(r == 0 for r in res)


def _solve_exact_from_basis(
    cols_q: List[Dict[int, mpq]],
    lbs_q: List[mpq],
    ubs_q: List[mpq],
    c_dict: Dict[int, mpq],
    col_st: Sequence,
    row_st: Sequence,
    m: int,
    n: int,
    need_primal: bool = True,
    need_dual: bool = True,
) -> Tuple[Optional[List[mpq]], Optional[List[mpq]]]:
    """Exact-Q primal & dual basis inversion via O(nnz) singleton peeling + FLINT Dixon."""
    kBasic = highspy.HighsBasisStatus.kBasic
    kLower = highspy.HighsBasisStatus.kLower
    kUpper = highspy.HighsBasisStatus.kUpper

    basic_cols = [j for j in range(n) if col_st[j] == kBasic]
    basic_rows = [i for i in range(m) if row_st[i] == kBasic]
    if len(basic_cols) + len(basic_rows) != m:
        return None, None

    B_cols = [cols_q[j] for j in basic_cols] + [{i: mpq(1)} for i in basic_rows]

    row_adj = [set() for _ in range(m)]
    col_adj = [set(col.keys()) for col in B_cols]
    for cj, col in enumerate(B_cols):
        for ri in col:
            row_adj[ri].add(cj)
    row_alive = [True] * m
    col_alive = [True] * m
    rq = deque(r for r in range(m) if len(row_adj[r]) == 1)
    cq = deque(c for c in range(m) if len(col_adj[c]) == 1)
    L_peel: List[Tuple[int, int]] = []
    U_peel: List[Tuple[int, int]] = []

    while rq or cq:
        while rq:
            r = rq.popleft()
            if not row_alive[r] or len(row_adj[r]) != 1:
                continue
            c = next(iter(row_adj[r]))
            row_alive[r] = False
            col_alive[c] = False
            for rr in list(col_adj[c]):
                row_adj[rr].discard(c)
                if row_alive[rr] and len(row_adj[rr]) == 1:
                    rq.append(rr)
            col_adj[c].clear()
            L_peel.append((r, c))
        while cq:
            c = cq.popleft()
            if not col_alive[c] or len(col_adj[c]) != 1:
                continue
            r = next(iter(col_adj[c]))
            row_alive[r] = False
            col_alive[c] = False
            for cc in list(row_adj[r]):
                col_adj[cc].discard(r)
                if col_alive[cc] and len(col_adj[cc]) == 1:
                    cq.append(cc)
            row_adj[r].clear()
            U_peel.append((r, c))
            if rq:
                break

    core_rows = [r for r in range(m) if row_alive[r]]
    core_cols = [c for c in range(m) if col_alive[c]]
    k = len(core_rows)
    if k != len(core_cols):
        return None, None

    row_map: Dict[int, int] = {}
    col_denoms: List[mpz] = []
    A_z = None
    if k > 0:
        row_map = {r: idx for idx, r in enumerate(core_rows)}
        mat_entries = [[0] * k for _ in range(k)]
        for cj_idx, c in enumerate(core_cols):
            d = mpz(1)
            for rr, q in B_cols[c].items():
                if rr in row_map:
                    d = gmpy2.lcm(d, q.denominator)
            col_denoms.append(d)
            for rr, q in B_cols[c].items():
                if rr in row_map:
                    mat_entries[row_map[rr]][cj_idx] = int(q * d)
        A_z = fmpz_mat(mat_entries)

    v_out: Optional[List[mpq]] = None
    if need_primal:
        rhs = [mpq(0)] * m
        v_nb: Dict[int, mpq] = {}
        for j in range(n):
            st = col_st[j]
            if st == kBasic:
                continue
            vj = lbs_q[j] if st == kLower else (ubs_q[j] if st == kUpper else mpq(0))
            v_nb[j] = vj
            if vj != 0:
                for i, q in cols_q[j].items():
                    rhs[i] -= q * vj

        x = [mpq(0)] * m
        for r, c in L_peel:
            val = rhs[r] / B_cols[c][r]
            x[c] = val
            if val != 0:
                for rr, q in B_cols[c].items():
                    if rr != r:
                        rhs[rr] -= q * val
        if k > 0:
            rhs_d = mpz(1)
            for r in core_rows:
                rhs_d = gmpy2.lcm(rhs_d, rhs[r].denominator)
            b_z = fmpz_mat([[int(rhs[r] * rhs_d)] for r in core_rows])
            try:
                sol_q = A_z.solve(b_z)
            except ZeroDivisionError:
                return None, None
            for cj_idx, c in enumerate(core_cols):
                sq = sol_q[cj_idx, 0]
                xc = mpq(int(sq.p) * col_denoms[cj_idx], int(sq.q) * rhs_d)
                x[c] = xc
                if xc != 0:
                    for rr, q in B_cols[c].items():
                        if rr not in row_map:
                            rhs[rr] -= q * xc
        for r, c in reversed(U_peel):
            val = rhs[r] / B_cols[c][r]
            x[c] = val
            if val != 0:
                for rr, q in B_cols[c].items():
                    if rr != r:
                        rhs[rr] -= q * val

        v_out = [mpq(0)] * n
        for idx, j in enumerate(basic_cols):
            v_out[j] = x[idx]
        for j, vj in v_nb.items():
            v_out[j] = vj

    y_out: Optional[List[mpq]] = None
    if need_dual:
        c_work = [c_dict.get(j, mpq(0)) for j in basic_cols] + [mpq(0)] * len(basic_rows)
        B_rows: List[Dict[int, mpq]] = [{} for _ in range(m)]
        for cj, col in enumerate(B_cols):
            for ri, q in col.items():
                B_rows[ri][cj] = q
        y_out = [mpq(0)] * m
        for r, c in U_peel:
            val = c_work[c] / B_cols[c][r]
            y_out[r] = val
            if val != 0:
                for cc, q in B_rows[r].items():
                    if cc != c:
                        c_work[cc] -= q * val
        if k > 0:
            c_d = mpz(1)
            rhs_d_list: List[mpq] = []
            for cj_idx, c in enumerate(core_cols):
                val = c_work[c] * col_denoms[cj_idx]
                rhs_d_list.append(val)
                c_d = gmpy2.lcm(c_d, val.denominator)
            cb_z = fmpz_mat([[int(val * c_d)] for val in rhs_d_list])
            try:
                ysol_q = A_z.transpose().solve(cb_z)
            except ZeroDivisionError:
                return v_out, None
            for ri_idx, r in enumerate(core_rows):
                yq = ysol_q[ri_idx, 0]
                yr = mpq(int(yq.p), int(yq.q) * c_d)
                y_out[r] = yr
                if yr != 0:
                    for cc, q in B_rows[r].items():
                        c_work[cc] -= q * yr
        for r, c in reversed(L_peel):
            val = c_work[c] / B_cols[c][r]
            y_out[r] = val
            if val != 0:
                for cc, q in B_rows[r].items():
                    if cc != c:
                        c_work[cc] -= q * val

    return v_out, y_out


class ExactLPSolver:
    """Reusable HiGHS-oracle + exact-Q FLINT/GMP certifier for a metabolic model."""

    def __init__(self, model: ExactMetabolicModel) -> None:
        self.model = model
        self.m = model.m
        self.n = model.n
        self.cols_q = model.cols_q
        self.base_lbs_q = list(model.lbs_q)
        self.base_ubs_q = list(model.ubs_q)
        self.row_cols = [[] for _ in range(self.m)]
        self.row_vals = [[] for _ in range(self.m)]
        for j, col in enumerate(self.cols_q):
            for i, q in col.items():
                self.row_cols[i].append(j)
                self.row_vals[i].append(float(q))

        self.h = highspy.Highs()
        self.h.setOptionValue("output_flag", False)
        self.h.setOptionValue("threads", 1)
        self.h.setOptionValue("presolve", "off")
        self.h.setOptionValue("primal_feasibility_tolerance", 1e-9)
        self.h.setOptionValue("dual_feasibility_tolerance", 1e-9)
        for j in range(self.n):
            self.h.addCol(0.0, float(self.base_lbs_q[j]), float(self.base_ubs_q[j]), 0, [], [])
        for i in range(self.m):
            self.h.addRow(0.0, 0.0, len(self.row_cols[i]), self.row_cols[i], self.row_vals[i])
        self.h.changeObjectiveSense(highspy.ObjSense.kMaximize)

    def solve_exact_max(
        self,
        c_dict: Dict[int, mpq],
        knocked_rxns: Iterable[int] = (),
        extra_bounds: Optional[Dict[int, Tuple[mpq, mpq]]] = None,
        need_primal: bool = True,
        need_dual: bool = True,
    ) -> Tuple[str, Optional[mpq], Optional[List[mpq]], Optional[List[mpq]]]:
        """Solve max c^T v s.t. Sv=0, l<=v<=u, v_R=0, extra_bounds in exact Q."""
        lbs_q = list(self.base_lbs_q)
        ubs_q = list(self.base_ubs_q)
        changed_bounds = []
        for j in knocked_rxns:
            lbs_q[j] = mpq(0)
            ubs_q[j] = mpq(0)
            changed_bounds.append(j)
        if extra_bounds:
            for j, (lb, ub) in extra_bounds.items():
                lbs_q[j] = lb
                ubs_q[j] = ub
                changed_bounds.append(j)
        changed_bounds = sorted(set(changed_bounds))

        for j in changed_bounds:
            self.h.changeColBounds(j, float(lbs_q[j]), float(ubs_q[j]))
        for j, cq in c_dict.items():
            self.h.changeColCost(j, float(cq))

        try:
            self.h.run()
            st = self.h.getModelStatus()
            if st == highspy.HighsModelStatus.kInfeasible:
                y_farkas = self._certify_farkas(lbs_q, ubs_q)
                if y_farkas is not None:
                    return "infeasible", None, None, y_farkas
                raise RuntimeError("HiGHS reported infeasible, but exact Phase-I Farkas failed")

            if st != highspy.HighsModelStatus.kOptimal:
                self.h.clearSolver()
                self.h.run()
                st = self.h.getModelStatus()
                if st == highspy.HighsModelStatus.kInfeasible:
                    y_farkas = self._certify_farkas(lbs_q, ubs_q)
                    if y_farkas is not None:
                        return "infeasible", None, None, y_farkas
                if st != highspy.HighsModelStatus.kOptimal:
                    v_q, y_q, p_obj, d_obj = self._retry_exact_optimal(
                        lbs_q, ubs_q, c_dict, need_primal, need_dual
                    )
                    if v_q is not None or y_q is not None:
                        return "optimal", (p_obj if p_obj is not None else d_obj), v_q, y_q
                    y_farkas = self._certify_farkas(lbs_q, ubs_q)
                    if y_farkas is not None:
                        return "infeasible", None, None, y_farkas
                    raise RuntimeError(f"HiGHS returned unexpected status {st}")

            basis = self.h.getBasis()
            col_st = list(basis.col_status)
            row_st = list(basis.row_status)
            v_q, y_q = _solve_exact_from_basis(
                self.cols_q,
                lbs_q,
                ubs_q,
                c_dict,
                col_st,
                row_st,
                self.m,
                self.n,
                need_primal=need_primal,
                need_dual=need_dual,
            )

            ok = True
            p_obj: Optional[mpq] = None
            d_obj: Optional[mpq] = None
            if need_primal:
                if v_q is None or not verify_exact_primal(self.cols_q, lbs_q, ubs_q, v_q, self.m):
                    ok = False
                else:
                    p_obj = sum(cq * v_q[j] for j, cq in c_dict.items())
            if need_dual:
                if y_q is None:
                    ok = False
                else:
                    d_obj = exact_dual_upper_bound(self.cols_q, lbs_q, ubs_q, c_dict, y_q)
            if ok and need_primal and need_dual and p_obj != d_obj:
                ok = False

            if not ok:
                v_q, y_q, p_obj, d_obj = self._retry_exact_optimal(
                    lbs_q, ubs_q, c_dict, need_primal, need_dual
                )
                if v_q is None and y_q is None:
                    y_farkas = self._certify_farkas(lbs_q, ubs_q)
                    if y_farkas is not None:
                        return "infeasible", None, None, y_farkas
                    raise RuntimeError("Exact LP basis certification failed after retry")

            obj_out = p_obj if p_obj is not None else d_obj
            return "optimal", obj_out, v_q, y_q
        finally:
            for j in changed_bounds:
                self.h.changeColBounds(j, float(self.base_lbs_q[j]), float(self.base_ubs_q[j]))
            for j in c_dict:
                self.h.changeColCost(j, 0.0)

    def _retry_exact_optimal(
        self,
        lbs_q: List[mpq],
        ubs_q: List[mpq],
        c_dict: Dict[int, mpq],
        need_primal: bool,
        need_dual: bool,
    ) -> Tuple[Optional[List[mpq]], Optional[List[mpq]], Optional[mpq], Optional[mpq]]:
        for strat, tol, scale_strat in ((1, 1e-10, 1), (4, 1e-10, 1), (1, 1e-9, 0), (4, 1e-9, 0), (1, 1e-8, 2)):
            hf = highspy.Highs()
            hf.setOptionValue("output_flag", False)
            hf.setOptionValue("threads", 1)
            hf.setOptionValue("presolve", "off")
            hf.setOptionValue("simplex_strategy", strat)
            hf.setOptionValue("simplex_scale_strategy", scale_strat)
            hf.setOptionValue("primal_feasibility_tolerance", tol)
            hf.setOptionValue("dual_feasibility_tolerance", tol)
            for j in range(self.n):
                hf.addCol(float(c_dict.get(j, mpq(0))), float(lbs_q[j]), float(ubs_q[j]), 0, [], [])
            for i in range(self.m):
                hf.addRow(0.0, 0.0, len(self.row_cols[i]), self.row_cols[i], self.row_vals[i])
            hf.changeObjectiveSense(highspy.ObjSense.kMaximize)
            hf.run()
            st = hf.getModelStatus()
            if st == highspy.HighsModelStatus.kInfeasible:
                return None, None, None, None
            if st != highspy.HighsModelStatus.kOptimal:
                continue
            b = hf.getBasis()
            v_q, y_q = _solve_exact_from_basis(
                self.cols_q,
                lbs_q,
                ubs_q,
                c_dict,
                list(b.col_status),
                list(b.row_status),
                self.m,
                self.n,
                need_primal=need_primal,
                need_dual=need_dual,
            )
            p_obj = None
            d_obj = None
            ok = True
            if need_primal:
                if v_q is None or not verify_exact_primal(self.cols_q, lbs_q, ubs_q, v_q, self.m):
                    ok = False
                else:
                    p_obj = sum(cq * v_q[j] for j, cq in c_dict.items())
            if need_dual:
                if y_q is None:
                    ok = False
                else:
                    d_obj = exact_dual_upper_bound(self.cols_q, lbs_q, ubs_q, c_dict, y_q)
            if ok and need_primal and need_dual and p_obj != d_obj:
                ok = False
            if ok:
                return v_q, y_q, p_obj, d_obj
        return None, None, None, None

    def _certify_farkas(self, lbs_q: List[mpq], ubs_q: List[mpq]) -> Optional[List[mpq]]:
        bad_pos = [j for j in range(self.n) if lbs_q[j] > 0]
        bad_neg = [j for j in range(self.n) if ubs_q[j] < 0]
        if len(bad_pos) + len(bad_neg) == 1:
            lbs2 = list(lbs_q)
            ubs2 = list(ubs_q)
            if bad_pos:
                j0 = bad_pos[0]
                lbs2[j0] = mpq(0)
                c_p1 = {j0: mpq(1)}
            else:
                j0 = bad_neg[0]
                ubs2[j0] = mpq(0)
                c_p1 = {j0: mpq(-1)}
            _, y_q, _, _ = self._retry_exact_optimal(lbs2, ubs2, c_p1, need_primal=False, need_dual=True)
            if y_q is not None and exact_dual_upper_bound(self.cols_q, lbs_q, ubs_q, {}, y_q) < 0:
                return y_q
        if bad_pos or bad_neg:
            lbs2 = list(lbs_q)
            ubs2 = list(ubs_q)
            c_p1 = {}
            for j in bad_pos:
                lbs2[j] = mpq(0)
                ubs2[j] = min(ubs_q[j], lbs_q[j])
                c_p1[j] = mpq(1) / lbs_q[j]
            for j in bad_neg:
                ubs2[j] = mpq(0)
                lbs2[j] = max(lbs_q[j], ubs_q[j])
                c_p1[j] = mpq(1) / ubs_q[j]
            _, y_q, _, _ = self._retry_exact_optimal(lbs2, ubs2, c_p1, need_primal=False, need_dual=True)
            if y_q is not None and exact_dual_upper_bound(self.cols_q, lbs_q, ubs_q, {}, y_q) < 0:
                return y_q
        return None


def find_exact_stoichiometric_coupling(
    model: ExactMetabolicModel,
) -> Tuple[Dict[int, int], Dict[int, Tuple[int, mpq, Dict[int, mpq]]]]:
    """Find exact-Q stoichiometric coupling classes via degree-2 metabolite elimination."""
    m, n = model.m, model.n
    row_cols: List[Dict[int, mpq]] = [{} for _ in range(m)]
    for j, col in enumerate(model.cols_q):
        for i, q in col.items():
            row_cols[i][j] = q

    parent = list(range(n))
    edge_scale = [mpq(1)] * n
    edge_w: List[Dict[int, mpq]] = [{} for _ in range(n)]

    def find_with_w(x: int) -> Tuple[int, mpq, Dict[int, mpq]]:
        if parent[x] == x:
            return x, mpq(1), {}
        r, s_p, w_p = find_with_w(parent[x])
        s_new = edge_scale[x] * s_p
        w_new = dict(edge_w[x])
        sc = edge_scale[x]
        for i, q in w_p.items():
            nv = w_new.get(i, mpq(0)) + sc * q
            if nv == 0:
                w_new.pop(i, None)
            else:
                w_new[i] = nv
        parent[x] = r
        edge_scale[x] = s_new
        edge_w[x] = w_new
        return r, s_new, w_new

    changed = True
    while changed:
        changed = False
        for i in range(m):
            red: Dict[int, mpq] = defaultdict(lambda: mpq(0))
            w_row: Dict[int, mpq] = {i: mpq(1)}
            for j, sij in row_cols[i].items():
                r, sj, wj = find_with_w(j)
                red[r] += sij * sj
                for ii, qq in wj.items():
                    nv = w_row.get(ii, mpq(0)) - sij * qq
                    if nv == 0:
                        w_row.pop(ii, None)
                    else:
                        w_row[ii] = nv
            nz = [(r, c) for r, c in red.items() if c != 0]
            if len(nz) == 2:
                (r1, c1), (r2, c2) = nz
                if r1 != r2:
                    parent[r2] = r1
                    edge_scale[r2] = -c1 / c2
                    edge_w[r2] = {ii: qq / c2 for ii, qq in w_row.items() if qq != 0}
                    changed = True

    classes: Dict[int, List[int]] = defaultdict(list)
    for j in range(n):
        r, _, _ = find_with_w(j)
        classes[r].append(j)

    K_set = set(model.knockable_rxns)
    rep_of: Dict[int, int] = {}
    witnesses: Dict[int, Tuple[int, mpq, Dict[int, mpq]]] = {}
    for root, members in classes.items():
        km = sorted(j for j in members if j in K_set)
        if not km:
            continue
        rep = km[0]
        _, s_rep, w_rep = find_with_w(rep)
        rep_of[rep] = rep
        for j in km[1:]:
            _, s_j, w_j = find_with_w(j)
            alpha = s_j / s_rep
            w_fin = dict(w_j)
            for ii, qq in w_rep.items():
                nv = w_fin.get(ii, mpq(0)) - alpha * qq
                if nv == 0:
                    w_fin.pop(ii, None)
                else:
                    w_fin[ii] = nv
            rep_of[j] = rep
            witnesses[j] = (rep, alpha, w_fin)

    return rep_of, witnesses
