#!/usr/bin/env python3
"""Standalone pure-stdlib exact-Q verifier for OptKnock and RobustKnock certificates.

Runs under `python3 -B -O -S` using ONLY Python standard-library modules
(fractions.Fraction, json, gzip, lzma, math, hashlib, re, pathlib, argparse,
sys, time, collections). Zero third-party imports, zero floating-point arithmetic in
verification logic, zero `assert` soundness gates.
"""
from __future__ import annotations

import argparse
import gzip
import lzma
import math
import hashlib
import json
import pathlib
import re
import sys
import time
from collections import defaultdict
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple



OFFICIAL_BIGG_SHA256: Dict[str, str] = {
    "e_coli_core": "7bedec10576cfe935b19218dc881f3fb14f890a1871448fc19a9b4ee15b448d8",
    "iJO1366": "9376a93f62ad430719f23e612154dd94c67e0d7c9545ed9d17a4d0c347672313",
    "iMM904": "1f7c573c2cf3da104fe48c49d6ae8e5a4a3472e7dc03c173c660e8bd9bb2557f",
}


def open_compressed_text(path: pathlib.Path):
    if path.name.endswith(".xz"):
        return lzma.open(path, "rt", encoding="utf-8")
    return gzip.open(path, "rt", encoding="utf-8")


class VerificationError(Exception):
    """Raised whenever any exact-Q or logical proof check fails."""


def fail(msg: str) -> None:
    raise VerificationError(msg)


def parse_exact_fraction(val: object, ctx: str = "") -> Fraction:
    """Strictly parse an exact rational string or int; reject floats and bools."""
    if isinstance(val, bool):
        fail(f"Boolean not allowed as rational ({ctx}): {val!r}")
    if isinstance(val, float):
        fail(f"Float not allowed in exact-Q verification ({ctx}): {val!r}")
    if isinstance(val, int):
        return Fraction(val)
    if not isinstance(val, str):
        fail(f"Expected rational string ({ctx}), got {type(val).__name__}")
    s = val.strip()
    if not s:
        fail(f"Empty rational string ({ctx})")
    if "_" in s:
        fail(f"Underscore separator not allowed in rational string ({ctx}): {val!r}")
    try:
        return Fraction(s)
    except Exception as exc:
        fail(f"Invalid rational string {val!r} ({ctx}): {exc}")


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_gpr_dnf(s: str) -> List[frozenset[str]]:
    """Independently parse a BiGG Boolean GPR string into minimal DNF via Shunting-Yard + RPN evaluation."""
    tok_pat = re.compile(r"\s*(?:(\()|(\))|\b(and|or)\b|([A-Za-z0-9_.\-]+))")
    tokens: List[Tuple[str, str]] = []
    idx = 0
    n_s = len(s)
    while idx < n_s:
        if s[idx].isspace():
            idx += 1
            continue
        m = tok_pat.match(s, idx)
        if m is None:
            fail(f"Illegal character at offset {idx} in GPR: {s!r}")
        idx = m.end()
        if m.group(1):
            tokens.append(("LP", "("))
        elif m.group(2):
            tokens.append(("RP", ")"))
        elif m.group(3):
            tokens.append(("OP", m.group(3)))
        else:
            tokens.append(("ID", m.group(4)))
    if not tokens:
        return []

    prec = {"or": 1, "and": 2}
    rpn: List[Tuple[str, str]] = []
    op_stack: List[Tuple[str, str]] = []
    expect_operand = True
    for kind, val in tokens:
        if kind == "ID":
            if not expect_operand:
                fail(f"Missing operator before {val!r} in GPR: {s!r}")
            rpn.append((kind, val))
            expect_operand = False
        elif kind == "LP":
            if not expect_operand:
                fail(f"Unexpected '(' in GPR: {s!r}")
            op_stack.append((kind, val))
        elif kind == "RP":
            if expect_operand:
                fail(f"Unexpected ')' in GPR: {s!r}")
            while op_stack and op_stack[-1][0] != "LP":
                rpn.append(op_stack.pop())
            if not op_stack:
                fail(f"Unmatched ')' in GPR: {s!r}")
            op_stack.pop()
            expect_operand = False
        else:
            if expect_operand:
                fail(f"Unexpected operator {val!r} in GPR: {s!r}")
            while op_stack and op_stack[-1][0] == "OP" and prec[op_stack[-1][1]] >= prec[val]:
                rpn.append(op_stack.pop())
            op_stack.append((kind, val))
            expect_operand = True
    if expect_operand:
        fail(f"Incomplete expression at end of GPR: {s!r}")
    while op_stack:
        top = op_stack.pop()
        if top[0] == "LP":
            fail(f"Unclosed '(' in GPR: {s!r}")
        rpn.append(top)

    eval_stack: List[Set[frozenset[str]]] = []
    for kind, val in rpn:
        if kind == "ID":
            eval_stack.append({frozenset([val])})
        elif val == "or":
            rhs = eval_stack.pop()
            lhs = eval_stack.pop()
            eval_stack.append(lhs | rhs)
        else:
            rhs = eval_stack.pop()
            lhs = eval_stack.pop()
            eval_stack.append({a | b for a in lhs for b in rhs})
    if len(eval_stack) != 1:
        fail(f"Malformed RPN stack in GPR: {s!r}")

    minimal: List[frozenset[str]] = []
    for c in sorted(eval_stack[0], key=lambda x: (len(x), sorted(x))):
        if not any(u.issubset(c) for u in minimal):
            minimal.append(c)
    return minimal


def encode_atmost_seqcounter(n_vars: int, k: int) -> Tuple[List[List[int]], int]:
    """Deterministic Sinz (2005) sequential counter encoding of sum_{i=1}^n x_i <= k."""
    if not isinstance(k, int) or isinstance(k, bool) or k < 0:
        fail(f"Invalid knockout budget k={k!r}")
    if k == 0:
        return [[-i] for i in range(1, n_vars + 1)], n_vars
    if n_vars <= k:
        return [], n_vars

    def s_var(i: int, j: int) -> int:
        return n_vars + (i - 1) * k + j

    clauses: List[List[int]] = []
    clauses.append([-1, s_var(1, 1)])
    for j in range(2, k + 1):
        clauses.append([-s_var(1, j)])
    for i in range(2, n_vars):
        clauses.append([-i, s_var(i, 1)])
        clauses.append([-s_var(i - 1, 1), s_var(i, 1)])
        for j in range(2, k + 1):
            clauses.append([-i, -s_var(i - 1, j - 1), s_var(i, j)])
            clauses.append([-s_var(i - 1, j), s_var(i, j)])
        clauses.append([-i, -s_var(i - 1, k)])
    clauses.append([-n_vars, -s_var(n_vars - 1, k)])
    return clauses, n_vars + (n_vars - 1) * k


class RawExactModel:
    """Exact-Q metabolic model loaded directly from official BiGG JSON."""

    def __init__(self, json_path: pathlib.Path, expected_sha256: str, bound_overrides: dict) -> None:
        if not json_path.exists():
            fail(f"BiGG model file missing: {json_path}")
        actual_sha = sha256_file(json_path)
        if actual_sha != expected_sha256:
            fail(f"BiGG SHA-256 mismatch for {json_path.name}: expected {expected_sha256}, got {actual_sha}")
        with json_path.open("r", encoding="utf-8") as f:
            data = json.load(f, parse_float=str)
        self.model_id: str = data["id"]
        self.sha256: str = actual_sha
        self.met_ids: List[str] = [m["id"] for m in data["metabolites"]]
        self.m_idx: Dict[str, int] = {mid: i for i, mid in enumerate(self.met_ids)}
        rxns = data["reactions"]
        self.rxn_ids: List[str] = [r["id"] for r in rxns]
        self.r_idx: Dict[str, int] = {rid: j for j, rid in enumerate(self.rxn_ids)}
        self.m = len(self.met_ids)
        self.n = len(self.rxn_ids)

        self.lbs: List[Fraction] = [parse_exact_fraction(str(r["lower_bound"]), "lb") for r in rxns]
        self.ubs: List[Fraction] = [parse_exact_fraction(str(r["upper_bound"]), "ub") for r in rxns]
        if not isinstance(bound_overrides, dict):
            fail("bound_overrides must be a dict")
        for rid, pair in bound_overrides.items():
            if rid not in self.r_idx:
                fail(f"Unknown reaction in bound_overrides: {rid!r}")
            if not isinstance(pair, list) or len(pair) != 2:
                fail(f"Invalid bound override for {rid!r}: {pair!r}")
            j = self.r_idx[rid]
            lb = parse_exact_fraction(pair[0], f"override lb {rid}")
            ub = parse_exact_fraction(pair[1], f"override ub {rid}")
            if lb > ub:
                fail(f"Override lb > ub for {rid!r}")
            self.lbs[j] = lb
            self.ubs[j] = ub

        bio_cands = [
            j for j, r in enumerate(rxns)
            if parse_exact_fraction(str(r.get("objective_coefficient", "0")), "obj") != 0
        ]
        if len(bio_cands) != 1:
            fail(f"Expected exactly 1 biomass reaction, found {len(bio_cands)}")
        self.bio_idx = bio_cands[0]

        self.cols: List[Dict[int, Fraction]] = []
        self.gprs: List[str] = []
        self.knockable_rxns: List[int] = []
        for j, r in enumerate(rxns):
            col: Dict[int, Fraction] = {}
            for mid, val in r["metabolites"].items():
                if mid not in self.m_idx:
                    fail(f"Unknown metabolite {mid!r} in reaction {r['id']!r}")
                q = parse_exact_fraction(str(val), f"S[{mid},{r['id']}]")
                if q != 0:
                    col[self.m_idx[mid]] = q
            self.cols.append(col)
            gpr = r.get("gene_reaction_rule", "").strip()
            self.gprs.append(gpr)
            rid = r["id"]
            if not rid.startswith(("EX_", "DM_", "SK_", "BIOMASS", "ATPM")) and gpr:
                if self.lbs[j] > 0 or self.ubs[j] < 0:
                    fail(f"Knockable reaction {rid!r} does not contain 0 in bounds [{self.lbs[j]}, {self.ubs[j]}]")
                self.knockable_rxns.append(j)
        self.knockable_set: Set[int] = set(self.knockable_rxns)
        self.col_den: List[int] = []
        self.col_int: List[List[Tuple[int, int]]] = []
        for col in self.cols:
            d = 1
            for q in col.values():
                d = math.lcm(d, q.denominator)
            self.col_den.append(d)
            self.col_int.append([(i, q.numerator * (d // q.denominator)) for i, q in col.items()])
        self.lb_num = [q.numerator for q in self.lbs]
        self.lb_den = [q.denominator for q in self.lbs]
        self.ub_num = [q.numerator for q in self.ubs]
        self.ub_den = [q.denominator for q in self.ubs]

        self.rxn_dnf: List[Optional[List[frozenset[str]]]] = [None] * self.n
        all_genes: Set[str] = set()
        for j in self.knockable_rxns:
            dnf = parse_gpr_dnf(self.gprs[j])
            self.rxn_dnf[j] = dnf
            for c in dnf:
                all_genes.update(c)
        self.all_genes = sorted(all_genes)

        gene_sig: Dict[tuple, List[str]] = defaultdict(list)
        for g in self.all_genes:
            sig = []
            for j in self.knockable_rxns:
                dnf = self.rxn_dnf[j]
                if dnf is None:
                    continue
                for ci, c in enumerate(dnf):
                    if g in c:
                        sig.append((j, ci))
            gene_sig[tuple(sig)].append(g)
        self.gene_rep: Dict[str, str] = {}
        self.rep_genes: List[str] = []
        for glist in gene_sig.values():
            glist.sort()
            rep = glist[0]
            self.rep_genes.append(rep)
            for g in glist:
                self.gene_rep[g] = rep
        self.rep_genes.sort()

        self.rxn_dnf_rep: List[Optional[List[frozenset[str]]]] = [None] * self.n
        self.gene_to_rxns: Dict[str, Set[int]] = defaultdict(set)
        for j in self.knockable_rxns:
            dnf = self.rxn_dnf[j]
            if dnf is None:
                continue
            new_dnf = [frozenset(self.gene_rep[g] for g in c) for c in dnf]
            uniq: List[frozenset[str]] = []
            for c in sorted(set(new_dnf), key=lambda x: (len(x), sorted(x))):
                if not any(u.issubset(c) for u in uniq):
                    uniq.append(c)
            self.rxn_dnf_rep[j] = uniq
            for c in uniq:
                for g in c:
                    self.gene_to_rxns[g].add(j)

    def rxns_killed_by_genes(self, ko_genes: Sequence[str]) -> Set[int]:
        gset = set(ko_genes)
        cand: Set[int] = set()
        for g in gset:
            if g not in self.gene_rep:
                fail(f"Unknown gene ID in knockout set: {g!r}")
            cand.update(self.gene_to_rxns.get(self.gene_rep[g], ()))
        rep_set = {self.gene_rep[g] for g in gset}
        killed: Set[int] = set()
        for j in cand:
            dnf = self.rxn_dnf_rep[j]
            if dnf is not None and all(any(g in rep_set for g in c) for c in dnf):
                killed.add(j)
        return killed

    def _decode_sparse_vec(self, sp: object, dim: int, label: str) -> Dict[int, Fraction]:
        if not isinstance(sp, list):
            fail(f"{label} witness must be a list")
        if len(sp) == 2 and isinstance(sp[0], str) and isinstance(sp[1], list):
            den_s, items = sp
            if den_s == "0":
                den_int = None
            else:
                if not re.fullmatch(r"[0-9]+", den_s):
                    fail(f"Invalid common denominator {den_s!r} in {label}")
                den_int = int(den_s)
                if den_int <= 0:
                    fail(f"Non-positive common denominator {den_int} in {label}")
        else:
            den_int = None
            items = sp
        out: Dict[int, Fraction] = {}
        for item in items:
            if not isinstance(item, list) or len(item) != 2:
                fail(f"Malformed sparse {label} entry: {item!r}")
            idx, qs = item
            if not isinstance(idx, int) or isinstance(idx, bool) or idx < 0 or idx >= dim:
                fail(f"Invalid {label} index: {idx!r}")
            if idx in out:
                fail(f"Duplicate index {idx} in {label} witness")
            if den_int is not None:
                if not isinstance(qs, str) or not re.fullmatch(r"-?[0-9]+", qs):
                    fail(f"Invalid integer numerator {qs!r} in {label}[{idx}]")
                num_int = int(qs)
                q = Fraction(num_int, den_int)
            else:
                q = parse_exact_fraction(qs, f"{label}[{idx}]")
            if q != 0:
                out[idx] = q
        return out

    def decode_sparse_primal(self, sp: object) -> Dict[int, Fraction]:
        return self._decode_sparse_vec(sp, self.n, "primal")

    def decode_sparse_dual(self, sp: object) -> Dict[int, Fraction]:
        return self._decode_sparse_vec(sp, self.m, "dual")

    def check_primal(
        self,
        v_map: Dict[int, Fraction],
        killed_rxns: Set[int],
        extra_bounds: Optional[Dict[int, Tuple[Fraction, Fraction]]] = None,
        ctx: str = "",
    ) -> None:
        for j in killed_rxns:
            if v_map.get(j, Fraction(0)) != 0:
                fail(f"Primal violates knockout v[{self.rxn_ids[j]}]=0 ({ctx})")
        if extra_bounds:
            overlap = killed_rxns.intersection(extra_bounds.keys())
            if overlap:
                fail(f"extra_bounds overlaps killed_rxns on {sorted(overlap)} ({ctx})")
        for j in range(self.n):
            if j in killed_rxns:
                lb = ub = Fraction(0)
            elif extra_bounds and j in extra_bounds:
                lb, ub = extra_bounds[j]
            else:
                lb = self.lbs[j]
                ub = self.ubs[j]
            vj = v_map.get(j, Fraction(0))
            if vj < lb or vj > ub:
                fail(f"Primal violates bound on {self.rxn_ids[j]}: {vj} not in [{lb}, {ub}] ({ctx})")
        v_den = 1
        for vj in v_map.values():
            v_den = math.lcm(v_den, vj.denominator)
        if v_den.bit_length() <= 256:
            res_int: Dict[int, int] = {}
            frac_cols = []
            for j, vj in v_map.items():
                dj = self.col_den[j]
                if dj == 1:
                    vn = vj.numerator * (v_den // vj.denominator)
                    for i, sij in self.col_int[j]:
                        res_int[i] = res_int.get(i, 0) + sij * vn
                else:
                    frac_cols.append((j, vj))
            if not frac_cols:
                for i, val in res_int.items():
                    if val != 0:
                        fail(f"Primal violates steady-state Sv=0 at metabolite {self.met_ids[i]}: residual={Fraction(val, v_den)} ({ctx})")
            else:
                res_f: Dict[int, Fraction] = {i: Fraction(val, v_den) for i, val in res_int.items() if val != 0}
                for j, vj in frac_cols:
                    for i, q in self.cols[j].items():
                        res_f[i] = res_f.get(i, Fraction(0)) + q * vj
                for i, val in res_f.items():
                    if val != 0:
                        fail(f"Primal violates steady-state Sv=0 at metabolite {self.met_ids[i]}: residual={val} ({ctx})")
        else:
            res: Dict[int, Fraction] = defaultdict(Fraction)
            for j, vj in v_map.items():
                for i, q in self.cols[j].items():
                    res[i] += q * vj
            for i, val in res.items():
                if val != 0:
                    fail(f"Primal violates steady-state Sv=0 at metabolite {self.met_ids[i]}: residual={val} ({ctx})")

    def eval_dual_ub(
        self,
        y_map: Dict[int, Fraction],
        c_dict: Dict[int, Fraction],
        killed_rxns: Set[int],
        extra_bounds: Optional[Dict[int, Tuple[Fraction, Fraction]]] = None,
    ) -> Fraction:
        if extra_bounds:
            overlap = killed_rxns.intersection(extra_bounds.keys())
            if overlap:
                fail(f"extra_bounds overlaps killed_rxns in eval_dual_ub on {sorted(overlap)}")
        y_den = 1
        for yi in y_map.values():
            y_den = math.lcm(y_den, yi.denominator)
            if y_den.bit_length() > 256:
                break
        if y_den.bit_length() <= 256:
            y_int = {i: yi.numerator * (y_den // yi.denominator) for i, yi in y_map.items()}
            total_int = 0
            total_frac = Fraction(0)
            for j in range(self.n):
                if j in killed_rxns:
                    continue
                dj = self.col_den[j]
                s_dot = 0
                for i, sij in self.col_int[j]:
                    yi_n = y_int.get(i)
                    if yi_n is not None:
                        s_dot += sij * yi_n
                has_extra = (extra_bounds is not None and j in extra_bounds)
                cj = c_dict.get(j)
                if dj == 1 and not has_extra and (cj is None or cj.denominator == 1):
                    r_num = (cj.numerator * y_den if cj is not None else 0) - s_dot
                    if r_num > 0:
                        if self.ub_den[j] == 1:
                            total_int += r_num * self.ub_num[j]
                        else:
                            total_frac += Fraction(r_num * self.ub_num[j], y_den * self.ub_den[j])
                    elif r_num < 0:
                        if self.lb_den[j] == 1:
                            total_int += r_num * self.lb_num[j]
                        else:
                            total_frac += Fraction(r_num * self.lb_num[j], y_den * self.lb_den[j])
                else:
                    sty = Fraction(s_dot, dj * y_den)
                    rj = (cj if cj is not None else Fraction(0)) - sty
                    if rj > 0:
                        ub = extra_bounds[j][1] if has_extra else self.ubs[j]
                        total_frac += rj * ub
                    elif rj < 0:
                        lb = extra_bounds[j][0] if has_extra else self.lbs[j]
                        total_frac += rj * lb
            return total_frac + Fraction(total_int, y_den)

        total = Fraction(0)
        for j in range(self.n):
            if j in killed_rxns:
                continue
            lb = self.lbs[j]
            ub = self.ubs[j]
            if extra_bounds and j in extra_bounds:
                lb, ub = extra_bounds[j]
            sty = Fraction(0)
            for i, q in self.cols[j].items():
                yi = y_map.get(i)
                if yi is not None:
                    sty += q * yi
            rj = c_dict.get(j, Fraction(0)) - sty
            if rj > 0:
                total += rj * ub
            elif rj < 0:
                total += rj * lb
        return total


class VerifiedPool:
    """Lazily decoded & verified shared exact-Q witness pool."""

    def __init__(
        self, pool_path: pathlib.Path, bigg_dir: pathlib.Path, *, allow_custom_models: bool = False
    ) -> None:
        self.path = pool_path
        self.sha256 = sha256_file(pool_path)
        with open_compressed_text(pool_path) as f:
            data = json.load(
                f,
                parse_float=lambda s: fail(f"Float literal {s!r} forbidden in pool"),
                parse_constant=lambda s: fail(f"Non-finite constant {s!r} forbidden in pool"),
            )
        if not isinstance(data, dict) or data.get("schema_version") != "exact-optknock-pool-v1":
            fail(f"Unexpected pool schema_version: {data.get('schema_version') if isinstance(data, dict) else type(data)!r}")
        self.data = data
        self.model_id: str = data["model_id"]
        if (
            not isinstance(self.model_id, str)
            or self.model_id in ("", ".", "..")
            or "/" in self.model_id
            or "\\" in self.model_id
            or pathlib.Path(self.model_id).name != self.model_id
        ):
            fail(f"Invalid model_id (path traversal or non-basename forbidden): {self.model_id!r}")
        self.model_sha256: str = data["model_sha256"]
        if not allow_custom_models:
            pinned = OFFICIAL_BIGG_SHA256.get(self.model_id)
            if pinned is None:
                fail(
                    f"Model {self.model_id!r} is not in OFFICIAL_BIGG_SHA256 "
                    f"(pass --allow-custom-models to verify non-official models)"
                )
            if self.model_sha256 != pinned:
                fail(
                    f"Pool model_sha256 for {self.model_id!r} does not match official UCSD BiGG digest: "
                    f"pool={self.model_sha256}, official={pinned}"
                )
        self.bound_overrides: dict = data["bound_overrides"]
        self.b_min = parse_exact_fraction(data["b_min"], "pool.b_min")
        if self.b_min <= 0:
            fail(f"b_min must be strictly positive, got {self.b_min}")

        bigg_path = bigg_dir / f"{self.model_id}.json"
        self.model = RawExactModel(bigg_path, self.model_sha256, self.bound_overrides)
        if self.model.model_id != self.model_id:
            fail(f"Loaded BiGG JSON id ({self.model.model_id!r}) != pool model_id ({self.model_id!r})")
        if self.model.rxn_ids[self.model.bio_idx] != data["biomass_rxn_id"]:
            fail(f"Biomass reaction mismatch: model={self.model.rxn_ids[self.model.bio_idx]}, pool={data['biomass_rxn_id']}")

        self._raw_primals: List[object] = data["primal_pool"]
        self._raw_duals: List[object] = data["dual_pool"]
        if not isinstance(self._raw_primals, list) or not isinstance(self._raw_duals, list):
            fail("primal_pool and dual_pool must be lists")
        self._primals_cache: Dict[int, Dict[int, Fraction]] = {}
        self._duals_cache: Dict[int, Dict[int, Fraction]] = {}
        self._primals_wt_checked: Set[int] = set()

        self.rxn_rep_of: Dict[int, int] = {j: j for j in self.model.knockable_rxns}
        rc_raw = data.get("reaction_coupling", {})
        if not isinstance(rc_raw, dict):
            fail("reaction_coupling must be a dict")
        for rid, entry in rc_raw.items():
            if not isinstance(entry, dict):
                fail(f"Malformed reaction_coupling entry for {rid!r}")
            if rid not in self.model.r_idx:
                fail(f"Unknown reaction in reaction_coupling: {rid!r}")
            j = self.model.r_idx[rid]
            if j not in self.model.knockable_set:
                fail(f"Non-knockable reaction in reaction_coupling: {rid!r}")
            rep_id = entry.get("rep")
            if rep_id not in self.model.r_idx:
                fail(f"Unknown rep reaction in reaction_coupling: {rep_id!r}")
            rep = self.model.r_idx[rep_id]
            if rep not in self.model.knockable_set or rep == j:
                fail(f"Invalid rep {rep_id!r} for {rid!r}")
            alpha = parse_exact_fraction(entry.get("alpha"), f"coupling.alpha[{rid}]")
            if alpha == 0:
                fail(f"Zero alpha in reaction_coupling for {rid!r}")
            w_map = self.model.decode_sparse_dual(entry.get("w"))
            for col_idx in range(self.model.n):
                dot = Fraction(0)
                for i, q in self.model.cols[col_idx].items():
                    wi = w_map.get(i)
                    if wi is not None:
                        dot += wi * q
                expected = (Fraction(1) if col_idx == j else Fraction(0)) - (alpha if col_idx == rep else Fraction(0))
                if dot != expected:
                    fail(f"Stoichiometric coupling witness failed for {rid} -> {rep_id} at col {self.model.rxn_ids[col_idx]}")
            self.rxn_rep_of[j] = rep
        for j, rep in self.rxn_rep_of.items():
            if self.rxn_rep_of[rep] != rep:
                fail(f"Chained reaction coupling not allowed: {self.model.rxn_ids[j]} -> {self.model.rxn_ids[rep]}")

        self.ess_rxns: Set[int] = set()
        ess_r_raw = data.get("essential_rxns", {})
        if not isinstance(ess_r_raw, dict):
            fail("essential_rxns must be a dict")
        for rid, entry in ess_r_raw.items():
            if not isinstance(entry, dict) or rid not in self.model.r_idx:
                fail(f"Invalid essential_rxns entry: {rid!r}")
            j = self.model.r_idx[rid]
            kind = entry.get("kind")
            y_map = self.get_dual(entry.get("dual_id"))
            if kind == "farkas":
                u_val = self.model.eval_dual_ub(y_map, {}, {j})
                if not (u_val < 0):
                    fail(f"Essential reaction Farkas dual failed for {rid}: U={u_val} >= 0")
            elif kind == "sub_bmin":
                u_val = self.model.eval_dual_ub(y_map, {self.model.bio_idx: Fraction(1)}, {j})
                if not (u_val < self.b_min):
                    fail(f"Essential reaction sub_bmin dual failed for {rid}: U={u_val} >= {self.b_min}")
            else:
                fail(f"Unknown essential_rxns kind {kind!r} for {rid}")
            self.ess_rxns.add(j)

        self.ess_genes: Set[str] = set()
        ess_g_raw = data.get("essential_genes", {})
        if not isinstance(ess_g_raw, dict):
            fail("essential_genes must be a dict")
        for gid, entry in ess_g_raw.items():
            if not isinstance(entry, dict) or gid not in self.model.gene_rep:
                fail(f"Invalid essential_genes entry: {gid!r}")
            if self.model.gene_rep[gid] != gid:
                fail(f"Non-canonical gene {gid!r} in essential_genes")
            killed = self.model.rxns_killed_by_genes([gid])
            kind = entry.get("kind")
            y_map = self.get_dual(entry.get("dual_id"))
            if kind == "farkas":
                u_val = self.model.eval_dual_ub(y_map, {}, killed)
                if not (u_val < 0):
                    fail(f"Essential gene Farkas dual failed for {gid}: U={u_val} >= 0")
            elif kind == "sub_bmin":
                u_val = self.model.eval_dual_ub(y_map, {self.model.bio_idx: Fraction(1)}, killed)
                if not (u_val < self.b_min):
                    fail(f"Essential gene sub_bmin dual failed for {gid}: U={u_val} >= {self.b_min}")
            else:
                fail(f"Unknown essential_genes kind {kind!r} for {gid}")
            self.ess_genes.add(gid)

    def get_primal(self, pid: object) -> Dict[int, Fraction]:
        if not isinstance(pid, int) or isinstance(pid, bool) or pid < 0 or pid >= len(self._raw_primals):
            fail(f"Invalid primal_id: {pid!r}")
        v = self._primals_cache.get(pid)
        if v is None:
            v = self.model.decode_sparse_primal(self._raw_primals[pid])
            self._primals_cache[pid] = v
        return v

    def get_checked_wt_primal(self, pid: object) -> Dict[int, Fraction]:
        v = self.get_primal(pid)
        if not isinstance(pid, int) or isinstance(pid, bool):
            fail(f"Invalid primal_id: {pid!r}")
        if pid not in self._primals_wt_checked:
            self.model.check_primal(v, set(), ctx=f"pool_primal[{pid}]")
            self._primals_wt_checked.add(pid)
        return v

    def get_dual(self, did: object) -> Dict[int, Fraction]:
        if not isinstance(did, int) or isinstance(did, bool) or did < 0 or did >= len(self._raw_duals):
            fail(f"Invalid dual_id: {did!r}")
        y = self._duals_cache.get(did)
        if y is None:
            y = self.model.decode_sparse_dual(self._raw_duals[did])
            self._duals_cache[did] = y
        return y


def verify_rup_proof_strict(base_clauses: List[List[int]], proof_lines: object) -> int:
    """Strictly verify a pure-RUP derivation of the empty clause []."""
    if not isinstance(proof_lines, list) or len(proof_lines) == 0:
        fail("rup_proof must be a non-empty list of strings")

    cdb: List[List[int]] = []
    alive: List[bool] = []
    watches: Dict[int, List[int]] = {}
    units: List[Tuple[int, int]] = []
    cl_map: Dict[frozenset[int], List[int]] = {}

    for raw_cl in base_clauses:
        lit_set = set(raw_cl)
        if any(-lit in lit_set for lit in lit_set):
            continue
        cl = sorted(lit_set)
        if len(cl) == 0:
            return 0
        cid = len(cdb)
        cdb.append(cl)
        alive.append(True)
        cl_map.setdefault(frozenset(cl), []).append(cid)
        if len(cl) == 1:
            units.append((cid, cl[0]))
        else:
            watches.setdefault(cl[0], []).append(cid)
            watches.setdefault(cl[1], []).append(cid)

    steps = 0
    for line_no, line in enumerate(proof_lines):
        if not isinstance(line, str):
            fail(f"Non-string RUP proof line at index {line_no}")
        toks = line.split()
        if not toks:
            fail(f"Empty RUP proof line at index {line_no}")
        if toks[-1] != "0":
            fail(f"RUP proof line {line_no} does not end with '0': {line!r}")
        if toks[0] == "d":
            lits = []
            for t in toks[1:-1]:
                try:
                    lit = int(t)
                except ValueError:
                    fail(f"Invalid literal {t!r} in deletion line {line_no}")
                if lit == 0:
                    fail(f"Unexpected 0 literal inside deletion line {line_no}")
                lits.append(lit)
            lst = cl_map.get(frozenset(lits))
            if lst:
                cid = lst.pop()
                if len(cdb[cid]) >= 2:
                    alive[cid] = False
            continue

        lits = []
        for t in toks[:-1]:
            try:
                lit = int(t)
            except ValueError:
                fail(f"Invalid literal {t!r} in RUP line {line_no}")
            if lit == 0:
                fail(f"Unexpected 0 literal inside RUP line {line_no}")
            lits.append(lit)
        lit_set = set(lits)
        if any(-x in lit_set for x in lit_set):
            fail(f"Tautological clause in RUP line {line_no}")
        cl = sorted(lit_set)
        steps += 1

        val: Dict[int, bool] = {}
        queue: List[int] = []
        conflict = False

        def assign(lit: int) -> bool:
            v = abs(lit)
            sign = lit > 0
            cur = val.get(v)
            if cur is not None:
                return cur == sign
            val[v] = sign
            queue.append(lit)
            return True

        for cid_u, lit in units:
            if alive[cid_u] and not assign(lit):
                conflict = True
                break
        if not conflict:
            for lit in cl:
                if not assign(-lit):
                    conflict = True
                    break

        qi = 0
        while not conflict and qi < len(queue):
            lit = queue[qi]
            qi += 1
            falsified = -lit
            wlist = watches.get(falsified)
            if not wlist:
                continue
            i = 0
            while i < len(wlist):
                cid = wlist[i]
                if not alive[cid]:
                    wlist[i] = wlist[-1]
                    wlist.pop()
                    continue
                c = cdb[cid]
                if c[0] == falsified:
                    c[0], c[1] = c[1], c[0]
                c0 = c[0]
                v0 = val.get(abs(c0))
                if v0 is not None and (v0 == (c0 > 0)):
                    i += 1
                    continue
                found = False
                for k in range(2, len(c)):
                    ck = c[k]
                    vk = val.get(abs(ck))
                    if vk is None or (vk == (ck > 0)):
                        c[1], c[k] = c[k], c[1]
                        watches.setdefault(c[1], []).append(cid)
                        wlist[i] = wlist[-1]
                        wlist.pop()
                        found = True
                        break
                if found:
                    continue
                if v0 is not None:
                    conflict = True
                    break
                assign(c0)
                i += 1

        if not conflict:
            fail(f"RUP check FAILED at proof line {line_no}: clause {cl} is not RUP")

        if len(cl) == 0:
            return steps

        cid = len(cdb)
        cdb.append(cl)
        alive.append(True)
        cl_map.setdefault(frozenset(cl), []).append(cid)
        if len(cl) == 1:
            units.append((cid, cl[0]))
        else:
            watches.setdefault(cl[0], []).append(cid)
            watches.setdefault(cl[1], []).append(cid)

    fail("RUP proof ended without deriving the empty clause []")
    return 0


def verify_instance_cert(
    cert_path: pathlib.Path,
    pool_cache: Dict[pathlib.Path, VerifiedPool],
    bigg_dir: pathlib.Path,
    *,
    allow_custom_models: bool = False,
) -> dict:
    """Independently verify one exact-Q OptKnock/RobustKnock certificate."""
    with open_compressed_text(cert_path) as f:
        cert = json.load(
            f,
            parse_float=lambda s: fail(f"Float literal {s!r} forbidden in certificate"),
            parse_constant=lambda s: fail(f"Non-finite constant {s!r} forbidden in certificate"),
        )
    if not isinstance(cert, dict) or cert.get("schema_version") != "exact-optknock-cert-v1":
        fail(f"Unexpected cert schema_version: {cert.get('schema_version') if isinstance(cert, dict) else type(cert)!r}")

    pool_file = cert.get("pool_file")
    if (
        not isinstance(pool_file, str)
        or pool_file in ("", ".", "..")
        or "/" in pool_file
        or "\\" in pool_file
        or pathlib.Path(pool_file).name != pool_file
    ):
        fail(f"Invalid pool_file: {pool_file!r}")
    pool_path = cert_path.parent / pool_file
    if not pool_path.is_file():
        fail(f"Referenced pool file not found: {pool_path}")
    pool = pool_cache.get(pool_path)
    if pool is None:
        pool = VerifiedPool(pool_path, bigg_dir, allow_custom_models=allow_custom_models)
        pool_cache[pool_path] = pool
    if cert.get("pool_sha256") != pool.sha256:
        fail(f"Pool SHA-256 mismatch in {cert_path.name}: expected {cert.get('pool_sha256')}, got {pool.sha256}")

    m = pool.model
    if cert.get("model_id") != m.model_id or cert.get("model_sha256") != m.sha256:
        fail("Cert model_id/sha256 mismatch with pool")
    if cert.get("bound_overrides") != pool.bound_overrides:
        fail("Cert bound_overrides mismatch with pool")
    if cert.get("biomass_rxn_id") != m.rxn_ids[m.bio_idx]:
        fail("Cert biomass_rxn_id mismatch")
    b_min = parse_exact_fraction(cert.get("b_min"), "cert.b_min")
    if b_min != pool.b_min:
        fail(f"Cert b_min ({b_min}) != pool b_min ({pool.b_min})")

    target_id = cert.get("target_rxn_id")
    if target_id not in m.r_idx:
        fail(f"Unknown target_rxn_id: {target_id!r}")
    tar_idx = m.r_idx[target_id]
    if m.bio_idx in m.knockable_set:
        fail(f"Biomass reaction {m.rxn_ids[m.bio_idx]!r} cannot be knockable")
    if tar_idx in m.knockable_set:
        fail(f"Target reaction {target_id!r} cannot be knockable")

    mode = cert.get("mode")
    if mode not in ("reaction", "gene"):
        fail(f"Invalid mode: {mode!r}")
    obj_type = cert.get("objective_type")
    if obj_type not in ("optknock", "robustknock"):
        fail(f"Invalid objective_type: {obj_type!r}")
    K_lim = cert.get("knockout_budget")
    if not isinstance(K_lim, int) or isinstance(K_lim, bool) or K_lim < 1:
        fail(f"Invalid knockout_budget: {K_lim!r}")

    def resolve_ko_to_killed(ko_list: object, ctx: str) -> Tuple[List[str], Set[int]]:
        if not isinstance(ko_list, list):
            fail(f"knockouts must be a list ({ctx})")
        out_ids: List[str] = []
        seen: Set[str] = set()
        for item in ko_list:
            if not isinstance(item, str):
                fail(f"Non-string knockout ID ({ctx}): {item!r}")
            if item in seen:
                fail(f"Duplicate knockout ID {item!r} ({ctx})")
            seen.add(item)
            out_ids.append(item)
        if mode == "reaction":
            killed: Set[int] = set()
            for rid in out_ids:
                if rid not in m.r_idx:
                    fail(f"Unknown reaction {rid!r} ({ctx})")
                j = m.r_idx[rid]
                if j not in m.knockable_set:
                    fail(f"Non-knockable reaction {rid!r} ({ctx})")
                killed.add(j)
            return out_ids, killed
        else:
            for gid in out_ids:
                if gid not in m.gene_rep:
                    fail(f"Unknown gene {gid!r} ({ctx})")
            return out_ids, m.rxns_killed_by_genes(out_ids)

    inc = cert.get("incumbent")
    if not isinstance(inc, dict):
        fail("Missing incumbent dict")
    inc_ko, inc_killed = resolve_ko_to_killed(inc.get("knockouts"), "incumbent")
    if len(inc_ko) > K_lim:
        fail(f"Incumbent uses {len(inc_ko)} knockouts > budget {K_lim}")

    mu_star = parse_exact_fraction(inc.get("mu_star"), "incumbent.mu_star")
    z_star = parse_exact_fraction(inc.get("z_star"), "incumbent.z_star")
    if mu_star < b_min:
        fail(f"Incumbent biomass {mu_star} < b_min {b_min}")

    v_bio = pool.get_primal(inc.get("bio_primal_id"))
    m.check_primal(v_bio, inc_killed, ctx="incumbent.bio_primal")
    if v_bio.get(m.bio_idx, Fraction(0)) != mu_star:
        fail("Incumbent bio_primal biomass != mu_star")
    y_bio = pool.get_dual(inc.get("bio_dual_id"))
    u_bio = m.eval_dual_ub(y_bio, {m.bio_idx: Fraction(1)}, inc_killed)
    if u_bio != mu_star:
        fail(f"Incumbent inner FBA strong duality failed: primal={mu_star}, dual={u_bio}")

    v_tar = pool.get_primal(inc.get("tar_primal_id"))
    m.check_primal(v_tar, inc_killed, extra_bounds={m.bio_idx: (mu_star, mu_star)}, ctx="incumbent.tar_primal")
    if v_tar.get(tar_idx, Fraction(0)) != z_star:
        fail("Incumbent tar_primal target flux != z_star")
    y_tar = pool.get_dual(inc.get("tar_dual_id"))
    if obj_type == "optknock":
        u_tar = m.eval_dual_ub(y_tar, {tar_idx: Fraction(1)}, inc_killed, {m.bio_idx: (mu_star, mu_star)})
        if u_tar != z_star:
            fail(f"Incumbent OptKnock target strong duality failed: primal={z_star}, dual={u_tar}")
    else:
        u_tar = m.eval_dual_ub(y_tar, {tar_idx: Fraction(-1)}, inc_killed, {m.bio_idx: (mu_star, mu_star)})
        if u_tar != -z_star:
            fail(f"Incumbent RobustKnock target strong duality failed: primal={-z_star}, dual={u_tar}")

    comp_val = parse_exact_fraction(inc.get("companion_value"), "incumbent.companion_value")
    v_comp = pool.get_primal(inc.get("companion_primal_id"))
    m.check_primal(v_comp, inc_killed, extra_bounds={m.bio_idx: (mu_star, mu_star)}, ctx="incumbent.companion_primal")
    if v_comp.get(tar_idx, Fraction(0)) != comp_val:
        fail("Incumbent companion_primal target flux != companion_value")
    y_comp = pool.get_dual(inc.get("companion_dual_id"))
    if obj_type == "optknock":
        if inc.get("companion_type") != "robustknock":
            fail("Expected companion_type='robustknock' for optknock cert")
        u_c = m.eval_dual_ub(y_comp, {tar_idx: Fraction(-1)}, inc_killed, {m.bio_idx: (mu_star, mu_star)})
        if u_c != -comp_val:
            fail("Incumbent companion RobustKnock strong duality failed")
    else:
        if inc.get("companion_type") != "optknock":
            fail("Expected companion_type='optknock' for robustknock cert")
        u_c = m.eval_dual_ub(y_comp, {tar_idx: Fraction(1)}, inc_killed, {m.bio_idx: (mu_star, mu_star)})
        if u_c != comp_val:
            fail("Incumbent companion OptKnock strong duality failed")

    proof = cert.get("global_optimality_proof")
    if not isinstance(proof, dict):
        fail("Missing global_optimality_proof")

    active_vars = proof.get("active_vars")
    if not isinstance(active_vars, list) or len(set(active_vars)) != len(active_vars):
        fail("active_vars must be a list of unique strings")
    item_to_var: Dict[str, int] = {item: i + 1 for i, item in enumerate(active_vars)}
    n_vars = len(active_vars)

    if mode == "reaction":
        expected_active = {
            m.rxn_ids[pool.rxn_rep_of[j]]
            for j in m.knockable_rxns
            if pool.rxn_rep_of[j] not in pool.ess_rxns
        }
        if set(active_vars) != expected_active:
            fail(f"Reaction-mode active_vars domain mismatch")
        rxn_to_lit: Dict[int, int] = {}
        for j in m.knockable_rxns:
            rep = pool.rxn_rep_of[j]
            if rep not in pool.ess_rxns:
                rxn_to_lit[j] = item_to_var[m.rxn_ids[rep]]
    else:
        expected_active = {g for g in m.rep_genes if g not in pool.ess_genes}
        if set(active_vars) != expected_active:
            fail(f"Gene-mode active_vars domain mismatch")

    mu_ceil = parse_exact_fraction(proof.get("mu_ceil"), "proof.mu_ceil")
    y_ceil = pool.get_dual(proof.get("mu_ceil_dual_id"))
    if z_star < m.lbs[tar_idx] or z_star > m.ubs[tar_idx]:
        fail("z_star outside target reaction bounds")
    u_ceil = m.eval_dual_ub(y_ceil, {m.bio_idx: Fraction(1)}, set(), {tar_idx: (z_star, m.ubs[tar_idx])})
    if u_ceil > mu_ceil:
        fail(f"mu_ceil dual bound {u_ceil} > claimed mu_ceil {mu_ceil}")

    if proof.get("card_encoding") != "seqcounter":
        fail(f"Unsupported card_encoding: {proof.get('card_encoding')!r}")
    card_clauses, card_top_var = encode_atmost_seqcounter(n_vars, K_lim)

    tseitin_clauses: List[List[int]] = []
    if mode == "gene":
        rxn_to_lit = {}
        for j in m.knockable_rxns:
            if j in pool.ess_rxns:
                continue
            dnf = m.rxn_dnf_rep[j]
            if dnf is None:
                continue
            ac = [[g for g in c if g not in pool.ess_genes] for c in dnf]
            if any(len(c) == 0 for c in ac):
                continue
            if len(ac) == 1 and len(ac[0]) == 1:
                rxn_to_lit[j] = item_to_var[ac[0][0]]

        raw_ts = proof.get("tseitin_rxns", [])
        if not isinstance(raw_ts, list):
            fail("tseitin_rxns must be a list")
        used_z: Set[int] = set()
        for entry in raw_ts:
            if not isinstance(entry, list) or len(entry) != 2:
                fail(f"Malformed tseitin_rxns entry: {entry!r}")
            z_var, rid = entry
            if not isinstance(z_var, int) or isinstance(z_var, bool) or z_var <= card_top_var:
                fail(f"Invalid Tseitin var {z_var!r} (must be > {card_top_var})")
            if z_var in used_z:
                fail(f"Duplicate Tseitin var {z_var}")
            used_z.add(z_var)
            if rid not in m.r_idx:
                fail(f"Unknown reaction in tseitin_rxns: {rid!r}")
            j = m.r_idx[rid]
            if j not in m.knockable_set or j in pool.ess_rxns:
                fail(f"Invalid reaction {rid!r} in tseitin_rxns")
            if j in rxn_to_lit:
                fail(f"Reaction {rid!r} already assigned a literal")
            dnf = m.rxn_dnf_rep[j]
            if dnf is None:
                fail(f"Missing DNF for {rid!r}")
            ac = [[g for g in c if g not in pool.ess_genes] for c in dnf]
            if any(len(c) == 0 for c in ac):
                fail(f"Unkillable reaction {rid!r} listed in tseitin_rxns")
            rxn_to_lit[j] = z_var
            for c in ac:
                tseitin_clauses.append([-z_var] + sorted(item_to_var[g] for g in c))
    else:
        if proof.get("tseitin_rxns"):
            fail("tseitin_rxns must be empty in reaction mode")

    def support_kill_lits(v_map: Dict[int, Fraction], ctx: str) -> List[int]:
        lits: List[int] = []
        for j, q in v_map.items():
            if q == 0 or j not in m.knockable_set:
                continue
            if mode == "reaction":
                rep = pool.rxn_rep_of[j]
                if rep in pool.ess_rxns:
                    continue
                lits.append(rxn_to_lit[j])
            else:
                if j in pool.ess_rxns:
                    continue
                dnf = m.rxn_dnf_rep[j]
                if dnf is None:
                    continue
                if any(all(g in pool.ess_genes for g in c) for c in dnf):
                    continue
                if j not in rxn_to_lit:
                    fail(f"Killable reaction {m.rxn_ids[j]} in support lacks Tseitin variable ({ctx})")
                lits.append(rxn_to_lit[j])
        return sorted(set(lits))

    cuts = proof.get("cuts")
    if not isinstance(cuts, list) or len(cuts) == 0:
        fail("proof.cuts must be a non-empty list")

    cut_clauses: List[List[int]] = []
    for ci, cut in enumerate(cuts):
        if not isinstance(cut, dict):
            fail(f"Cut {ci} must be a dict")
        ctype = cut.get("type")

        if ctype == "super_ceiling":
            v_map = pool.get_checked_wt_primal(cut.get("primal_id"))
            bio_val = v_map.get(m.bio_idx, Fraction(0))
            if not (bio_val > mu_ceil):
                fail(f"Cut {ci} (super_ceiling): biomass {bio_val} <= mu_ceil {mu_ceil}")
            cut_clauses.append(support_kill_lits(v_map, f"cut[{ci}].super_ceiling"))

        elif ctype == "lethal":
            ko_ids, killed = resolve_ko_to_killed(cut.get("knockouts"), f"cut[{ci}].lethal")
            for k in ko_ids:
                if k not in item_to_var:
                    fail(f"Cut {ci} (lethal): knockout {k!r} not in active_vars")
            y_map = pool.get_dual(cut.get("dual_id"))
            kind = cut.get("kind")
            if kind == "farkas":
                u_val = m.eval_dual_ub(y_map, {}, killed)
                if not (u_val < 0):
                    fail(f"Cut {ci} (lethal/farkas): U={u_val} >= 0")
            elif kind == "sub_bmin":
                u_val = m.eval_dual_ub(y_map, {m.bio_idx: Fraction(1)}, killed)
                if not (u_val < b_min):
                    fail(f"Cut {ci} (lethal/sub_bmin): U={u_val} >= b_min {b_min}")
            else:
                fail(f"Cut {ci} (lethal): invalid kind {kind!r}")
            cut_clauses.append(sorted(-item_to_var[k] for k in ko_ids))

        elif ctype == "hpr_bound":
            ko_ids, killed = resolve_ko_to_killed(cut.get("knockouts"), f"cut[{ci}].hpr_bound")
            for k in ko_ids:
                if k not in item_to_var:
                    fail(f"Cut {ci} (hpr_bound): knockout {k!r} not in active_vars")
            y_map = pool.get_dual(cut.get("dual_id"))
            u_val = m.eval_dual_ub(y_map, {tar_idx: Fraction(1)}, killed, {m.bio_idx: (b_min, m.ubs[m.bio_idx])})
            if not (u_val <= z_star):
                fail(f"Cut {ci} (hpr_bound): U={u_val} > z_star {z_star}")
            cut_clauses.append(sorted(-item_to_var[k] for k in ko_ids))

        elif ctype == "candidate_opt":
            if obj_type != "optknock":
                fail(f"Cut {ci}: candidate_opt cut not allowed in {obj_type} certificate")
            ko_ids, killed = resolve_ko_to_killed(cut.get("knockouts"), f"cut[{ci}].candidate_opt")
            for k in ko_ids:
                if k not in item_to_var:
                    fail(f"Cut {ci} (candidate_opt): knockout {k!r} not in active_vars")
            if len(ko_ids) > K_lim:
                fail(f"Cut {ci} (candidate_opt): |ko_ids| > K_lim")
            mu_d = parse_exact_fraction(cut.get("mu"), f"cut[{ci}].mu")
            v_map = pool.get_primal(cut.get("primal_id"))
            m.check_primal(v_map, killed, ctx=f"cut[{ci}].candidate_opt")
            if v_map.get(m.bio_idx, Fraction(0)) != mu_d:
                fail(f"Cut {ci} (candidate_opt): primal biomass != mu")
            y_b = pool.get_dual(cut.get("bio_dual_id"))
            u_b = m.eval_dual_ub(y_b, {m.bio_idx: Fraction(1)}, killed)
            if u_b != mu_d:
                fail(f"Cut {ci} (candidate_opt): inner FBA strong duality failed ({u_b} != {mu_d})")
            y_t = pool.get_dual(cut.get("tar_dual_id"))
            u_t = m.eval_dual_ub(y_t, {tar_idx: Fraction(1)}, killed, {m.bio_idx: (mu_d, mu_d)})
            if not (u_t <= z_star):
                fail(f"Cut {ci} (candidate_opt): target dual U={u_t} > z_star {z_star}")
            lits = [-item_to_var[k] for k in ko_ids]
            if len(ko_ids) < K_lim:
                lits.extend(support_kill_lits(v_map, f"cut[{ci}].candidate_opt"))
            cut_clauses.append(sorted(set(lits)))

        elif ctype == "candidate_rob":
            if obj_type != "robustknock":
                fail(f"Cut {ci}: candidate_rob cut not allowed in {obj_type} certificate")
            ko_ids, killed = resolve_ko_to_killed(cut.get("knockouts"), f"cut[{ci}].candidate_rob")
            for k in ko_ids:
                if k not in item_to_var:
                    fail(f"Cut {ci} (candidate_rob): knockout {k!r} not in active_vars")
            if len(ko_ids) > K_lim:
                fail(f"Cut {ci} (candidate_rob): |ko_ids| > K_lim")
            mu_d = parse_exact_fraction(cut.get("mu"), f"cut[{ci}].mu")
            v_map = pool.get_primal(cut.get("primal_id"))
            m.check_primal(v_map, killed, ctx=f"cut[{ci}].candidate_rob")
            if v_map.get(m.bio_idx, Fraction(0)) != mu_d:
                fail(f"Cut {ci} (candidate_rob): primal biomass != mu")
            y_b = pool.get_dual(cut.get("bio_dual_id"))
            u_b = m.eval_dual_ub(y_b, {m.bio_idx: Fraction(1)}, killed)
            if u_b != mu_d:
                fail(f"Cut {ci} (candidate_rob): inner FBA strong duality failed ({u_b} != {mu_d})")
            tar_val = v_map.get(tar_idx, Fraction(0))
            if not (tar_val <= z_star):
                fail(f"Cut {ci} (candidate_rob): pessimistic primal target {tar_val} > z_star {z_star}")
            lits = [-item_to_var[k] for k in ko_ids]
            if len(ko_ids) < K_lim:
                lits.extend(support_kill_lits(v_map, f"cut[{ci}].candidate_rob"))
            cut_clauses.append(sorted(set(lits)))

        else:
            fail(f"Cut {ci}: unknown cut type {ctype!r}")

    all_clauses = card_clauses + tseitin_clauses + cut_clauses
    rup_steps = verify_rup_proof_strict(all_clauses, proof.get("rup_proof"))

    return {
        "cert": cert_path.name,
        "model": m.model_id,
        "mode": mode,
        "objective": obj_type,
        "target": target_id,
        "K": K_lim,
        "knockouts": inc_ko,
        "z_star": str(z_star),
        "companion": str(comp_val),
        "mu_star": str(mu_star),
        "b_min": str(pool.b_min),
        "bound_overrides": pool.bound_overrides,
        "model_sha256": m.sha256,
        "cuts": len(cuts),
        "rup_steps": rup_steps,
    }


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Standalone pure-stdlib exact-Q verifier for OptKnock/RobustKnock certificates."
    )
    ap.add_argument("--bigg-dir", type=pathlib.Path, required=True, help="Directory with official BiGG JSONs")
    ap.add_argument(
        "--certs",
        type=pathlib.Path,
        nargs="+",
        required=True,
        help="Certificate .json.xz / .json.gz files or directory containing them",
    )
    ap.add_argument(
        "--allow-custom-models",
        action="store_true",
        help="Allow verifying certificates against non-pinned BiGG JSON digests",
    )
    args = ap.parse_args(argv)

    cert_files: List[pathlib.Path] = []
    for p in args.certs:
        if p.is_dir():
            cert_files.extend(sorted(f for f in list(p.glob("*.json.gz")) + list(p.glob("*.json.xz")) if not f.name.endswith(("_pool.json.gz", "_pool.json.xz"))))
        else:
            cert_files.append(p)
    if not cert_files:
        print("ERROR: no certificate files found", file=sys.stderr)
        return 1

    if args.allow_custom_models:
        print(
            "[WARNING] --allow-custom-models active: official BiGG SHA-256 pinning is BYPASSED!",
            flush=True,
        )
    pool_cache: Dict[pathlib.Path, VerifiedPool] = {}
    t0 = time.monotonic()
    verified = 0
    for cf in cert_files:
        ti = time.monotonic()
        try:
            info = verify_instance_cert(
                cf, pool_cache, args.bigg_dir, allow_custom_models=args.allow_custom_models
            )
        except VerificationError as exc:
            print(f"[REJECT] {cf.name}: {exc}", file=sys.stderr)
            return 1
        dt = time.monotonic() - ti
        verified += 1
        ov_str = (
            ",".join(
                f"{k}:[{parse_exact_fraction(v[0], 'ov')},{parse_exact_fraction(v[1], 'ov')}]"
                for k, v in sorted(info["bound_overrides"].items())
            )
            if info["bound_overrides"]
            else "default"
        )
        pin_tag = "UNPINNED" if args.allow_custom_models else f"sha256={info['model_sha256'][:12]}"
        print(
            f"[VERIFIED] {info['model']:11s} ({pin_tag}) {info['mode']:8s} {info['objective']:11s} "
            f"{info['target']:11s} K={info['K']} b_min={info['b_min']} ov={ov_str} | "
            f"z*={info['z_star']} (comp={info['companion']}) ko={info['knockouts']} | "
            f"cuts={info['cuts']} rup={info['rup_steps']} ({dt:.2f}s)",
            flush=True,
        )
    mode_note = " [CUSTOM/UNPINNED MODELS]" if args.allow_custom_models else " [OFFICIAL BIGG SHA-256 PINNED]"
    print(f"\nALL {verified}/{len(cert_files)} EXACT-Q CERTIFICATES VERIFIED IN {time.monotonic() - t0:.2f}s (ZERO FLOATS, PURE STDLIB){mode_note}!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
