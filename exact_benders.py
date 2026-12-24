"""Big-M-free Exact-Q Combinatorial Benders engine for OptKnock and RobustKnock.

Supports both reaction-level (with exact-Q stoichiometric coupling witnesses)
and full-genome gene-level (with exact BiGG Boolean GPR DNF + subunit
equivalence) bilevel strain design, certifying BOTH optimistic (OptKnock) and
pessimistic (RobustKnock) global optimality via exact-Q LP primal/dual/Farkas
witnesses and pure-RUP UNSAT proofs.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import os
import pathlib
import time
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

import highspy
from gmpy2 import mpq
from pysat.solvers import Cadical195

from exact_lp import (
    ExactLPSolver,
    ExactMetabolicModel,
    find_exact_stoichiometric_coupling,
    load_exact_bigg_model,
    mpq_to_str,
    parse_gpr_dnf,
)


def encode_atmost_seqcounter(n_vars: int, k: int) -> Tuple[List[List[int]], int]:
    """Deterministic Sinz (2005) sequential counter encoding of sum_{i=1}^n x_i <= k."""
    if k < 0:
        return [[]], n_vars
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
    top_var = n_vars + (n_vars - 1) * k
    return clauses, top_var


def sparse_vec_from_mpq(vec: Sequence[mpq]) -> List[List]:
    return [[i, mpq_to_str(q)] for i, q in enumerate(vec) if q != 0]


class WitnessPool:
    """Deduplicated exact-Q witness pool shared across instances of one model/condition."""

    def __init__(self, model: ExactMetabolicModel, b_min_q: mpq) -> None:
        self.model = model
        self.b_min_q = b_min_q
        self.primal_pool: List[List[List]] = []
        self._primal_idx: Dict[bytes, int] = {}
        self.dual_pool: List[List[List]] = []
        self._dual_idx: Dict[bytes, int] = {}
        self.reaction_coupling: Dict[str, dict] = {}
        self.essential_rxns: Dict[str, dict] = {}
        self.essential_genes: Dict[str, dict] = {}

    def add_primal(self, v_q: Sequence[mpq]) -> int:
        sp = sparse_vec_from_mpq(v_q)
        key = hashlib.blake2b(json.dumps(sp, separators=(",", ":")).encode(), digest_size=16).digest()
        idx = self._primal_idx.get(key)
        if idx is not None:
            return idx
        idx = len(self.primal_pool)
        self.primal_pool.append(sp)
        self._primal_idx[key] = idx
        return idx

    def add_dual(self, y_q: Sequence[mpq]) -> int:
        sp = sparse_vec_from_mpq(y_q)
        key = hashlib.blake2b(json.dumps(sp, separators=(",", ":")).encode(), digest_size=16).digest()
        idx = self._dual_idx.get(key)
        if idx is not None:
            return idx
        idx = len(self.dual_pool)
        self.dual_pool.append(sp)
        self._dual_idx[key] = idx
        return idx

    def to_dict(self) -> dict:
        return {
            "schema_version": "exact-optknock-pool-v1",
            "model_id": self.model.model_id,
            "model_sha256": self.model.sha256,
            "bound_overrides": {k: list(v) for k, v in sorted(self.model.bound_overrides.items())},
            "biomass_rxn_id": self.model.rxn_ids[self.model.bio_idx],
            "b_min": mpq_to_str(self.b_min_q),
            "reaction_coupling": self.reaction_coupling,
            "essential_rxns": self.essential_rxns,
            "essential_genes": self.essential_genes,
            "primal_pool": self.primal_pool,
            "dual_pool": self.dual_pool,
        }

    def save_gz(self, path: pathlib.Path) -> str:
        raw = json.dumps(self.to_dict(), separators=(",", ":")).encode("utf-8")
        with path.open("wb") as raw_f:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, mtime=0, compresslevel=9) as gz:
                gz.write(raw)
        return hashlib.sha256(path.read_bytes()).hexdigest()


def save_cert_gz(cert: dict, path: pathlib.Path) -> str:
    raw = json.dumps(cert, separators=(",", ":")).encode("utf-8")
    with path.open("wb") as raw_f:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, mtime=0, compresslevel=9) as gz:
            gz.write(raw)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_rup_proof_fast(base_clauses: List[List[int]], proof_lines: List[str]) -> bool:
    """Quick internal check that every proof step is pure RUP (zero RAT steps)."""
    cdb = [list(c) for c in base_clauses]
    alive = [True] * len(cdb)
    watches: Dict[int, List[int]] = {}
    units: List[Tuple[int, int]] = []
    for cid, cl in enumerate(cdb):
        if len(cl) == 0:
            return True
        if len(cl) == 1:
            units.append((cid, cl[0]))
        else:
            watches.setdefault(cl[0], []).append(cid)
            watches.setdefault(cl[1], []).append(cid)
    cl_map: Dict[frozenset[int], List[int]] = {}
    for cid, cl in enumerate(cdb):
        cl_map.setdefault(frozenset(cl), []).append(cid)

    for line in proof_lines:
        toks = line.split()
        if not toks:
            continue
        if toks[0] == "d":
            key = frozenset(int(x) for x in toks[1:-1])
            lst = cl_map.get(key)
            if lst:
                cid = lst.pop()
                if len(cdb[cid]) >= 2:
                    alive[cid] = False
            continue
        cl = [int(x) for x in toks[:-1]]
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
            return False
        if len(cl) == 0:
            return True
        cid = len(cdb)
        cdb.append(cl)
        alive.append(True)
        cl_map.setdefault(frozenset(cl), []).append(cid)
        if len(cl) == 1:
            units.append((cid, cl[0]))
        else:
            watches.setdefault(cl[0], []).append(cid)
            watches.setdefault(cl[1], []).append(cid)
    return False


def generate_pure_rup_proof(clauses: List[List[int]]) -> List[str]:
    """Generate a verified pure-RUP UNSAT proof using CaDiCaL."""
    for opts in (
        {},
        {"elim": 0, "decompose": 0, "probe": 0, "ternary": 0, "vivify": 0, "transred": 0, "subsume": 0},
    ):
        s = Cadical195(with_proof=True)
        if opts:
            s.configure(opts)
        for cl in clauses:
            s.add_clause(cl)
        sat = s.solve()
        if sat:
            s.delete()
            raise RuntimeError("Formula expected UNSAT but CaDiCaL returned SAT!")
        proof = s.get_proof()
        s.delete()
        if verify_rup_proof_fast(clauses, proof):
            return proof
        no_d = [ln for ln in proof if ln and not ln.startswith("d ")]
        if verify_rup_proof_fast(clauses, no_d):
            return no_d
    raise RuntimeError("Failed to generate a pure-RUP proof!")


_WORKER_MODEL: Optional[ExactMetabolicModel] = None
_WORKER_EXACT: Optional[ExactLPSolver] = None


def _init_cert_worker(json_path: str, sha256_hex: str, bound_overrides: dict) -> None:
    global _WORKER_MODEL, _WORKER_EXACT
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    _WORKER_MODEL = load_exact_bigg_model(json_path, sha256_hex, bound_overrides)
    _WORKER_EXACT = ExactLPSolver(_WORKER_MODEL)


def _certify_job(job: tuple) -> tuple:
    m = _WORKER_MODEL
    ex = _WORKER_EXACT
    if m is None or ex is None:
        raise RuntimeError("Worker not initialized")
    jtype = job[0]

    if jtype == "super_ceiling":
        _, idx, killed_rxns, mu_req_str, extra_zero = job
        if extra_zero:
            try:
                st, obj_q, v_q, _ = ex.solve_exact_max(
                    {m.bio_idx: mpq(1)},
                    knocked_rxns=list(killed_rxns) + list(extra_zero),
                    need_primal=True,
                    need_dual=False,
                )
                if st == "optimal" and obj_q is not None and obj_q > mpq(mu_req_str) and v_q is not None:
                    return ("ok", idx, "super_ceiling", mpq_to_str(obj_q), sparse_vec_from_mpq(v_q))
            except Exception:
                pass
        try:
            st, obj_q, v_q, _ = ex.solve_exact_max(
                {m.bio_idx: mpq(1)},
                knocked_rxns=list(killed_rxns),
                need_primal=True,
                need_dual=False,
            )
            if st == "optimal" and obj_q is not None and obj_q > mpq(mu_req_str) and v_q is not None:
                return ("ok", idx, "super_ceiling", mpq_to_str(obj_q), sparse_vec_from_mpq(v_q))
            return ("fail", idx, "super_ceiling", st, mpq_to_str(obj_q) if obj_q is not None else None)
        except Exception as exc:
            return ("fail", idx, "super_ceiling", str(exc), None)

    elif jtype == "lethal":
        _, idx, killed_rxns, b_min_str = job
        b_min_q = mpq(b_min_str)
        st, obj_q, _, y_q = ex.solve_exact_max(
            {m.bio_idx: mpq(1)},
            knocked_rxns=list(killed_rxns),
            need_primal=False,
            need_dual=True,
        )
        if st == "infeasible" and y_q is not None:
            return ("ok", idx, "lethal", "farkas", sparse_vec_from_mpq(y_q))
        if st == "optimal" and obj_q is not None and obj_q < b_min_q and y_q is not None:
            return ("ok", idx, "lethal", "sub_bmin", sparse_vec_from_mpq(y_q))
        return ("fail", idx, "lethal", st, mpq_to_str(obj_q) if obj_q is not None else None)

    elif jtype == "candidate_opt":
        _, idx, killed_rxns, tar_idx, z_star_str, extra_zero = job
        z_star_q = mpq(z_star_str)
        st1, mu_q, v_bio, y_bio = ex.solve_exact_max(
            {m.bio_idx: mpq(1)},
            knocked_rxns=list(killed_rxns),
            need_primal=True,
            need_dual=True,
        )
        if st1 == "infeasible" and y_bio is not None:
            return ("ok_lethal", idx, "farkas", sparse_vec_from_mpq(y_bio))
        if st1 != "optimal" or mu_q is None or v_bio is None or y_bio is None:
            return ("fail", idx, "candidate_opt", "bio_fail", None)
        if extra_zero:
            try:
                st_s, mu_s, v_s, _ = ex.solve_exact_max(
                    {m.bio_idx: mpq(1)},
                    knocked_rxns=list(killed_rxns) + list(extra_zero),
                    need_primal=True,
                    need_dual=False,
                )
                if st_s == "optimal" and mu_s == mu_q and v_s is not None:
                    v_bio = v_s
            except Exception:
                pass
        st2, fopt_q, _, y_tar = ex.solve_exact_max(
            {tar_idx: mpq(1)},
            knocked_rxns=list(killed_rxns),
            extra_bounds={m.bio_idx: (mu_q, mu_q)},
            need_primal=False,
            need_dual=True,
        )
        if st2 == "optimal" and fopt_q is not None and fopt_q <= z_star_q and y_tar is not None:
            return (
                "ok",
                idx,
                "candidate_opt",
                mpq_to_str(mu_q),
                sparse_vec_from_mpq(v_bio),
                sparse_vec_from_mpq(y_bio),
                sparse_vec_from_mpq(y_tar),
            )
        return ("fail", idx, "candidate_opt", mpq_to_str(fopt_q) if fopt_q is not None else st2, None)

    elif jtype == "candidate_rob":
        _, idx, killed_rxns, tar_idx, z_star_str, extra_zero = job
        z_star_q = mpq(z_star_str)
        st1, mu_q, _, y_bio = ex.solve_exact_max(
            {m.bio_idx: mpq(1)},
            knocked_rxns=list(killed_rxns),
            need_primal=False,
            need_dual=True,
        )
        if st1 == "infeasible" and y_bio is not None:
            return ("ok_lethal", idx, "farkas", sparse_vec_from_mpq(y_bio))
        if st1 != "optimal" or mu_q is None or y_bio is None:
            return ("fail", idx, "candidate_rob", "bio_fail", None)
        v_rob = None
        if extra_zero:
            try:
                st_s, neg_f_s, v_s, _ = ex.solve_exact_max(
                    {tar_idx: mpq(-1)},
                    knocked_rxns=list(killed_rxns) + list(extra_zero),
                    extra_bounds={m.bio_idx: (mu_q, mu_q)},
                    need_primal=True,
                    need_dual=False,
                )
                if st_s == "optimal" and neg_f_s is not None and (-neg_f_s) <= z_star_q and v_s is not None:
                    v_rob = v_s
            except Exception:
                pass
        if v_rob is None:
            st2, neg_f, v_s, _ = ex.solve_exact_max(
                {tar_idx: mpq(-1)},
                knocked_rxns=list(killed_rxns),
                extra_bounds={m.bio_idx: (mu_q, mu_q)},
                need_primal=True,
                need_dual=False,
            )
            if st2 == "optimal" and neg_f is not None and (-neg_f) <= z_star_q and v_s is not None:
                v_rob = v_s
            else:
                return ("fail", idx, "candidate_rob", mpq_to_str(-neg_f) if neg_f is not None else st2, None)
        return (
            "ok",
            idx,
            "candidate_rob",
            mpq_to_str(mu_q),
            sparse_vec_from_mpq(v_rob),
            sparse_vec_from_mpq(y_bio),
        )

    raise ValueError(f"Unknown job type {jtype}")


class ExactBendersEngine:
    """Certifies global OptKnock and RobustKnock optima on a metabolic model."""

    def __init__(
        self,
        json_path: str,
        sha256_hex: str,
        bound_overrides: Optional[Dict[str, Tuple[str, str]]],
        b_min_str: str,
        workers: int = 4,
    ) -> None:
        self.json_path = json_path
        self.sha256_hex = sha256_hex
        self.bound_overrides = bound_overrides or {}
        self.model = load_exact_bigg_model(json_path, sha256_hex, self.bound_overrides)
        self.b_min_q = mpq(b_min_str)
        self.b_min_f = float(self.b_min_q)
        self.workers = workers
        self.exact = ExactLPSolver(self.model)
        self.pool = WitnessPool(self.model, self.b_min_q)

        m = self.model
        self.m = m.m
        self.n = m.n
        self.lbs_f = [float(q) for q in m.lbs_q]
        self.ubs_f = [float(q) for q in m.ubs_q]
        self.rc = [[] for _ in range(self.m)]
        self.rv = [[] for _ in range(self.m)]
        for j, col in enumerate(m.cols_q):
            for i, q in col.items():
                self.rc[i].append(j)
                self.rv[i].append(float(q))

        self.h_bio = highspy.Highs()
        self.h_bio.setOptionValue("output_flag", False)
        self.h_bio.setOptionValue("threads", 1)
        for j in range(self.n):
            self.h_bio.addCol(1.0 if j == m.bio_idx else 0.0, self.lbs_f[j], self.ubs_f[j], 0, [], [])
        for i in range(self.m):
            self.h_bio.addRow(0.0, 0.0, len(self.rc[i]), self.rc[i], self.rv[i])
        self.h_bio.changeObjectiveSense(highspy.ObjSense.kMaximize)

        self.h_tar = highspy.Highs()
        self.h_tar.setOptionValue("output_flag", False)
        self.h_tar.setOptionValue("threads", 1)
        for j in range(self.n):
            self.h_tar.addCol(0.0, self.lbs_f[j], self.ubs_f[j], 0, [], [])
        for i in range(self.m):
            self.h_tar.addRow(0.0, 0.0, len(self.rc[i]), self.rc[i], self.rv[i])

        INF = highspy.kHighsInf
        self.h_sp = highspy.Highs()
        self.h_sp.setOptionValue("output_flag", False)
        self.h_sp.setOptionValue("threads", 1)
        for j in range(self.n):
            self.h_sp.addCol(0.0, self.lbs_f[j], self.ubs_f[j], 0, [], [])
        for j in range(self.n):
            self.h_sp.addCol(1.0, 0.0, INF, 0, [], [])
        for i in range(self.m):
            self.h_sp.addRow(0.0, 0.0, len(self.rc[i]), self.rc[i], self.rv[i])
        for j in range(self.n):
            self.h_sp.addRow(0.0, INF, 2, [self.n + j, j], [1.0, -1.0])
            self.h_sp.addRow(0.0, INF, 2, [self.n + j, j], [1.0, 1.0])
        self.h_sp.changeObjectiveSense(highspy.ObjSense.kMinimize)

        st_wt, mu_wt_q, v_wt_q, _ = self.exact.solve_exact_max({m.bio_idx: mpq(1)})
        if st_wt != "optimal" or mu_wt_q is None or v_wt_q is None:
            raise RuntimeError("WT FBA failed exact solve")
        self.mu_wt_q = mu_wt_q
        self.mu_wt_f = float(mu_wt_q)
        self.v_wt_q = v_wt_q

        self.h_sp.changeColBounds(m.bio_idx, self.mu_wt_f - 1e-9, self.ubs_f[m.bio_idx])
        self.h_sp.run()
        self.v_typ = list(self.h_sp.getSolution().col_value[: self.n])
        self.h_sp.changeColBounds(m.bio_idx, self.lbs_f[m.bio_idx], self.ubs_f[m.bio_idx])

        self.rxn_rep_of, rxn_wits = find_exact_stoichiometric_coupling(m)
        for j, (rep, alpha, w) in rxn_wits.items():
            self.pool.reaction_coupling[m.rxn_ids[j]] = {
                "rep": m.rxn_ids[rep],
                "alpha": mpq_to_str(alpha),
                "w": [[i, mpq_to_str(q)] for i, q in sorted(w.items())],
            }
        self.rxn_reps = sorted(set(self.rxn_rep_of.values()))

        self.rxn_dnf: List[Optional[List[frozenset[str]]]] = [None] * self.n
        all_genes_set: Set[str] = set()
        for j in m.knockable_rxns:
            dnf = parse_gpr_dnf(m.gprs[j])
            self.rxn_dnf[j] = dnf
            for c in dnf:
                all_genes_set.update(c)
        self.all_genes = sorted(all_genes_set)

        gene_sig: Dict[tuple, List[str]] = defaultdict(list)
        for g in self.all_genes:
            sig = []
            for j in m.knockable_rxns:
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
        for j in m.knockable_rxns:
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

        self.ess_rxns: Set[int] = set()
        self.ess_genes: Set[str] = set()
        self._precertify_essentials()
        # Shared caches across targets & K to deduplicate witnesses and accelerate proofs
        self.shared_super_primals: Dict[int, Tuple[mpq, Set[int]]] = {}  # pid -> (mu_q, nz_rxns)
        self.shared_lethals: Dict[Tuple[str, Tuple[str, ...]], Tuple[str, int]] = {}  # (mode, ko_tuple) -> (kind, did)

    def rxns_killed_by_genes(self, ko_genes: Iterable[str]) -> List[int]:
        gset = set(ko_genes)
        cand: Set[int] = set()
        for g in gset:
            cand.update(self.gene_to_rxns.get(g, ()))
        killed = []
        for j in sorted(cand):
            dnf = self.rxn_dnf_rep[j]
            if dnf is not None and all(any(g in gset for g in c) for c in dnf):
                killed.append(j)
        return killed

    def _precertify_essentials(self) -> None:
        m = self.model
        cand_rxns = [j for j in m.knockable_rxns if self.v_wt_q[j] != 0]
        screened_rxns: List[int] = []
        for j in cand_rxns:
            self.h_bio.changeColBounds(j, 0.0, 0.0)
            self.h_bio.run()
            mu = (
                self.h_bio.getInfo().objective_function_value
                if self.h_bio.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else -1.0
            )
            self.h_bio.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
            if mu < self.b_min_f + 1e-6:
                screened_rxns.append(j)

        rxn_jobs = [("lethal", j, [j], mpq_to_str(self.b_min_q)) for j in screened_rxns]
        if rxn_jobs:
            with ProcessPoolExecutor(
                max_workers=self.workers,
                initializer=_init_cert_worker,
                initargs=(self.json_path, self.sha256_hex, self.bound_overrides),
            ) as ex_pool:
                rxn_results = list(ex_pool.map(_certify_job, rxn_jobs))
            for res in rxn_results:
                if res[0] == "ok":
                    _, j, _, kind, y_sp = res
                    self.ess_rxns.add(j)
                    y_q = [mpq(0)] * self.m
                    for i, qs in y_sp:
                        y_q[i] = mpq(qs)
                    did = self.pool.add_dual(y_q)
                    self.pool.essential_rxns[m.rxn_ids[j]] = {"kind": kind, "dual_id": did}

        screened_genes: List[Tuple[str, List[int]]] = []
        for g in self.rep_genes:
            killed = self.rxns_killed_by_genes([g])
            if not killed:
                continue
            # Reuse an already-certified essential reaction dual if any killed reaction is essential!
            reused = None
            for j in killed:
                if j in self.ess_rxns:
                    reused = self.pool.essential_rxns[m.rxn_ids[j]]
                    break
            if reused is not None:
                self.ess_genes.add(g)
                self.pool.essential_genes[g] = dict(reused)
                continue
            for j in killed:
                self.h_bio.changeColBounds(j, 0.0, 0.0)
            self.h_bio.run()
            mu = (
                self.h_bio.getInfo().objective_function_value
                if self.h_bio.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else -1.0
            )
            for j in killed:
                self.h_bio.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
            if mu < self.b_min_f + 1e-6:
                screened_genes.append((g, killed))

        gene_jobs = [("lethal", g, killed, mpq_to_str(self.b_min_q)) for g, killed in screened_genes]
        if gene_jobs:
            with ProcessPoolExecutor(
                max_workers=self.workers,
                initializer=_init_cert_worker,
                initargs=(self.json_path, self.sha256_hex, self.bound_overrides),
            ) as ex_pool:
                gene_results = list(ex_pool.map(_certify_job, gene_jobs))
            for res in gene_results:
                if res[0] == "ok":
                    _, g, _, kind, y_sp = res
                    self.ess_genes.add(g)
                    y_q = [mpq(0)] * self.m
                    for i, qs in y_sp:
                        y_q[i] = mpq(qs)
                    did = self.pool.add_dual(y_q)
                    self.pool.essential_genes[g] = {"kind": kind, "dual_id": did}

    def certify_incumbent_exact(
        self,
        ko_ids: Sequence[str],
        mode: str,
        target_id: str,
        objective_type: str,
    ) -> dict:
        m = self.model
        tar_idx = m.rxn_ids.index(target_id)
        if mode == "reaction":
            killed = [m.rxn_ids.index(rid) for rid in ko_ids]
        else:
            killed = self.rxns_killed_by_genes(ko_ids)

        st_b, mu_q, v_bio, y_bio = self.exact.solve_exact_max(
            {m.bio_idx: mpq(1)}, knocked_rxns=killed, need_primal=True, need_dual=True
        )
        if st_b != "optimal" or mu_q is None or mu_q < self.b_min_q or v_bio is None or y_bio is None:
            raise RuntimeError(f"Incumbent {ko_ids} failed exact viability: st={st_b}, mu={mu_q}")

        st_o, fopt_q, v_opt, y_opt = self.exact.solve_exact_max(
            {tar_idx: mpq(1)},
            knocked_rxns=killed,
            extra_bounds={m.bio_idx: (mu_q, mu_q)},
            need_primal=True,
            need_dual=True,
        )
        st_r, neg_frob_q, v_rob, y_rob = self.exact.solve_exact_max(
            {tar_idx: mpq(-1)},
            knocked_rxns=killed,
            extra_bounds={m.bio_idx: (mu_q, mu_q)},
            need_primal=True,
            need_dual=True,
        )
        if st_o != "optimal" or fopt_q is None or v_opt is None or y_opt is None:
            raise RuntimeError("Incumbent OptKnock solve failed")
        if st_r != "optimal" or neg_frob_q is None or v_rob is None or y_rob is None:
            raise RuntimeError("Incumbent RobustKnock solve failed")
        frob_q = -neg_frob_q

        bio_pid = self.pool.add_primal(v_bio)
        bio_did = self.pool.add_dual(y_bio)
        opt_pid = self.pool.add_primal(v_opt)
        opt_did = self.pool.add_dual(y_opt)
        rob_pid = self.pool.add_primal(v_rob)
        rob_did = self.pool.add_dual(y_rob)

        if objective_type == "optknock":
            return {
                "knockouts": list(sorted(ko_ids)),
                "mu_star": mpq_to_str(mu_q),
                "z_star": mpq_to_str(fopt_q),
                "bio_primal_id": bio_pid,
                "bio_dual_id": bio_did,
                "tar_primal_id": opt_pid,
                "tar_dual_id": opt_did,
                "companion_type": "robustknock",
                "companion_value": mpq_to_str(frob_q),
                "companion_primal_id": rob_pid,
                "companion_dual_id": rob_did,
            }
        else:
            return {
                "knockouts": list(sorted(ko_ids)),
                "mu_star": mpq_to_str(mu_q),
                "z_star": mpq_to_str(frob_q),
                "bio_primal_id": bio_pid,
                "bio_dual_id": bio_did,
                "tar_primal_id": rob_pid,
                "tar_dual_id": rob_did,
                "companion_type": "optknock",
                "companion_value": mpq_to_str(fopt_q),
                "companion_primal_id": opt_pid,
                "companion_dual_id": opt_did,
            }

    def solve_and_certify(
        self,
        mode: str,
        objective_type: str,
        target_id: str,
        K_lim: int,
        warm_ko: Sequence[str] = (),
        max_iters: int = 8000,
    ) -> dict:
        t0 = time.time()
        m = self.model
        tar_idx = m.rxn_ids.index(target_id)
        self.h_tar.changeColCost(tar_idx, 1.0)

        if mode == "reaction":
            active_items = [m.rxn_ids[r] for r in self.rxn_reps if r not in self.ess_rxns]
            item_to_var = {rid: i + 1 for i, rid in enumerate(active_items)}
            var_to_item = {i + 1: rid for i, rid in enumerate(active_items)}
            rxn_to_rep_var = {}
            for j in m.knockable_rxns:
                r = self.rxn_rep_of[j]
                if r not in self.ess_rxns:
                    rxn_to_rep_var[j] = item_to_var[m.rxn_ids[r]]
            killable_rxns = set(rxn_to_rep_var.keys())
        elif mode == "gene":
            active_items = [g for g in self.rep_genes if g not in self.ess_genes]
            item_to_var = {g: i + 1 for i, g in enumerate(active_items)}
            var_to_item = {i + 1: g for i, g in enumerate(active_items)}
            killable_rxns = set()
            for j in m.knockable_rxns:
                if j in self.ess_rxns:
                    continue
                dnf = self.rxn_dnf_rep[j]
                if dnf is None:
                    continue
                if any(all(g in self.ess_genes for g in c) for c in dnf):
                    continue
                killable_rxns.add(j)
        else:
            raise ValueError(f"Unknown mode {mode!r}")

        n_vars = len(active_items)
        card_clauses, card_top_var = encode_atmost_seqcounter(n_vars, K_lim)

        def ko_to_killed(ko_ids: Sequence[str]) -> List[int]:
            if mode == "reaction":
                return [m.rxn_ids.index(rid) for rid in ko_ids]
            return self.rxns_killed_by_genes(ko_ids)

        def eval_fp(ko_ids: Sequence[str]) -> Tuple[float, float, float, List[int]]:
            killed = ko_to_killed(ko_ids)
            for j in killed:
                self.h_bio.changeColBounds(j, 0.0, 0.0)
            self.h_bio.run()
            mu = (
                self.h_bio.getInfo().objective_function_value
                if self.h_bio.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else -1.0
            )
            for j in killed:
                self.h_bio.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
            if mu < self.b_min_f - 1e-9:
                return mu, -1.0, -1.0, killed
            for j in killed:
                self.h_tar.changeColBounds(j, 0.0, 0.0)
            self.h_tar.changeColBounds(m.bio_idx, mu - 1e-9, mu + 1e-9)
            self.h_tar.changeObjectiveSense(highspy.ObjSense.kMaximize)
            self.h_tar.run()
            fopt = (
                self.h_tar.getInfo().objective_function_value
                if self.h_tar.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else -1.0
            )
            self.h_tar.changeObjectiveSense(highspy.ObjSense.kMinimize)
            self.h_tar.run()
            frob = (
                self.h_tar.getInfo().objective_function_value
                if self.h_tar.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else -1.0
            )
            self.h_tar.changeColBounds(m.bio_idx, self.lbs_f[m.bio_idx], self.ubs_f[m.bio_idx])
            for j in killed:
                self.h_tar.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
            return mu, fopt, frob, killed

        def get_mu_ceil_fp(Z: float) -> float:
            self.h_bio.changeColBounds(tar_idx, Z, self.ubs_f[tar_idx])
            self.h_bio.run()
            mc = (
                self.h_bio.getInfo().objective_function_value
                if self.h_bio.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else -1.0
            )
            self.h_bio.changeColBounds(tar_idx, self.lbs_f[tar_idx], self.ubs_f[tar_idx])
            return mc

        for j in range(self.n):
            if j in killable_rxns:
                self.h_sp.changeColCost(self.n + j, 1.0 / (abs(self.v_typ[j]) + 1e-3))
            else:
                self.h_sp.changeColCost(self.n + j, 1e-5)

        def get_wsparse(killed: Sequence[int], mu_req: float, rxn_freq: Dict[int, int]) -> Optional[List[float]]:
            for j, f in rxn_freq.items():
                if j in killable_rxns:
                    self.h_sp.changeColCost(self.n + j, (1.0 + 5.0 * f) / (abs(self.v_typ[j]) + 1e-3))
            for j in killed:
                self.h_sp.changeColBounds(j, 0.0, 0.0)
            self.h_sp.changeColBounds(m.bio_idx, mu_req, self.ubs_f[m.bio_idx])
            self.h_sp.run()
            v = (
                list(self.h_sp.getSolution().col_value[: self.n])
                if self.h_sp.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else None
            )
            self.h_sp.changeColBounds(m.bio_idx, self.lbs_f[m.bio_idx], self.ubs_f[m.bio_idx])
            for j in killed:
                self.h_sp.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
            return v

        def shrink_lethal_fp(ko_ids: Sequence[str]) -> List[str]:
            cur = list(ko_ids)
            for item in list(cur):
                sub = [x for x in cur if x != item]
                if not sub:
                    continue
                ksub = ko_to_killed(sub)
                for j in ksub:
                    self.h_bio.changeColBounds(j, 0.0, 0.0)
                self.h_bio.run()
                mu = (
                    self.h_bio.getInfo().objective_function_value
                    if self.h_bio.getModelStatus() == highspy.HighsModelStatus.kOptimal
                    else -1.0
                )
                for j in ksub:
                    self.h_bio.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
                if mu < self.b_min_f - 1e-7:
                    cur = sub
            return sorted(cur)

        _, wt_opt, wt_rob, _ = eval_fp([])
        Z_best = wt_opt if objective_type == "optknock" else wt_rob
        D_best: Tuple[str, ...] = ()
        if warm_ko:
            mu_w, fopt_w, frob_w, _ = eval_fp(warm_ko)
            val_w = fopt_w if objective_type == "optknock" else frob_w
            if mu_w >= self.b_min_f - 1e-9 and val_w > Z_best + 1e-7:
                Z_best = val_w
                D_best = tuple(sorted(warm_ko))

        mu_ceil = get_mu_ceil_fp(Z_best + 1e-6)

        next_var = card_top_var + 1
        rxn_kill_lit: Dict[int, int] = {}
        tseitin_rxns: List[Tuple[int, str]] = []
        tseitin_clauses: List[List[int]] = []

        def get_rxn_lit(j: int, solver: Optional[Cadical195] = None) -> Optional[int]:
            nonlocal next_var
            if j not in killable_rxns:
                return None
            if mode == "reaction":
                return rxn_to_rep_var[j]
            if j in rxn_kill_lit:
                return rxn_kill_lit[j]
            dnf = self.rxn_dnf_rep[j]
            if dnf is None:
                return None
            ac = [[g for g in c if g not in self.ess_genes] for c in dnf]
            if len(ac) == 1 and len(ac[0]) == 1:
                lit = item_to_var[ac[0][0]]
                rxn_kill_lit[j] = lit
                return lit
            z = next_var
            next_var += 1
            rxn_kill_lit[j] = z
            tseitin_rxns.append((z, m.rxn_ids[j]))
            for c in ac:
                cl = [-z] + sorted(item_to_var[g] for g in c)
                tseitin_clauses.append(cl)
                if solver is not None:
                    solver.add_clause(cl)
            return z

        solver = Cadical195()
        for cl in card_clauses:
            solver.add_clause(cl)

        cut_specs: List[dict] = []

        def record_support_cut(v_flux: List[float], ctype: str, ko_ids: Sequence[str], killed: List[int]) -> None:
            lits = [-item_to_var[k] for k in ko_ids] if ctype != "super_ceiling" else []
            extra_zero = [j for j in killable_rxns if abs(v_flux[j]) <= 1e-8 and j not in set(killed)]
            for j in killable_rxns:
                if abs(v_flux[j]) > 1e-8:
                    lit = get_rxn_lit(j, solver)
                    if lit is not None:
                        lits.append(lit)
            cl = sorted(set(lits))
            solver.add_clause(cl)
            cut_specs.append({
                "type": ctype,
                "ko_ids": list(sorted(ko_ids)),
                "killed": list(killed),
                "extra_zero": extra_zero,
                "clause": cl,
            })

        pre_certified: Dict[int, Tuple[dict, List[int]]] = {}
        # Seed from previously certified shared lethals and super-ceiling primals!
        for (m_tag, ko_tup), (kind_l, did_l) in self.shared_lethals.items():
            if m_tag == mode and len(ko_tup) <= K_lim and all(k in item_to_var for k in ko_tup):
                cl = sorted(-item_to_var[k] for k in ko_tup)
                solver.add_clause(cl)
                idx_s = len(cut_specs)
                cut_specs.append({"type": "lethal", "ko_ids": list(ko_tup), "killed": ko_to_killed(ko_tup), "clause": cl})
                pre_certified[idx_s] = ({"type": "lethal", "knockouts": list(ko_tup), "kind": kind_l, "dual_id": did_l}, cl)
        for pid_s, (mu_sq, nz_rxns_s) in self.shared_super_primals.items():
            if float(mu_sq) > mu_ceil + 1e-5:
                lits = []
                for j in nz_rxns_s:
                    if j in killable_rxns:
                        lit = get_rxn_lit(j, solver)
                        if lit is not None:
                            lits.append(lit)
                cl = sorted(set(lits))
                solver.add_clause(cl)
                idx_s = len(cut_specs)
                cut_specs.append({"type": "super_ceiling", "ko_ids": [], "killed": [], "extra_zero": [], "clause": cl, "seeded_pid": pid_s, "seeded_mu_q": mu_sq})
                pre_certified[idx_s] = ({"type": "super_ceiling", "primal_id": pid_s}, cl)

        rxn_freq: Dict[int, int] = defaultdict(int)
        if self.mu_wt_f > mu_ceil + 1e-5:
            v0 = get_wsparse([], max(mu_ceil + 1e-4, 0.5 * (self.mu_wt_f + mu_ceil)), rxn_freq)
            if v0 is not None:
                record_support_cut(v0, "super_ceiling", [], [])
        else:
            if objective_type == "optknock":
                v0 = get_wsparse([], self.mu_wt_f - 1e-8, rxn_freq) or [float(q) for q in self.v_wt_q]
                record_support_cut(v0, "candidate_opt", [], [])
            else:
                self.h_tar.changeColBounds(m.bio_idx, self.mu_wt_f - 1e-9, self.mu_wt_f + 1e-9)
                self.h_tar.changeObjectiveSense(highspy.ObjSense.kMinimize)
                self.h_tar.run()
                v0 = list(self.h_tar.getSolution().col_value)
                self.h_tar.changeColBounds(m.bio_idx, self.lbs_f[m.bio_idx], self.ubs_f[m.bio_idx])
                record_support_cut(v0, "candidate_rob", [], [])

        iters = 0
        while solver.solve():
            iters += 1
            if iters > max_iters:
                solver.delete()
                self.h_tar.changeColCost(tar_idx, 0.0)
                raise RuntimeError(f"Exceeded max_iters={max_iters} on {m.model_id} {target_id} K={K_lim}")
            model_sat = solver.get_model()
            pos_vars = [v for v in model_sat[:n_vars] if v > 0]
            ko_ids = sorted(var_to_item[v] for v in pos_vars)
            killed = ko_to_killed(ko_ids)
            for j in killed:
                rxn_freq[j] += 1

            for j in killed:
                self.h_bio.changeColBounds(j, 0.0, 0.0)
            self.h_bio.run()
            mu_d = (
                self.h_bio.getInfo().objective_function_value
                if self.h_bio.getModelStatus() == highspy.HighsModelStatus.kOptimal
                else -1.0
            )
            for j in killed:
                self.h_bio.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])

            if mu_d < self.b_min_f - 1e-7:
                min_leth = shrink_lethal_fp(ko_ids)
                cl = sorted(-item_to_var[k] for k in min_leth)
                solver.add_clause(cl)
                cut_specs.append({
                    "type": "lethal",
                    "ko_ids": min_leth,
                    "killed": ko_to_killed(min_leth),
                    "clause": cl,
                })
                continue

            if mu_d > mu_ceil + 1e-5:
                v_sp = get_wsparse(killed, min(mu_d - 1e-6, mu_ceil + 1e-4), rxn_freq)
                if v_sp is None:
                    v_sp = get_wsparse(killed, mu_d - 1e-7, {})
                if v_sp is not None:
                    record_support_cut(v_sp, "super_ceiling", [], killed)
                    continue

            mu_c, fopt_c, frob_c, killed = eval_fp(ko_ids)
            val_c = fopt_c if objective_type == "optknock" else frob_c
            if mu_c >= self.b_min_f - 1e-9 and val_c > Z_best + 1e-6:
                Z_best = val_c
                D_best = tuple(ko_ids)
                mu_ceil = get_mu_ceil_fp(Z_best + 1e-6)

            if len(ko_ids) == K_lim:
                cl = sorted(-item_to_var[k] for k in ko_ids)
                solver.add_clause(cl)
                cut_specs.append({
                    "type": "candidate_opt" if objective_type == "optknock" else "candidate_rob",
                    "ko_ids": ko_ids,
                    "killed": killed,
                    "extra_zero": [],
                    "clause": cl,
                })
            else:
                if objective_type == "optknock":
                    v_sp = get_wsparse(killed, mu_c - 1e-7, {})
                    if v_sp is None:
                        for j in killed:
                            self.h_bio.changeColBounds(j, 0.0, 0.0)
                        self.h_bio.run()
                        v_sp = list(self.h_bio.getSolution().col_value)
                        for j in killed:
                            self.h_bio.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
                    record_support_cut(v_sp, "candidate_opt", ko_ids, killed)
                else:
                    for j in killed:
                        self.h_tar.changeColBounds(j, 0.0, 0.0)
                    self.h_tar.changeColBounds(m.bio_idx, mu_c - 1e-9, mu_c + 1e-9)
                    self.h_tar.changeObjectiveSense(highspy.ObjSense.kMinimize)
                    self.h_tar.run()
                    v_sp = list(self.h_tar.getSolution().col_value)
                    self.h_tar.changeColBounds(m.bio_idx, self.lbs_f[m.bio_idx], self.ubs_f[m.bio_idx])
                    for j in killed:
                        self.h_tar.changeColBounds(j, self.lbs_f[j], self.ubs_f[j])
                    record_support_cut(v_sp, "candidate_rob", ko_ids, killed)

        solver.delete()
        t_search = time.time() - t0

        incumbent = self.certify_incumbent_exact(D_best, mode, target_id, objective_type)
        z_star_q = mpq(incumbent["z_star"])

        st_mc, mu_ceil_q, _, y_ceil_q = self.exact.solve_exact_max(
            {m.bio_idx: mpq(1)},
            extra_bounds={tar_idx: (z_star_q, m.ubs_q[tar_idx])},
            need_primal=False,
            need_dual=True,
        )
        if st_mc != "optimal" or mu_ceil_q is None or y_ceil_q is None:
            raise RuntimeError("Failed exact mu_ceil dual")
        mu_ceil_did = self.pool.add_dual(y_ceil_q)

        certified_cuts_by_idx: Dict[int, Tuple[dict, List[int]]] = {}
        for idx_s, val_s in pre_certified.items():
            spec_s = cut_specs[idx_s]
            if spec_s["type"] == "lethal":
                certified_cuts_by_idx[idx_s] = val_s
            elif spec_s["type"] == "super_ceiling":
                if spec_s["seeded_mu_q"] > mu_ceil_q:
                    certified_cuts_by_idx[idx_s] = val_s
                else:
                    spec_s["discarded"] = True
        while True:
            s_core = Cadical195()
            for cl in card_clauses:
                s_core.add_clause(cl)
            for cl in tseitin_clauses:
                s_core.add_clause(cl)
            sel_base = next_var
            assumps = []
            for idx, spec in enumerate(cut_specs):
                if spec.get("discarded"):
                    continue
                sel = sel_base + idx
                s_core.add_clause([-sel] + spec["clause"])
                assumps.append(sel)
            sat = s_core.solve(assumptions=assumps)
            if sat:
                model_sat = s_core.get_model()
                s_core.delete()
                pos_vars = [v for v in model_sat[:n_vars] if v > 0]
                ko_ids = sorted(var_to_item[v] for v in pos_vars)
                killed = ko_to_killed(ko_ids)
                st_b, mu_q, v_b, y_b = self.exact.solve_exact_max(
                    {m.bio_idx: mpq(1)}, knocked_rxns=killed, need_primal=True, need_dual=True
                )
                if st_b == "infeasible" or (mu_q is not None and mu_q < self.b_min_q):
                    cl = sorted(-item_to_var[k] for k in ko_ids)
                    idx_new = len(cut_specs)
                    cut_specs.append({"type": "lethal", "ko_ids": ko_ids, "killed": killed, "clause": cl})
                    did = self.pool.add_dual(y_b)
                    certified_cuts_by_idx[idx_new] = (
                        {
                            "type": "lethal",
                            "knockouts": ko_ids,
                            "kind": "farkas" if st_b == "infeasible" else "sub_bmin",
                            "dual_id": did,
                        },
                        cl,
                    )
                elif mu_q is not None and mu_q > mu_ceil_q and v_b is not None:
                    pid = self.pool.add_primal(v_b)
                    lits = []
                    for j in killable_rxns:
                        if v_b[j] != 0:
                            lit = get_rxn_lit(j)
                            if lit is not None:
                                lits.append(lit)
                    cl = sorted(set(lits))
                    idx_new = len(cut_specs)
                    cut_specs.append({"type": "super_ceiling", "ko_ids": [], "killed": killed, "clause": cl})
                    certified_cuts_by_idx[idx_new] = ({"type": "super_ceiling", "primal_id": pid}, cl)
                else:
                    new_inc = self.certify_incumbent_exact(ko_ids, mode, target_id, objective_type)
                    if mpq(new_inc["z_star"]) > z_star_q:
                        incumbent = new_inc
                        z_star_q = mpq(incumbent["z_star"])
                        st_mc, mu_ceil_q, _, y_ceil_q = self.exact.solve_exact_max(
                            {m.bio_idx: mpq(1)},
                            extra_bounds={tar_idx: (z_star_q, m.ubs_q[tar_idx])},
                            need_primal=False,
                            need_dual=True,
                        )
                        if st_mc != "optimal" or mu_ceil_q is None or y_ceil_q is None:
                            raise RuntimeError("Failed updated exact mu_ceil dual")
                        mu_ceil_did = self.pool.add_dual(y_ceil_q)
                    idx_new = len(cut_specs)
                    if objective_type == "optknock":
                        pid = new_inc["bio_primal_id"]
                        lits = [-item_to_var[k] for k in ko_ids]
                        if len(ko_ids) < K_lim and v_b is not None:
                            for j in killable_rxns:
                                if v_b[j] != 0:
                                    lit = get_rxn_lit(j)
                                    if lit is not None:
                                        lits.append(lit)
                        cl = sorted(set(lits))
                        cut_specs.append({"type": "candidate_opt", "ko_ids": ko_ids, "killed": killed, "clause": cl})
                        certified_cuts_by_idx[idx_new] = (
                            {
                                "type": "candidate_opt",
                                "knockouts": ko_ids,
                                "mu": new_inc["mu_star"],
                                "primal_id": pid,
                                "bio_dual_id": new_inc["bio_dual_id"],
                                "tar_dual_id": new_inc["tar_dual_id"],
                            },
                            cl,
                        )
                    else:
                        pid = new_inc["tar_primal_id"]
                        sp_p = self.pool.primal_pool[pid]
                        nz_j = {j for j, _ in sp_p}
                        lits = [-item_to_var[k] for k in ko_ids]
                        if len(ko_ids) < K_lim:
                            for j in killable_rxns:
                                if j in nz_j:
                                    lit = get_rxn_lit(j)
                                    if lit is not None:
                                        lits.append(lit)
                        cl = sorted(set(lits))
                        cut_specs.append({"type": "candidate_rob", "ko_ids": ko_ids, "killed": killed, "clause": cl})
                        certified_cuts_by_idx[idx_new] = (
                            {
                                "type": "candidate_rob",
                                "knockouts": ko_ids,
                                "mu": new_inc["mu_star"],
                                "primal_id": pid,
                                "bio_dual_id": new_inc["bio_dual_id"],
                            },
                            cl,
                        )
                continue

            core_sels = s_core.get_core()
            s_core.delete()
            core_indices = [sel - sel_base for sel in core_sels]

            todo_jobs = []
            for idx in core_indices:
                if idx in certified_cuts_by_idx:
                    continue
                spec = cut_specs[idx]
                ct = spec["type"]
                if ct == "super_ceiling":
                    todo_jobs.append(("super_ceiling", idx, spec["killed"], mpq_to_str(mu_ceil_q), spec.get("extra_zero", [])))
                elif ct == "lethal":
                    todo_jobs.append(("lethal", idx, spec["killed"], mpq_to_str(self.b_min_q)))
                elif ct == "candidate_opt":
                    todo_jobs.append(("candidate_opt", idx, spec["killed"], tar_idx, mpq_to_str(z_star_q), spec.get("extra_zero", [])))
                elif ct == "candidate_rob":
                    todo_jobs.append(("candidate_rob", idx, spec["killed"], tar_idx, mpq_to_str(z_star_q), spec.get("extra_zero", [])))

            if not todo_jobs:
                break

            with ProcessPoolExecutor(
                max_workers=self.workers,
                initializer=_init_cert_worker,
                initargs=(self.json_path, self.sha256_hex, self.bound_overrides),
            ) as ex_pool:
                results = list(ex_pool.map(_certify_job, todo_jobs))

            need_recheck = False
            for res in results:
                tag = res[0]
                idx = res[1]
                spec = cut_specs[idx]
                if tag == "fail":
                    spec["discarded"] = True
                    need_recheck = True
                    continue
                if tag == "ok_lethal":
                    _, _, kind, y_sp = res
                    y_q = [mpq(0)] * self.m
                    for i, qs in y_sp:
                        y_q[i] = mpq(qs)
                    did = self.pool.add_dual(y_q)
                    cl = sorted(-item_to_var[k] for k in spec["ko_ids"])
                    spec["clause"] = cl
                    certified_cuts_by_idx[idx] = (
                        {"type": "lethal", "knockouts": spec["ko_ids"], "kind": kind, "dual_id": did},
                        cl,
                    )
                    continue
                ct = res[2]
                if ct == "super_ceiling":
                    _, _, _, _, v_sp = res
                    v_full = [mpq(0)] * self.n
                    nz_j = set()
                    for j, qs in v_sp:
                        v_full[j] = mpq(qs)
                        nz_j.add(j)
                    pid = self.pool.add_primal(v_full)
                    lits = []
                    for j in killable_rxns:
                        if j in nz_j:
                            lit = get_rxn_lit(j)
                            if lit is not None:
                                lits.append(lit)
                    cl_exact = sorted(set(lits))
                    if set(cl_exact) != set(spec["clause"]):
                        spec["clause"] = cl_exact
                        need_recheck = True
                    self.shared_super_primals[pid] = (v_full[m.bio_idx], nz_j)
                    certified_cuts_by_idx[idx] = ({"type": "super_ceiling", "primal_id": pid}, cl_exact)
                elif ct == "lethal":
                    _, _, _, kind, y_sp = res
                    y_q = [mpq(0)] * self.m
                    for i, qs in y_sp:
                        y_q[i] = mpq(qs)
                    did = self.pool.add_dual(y_q)
                    cl_exact = sorted(-item_to_var[k] for k in spec["ko_ids"])
                    self.shared_lethals[(mode, tuple(sorted(spec["ko_ids"])))] = (kind, did)
                    certified_cuts_by_idx[idx] = (
                        {"type": "lethal", "knockouts": spec["ko_ids"], "kind": kind, "dual_id": did},
                        cl_exact,
                    )
                elif ct == "candidate_opt":
                    _, _, _, mu_str, v_sp, yb_sp, yt_sp = res
                    v_full = [mpq(0)] * self.n
                    nz_j = set()
                    for j, qs in v_sp:
                        v_full[j] = mpq(qs)
                        nz_j.add(j)
                    yb = [mpq(0)] * self.m
                    for i, qs in yb_sp:
                        yb[i] = mpq(qs)
                    yt = [mpq(0)] * self.m
                    for i, qs in yt_sp:
                        yt[i] = mpq(qs)
                    pid = self.pool.add_primal(v_full)
                    bid = self.pool.add_dual(yb)
                    tid_d = self.pool.add_dual(yt)
                    lits = [-item_to_var[k] for k in spec["ko_ids"]]
                    if len(spec["ko_ids"]) < K_lim:
                        for j in killable_rxns:
                            if j in nz_j:
                                lit = get_rxn_lit(j)
                                if lit is not None:
                                    lits.append(lit)
                    cl_exact = sorted(set(lits))
                    if set(cl_exact) != set(spec["clause"]):
                        spec["clause"] = cl_exact
                        need_recheck = True
                    certified_cuts_by_idx[idx] = (
                        {
                            "type": "candidate_opt",
                            "knockouts": spec["ko_ids"],
                            "mu": mu_str,
                            "primal_id": pid,
                            "bio_dual_id": bid,
                            "tar_dual_id": tid_d,
                        },
                        cl_exact,
                    )
                elif ct == "candidate_rob":
                    _, _, _, mu_str, v_sp, yb_sp = res
                    v_full = [mpq(0)] * self.n
                    nz_j = set()
                    for j, qs in v_sp:
                        v_full[j] = mpq(qs)
                        nz_j.add(j)
                    yb = [mpq(0)] * self.m
                    for i, qs in yb_sp:
                        yb[i] = mpq(qs)
                    pid = self.pool.add_primal(v_full)
                    bid = self.pool.add_dual(yb)
                    lits = [-item_to_var[k] for k in spec["ko_ids"]]
                    if len(spec["ko_ids"]) < K_lim:
                        for j in killable_rxns:
                            if j in nz_j:
                                lit = get_rxn_lit(j)
                                if lit is not None:
                                    lits.append(lit)
                    cl_exact = sorted(set(lits))
                    if set(cl_exact) != set(spec["clause"]):
                        spec["clause"] = cl_exact
                        need_recheck = True
                    certified_cuts_by_idx[idx] = (
                        {
                            "type": "candidate_rob",
                            "knockouts": spec["ko_ids"],
                            "mu": mu_str,
                            "primal_id": pid,
                            "bio_dual_id": bid,
                        },
                        cl_exact,
                    )

            if not need_recheck:
                break

        final_cuts_json = []
        final_cut_clauses = []
        for idx in core_indices:
            c_json, c_cl = certified_cuts_by_idx[idx]
            final_cuts_json.append(c_json)
            final_cut_clauses.append(c_cl)

        used_vars = {abs(lit) for cl in final_cut_clauses for lit in cl}
        used_tseitin_rxns = []
        used_tseitin_clauses = []
        old_to_new: Dict[int, int] = {}
        new_next = card_top_var + 1
        for z_old, rid in tseitin_rxns:
            if z_old in used_vars:
                old_to_new[z_old] = new_next
                used_tseitin_rxns.append([new_next, rid])
                j = m.rxn_ids.index(rid)
                dnf = self.rxn_dnf_rep[j]
                if dnf is None:
                    raise RuntimeError(f"Missing DNF for {rid}")
                for c in dnf:
                    ac = [g for g in c if g not in self.ess_genes]
                    used_tseitin_clauses.append([-new_next] + sorted(item_to_var[g] for g in ac))
                new_next += 1

        def remap_clause(cl: List[int]) -> List[int]:
            out = []
            for lit in cl:
                v = abs(lit)
                nv = old_to_new.get(v, v)
                out.append(nv if lit > 0 else -nv)
            return sorted(set(out))

        remapped_cut_clauses = [remap_clause(cl) for cl in final_cut_clauses]
        all_cnf = card_clauses + used_tseitin_clauses + remapped_cut_clauses
        rup_proof = generate_pure_rup_proof(all_cnf)

        self.h_tar.changeColCost(tar_idx, 0.0)
        t_total = time.time() - t0

        return {
            "schema_version": "exact-optknock-cert-v1",
            "model_id": m.model_id,
            "model_sha256": m.sha256,
            "bound_overrides": {k: list(v) for k, v in sorted(m.bound_overrides.items())},
            "biomass_rxn_id": m.rxn_ids[m.bio_idx],
            "target_rxn_id": target_id,
            "b_min": mpq_to_str(self.b_min_q),
            "mode": mode,
            "objective_type": objective_type,
            "knockout_budget": K_lim,
            "incumbent": incumbent,
            "global_optimality_proof": {
                "active_vars": active_items,
                "mu_ceil": mpq_to_str(mu_ceil_q),
                "mu_ceil_dual_id": mu_ceil_did,
                "card_encoding": "seqcounter",
                "tseitin_rxns": used_tseitin_rxns,
                "cuts": final_cuts_json,
                "rup_proof": rup_proof,
            },
            "solver_stats": {
                "benders_iters": iters,
                "total_cuts_generated": len(cut_specs),
                "certified_core_cuts": len(final_cuts_json),
                "rup_proof_lines": len(rup_proof),
                "search_ms": int(round(t_search * 1000)),
                "total_ms": int(round(t_total * 1000)),
            },
        }
