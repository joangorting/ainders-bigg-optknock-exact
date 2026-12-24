#!/usr/bin/env python3
"""Controlled forensic audit of textbook floating-point big-M OptKnock MILP artifacts.

Compares the canonical Burgard et al. (2003) single-level big-M OptKnock MILP
solved with HiGHS (both default MIP tolerances and tightened 1e-9 tolerances)
against exact-Q inner FBA / bilevel evaluation via ExactLPSolver across:
  - e_coli_core (anaerobic glucose, K=2: EX_succ_e, EX_lac__D_e)
  - iJO1366 (anaerobic glucose, K=1: EX_succ_e)
  - iMM904 (native BiGG bounds [-999999, 999999], K=1: EX_succ_e)
"""
from __future__ import annotations

import argparse
import json
import pathlib
import time
from typing import Dict, List, Optional, Tuple

import highspy
from gmpy2 import mpq

from exact_lp import ExactLPSolver, load_exact_bigg_model, mpq_to_str
from fetch_bigg_models import BIGG_MODELS


def eval_exact_knockout(
    ex: ExactLPSolver,
    tar_idx: int,
    killed: List[int],
) -> Tuple[str, Optional[mpq], Optional[mpq], Optional[mpq], float]:
    """Return exact-Q (status, mu*, f_opt, f_rob, max|reduced_cost_on_killed|)."""
    m = ex.model
    st_b, mu_q, _, y_bio = ex.solve_exact_max(
        {m.bio_idx: mpq(1)}, knocked_rxns=killed, need_primal=True, need_dual=True
    )
    if st_b != "optimal" or mu_q is None or y_bio is None:
        return st_b, None, None, None, 0.0
    max_rc = 0.0
    for j in killed:
        sty = sum(q * y_bio[i] for i, q in m.cols_q[j].items())
        rc = (mpq(1) if j == m.bio_idx else mpq(0)) - sty
        max_rc = max(max_rc, abs(float(rc)))
    st_o, fopt_q, _, _ = ex.solve_exact_max(
        {tar_idx: mpq(1)},
        knocked_rxns=killed,
        extra_bounds={m.bio_idx: (mu_q, mu_q)},
        need_primal=True,
        need_dual=True,
    )
    st_r, neg_frob_q, _, _ = ex.solve_exact_max(
        {tar_idx: mpq(-1)},
        knocked_rxns=killed,
        extra_bounds={m.bio_idx: (mu_q, mu_q)},
        need_primal=True,
        need_dual=True,
    )
    frob_q = -neg_frob_q if (st_r == "optimal" and neg_frob_q is not None) else None
    return "optimal", mu_q, fopt_q if st_o == "optimal" else None, frob_q, max_rc


def run_bigm_case(
    model_name: str,
    bigg_dir: pathlib.Path,
    bound_overrides: Optional[Dict[str, Tuple[str, str]]],
    target_id: str,
    K_budget: int,
    b_min_str: str,
    M_list: List[float],
    tol_label: str = "default",
    mip_feas_tol: Optional[float] = None,
    primal_feas_tol: Optional[float] = None,
    dual_feas_tol: Optional[float] = None,
    time_limit: float = 20.0,
) -> dict:
    json_path = str(bigg_dir / f"{model_name}.json")
    model = load_exact_bigg_model(json_path, BIGG_MODELS[model_name]["sha256"], bound_overrides)
    ex = ExactLPSolver(model)
    m, n = model.m, model.n
    bio_idx = model.bio_idx
    tar_idx = model.rxn_ids.index(target_id)
    b_min_q = mpq(b_min_str)
    b_min_f = float(b_min_q)
    K = list(model.knockable_rxns)
    nk = len(K)
    k_pos = {j: idx for idx, j in enumerate(K)}
    lbs = [float(q) for q in model.lbs_q]
    ubs = [float(q) for q in model.ubs_q]
    c_bio = [1.0 if j == bio_idx else 0.0 for j in range(n)]
    cols_f = [{i: float(q) for i, q in col.items()} for col in model.cols_q]
    rc = [[] for _ in range(m)]
    rv = [[] for _ in range(m)]
    for j, col in enumerate(cols_f):
        for i, val in col.items():
            rc[i].append(j)
            rv[i].append(val)

    _, hpr_q, _, _ = ex.solve_exact_max(
        {tar_idx: mpq(1)},
        extra_bounds={bio_idx: (b_min_q, model.ubs_q[bio_idx])},
        need_primal=True,
        need_dual=True,
    )
    _, wt_mu_q, wt_opt_q, wt_rob_q, _ = eval_exact_knockout(ex, tar_idx, [])

    rows_out = []
    INF = highspy.kHighsInf
    print(
        f"\n=== BIG-M AUDIT: {model_name} target={target_id} K={K_budget} tol={tol_label} "
        f"| WT_mu={float(wt_mu_q):.6f} WT_opt={float(wt_opt_q):.4f} HPR={float(hpr_q):.4f} ===",
        flush=True,
    )

    for M in M_list:
        hm = highspy.Highs()
        hm.setOptionValue("output_flag", False)
        hm.setOptionValue("threads", 1)
        hm.setOptionValue("time_limit", time_limit)
        if mip_feas_tol is not None:
            hm.setOptionValue("mip_feasibility_tolerance", mip_feas_tol)
        if primal_feas_tol is not None:
            hm.setOptionValue("primal_feasibility_tolerance", primal_feas_tol)
        if dual_feas_tol is not None:
            hm.setOptionValue("dual_feasibility_tolerance", dual_feas_tol)

        off_v = 0
        off_lam = n
        off_a = n + m
        off_b = 2 * n + m
        off_mu = 3 * n + m
        off_y = 3 * n + m + nk
        total_vars = 3 * n + m + 2 * nk

        for j in range(n):
            lb = b_min_f if j == bio_idx else lbs[j]
            cost = 1.0 if j == tar_idx else 0.0
            hm.addCol(cost, lb, ubs[j], 0, [], [])
        for _ in range(m):
            hm.addCol(0.0, -INF, INF, 0, [], [])
        for _ in range(n):
            hm.addCol(0.0, 0.0, INF, 0, [], [])
        for _ in range(n):
            hm.addCol(0.0, 0.0, INF, 0, [], [])
        for _ in range(nk):
            hm.addCol(0.0, -M, M, 0, [], [])
        for k_i in range(nk):
            hm.addCol(0.0, 0.0, 1.0, 0, [], [])
            hm.changeColIntegrality(off_y + k_i, highspy.HighsVarType.kInteger)

        for i in range(m):
            hm.addRow(0.0, 0.0, len(rc[i]), rc[i], rv[i])
        for k_i, j in enumerate(K):
            if ubs[j] != 0.0:
                hm.addRow(-INF, 0.0, 2, [off_v + j, off_y + k_i], [1.0, -ubs[j]])
            if lbs[j] != 0.0:
                hm.addRow(0.0, INF, 2, [off_v + j, off_y + k_i], [1.0, -lbs[j]])
        for j in range(n):
            idxs = [off_lam + i for i in cols_f[j].keys()] + [off_b + j, off_a + j]
            vals = list(cols_f[j].values()) + [1.0, -1.0]
            if j in k_pos:
                idxs.append(off_mu + k_pos[j])
                vals.append(1.0)
            hm.addRow(c_bio[j], c_bio[j], len(idxs), idxs, vals)
        for k_i in range(nk):
            hm.addRow(-INF, M, 2, [off_mu + k_i, off_y + k_i], [1.0, M])
            hm.addRow(-M, INF, 2, [off_mu + k_i, off_y + k_i], [1.0, -M])
        sd_idx = [off_v + bio_idx]
        sd_val = [1.0]
        for j in range(n):
            if ubs[j] != 0.0:
                sd_idx.append(off_b + j)
                sd_val.append(-ubs[j])
            if lbs[j] != 0.0:
                sd_idx.append(off_a + j)
                sd_val.append(lbs[j])
        hm.addRow(0.0, 0.0, len(sd_idx), sd_idx, sd_val)
        hm.addRow(nk - K_budget, INF, nk, [off_y + k_i for k_i in range(nk)], [1.0] * nk)
        hm.changeObjectiveSense(highspy.ObjSense.kMaximize)

        t0 = time.time()
        hm.run()
        dt = time.time() - t0
        st = hm.getModelStatus()
        st_name = str(st).split(".")[-1]
        sol = hm.getSolution()

        if len(sol.col_value) == total_vars and hm.getInfo().primal_solution_status == highspy.SolutionStatus.kSolutionStatusFeasible:
            s = sol.col_value
            v = s[0:n]
            a = s[off_a:off_b]
            b = s[off_b:off_mu]
            mu = s[off_mu:off_y]
            y = s[off_y : off_y + nk]
            D_idx = [K[k_i] for k_i in range(nk) if y[k_i] < 0.5]
            D_ids = sorted(model.rxn_ids[j] for j in D_idx)
            milp_tar = v[tar_idx]
            milp_bio = v[bio_idx]
            d_obj = sum(ubs[j] * b[j] - lbs[j] * a[j] for j in range(n))
            sd_res = abs(milp_bio - d_obj)
            max_int_err = max(min(abs(yk), abs(1.0 - yk)) for yk in y)
            ghost_leaks = [
                {
                    "rxn": model.rxn_ids[K[k_i]],
                    "one_minus_y": 1.0 - y[k_i],
                    "mu": mu[k_i],
                    "v": v[K[k_i]],
                }
                for k_i in range(nk)
                if y[k_i] > 0.5 and abs(mu[k_i]) > 1e-7
            ]
            ex_st, ex_mu, ex_opt, ex_rob, ex_max_rc = eval_exact_knockout(ex, tar_idx, D_idx)
            ex_mu_f = float(ex_mu) if ex_mu is not None else -1.0
            ex_opt_f = float(ex_opt) if ex_opt is not None else -1.0
            ex_rob_f = float(ex_rob) if ex_rob is not None else -1.0
            tar_err = abs(milp_tar - ex_opt_f)
            bio_err = abs(milp_bio - ex_mu_f)
            ko_leaks = [
                {
                    "rxn": model.rxn_ids[K[k_i]],
                    "y": y[k_i],
                    "v": v[K[k_i]],
                }
                for k_i in range(nk)
                if y[k_i] < 0.5
            ]
            entry = {
                "M": M,
                "status": st_name,
                "time_s": round(dt, 3),
                "knockouts": D_ids,
                "ko_leaks": ko_leaks,
                "milp_tar": milp_tar,
                "milp_bio": milp_bio,
                "sd_res": sd_res,
                "max_int_err": max_int_err,
                "ghost_leak_count": len(ghost_leaks),
                "ghost_leaks_sample": ghost_leaks[:5],
                "exact_status": ex_st,
                "exact_mu": mpq_to_str(ex_mu) if ex_mu is not None else None,
                "exact_mu_float": ex_mu_f,
                "exact_opt": mpq_to_str(ex_opt) if ex_opt is not None else None,
                "exact_opt_float": ex_opt_f,
                "exact_rob": mpq_to_str(ex_rob) if ex_rob is not None else None,
                "exact_rob_float": ex_rob_f,
                "exact_max_dual_on_ko": ex_max_rc,
                "tar_discrepancy": tar_err,
                "bio_discrepancy": bio_err,
            }
            print(
                f"  M={M:8.1e} ({st_name:10s}, {dt:5.2f}s): MILP_tar={milp_tar:8.4f} (bio={milp_bio:.5f}, sd_res={sd_res:.1e}, int_err={max_int_err:.1e}, leaks={len(ghost_leaks):2d}) "
                f"| EXACT_opt={ex_opt_f:8.4f} (rob={ex_rob_f:8.4f}, bio={ex_mu_f:.5f}) | ERR={tar_err:8.4f} | D={D_ids}",
                flush=True,
            )
        else:
            entry = {"M": M, "status": st_name, "time_s": round(dt, 3), "knockouts": None}
            print(f"  M={M:8.1e} ({st_name:10s}, {dt:5.2f}s): NO SOLUTION", flush=True)
        rows_out.append(entry)

    return {
        "model": model_name,
        "target": target_id,
        "K": K_budget,
        "b_min": b_min_str,
        "tol_label": tol_label,
        "exact_hpr": mpq_to_str(hpr_q),
        "exact_wt_mu": mpq_to_str(wt_mu_q),
        "exact_wt_opt": mpq_to_str(wt_opt_q),
        "sweep": rows_out,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bigg-dir", type=pathlib.Path, required=True)
    ap.add_argument("--out", type=pathlib.Path, required=True)
    args = ap.parse_args()

    results = []
    results.append(run_bigm_case(
        "e_coli_core", args.bigg_dir, {"EX_o2_e": ("0", "1000")}, "EX_succ_e", 2, "1/50",
        [1e-4, 1e-3, 1e-2, 1.0, 1e2, 1e3, 1e4, 1e6, 1e8], tol_label="default", time_limit=15.0,
    ))
    results.append(run_bigm_case(
        "e_coli_core", args.bigg_dir, {"EX_o2_e": ("0", "1000")}, "EX_succ_e", 2, "1/50",
        [1e-4, 1e-2, 1.0, 1e4, 1e6, 1e7, 1e8], tol_label="tight_1e-9",
        mip_feas_tol=1e-9, primal_feas_tol=1e-9, dual_feas_tol=1e-9, time_limit=15.0,
    ))
    results.append(run_bigm_case(
        "e_coli_core", args.bigg_dir, {"EX_o2_e": ("0", "1000")}, "EX_lac__D_e", 2, "1/50",
        [1e-4, 1e-3, 1e-2, 1.0, 1e2, 1e4, 1e6, 1e8], tol_label="default", time_limit=15.0,
    ))
    results.append(run_bigm_case(
        "iJO1366", args.bigg_dir, {"EX_o2_e": ("0", "1000")}, "EX_succ_e", 1, "1/50",
        [1e-3, 5e-3, 1e-2, 1.0, 1e2, 1e4, 1e6, 1e8], tol_label="default", time_limit=20.0,
    ))
    results.append(run_bigm_case(
        "iJO1366", args.bigg_dir, {"EX_o2_e": ("0", "1000")}, "EX_succ_e", 1, "1/50",
        [5e-3, 1e-2, 1e4, 1e6, 1e7, 1e8], tol_label="tight_1e-9",
        mip_feas_tol=1e-9, primal_feas_tol=1e-9, dual_feas_tol=1e-9, time_limit=20.0,
    ))
    results.append(run_bigm_case(
        "iMM904", args.bigg_dir, None, "EX_succ_e", 1, "1/50",
        [1e-1, 1.0, 10.0, 1e2, 1e3, 1e4, 1e6, 1e8], tol_label="default", time_limit=20.0,
    ))
    results.append(run_bigm_case(
        "iMM904", args.bigg_dir, None, "EX_succ_e", 1, "1/50",
        [1.0, 1e2, 1e4, 1e6, 1e8], tol_label="tight_1e-9",
        mip_feas_tol=1e-9, primal_feas_tol=1e-9, dual_feas_tol=1e-9, time_limit=20.0,
    ))

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved complete big-M forensic audit to {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
