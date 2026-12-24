#!/usr/bin/env python3
"""Generate the complete exact-Q certified OptKnock & RobustKnock benchmark suite.

Produces deduplicated exact-Q witness pools + instance certificates (with pure-RUP
UNSAT global optimality proofs) for:
  1. e_coli_core (anaerobic glucose): 5 targets x K={1,2,3} x {OptKnock, RobustKnock} = 30 certs
  2. iMM904 yeast (native BiGG bounds): 3 targets x K=1 x {reaction, gene} x {OptKnock, RobustKnock} = 12 certs
  3. iJO1366 full genome-scale E. coli (2,583 rxns, 1,367 genes, anaerobic glucose):
       - Reaction-level K=1: 5 targets x {OptKnock, RobustKnock} = 10 certs
       - Gene-level K=1: 5 targets x {OptKnock, RobustKnock} = 10 certs
       - Gene-level K=2: 5 targets x OptKnock + RobustKnock (where tractable)
       - Gene-level K=3: 4 canonical targets (EX_etoh_e, EX_lac__D_e, EX_ac_e, EX_for_e) OptKnock
"""
from __future__ import annotations

import argparse
import json
import pathlib
import sys
import time
from typing import Dict, List, Optional, Tuple

from exact_benders import ExactBendersEngine, save_cert_gz
from fetch_bigg_models import BIGG_MODELS


def run_bundle(
    bundle_id: str,
    model_name: str,
    bigg_dir: pathlib.Path,
    out_dir: pathlib.Path,
    bound_overrides: Optional[Dict[str, Tuple[str, str]]],
    b_min_str: str,
    specs: List[Tuple[str, str, str, int, Tuple[str, ...], int]],
    workers: int,
) -> List[dict]:
    print(f"\n================ BUNDLE: {bundle_id} ({model_name}) ================", flush=True)
    t_b = time.time()
    eng = ExactBendersEngine(
        str(bigg_dir / f"{model_name}.json"),
        BIGG_MODELS[model_name]["sha256"],
        bound_overrides,
        b_min_str=b_min_str,
        workers=workers,
    )
    print(
        f"  Initialized {model_name}: WT mu={eng.mu_wt_f:.6f}, "
        f"ess_rxns={len(eng.ess_rxns)}, ess_genes={len(eng.ess_genes)}, "
        f"coupling={len(eng.pool.reaction_coupling)} ({time.time() - t_b:.1f}s)",
        flush=True,
    )

    certs_pending: List[Tuple[str, dict]] = []
    summary_rows: List[dict] = []

    for mode, obj_type, tid, K, warm, max_it in specs:
        fname = f"{bundle_id}__{mode}__{obj_type}__{tid}__K{K}.json.gz"
        t0 = time.time()
        try:
            cert = eng.solve_and_certify(mode, obj_type, tid, K, warm_ko=warm, max_iters=max_it)
        except Exception as exc:
            print(f"  [FAIL] {mode:8s} {obj_type:11s} {tid:11s} K={K}: {exc}", file=sys.stderr, flush=True)
            raise
        inc = cert["incumbent"]
        st = cert["solver_stats"]
        print(
            f"  [DONE] {mode:8s} {obj_type:11s} {tid:11s} K={K} | "
            f"z*={inc['z_star']} (comp={inc['companion_value']}) ko={inc['knockouts']} | "
            f"core={st['certified_core_cuts']}/{st['total_cuts_generated']} rup={st['rup_proof_lines']} "
            f"({time.time()-t0:.1f}s)",
            flush=True,
        )
        certs_pending.append((fname, cert))
        summary_rows.append({
            "file": fname,
            "model": model_name,
            "mode": mode,
            "objective": obj_type,
            "target": tid,
            "K": K,
            "knockouts": inc["knockouts"],
            "mu_star": inc["mu_star"],
            "z_star": inc["z_star"],
            "companion_type": inc["companion_type"],
            "companion_value": inc["companion_value"],
            "stats": st,
        })

    # Save shared witness pool once, then stamp pool_file + pool_sha256 into every cert!
    pool_path = out_dir / f"{bundle_id}_pool.json.gz"
    pool_sha = eng.pool.save_gz(pool_path)
    pool_kb = pool_path.stat().st_size / 1024.0
    print(
        f"  Saved pool {pool_path.name}: {pool_kb:.1f} KB "
        f"(primals={len(eng.pool.primal_pool)}, duals={len(eng.pool.dual_pool)})",
        flush=True,
    )
    for fname, cert in certs_pending:
        cert["pool_file"] = pool_path.name
        cert["pool_sha256"] = pool_sha
        save_cert_gz(cert, out_dir / fname)
    return summary_rows


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bigg-dir", type=pathlib.Path, required=True)
    ap.add_argument("--out-dir", type=pathlib.Path, required=True)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--bundles", nargs="+", default=["e_coli_core", "iMM904", "iJO1366"])
    args = ap.parse_args()
    args.out_dir.mkdir(parents=True, exist_ok=True)

    all_rows: List[dict] = []
    targets5 = ["EX_succ_e", "EX_etoh_e", "EX_lac__D_e", "EX_for_e", "EX_ac_e"]

    if "e_coli_core" in args.bundles:
        specs_core = []
        for tid in targets5:
            for obj in ("optknock", "robustknock"):
                for K in (1, 2, 3):
                    specs_core.append(("reaction", obj, tid, K, (), 2000))
        all_rows.extend(run_bundle(
            "e_coli_core_anaerobic",
            "e_coli_core",
            args.bigg_dir,
            args.out_dir,
            {"EX_o2_e": ("0", "1000")},
            "1/50",
            specs_core,
            args.workers,
        ))

    if "iMM904" in args.bundles:
        specs_imm = []
        for mode in ("reaction", "gene"):
            for tid in ("EX_succ_e", "EX_etoh_e", "EX_ac_e"):
                for obj in ("optknock", "robustknock"):
                    specs_imm.append((mode, obj, tid, 1, (), 1500))
        all_rows.extend(run_bundle(
            "iMM904_default",
            "iMM904",
            args.bigg_dir,
            args.out_dir,
            None,
            "1/50",
            specs_imm,
            args.workers,
        ))

    if "iJO1366" in args.bundles:
        specs_ijo = []
        # 1. Reaction-level K=1 across all 5 canonical targets (OptKnock + RobustKnock)
        for tid in targets5:
            for obj in ("optknock", "robustknock"):
                specs_ijo.append(("reaction", obj, tid, 1, (), 1500))
        # 2. Gene-level K=1 across all 5 canonical targets (OptKnock + RobustKnock)
        for tid in targets5:
            for obj in ("optknock", "robustknock"):
                specs_ijo.append(("gene", obj, tid, 1, (), 1500))
        # 3. Gene-level K=3 OptKnock FIRST for EX_etoh_e & EX_lac__D_e & EX_ac_e & EX_for_e
        #    so the shared super-ceiling primal pool and synthetic-lethal pool populate once!
        specs_ijo.append(("gene", "optknock", "EX_etoh_e", 3, ("b2416", "b3731", "b3956"), 5000))
        specs_ijo.append(("gene", "optknock", "EX_lac__D_e", 3, ("b3731", "b3919", "b3956"), 5000))
        specs_ijo.append(("gene", "optknock", "EX_ac_e", 3, ("b1676", "b1854", "b2416"), 6000))
        specs_ijo.append(("gene", "optknock", "EX_for_e", 3, ("b1676", "b1854", "b2415"), 6000))
        # 4. Gene-level K=2 OptKnock across all 5 targets (reuses K=3 shared pool!)
        specs_ijo.append(("gene", "optknock", "EX_etoh_e", 2, ("b2416", "b3731"), 2000))
        specs_ijo.append(("gene", "optknock", "EX_lac__D_e", 2, ("b2416", "b3731"), 2000))
        specs_ijo.append(("gene", "optknock", "EX_ac_e", 2, ("b0351", "b1241"), 2000))
        specs_ijo.append(("gene", "optknock", "EX_for_e", 2, ("b0351", "b1241"), 2000))
        specs_ijo.append(("gene", "optknock", "EX_succ_e", 2, ("b3731", "b4381"), 2500))
        # 5. Gene-level K=2 RobustKnock across key targets!
        specs_ijo.append(("gene", "robustknock", "EX_etoh_e", 2, ("b3956",), 2500))
        specs_ijo.append(("gene", "robustknock", "EX_ac_e", 2, (), 2500))
        specs_ijo.append(("gene", "robustknock", "EX_for_e", 2, (), 2500))
        specs_ijo.append(("gene", "robustknock", "EX_succ_e", 2, ("b2463", "b3236"), 2500))

        all_rows.extend(run_bundle(
            "iJO1366_anaerobic",
            "iJO1366",
            args.bigg_dir,
            args.out_dir,
            {"EX_o2_e": ("0", "1000")},
            "1/50",
            specs_ijo,
            args.workers,
        ))

    summary_path = args.out_dir / "summary_index.json"
    summary_path.write_text(json.dumps(all_rows, indent=2) + "\n", encoding="utf-8")
    print(f"\nGenerated {len(all_rows)} exact-Q certificates; wrote index to {summary_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
