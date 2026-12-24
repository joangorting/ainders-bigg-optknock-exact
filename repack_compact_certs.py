#!/usr/bin/env python3
"""Repack verified exact-Q certificates into ultra-compact deterministic .json.xz bundles.

1. Backward-trims every RUP proof to ONLY the derived clauses AND Benders cuts
   actually used in deriving the empty clause [] (100% sound subset of cuts).
2. Prunes unreferenced primal_pool / dual_pool entries and re-indexes IDs.
3. Encodes every sparse rational vector in exact common-denominator form
   ["den", [[idx, "num"], ...]] (100% lossless in Q).
4. Writes deterministic LZMA (.json.xz) files, re-stamps pool_sha256, and emits summary.json.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import lzma
import math
import pathlib
import sys
from typing import Dict, List, Set, Tuple

RELEASE_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(RELEASE_DIR))
import verify_certificates as vc


def compress_vec_cd(sp: list) -> list:
    if not sp:
        return ["1", []]
    if len(sp) == 2 and isinstance(sp[0], str) and isinstance(sp[1], list):
        return sp
    d = 1
    parts = []
    for idx, qs in sp:
        if "/" in qs:
            ns, ds = qs.split("/")
            num, den = int(ns), int(ds)
        else:
            num, den = int(qs), 1
        parts.append((idx, num, den))
        d = math.lcm(d, den)
        if d.bit_length() > 128:
            return ["0", sp]
    return [str(d), [[idx, str(num * (d // den))] for idx, num, den in parts]]


def backward_trim_rup(
    base_clauses: List[List[int]], proof_lines: List[str]
) -> Tuple[List[str], Set[int]]:
    """Forward-record unit-propagation antecedents and backward-mark ONLY used RUP clauses and base clauses."""
    cdb: List[List[int]] = []
    alive: List[bool] = []
    watches: Dict[int, List[int]] = {}
    units: List[Tuple[int, int]] = []
    cl_map: Dict[frozenset[int], List[int]] = {}
    cid_to_raw: Dict[int, int] = {}

    for raw_idx, raw_cl in enumerate(base_clauses):
        lit_set = set(raw_cl)
        if any(-lit in lit_set for lit in lit_set):
            continue
        cl = sorted(lit_set)
        if len(cl) == 0:
            return ["0"], {raw_idx}
        cid = len(cdb)
        cdb.append(cl)
        alive.append(True)
        cid_to_raw[cid] = raw_idx
        cl_map.setdefault(frozenset(cl), []).append(cid)
        if len(cl) == 1:
            units.append((cid, cl[0]))
        else:
            watches.setdefault(cl[0], []).append(cid)
            watches.setdefault(cl[1], []).append(cid)
    n_base = len(cdb)

    derived_info: Dict[int, Tuple[List[int], Set[int]]] = {}
    empty_cid = -1

    for line in proof_lines:
        toks = line.split()
        if not toks:
            continue
        if toks[0] == "d":
            lits = [int(t) for t in toks[1:-1]]
            lst = cl_map.get(frozenset(lits))
            if lst:
                cid = lst.pop()
                if len(cdb[cid]) >= 2:
                    alive[cid] = False
            continue
        cl = sorted(set(int(t) for t in toks[:-1]))
        val: Dict[int, bool] = {}
        reason: Dict[int, int] = {}
        queue: List[int] = []
        conflict_cid = -1
        conflict_var = -1

        def assign(lit: int, src_cid: int) -> bool:
            nonlocal conflict_cid, conflict_var
            v = abs(lit)
            sign = lit > 0
            cur = val.get(v)
            if cur is not None:
                if cur != sign:
                    conflict_cid = src_cid
                    conflict_var = v
                    return False
                return True
            val[v] = sign
            reason[v] = src_cid
            queue.append(lit)
            return True

        conflict = False
        for cid_u, lit in units:
            if alive[cid_u]:
                if not assign(lit, cid_u):
                    conflict = True
                    break
        if not conflict:
            for lit in cl:
                if not assign(-lit, -1):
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
                    conflict_cid = cid
                    conflict_var = abs(c0)
                    break
                assign(c0, cid)
                i += 1

        if not conflict:
            raise RuntimeError("Input RUP proof failed during trimming!")

        ants: Set[int] = set()
        work_vars: List[int] = []
        seen_vars: Set[int] = set()
        if conflict_cid >= 0:
            ants.add(conflict_cid)
            for l in cdb[conflict_cid]:
                v = abs(l)
                if v not in seen_vars:
                    seen_vars.add(v)
                    work_vars.append(v)
        if conflict_var >= 0 and conflict_var not in seen_vars:
            seen_vars.add(conflict_var)
            work_vars.append(conflict_var)
        wi = 0
        while wi < len(work_vars):
            v = work_vars[wi]
            wi += 1
            rc = reason.get(v, -1)
            if rc >= 0:
                ants.add(rc)
                for l in cdb[rc]:
                    vv = abs(l)
                    if vv not in seen_vars:
                        seen_vars.add(vv)
                        work_vars.append(vv)

        cid = len(cdb)
        cdb.append(cl)
        alive.append(True)
        cl_map.setdefault(frozenset(cl), []).append(cid)
        if len(cl) == 1:
            units.append((cid, cl[0]))
        elif len(cl) >= 2:
            watches.setdefault(cl[0], []).append(cid)
            watches.setdefault(cl[1], []).append(cid)
        derived_info[cid] = (cl, ants)
        if len(cl) == 0:
            empty_cid = cid
            break

    if empty_cid < 0:
        raise RuntimeError("No empty clause found in proof!")

    needed_derived: Set[int] = {empty_cid}
    needed_base_raw: Set[int] = set()
    stack = [empty_cid]
    while stack:
        cur = stack.pop()
        if cur < n_base:
            continue
        _, ants = derived_info[cur]
        for a in ants:
            if a < n_base:
                needed_base_raw.add(cid_to_raw[a])
            elif a not in needed_derived:
                needed_derived.add(a)
                stack.append(a)

    trimmed = []
    for cid in sorted(needed_derived):
        cl, _ = derived_info[cid]
        if cl:
            trimmed.append(" ".join(str(x) for x in cl) + " 0")
        else:
            trimmed.append("0")
    return trimmed, needed_base_raw


def reconstruct_base_clauses(
    cert: dict, pool: dict, m: vc.RawExactModel
) -> Tuple[List[List[int]], int]:
    """Use RawExactModel logic to get exact (base_clauses, cut_start_idx) for RUP trimming."""
    rxn_rep_of = {j: j for j in m.knockable_rxns}
    for rid, entry in pool.get("reaction_coupling", {}).items():
        rxn_rep_of[m.r_idx[rid]] = m.r_idx[entry["rep"]]
    ess_rxns = {m.r_idx[rid] for rid in pool.get("essential_rxns", {})}
    ess_genes = set(pool.get("essential_genes", {}).keys())

    gp = cert["global_optimality_proof"]
    mode = cert["mode"]
    K_lim = cert["knockout_budget"]
    active_vars = gp["active_vars"]
    item_to_var = {item: i + 1 for i, item in enumerate(active_vars)}
    card_clauses, _ = vc.encode_atmost_seqcounter(len(active_vars), K_lim)

    tseitin_clauses: List[List[int]] = []
    rxn_to_lit: Dict[int, int] = {}
    if mode == "reaction":
        for j in m.knockable_rxns:
            rep = rxn_rep_of[j]
            if rep not in ess_rxns:
                rxn_to_lit[j] = item_to_var[m.rxn_ids[rep]]
    else:
        for j in m.knockable_rxns:
            if j in ess_rxns:
                continue
            dnf = m.rxn_dnf_rep[j]
            if dnf is None:
                continue
            ac = [[g for g in c if g not in ess_genes] for c in dnf]
            if any(len(c) == 0 for c in ac):
                continue
            if len(ac) == 1 and len(ac[0]) == 1:
                rxn_to_lit[j] = item_to_var[ac[0][0]]
        for z_var, rid in gp.get("tseitin_rxns", []):
            j = m.r_idx[rid]
            rxn_to_lit[j] = z_var
            dnf = m.rxn_dnf_rep[j]
            if dnf is None:
                raise RuntimeError(f"Missing DNF for {rid}")
            for c in dnf:
                ac = [g for g in c if g not in ess_genes]
                if not ac:
                    raise RuntimeError(f"Empty active clause in Tseitin reaction {rid}")
                tseitin_clauses.append([-z_var] + sorted(item_to_var[g] for g in ac))

    def supp_lits(pid: int) -> List[int]:
        sp = pool["primal_pool"][pid]
        items = sp[1] if (len(sp) == 2 and isinstance(sp[0], str) and isinstance(sp[1], list)) else sp
        lits = []
        for j, qv in items:
            if qv in ("0", 0):
                continue
            if j in rxn_to_lit:
                lits.append(rxn_to_lit[j])
        return sorted(set(lits))

    cut_clauses = []
    for ct in gp["cuts"]:
        t = ct["type"]
        if t == "super_ceiling":
            cut_clauses.append(supp_lits(ct["primal_id"]))
        elif t in ("lethal", "hpr_bound"):
            cut_clauses.append(sorted(-item_to_var[k] for k in ct["knockouts"]))
        elif t in ("candidate_opt", "candidate_rob"):
            lits = [-item_to_var[k] for k in ct["knockouts"]]
            if len(ct["knockouts"]) < K_lim:
                lits.extend(supp_lits(ct["primal_id"]))
            cut_clauses.append(sorted(set(lits)))
    cut_start = len(card_clauses) + len(tseitin_clauses)
    return card_clauses + tseitin_clauses + cut_clauses, cut_start


def repack_bundle(
    src_dir: pathlib.Path,
    dst_dir: pathlib.Path,
    bigg_dir: pathlib.Path,
    bundle_id: str,
    keep_filter=None,
) -> Tuple[int, int, List[dict]]:
    pool_src = src_dir / f"{bundle_id}_pool.json.gz"
    with gzip.open(pool_src, "rt", encoding="utf-8") as fh:
        pool = json.load(fh)

    m = vc.RawExactModel(
        bigg_dir / f"{pool['model_id']}.json", pool["model_sha256"], pool["bound_overrides"]
    )

    cert_files = sorted(src_dir.glob(f"{bundle_id}__*.json.gz"))
    if keep_filter is not None:
        cert_files = [p for p in cert_files if keep_filter(p.name)]

    used_p: Set[int] = set()
    used_d: Set[int] = set()
    for v in pool.get("essential_rxns", {}).values():
        used_d.add(v["dual_id"])
    for v in pool.get("essential_genes", {}).values():
        used_d.add(v["dual_id"])

    loaded_certs = []
    for cf in cert_files:
        with gzip.open(cf, "rt", encoding="utf-8") as fh:
            c = json.load(fh)
        gp = c["global_optimality_proof"]
        old_rup = len(gp["rup_proof"])
        old_cuts = len(gp["cuts"])
        base_cl, cut_start = reconstruct_base_clauses(c, pool, m)
        trimmed, used_base_raw = backward_trim_rup(base_cl, gp["rup_proof"])
        gp["rup_proof"] = trimmed
        kept_cuts = [
            ct for idx, ct in enumerate(gp["cuts"]) if (cut_start + idx) in used_base_raw
        ]
        gp["cuts"] = kept_cuts
        c["solver_stats"]["rup_proof_lines"] = len(trimmed)
        c["solver_stats"]["num_cuts_retained"] = len(kept_cuts)
        if old_rup > 50 or old_cuts != len(kept_cuts):
            print(
                f"  trimmed {cf.name}: cuts {old_cuts}->{len(kept_cuts)}, RUP {old_rup}->{len(trimmed)}",
                flush=True,
            )
        inc = c["incumbent"]
        for k in ("bio_primal_id", "tar_primal_id", "companion_primal_id"):
            used_p.add(inc[k])
        for k in ("bio_dual_id", "tar_dual_id", "companion_dual_id"):
            used_d.add(inc[k])
        used_d.add(gp["mu_ceil_dual_id"])
        for ct in gp["cuts"]:
            if "primal_id" in ct:
                used_p.add(ct["primal_id"])
            for k in ("dual_id", "bio_dual_id", "tar_dual_id"):
                if k in ct:
                    used_d.add(ct[k])
        loaded_certs.append((cf.name[:-3] + ".xz", c))

    p_map = {old: new for new, old in enumerate(sorted(used_p))}
    d_map = {old: new for new, old in enumerate(sorted(used_d))}

    new_pool = dict(pool)
    new_pool["essential_rxns"] = {
        k: {"kind": v["kind"], "dual_id": d_map[v["dual_id"]]}
        for k, v in pool.get("essential_rxns", {}).items()
    }
    new_pool["essential_genes"] = {
        k: {"kind": v["kind"], "dual_id": d_map[v["dual_id"]]}
        for k, v in pool.get("essential_genes", {}).items()
    }
    new_pool["primal_pool"] = [compress_vec_cd(pool["primal_pool"][i]) for i in sorted(used_p)]
    new_pool["dual_pool"] = [compress_vec_cd(pool["dual_pool"][i]) for i in sorted(used_d)]

    pool_dst = dst_dir / f"{bundle_id}_pool.json.xz"
    pool_bytes = lzma.compress(json.dumps(new_pool, separators=(",", ":")).encode("utf-8"), preset=9)
    pool_dst.write_bytes(pool_bytes)
    pool_sha = hashlib.sha256(pool_bytes).hexdigest()

    total_bytes = len(pool_bytes)
    rows = []
    for out_name, c in loaded_certs:
        inc = c["incumbent"]
        for k in ("bio_primal_id", "tar_primal_id", "companion_primal_id"):
            inc[k] = p_map[inc[k]]
        for k in ("bio_dual_id", "tar_dual_id", "companion_dual_id"):
            inc[k] = d_map[inc[k]]
        gp = c["global_optimality_proof"]
        gp["mu_ceil_dual_id"] = d_map[gp["mu_ceil_dual_id"]]
        for ct in gp["cuts"]:
            if "primal_id" in ct:
                ct["primal_id"] = p_map[ct["primal_id"]]
            for k in ("dual_id", "bio_dual_id", "tar_dual_id"):
                if k in ct:
                    ct[k] = d_map[ct[k]]
        c["pool_file"] = pool_dst.name
        c["pool_sha256"] = pool_sha
        c_bytes = lzma.compress(json.dumps(c, separators=(",", ":")).encode("utf-8"), preset=9)
        (dst_dir / out_name).write_bytes(c_bytes)
        total_bytes += len(c_bytes)
        rows.append(
            {
                "file": out_name,
                "bundle_id": bundle_id,
                "model_id": pool["model_id"],
                "model_sha256": pool["model_sha256"],
                "b_min": pool["b_min"],
                "bound_overrides": pool["bound_overrides"],
                "mode": c["mode"],
                "objective_type": c["objective_type"],
                "target_rxn_id": c["target_rxn_id"],
                "knockout_budget": c["knockout_budget"],
                "knockouts": inc["knockouts"],
                "mu_star": inc["mu_star"],
                "z_star": inc["z_star"],
                "companion_type": inc["companion_type"],
                "companion_value": inc["companion_value"],
                "cuts_retained": len(gp["cuts"]),
                "rup_proof_lines": len(gp["rup_proof"]),
            }
        )

    print(
        f"[REPACK] {bundle_id}: {len(loaded_certs)} certs, primals={len(used_p)}, duals={len(used_d)}, "
        f"pool={len(pool_bytes)/1048576:.2f}MB, total={total_bytes/1048576:.2f}MB",
        flush=True,
    )
    return len(loaded_certs), total_bytes, rows


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--src-dir", type=pathlib.Path, required=True)
    ap.add_argument("--dst-dir", type=pathlib.Path, required=True)
    ap.add_argument("--bigg-dir", type=pathlib.Path, required=True)
    ap.add_argument("--mode", choices=("rc1", "full"), default="full")
    args = ap.parse_args()
    args.dst_dir.mkdir(parents=True, exist_ok=True)
    for old in args.dst_dir.glob("*.json*"):
        old.unlink()

    tot_certs = 0
    tot_bytes = 0
    all_rows: List[dict] = []
    c1, b1, r1 = repack_bundle(args.src_dir, args.dst_dir, args.bigg_dir, "e_coli_core_anaerobic")
    tot_certs += c1; tot_bytes += b1; all_rows.extend(r1)
    c2, b2, r2 = repack_bundle(args.src_dir, args.dst_dir, args.bigg_dir, "iMM904_default")
    tot_certs += c2; tot_bytes += b2; all_rows.extend(r2)

    if args.mode == "rc1":
        def keep_rc1(name: str) -> bool:
            for drop in (
                "EX_ac_e__K3",
                "EX_for_e__K3",
                "__gene__robustknock__EX_succ_e__K2",
                "__gene__robustknock__EX_ac_e__K2",
                "__gene__robustknock__EX_for_e__K2",
            ):
                if drop in name:
                    return False
            return True
        c3, b3, r3 = repack_bundle(args.src_dir, args.dst_dir, args.bigg_dir, "iJO1366_anaerobic", keep_filter=keep_rc1)
    else:
        c3, b3, r3 = repack_bundle(args.src_dir, args.dst_dir, args.bigg_dir, "iJO1366_anaerobic")
    tot_certs += c3; tot_bytes += b3; all_rows.extend(r3)

    summary_path = args.dst_dir / "summary.json"
    summary_bytes = json.dumps(
        {"num_certificates": tot_certs, "certificates": all_rows}, indent=2
    ).encode("utf-8")
    summary_path.write_bytes(summary_bytes)
    tot_bytes += len(summary_bytes)
    print(f"\nGRAND TOTAL ({args.mode}): {tot_certs} certificates, {tot_bytes/1048576:.2f} MB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
