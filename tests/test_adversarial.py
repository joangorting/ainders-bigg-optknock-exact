#!/usr/bin/env python3
"""Adversarial forgery & tamper test suite (77 attacks) for verify_certificates.py.

Runs completely standalone under `python3 -B -O -S` (pure Python stdlib, zero
third-party packages). Every single forged or tampered certificate MUST be
rejected with VerificationError.
"""
from __future__ import annotations

import copy
import gzip
import lzma
import hashlib
import json
import pathlib
import sys
import tempfile
from fractions import Fraction

# Import verifier directly from parent directory (pure stdlib only!)
RELEASE_DIR = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(RELEASE_DIR))
import verify_certificates as vc  # noqa: E402


def write_gz_raw(path: pathlib.Path, raw_bytes: bytes) -> str:
    with path.open("wb") as rf:
        with gzip.GzipFile(filename="", mode="wb", fileobj=rf, mtime=0) as gz:
            gz.write(raw_bytes)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_gz_json(path: pathlib.Path, obj: dict) -> str:
    raw = json.dumps(obj, separators=(",", ":")).encode("utf-8")
    return write_gz_raw(path, raw)


def load_gz_json(path: pathlib.Path) -> dict:
    opener = lzma.open if path.name.endswith(".xz") else gzip.open
    with opener(path, "rt", encoding="utf-8") as f:
        return json.load(f)


def perturb_sparse_vec(sp: list, delta: str = "1/1000000000000") -> list:
    sp2 = copy.deepcopy(sp)
    if len(sp2) == 2 and isinstance(sp2[0], str) and isinstance(sp2[1], list):
        den_s, items = sp2
        if den_s != "0" and items:
            items[0][1] = str(int(items[0][1]) + 1)
            return sp2
        elif items:
            q = Fraction(items[0][1]) + Fraction(delta)
            items[0][1] = f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)
            return sp2
        return ["1", [[0, "1"]]]
    if sp2:
        q = Fraction(sp2[0][1]) + Fraction(delta)
        sp2[0][1] = f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)
    else:
        sp2.append([0, delta])
    return sp2


def run_suite(bigg_dir: pathlib.Path, certs_dir: pathlib.Path) -> int:
    # Pick canonical verified baseline certs (reaction OptKnock, reaction RobustKnock, gene OptKnock, gene RobustKnock)
    ext = ".json.xz" if (certs_dir / "e_coli_core_anaerobic_pool.json.xz").exists() else ".json.gz"
    core_pool_src = certs_dir / f"e_coli_core_anaerobic_pool{ext}"
    core_opt_src = certs_dir / f"e_coli_core_anaerobic__reaction__optknock__EX_succ_e__K1{ext}"
    core_opt2_src = certs_dir / f"e_coli_core_anaerobic__reaction__optknock__EX_succ_e__K2{ext}"
    core_rob_src = certs_dir / f"e_coli_core_anaerobic__reaction__robustknock__EX_succ_e__K1{ext}"
    ijo_pool_src = certs_dir / f"iJO1366_anaerobic_pool{ext}"
    ijo_gene_opt_src = certs_dir / f"iJO1366_anaerobic__gene__optknock__EX_etoh_e__K1{ext}"
    ijo_gene_rob_src = certs_dir / f"iJO1366_anaerobic__gene__robustknock__EX_etoh_e__K1{ext}"

    for p in (core_pool_src, core_opt_src, core_opt2_src, core_rob_src, ijo_pool_src, ijo_gene_opt_src, ijo_gene_rob_src):
        if not p.exists():
            print(f"ERROR: baseline cert missing: {p}", file=sys.stderr)
            return 1

    # Verify all 5 baselines PASS unmodified first!
    pool_cache = {}
    for p in (core_opt_src, core_opt2_src, core_rob_src, ijo_gene_opt_src, ijo_gene_rob_src):
        vc.verify_instance_cert(p, pool_cache, bigg_dir)
    print("[BASELINE] All 5 reference certificates passed cleanly.")

    core_pool_base = load_gz_json(core_pool_src)
    core_opt_base = load_gz_json(core_opt_src)
    core_opt2_base = load_gz_json(core_opt2_src)
    core_rob_base = load_gz_json(core_rob_src)
    ijo_pool_base = load_gz_json(ijo_pool_src)
    ijo_gene_opt_base = load_gz_json(ijo_gene_opt_src)
    ijo_gene_rob_base = load_gz_json(ijo_gene_rob_src)

    passed = 0
    failed_tests = []

    def expect_reject(
        name: str,
        cert_obj: dict,
        pool_obj: dict,
        *,
        raw_cert_bytes: bytes | None = None,
        raw_pool_bytes: bytes | None = None,
        restamp_pool_sha: bool = True,
        override_bigg_dir: pathlib.Path | None = None,
        require_substr: str | None = None,
    ) -> None:
        nonlocal passed
        with tempfile.TemporaryDirectory() as td:
            tdp = pathlib.Path(td)
            pool_name = "test_pool.json.gz"
            pool_p = tdp / pool_name
            if raw_pool_bytes is not None:
                psha = write_gz_raw(pool_p, raw_pool_bytes)
            else:
                psha = write_gz_json(pool_p, pool_obj)
            cert_copy = copy.deepcopy(cert_obj)
            if restamp_pool_sha:
                cert_copy["pool_file"] = pool_name
                cert_copy["pool_sha256"] = psha
            cert_p = tdp / "test_cert.json.gz"
            if raw_cert_bytes is not None:
                write_gz_raw(cert_p, raw_cert_bytes)
            else:
                write_gz_json(cert_p, cert_copy)
            try:
                vc.verify_instance_cert(cert_p, {}, override_bigg_dir or bigg_dir)
            except vc.VerificationError as exc:
                if require_substr is not None and require_substr not in str(exc):
                    failed_tests.append((name, f"Rejected for wrong reason (missing {require_substr!r}): {exc}"))
                    return
                passed += 1
                return
            except Exception as exc:
                failed_tests.append((name, f"Raised unexpected {type(exc).__name__}: {exc}"))
                return
            failed_tests.append((name, "ACCEPTED FORGED CERTIFICATE!"))

    # --- Category A: Model, Schema & Integrity Forgeries (14) ---
    c = copy.deepcopy(core_opt_base); c["model_sha256"] = "0" * 64
    expect_reject("A01_tampered_model_sha256", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["pool_sha256"] = "f" * 64; c["pool_file"] = "test_pool.json.gz"
    expect_reject("A02_tampered_pool_sha256", c, core_pool_base, restamp_pool_sha=False)

    c = copy.deepcopy(core_opt_base); c["pool_file"] = "../escape_pool.json.gz"
    expect_reject("A03_path_traversal_pool_file", c, core_pool_base, restamp_pool_sha=False)

    c = copy.deepcopy(core_opt_base); c["pool_file"] = "nonexistent_pool.json.gz"
    expect_reject("A04_missing_pool_file", c, core_pool_base, restamp_pool_sha=False)

    c = copy.deepcopy(core_opt_base); c["schema_version"] = "exact-optknock-cert-v99"
    expect_reject("A05_bad_cert_schema", c, core_pool_base)

    p = copy.deepcopy(core_pool_base); p["schema_version"] = "evil-pool-v0"
    expect_reject("A06_bad_pool_schema", core_opt_base, p)

    c = copy.deepcopy(core_opt_base); c["pool_file"] = "test_pool.json.gz"
    with tempfile.TemporaryDirectory() as td:
        psha = write_gz_json(pathlib.Path(td) / "p.gz", core_pool_base)
    c["pool_sha256"] = psha
    raw_c = json.dumps(c, separators=(",", ":")).replace('"b_min":"1/50"', '"b_min":0.02').encode()
    expect_reject("A07_float_injected_in_cert", c, core_pool_base, raw_cert_bytes=raw_c, restamp_pool_sha=False)

    raw_p = json.dumps(core_pool_base, separators=(",", ":")).replace('"b_min":"1/50"', '"b_min":0.02').encode()
    expect_reject("A08_float_injected_in_pool", core_opt_base, core_pool_base, raw_pool_bytes=raw_p)

    c = copy.deepcopy(core_opt_base); c["b_min"] = "1/100"
    expect_reject("A09_mismatched_b_min", c, core_pool_base)

    p = copy.deepcopy(core_pool_base); p["b_min"] = "0"
    c = copy.deepcopy(core_opt_base); c["b_min"] = "0"
    expect_reject("A10_zero_b_min", c, p)

    # A11: Modified BiGG JSON with re-stamped model_sha256 and pool_sha256 must fail official digest binding
    with tempfile.TemporaryDirectory() as td_m:
        td_mp = pathlib.Path(td_m)
        raw_m = json.loads((bigg_dir / "e_coli_core.json").read_text(encoding="utf-8"))
        for rx in raw_m["reactions"]:
            if rx["id"] == "PFK":
                rx["upper_bound"] = 1000000
        mod_path = td_mp / "e_coli_core.json"
        mod_bytes = json.dumps(raw_m).encode("utf-8")
        mod_path.write_bytes(mod_bytes)
        mod_sha = vc.sha256_file(mod_path)
        p11 = copy.deepcopy(core_pool_base); p11["model_sha256"] = mod_sha
        c11 = copy.deepcopy(core_opt_base); c11["model_sha256"] = mod_sha
        expect_reject(
            "A11_forged_custom_bigg_model_restamped_sha",
            c11,
            p11,
            override_bigg_dir=td_mp,
            require_substr="official UCSD BiGG digest",
        )

    # A12: Non-finite JSON constant (NaN) must be rejected by parse_constant
    raw_nan = json.dumps(core_opt_base, separators=(",", ":")).replace('"b_min":"1/50"', '"b_min":NaN').encode()
    expect_reject("A12_nan_constant_in_cert", core_opt_base, core_pool_base, raw_cert_bytes=raw_nan, restamp_pool_sha=False, require_substr="Non-finite constant")

    # A13: pool_file=".." must raise VerificationError (not IsADirectoryError)
    c13 = copy.deepcopy(core_opt_base); c13["pool_file"] = ".."
    expect_reject("A13_dotdot_pool_file", c13, core_pool_base, restamp_pool_sha=False, require_substr="Invalid pool_file")

    # A14: Path traversal via pool["model_id"] must be rejected EVEN when allow_custom_models=True
    with tempfile.TemporaryDirectory() as td14:
        td14p = pathlib.Path(td14)
        p14 = copy.deepcopy(core_pool_base)
        p14["model_id"] = str((bigg_dir / "e_coli_core").resolve())
        c14 = copy.deepcopy(core_opt_base)
        c14["model_id"] = p14["model_id"]
        pool_p14 = td14p / "test_pool.json.gz"
        psha14 = write_gz_json(pool_p14, p14)
        c14["pool_file"] = "test_pool.json.gz"
        c14["pool_sha256"] = psha14
        cert_p14 = td14p / "test_cert.json.gz"
        write_gz_json(cert_p14, c14)
        try:
            vc.verify_instance_cert(cert_p14, {}, td14p, allow_custom_models=True)
            failed_tests.append(("A14_path_traversal_model_id_custom_mode", "ACCEPTED PATH-TRAVERSAL model_id!"))
        except vc.VerificationError as exc:
            if "Invalid model_id" in str(exc):
                passed += 1
            else:
                failed_tests.append(("A14_path_traversal_model_id_custom_mode", f"Wrong reason: {exc}"))

    # --- Category B: Bounds & Metadata Forgeries (7) ---
    p = copy.deepcopy(core_pool_base); p["bound_overrides"] = {"EX_o2_e": ["1000", "0"]}
    c = copy.deepcopy(core_opt_base); c["bound_overrides"] = {"EX_o2_e": ["1000", "0"]}
    expect_reject("B01_swapped_override_lb_gt_ub", c, p)

    p = copy.deepcopy(core_pool_base); p["bound_overrides"] = {"EX_fake_e": ["0", "100"]}
    c = copy.deepcopy(core_opt_base); c["bound_overrides"] = {"EX_fake_e": ["0", "100"]}
    expect_reject("B02_unknown_rxn_override", c, p)

    c = copy.deepcopy(core_opt_base); c["bound_overrides"] = {}
    expect_reject("B03_mismatched_bound_overrides", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["biomass_rxn_id"] = "EX_succ_e"
    expect_reject("B04_wrong_biomass_rxn_id", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["target_rxn_id"] = "EX_nonexistent_e"
    expect_reject("B05_unknown_target_rxn_id", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["mode"] = "pathway"
    expect_reject("B06_invalid_mode", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["knockout_budget"] = True
    expect_reject("B07_bool_knockout_budget", c, core_pool_base)

    # --- Category C: Stoichiometric Coupling & Essentiality Forgeries (10) ---
    ckey = next(iter(core_pool_base["reaction_coupling"]))
    p = copy.deepcopy(core_pool_base)
    q_old = Fraction(p["reaction_coupling"][ckey]["alpha"])
    q_new = q_old + Fraction(1, 1000000)
    p["reaction_coupling"][ckey]["alpha"] = f"{q_new.numerator}/{q_new.denominator}"
    expect_reject("C01_mutated_coupling_alpha", core_opt_base, p)

    p = copy.deepcopy(core_pool_base); p["reaction_coupling"][ckey]["alpha"] = "0"
    expect_reject("C02_zero_coupling_alpha", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    p["reaction_coupling"][ckey]["w"] = perturb_sparse_vec(p["reaction_coupling"][ckey]["w"])
    expect_reject("C03_mutated_coupling_witness_w", core_opt_base, p)

    # C04: Genuine exact-Q 2-hop witness (GND -> G6PDH2r -> PGL) so witness equality passes and anti-chaining fires!
    p = copy.deepcopy(core_pool_base)
    e_g6p = p["reaction_coupling"]["G6PDH2r"]
    e_gnd = p["reaction_coupling"]["GND"]
    a_g6p = vc.parse_exact_fraction(e_g6p["alpha"], "c04")
    a_gnd = vc.parse_exact_fraction(e_gnd["alpha"], "c04")
    ratio = a_gnd / a_g6p
    w_g6p = {int(i): vc.parse_exact_fraction(q, "w") for i, q in e_g6p["w"]}
    w_gnd = {int(i): vc.parse_exact_fraction(q, "w") for i, q in e_gnd["w"]}
    w_chain = {}
    for i in set(w_gnd) | set(w_g6p):
        val = w_gnd.get(i, vc.Fraction(0)) - ratio * w_g6p.get(i, vc.Fraction(0))
        if val != 0:
            w_chain[i] = val
    p["reaction_coupling"]["GND"] = {
        "rep": "G6PDH2r",
        "alpha": str(ratio),
        "w": [[i, str(v)] for i, v in sorted(w_chain.items())],
    }
    expect_reject("C04_chained_reaction_coupling", core_opt_base, p, require_substr="Chained reaction coupling")

    p = copy.deepcopy(core_pool_base)
    p["reaction_coupling"]["EX_succ_e"] = {"rep": "PYK", "alpha": "1", "w": []}
    expect_reject("C05_non_knockable_in_coupling", core_opt_base, p)

    ekey_farkas = next(k for k, v in core_pool_base["essential_rxns"].items() if v["kind"] == "farkas")
    p = copy.deepcopy(core_pool_base)
    did_f = p["essential_rxns"][ekey_farkas]["dual_id"]
    p["dual_pool"][did_f] = []  # U(0; c=0) == 0, NOT < 0!
    expect_reject("C06_forged_essential_rxn_farkas_dual", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    p["essential_rxns"]["PYK"] = {"kind": "sub_bmin", "dual_id": p["essential_rxns"][ekey_farkas]["dual_id"]}
    expect_reject("C07_non_essential_rxn_claimed_essential", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    p["essential_rxns"][ekey_farkas]["kind"] = "magic_oracle"
    expect_reject("C08_unknown_essential_rxn_kind", core_opt_base, p)

    eg_key = next(iter(ijo_pool_base["essential_genes"]))
    p = copy.deepcopy(ijo_pool_base)
    did_g = p["essential_genes"][eg_key]["dual_id"]
    p["dual_pool"][did_g] = []
    expect_reject("C09_forged_essential_gene_dual", ijo_gene_opt_base, p)

    p = copy.deepcopy(ijo_pool_base)
    p["essential_genes"]["b3732"] = dict(p["essential_genes"][eg_key])  # b3732 is non-canonical subunit of b3731!
    expect_reject("C10_non_canonical_essential_gene", ijo_gene_opt_base, p)

    # --- Category D: Incumbent Primal/Dual & Optimistic-vs-Pessimistic Forgeries (14) ---
    c = copy.deepcopy(core_opt_base); c["incumbent"]["knockouts"] = ["ALCD2x", "PYK"]
    expect_reject("D01_incumbent_exceeds_budget", c, core_pool_base)

    c = copy.deepcopy(core_opt2_base); c["incumbent"]["knockouts"] = ["PYK", "PYK"]
    expect_reject("D02_duplicate_incumbent_ko", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["incumbent"]["knockouts"] = ["EX_glc__D_e"]
    expect_reject("D03_non_knockable_incumbent_rxn", c, core_pool_base)

    c = copy.deepcopy(ijo_gene_opt_base); c["incumbent"]["knockouts"] = ["b9999_fake"]
    expect_reject("D04_unknown_incumbent_gene", c, ijo_pool_base)

    c = copy.deepcopy(core_opt_base); c["incumbent"]["mu_star"] = "1/100"
    expect_reject("D05_incumbent_below_b_min", c, core_pool_base)

    p = copy.deepcopy(core_pool_base)
    pid_b = core_opt_base["incumbent"]["bio_primal_id"]
    vec_orig = p["primal_pool"][pid_b]
    if len(vec_orig) == 2 and isinstance(vec_orig[0], str) and isinstance(vec_orig[1], list) and vec_orig[0] != "0":
        den_o = int(vec_orig[0])
        items_q = [[idx, vc.Fraction(int(ns), den_o)] for idx, ns in vec_orig[1]]
    else:
        raw_items = vec_orig[1] if (len(vec_orig) == 2 and isinstance(vec_orig[0], str) and isinstance(vec_orig[1], list)) else vec_orig
        items_q = [[idx, vc.Fraction(qs)] for idx, qs in raw_items]
    items_q[0][1] += vc.Fraction(1, 10**12)
    p["primal_pool"][pid_b] = ["0", [[idx, str(q)] for idx, q in items_q]]
    expect_reject("D06_incumbent_bio_primal_sv_perturbed_1e-12", core_opt_base, p, require_substr="Sv=0")

    def append_sparse_entry(vec, entry):
        if len(vec) == 2 and isinstance(vec[0], str) and isinstance(vec[1], list):
            vec[1].append(entry)
        else:
            vec.append(entry)

    p = copy.deepcopy(core_pool_base)
    with open(bigg_dir / "e_coli_core.json") as f:
        r_ids_core = [r["id"] for r in json.load(f)["reactions"]]
    pyk_idx = r_ids_core.index("PYK")
    append_sparse_entry(p["primal_pool"][pid_b], [pyk_idx, "1"])
    expect_reject("D07_incumbent_primal_violates_knockout", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    did_b = core_opt_base["incumbent"]["bio_dual_id"]
    p["dual_pool"][did_b] = perturb_sparse_vec(p["dual_pool"][did_b], "1/100")
    expect_reject("D08_incumbent_bio_dual_tampered", core_opt_base, p)

    c = copy.deepcopy(core_opt_base)
    q_z = Fraction(c["incumbent"]["z_star"]) + Fraction(1, 1000)
    c["incumbent"]["z_star"] = f"{q_z.numerator}/{q_z.denominator}"
    expect_reject("D09_incumbent_z_star_inflated", c, core_pool_base)

    p = copy.deepcopy(core_pool_base)
    did_t = core_opt_base["incumbent"]["tar_dual_id"]
    p["dual_pool"][did_t] = perturb_sparse_vec(p["dual_pool"][did_t], "1/10")
    expect_reject("D10_incumbent_tar_dual_tampered", core_opt_base, p)

    # D11: Fake optimistic-as-pessimistic swap! Claim PYK's OptKnock flux (6.968) as RobustKnock!
    c = copy.deepcopy(core_rob_base)
    c["incumbent"]["knockouts"] = core_opt_base["incumbent"]["knockouts"]
    c["incumbent"]["mu_star"] = core_opt_base["incumbent"]["mu_star"]
    c["incumbent"]["z_star"] = core_opt_base["incumbent"]["z_star"]
    c["incumbent"]["bio_primal_id"] = core_opt_base["incumbent"]["bio_primal_id"]
    c["incumbent"]["bio_dual_id"] = core_opt_base["incumbent"]["bio_dual_id"]
    c["incumbent"]["tar_primal_id"] = core_opt_base["incumbent"]["tar_primal_id"]
    c["incumbent"]["tar_dual_id"] = core_opt_base["incumbent"]["tar_dual_id"]
    expect_reject("D11_fake_optimistic_as_pessimistic_swap", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["incumbent"]["companion_value"] = "999"
    expect_reject("D12_forged_companion_value", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["incumbent"]["companion_type"] = "optknock"
    expect_reject("D13_wrong_companion_type", c, core_pool_base)

    p = copy.deepcopy(core_pool_base)
    did_c = core_opt_base["incumbent"]["companion_dual_id"]
    p["dual_pool"][did_c] = perturb_sparse_vec(p["dual_pool"][did_c], "1")
    expect_reject("D14_tampered_companion_dual", core_opt_base, p)

    # --- Category E: Domain Coverage, Global Ceiling & Tseitin Forgeries (8) ---
    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["active_vars"] = c["global_optimality_proof"]["active_vars"][:-1]
    expect_reject("E01_omitted_active_reaction", c, core_pool_base)

    c = copy.deepcopy(ijo_gene_opt_base)
    c["global_optimality_proof"]["active_vars"] = c["global_optimality_proof"]["active_vars"][:-1]
    expect_reject("E02_omitted_active_gene", c, ijo_pool_base)

    c = copy.deepcopy(core_opt_base)
    av = c["global_optimality_proof"]["active_vars"]
    c["global_optimality_proof"]["active_vars"] = av + [av[0]]
    expect_reject("E03_duplicate_active_var", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    mc = Fraction(c["global_optimality_proof"]["mu_ceil"]) - Fraction(1, 1000000)
    c["global_optimality_proof"]["mu_ceil"] = f"{mc.numerator}/{mc.denominator}"
    expect_reject("E04_lowered_mu_ceil_below_dual", c, core_pool_base)

    p = copy.deepcopy(core_pool_base)
    did_mc = core_opt_base["global_optimality_proof"]["mu_ceil_dual_id"]
    p["dual_pool"][did_mc] = []  # U(0) = 1000 >> mu_ceil!
    expect_reject("E05_forged_mu_ceil_dual", core_opt_base, p)

    c = copy.deepcopy(core_opt_base); c["global_optimality_proof"]["card_encoding"] = "totalizer"
    expect_reject("E06_bad_card_encoding", c, core_pool_base)

    c = copy.deepcopy(core_opt_base); c["global_optimality_proof"]["tseitin_rxns"] = [[9999, "PYK"]]
    expect_reject("E07_tseitin_in_reaction_mode", c, core_pool_base)

    c = copy.deepcopy(ijo_gene_opt_base)
    if c["global_optimality_proof"]["tseitin_rxns"]:
        c["global_optimality_proof"]["tseitin_rxns"][0][0] = 1  # <= card_top_var!
    else:
        c["global_optimality_proof"]["tseitin_rxns"] = [[1, "PFK"]]
    expect_reject("E08_tseitin_var_collides_with_card", c, ijo_pool_base)

    # --- Category F: Benders Cut Forgeries (11) ---
    sup_idx = next(i for i, ct in enumerate(core_opt_base["global_optimality_proof"]["cuts"]) if ct["type"] == "super_ceiling")
    c = copy.deepcopy(core_opt_base)
    # Replace super_ceiling primal with incumbent bio_primal (whose biomass <= mu_ceil!)
    c["global_optimality_proof"]["cuts"][sup_idx]["primal_id"] = core_opt_base["incumbent"]["bio_primal_id"]
    expect_reject("F01_super_ceiling_primal_not_strictly_above_mu_ceil", c, core_pool_base)

    p = copy.deepcopy(core_pool_base)
    spid = core_opt_base["global_optimality_proof"]["cuts"][sup_idx]["primal_id"]
    p["primal_pool"][spid] = perturb_sparse_vec(p["primal_pool"][spid])
    expect_reject("F02_super_ceiling_primal_violates_sv0", core_opt_base, p)

    leth_idx = next(i for i, ct in enumerate(core_opt2_base["global_optimality_proof"]["cuts"]) if ct["type"] == "lethal")
    c = copy.deepcopy(core_opt2_base)
    p = copy.deepcopy(core_pool_base)
    ldid = c["global_optimality_proof"]["cuts"][leth_idx]["dual_id"]
    p["dual_pool"][ldid] = []
    expect_reject("F03_forged_lethal_cut_dual", c, p)

    c = copy.deepcopy(core_opt2_base)
    c["global_optimality_proof"]["cuts"][leth_idx]["kind"] = "bogus"
    expect_reject("F04_invalid_lethal_cut_kind", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["cuts"].append({
        "type": "hpr_bound", "knockouts": ["PYK"], "dual_id": core_opt_base["incumbent"]["bio_dual_id"]
    })
    expect_reject("F05_forged_hpr_bound_cut", c, core_pool_base)

    # Cross-objective cut injection!
    cand_opt_cut = next(ct for ct in core_opt_base["global_optimality_proof"]["cuts"] if ct["type"] == "candidate_opt")
    c = copy.deepcopy(core_rob_base)
    c["global_optimality_proof"]["cuts"].append(copy.deepcopy(cand_opt_cut))
    expect_reject("F06_candidate_opt_injected_in_robustknock", c, core_pool_base)

    cand_rob_cut = next(ct for ct in core_rob_base["global_optimality_proof"]["cuts"] if ct["type"] == "candidate_rob")
    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["cuts"].append(copy.deepcopy(cand_rob_cut))
    expect_reject("F07_candidate_rob_injected_in_optknock", c, core_pool_base)

    cand_idx = next(i for i, ct in enumerate(core_opt_base["global_optimality_proof"]["cuts"]) if ct["type"] == "candidate_opt")
    p = copy.deepcopy(core_pool_base)
    tdid = core_opt_base["global_optimality_proof"]["cuts"][cand_idx]["tar_dual_id"]
    p["dual_pool"][tdid] = []  # U(0) = 1000 > z_star!
    expect_reject("F08_candidate_opt_tar_dual_exceeds_z_star", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    bdid = core_opt_base["global_optimality_proof"]["cuts"][cand_idx]["bio_dual_id"]
    p["dual_pool"][bdid] = []
    expect_reject("F09_candidate_opt_bio_dual_tampered", core_opt_base, p)

    rob_cand_idx = next(i for i, ct in enumerate(core_rob_base["global_optimality_proof"]["cuts"]) if ct["type"] == "candidate_rob")
    c = copy.deepcopy(core_rob_base)
    # Give candidate_rob cut an OptKnock primal whose target > z_star_rob!
    c["global_optimality_proof"]["cuts"][rob_cand_idx]["primal_id"] = core_opt_base["incumbent"]["tar_primal_id"]
    expect_reject("F10_candidate_rob_primal_exceeds_z_star", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["cuts"].append({"type": "oracle_trust_me"})
    expect_reject("F11_unknown_cut_type", c, core_pool_base)

    # --- Category G: RUP Proof & Sparse Encoding Forgeries (13) ---
    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["cuts"] = c["global_optimality_proof"]["cuts"][:-1]
    expect_reject("G01_dropped_benders_cut_makes_cnf_sat", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["rup_proof"] = ["1 0", "0"]
    expect_reject("G02_forged_non_rup_unit_step", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["rup_proof"] = c["global_optimality_proof"]["rup_proof"][:-1]
    expect_reject("G03_truncated_rup_missing_empty_clause", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["rup_proof"] = []
    expect_reject("G04_empty_rup_proof", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["rup_proof"] = ["1 -1 0", "0"]
    expect_reject("G05_tautological_clause_in_rup", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["rup_proof"] = ["1 2"]
    expect_reject("G06_missing_terminating_zero_in_rup", c, core_pool_base)

    c = copy.deepcopy(core_opt_base)
    c["global_optimality_proof"]["cuts"] = []
    expect_reject("G07_empty_cuts_list", c, core_pool_base)

    p = copy.deepcopy(core_pool_base)
    pid_b = core_opt_base["incumbent"]["bio_primal_id"]
    vec_b = p["primal_pool"][pid_b]
    first_item = vec_b[1][0] if (len(vec_b) == 2 and isinstance(vec_b[0], str)) else vec_b[0]
    append_sparse_entry(vec_b, copy.deepcopy(first_item))
    expect_reject("G08_duplicate_sparse_primal_index", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    append_sparse_entry(p["primal_pool"][pid_b], [999999, "1"])
    expect_reject("G09_out_of_range_sparse_primal_index", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    append_sparse_entry(p["dual_pool"][core_opt_base["incumbent"]["bio_dual_id"]], [True, "1"])
    expect_reject("G10_bool_index_in_sparse_dual", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    p["primal_pool"][pid_b] = ["-5", [[0, "1"]]]
    expect_reject("G11_negative_common_denominator", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    p["primal_pool"][pid_b] = ["10", [[0, "1/2"]]]
    expect_reject("G12_fraction_numerator_in_cd_format", core_opt_base, p)

    p = copy.deepcopy(core_pool_base)
    vec_u = copy.deepcopy(p["primal_pool"][pid_b])
    if len(vec_u) == 2 and isinstance(vec_u[0], str) and isinstance(vec_u[1], list) and vec_u[0] != "0":
        vec_u[1][0][1] = vec_u[1][0][1][0] + "_" + vec_u[1][0][1][1:] if len(vec_u[1][0][1]) > 1 else "1_0"
    else:
        vec_u = ["1_0", [[0, "1"]]]
    p["primal_pool"][pid_b] = vec_u
    expect_reject("G13_underscore_in_sparse_cd_numerator", core_opt_base, p, require_substr="Invalid")

    total = passed + len(failed_tests)
    print(f"\nADVERSARIAL TEST RESULT: {passed}/{total} FORGERIES REJECTED!")
    if failed_tests:
        for name, msg in failed_tests:
            print(f"  [FAIL] {name}: {msg}", file=sys.stderr)
        return 1
    return 0


def main() -> int:
    if len(sys.argv) != 3:
        print("Usage: test_adversarial.py <bigg_dir> <certs_dir>", file=sys.stderr)
        return 2
    return run_suite(pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]))


if __name__ == "__main__":
    raise SystemExit(main())
