# Exact Rational ($\mathbb{Q}$) Bilevel Metabolic Strain Design (`OptKnock` & `RobustKnock`) on Public BiGG Genome-Scale Models

**Author:** Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark ([ORCID 0009-0001-5943-3957](https://orcid.org/0009-0001-5943-3957))  
**License:** MIT (see [`LICENSE`](LICENSE); raw BiGG JSON models are **not** redistributed — see [BiGG License Hygiene](#bigg-license-hygiene))

---

## Overview

Bilevel metabolic strain-design MILPs (`OptKnock` and `RobustKnock`) on genome-scale metabolic reconstructions are notoriously ill-conditioned: stoichiometric coefficients span $10^{-6}$ to $10^{2}$ while reaction bounds reach $10^{3}\text{–}10^{6}$, and textbook KKT/strong-duality single-level reformulations introduce big-$M$ dualization constants $M \in [10^{3}, 10^{8}]$. Under standard IEEE-754 floating-point MILP tolerances ($\epsilon \sim 10^{-6}\text{–}10^{-9}$), solvers can certify `kOptimal` with strong-duality residuals $\le 10^{-17}$ on knockouts that are **suboptimal**, **spurious by $>200\times$**, or **strictly lethal** in exact arithmetic.

This release provides:

1. **A big-$M$-free exact-$\mathbb{Q}$ Logic-Based / Combinatorial Benders solver (`exact_lp.py`, `exact_benders.py`)** that pairs untrusted floating-point LP/SAT oracles (HiGHS 1.16.1, CaDiCaL 1.9.5 via PySAT `Cadical195`) with exact-$\mathbb{Q}$ rational basis inversion (FLINT/GMP), Farkas infeasibility certification, exact-$\mathbb{Q}$ stoichiometric coupling, exact Boolean GPR DNF gene-knockout semantics, and pure-RUP UNSAT proofs.
2. **70 independently verifiable exact-$\mathbb{Q}$ global optimality certificates (`certificates/`)** across three canonical UCSD BiGG reconstructions — *E. coli* core (`e_coli_core`), full genome-scale *E. coli* (`iJO1366`: 2,583 reactions, 1,805 metabolites, 1,367 genes), and genome-scale *S. cerevisiae* (`iMM904`: 1,577 reactions, 1,226 metabolites, 905 genes) — certifying **both** optimistic (`OptKnock`) and pessimistic (`RobustKnock`) global optima over all gene-associated internal reactions (reaction mode) or genes (gene mode), together with the exact companion bound for every optimal strain.
3. **A controlled floating-point big-$M$ forensic audit (`audit_bigm_artifacts.py`, `bigm_audit_results.json`)** documenting four distinct floating-point failure modes on public BiGG models, including trace-cofactor lethality leakage (`METAT` on `iJO1366`), $201\times$ ghost-knockout collapse (`AGMtex` on `iJO1366`), persistent collapse under `1e-9` tolerances (`e_coli_core`), and zero safe $M$ values across the entire tested sweep ($M \in [10^{-1}, 10^{8}]$) on yeast `iMM904`.
4. **A standalone, zero-dependency, pure-stdlib exact-$\mathbb{Q}$ certificate verifier (`verify_certificates.py`)** and **77 adversarial forgery/tamper tests (`tests/test_adversarial.py`)**, both executing under `python3 -B -O -S` with zero third-party imports, zero floating-point arithmetic in verification logic (wall-clock display timing excepted), zero `assert` soundness gates, and built-in official BiGG SHA-256 pinning.

---

## BiGG License Hygiene

Public BiGG metabolic reconstructions (`e_coli_core.json`, `iJO1366.json`, `iMM904.json`) are distributed by UCSD under the BiGG License (free for non-commercial use). **No raw BiGG JSON files are redistributed in this MIT repository.** Instead, `fetch_bigg_models.py` downloads them directly from the official UCSD BiGG endpoint and verifies their pinned reference SHA-256 digests (computed from the official UCSD BiGG HTTPS files retrieved on 2026-12-24), and `verify_certificates.py` enforces those exact official digests by default (pass `--allow-custom-models` only when verifying custom models):

| Model | Reactions | Metabolites | Genes | Reference SHA-256 (retrieved 2026-12-24 via HTTPS) |
|---|---:|---:|---:|---|
| `e_coli_core` | 95 | 72 | 137 | `7bedec10576cfe935b19218dc881f3fb14f890a1871448fc19a9b4ee15b448d8` |
| `iJO1366` | 2,583 | 1,805 | 1,367 | `9376a93f62ad430719f23e612154dd94c67e0d7c9545ed9d17a4d0c347672313` |
| `iMM904` | 1,577 | 1,226 | 905 | `1f7c573c2cf3da104fe48c49d6ae8e5a4a3472e7dc03c173c660e8bd9bb2557f` |

---

## Quick Verification (Zero Third-Party Dependencies)

```bash
# 0. Verify release file integrity
shasum -a 256 -c MANIFEST.sha256

# 1. Fetch official BiGG JSON models into a local directory outside the repo
python3 fetch_bigg_models.py --out-dir /tmp/bigg_models

# 2. Independently verify all 70 exact-Q certificates (pure Python stdlib, no floats, no asserts)
python3 -B -O -S verify_certificates.py --bigg-dir /tmp/bigg_models --certs certificates

# 3. Run all 77 adversarial forgery/tamper rejection tests
python3 -B -O -S tests/test_adversarial.py /tmp/bigg_models certificates
```

> **Note on verification speed:** Python 3.11+ is recommended (all 70 certificates verify in ~6–7 minutes on Apple Silicon under `python3 -B -O -S`; 67 of 70 certificates verify in under 5 seconds each, `iJO1366` $K=2$ succinate takes ~6 seconds, and the two full-genome `iJO1366` $K=3$ RUP proofs contain ~33,700 derived clauses each).

---

## Compact 70-Certificate Release vs. Full 75-Instance Generator

`generate_all_certificates.py` defines **75** instances across the three BiGG models. To keep this self-contained release archive compact (`< 10 MB`), `repack_compact_certs.py --mode rc1` ships **70** certificates (`8.42 MiB` across the 73 compressed `.json.xz` files, `8.47 MiB` including `summary.json`): all 30 `e_coli_core`, all 12 `iMM904`, and 28 `iJO1366` certificates. Five additional verified `iJO1366` gene-mode certificates are omitted solely for archive-size budget (together adding ~18 MB to the compressed dual pool and RUP proofs): `EX_ac_e` $K=3$ `OptKnock`, `EX_for_e` $K=3$ `OptKnock`, and `EX_ac_e`, `EX_for_e`, `EX_succ_e` $K=2$ `RobustKnock`. Running `generate_all_certificates.py` followed by `repack_compact_certs.py --mode full` reproduces all 75 certificates.

---

## Reproducing the Solver & Big-$M$ Forensic Audit

Regenerating certificates or re-running the big-$M$ audit requires the solver dependencies (`highspy`, `python-flint`, `gmpy2`, `python-sat`):

```bash
# Re-run the controlled floating-point big-M audit against exact-Q evaluation
python3 audit_bigm_artifacts.py --bigg-dir /tmp/bigg_models --out bigm_audit_results.json

# Regenerate all 75 raw .json.gz certificates and repack to compact 70-cert .json.xz (--mode full for all 75)
python3 generate_all_certificates.py --bigg-dir /tmp/bigg_models --out-dir /tmp/raw_certs
python3 repack_compact_certs.py --src-dir /tmp/raw_certs --dst-dir /tmp/compact_certs --bigg-dir /tmp/bigg_models --mode rc1
```

---

## Certificate Inventory (`certificates/summary.json`)

Every row in `certificates/summary.json` records `model_id`, `model_sha256`, `b_min`, `bound_overrides`, `mode`, `objective_type`, `target_rxn_id`, `knockout_budget`, exact reduced fractions `mu_star`, `z_star`, and `companion_value`, plus retained cut and RUP line counts.

| Model | Condition | Mode | Targets | Budgets | Objectives | Count |
|---|---|---|---|---|---|---:|
| `e_coli_core` | Anaerobic (`EX_o2_e:[0,1000]`, $b_{\min}=1/50$) | Reaction (GPR-assoc.) | Succinate, Ethanol, D-Lactate, Acetate, Formate | $K \in \{1, 2, 3\}$ | `OptKnock` & `RobustKnock` | 30 |
| `iMM904` | Default BiGG ($b_{\min}=1/50$) | Reaction & Gene | Succinate, Ethanol, Acetate | $K = 1$ | `OptKnock` & `RobustKnock` | 12 |
| `iJO1366` | Anaerobic (`EX_o2_e:[0,1000]`, $b_{\min}=1/50$) | Reaction & Gene | Succinate, Ethanol, D-Lactate, Acetate, Formate | $K = 1$ (rxn & gene), $K = 2$ (5 Opt + EtOH Rob), $K = 3$ (EtOH & D-Lac Opt) | `OptKnock` & `RobustKnock` | 28 |
| **Total** | | | | | | **70** |

---

## Scope & Limitations

- **Gene-associated reaction design space ($\mathcal{K}$):** Reaction mode restricts deletions to gene-associated internal reactions (excluding exchange/demand/sink/biomass/ATPM and GPR-less spontaneous or transport reactions: 4 on `e_coli_core` including `SUCCt3`, 127 on `iJO1366`, and 368 on `iMM904`). Direct numerical comparison with GPR-agnostic literature benchmarks requires matching $\mathcal{K}$.
- **Reaction-mode scalability at $K \ge 3$ on `iJO1366`:** Treating hundreds of linear peripheral biosynthesis reactions independently at $K \ge 3$ remains combinatorially expensive; Boolean GPR gene mode (with exact subunit equivalence and essentiality) makes $K \in \{1, 2, 3\}$ tractable on full genome-scale `iJO1366`.

---

## Repository Layout

- `fetch_bigg_models.py` — Official UCSD BiGG model downloader with SHA-256 verification.
- `exact_lp.py` — Exact-$\mathbb{Q}$ LP certifier (HiGHS basis oracle $\to$ singleton peeling $\to$ FLINT integer linear solve $\to$ exact primal/dual strong-duality & Farkas certificates).
- `exact_benders.py` — Big-$M$-free Logic-Based / Combinatorial Benders engine with exact-$\mathbb{Q}$ stoichiometric coupling, exact BiGG Boolean GPR DNF encoding, CaDiCaL 1.9.5 SAT master, and pure-RUP UNSAT proofs.
- `generate_all_certificates.py` — Batch certificate generator across `e_coli_core`, `iMM904`, and `iJO1366` (75 instances).
- `repack_compact_certs.py` — Sound backward RUP + cut trimmer and common-denominator `.json.xz` repacker (`--mode rc1` for 70-cert `< 10 MB` release, `--mode full` for all 75).
- `verify_certificates.py` — Standalone pure-stdlib exact-$\mathbb{Q}$ verifier (`python3 -B -O -S`) with built-in official BiGG SHA-256 pinning and independent Shunting-Yard GPR parser.
- `tests/test_adversarial.py` — 77 adversarial forgery and tamper tests (official digest binding, NaN/float rejection, path traversal, bounds, genuine 2-hop coupling chaining, essentiality, primal/dual perturbation, OptKnock/RobustKnock swap, cuts, RUP proofs, sparse encoding).
- `audit_bigm_artifacts.py` & `bigm_audit_results.json` — Controlled floating-point big-$M$ audit comparing HiGHS 1.16.1 against exact-$\mathbb{Q}$ ground truth.
- `certificates/` — 70 verified exact-$\mathbb{Q}$ `.json.xz` certificates, 3 shared exact-$\mathbb{Q}$ pools, and `summary.json`.
- `paper/exact_optknock.tex` & `paper/exact_optknock.pdf` — Technical manuscript and deterministic Tectonic PDF build.
- `MANIFEST.sha256` — SHA-256 integrity manifest for every file in the release.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
