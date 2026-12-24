#!/usr/bin/env python3
"""Download and SHA-256 verify official UCSD BiGG genome-scale metabolic models.

Raw BiGG JSON model files are NOT redistributed in this MIT-licensed repository;
this script retrieves them directly from the official BiGG Models database
(https://bigg.ucsd.edu/) and verifies their exact SHA-256 digests.
"""
from __future__ import annotations

import argparse
import hashlib
import pathlib
import urllib.request

BIGG_MODELS = {
    "e_coli_core": {
        "url": "https://bigg.ucsd.edu/static/models/e_coli_core.json",
        "sha256": "7bedec10576cfe935b19218dc881f3fb14f890a1871448fc19a9b4ee15b448d8",
    },
    "iJO1366": {
        "url": "https://bigg.ucsd.edu/static/models/iJO1366.json",
        "sha256": "9376a93f62ad430719f23e612154dd94c67e0d7c9545ed9d17a4d0c347672313",
    },
    "iMM904": {
        "url": "https://bigg.ucsd.edu/static/models/iMM904.json",
        "sha256": "1f7c573c2cf3da104fe48c49d6ae8e5a4a3472e7dc03c173c660e8bd9bb2557f",
    },
}


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_models(out_dir: pathlib.Path, models: list[str]) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    for name in models:
        if name not in BIGG_MODELS:
            raise SystemExit(f"Unknown model {name!r}; expected one of {sorted(BIGG_MODELS)}")
        meta = BIGG_MODELS[name]
        dst = out_dir / f"{name}.json"
        if dst.exists():
            got = sha256_file(dst)
            if got == meta["sha256"]:
                print(f"[OK] {name}: already present and SHA-256 verified ({got[:16]}...)")
                continue
            print(f"[WARN] {name}: SHA-256 mismatch ({got}); re-downloading...")
        print(f"[FETCH] {meta['url']} -> {dst}")
        urllib.request.urlretrieve(meta["url"], dst)
        got = sha256_file(dst)
        if got != meta["sha256"]:
            dst.unlink(missing_ok=True)
            raise SystemExit(
                f"SHA-256 verification failed for {name}: expected {meta['sha256']}, got {got}"
            )
        print(f"[OK] {name}: downloaded and SHA-256 verified ({got[:16]}...)")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Fetch and SHA-256 verify official BiGG JSON models.")
    ap.add_argument(
        "--out-dir",
        type=pathlib.Path,
        default=pathlib.Path("bigg_models"),
        help="Directory to store downloaded BiGG JSON files (default: ./bigg_models)",
    )
    ap.add_argument(
        "--models",
        nargs="+",
        default=list(BIGG_MODELS.keys()),
        help="Subset of models to fetch (default: all)",
    )
    args = ap.parse_args(argv)
    ensure_models(args.out_dir, args.models)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
