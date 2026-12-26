"""Deterministic verification runner for the Naturalistic Mathematics I-III trilogy."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path
from typing import Any

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.verify_paper_i import run_volume_i_verification
from scripts.verify_paper_ii import run_volume_ii_verification
from scripts.verify_paper_iii import run_volume_iii_verification


def _canonicalize_cross_arch(obj: Any, key: str = "") -> Any:
    """Canonicalize sub-1e-12 floating-point cancellation residuals and 9-decimal
    floats after all native-precision assertions have passed, guaranteeing
    bit-identical JSON and SHA-256 digests across x86_64 and arm64."""
    if isinstance(obj, dict):
        return {k: _canonicalize_cross_arch(v, k) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_canonicalize_cross_arch(v, key) for v in obj]
    if isinstance(obj, float):
        if key == "cauchy_rational_bracket_width_1e20":
            return obj
        if abs(obj) < 1e-12:
            return 0.0
        return round(obj, 9)
    return obj


def build_trilogy_summary() -> dict[str, Any]:
    raw = {
        "program": "Naturalistic Mathematics",
        "theory": "Operational Theory of Exchange Networks (with Theory of Field Transfer)",
        "release": "v1.0",
        "volumes": [
            run_volume_i_verification(),
            run_volume_ii_verification(),
            run_volume_iii_verification(),
        ],
    }
    return _canonicalize_cross_arch(raw)


def main() -> int:
    summary = build_trilogy_summary()
    payload = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()
    out_dir = REPO_ROOT / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_file = out_dir / "trilogy_verification_summary.json"
    out_file.write_bytes(payload)
    print(f"VERIFICATION_OK sha256={digest} path={out_file}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
