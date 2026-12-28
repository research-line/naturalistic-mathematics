"""Deterministic verification runner for the Naturalistic Mathematics I-VI series."""

from __future__ import annotations

import hashlib
import json
import sys
from decimal import ROUND_CEILING, Context
from pathlib import Path
from typing import Any

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.verify_paper_i import run_volume_i_verification
from scripts.verify_paper_ii import run_volume_ii_verification
from scripts.verify_paper_iii import run_volume_iii_verification
from scripts.verify_paper_iv import run_volume_iv_verification
from scripts.verify_paper_v import run_volume_v_verification
from scripts.verify_paper_vi import run_volume_vi_verification

_POSITIVE_CERTIFICATE_KEYS = {
    "max_primitive_chord_product_error",
    "max_helstrom_decision_error_trunc_bound_ncut48",
    "max_helstrom_trace_norm_trunc_bound_ncut48",
    "max_helstrom_ncut48_vs_64_diff",
}
_CEIL_6SIG_CTX = Context(prec=6, rounding=ROUND_CEILING)


def _ceil_positive_6sig(val: float) -> float:
    """Conservatively round a positive error/truncation certificate upward to 6
    significant decimal digits (>= val) so small positive upper bounds are never
    clamped to 0.0 while remaining bit-identical across x86_64 and arm64."""
    if val <= 0.0:
        return 0.0
    return float(str(_CEIL_6SIG_CTX.create_decimal_from_float(val)))


def _canonicalize_cross_arch(obj: Any, key: str = "", preserve_certificates: bool = False) -> Any:
    """Canonicalize exact-zero floating-point cancellation residuals and 9-decimal
    floats after all native-precision assertions have passed, while preserving
    conservative 6-significant-digit upper bounds on positive certificate fields
    when preserve_certificates=True, guaranteeing bit-identical JSON and SHA-256
    digests across x86_64 and arm64."""
    if isinstance(obj, dict):
        return {
            k: _canonicalize_cross_arch(v, k, preserve_certificates=preserve_certificates)
            for k, v in obj.items()
        }
    if isinstance(obj, list):
        return [
            _canonicalize_cross_arch(v, key, preserve_certificates=preserve_certificates)
            for v in obj
        ]
    if isinstance(obj, float):
        if key == "cauchy_rational_bracket_width_1e20":
            return obj
        if preserve_certificates and key in _POSITIVE_CERTIFICATE_KEYS:
            return _ceil_positive_6sig(obj)
        if abs(obj) < 1e-12:
            return 0.0
        return round(obj, 9)
    return obj


def build_trilogy_summary() -> dict[str, Any]:
    raw = {
        "program": "Naturalistic Mathematics",
        "theory": "Operational Theory of Exchange Networks (with Theory of Field Transfer)",
        "release": "v1.1",
        "volumes": [
            run_volume_i_verification(),
            run_volume_ii_verification(),
            run_volume_iii_verification(),
        ],
    }
    return _canonicalize_cross_arch(raw, preserve_certificates=True)


def build_sequel_summary() -> dict[str, Any]:
    raw = {
        "program": "Naturalistic Mathematics",
        "series_part": "Volumes IV-VI (Arithmetic Clocks, Common Field Geometry, Holographic Resistance)",
        "release": "v1.0",
        "volumes": [
            run_volume_iv_verification(),
            run_volume_v_verification(),
            run_volume_vi_verification(),
        ],
    }
    return _canonicalize_cross_arch(raw)


def main() -> int:
    out_dir = REPO_ROOT / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    trilogy = build_trilogy_summary()
    trilogy_payload = (json.dumps(trilogy, indent=2, sort_keys=True) + "\n").encode("utf-8")
    trilogy_sha = hashlib.sha256(trilogy_payload).hexdigest()
    trilogy_file = out_dir / "trilogy_verification_summary.json"
    trilogy_file.write_bytes(trilogy_payload)

    sequel = build_sequel_summary()
    sequel_payload = (json.dumps(sequel, indent=2, sort_keys=True) + "\n").encode("utf-8")
    sequel_sha = hashlib.sha256(sequel_payload).hexdigest()
    sequel_file = out_dir / "sequel_verification_summary.json"
    sequel_file.write_bytes(sequel_payload)

    print(f"TRILOGY_I_III_OK sha256={trilogy_sha} path={trilogy_file}")
    print(f"SEQUEL_IV_VI_OK  sha256={sequel_sha} path={sequel_file}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
