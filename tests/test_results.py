"""Pytest verification suite for Naturalistic Mathematics I-VI companion repository."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from scripts.run_all_verifications import build_sequel_summary, build_trilogy_summary

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE_TRILOGY_SHA = REPO_ROOT / "tests" / "fixtures" / "trilogy_verification_summary.sha256"
FIXTURE_SEQUEL_SHA = REPO_ROOT / "tests" / "fixtures" / "sequel_verification_summary.sha256"
TRILOGY_SUMMARY_JSON = REPO_ROOT / "results" / "trilogy_verification_summary.json"
SEQUEL_SUMMARY_JSON = REPO_ROOT / "results" / "sequel_verification_summary.json"
FROZEN_MAC_SUITE = REPO_ROOT / "scripts" / "mac_sequel_suite.py"
FROZEN_MAC_RESULTS = REPO_ROOT / "results" / "sequel_iv_vi_results.json"
LEAN_MANIFEST = REPO_ROOT / "lean" / "VERIFICATION_MANIFEST.json"


def test_deterministic_trilogy_summary_matches_sha256_fixture() -> None:
    summary = build_trilogy_summary()
    payload = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()
    expected = FIXTURE_TRILOGY_SHA.read_text(encoding="utf-8").strip().split()[0]
    assert digest == expected, f"Trilogy SHA-256 mismatch: {digest} != {expected}"
    assert TRILOGY_SUMMARY_JSON.is_file(), f"Missing checked-in {TRILOGY_SUMMARY_JSON}"
    disk_digest = hashlib.sha256(TRILOGY_SUMMARY_JSON.read_bytes()).hexdigest()
    assert disk_digest == expected, (
        f"Checked-in trilogy JSON SHA-256 mismatch: {disk_digest} != {expected}"
    )


def test_deterministic_sequel_summary_and_frozen_arm64_hashes() -> None:
    summary = build_sequel_summary()
    payload = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()
    expected = FIXTURE_SEQUEL_SHA.read_text(encoding="utf-8").strip().split()[0]
    assert digest == expected, f"Sequel SHA-256 mismatch: {digest} != {expected}"
    assert SEQUEL_SUMMARY_JSON.is_file(), f"Missing checked-in {SEQUEL_SUMMARY_JSON}"
    disk_digest = hashlib.sha256(SEQUEL_SUMMARY_JSON.read_bytes()).hexdigest()
    assert disk_digest == expected, (
        f"Checked-in sequel JSON SHA-256 mismatch: {disk_digest} != {expected}"
    )

    suite_sha = hashlib.sha256(FROZEN_MAC_SUITE.read_bytes()).hexdigest()
    results_sha = hashlib.sha256(FROZEN_MAC_RESULTS.read_bytes()).hexdigest()
    assert suite_sha == "069542b976cc8e9fd577b95dd4a51a0aa7b1364731e6620279b94b81ad6397d4"
    assert results_sha == "bba1c0e32f0802e69db608a4d8b385eeb0ad7835def69003df9b7a7d6a3a255a"


def test_lean_specs_and_proofs_match_frozen_hashes_and_hygiene() -> None:
    manifest = json.loads(LEAN_MANIFEST.read_text(encoding="utf-8"))
    assert manifest["lean_toolchain"] == "leanprover/lean4:v4.36.0"
    assert manifest["mathlib_commit"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    assert len(manifest["packages"]) == 6
    assert len(manifest["theorems"]) == 21

    sorry_pat = re.compile(r"\b(sorry|admit|sorryAx|ofReduceBool|trustCompiler)\b")
    axiom_pat = re.compile(r"^\s*axiom\b", re.MULTILINE)

    for pkg in manifest["packages"]:
        spec_file = REPO_ROOT / pkg["spec_relpath"]
        proof_file = REPO_ROOT / pkg["proof_relpath"]
        assert hashlib.sha256(spec_file.read_bytes()).hexdigest() == pkg["spec_sha256"]
        assert hashlib.sha256(proof_file.read_bytes()).hexdigest() == pkg["proof_sha256"]

        proof_text = proof_file.read_text(encoding="utf-8")
        assert not sorry_pat.search(proof_text), f"Forbidden token in {proof_file}"
        assert not axiom_pat.search(proof_text), f"Custom axiom in {proof_file}"
        assert not axiom_pat.search(spec_file.read_text(encoding="utf-8"))


def test_curated_proof_sheets_and_privacy_hygiene() -> None:
    notes_dir = REPO_ROOT / "supplementary" / "proof-notes"
    sheets = sorted(p for p in notes_dir.glob("PS-*.md"))
    assert len(sheets) == 12
    for sheet in sheets:
        sheet_head = sheet.read_text(encoding="utf-8").splitlines()[:6]
        assert any("**Author:** LG" in ln for ln in sheet_head), f"P-007 LG author header missing in {sheet}"

    tailscale_ip_pat = re.compile(r"\b100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3}\b")
    forbidden_filenames = (
        "BEWEISNOTIZ",
        "GLOSSAR",
        "NO-GO-REGISTER",
        "AEQUIVALENZ-REGISTER",
    )
    forbidden_privacy_tokens = [
        "/Volumes/MODELLE",
        ".venvs/",
        "OneDrive",
        "ASUS-GEI",
        "WORKSTATION-LG",
        "Bernau im Schwarzwald",
        "mailto:",
    ]
    forbidden_non_lean_tokens = [
        "BEWEISNOTIZ",
        "GLOSSAR.md",
        "NO-GO-REGISTER",
        "AEQUIVALENZ-REGISTER",
        "_proof-notes",
    ]
    for path in REPO_ROOT.rglob("*"):
        if ".git" in path.parts or "__pycache__" in path.parts:
            continue
        assert "_proof-notes" not in path.parts, f"Forbidden _proof-notes directory at {path}"
        if not path.is_file():
            continue
        assert not path.name.startswith(forbidden_filenames), f"Forbidden internal register file {path}"
        if path.name in {"test_results.py", ".gitignore", "LOCK.txt"} or path.name.startswith("LOCK."):
            continue
        if ".pytest_cache" in path.parts or ".ruff_cache" in path.parts:
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        for tok in forbidden_privacy_tokens:
            assert tok not in text, f"Forbidden private/host string '{tok}' found in {path}"
        if path.suffix != ".lean":
            for tok in forbidden_non_lean_tokens:
                assert tok not in text, f"Forbidden internal doc reference '{tok}' found in {path}"
        assert not tailscale_ip_pat.search(text), f"Forbidden internal CGNAT/Tailscale IP found in {path}"
