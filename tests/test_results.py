"""Pytest verification suite for Naturalistic Mathematics I-III companion repository."""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from scripts.run_all_verifications import build_trilogy_summary

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE_SHA = REPO_ROOT / "tests" / "fixtures" / "trilogy_verification_summary.sha256"
LEAN_MANIFEST = REPO_ROOT / "lean" / "VERIFICATION_MANIFEST.json"


def test_deterministic_trilogy_summary_matches_sha256_fixture() -> None:
    summary = build_trilogy_summary()
    payload = (json.dumps(summary, indent=2, sort_keys=True) + "\n").encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()
    expected = FIXTURE_SHA.read_text(encoding="utf-8").strip().split()[0]
    assert digest == expected, f"SHA-256 mismatch: {digest} != {expected}"


def test_lean_specs_and_proofs_match_frozen_hashes_and_hygiene() -> None:
    manifest = json.loads(LEAN_MANIFEST.read_text(encoding="utf-8"))
    assert manifest["lean_toolchain"] == "leanprover/lean4:v4.36.0"
    assert manifest["mathlib_commit"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    assert len(manifest["theorems"]) == 12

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
    assert len(sheets) == 6
    for sheet in sheets:
        sheet_head = sheet.read_text(encoding="utf-8").splitlines()[:6]
        assert any("**Author:** LG" in ln for ln in sheet_head), f"P-007 LG author header missing in {sheet}"

    forbidden = [
        "BEWEISNOTIZ",
        "GLOSSAR.md",
        "NO-GO-REGISTER",
        "AEQUIVALENZ-REGISTER",
        "_proof-notes",
        "/Volumes/MODELLE",
        "OneDrive",
        "ASUS-GEI",
        "WORKSTATION-LG",
        "Bernau im Schwarzwald",
        "mailto:",
    ]
    for path in REPO_ROOT.rglob("*"):
        if not path.is_file() or ".git" in path.parts or "__pycache__" in path.parts:
            continue
        if path.name == "test_results.py" or path.name == ".gitignore":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        for tok in forbidden:
            assert tok not in text, f"Forbidden internal string '{tok}' found in {path}"
