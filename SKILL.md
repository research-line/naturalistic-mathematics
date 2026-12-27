---
name: naturalistic-mathematics
version: 2.0.0
description: "Run deterministic pure-stdlib Python verifications, pytest SHA-256 fixture checks, and Lean 4 / leanchecker kernel replays for Naturalistic Mathematics Volumes I-VI (Operational Theory of Exchange Networks)."
---

# Naturalistic Mathematics — Companion Verification Suite (Volumes I–VI)

Use this repository as a dual-use (human + LLM) verification harness for **Naturalistic Mathematics I–VI** (*Operational Theory of Exchange Networks*, with *Theory of Field Transfer*):

## CLI Entry Points

1. **Run all six deterministic pure-stdlib verification suites (Volumes I–VI):**
   ```bash
   python -B -X utf8 scripts/run_all_verifications.py
   ```
   Generates `results/trilogy_verification_summary.json` (Volumes I–III) and `results/sequel_verification_summary.json` (Volumes IV–VI).

2. **Run individual volume verifiers:**
   ```bash
   python -B -X utf8 scripts/verify_paper_i.py
   python -B -X utf8 scripts/verify_paper_ii.py
   python -B -X utf8 scripts/verify_paper_iii.py
   python -B -X utf8 scripts/verify_paper_iv.py
   python -B -X utf8 scripts/verify_paper_v.py
   python -B -X utf8 scripts/verify_paper_vi.py
   ```

3. **Run full pytest SHA-256 fixture, Lean manifest, and repository hygiene checks:**
   ```bash
   python -B -X utf8 -m pytest
   ```
   (On Windows: `RUN-VERIFICATION.bat`.)

4. **Replay Lean 4 kernel proofs (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`, 21 theorems across `VdfPaperI`–`VdfPaperVI`):**
   ```bash
   cd lean
   lake exe cache get
   lake build
   lake env leanchecker ResearchProofs.Projects.VdfPaperI.Proof
   lake env leanchecker ResearchProofs.Projects.VdfPaperII.Proof
   lake env leanchecker ResearchProofs.Projects.VdfPaperIII.Proof
   lake env leanchecker ResearchProofs.Projects.VdfPaperIV.Proof
   lake env leanchecker ResearchProofs.Projects.VdfPaperV.Proof
   lake env leanchecker ResearchProofs.Projects.VdfPaperVI.Proof
   ```
