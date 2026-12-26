# Naturalistic Mathematics — Operational Theory of Exchange Networks

> Deutsche Fassung: [README_de.md](README_de.md) · Machine-readable index: [llms.txt](llms.txt)

Companion verification repository for the research trilogy **Naturalistic Mathematics I–III** (*Operational Theory of Exchange Networks*, with *Theory of Field Transfer* for propagation and channel coupling).

*Naturalistic Mathematics* does not alter the axioms of classical logic or ZFC; rather, it investigates which mathematical structures are operationally realized and uniquely identifiable through finite interventions, conserved exchanges, and drift-calibrated measurements before continuous background manifolds or field equations are postulated.

---

## Trilogy Volumes (v1.0)

| Volume | Title | Core Results & Structural Boundaries | Preprint (Zenodo) |
|---|---|---|---|
| **Part I** | *Before the Field — Operational Distinguishability, Finite Intervention Laws, and Calibration Bounds* | Bilateral null tests ($\operatorname{rank}\le 1$), sharp 4-switch B1 threshold ($24$ vs. $26$) & $2(k-1)^2$ local rewriting, midpoint Volterra $O(n^{-2})$ convergence vs. cell-blind ripples, covering set-keys, 7-reference calibration barrier, and $45^\circ$/$22.5^\circ$ crossed-probe drift & crosstalk gate (`8` Propositions, `4` Lean 4 theorems). | [DOI: 10.5281/zenodo.25657967](https://doi.org/10.5281/zenodo.25657967) (Concept: `10.5281/zenodo.25657966`) |
| **Part II** | *Fields, Light, and the Quantum Threshold: Nonclassical Correlations, Four-Rung Quantization Bridge, and the Operational Causal Horizon* | Cyclic von Mangoldt clock quotient $\Lambda(n)$, rook counterwitness $K_4\square K_4$, empty-wave + token vs. Bell/GHZ exclusion, continuous-energy fiber & Wigner quadrature barrier, Eberhard loss hyperbola $\eta_A^{-1}+\eta_B^{-1}<3$, conditional 4-rung Planck--Fock bridge $\mathbb{N}_0\hbar\omega$, and 3-ensemble UV entropy / thermal Helstrom horizon (`8` Propositions, `4` Lean 4 theorems). | [DOI: 10.5281/zenodo.25658021](https://doi.org/10.5281/zenodo.25658021) (Concept: `10.5281/zenodo.25658020`) |
| **Part III** | *From Exchange Networks to Tidal Geometry: Macroscopic Three-Cut Certificates, Coherence Refraction, and Structural Boundaries of Emergent Gravity* | Equal-area GW shear blindness, 4-channel push-pull bridge, exact zero-remainder 3-cut Schur tomography, $3{:}1$ free/clamped pincer & $-5/12$ Kron hinge witness, bilocal vortex purification & uniform 3-cut window deconvolution (with one-sided invertibility-reserve certificate), Fermat subchannel refraction, irregular $m\ge 5$ Stieltjes flat scale on connected exteriors, staggered Yee--Kröner Spin-2 dimension theorem $\gamma_{\mathrm{lat}}(v)\equiv 1/(d-2)$ ($=1\iff d=3$), and $O(\kappa^1)$ off-shell staggered double copy vs. model-scoped $O(\kappa^2)$ bivariate Laurent--Jacobi and local quartic double-copy obstructions (`9` Propositions, `4` Lean 4 theorems). | [DOI: 10.5281/zenodo.25658263](https://doi.org/10.5281/zenodo.25658263) (Concept: `10.5281/zenodo.25658262`) |

---

## Architecture of the Trilogy and Verification Suite

```mermaid
flowchart LR
  P1["Part I: Before the Field (8 Props, 4 Lean Theorems)"] --> P2["Part II: Quantum Threshold (8 Props, 4 Lean Theorems)"]
  P1 --> P3["Part III: Tidal Geometry & Spin-2 (9 Props, 4 Lean Theorems)"]
  P2 --> P3
  S1["scripts/verify_paper_i..iii.py (Pure Python Stdlib)"] --> T1["tests/test_results.py (SHA-256 Fixture Gate)"]
  L1["lean/ResearchProofs.lean (3 Proof Modules; Frozen Specs Separate)"] --> K1["leanchecker Kernel Replay (0 sorry in Proof.lean)"]
```

---

## Repository Contents

- `scripts/` — Pure standard-library Python verification suites (`verify_paper_i.py`, `verify_paper_ii.py`, `verify_paper_iii.py`, `run_all_verifications.py`) deterministically verifying the constructive algebraic witnesses, countermodels, step-by-step invariant local B1 factor-multiset rewritings and outward interval-propagation gates, the certified rational $33$-anchor rank-$6$/rank-$20$ calibration geometry (`SEED=212262, D=10^9`, verifying exact rational positivity $f_M>0$ across all five worst-case mixed category maximizers, the $77$ embedded $7+2$ mixed $6$-sets, one-sided dilations, and an optional `--full-972888` exact integer-cofactor positivity sweep across all $972\,888$ mixed $6$-sets), full 5-row UV-entropy and $N_{\mathrm{cut}}=48$ thermal Helstrom/Chernoff table (Volume II, Table 3), skew and non-skew flat vortex witnesses, three-window-integrated affine vs. curved point-caustic reserve-gate checks, 4D 16-cell Regge radial stationarity and four directional odd Rayleigh eigenvalues, full off-shell 3D Fourier/Umklapp $O(\kappa^1)$ staggered double-copy Noether closure, and the complexified on-shell TT triad ($\sum_{r=1}^3 P_r^1=\sqrt{3}/(2a)$, non-vanishing cubic double-copy vertex) across Volumes I–III without external runtime dependencies.
- `tests/` — `pytest` regression suite (`test_results.py`) checking deterministic SHA-256 output parity (`tests/fixtures/trilogy_verification_summary.sha256`), Lean 4 frozen `Spec.lean` / `Proof.lean` SHA-256 integrity, zero-`sorry`/zero-custom-`axiom` proof-module hygiene, and repository hygiene.
- `lean/` — Lean 4 (`leanprover/lean4:v4.36.0`) and Mathlib4 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) formalization of 12 foundational algebraic theorems (Table 4 in each of Volumes I–III) across `ResearchProofs.Projects.VdfPaperI`, `VdfPaperII`, and `VdfPaperIII`, accompanied by `VERIFICATION_MANIFEST.json`. The default root target `lean/ResearchProofs.lean` imports exclusively the three `Proof.lean` modules (which contain zero `sorry` placeholders and zero custom axioms); the frozen `Spec.lean` contract files record standalone theorem signatures (with `sorry` body stubs) verified separately by SHA-256 parity.
- `supplementary/proof-notes/` — Six curated terminal proof sheets (`PS-I-01` through `PS-III-02`) documenting self-contained derivations and explicit counterwitnesses for all three volumes.
- `RUN-VERIFICATION.bat` — Pure ASCII one-step verification launcher for Windows.

---

## Quick Reproduction

### 1. Python Deterministic Verification & Pytest Gate

Requires Python `>= 3.10` (uses only the Python standard library; `pytest` optional for test runner):

```bash
python -B -X utf8 scripts/run_all_verifications.py
python -B -X utf8 -m pytest
```

### 2. Lean 4 & `leanchecker` Kernel Replay

Requires `elan` with toolchain `leanprover/lean4:v4.36.0`:

```bash
cd lean
lake exe cache get
lake build
lake env leanchecker ResearchProofs.Projects.VdfPaperI.Proof
lake env leanchecker ResearchProofs.Projects.VdfPaperII.Proof
lake env leanchecker ResearchProofs.Projects.VdfPaperIII.Proof
```

Every theorem in `VdfPaperI.Proof`, `VdfPaperII.Proof`, and `VdfPaperIII.Proof` depends exclusively on standard Lean foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` in `Proof.lean`, zero custom `axiom` declarations, and zero `Lean.ofReduceBool` / `native_decide` shortcuts.

---

## License & Attribution

- **Code, Scripts & Lean 4 Formalizations:** MIT License (`LICENSE`)
- **Documentation & Curated Proof Sheets (`supplementary/proof-notes/`):** Creative Commons Attribution 4.0 International (`CC BY 4.0`)
- **Author:** Lukas Geiger (Independent Researcher, Bernau, Germany · ORCID: `0009-0005-7296-1534`)

*Idea, Concept & Approval: Geiger · Research, Formalization & Text Assistance: LLM-assisted*
