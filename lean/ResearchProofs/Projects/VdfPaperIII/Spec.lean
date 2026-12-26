import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix Topology

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperIII

/-!
# Naturalistic Mathematics III: From Exchange Networks to Tidal Geometry (`Spec.lean`, v3)

Frozen formal specification for Pipeline 6 (`.LEAN`, `leanprover/lean4:v4.36.0`)
incorporating all Round-1 and Round-2 Cross-Provider Spec-Review requirements (`Astra 6.3`,
`01a2b077` & `01a2b08b`):

1. `vdf_III_three_cut_schur_pincer_and_window_deconvolution`
   (`Prop. III.3`, `III.4`, `III.5` / `VDF-146`, `151`, `153`, `161` + `Astra III-SPEC-P0-01`
   & `III-SPEC-R2-P0-01`):
   (a) Derivation of exact macroscopic 3-cut Schur residual vanishing `R_Δ(G) = 0` directly from
   a flat vortex-free linear Jacobi bundle `J(u) = J₀ + u B` (`G(u) = J(u)ᵀ J(u)`, two-sided
   inverse `G0_inv` of `J₀ᵀ J₀`, and symmetry `J₀ᵀ B = Bᵀ J₀`) for every `Δ > 0`;
   (b) Exact finite-`Δ` free sub-bridge Schur defect `k² / (4 gB)`, formal differential limit
   `Filter.Tendsto (fun δ => scalarThreeCutResidual (H (-δ)) (H 0) (H δ) δ) (𝓝[>] 0) (𝓝 R0_clamp)`
   of the true Schur-clamped channel `H(u) = G_AA(u) - G_AB(u)² / G_BB(u)`, clamped shift
   `-3 k² / (4 gB)` & `3:1` cancellation under `G_{0,AB} = 0`, paired with the explicit finite-`Δ`
   remainder `Δ² / (4(1 + Δ²))` (`= 1/8` at `Δ = 1`) on `G(u) = [[1, u], [u, 1 + u²]]`;
   (c) Explicit `-5/12` spurious negative eigenvalue of `R_1(G^Kron)` on `![1, 0, -1]` for the
   flat 3-channel hinge bundle (`Astra P1-PAPER-06`);
   (d) Data-driven 3-cut window deconvolution reconstructing `W_obs = C₂` directly from the
   blurred Gram cuts `(Gm_obs, G0_obs, Gp_obs)` and restoring the exact unblurred residual,
   versus center-only bias `(σ_w² / Δ²) • C₂` (`NG-M44`).
2. `vdf_III_spin2_dimension_selection_and_dewitt_trace_stability`
   (`Prop. III.7`, `III.8`, `VDF-171`, `184`, `187`, `207` + `Astra P0-PAPER-02`, `P0-XXVI-02`,
   `III-SPEC-P0-02`):
   Repaired Lorentzian trace reversal `h = (2/(d-1)) h̄₀₀` (`-h₀₀ + d h_ii = h`), component ratio
   `h_ii / h_00 = 1 / (d - 2)` (`h̄₀₀ ≠ 0`), full equivalence `(d - 2) γ' - 1 = 0 ↔ γ' = 1/(d-2)`
   (`d ≥ 3`, with `d = 2` impossibility), `γ_lat(d) = 1 ↔ d = 3` vs. vDVZ `1/(d-1)`, flat DeWitt
   fixed point `θ = 1/2`, and dynamical trace-mode stability derived from the independent quadratic
   trace dispersion equation `(D - 2)(1 - θ)(ω² - p²) + (1 - D θ) Σ = 0` plus tachyonic witness.
3. `vdf_III_single_shell_cubic_isotropy_impossibility_and_two_shell_cure`
   (`Prop. III.8(c)` / `VDF-188` + `Astra P1-PAPER-10`):
   Mod-5 infinite-descent proof that `5(x⁴ + y⁴ + z⁴) = 3(x² + y² + z²)²` has no nonzero integer
   solution `(x, y, z) ∈ ℤ³`, paired with unique SC+FCC weights `(1/3, 1/6)`.
4. `vdf_III_staggered_hopf_coalgebra_potential_square_and_laurent_jacobi_nogo`
   (`Part XXVI` / `VDF-197a`, `200`, `208a.1` + `Astra III-SPEC-P0-03`):
   Half-step staggered Hopf product rules & `A_half² - (a²/4) D_half² = id`, general `d`-dimensional
   discrete potential-square identity `Δ_lat (Φ²) = 2 Φ Δ_lat Φ + 2 E_Φ` on `ℤ^d`, and the full
   **complex** bivariate Laurent-polynomial Lie–Jacobi No-Go theorem over `(ℤ × ℤ) →₀ ℂ` on
   `(ℂ \ {0})³` (`VDF-200`, `NG-M56b`).
-/

/-- Macroscopic three-cut Schur tidal residual `R_Δ := C₂ - (1/4) C₁ G₀⁻¹ C₁` evaluated on
three Gram matrices `(G_minus, G_zero, G_plus)` at spacing `Δ` using Paper III's exact
normalization `C₁ = (G_+ - G_-) / (2 Δ)`, `C₂ = (G_+ + G_- - 2 G₀) / (2 Δ²)` and explicit
inverse `G0_inv` (`Prop. III.3` / `VDF-146`). -/
noncomputable def threeCutSchurResidual {n : ℕ}
    (G_minus G_zero G_plus G0_inv : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let C1 := (1 / (2 * Δ)) • (G_plus - G_minus)
  let C2 := (1 / (2 * Δ ^ 2)) • (G_plus + G_minus - (2 : ℝ) • G_zero)
  C2 - (1 / 4 : ℝ) • (C1 * G0_inv * C1)

/-- Scalar `1 × 1` three-cut Schur residual `c₂ - c₁² / (4 g₀)` for a single monitored
channel (`g_minus, g_zero, g_plus` at spacing `Δ`) (`Prop. III.4(a)` / `VDF-151`). -/
noncomputable def scalarThreeCutResidual (g_minus g_zero g_plus Δ : ℝ) : ℝ :=
  let c1 := (g_plus - g_minus) / (2 * Δ)
  let c2 := (g_plus + g_minus - 2 * g_zero) / (2 * Δ ^ 2)
  c2 - c1 ^ 2 / (4 * g_zero)

/-- Symmetric 3-channel hinge slope matrix `B` (`B₀₁ = B₁₀ = B₁₂ = B₂₁ = 1/2`, other entries `0`)
of the flat hinge bundle `J(u) = I₃ + u B` (`Prop. III.4(a)` / `Astra P1-PAPER-06`). -/
noncomputable def hingeSlopeB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 / 2 : ℝ)
    else 0

/-- Exact Gram curve `G(u) = (I₃ + u B)ᵀ (I₃ + u B)` of the flat 3-channel hinge bundle. -/
noncomputable def hingeFlatGram (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + u • hingeSlopeB)ᵀ * (1 + u • hingeSlopeB)

/-- Markov–Kron completed `3 × 3` Gram matrix (`L₀₂ = 0`, replacing `G₀₂` and `G₂₀` by
`G₀₁ * G₁₂ / G₁₁`) on a `3 × 3` Gram matrix `G` (`Prop. III.4(a)` / `NG-M41`). -/
noncomputable def markovKronComplete3 (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then (G 0 1 * G 1 2) / G 1 1
    else G i j

/-- Half-step staggered difference `(u(x+1) - u(x)) / a` on a 1D cell chain (`VDF-197a`). -/
noncomputable def stagDiff (a : ℝ) (u : ℤ → ℝ) (x : ℤ) : ℝ :=
  (u (x + 1) - u x) / a

/-- Half-step staggered cell average `(u(x+1) + u(x)) / 2` on a 1D cell chain (`VDF-197a`). -/
noncomputable def stagAvg (u : ℤ → ℝ) (x : ℤ) : ℝ :=
  (u (x + 1) + u x) / 2

/-- Dual backward half-step staggered difference `(w(x) - w(x-1)) / a` (`VDF-197a`). -/
noncomputable def stagDiffDual (a : ℝ) (w : ℤ → ℝ) (x : ℤ) : ℝ :=
  (w x - w (x - 1)) / a

/-- Dual backward half-step staggered average `(w(x) + w(x-1)) / 2` (`VDF-197a`). -/
noncomputable def stagAvgDual (w : ℤ → ℝ) (x : ℤ) : ℝ :=
  (w x + w (x - 1)) / 2

/-- Standard `(2d + 1)`-point discrete scalar Laplacian on `ℤ^d` with spacing `a` (`VDF-208a.1`). -/
noncomputable def latLaplacian {d : ℕ} (a : ℝ) (Φ : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) : ℝ :=
  ∑ j : Fin d,
    (Φ (Function.update v j (v j + 1)) + Φ (Function.update v j (v j - 1)) - 2 * Φ v) / (a ^ 2)

/-- Symmetrized discrete gradient-squared energy density `E_Φ(v)` on `ℤ^d` (`VDF-208a.1`). -/
noncomputable def latGradSqEnergy {d : ℕ} (a : ℝ) (Φ : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin d,
    (((Φ (Function.update v j (v j + 1)) - Φ v) / a) ^ 2 +
     ((Φ v - Φ (Function.update v j (v j - 1))) / a) ^ 2)

/-- Evaluation of a finitely supported complex bivariate Laurent polynomial
`f : (ℤ × ℤ) →₀ ℂ` at `(z, w) ∈ ℂ²` (`VDF-200`, `Astra III-SPEC-P0-03`). -/
noncomputable def evalBivarLaurent (f : (ℤ × ℤ) →₀ ℂ) (z w : ℂ) : ℂ :=
  f.sum (fun p c => c * (z ^ p.1) * (w ^ p.2))

/-- **Theorem III.1 (`Prop. III.3`, `III.4`, `III.5` / `VDF-146`, `151`, `153`, `161` + `Astra III-SPEC-P0-01`, `III-SPEC-R2-P0-01`):**
(a) Exact vanishing of `threeCutSchurResidual` at every `Δ > 0` derived directly from any
vortex-free flat linear Jacobi bundle `J(u) = J₀ + u B` (`G(u) = J(u)ᵀ J(u)`, `J₀ᵀ B = Bᵀ J₀`,
and two-sided inverse `G0_inv` of `J₀ᵀ J₀`).
(b) Coupled `(1+1)`-channel bridge with `G₀ = diag(gA, gB)` (`gA, gB > 0`), `G(u) = G₀ + u G₁ + u² G₂`
and true Schur-clamped channel `H(u) = G_AA(u) - G_AB(u)² / G_BB(u)`:
formal right-hand differential limit `Tendsto (δ ↦ R_δ(H)) (𝓝[>] 0) (𝓝 R0_clamp)`, exact finite-`Δ`
upward free defect `R_Δ(G_AA) - [R_Δ(G)]_AA = k² / (4 gB)`, exact differential clamped shift
`R0_clamp - [R_Δ(G)]_AA = -3 k² / (4 gB)` and `3:1` cancellation `(3/4) R_free + (1/4) R0_clamp = [R_Δ(G)]_AA`,
and explicit `O(Δ²)` finite-spacing remainder `Δ² / (4(1 + Δ²))` (`= 1/8` at `Δ = 1`) on
`G(u) = [[1, u], [u, 1 + u²]]`.
(c) Explicit `-5/12` spurious negative eigenvalue of `R_1(G^Kron)` on `![1, 0, -1]` despite
`R_1(G) = 0` on the flat 3-channel hinge bundle.
(d) Data-driven 3-cut window deconvolution: on any quadratic Gram curve blurred by `+ σ_w² C₂`,
the observed second difference `W_obs := (Gp_obs + Gm_obs - 2 G0_obs) / (2 Δ²)` recovers `C₂`
identically, uniform 3-cut subtraction of `σ_w² • W_obs` restores the exact unblurred residual,
and center-only subtraction leaves `(σ_w² / Δ²) • C₂`. -/
theorem vdf_III_three_cut_schur_pincer_and_window_deconvolution :
    (∀ {n : ℕ} (J0 B G0_inv : Matrix (Fin n) (Fin n) ℝ) (Δ : ℝ),
      0 < Δ →
      G0_inv * (J0ᵀ * J0) = 1 →
      (J0ᵀ * J0) * G0_inv = 1 →
      J0ᵀ * B = Bᵀ * J0 →
      let J := fun u : ℝ => J0 + u • B
      let G := fun u : ℝ => (J u)ᵀ * (J u)
      threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ = 0) ∧
    (∀ (gA gB cA cB k qA r qB Δ : ℝ),
      0 < gA → 0 < gB → 0 < Δ →
      let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u =>
        Matrix.of fun i j =>
          if i = 0 ∧ j = 0 then gA + u * cA + u ^ 2 * qA
          else if i = 1 ∧ j = 1 then gB + u * cB + u ^ 2 * qB
          else u * k + u ^ 2 * r
      let G0_inv : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j =>
          if i = 0 ∧ j = 0 then 1 / gA
          else if i = 1 ∧ j = 1 then 1 / gB
          else 0
      let H := fun u : ℝ =>
        gA + u * cA + u ^ 2 * qA -
          (u * k + u ^ 2 * r) ^ 2 /
            (gB + u * cB + u ^ 2 * qB)
      let R_full_00 := threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ 0 0
      let R_free := scalarThreeCutResidual (G (-Δ) 0 0) (G 0 0 0) (G Δ 0 0) Δ
      let R0_clamp := (qA - k ^ 2 / gB) - cA ^ 2 / (4 * gA)
      Filter.Tendsto
        (fun δ : ℝ => scalarThreeCutResidual (H (-δ)) (H 0) (H δ) δ)
        (𝓝[>] (0 : ℝ))
        (𝓝 R0_clamp) ∧
      R_free - R_full_00 = k ^ 2 / (4 * gB) ∧
      R0_clamp - R_full_00 = (-3 / 4 : ℝ) * (k ^ 2 / gB) ∧
      (3 / 4 : ℝ) * R_free + (1 / 4 : ℝ) * R0_clamp = R_full_00) ∧
    (∀ Δ : ℝ, 0 < Δ →
      let gClamp := fun u : ℝ => (1 : ℝ) - u ^ 2 / (1 + u ^ 2)
      let rFree := scalarThreeCutResidual 1 1 1 Δ
      let rClamp := scalarThreeCutResidual (gClamp (-Δ)) (gClamp 0) (gClamp Δ) Δ
      (3 / 4 : ℝ) * rFree + (1 / 4 : ℝ) * rClamp - (-1 / 4 : ℝ) =
        Δ ^ 2 / (4 * (1 + Δ ^ 2))) ∧
    (threeCutSchurResidual (hingeFlatGram (-1)) (hingeFlatGram 0) (hingeFlatGram 1) 1 1 = 0 ∧
     (threeCutSchurResidual
        (markovKronComplete3 (hingeFlatGram (-1)))
        (markovKronComplete3 (hingeFlatGram 0))
        (markovKronComplete3 (hingeFlatGram 1)) 1 1).mulVec ![1, 0, -1] =
      (-5 / 12 : ℝ) • ![1, 0, -1]) ∧
    (∀ {n : ℕ} (G0 C1 C2 G0_inv : Matrix (Fin n) (Fin n) ℝ) (Δ σwSq : ℝ),
      0 < Δ → 0 < σwSq →
      let G := fun u : ℝ => G0 + u • C1 + (u ^ 2) • C2
      let Gm_obs := G (-Δ) + σwSq • C2
      let G0_obs := G 0 + σwSq • C2
      let Gp_obs := G Δ + σwSq • C2
      let W_obs := (1 / (2 * Δ ^ 2)) • (Gp_obs + Gm_obs - (2 : ℝ) • G0_obs)
      W_obs = C2 ∧
      threeCutSchurResidual (Gm_obs - σwSq • W_obs)
                            (G0_obs - σwSq • W_obs)
                            (Gp_obs - σwSq • W_obs) G0_inv Δ =
        threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ ∧
      threeCutSchurResidual Gm_obs (G0_obs - σwSq • W_obs) Gp_obs G0_inv Δ -
        threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ =
        (σwSq / (Δ ^ 2)) • C2) := by
  sorry

/-- **Theorem III.2 (`Prop. III.7`, `III.8`, `VDF-171`, `184`, `187`, `207` + `Astra P0-PAPER-02`, `P0-XXVI-02`, `III-SPEC-P0-02`):**
(a) Repaired trace-reversal identity in `D = d + 1` (`d ≥ 3`): `h = (2 / (d - 1)) * h̄₀₀` obeys
`-h₀₀ + d h_ii = h`, `(d - 2) * h_ii = h₀₀`, component ratio `h_ii / h₀₀ = 1 / (d - 2)` whenever
`h̄₀₀ ≠ 0`, full transverse-trace equivalence `(d - 2) * γ' - 1 = 0 ↔ γ' = 1 / (d - 2)` (with
impossibility at `d = 2`), `γ_lat(d) = 1 ↔ d = 3`, and strict vDVZ gap `1 / (d - 2) - 1 / (d - 1) > 0`.
(b) Flat DeWitt fixed point `θ = 1/2` (`γ_eff = 1 / (d - 2)` for all `pSq > 0, sigmaIr ≥ 0`).
(c) Dynamical trace-mode stability criterion derived from the independent trace dispersion
equation `(D - 2)(1 - θ)(ω² - p²) + (1 - D θ) Σ = 0` (`pSq > 0, sigmaIr > 0, θ < 1`), paired
with explicit tachyonic solution `ω² = -1 < 0` at `d = 3, θ = 0, pSq = 1, sigmaIr = 4`. -/
theorem vdf_III_spin2_dimension_selection_and_dewitt_trace_stability :
    (∀ (d : ℕ) (hbar00 : ℝ), 3 ≤ d →
      let dR : ℝ := (d : ℝ)
      let h := (2 / (dR - 1)) * hbar00
      let h00 := hbar00 - (1 / 2 : ℝ) * h
      let hii := (1 / 2 : ℝ) * h
      let γ := 1 / (dR - 2)
      (-h00 + dR * hii = h) ∧
      h00 = ((dR - 2) / (dR - 1)) * hbar00 ∧
      hii = (1 / (dR - 1)) * hbar00 ∧
      (dR - 2) * hii = h00 ∧
      (hbar00 ≠ 0 → h00 ≠ 0 ∧ hii / h00 = γ) ∧
      (∀ γ' : ℝ, (dR - 2) * γ' - 1 = 0 ↔ γ' = γ) ∧
      (γ = 1 ↔ d = 3) ∧
      0 < γ - 1 / (dR - 1)) ∧
    (∀ γ' : ℝ, ((2 : ℝ) - 2) * γ' - 1 ≠ 0) ∧
    (∀ (d : ℕ) (pSq sigmaIr : ℝ), 3 ≤ d → 0 < pSq → 0 ≤ sigmaIr →
      let dR : ℝ := (d : ℝ)
      let θ : ℝ := 1 / 2
      ((1 - θ) * pSq + θ * sigmaIr) / ((1 - θ) * (dR - 2) * pSq + (dR * θ - 1) * sigmaIr) =
        1 / (dR - 2)) ∧
    (∀ (d : ℕ) (pSq sigmaIr θ omegaSq : ℝ),
      3 ≤ d → 0 < pSq → 0 < sigmaIr → θ < 1 →
      let DR : ℝ := (d : ℝ) + 1
      (DR - 2) * (1 - θ) * (omegaSq - pSq) + (1 - DR * θ) * sigmaIr = 0 →
      (0 ≤ omegaSq ↔ ((1 - DR * θ) / ((DR - 2) * (1 - θ))) * sigmaIr ≤ pSq)) ∧
    (((4 : ℝ) - 2) * (1 - (0 : ℝ)) * ((-1 : ℝ) - (1 : ℝ)) +
      (1 - (4 : ℝ) * (0 : ℝ)) * (4 : ℝ) = 0 ∧ (-1 : ℝ) < 0) := by
  sorry

/-- **Theorem III.3 (`Prop. III.8(c)` / `VDF-188` + `Astra P1-PAPER-10`):**
(a) Mod-5 infinite-descent impossibility: `5 * (x⁴ + y⁴ + z⁴) = 3 * (x² + y² + z²)²` has no
nonzero integer solution `(x, y, z) ∈ ℤ³`.
(b) Unique normalized two-shell SC+FCC weights `(w₁, w₂) = (1/3, 1/6)` cancelling fourth-order
cubic anisotropy (`w₁ + 4 w₂ = 1` and `12 w₂ = 2 (w₁ + 4 w₂)`). -/
theorem vdf_III_single_shell_cubic_isotropy_impossibility_and_two_shell_cure :
    (∀ x y z : ℤ,
      5 * (x ^ 4 + y ^ 4 + z ^ 4) = 3 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 →
      x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ w₁ w₂ : ℝ,
      (w₁ + 4 * w₂ = 1 ∧ 12 * w₂ = 2 * (w₁ + 4 * w₂)) ↔
      (w₁ = 1 / 3 ∧ w₂ = 1 / 6)) := by
  sorry

/-- **Theorem III.4 (`Part XXVI` / `VDF-197a`, `200`, `208a.1` + `Astra III-SPEC-P0-03`):**
(a) Half-step staggered Hopf product rules and exact primal-dual operator identity
`stagAvgDual (stagAvg u) x - (a² / 4) * stagDiffDual a (stagDiff a u) x = u x`.
(b) Exact `d`-dimensional discrete potential-square identity `Δ_lat (Φ²) = 2 Φ Δ_lat Φ + 2 E_Φ`
on `ℤ^d` for every dimension `d : ℕ` and spacing `a ≠ 0`.
(c) Full complex bivariate Laurent-polynomial Lie–Jacobi No-Go (`VDF-200`, `NG-M56b`): any
finitely supported complex bivariate Laurent symbol `f : (ℤ × ℤ) →₀ ℂ` satisfying skew-symmetry
and the translation-covariant lattice Jacobi identity on `(ℂ \ {0})³` vanishes identically (`f = 0`). -/
theorem vdf_III_staggered_hopf_coalgebra_potential_square_and_laurent_jacobi_nogo :
    (∀ (a : ℝ) (u v : ℤ → ℝ) (x : ℤ), a ≠ 0 →
      stagDiff a (fun y => u y * v y) x =
        stagAvg u x * stagDiff a v x + stagDiff a u x * stagAvg v x ∧
      stagAvg (fun y => u y * v y) x =
        stagAvg u x * stagAvg v x + (a ^ 2 / 4) * stagDiff a u x * stagDiff a v x ∧
      stagAvgDual (stagAvg u) x - (a ^ 2 / 4) * stagDiffDual a (stagDiff a u) x = u x) ∧
    (∀ {d : ℕ} (a : ℝ) (Φ : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ), a ≠ 0 →
      latLaplacian a (fun w => (Φ w) ^ 2) v =
        2 * Φ v * latLaplacian a Φ v + 2 * latGradSqEnergy a Φ v) ∧
    (∀ f : (ℤ × ℤ) →₀ ℂ,
      (∀ z w : ℂ, z ≠ 0 → w ≠ 0 → evalBivarLaurent f z w = - evalBivarLaurent f w z) →
      (∀ z w u : ℂ, z ≠ 0 → w ≠ 0 → u ≠ 0 →
        evalBivarLaurent f z w * evalBivarLaurent f (z * w) u +
        evalBivarLaurent f w u * evalBivarLaurent f (w * u) z +
        evalBivarLaurent f u z * evalBivarLaurent f (u * z) w = 0) →
      f = 0) := by
  sorry

end ResearchProofs.Projects.VdfPaperIII
