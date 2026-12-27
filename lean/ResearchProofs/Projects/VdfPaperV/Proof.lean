import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperV

/-- Quadratic metric dispersion cone `g^{ij} k_i k_j` for an inverse spatial metric `Ginv`
and wavevector `k : Fin 3 → ℝ` (`Prop. V.2`). -/
def metricCone (Ginv : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, Ginv i j * k i * k j

/-- Metric-coupled spatial Maxwell curl-curl principal symbol operator
`M_i^m(k) = (g^{pq} k_p k_q) δ_i^m - k_i (g^{mp} k_p)` (`Prop. V.2`, `Z2`). -/
def maxwellCurlOp (Ginv : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i m =>
    (if i = m then metricCone Ginv k else 0) - k i * (∑ p : Fin 3, Ginv m p * k p)

/-- Real exterior wedge-product matrix `q ∧ ·` on the 8-dimensional exterior algebra
`Λ*(ℝ³) = Λ⁰ ⊕ Λ¹ ⊕ Λ² ⊕ Λ³` (`Prop. V.2`). -/
def extWedge (q : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![ 0,     0,     0,     0,    0,    0,    0, 0;
      q 0,   0,     0,     0,    0,    0,    0, 0;
      q 1,   0,     0,     0,    0,    0,    0, 0;
      q 2,   0,     0,     0,    0,    0,    0, 0;
      0,     0,    -q 2,   q 1,  0,    0,    0, 0;
      0,     q 2,   0,    -q 0,  0,    0,    0, 0;
      0,    -q 1,   q 0,   0,    0,    0,    0, 0;
      0,     0,     0,     0,    q 0,  q 1,  q 2, 0 ]

/-- Symmetric `8 × 8` Dirac–Kähler principal-symbol operator `D_DK(q) = (q ∧ ·) + (q ∧ ·)ᵀ`. -/
def diracKaehlerOp (q : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  extWedge q + (extWedge q)ᵀ

/-- Explicit non-diagonal sheared inverse spatial metric of witness `Z2`. -/
noncomputable def shearedInvMetricZ2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 1,         (1 / 2 : ℝ), 0;
      (1 / 2 : ℝ), 1,         0;
      0,         0,           1 ]

/-- Weizenböck helical triad `E_hel(q, z)` rotating at pitch `q` along the `z`-axis. -/
noncomputable def weizenboeckTriad (q z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ Real.cos (q * z), -Real.sin (q * z), 0;
      Real.sin (q * z),  Real.cos (q * z), 0;
      0,                 0,                1 ]

/-- Exact `z`-derivative Cartan torsion matrix `T_{3 j}^a(q, z) = ∂_z (E_hel(q, z)_{a, j})`. -/
noncomputable def weizenboeckTorsionZ (q z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ -q * Real.sin (q * z), -q * Real.cos (q * z), 0;
       q * Real.cos (q * z), -q * Real.sin (q * z), 0;
       0,                     0,                    0 ]

/-- Frame-coupled 1D helical transport operator along `z` in internal triad coordinates. -/
noncomputable def weizenboeckFrameHelicityOp (q z kz : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let mcGen := (weizenboeckTriad q z)ᵀ * weizenboeckTorsionZ q z
  ((kz : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) -
    Complex.I • mcGen.map (algebraMap ℝ ℂ)

/-- Metric-only exterior comparison operator along `z`. -/
noncomputable def weizenboeckExteriorOp (q z kz : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let gMat := (weizenboeckTriad q z)ᵀ * weizenboeckTriad q z
  (kz : ℂ) • gMat.map (algebraMap ℝ ℂ)

/-- Non-zero positive-helicity circular polarization mode `v_+ = (1, -i, 0)ᵀ ∈ ℂ³`. -/
def helicityPlusVec : Fin 3 → ℂ :=
  ![1, -Complex.I, 0]

/-- Non-zero negative-helicity circular polarization mode `v_- = (1, +i, 0)ᵀ ∈ ℂ³`. -/
def helicityMinusVec : Fin 3 → ℂ :=
  ![1, Complex.I, 0]

private lemma extWedge_sq_zero (v : Fin 3 → ℝ) :
    extWedge v * extWedge v = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [extWedge, Matrix.mul_apply, Fin.sum_univ_eight] <;> ring

private lemma diracKaehlerOp_sq_scalar (v : Fin 3 → ℝ) :
    diracKaehlerOp v * diracKaehlerOp v =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  have hsq : extWedge v * extWedge v = 0 := extWedge_sq_zero v
  have htsq : (extWedge v)ᵀ * (extWedge v)ᵀ = 0 := by
    rw [← Matrix.transpose_mul, hsq, Matrix.transpose_zero]
  have hexp :
      diracKaehlerOp v * diracKaehlerOp v =
        extWedge v * (extWedge v)ᵀ + (extWedge v)ᵀ * extWedge v := by
    unfold diracKaehlerOp
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsq, htsq, zero_add, add_zero]
  rw [hexp]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  fin_cases i <;> fin_cases j <;> simp [extWedge] <;> ring

/-- Machine-checked proof of **Theorem V.1 (`Prop. V.1` / `Z0` & `Z1`)**. -/
theorem vdf_V_cartan_wilson_so3_metric_invariance_and_conformal_fork :
    (∀ (R E : Matrix (Fin 3) (Fin 3) ℝ),
      Rᵀ * R = 1 → (R * E)ᵀ * (R * E) = Eᵀ * E) ∧
    (∀ (E Einv : Matrix (Fin 3) (Fin 3) ℝ),
      E * Einv = 1 → Einv * E = 1 → (Eᵀ * E) * (Einv * Einvᵀ) = 1) ∧
    (∀ (R₀ R₁ R₂ R₃ : Matrix (Fin 3) (Fin 3) ℝ),
      R₀ * R₀ᵀ = 1 → R₁ᵀ * R₁ = 1 → R₂ᵀ * R₂ = 1 → R₃ᵀ * R₃ = 1 →
      (R₀ * R₃ᵀ) * (R₃ * R₂ᵀ) * (R₂ * R₁ᵀ) * (R₁ * R₀ᵀ) = 1) ∧
    (∀ Ω : ℝ, 0 < Ω → Ω ≠ 1 →
      Ω ^ 4 * (Ω ^ 2)⁻¹ * (Ω ^ 2)⁻¹ = 1 ∧
      Ω ^ 4 * (Ω ^ 2)⁻¹ = Ω ^ 2 ∧
      Ω ^ 2 ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R E hR
    rw [Matrix.transpose_mul]
    calc
      (Eᵀ * Rᵀ) * (R * E) = Eᵀ * (Rᵀ * R) * E := by simp only [Matrix.mul_assoc]
      _ = Eᵀ * 1 * E := by rw [hR]
      _ = Eᵀ * E := by simp
  · intro E Einv hE1 hE2
    have hEt : Eᵀ * Einvᵀ = 1 := by
      rw [← Matrix.transpose_mul, hE2, Matrix.transpose_one]
    calc
      (Eᵀ * E) * (Einv * Einvᵀ) = Eᵀ * (E * Einv) * Einvᵀ := by simp only [Matrix.mul_assoc]
      _ = Eᵀ * 1 * Einvᵀ := by rw [hE1]
      _ = Eᵀ * Einvᵀ := by simp
      _ = 1 := hEt
  · intro R₀ R₁ R₂ R₃ h0 h1 h2 h3
    calc
      (R₀ * R₃ᵀ) * (R₃ * R₂ᵀ) * (R₂ * R₁ᵀ) * (R₁ * R₀ᵀ)
          = R₀ * (R₃ᵀ * R₃) * R₂ᵀ * (R₂ * R₁ᵀ) * (R₁ * R₀ᵀ) := by
              simp only [Matrix.mul_assoc]
      _ = R₀ * R₂ᵀ * (R₂ * R₁ᵀ) * (R₁ * R₀ᵀ) := by rw [h3, Matrix.mul_one]
      _ = R₀ * (R₂ᵀ * R₂) * R₁ᵀ * (R₁ * R₀ᵀ) := by simp only [Matrix.mul_assoc]
      _ = R₀ * R₁ᵀ * (R₁ * R₀ᵀ) := by rw [h2, Matrix.mul_one]
      _ = R₀ * (R₁ᵀ * R₁) * R₀ᵀ := by simp only [Matrix.mul_assoc]
      _ = R₀ * R₀ᵀ := by rw [h1, Matrix.mul_one]
      _ = 1 := h0
  · intro Ω hΩpos hΩ1
    have h0 : Ω ≠ 0 := ne_of_gt hΩpos
    refine ⟨?_, ?_, ?_⟩
    · field_simp [h0]
    · field_simp [h0]
    · intro hsq
      apply hΩ1
      nlinarith

/-- Machine-checked proof of **Theorem V.2 (`Prop. V.2` / `Z2`)**. -/
theorem vdf_V_sheared_principal_symbol_universality :
    (∀ (Ginv : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ),
      (maxwellCurlOp Ginv k).mulVec k = 0) ∧
    (∀ (Ginv : Matrix (Fin 3) (Fin 3) ℝ) (k A : Fin 3 → ℝ),
      (∑ m : Fin 3, ∑ p : Fin 3, Ginv m p * k p * A m = 0) →
      (maxwellCurlOp Ginv k).mulVec A = (metricCone Ginv k) • A) ∧
    (∀ (Einv : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℝ),
      let q := (Einvᵀ).mulVec k
      extWedge q * extWedge q = 0 ∧
      diracKaehlerOp q * diracKaehlerOp q =
        (metricCone (Einv * Einvᵀ) k) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) ∧
    (∀ κ : ℝ, κ ≠ 0 →
      let k : Fin 3 → ℝ := ![κ, κ, 0]
      metricCone shearedInvMetricZ2 k = 3 * κ ^ 2 ∧
      metricCone (1 : Matrix (Fin 3) (Fin 3) ℝ) k = 2 * κ ^ 2 ∧
      (metricCone shearedInvMetricZ2 k - metricCone (1 : Matrix (Fin 3) (Fin 3) ℝ) k) /
        metricCone shearedInvMetricZ2 k = (1 / 3 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ginv k
    ext i
    fin_cases i <;>
      simp [maxwellCurlOp, metricCone, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · intro Ginv k A hGauss
    ext i
    have hfac :
        ((maxwellCurlOp Ginv k).mulVec A) i =
          metricCone Ginv k * A i -
            k i * (∑ m : Fin 3, ∑ p : Fin 3, Ginv m p * k p * A m) := by
      fin_cases i <;>
        simp [maxwellCurlOp, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    rw [hfac, hGauss]
    simp
  · intro Einv k
    dsimp only
    refine ⟨extWedge_sq_zero ((Einvᵀ).mulVec k), ?_⟩
    rw [diracKaehlerOp_sq_scalar ((Einvᵀ).mulVec k)]
    congr 1
    simp [metricCone, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  · intro κ hκ
    dsimp only
    have hsheared : metricCone shearedInvMetricZ2 ![κ, κ, 0] = 3 * κ ^ 2 := by
      simp [metricCone, shearedInvMetricZ2, Fin.sum_univ_three]
      ring
    have hdiag : metricCone (1 : Matrix (Fin 3) (Fin 3) ℝ) ![κ, κ, 0] = 2 * κ ^ 2 := by
      simp [metricCone, Fin.sum_univ_three]
      ring
    refine ⟨hsheared, hdiag, ?_⟩
    rw [hsheared, hdiag]
    have hκ2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
    field_simp [hκ2]
    ring

/-- Machine-checked proof of **Theorem V.3 (`Prop. V.4` & `V.5` / `Z4` & `Z5`)**. -/
theorem vdf_V_weizenboeck_torsion_fork_and_symanzik_quartic_cancellation :
    helicityPlusVec ≠ 0 ∧
    helicityMinusVec ≠ 0 ∧
    (∀ q z kz : ℝ,
      (weizenboeckTriad q z)ᵀ * weizenboeckTriad q z = 1 ∧
      (∀ a j : Fin 3,
        HasDerivAt (fun ζ => weizenboeckTriad q ζ a j) (weizenboeckTorsionZ q z a j) z) ∧
      (weizenboeckTriad q z)ᵀ * weizenboeckTorsionZ q z =
        !![ (0 : ℝ), -q, 0; q, 0, 0; 0, 0, 0 ] ∧
      (∑ a : Fin 3, ∑ j : Fin 3, (weizenboeckTorsionZ q z a j) ^ 2 = 2 * q ^ 2) ∧
      (weizenboeckFrameHelicityOp q z kz).mulVec helicityPlusVec =
        ((kz + q : ℝ) : ℂ) • helicityPlusVec ∧
      (weizenboeckFrameHelicityOp q z kz).mulVec helicityMinusVec =
        ((kz - q : ℝ) : ℂ) • helicityMinusVec ∧
      (weizenboeckExteriorOp q z kz).mulVec helicityPlusVec =
        (kz : ℂ) • helicityPlusVec ∧
      (weizenboeckExteriorOp q z kz).mulVec helicityMinusVec =
        (kz : ℂ) • helicityMinusVec ∧
      (q ≠ 0 → 0 < 2 * q ^ 2 ∧ (((kz + q : ℝ) : ℂ) - ((kz - q : ℝ) : ℂ)) ≠ 0)) ∧
    (∀ a k : ℝ,
      (9 / 8 : ℝ) * (k - a ^ 2 * k ^ 3 / 24) -
        (1 / 8 : ℝ) * (k - 9 * a ^ 2 * k ^ 3 / 24) = k ∧
      (4 / 3 : ℝ) * (k - a ^ 2 * k ^ 3 / 6) -
        (1 / 3 : ℝ) * (k - 4 * a ^ 2 * k ^ 3 / 6) = k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num [helicityPlusVec] at h0
  · intro h
    have h0 := congrFun h 0
    norm_num [helicityMinusVec] at h0
  · intro q z kz
    have hcs : Real.cos (q * z) ^ 2 + Real.sin (q * z) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (q * z)
    have hg : (weizenboeckTriad q z)ᵀ * weizenboeckTriad q z = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [weizenboeckTriad, Matrix.mul_apply, Fin.sum_univ_three]
      · linear_combination hcs
      · ring
      · ring
      · linear_combination hcs
    have hderiv :
        ∀ a j : Fin 3,
          HasDerivAt (fun ζ => weizenboeckTriad q ζ a j) (weizenboeckTorsionZ q z a j) z := by
      have hlin : HasDerivAt (fun ζ : ℝ => q * ζ) q z := by
        simpa using (hasDerivAt_id z).const_mul q
      have hcos : HasDerivAt (fun ζ : ℝ => Real.cos (q * ζ)) (-(q * Real.sin (q * z))) z :=
        (hlin.cos).congr_deriv (by ring)
      have hnsin : HasDerivAt (fun ζ : ℝ => -Real.sin (q * ζ)) (-(q * Real.cos (q * z))) z :=
        (hlin.sin.neg).congr_deriv (by ring)
      have hsin : HasDerivAt (fun ζ : ℝ => Real.sin (q * ζ)) (q * Real.cos (q * z)) z :=
        (hlin.sin).congr_deriv (by ring)
      intro a j
      fin_cases a <;> fin_cases j <;> simp [weizenboeckTriad, weizenboeckTorsionZ]
      · exact hcos
      · exact hnsin
      · exact hasDerivAt_const z 0
      · exact hsin
      · exact hcos
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_const z 0
      · exact hasDerivAt_const z 1
    have hmc :
        (weizenboeckTriad q z)ᵀ * weizenboeckTorsionZ q z =
          !![ (0 : ℝ), -q, 0; q, 0, 0; 0, 0, 0 ] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [weizenboeckTriad, weizenboeckTorsionZ, Matrix.mul_apply, Fin.sum_univ_three]
      · ring
      · linear_combination -q * hcs
      · linear_combination q * hcs
      · ring
    have hnorm : ∑ a : Fin 3, ∑ j : Fin 3, (weizenboeckTorsionZ q z a j) ^ 2 = 2 * q ^ 2 := by
      simp [weizenboeckTorsionZ, Fin.sum_univ_three]
      linear_combination 2 * q ^ 2 * hcs
    have hfp :
        (weizenboeckFrameHelicityOp q z kz).mulVec helicityPlusVec =
          ((kz + q : ℝ) : ℂ) • helicityPlusVec := by
      unfold weizenboeckFrameHelicityOp
      dsimp only
      rw [hmc]
      ext i
      fin_cases i <;>
        simp [helicityPlusVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination -(q : ℂ) * Complex.I_sq
      · ring
    have hfm :
        (weizenboeckFrameHelicityOp q z kz).mulVec helicityMinusVec =
          ((kz - q : ℝ) : ℂ) • helicityMinusVec := by
      unfold weizenboeckFrameHelicityOp
      dsimp only
      rw [hmc]
      ext i
      fin_cases i <;>
        simp [helicityMinusVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      · linear_combination (q : ℂ) * Complex.I_sq
      · ring
    have hep :
        (weizenboeckExteriorOp q z kz).mulVec helicityPlusVec =
          (kz : ℂ) • helicityPlusVec := by
      unfold weizenboeckExteriorOp
      dsimp only
      rw [hg]
      ext i
      fin_cases i <;>
        simp [helicityPlusVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hem :
        (weizenboeckExteriorOp q z kz).mulVec helicityMinusVec =
          (kz : ℂ) • helicityMinusVec := by
      unfold weizenboeckExteriorOp
      dsimp only
      rw [hg]
      ext i
      fin_cases i <;>
        simp [helicityMinusVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    refine ⟨hg, hderiv, hmc, hnorm, hfp, hfm, hep, hem, ?_⟩
    intro hq
    refine ⟨?_, ?_⟩
    · have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq
      linarith
    · intro hc
      have hre := congrArg Complex.re hc
      simp at hre
      apply hq
      linarith
  · intro a k
    constructor <;> ring

end ResearchProofs.Projects.VdfPaperV
