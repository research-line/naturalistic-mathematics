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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperV

/-!
# Naturalistic Mathematics V: One Common Geometry for Different Fields (`Spec.lean`, v2)

Formal specification for Pipeline 6 (`.LEAN`, `leanprover/lean4:v4.36.0`) covering the
core algebraic theorems of Volume V (`Z0`–`Z5` witness matrix of Route `R13.1`):

1. `vdf_V_cartan_wilson_so3_metric_invariance_and_conformal_fork` (`Prop. V.1`, `Z0` & `Z1`):
   Exact local `O(3)/SO(3)` gauge invariance of the Cartan–Wilson triad metric `(R E)ᵀ (R E) = Eᵀ E`,
   exact inverse-metric duality `(Eᵀ E) (E⁻¹ E⁻¹ᵀ) = I₃`, exact identity holonomy around 4-vertex
   flat transporter plaquettes, and the `3+1` conformal weight fork (`Ω⁴ · Ω⁻² · Ω⁻² = 1` for
   Maxwell vs. `Ω⁴ · Ω⁻² = Ω² ≠ 1` for Scalar).
2. `vdf_V_sheared_principal_symbol_universality` (`Prop. V.2`, `Z2`):
   Universal principal-symbol coincidence across Scalar (`metricCone`), Maxwell (`maxwellCurlOp`
   zero longitudinal mode + exact `metricCone` eigenvalue identity on every metric-Gauss transverse
   covector `A`, hence on every non-zero transverse polarization `A ≠ 0`), and `8`-component
   exterior Dirac–Kähler (`diracKaehlerOp(q)² = |q|² I₈ = metricCone(Einv * Einvᵀ, k) I₈` for
   `q_a = (Einvᵀ k)_a = ∑_i (E⁻¹)_i^a k_i`, with `extWedge² = 0`), plus the explicit `Z2` sheared
   triad witness (`g^{12} = 1/2`, `3 κ²` vs. `2 κ²` diagonal foil).
3. `vdf_V_weizenboeck_torsion_fork_and_symanzik_quartic_cancellation` (`Prop. V.4` & `V.5`,
   `Z4` & `Z5`):
   Exact Euclidean metric `E_hel(q,z)ᵀ E_hel(q,z) = I₃`, exact `HasDerivAt` verification of the
   Cartan torsion matrix `T_{3 j}^a = ∂_z E_hel(q,z)_{a,j}`, internal Maurer–Cartan screw generator
   `E_helᵀ ∂_z E_hel = q J_z`, strictly positive Cartan torsion norm-squared `2 q² > 0` (`q ≠ 0`),
   and explicit complex eigenvalue splitting of the frame-coupled transport operator
   `weizenboeckFrameHelicityOp(q,z,kz) = kz I₃ - i (E_helᵀ ∂_z E_hel)` (`kz ± q`, splitting `2 q ≠ 0`
   on non-zero circular helicity modes `v_± = (1, ∓ i, 0)ᵀ`) versus exact eigenvalue degeneracy
   (`kz` on both `v_+` and `v_-`) of the metric-only exterior operator
   `weizenboeckExteriorOp(q,z,kz) = kz (E_helᵀ E_hel)`, paired with exact cubic Taylor-polynomial
   coefficient cancellation for staggered `(9/8, -1/8)` half-step and `(4/3, -1/3)` full-step
   Symanzik combinations (trigonometric remainder bounds and 4-species grid dispersion curves are
   proved separately in the manuscript).
-/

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
`Λ*(ℝ³) = Λ⁰ ⊕ Λ¹ ⊕ Λ² ⊕ Λ³` ordered as `(1; e₁, e₂, e₃; e₂∧e₃, e₃∧e₁, e₁∧e₂; e₁∧e₂∧e₃)`
in the internal orthonormal triad frame `q_a = ∑_i (E⁻¹)_{i,a} k_i` (`Prop. V.2`). -/
def extWedge (q : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![ 0,     0,     0,     0,    0,    0,    0, 0;
      q 0,   0,     0,     0,    0,    0,    0, 0;
      q 1,   0,     0,     0,    0,    0,    0, 0;
      q 2,   0,     0,     0,    0,    0,    0, 0;
      0,     0,    -q 2,   q 1,  0,    0,    0, 0;
      0,     q 2,   0,    -q 0,  0,    0,    0, 0;
      0,    -q 1,   q 0,   0,    0,    0,    0, 0;
      0,     0,     0,     0,    q 0,  q 1,  q 2, 0 ]

/-- Symmetric `8 × 8` Dirac–Kähler principal-symbol operator `D_DK(q) = (q ∧ ·) + (q ∧ ·)ᵀ`
on `Λ*(ℝ³)` (`Becher–Joos 1982`, `Prop. V.2`). Note `(i(A - Aᵀ))² = -(A - Aᵀ)² = A Aᵀ + Aᵀ A =
(A + Aᵀ)²` whenever `A² = 0`. -/
def diracKaehlerOp (q : Fin 3 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  extWedge q + (extWedge q)ᵀ

/-- Explicit non-diagonal sheared inverse spatial metric of witness `Z2`
(`g^{11} = g^{22} = g^{33} = 1, g^{12} = g^{21} = 1/2`). -/
noncomputable def shearedInvMetricZ2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 1,         (1 / 2 : ℝ), 0;
      (1 / 2 : ℝ), 1,         0;
      0,         0,           1 ]

/-- Weizenböck helical triad `E_hel(q, z)` (`E_{a, i} = e_i^a`, columns = `e₁(z), e₂(z), e₃(z)`)
rotating at pitch `q` along the `z`-axis (`Prop. V.4`, `Z4`). -/
noncomputable def weizenboeckTriad (q z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ Real.cos (q * z), -Real.sin (q * z), 0;
      Real.sin (q * z),  Real.cos (q * z), 0;
      0,                 0,                1 ]

/-- Exact `z`-derivative Cartan torsion matrix `T_{3 j}^a(q, z) = ∂_z (E_hel(q, z)_{a, j})`
in the teleparallel Weizenböck frame (`ω = 0`, `Prop. V.4`, `Z4`). -/
noncomputable def weizenboeckTorsionZ (q z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ -q * Real.sin (q * z), -q * Real.cos (q * z), 0;
       q * Real.cos (q * z), -q * Real.sin (q * z), 0;
       0,                     0,                    0 ]

/-- Frame-coupled 1D helical transport operator along `z` in internal triad coordinates:
`H_frame(q, z, k_z) = k_z I₃ - i (E_hel(q, z)ᵀ ∂_z E_hel(q, z))` (`Prop. V.4`, `Z4`),
built directly from `weizenboeckTriad` and `weizenboeckTorsionZ`. -/
noncomputable def weizenboeckFrameHelicityOp (q z kz : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let mcGen := (weizenboeckTriad q z)ᵀ * weizenboeckTorsionZ q z
  ((kz : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) -
    Complex.I • mcGen.map (algebraMap ℝ ℂ)

/-- Metric-only exterior comparison operator along `z`:
`H_ext(q, z, k_z) = k_z (E_hel(q, z)ᵀ E_hel(q, z))` (`Prop. V.4`, `Z4`), which depends solely on
the induced Riemannian metric `G(q, z) = E_helᵀ E_hel` and ignores frame torsion. -/
noncomputable def weizenboeckExteriorOp (q z kz : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let gMat := (weizenboeckTriad q z)ᵀ * weizenboeckTriad q z
  (kz : ℂ) • gMat.map (algebraMap ℝ ℂ)

/-- Non-zero positive-helicity circular polarization mode `v_+ = (1, -i, 0)ᵀ ∈ ℂ³` (`Prop. V.4`). -/
def helicityPlusVec : Fin 3 → ℂ :=
  ![1, -Complex.I, 0]

/-- Non-zero negative-helicity circular polarization mode `v_- = (1, +i, 0)ᵀ ∈ ℂ³` (`Prop. V.4`). -/
def helicityMinusVec : Fin 3 → ℂ :=
  ![1, Complex.I, 0]

/-- **Theorem V.1 (`Prop. V.1` / `Z0` & `Z1`):**
(a) Local `O(3)/SO(3)` frame invariance `(R * E)ᵀ * (R * E) = Eᵀ * E` whenever `Rᵀ * R = 1`,
inverse-metric duality `(Eᵀ * E) * (Einv * Einvᵀ) = 1` whenever `E * Einv = 1 ∧ Einv * E = 1`,
and flat vertex-gauge transporter holonomy around any 4-corner plaquette equals `I₃`.
(b) `3+1` conformal weight fork: for `Ω > 0` (`Ω ≠ 1`), Maxwell density weight
`Ω^4 * (Ω^2)⁻¹ * (Ω^2)⁻¹ = 1` whereas scalar density weight `Ω^4 * (Ω^2)⁻¹ = Ω^2 ≠ 1`. -/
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
  sorry

/-- **Theorem V.2 (`Prop. V.2` / `Z2` — Principal-Symbol Universality Across Spin Sectors):**
(a) Maxwell longitudinal gauge mode: `(maxwellCurlOp Ginv k).mulVec k = 0` for every `Ginv` and `k`.
(b) Maxwell transverse cone universality: every covector `A` satisfying the metric Gauss law
`∑ m, ∑ p, Ginv m p * k p * A m = 0` satisfies `(maxwellCurlOp Ginv k).mulVec A =
(metricCone Ginv k) • A` (making every non-zero Gauss-transverse `A ≠ 0` an eigenvector with
eigenvalue `metricCone Ginv k`, i.e., zero principal-symbol polarization birefringence).
(c) Nilpotency `extWedge(q)² = 0` and exact `8 × 8` Dirac–Kähler square universality: for every
inverse triad `Einv` (`Ginv = Einv * Einvᵀ`, `q = Einvᵀ.mulVec k`), `(diracKaehlerOp q)² =
metricCone (Einv * Einvᵀ) k • I₈`.
(d) Sheared `Z2` witness (`g^{12} = 1/2`): along `k = (κ, κ, 0)` (`κ ≠ 0`), the true sheared cone
equals `3 κ²` whereas the diagonal-only cell approximation gives `2 κ²` (`1/3` relative defect). -/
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
  sorry

/-- **Theorem V.3 (`Prop. V.4` & `V.5` / `Z4` & `Z5`):**
(a) Weizenböck helical torsion fork (`Z4`): `weizenboeckTriad q z` induces the exact flat
Euclidean metric `I₃` everywhere (`Eᵀ E = I₃`), its verified `z`-derivative `weizenboeckTorsionZ q z`
gives internal Maurer–Cartan screw generator `Eᵀ ∂_z E = !![0, -q, 0; q, 0, 0; 0, 0, 0]` and
Frobenius torsion norm-squared `2 q² > 0` (`q ≠ 0`), and on the two non-zero circular helicity
vectors `helicityPlusVec = (1, -i, 0)ᵀ` and `helicityMinusVec = (1, i, 0)ᵀ`, the frame-coupled
operator `weizenboeckFrameHelicityOp q z kz` has distinct eigenvalues `kz + q` and `kz - q`
(non-zero eigenvalue gap `((kz + q : ℂ) - (kz - q : ℂ)) = (2 * q : ℂ) ≠ 0` whenever `q ≠ 0`),
whereas the metric-only exterior operator `weizenboeckExteriorOp q z kz` has identical degenerate
eigenvalue `kz` on both `helicityPlusVec` and `helicityMinusVec`.
(b) Cubic Taylor-coefficient cancellation of Symanzik combinations (`Z5`): staggered half-step
weights `(9/8, -1/8)` applied to `k - a² k³ / 24` and `k - 9 a² k³ / 24`, and full-step weights
`(4/3, -1/3)` applied to `k - a² k³ / 6` and `k - 4 a² k³ / 6`, cancel the cubic `a² k³` Taylor
term identically for all `a, k ∈ ℝ`. -/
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
  sorry

end ResearchProofs.Projects.VdfPaperV
