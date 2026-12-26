import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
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

private lemma mod5_div_step {x y z : ℤ}
    (h : 5 * (x ^ 4 + y ^ 4 + z ^ 4) = 3 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2) :
    5 ∣ x ∧ 5 ∣ y ∧ 5 ∣ z := by
  let s := x ^ 2 + y ^ 2 + z ^ 2
  have hs_mod : (3 * s ^ 2) % 5 = 0 := by
    rw [← h]
    omega
  have hr_cases : s % 5 = 0 := by
    have h0 : 0 ≤ s % 5 := Int.emod_nonneg s (by norm_num)
    have h5 : s % 5 < 5 := Int.emod_lt_of_pos s (by norm_num)
    have heq : s = 5 * (s / 5) + s % 5 := by omega
    set r := s % 5
    have hr_vals : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_vals with h_0 | h_1 | h_2 | h_3 | h_4
    · exact h_0
    · exfalso; rw [heq, h_1] at hs_mod; ring_nf at hs_mod; omega
    · exfalso; rw [heq, h_2] at hs_mod; ring_nf at hs_mod; omega
    · exfalso; rw [heq, h_3] at hs_mod; ring_nf at hs_mod; omega
    · exfalso; rw [heq, h_4] at hs_mod; ring_nf at hs_mod; omega
  have hs_dvd : 5 ∣ s := Int.dvd_of_emod_eq_zero hr_cases
  rcases hs_dvd with ⟨k, hk⟩
  have h4 : x ^ 4 + y ^ 4 + z ^ 4 = 5 * (3 * k ^ 2) := by
    have : 5 * (x ^ 4 + y ^ 4 + z ^ 4) = 5 * (5 * (3 * k ^ 2)) := by
      calc 5 * (x ^ 4 + y ^ 4 + z ^ 4) = 3 * s ^ 2 := h
        _ = 3 * (5 * k) ^ 2 := by rw [hk]
        _ = 5 * (5 * (3 * k ^ 2)) := by ring
    linarith
  have hpow4_mod : ∀ t : ℤ, (t ^ 4) % 5 = 0 ∨ (t ^ 4) % 5 = 1 := by
    intro t
    have h0 : 0 ≤ t % 5 := Int.emod_nonneg t (by norm_num)
    have h5 : t % 5 < 5 := Int.emod_lt_of_pos t (by norm_num)
    have heq : t = 5 * (t / 5) + t % 5 := by omega
    set r := t % 5
    have hr_vals : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_vals with h_0 | h_1 | h_2 | h_3 | h_4 <;>
      { rw [heq, ‹r = _›]; ring_nf; omega }
  have hpow4_zero : ∀ t : ℤ, (t ^ 4) % 5 = 0 → 5 ∣ t := by
    intro t ht
    have h0 : 0 ≤ t % 5 := Int.emod_nonneg t (by norm_num)
    have h5 : t % 5 < 5 := Int.emod_lt_of_pos t (by norm_num)
    have heq : t = 5 * (t / 5) + t % 5 := by omega
    set r := t % 5
    have hr_vals : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    apply Int.dvd_of_emod_eq_zero
    rcases hr_vals with h_0 | h_1 | h_2 | h_3 | h_4
    · exact h_0
    · exfalso; rw [heq, h_1] at ht; ring_nf at ht; omega
    · exfalso; rw [heq, h_2] at ht; ring_nf at ht; omega
    · exfalso; rw [heq, h_3] at ht; ring_nf at ht; omega
    · exfalso; rw [heq, h_4] at ht; ring_nf at ht; omega
  have hsum_mod : (x ^ 4 + y ^ 4 + z ^ 4) % 5 = 0 := by
    rw [h4]; omega
  rcases hpow4_mod x with hx0 | hx1 <;>
  rcases hpow4_mod y with hy0 | hy1 <;>
  rcases hpow4_mod z with hz0 | hz1
  · exact ⟨hpow4_zero x hx0, hpow4_zero y hy0, hpow4_zero z hz0⟩
  all_goals { exfalso; omega }

private lemma poly_eval_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, g i).eval z = ∑ i ∈ s, (g i).eval z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

private lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℂ) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma polyC_eq_zero_of_eval_nz (P : Polynomial ℂ)
    (hP : ∀ z : ℂ, z ≠ 0 → P.eval z = 0) : P = 0 := by
  by_contra hne
  let S : Finset ℂ := (Finset.range (P.natDegree + 1)).image (fun n : ℕ => (n : ℂ) + 1)
  have hcard : S.card = P.natDegree + 1 := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range _
    · intro a b hab
      have hre : ((a : ℂ) + 1).re = ((b : ℂ) + 1).re := congrArg Complex.re hab
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
      have : (a : ℝ) = (b : ℝ) := by linarith
      exact Nat.cast_injective this
  have hsub : S ⊆ P.roots.toFinset := by
    intro z hz
    simp only [S, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨n, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
    have hnz : (n : ℂ) + 1 ≠ 0 := by
      intro h0
      have hre : ((n : ℂ) + 1).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith
    exact hP ((n : ℂ) + 1) hnz
  have hle1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : P.roots.toFinset.card ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
  have hle3 : Multiset.card P.roots ≤ P.natDegree := Polynomial.card_roots' P
  omega

private lemma laurent1DC_eq_zero (S : Finset ℤ) (c : ℤ → ℂ)
    (heval : ∀ z : ℂ, z ≠ 0 → ∑ k ∈ S, c k * z ^ k = 0) :
    ∀ k ∈ S, c k = 0 := by
  by_cases hS : S.Nonempty
  · let m : ℤ := S.min' hS
    let P : Polynomial ℂ := ∑ k ∈ S, Polynomial.C (c k) * Polynomial.X ^ (k - m).toNat
    have hP0 : P = 0 := by
      apply polyC_eq_zero_of_eval_nz
      intro z hzne
      dsimp only [P]
      rw [poly_eval_finset_sum]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hshift : ∑ k ∈ S, c k * z ^ (k - m).toNat =
          z ^ (-m) * ∑ k ∈ S, c k * z ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hmk : m ≤ k := Finset.min'_le S k hk
        have hkm_nonneg : 0 ≤ k - m := sub_nonneg.mpr hmk
        have hpow : (z ^ (k - m).toNat : ℂ) = z ^ (k - m) := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hkm_nonneg]
        rw [hpow]
        have hzpow : z ^ (k - m) = z ^ (-m) * z ^ k := by
          rw [← zpow_add₀ hzne]
          congr 1
          omega
        rw [hzpow]
        ring
      rw [hshift, heval z hzne, mul_zero]
    intro k₀ hk₀
    have hm_le : m ≤ k₀ := Finset.min'_le S k₀ hk₀
    have hcoeff : P.coeff (k₀ - m).toNat = c k₀ := by
      dsimp only [P]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k hk hne
        have hmk : m ≤ k := Finset.min'_le S k hk
        have hne_nat : (k₀ - m).toNat ≠ (k - m).toNat := by
          intro heq
          have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr hm_le)
          have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr hmk)
          exact hne (by omega : k = k₀)
        simp [hne_nat]
      · intro hnot
        exact False.elim (hnot hk₀)
    rw [← hcoeff, hP0, Polynomial.coeff_zero]
  · intro k hk
    exact False.elim (hS ⟨k, hk⟩)

private lemma bivarLaurentC_eq_zero (F : (ℤ × ℤ) →₀ ℂ)
    (hF : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 → evalBivarLaurent F z w = 0) :
    F = 0 := by
  classical
  let R : Finset ℤ := F.support.image Prod.fst
  let T : Finset ℤ := F.support.image Prod.snd
  have hrewrite : ∀ z w : ℂ,
      evalBivarLaurent F z w =
        ∑ r ∈ R, (∑ s ∈ T, F (r, s) * w ^ s) * z ^ r := by
    intro z w
    unfold evalBivarLaurent Finsupp.sum
    have hsub : F.support ⊆ R ×ˢ T := by
      intro p hp
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro s _
      ring
    · intro p _ hpnot
      have h0 : F p = 0 := by
        by_contra hne
        exact hpnot (Finsupp.mem_support_iff.mpr hne)
      simp [h0]
  ext ⟨r₀, s₀⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hmem : (r₀, s₀) ∈ F.support
  · have hr₀ : r₀ ∈ R := Finset.mem_image_of_mem Prod.fst hmem
    have hs₀ : s₀ ∈ T := Finset.mem_image_of_mem Prod.snd hmem
    have hslice : ∀ w : ℂ, w ≠ 0 → ∑ s ∈ T, F (r₀, s) * w ^ s = 0 := by
      intro w hw
      have hz_all : ∀ z : ℂ, z ≠ 0 →
          ∑ r ∈ R, (∑ s ∈ T, F (r, s) * w ^ s) * z ^ r = 0 := by
        intro z hz
        rw [← hrewrite z w]
        exact hF z w hz hw
      exact laurent1DC_eq_zero R (fun r => ∑ s ∈ T, F (r, s) * w ^ s) hz_all r₀ hr₀
    exact laurent1DC_eq_zero T (fun s => F (r₀, s)) hslice s₀ hs₀
  · by_contra hne
    exact hmem (Finsupp.mem_support_iff.mpr hne)

private lemma polyC_coeff_top_of_bound (A : Polynomial ℂ) (d : ℕ)
    (hdeg : ∀ k : ℕ, d < k → A.coeff k = 0)
    (B : Polynomial ℂ) (hdegB : ∀ k : ℕ, d < k → B.coeff k = 0) :
    (A * B).coeff (d + d) = A.coeff d * B.coeff d := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d, d)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hnot_both : ¬ (i = d ∧ j = d) := fun ⟨hi', hj'⟩ => hne (Prod.ext hi' hj')
    by_cases hi : d < i
    · rw [hdeg i hi, zero_mul]
    · have hj : d < j := by omega
      rw [hdegB j hj, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

private lemma bivarC_jacobi_pos_max_contradiction
    (f : (ℤ × ℤ) →₀ ℂ)
    (hskew_coeff : ∀ r s : ℤ, f (s, r) = - f (r, s))
    (hjac : ∀ z w u : ℂ, z ≠ 0 → w ≠ 0 → u ≠ 0 →
      evalBivarLaurent f z w * evalBivarLaurent f (z * w) u +
      evalBivarLaurent f w u * evalBivarLaurent f (w * u) z +
      evalBivarLaurent f u z * evalBivarLaurent f (u * z) w = 0)
    (hf_ne : f ≠ 0)
    (hN_pos : 1 ≤ (f.support.image Prod.fst).max'
      (Finset.Nonempty.image (Finsupp.support_nonempty_iff.mpr hf_ne) Prod.fst)) :
    False := by
  classical
  have hsupp_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
  let R : Finset ℤ := f.support.image Prod.fst
  let T : Finset ℤ := f.support.image Prod.snd
  have hR_ne : R.Nonempty := hsupp_ne.image Prod.fst
  have hT_ne : T.Nonempty := hsupp_ne.image Prod.snd
  let N : ℤ := R.max' hR_ne
  have hN1 : 1 ≤ N := hN_pos
  have hfst_le : ∀ p ∈ f.support, p.1 ≤ N := fun p hp =>
    Finset.le_max' R p.1 (Finset.mem_image_of_mem Prod.fst hp)
  have hsnd_le : ∀ p ∈ f.support, p.2 ≤ N := by
    intro p hp
    have hswap_mem : (p.2, p.1) ∈ f.support := by
      rw [Finsupp.mem_support_iff] at hp ⊢
      intro h0
      rw [hskew_coeff p.1 p.2, neg_eq_zero] at h0
      exact hp h0
    exact hfst_le (p.2, p.1) hswap_mem
  let mmin : ℤ := min 0 (min (R.min' hR_ne) (T.min' hT_ne))
  let L : ℕ := (-mmin).toNat
  have hL_ge : ∀ p ∈ f.support, 0 ≤ p.1 + (L : ℤ) ∧ 0 ≤ p.2 + (L : ℤ) := by
    intro p hp
    have hm1 : mmin ≤ p.1 := le_trans (min_le_right _ _)
      (le_trans (min_le_left _ _) (Finset.min'_le R p.1 (Finset.mem_image_of_mem Prod.fst hp)))
    have hm2 : mmin ≤ p.2 := le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (Finset.min'_le T p.2 (Finset.mem_image_of_mem Prod.snd hp)))
    have hm0 : mmin ≤ 0 := min_le_left _ _
    have hL_val : (L : ℤ) = -mmin := Int.toNat_of_nonneg (by omega)
    omega
  have hNL_nonneg : 0 ≤ N + (L : ℤ) := by
    have hm0 : mmin ≤ 0 := min_le_left _ _
    have hL_val : (L : ℤ) = -mmin := Int.toNat_of_nonneg (by omega)
    omega
  let d : ℕ := (N + (L : ℤ)).toNat
  have hd_val : (d : ℤ) = N + (L : ℤ) := Int.toNat_of_nonneg hNL_nonneg
  let S_N : Finset ℤ := T.filter (fun s => f (N, s) ≠ 0)
  have hSN_ne : S_N.Nonempty := by
    have hN_mem : N ∈ R := Finset.max'_mem R hR_ne
    simp only [R, Finset.mem_image] at hN_mem
    rcases hN_mem with ⟨⟨r, s⟩, hp_mem, rfl⟩
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.snd hp_mem, ?_⟩⟩
    exact Finsupp.mem_support_iff.mp hp_mem
  let G : ℂ → ℂ := fun x => ∑ s ∈ T, f (N, s) * x ^ s
  have hG_not_all_zero : ∃ w₀ : ℂ, w₀ ≠ 0 ∧ G w₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    rcases hSN_ne with ⟨s₀, hs₀⟩
    have hs₀T : s₀ ∈ T := (Finset.mem_filter.mp hs₀).1
    have hs₀_ne : f (N, s₀) ≠ 0 := (Finset.mem_filter.mp hs₀).2
    exact hs₀_ne (laurent1DC_eq_zero T (fun s => f (N, s)) hall s₀ hs₀T)
  have hlead_eq : ∀ w u : ℂ, w ≠ 0 → u ≠ 0 → (w ^ N - u ^ N) * G w * G u = 0 := by
    intro w u hwne hune
    let P1 : Polynomial ℂ :=
      ∑ p ∈ f.support, Polynomial.C (f p * w ^ p.2) * Polynomial.X ^ (p.1 + (L : ℤ)).toNat
    let P2 : Polynomial ℂ :=
      ∑ p ∈ f.support, Polynomial.C (f p * w ^ p.1 * u ^ p.2) * Polynomial.X ^ (p.1 + (L : ℤ)).toNat
    let P3 : Polynomial ℂ :=
      Polynomial.C (evalBivarLaurent f w u) * Polynomial.X ^ L *
        ∑ p ∈ f.support, Polynomial.C (f p * (w * u) ^ p.1) * Polynomial.X ^ (p.2 + (L : ℤ)).toNat
    let P4 : Polynomial ℂ :=
      ∑ p ∈ f.support, Polynomial.C (f p * u ^ p.1) * Polynomial.X ^ (p.2 + (L : ℤ)).toNat
    let P5 : Polynomial ℂ :=
      ∑ p ∈ f.support, Polynomial.C (f p * u ^ p.1 * w ^ p.2) * Polynomial.X ^ (p.1 + (L : ℤ)).toNat
    let Q : Polynomial ℂ := P1 * P2 + P3 + P4 * P5
    have hQ_zero : Q = 0 := by
      apply polyC_eq_zero_of_eval_nz
      intro z hzne
      have hev1 : P1.eval z = z ^ L * evalBivarLaurent f z w := by
        dsimp only [P1, evalBivarLaurent, Finsupp.sum]
        rw [poly_eval_finset_sum, Finset.mul_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hnonneg := (hL_ge p hp).1
        have hpow : (z ^ (p.1 + (L : ℤ)).toNat : ℂ) = z ^ L * z ^ p.1 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ hzne, zpow_natCast]
          ring
        rw [hpow]; ring
      have hev2 : P2.eval z = z ^ L * evalBivarLaurent f (z * w) u := by
        dsimp only [P2, evalBivarLaurent, Finsupp.sum]
        rw [poly_eval_finset_sum, Finset.mul_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hnonneg := (hL_ge p hp).1
        have hpow : (z ^ (p.1 + (L : ℤ)).toNat : ℂ) = z ^ L * z ^ p.1 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ hzne, zpow_natCast]
          ring
        rw [hpow, mul_zpow]; ring
      have hev3 : P3.eval z = z ^ L * z ^ L * (evalBivarLaurent f w u * evalBivarLaurent f (w * u) z) := by
        dsimp only [P3, evalBivarLaurent, Finsupp.sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        rw [poly_eval_finset_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hsum : (∑ x ∈ f.support, f x * (w * u) ^ x.1 * z ^ (x.2 + (L : ℤ)).toNat) =
            z ^ L * ∑ x ∈ f.support, f x * (w * u) ^ x.1 * z ^ x.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro p hp
          have hnonneg := (hL_ge p hp).2
          have hpow : (z ^ (p.2 + (L : ℤ)).toNat : ℂ) = z ^ L * z ^ p.2 := by
            rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ hzne, zpow_natCast]
            ring
          rw [hpow]; ring
        rw [hsum]; ring
      have hev4 : P4.eval z = z ^ L * evalBivarLaurent f u z := by
        dsimp only [P4, evalBivarLaurent, Finsupp.sum]
        rw [poly_eval_finset_sum, Finset.mul_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hnonneg := (hL_ge p hp).2
        have hpow : (z ^ (p.2 + (L : ℤ)).toNat : ℂ) = z ^ L * z ^ p.2 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ hzne, zpow_natCast]
          ring
        rw [hpow]; ring
      have hev5 : P5.eval z = z ^ L * evalBivarLaurent f (u * z) w := by
        dsimp only [P5, evalBivarLaurent, Finsupp.sum]
        rw [poly_eval_finset_sum, Finset.mul_sum]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hnonneg := (hL_ge p hp).1
        have hpow : (z ^ (p.1 + (L : ℤ)).toNat : ℂ) = z ^ L * z ^ p.1 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_add₀ hzne, zpow_natCast]
          ring
        rw [hpow, mul_zpow]; ring
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, hev1, hev2, hev3, hev4, hev5]
      linear_combination (z ^ L * z ^ L) * hjac z w u hzne hwne hune
    have hbound1 : ∀ k : ℕ, d < k → P1.coeff k = 0 := by
      intro k hk
      dsimp only [P1]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      apply Finset.sum_eq_zero
      intro p hp
      have hpN := hfst_le p hp
      have hne : k ≠ (p.1 + (L : ℤ)).toNat := by omega
      simp [hne]
    have hbound2 : ∀ k : ℕ, d < k → P2.coeff k = 0 := by
      intro k hk
      dsimp only [P2]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      apply Finset.sum_eq_zero
      intro p hp
      have hpN := hfst_le p hp
      have hne : k ≠ (p.1 + (L : ℤ)).toNat := by omega
      simp [hne]
    have hbound4 : ∀ k : ℕ, d < k → P4.coeff k = 0 := by
      intro k hk
      dsimp only [P4]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      apply Finset.sum_eq_zero
      intro p hp
      have hpN := hsnd_le p hp
      have hne : k ≠ (p.2 + (L : ℤ)).toNat := by omega
      simp [hne]
    have hbound5 : ∀ k : ℕ, d < k → P5.coeff k = 0 := by
      intro k hk
      dsimp only [P5]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      apply Finset.sum_eq_zero
      intro p hp
      have hpN := hfst_le p hp
      have hne : k ≠ (p.1 + (L : ℤ)).toNat := by omega
      simp [hne]
    have hP3_top : P3.coeff (d + d) = 0 := by
      have hP3_eq : P3 = ∑ p ∈ f.support,
          Polynomial.C (evalBivarLaurent f w u * (f p * (w * u) ^ p.1)) *
            Polynomial.X ^ (L + (p.2 + (L : ℤ)).toNat) := by
        simp only [P3, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro p _
        ext k
        simp only [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
          Polynomial.coeff_X_pow]
        split_ifs <;> simp <;> omega
      rw [hP3_eq, poly_coeff_finset_sum]
      apply Finset.sum_eq_zero
      intro p hp
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hpN := hsnd_le p hp
      have hpL := (hL_ge p hp).2
      have hlt : L + (p.2 + (L : ℤ)).toNat < d + d := by omega
      have hne : d + d ≠ L + (p.2 + (L : ℤ)).toNat := ne_of_gt hlt
      simp [hne]
    have hP1_d : P1.coeff d = G w := by
      dsimp only [P1, G]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      have hsub : (f.support.filter (fun p : ℤ × ℤ => d = (p.1 + (L : ℤ)).toNat)) =
          ((T.filter (fun s => f (N, s) ≠ 0)).image (fun s => (N, s))) := by
        ext ⟨r, s⟩
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
        constructor
        · rintro ⟨hf_ne', hd_eq⟩
          have hr_ge : 0 ≤ r + (L : ℤ) := (hL_ge (r, s) (Finsupp.mem_support_iff.mpr hf_ne')).1
          have hrN : r = N := by omega
          subst hrN
          refine ⟨s, ⟨Finset.mem_image_of_mem Prod.snd (Finsupp.mem_support_iff.mpr hf_ne'), hf_ne'⟩, rfl⟩
        · rintro ⟨s', ⟨_, hf_ne'⟩, hpair⟩
          injection hpair with hrN hs_eq
          subst hrN hs_eq
          exact ⟨hf_ne', by omega⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_image (by intro a _ b _ h; injection h)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases h0 : f (N, s) = 0 <;> simp [h0]
    have hP2_d : P2.coeff d = w ^ N * G u := by
      dsimp only [P2, G]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      have hsub : (f.support.filter (fun p : ℤ × ℤ => d = (p.1 + (L : ℤ)).toNat)) =
          ((T.filter (fun s => f (N, s) ≠ 0)).image (fun s => (N, s))) := by
        ext ⟨r, s⟩
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
        constructor
        · rintro ⟨hf_ne', hd_eq⟩
          have hr_ge : 0 ≤ r + (L : ℤ) := (hL_ge (r, s) (Finsupp.mem_support_iff.mpr hf_ne')).1
          have hrN : r = N := by omega
          subst hrN
          refine ⟨s, ⟨Finset.mem_image_of_mem Prod.snd (Finsupp.mem_support_iff.mpr hf_ne'), hf_ne'⟩, rfl⟩
        · rintro ⟨s', ⟨_, hf_ne'⟩, hpair⟩
          injection hpair with hrN hs_eq
          subst hrN hs_eq
          exact ⟨hf_ne', by omega⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_image (by intro a _ b _ h; injection h)]
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases h0 : f (N, s) = 0 <;> simp [h0]
      ring
    have hP4_d : P4.coeff d = - G u := by
      dsimp only [P4, G]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      have hTR : T = R := by
        ext x
        simp only [T, R, Finset.mem_image, Finsupp.mem_support_iff]
        constructor
        · rintro ⟨⟨r, s⟩, hne, rfl⟩
          refine ⟨(s, r), ?_, rfl⟩
          intro h0; rw [hskew_coeff r s, neg_eq_zero] at h0; exact hne h0
        · rintro ⟨⟨r, s⟩, hne, rfl⟩
          refine ⟨(s, r), ?_, rfl⟩
          intro h0; rw [hskew_coeff r s, neg_eq_zero] at h0; exact hne h0
      have hsub : (f.support.filter (fun p : ℤ × ℤ => d = (p.2 + (L : ℤ)).toNat)) =
          ((T.filter (fun r => f (N, r) ≠ 0)).image (fun r => (r, N))) := by
        ext ⟨r, s⟩
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
        constructor
        · rintro ⟨hf_ne', hd_eq⟩
          have hs_ge : 0 ≤ s + (L : ℤ) := (hL_ge (r, s) (Finsupp.mem_support_iff.mpr hf_ne')).2
          have hsN : s = N := by omega
          subst hsN
          have hrR : r ∈ R := Finset.mem_image_of_mem Prod.fst (Finsupp.mem_support_iff.mpr hf_ne')
          rw [← hTR] at hrR
          have hNr_ne : f (N, r) ≠ 0 := by
            intro h0; rw [hskew_coeff N r, h0, neg_zero] at hf_ne'; exact hf_ne' rfl
          exact ⟨r, ⟨hrR, hNr_ne⟩, rfl⟩
        · rintro ⟨r', ⟨_, hNr_ne⟩, hpair⟩
          injection hpair with hr_eq hsN
          subst hr_eq hsN
          have hrN_ne : f (r', N) ≠ 0 := by
            intro h0; rw [hskew_coeff r' N, h0, neg_zero] at hNr_ne; exact hNr_ne rfl
          exact ⟨hrN_ne, by omega⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_image (by intro a _ b _ h; injection h)]
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      by_cases h0 : f (N, r) = 0
      · simp [h0]
      · simp [h0, hskew_coeff N r]
    have hP5_d : P5.coeff d = u ^ N * G w := by
      dsimp only [P5, G]
      rw [poly_coeff_finset_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      have hsub : (f.support.filter (fun p : ℤ × ℤ => d = (p.1 + (L : ℤ)).toNat)) =
          ((T.filter (fun s => f (N, s) ≠ 0)).image (fun s => (N, s))) := by
        ext ⟨r, s⟩
        simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
        constructor
        · rintro ⟨hf_ne', hd_eq⟩
          have hr_ge : 0 ≤ r + (L : ℤ) := (hL_ge (r, s) (Finsupp.mem_support_iff.mpr hf_ne')).1
          have hrN : r = N := by omega
          subst hrN
          refine ⟨s, ⟨Finset.mem_image_of_mem Prod.snd (Finsupp.mem_support_iff.mpr hf_ne'), hf_ne'⟩, rfl⟩
        · rintro ⟨s', ⟨_, hf_ne'⟩, hpair⟩
          injection hpair with hrN hs_eq
          subst hrN hs_eq
          exact ⟨hf_ne', by omega⟩
      rw [← Finset.sum_filter, hsub, Finset.sum_image (by intro a _ b _ h; injection h)]
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      by_cases h0 : f (N, s) = 0 <;> simp [h0]
      ring
    have hQ_coeff : Q.coeff (d + d) = 0 := by rw [hQ_zero, Polynomial.coeff_zero]
    simp only [Q, Polynomial.coeff_add,
      polyC_coeff_top_of_bound P1 d hbound1 P2 hbound2,
      polyC_coeff_top_of_bound P4 d hbound4 P5 hbound5,
      hP3_top, hP1_d, hP2_d, hP4_d, hP5_d] at hQ_coeff
    linear_combination hQ_coeff
  rcases hG_not_all_zero with ⟨w₀, hw₀, hGw₀⟩
  let tmin := T.min' hT_ne
  let P_G : Polynomial ℂ :=
    ∑ s ∈ T, Polynomial.C (f (N, s)) * Polynomial.X ^ (s - tmin).toNat
  let R_pow : Polynomial ℂ := Polynomial.X ^ N.toNat - Polynomial.C (w₀ ^ N)
  have hN_toNat_ne : N.toNat ≠ 0 := by omega
  have hR_pow_ne : R_pow ≠ 0 := by
    intro h0
    have hcoeff : R_pow.coeff N.toNat = 0 := by rw [h0, Polynomial.coeff_zero]
    simp only [R_pow, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_C] at hcoeff
    split_ifs at hcoeff with h0N
    · exact hN_toNat_ne h0N
    · simp at hcoeff
  have hProd_zero : R_pow * P_G = 0 := by
    apply polyC_eq_zero_of_eval_nz
    intro u hune
    simp only [R_pow, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    dsimp only [P_G]
    rw [poly_eval_finset_sum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have huN : (u ^ N.toNat : ℂ) = u ^ N := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    have hshift : ∑ s ∈ T, f (N, s) * u ^ (s - tmin).toNat = u ^ (-tmin) * G u := by
      dsimp [G]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      have hts : tmin ≤ s := Finset.min'_le T s hs
      have hpow : (u ^ (s - tmin).toNat : ℂ) = u ^ (-tmin) * u ^ s := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hts), ← zpow_add₀ hune]
        congr 1; omega
      rw [hpow]; ring
    rw [huN, hshift]
    have hlead := hlead_eq w₀ u hw₀ hune
    rcases mul_eq_zero.mp hlead with hleft | hGu
    · have hw_eq : w₀ ^ N - u ^ N = 0 := (mul_eq_zero.mp hleft).resolve_right hGw₀
      have hu_eq : u ^ N - w₀ ^ N = 0 := by linear_combination -hw_eq
      rw [hu_eq, zero_mul]
    · rw [hGu, mul_zero, mul_zero]
  have hPG_zero : P_G = 0 := (mul_eq_zero.mp hProd_zero).resolve_left hR_pow_ne
  rcases hSN_ne with ⟨s₀, hs₀⟩
  have hs₀T : s₀ ∈ T := (Finset.mem_filter.mp hs₀).1
  have hs₀_ne : f (N, s₀) ≠ 0 := (Finset.mem_filter.mp hs₀).2
  have hts₀ : tmin ≤ s₀ := Finset.min'_le T s₀ hs₀T
  have hcoeff : P_G.coeff (s₀ - tmin).toNat = f (N, s₀) := by
    dsimp only [P_G]
    rw [poly_coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s hs hne
      have hts : tmin ≤ s := Finset.min'_le T s hs
      have hne_nat : (s₀ - tmin).toNat ≠ (s - tmin).toNat := by
        intro heq
        have h1 := Int.toNat_of_nonneg (sub_nonneg.mpr hts₀)
        have h2 := Int.toNat_of_nonneg (sub_nonneg.mpr hts)
        exact hne (by omega : s = s₀)
      simp [hne_nat]
    · intro hnot
      exact False.elim (hnot hs₀T)
  rw [hPG_zero, Polynomial.coeff_zero] at hcoeff
  exact hs₀_ne hcoeff.symm

private lemma matrix_mul_eq_one_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hB_ne : B.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_ne
  have hBu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hB_unit
  rcases hBu with ⟨u, rfl⟩
  have hA_eq : A = ↑u⁻¹ := by
    calc A = A * ((u : Matrix (Fin n) (Fin n) ℝ) * ↑u⁻¹) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (A * (u : Matrix (Fin n) (Fin n) ℝ)) * ↑u⁻¹ := by rw [Matrix.mul_assoc]
      _ = ↑u⁻¹ := by rw [h, Matrix.one_mul]
  rw [hA_eq]
  exact Units.mul_inv u

/-- **Theorem III.1 (`Prop. III.3`, `III.4`, `III.5` / `VDF-146`, `151`, `153`, `161` + `Astra III-SPEC-P0-01`, `III-SPEC-R2-P0-01`):** -/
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n J0 B G0_inv Δ hΔ hL _ hsym
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    have h_proj : J0 * (G0_inv * J0ᵀ) = 1 :=
      matrix_mul_eq_one_comm (G0_inv * J0ᵀ) J0 (by rw [Matrix.mul_assoc]; exact hL)
    let J := fun u : ℝ => J0 + u • B
    let G := fun u : ℝ => (J u)ᵀ * (J u)
    change threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ = 0
    have hG_exp : ∀ u : ℝ, G u = J0ᵀ * J0 + u • (J0ᵀ * B + Bᵀ * J0) + (u ^ 2) • (Bᵀ * B) := by
      intro u
      dsimp [G, J]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hC1 : (1 / (2 * Δ)) • (G Δ - G (-Δ)) = J0ᵀ * B + Bᵀ * J0 := by
      rw [hG_exp Δ, hG_exp (-Δ)]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hΔ_ne]
      ring
    have hC2 : (1 / (2 * Δ ^ 2)) • (G Δ + G (-Δ) - (2 : ℝ) • G 0) = Bᵀ * B := by
      rw [hG_exp Δ, hG_exp (-Δ), hG_exp 0]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hΔ_ne]
      ring
    have hC1_L : J0ᵀ * B + Bᵀ * J0 = (2 : ℝ) • (Bᵀ * J0) := by
      rw [hsym, ← two_smul ℝ (Bᵀ * J0)]
    have hC1_R : J0ᵀ * B + Bᵀ * J0 = (2 : ℝ) • (J0ᵀ * B) := by
      rw [← hsym, ← two_smul ℝ (J0ᵀ * B)]
    unfold threeCutSchurResidual
    dsimp only []
    rw [hC1, hC2]
    apply sub_eq_zero.mpr
    symm
    have hL2 : (J0ᵀ * B + Bᵀ * J0) * G0_inv = (2 : ℝ) • (Bᵀ * J0 * G0_inv) := by
      rw [hC1_L, Matrix.smul_mul]
    rw [hL2, hC1_R]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hcore : Bᵀ * J0 * G0_inv * (J0ᵀ * B) = Bᵀ * B := by
      calc Bᵀ * J0 * G0_inv * (J0ᵀ * B)
          = Bᵀ * (J0 * (G0_inv * J0ᵀ)) * B := by simp only [Matrix.mul_assoc]
        _ = Bᵀ * 1 * B := by rw [h_proj]
        _ = Bᵀ * B := by rw [Matrix.mul_one]
    rw [hcore]
    norm_num
  · intro gA gB cA cB k qA r qB Δ hgA hgB hΔ
    dsimp only []
    have hgA_ne : gA ≠ 0 := ne_of_gt hgA
    have hgB_ne : gB ≠ 0 := ne_of_gt hgB
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    let D : ℝ → ℝ := fun u => gB + u * cB + u ^ 2 * qB
    let H : ℝ → ℝ := fun u => gA + u * cA + u ^ 2 * qA - (u * k + u ^ 2 * r) ^ 2 / D u
    let R0_clamp : ℝ := (qA - k ^ 2 / gB) - cA ^ 2 / (4 * gA)
    have hTendsto : Filter.Tendsto
        (fun δ : ℝ => scalarThreeCutResidual (H (-δ)) (H 0) (H δ) δ)
        (𝓝[>] (0 : ℝ))
        (𝓝 R0_clamp) := by
      let F : ℝ → ℝ := fun δ =>
        (qA - ((k + δ * r) ^ 2 / D δ + (k - δ * r) ^ 2 / D (-δ)) / 2) -
          (cA + δ * ((k - δ * r) ^ 2 / D (-δ) - (k + δ * r) ^ 2 / D δ) / 2) ^ 2 / (4 * gA)
      have hD_cont : ContinuousAt D 0 :=
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
          ((continuousAt_id.pow 2).mul continuousAt_const)
      have hDm_cont : ContinuousAt (fun δ : ℝ => D (-δ)) 0 :=
        (continuousAt_const.add (continuousAt_neg.mul continuousAt_const)).add
          ((continuousAt_neg.pow 2).mul continuousAt_const)
      have hD0_pos : 0 < D 0 := by dsimp [D]; linarith
      have hDm0_pos : 0 < (fun δ : ℝ => D (-δ)) 0 := by dsimp [D]; linarith
      have hD0_ne : D 0 ≠ 0 := ne_of_gt hD0_pos
      have hDm0_ne : (fun δ : ℝ => D (-δ)) 0 ≠ 0 := ne_of_gt hDm0_pos
      have h4gA_ne : (4 * gA : ℝ) ≠ 0 := by linarith
      have htwo_ne : (2 : ℝ) ≠ 0 := by norm_num
      have hq1 : ContinuousAt (fun δ : ℝ => (k + δ * r) ^ 2 / D δ) 0 :=
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2).div hD_cont hD0_ne
      have hq2 : ContinuousAt (fun δ : ℝ => (k - δ * r) ^ 2 / D (-δ)) 0 :=
        ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).pow 2).div hDm_cont hDm0_ne
      have hF_cont : ContinuousAt F 0 :=
        (continuousAt_const.sub ((hq1.add hq2).div continuousAt_const htwo_ne)).sub
          (((continuousAt_const.add
            ((continuousAt_id.mul (hq2.sub hq1)).div continuousAt_const htwo_ne)).pow 2).div
            continuousAt_const h4gA_ne)
      have hF0 : F 0 = R0_clamp := by
        dsimp [F, D, R0_clamp]
        field_simp [hgA_ne, hgB_ne]
        ring
      have hF_lim : Filter.Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 R0_clamp) := by
        rw [← hF0]
        exact hF_cont.tendsto.mono_left nhdsWithin_le_nhds
      have h_ev1 : {δ : ℝ | 0 < D δ} ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (hD_cont.tendsto (Ioi_mem_nhds hD0_pos))
      have h_ev2 : {δ : ℝ | 0 < D (-δ)} ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (hDm_cont.tendsto (Ioi_mem_nhds hDm0_pos))
      have h_ev3 : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
      have h_eq : F =ᶠ[𝓝[>] (0 : ℝ)]
          (fun δ : ℝ => scalarThreeCutResidual (H (-δ)) (H 0) (H δ) δ) := by
        filter_upwards [h_ev1, h_ev2, h_ev3] with δ hDδ hDmδ hδpos
        have hDδ_ne : D δ ≠ 0 := ne_of_gt hDδ
        have hDmδ_ne : D (-δ) ≠ 0 := ne_of_gt hDmδ
        have hδ_ne : δ ≠ 0 := ne_of_gt hδpos
        have hH0 : H 0 = gA := by dsimp [H, D]; ring
        unfold scalarThreeCutResidual
        rw [hH0]
        dsimp [F, H]
        field_simp [hδ_ne, hDδ_ne, hDmδ_ne, hgA_ne]
        ring
      exact hF_lim.congr' h_eq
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
    have hR_full : threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ 0 0 =
        qA - cA ^ 2 / (4 * gA) - k ^ 2 / (4 * gB) := by
      simp only [threeCutSchurResidual, G, G0_inv, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
      field_simp [hgA_ne, hgB_ne, hΔ_ne]
      ring
    have hR_free : scalarThreeCutResidual (G (-Δ) 0 0) (G 0 0 0) (G Δ 0 0) Δ =
        qA - cA ^ 2 / (4 * gA) := by
      simp only [scalarThreeCutResidual, G, Matrix.of_apply]
      norm_num
      field_simp [hgA_ne, hΔ_ne]
      ring
    refine ⟨hTendsto, ?_, ?_, ?_⟩
    · change scalarThreeCutResidual (G (-Δ) 0 0) (G 0 0 0) (G Δ 0 0) Δ -
          threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ 0 0 = k ^ 2 / (4 * gB)
      rw [hR_free, hR_full]; ring
    · change R0_clamp - threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ 0 0 =
          (-3 / 4 : ℝ) * (k ^ 2 / gB)
      rw [hR_full]; dsimp [R0_clamp]; ring
    · change (3 / 4 : ℝ) * scalarThreeCutResidual (G (-Δ) 0 0) (G 0 0 0) (G Δ 0 0) Δ +
          (1 / 4 : ℝ) * R0_clamp = threeCutSchurResidual (G (-Δ)) (G 0) (G Δ) G0_inv Δ 0 0
      rw [hR_free, hR_full]; dsimp [R0_clamp]; ring
  · intro Δ hΔ
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    have h1Δ_ne : 1 + Δ ^ 2 ≠ 0 := by positivity
    dsimp only []
    unfold scalarThreeCutResidual
    have hm : (-Δ) ^ 2 = Δ ^ 2 := by ring
    simp only [hm]
    field_simp [hΔ_ne, h1Δ_ne]
    ring
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [threeCutSchurResidual, hingeFlatGram, hingeSlopeB,
          Matrix.mul_apply, Function.swap, Fin.sum_univ_three]
    · ext i
      fin_cases i <;>
        norm_num [threeCutSchurResidual, markovKronComplete3, hingeFlatGram, hingeSlopeB,
          Matrix.mul_apply, Function.swap, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro n G0 C1 C2 G0_inv Δ σwSq hΔ _
    have hΔ_ne : Δ ≠ 0 := ne_of_gt hΔ
    dsimp only []
    have hW : (1 / (2 * Δ ^ 2)) •
        ((G0 + Δ • C1 + (Δ ^ 2) • C2 + σwSq • C2) +
         (G0 + (-Δ) • C1 + ((-Δ) ^ 2) • C2 + σwSq • C2) -
         (2 : ℝ) • (G0 + (0 : ℝ) • C1 + ((0 : ℝ) ^ 2) • C2 + σwSq • C2)) = C2 := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hΔ_ne]
      ring
    refine ⟨hW, ?_, ?_⟩
    · rw [hW]
      simp only [add_sub_cancel_right]
    · rw [hW, add_sub_cancel_right]
      ext i j
      have hdiff :
          (G0 + Δ • C1 + (Δ ^ 2) • C2 + σwSq • C2) -
          (G0 + (-Δ) • C1 + ((-Δ) ^ 2) • C2 + σwSq • C2) =
          (G0 + Δ • C1 + (Δ ^ 2) • C2) -
          (G0 + (-Δ) • C1 + ((-Δ) ^ 2) • C2) := by
        ext r s; simp
      simp only [threeCutSchurResidual, hdiff, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      field_simp [hΔ_ne]
      ring

/-- **Theorem III.2 (`Prop. III.7`, `III.8`, `VDF-171`, `184`, `187`, `207` + `Astra P0-PAPER-02`, `P0-XXVI-02`, `III-SPEC-P0-02`):** -/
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hbar00 hd
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hm1_pos : 0 < (d : ℝ) - 1 := by linarith
    have hm2_pos : 0 < (d : ℝ) - 2 := by linarith
    have hm1_ne : (d : ℝ) - 1 ≠ 0 := ne_of_gt hm1_pos
    have hm2_ne : (d : ℝ) - 2 ≠ 0 := ne_of_gt hm2_pos
    dsimp only []
    have hh00 : hbar00 - (1 / 2 : ℝ) * ((2 / ((d : ℝ) - 1)) * hbar00) =
        (((d : ℝ) - 2) / ((d : ℝ) - 1)) * hbar00 := by
      field_simp [hm1_ne]; ring
    have hhii : (1 / 2 : ℝ) * ((2 / ((d : ℝ) - 1)) * hbar00) =
        (1 / ((d : ℝ) - 1)) * hbar00 := by
      field_simp [hm1_ne]
    refine ⟨?_, hh00, hhii, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hm1_ne]; ring
    · rw [hh00, hhii]; field_simp [hm1_ne]
    · intro hbar_ne
      have hh00_ne : hbar00 - (1 / 2 : ℝ) * ((2 / ((d : ℝ) - 1)) * hbar00) ≠ 0 := by
        rw [hh00]
        exact mul_ne_zero (div_ne_zero hm2_ne hm1_ne) hbar_ne
      refine ⟨hh00_ne, ?_⟩
      rw [hh00, hhii]
      field_simp [hm1_ne, hm2_ne, hbar_ne]
    · intro γ'
      constructor
      · intro h0
        have : ((d : ℝ) - 2) * γ' = 1 := by linarith
        exact (eq_div_iff hm2_ne).mpr (by linarith)
      · rintro rfl
        field_simp [hm2_ne]; ring
    · constructor
      · intro hγ
        have : (d : ℝ) - 2 = 1 := by
          have := (div_eq_one_iff_eq hm2_ne).mp hγ
          linarith
        have hd_eq : (d : ℝ) = 3 := by linarith
        exact_mod_cast hd_eq
      · rintro rfl
        norm_num
    · have : 1 / ((d : ℝ) - 2) - 1 / ((d : ℝ) - 1) =
          1 / (((d : ℝ) - 2) * ((d : ℝ) - 1)) := by
        field_simp [hm1_ne, hm2_ne]; ring
      rw [this]
      positivity
  · intro γ'
    norm_num
  · intro d pSq sigmaIr hd hpSq hsig
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hm2_ne : (d : ℝ) - 2 ≠ 0 := by linarith
    have hsum_ne : pSq + sigmaIr ≠ 0 := ne_of_gt (by linarith)
    dsimp only []
    field_simp [hm2_ne]
  · intro d pSq sigmaIr θ omegaSq hd _ _ hθ DR hdisp
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hDR : DR = (d : ℝ) + 1 := rfl
    set c := (DR - 2) * (1 - θ)
    have hc_pos : 0 < c := by
      dsimp [c]
      rw [hDR]
      exact mul_pos (by linarith) (by linarith)
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have homega : omegaSq = pSq - ((1 - DR * θ) / c) * sigmaIr := by
      have h1 : c * (omegaSq - pSq) = - ((1 - DR * θ) * sigmaIr) := by linarith
      have h2 : omegaSq - pSq = - ((1 - DR * θ) * sigmaIr) / c :=
        (eq_div_iff hc_ne).mpr (by linarith)
      have h3 : - ((1 - DR * θ) * sigmaIr) / c =
          - (((1 - DR * θ) / c) * sigmaIr) := by ring
      linarith
    rw [homega]
    exact sub_nonneg
  · norm_num

/-- **Theorem III.3 (`Prop. III.8(c)` / `VDF-188` + `Astra P1-PAPER-10`):** -/
theorem vdf_III_single_shell_cubic_isotropy_impossibility_and_two_shell_cure :
    (∀ x y z : ℤ,
      5 * (x ^ 4 + y ^ 4 + z ^ 4) = 3 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 →
      x = 0 ∧ y = 0 ∧ z = 0) ∧
    (∀ w₁ w₂ : ℝ,
      (w₁ + 4 * w₂ = 1 ∧ 12 * w₂ = 2 * (w₁ + 4 * w₂)) ↔
      (w₁ = 1 / 3 ∧ w₂ = 1 / 6)) := by
  constructor
  · have hdesc : ∀ (m : ℕ) (x y z : ℤ),
        x.natAbs + y.natAbs + z.natAbs = m →
        5 * (x ^ 4 + y ^ 4 + z ^ 4) = 3 * (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 →
        x = 0 ∧ y = 0 ∧ z = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro x y z hm heq
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have hx0 : x.natAbs = 0 := by omega
          have hy0 : y.natAbs = 0 := by omega
          have hz0 : z.natAbs = 0 := by omega
          exact ⟨Int.natAbs_eq_zero.mp hx0, Int.natAbs_eq_zero.mp hy0, Int.natAbs_eq_zero.mp hz0⟩
        · rcases mod5_div_step heq with ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩
          have heq' : 5 * (x' ^ 4 + y' ^ 4 + z' ^ 4) = 3 * (x' ^ 2 + y' ^ 2 + z' ^ 2) ^ 2 := by
            have : 625 * (5 * (x' ^ 4 + y' ^ 4 + z' ^ 4)) =
                625 * (3 * (x' ^ 2 + y' ^ 2 + z' ^ 2) ^ 2) := by
              linear_combination heq
            linarith
          have habs_x : (5 * x').natAbs = 5 * x'.natAbs := by
            rw [Int.natAbs_mul]; rfl
          have habs_y : (5 * y').natAbs = 5 * y'.natAbs := by
            rw [Int.natAbs_mul]; rfl
          have habs_z : (5 * z').natAbs = 5 * z'.natAbs := by
            rw [Int.natAbs_mul]; rfl
          let m' := x'.natAbs + y'.natAbs + z'.natAbs
          have hm_eq : m = 5 * m' := by
            dsimp [m']; omega
          have hm'_lt : m' < m := by omega
          rcases ih m' hm'_lt x' y' z' rfl heq' with ⟨rfl, rfl, rfl⟩
          simp
    intro x y z heq
    exact hdesc (x.natAbs + y.natAbs + z.natAbs) x y z rfl heq
  · intro w₁ w₂
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      norm_num

/-- **Theorem III.4 (`Part XXVI` / `VDF-197a`, `200`, `208a.1` + `Astra III-SPEC-P0-03`):** -/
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
  refine ⟨?_, ?_, ?_⟩
  · intro a u v x ha
    refine ⟨?_, ?_, ?_⟩
    · unfold stagDiff stagAvg
      field_simp [ha]; ring
    · unfold stagDiff stagAvg
      field_simp [ha]; ring
    · unfold stagAvgDual stagAvg stagDiffDual stagDiff
      have h1 : x - 1 + 1 = x := by omega
      simp only [h1]
      field_simp [ha]; ring
  · intro d a Φ v ha
    unfold latLaplacian latGradSqEnergy
    have hcancel : ∀ X : ℝ, 2 * ((1 / 2 : ℝ) * X) = X := fun X => by ring
    rw [hcancel, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    field_simp [ha]
    ring
  · intro f hskew hjac
    classical
    have hskew_coeff : ∀ r s : ℤ, f (s, r) = - f (r, s) := by
      let eSwap : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodComm ℤ ℤ
      let fSwap : (ℤ × ℤ) →₀ ℂ := f.embDomain eSwap.toEmbedding
      have heval_swap : ∀ z w : ℂ, evalBivarLaurent fSwap z w = evalBivarLaurent f w z := by
        intro z w
        unfold evalBivarLaurent
        rw [Finsupp.sum_embDomain]
        refine Finsupp.sum_congr ?_
        intro p _
        dsimp [eSwap]
        ring
      have hsum0 : f + fSwap = 0 := by
        apply bivarLaurentC_eq_zero
        intro z w hz hw
        unfold evalBivarLaurent
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
        change evalBivarLaurent f z w + evalBivarLaurent fSwap z w = 0
        rw [heval_swap, hskew z w hz hw]
        ring
      intro r s
      have hpt : (f + fSwap) (s, r) = 0 := by rw [hsum0]; rfl
      have hswap_pt : fSwap (s, r) = f (r, s) := by
        have : (s, r) = eSwap.toEmbedding (r, s) := rfl
        rw [this, Finsupp.embDomain_apply_self]
      simp only [Finsupp.coe_add, Pi.add_apply, hswap_pt] at hpt
      linear_combination hpt
    by_contra hf_ne
    have hsupp_ne : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
    let R : Finset ℤ := f.support.image Prod.fst
    have hR_ne : R.Nonempty := hsupp_ne.image Prod.fst
    by_cases hpos : 1 ≤ R.max' hR_ne
    · exact bivarC_jacobi_pos_max_contradiction f hskew_coeff hjac hf_ne hpos
    · let eNeg : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.neg (ℤ × ℤ)
      let fInv : (ℤ × ℤ) →₀ ℂ := f.embDomain eNeg.toEmbedding
      have hfInv_ne : fInv ≠ 0 := by
        intro h0
        apply hf_ne
        ext p
        have : fInv (eNeg.toEmbedding p) = 0 := by rw [h0]; rfl
        rw [Finsupp.embDomain_apply_self] at this
        exact this
      have heval_inv : ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
          evalBivarLaurent fInv z w = evalBivarLaurent f z⁻¹ w⁻¹ := by
        intro z w _ _
        unfold evalBivarLaurent
        rw [Finsupp.sum_embDomain]
        refine Finsupp.sum_congr ?_
        intro p _
        change f p * z ^ (-p.1) * w ^ (-p.2) = f p * (z⁻¹) ^ p.1 * (w⁻¹) ^ p.2
        rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow]
      have hskew_inv : ∀ r s : ℤ, fInv (s, r) = - fInv (r, s) := by
        intro r s
        have h1 : fInv (s, r) = f (-s, -r) := by
          have : (s, r) = eNeg.toEmbedding (-s, -r) := by ext <;> simp [eNeg]
          rw [this, Finsupp.embDomain_apply_self]
        have h2 : fInv (r, s) = f (-r, -s) := by
          have : (r, s) = eNeg.toEmbedding (-r, -s) := by ext <;> simp [eNeg]
          rw [this, Finsupp.embDomain_apply_self]
        rw [h1, h2, hskew_coeff (-r) (-s)]
      have hjac_inv : ∀ z w u : ℂ, z ≠ 0 → w ≠ 0 → u ≠ 0 →
          evalBivarLaurent fInv z w * evalBivarLaurent fInv (z * w) u +
          evalBivarLaurent fInv w u * evalBivarLaurent fInv (w * u) z +
          evalBivarLaurent fInv u z * evalBivarLaurent fInv (u * z) w = 0 := by
        intro z w u hz hw hu
        rw [heval_inv z w hz hw, heval_inv (z * w) u (mul_ne_zero hz hw) hu,
            heval_inv w u hw hu, heval_inv (w * u) z (mul_ne_zero hw hu) hz,
            heval_inv u z hu hz, heval_inv (u * z) w (mul_ne_zero hu hz) hw]
        have hzw : (z * w)⁻¹ = z⁻¹ * w⁻¹ := by rw [mul_inv_rev, mul_comm]
        have hwu : (w * u)⁻¹ = w⁻¹ * u⁻¹ := by rw [mul_inv_rev, mul_comm]
        have huz : (u * z)⁻¹ = u⁻¹ * z⁻¹ := by rw [mul_inv_rev, mul_comm]
        rw [hzw, hwu, huz]
        exact hjac z⁻¹ w⁻¹ u⁻¹ (inv_ne_zero hz) (inv_ne_zero hw) (inv_ne_zero hu)
      have hN_inv : 1 ≤ (fInv.support.image Prod.fst).max'
          (Finset.Nonempty.image (Finsupp.support_nonempty_iff.mpr hfInv_ne) Prod.fst) := by
        rcases hsupp_ne with ⟨⟨r₀, s₀⟩, hp₀⟩
        have hnot00 : ¬ (r₀ = 0 ∧ s₀ = 0) := by
          rintro ⟨rfl, rfl⟩
          have h00 := hskew_coeff 0 0
          have h2f : (2 : ℂ) * f (0, 0) = 0 := by linear_combination h00
          have hf00 : f (0, 0) = 0 := (mul_eq_zero.mp h2f).resolve_left (by norm_num)
          exact (Finsupp.mem_support_iff.mp hp₀) hf00
        have hex_neg : ∃ p ∈ f.support, p.1 ≤ -1 := by
          by_cases hr0 : r₀ = 0
          · have hs0_ne : s₀ ≠ 0 := fun hs => hnot00 ⟨hr0, hs⟩
            have hswap_mem : (s₀, r₀) ∈ f.support := by
              rw [Finsupp.mem_support_iff] at hp₀ ⊢
              intro h0
              rw [hskew_coeff r₀ s₀, neg_eq_zero] at h0
              exact hp₀ h0
            have hs_le0 : s₀ ≤ 0 := le_trans (Finset.le_max' R s₀ (Finset.mem_image_of_mem Prod.fst hswap_mem)) (by omega)
            exact ⟨(s₀, r₀), hswap_mem, by omega⟩
          · have hr_le0 : r₀ ≤ 0 := le_trans (Finset.le_max' R r₀ (Finset.mem_image_of_mem Prod.fst hp₀)) (by omega)
            exact ⟨(r₀, s₀), hp₀, by omega⟩
        rcases hex_neg with ⟨p, hp_mem, hp_lt⟩
        have hp_inv_mem : (-p.1, -p.2) ∈ fInv.support := by
          rw [Finsupp.mem_support_iff]
          have : (-p.1, -p.2) = eNeg.toEmbedding p := rfl
          rw [this, Finsupp.embDomain_apply_self]
          exact Finsupp.mem_support_iff.mp hp_mem
        have hle := Finset.le_max' (fInv.support.image Prod.fst) (-p.1)
          (Finset.mem_image_of_mem Prod.fst hp_inv_mem)
        omega
      exact bivarC_jacobi_pos_max_contradiction fInv hskew_inv hjac_inv hfInv_ne hN_inv

end ResearchProofs.Projects.VdfPaperIII
