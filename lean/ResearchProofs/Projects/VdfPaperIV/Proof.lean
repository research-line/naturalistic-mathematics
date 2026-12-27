import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperIV

/-- Joint resolution `R(n) = lcm {d ∈ {1,…,n-1} : d ∣ n}` of all proper continuation-stable
quotients of an `n`-state cyclic clock (`VDF-030`). -/
def properDivisorLcm (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter (fun d => d ∣ n)).lcm id

/-- Band-limited joint resolution `R_B(n) = lcm {d ∈ {1,…,n-1} : d ∣ n ∧ d ≤ B}` of all
proper continuation-stable clock quotients with period at most `B` (`Prop. IV.2`, `NM4-001`). -/
def bandDivisorLcm (n B : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter (fun d => d ∣ n ∧ d ≤ B)).lcm id

/-- Full positive divisor set `{d ∈ {1,…,n} : d ∣ n}` of `n` (`Prop. IV.6`, `NM4-005`). -/
def divisorSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun d => d ∣ n)

/-- Logarithmic subharmonic wave-layer chord-product readout `ln Q̃_d = γ₀ + (d - 1) η + L(d)`
under unknown apparatus offset `γ₀` and per-chord attenuation log-drift `η` (`Prop. IV.6`). -/
def logSubharmonicReadout (γ₀ η : ℝ) (L : ℕ → ℝ) (d : ℕ) : ℝ :=
  γ₀ + ((d : ℝ) - 1) * η + L d

/-- Half-Möbius divisor weights `(1/2) μ(6/d)` on the internal composite zero-`Λ` calibration
reference `m_ref = 6` (`d ∈ {1, 2, 3, 6}`). -/
noncomputable def moebiusHalf6 (d : ℕ) : ℝ :=
  if d = 1 ∨ d = 6 then (1 / 2 : ℝ)
  else if d = 2 ∨ d = 3 then (-1 / 2 : ℝ)
  else 0

private lemma one_le_bandDivisorLcm (n B : ℕ) : 1 ≤ bandDivisorLcm n B := by
  have hne : bandDivisorLcm n B ≠ 0 := by
    unfold bandDivisorLcm
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨d, hd, hd0⟩
    have hdIco : d ∈ Finset.Ico 1 n := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hdIco).1
    change d = 0 at hd0
    omega
  omega

private lemma one_le_properDivisorLcm (n : ℕ) : 1 ≤ properDivisorLcm n := by
  have hne : properDivisorLcm n ≠ 0 := by
    unfold properDivisorLcm
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨d, hd, hd0⟩
    have hdIco : d ∈ Finset.Ico 1 n := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hdIco).1
    change d = 0 at hd0
    omega
  omega

private lemma proper_divisor_le_half {n d : ℕ} (hd1 : 1 ≤ d) (hdlt : d < n) (hdvd : d ∣ n) :
    d ≤ n / 2 := by
  rcases hdvd with ⟨q, rfl⟩
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    omega
  have hq1 : q ≠ 1 := by
    intro h1
    subst h1
    omega
  have hq2 : 2 ≤ q := by omega
  have hmul : d * 2 ≤ d * q := Nat.mul_le_mul_left d hq2
  omega

private lemma divisorSet_six_eq : divisorSet 6 = ({1, 2, 3, 6} : Finset ℕ) := by
  decide

/-- Machine-checked proof of **Theorem IV.1 (`Prop. IV.1` & `IV.2` / `G-IV.1`, `NM4-001`)**. -/
theorem vdf_IV_band_limited_clock_hierarchy_and_half_period_convergence :
    (∀ n B₁ B₂ : ℕ, 2 ≤ n → 1 ≤ B₁ → B₁ ≤ B₂ →
      1 ≤ bandDivisorLcm n B₁ ∧
      1 ≤ properDivisorLcm n ∧
      bandDivisorLcm n B₁ ∣ bandDivisorLcm n B₂ ∧
      bandDivisorLcm n B₂ ∣ properDivisorLcm n ∧
      properDivisorLcm n ∣ n) ∧
    (∀ n B : ℕ, 2 ≤ n → n / 2 ≤ B → bandDivisorLcm n B = properDivisorLcm n) ∧
    (∀ p k B : ℕ, Nat.Prime p → 1 ≤ k → p ^ (k - 1) ≤ B →
      bandDivisorLcm (p ^ k) B = p ^ (k - 1) ∧
      p ^ k = p * bandDivisorLcm (p ^ k) B ∧
      p ^ k / bandDivisorLcm (p ^ k) B = p) ∧
    (bandDivisorLcm 6 2 = 2 ∧ properDivisorLcm 6 = 6 ∧
     6 / bandDivisorLcm 6 2 = 3 ∧ 6 / properDivisorLcm 6 = 1 ∧
     bandDivisorLcm 14 6 = 2 ∧ bandDivisorLcm 14 7 = 14 ∧
     14 / bandDivisorLcm 14 6 = 7 ∧ 14 / bandDivisorLcm 14 7 = 1 ∧
     bandDivisorLcm 12 3 = 6 ∧ bandDivisorLcm 12 4 = 12 ∧
     12 / bandDivisorLcm 12 3 = 2 ∧ 12 / bandDivisorLcm 12 4 = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n B₁ B₂ _hn _hB1 hB12
    refine ⟨one_le_bandDivisorLcm n B₁, one_le_properDivisorLcm n, ?_, ?_, ?_⟩
    · unfold bandDivisorLcm
      apply Finset.lcm_mono
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.1, le_trans hd.2.2 hB12⟩
    · unfold bandDivisorLcm properDivisorLcm
      apply Finset.lcm_mono
      intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨hd.1, hd.2.1⟩
    · unfold properDivisorLcm
      apply Finset.lcm_dvd
      intro d hd
      exact (Finset.mem_filter.mp hd).2
  · intro n B _hn hB
    unfold bandDivisorLcm properDivisorLcm
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro h
      exact ⟨h.1, h.2.1⟩
    · intro h
      refine ⟨h.1, h.2, ?_⟩
      exact le_trans (proper_divisor_le_half h.1.1 h.1.2 h.2) hB
  · intro p k B hp hk hB
    have hEq : bandDivisorLcm (p ^ k) B = p ^ (k - 1) := by
      unfold bandDivisorLcm
      apply Nat.dvd_antisymm
      · apply Finset.lcm_dvd
        intro d hd
        rw [Finset.mem_filter, Finset.mem_Ico] at hd
        rcases (Nat.dvd_prime_pow hp).mp hd.2.1 with ⟨i, hik, rfl⟩
        have hilt : i < k := by
          by_contra hge
          have hiek : i = k := by omega
          subst hiek
          exact Nat.lt_irrefl (p ^ i) hd.1.2
        exact pow_dvd_pow p (by omega)
      · apply Finset.dvd_lcm
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨Nat.one_le_pow _ _ hp.pos, ?_⟩, pow_dvd_pow p (by omega), hB⟩
        exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hMul : p ^ k = p * p ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ']
    have hPos : 0 < p ^ (k - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
    refine ⟨hEq, ?_, ?_⟩
    · rw [hEq]
      exact hMul
    · rw [hEq, hMul]
      exact Nat.mul_div_cancel p hPos
  · decide

/-- Machine-checked proof of **Theorem IV.2 (`Prop. IV.3` & `IV.5` / `G-IV.2` & `G-IV.4`)**. -/
theorem vdf_IV_multiclock_composite_leakage_and_holonomy_frustration :
    (∀ g δ₀₁ δ₁₂ δ₂₀ : ℤ, 0 < g →
      ((∃ x₀ x₁ x₂ : ℤ,
        g ∣ (x₁ - x₀ - δ₀₁) ∧
        g ∣ (x₂ - x₁ - δ₁₂) ∧
        g ∣ (x₀ - x₂ - δ₂₀)) ↔
       g ∣ (δ₀₁ + δ₁₂ + δ₂₀))) ∧
    (properDivisorLcm 4 = 2 ∧ properDivisorLcm 9 = 3 ∧ properDivisorLcm 12 = 12 ∧
     Nat.lcm 4 9 = 36 ∧ Nat.lcm (properDivisorLcm 4) (properDivisorLcm 9) = 6 ∧
     Nat.lcm 4 9 / Nat.lcm (properDivisorLcm 4) (properDivisorLcm 9) = 6 ∧
     Nat.lcm 4 12 = 12 ∧ Nat.lcm (properDivisorLcm 4) (properDivisorLcm 12) = 12 ∧
     Nat.lcm 4 12 / Nat.lcm (properDivisorLcm 4) (properDivisorLcm 12) = 1 ∧
     (∀ x₀ x₁ t : ℤ, (4 : ℤ) ∣ (x₁ - x₀) → (x₀ + t) % 4 = (x₁ + t) % 4)) ∧
    (∀ n : ℕ, 2 ≤ n →
      let R := properDivisorLcm n
      (∀ u ∈ Finset.Icc 1 R, ∀ v ∈ Finset.Icc 1 R, u % R = v % R → u = v) ∧
      (R < n →
        Finset.Icc 1 (R + 1) ⊆ Finset.Icc 1 n ∧
        1 ∈ Finset.Icc 1 (R + 1) ∧
        1 + R ∈ Finset.Icc 1 (R + 1) ∧
        1 ≠ 1 + R ∧
        1 % R = (1 + R) % R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g δ₀₁ δ₁₂ δ₂₀ _hg
    constructor
    · rintro ⟨x₀, x₁, x₂, h01, h12, h20⟩
      have hsum : g ∣ ((x₁ - x₀ - δ₀₁) + (x₂ - x₁ - δ₁₂) + (x₀ - x₂ - δ₂₀)) :=
        dvd_add (dvd_add h01 h12) h20
      have hneg : (x₁ - x₀ - δ₀₁) + (x₂ - x₁ - δ₁₂) + (x₀ - x₂ - δ₂₀) = -(δ₀₁ + δ₁₂ + δ₂₀) := by
        ring
      rw [hneg] at hsum
      exact dvd_neg.mp hsum
    · intro hdiv
      refine ⟨0, δ₀₁, δ₀₁ + δ₁₂, ?_, ?_, ?_⟩
      · simp
      · simp
      · have hneg : (0 : ℤ) - (δ₀₁ + δ₁₂) - δ₂₀ = -(δ₀₁ + δ₁₂ + δ₂₀) := by ring
        rw [hneg]
        exact dvd_neg.mpr hdiv
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
            by decide, by decide, by decide, ?_⟩
    intro x₀ x₁ t hdvd
    rcases hdvd with ⟨k, hk⟩
    omega
  · intro n _hn
    dsimp only
    set R := properDivisorLcm n
    have hR1 : 1 ≤ R := one_le_properDivisorLcm n
    refine ⟨?_, ?_⟩
    · intro u hu v hv hmod
      rw [Finset.mem_Icc] at hu hv
      rcases lt_or_eq_of_le hu.2 with hult | rfl
      · rcases lt_or_eq_of_le hv.2 with hvlt | rfl
        · rw [Nat.mod_eq_of_lt hult, Nat.mod_eq_of_lt hvlt] at hmod
          exact hmod
        · rw [Nat.mod_eq_of_lt hult, Nat.mod_self] at hmod
          omega
      · rcases lt_or_eq_of_le hv.2 with hvlt | rfl
        · rw [Nat.mod_self, Nat.mod_eq_of_lt hvlt] at hmod
          omega
        · rfl
    · intro hRn
      refine ⟨?_, ?_, ?_, by omega, (Nat.add_mod_right 1 R).symm⟩
      · intro x hx
        rw [Finset.mem_Icc] at hx ⊢
        omega
      · rw [Finset.mem_Icc]
        omega
      · rw [Finset.mem_Icc]
        omega

private lemma sum_logSubharmonicReadout (s : Finset ℕ) (w L : ℕ → ℝ) (γ₀ η : ℝ) :
    ∑ d ∈ s, w d * logSubharmonicReadout γ₀ η L d =
      (γ₀ - η) * (∑ d ∈ s, w d) +
      η * (∑ d ∈ s, w d * (d : ℝ)) +
      (∑ d ∈ s, w d * L d) := by
  have hpt : ∀ d ∈ s,
      w d * logSubharmonicReadout γ₀ η L d =
        ((γ₀ - η) * w d + η * (w d * (d : ℝ))) + w d * L d := by
    intro d _hd
    unfold logSubharmonicReadout
    ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]

/-- Machine-checked proof of **Theorem IV.3 (`Prop. IV.6` / `G-IV.5`, `NM4-005`)**. -/
theorem vdf_IV_moebius_gain_cancellation_and_composite_loss_calibration :
    (∀ (n : ℕ) (w L : ℕ → ℝ),
      (∀ γ₀ : ℝ,
        ∑ d ∈ divisorSet n, w d * logSubharmonicReadout γ₀ 0 L d =
          ∑ d ∈ divisorSet n, w d * L d) ↔
      ∑ d ∈ divisorSet n, w d = 0) ∧
    (∀ (n m_ref : ℕ) (w w_ref L : ℕ → ℝ),
      ∑ d ∈ divisorSet n, w d = 0 →
      ∑ d ∈ divisorSet m_ref, w_ref d = 0 →
      ∑ d ∈ divisorSet m_ref, w_ref d * L d = 0 →
      (∑ d ∈ divisorSet m_ref, w_ref d * (d : ℝ)) ≠ 0 →
      ∀ γ₀ η : ℝ,
        (∑ d ∈ divisorSet n, w d * logSubharmonicReadout γ₀ η L d) -
          ((∑ d ∈ divisorSet n, w d * (d : ℝ)) /
           (∑ d ∈ divisorSet m_ref, w_ref d * (d : ℝ))) *
          (∑ d ∈ divisorSet m_ref, w_ref d * logSubharmonicReadout γ₀ η L d) =
        ∑ d ∈ divisorSet n, w d * L d) ∧
    (∑ d ∈ divisorSet 6, moebiusHalf6 d = 0 ∧
     ∑ d ∈ divisorSet 6, moebiusHalf6 d * (2 * Real.log (d : ℝ)) = 0 ∧
     ∑ d ∈ divisorSet 6, moebiusHalf6 d * (d : ℝ) = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n w L
    constructor
    · intro h
      have h1 := h 1
      rw [sum_logSubharmonicReadout] at h1
      linarith
    · intro hw γ₀
      rw [sum_logSubharmonicReadout, hw]
      ring
  · intro n m_ref w w_ref L hw hw_ref hL_ref hM_ref γ₀ η
    rw [sum_logSubharmonicReadout (divisorSet n),
        sum_logSubharmonicReadout (divisorSet m_ref),
        hw, hw_ref, hL_ref]
    field_simp [hM_ref]
    ring
  · rw [divisorSet_six_eq]
    have h1 : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) := by decide
    have h2 : (2 : ℕ) ∉ ({3, 6} : Finset ℕ) := by decide
    have h3 : (3 : ℕ) ∉ ({6} : Finset ℕ) := by decide
    refine ⟨?_, ?_, ?_⟩
    · simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
                 Finset.sum_singleton, moebiusHalf6]
      norm_num
    · simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
                 Finset.sum_singleton, moebiusHalf6]
      have hlog6 : Real.log (6 : ℝ) = Real.log (2 : ℝ) + Real.log (3 : ℝ) := by
        have h6 : (6 : ℝ) = (2 : ℝ) * (3 : ℝ) := by norm_num
        rw [h6]
        exact Real.log_mul (by norm_num) (by norm_num)
      norm_num [Real.log_one, hlog6]
      ring
    · simp only [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
                 Finset.sum_singleton, moebiusHalf6]
      norm_num

end ResearchProofs.Projects.VdfPaperIV
