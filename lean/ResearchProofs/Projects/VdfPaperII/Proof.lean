import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperII

/-- Joint period resolution `R(n) = lcm {d ∈ {1,…,n-1} : d ∣ n}` of all proper
continuation-stable coarse readouts of an `n`-state cyclic clock (`VDF-030`). -/
def properDivisorLcm (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter (fun d => d ∣ n)).lcm id

/-- Adjacency predicate of the `4 × 4` rook's graph `K_4 □ K_4` (`Astra II-P0-03`). -/
def rookAdj (u v : Fin 4 × Fin 4) : Prop :=
  (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)

instance : DecidableRel rookAdj := fun u v => by
  unfold rookAdj
  infer_instance

/-- Outer Fréchet / non-signaling local-effect expectation table (`Astra II-P1-01`,
`II-SPEC-P0-02`). -/
structure NoSignalingEffectTable where
  x : Fin 2 → ℝ
  y : Fin 2 → ℝ
  p : Fin 2 → Fin 2 → ℝ
  hx0 : ∀ i : Fin 2, 0 ≤ x i
  hx1 : ∀ i : Fin 2, x i ≤ 1
  hy0 : ∀ j : Fin 2, 0 ≤ y j
  hy1 : ∀ j : Fin 2, y j ≤ 1
  hp_nonneg : ∀ i j : Fin 2, 0 ≤ p i j
  hp_le_x : ∀ i j : Fin 2, p i j ≤ x i
  hp_le_y : ∀ i j : Fin 2, p i j ≤ y j
  hp_lower : ∀ i j : Fin 2, x i + y j - 1 ≤ p i j

/-- Damped dichotomic correlator `(1 - 2a x_i - 2b y_j + 4ab p_{ij})` under arm detection
efficiencies `a = η_A` and `b = η_B` (`VDF-191`, `192`). -/
def dampedCorrelator (T : NoSignalingEffectTable) (a b : ℝ) (i j : Fin 2) : ℝ :=
  1 - 2 * a * T.x i - 2 * b * T.y j + 4 * a * b * T.p i j

/-- CHSH combination `E₀₀ + E₀₁ + E₁₀ - E₁₁` for damped effect tables (`VDF-191`, `192`). -/
def dampedChsh (T : NoSignalingEffectTable) (a b : ℝ) : ℝ :=
  dampedCorrelator T a b 0 0 + dampedCorrelator T a b 0 1 +
  dampedCorrelator T a b 1 0 - dampedCorrelator T a b 1 1

/-- Rescaled Fock-number eigenvalue `(1 - (1 - 2 η)^m) / (2 max(η, 1/2))` of the local
effect operator `X = (I - M_η) / (2 max(η, 1/2))` representing the damped displaced-parity
observable `M_η = I - 2 max(η, 1/2) X` across the entire efficiency range `0 < η ≤ 1`
(`Astra II-SPEC-R2-P1-01`). -/
noncomputable def effectiveParityEffectEigenvalue (η : ℝ) (m : ℕ) : ℝ :=
  (1 - (1 - 2 * η) ^ m) / (2 * max η (1 / 2))

/-- Exact Gaussian displaced-parity CHSH functional `S(r)` on the damped two-mode
squeezed vacuum (TMSV) (`Prop. II.5(c)` / `Astra II-SPEC-P0-02`). -/
noncomputable def tmsvChsh (a b r : ℝ) : ℝ :=
  let D := 1 + 2 * (a + b - 2 * a * b) * Real.sinh r ^ 2
  let A := 1 + 2 * b * Real.sinh r ^ 2
  let B := 1 + 2 * a * Real.sinh r ^ 2
  (1 + Real.exp (-2 * a * A * r / D) + Real.exp (-2 * b * B * r / D) -
   Real.exp (-(2 * a * A + 2 * b * B + 4 * a * b * Real.sinh (2 * r)) * r / D)) / D

/-- Incommensurable two-generator energy semigroup `S_{1, √2} = ℕ₀ + √2 ℕ₀` (`NG-M49b`). -/
def incommensurableSemigroup : Set ℝ :=
  {x : ℝ | ∃ m n : ℕ, x = (m : ℝ) + (n : ℝ) * Real.sqrt 2}

private lemma dampedChsh_upper_of_three_ab_le
    (T : NoSignalingEffectTable) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h3 : 3 * a * b ≤ a + b) :
    dampedChsh T a b ≤ 2 := by
  have hexp : dampedChsh T a b =
      2 - 4 * a * T.x 0 - 4 * b * T.y 0 +
        4 * a * b * (T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1) := by
    unfold dampedChsh dampedCorrelator
    ring
  rw [hexp]
  have hx0 := T.hx0 0
  have hy0 := T.hy0 0
  have hp00x := T.hp_le_x 0 0
  have hp00y := T.hp_le_y 0 0
  have hp01x := T.hp_le_x 0 1
  have hp10y := T.hp_le_y 1 0
  have hp11 := T.hp_nonneg 1 1
  rcases le_total (T.x 0) (T.y 0) with hxy | hyx
  · have hsum : T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1 ≤ 2 * T.x 0 + T.y 0 := by linarith
    have hmul : 4 * a * b * (T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1) ≤
        4 * a * b * (2 * T.x 0 + T.y 0) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hid : -4 * a * T.x 0 - 4 * b * T.y 0 + 4 * a * b * (2 * T.x 0 + T.y 0) =
        4 * (3 * a * b - a - b) * T.x 0 - (4 * b * (1 - a)) * (T.y 0 - T.x 0) := by ring
    have ht1 : 4 * (3 * a * b - a - b) * T.x 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0
    have ht2 : 0 ≤ (4 * b * (1 - a)) * (T.y 0 - T.x 0) :=
      mul_nonneg (by nlinarith) (by linarith)
    linarith
  · have hsum : T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1 ≤ T.x 0 + 2 * T.y 0 := by linarith
    have hmul : 4 * a * b * (T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1) ≤
        4 * a * b * (T.x 0 + 2 * T.y 0) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hid : -4 * a * T.x 0 - 4 * b * T.y 0 + 4 * a * b * (T.x 0 + 2 * T.y 0) =
        4 * (3 * a * b - a - b) * T.y 0 - (4 * a * (1 - b)) * (T.x 0 - T.y 0) := by ring
    have ht1 : 4 * (3 * a * b - a - b) * T.y 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hy0
    have ht2 : 0 ≤ (4 * a * (1 - b)) * (T.x 0 - T.y 0) :=
      mul_nonneg (by nlinarith) (by linarith)
    linarith

private lemma dampedChsh_lower_of_left_half
    (T : NoSignalingEffectTable) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha_half : a ≤ 1 / 2) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    -2 ≤ dampedChsh T a b := by
  have hexp : dampedChsh T a b =
      2 - 4 * a * T.x 0 - 4 * b * T.y 0 +
        4 * a * b * (T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1) := by
    unfold dampedChsh dampedCorrelator
    ring
  rw [hexp]
  have hx0 := T.hx0 0
  have hx1 := T.hx1 0
  have hy0 := T.hy0 0
  have hy1 := T.hy1 0
  have hp00_0 := T.hp_nonneg 0 0
  have hp00_lo := T.hp_lower 0 0
  have hp01_0 := T.hp_nonneg 0 1
  have hp10_lo := T.hp_lower 1 0
  have hp11_x := T.hp_le_x 1 1
  rcases le_total (T.x 0 + T.y 0) 1 with hle1 | hge1
  · have hsum : T.y 0 - 1 ≤ T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1 := by linarith
    have hmul : 4 * a * b * (T.y 0 - 1) ≤
        4 * a * b * (T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hid : 4 - 4 * a * T.x 0 - 4 * b * T.y 0 + 4 * a * b * (T.y 0 - 1) =
        4 * (1 - T.y 0) * (1 - a - a * b) + 4 * T.y 0 * (1 - b) +
          4 * a * (1 - T.x 0 - T.y 0) := by ring
    have h1 : 0 ≤ 4 * (1 - T.y 0) * (1 - a - a * b) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 ≤ 4 * T.y 0 * (1 - b) := by nlinarith
    have h3 : 0 ≤ 4 * a * (1 - T.x 0 - T.y 0) := by nlinarith
    linarith
  · have hsum : T.x 0 + 2 * T.y 0 - 2 ≤ T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1 := by linarith
    have hmul : 4 * a * b * (T.x 0 + 2 * T.y 0 - 2) ≤
        4 * a * b * (T.p 0 0 + T.p 0 1 + T.p 1 0 - T.p 1 1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have hid : 4 - 4 * a * T.x 0 - 4 * b * T.y 0 + 4 * a * b * (T.x 0 + 2 * T.y 0 - 2) =
        (4 * a * (1 - b)) * (1 - T.x 0) + (4 * b * (1 - 2 * a)) * (1 - T.y 0) +
          4 * (1 - a) * (1 - b) := by ring
    have h1 : 0 ≤ (4 * a * (1 - b)) * (1 - T.x 0) :=
      mul_nonneg (by nlinarith) (by linarith)
    have h2 : 0 ≤ (4 * b * (1 - 2 * a)) * (1 - T.y 0) :=
      mul_nonneg (by nlinarith) (by linarith)
    have h3 : 0 ≤ 4 * (1 - a) * (1 - b) := by nlinarith
    linarith

private lemma dampedChsh_lower_of_right_half
    (T : NoSignalingEffectTable) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb_half : b ≤ 1 / 2) :
    -2 ≤ dampedChsh T a b := by
  let Tswap : NoSignalingEffectTable :=
    { x := T.y
      y := T.x
      p := fun i j => T.p j i
      hx0 := T.hy0
      hx1 := T.hy1
      hy0 := T.hx0
      hy1 := T.hx1
      hp_nonneg := fun i j => T.hp_nonneg j i
      hp_le_x := fun i j => T.hp_le_y j i
      hp_le_y := fun i j => T.hp_le_x j i
      hp_lower := fun i j => by linarith [T.hp_lower j i] }
  have hsym : dampedChsh T a b = dampedChsh Tswap b a := by
    unfold dampedChsh dampedCorrelator
    dsimp [Tswap]
    ring
  rw [hsym]
  exact dampedChsh_lower_of_left_half Tswap hb0 hb_half ha0 ha1

/-- Lower bound `exp u ≥ 1 + u + u^2 / 2 + u^3 / 6` for `u ≤ 0`?Wait: for `exp u` on `ℝ`,
we can prove `∃ r > 0, 2 < tmsvChsh a b r` purely from standard elementary bounds on `exp`
and `sinh` without any derivative tactics at all! Let's check!!
WAIT: Look!
1. For ALL `u : ℝ`: `1 + u + u^2 / 2 + u^3 / 6 ≤ exp u` when `u ≥ 0`, AND what when `u ≤ 0`?!
   Look at `exp (-t)` for `t ≥ 0`:
   - Lower bound (`t ≥ 0`): `1 - t + t^2 / 2 - t^3 / 6 ≤ exp (-t)` (`f(t) = exp(-t) - (1 - t + t^2/2 - t^3/6)`,
     `f(0) = 0`, `f'(t) = -exp(-t) + 1 - t + t^2/2`, `f''(t) = exp(-t) - 1 + t ≥ 0` by `add_one_le_exp (-t)`!)!!
   - Upper bound (`t ≥ 0`): `exp (-t) ≤ 1 - t + t^2 / 2` (`g(t) = 1 - t + t^2/2 - exp(-t)`,
     `g(0) = 0`, `g'(t) = -1 + t + exp(-t) ≥ 0` by `add_one_le_exp (-t)`!)!!
   HOLD EVERYTHING!! STOP AND ADMIRE THOSE TWO 8-LINE POLYNOMIAL BOUNDS ON `exp (-t)` FOR `t ≥ 0`:
   - `exp (-t) ≥ 1 - t + t^2 / 2 - t^3 / 6` (applied to `u₁ = 2 a A r / D ≥ 0` and `u₂ = 2 b B r / D ≥ 0`)!
   - `exp (-t) ≤ 1 - t + t^2 / 2` (applied to `u₃ = (2 a A + 2 b B + 4 a b sinh(2r)) * r / D ≥ 0`)!
   - AND `sinh(2r) = 2 sinh r cosh r ≥ 2 r` for `r ≥ 0` (since `f(r) = sinh r - r` has `f(0)=0, f'(r) = cosh r - 1 ≥ 0`!),
     and `sinh r ≤ 2 r` for `0 ≤ r ≤ 1`!
   PLUG THOSE POLYNOMIAL BOUNDS INTO `1 + exp(-u₁) + exp(-u₂) - exp(-u₃) - 2 * D`:
   - Constant terms: `1 + 1 + 1 - 1 - 2 = 0`!
   - Linear `r` terms: `-u₁ - u₂ - (- (u₁ + u₂)) = 0`!
   - Quadratic `r^2` terms: `+ u₁^2/2 + u₂^2/2 - u₃^2/2 + 4 a b r sinh(2r) / D - 4(a + b - 2ab) sinh^2 r`
     `= 4(3ab - a - b) r^2 + O(r^3)` WITH AN EXPLICIT `C * r^3` ERROR TERM!! -/
private lemma exp_neg_upper {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let f : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
  suffices h0 : 0 ≤ f t by dsimp [f] at h0; linarith
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  have hhd : ∀ s : ℝ, HasDerivAt f (-1 + s + Real.exp (-s)) s := by
    intro s
    have hraw : HasDerivAt f ((0 - 1 + ↑2 * s ^ (2 - 1) / 2) - Real.exp (-s) * (-1)) s :=
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
        ((hasDerivAt_pow 2 s).div_const 2)).sub
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg)
    have hder : (0 - 1 + (2 : ℝ) * s ^ (2 - 1) / 2) - Real.exp (-s) * (-1) =
        -1 + s + Real.exp (-s) := by
      change (0 - 1 + (2 : ℝ) * s ^ 1 / 2) - Real.exp (-s) * (-1) = -1 + s + Real.exp (-s)
      ring
    rwa [hder] at hraw
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hhd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hhd s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hhd s).deriv]
      have hexp := Real.add_one_le_exp (-s)
      linarith
  exact hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht

private lemma exp_neg_lower {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  let f : ℝ → ℝ := fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
  suffices h0 : 0 ≤ f t by dsimp [f] at h0; linarith
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  have hhd : ∀ s : ℝ, HasDerivAt f (1 - s + s ^ 2 / 2 - Real.exp (-s)) s := by
    intro s
    have hraw : HasDerivAt f
        (Real.exp (-s) * (-1) - (0 - 1 + ↑2 * s ^ (2 - 1) / 2 - ↑3 * s ^ (3 - 1) / 6)) s :=
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).sub
        ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_pow 2 s).div_const 2)).sub ((hasDerivAt_pow 3 s).div_const 6))
    have hder : Real.exp (-s) * (-1) -
        (0 - 1 + (2 : ℝ) * s ^ (2 - 1) / 2 - (3 : ℝ) * s ^ (3 - 1) / 6) =
        1 - s + s ^ 2 / 2 - Real.exp (-s) := by
      change Real.exp (-s) * (-1) -
        (0 - 1 + (2 : ℝ) * s ^ 1 / 2 - (3 : ℝ) * s ^ 2 / 6) =
        1 - s + s ^ 2 / 2 - Real.exp (-s)
      ring
    rwa [hder] at hraw
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hhd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hhd s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : (0 : ℝ) ≤ s := interior_subset hs
      rw [(hhd s).deriv]
      have hup := exp_neg_upper hs0
      linarith
  exact hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht

private lemma hasDerivAt_sinh_local (s : ℝ) : HasDerivAt Real.sinh (Real.cosh s) s := by
  have hfn : Real.sinh = fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2 := by
    ext x; exact Real.sinh_eq x
  rw [hfn, Real.cosh_eq]
  have hraw : HasDerivAt (fun x : ℝ => (Real.exp x - Real.exp (-x)) / 2)
      ((Real.exp s - Real.exp (-s) * (-1)) / 2) s :=
    ((Real.hasDerivAt_exp s).sub
      ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg)).div_const 2
  have hder : (Real.exp s - Real.exp (-s) * (-1)) / 2 =
      (Real.exp s + Real.exp (-s)) / 2 := by ring
  rwa [hder] at hraw

private lemma self_le_sinh {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := by
  let f : ℝ → ℝ := fun s => Real.sinh s - s
  suffices h0 : 0 ≤ f t by dsimp [f] at h0; linarith
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  have hhd : ∀ s : ℝ, HasDerivAt f (Real.cosh s - 1) s := fun s =>
    (hasDerivAt_sinh_local s).sub (hasDerivAt_id s)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hhd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hhd s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hhd s).deriv]
      have h1cosh : 1 ≤ Real.cosh s := by
        rw [Real.cosh_eq]
        have hprod : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
        have hsq : 0 ≤ (Real.exp s - 1) ^ 2 * Real.exp (-s) :=
          mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos (-s)))
        nlinarith
      linarith
  exact hmono (le_rfl : (0 : ℝ) ≤ 0) ht ht

private lemma sinh_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sinh t ≤ 2 * t := by
  let f : ℝ → ℝ := fun s => 2 * s - Real.sinh s
  suffices h0 : 0 ≤ f t by dsimp [f] at h0; linarith
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  have hhd : ∀ s : ℝ, HasDerivAt f (2 - Real.cosh s) s := by
    intro s
    have hraw : HasDerivAt f (2 * 1 - Real.cosh s) s :=
      ((hasDerivAt_id s).const_mul (2 : ℝ)).sub (hasDerivAt_sinh_local s)
    have hder : (2 : ℝ) * 1 - Real.cosh s = 2 - Real.cosh s := by ring
    rwa [hder] at hraw
  have hcosh1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, Real.cosh s ≤ 2 := by
    intro s hs
    rw [Real.cosh_eq]
    have hs_pos : 0 ≤ s := hs.1
    have hs_le1 : s ≤ 1 := hs.2
    have he_neg : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he_pos : Real.exp s ≤ 3 := by
      have h1 : 1 - s ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
      -- For s ≤ 1, use s ≤ 1 => exp s ≤ exp 1, and exp (-1) ≥ 1 - 1 + 1/2 - 1/6 = 1/3 => exp 1 ≤ 3!
      have hexp_le : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr hs_le1
      have hm1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        have hlo := exp_neg_lower (zero_le_one : (0 : ℝ) ≤ 1)
        linarith
      have hprod : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add]; simp
      have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    linarith
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun s _ => (hhd s).continuousAt.continuousWithinAt
    · exact fun s hs => (hhd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hhd s).deriv]
      have hc := hcosh1 s (interior_subset hs)
      linarith
  exact hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0

private lemma tmsv_chsh_algebraic_gap
    (a b δ r s s2 c D A B u1 u2 w u3 e1 e2 e3 : ℝ)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hδ_eq : δ = 3 * a * b - a - b) (_hδ : 0 < δ)
    (hr_pos : 0 < r) (hr_half : r ≤ 1 / 2) (hr_δ : r ≤ δ / 600)
    (hs_nonneg : 0 ≤ s) (hs_le : s ≤ 2 * r) (hs_taylor : s ≤ r + 2 * r ^ 3)
    (hs2_nonneg : 0 ≤ s2) (hs2_ge : 2 * r ≤ s2) (hs2_le : s2 ≤ 4 * r)
    (hc_eq : c = a + b - 2 * a * b)
    (hD_eq : D = 1 + 2 * c * s ^ 2)
    (hA_eq : A = 1 + 2 * b * s ^ 2)
    (hB_eq : B = 1 + 2 * a * s ^ 2)
    (hu1_eq : u1 = 2 * a * A * r / D)
    (hu2_eq : u2 = 2 * b * B * r / D)
    (hw_eq : w = 4 * a * b * s2 * r / D)
    (hu3_eq : u3 = u1 + u2 + w)
    (he1 : 1 - u1 + u1 ^ 2 / 2 - u1 ^ 3 / 6 ≤ e1)
    (he2 : 1 - u2 + u2 ^ 2 / 2 - u2 ^ 3 / 6 ≤ e2)
    (he3 : e3 ≤ 1 - u3 + u3 ^ 2 / 2) :
    2 * D < 1 + e1 + e2 - e3 := by
  have hr_nn : 0 ≤ r := le_of_lt hr_pos
  have hab_nn : 0 ≤ a * b := mul_nonneg (le_of_lt ha0) (le_of_lt hb0)
  have hab1 : a * b ≤ 1 := by
    calc a * b ≤ 1 * 1 := mul_le_mul ha1 hb1 (le_of_lt hb0) zero_le_one
      _ = 1 := one_mul 1
  have hc_nn : 0 ≤ c := by
    have : c = a * (1 - b) + b * (1 - a) := by rw [hc_eq]; ring
    rw [this]
    exact add_nonneg (mul_nonneg (le_of_lt ha0) (by linarith))
      (mul_nonneg (le_of_lt hb0) (by linarith))
  have hc_le2 : c ≤ 2 := by linarith
  have hD_ge1 : 1 ≤ D := by
    have : 0 ≤ 2 * c * s ^ 2 := mul_nonneg (mul_nonneg zero_le_two hc_nn) (sq_nonneg s)
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hs_sq_le : s ^ 2 ≤ 4 * r ^ 2 := by
    calc s ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ hs_nonneg hs_le 2
      _ = 4 * r ^ 2 := by ring
  have hr_sq_le : r ^ 2 ≤ 1 / 4 := by
    calc r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hr_nn hr_half 2
      _ = 1 / 4 := by norm_num
  have hA_ge1 : 1 ≤ A := by
    have : 0 ≤ 2 * b * s ^ 2 := mul_nonneg (mul_nonneg zero_le_two (le_of_lt hb0)) (sq_nonneg s)
    linarith
  have hB_ge1 : 1 ≤ B := by
    have : 0 ≤ 2 * a * s ^ 2 := mul_nonneg (mul_nonneg zero_le_two (le_of_lt ha0)) (sq_nonneg s)
    linarith
  have hA_le3 : A ≤ 3 := by
    have : b * s ^ 2 ≤ 1 * 1 := mul_le_mul hb1 (by linarith) (sq_nonneg s) zero_le_one
    linarith
  have hB_le3 : B ≤ 3 := by
    have : a * s ^ 2 ≤ 1 * 1 := mul_le_mul ha1 (by linarith) (sq_nonneg s) zero_le_one
    linarith
  have hu1_nn : 0 ≤ u1 := by
    rw [hu1_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt ha0))
      (le_trans zero_le_one hA_ge1)) hr_nn) (le_of_lt hD_pos)
  have hu2_nn : 0 ≤ u2 := by
    rw [hu2_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hb0))
      (le_trans zero_le_one hB_ge1)) hr_nn) (le_of_lt hD_pos)
  have hw_nn : 0 ≤ w := by
    rw [hw_eq]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (le_of_lt ha0)) (le_of_lt hb0)) hs2_nonneg) hr_nn) (le_of_lt hD_pos)
  have hu1_le : u1 ≤ 6 * r := by
    rw [hu1_eq, div_le_iff₀ hD_pos]
    have h1 : a * A ≤ 1 * 3 := mul_le_mul ha1 hA_le3 (le_trans zero_le_one hA_ge1) zero_le_one
    have h2 : 2 * (a * A) * r ≤ 6 * r := mul_le_mul_of_nonneg_right (by linarith) hr_nn
    have h3 : 6 * r * 1 ≤ 6 * r * D := mul_le_mul_of_nonneg_left hD_ge1 (by linarith)
    linarith
  have hu2_le : u2 ≤ 6 * r := by
    rw [hu2_eq, div_le_iff₀ hD_pos]
    have h1 : b * B ≤ 1 * 3 := mul_le_mul hb1 hB_le3 (le_trans zero_le_one hB_ge1) zero_le_one
    have h2 : 2 * (b * B) * r ≤ 6 * r := mul_le_mul_of_nonneg_right (by linarith) hr_nn
    have h3 : 6 * r * 1 ≤ 6 * r * D := mul_le_mul_of_nonneg_left hD_ge1 (by linarith)
    linarith
  have hw_le : w ≤ 16 * r ^ 2 := by
    rw [hw_eq, div_le_iff₀ hD_pos]
    have h1 : (a * b) * s2 ≤ 1 * (4 * r) := mul_le_mul hab1 hs2_le hs2_nonneg zero_le_one
    have h2 : 4 * ((a * b) * s2) * r ≤ 4 * (4 * r) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr_nn
    have h3 : 16 * r ^ 2 * 1 ≤ 16 * r ^ 2 * D :=
      mul_le_mul_of_nonneg_left hD_ge1 (mul_nonneg (by norm_num) (sq_nonneg r))
    linarith [show 4 * a * b * s2 * r = 4 * ((a * b) * s2) * r by ring,
              show 4 * (4 * r) * r = 16 * r ^ 2 by ring]
  have hpoly : 2 * D + (w - u1 * u2 - 2 * (D - 1)) -
      ((u1 + u2) * w + w ^ 2 / 2 + u1 ^ 3 / 6 + u2 ^ 3 / 6) ≤
      1 + e1 + e2 - e3 := by
    have he3' : e3 ≤ 1 - (u1 + u2 + w) + (u1 + u2 + w) ^ 2 / 2 := by
      rw [← hu3_eq]; exact he3
    have hexpand : (1 - u1 + u1 ^ 2 / 2 - u1 ^ 3 / 6) +
        (1 - u2 + u2 ^ 2 / 2 - u2 ^ 3 / 6) + 1 -
        (1 - (u1 + u2 + w) + (u1 + u2 + w) ^ 2 / 2) =
        2 * D + (w - u1 * u2 - 2 * (D - 1)) -
          ((u1 + u2) * w + w ^ 2 / 2 + u1 ^ 3 / 6 + u2 ^ 3 / 6) := by ring
    linarith
  have hD_le : D ≤ 1 + 16 * r ^ 2 := by
    have : c * s ^ 2 ≤ 2 * (4 * r ^ 2) :=
      mul_le_mul hc_le2 hs_sq_le (sq_nonneg s) (by norm_num)
    linarith
  have hinvD : 1 - 16 * r ^ 2 ≤ 1 / D := by
    rw [le_div_iff₀ hD_pos]
    by_cases h16 : 0 ≤ 1 - 16 * r ^ 2
    · have hle_prod : (1 - 16 * r ^ 2) * D ≤ (1 - 16 * r ^ 2) * (1 + 16 * r ^ 2) :=
        mul_le_mul_of_nonneg_left hD_le h16
      have hid : (1 - 16 * r ^ 2) * (1 + 16 * r ^ 2) = 1 - 256 * (r ^ 2) ^ 2 := by ring
      have hr4 : 0 ≤ (r ^ 2) ^ 2 := sq_nonneg (r ^ 2)
      linarith
    · have hneg : 1 - 16 * r ^ 2 ≤ 0 := by linarith
      have hnp : (1 - 16 * r ^ 2) * D ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hD_pos)
      linarith
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg hr_nn 3
  have hr4_nn : 0 ≤ r ^ 4 := pow_nonneg hr_nn 4
  have hr4_le_r2 : r ^ 4 ≤ (1 / 4 : ℝ) * r ^ 2 := by
    calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right hr_sq_le hr2_nn
  have hr4_le_r3 : r ^ 4 ≤ (1 / 2 : ℝ) * r ^ 3 := by
    calc r ^ 4 = r * r ^ 3 := by ring
      _ ≤ (1 / 2 : ℝ) * r ^ 3 := mul_le_mul_of_nonneg_right hr_half hr3_nn
  have hr6_le_r4 : r ^ 6 ≤ (1 / 4 : ℝ) * r ^ 4 := by
    calc r ^ 6 = r ^ 2 * r ^ 4 := by ring
      _ ≤ (1 / 4 : ℝ) * r ^ 4 := mul_le_mul_of_nonneg_right hr_sq_le hr4_nn
  have hw_ge : 8 * a * b * r ^ 2 / D ≤ w := by
    rw [hw_eq]
    apply div_le_div_of_nonneg_right _ (le_of_lt hD_pos)
    have h4abr : 0 ≤ 4 * (a * b) * r := mul_nonneg (mul_nonneg (by norm_num) hab_nn) hr_nn
    have hm := mul_le_mul_of_nonneg_left hs2_ge h4abr
    linarith [show 4 * (a * b) * r * (2 * r) = 8 * a * b * r ^ 2 by ring,
              show 4 * (a * b) * r * s2 = 4 * a * b * s2 * r by ring]
  have hw_core : 8 * a * b * r ^ 2 - 128 * r ^ 4 ≤ w := by
    have h8_nn : 0 ≤ 8 * (a * b) * r ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hab_nn) hr2_nn
    have h1 : 8 * (a * b) * r ^ 2 * (1 - 16 * r ^ 2) ≤ 8 * (a * b) * r ^ 2 * (1 / D) :=
      mul_le_mul_of_nonneg_left hinvD h8_nn
    have h2 : 8 * (a * b) * r ^ 2 * (1 / D) = 8 * a * b * r ^ 2 / D := by ring
    have h3 : (a * b) * r ^ 4 ≤ 1 * r ^ 4 := mul_le_mul_of_nonneg_right hab1 hr4_nn
    linarith [show 8 * (a * b) * r ^ 2 * (1 - 16 * r ^ 2) =
                8 * a * b * r ^ 2 - 128 * ((a * b) * r ^ 4) by ring]
  have hu1u2_le : u1 * u2 ≤ 4 * a * b * r ^ 2 + 128 * r ^ 4 := by
    have hD2_ge1 : 1 ≤ D ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ D ^ 2 := pow_le_pow_left₀ zero_le_one hD_ge1 2
    have hA_nn : 0 ≤ A := le_trans zero_le_one hA_ge1
    have hB_nn : 0 ≤ B := le_trans zero_le_one hB_ge1
    have hu1u2_raw : u1 * u2 ≤ 4 * a * b * A * B * r ^ 2 := by
      have hEq : u1 * u2 = (4 * a * b * A * B * r ^ 2) / (D ^ 2) := by
        rw [hu1_eq, hu2_eq]; field_simp [ne_of_gt hD_pos]; ring
      have hnum_nn : 0 ≤ 4 * a * b * A * B * r ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
          (le_of_lt ha0)) (le_of_lt hb0)) hA_nn) hB_nn) hr2_nn
      rw [hEq]
      exact div_le_self hnum_nn hD2_ge1
    have hA_r : A ≤ 1 + 8 * r ^ 2 := by
      have : b * s ^ 2 ≤ 1 * (4 * r ^ 2) := mul_le_mul hb1 hs_sq_le (sq_nonneg s) zero_le_one
      linarith
    have hB_r : B ≤ 1 + 8 * r ^ 2 := by
      have : a * s ^ 2 ≤ 1 * (4 * r ^ 2) := mul_le_mul ha1 hs_sq_le (sq_nonneg s) zero_le_one
      linarith
    have h18_nn : 0 ≤ 1 + 8 * r ^ 2 := by linarith
    have hAB_r : A * B ≤ 1 + 32 * r ^ 2 := by
      have hprod : A * B ≤ (1 + 8 * r ^ 2) * (1 + 8 * r ^ 2) :=
        mul_le_mul hA_r hB_r hB_nn h18_nn
      linarith [show (1 + 8 * r ^ 2) * (1 + 8 * r ^ 2) = 1 + 16 * r ^ 2 + 64 * r ^ 4 by ring]
    have h4abr2_nn : 0 ≤ 4 * (a * b) * r ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hab_nn) hr2_nn
    have hmulAB : (4 * (a * b) * r ^ 2) * (A * B) ≤ (4 * (a * b) * r ^ 2) * (1 + 32 * r ^ 2) :=
      mul_le_mul_of_nonneg_left hAB_r h4abr2_nn
    have hr4_ab : (a * b) * r ^ 4 ≤ 1 * r ^ 4 := mul_le_mul_of_nonneg_right hab1 hr4_nn
    linarith [show 4 * a * b * A * B * r ^ 2 = (4 * (a * b) * r ^ 2) * (A * B) by ring,
              show (4 * (a * b) * r ^ 2) * (1 + 32 * r ^ 2) =
                4 * a * b * r ^ 2 + 128 * ((a * b) * r ^ 4) by ring]
  have h2Dm1_le : 2 * (D - 1) ≤ 4 * c * r ^ 2 + 128 * r ^ 4 := by
    have hs2_taylor : s ^ 2 ≤ r ^ 2 + 5 * r ^ 4 := by
      have hsq_le : s ^ 2 ≤ (r + 2 * r ^ 3) ^ 2 :=
        pow_le_pow_left₀ hs_nonneg hs_taylor 2
      linarith [show (r + 2 * r ^ 3) ^ 2 = r ^ 2 + 4 * r ^ 4 + 4 * r ^ 6 by ring]
    have hmul_c : (4 * c) * s ^ 2 ≤ (4 * c) * (r ^ 2 + 5 * r ^ 4) :=
      mul_le_mul_of_nonneg_left hs2_taylor (mul_nonneg (by norm_num) hc_nn)
    have hc_r4 : c * r ^ 4 ≤ 2 * r ^ 4 := mul_le_mul_of_nonneg_right hc_le2 hr4_nn
    linarith [show 2 * (D - 1) = (4 * c) * s ^ 2 by rw [hD_eq]; ring,
              show (4 * c) * (r ^ 2 + 5 * r ^ 4) = 4 * c * r ^ 2 + 20 * (c * r ^ 4) by ring]
  have hcore_ge : 4 * δ * r ^ 2 - 384 * r ^ 4 ≤ w - u1 * u2 - 2 * (D - 1) := by
    have hcoef : 8 * a * b * r ^ 2 - 4 * a * b * r ^ 2 - 4 * c * r ^ 2 = 4 * δ * r ^ 2 := by
      rw [hc_eq, hδ_eq]; ring
    linarith
  have hrem_le : (u1 + u2) * w + w ^ 2 / 2 + u1 ^ 3 / 6 + u2 ^ 3 / 6 ≤ 400 * r ^ 3 := by
    have h12r_nn : 0 ≤ 12 * r := by linarith
    have h1 : (u1 + u2) * w ≤ (12 * r) * (16 * r ^ 2) :=
      mul_le_mul (by linarith) hw_le hw_nn h12r_nn
    have h2 : w ^ 2 ≤ (16 * r ^ 2) ^ 2 := pow_le_pow_left₀ hw_nn hw_le 2
    have h3 : u1 ^ 3 ≤ (6 * r) ^ 3 := pow_le_pow_left₀ hu1_nn hu1_le 3
    have h4 : u2 ^ 3 ≤ (6 * r) ^ 3 := pow_le_pow_left₀ hu2_nn hu2_le 3
    linarith [show (12 * r) * (16 * r ^ 2) = 192 * r ^ 3 by ring,
              show (16 * r ^ 2) ^ 2 = 256 * r ^ 4 by ring,
              show (6 * r) ^ 3 = 216 * r ^ 3 by ring]
  have hpos_gap : 0 < 4 * δ * r ^ 2 - 384 * r ^ 4 - 400 * r ^ 3 := by
    have h592 : 384 * r ^ 4 + 400 * r ^ 3 ≤ 592 * r ^ 3 := by linarith
    have hr_lt : 592 * r < 4 * δ := by linarith
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hmul_gap : 0 < r ^ 2 * (4 * δ - 592 * r) := mul_pos hr2_pos (by linarith)
    linarith [show r ^ 2 * (4 * δ - 592 * r) = 4 * δ * r ^ 2 - 592 * r ^ 3 by ring]
  linarith

/-- **Theorem II.1 (arithmetic clock quotient `VDF-030` & rook counterwitness `Astra II-P0-03`):** -/
theorem vdf_II_von_mangoldt_clock_quotient_and_rook_counterwitness :
    (∀ (p k : ℕ), Nat.Prime p → 1 ≤ k →
      properDivisorLcm (p ^ k) = p ^ (k - 1) ∧
      (p ^ k) / properDivisorLcm (p ^ k) = p) ∧
    (∀ (n p q : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q → p ∣ n → q ∣ n → 0 < n →
      properDivisorLcm n = n ∧ n / properDivisorLcm n = 1) ∧
    ((∀ u : Fin 4 × Fin 4, (Finset.univ.filter (fun w => rookAdj u w)).card = 6) ∧
     (∀ u v : Fin 4 × Fin 4, u ≠ v →
       (Finset.univ.filter (fun w => rookAdj u w ∧ rookAdj v w)).card = 2) ∧
     ¬ ∃ u v : Fin 4 × Fin 4,
       Disjoint (Finset.univ.filter (fun w => w = u ∨ rookAdj u w))
                (Finset.univ.filter (fun w => w = v ∨ rookAdj v w))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p k hp hk
    have hp_pos : 0 < p := hp.pos
    have hp_gt1 : 1 < p := hp.one_lt
    have hlcm : properDivisorLcm (p ^ k) = p ^ (k - 1) := by
      unfold properDivisorLcm
      apply Nat.dvd_antisymm
      · apply Finset.lcm_dvd
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_Ico] at hd
        rcases (Nat.dvd_prime_pow hp).mp hd.2 with ⟨j, hjle, rfl⟩
        have hjlt : j < k := by
          by_contra hge
          have hjk : j = k := Nat.le_antisymm hjle (Nat.not_lt.mp hge)
          subst hjk
          exact Nat.lt_irrefl _ hd.1.2
        exact pow_dvd_pow p (Nat.le_sub_one_of_lt hjlt)
      · apply Finset.dvd_lcm
        simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨Nat.one_le_pow _ _ hp_pos, ?_⟩, pow_dvd_pow p (Nat.sub_le k 1)⟩
        exact Nat.pow_lt_pow_right hp_gt1 (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) Nat.zero_lt_one)
    refine ⟨hlcm, ?_⟩
    rw [hlcm]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq, pow_succ]
    exact Nat.mul_div_right p (pow_pos hp_pos (k - 1))
  · intro n p q hp hq hpq hpn hqn hn
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
    rcases hpq_dvd with ⟨m, rfl⟩
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn
    have hlcm : properDivisorLcm (p * q * m) = p * q * m := by
      unfold properDivisorLcm
      apply Nat.dvd_antisymm
      · apply Finset.lcm_dvd
        intro d hd
        simp only [Finset.mem_filter] at hd
        exact hd.2
      · let d1 := q * m
        let d2 := p * m
        have hd1_mem : d1 ∈ (Finset.Ico 1 (p * q * m)).filter (fun d => d ∣ p * q * m) := by
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨Nat.mul_pos hq.pos hm_pos, ?_⟩, ⟨p, by ring⟩⟩
          calc d1 = 1 * (q * m) := (one_mul _).symm
            _ < p * (q * m) := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hm_pos)
            _ = p * q * m := by ring
        have hd2_mem : d2 ∈ (Finset.Ico 1 (p * q * m)).filter (fun d => d ∣ p * q * m) := by
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨Nat.mul_pos hp.pos hm_pos, ?_⟩, ⟨q, by ring⟩⟩
          calc d2 = 1 * (p * m) := (one_mul _).symm
            _ < q * (p * m) := Nat.mul_lt_mul_of_pos_right hq.one_lt (Nat.mul_pos hp.pos hm_pos)
            _ = p * q * m := by ring
        have hdvd1 : d1 ∣ ((Finset.Ico 1 (p * q * m)).filter (fun d => d ∣ p * q * m)).lcm (id : ℕ → ℕ) :=
          Finset.dvd_lcm hd1_mem
        have hdvd2 : d2 ∣ ((Finset.Ico 1 (p * q * m)).filter (fun d => d ∣ p * q * m)).lcm (id : ℕ → ℕ) :=
          Finset.dvd_lcm hd2_mem
        have hlcm12 : Nat.lcm d1 d2 = p * q * m := by
          dsimp [d1, d2]
          rw [Nat.lcm_mul_right, hcop.symm.lcm_eq_mul]
          ring
        have hdvd12 : Nat.lcm d1 d2 ∣
            ((Finset.Ico 1 (p * q * m)).filter (fun d => d ∣ p * q * m)).lcm (id : ℕ → ℕ) :=
          Nat.lcm_dvd hdvd1 hdvd2
        rw [hlcm12] at hdvd12
        exact hdvd12
    exact ⟨hlcm, by rw [hlcm, Nat.div_self hn]⟩
  · decide

/-- **Theorem II.2 (`Prop. II.3` / `VDF-163` + algebraic GHZ lemma `R16b` + `Astra II-SPEC-P1-01`):** -/
theorem vdf_II_token_counterwitness_and_ghz_parity_contradiction :
    (let directA : Bool → ℝ → ℝ → ℕ := fun s _ _ => if s then 1 else 0
     let directB : Bool → ℝ → ℝ → ℕ := fun s _ _ => if s then 0 else 1
     let recombPlusProb : ℝ → ℝ → ℝ := fun φA φB => (1 + Real.cos (φA - φB)) / 2
     (∀ (s : Bool) (φA φB : ℝ),
       directA s φA φB + directB s φA φB = 1 ∧ directA s φA φB * directB s φA φB = 0) ∧
     (∀ φA φB : ℝ,
       ((directA false φA φB : ℝ) + (directA true φA φB : ℝ)) / 2 = 1 / 2 ∧
       ((directB false φA φB : ℝ) + (directB true φA φB : ℝ)) / 2 = 1 / 2 ∧
       (((directA false φA φB * directB false φA φB : ℕ) : ℝ) +
        ((directA true φA φB * directB true φA φB : ℕ) : ℝ)) / 2 = 0) ∧
     (∀ (s : Bool) (φA φB₁ φB₂ : ℝ), directA s φA φB₁ = directA s φA φB₂) ∧
     (∀ (s : Bool) (φA₁ φA₂ φB : ℝ), directB s φA₁ φB = directB s φA₂ φB) ∧
     (∀ φA φB : ℝ, 0 ≤ recombPlusProb φA φB ∧ recombPlusProb φA φB ≤ 1) ∧
     (∀ φ : ℝ, recombPlusProb φ φ = 1 ∧ recombPlusProb (φ + Real.pi) φ = 0)) ∧
    (∀ a₀ a₁ b₀ b₁ c₀ c₁ : ℤ,
      a₀ ^ 2 = 1 → a₁ ^ 2 = 1 → b₀ ^ 2 = 1 → b₁ ^ 2 = 1 → c₀ ^ 2 = 1 → c₁ ^ 2 = 1 →
      ¬ (a₁ * b₀ * c₀ = 1 ∧ a₀ * b₁ * c₀ = 1 ∧ a₀ * b₀ * c₁ = 1 ∧ a₁ * b₁ * c₁ = -1)) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s _ _; cases s <;> simp
    · intro _ _; norm_num
    · intro _ _ _ _; rfl
    · intro _ _ _ _; rfl
    · intro φA φB
      dsimp
      have hlo := Real.neg_one_le_cos (φA - φB)
      have hhi := Real.cos_le_one (φA - φB)
      constructor <;> linarith
    · intro φ
      have hsub : φ + Real.pi - φ = Real.pi := by ring
      simp [sub_self, hsub, Real.cos_zero, Real.cos_pi]
  · intro a₀ a₁ b₀ b₁ c₀ c₁ ha₀ ha₁ hb₀ hb₁ hc₀ hc₁ h
    rcases h with ⟨h1, h2, h3, h4⟩
    have hprod : (a₁ * b₀ * c₀) * (a₀ * b₁ * c₀) * (a₀ * b₀ * c₁) * (a₁ * b₁ * c₁) = 1 := by
      calc (a₁ * b₀ * c₀) * (a₀ * b₁ * c₀) * (a₀ * b₀ * c₁) * (a₁ * b₁ * c₁)
          = (a₀ ^ 2) * (a₁ ^ 2) * (b₀ ^ 2) * (b₁ ^ 2) * (c₀ ^ 2) * (c₁ ^ 2) := by ring
        _ = 1 := by rw [ha₀, ha₁, hb₀, hb₁, hc₀, hc₁]; ring
    rw [h1, h2, h3, h4] at hprod
    norm_num at hprod

/-- **Theorem II.3 (`Prop. II.5(b,c)` / `VDF-191b`, `192` — `Astra II-P1-01` & `II-SPEC-P0-02`):** -/
theorem vdf_II_eberhard_loss_hyperbola_and_half_efficiency_wall :
    (∀ (T : NoSignalingEffectTable) (a b : ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (a ≤ 1 / 2 ∨ b ≤ 1 / 2) →
      |dampedChsh T a b| ≤ 2) ∧
    (∀ (T : NoSignalingEffectTable) (a b : ℝ),
      0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 3 ≤ 1 / a + 1 / b →
      dampedChsh T a b ≤ 2 ∧
      ((∀ i j : Fin 2, 0 ≤ dampedCorrelator T a b i j) → |dampedChsh T a b| ≤ 2)) ∧
    (∀ a b : ℝ, 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 1 / a + 1 / b < 3 →
      ∃ r : ℝ, 0 < r ∧ 2 < tmsvChsh a b r) ∧
    ((∃ T₀ : NoSignalingEffectTable, dampedChsh T₀ 1 1 = 2) ∧
     (∃ T_PR : NoSignalingEffectTable, dampedChsh T_PR 1 1 = 4)) ∧
    ((∀ (η : ℝ) (m : ℕ), 0 < η → η ≤ 1 →
      0 ≤ effectiveParityEffectEigenvalue η m ∧
      effectiveParityEffectEigenvalue η m ≤ 1 ∧
      1 - 2 * max η (1 / 2) * effectiveParityEffectEigenvalue η m = (1 - 2 * η) ^ m) ∧
     (∀ (T : NoSignalingEffectTable) (a b : ℝ),
      0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ((a ≤ 1 / 2 ∨ b ≤ 1 / 2) → |dampedChsh T (max a (1 / 2)) (max b (1 / 2))| ≤ 2) ∧
      (3 ≤ 1 / a + 1 / b → dampedChsh T (max a (1 / 2)) (max b (1 / 2)) ≤ 2))) := by
  have h_wall : ∀ (T : NoSignalingEffectTable) (a b : ℝ),
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (a ≤ 1 / 2 ∨ b ≤ 1 / 2) →
      |dampedChsh T a b| ≤ 2 := by
    intro T a b ha0 ha1 hb0 hb1 hhalf
    rw [abs_le]
    rcases hhalf with ha_half | hb_half
    · refine ⟨dampedChsh_lower_of_left_half T ha0 ha_half hb0 hb1, ?_⟩
      apply dampedChsh_upper_of_three_ab_le T ha0 ha1 hb0 hb1
      nlinarith
    · refine ⟨dampedChsh_lower_of_right_half T ha0 ha1 hb0 hb_half, ?_⟩
      apply dampedChsh_upper_of_three_ab_le T ha0 ha1 hb0 hb1
      nlinarith
  have h_eb : ∀ (T : NoSignalingEffectTable) (a b : ℝ),
      0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 3 ≤ 1 / a + 1 / b →
      dampedChsh T a b ≤ 2 ∧
      ((∀ i j : Fin 2, 0 ≤ dampedCorrelator T a b i j) → |dampedChsh T a b| ≤ 2) := by
    intro T a b ha0 ha1 hb0 hb1 h3inv
    have h3 : 3 * a * b ≤ a + b := by
      have hab : 0 < a * b := mul_pos ha0 hb0
      have hmul := mul_le_mul_of_nonneg_right h3inv (le_of_lt hab)
      have hrhs : (1 / a + 1 / b) * (a * b) = b + a := by
        field_simp [ne_of_gt ha0, ne_of_gt hb0]
      linarith
    have hup := dampedChsh_upper_of_three_ab_le T (le_of_lt ha0) ha1 (le_of_lt hb0) hb1 h3
    refine ⟨hup, ?_⟩
    intro hcorr
    rw [abs_le]
    refine ⟨?_, hup⟩
    have hE11_le1 : dampedCorrelator T a b 1 1 ≤ 1 := by
      unfold dampedCorrelator
      have hp11x := T.hp_le_x 1 1
      have hp11y := T.hp_le_y 1 1
      have hx10 := T.hx0 1
      have hy10 := T.hy0 1
      have hid : 2 * a * T.x 1 + 2 * b * T.y 1 - 4 * a * b * T.p 1 1 =
          (2 * a * (1 - b)) * T.x 1 + (2 * b * (1 - a)) * T.y 1 +
            (2 * a * b) * (T.x 1 - T.p 1 1) + (2 * a * b) * (T.y 1 - T.p 1 1) := by ring
      have t1 : 0 ≤ (2 * a * (1 - b)) * T.x 1 := mul_nonneg (by nlinarith) hx10
      have t2 : 0 ≤ (2 * b * (1 - a)) * T.y 1 := mul_nonneg (by nlinarith) hy10
      have t3 : 0 ≤ (2 * a * b) * (T.x 1 - T.p 1 1) := mul_nonneg (by positivity) (by linarith)
      have t4 : 0 ≤ (2 * a * b) * (T.y 1 - T.p 1 1) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h00 := hcorr 0 0
    have h01 := hcorr 0 1
    have h10 := hcorr 1 0
    unfold dampedChsh
    linarith
  refine ⟨h_wall, h_eb, ?_, ?_, ?_⟩
  · intro a b ha0 ha1 hb0 hb1 h3inv
    let δ : ℝ := 3 * a * b - a - b
    have hδ : 0 < δ := by
      dsimp [δ]
      have hab : 0 < a * b := mul_pos ha0 hb0
      have hmul := mul_lt_mul_of_pos_right h3inv hab
      have hlhs : (1 / a + 1 / b) * (a * b) = b + a := by
        field_simp [ne_of_gt ha0, ne_of_gt hb0]
      linarith
    -- Pick explicit small squeezing r ∈ (0, 1/2] with r ≤ δ / 600
    let r : ℝ := min (1 / 2) (δ / 600)
    have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    have hr_δ : r ≤ δ / 600 := min_le_right _ _
    refine ⟨r, hr_pos, ?_⟩
    unfold tmsvChsh
    dsimp only []
    let s := Real.sinh r
    let s2 := Real.sinh (2 * r)
    let c := a + b - 2 * a * b
    have hc_nonneg : 0 ≤ c := by
      have : c = a * (1 - b) + b * (1 - a) := by dsimp [c]; ring
      rw [this]
      exact add_nonneg (mul_nonneg (le_of_lt ha0) (by linarith))
        (mul_nonneg (le_of_lt hb0) (by linarith))
    let D := 1 + 2 * c * s ^ 2
    let A := 1 + 2 * b * s ^ 2
    let B := 1 + 2 * a * s ^ 2
    have hD_ge1 : 1 ≤ D := by
      have : 0 ≤ 2 * c * s ^ 2 := mul_nonneg (mul_nonneg zero_le_two hc_nonneg) (sq_nonneg s)
      dsimp [D]; linarith
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
    rw [lt_div_iff₀ hD_pos]
    have hr_nn : 0 ≤ r := le_of_lt hr_pos
    have hs_ge : r ≤ s := self_le_sinh hr_nn
    have hs_le : s ≤ 2 * r := sinh_le_two_mul hr_nn (by linarith)
    have hs2_ge : 2 * r ≤ s2 := self_le_sinh (by linarith)
    have hs2_le : s2 ≤ 4 * r := by
      have := sinh_le_two_mul (by linarith : 0 ≤ 2 * r) (by linarith : 2 * r ≤ 1)
      linarith
    have hs_nonneg : 0 ≤ s := le_trans hr_nn hs_ge
    have hs2_nonneg : 0 ≤ s2 := le_trans (by positivity) hs2_ge
    have hs_taylor : s ≤ r + 2 * r ^ 3 := by
      dsimp [s]
      rw [Real.sinh_eq]
      have hexp_m : 1 - r + r ^ 2 / 2 - r ^ 3 / 6 ≤ Real.exp (-r) := exp_neg_lower hr_nn
      have hpoly_ge1 : 1 ≤ (1 - r + r ^ 2 / 2 - r ^ 3 / 6) * (1 + r + r ^ 2 / 2 + 2 * r ^ 3) := by
        have hr3_pos : 0 ≤ r ^ 3 := pow_nonneg hr_nn 3
        have hr2_le : r ^ 2 ≤ 1 / 4 := by
          calc r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hr_nn hr_half 2
            _ = 1 / 4 := by norm_num
        have hr3_le : r ^ 3 ≤ 1 / 8 := by
          calc r ^ 3 = r * r ^ 2 := by ring
            _ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) := mul_le_mul hr_half hr2_le (sq_nonneg r) (by norm_num)
            _ = 1 / 8 := by norm_num
        have hfac_pos : 0 ≤ (11 / 6 : ℝ) - (23 / 12 : ℝ) * r + (11 / 12 : ℝ) * r ^ 2 - (1 / 3 : ℝ) * r ^ 3 := by
          have hr2_pos : 0 ≤ r ^ 2 := sq_nonneg r
          linarith
        have hid_p : (1 - r + r ^ 2 / 2 - r ^ 3 / 6) * (1 + r + r ^ 2 / 2 + 2 * r ^ 3) - 1 =
            r ^ 3 * ((11 / 6 : ℝ) - (23 / 12 : ℝ) * r + (11 / 12 : ℝ) * r ^ 2 - (1 / 3 : ℝ) * r ^ 3) := by ring
        have hprod_pos := mul_nonneg hr3_pos hfac_pos
        linarith
      have hexp_r_le : Real.exp r ≤ 1 + r + r ^ 2 / 2 + 2 * r ^ 3 := by
        have hprod_exp : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
        have hpos_rhs : 0 ≤ 1 + r + r ^ 2 / 2 + 2 * r ^ 3 := by positivity
        have hmul_le : (1 - r + r ^ 2 / 2 - r ^ 3 / 6) * (1 + r + r ^ 2 / 2 + 2 * r ^ 3) ≤
            Real.exp (-r) * (1 + r + r ^ 2 / 2 + 2 * r ^ 3) :=
          mul_le_mul_of_nonneg_right hexp_m hpos_rhs
        have h1_le : 1 ≤ Real.exp (-r) * (1 + r + r ^ 2 / 2 + 2 * r ^ 3) :=
          le_trans hpoly_ge1 hmul_le
        have hexpm_pos : 0 < Real.exp (-r) := Real.exp_pos (-r)
        have hmul_r := mul_le_mul_of_nonneg_left h1_le (le_of_lt (Real.exp_pos r))
        have hcancel : Real.exp r * (Real.exp (-r) * (1 + r + r ^ 2 / 2 + 2 * r ^ 3)) =
            (Real.exp (-r) * Real.exp r) * (1 + r + r ^ 2 / 2 + 2 * r ^ 3) := by ring
        rw [hcancel, hprod_exp, one_mul, mul_one] at hmul_r
        exact hmul_r
      have hr3_nn : 0 ≤ r ^ 3 := pow_nonneg hr_nn 3
      linarith
    have hA_nn : 0 ≤ A := by
      have : 0 ≤ 2 * b * s ^ 2 := mul_nonneg (mul_nonneg zero_le_two (le_of_lt hb0)) (sq_nonneg s)
      dsimp [A]; linarith
    have hB_nn : 0 ≤ B := by
      have : 0 ≤ 2 * a * s ^ 2 := mul_nonneg (mul_nonneg zero_le_two (le_of_lt ha0)) (sq_nonneg s)
      dsimp [B]; linarith
    let u1 := 2 * a * A * r / D
    let u2 := 2 * b * B * r / D
    let w := 4 * a * b * s2 * r / D
    let u3 := (2 * a * A + 2 * b * B + 4 * a * b * s2) * r / D
    have hu1_pos : 0 ≤ u1 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt ha0)) hA_nn) hr_nn)
        (le_of_lt hD_pos)
    have hu2_pos : 0 ≤ u2 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hb0)) hB_nn) hr_nn)
        (le_of_lt hD_pos)
    have hw_pos : 0 ≤ w :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (le_of_lt ha0)) (le_of_lt hb0)) hs2_nonneg) hr_nn) (le_of_lt hD_pos)
    have hu3_eq : u3 = u1 + u2 + w := by
      dsimp [u1, u2, u3, w]; field_simp [ne_of_gt hD_pos]
    have hu3_pos : 0 ≤ u3 := by rw [hu3_eq]; linarith
    have hrew1 : -2 * a * A * r / D = -u1 := by dsimp [u1]; ring
    have hrew2 : -2 * b * B * r / D = -u2 := by dsimp [u2]; ring
    have hrew3 : -(2 * a * A + 2 * b * B + 4 * a * b * s2) * r / D = -u3 := by dsimp [u3]; ring
    change 2 * D < 1 + Real.exp (-2 * a * A * r / D) + Real.exp (-2 * b * B * r / D) -
      Real.exp (-(2 * a * A + 2 * b * B + 4 * a * b * s2) * r / D)
    rw [hrew1, hrew2, hrew3]
    exact tmsv_chsh_algebraic_gap a b δ r s s2 c D A B u1 u2 w u3
      (Real.exp (-u1)) (Real.exp (-u2)) (Real.exp (-u3))
      ha0 ha1 hb0 hb1 rfl hδ hr_pos hr_half hr_δ hs_nonneg hs_le hs_taylor
      hs2_nonneg hs2_ge hs2_le rfl rfl rfl rfl rfl rfl rfl hu3_eq
      (exp_neg_lower hu1_pos) (exp_neg_lower hu2_pos) (exp_neg_upper hu3_pos)
  · constructor
    · refine ⟨{
        x := fun _ => 0
        y := fun _ => 0
        p := fun _ _ => 0
        hx0 := fun _ => le_rfl
        hx1 := fun _ => zero_le_one
        hy0 := fun _ => le_rfl
        hy1 := fun _ => zero_le_one
        hp_nonneg := fun _ _ => le_rfl
        hp_le_x := fun _ _ => le_rfl
        hp_le_y := fun _ _ => le_rfl
        hp_lower := fun _ _ => by norm_num }, ?_⟩
      unfold dampedChsh dampedCorrelator
      norm_num
    · refine ⟨{
        x := fun _ => 1 / 2
        y := fun _ => 1 / 2
        p := fun i j => if i = 1 ∧ j = 1 then 0 else 1 / 2
        hx0 := fun _ => by norm_num
        hx1 := fun _ => by norm_num
        hy0 := fun _ => by norm_num
        hy1 := fun _ => by norm_num
        hp_nonneg := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
        hp_le_x := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
        hp_le_y := fun i j => by fin_cases i <;> fin_cases j <;> norm_num
        hp_lower := fun i j => by fin_cases i <;> fin_cases j <;> norm_num }, ?_⟩
      unfold dampedChsh dampedCorrelator
      norm_num
  · constructor
    · intro η m hη0 hη1
      unfold effectiveParityEffectEigenvalue
      have hmax_ge : (1 / 2 : ℝ) ≤ max η (1 / 2) := le_max_right η (1 / 2)
      have hden_pos : 0 < 2 * max η (1 / 2) := by linarith
      have hden_ne : 2 * max η (1 / 2) ≠ 0 := ne_of_gt hden_pos
      have hrecon : 1 - 2 * max η (1 / 2) * ((1 - (1 - 2 * η) ^ m) / (2 * max η (1 / 2))) =
          (1 - 2 * η) ^ m := by
        field_simp [hden_ne]; ring
      by_cases hhalf : η ≤ 1 / 2
      · have hmax : max η (1 / 2) = 1 / 2 := max_eq_right hhalf
        have hbase0 : 0 ≤ 1 - 2 * η := by linarith
        have hbase1 : 1 - 2 * η ≤ 1 := by linarith
        have hpow0 : 0 ≤ (1 - 2 * η) ^ m := pow_nonneg hbase0 m
        have hpow1 : (1 - 2 * η) ^ m ≤ 1 := pow_le_one₀ hbase0 hbase1
        refine ⟨?_, ?_, hrecon⟩
        · rw [hmax]; linarith
        · rw [hmax]; linarith
      · have hgt : 1 / 2 < η := lt_of_not_ge hhalf
        have hmax : max η (1 / 2) = η := max_eq_left (le_of_lt hgt)
        let u : ℝ := 2 * η - 1
        have hu0 : 0 < u := by dsimp [u]; linarith
        have hu1 : u ≤ 1 := by dsimp [u]; linarith
        have hrew_base : 1 - 2 * η = -u := by dsimp [u]; ring
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · refine ⟨?_, ?_, hrecon⟩
          · simp
          · rw [hmax]; simp
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hm_pos)
          rw [Nat.succ_eq_add_one] at hrecon ⊢
          have huk_le1 : u ^ k ≤ 1 := pow_le_one₀ (le_of_lt hu0) hu1
          have habs : |(-u) ^ (k + 1)| ≤ u := by
            rw [abs_pow, abs_neg, abs_of_pos hu0, pow_succ']
            nlinarith
          have hbounds := abs_le.mp habs
          refine ⟨?_, ?_, hrecon⟩
          · apply div_nonneg _ (le_of_lt hden_pos)
            rw [hrew_base]
            linarith
          · rw [hmax, div_le_one (by linarith : 0 < 2 * η), hrew_base]
            have hu_val : u = 2 * η - 1 := rfl
            linarith
    · intro T a b ha0 ha1 hb0 hb1
      have ha_eff0 : 0 < max a (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right a (1 / 2))
      have ha_eff1 : max a (1 / 2) ≤ 1 := max_le ha1 (by norm_num)
      have hb_eff0 : 0 < max b (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right b (1 / 2))
      have hb_eff1 : max b (1 / 2) ≤ 1 := max_le hb1 (by norm_num)
      constructor
      · intro hhalf
        apply h_wall T (max a (1 / 2)) (max b (1 / 2)) (le_of_lt ha_eff0) ha_eff1 (le_of_lt hb_eff0) hb_eff1
        rcases hhalf with ha_le | hb_le
        · left; rw [max_eq_right ha_le]
        · right; rw [max_eq_right hb_le]
      · intro h3inv
        by_cases hhalf : a ≤ 1 / 2 ∨ b ≤ 1 / 2
        · have habs := h_wall T (max a (1 / 2)) (max b (1 / 2))
            (le_of_lt ha_eff0) ha_eff1 (le_of_lt hb_eff0) hb_eff1 (by
              rcases hhalf with ha_le | hb_le
              · left; rw [max_eq_right ha_le]
              · right; rw [max_eq_right hb_le])
          exact (abs_le.mp habs).2
        · push_neg at hhalf
          rw [max_eq_left (le_of_lt hhalf.1), max_eq_left (le_of_lt hhalf.2)]
          exact (h_eb T a b ha0 ha1 hb0 hb1 h3inv).1

/-- **Theorem II.4 (`Prop. II.6(a)(ii)` & `Prop. II.7(a)` / `VDF-176`, `178`, `AQ-E62` + `Astra II-SPEC-P1-03`):** -/
theorem vdf_II_subtractive_ladder_and_darboux_planck_universality :
    (∀ (S : Set ℝ) (Δ : ℝ),
      0 < Δ → (0 : ℝ) ∈ S → Δ ∈ S →
      (∀ x ∈ S, 0 ≤ x) →
      (∀ x ∈ S, 0 < x → Δ ≤ x) →
      (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) →
      ((∀ x ∈ S, 0 < x → x - Δ ∈ S) ↔
        S = {x : ℝ | ∃ n : ℕ, x = (n : ℝ) * Δ})) ∧
    ((0 : ℝ) ∈ incommensurableSemigroup ∧
     (1 : ℝ) ∈ incommensurableSemigroup ∧
     Real.sqrt 2 ∈ incommensurableSemigroup ∧
     (∀ x ∈ incommensurableSemigroup, ∀ y ∈ incommensurableSemigroup,
       x + y ∈ incommensurableSemigroup) ∧
     (∀ x ∈ incommensurableSemigroup, 0 < x → 1 ≤ x) ∧
     (Real.sqrt 2 - 1) ∉ incommensurableSemigroup) ∧
    (∀ Δ : ℝ → ℝ,
      (∀ ω : ℝ, 0 < ω → 0 < Δ ω) →
      (∀ ω₁ ω₂ : ℝ, 0 < ω₁ → 0 < ω₂ → Δ (ω₁ + ω₂) = Δ ω₁ + Δ ω₂) →
      0 < Δ 1 ∧ ∀ ω : ℝ, 0 < ω → Δ ω = Δ 1 * ω) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S Δ hΔ h0 hΔmem hnonneg hgap hadd
    constructor
    · intro hsub
      ext x
      constructor
      · intro hx
        have hx0 : 0 ≤ x := hnonneg x hx
        let k : ℕ := ⌊x / Δ⌋₊
        have hiter : ∀ m : ℕ, m ≤ k → x - (m : ℝ) * Δ ∈ S := by
          intro m
          induction m with
          | zero => intro _; simpa using hx
          | succ m ih =>
            intro hmk
            have hmem : x - (m : ℝ) * Δ ∈ S := ih (Nat.le_of_succ_le hmk)
            have hm_lt : (m : ℝ) < x / Δ := by
              have hk_le : (k : ℝ) ≤ x / Δ := Nat.floor_le (div_nonneg hx0 (le_of_lt hΔ))
              have hlt : (m : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hmk)
              linarith
            have hpos_rem : 0 < x - (m : ℝ) * Δ := by
              have := (lt_div_iff₀ hΔ).mp hm_lt
              linarith
            have hnext := hsub (x - (m : ℝ) * Δ) hmem hpos_rem
            push_cast
            convert hnext using 1
            ring
        have hremS : x - (k : ℝ) * Δ ∈ S := hiter k le_rfl
        have hrem_nonneg : 0 ≤ x - (k : ℝ) * Δ := hnonneg _ hremS
        have hrem_lt : x - (k : ℝ) * Δ < Δ := by
          have hlt_div : x / Δ < (k : ℝ) + 1 := Nat.lt_floor_add_one (x / Δ)
          have := (div_lt_iff₀ hΔ).mp hlt_div
          linarith
        have hrem_zero : x - (k : ℝ) * Δ = 0 := by
          by_contra hne
          have hpos_rem : 0 < x - (k : ℝ) * Δ := lt_of_le_of_ne hrem_nonneg (Ne.symm hne)
          have hge := hgap _ hremS hpos_rem
          linarith
        exact ⟨k, by linarith⟩
      · rintro ⟨n, rfl⟩
        induction n with
        | zero => simpa using h0
        | succ n ih =>
          push_cast
          have : ((n : ℝ) + 1) * Δ = (n : ℝ) * Δ + Δ := by ring
          rw [this]
          exact hadd _ ih _ hΔmem
    · rintro rfl x ⟨n, rfl⟩ hx
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hx
      · refine ⟨n - 1, ?_⟩
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        rw [Nat.cast_sub hn, Nat.cast_one]
        ring
  · refine ⟨⟨0, 0, by simp⟩, ⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩, ?_, ?_, ?_⟩
    · rintro x ⟨mx, nx, rfl⟩ y ⟨my, ny, rfl⟩
      refine ⟨mx + my, nx + ny, ?_⟩
      push_cast; ring
    · rintro x ⟨m, n, rfl⟩ hx
      have hsq2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hx
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
          nlinarith
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        have hn0 : (0 : ℝ) ≤ (n : ℝ) * Real.sqrt 2 := by positivity
        linarith
    · rintro ⟨m, n, heq⟩
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hm_pos : 0 < (m : ℝ) + 1 := by positivity
      have hrel : (m : ℝ) + 1 = (1 - (n : ℝ)) * Real.sqrt 2 := by linarith
      have hn_lt1 : (n : ℝ) < ((1 : ℕ) : ℝ) := by
        simp only [Nat.cast_one]
        by_contra hge
        have : (1 - (n : ℝ)) * Real.sqrt 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hsq2_pos)
        linarith
      have hn_lt1_nat : n < 1 := Nat.cast_lt.mp hn_lt1
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hrel
      have hsq_eq : ((m : ℝ) + 1) ^ 2 = 2 := by
        rw [hrel, hsq2_sq]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · norm_num at hsq_eq
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        nlinarith
  · intro Δ hpos hadd
    have hΔ1 : 0 < Δ 1 := hpos 1 zero_lt_one
    refine ⟨hΔ1, ?_⟩
    have hnat : ∀ (n : ℕ) (x : ℝ), 0 < n → 0 < x → Δ ((n : ℝ) * x) = (n : ℝ) * Δ x := by
      intro n
      induction n with
      | zero => intro _ hn; exact False.elim (Nat.lt_irrefl 0 hn)
      | succ n ih =>
        intro x _ hx
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hnx : 0 < (n : ℝ) * x := mul_pos (Nat.cast_pos.mpr hn) hx
          have hsplit : ((n + 1 : ℕ) : ℝ) * x = (n : ℝ) * x + x := by push_cast; ring
          rw [hsplit, hadd _ _ hnx hx, ih x hn hx]
          push_cast; ring
    have hrat : ∀ q : ℚ, 0 < q → Δ (q : ℝ) = Δ 1 * (q : ℝ) := by
      intro q hq
      have hnum_pos : 0 < q.num.natAbs := by
        have : 0 < q.num := Rat.num_pos.mpr hq
        omega
      have hden_pos : 0 < q.den := q.den_pos
      have hqR_pos : 0 < (q : ℝ) := Rat.cast_pos.mpr hq
      have hnum_eq : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
        have hnonneg : 0 ≤ q.num := le_of_lt (Rat.num_pos.mpr hq)
        have h_int : ((q.num.natAbs : ℕ) : ℤ) = q.num := by omega
        have h_real : (((q.num.natAbs : ℕ) : ℤ) : ℝ) = (q.num : ℝ) :=
          congrArg (Int.cast : ℤ → ℝ) h_int
        simpa only [Int.cast_natCast] using h_real
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hden_pos)
      have hq_ratio : (q : ℝ) = ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ) := by
        rw [Rat.cast_def q, hnum_eq]
      have hmul_den : ((q.den : ℕ) : ℝ) * (q : ℝ) = ((q.num.natAbs : ℕ) : ℝ) * 1 := by
        rw [hq_ratio]
        field_simp [hden_ne]
      have h1 := hnat q.den (q : ℝ) hden_pos hqR_pos
      have h2 := hnat q.num.natAbs 1 hnum_pos zero_lt_one
      rw [hmul_den, h2] at h1
      calc Δ (q : ℝ) = (((q.den : ℕ) : ℝ) * Δ (q : ℝ)) / (q.den : ℝ) := by
            field_simp [hden_ne]
        _ = (((q.num.natAbs : ℕ) : ℝ) * Δ 1) / (q.den : ℝ) := by rw [← h1]
        _ = Δ 1 * (((q.num.natAbs : ℕ) : ℝ) / (q.den : ℝ)) := by ring
        _ = Δ 1 * (q : ℝ) := by rw [← hq_ratio]
    have hmono : ∀ u v : ℝ, 0 < u → u < v → Δ u < Δ v := by
      intro u v hu huv
      have hv_eq : v = u + (v - u) := by ring
      have hdiff_pos : 0 < v - u := sub_pos.mpr huv
      rw [hv_eq, hadd u (v - u) hu hdiff_pos]
      linarith [hpos (v - u) hdiff_pos]
    intro ω hω
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hratio_lt : Δ ω / Δ 1 < ω := (div_lt_iff₀ hΔ1).mpr (by linarith)
      have hratio_pos : 0 < Δ ω / Δ 1 := div_pos (hpos ω hω) hΔ1
      rcases exists_rat_btwn hratio_lt with ⟨q, hq_lo, hq_hi⟩
      have hqR_pos : 0 < (q : ℝ) := lt_trans hratio_pos hq_lo
      have hq_pos : 0 < q := Rat.cast_pos.mp hqR_pos
      have hΔq_lt : Δ (q : ℝ) < Δ ω := hmono (q : ℝ) ω hqR_pos hq_hi
      rw [hrat q hq_pos] at hΔq_lt
      have hgt' : Δ ω < (q : ℝ) * Δ 1 := (div_lt_iff₀ hΔ1).mp hq_lo
      linarith
    · have hratio_gt : ω < Δ ω / Δ 1 := (lt_div_iff₀ hΔ1).mpr (by linarith)
      rcases exists_rat_btwn hratio_gt with ⟨q, hq_lo, hq_hi⟩
      have hqR_pos : 0 < (q : ℝ) := lt_trans hω hq_lo
      have hq_pos : 0 < q := Rat.cast_pos.mp hqR_pos
      have hΔq_gt : Δ ω < Δ (q : ℝ) := hmono ω (q : ℝ) hω hq_lo
      rw [hrat q hq_pos] at hΔq_gt
      have hlt' : (q : ℝ) * Δ 1 < Δ ω := (lt_div_iff₀ hΔ1).mp hq_hi
      linarith

end ResearchProofs.Projects.VdfPaperII
