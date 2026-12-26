import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperII

/-!
# Naturalistic Mathematics II: Fields, Light, and the Quantum Threshold (`Spec.lean`, v3)

Frozen formal specification for Pipeline 6 (`.LEAN`, `leanprover/lean4:v4.36.0`)
incorporating all Round-1 and Round-2 Cross-Provider Spec-Review requirements (`Astra 6.3`,
`01a2b077` & `01a2b08b`):

1. `vdf_II_von_mangoldt_clock_quotient_and_rook_counterwitness`
   (arithmetic clock quotient from `VDF-030` and `K_4 □ K_4` counterwitness from `Astra II-P0-03`):
   Exact proper-divisor LCM index `p^k / R(p^k) = p` on prime powers vs. `1` on mixed composites,
   paired with the `4 × 4` rook graph `K_4 □ K_4` counterwitness (degree 6, 2 common neighbors
   for every distinct pair, yet no two disjoint closed neighborhoods).
2. `vdf_II_token_counterwitness_and_ghz_parity_contradiction`
   (`Prop. II.3` / `VDF-163`, `NG-M45`, and algebraic GHZ parity lemma of `Route R16b`,
   upgraded per `Astra II-SPEC-P1-01`):
   Local-classical empty-wave + uniformly weighted (`1/2`) binary token model with exact
   single-shot exclusivity, uniform `1/2` marginals and zero average coincidence, bilateral
   no-signaling phase independence, `[0, 1]` recombination probability bounds, and unit
   Mach–Zehnder visibility, contrasted against the deterministic 3-mode GHZ/Mermin `±1`
   parity contradiction.
3. `vdf_II_eberhard_loss_hyperbola_and_half_efficiency_wall`
   (`Prop. II.5(b,c)` / `VDF-191b`, `192` via `Astra II-P1-01`, `II-SPEC-P0-02`, and
   `II-SPEC-R2-P1-01`):
   Necessary direction proved over the explicitly named outer Fréchet relaxation
   `NoSignalingEffectTable` together with the exact effective-parameter Fock-parity embedding
   `ã = max(a, 1/2), b̃ = max(b, 1/2)` (`X_i = (I - M_a(α_i)) / (2 ã)`, whose Fock eigenvalues
   `(1 - (1 - 2a)^m) / (2 max(a, 1/2))` lie in `[0, 1]` across the entire range `0 < a ≤ 1`,
   including `0 < a < 1/2`, and satisfy `I - 2 ã X_i = M_a(α_i)`): universal one-sided `50%`
   wall `|S| ≤ 2` and asymmetric Eberhard bound `1/a + 1/b ≥ 3 → S ≤ 2` both on raw table
   parameters and on the effective Fock-parity parameters `(max(a, 1/2), max(b, 1/2))`;
   sufficient converse direction proved directly on the exact Gaussian damped-TMSV
   displaced-parity functional `tmsvChsh a b r` (`α₀ = β₀ = 0, α₁ = √r, β₁ = -√r`).
4. `vdf_II_subtractive_ladder_and_darboux_planck_universality`
   (`Prop. II.6(a)(ii)` & `Prop. II.7(a)` / `VDF-176`, `178`, `AQ-E62` + `Astra II-SPEC-P1-03`):
   Full bidirectional equivalence `(∀ x ∈ S, 0 < x → x - Δ ∈ S) ↔ S = {n · Δ | n ∈ ℕ}`
   for nonnegative additive submonoids with minimum positive gap `Δ > 0`, contrasted against
   `ℕ₀ + √2 ℕ₀` (`NG-M49b`), plus continuity-free Darboux–Cauchy linearity `Δ(ω) = Δ(1) · ω`
   on `(0, ∞)` from strict positivity and additivity alone.
-/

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
`II-SPEC-P0-02`). Every bipartite quantum state `ρ` and local POVM effect pairs
`0 ≼ X₀, X₁ ≼ I`, `0 ≼ Y₀, Y₁ ≼ I` satisfy these four positivity inequalities via
`⟨X_i ⊗ Y_j⟩ ≥ 0`, `⟨X_i ⊗ (I - Y_j)⟩ ≥ 0`, `⟨(I - X_i) ⊗ Y_j⟩ ≥ 0`, and
`⟨(I - X_i) ⊗ (I - Y_j)⟩ ≥ 0`; conversely, this table class is a strict outer
relaxation (also containing non-quantum Popescu–Rohrlich tables with `S = 4`),
making upper bounds proved on `NoSignalingEffectTable` a fortiori valid for all
quantum states and measurements. -/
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

/-- Dichotomic correlator `1 - 2 a x_i - 2 b y_j + 4 a b p_{ij}` associated with a
`NoSignalingEffectTable` at scaling parameters `(a, b)`. For damped Fock-parity
measurements at physical arm efficiencies `(η_A, η_B) ∈ (0, 1]²`, setting effective
parameters `ã = max(η_A, 1/2)` and `b̃ = max(η_B, 1/2)` guarantees valid POVM effects
`X_i = (I - M_{η_A}(α_i)) / (2 ã)` and `Y_j = (I - M_{η_B}(β_j)) / (2 b̃)` across all
`(η_A, η_B) ∈ (0, 1]²` (`VDF-191`, `192`, `Astra II-SPEC-R2-P1-01`). -/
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
squeezed vacuum (TMSV) at squeezing parameter `r` under arm efficiencies `a = η_A`,
`b = η_B` for displacements `α₀ = β₀ = 0`, `α₁ = √r`, `β₁ = -√r` (`Prop. II.5(c)`,
Paper II Eq. (12) / `Astra II-SPEC-P0-02`). -/
noncomputable def tmsvChsh (a b r : ℝ) : ℝ :=
  let D := 1 + 2 * (a + b - 2 * a * b) * Real.sinh r ^ 2
  let A := 1 + 2 * b * Real.sinh r ^ 2
  let B := 1 + 2 * a * Real.sinh r ^ 2
  (1 + Real.exp (-2 * a * A * r / D) + Real.exp (-2 * b * B * r / D) -
   Real.exp (-(2 * a * A + 2 * b * B + 4 * a * b * Real.sinh (2 * r)) * r / D)) / D

/-- Incommensurable two-generator energy semigroup `S_{1, √2} = ℕ₀ + √2 ℕ₀` (`NG-M49b`). -/
def incommensurableSemigroup : Set ℝ :=
  {x : ℝ | ∃ m n : ℕ, x = (m : ℝ) + (n : ℝ) * Real.sqrt 2}

/-- **Theorem II.1 (arithmetic clock quotient `VDF-030` & rook counterwitness `Astra II-P0-03`):**
(a) On every prime power `p^k` (`p` prime, `k ≥ 1`), `properDivisorLcm (p^k) = p^(k-1)` with
fiber size `p^k / R(p^k) = p`; on every `n` divisible by two distinct primes `p ≠ q`,
`properDivisorLcm n = n` with fiber size `1`.
(b) On `K_4 □ K_4`, every vertex has degree `6` and every distinct pair has exactly `2`
common neighbors, yet no two vertices have disjoint closed neighborhoods. -/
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
  sorry

/-- **Theorem II.2 (`Prop. II.3` / `VDF-163` + algebraic GHZ lemma `R16b` + `Astra II-SPEC-P1-01`):**
(a) Constructive dual-ontology empty-wave + uniformly weighted (`1/2`) binary token local model
(`s ∈ Bool`, phases `φ_A, φ_B`) achieving exact single-shot exclusivity, `1/2` uniform marginals
with zero average coincidence, bilateral no-signaling phase independence, valid `[0, 1]`
recombination probability range, and full Mach–Zehnder recombination visibility `1`.
(b) Deterministic 3-mode GHZ/Mermin parity contradiction excluding all local `±1` instruction maps. -/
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
  sorry

/-- **Theorem II.3 (`Prop. II.5(b,c)` / `VDF-191b`, `192` — `Astra II-P1-01`, `II-SPEC-P0-02`, `II-SPEC-R2-P1-01`):**
(a) Universal one-sided `50%` wall across the full `NoSignalingEffectTable` outer relaxation:
if `0 ≤ a ≤ 1`, `0 ≤ b ≤ 1`, and `a ≤ 1/2 ∨ b ≤ 1/2`, then `|dampedChsh T a b| ≤ 2`.
(b) Asymmetric Eberhard hyperbola across `NoSignalingEffectTable`: if `0 < a ≤ 1`, `0 < b ≤ 1`,
and `1/a + 1/b ≥ 3`, then `dampedChsh T a b ≤ 2` (and `|dampedChsh T a b| ≤ 2` whenever all four
damped correlators are nonnegative).
(c) Physical Gaussian TMSV converse above the hyperbola: whenever `0 < a ≤ 1`, `0 < b ≤ 1`, and
`1/a + 1/b < 3`, there exists a squeezing parameter `r > 0` with `2 < tmsvChsh a b r`; moreover,
`NoSignalingEffectTable` contains both quantum-realizable classical tables (`S = 2`) and strict
super-quantum Popescu–Rohrlich tables (`S = 4` at `a = b = 1`).
(d) Exact effective-parameter Fock-parity model transfer (`ã = max(a, 1/2), b̃ = max(b, 1/2)`):
every Fock eigenvalue `effectiveParityEffectEigenvalue η m` lies in `[0, 1]` across all
`0 < η ≤ 1` and `m : ℕ` while reconstructing `(1 - 2 η)^m = 1 - 2 max(η, 1/2) * X_m`, and both
the one-sided `50%` wall and the Eberhard hyperbola hold on `dampedChsh T (max a (1/2)) (max b (1/2))`. -/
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
  sorry

/-- **Theorem II.4 (`Prop. II.6(a)(ii)` & `Prop. II.7(a)` / `VDF-176`, `178`, `AQ-E62` + `Astra II-SPEC-P1-03`):**
(a) Bidirectional characterization: for any nonnegative additive submonoid `S ⊆ [0, ∞)` with
`0 ∈ S`, `Δ ∈ S`, `Δ > 0`, and minimum positive gap `∀ x ∈ S, 0 < x → Δ ≤ x`, rest-free
minimum-quantum subtraction `∀ x ∈ S, 0 < x → x - Δ ∈ S` holds if and only if
`S = {n · Δ | n ∈ ℕ}`; whereas `incommensurableSemigroup = ℕ₀ + √2 ℕ₀` satisfies all remaining
axioms with minimum gap `1` yet violates subtraction at `√2` (`√2 - 1 ∉ S`).
(b) Continuity-free Darboux–Cauchy Planck universality: every function `Δ : ℝ → ℝ` satisfying
strict positivity and additivity on `(0, ∞)` satisfies `Δ ω = Δ 1 * ω` for all `ω > 0`. -/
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
  sorry

end ResearchProofs.Projects.VdfPaperII
