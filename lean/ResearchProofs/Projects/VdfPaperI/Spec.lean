import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperI

/-!
# Naturalistic Mathematics I: Before the Field (`Spec.lean`, v2)

Frozen formal specification for Pipeline 6 (`.LEAN`, `leanprover/lean4:v4.36.0`)
incorporating all Round-1 Cross-Provider Spec-Review requirements (`Astra 6.3`,
`01a2b077`):

1. `vdf_I_bilateral_rank_one_factorization` (`Prop. I.1(a)` / `VDF-001`):
   Full bilateral operational null-test characterization `PassesBilateralNullTests D a b ↔
   ∃ c : ℝ, ∀ i j, D i j = c * a i * b j` (including degenerate vanishing port vectors
   `a = 0` or `b = 0`), together with unique scalar `∃! c` when `a ≠ 0 ∧ b ≠ 0` and an
   explicit non-vacuous witness on `Fin 2`.
2. `vdf_I_setkey_product_bijection_and_covering_counterwitness` (`Prop. I.5(a)` / `VDF-023`
   + `Astra I-P0-01` & `I-SPEC-P0-02`):
   General `d`-axis finite Cartesian product bijection `X ≃ (∀ g : γ, α g)` for any finite
   family of commuting pure set-key groups (`2 ≤ Fintype.card (α g)`, non-identity keys)
   under the explicit state-covering axiom `SatisfiesMultiSetKeyCovering`, paired with the
   5-state counterwitness `X = Fin 5`, `γ = Fin 2`, `α = fun _ => Fin 2` (`|α g| = 2 ≥ 2`,
   all four keys non-identity) proving failure when state-covering is omitted.
3. `vdf_I_four_switch_b1_sharp_separation` (explicit witnesses from `VDF-006` and `VDF-008`):
   Explicit `3-vs-2` pair-insufficiency witness (`(1, 0)` vs. `(2, -1/2)` on `Fin 3`) and
   sharp `4`-switch B1 separation (`24` vs. `26` on `Finset.univ` with identical responses
   across all `15` subsets of cardinality `≤ 3`).
4. `vdf_I_crossed_probe_inversion_and_crosstalk_null` (`Prop. I.7`, `I.8` / `VDF-181`, `182`,
   `190` + `Astra I-SPEC-P1-03`):
   Explicit coaxial diagonal-drift gauge blindness (`NG-M50`), closed `45°` aspect-ratio
   inversion `q(x)` and direct measurement reconstruction from `(z_0, z_{π/4})`, global
   `1/2`-Lipschitz log-aspect bound, general `2θ` first-harmonic law across all probe angles
   `θ ∈ ℝ` (`90°` blindness `z_{π/2} = -z_0`), and exact three-angle `(0, π/8, π/4)`
   receiver-crosstalk formula `(1 - √2) * (ε / (1 - ε²)) * (g11 + g22)` vanishing iff `ε = 0`.
-/

/-- Operational bilateral null-test predicate (`VDF-001`): every input combination
orthogonal to `a` annihilates `D` on the left, and every output combination orthogonal
to `b` annihilates `D` on the right. -/
def PassesBilateralNullTests {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) : Prop :=
  (∀ u : ι → ℝ, (∑ i, u i * a i = 0) → ∀ j : κ, ∑ i, u i * D i j = 0) ∧
  (∀ v : κ → ℝ, (∑ j, b j * v j = 0) → ∀ i : ι, ∑ j, D i j * v j = 0)

/-- General multi-axis commuting family of pure non-identity set-key operations (`VDF-023`)
indexed by a coordinate-axis type `γ` and key-group types `α : γ → Type*`, prior to
imposing the state-covering axiom (`Astra I-P0-01`, `I-SPEC-P0-02`). -/
structure MultiAxisSetKeyPreSystem (X : Type*) (γ : Type*) (α : γ → Type*) where
  setKey : ∀ g : γ, α g → X → X
  nonId : ∀ (g : γ) (a : α g), ∃ x : X, setKey g a x ≠ x
  overwrite : ∀ (g : γ) (a₁ a₂ : α g) (x : X), setKey g a₁ (setKey g a₂ x) = setKey g a₁ x
  comm : ∀ {g₁ g₂ : γ}, g₁ ≠ g₂ → ∀ (a₁ : α g₁) (a₂ : α g₂) (x : X),
    setKey g₁ a₁ (setKey g₂ a₂ x) = setKey g₂ a₂ (setKey g₁ a₁ x)
  distinct : ∀ (g : γ) (a₁ a₂ : α g),
    (∀ x : X, setKey g a₁ x = x ↔ setKey g a₂ x = x) → a₁ = a₂
  jointFixUnique : ∀ (t : ∀ g : γ, α g), ∃! x : X, ∀ g : γ, setKey g (t g) x = x
  pointSep : ∀ x y : X,
    (∀ (g : γ) (a : α g), setKey g a x = x ↔ setKey g a y = y) → x = y

/-- Explicit state-covering condition (`Astra I-P0-01` repair of `VDF-023`): every state
`x ∈ X` is fixed by at least one key in every coordinate group `g : γ`. -/
def SatisfiesMultiSetKeyCovering {X γ : Type*} {α : γ → Type*}
    (S : MultiAxisSetKeyPreSystem X γ α) : Prop :=
  ∀ (x : X) (g : γ), ∃ a : α g, S.setKey g a x = x

/-- Product of symmetric coupling weights `c` along an ordered list of switch indices. -/
def chainWeightProd {n : ℕ} (c : Fin n → Fin n → ℝ) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 1
  | i :: j :: rest => c i j * chainWeightProd c (j :: rest)

/-- Ordered B1 subset response (`VDF-005`–`008`) for a duplicate-free total listing `order`
of `Fin n`, single-switch amplitudes `d`, symmetric pair weights `c`, and baseline `base`. -/
def b1OrderedResponse {n : ℕ} (base : ℝ) (d : Fin n → ℝ) (c : Fin n → Fin n → ℝ)
    (order : List (Fin n)) (S : Finset (Fin n)) : ℝ :=
  base + ∑ T ∈ S.powerset.filter (fun T => T.Nonempty),
    (∏ i ∈ T, d i) * chainWeightProd c (order.filter (fun i => i ∈ T))

/-- Symmetric two-color coupling matrix of the sharp 4-switch witness (`VDF-008`):
color `A = 1` on `{0,1}, {2,3}, {0,3}` and color `B = 2` on `{1,2}, {0,2}, {1,3}`. -/
def vdf008Coupling (i j : Fin 4) : ℝ :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
     (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
     (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) then 1
  else if i = j then 0
  else 2

/-- Closed `45°`-probe aspect-ratio inversion `q(x) = (x + √(x² + 4)) / 2` for `x = q - q⁻¹`
(`VDF-181`, `VDF-182`). -/
noncomputable def aspectFromDiff (x : ℝ) : ℝ :=
  (x + Real.sqrt (x ^ 2 + 4)) / 2

/-- Coaxial `2 × 2` readout `(D G D)_{ij}` of `G = [[g11, g12], [g12, g22]]` through
diagonal gain matrix `D = diag(d1, d2)` (`Prop. I.7(a)` / `NG-M50`). -/
def coaxialReadout (g11 g12 g22 d1 d2 : ℝ) : ℝ × ℝ × ℝ :=
  (d1 ^ 2 * g11, d1 * d2 * g12, d2 ^ 2 * g22)

/-- Projective correlation observable `z_θ = M_{12} / √(det M)` of a rotated unimodular
`SPD(2)` target `Ĝ = [[g11, g12], [g12, g22]]` (`g11 * g22 - g12² = 1`) read out after
rotation by `θ`, symmetric receiver crosstalk `K_ε = [[1, ε], [ε, 1]]` (`|ε| < 1`), and
arbitrary positive diagonal gain drift `(d1, d2)` (`VDF-181`, `VDF-190`). -/
noncomputable def driftedCrosstalkProbeZ
    (g11 g12 g22 θ ε d1 d2 : ℝ) : ℝ :=
  let r11 := Real.cos θ ^ 2 * g11 - 2 * Real.sin θ * Real.cos θ * g12 + Real.sin θ ^ 2 * g22
  let r22 := Real.sin θ ^ 2 * g11 + 2 * Real.sin θ * Real.cos θ * g12 + Real.cos θ ^ 2 * g22
  let r12 := Real.sin θ * Real.cos θ * (g11 - g22) + (Real.cos θ ^ 2 - Real.sin θ ^ 2) * g12
  let m11 := d1 ^ 2 * (r11 + 2 * ε * r12 + ε ^ 2 * r22)
  let m22 := d2 ^ 2 * (ε ^ 2 * r11 + 2 * ε * r12 + r22)
  let m12 := d1 * d2 * ((1 + ε ^ 2) * r12 + ε * (r11 + r22))
  m12 / Real.sqrt (m11 * m22 - m12 ^ 2)

/-- **Theorem I.1 (`Prop. I.1(a)` / `VDF-001`):** Full bilateral null-test rank-at-most-1
characterization (including degenerate zero port vectors), scalar uniqueness when `a ≠ 0`
and `b ≠ 0`, and explicit non-vacuous witness on `Fin 2`. -/
theorem vdf_I_bilateral_rank_one_factorization :
    (∀ {ι κ : Type*} [Fintype ι] [Fintype κ]
      (D : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ),
      (PassesBilateralNullTests D a b ↔
        ∃ c : ℝ, ∀ (i : ι) (j : κ), D i j = c * a i * b j) ∧
      (a ≠ 0 → b ≠ 0 → PassesBilateralNullTests D a b →
        ∃! c : ℝ, ∀ (i : ι) (j : κ), D i j = c * a i * b j)) ∧
    (∃ (D : Fin 2 → Fin 2 → ℝ) (a b : Fin 2 → ℝ),
      a 0 ≠ 0 ∧ b 0 ≠ 0 ∧ PassesBilateralNullTests D a b ∧ D 0 1 ≠ 0) := by
  sorry

/-- **Theorem I.2 (`Prop. I.5(a)` / `VDF-023` + `Astra I-P0-01` & `I-SPEC-P0-02`):**
(a) For any finite nonempty state space `X` and any finite family `γ` (`[DecidableEq γ]`)
of nontrivial coordinate key groups `α : γ → Type*` (`∀ g, 2 ≤ Fintype.card (α g)`), every
`MultiAxisSetKeyPreSystem X γ α` satisfying `SatisfiesMultiSetKeyCovering` admits an explicit
Cartesian product bijection `e : X ≃ (∀ g : γ, α g)` intertwining every `setKey g a` with
coordinate overwrite `Function.update · g a`.
(b) Without `SatisfiesMultiSetKeyCovering`, there exists a valid 5-state system on
`X = Fin 5`, `γ = Fin 2`, `α = fun _ => Fin 2` (with `2 ≤ Fintype.card (Fin 2)` on both axes
and all four keys non-identity) for which no bijection `Fin 5 ≃ (∀ _ : Fin 2, Fin 2)` exists. -/
theorem vdf_I_setkey_product_bijection_and_covering_counterwitness :
    (∀ {X γ : Type*} {α : γ → Type*}
      [Fintype X] [Nonempty X] [Fintype γ] [DecidableEq γ] [∀ g, Fintype (α g)]
      (_hcard : ∀ g : γ, 2 ≤ Fintype.card (α g))
      (S : MultiAxisSetKeyPreSystem X γ α),
      SatisfiesMultiSetKeyCovering S →
      ∃ e : X ≃ (∀ g : γ, α g),
        ∀ (g : γ) (a : α g) (x : X), e (S.setKey g a x) = Function.update (e x) g a) ∧
    ((∀ g : Fin 2, 2 ≤ Fintype.card (Fin 2)) ∧
     ∃ S : MultiAxisSetKeyPreSystem (Fin 5) (Fin 2) (fun _ => Fin 2),
       ¬ SatisfiesMultiSetKeyCovering S ∧ ¬ Nonempty (Fin 5 ≃ (∀ _ : Fin 2, Fin 2))) := by
  sorry

/-- **Theorem I.3 (explicit witnesses from `VDF-006` and `VDF-008`):**
(a) Explicit `3-vs-2` witness on `Fin 3`: `(d_i, c_{ij}) = (1, 0)` and `(2, -1/2)` with
`base = 0` produce identical raw responses (`= 2`) on all `3` two-switch subsets while
diverging (`3` vs. `2`) on the full `3`-switch set.
(b) Sharp `4`-switch B1 separation (`24` vs. `26`): orders `[0, 1, 2, 3]` and `[1, 3, 0, 2]`
with `base = 1`, `d ≡ 1`, and `vdf008Coupling` agree on every `S ⊆ Fin 4` with `S.card ≤ 3`,
yet evaluate to `24` and `26` on `Finset.univ`. -/
theorem vdf_I_four_switch_b1_sharp_separation :
    (let cZero : Fin 3 → Fin 3 → ℝ := fun _ _ => 0
     let cHalf : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 0 else (-1 / 2 : ℝ)
     let ord3 : List (Fin 3) := [0, 1, 2]
     (∀ S : Finset (Fin 3), S.card = 2 →
       b1OrderedResponse 0 (fun _ => 1) cZero ord3 S = 2 ∧
       b1OrderedResponse 0 (fun _ => 2) cHalf ord3 S = 2) ∧
     b1OrderedResponse 0 (fun _ => 1) cZero ord3 Finset.univ = 3 ∧
     b1OrderedResponse 0 (fun _ => 2) cHalf ord3 Finset.univ = 2) ∧
    (let ordA : List (Fin 4) := [0, 1, 2, 3]
     let ordB : List (Fin 4) := [1, 3, 0, 2]
     let d1 : Fin 4 → ℝ := fun _ => 1
     (∀ S : Finset (Fin 4), S.card ≤ 3 →
       b1OrderedResponse 1 d1 vdf008Coupling ordA S =
       b1OrderedResponse 1 d1 vdf008Coupling ordB S) ∧
     b1OrderedResponse 1 d1 vdf008Coupling ordA Finset.univ = 24 ∧
     b1OrderedResponse 1 d1 vdf008Coupling ordB Finset.univ = 26) := by
  sorry

/-- **Theorem I.4 (`Prop. I.7`, `I.8` / `VDF-181`, `182`, `190` + `Astra I-SPEC-P1-03`):**
(a) Coaxial diagonal-drift blindness (`NG-M50`): compensating `(s1, s2)` target scaling by
`(d1 / s1, d2 / s2)` leaves `coaxialReadout` invariant while scaling aspect ratio by `s1 / s2`.
(b) Closed `45°` algebraic inversion (`aspectFromDiff (q - q⁻¹) = q`), direct measurement
reconstruction `aspectFromDiff (2 * z_{π/4} / √(1 + z_0²)) = √(g11 / g22)` under arbitrary
independent positive diagonal gain drifts, and global `1/2`-Lipschitz log-aspect bound.
(c) General `2θ` first-harmonic probe law (`z_θ = g12 cos(2θ) + ((g11 - g22)/2) sin(2θ)`),
`90°` blindness `z_{π/2} = -z_0`, and exact three-angle `(0, π/8, π/4)` crosstalk deflection
`(1 - √2) * (ε / (1 - ε²)) * (g11 + g22)` vanishing iff `ε = 0`. -/
theorem vdf_I_crossed_probe_inversion_and_crosstalk_null :
    (∀ g11 g12 g22 d1 d2 s1 s2 : ℝ,
      0 < g11 → 0 < g22 → 0 < s1 → 0 < s2 →
      coaxialReadout (s1 ^ 2 * g11) (s1 * s2 * g12) (s2 ^ 2 * g22) (d1 / s1) (d2 / s2) =
        coaxialReadout g11 g12 g22 d1 d2 ∧
      Real.sqrt ((s1 ^ 2 * g11) / (s2 ^ 2 * g22)) = (s1 / s2) * Real.sqrt (g11 / g22)) ∧
    (∀ q : ℝ, 0 < q → aspectFromDiff (q - q⁻¹) = q) ∧
    (∀ g11 g12 g22 d01 d02 d41 d42 : ℝ,
      0 < g11 → g11 * g22 - g12 ^ 2 = 1 →
      0 < d01 → 0 < d02 → 0 < d41 → 0 < d42 →
      let z0 := driftedCrosstalkProbeZ g11 g12 g22 0 0 d01 d02
      let z45 := driftedCrosstalkProbeZ g11 g12 g22 (Real.pi / 4) 0 d41 d42
      aspectFromDiff (2 * z45 / Real.sqrt (1 + z0 ^ 2)) = Real.sqrt (g11 / g22)) ∧
    (∀ x₁ x₂ : ℝ,
      |Real.log (aspectFromDiff x₂) - Real.log (aspectFromDiff x₁)| ≤
        (1 / 2 : ℝ) * |x₂ - x₁|) ∧
    (∀ g11 g12 g22 θ d1 d2 : ℝ,
      0 < g11 → g11 * g22 - g12 ^ 2 = 1 → 0 < d1 → 0 < d2 →
      driftedCrosstalkProbeZ g11 g12 g22 θ 0 d1 d2 =
        g12 * Real.cos (2 * θ) + ((g11 - g22) / 2) * Real.sin (2 * θ)) ∧
    (∀ g11 g12 g22 d01 d02 d91 d92 : ℝ,
      0 < g11 → g11 * g22 - g12 ^ 2 = 1 →
      0 < d01 → 0 < d02 → 0 < d91 → 0 < d92 →
      driftedCrosstalkProbeZ g11 g12 g22 (Real.pi / 2) 0 d91 d92 =
        - driftedCrosstalkProbeZ g11 g12 g22 0 0 d01 d02) ∧
    (∀ g11 g12 g22 ε da1 da2 db1 db2 dc1 dc2 : ℝ,
      0 < g11 → g11 * g22 - g12 ^ 2 = 1 → |ε| < 1 →
      0 < da1 → 0 < da2 → 0 < db1 → 0 < db2 → 0 < dc1 → 0 < dc2 →
      driftedCrosstalkProbeZ g11 g12 g22 (Real.pi / 8) ε db1 db2 -
        (driftedCrosstalkProbeZ g11 g12 g22 0 ε da1 da2 +
         driftedCrosstalkProbeZ g11 g12 g22 (Real.pi / 4) ε dc1 dc2) / Real.sqrt 2 =
        (1 - Real.sqrt 2) * (ε / (1 - ε ^ 2)) * (g11 + g22) ∧
      ((1 - Real.sqrt 2) * (ε / (1 - ε ^ 2)) * (g11 + g22) = 0 ↔ ε = 0)) := by
  sorry

end ResearchProofs.Projects.VdfPaperI
