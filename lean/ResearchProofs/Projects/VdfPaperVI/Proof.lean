import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperVI

noncomputable def dirichletEnergy {V : Type*} [Fintype V] (c : V → V → ℝ) (u : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * (u x - u y) ^ 2

noncomputable def cutCapacity {V : Type*} [Fintype V] (c : V → V → ℝ) (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * |w x - w y|

def kronBoundaryFlux {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) (u : V → ℝ) : ℝ :=
  ∑ b ∈ Bnd, u b * (∑ y : V, c b y * (u b - u y))

def schurKronLaplacian {B I : Type*} [Fintype B] [Fintype I]
    (L_BB : Matrix B B ℝ) (L_BI : Matrix B I ℝ)
    (L_II_inv : Matrix I I ℝ) (L_IB : Matrix I B ℝ) : Matrix B B ℝ :=
  L_BB - L_BI * L_II_inv * L_IB

def graphLapBB {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∈ Bnd} {x : V // x ∈ Bnd} ℝ :=
  Matrix.of fun b₁ b₂ =>
    (if b₁ = b₂ then ∑ y : V, c b₁.1 y else 0) - c b₁.1 b₂.1

def graphLapBI {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∈ Bnd} {x : V // x ∉ Bnd} ℝ :=
  Matrix.of fun b j => -c b.1 j.1

def graphLapIB {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∉ Bnd} {x : V // x ∈ Bnd} ℝ :=
  Matrix.of fun i b => -c i.1 b.1

def graphLapII {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∉ Bnd} {x : V // x ∉ Bnd} ℝ :=
  Matrix.of fun i₁ i₂ =>
    (if i₁ = i₂ then ∑ y : V, c i₁.1 y else 0) - c i₁.1 i₂.1

def graphKronLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V)
    (L_II_inv : Matrix {x : V // x ∉ Bnd} {x : V // x ∉ Bnd} ℝ) :
    Matrix {x : V // x ∈ Bnd} {x : V // x ∈ Bnd} ℝ :=
  schurKronLaplacian (graphLapBB c Bnd) (graphLapBI c Bnd) L_II_inv (graphLapIB c Bnd)

def graphHarmonicExt {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd A : Finset V)
    (L_II_inv : Matrix {x : V // x ∉ Bnd} {x : V // x ∉ Bnd} ℝ) (x : V) : ℝ :=
  if hx : x ∈ Bnd then
    if x ∈ A then 1 else 0
  else
    (-((L_II_inv * graphLapIB c Bnd).mulVec
      (fun b : {y : V // y ∈ Bnd} => if b.1 ∈ A then (1 : ℝ) else 0))) ⟨x, hx⟩

def starSpokeEnergy (m k : ℕ) (u₀ : ℝ) : ℝ :=
  (k : ℝ) * (1 - u₀) ^ 2 + ((m - k : ℕ) : ℝ) * u₀ ^ 2

def bDist (a b : Bool) : ℝ :=
  if a = b then 0 else 1

noncomputable def setCutWeight {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (W : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * bDist (decide (u ∈ W)) (decide (v ∈ W))

def validCuts {V : Type*} [Fintype V] [DecidableEq V]
    (Bnd R : Finset V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (fun W => W ∩ Bnd = R)

noncomputable def minCutWeight {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd R : Finset V) : ℝ :=
  if h : (validCuts Bnd R).Nonempty then
    (validCuts Bnd R).inf' h (setCutWeight c)
  else
    0

def uncrossSetA {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  (X \ Y) ∩ Z

def uncrossSetB {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  (X ∩ Y) \ Z

def uncrossSetC {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  (Y ∩ Z) \ X

def uncrossSetABC {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  X ∪ Y ∪ Z

def edgeUncrossDefect {V : Type*} [DecidableEq V]
    (X Y Z : Finset V) (u v : V) : ℝ :=
  let xu := decide (u ∈ X)
  let yu := decide (u ∈ Y)
  let zu := decide (u ∈ Z)
  let xv := decide (v ∈ X)
  let yv := decide (v ∈ Y)
  let zv := decide (v ∈ Z)
  (bDist xu xv + bDist yu yv + bDist zu zv) -
    (bDist (xu && !yu && zu) (xv && !yv && zv) +
     bDist (xu && yu && !zu) (xv && yv && !zv) +
     bDist (!xu && yu && zu) (!xv && yv && zv) +
     bDist (xu || yu || zu) (xv || yv || zv))

noncomputable def cutTripartiteInfo {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd A B C : Finset V) : ℝ :=
  minCutWeight c Bnd A + minCutWeight c Bnd B + minCutWeight c Bnd C -
    minCutWeight c Bnd (A ∪ B) - minCutWeight c Bnd (C ∪ A) -
    minCutWeight c Bnd (B ∪ C) + minCutWeight c Bnd (A ∪ B ∪ C)

def ame43Tuple (p : ZMod 3 × ZMod 3) : Fin 4 → ZMod 3 :=
  ![p.1, p.2, p.1 + p.2, p.1 + 2 * p.2]

noncomputable def starBoundaryAdmittance (c : Fin 3 → ℝ) (C₀ s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let sig := c 0 + c 1 + c 2
  Matrix.of fun i j =>
    (if i = j then c i else 0) - (c i * c j) / (sig + C₀ * s)

noncomputable def deltaBoundaryAdmittance (c : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let sig := c 0 + c 1 + c 2
  Matrix.of fun i j =>
    (if i = j then c i else 0) - (c i * c j) / sig

noncomputable def starDynamicShift (c : Fin 3 → ℝ) (C₀ s : ℝ) (i j : Fin 3) : ℝ :=
  let sig := c 0 + c 1 + c 2
  (C₀ * s) / (sig * (sig + C₀ * s)) * (c i * c j)

private lemma dirichlet_bilinear_identity {V : Type*} [Fintype V]
    (c : V → V → ℝ) (hc_sym : ∀ x y : V, c x y = c y x) (u v : V → ℝ) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * ((u x - u y) * (v x - v y)) =
      ∑ x : V, u x * (∑ y : V, c x y * (v x - v y)) := by
  have hswap :
      (∑ x : V, ∑ y : V, c x y * (u y * (v x - v y))) =
        -(∑ x : V, ∑ y : V, c x y * (u x * (v x - v y))) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hc_sym y x]
    ring
  have hsplit :
      (∑ x : V, ∑ y : V, c x y * ((u x - u y) * (v x - v y))) =
        (∑ x : V, ∑ y : V, c x y * (u x * (v x - v y))) -
          (∑ x : V, ∑ y : V, c x y * (u y * (v x - v y))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hfactor :
      (∑ x : V, ∑ y : V, c x y * (u x * (v x - v y))) =
        ∑ x : V, u x * (∑ y : V, c x y * (v x - v y)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  linarith

private lemma dirichlet_core {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) (u_star w : V → ℝ)
    (hc_sym : ∀ x y : V, c x y = c y x)
    (hc_nn : ∀ x y : V, 0 ≤ c x y)
    (hw : ∀ x : V, w x = 0 ∨ w x = 1)
    (hbnd : ∀ b ∈ Bnd, u_star b = w b)
    (hharm : ∀ x : V, x ∉ Bnd → ∑ y : V, c x y * (u_star x - u_star y) = 0) :
    kronBoundaryFlux c Bnd u_star = dirichletEnergy c u_star ∧
    (∀ u : V → ℝ, (∀ b ∈ Bnd, u b = w b) →
      dirichletEnergy c u =
        dirichletEnergy c u_star + dirichletEnergy c (fun x => u x - u_star x) ∧
      dirichletEnergy c u_star ≤ dirichletEnergy c u) ∧
    dirichletEnergy c w = cutCapacity c w ∧
    kronBoundaryFlux c Bnd u_star ≤ cutCapacity c w := by
  have hdtn : kronBoundaryFlux c Bnd u_star = dirichletEnergy c u_star := by
    unfold dirichletEnergy
    have hsq :
        (∑ x : V, ∑ y : V, c x y * (u_star x - u_star y) ^ 2) =
          ∑ x : V, ∑ y : V, c x y * ((u_star x - u_star y) * (u_star x - u_star y)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hsq, dirichlet_bilinear_identity c hc_sym u_star u_star]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V => x ∈ Bnd)]
    have hflt : Finset.univ.filter (fun x : V => x ∈ Bnd) = Bnd := by
      ext x
      simp
    have hzero :
        (∑ x ∈ Finset.univ.filter (fun x : V => x ∉ Bnd),
          u_star x * (∑ y : V, c x y * (u_star x - u_star y))) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hnot : x ∉ Bnd := (Finset.mem_filter.mp hx).2
      rw [hharm x hnot, mul_zero]
    rw [hflt, hzero, add_zero]
    rfl
  have hpyth :
      ∀ u : V → ℝ, (∀ b ∈ Bnd, u b = w b) →
        dirichletEnergy c u =
          dirichletEnergy c u_star + dirichletEnergy c (fun x => u x - u_star x) ∧
        dirichletEnergy c u_star ≤ dirichletEnergy c u := by
    intro u hub
    let δ : V → ℝ := fun x => u x - u_star x
    have hexp :
        dirichletEnergy c u =
          dirichletEnergy c u_star + dirichletEnergy c δ +
            2 * ((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * ((δ x - δ y) * (u_star x - u_star y))) := by
      unfold dirichletEnergy
      have hsum :
          (∑ x : V, ∑ y : V, c x y * (u x - u y) ^ 2) =
            (∑ x : V, ∑ y : V, c x y * (u_star x - u_star y) ^ 2) +
              (∑ x : V, ∑ y : V, c x y * (δ x - δ y) ^ 2) +
              2 * (∑ x : V, ∑ y : V, c x y * ((δ x - δ y) * (u_star x - u_star y))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp [δ]
        ring
      rw [hsum]
      ring
    have hcross :
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * ((δ x - δ y) * (u_star x - u_star y)) = 0 := by
      rw [dirichlet_bilinear_identity c hc_sym δ u_star]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ Bnd
      · have hδ0 : δ x = 0 := by
          dsimp [δ]
          rw [hub x hx, hbnd x hx, sub_self]
        rw [hδ0, zero_mul]
      · rw [hharm x hx, mul_zero]
    have hnn : 0 ≤ dirichletEnergy c δ := by
      unfold dirichletEnergy
      refine mul_nonneg (by norm_num) ?_
      refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
      exact mul_nonneg (hc_nn x y) (sq_nonneg _)
    have heq : dirichletEnergy c u = dirichletEnergy c u_star + dirichletEnergy c δ := by
      linarith
    exact ⟨heq, by linarith⟩
  have hbin : dirichletEnergy c w = cutCapacity c w := by
    unfold dirichletEnergy cutCapacity
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    rcases hw x with hx | hx <;> rcases hw y with hy | hy <;>
      simp [hx, hy]
  have hle : kronBoundaryFlux c Bnd u_star ≤ cutCapacity c w := by
    have hw_le := (hpyth w (fun b _ => rfl)).2
    linarith
  exact ⟨hdtn, hpyth, hbin, hle⟩

private lemma sum_split_bnd {V : Type*} [Fintype V] [DecidableEq V]
    (Bnd : Finset V) (f : V → ℝ) :
    (∑ y : V, f y) =
      (∑ b : {y : V // y ∈ Bnd}, f b.1) + (∑ j : {y : V // y ∉ Bnd}, f j.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : V => y ∈ Bnd) f]
  congr 1
  · exact Finset.sum_subtype (Finset.univ.filter (fun y : V => y ∈ Bnd))
      (fun _ => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩) f
  · exact Finset.sum_subtype (Finset.univ.filter (fun y : V => y ∉ Bnd))
      (fun _ => Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩) f

/-- Machine-checked proof of **Theorem VI.1 (`Prop. VI.1` / `G-VI.1`, `NM6-001`)**. -/
theorem vdf_VI_kron_dirichlet_relaxation_and_strict_star_deficit :
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (c : V → V → ℝ) (Bnd : Finset V) (u_star w : V → ℝ),
      (∀ x y : V, c x y = c y x) →
      (∀ x y : V, 0 ≤ c x y) →
      (∀ x : V, w x = 0 ∨ w x = 1) →
      (∀ b ∈ Bnd, u_star b = w b) →
      (∀ x : V, x ∉ Bnd → ∑ y : V, c x y * (u_star x - u_star y) = 0) →
      kronBoundaryFlux c Bnd u_star = dirichletEnergy c u_star ∧
      (∀ u : V → ℝ, (∀ b ∈ Bnd, u b = w b) →
        dirichletEnergy c u =
          dirichletEnergy c u_star + dirichletEnergy c (fun x => u x - u_star x) ∧
        dirichletEnergy c u_star ≤ dirichletEnergy c u) ∧
      dirichletEnergy c w = cutCapacity c w ∧
      kronBoundaryFlux c Bnd u_star ≤ cutCapacity c w) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (c : V → V → ℝ) (Bnd A : Finset V)
      (L_II_inv : Matrix {x : V // x ∉ Bnd} {x : V // x ∉ Bnd} ℝ),
      (∀ x y : V, c x y = c y x) →
      (∀ x y : V, 0 ≤ c x y) →
      A ⊆ Bnd →
      L_II_inv * graphLapII c Bnd = 1 →
      graphLapII c Bnd * L_II_inv = 1 →
      let b_A : {x : V // x ∈ Bnd} → ℝ := fun b => if b.1 ∈ A then 1 else 0
      let u_star : V → ℝ := graphHarmonicExt c Bnd A L_II_inv
      let kronQuad : ℝ := dotProduct b_A ((graphKronLaplacian c Bnd L_II_inv).mulVec b_A)
      (∀ b ∈ Bnd, u_star b = if b ∈ A then 1 else 0) ∧
      (∀ x : V, x ∉ Bnd → ∑ y : V, c x y * (u_star x - u_star y) = 0) ∧
      kronQuad = kronBoundaryFlux c Bnd u_star ∧
      kronBoundaryFlux c Bnd u_star = dirichletEnergy c u_star ∧
      (∀ u : V → ℝ, (∀ b ∈ Bnd, u b = if b ∈ A then 1 else 0) →
        dirichletEnergy c u_star ≤ dirichletEnergy c u) ∧
      (∀ W ∈ validCuts Bnd A, dirichletEnergy c u_star ≤ setCutWeight c W) ∧
      (validCuts Bnd A).Nonempty ∧
      kronQuad ≤ minCutWeight c Bnd A) ∧
    (∀ (m k : ℕ) (u₀ : ℝ), 3 ≤ m → 1 ≤ k → k ≤ m - 1 →
      let kmk : ℝ := ((m - k : ℕ) : ℝ)
      let u_hub : ℝ := (k : ℝ) / (m : ℝ)
      let kronVal : ℝ := ((k : ℝ) * kmk) / (m : ℝ)
      let minVal : ℝ := min (k : ℝ) kmk
      (k : ℝ) * (u_hub - 1) + kmk * u_hub = 0 ∧
      starSpokeEnergy m k u₀ = kronVal + (m : ℝ) * (u₀ - u_hub) ^ 2 ∧
      kronVal < minVal ∧
      (1 / 2 : ℝ) * minVal ≤ kronVal) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ c Bnd u_star w hc_sym hc_nn hw hbnd hharm
    exact dirichlet_core c Bnd u_star w hc_sym hc_nn hw hbnd hharm
  · intro V _ _ c Bnd A L_II_inv hc_sym hc_nn hA _hInvL hInvR
    dsimp only
    let b_A : {x : V // x ∈ Bnd} → ℝ := fun b => if b.1 ∈ A then 1 else 0
    let u_star : V → ℝ := graphHarmonicExt c Bnd A L_II_inv
    let u_I : {x : V // x ∉ Bnd} → ℝ := -((L_II_inv * graphLapIB c Bnd).mulVec b_A)
    have hbnd_val : ∀ b ∈ Bnd, u_star b = if b ∈ A then 1 else 0 := by
      intro b hb
      simp [u_star, graphHarmonicExt, hb]
    have hint_val : ∀ j : {x : V // x ∉ Bnd}, u_star j.1 = u_I j := by
      intro j
      simp [u_star, u_I, b_A, graphHarmonicExt, j.2]
    have hlap_split :
        ∀ x : V,
          (∑ y : V, c x y * (u_star x - u_star y)) =
            (∑ y : V, c x y) * u_star x -
              (∑ b : {y : V // y ∈ Bnd}, c x b.1 * b_A b) -
              (∑ j : {y : V // y ∉ Bnd}, c x j.1 * u_I j) := by
      intro x
      have h1 :
          (∑ y : V, c x y * (u_star x - u_star y)) =
            (∑ y : V, c x y) * u_star x - ∑ y : V, c x y * u_star y := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [h1, sum_split_bnd Bnd (fun y => c x y * u_star y)]
      have hb_sum :
          (∑ b : {y : V // y ∈ Bnd}, c x b.1 * u_star b.1) =
            ∑ b : {y : V // y ∈ Bnd}, c x b.1 * b_A b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hbnd_val b.1 b.2]
      have hi_sum :
          (∑ j : {y : V // y ∉ Bnd}, c x j.1 * u_star j.1) =
            ∑ j : {y : V // y ∉ Bnd}, c x j.1 * u_I j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hint_val j]
      rw [hb_sum, hi_sum]
      ring
    have hblock_eq : (graphLapII c Bnd).mulVec u_I + (graphLapIB c Bnd).mulVec b_A = 0 := by
      dsimp [u_I]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hInvR, Matrix.one_mul]
      simp
    have hharm : ∀ x : V, x ∉ Bnd → ∑ y : V, c x y * (u_star x - u_star y) = 0 := by
      intro x hx
      let i₁ : {y : V // y ∉ Bnd} := ⟨x, hx⟩
      have hrow :
          (∑ y : V, c x y * (u_star x - u_star y)) =
            ((graphLapII c Bnd).mulVec u_I + (graphLapIB c Bnd).mulVec b_A) i₁ := by
        rw [hlap_split x]
        have hu : u_star x = u_I i₁ := hint_val i₁
        rw [hu]
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, graphLapII, graphLapIB, Matrix.of_apply]
        have hdiag :
            (∑ j : {y : V // y ∉ Bnd},
              ((if i₁ = j then ∑ y : V, c i₁.1 y else 0) - c i₁.1 j.1) * u_I j) =
              (∑ y : V, c i₁.1 y) * u_I i₁ - ∑ j : {y : V // y ∉ Bnd}, c i₁.1 j.1 * u_I j := by
          have hs :
              (∑ j : {y : V // y ∉ Bnd},
                ((if i₁ = j then ∑ y : V, c i₁.1 y else 0) - c i₁.1 j.1) * u_I j) =
                (∑ j : {y : V // y ∉ Bnd},
                  (if i₁ = j then (∑ y : V, c i₁.1 y) * u_I j else 0)) -
                  ∑ j : {y : V // y ∉ Bnd}, c i₁.1 j.1 * u_I j := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hij : i₁ = j <;> simp [hij, sub_mul]
          rw [hs]
          simp
        have hneg :
            (∑ b : {y : V // y ∈ Bnd}, -c i₁.1 b.1 * b_A b) =
              -(∑ b : {y : V // y ∈ Bnd}, c i₁.1 b.1 * b_A b) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
        rw [hdiag, hneg]
        change (∑ y : V, c i₁.1 y) * u_I i₁ -
            (∑ b : {y : V // y ∈ Bnd}, c i₁.1 b.1 * b_A b) -
            (∑ j : {y : V // y ∉ Bnd}, c i₁.1 j.1 * u_I j) = _
        ring
      rw [hrow, hblock_eq]
      rfl
    have hkron_eq :
        dotProduct b_A ((graphKronLaplacian c Bnd L_II_inv).mulVec b_A) =
          kronBoundaryFlux c Bnd u_star := by
      have hvec :
          (graphKronLaplacian c Bnd L_II_inv).mulVec b_A =
            (graphLapBB c Bnd).mulVec b_A + (graphLapBI c Bnd).mulVec u_I := by
        dsimp [graphKronLaplacian, schurKronLaplacian, u_I]
        rw [Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rfl
      rw [hvec]
      unfold kronBoundaryFlux
      rw [Finset.sum_subtype Bnd (fun _ => Iff.rfl)
        (fun b => u_star b * (∑ y : V, c b y * (u_star b - u_star y)))]
      unfold dotProduct
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have hlap1 :
          (∑ y : V, c b₁.1 y * (u_star b₁.1 - u_star y)) =
            (∑ y : V, c b₁.1 y) * b_A b₁ -
              (∑ b : {y : V // y ∈ Bnd}, c b₁.1 b.1 * b_A b) -
              (∑ j : {y : V // y ∉ Bnd}, c b₁.1 j.1 * u_I j) := by
        rw [hlap_split b₁.1, hbnd_val b₁.1 b₁.2]
      have h0 : u_star b₁.1 = b_A b₁ := hbnd_val b₁.1 b₁.2
      rw [hlap1, h0]
      congr 1
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, graphLapBB, graphLapBI, Matrix.of_apply]
      have hdiag :
          (∑ b₂ : {y : V // y ∈ Bnd},
            ((if b₁ = b₂ then ∑ y : V, c b₁.1 y else 0) - c b₁.1 b₂.1) * b_A b₂) =
            (∑ y : V, c b₁.1 y) * b_A b₁ - ∑ b₂ : {y : V // y ∈ Bnd}, c b₁.1 b₂.1 * b_A b₂ := by
        have hs :
            (∑ b₂ : {y : V // y ∈ Bnd},
              ((if b₁ = b₂ then ∑ y : V, c b₁.1 y else 0) - c b₁.1 b₂.1) * b_A b₂) =
              (∑ b₂ : {y : V // y ∈ Bnd},
                (if b₁ = b₂ then (∑ y : V, c b₁.1 y) * b_A b₂ else 0)) -
                ∑ b₂ : {y : V // y ∈ Bnd}, c b₁.1 b₂.1 * b_A b₂ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          by_cases hbb : b₁ = b₂ <;> simp [hbb, sub_mul]
        rw [hs]
        simp
      have hneg :
          (∑ j : {y : V // y ∉ Bnd}, -c b₁.1 j.1 * u_I j) =
            -(∑ j : {y : V // y ∉ Bnd}, c b₁.1 j.1 * u_I j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hdiag, hneg]
      ring
    let w_A : V → ℝ := fun x => if x ∈ A then 1 else 0
    have hw_A : ∀ x : V, w_A x = 0 ∨ w_A x = 1 := by
      intro x
      dsimp [w_A]
      by_cases hx : x ∈ A <;> simp [hx]
    have hcore := dirichlet_core c Bnd u_star w_A hc_sym hc_nn hw_A hbnd_val hharm
    have hcut_le : ∀ W ∈ validCuts Bnd A, dirichletEnergy c u_star ≤ setCutWeight c W := by
      intro W hW
      have hWB : W ∩ Bnd = A := (Finset.mem_filter.mp hW).2
      let w_W : V → ℝ := fun x => if x ∈ W then 1 else 0
      have hw_W_bnd : ∀ b ∈ Bnd, w_W b = w_A b := by
        intro b hb
        dsimp [w_W, w_A]
        have hmem : b ∈ W ↔ b ∈ A := by
          rw [← hWB, Finset.mem_inter]
          exact ⟨fun h => ⟨h, hb⟩, fun h => h.1⟩
        by_cases hba : b ∈ A
        · have hbw : b ∈ W := hmem.mpr hba
          simp [hba, hbw]
        · have hbw : b ∉ W := fun hw' => hba (hmem.mp hw')
          simp [hba, hbw]
      have hmin_W : dirichletEnergy c u_star ≤ dirichletEnergy c w_W :=
        (hcore.2.1 w_W hw_W_bnd).2
      have hW_eq : dirichletEnergy c w_W = setCutWeight c W := by
        unfold dirichletEnergy setCutWeight
        congr 1
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        congr 1
        dsimp [w_W]
        by_cases hu : u ∈ W <;> by_cases hv : v ∈ W <;> simp [hu, hv, bDist]
      linarith
    have hne : (validCuts Bnd A).Nonempty := by
      refine ⟨A, ?_⟩
      unfold validCuts
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), Finset.inter_eq_left.mpr hA⟩
    have hmincut :
        dotProduct b_A ((graphKronLaplacian c Bnd L_II_inv).mulVec b_A) ≤ minCutWeight c Bnd A := by
      unfold minCutWeight
      simp only [hne, ↓reduceDIte]
      rw [Finset.le_inf'_iff]
      intro W hW
      have hWle := hcut_le W hW
      linarith [hkron_eq, hcore.1]
    exact ⟨hbnd_val, hharm, hkron_eq, hcore.1, fun u hu => (hcore.2.1 u hu).2, hcut_le, hne, hmincut⟩
  · intro m k u₀ hm hk1 hkm
    dsimp only
    have hkm_le : k ≤ m := by omega
    have hsub_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hkm_le
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkm_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
      have hlt : (k : ℝ) < (m : ℝ) := by exact_mod_cast (show k < m by omega)
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsub_cast]
      field_simp [hm_ne]
      ring
    · unfold starSpokeEnergy
      rw [hsub_cast]
      field_simp [hm_ne]
      ring
    · rw [lt_min_iff, hsub_cast]
      constructor
      · rw [div_lt_iff₀ hm_pos]
        nlinarith
      · rw [div_lt_iff₀ hm_pos]
        nlinarith
    · rw [hsub_cast]
      rcases le_total (k : ℝ) ((m : ℝ) - (k : ℝ)) with hle | hge
      · rw [min_eq_left hle, le_div_iff₀ hm_pos]
        nlinarith
      · rw [min_eq_right hge, le_div_iff₀ hm_pos]
        nlinarith

private lemma bool_uncross_defect_nonneg (xu yu zu xv yv zv : Bool) :
    0 ≤ (bDist xu xv + bDist yu yv + bDist zu zv) -
      (bDist (xu && !yu && zu) (xv && !yv && zv) +
       bDist (xu && yu && !zu) (xv && yv && !zv) +
       bDist (!xu && yu && zu) (!xv && yv && zv) +
       bDist (xu || yu || zu) (xv || yv || zv)) := by
  cases xu <;> cases yu <;> cases zu <;> cases xv <;> cases yv <;> cases zv <;>
    simp [bDist]

private lemma edgeUncrossDefect_nonneg {V : Type*} [DecidableEq V]
    (X Y Z : Finset V) (u v : V) :
    0 ≤ edgeUncrossDefect X Y Z u v := by
  unfold edgeUncrossDefect
  exact bool_uncross_defect_nonneg _ _ _ _ _ _

private lemma uncross_cut_sum_identity {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (X Y Z : Finset V) :
    (setCutWeight c X + setCutWeight c Y + setCutWeight c Z) -
      (setCutWeight c (uncrossSetA X Y Z) + setCutWeight c (uncrossSetB X Y Z) +
        setCutWeight c (uncrossSetC X Y Z) + setCutWeight c (uncrossSetABC X Y Z)) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * edgeUncrossDefect X Y Z u v := by
  have hA : ∀ w : V, decide (w ∈ uncrossSetA X Y Z) =
      (decide (w ∈ X) && !decide (w ∈ Y) && decide (w ∈ Z)) := by
    intro w
    by_cases hx : w ∈ X <;> by_cases hy : w ∈ Y <;> by_cases hz : w ∈ Z <;>
      simp [uncrossSetA, hx, hy, hz]
  have hB : ∀ w : V, decide (w ∈ uncrossSetB X Y Z) =
      (decide (w ∈ X) && decide (w ∈ Y) && !decide (w ∈ Z)) := by
    intro w
    by_cases hx : w ∈ X <;> by_cases hy : w ∈ Y <;> by_cases hz : w ∈ Z <;>
      simp [uncrossSetB, hx, hy, hz]
  have hC : ∀ w : V, decide (w ∈ uncrossSetC X Y Z) =
      (!decide (w ∈ X) && decide (w ∈ Y) && decide (w ∈ Z)) := by
    intro w
    by_cases hx : w ∈ X <;> by_cases hy : w ∈ Y <;> by_cases hz : w ∈ Z <;>
      simp [uncrossSetC, hx, hy, hz]
  have hABC : ∀ w : V, decide (w ∈ uncrossSetABC X Y Z) =
      (decide (w ∈ X) || decide (w ∈ Y) || decide (w ∈ Z)) := by
    intro w
    by_cases hx : w ∈ X <;> by_cases hy : w ∈ Y <;> by_cases hz : w ∈ Z <;>
      simp [uncrossSetABC, hx, hy, hz]
  have hinner :
      (∑ u : V, ∑ v : V, c u v *
        ((bDist (decide (u ∈ X)) (decide (v ∈ X)) +
          bDist (decide (u ∈ Y)) (decide (v ∈ Y)) +
          bDist (decide (u ∈ Z)) (decide (v ∈ Z))) -
         (bDist (decide (u ∈ uncrossSetA X Y Z)) (decide (v ∈ uncrossSetA X Y Z)) +
          bDist (decide (u ∈ uncrossSetB X Y Z)) (decide (v ∈ uncrossSetB X Y Z)) +
          bDist (decide (u ∈ uncrossSetC X Y Z)) (decide (v ∈ uncrossSetC X Y Z)) +
          bDist (decide (u ∈ uncrossSetABC X Y Z)) (decide (v ∈ uncrossSetABC X Y Z))))) =
        (∑ u : V, ∑ v : V, c u v * bDist (decide (u ∈ X)) (decide (v ∈ X))) +
        (∑ u : V, ∑ v : V, c u v * bDist (decide (u ∈ Y)) (decide (v ∈ Y))) +
        (∑ u : V, ∑ v : V, c u v * bDist (decide (u ∈ Z)) (decide (v ∈ Z))) -
        ((∑ u : V, ∑ v : V,
            c u v * bDist (decide (u ∈ uncrossSetA X Y Z)) (decide (v ∈ uncrossSetA X Y Z))) +
         (∑ u : V, ∑ v : V,
            c u v * bDist (decide (u ∈ uncrossSetB X Y Z)) (decide (v ∈ uncrossSetB X Y Z))) +
         (∑ u : V, ∑ v : V,
            c u v * bDist (decide (u ∈ uncrossSetC X Y Z)) (decide (v ∈ uncrossSetC X Y Z))) +
         (∑ u : V, ∑ v : V,
            c u v * bDist (decide (u ∈ uncrossSetABC X Y Z)) (decide (v ∈ uncrossSetABC X Y Z)))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have hrw :
      (∑ u : V, ∑ v : V, c u v * edgeUncrossDefect X Y Z u v) =
        (∑ u : V, ∑ v : V, c u v *
          ((bDist (decide (u ∈ X)) (decide (v ∈ X)) +
            bDist (decide (u ∈ Y)) (decide (v ∈ Y)) +
            bDist (decide (u ∈ Z)) (decide (v ∈ Z))) -
           (bDist (decide (u ∈ uncrossSetA X Y Z)) (decide (v ∈ uncrossSetA X Y Z)) +
            bDist (decide (u ∈ uncrossSetB X Y Z)) (decide (v ∈ uncrossSetB X Y Z)) +
            bDist (decide (u ∈ uncrossSetC X Y Z)) (decide (v ∈ uncrossSetC X Y Z)) +
            bDist (decide (u ∈ uncrossSetABC X Y Z)) (decide (v ∈ uncrossSetABC X Y Z))))) := by
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    dsimp [edgeUncrossDefect]
    rw [hA u, hA v, hB u, hB v, hC u, hC v, hABC u, hABC v]
  rw [hrw, hinner]
  unfold setCutWeight
  ring

private lemma uncross_bnd_traces {V : Type*} [DecidableEq V]
    (Bnd A B C X Y Z : Finset V)
    (hA : A ⊆ Bnd) (hB : B ⊆ Bnd) (hC : C ⊆ Bnd)
    (hdAB : Disjoint A B) (hdBC : Disjoint B C) (hdCA : Disjoint C A)
    (hX : X ∩ Bnd = A ∪ B) (hY : Y ∩ Bnd = B ∪ C) (hZ : Z ∩ Bnd = C ∪ A) :
    uncrossSetA X Y Z ∩ Bnd = A ∧
    uncrossSetB X Y Z ∩ Bnd = B ∧
    uncrossSetC X Y Z ∩ Bnd = C ∧
    uncrossSetABC X Y Z ∩ Bnd = A ∪ B ∪ C := by
  have hx_iff : ∀ v ∈ Bnd, v ∈ X ↔ v ∈ A ∨ v ∈ B := by
    intro v hv
    have : v ∈ X ∩ Bnd ↔ v ∈ A ∪ B := by rw [hX]
    simpa [hv] using this
  have hy_iff : ∀ v ∈ Bnd, v ∈ Y ↔ v ∈ B ∨ v ∈ C := by
    intro v hv
    have : v ∈ Y ∩ Bnd ↔ v ∈ B ∪ C := by rw [hY]
    simpa [hv] using this
  have hz_iff : ∀ v ∈ Bnd, v ∈ Z ↔ v ∈ C ∨ v ∈ A := by
    intro v hv
    have : v ∈ Z ∩ Bnd ↔ v ∈ C ∪ A := by rw [hZ]
    simpa [hv] using this
  have hnotAB : ∀ v, v ∈ A → v ∉ B := Finset.disjoint_left.mp hdAB
  have hnotBA : ∀ v, v ∈ B → v ∉ A := Finset.disjoint_right.mp hdAB
  have hnotBC : ∀ v, v ∈ B → v ∉ C := Finset.disjoint_left.mp hdBC
  have hnotCB : ∀ v, v ∈ C → v ∉ B := Finset.disjoint_right.mp hdBC
  have hnotCA : ∀ v, v ∈ C → v ∉ A := Finset.disjoint_left.mp hdCA
  have hnotAC : ∀ v, v ∈ A → v ∉ C := Finset.disjoint_right.mp hdCA
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext v
    simp only [uncrossSetA, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hvx, hvy⟩, hvz⟩, hvb⟩
      rw [hx_iff v hvb] at hvx
      rw [hy_iff v hvb] at hvy
      rcases hvx with hva | hvb'
      · exact hva
      · exact False.elim (hvy (Or.inl hvb'))
    · intro hva
      have hvb : v ∈ Bnd := hA hva
      refine ⟨⟨⟨(hx_iff v hvb).mpr (Or.inl hva), ?_⟩, (hz_iff v hvb).mpr (Or.inr hva)⟩, hvb⟩
      rw [hy_iff v hvb]
      rintro (hvb' | hvc)
      · exact hnotAB v hva hvb'
      · exact hnotAC v hva hvc
  · ext v
    simp only [uncrossSetB, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hvx, hvy⟩, hvz⟩, hvb⟩
      rw [hx_iff v hvb] at hvx
      rw [hz_iff v hvb] at hvz
      rcases hvx with hva | hvb'
      · exact False.elim (hvz (Or.inr hva))
      · exact hvb'
    · intro hvb'
      have hvb : v ∈ Bnd := hB hvb'
      refine ⟨⟨⟨(hx_iff v hvb).mpr (Or.inr hvb'), (hy_iff v hvb).mpr (Or.inl hvb')⟩, ?_⟩, hvb⟩
      rw [hz_iff v hvb]
      rintro (hvc | hva)
      · exact hnotBC v hvb' hvc
      · exact hnotBA v hvb' hva
  · ext v
    simp only [uncrossSetC, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨⟨hvy, hvz⟩, hvx⟩, hvb⟩
      rw [hx_iff v hvb] at hvx
      rw [hz_iff v hvb] at hvz
      rcases hvz with hvc | hva
      · exact hvc
      · exact False.elim (hvx (Or.inl hva))
    · intro hvc
      have hvb : v ∈ Bnd := hC hvc
      refine ⟨⟨⟨(hy_iff v hvb).mpr (Or.inr hvc), (hz_iff v hvb).mpr (Or.inl hvc)⟩, ?_⟩, hvb⟩
      rw [hx_iff v hvb]
      rintro (hva | hvb')
      · exact hnotCA v hvc hva
      · exact hnotCB v hvc hvb'
  · ext v
    simp only [uncrossSetABC, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨(hvx | hvy) | hvz, hvb⟩
      · rcases (hx_iff v hvb).mp hvx with hva | hvb'
        · exact Or.inl (Or.inl hva)
        · exact Or.inl (Or.inr hvb')
      · rcases (hy_iff v hvb).mp hvy with hvb' | hvc
        · exact Or.inl (Or.inr hvb')
        · exact Or.inr hvc
      · rcases (hz_iff v hvb).mp hvz with hvc | hva
        · exact Or.inr hvc
        · exact Or.inl (Or.inl hva)
    · rintro ((hva | hvb') | hvc)
      · have hvb : v ∈ Bnd := hA hva
        exact ⟨Or.inl (Or.inl ((hx_iff v hvb).mpr (Or.inl hva))), hvb⟩
      · have hvb : v ∈ Bnd := hB hvb'
        exact ⟨Or.inl (Or.inl ((hx_iff v hvb).mpr (Or.inr hvb'))), hvb⟩
      · have hvb : v ∈ Bnd := hC hvc
        exact ⟨Or.inr ((hz_iff v hvb).mpr (Or.inl hvc)), hvb⟩

private lemma validCuts_nonempty_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (Bnd R : Finset V) (hR : R ⊆ Bnd) :
    (validCuts Bnd R).Nonempty := by
  refine ⟨R, ?_⟩
  unfold validCuts
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ R), Finset.inter_eq_left.mpr hR⟩

private lemma minCutWeight_le_of_trace {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd R W : Finset V) (hR : R ⊆ Bnd) (hW : W ∩ Bnd = R) :
    minCutWeight c Bnd R ≤ setCutWeight c W := by
  have hne := validCuts_nonempty_of_subset Bnd R hR
  unfold minCutWeight
  simp only [hne, ↓reduceDIte]
  refine Finset.inf'_le (setCutWeight c) ?_
  unfold validCuts
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ W), hW⟩

/-- Machine-checked proof of **Theorem VI.2 (`Prop. VI.2` / `G-VI.2`, `NM6-002`)**. -/
theorem vdf_VI_four_region_cut_uncrossing_and_mmi_nonpositivity :
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (c : V → V → ℝ) (Bnd A B C X Y Z : Finset V),
      (∀ u v : V, 0 ≤ c u v) →
      A ⊆ Bnd → B ⊆ Bnd → C ⊆ Bnd →
      Disjoint A B → Disjoint B C → Disjoint C A →
      X ∩ Bnd = A ∪ B → Y ∩ Bnd = B ∪ C → Z ∩ Bnd = C ∪ A →
      uncrossSetA X Y Z ∩ Bnd = A ∧
      uncrossSetB X Y Z ∩ Bnd = B ∧
      uncrossSetC X Y Z ∩ Bnd = C ∧
      uncrossSetABC X Y Z ∩ Bnd = A ∪ B ∪ C ∧
      setCutWeight c (uncrossSetA X Y Z) + setCutWeight c (uncrossSetB X Y Z) +
        setCutWeight c (uncrossSetC X Y Z) + setCutWeight c (uncrossSetABC X Y Z) ≤
        setCutWeight c X + setCutWeight c Y + setCutWeight c Z) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (c : V → V → ℝ) (Bnd A B C : Finset V),
      (∀ u v : V, 0 ≤ c u v) →
      A ⊆ Bnd → B ⊆ Bnd → C ⊆ Bnd →
      Disjoint A B → Disjoint B C → Disjoint C A →
      (∀ R : Finset V, R ⊆ Bnd → (validCuts Bnd R).Nonempty) ∧
      cutTripartiteInfo c Bnd A B C ≤ 0) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (c : V → V → ℝ) (Bnd A B C X Y Z : Finset V),
      (∀ u v : V, 0 ≤ c u v) →
      A ⊆ Bnd → B ⊆ Bnd → C ⊆ Bnd →
      Disjoint A B → Disjoint B C → Disjoint C A →
      X ∩ Bnd = A ∪ B → setCutWeight c X = minCutWeight c Bnd (A ∪ B) →
      Y ∩ Bnd = B ∪ C → setCutWeight c Y = minCutWeight c Bnd (B ∪ C) →
      Z ∩ Bnd = C ∪ A → setCutWeight c Z = minCutWeight c Bnd (C ∪ A) →
      (cutTripartiteInfo c Bnd A B C = 0 ↔
        (setCutWeight c (uncrossSetA X Y Z) = minCutWeight c Bnd A ∧
         setCutWeight c (uncrossSetB X Y Z) = minCutWeight c Bnd B ∧
         setCutWeight c (uncrossSetC X Y Z) = minCutWeight c Bnd C ∧
         setCutWeight c (uncrossSetABC X Y Z) = minCutWeight c Bnd (A ∪ B ∪ C) ∧
         ∀ u v : V, 0 < c u v → edgeUncrossDefect X Y Z u v = 0))) ∧
    (bDist (true && !false && false) (false && !true && false) +
     bDist (true && false && !false) (false && true && !false) +
     bDist (!true && false && false) (!false && true && false) +
     bDist (true || false || false) (false || true || false) <
     bDist true false + bDist false true + bDist false false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ c Bnd A B C X Y Z hc hA hB hC hdAB hdBC hdCA hX hY hZ
    have htr := uncross_bnd_traces Bnd A B C X Y Z hA hB hC hdAB hdBC hdCA hX hY hZ
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * edgeUncrossDefect X Y Z u v := by
      refine mul_nonneg (by norm_num) ?_
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      exact mul_nonneg (hc u v) (edgeUncrossDefect_nonneg X Y Z u v)
    have hid := uncross_cut_sum_identity c X Y Z
    exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2, by linarith⟩
  · intro V _ _ c Bnd A B C hc hA hB hC hdAB hdBC hdCA
    refine ⟨fun R hR => validCuts_nonempty_of_subset Bnd R hR, ?_⟩
    have hAB : A ∪ B ⊆ Bnd := Finset.union_subset hA hB
    have hBC : B ∪ C ⊆ Bnd := Finset.union_subset hB hC
    have hCA : C ∪ A ⊆ Bnd := Finset.union_subset hC hA
    have hABC : A ∪ B ∪ C ⊆ Bnd := Finset.union_subset hAB hC
    have hneAB := validCuts_nonempty_of_subset Bnd (A ∪ B) hAB
    have hneBC := validCuts_nonempty_of_subset Bnd (B ∪ C) hBC
    have hneCA := validCuts_nonempty_of_subset Bnd (C ∪ A) hCA
    rcases Finset.exists_mem_eq_inf' hneAB (setCutWeight c) with ⟨X, hXmem, hXmin⟩
    rcases Finset.exists_mem_eq_inf' hneBC (setCutWeight c) with ⟨Y, hYmem, hYmin⟩
    rcases Finset.exists_mem_eq_inf' hneCA (setCutWeight c) with ⟨Z, hZmem, hZmin⟩
    have hXtr : X ∩ Bnd = A ∪ B := (Finset.mem_filter.mp hXmem).2
    have hYtr : Y ∩ Bnd = B ∪ C := (Finset.mem_filter.mp hYmem).2
    have hZtr : Z ∩ Bnd = C ∪ A := (Finset.mem_filter.mp hZmem).2
    have htr := uncross_bnd_traces Bnd A B C X Y Z hA hB hC hdAB hdBC hdCA hXtr hYtr hZtr
    have hleA := minCutWeight_le_of_trace c Bnd A (uncrossSetA X Y Z) hA htr.1
    have hleB := minCutWeight_le_of_trace c Bnd B (uncrossSetB X Y Z) hB htr.2.1
    have hleC := minCutWeight_le_of_trace c Bnd C (uncrossSetC X Y Z) hC htr.2.2.1
    have hleABC := minCutWeight_le_of_trace c Bnd (A ∪ B ∪ C) (uncrossSetABC X Y Z) hABC htr.2.2.2
    have hminAB : minCutWeight c Bnd (A ∪ B) = setCutWeight c X := by
      unfold minCutWeight
      simp only [hneAB, ↓reduceDIte, ← hXmin]
    have hminBC : minCutWeight c Bnd (B ∪ C) = setCutWeight c Y := by
      unfold minCutWeight
      simp only [hneBC, ↓reduceDIte, ← hYmin]
    have hminCA : minCutWeight c Bnd (C ∪ A) = setCutWeight c Z := by
      unfold minCutWeight
      simp only [hneCA, ↓reduceDIte, ← hZmin]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * edgeUncrossDefect X Y Z u v := by
      refine mul_nonneg (by norm_num) ?_
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      exact mul_nonneg (hc u v) (edgeUncrossDefect_nonneg X Y Z u v)
    have hid := uncross_cut_sum_identity c X Y Z
    unfold cutTripartiteInfo
    linarith
  · intro V _ _ c Bnd A B C X Y Z hc hA hB hC hdAB hdBC hdCA hX hXmin hY hYmin hZ hZmin
    have hABC : A ∪ B ∪ C ⊆ Bnd := Finset.union_subset (Finset.union_subset hA hB) hC
    have htr := uncross_bnd_traces Bnd A B C X Y Z hA hB hC hdAB hdBC hdCA hX hY hZ
    have hleA := minCutWeight_le_of_trace c Bnd A (uncrossSetA X Y Z) hA htr.1
    have hleB := minCutWeight_le_of_trace c Bnd B (uncrossSetB X Y Z) hB htr.2.1
    have hleC := minCutWeight_le_of_trace c Bnd C (uncrossSetC X Y Z) hC htr.2.2.1
    have hleABC := minCutWeight_le_of_trace c Bnd (A ∪ B ∪ C) (uncrossSetABC X Y Z) hABC htr.2.2.2
    have hid := uncross_cut_sum_identity c X Y Z
    let D_edge : ℝ := ∑ u : V, ∑ v : V, c u v * edgeUncrossDefect X Y Z u v
    have hD_nn : 0 ≤ D_edge := by
      dsimp [D_edge]
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
      exact mul_nonneg (hc u v) (edgeUncrossDefect_nonneg X Y Z u v)
    have hbalance :
        -cutTripartiteInfo c Bnd A B C =
          (1 / 2 : ℝ) * D_edge +
          (setCutWeight c (uncrossSetA X Y Z) - minCutWeight c Bnd A) +
          (setCutWeight c (uncrossSetB X Y Z) - minCutWeight c Bnd B) +
          (setCutWeight c (uncrossSetC X Y Z) - minCutWeight c Bnd C) +
          (setCutWeight c (uncrossSetABC X Y Z) - minCutWeight c Bnd (A ∪ B ∪ C)) := by
      unfold cutTripartiteInfo
      dsimp [D_edge] at hid ⊢
      linarith
    constructor
    · intro hzero
      have hD0 : D_edge = 0 := by linarith
      have hA0 : setCutWeight c (uncrossSetA X Y Z) = minCutWeight c Bnd A := by linarith
      have hB0 : setCutWeight c (uncrossSetB X Y Z) = minCutWeight c Bnd B := by linarith
      have hC0 : setCutWeight c (uncrossSetC X Y Z) = minCutWeight c Bnd C := by linarith
      have hABC0 : setCutWeight c (uncrossSetABC X Y Z) = minCutWeight c Bnd (A ∪ B ∪ C) := by
        linarith
      refine ⟨hA0, hB0, hC0, hABC0, ?_⟩
      intro u v hcpos
      have houter :
          ∀ u' ∈ (Finset.univ : Finset V),
            ∑ v' : V, c u' v' * edgeUncrossDefect X Y Z u' v' = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun u' _ =>
          Finset.sum_nonneg fun v' _ =>
            mul_nonneg (hc u' v') (edgeUncrossDefect_nonneg X Y Z u' v'))).mp hD0
      have hinner0 :
          ∀ v' ∈ (Finset.univ : Finset V), c u v' * edgeUncrossDefect X Y Z u v' = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun v' _ =>
          mul_nonneg (hc u v') (edgeUncrossDefect_nonneg X Y Z u v'))).mp
            (houter u (Finset.mem_univ u))
      have hmul0 : c u v * edgeUncrossDefect X Y Z u v = 0 :=
        hinner0 v (Finset.mem_univ v)
      rcases mul_eq_zero.mp hmul0 with hc0 | hd0
      · linarith
      · exact hd0
    · rintro ⟨hA0, hB0, hC0, hABC0, hedge0⟩
      have hD0 : D_edge = 0 := by
        dsimp [D_edge]
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        by_cases hpos : 0 < c u v
        · rw [hedge0 u v hpos, mul_zero]
        · have hc0 : c u v = 0 := le_antisymm (not_lt.mp hpos) (hc u v)
          rw [hc0, zero_mul]
      linarith
  · norm_num [bDist]

private lemma ame43_pair_injective (α β : Fin 4) (hne : α ≠ β) :
    Function.Injective (fun p : ZMod 3 × ZMod 3 => (ame43Tuple p α, ame43Tuple p β)) := by
  fin_cases α <;> fin_cases β
  · exact False.elim (hne rfl)
  · decide
  · decide
  · decide
  · decide
  · exact False.elim (hne rfl)
  · decide
  · decide
  · decide
  · decide
  · exact False.elim (hne rfl)
  · decide
  · decide
  · decide
  · decide
  · exact False.elim (hne rfl)

/-- Machine-checked proof of **Theorem VI.3 (`Prop. VI.3` & `VI.4` / `NM6-002b` & `NM6-004`)**. -/
theorem vdf_VI_ame43_latin_square_bijection_and_dynamic_admittance_separation :
    (∀ α β : Fin 4, α ≠ β →
      Function.Bijective (fun p : ZMod 3 × ZMod 3 => (ame43Tuple p α, ame43Tuple p β))) ∧
    (∀ (c : Fin 3 → ℝ) (C₀ : ℝ),
      0 < c 0 → 0 < c 1 → 0 < c 2 → 0 < C₀ →
      let sig := c 0 + c 1 + c 2
      let tr1 := ∑ i : Fin 3,
        (starBoundaryAdmittance c C₀ 1 i i - deltaBoundaryAdmittance c i i)
      let tr2 := ∑ i : Fin 3,
        (starBoundaryAdmittance c C₀ 2 i i - deltaBoundaryAdmittance c i i)
      let r := tr1 / tr2
      let tau := (2 * r - 1) / (2 - 2 * r)
      (∀ i : Fin 3, ∑ j : Fin 3, deltaBoundaryAdmittance c i j = 0) ∧
      starBoundaryAdmittance c C₀ 0 = deltaBoundaryAdmittance c ∧
      (∀ s : ℝ, sig + C₀ * s ≠ 0 → ∀ i j : Fin 3,
        starBoundaryAdmittance c C₀ s i j - deltaBoundaryAdmittance c i j =
          starDynamicShift c C₀ s i j) ∧
      (∀ s : ℝ, 0 < s → ∀ i j : Fin 3, 0 < starDynamicShift c C₀ s i j) ∧
      tau = C₀ / sig ∧
      (∀ i : Fin 3,
        ((1 + tau) / tau) *
          (∑ j : Fin 3,
            (starBoundaryAdmittance c C₀ 1 i j - deltaBoundaryAdmittance c i j)) = c i) ∧
      tau * sig = C₀) := by
  refine ⟨?_, ?_⟩
  · intro α β hne
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨ame43_pair_injective α β hne, rfl⟩
  · intro c C₀ hc0 hc1 hc2 hC0
    dsimp only
    let sig : ℝ := c 0 + c 1 + c 2
    have hsig_pos : 0 < sig := by dsimp [sig]; linarith
    have hsig_ne : sig ≠ 0 := ne_of_gt hsig_pos
    have hC0_ne : C₀ ≠ 0 := ne_of_gt hC0
    have hsig1_pos : 0 < sig + C₀ * 1 := by linarith
    have hsig2_pos : 0 < sig + C₀ * 2 := by linarith
    have hsig1_ne : sig + C₀ * 1 ≠ 0 := ne_of_gt hsig1_pos
    have hsig2_ne : sig + C₀ * 2 ≠ 0 := ne_of_gt hsig2_pos
    have hci_pos : ∀ i : Fin 3, 0 < c i := by
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
    have hs2_pos : 0 < c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 := by nlinarith
    have hs2_ne : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≠ 0 := ne_of_gt hs2_pos
    have hrow0 : ∀ i : Fin 3, ∑ j : Fin 3, deltaBoundaryAdmittance c i j = 0 := by
      have hne' : c 0 + c 1 + c 2 ≠ 0 := hsig_ne
      have h0 : ∑ j : Fin 3, deltaBoundaryAdmittance c 0 j = 0 := by
        rw [Fin.sum_univ_three]
        simp [deltaBoundaryAdmittance]
        field_simp [hne']
        ring
      have h1 : ∑ j : Fin 3, deltaBoundaryAdmittance c 1 j = 0 := by
        rw [Fin.sum_univ_three]
        simp [deltaBoundaryAdmittance]
        field_simp [hne']
        ring
      have h2 : ∑ j : Fin 3, deltaBoundaryAdmittance c 2 j = 0 := by
        rw [Fin.sum_univ_three]
        simp [deltaBoundaryAdmittance]
        field_simp [hne']
        ring
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have hstat : starBoundaryAdmittance c C₀ 0 = deltaBoundaryAdmittance c := by
      ext i j
      simp [starBoundaryAdmittance, deltaBoundaryAdmittance]
    have hshift :
        ∀ s : ℝ, (c 0 + c 1 + c 2) + C₀ * s ≠ 0 → ∀ i j : Fin 3,
          starBoundaryAdmittance c C₀ s i j - deltaBoundaryAdmittance c i j =
            starDynamicShift c C₀ s i j := by
      intro s hs i j
      simp only [starBoundaryAdmittance, deltaBoundaryAdmittance, starDynamicShift, Matrix.of_apply]
      have hne' : c 0 + c 1 + c 2 ≠ 0 := hsig_ne
      field_simp [hne', hs]
      ring
    have hshift_pos : ∀ s : ℝ, 0 < s → ∀ i j : Fin 3, 0 < starDynamicShift c C₀ s i j := by
      intro s hs i j
      unfold starDynamicShift
      dsimp only
      have hden_pos : 0 < (c 0 + c 1 + c 2) + C₀ * s := by dsimp [sig] at hsig_pos; nlinarith
      have h1 : 0 < c i := hci_pos i
      have h2 : 0 < c j := hci_pos j
      positivity
    have htr1 :
        (∑ i : Fin 3, (starBoundaryAdmittance c C₀ 1 i i - deltaBoundaryAdmittance c i i)) =
          (C₀ / ((c 0 + c 1 + c 2) * ((c 0 + c 1 + c 2) + C₀))) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by
      have hs1 : (c 0 + c 1 + c 2) + C₀ * 1 ≠ 0 := hsig1_ne
      simp only [hshift 1 hs1, starDynamicShift, Fin.sum_univ_three]
      ring
    have htr2 :
        (∑ i : Fin 3, (starBoundaryAdmittance c C₀ 2 i i - deltaBoundaryAdmittance c i i)) =
          (2 * C₀ / ((c 0 + c 1 + c 2) * ((c 0 + c 1 + c 2) + 2 * C₀))) *
            (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by
      have hs2 : (c 0 + c 1 + c 2) + C₀ * 2 ≠ 0 := hsig2_ne
      simp only [hshift 2 hs2, starDynamicShift, Fin.sum_univ_three]
      ring
    have hne' : c 0 + c 1 + c 2 ≠ 0 := hsig_ne
    have hinv' : (c 0 + c 1 + c 2) * (c 0 + c 1 + c 2)⁻¹ = 1 := mul_inv_cancel₀ hne'
    have h1ne : (c 0 + c 1 + c 2) + C₀ ≠ 0 := by dsimp [sig] at hsig_pos; linarith
    have h2ne : (c 0 + c 1 + c 2) + 2 * C₀ ≠ 0 := by dsimp [sig] at hsig_pos; linarith
    have hr_val :
        (∑ i : Fin 3, (starBoundaryAdmittance c C₀ 1 i i - deltaBoundaryAdmittance c i i)) /
          (∑ i : Fin 3, (starBoundaryAdmittance c C₀ 2 i i - deltaBoundaryAdmittance c i i)) =
          ((c 0 + c 1 + c 2) + 2 * C₀) / (2 * ((c 0 + c 1 + c 2) + C₀)) := by
      rw [htr1, htr2]
      field_simp [hne', hC0_ne, hs2_ne, h1ne, h2ne]
    have htau_eq :
        (2 * ((∑ i : Fin 3, (starBoundaryAdmittance c C₀ 1 i i - deltaBoundaryAdmittance c i i)) /
              (∑ i : Fin 3, (starBoundaryAdmittance c C₀ 2 i i - deltaBoundaryAdmittance c i i))) - 1) /
          (2 - 2 * ((∑ i : Fin 3, (starBoundaryAdmittance c C₀ 1 i i - deltaBoundaryAdmittance c i i)) /
              (∑ i : Fin 3, (starBoundaryAdmittance c C₀ 2 i i - deltaBoundaryAdmittance c i i)))) =
          C₀ / (c 0 + c 1 + c 2) := by
      rw [hr_val]
      field_simp [hne', h1ne]
      try linear_combination C₀ * hinv'
      try ring
    refine ⟨hrow0, hstat, hshift, hshift_pos, htau_eq, ?_, ?_⟩
    · intro i
      rw [htau_eq]
      have hs1 : (c 0 + c 1 + c 2) + C₀ * 1 ≠ 0 := hsig1_ne
      have hsum_i :
          (∑ j : Fin 3, (starBoundaryAdmittance c C₀ 1 i j - deltaBoundaryAdmittance c i j)) =
            (C₀ / ((c 0 + c 1 + c 2) + C₀)) * c i := by
        simp only [hshift 1 hs1, starDynamicShift, Fin.sum_univ_three]
        field_simp [hne', h1ne]
        try linear_combination C₀ * c i * ((c 0 + c 1 + c 2) + C₀) * hinv'
        try ring
      rw [hsum_i]
      field_simp [hne', hC0_ne, h1ne]
      try ring
    · rw [htau_eq]
      field_simp [hne']

end ResearchProofs.Projects.VdfPaperVI
