import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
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

namespace ResearchProofs.Projects.VdfPaperI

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

private lemma foldr_setKey_preserves_other
    {X γ : Type*} {α : γ → Type*}
    (S : MultiAxisSetKeyPreSystem X γ α) (t : ∀ g : γ, α g)
    {g₀ : γ} (a₀ : α g₀) :
    ∀ (L : List γ) (x : X),
      g₀ ∉ L → S.setKey g₀ a₀ x = x →
      S.setKey g₀ a₀ (L.foldr (fun g w => S.setKey g (t g) w) x) =
        L.foldr (fun g w => S.setKey g (t g) w) x := by
  intro L
  induction L with
  | nil => intro x _ hx; exact hx
  | cons g rest ih =>
    intro x hnot hx
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.foldr_cons]
    rw [S.comm hnot.1, ih x hnot.2 hx]

private lemma foldr_setKey_fixes_mem
    {X γ : Type*} {α : γ → Type*}
    (S : MultiAxisSetKeyPreSystem X γ α) (t : ∀ g : γ, α g) :
    ∀ (L : List γ) (x : X) (g : γ),
      L.Nodup → g ∈ L →
      S.setKey g (t g) (L.foldr (fun h w => S.setKey h (t h) w) x) =
        L.foldr (fun h w => S.setKey h (t h) w) x := by
  intro L
  induction L with
  | nil => intro _ _ _ hmem; simp at hmem
  | cons h rest ih =>
    intro x g hnodup hmem
    rw [List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    simp only [List.foldr_cons]
    rcases hmem with rfl | hrest
    · exact S.overwrite g (t g) (t g) _
    · have hgh : g ≠ h := fun heq => hnodup.1 (heq ▸ hrest)
      rw [S.comm hgh, ih x g hnodup.2 hrest]

private lemma multi_setkey_unique_fix
    {X γ : Type*} {α : γ → Type*} [Fintype γ] [DecidableEq γ]
    (S : MultiAxisSetKeyPreSystem X γ α)
    (hcov : SatisfiesMultiSetKeyCovering S)
    {x : X} {g₀ : γ} {a₁ a₂ : α g₀}
    (ha₁ : S.setKey g₀ a₁ x = x) (ha₂ : S.setKey g₀ a₂ x = x) :
    a₁ = a₂ := by
  have hdir : ∀ (b₁ b₂ : α g₀),
      S.setKey g₀ b₁ x = x → S.setKey g₀ b₂ x = x →
      ∀ y : X, S.setKey g₀ b₁ y = y → S.setKey g₀ b₂ y = y := by
    intro b₁ b₂ hb₁ hb₂ y hy
    let t : ∀ g : γ, α g := fun g =>
      if h : g = g₀ then h ▸ b₁ else Classical.choose (hcov y g)
    have hy_all : ∀ g : γ, S.setKey g (t g) y = y := by
      intro g
      by_cases hg : g = g₀
      · subst hg; simpa [t] using hy
      · simp [t, hg, Classical.choose_spec (hcov y g)]
    let L : List γ := (Finset.univ.erase g₀).toList
    have hL_nodup : L.Nodup := Finset.nodup_toList _
    have hg₀_not_L : g₀ ∉ L := by
      simp [L]
    let z : X := L.foldr (fun g w => S.setKey g (t g) w) x
    have hz_b₁ : S.setKey g₀ b₁ z = z :=
      foldr_setKey_preserves_other S t b₁ L x hg₀_not_L hb₁
    have hz_b₂ : S.setKey g₀ b₂ z = z :=
      foldr_setKey_preserves_other S t b₂ L x hg₀_not_L hb₂
    have hz_all : ∀ g : γ, S.setKey g (t g) z = z := by
      intro g
      by_cases hg : g = g₀
      · subst hg; simpa [t] using hz_b₁
      · have hmem : g ∈ L := by
          simp [L, hg]
        exact foldr_setKey_fixes_mem S t L x g hL_nodup hmem
    have hyz : y = z := (S.jointFixUnique t).unique hy_all hz_all
    rw [hyz, hz_b₂]
  apply S.distinct g₀ a₁ a₂
  intro y
  exact ⟨hdir a₁ a₂ ha₁ ha₂ y, hdir a₂ a₁ ha₂ ha₁ y⟩

private def inListFin {n : ℕ} (i : Fin n) : List (Fin n) → Bool
  | [] => false
  | x :: xs => (i == x) || inListFin i xs

private lemma inListFin_iff {n : ℕ} (i : Fin n) (L : List (Fin n)) :
    inListFin i L = true ↔ i ∈ L := by
  induction L with
  | nil => simp [inListFin]
  | cons x xs ih =>
    simp only [inListFin, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

private def mySublists {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: l => mySublists l ++ (mySublists l).map (fun s => a :: s)

private def listProdQ {n : ℕ} (d : Fin n → ℚ) : List (Fin n) → ℚ
  | [] => 1
  | i :: rest => d i * listProdQ d rest

private def listSumQ : List ℚ → ℚ
  | [] => 0
  | x :: rest => x + listSumQ rest

private def chainWeightProdQ {n : ℕ} (c : Fin n → Fin n → ℚ) : List (Fin n) → ℚ
  | [] => 0
  | [_] => 1
  | i :: j :: rest => c i j * chainWeightProdQ c (j :: rest)

private def b1FastQ {n : ℕ} (base : ℚ) (d : Fin n → ℚ) (c : Fin n → Fin n → ℚ)
    (order : List (Fin n)) (elemsS : List (Fin n)) : ℚ :=
  base + listSumQ ((mySublists elemsS).map fun sub =>
    listProdQ d sub * chainWeightProdQ c (order.filter (fun i => inListFin i sub)))

private lemma chainWeightProdQ_cast {n : ℕ} (c : Fin n → Fin n → ℚ) (L : List (Fin n)) :
    chainWeightProd (fun i j => (c i j : ℝ)) L = (chainWeightProdQ c L : ℝ) := by
  induction L with
  | nil => simp [chainWeightProd, chainWeightProdQ]
  | cons i rest ih =>
    cases rest with
    | nil => simp [chainWeightProd, chainWeightProdQ]
    | cons j rest2 =>
      simp only [chainWeightProd, chainWeightProdQ, Rat.cast_mul]
      rw [ih]

private lemma listSumQ_append (A B : List ℚ) :
    listSumQ (A ++ B) = listSumQ A + listSumQ B := by
  induction A with
  | nil => simp [listSumQ]
  | cons x xs ih => simp only [List.cons_append, listSumQ, ih]; ring

private lemma sublists_subset_elems {α : Type*} :
    ∀ (L : List α) {sub : List α}, sub ∈ mySublists L → ∀ x ∈ sub, x ∈ L
  | [], sub, hmem, x, hx => by
    simp only [mySublists, List.mem_singleton] at hmem
    subst hmem; simp at hx
  | a :: rest, sub, hmem, x, hx => by
    simp only [mySublists, List.mem_append, List.mem_map] at hmem
    rcases hmem with h1 | ⟨s, hs, rfl⟩
    · exact List.mem_cons_of_mem a (sublists_subset_elems rest h1 x hx)
    · rcases List.mem_cons.mp hx with rfl | hxs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (sublists_subset_elems rest hs x hxs)

private lemma sublists_nodup_of_nodup {α : Type*} :
    ∀ {L : List α}, L.Nodup → ∀ {sub : List α}, sub ∈ mySublists L → sub.Nodup
  | [], _, sub, hmem => by
    simp only [mySublists, List.mem_singleton] at hmem
    subst hmem; exact List.nodup_nil
  | a :: rest, hL, sub, hmem => by
    rw [List.nodup_cons] at hL
    simp only [mySublists, List.mem_append, List.mem_map] at hmem
    rcases hmem with h1 | ⟨s, hs, rfl⟩
    · exact sublists_nodup_of_nodup hL.2 h1
    · exact List.nodup_cons.mpr
        ⟨fun ha => hL.1 (sublists_subset_elems rest hs a ha),
         sublists_nodup_of_nodup hL.2 hs⟩

private lemma listProdQ_eq_finset_prod {n : ℕ} (d : Fin n → ℚ) :
    ∀ (sub : List (Fin n)), sub.Nodup → (∏ i ∈ sub.toFinset, d i) = listProdQ d sub := by
  intro sub
  induction sub with
  | nil => intro _; simp [listProdQ]
  | cons a rest ih =>
    intro hnodup
    rw [List.nodup_cons] at hnodup
    have haF : a ∉ rest.toFinset := by simpa using hnodup.1
    rw [List.toFinset_cons, Finset.prod_insert haF, ih hnodup.2]
    rfl

private lemma powerset_insert_disjoint_union {α : Type*} [DecidableEq α]
    {a : α} {s : Finset α} (ha : a ∉ s) :
    (insert a s).powerset = s.powerset ∪ s.powerset.image (insert a) ∧
    Disjoint s.powerset (s.powerset.image (insert a)) ∧
    ∀ T₁ ∈ s.powerset, ∀ T₂ ∈ s.powerset, insert a T₁ = insert a T₂ → T₁ = T₂ := by
  refine ⟨?_, ?_, ?_⟩
  · ext T
    simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hsub
      by_cases haT : a ∈ T
      · right
        refine ⟨T.erase a, ?_, Finset.insert_erase haT⟩
        intro x hx
        have hxne : x ≠ a := Finset.ne_of_mem_erase hx
        have hxT : x ∈ T := Finset.mem_of_mem_erase hx
        have hxs := hsub hxT
        exact (Finset.mem_insert.mp hxs).resolve_left hxne
      · left
        intro x hx
        exact (Finset.mem_insert.mp (hsub hx)).resolve_left (fun hxa => haT (hxa ▸ hx))
    · rintro (hsub | ⟨T₀, hsub, rfl⟩)
      · exact Finset.Subset.trans hsub (Finset.subset_insert a s)
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxa | hx₀
        · rw [hxa]; exact Finset.mem_insert_self a s
        · exact Finset.mem_insert_of_mem (hsub hx₀)
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [Finset.mem_powerset] at hT1
    rw [Finset.mem_image] at hT2
    rcases hT2 with ⟨T₀, _, hEq⟩
    have haT : a ∈ T := hEq ▸ Finset.mem_insert_self a T₀
    exact ha (hT1 haT)
  · intro T₁ hT₁ T₂ hT₂ hEq
    rw [Finset.mem_powerset] at hT₁ hT₂
    ext x
    by_cases hxa : x = a
    · subst hxa
      exact ⟨fun hx => False.elim (ha (hT₁ hx)), fun hx => False.elim (ha (hT₂ hx))⟩
    · constructor
      · intro hx
        have : x ∈ insert a T₂ := hEq ▸ Finset.mem_insert_of_mem hx
        exact (Finset.mem_insert.mp this).resolve_left hxa
      · intro hx
        have : x ∈ insert a T₁ := hEq.symm ▸ Finset.mem_insert_of_mem hx
        exact (Finset.mem_insert.mp this).resolve_left hxa

private lemma b1OrderedResponse_eq_b1FastQ {n : ℕ} (base : ℚ) (d : Fin n → ℚ)
    (c : Fin n → Fin n → ℚ) (order : List (Fin n))
    (elemsS : List (Fin n)) (hnodup : elemsS.Nodup) :
    b1OrderedResponse (base : ℝ) (fun i => (d i : ℝ)) (fun i j => (c i j : ℝ))
      order elemsS.toFinset = (b1FastQ base d c order elemsS : ℝ) := by
  unfold b1OrderedResponse b1FastQ
  have hfilter_empty : order.filter (fun i => decide (i ∈ (∅ : Finset (Fin n)))) = [] := by
    induction order with
    | nil => rfl
    | cons x xs _ => simp
  let termQ : Finset (Fin n) → ℚ := fun T =>
    (∏ i ∈ T, d i) * chainWeightProdQ c (order.filter (fun i => decide (i ∈ T)))
  have hdrop_filter :
      (∑ T ∈ elemsS.toFinset.powerset.filter (fun T => T.Nonempty),
        (∏ i ∈ T, (d i : ℝ)) *
          chainWeightProd (fun i j => (c i j : ℝ)) (order.filter (fun i => decide (i ∈ T)))) =
      ((∑ T ∈ elemsS.toFinset.powerset, termQ T : ℚ) : ℝ) := by
    rw [Finset.sum_filter]
    push_cast
    refine Finset.sum_congr rfl ?_
    intro T _
    by_cases hne : T.Nonempty
    · simp only [hne, ↓reduceIte, termQ, Rat.cast_mul, Rat.cast_prod]
      rw [chainWeightProdQ_cast]
    · have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hT0
      simp [termQ, chainWeightProdQ]
  rw [hdrop_filter]
  push_cast
  congr 1
  have hsum_eq : ∀ (L : List (Fin n)), L.Nodup →
      (∑ T ∈ L.toFinset.powerset, termQ T) =
      listSumQ ((mySublists L).map fun sub =>
        listProdQ d sub * chainWeightProdQ c (order.filter (fun i => inListFin i sub))) := by
    intro L
    induction L with
    | nil =>
      intro _
      have hpow0 : ([] : List (Fin n)).toFinset.powerset = {∅} := by
        ext T; simp
      rw [hpow0, Finset.sum_singleton]
      have hfil0 : order.filter (fun i => inListFin i []) = [] := by
        induction order with
        | nil => rfl
        | cons x xs _ => simp [inListFin]
      simp [termQ, mySublists, listSumQ, hfil0, chainWeightProdQ]
    | cons a rest ih =>
      intro hL
      rw [List.nodup_cons] at hL
      have haF : a ∉ rest.toFinset := by simpa using hL.1
      rcases powerset_insert_disjoint_union haF with ⟨hunion, hdisj, hinj⟩
      rw [List.toFinset_cons, hunion, Finset.sum_union hdisj,
          Finset.sum_image (fun T₁ h1 T₂ h2 heq => hinj T₁ h1 T₂ h2 heq)]
      simp only [mySublists, List.map_append, List.map_map, listSumQ_append]
      rw [ih hL.2]
      congr 1
      have hmap_eq :
          ((mySublists rest).map ((fun sub =>
            listProdQ d sub * chainWeightProdQ c (order.filter (fun i => inListFin i sub))) ∘
            fun s => a :: s)) =
          ((mySublists rest).map fun sub => termQ (insert a sub.toFinset)) := by
        apply List.map_congr_left
        intro sub hsub
        have hsub_nodup : sub.Nodup := sublists_nodup_of_nodup hL.2 hsub
        have ha_sub : a ∉ sub := fun has =>
          hL.1 (sublists_subset_elems rest hsub a has)
        have hnodup_cons : (a :: sub).Nodup := List.nodup_cons.mpr ⟨ha_sub, hsub_nodup⟩
        have htoF : (a :: sub).toFinset = insert a sub.toFinset := List.toFinset_cons
        dsimp only [Function.comp, termQ]
        rw [← htoF, listProdQ_eq_finset_prod d (a :: sub) hnodup_cons]
        congr 2
        apply List.filter_congr
        intro i _
        rw [Bool.eq_iff_iff, inListFin_iff, decide_eq_true_iff, List.mem_toFinset]
      rw [hmap_eq]
      -- Now `∑ T ∈ rest.toFinset.powerset, termQ (insert a T) = listSumQ ((mySublists rest).map (fun sub => termQ (insert a sub.toFinset)))`!
      -- Generalize `termQ (insert a ·)` to ANY `F : Finset (Fin n) → ℚ`!
      have hgen : ∀ (M : List (Fin n)), M.Nodup → ∀ (F : Finset (Fin n) → ℚ),
          (∑ T ∈ M.toFinset.powerset, F T) =
          listSumQ ((mySublists M).map fun sub => F sub.toFinset) := by
        intro M
        induction M with
        | nil =>
          intro _ F
          have hpow0 : ([] : List (Fin n)).toFinset.powerset = {∅} := by ext T; simp
          rw [hpow0, Finset.sum_singleton]
          simp [mySublists, listSumQ]
        | cons b ms ihm =>
          intro hM F
          rw [List.nodup_cons] at hM
          have hbF : b ∉ ms.toFinset := by simpa using hM.1
          rcases powerset_insert_disjoint_union hbF with ⟨hu, hd, hi⟩
          rw [List.toFinset_cons, hu, Finset.sum_union hd,
              Finset.sum_image (fun T₁ h1 T₂ h2 heq => hi T₁ h1 T₂ h2 heq)]
          simp only [mySublists, List.map_append, List.map_map, listSumQ_append]
          rw [ihm hM.2 F, ihm hM.2 (fun T => F (insert b T))]
          congr 1
          apply congrArg listSumQ
          apply List.map_congr_left
          intro sub _
          dsimp only [Function.comp]
          rw [List.toFinset_cons]
      exact hgen rest hL.2 (fun T => termQ (insert a T))
  exact_mod_cast hsum_eq elemsS hnodup

private def vdf008CouplingQ (i j : Fin 4) : ℚ :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
     (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
     (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) then 1
  else if i = j then 0
  else 2

private lemma vdf008CouplingQ_cast (i j : Fin 4) :
    vdf008Coupling i j = (vdf008CouplingQ i j : ℝ) := by
  unfold vdf008Coupling vdf008CouplingQ
  split_ifs <;> norm_num

private lemma aspectFromDiff_pos (x : ℝ) : 0 < aspectFromDiff x := by
  unfold aspectFromDiff
  have hsq : x ^ 2 < x ^ 2 + 4 := by linarith
  have hlt : |x| < Real.sqrt (x ^ 2 + 4) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) hsq
  have hnx : -x ≤ |x| := neg_le_abs x
  linarith

private lemma aspectFromDiff_sub_inv (x : ℝ) :
    aspectFromDiff x - (aspectFromDiff x)⁻¹ = x := by
  have hpos : 0 < aspectFromDiff x := aspectFromDiff_pos x
  let s := Real.sqrt (x ^ 2 + 4)
  have hxs_pos : 0 < x + s := by
    dsimp [s]; unfold aspectFromDiff at hpos; linarith
  have hxs_ne : x + s ≠ 0 := ne_of_gt hxs_pos
  have hsq : s ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  change (x + s) / 2 - ((x + s) / 2)⁻¹ = x
  have hnum : (x + s) ^ 2 - 4 = 2 * x * (x + s) := by
    linear_combination hsq
  calc (x + s) / 2 - ((x + s) / 2)⁻¹
      = ((x + s) ^ 2 - 4) / (2 * (x + s)) := by field_simp [hxs_ne]; ring
    _ = (2 * x * (x + s)) / (2 * (x + s)) := by rw [hnum]
    _ = x := by field_simp [hxs_ne]

private lemma two_log_le_sub_inv {u : ℝ} (hu : 1 ≤ u) :
    2 * Real.log u ≤ u - u⁻¹ := by
  let f : ℝ → ℝ := fun t => t - t⁻¹ - 2 * Real.log t
  suffices h0 : 0 ≤ f u by
    dsimp [f] at h0
    linarith
  have hf1 : f 1 = 0 := by simp [f]
  rw [← hf1]
  have hdiff : ∀ t ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ f t := by
    intro t ht
    have ht0 : (t : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ t := ht
      linarith
    dsimp [f]
    exact ((differentiableAt_id.sub (differentiableAt_inv ht0)).sub
      ((Real.differentiableAt_log ht0).const_mul 2))
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hdiff t (interior_subset ht)).differentiableWithinAt
    · intro t ht
      have ht1 : (1 : ℝ) ≤ t := interior_subset ht
      have ht0 : (t : ℝ) ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun s : ℝ => s - s⁻¹) (1 - -(t ^ 2)⁻¹) t :=
        (hasDerivAt_id t).sub (hasDerivAt_inv ht0)
      have hd2 : HasDerivAt (fun s : ℝ => 2 * Real.log s) (2 * t⁻¹) t := by
        simpa using (Real.hasDerivAt_log ht0).const_mul (2 : ℝ)
      have hdf : deriv f t = (1 - -(t ^ 2)⁻¹) - 2 * t⁻¹ := (hd1.sub hd2).deriv
      rw [hdf]
      have hsq : (1 - -(t ^ 2)⁻¹) - 2 * t⁻¹ = (1 - t⁻¹) ^ 2 := by
        field_simp [ht0]
        ring
      rw [hsq]
      exact sq_nonneg _
  exact hmono (le_rfl : (1 : ℝ) ≤ 1) hu hu

private lemma driftedCrosstalkProbeZ_harmonic
    (g11 g12 g22 θ ε d1 d2 : ℝ)
    (hdet : g11 * g22 - g12 ^ 2 = 1) (hε : |ε| < 1)
    (hd1 : 0 < d1) (hd2 : 0 < d2) :
    driftedCrosstalkProbeZ g11 g12 g22 θ ε d1 d2 =
      ((1 + ε ^ 2) * (g12 * Real.cos (2 * θ) + ((g11 - g22) / 2) * Real.sin (2 * θ)) +
       ε * (g11 + g22)) / (1 - ε ^ 2) := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hεpos : 0 < 1 - ε ^ 2 := by
    have hb := abs_lt.mp hε
    nlinarith
  have hddpos : 0 ≤ d1 * d2 * (1 - ε ^ 2) := by positivity
  let r11 := Real.cos θ ^ 2 * g11 - 2 * Real.sin θ * Real.cos θ * g12 + Real.sin θ ^ 2 * g22
  let r22 := Real.sin θ ^ 2 * g11 + 2 * Real.sin θ * Real.cos θ * g12 + Real.cos θ ^ 2 * g22
  let r12 := Real.sin θ * Real.cos θ * (g11 - g22) + (Real.cos θ ^ 2 - Real.sin θ ^ 2) * g12
  let m11 := d1 ^ 2 * (r11 + 2 * ε * r12 + ε ^ 2 * r22)
  let m22 := d2 ^ 2 * (ε ^ 2 * r11 + 2 * ε * r12 + r22)
  let m12 := d1 * d2 * ((1 + ε ^ 2) * r12 + ε * (r11 + r22))
  change m12 / Real.sqrt (m11 * m22 - m12 ^ 2) = _
  have htr : r11 + r22 = g11 + g22 := by
    dsimp [r11, r22]
    linear_combination (g11 + g22) * hsc
  have hrdet : r11 * r22 - r12 ^ 2 = 1 := by
    have hring : r11 * r22 - r12 ^ 2 =
        (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 * (g11 * g22 - g12 ^ 2) := by
      dsimp [r11, r22, r12]; ring
    rw [hring, hsc, hdet]
    norm_num
  have hmdet : m11 * m22 - m12 ^ 2 = (d1 * d2 * (1 - ε ^ 2)) ^ 2 := by
    dsimp [m11, m22, m12]
    linear_combination d1 ^ 2 * d2 ^ 2 * (1 - ε ^ 2) ^ 2 * hrdet
  have hr12_two : r12 = g12 * Real.cos (2 * θ) + ((g11 - g22) / 2) * Real.sin (2 * θ) := by
    dsimp [r12]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    linear_combination -g12 * hsc
  rw [hmdet, Real.sqrt_sq hddpos]
  dsimp [m12]
  rw [htr, hr12_two]
  have hd1ne : d1 ≠ 0 := ne_of_gt hd1
  have hd2ne : d2 ≠ 0 := ne_of_gt hd2
  have hεne : 1 - ε ^ 2 ≠ 0 := ne_of_gt hεpos
  field_simp [hd1ne, hd2ne, hεne]

private def s5SetKey : ∀ g : Fin 2, Fin 2 → Fin 5 → Fin 5
  | 0, a, x =>
    if _h : x.val < 4 then ⟨2 * a.val + x.val % 2, by omega⟩
    else ⟨2 * a.val, by omega⟩
  | 1, b, x =>
    if _h : x.val < 4 then ⟨2 * (x.val / 2) + b.val, by omega⟩
    else ⟨b.val, by omega⟩

private lemma bilateral_rank_one_unique_core
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ) (i₀ : ι) (j₀ : κ)
    (hai₀ : a i₀ ≠ 0) (hbj₀ : b j₀ ≠ 0) (h : PassesBilateralNullTests D a b) :
    ∃! c : ℝ, ∀ (i : ι) (j : κ), D i j = c * a i * b j := by
  classical
  refine ⟨D i₀ j₀ / (a i₀ * b j₀), ?_, ?_⟩
  · intro i j
    let u : ι → ℝ := fun k => (if k = i then a i₀ else 0) - (if k = i₀ then a i else 0)
    have hu : ∑ k, u k * a k = 0 := by
      simp only [u, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hleft := h.1 u hu j
    simp only [u, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hleft
    let v : κ → ℝ := fun l => (if l = j then b j₀ else 0) - (if l = j₀ then b j else 0)
    have hv : ∑ l, b l * v l = 0 := by
      simp only [v, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hright := h.2 v hv i₀
    simp only [v, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hright
    have hab : a i₀ * b j₀ ≠ 0 := mul_ne_zero hai₀ hbj₀
    field_simp [hab]
    linear_combination b j₀ * hleft + a i * hright
  · intro c' hc'
    have h00 := hc' i₀ j₀
    have hab : a i₀ * b j₀ ≠ 0 := mul_ne_zero hai₀ hbj₀
    field_simp [hab]
    linarith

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
  constructor
  · intro ι κ _ _ D a b
    classical
    constructor
    · constructor
      · intro h
        by_cases ha : a = 0
        · refine ⟨0, fun i j => ?_⟩
          let u : ι → ℝ := fun k => if k = i then 1 else 0
          have hu : ∑ k, u k * a k = 0 := by simp [ha]
          have hleft := h.1 u hu j
          simp only [u, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] at hleft
          simp [hleft]
        · by_cases hb : b = 0
          · refine ⟨0, fun i j => ?_⟩
            let v : κ → ℝ := fun l => if l = j then 1 else 0
            have hv : ∑ l, b l * v l = 0 := by simp [hb]
            have hright := h.2 v hv i
            simp only [v, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at hright
            simp [hright]
          · rcases Function.ne_iff.mp ha with ⟨i₀, hi₀⟩
            rcases Function.ne_iff.mp hb with ⟨j₀, hj₀⟩
            rcases bilateral_rank_one_unique_core D a b i₀ j₀ hi₀ hj₀ h with ⟨c, hc, _⟩
            exact ⟨c, hc⟩
      · rintro ⟨c, hc⟩
        constructor
        · intro u hu j
          have hsum : ∑ i, u i * D i j = (c * b j) * ∑ i, u i * a i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro i _; rw [hc i j]; ring
          rw [hsum, hu, mul_zero]
        · intro v hv i
          have hsum : ∑ j, D i j * v j = (c * a i) * ∑ j, b j * v j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _; rw [hc i j]; ring
          rw [hsum, hv, mul_zero]
    · intro ha hb h
      rcases Function.ne_iff.mp ha with ⟨i₀, hi₀⟩
      rcases Function.ne_iff.mp hb with ⟨j₀, hj₀⟩
      exact bilateral_rank_one_unique_core D a b i₀ j₀ hi₀ hj₀ h
  · refine ⟨fun _ _ => 1, fun _ => 1, fun _ => 1, one_ne_zero, one_ne_zero, ?_, one_ne_zero⟩
    constructor
    · intro u hu _; simpa using hu
    · intro v hv _; simpa using hv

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
  constructor
  · intro X γ α _ _ _ _ _ _ S hcov
    let e : X ≃ (∀ g : γ, α g) :=
      { toFun := fun x g => Classical.choose (hcov x g)
        invFun := fun t => Classical.choose (S.jointFixUnique t)
        left_inv := fun x => by
          have hx : ∀ g : γ, S.setKey g (Classical.choose (hcov x g)) x = x :=
            fun g => Classical.choose_spec (hcov x g)
          have hspec := Classical.choose_spec (S.jointFixUnique (fun g => Classical.choose (hcov x g)))
          exact (hspec.2 x hx).symm
        right_inv := fun t => by
          ext g
          let y := Classical.choose (S.jointFixUnique t)
          have hy : ∀ h : γ, S.setKey h (t h) y = y :=
            (Classical.choose_spec (S.jointFixUnique t)).1
          have hg' : S.setKey g (Classical.choose (hcov y g)) y = y :=
            Classical.choose_spec (hcov y g)
          exact multi_setkey_unique_fix S hcov hg' (hy g) }
    refine ⟨e, ?_⟩
    intro g a x
    ext h
    let y := S.setKey g a x
    have hy_h : S.setKey h (Classical.choose (hcov y h)) y = y :=
      Classical.choose_spec (hcov y h)
    by_cases hgh : h = g
    · subst hgh
      simp only [Function.update_self]
      have hy_a : S.setKey h a y = y := S.overwrite h a a x
      exact multi_setkey_unique_fix S hcov hy_h hy_a
    · simp only [Function.update_of_ne hgh]
      have hx_h : S.setKey h (Classical.choose (hcov x h)) x = x :=
        Classical.choose_spec (hcov x h)
      have hy_xh : S.setKey h (Classical.choose (hcov x h)) y = y := by
        dsimp [y]
        rw [S.comm hgh, hx_h]
      exact multi_setkey_unique_fix S hcov hy_h hy_xh
  · refine ⟨fun _ => by decide, ?_⟩
    let S5 : MultiAxisSetKeyPreSystem (Fin 5) (Fin 2) (fun _ => Fin 2) :=
      { setKey := s5SetKey
        nonId := by decide
        overwrite := by decide
        comm := by
          intro g₁ g₂ hne a₁ a₂ x
          revert g₁ g₂ hne a₁ a₂ x
          decide
        distinct := by
          intro g a₁ a₂ h
          fin_cases g <;> fin_cases a₁ <;> fin_cases a₂
          all_goals
            first
            | rfl
            | (exfalso
               have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
               revert h0 h1 h2 h3; decide)
        jointFixUnique := by
          intro t
          let x₀ : Fin 5 := ⟨2 * (t 0).val + (t 1).val, by omega⟩
          refine ⟨x₀, ?_, ?_⟩
          · intro g
            have h0 := t 0; have h1 := t 1
            fin_cases g <;>
              (rcases t 0 with ⟨v0, hv0⟩; rcases t 1 with ⟨v1, hv1⟩
               dsimp [x₀, s5SetKey]; split_ifs <;> ext <;> dsimp <;> omega)
          · intro y hy
            have hy0 := hy 0
            have hy1 := hy 1
            rcases t 0 with ⟨v0, hv0⟩
            rcases t 1 with ⟨v1, hv1⟩
            fin_cases y <;>
              (dsimp [x₀, s5SetKey] at hy0 hy1 ⊢
               have e0 := congrArg Fin.val hy0
               have e1 := congrArg Fin.val hy1
               dsimp at e0 e1
               try { ext; dsimp; omega }
               try { exfalso; omega })
        pointSep := by
          intro x y h
          have h00 := h 0 0; have h01 := h 0 1
          have h10 := h 1 0; have h11 := h 1 1
          fin_cases x <;> fin_cases y
          all_goals
            first
            | rfl
            | (exfalso; revert h00 h01 h10 h11; decide) }
    refine ⟨S5, ?_, ?_⟩
    · intro hcov
      rcases hcov 4 0 with ⟨a, ha⟩
      fin_cases a <;> (revert ha; decide)
    · rintro ⟨e⟩
      have hcard := Fintype.card_congr e
      revert hcard
      decide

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
  let cZeroQ : Fin 3 → Fin 3 → ℚ := fun _ _ => 0
  let cHalfQ : Fin 3 → Fin 3 → ℚ := fun i j => if i = j then 0 else (-1 / 2 : ℚ)
  have hcZero : (fun (_ _ : Fin 3) => (0 : ℝ)) = fun i j => (cZeroQ i j : ℝ) := by
    ext; simp [cZeroQ]
  have hcHalf : (fun (i j : Fin 3) => if i = j then (0 : ℝ) else (-1 / 2 : ℝ)) =
      fun i j => (cHalfQ i j : ℝ) := by
    ext i j; dsimp [cHalfQ]; split_ifs <;> norm_num
  have hCoupl : vdf008Coupling = fun i j => (vdf008CouplingQ i j : ℝ) := by
    ext i j; exact vdf008CouplingQ_cast i j
  have hd1_3 : (fun (_ : Fin 3) => (1 : ℝ)) = fun i => (((1 : ℚ) : ℝ)) := rfl
  have hd2_3 : (fun (_ : Fin 3) => (2 : ℝ)) = fun i => (((2 : ℚ) : ℝ)) := by norm_num
  have hd1_4 : (fun (_ : Fin 4) => (1 : ℝ)) = fun i => (((1 : ℚ) : ℝ)) := rfl
  have hbase0 : (0 : ℝ) = ((0 : ℚ) : ℝ) := rfl
  have hbase1 : (1 : ℝ) = ((1 : ℚ) : ℝ) := rfl
  have hnodup3 : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hnodup4 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
  have huniv3 : ([0, 1, 2] : List (Fin 3)).toFinset = Finset.univ := by
    ext i; fin_cases i <;> simp
  have huniv4 : ([0, 1, 2, 3] : List (Fin 4)).toFinset = Finset.univ := by
    ext i; fin_cases i <;> simp
  let mask3 : Bool → Bool → Bool → List (Fin 3) := fun b0 b1 b2 =>
    (if b0 then [0] else []) ++ (if b1 then [1] else []) ++ (if b2 then [2] else [])
  let mask4 : Bool → Bool → Bool → Bool → List (Fin 4) := fun b0 b1 b2 b3 =>
    (if b0 then [0] else []) ++ (if b1 then [1] else []) ++
    (if b2 then [2] else []) ++ (if b3 then [3] else [])
  have hQ1 : ∀ b0 b1 b2 : Bool,
      (mask3 b0 b1 b2).length = 2 →
      b1FastQ 0 (fun _ => 1) cZeroQ [0, 1, 2] (mask3 b0 b1 b2) = 2 ∧
      b1FastQ 0 (fun _ => 2) cHalfQ [0, 1, 2] (mask3 b0 b1 b2) = 2 := by
    intro b0 b1 b2
    cases b0 <;> cases b1 <;> cases b2 <;>
      norm_num [mask3, b1FastQ, mySublists, listSumQ, listProdQ, chainWeightProdQ,
        inListFin, cZeroQ, cHalfQ]
  have hQ2 : b1FastQ 0 (fun _ => 1) cZeroQ [0, 1, 2] [0, 1, 2] = 3 := by
    norm_num [b1FastQ, mySublists, listSumQ, listProdQ, chainWeightProdQ, inListFin, cZeroQ]
  have hQ3 : b1FastQ 0 (fun _ => 2) cHalfQ [0, 1, 2] [0, 1, 2] = 2 := by
    norm_num [b1FastQ, mySublists, listSumQ, listProdQ, chainWeightProdQ, inListFin, cHalfQ]
  have hQ4 : ∀ b0 b1 b2 b3 : Bool,
      (mask4 b0 b1 b2 b3).length ≤ 3 →
      b1FastQ 1 (fun _ => 1) vdf008CouplingQ [0, 1, 2, 3] (mask4 b0 b1 b2 b3) =
      b1FastQ 1 (fun _ => 1) vdf008CouplingQ [1, 3, 0, 2] (mask4 b0 b1 b2 b3) := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      norm_num [mask4, b1FastQ, mySublists, listSumQ, listProdQ, chainWeightProdQ,
        inListFin, vdf008CouplingQ]
  have hQ5 : b1FastQ 1 (fun _ => 1) vdf008CouplingQ [0, 1, 2, 3] [0, 1, 2, 3] = 24 := by
    norm_num [b1FastQ, mySublists, listSumQ, listProdQ, chainWeightProdQ, inListFin, vdf008CouplingQ]
  have hQ6 : b1FastQ 1 (fun _ => 1) vdf008CouplingQ [1, 3, 0, 2] [0, 1, 2, 3] = 26 := by
    norm_num [b1FastQ, mySublists, listSumQ, listProdQ, chainWeightProdQ, inListFin, vdf008CouplingQ]
  dsimp only []
  rw [hcZero, hcHalf, hCoupl, hd1_3, hd2_3, hd1_4, hbase0, hbase1]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro S hcard
    let b0 : Bool := decide ((0 : Fin 3) ∈ S)
    let b1 : Bool := decide ((1 : Fin 3) ∈ S)
    let b2 : Bool := decide ((2 : Fin 3) ∈ S)
    let L : List (Fin 3) := mask3 b0 b1 b2
    have hL_eq : L = ([0, 1, 2] : List (Fin 3)).filter (fun i => decide (i ∈ S)) := by
      dsimp [L, mask3, b0, b1, b2]
      cases h0 : decide ((0 : Fin 3) ∈ S) <;>
      cases h1 : decide ((1 : Fin 3) ∈ S) <;>
      cases h2 : decide ((2 : Fin 3) ∈ S) <;>
      simp [List.filter, h0, h1, h2]
    have hL_nodup : L.Nodup := by rw [hL_eq]; exact hnodup3.filter _
    have hL_toF : L.toFinset = S := by
      ext i; rw [hL_eq]; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
      fin_cases i <;> simp
    have hL_len : L.length = 2 := by
      rw [← List.toFinset_card_of_nodup hL_nodup, hL_toF]
      exact hcard
    rcases hQ1 b0 b1 b2 hL_len with ⟨ha, hb⟩
    rw [← hL_toF,
        b1OrderedResponse_eq_b1FastQ 0 (fun _ => 1) cZeroQ [0, 1, 2] L hL_nodup,
        b1OrderedResponse_eq_b1FastQ 0 (fun _ => 2) cHalfQ [0, 1, 2] L hL_nodup,
        ha, hb]
    norm_num
  · rw [← huniv3,
        b1OrderedResponse_eq_b1FastQ 0 (fun _ => 1) cZeroQ [0, 1, 2] [0, 1, 2] hnodup3,
        hQ2]
    norm_num
  · rw [← huniv3,
        b1OrderedResponse_eq_b1FastQ 0 (fun _ => 2) cHalfQ [0, 1, 2] [0, 1, 2] hnodup3,
        hQ3]
    norm_num
  · intro S hcard
    let b0 : Bool := decide ((0 : Fin 4) ∈ S)
    let b1 : Bool := decide ((1 : Fin 4) ∈ S)
    let b2 : Bool := decide ((2 : Fin 4) ∈ S)
    let b3 : Bool := decide ((3 : Fin 4) ∈ S)
    let L : List (Fin 4) := mask4 b0 b1 b2 b3
    have hL_eq : L = ([0, 1, 2, 3] : List (Fin 4)).filter (fun i => decide (i ∈ S)) := by
      dsimp [L, mask4, b0, b1, b2, b3]
      cases h0 : decide ((0 : Fin 4) ∈ S) <;>
      cases h1 : decide ((1 : Fin 4) ∈ S) <;>
      cases h2 : decide ((2 : Fin 4) ∈ S) <;>
      cases h3 : decide ((3 : Fin 4) ∈ S) <;>
      simp [List.filter, h0, h1, h2, h3]
    have hL_nodup : L.Nodup := by rw [hL_eq]; exact hnodup4.filter _
    have hL_toF : L.toFinset = S := by
      ext i; rw [hL_eq]; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
      fin_cases i <;> simp
    have hL_len : L.length ≤ 3 := by
      rw [← List.toFinset_card_of_nodup hL_nodup, hL_toF]
      exact hcard
    rw [← hL_toF,
        b1OrderedResponse_eq_b1FastQ 1 (fun _ => 1) vdf008CouplingQ [0, 1, 2, 3] L hL_nodup,
        b1OrderedResponse_eq_b1FastQ 1 (fun _ => 1) vdf008CouplingQ [1, 3, 0, 2] L hL_nodup,
        hQ4 b0 b1 b2 b3 hL_len]
  · rw [← huniv4,
        b1OrderedResponse_eq_b1FastQ 1 (fun _ => 1) vdf008CouplingQ [0, 1, 2, 3] [0, 1, 2, 3] hnodup4,
        hQ5]
    norm_num
  · rw [← huniv4,
        b1OrderedResponse_eq_b1FastQ 1 (fun _ => 1) vdf008CouplingQ [1, 3, 0, 2] [0, 1, 2, 3] hnodup4,
        hQ6]
    norm_num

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
  have hinv : ∀ q : ℝ, 0 < q → aspectFromDiff (q - q⁻¹) = q := by
    intro q hq
    unfold aspectFromDiff
    have hqne : q ≠ 0 := ne_of_gt hq
    have hsq : (q - q⁻¹) ^ 2 + 4 = (q + q⁻¹) ^ 2 := by
      field_simp [hqne]; ring
    have hpos : 0 ≤ q + q⁻¹ := by positivity
    rw [hsq, Real.sqrt_sq hpos]
    ring
  refine ⟨?_, hinv, ?_, ?_, ?_, ?_, ?_⟩
  · intro g11 g12 g22 d1 d2 s1 s2 hg11 hg22 hs1 hs2
    have hs1_ne : s1 ≠ 0 := ne_of_gt hs1
    have hs2_ne : s2 ≠ 0 := ne_of_gt hs2
    constructor
    · unfold coaxialReadout
      ext <;> (dsimp; field_simp [hs1_ne, hs2_ne])
    · have hfac : (s1 ^ 2 * g11) / (s2 ^ 2 * g22) = (s1 / s2) ^ 2 * (g11 / g22) := by
        field_simp [hs2_ne, ne_of_gt hg22]
      rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt (div_pos hs1 hs2))]
  · intro g11 g12 g22 d01 d02 d41 d42 hg11 hdet hd01 hd02 hd41 hd42
    have h0 : |(0 : ℝ)| < 1 := by norm_num
    have hz0 : driftedCrosstalkProbeZ g11 g12 g22 0 0 d01 d02 = g12 := by
      rw [driftedCrosstalkProbeZ_harmonic g11 g12 g22 0 0 d01 d02 hdet h0 hd01 hd02]
      simp
    have hz45 : driftedCrosstalkProbeZ g11 g12 g22 (Real.pi / 4) 0 d41 d42 =
        (g11 - g22) / 2 := by
      rw [driftedCrosstalkProbeZ_harmonic g11 g12 g22 (Real.pi / 4) 0 d41 d42 hdet h0 hd41 hd42]
      have h2 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
      rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring
    dsimp only []
    rw [hz0, hz45]
    have hg22 : 0 < g22 := by nlinarith [sq_nonneg g12]
    let q := Real.sqrt (g11 / g22)
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hg11 hg22)
    have h1z : 1 + g12 ^ 2 = g11 * g22 := by linarith
    have harg : 2 * ((g11 - g22) / 2) / Real.sqrt (1 + g12 ^ 2) = q - q⁻¹ := by
      rw [h1z]
      have hprod : Real.sqrt (g11 * g22) = Real.sqrt g11 * Real.sqrt g22 :=
        Real.sqrt_mul (le_of_lt hg11) g22
      have hq_div : q = Real.sqrt g11 / Real.sqrt g22 :=
        Real.sqrt_div (le_of_lt hg11) g22
      have hsg1 : Real.sqrt g11 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg11)
      have hsg2 : Real.sqrt g22 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg22)
      have hsq1 : Real.sqrt g11 ^ 2 = g11 := Real.sq_sqrt (le_of_lt hg11)
      have hsq2 : Real.sqrt g22 ^ 2 = g22 := Real.sq_sqrt (le_of_lt hg22)
      rw [hprod, hq_div]
      field_simp [hsg1, hsg2]
      rw [hsq1, hsq2]
    rw [harg]
    exact hinv q hq_pos
  · intro x₁ x₂
    have hdir : ∀ a b : ℝ, a ≤ b →
        Real.log (aspectFromDiff b) - Real.log (aspectFromDiff a) ≤ (1 / 2 : ℝ) * (b - a) ∧
        0 ≤ Real.log (aspectFromDiff b) - Real.log (aspectFromDiff a) := by
      intro a b hab
      let qa := aspectFromDiff a
      let qb := aspectFromDiff b
      have hqa : 0 < qa := aspectFromDiff_pos a
      have hqb : 0 < qb := aspectFromDiff_pos b
      have ha_eq : qa - qa⁻¹ = a := aspectFromDiff_sub_inv a
      have hb_eq : qb - qb⁻¹ = b := aspectFromDiff_sub_inv b
      have hdiff : b - a = (qb - qa) * (1 + 1 / (qa * qb)) := by
        rw [← ha_eq, ← hb_eq]
        field_simp [ne_of_gt hqa, ne_of_gt hqb]
        ring
      have hqle : qa ≤ qb := by
        have hpos_fac : 0 < 1 + 1 / (qa * qb) := by positivity
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        rw [hdiff] at hba
        nlinarith
      let u := Real.sqrt (qb / qa)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hqb hqa)
      have hu_ge1 : 1 ≤ u := by
        dsimp [u]
        rw [Real.le_sqrt zero_le_one (le_of_lt (div_pos hqb hqa)), one_pow]
        exact (one_le_div hqa).mpr hqle
      have hu_sq : u ^ 2 = qb / qa := Real.sq_sqrt (le_of_lt (div_pos hqb hqa))
      have hlog : Real.log qb - Real.log qa = 2 * Real.log u := by
        rw [← Real.log_div (ne_of_gt hqb) (ne_of_gt hqa), ← hu_sq, Real.log_pow]
        norm_num
      have h2log : 2 * Real.log u ≤ u - u⁻¹ := two_log_le_sub_inv hu_ge1
      have hstep : u - u⁻¹ ≤ (1 / 2 : ℝ) * (b - a) := by
        let s := Real.sqrt (qa * qb)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hqa hqb)
        have hs_sq : s ^ 2 = qa * qb := Real.sq_sqrt (le_of_lt (mul_pos hqa hqb))
        have hus : (u - u⁻¹) * s = qb - qa := by
          have hprod : u * s = qb := by
            dsimp [u, s]
            rw [← Real.sqrt_mul (le_of_lt (div_pos hqb hqa))]
            have : (qb / qa) * (qa * qb) = qb ^ 2 := by
              field_simp [ne_of_gt hqa]
            rw [this, Real.sqrt_sq (le_of_lt hqb)]
          have hquot : s / u = qa := by
            have hu_ne : u ≠ 0 := ne_of_gt hu_pos
            apply (div_eq_iff hu_ne).mpr
            nlinarith [hs_sq, hprod]
          have hu_ne : u ≠ 0 := ne_of_gt hu_pos
          calc (u - u⁻¹) * s = u * s - s / u := by field_simp [hu_ne]
            _ = qb - qa := by rw [hprod, hquot]
        have hu_sub_nonneg : 0 ≤ u - u⁻¹ := by
          have hu_inv_le1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu_ge1
          linarith
        have hba_eq : (1 / 2 : ℝ) * (b - a) = (u - u⁻¹) * ((s ^ 2 + 1) / (2 * s)) := by
          rw [hdiff, ← hus, ← hs_sq]
          field_simp [ne_of_gt hs_pos]
        have hs_amgm : 1 ≤ (s ^ 2 + 1) / (2 * s) := by
          rw [one_le_div (by positivity)]
          nlinarith [sq_nonneg (s - 1)]
        rw [hba_eq]
        nlinarith
      refine ⟨by linarith, sub_nonneg.mpr (Real.log_le_log hqa hqle)⟩
    rcases le_total x₁ x₂ with h12 | h21
    · rcases hdir x₁ x₂ h12 with ⟨hle, hnonneg⟩
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hle
    · rcases hdir x₂ x₁ h21 with ⟨hle, hnonneg⟩
      have hneg : Real.log (aspectFromDiff x₂) - Real.log (aspectFromDiff x₁) =
          -(Real.log (aspectFromDiff x₁) - Real.log (aspectFromDiff x₂)) := by ring
      have hxneg : x₂ - x₁ = -(x₁ - x₂) := by ring
      rw [hneg, hxneg, abs_neg, abs_neg, abs_of_nonneg hnonneg,
          abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hle
  · intro g11 g12 g22 θ d1 d2 _ hdet hd1 hd2
    have h0 : |(0 : ℝ)| < 1 := by norm_num
    rw [driftedCrosstalkProbeZ_harmonic g11 g12 g22 θ 0 d1 d2 hdet h0 hd1 hd2]
    ring
  · intro g11 g12 g22 d01 d02 d91 d92 _ hdet hd01 hd02 hd91 hd92
    have h0 : |(0 : ℝ)| < 1 := by norm_num
    rw [driftedCrosstalkProbeZ_harmonic g11 g12 g22 (Real.pi / 2) 0 d91 d92 hdet h0 hd91 hd92,
        driftedCrosstalkProbeZ_harmonic g11 g12 g22 0 0 d01 d02 hdet h0 hd01 hd02]
    have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hpi]
    simp [Real.cos_pi, Real.sin_pi]
  · intro g11 g12 g22 ε da1 da2 db1 db2 dc1 dc2 hg11 hdet hε hda1 hda2 hdb1 hdb2 hdc1 hdc2
    rw [driftedCrosstalkProbeZ_harmonic g11 g12 g22 (Real.pi / 8) ε db1 db2 hdet hε hdb1 hdb2,
        driftedCrosstalkProbeZ_harmonic g11 g12 g22 0 ε da1 da2 hdet hε hda1 hda2,
        driftedCrosstalkProbeZ_harmonic g11 g12 g22 (Real.pi / 4) ε dc1 dc2 hdet hε hdc1 hdc2]
    have hpi4 : (2 : ℝ) * (Real.pi / 8) = Real.pi / 4 := by ring
    have hpi2 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
    have hzero : (2 : ℝ) * 0 = 0 := by ring
    rw [hpi4, hpi2, hzero, Real.cos_pi_div_four, Real.sin_pi_div_four,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hεne : 1 - ε ^ 2 ≠ 0 := by
      have hb := abs_lt.mp hε
      nlinarith
    have hdiv_sq2 : ∀ x : ℝ, x / Real.sqrt 2 = x * (Real.sqrt 2 / 2) := fun x => by
      rw [div_eq_iff hsq2_ne]
      calc x = x * 2 / 2 := by ring
        _ = x * (Real.sqrt 2 ^ 2) / 2 := by rw [hsq2]
        _ = x * (Real.sqrt 2 / 2) * Real.sqrt 2 := by ring
    constructor
    · rw [hdiv_sq2]
      field_simp [hεne]
      ring
    · have hg22 : 0 < g22 := by nlinarith [sq_nonneg g12]
      have htr_pos : g11 + g22 ≠ 0 := ne_of_gt (by linarith)
      have h1m_ne : 1 - Real.sqrt 2 ≠ 0 := by
        intro h1
        have : Real.sqrt 2 = 1 := by linarith
        nlinarith [hsq2]
      constructor
      · intro hzero_eq
        have hmul1 : (ε / (1 - ε ^ 2)) * (g11 + g22) = 0 := by
          rcases mul_eq_zero.mp hzero_eq with hleft | hright
          · rcases mul_eq_zero.mp hleft with h1 | h2'
            · exact False.elim (h1m_ne h1)
            · simp [h2']
          · exact False.elim (htr_pos hright)
        have hdiv0 : ε / (1 - ε ^ 2) = 0 :=
          (mul_eq_zero.mp hmul1).resolve_right htr_pos
        exact (div_eq_zero_iff.mp hdiv0).resolve_right hεne
      · intro hε0
        simp [hε0]

end ResearchProofs.Projects.VdfPaperI
