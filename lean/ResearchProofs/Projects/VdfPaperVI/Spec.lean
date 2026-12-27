import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ResearchProofs.Projects.VdfPaperVI

/-!
# Naturalistic Mathematics VI: Resistance, Information, and Holographic Geometry (`Spec.lean`, v3)

Formal specification for Pipeline 6 (`.LEAN`, `leanprover/lean4:v4.36.0`) covering the
core algebraic theorems of Volume VI (`G-VI.1`, `G-VI.2`, `G-VI.2b`, and `G-VI.4` of Route `R14`):

1. `vdf_VI_kron_dirichlet_relaxation_and_strict_star_deficit` (`Prop. VI.1`, `G-VI.1`, `NM6-001`):
   With unified undirected `(1 / 2)` edge-weight normalization across `dirichletEnergy`,
   `cutCapacity`, and `setCutWeight` (matching `GLOSSAR.md` and `starSpokeEnergy`), any symmetric
   non-negative conductance network `c(x,y) = c(y,x) ≥ 0` satisfies:
   - exact boundary Dirichlet-to-Neumann / Kron quadratic-form identity
     `kronBoundaryFlux c Bnd u_* = dirichletEnergy c u_*` and Pythagorean minimization for any
     interior-Kirchhoff-harmonic extension `u_*`,
   - explicit graph-bound Schur-complement chain (`graphLapBB`, `graphLapBI`, `graphLapIB`,
     `graphLapII`, `graphKronLaplacian`, `graphHarmonicExt`): whenever the interior graph-Laplacian
     block `graphLapII c Bnd` of `(V, c, Bnd)` is invertible (`L_II_inv * graphLapII = 1` and
     `graphLapII * L_II_inv = 1`), for every boundary region `A ⊆ Bnd` with boundary indicator
     `b_A`, the explicitly constructed extension `u_* = graphHarmonicExt c Bnd A L_II_inv` satisfies
     `u_*|_{Bnd} = 1_A`, interior Kirchhoff harmonicity on `V \ Bnd`, and the full chain on the
     same graph `(V, c, Bnd, A)`:
     `b_Aᵀ L_Kron(c, Bnd) b_A = kronBoundaryFlux c Bnd u_* = dirichletEnergy c u_* =
     min_{u|_{Bnd} = 1_A} dirichletEnergy c u ≤ setCutWeight c W` (for all `W ∈ validCuts Bnd A`),
     hence `b_Aᵀ L_Kron(c, Bnd) b_A ≤ minCutWeight c Bnd A`,
   paired with the exact `m`-star harmonic solution (`u₀ = k / m`), strict deficit
   `k(m - k)/m < min(k, m - k)` (`m ≥ 3`, `1 ≤ k ≤ m - 1`), and universal `1/2` lower ratio bound.
2. `vdf_VI_four_region_cut_uncrossing_and_mmi_nonpositivity` (`Prop. VI.2`, `G-VI.2`, `NM6-002`):
   Four-way Boolean union-uncrossing contraction (`U_A = (X \ Y) ∩ Z`, `U_B = (X ∩ Y) \ Z`,
   `U_C = (Y ∩ Z) \ X`, `U_ABC = X ∪ Y ∪ Z`), exact boundary separation preservation for
   pairwise disjoint boundary regions `A, B, C ⊆ Bnd`, graph-wide cut-weight uncrossing
   inequality, universal non-positivity of the graph-theoretic min-cut tripartite mutual
   information `I₃^cut(A : B : C) ≤ 0` (`minCutWeight`), exact two-way equality characterization
   `I₃^cut(A : B : C) = 0` for minimizing pairwise cuts `(X, Y, Z)` (uncrossed cuts remain
   minimizing and zero positive-weight edges undergo strict Boolean contraction), and strict
   single-edge contraction witness.
3. `vdf_VI_ame43_latin_square_bijection_and_dynamic_admittance_separation` (`Prop. VI.3` & `VI.4`,
   `G-VI.2b` / `NM6-002b` & `G-VI.4` / `NM6-004`):
   Bijectivity of all `12` ordered two-party marginal projections of the discrete 4-qutrit
   `AME(4, 3)` orthogonal Latin-square tensor `(i, j) ↦ (i, j, i + j, i + 2j)` over `ZMod 3 × ZMod 3`
   (`NM6-002b`, combinatorial 2-marginal core for the finite stabilizer witness on `K_{1,4}`;
   symplectic Gaussian oscillator entropy `NM6-003` and von Neumann partial-trace formulas are
   treated separately in the manuscript), paired with explicit `3 × 3` dynamic `Y`-star and static
   `Δ`-triangle boundary admittance matrices `starBoundaryAdmittance` (`Y_Y(s)`) and
   `deltaBoundaryAdmittance` (`Y_Δ`), proving zero-sum conservation `∑_j (Y_Δ)_{ij} = 0`, exact
   static `Y`–`Δ` indistinguishability `Y_Y(0) = Y_Δ`, exact network bridge `Y_Y(s) - Y_Δ = D(s)`
   (`starDynamicShift`), and unique two-frequency inversion of asymmetric `(c₀, c₁, c₂, C₀)`.
-/

/-- Undirected quadratic Dirichlet energy `(1/2) ∑_{x,y} c(x,y) (u(x) - u(y))²` on a finite
vertex set `V` (`Prop. VI.1`, `NM6-001`, normalized so each undirected edge `{x, y}` with
`c(x, y) = c(y, x)` is counted once, matching `GLOSSAR.md` and `starSpokeEnergy`). -/
noncomputable def dirichletEnergy {V : Type*} [Fintype V] (c : V → V → ℝ) (u : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * (u x - u y) ^ 2

/-- Undirected combinatorial `ℓ₁` cut capacity `(1/2) ∑_{x,y} c(x,y) |w(x) - w(y)|` on `V`
(`Prop. VI.1`, `GLOSSAR.md`). -/
noncomputable def cutCapacity {V : Type*} [Fintype V] (c : V → V → ℝ) (w : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, c x y * |w x - w y|

/-- Boundary Dirichlet-to-Neumann / Kron quadratic flux `∑_{b ∈ Bnd} u(b) (L_G u)(b) =
∑_{b ∈ Bnd} u(b) ∑_{y ∈ V} c(b, y) (u(b) - u(y))`, which equals `bᵀ L_Kron b` whenever `u` is
Kirchhoff-harmonic on `V \ Bnd` (`Prop. VI.1`, `AQ-VI-01`). -/
def kronBoundaryFlux {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) (u : V → ℝ) : ℝ :=
  ∑ b ∈ Bnd, u b * (∑ y : V, c b y * (u b - u y))

/-- Explicit block Schur-complement Kron Laplacian `L_Kron = L_BB - L_BI L_II⁻¹ L_IB` associated with
boundary block `L_BB`, coupling blocks `L_BI, L_IB`, and interior inverse `L_II_inv` (`Prop. VI.1`,
`AQ-VI-01`). -/
def schurKronLaplacian {B I : Type*} [Fintype B] [Fintype I]
    (L_BB : Matrix B B ℝ) (L_BI : Matrix B I ℝ)
    (L_II_inv : Matrix I I ℝ) (L_IB : Matrix I B ℝ) : Matrix B B ℝ :=
  L_BB - L_BI * L_II_inv * L_IB

/-- Graph-Laplacian boundary-boundary block `(L_G)_{BB}` induced by conductance matrix `c` and
boundary `Bnd` (`Prop. VI.1`, `AQ-VI-01`). -/
def graphLapBB {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∈ Bnd} {x : V // x ∈ Bnd} ℝ :=
  Matrix.of fun b₁ b₂ =>
    (if b₁ = b₂ then ∑ y : V, c b₁.1 y else 0) - c b₁.1 b₂.1

/-- Graph-Laplacian boundary-interior coupling block `(L_G)_{BI}` induced by `c` and `Bnd`. -/
def graphLapBI {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∈ Bnd} {x : V // x ∉ Bnd} ℝ :=
  Matrix.of fun b j => -c b.1 j.1

/-- Graph-Laplacian interior-boundary coupling block `(L_G)_{IB}` induced by `c` and `Bnd`. -/
def graphLapIB {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∉ Bnd} {x : V // x ∈ Bnd} ℝ :=
  Matrix.of fun i b => -c i.1 b.1

/-- Graph-Laplacian interior-interior block `(L_G)_{II}` induced by `c` and `Bnd`. -/
def graphLapII {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V) :
    Matrix {x : V // x ∉ Bnd} {x : V // x ∉ Bnd} ℝ :=
  Matrix.of fun i₁ i₂ =>
    (if i₁ = i₂ then ∑ y : V, c i₁.1 y else 0) - c i₁.1 i₂.1

/-- Graph-bound Kron boundary Laplacian `L_Kron(c, Bnd) = L_BB - L_BI L_II⁻¹ L_IB` built directly
from the Laplacian blocks of `(V, c, Bnd)` (`Prop. VI.1`, `AQ-VI-01`). -/
def graphKronLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd : Finset V)
    (L_II_inv : Matrix {x : V // x ∉ Bnd} {x : V // x ∉ Bnd} ℝ) :
    Matrix {x : V // x ∈ Bnd} {x : V // x ∈ Bnd} ℝ :=
  schurKronLaplacian (graphLapBB c Bnd) (graphLapBI c Bnd) L_II_inv (graphLapIB c Bnd)

/-- Constructive interior-Kirchhoff-harmonic extension `u_* : V → ℝ` of boundary indicator `1_A`
on `(V, c, Bnd)` given an inverse `L_II_inv` of `graphLapII c Bnd` (`Prop. VI.1`, `AQ-VI-01`). -/
def graphHarmonicExt {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd A : Finset V)
    (L_II_inv : Matrix {x : V // x ∉ Bnd} {x : V // x ∉ Bnd} ℝ) (x : V) : ℝ :=
  if hx : x ∈ Bnd then
    if x ∈ A then 1 else 0
  else
    (-((L_II_inv * graphLapIB c Bnd).mulVec
      (fun b : {y : V // y ∈ Bnd} => if b.1 ∈ A then (1 : ℝ) else 0))) ⟨x, hx⟩

/-- Spoke Dirichlet energy `k (1 - u₀)² + (m - k) u₀²` of the unit-conductance `m`-leaf star
`K_{1,m}` with `k` boundary leaves held at `1` and `m - k` leaves held at `0` (`Prop. VI.1`). -/
def starSpokeEnergy (m k : ℕ) (u₀ : ℝ) : ℝ :=
  (k : ℝ) * (1 - u₀) ^ 2 + ((m - k : ℕ) : ℝ) * u₀ ^ 2

/-- Real `{0, 1}` Boolean edge-crossing indicator (`0` if `a = b`, `1` if `a ≠ b`). -/
def bDist (a b : Bool) : ℝ :=
  if a = b then 0 else 1

/-- Undirected graph cut weight `(1/2) ∑_{u,v} c(u,v) [1_{u ∈ W} ≠ 1_{v ∈ W}]` of a vertex subset
`W : Finset V` (`Prop. VI.2`, `NM6-002`, matching `dirichletEnergy` and `cutCapacity`). -/
noncomputable def setCutWeight {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (W : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, c u v * bDist (decide (u ∈ W)) (decide (v ∈ W))

/-- Finite family of all bulk vertex cuts `W ⊆ V` inducing boundary trace `W ∩ Bnd = R`
(`Prop. VI.2`). Nonempty whenever `R ⊆ Bnd` since `R ∩ Bnd = R`. -/
def validCuts {V : Type*} [Fintype V] [DecidableEq V]
    (Bnd R : Finset V) : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (fun W => W ∩ Bnd = R)

/-- Exact discrete Ryu–Takayanagi min-cut weight `S_cut^G(R) = min { setCutWeight c W : W ∩ Bnd = R }`
for a boundary region `R ⊆ Bnd` (`Prop. VI.2`, `GLOSSAR.md`). -/
noncomputable def minCutWeight {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd R : Finset V) : ℝ :=
  if h : (validCuts Bnd R).Nonempty then
    (validCuts Bnd R).inf' h (setCutWeight c)
  else
    0

/-- Four uncrossed cut sets `(U_A, U_B, U_C, U_ABC)` constructed from `(X, Y, Z) =
(W_AB, W_BC, W_CA)` via `U_ABC = X ∪ Y ∪ Z` (`Bao et al. 2015`, `Prop. VI.2`). -/
def uncrossSetA {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  (X \ Y) ∩ Z

def uncrossSetB {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  (X ∩ Y) \ Z

def uncrossSetC {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  (Y ∩ Z) \ X

def uncrossSetABC {V : Type*} [DecidableEq V] (X Y Z : Finset V) : Finset V :=
  X ∪ Y ∪ Z

/-- Pairwise edge contraction defect `d_in(u,v) - d_out(u,v) ≥ 0` of the 4-way Boolean uncrossing
map at an ordered vertex pair `(u, v)` (`Prop. VI.2`, `NM6-002`). -/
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

/-- Graph-theoretic min-cut tripartite mutual information
`I₃^cut(A : B : C) = S_cut(A) + S_cut(B) + S_cut(C) - S_cut(A∪B) - S_cut(C∪A) - S_cut(B∪C) +
S_cut(A∪B∪C)` (`Prop. VI.2`, `GLOSSAR.md`). -/
noncomputable def cutTripartiteInfo {V : Type*} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (Bnd A B C : Finset V) : ℝ :=
  minCutWeight c Bnd A + minCutWeight c Bnd B + minCutWeight c Bnd C -
    minCutWeight c Bnd (A ∪ B) - minCutWeight c Bnd (C ∪ A) -
    minCutWeight c Bnd (B ∪ C) + minCutWeight c Bnd (A ∪ B ∪ C)

/-- Four-qutrit orthogonal Latin-square `AME(4, 3)` coordinate map `(i, j) ↦ (i, j, i+j, i+2j)`
over `ZMod 3` (`Prop. VI.3`, `NM6-002b`). -/
def ame43Tuple (p : ZMod 3 × ZMod 3) : Fin 4 → ZMod 3 :=
  ![p.1, p.2, p.1 + p.2, p.1 + 2 * p.2]

/-- Dynamic `3 × 3` Kron boundary admittance matrix `Y_Y(s)_{ij} = c_i δ_{ij} - c_i c_j / (Σ + C₀ s)`
of an asymmetric 3-spoke `Y`-star with spoke conductances `c : Fin 3 → ℝ` and interior hub shunt
capacitance `C₀` (`Prop. VI.4`, `NM6-004`). -/
noncomputable def starBoundaryAdmittance (c : Fin 3 → ℝ) (C₀ s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let sig := c 0 + c 1 + c 2
  Matrix.of fun i j =>
    (if i = j then c i else 0) - (c i * c j) / (sig + C₀ * s)

/-- Static `3 × 3` boundary Laplacian admittance matrix `Y_Δ_{ij} = c_i δ_{ij} - c_i c_j / Σ` of
the Kron-equivalent `Δ`-triangle with edge conductances `c_{ij}^Δ = c_i c_j / Σ` (`Prop. VI.4`). -/
noncomputable def deltaBoundaryAdmittance (c : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let sig := c 0 + c 1 + c 2
  Matrix.of fun i j =>
    (if i = j then c i else 0) - (c i * c j) / sig

/-- Dynamic minus static boundary admittance shift `D(s)_{ij} =
(C₀ s / (Σ (Σ + C₀ s))) c_i c_j` (`Prop. VI.4`, `NM6-004`). -/
noncomputable def starDynamicShift (c : Fin 3 → ℝ) (C₀ s : ℝ) (i j : Fin 3) : ℝ :=
  let sig := c 0 + c 1 + c 2
  (C₀ * s) / (sig * (sig + C₀ * s)) * (c i * c j)

/-- **Theorem VI.1 (`Prop. VI.1` / `G-VI.1`, `NM6-001`):**
(a) Kirchhoff–Kron harmonic extension, Pythagorean minimization & universal cut relaxation:
for any finite network with symmetric non-negative conductances `c(x,y) = c(y,x) ≥ 0`, `{0, 1}`
cut assignment `w`, and interior-Kirchhoff-harmonic extension `u_*` (`u_*|_{Bnd} = w|_{Bnd}`,
`∑_y c(x,y)(u_*(x) - u_*(y)) = 0` for `x ∉ Bnd`), `kronBoundaryFlux c Bnd u_* = dirichletEnergy c u_*`,
every boundary-compatible `u` satisfies `dirichletEnergy c u = dirichletEnergy c u_* +
dirichletEnergy c (fun x => u x - u_* x)` (hence `dirichletEnergy c u_* ≤ dirichletEnergy c u`),
`dirichletEnergy c w = cutCapacity c w`, and `kronBoundaryFlux c Bnd u_* ≤ cutCapacity c w`.
(b) Exact `m`-star harmonic deficit: for `m ≥ 3` and `1 ≤ k ≤ m - 1`, `u₀ = k / m` satisfies the
interior Kirchhoff equation `k (u₀ - 1) + (m - k) u₀ = 0`, `starSpokeEnergy m k u₀ = k(m-k)/m +
m(u₀ - k/m)²`, `k(m-k)/m < min(k, m-k)`, and `1/2 ≤ (k(m-k)/m) / min(k, m-k)`. -/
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
  sorry

/-- **Theorem VI.2 (`Prop. VI.2` / `G-VI.2`, `NM6-002` — Cut Uncrossing, MMI `I₃ ≤ 0` & `I₃ = 0`):**
(a) Boundary validity & graph-wide uncrossing for `(U_A, U_B, U_C, U_ABC)`.
(b) Universal non-positivity `cutTripartiteInfo c Bnd A B C ≤ 0` on every finite non-negatively
weighted graph with pairwise disjoint boundary regions `A, B, C ⊆ Bnd`.
(c) Exact saturation characterization `cutTripartiteInfo c Bnd A B C = 0`: given minimizing
pairwise cuts `(X, Y, Z)` for `(A ∪ B, B ∪ C, C ∪ A)`, `I₃^cut(A : B : C) = 0` holds if and only
if all four uncrossed cuts `(U_A, U_B, U_C, U_ABC)` achieve `minCutWeight` AND every positive-weight
ordered pair `0 < c(u, v)` has zero Boolean contraction defect `edgeUncrossDefect X Y Z u v = 0`.
(d) Strict single-edge contraction witness on `(true, false, false)` vs. `(false, true, false)`. -/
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
  sorry

/-- **Theorem VI.3 (`Prop. VI.3` & `VI.4` / `G-VI.2b` `NM6-002b` & `G-VI.4` `NM6-004`):**
(a) `AME(4, 3)` 2-marginal bijectivity (`NM6-002b`): for every distinct pair of leaves `α ≠ β` in
`Fin 4`, `(i, j) ↦ (ame43Tuple (i, j) α, ame43Tuple (i, j) β)` is a bijection on `ZMod 3 × ZMod 3`.
(b) Explicit `Y`–`Δ` boundary-admittance network bridge & two-frequency parameter inversion
(`NM6-004`): for arbitrary `c₀, c₁, c₂ > 0` and `C₀ > 0`, `deltaBoundaryAdmittance c` has zero row
sums, `starBoundaryAdmittance c C₀ 0 = deltaBoundaryAdmittance c` (exact static `Y`–`Δ`
indistinguishability), `starBoundaryAdmittance c C₀ s i j - deltaBoundaryAdmittance c i j =
starDynamicShift c C₀ s i j` for every `s` with `Σ + C₀ s ≠ 0` (in particular all `s ≥ 0`),
`starDynamicShift c C₀ s i j > 0` for all `s > 0`, and the trace ratio `r = tr D(1) / tr D(2)`
uniquely recovers `τ = C₀ / Σ = (2 r - 1) / (2 - 2 r)`, every `c_i`, and `C₀ = τ Σ`. -/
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
  sorry

end ResearchProofs.Projects.VdfPaperVI
