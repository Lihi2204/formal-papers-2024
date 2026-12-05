module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kucherova, Gbocho M. Terasaki, Selma
   Strango, Maxime Theillard, "Least SQuares Discretizations (LSQD): a robust and versatile
   meshless paradigm for solving elliptic PDEs", arXiv:2406.13872,
   https://arxiv.org/abs/2406.13872. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Neighborhood Construction, Grid Refinement, and Level-Set Bisection in LSQD

This module formalizes the neighborhood sizing, connectivity, recursive 1D midpoint grid
refinement, and level-set boundary bisection results from Kucherova, Terasaki, Strango, and
Theillard, *Least SQuares Discretizations (LSQD): a robust and versatile meshless paradigm for
solving elliptic PDEs* (`arXiv:2406.13872`).

## Main declarations

- `neighborhoodEqCount`, `neighborhoodEqCount_eq`, `neighborhoodEqCount_int`,
  `neighborhoodEqCount_mono_left`, `neighborhoodEqCount_mono_right`: equation count
  $\eta + (\eta - 1) + d(\eta - 1) = \eta(d + 2) - d - 1$ for a $d$-dimensional neighborhood of
  cardinality $\eta$ and its monotonicity properties.
- `minNeighbors1D`, `le_minNeighbors1D`, `minNeighbors1D_eqCount`: 1D neighborhood cardinality
  $\max(3, P + 1)$ and verification of the system-size bound $P + 1 \le 3\eta - 2$.
- `quadBasisCount`, `quadBasisCount_le_neighborhoodEqCount_iff`, `quadBasisCount_seven`,
  `quadBasisCount_seven_le_iff`, `quadBasisCount_seven_not_le_nine`,
  `not_quadBasisCount_seven_ineq_nine`: 2D polynomial basis count $(P+1)(P+2)/2$, equivalence
  with $(P+1)(P+2) + 6 \le 8\eta$, and the sharp bound $\eta \ge 10$ for degree $P = 7$.
- `neighborhoodAdjMatrix`, `IsStronglyConnectedGraph`, `c4Adj`, `c4Adj_irrefl`, `c4Adj_symm`,
  `isStronglyConnectedGraph_c4Adj`, `not_isUnit_neighborhoodAdjMatrix_c4Adj`,
- `exists_stronglyConnected_not_isUnit_adjMatrix`,
  `exists_loopless_stronglyConnected_not_isUnit_adjMatrix`,
  `exists_one_node_loopless_stronglyConnected_not_isUnit_adjMatrix`,
  `exists_isUnit_not_stronglyConnected_adjMatrix`: explicit counterexamples separating strong
  connectivity (irreducibility) of the neighborhood graph from invertibility of its adjacency
  matrix.
- `midpointStep`, `midpointIter`, `midpointIter_zero_node`, `midpointIter_end_node`,
  `strictMono_midpointStep`, `strictMono_midpointIter`, `maxGridSpacing`, `le_maxGridSpacing`,
  `maxGridSpacing_le`, `maxGridSpacing_midpointStep`, `maxGridSpacing_midpointIter`,
  `tendsto_maxGridSpacing_midpointIter`: recursive 1D midpoint refinement, strict monotonicity
  preservation, halving of maximum grid spacing, and convergence to $0$.
- `exists_levelSet_root_on_segment`, `bisectStep`, `bisectIter`, `bisectIter_mem_Icc`,
  `bisectIter_invariant`, `bisectIter_sub`, `bisectIter_mono_left`, `bisectIter_anti_right`,
  `tendsto_bisectIter_root`, `tendsto_bisectIter_segment_root`: intermediate-value existence and
  bisection convergence at rate $(1/2)^k$ for level-set boundary evaluation points on segments in
  $\mathbb{R}^d$.

## Source correspondence

- Section 2.2.2, condition (ii) (`cond:connectivity`): `neighborhoodAdjMatrix`,
  `IsStronglyConnectedGraph`, `exists_stronglyConnected_not_isUnit_adjMatrix`,
  `exists_loopless_stronglyConnected_not_isUnit_adjMatrix`,
  `exists_one_node_loopless_stronglyConnected_not_isUnit_adjMatrix`,
  `exists_isUnit_not_stronglyConnected_adjMatrix`.
- Section 2.3: `minNeighbors1D`, `le_minNeighbors1D`, `minNeighbors1D_eqCount`, `midpointStep`,
  `midpointIter`, `strictMono_midpointIter`, `maxGridSpacing`, `maxGridSpacing_midpointIter`,
  `tendsto_maxGridSpacing_midpointIter`.
- Section 3, eq. (13) (`eq:ngbcondition`): `neighborhoodEqCount`, `neighborhoodEqCount_eq`,
  `neighborhoodEqCount_int`.
- Section 3.1, eq. (17) (`eq:ineqbeta`): `quadBasisCount`,
  `quadBasisCount_le_neighborhoodEqCount_iff`, `quadBasisCount_seven_le_iff`.
- Section 3.3: `exists_levelSet_root_on_segment`, `bisectStep`, `bisectIter`,
  `tendsto_bisectIter_root`, `tendsto_bisectIter_segment_root`.

## Formalization notes

1. **Section 3.1 (2D neighborhood cardinality for $P = 7$)**: For polynomial degree $P = 7$, the
   2D basis count is $Q = (7 + 1)(7 + 2)/2 = 36$, and inequality (17) gives
   $\eta \ge ((7 + 1)(7 + 2) + 6)/8 = 78/8 = 9.75$. Because $\eta \in \mathbb{N}$ is an integer,
   this requires $\eta \ge 10$ (yielding $4 \cdot 10 - 3 = 37 \ge 36$ equations), rather than
   $\eta \ge 9$ as stated in Section 3.1 (which yields only $4 \cdot 9 - 3 = 33 < 36$ equations,
   and $8 \cdot 9 = 72 < 78$). Formalized in `quadBasisCount_seven_le_iff`,
   `quadBasisCount_seven_not_le_nine`, and `not_quadBasisCount_seven_ineq_nine`.
2. **Section 2.2.2, condition (ii) (adjacency invertibility vs. graph irreducibility)**:
   Condition (ii) states that the neighbors' adjacency matrix must be invertible, equating this
   with irreducibility (strong connectivity) of the neighborhood graph. In general, strong
   connectivity does not imply adjacency invertibility (witnessed by the 1-node loopless graph in
   `exists_one_node_loopless_stronglyConnected_not_isUnit_adjMatrix`, the complete 3-node graph
   with self-loops in `exists_stronglyConnected_not_isUnit_adjMatrix`, and the loopless undirected
   4-cycle in `exists_loopless_stronglyConnected_not_isUnit_adjMatrix`), nor does adjacency
   invertibility imply strong connectivity (witnessed by the 2-node self-loop graph in
   `exists_isUnit_not_stronglyConnected_adjMatrix`).
-/

@[expose] public section

namespace Papers.arxiv_2406_13872

/-! ### 1. $d$-Dimensional Equation Count and System-Size Condition -/

/-- Number of local linear equations generated by a neighborhood of `η` points (including the
center node) in dimension `d`: `η` PDE evaluations, `η - 1` value continuity equations, and
`d * (η - 1)` first-order partial derivative continuity equations. -/
def neighborhoodEqCount (d η : ℕ) : ℕ :=
  η + (η - 1) + d * (η - 1)

@[simp]
theorem neighborhoodEqCount_def (d η : ℕ) :
    neighborhoodEqCount d η = η + (η - 1) + d * (η - 1) :=
  rfl

/-- Closed-form identity for the neighborhood equation count when `1 ≤ η`. -/
theorem neighborhoodEqCount_eq (d η : ℕ) (hη : 1 ≤ η) :
    neighborhoodEqCount d η = η * (d + 2) - d - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hη
  simp only [neighborhoodEqCount, Nat.add_sub_cancel]
  have h1 : (k + 1) + k + d * k + d + 1 = (k + 1) * (d + 2) := by ring
  omega

/-- Integer-valued closed-form identity for the neighborhood equation count when `1 ≤ η`. -/
theorem neighborhoodEqCount_int (d η : ℕ) (hη : 1 ≤ η) :
    (neighborhoodEqCount d η : ℤ) = (η : ℤ) * ((d : ℤ) + 2) - (d : ℤ) - 1 := by
  rw [neighborhoodEqCount]
  zify [hη]
  ring

/-- Monotonicity of `neighborhoodEqCount` in the ambient dimension `d`. -/
theorem neighborhoodEqCount_mono_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (η : ℕ) :
    neighborhoodEqCount d₁ η ≤ neighborhoodEqCount d₂ η := by
  simp only [neighborhoodEqCount]
  exact add_le_add_right (Nat.mul_le_mul_right (η - 1) hd) _

/-- Monotonicity of `neighborhoodEqCount` in the neighborhood cardinality `η`. -/
theorem neighborhoodEqCount_mono_right (d : ℕ) {η₁ η₂ : ℕ} (hη : η₁ ≤ η₂) :
    neighborhoodEqCount d η₁ ≤ neighborhoodEqCount d η₂ := by
  simp only [neighborhoodEqCount]
  have hsub : η₁ - 1 ≤ η₂ - 1 := Nat.sub_le_sub_right hη 1
  exact add_le_add (add_le_add hη hsub) (Nat.mul_le_mul_left d hsub)

/-- Minimum neighborhood cardinality `max 3 (P + 1)` used in the 1D discretization for polynomial
degree `P`. -/
def minNeighbors1D (P : ℕ) : ℕ :=
  max 3 (P + 1)

@[simp]
theorem minNeighbors1D_def (P : ℕ) : minNeighbors1D P = max 3 (P + 1) :=
  rfl

/-- The 1D neighborhood size `minNeighbors1D P` contains at least `P + 1` nodes. -/
theorem le_minNeighbors1D (P : ℕ) : P + 1 ≤ minNeighbors1D P :=
  le_max_right 3 (P + 1)

/-- In 1D, `minNeighbors1D P` yields at least `P + 1` equations, satisfying the system-size
condition for a degree-`P` polynomial basis. -/
theorem minNeighbors1D_eqCount (P : ℕ) :
    P + 1 ≤ neighborhoodEqCount 1 (minNeighbors1D P) := by
  rw [neighborhoodEqCount, minNeighbors1D]
  omega

/-- Number of bivariate polynomial basis functions of total degree at most `P` in 2D. -/
def quadBasisCount (P : ℕ) : ℕ :=
  (P + 1) * (P + 2) / 2

@[simp]
theorem quadBasisCount_def (P : ℕ) : quadBasisCount P = (P + 1) * (P + 2) / 2 :=
  rfl

private theorem two_mul_quadBasisCount (P : ℕ) :
    2 * quadBasisCount P = (P + 1) * (P + 2) := by
  rw [quadBasisCount]
  rcases Nat.mod_two_eq_zero_or_one P with hP | hP
  · have hdvd : 2 ∣ (P + 1) * (P + 2) := by
      refine dvd_mul_of_dvd_right ⟨P / 2 + 1, ?_⟩ (P + 1)
      omega
    exact Nat.mul_div_cancel' hdvd
  · have hdvd : 2 ∣ (P + 1) * (P + 2) := by
      refine dvd_mul_of_dvd_left ⟨P / 2 + 1, ?_⟩ (P + 2)
      omega
    exact Nat.mul_div_cancel' hdvd

/-- Equivalence between the 2D system-size condition `quadBasisCount P ≤ neighborhoodEqCount 2 η`
and the cleared-denominator inequality `(P + 1) * (P + 2) + 6 ≤ 8 * η` for `1 ≤ η`. -/
theorem quadBasisCount_le_neighborhoodEqCount_iff (P η : ℕ) (hη : 1 ≤ η) :
    quadBasisCount P ≤ neighborhoodEqCount 2 η ↔ (P + 1) * (P + 2) + 6 ≤ 8 * η := by
  have h2 := two_mul_quadBasisCount P
  have heq : neighborhoodEqCount 2 η = 4 * η - 3 := by
    rw [neighborhoodEqCount]
    omega
  rw [heq]
  omega

/-- For degree `P = 7`, the 2D polynomial basis has `36` elements. -/
theorem quadBasisCount_seven : quadBasisCount 7 = 36 := by
  norm_num [quadBasisCount]

/-- Sharp integer neighborhood size condition for degree `P = 7` in 2D: `η ≥ 10`. -/
theorem quadBasisCount_seven_le_iff (η : ℕ) (hη : 1 ≤ η) :
    quadBasisCount 7 ≤ neighborhoodEqCount 2 η ↔ 10 ≤ η := by
  rw [quadBasisCount_le_neighborhoodEqCount_iff 7 η hη]
  omega

/-- Nine neighbors in 2D yield only `33` equations, which is fewer than the `36` basis functions
for degree `P = 7`. -/
theorem quadBasisCount_seven_not_le_nine :
    ¬ (quadBasisCount 7 ≤ neighborhoodEqCount 2 9) := by
  norm_num [quadBasisCount, neighborhoodEqCount]

/-- Nine neighbors fail the cleared-denominator inequality `(7 + 1) * (7 + 2) + 6 ≤ 8 * η`. -/
theorem not_quadBasisCount_seven_ineq_nine :
    ¬ ((7 + 1) * (7 + 2) + 6 ≤ 8 * 9) := by
  omega

/-! ### 2. Neighborhood Graph Connectivity vs. Adjacency Invertibility -/

/-- Real `{0, 1}`-valued adjacency matrix of a directed neighborhood relation `adj`. -/
def neighborhoodAdjMatrix {N : ℕ} (adj : Fin N → Fin N → Bool) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if adj i j then 1 else 0

@[simp, grind =]
theorem neighborhoodAdjMatrix_apply {N : ℕ} (adj : Fin N → Fin N → Bool) (i j : Fin N) :
    neighborhoodAdjMatrix adj i j = if adj i j then 1 else 0 :=
  rfl

/-- Strong connectivity (irreducibility) of the directed neighborhood graph: every node `i` can
reach every node `j` along a directed path of zero or more edges. -/
def IsStronglyConnectedGraph {N : ℕ} (adj : Fin N → Fin N → Bool) : Prop :=
  ∀ i j : Fin N, Relation.ReflTransGen (fun u v ↦ adj u v = true) i j

/-- Unfolding lemma for `IsStronglyConnectedGraph`. -/
theorem isStronglyConnectedGraph_iff {N : ℕ} (adj : Fin N → Fin N → Bool) :
    IsStronglyConnectedGraph adj ↔
      ∀ i j : Fin N, Relation.ReflTransGen (fun u v ↦ adj u v = true) i j :=
  Iff.rfl

private theorem not_isUnit_of_mulVec_eq_zero {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → ℝ}
    (hMv : Matrix.mulVec M v = 0) (hv : v ≠ 0) : ¬ IsUnit M := by
  rintro ⟨u, rfl⟩
  have h1 : Matrix.mulVec (↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ)
      (Matrix.mulVec (↑u : Matrix (Fin N) (Fin N) ℝ) v) = 0 := by
    rw [hMv, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h1
  exact hv h1

/-- Loopless undirected 4-cycle adjacency relation on `Fin 4`. -/
def c4Adj (i j : Fin 4) : Bool :=
  decide (j = i + 1 ∨ i = j + 1)

/-- The 4-cycle graph `c4Adj` has no self-loops. -/
theorem c4Adj_irrefl (i : Fin 4) : c4Adj i i = false := by
  fin_cases i <;> decide

/-- The 4-cycle graph `c4Adj` is symmetric. -/
theorem c4Adj_symm (i j : Fin 4) : c4Adj i j = c4Adj j i := by
  fin_cases i <;> fin_cases j <;> decide

/-- The 4-cycle graph `c4Adj` is strongly connected. -/
theorem isStronglyConnectedGraph_c4Adj : IsStronglyConnectedGraph c4Adj := by
  have hstep : ∀ u : Fin 4, Relation.ReflTransGen (fun a b ↦ c4Adj a b = true) u (u + 1) := by
    intro u
    exact Relation.ReflTransGen.single (by fin_cases u <;> decide)
  intro i j
  have h01 := hstep 0
  have h12 := hstep 1
  have h23 := hstep 2
  have h30 := hstep 3
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact h01
  · exact h01.trans h12
  · exact h01.trans (h12.trans h23)
  · exact h12.trans (h23.trans h30)
  · exact Relation.ReflTransGen.refl
  · exact h12
  · exact h12.trans h23
  · exact h23.trans h30
  · exact h23.trans (h30.trans h01)
  · exact Relation.ReflTransGen.refl
  · exact h23
  · exact h30
  · exact h30.trans h01
  · exact h30.trans (h01.trans h12)
  · exact Relation.ReflTransGen.refl

/-- The adjacency matrix of the 4-cycle `c4Adj` is singular (not a unit). -/
theorem not_isUnit_neighborhoodAdjMatrix_c4Adj :
    ¬ IsUnit (neighborhoodAdjMatrix c4Adj) := by
  let v : Fin 4 → ℝ := ![1, 0, -1, 0]
  refine not_isUnit_of_mulVec_eq_zero (v := v) ?_ ?_
  · ext i
    fin_cases i <;>
      simp [neighborhoodAdjMatrix, c4Adj, Matrix.mulVec, dotProduct, Fin.sum_univ_four, v]
  · intro hv
    have h0 := congr_fun hv 0
    norm_num [v] at h0

/-- A 1-node loopless neighborhood graph (`K₁`) is strongly connected via zero-step paths,
while its `1 × 1` zero adjacency matrix is not invertible. -/
theorem exists_one_node_loopless_stronglyConnected_not_isUnit_adjMatrix :
    ∃ adj : Fin 1 → Fin 1 → Bool,
      (∀ i, adj i i = false) ∧
        IsStronglyConnectedGraph adj ∧ ¬ IsUnit (neighborhoodAdjMatrix adj) := by
  refine ⟨fun _ _ ↦ false, fun _ ↦ rfl, fun i j ↦ ?_, ?_⟩
  · fin_cases i
    fin_cases j
    exact Relation.ReflTransGen.refl
  · refine not_isUnit_of_mulVec_eq_zero (v := ![1]) ?_ ?_
    · ext i
      fin_cases i
      simp [neighborhoodAdjMatrix]
    · intro hv
      have h0 := congr_fun hv 0
      norm_num at h0

/-- There exists a strongly connected 3-node graph (complete graph with self-loops) whose
adjacency matrix is not invertible. -/
theorem exists_stronglyConnected_not_isUnit_adjMatrix :
    ∃ adj : Fin 3 → Fin 3 → Bool,
      IsStronglyConnectedGraph adj ∧ ¬ IsUnit (neighborhoodAdjMatrix adj) := by
  refine ⟨fun _ _ ↦ true, fun i j ↦ Relation.ReflTransGen.single rfl, ?_⟩
  let v : Fin 3 → ℝ := ![1, -1, 0]
  refine not_isUnit_of_mulVec_eq_zero (v := v) ?_ ?_
  · ext i
    fin_cases i <;>
      simp [neighborhoodAdjMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, v]
  · intro hv
    have h0 := congr_fun hv 0
    norm_num [v] at h0

/-- There exists a loopless strongly connected graph (`c4Adj` on 4 nodes) whose adjacency matrix
is not invertible. -/
theorem exists_loopless_stronglyConnected_not_isUnit_adjMatrix :
    ∃ adj : Fin 4 → Fin 4 → Bool,
      (∀ i, adj i i = false) ∧
        IsStronglyConnectedGraph adj ∧ ¬ IsUnit (neighborhoodAdjMatrix adj) :=
  ⟨c4Adj, c4Adj_irrefl, isStronglyConnectedGraph_c4Adj, not_isUnit_neighborhoodAdjMatrix_c4Adj⟩

/-- There exists a 2-node graph (two isolated nodes with self-loops) whose adjacency matrix is
invertible (`I₂`) while the graph is not strongly connected. -/
theorem exists_isUnit_not_stronglyConnected_adjMatrix :
    ∃ adj : Fin 2 → Fin 2 → Bool,
      IsUnit (neighborhoodAdjMatrix adj) ∧ ¬ IsStronglyConnectedGraph adj := by
  let adj : Fin 2 → Fin 2 → Bool := fun i j ↦ decide (i = j)
  refine ⟨adj, ?_, ?_⟩
  · have hmat : neighborhoodAdjMatrix adj = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [neighborhoodAdjMatrix, adj]
    rw [hmat]
    exact isUnit_one
  · intro hsc
    have hgen : ∀ a b : Fin 2, Relation.ReflTransGen (fun u v ↦ adj u v = true) a b → a = b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | tail _ h ih => exact ih.trans (of_decide_eq_true h)
    exact absurd (hgen 0 1 (hsc 0 1)) (by decide)

/-! ### 3. 1D Recursive Midpoint Grid Refinement -/

/-- One step of 1D recursive midpoint grid refinement: even indices `2 * m` keep `x m` and odd
indices `2 * m + 1` insert the midpoint `(x m + x (m + 1)) / 2`. -/
noncomputable def midpointStep (x : ℕ → ℝ) : ℕ → ℝ :=
  fun k ↦ if k % 2 = 0 then x (k / 2) else (x (k / 2) + x (k / 2 + 1)) / 2

@[simp]
theorem midpointStep_even (x : ℕ → ℝ) (m : ℕ) :
    midpointStep x (2 * m) = x m := by
  simp [midpointStep]

@[simp]
theorem midpointStep_odd (x : ℕ → ℝ) (m : ℕ) :
    midpointStep x (2 * m + 1) = (x m + x (m + 1)) / 2 := by
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [midpointStep, hmod, hdiv]

/-- `s`-fold recursive midpoint refinement of a 1D node sequence `x`. -/
noncomputable def midpointIter (x : ℕ → ℝ) : ℕ → ℕ → ℝ :=
  Nat.rec x (fun _ prev ↦ midpointStep prev)

@[simp]
theorem midpointIter_zero (x : ℕ → ℝ) : midpointIter x 0 = x :=
  rfl

@[simp]
theorem midpointIter_succ (x : ℕ → ℝ) (s : ℕ) :
    midpointIter x (s + 1) = midpointStep (midpointIter x s) :=
  rfl

/-- Recursive midpoint refinement preserves the left endpoint `x 0`. -/
theorem midpointIter_zero_node (x : ℕ → ℝ) (s : ℕ) :
    midpointIter x s 0 = x 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp [midpointStep, ih]

/-- Recursive midpoint refinement preserves the right endpoint `x n` at index `2 ^ s * n`. -/
theorem midpointIter_end_node (x : ℕ → ℝ) (n s : ℕ) :
    midpointIter x s (2 ^ s * n) = x n := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [midpointIter_succ, pow_succ', mul_assoc, midpointStep_even, ih]

private theorem midpointStep_lt_of_lt {x : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i j, i < j → j ≤ n → x i < x j)
    {q₁ q₂ : ℕ} (hq : q₁ < q₂) (hq₂ : q₂ ≤ n) :
    (x q₁ + x (q₁ + 1)) / 2 < x q₂ := by
  have h1 : x q₁ < x (q₁ + 1) := hx q₁ (q₁ + 1) (Nat.lt_succ_self q₁) (by omega)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with hqeq | hqlt
  · rw [← hqeq]
    linarith
  · have h2 : x (q₁ + 1) < x q₂ := hx (q₁ + 1) q₂ hqlt hq₂
    linarith

/-- One midpoint refinement step preserves strict monotonicity on `0, ..., 2 * n`. -/
theorem strictMono_midpointStep {x : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i j, i < j → j ≤ n → x i < x j) :
    ∀ i j, i < j → j ≤ 2 * n → midpointStep x i < midpointStep x j := by
  intro i j hij hjn
  obtain ⟨q₁, r₁, hr₁, rfl⟩ : ∃ q r, r < 2 ∧ i = 2 * q + r :=
    ⟨i / 2, i % 2, Nat.mod_lt i two_pos, (Nat.div_add_mod i 2).symm⟩
  obtain ⟨q₂, r₂, hr₂, rfl⟩ : ∃ q r, r < 2 ∧ j = 2 * q + r :=
    ⟨j / 2, j % 2, Nat.mod_lt j two_pos, (Nat.div_add_mod j 2).symm⟩
  have hr₁' : r₁ = 0 ∨ r₁ = 1 := by omega
  have hr₂' : r₂ = 0 ∨ r₂ = 1 := by omega
  rcases lt_trichotomy q₁ q₂ with hq | rfl | hq
  · rcases hr₁' with rfl | rfl <;> rcases hr₂' with rfl | rfl
    · simp only [add_zero, midpointStep_even]
      exact hx q₁ q₂ hq (by omega)
    · simp only [add_zero, midpointStep_even, midpointStep_odd]
      have h1 : x q₁ < x q₂ := hx q₁ q₂ hq (by omega)
      have h2 : x q₂ < x (q₂ + 1) := hx q₂ (q₂ + 1) (Nat.lt_succ_self q₂) (by omega)
      linarith
    · simp only [add_zero, midpointStep_odd, midpointStep_even]
      exact midpointStep_lt_of_lt hx hq (by omega)
    · simp only [midpointStep_odd]
      have h1 : (x q₁ + x (q₁ + 1)) / 2 < x q₂ := midpointStep_lt_of_lt hx hq (by omega)
      have h2 : x q₂ < x (q₂ + 1) := hx q₂ (q₂ + 1) (Nat.lt_succ_self q₂) (by omega)
      linarith
  · have hr : r₁ = 0 ∧ r₂ = 1 := by omega
    rcases hr with ⟨rfl, rfl⟩
    simp only [add_zero, midpointStep_even, midpointStep_odd]
    have h1 : x q₁ < x (q₁ + 1) := hx q₁ (q₁ + 1) (Nat.lt_succ_self q₁) (by omega)
    linarith
  · omega

/-- Iterated midpoint refinement preserves strict monotonicity on `0, ..., 2 ^ s * n`. -/
theorem strictMono_midpointIter {x : ℕ → ℝ} {n : ℕ}
    (hx : ∀ i j, i < j → j ≤ n → x i < x j) (s : ℕ) :
    ∀ i j, i < j → j ≤ 2 ^ s * n → midpointIter x s i < midpointIter x s j := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    exact strictMono_midpointStep ih

/-- Maximum adjacent grid spacing `x (k + 1) - x k` over `k < n` (defaulting to `0` when
`n = 0`). -/
noncomputable def maxGridSpacing (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n then
    (Finset.range n).sup' ⟨0, Finset.mem_range.mpr h⟩ fun k ↦ x (k + 1) - x k
  else 0

/-- Each consecutive grid difference `x (k + 1) - x k` for `k < n` is bounded above by
`maxGridSpacing x n`. -/
theorem le_maxGridSpacing {x : ℕ → ℝ} {n k : ℕ} (hk : k < n) :
    x (k + 1) - x k ≤ maxGridSpacing x n := by
  rw [maxGridSpacing]
  split_ifs with hn
  · exact Finset.le_sup' (fun m ↦ x (m + 1) - x m) (Finset.mem_range.mpr hk)
  · omega

/-- If every consecutive grid difference for `k < n` is at most `M` (with `0 < n`), then
`maxGridSpacing x n ≤ M`. -/
theorem maxGridSpacing_le {x : ℕ → ℝ} {n : ℕ} {M : ℝ} (hn : 0 < n)
    (hM : ∀ k < n, x (k + 1) - x k ≤ M) :
    maxGridSpacing x n ≤ M := by
  rw [maxGridSpacing]
  split_ifs
  exact Finset.sup'_le _ _ fun k hk ↦ hM k (Finset.mem_range.mp hk)

private theorem midpointStep_diff (x : ℕ → ℝ) (k : ℕ) :
    midpointStep x (k + 1) - midpointStep x k = (x (k / 2 + 1) - x (k / 2)) / 2 := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 2 ∧ k = 2 * m + r :=
    ⟨k / 2, k % 2, Nat.mod_lt k two_pos, (Nat.div_add_mod k 2).symm⟩
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl
  · have hdiv : (2 * m) / 2 = m := by omega
    rw [add_zero, hdiv, midpointStep_odd, midpointStep_even]
    ring
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    have hsucc : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    rw [hdiv, hsucc, midpointStep_even, midpointStep_odd]
    ring

/-- One midpoint refinement step halves the maximum grid spacing. -/
theorem maxGridSpacing_midpointStep (x : ℕ → ℝ) (n : ℕ) :
    maxGridSpacing (midpointStep x) (2 * n) = maxGridSpacing x n / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxGridSpacing]
  · have h2n : 0 < 2 * n := by omega
    apply le_antisymm
    · refine maxGridSpacing_le h2n fun k hk ↦ ?_
      rw [midpointStep_diff]
      exact div_le_div_of_nonneg_right (le_maxGridSpacing (by omega)) (by norm_num)
    · rw [div_le_iff₀ (by norm_num)]
      refine maxGridSpacing_le hn fun m hm ↦ ?_
      have hdiff : midpointStep x (2 * m + 1) - midpointStep x (2 * m) =
          (x (m + 1) - x m) / 2 := by
        simp only [midpointStep_odd, midpointStep_even]
        ring
      have hle : (x (m + 1) - x m) / 2 ≤ maxGridSpacing (midpointStep x) (2 * n) := by
        rw [← hdiff]
        exact le_maxGridSpacing (by omega)
      linarith

/-- After `s` midpoint refinement steps, the maximum grid spacing is divided by `2 ^ s`. -/
theorem maxGridSpacing_midpointIter (x : ℕ → ℝ) (n s : ℕ) :
    maxGridSpacing (midpointIter x s) (2 ^ s * n) = maxGridSpacing x n / 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [midpointIter_succ, pow_succ', mul_assoc, maxGridSpacing_midpointStep, ih]
    ring

/-- The maximum grid spacing under recursive midpoint refinement converges to `0`. -/
theorem tendsto_maxGridSpacing_midpointIter (x : ℕ → ℝ) (n : ℕ) :
    Filter.Tendsto (fun s ↦ maxGridSpacing (midpointIter x s) (2 ^ s * n))
      Filter.atTop (nhds 0) := by
  simp_rw [maxGridSpacing_midpointIter, div_eq_mul_inv, ← inv_pow]
  have hpow : Filter.Tendsto (fun s : ℕ ↦ ((2 : ℝ)⁻¹) ^ s) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.const_mul (maxGridSpacing x n)

/-! ### 4. Level-Set Boundary Evaluation Points and Recursive Bisection Convergence -/

private theorem lineMap_mem_segment {d : ℕ} (x_i g : EuclideanSpace ℝ (Fin d))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) • x_i + t • g ∈ segment ℝ x_i g :=
  ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩

private theorem continuous_lineMap {d : ℕ} (x_i g : EuclideanSpace ℝ (Fin d)) :
    Continuous fun t : ℝ ↦ (1 - t) • x_i + t • g :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

/-- If a level-set function `φ` is continuous on the segment `[x_i, g]` with `φ x_i ≤ 0` and
`0 ≤ φ g`, then there exists a zero-level-set boundary point `x_bc ∈ segment ℝ x_i g`. -/
theorem exists_levelSet_root_on_segment {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x_i g : EuclideanSpace ℝ (Fin d))
    (hφ : ContinuousOn φ (segment ℝ x_i g))
    (hx : φ x_i ≤ 0) (hg : 0 ≤ φ g) :
    ∃ x_bc ∈ segment ℝ x_i g, φ x_bc = 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x_i + t • g
  have hcomp : ContinuousOn (φ ∘ γ) (Set.Icc 0 1) :=
    hφ.comp (continuous_lineMap x_i g).continuousOn fun t ht ↦ lineMap_mem_segment x_i g ht
  have h0 : (φ ∘ γ) 0 ≤ 0 := by simpa [γ] using hx
  have h1 : 0 ≤ (φ ∘ γ) 1 := by simpa [γ] using hg
  obtain ⟨t, ht, hroot⟩ :=
    intermediate_value_Icc zero_le_one hcomp ⟨h0, h1⟩
  exact ⟨γ t, lineMap_mem_segment x_i g ht, hroot⟩

/-- One step of the bisection method on an interval `[a, b]`. -/
noncomputable def bisectStep (f : ℝ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let m := (ab.1 + ab.2) / 2
  if f m ≤ 0 then (m, ab.2) else (ab.1, m)

/-- `k`-th bisection bracket `(a_k, b_k)` initialized at `(0, 1)`. -/
noncomputable def bisectIter (f : ℝ → ℝ) (k : ℕ) : ℝ × ℝ :=
  Nat.rec (0, 1) (fun _ prev ↦ bisectStep f prev) k

@[simp]
theorem bisectIter_zero (f : ℝ → ℝ) : bisectIter f 0 = (0, 1) :=
  rfl

@[simp]
theorem bisectIter_succ (f : ℝ → ℝ) (k : ℕ) :
    bisectIter f (k + 1) = bisectStep f (bisectIter f k) :=
  rfl

private theorem bisectIter_ordered_bounds (f : ℝ → ℝ) (k : ℕ) :
    0 ≤ (bisectIter f k).1 ∧ (bisectIter f k).1 ≤ (bisectIter f k).2 ∧ (bisectIter f k).2 ≤ 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases ih with ⟨ha, hab, hb⟩
    rw [bisectIter_succ, bisectStep]
    split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Both endpoints of `bisectIter f k` lie in `[0, 1]` for every `k`. -/
theorem bisectIter_mem_Icc (f : ℝ → ℝ) (k : ℕ) :
    (bisectIter f k).1 ∈ Set.Icc 0 1 ∧ (bisectIter f k).2 ∈ Set.Icc 0 1 := by
  obtain ⟨ha, hab, hb⟩ := bisectIter_ordered_bounds f k
  exact ⟨⟨ha, hab.trans hb⟩, ⟨ha.trans hab, hb⟩⟩

/-- Sign and ordering invariant of bisection: when `f 0 ≤ 0` and `0 ≤ f 1`, every bracket
`(a_k, b_k)` satisfies `a_k ≤ b_k`, `f a_k ≤ 0`, and `0 ≤ f b_k`. -/
theorem bisectIter_invariant {f : ℝ → ℝ} (hf0 : f 0 ≤ 0) (hf1 : 0 ≤ f 1) (k : ℕ) :
    (bisectIter f k).1 ≤ (bisectIter f k).2 ∧
      f (bisectIter f k).1 ≤ 0 ∧ 0 ≤ f (bisectIter f k).2 := by
  induction k with
  | zero => exact ⟨zero_le_one, hf0, hf1⟩
  | succ k ih =>
    rcases ih with ⟨hab, hfa, hfb⟩
    rw [bisectIter_succ, bisectStep]
    split_ifs with hm
    · exact ⟨by linarith, hm, hfb⟩
    · exact ⟨by linarith, hfa, le_of_not_ge hm⟩

/-- The width of the `k`-th bisection bracket equals `(1 / 2) ^ k`. -/
theorem bisectIter_sub (f : ℝ → ℝ) (k : ℕ) :
    (bisectIter f k).2 - (bisectIter f k).1 = (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [bisectIter_succ, bisectStep]
    split_ifs <;>
    · rw [pow_succ]
      linarith

/-- The left endpoints of the bisection brackets form a monotone sequence. -/
theorem bisectIter_mono_left (f : ℝ → ℝ) :
    Monotone (fun k ↦ (bisectIter f k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hab : (bisectIter f k).1 ≤ (bisectIter f k).2 := (bisectIter_ordered_bounds f k).2.1
  rw [bisectIter_succ, bisectStep]
  split_ifs <;> linarith

/-- The right endpoints of the bisection brackets form an antitone sequence. -/
theorem bisectIter_anti_right (f : ℝ → ℝ) :
    Antitone (fun k ↦ (bisectIter f k).2) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hab : (bisectIter f k).1 ≤ (bisectIter f k).2 := (bisectIter_ordered_bounds f k).2.1
  rw [bisectIter_succ, bisectStep]
  split_ifs <;> linarith

/-- Bisection convergence theorem: if `f` is continuous on `[0, 1]` with `f 0 ≤ 0` and `0 ≤ f 1`,
there exists a root `t ∈ [0, 1]` of `f` approximated by both endpoints of `bisectIter f k` within
`(1 / 2) ^ k`. -/
theorem tendsto_bisectIter_root {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hf0 : f 0 ≤ 0) (hf1 : 0 ≤ f 1) :
    ∃ t ∈ Set.Icc 0 1, f t = 0 ∧
      ∀ k, |(bisectIter f k).1 - t| ≤ (1 / 2 : ℝ) ^ k ∧
        |(bisectIter f k).2 - t| ≤ (1 / 2 : ℝ) ^ k := by
  let a : ℕ → ℝ := fun k ↦ (bisectIter f k).1
  let b : ℕ → ℝ := fun k ↦ (bisectIter f k).2
  have hbdd : BddAbove (Set.range a) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (bisectIter_mem_Icc f k).1.2⟩
  let t : ℝ := ⨆ k, a k
  have ha_tendsto : Filter.Tendsto a Filter.atTop (nhds t) :=
    tendsto_atTop_ciSup (bisectIter_mono_left f) hbdd
  have ht_mem : t ∈ Set.Icc 0 1 := by
    refine ⟨?_, ciSup_le fun k ↦ (bisectIter_mem_Icc f k).1.2⟩
    calc
      (0 : ℝ) = a 0 := rfl
      _ ≤ t := le_ciSup hbdd 0
  have hbracket : ∀ k, a k ≤ t ∧ t ≤ b k := by
    intro k
    refine ⟨le_ciSup hbdd k, ciSup_le fun m ↦ ?_⟩
    rcases le_total m k with hmk | hkm
    · exact (bisectIter_mono_left f hmk).trans (bisectIter_ordered_bounds f k).2.1
    · exact (bisectIter_ordered_bounds f m).2.1.trans (bisectIter_anti_right f hkm)
  have hb_eq : ∀ k, b k = a k + (1 / 2 : ℝ) ^ k := by
    intro k
    have hsub : b k - a k = (1 / 2 : ℝ) ^ k := bisectIter_sub f k
    linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds t) := by
    have hadd : Filter.Tendsto (fun k ↦ a k + (1 / 2 : ℝ) ^ k) Filter.atTop (nhds (t + 0)) :=
      ha_tendsto.add hpow
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ (hb_eq k).symm
  have hfa_tendsto : Filter.Tendsto (fun k ↦ f (a k)) Filter.atTop (nhds (f t)) :=
    (hf.continuousWithinAt ht_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tendsto
        (Filter.Eventually.of_forall fun k ↦ (bisectIter_mem_Icc f k).1))
  have hfb_tendsto : Filter.Tendsto (fun k ↦ f (b k)) Filter.atTop (nhds (f t)) :=
    (hf.continuousWithinAt ht_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_tendsto
        (Filter.Eventually.of_forall fun k ↦ (bisectIter_mem_Icc f k).2))
  have hft_le : f t ≤ 0 :=
    le_of_tendsto hfa_tendsto
      (Filter.Eventually.of_forall fun k ↦ (bisectIter_invariant hf0 hf1 k).2.1)
  have hft_ge : 0 ≤ f t :=
    ge_of_tendsto hfb_tendsto
      (Filter.Eventually.of_forall fun k ↦ (bisectIter_invariant hf0 hf1 k).2.2)
  refine ⟨t, ht_mem, le_antisymm hft_le hft_ge, fun k ↦ ?_⟩
  obtain ⟨hak, hkb⟩ := hbracket k
  have hsub : b k - a k = (1 / 2 : ℝ) ^ k := bisectIter_sub f k
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hak)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hkb)]
    linarith

/-- Bisection convergence along a segment `[x_i, g]` in `EuclideanSpace ℝ (Fin d)` for a
continuous level-set function `φ` with `φ x_i ≤ 0` and `0 ≤ φ g`. -/
theorem tendsto_bisectIter_segment_root {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x_i g : EuclideanSpace ℝ (Fin d))
    (hφ : ContinuousOn φ (segment ℝ x_i g))
    (hx : φ x_i ≤ 0) (hg : 0 ≤ φ g) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) • x_i + t • g ∈ segment ℝ x_i g ∧
      φ ((1 - t) • x_i + t • g) = 0 ∧
      ∀ k,
        let ab := bisectIter (fun s : ℝ ↦ φ ((1 - s) • x_i + s • g)) k
        ‖((1 - ab.1) • x_i + ab.1 • g) - ((1 - t) • x_i + t • g)‖ ≤
            (1 / 2 : ℝ) ^ k * ‖g - x_i‖ ∧
          ‖((1 - ab.2) • x_i + ab.2 • g) - ((1 - t) • x_i + t • g)‖ ≤
            (1 / 2 : ℝ) ^ k * ‖g - x_i‖ := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (1 - s) • x_i + s • g
  let f : ℝ → ℝ := fun s ↦ φ (γ s)
  have hf : ContinuousOn f (Set.Icc 0 1) :=
    hφ.comp (continuous_lineMap x_i g).continuousOn fun s hs ↦ lineMap_mem_segment x_i g hs
  have hf0 : f 0 ≤ 0 := by simpa [f, γ] using hx
  have hf1 : 0 ≤ f 1 := by simpa [f, γ] using hg
  obtain ⟨t, ht, hroot, herr⟩ := tendsto_bisectIter_root hf hf0 hf1
  refine ⟨t, ht, lineMap_mem_segment x_i g ht, hroot, fun k ↦ ?_⟩
  obtain ⟨ha_err, hb_err⟩ := herr k
  have hdist : ∀ s : ℝ, ‖γ s - γ t‖ = |s - t| * ‖g - x_i‖ := by
    intro s
    have hdiff : γ s - γ t = (s - t) • (g - x_i) := by
      simp only [γ]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs]
  dsimp only
  change ‖γ (bisectIter f k).1 - γ t‖ ≤ (1 / 2 : ℝ) ^ k * ‖g - x_i‖ ∧
    ‖γ (bisectIter f k).2 - γ t‖ ≤ (1 / 2 : ℝ) ^ k * ‖g - x_i‖
  rw [hdist, hdist]
  exact ⟨mul_le_mul_of_nonneg_right ha_err (norm_nonneg (g - x_i)),
    mul_le_mul_of_nonneg_right hb_err (norm_nonneg (g - x_i))⟩

end Papers.arxiv_2406_13872
