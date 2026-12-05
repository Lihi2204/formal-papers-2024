module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Macedo, "Advanced Algebraic
   Manipulation Techniques in Quadratic Programming for Fuzzy Clustering with Generalized
   Capacity Constraints", arXiv:2411.07257 (v1), https://arxiv.org/abs/2411.07257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_07257/README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Convex.Combination

/-!
# Core Definitions, Feasibility, and Centroid Optimality

Core mathematical definitions and foundational properties for the fuzzy clustering model with
generalized capacity constraints in Roger Macêdo, *Advanced Algebraic Manipulation Techniques in
Quadratic Programming for Fuzzy Clustering with Generalized Capacity Constraints*
(`arXiv:2411.07257v1`).

Data points `x : Fin n → EuclideanSpace ℝ (Fin d)` carry non-negative weights `z : Fin n → ℝ`,
clusters `i : Fin g` carry positive capacities `μ : Fin g → ℝ` and centroids
`c : Fin g → EuclideanSpace ℝ (Fin d)`, and membership matrices live in `Matrix (Fin g) (Fin n) ℝ`.

## Main declarations

- `distMat`, `fuzzyObj`, `quadObj`, `IsBoxMembership`, `IsSimplifiedFeasible`,
  `simplifiedFeasibleSet`, `IsFeasible`, `feasibleSet`, `proportionalMembership`,
  `centroidUpdate`, `IsFullQPKKT`, `IsJointStationary`.
- `sum_capacities_eq_sum_weights_of_isSimplifiedFeasible`: total capacity balance
  `∑ i, μ i = ∑ j, z j`.
- `isFeasible_proportionalMembership`, `feasibleSet_nonempty`: constructive proof that the
  feasible set is non-empty when `0 < g`, capacities are positive, and `∑ i, μ i = ∑ j, z j`.
- `sum_rpow_pos_of_isFeasible`, `sum_sq_pos_of_isSimplifiedFeasible`: strict positivity of
  cluster membership denominators.
- `fuzzyObj_eq_add_centroidUpdate`, `isMinOn_centroidUpdate`, `eq_centroidUpdate_of_isMin`:
  unique global optimality of the weighted centroid update formula.
- `centroidUpdate_mem_convexHull`: containment of updated centroids in the convex hull of the
  data points.

## Source correspondence

Anchored to `algebric_fuzzy__5_.tex` (`arXiv:2411.07257v1`):
- Section 1.1, eqs. `\eqref{eq:objective_function_general}`–`\eqref{eq:total_capacity}`:
  `fuzzyObj`, `IsFeasible`, `sum_capacities_eq_sum_weights_of_isSimplifiedFeasible`.
- Section 2.1, Definitions 2.1–2.4: `IsBoxMembership`, `distMat`, non-negative weights `z`,
  positive capacities `μ`.
- Section 2.2, eqs. `\eqref{eq:objective_function_full}`–`\eqref{eq:membership_bounds_full}`:
  `fuzzyObj`, `IsFeasible`, `feasibleSet`.
- Section 2.3, Lemma 2.1 (Non-Empty Feasible Set): `proportionalMembership`,
  `isFeasible_proportionalMembership`, `feasibleSet_nonempty`.
- Section 3.1, centroid update formula & eqs. `\eqref{eq:objective_function_u}`–
  `\eqref{eq:membership_bounds_u}`: `centroidUpdate`, `quadObj`, `fuzzyObj_eq_add_centroidUpdate`,
  `isMinOn_centroidUpdate`, `eq_centroidUpdate_of_isMin`, `centroidUpdate_mem_convexHull`.
- Section 3.3, eqs. `\eqref{eq:KKT_stationarity}`–`\eqref{eq:KKT_complementary_slackness}`:
  `IsFullQPKKT`.

## Formalization Notes

In the proof of Lemma 2.1 (`algebric_fuzzy__5_.tex`, line 183), the intermediate identity pulls
`z_j⁻¹` out of the sum over `j`. Here `proportionalMembership` uses the simplified ratio
`μ_i / ∑ k, μ_k`, which proves Lemma 2.1 directly without requiring `z_j > 0`; a compiling
counterexample to the intermediate identity is recorded in `Errata.lean` and
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2411_07257

section CoreDefs

variable {g n d : ℕ}

/-- Euclidean distance matrix `d_{ij} = ‖x_j - c_i‖` between data points `x` and centroids `c`. -/
noncomputable def distMat (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin g → EuclideanSpace ℝ (Fin d)) : Matrix (Fin g) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ‖x j - c i‖

lemma distMat_def (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    distMat x c = Matrix.of fun i j ↦ ‖x j - c i‖ := by rfl

@[simp]
lemma distMat_apply (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin g → EuclideanSpace ℝ (Fin d)) (i : Fin g) (j : Fin n) :
    distMat x c i j = ‖x j - c i‖ := by rfl

/-- Every entry of the Euclidean distance matrix is non-negative. -/
theorem distMat_nonneg (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : Fin g → EuclideanSpace ℝ (Fin d)) (i : Fin g) (j : Fin n) :
    0 ≤ distMat x c i j := by
  rw [distMat_apply]
  exact norm_nonneg _

/-- General fuzzy clustering objective `J_m(U, C) = ∑_i ∑_j u_{ij}^m ‖x_j - c_i‖²`. -/
noncomputable def fuzzyObj (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (c : Fin g → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin g, ∑ j : Fin n, (U i j) ^ m * ‖x j - c i‖ ^ 2

lemma fuzzyObj_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    fuzzyObj x m U c = ∑ i : Fin g, ∑ j : Fin n, (U i j) ^ m * ‖x j - c i‖ ^ 2 := by rfl

/-- Quadratic (`m = 2`) membership objective `∑_i ∑_j u_{ij}² d_{ij}²` for a distance matrix `d`. -/
def quadObj (d : Matrix (Fin g) (Fin n) ℝ) (U : Matrix (Fin g) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin g, ∑ j : Fin n, (U i j) ^ 2 * (d i j) ^ 2

lemma quadObj_def (d : Matrix (Fin g) (Fin n) ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    quadObj d U = ∑ i : Fin g, ∑ j : Fin n, (U i j) ^ 2 * (d i j) ^ 2 := by rfl

/-- For fuzzifier `m = 2`, `fuzzyObj` coincides with `quadObj (distMat x c)`. -/
@[simp]
theorem fuzzyObj_two (x : Fin n → EuclideanSpace ℝ (Fin d))
    (U : Matrix (Fin g) (Fin n) ℝ) (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    fuzzyObj x 2 U c = quadObj (distMat x c) U := by
  simp only [fuzzyObj_def, quadObj_def, distMat_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The quadratic objective `quadObj d U` is always non-negative. -/
theorem quadObj_nonneg (d : Matrix (Fin g) (Fin n) ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    0 ≤ quadObj d U := by
  rw [quadObj_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

/-- For non-negative memberships `0 ≤ U i j`, the general objective `fuzzyObj` is non-negative. -/
theorem fuzzyObj_nonneg (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    {U : Matrix (Fin g) (Fin n) ℝ} (hU : ∀ i j, 0 ≤ U i j)
    (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    0 ≤ fuzzyObj x m U c := by
  rw [fuzzyObj_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Real.rpow_nonneg (hU i j) m) (sq_nonneg _)

/-- Box constraint `0 ≤ u_{ij} ≤ 1` for membership degrees. -/
def IsBoxMembership (U : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ U i j ∧ U i j ≤ 1

lemma isBoxMembership_def (U : Matrix (Fin g) (Fin n) ℝ) :
    IsBoxMembership U = (∀ i j, 0 ≤ U i j ∧ U i j ≤ 1) := by rfl

@[simp]
lemma isBoxMembership_iff {U : Matrix (Fin g) (Fin n) ℝ} :
    IsBoxMembership U ↔ ∀ i j, 0 ≤ U i j ∧ U i j ≤ 1 := by rfl

/-- Linear equality constraints of the simplified membership subproblem (column sums equal to `1`
and weighted row sums equal to the cluster capacities `μ`). -/
def IsSimplifiedFeasible (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  (∀ j, ∑ i : Fin g, U i j = 1) ∧ (∀ i, ∑ j : Fin n, U i j * z j = μ i)

lemma isSimplifiedFeasible_def (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) :
    IsSimplifiedFeasible z μ U =
      ((∀ j, ∑ i : Fin g, U i j = 1) ∧ (∀ i, ∑ j : Fin n, U i j * z j = μ i)) := by rfl

@[simp]
lemma isSimplifiedFeasible_iff {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} :
    IsSimplifiedFeasible z μ U ↔
      (∀ j, ∑ i : Fin g, U i j = 1) ∧ (∀ i, ∑ j : Fin n, U i j * z j = μ i) := by rfl

/-- Feasible affine subspace of the simplified membership problem (without box bounds). -/
def simplifiedFeasibleSet (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    Set (Matrix (Fin g) (Fin n) ℝ) :=
  {U | IsSimplifiedFeasible z μ U}

lemma simplifiedFeasibleSet_def (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    simplifiedFeasibleSet z μ = {U | IsSimplifiedFeasible z μ U} := by rfl

@[simp]
lemma mem_simplifiedFeasibleSet_iff {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} :
    U ∈ simplifiedFeasibleSet z μ ↔ IsSimplifiedFeasible z μ U := by rfl

/-- Full feasibility predicate: membership sum constraints, capacity constraints, and box
bounds `0 ≤ u_{ij} ≤ 1`. -/
def IsFeasible (z : Fin n → ℝ) (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  IsSimplifiedFeasible z μ U ∧ IsBoxMembership U

lemma isFeasible_def (z : Fin n → ℝ) (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ) :
    IsFeasible z μ U = (IsSimplifiedFeasible z μ U ∧ IsBoxMembership U) := by rfl

@[simp]
lemma isFeasible_iff {z : Fin n → ℝ} {μ : Fin g → ℝ} {U : Matrix (Fin g) (Fin n) ℝ} :
    IsFeasible z μ U ↔ IsSimplifiedFeasible z μ U ∧ IsBoxMembership U := by rfl

/-- Feasible polytope of the full constrained fuzzy clustering membership problem. -/
def feasibleSet (z : Fin n → ℝ) (μ : Fin g → ℝ) : Set (Matrix (Fin g) (Fin n) ℝ) :=
  {U | IsFeasible z μ U}

lemma feasibleSet_def (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    feasibleSet z μ = {U | IsFeasible z μ U} := by rfl

@[simp]
lemma mem_feasibleSet_iff {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} :
    U ∈ feasibleSet z μ ↔ IsFeasible z μ U := by rfl

/-- The full feasible polytope is contained in the simplified feasible affine subspace. -/
theorem feasibleSet_subset_simplifiedFeasibleSet (z : Fin n → ℝ) (μ : Fin g → ℝ) :
    feasibleSet z μ ⊆ simplifiedFeasibleSet z μ :=
  fun _ hU ↦ (mem_feasibleSet_iff.mp hU).1

/-- Proportional membership matrix `u_{ij} = μ_i / ∑_k μ_k` witnessing feasibility. -/
noncomputable def proportionalMembership (μ : Fin g → ℝ) : Matrix (Fin g) (Fin n) ℝ :=
  Matrix.of fun i _ ↦ μ i / ∑ k : Fin g, μ k

lemma proportionalMembership_def (μ : Fin g → ℝ) :
    proportionalMembership (n := n) μ = Matrix.of fun i _ ↦ μ i / ∑ k : Fin g, μ k := by rfl

@[simp]
lemma proportionalMembership_apply (μ : Fin g → ℝ) (i : Fin g) (j : Fin n) :
    proportionalMembership μ i j = μ i / ∑ k : Fin g, μ k := by rfl

/-- Weighted centroid update `c_i = (∑_j u_{ij}^m x_j) / (∑_j u_{ij}^m)` for fuzzifier `m`. -/
noncomputable def centroidUpdate (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) : Fin g → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (∑ j : Fin n, (U i j) ^ m)⁻¹ • ∑ j : Fin n, (U i j) ^ m • x j

lemma centroidUpdate_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) :
    centroidUpdate x m U =
      fun i ↦ (∑ j : Fin n, (U i j) ^ m)⁻¹ • ∑ j : Fin n, (U i j) ^ m • x j := by rfl

@[simp]
lemma centroidUpdate_apply (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (i : Fin g) :
    centroidUpdate x m U i =
      (∑ j : Fin n, (U i j) ^ m)⁻¹ • ∑ j : Fin n, (U i j) ^ m • x j := by rfl

/-- Karush–Kuhn–Tucker optimality conditions for the box- and capacity-constrained quadratic
membership subproblem (`m = 2`). -/
def IsFullQPKKT (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (α : Fin n → ℝ) (β : Fin g → ℝ)
    (γ δ : Matrix (Fin g) (Fin n) ℝ) : Prop :=
  (∀ i j, 2 * U i j * (d i j) ^ 2 - α j - β i * z j - γ i j + δ i j = 0) ∧
  (∀ j, ∑ i : Fin g, U i j = 1) ∧
  (∀ i, ∑ j : Fin n, U i j * z j = μ i) ∧
  (∀ i j, 0 ≤ U i j ∧ U i j ≤ 1) ∧
  (∀ i j, 0 ≤ γ i j ∧ 0 ≤ δ i j) ∧
  (∀ i j, γ i j * U i j = 0 ∧ δ i j * (U i j - 1) = 0)

lemma isFullQPKKT_def (d : Matrix (Fin g) (Fin n) ℝ) (z : Fin n → ℝ) (μ : Fin g → ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (α : Fin n → ℝ) (β : Fin g → ℝ)
    (γ δ : Matrix (Fin g) (Fin n) ℝ) :
    IsFullQPKKT d z μ U α β γ δ =
      ((∀ i j, 2 * U i j * (d i j) ^ 2 - α j - β i * z j - γ i j + δ i j = 0) ∧
        (∀ j, ∑ i : Fin g, U i j = 1) ∧
        (∀ i, ∑ j : Fin n, U i j * z j = μ i) ∧
        (∀ i j, 0 ≤ U i j ∧ U i j ≤ 1) ∧
        (∀ i j, 0 ≤ γ i j ∧ 0 ≤ δ i j) ∧
        (∀ i j, γ i j * U i j = 0 ∧ δ i j * (U i j - 1) = 0)) := by rfl

@[simp]
lemma isFullQPKKT_iff {d : Matrix (Fin g) (Fin n) ℝ} {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} {α : Fin n → ℝ} {β : Fin g → ℝ}
    {γ δ : Matrix (Fin g) (Fin n) ℝ} :
    IsFullQPKKT d z μ U α β γ δ ↔
      (∀ i j, 2 * U i j * (d i j) ^ 2 - α j - β i * z j - γ i j + δ i j = 0) ∧
      (∀ j, ∑ i : Fin g, U i j = 1) ∧
      (∀ i, ∑ j : Fin n, U i j * z j = μ i) ∧
      (∀ i j, 0 ≤ U i j ∧ U i j ≤ 1) ∧
      (∀ i j, 0 ≤ γ i j ∧ 0 ≤ δ i j) ∧
      (∀ i j, γ i j * U i j = 0 ∧ δ i j * (U i j - 1) = 0) := by rfl

/-- Joint first-order KKT stationarity for the quadratic (`m = 2`) fuzzy clustering problem:
`U` satisfies the KKT conditions at distances `distMat x c`, and the centroid gradient
`∑_j u_{ij}² (c_i - x_j)` vanishes for every cluster `i`. -/
def IsJointStationary (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (c : Fin g → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∃ α β γ δ, IsFullQPKKT (distMat x c) z μ U α β γ δ) ∧
    (∀ i : Fin g, ∑ j : Fin n, (U i j) ^ 2 • (c i - x j) = 0)

lemma isJointStationary_def (x : Fin n → EuclideanSpace ℝ (Fin d)) (z : Fin n → ℝ)
    (μ : Fin g → ℝ) (U : Matrix (Fin g) (Fin n) ℝ)
    (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    IsJointStationary x z μ U c =
      ((∃ α β γ δ, IsFullQPKKT (distMat x c) z μ U α β γ δ) ∧
        (∀ i : Fin g, ∑ j : Fin n, (U i j) ^ 2 • (c i - x j) = 0)) := by rfl

@[simp]
lemma isJointStationary_iff {x : Fin n → EuclideanSpace ℝ (Fin d)} {z : Fin n → ℝ}
    {μ : Fin g → ℝ} {U : Matrix (Fin g) (Fin n) ℝ}
    {c : Fin g → EuclideanSpace ℝ (Fin d)} :
    IsJointStationary x z μ U c ↔
      (∃ α β γ δ, IsFullQPKKT (distMat x c) z μ U α β γ δ) ∧
        (∀ i : Fin g, ∑ j : Fin n, (U i j) ^ 2 • (c i - x j) = 0) := by rfl

end CoreDefs

/-! ### Total Capacity Condition and Non-Empty Feasible Set -/

section Feasibility

variable {g n : ℕ}

/-- Any matrix satisfying the membership-sum and capacity constraints forces the total capacity
to equal the total weight: `∑_i μ_i = ∑_j z_j`. -/
theorem sum_capacities_eq_sum_weights_of_isSimplifiedFeasible {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} (hU : IsSimplifiedFeasible z μ U) :
    ∑ i : Fin g, μ i = ∑ j : Fin n, z j := by
  rw [isSimplifiedFeasible_iff] at hU
  calc
    ∑ i : Fin g, μ i = ∑ i : Fin g, ∑ j : Fin n, U i j * z j :=
      Finset.sum_congr rfl fun i _ ↦ (hU.2 i).symm
    _ = ∑ j : Fin n, ∑ i : Fin g, U i j * z j := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin g, U i j) * z j :=
      Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ j : Fin n, z j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hU.1 j, one_mul]

/-- The total capacity balance `∑_i μ_i = ∑_j z_j` is necessary for full feasibility. -/
theorem sum_capacities_eq_sum_weights_of_isFeasible {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} (hU : IsFeasible z μ U) :
    ∑ i : Fin g, μ i = ∑ j : Fin n, z j :=
  sum_capacities_eq_sum_weights_of_isSimplifiedFeasible (isFeasible_iff.mp hU).1

/-- Under non-negative capacities with positive sum and the total capacity condition
`∑_i μ_i = ∑_j z_j`, the proportional membership matrix `u_{ij} = μ_i / ∑_k μ_k` is feasible. -/
theorem isFeasible_proportionalMembership {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hμ_nonneg : ∀ i, 0 ≤ μ i) (hμ_sum_pos : 0 < ∑ k : Fin g, μ k)
    (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    IsFeasible z μ (proportionalMembership μ) := by
  have hsum_ne : ∑ k : Fin g, μ k ≠ 0 := ne_of_gt hμ_sum_pos
  rw [isFeasible_iff, isSimplifiedFeasible_iff, isBoxMembership_iff]
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun i j ↦ ⟨?_, ?_⟩⟩
  · simp only [proportionalMembership_apply, ← Finset.sum_div]
    exact div_self hsum_ne
  · simp only [proportionalMembership_apply, ← Finset.mul_sum, ← hbal]
    exact div_mul_cancel₀ (μ i) hsum_ne
  · rw [proportionalMembership_apply]
    exact div_nonneg (hμ_nonneg i) (le_of_lt hμ_sum_pos)
  · rw [proportionalMembership_apply, div_le_one hμ_sum_pos]
    exact Finset.single_le_sum (fun k _ ↦ hμ_nonneg k) (Finset.mem_univ i)

/-- Under `0 < g`, strictly positive capacities `μ_i > 0`, and the total capacity condition
`∑_i μ_i = ∑_j z_j`, the feasible set is non-empty. -/
theorem feasibleSet_nonempty [NeZero g] {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    (feasibleSet z μ).Nonempty := by
  have hsum_pos : 0 < ∑ k : Fin g, μ k :=
    Finset.sum_pos (fun k _ ↦ hμ k) Finset.univ_nonempty
  exact ⟨proportionalMembership μ,
    mem_feasibleSet_iff.mpr
      (isFeasible_proportionalMembership (fun i ↦ le_of_lt (hμ i)) hsum_pos hbal)⟩

/-- Under `0 < g`, positive capacities, and the total capacity condition, the simplified feasible
set is non-empty. -/
theorem simplifiedFeasibleSet_nonempty [NeZero g] {z : Fin n → ℝ} {μ : Fin g → ℝ}
    (hμ : ∀ i, 0 < μ i) (hbal : ∑ i : Fin g, μ i = ∑ j : Fin n, z j) :
    (simplifiedFeasibleSet z μ).Nonempty :=
  (feasibleSet_nonempty hμ hbal).mono (feasibleSet_subset_simplifiedFeasibleSet z μ)

/-- For any feasible membership matrix with positive capacities, `∑_j u_{ij}^m > 0` for every
cluster `i` and every real exponent `m`. -/
theorem sum_rpow_pos_of_isFeasible {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} (m : ℝ)
    (hμ : ∀ i, 0 < μ i) (hU : IsFeasible z μ U) (i : Fin g) :
    0 < ∑ j : Fin n, (U i j) ^ m := by
  rw [isFeasible_iff, isSimplifiedFeasible_iff, isBoxMembership_iff] at hU
  have hsum : 0 < ∑ j : Fin n, U i j * z j := by rw [hU.1.2 i]; exact hμ i
  obtain ⟨j₀, _, hj₀⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin n)), 0 < U i j₀ * z j₀ := by
    by_contra h
    push Not at h
    have hle : ∑ j : Fin n, U i j * z j ≤ 0 := Finset.sum_nonpos fun j hj ↦ h j hj
    linarith
  have hU_pos : 0 < U i j₀ := by
    by_contra hle
    push Not at hle
    have hzero : U i j₀ = 0 := le_antisymm hle (hU.2 i j₀).1
    simp [hzero] at hj₀
  exact Finset.sum_pos' (fun j _ ↦ Real.rpow_nonneg (hU.2 i j).1 m)
    ⟨j₀, Finset.mem_univ j₀, Real.rpow_pos_of_pos hU_pos m⟩

/-- For any simplified-feasible membership matrix with nonzero capacity `μ_i ≠ 0`,
`∑_j u_{ij}² > 0` (even if some entries `u_{ij}` are negative). -/
theorem sum_sq_pos_of_isSimplifiedFeasible {z : Fin n → ℝ} {μ : Fin g → ℝ}
    {U : Matrix (Fin g) (Fin n) ℝ} (hμ : ∀ i, μ i ≠ 0)
    (hU : IsSimplifiedFeasible z μ U) (i : Fin g) :
    0 < ∑ j : Fin n, (U i j) ^ 2 := by
  rw [isSimplifiedFeasible_iff] at hU
  have hne : ∑ j : Fin n, U i j * z j ≠ 0 := by rw [hU.2 i]; exact hμ i
  obtain ⟨j₀, _, hj₀⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin n)), U i j₀ * z j₀ ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero hne
  have hU_ne : U i j₀ ≠ 0 := left_ne_zero_of_mul hj₀
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hU_ne⟩

end Feasibility

/-! ### Centroid Update Optimality and Convex Hull Containment -/

section CentroidOptimality

variable {g n d : ℕ}

private lemma weighted_sq_norm_identity (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : Fin n → ℝ) (hw_pos : 0 < ∑ j : Fin n, w j)
    (c : EuclideanSpace ℝ (Fin d)) :
    let W := ∑ j : Fin n, w j
    let cStar := W⁻¹ • ∑ j : Fin n, w j • x j
    ∑ j : Fin n, w j * ‖x j - c‖ ^ 2 =
      ∑ j : Fin n, w j * ‖x j - cStar‖ ^ 2 + W * ‖cStar - c‖ ^ 2 := by
  intro W cStar
  have hW_ne : W ≠ 0 := ne_of_gt hw_pos
  have hsum_diff : ∑ j : Fin n, w j • (x j - cStar) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    change (∑ j : Fin n, w j • x j) - W • (W⁻¹ • ∑ j : Fin n, w j • x j) = 0
    rw [smul_smul, mul_inv_cancel₀ hW_ne, one_smul, sub_self]
  have hcross : ∑ j : Fin n, w j * ⟪x j - cStar, cStar - c⟫ = 0 := by
    calc
      ∑ j : Fin n, w j * ⟪x j - cStar, cStar - c⟫
          = ∑ j : Fin n, ⟪w j • (x j - cStar), cStar - c⟫ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [real_inner_smul_left]
      _ = ⟪∑ j : Fin n, w j • (x j - cStar), cStar - c⟫ := by
            rw [sum_inner]
      _ = 0 := by rw [hsum_diff, inner_zero_left]
  have hexpand : ∀ j : Fin n,
      ‖x j - c‖ ^ 2 = ‖x j - cStar‖ ^ 2 + 2 * ⟪x j - cStar, cStar - c⟫ + ‖cStar - c‖ ^ 2 := by
    intro j
    have hsplit : x j - c = (x j - cStar) + (cStar - c) := by abel
    rw [hsplit, norm_add_sq_real]
  calc
    ∑ j : Fin n, w j * ‖x j - c‖ ^ 2
        = ∑ j : Fin n, (w j * ‖x j - cStar‖ ^ 2 + 2 * (w j * ⟪x j - cStar, cStar - c⟫) +
            w j * ‖cStar - c‖ ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hexpand j]; ring
    _ = (∑ j : Fin n, w j * ‖x j - cStar‖ ^ 2) +
          2 * (∑ j : Fin n, w j * ⟪x j - cStar, cStar - c⟫) +
          (∑ j : Fin n, w j) * ‖cStar - c‖ ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ j : Fin n, w j * ‖x j - cStar‖ ^ 2 + W * ‖cStar - c‖ ^ 2 := by
          rw [hcross, mul_zero, add_zero]

/-- Exact bias-variance decomposition of `fuzzyObj x m U c` around `centroidUpdate x m U`. -/
theorem fuzzyObj_eq_add_centroidUpdate (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (hden : ∀ i, 0 < ∑ j : Fin n, (U i j) ^ m)
    (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    fuzzyObj x m U c = fuzzyObj x m U (centroidUpdate x m U) +
      ∑ i : Fin g, (∑ j : Fin n, (U i j) ^ m) * ‖centroidUpdate x m U i - c i‖ ^ 2 := by
  simp only [fuzzyObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa [centroidUpdate_apply] using
    weighted_sq_norm_identity x (fun j ↦ (U i j) ^ m) (hden i) (c i)

/-- The centroid update `centroidUpdate x m U` is a global minimizer of `c ↦ fuzzyObj x m U c`. -/
theorem isMinOn_centroidUpdate (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (hden : ∀ i, 0 < ∑ j : Fin n, (U i j) ^ m) :
    IsMinOn (fun c ↦ fuzzyObj x m U c) Set.univ (centroidUpdate x m U) := by
  intro c _
  change fuzzyObj x m U (centroidUpdate x m U) ≤ fuzzyObj x m U c
  rw [fuzzyObj_eq_add_centroidUpdate x m U hden c]
  have hnonneg : 0 ≤ ∑ i : Fin g, (∑ j : Fin n, (U i j) ^ m) *
      ‖centroidUpdate x m U i - c i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hden i)) (sq_nonneg _)
  linarith

/-- Any global minimizer of `c ↦ fuzzyObj x m U c` equals `centroidUpdate x m U` whenever every
cluster has strictly positive total weight `∑_j u_{ij}^m > 0`. -/
theorem eq_centroidUpdate_of_isMin (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ) (hden : ∀ i, 0 < ∑ j : Fin n, (U i j) ^ m)
    {c : Fin g → EuclideanSpace ℝ (Fin d)}
    (hc : IsMinOn (fun c' ↦ fuzzyObj x m U c') Set.univ c) :
    c = centroidUpdate x m U := by
  have hle : fuzzyObj x m U c ≤ fuzzyObj x m U (centroidUpdate x m U) := hc (Set.mem_univ _)
  rw [fuzzyObj_eq_add_centroidUpdate x m U hden c] at hle
  have hsum_le : ∑ i : Fin g, (∑ j : Fin n, (U i j) ^ m) *
      ‖centroidUpdate x m U i - c i‖ ^ 2 ≤ 0 := by linarith
  have hsum_eq : ∑ i : Fin g, (∑ j : Fin n, (U i j) ^ m) *
      ‖centroidUpdate x m U i - c i‖ ^ 2 = 0 :=
    le_antisymm hsum_le
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (le_of_lt (hden i)) (sq_nonneg _))
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
    mul_nonneg (le_of_lt (hden k)) (sq_nonneg _)).mp hsum_eq i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h0 | hnorm
  · exact absurd h0 (ne_of_gt (hden i))
  · have hzero : ‖centroidUpdate x m U i - c i‖ = 0 := sq_eq_zero_iff.mp hnorm
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- For `m = 2`, vanishing of the centroid gradient `∑_j u_{ij}² (c_i - x_j) = 0` is equivalent
to `c = centroidUpdate x 2 U` whenever every cluster has positive squared-membership sum. -/
theorem centroid_grad_zero_iff_eq_centroidUpdate (x : Fin n → EuclideanSpace ℝ (Fin d))
    (U : Matrix (Fin g) (Fin n) ℝ) (hden : ∀ i, 0 < ∑ j : Fin n, (U i j) ^ 2)
    (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    (∀ i : Fin g, ∑ j : Fin n, (U i j) ^ 2 • (c i - x j) = 0) ↔ c = centroidUpdate x 2 U := by
  have hrpow : ∀ i j, (U i j) ^ (2 : ℝ) = (U i j) ^ 2 := fun i j ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  constructor
  · intro hgrad
    funext i
    have hW_ne : ∑ j : Fin n, (U i j) ^ 2 ≠ 0 := ne_of_gt (hden i)
    have hsub := hgrad i
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hsub
    have heq : (∑ j : Fin n, (U i j) ^ 2) • c i = ∑ j : Fin n, (U i j) ^ 2 • x j :=
      sub_eq_zero.mp hsub
    rw [centroidUpdate_apply]
    simp_rw [hrpow]
    calc
      c i = ((∑ j : Fin n, (U i j) ^ 2)⁻¹ * ∑ j : Fin n, (U i j) ^ 2) • c i := by
        rw [inv_mul_cancel₀ hW_ne, one_smul]
      _ = (∑ j : Fin n, (U i j) ^ 2)⁻¹ • ((∑ j : Fin n, (U i j) ^ 2) • c i) := by
        rw [mul_smul]
      _ = (∑ j : Fin n, (U i j) ^ 2)⁻¹ • ∑ j : Fin n, (U i j) ^ 2 • x j := by rw [heq]
  · intro hc i
    subst hc
    have hW_ne : ∑ j : Fin n, (U i j) ^ 2 ≠ 0 := ne_of_gt (hden i)
    simp only [centroidUpdate_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    simp_rw [hrpow]
    rw [smul_smul, mul_inv_cancel₀ hW_ne, one_smul, sub_self]

/-- For `m = 2`, when every cluster has positive squared-membership sum, `c` globally minimizes
`c' ↦ fuzzyObj x 2 U c'` if and only if the centroid gradient vanishes for every cluster. -/
theorem isMinOn_centroid_iff_grad_zero (x : Fin n → EuclideanSpace ℝ (Fin d))
    (U : Matrix (Fin g) (Fin n) ℝ) (hden : ∀ i, 0 < ∑ j : Fin n, (U i j) ^ 2)
    (c : Fin g → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun c' ↦ fuzzyObj x 2 U c') Set.univ c ↔
      ∀ i : Fin g, ∑ j : Fin n, (U i j) ^ 2 • (c i - x j) = 0 := by
  have hden' : ∀ i, 0 < ∑ j : Fin n, (U i j) ^ (2 : ℝ) := fun i ↦ by
    have hpow : ∀ j : Fin n, (U i j) ^ (2 : ℝ) = (U i j) ^ 2 := fun j ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [hpow]
    exact hden i
  rw [centroid_grad_zero_iff_eq_centroidUpdate x U hden c]
  exact ⟨fun hc ↦ eq_centroidUpdate_of_isMin x 2 U hden' hc,
    fun hc ↦ hc ▸ isMinOn_centroidUpdate x 2 U hden'⟩

/-- Every updated centroid `centroidUpdate x m U i` lies in the convex hull of the data points
whenever the weights `(U i j)^m` are non-negative with positive sum. -/
theorem centroidUpdate_mem_convexHull (x : Fin n → EuclideanSpace ℝ (Fin d)) (m : ℝ)
    (U : Matrix (Fin g) (Fin n) ℝ)
    (hw_nonneg : ∀ i j, 0 ≤ (U i j) ^ m) (hden : ∀ i, 0 < ∑ j : Fin n, (U i j) ^ m)
    (i : Fin g) :
    centroidUpdate x m U i ∈ convexHull ℝ (Set.range x) := by
  have hmem := (convex_convexHull ℝ (Set.range x)).centerMass_mem
    (t := Finset.univ) (w := fun j ↦ (U i j) ^ m) (z := x)
    (fun j _ ↦ hw_nonneg i j) (hden i)
    (fun j _ ↦ subset_convexHull ℝ (Set.range x) ⟨j, rfl⟩)
  rw [centroidUpdate_apply]
  exact hmem

end CentroidOptimality

end Papers.arxiv_2411_07257
