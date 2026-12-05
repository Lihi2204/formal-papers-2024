module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import Mathlib.Data.Matrix.Mul

import Mathlib.Data.Fintype.Pi

/-!
# Deterministic Capacity Planning and Finite Scenario Trees

This module formalizes the deterministic scalar and matrix-vector capacity planning models, finite
scenario trees with stagewise demand predicates, and finite-state conditional CVaR helper lemmas
for stochastic capacity planning under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01370.DetCapacityParams`, `Papers.arxiv_2411_01370.detObjective`,
  `Papers.arxiv_2411_01370.IsDetFeasible`, `Papers.arxiv_2411_01370.IsDetOptimal`,
  `Papers.arxiv_2411_01370.DetCapacityParams.detOpt`, `Papers.arxiv_2411_01370.demandMatrix`,
  `Papers.arxiv_2411_01370.capacityMatrix`, `Papers.arxiv_2411_01370.vectorDetObjective`,
  `Papers.arxiv_2411_01370.IsVectorDetFeasible`: scalar and vector deterministic capacity
  planning formulations and their equivalence (`isDetFeasible_iff_isVectorDetFeasible`,
  `detObjective_eq_vectorDetObjective`).
- `Papers.arxiv_2411_01370.ScenarioTree`, `Papers.arxiv_2411_01370.chainScenarioTree`,
  `Papers.arxiv_2411_01370.TwoStageThreeNode`, `Papers.arxiv_2411_01370.twoStageTwoBranchTree`,
  `Papers.arxiv_2411_01370.IsStagewiseIndependentDemand`,
  `Papers.arxiv_2411_01370.IsStagewiseDependentDemand`: finite scenario tree representation,
  stage-node probability conservation (`ScenarioTree.sum_stageNodes_prob`), path telescoping
  (`ScenarioTree.sum_ancestors_telescope`), canonical chain and two-branch trees, and stagewise
  demand patterns.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 2, Models `(1)` and `(2)`:
  `DetCapacityParams`, `detObjective`, `IsDetFeasible`, `demandMatrix`, `capacityMatrix`,
  `IsVectorDetFeasible`, `vectorDetObjective`, `demandMatrix_mulVec_eq_iff`,
  `capacityMatrix_mulVec_le_iff`, `isDetFeasible_iff_isVectorDetFeasible`,
  `detObjective_eq_vectorDetObjective`.
- Section 2.1 and Section 5.1.1:
  `ScenarioTree`, `ScenarioTree.stageNodes`, `ScenarioTree.leaves`, `ScenarioTree.nonLeaves`,
  `ScenarioTree.children`, `ScenarioTree.ancestors`, `ScenarioTree.ancestorAtStage`,
  `ScenarioTree.sum_stageNodes_prob`, `ScenarioTree.sum_ancestors_telescope`, `chainScenarioTree`,
  `TwoStageThreeNode`, `twoStageTwoBranchTree`, `IsStagewiseIndependentDemand`,
  `IsStagewiseDependentDemand`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2411_01370

/-! ### Deterministic capacity planning: scalar and vector formulations -/

/-- Problem data for deterministic capacity planning over `T` periods, `M` facilities, and `N`
customer sites. -/
structure DetCapacityParams (T M N : ℕ) where
  /-- Per-unit maintenance cost `f_{ti}` in period `t` at facility `i`. -/
  maintCost : Fin T → Fin M → ℝ
  /-- Per-unit operational cost `c_{tij}` serving site `j` from facility `i` in period `t`. -/
  opCost : Fin T → Fin M → Fin N → ℝ
  /-- Service capacity `h_{ti}` of one resource unit at facility `i` in period `t`. -/
  unitCap : Fin T → Fin M → ℝ
  /-- Customer demand `d_{tj}` at site `j` in period `t`. -/
  demand : Fin T → Fin N → ℝ
  /-- Maintenance costs are nonnegative. -/
  maintCost_nonneg : ∀ t i, 0 ≤ maintCost t i
  /-- Operational costs are nonnegative. -/
  opCost_nonneg : ∀ t i j, 0 ≤ opCost t i j
  /-- Unit service capacities are strictly positive. -/
  unitCap_pos : ∀ t i, 0 < unitCap t i
  /-- Customer demands are nonnegative. -/
  demand_nonneg : ∀ t j, 0 ≤ demand t j

/-- Total maintenance and operational objective value of a deterministic capacity acquisition plan
`x` and customer-allocation plan `y`. -/
def detObjective {T M N : ℕ} (P : DetCapacityParams T M N) (x : Fin T → Fin M → ℤ)
    (y : Fin T → Fin M → Fin N → ℝ) : ℝ :=
  (∑ t : Fin T, ∑ i : Fin M,
    P.maintCost t i * ∑ τ ∈ Finset.univ.filter (· ≤ t), (x τ i : ℝ)) +
    ∑ t : Fin T, ∑ i : Fin M, ∑ j : Fin N, P.opCost t i j * y t i j

/-- Unfolding formula for `detObjective`. -/
lemma detObjective_def {T M N : ℕ} (P : DetCapacityParams T M N) (x : Fin T → Fin M → ℤ)
    (y : Fin T → Fin M → Fin N → ℝ) :
    detObjective P x y =
      (∑ t : Fin T, ∑ i : Fin M,
        P.maintCost t i * ∑ τ ∈ Finset.univ.filter (· ≤ t), (x τ i : ℝ)) +
        ∑ t : Fin T, ∑ i : Fin M, ∑ j : Fin N, P.opCost t i j * y t i j := rfl

/-- Feasibility predicate for the scalar deterministic capacity planning problem. -/
def IsDetFeasible {T M N : ℕ} (P : DetCapacityParams T M N) (x : Fin T → Fin M → ℤ)
    (y : Fin T → Fin M → Fin N → ℝ) : Prop :=
  (∀ t j, ∑ i : Fin M, y t i j = P.demand t j) ∧
    (∀ t i, ∑ j : Fin N, y t i j ≤
      P.unitCap t i * ∑ τ ∈ Finset.univ.filter (· ≤ t), (x τ i : ℝ)) ∧
    (∀ t i, 0 ≤ x t i) ∧
    (∀ t i j, 0 ≤ y t i j)

/-- Unfolding formula for `IsDetFeasible`. -/
lemma isDetFeasible_def {T M N : ℕ} (P : DetCapacityParams T M N) (x : Fin T → Fin M → ℤ)
    (y : Fin T → Fin M → Fin N → ℝ) :
    IsDetFeasible P x y =
      ((∀ t j, ∑ i : Fin M, y t i j = P.demand t j) ∧
        (∀ t i, ∑ j : Fin N, y t i j ≤
          P.unitCap t i * ∑ τ ∈ Finset.univ.filter (· ≤ t), (x τ i : ℝ)) ∧
        (∀ t i, 0 ≤ x t i) ∧
        (∀ t i j, 0 ≤ y t i j)) := rfl

/-- Optimality predicate for the deterministic capacity planning problem. -/
def IsDetOptimal {T M N : ℕ} (P : DetCapacityParams T M N) (x : Fin T → Fin M → ℤ)
    (y : Fin T → Fin M → Fin N → ℝ) : Prop :=
  IsDetFeasible P x y ∧ ∀ x' y', IsDetFeasible P x' y' → detObjective P x y ≤ detObjective P x' y'

/-- Optimal objective value of the deterministic capacity planning problem. -/
noncomputable def DetCapacityParams.detOpt {T M N : ℕ} (P : DetCapacityParams T M N) : ℝ :=
  sInf {v : ℝ | ∃ x y, IsDetFeasible P x y ∧ detObjective P x y = v}

/-- Unfolding formula for `DetCapacityParams.detOpt`. -/
lemma DetCapacityParams.detOpt_def {T M N : ℕ} (P : DetCapacityParams T M N) :
    P.detOpt = sInf {v : ℝ | ∃ x y, IsDetFeasible P x y ∧ detObjective P x y = v} := rfl

/-- Zero-one demand-aggregation matrix summing facility allocations for each customer site. -/
def demandMatrix (M N : ℕ) : Matrix (Fin N) (Fin M × Fin N) ℝ :=
  fun j p ↦ if j = p.2 then 1 else 0

/-- Entrywise evaluation of `demandMatrix`. -/
@[simp, grind =]
lemma demandMatrix_apply (M N : ℕ) (j : Fin N) (p : Fin M × Fin N) :
    demandMatrix M N j p = if j = p.2 then 1 else 0 := rfl

/-- Capacity-utilization matrix scaling customer allocations at facility `i` by `(h i)⁻¹`. -/
noncomputable def capacityMatrix {M N : ℕ} (h : Fin M → ℝ) : Matrix (Fin M) (Fin M × Fin N) ℝ :=
  fun i p ↦ if i = p.1 then (h i)⁻¹ else 0

/-- Entrywise evaluation of `capacityMatrix`. -/
@[simp, grind =]
lemma capacityMatrix_apply {M N : ℕ} (h : Fin M → ℝ) (i : Fin M) (p : Fin M × Fin N) :
    capacityMatrix (N := N) h i p = if i = p.1 then (h i)⁻¹ else 0 := rfl

/-- Multiplying `demandMatrix M N` by a vector `v` sums `v (i, j)` over facilities `i`. -/
@[simp]
lemma demandMatrix_mulVec_apply (M N : ℕ) (v : Fin M × Fin N → ℝ) (j : Fin N) :
    (demandMatrix M N *ᵥ v) j = ∑ i : Fin M, v (i, j) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Vector demand equality `demandMatrix M N *ᵥ v = d` is equivalent to sitewise demand balance. -/
theorem demandMatrix_mulVec_eq_iff {M N : ℕ} (v : Fin M × Fin N → ℝ) (d : Fin N → ℝ) :
    demandMatrix M N *ᵥ v = d ↔ ∀ j : Fin N, ∑ i : Fin M, v (i, j) = d j := by
  simp [funext_iff]

/-- Multiplying `capacityMatrix h` by `v` divides facility `i`'s total allocation by `h i`. -/
@[simp]
lemma capacityMatrix_mulVec_apply {M N : ℕ} (h : Fin M → ℝ) (v : Fin M × Fin N → ℝ) (i : Fin M) :
    (capacityMatrix h *ᵥ v) i = (∑ j : Fin N, v (i, j)) / h i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, capacityMatrix_apply]
  have hsum : ∀ x : Fin M, (∑ j : Fin N, (if i = x then (h i)⁻¹ else 0) * v (x, j)) =
      if x = i then (h i)⁻¹ * ∑ j : Fin N, v (i, j) else 0 := fun x ↦ by
    by_cases hxi : x = i
    · subst hxi; simp [Finset.mul_sum]
    · simp [Ne.symm hxi, hxi]
  simp_rw [hsum, Finset.sum_ite_eq']
  simp [div_eq_inv_mul]

/-- Under positive unit capacities `h`, `capacityMatrix h *ᵥ v ≤ cap` is equivalent to scalar
facility capacity bounds `∑ j, v (i, j) ≤ h i * cap i`. -/
theorem capacityMatrix_mulVec_le_iff {M N : ℕ} {h : Fin M → ℝ} (hh : ∀ i, 0 < h i)
    (v : Fin M × Fin N → ℝ) (cap : Fin M → ℝ) :
    capacityMatrix h *ᵥ v ≤ cap ↔ ∀ i : Fin M, ∑ j : Fin N, v (i, j) ≤ h i * cap i := by
  refine ⟨fun hle i ↦ ?_, fun hle i ↦ ?_⟩
  · have hi := hle i
    rwa [capacityMatrix_mulVec_apply, div_le_iff₀ (hh i), mul_comm] at hi
  · rw [capacityMatrix_mulVec_apply, div_le_iff₀ (hh i), mul_comm]
    exact hle i

/-- Objective function of the deterministic capacity planning problem in matrix-vector form. -/
def vectorDetObjective {T M N : ℕ} (P : DetCapacityParams T M N) (x : Fin T → Fin M → ℤ)
    (yVec : Fin T → (Fin M × Fin N) → ℝ) : ℝ :=
  (∑ t : Fin T, P.maintCost t ⬝ᵥ ∑ τ ∈ Finset.univ.filter (· ≤ t), fun i ↦ (x τ i : ℝ)) +
    ∑ t : Fin T, (fun p : Fin M × Fin N ↦ P.opCost t p.1 p.2) ⬝ᵥ yVec t

/-- Feasibility predicate for the deterministic capacity planning problem in matrix-vector form. -/
def IsVectorDetFeasible {T M N : ℕ} (P : DetCapacityParams T M N) (x : Fin T → Fin M → ℤ)
    (yVec : Fin T → (Fin M × Fin N) → ℝ) : Prop :=
  (∀ t, demandMatrix M N *ᵥ yVec t = P.demand t) ∧
    (∀ t, capacityMatrix (P.unitCap t) *ᵥ yVec t ≤
      ∑ τ ∈ Finset.univ.filter (· ≤ t), fun i ↦ (x τ i : ℝ)) ∧
    (∀ t i, 0 ≤ x t i) ∧
    (∀ t p, 0 ≤ yVec t p)

/-- Exact equivalence between scalar deterministic feasibility `IsDetFeasible` and vector
feasibility `IsVectorDetFeasible`. -/
theorem isDetFeasible_iff_isVectorDetFeasible {T M N : ℕ} (P : DetCapacityParams T M N)
    (x : Fin T → Fin M → ℤ) (y : Fin T → Fin M → Fin N → ℝ) :
    IsDetFeasible P x y ↔ IsVectorDetFeasible P x (fun t p ↦ y t p.1 p.2) := by
  simp only [IsDetFeasible, IsVectorDetFeasible, demandMatrix_mulVec_eq_iff, Prod.forall]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun t ↦ ?_) Iff.rfl
  rw [capacityMatrix_mulVec_le_iff (P.unitCap_pos t)]
  simp [Finset.sum_apply]

/-- Exact equality between scalar deterministic objective `detObjective` and vector objective
`vectorDetObjective`. -/
theorem detObjective_eq_vectorDetObjective {T M N : ℕ} (P : DetCapacityParams T M N)
    (x : Fin T → Fin M → ℤ) (y : Fin T → Fin M → Fin N → ℝ) :
    detObjective P x y = vectorDetObjective P x (fun t p ↦ y t p.1 p.2) := by
  simp [detObjective, vectorDetObjective, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]

/-! ### Scenario tree representation and demand tree structures -/

/-- Finite scenario tree over `T` planning stages with node carrier `V`, root node, stage grading,
parent map, and unconditional node realization probabilities. -/
structure ScenarioTree (T : ℕ) (V : Type*) [Fintype V] where
  /-- Number of planning stages is positive. -/
  hT : 0 < T
  /-- Root node representing the deterministic initial stage. -/
  root : V
  /-- Stage index `t_n ∈ Fin T` of node `n`. -/
  stage : V → Fin T
  /-- Parent node `a(n)` in the preceding stage (fixed at `root` on `root`). -/
  parent : V → V
  /-- Unconditional probability `p_n` of realizing the path to node `n`. -/
  prob : V → ℝ
  /-- The root node lies in stage `0`. -/
  stage_root : stage root = ⟨0, hT⟩
  /-- Every stage-`0` node is equal to `root`. -/
  eq_root_of_stage_zero : ∀ n : V, (stage n).val = 0 → n = root
  /-- The parent of `root` is `root`. -/
  parent_root : parent root = root
  /-- Every non-root node has stage equal to one plus its parent's stage. -/
  stage_parent : ∀ n : V, n ≠ root → (stage (parent n)).val + 1 = (stage n).val
  /-- Every node carries strictly positive probability. -/
  prob_pos : ∀ n : V, 0 < prob n
  /-- The root node carries unit probability. -/
  prob_root : prob root = 1
  /-- For every non-leaf node, child probabilities sum to the parent's probability. -/
  sum_children_prob : ∀ n : V, (stage n).val + 1 < T →
    ∑ m ∈ @Finset.filter V (fun m ↦ m ≠ root ∧ parent m = n)
      (Classical.decPred _) Finset.univ, prob m = prob n

namespace ScenarioTree

variable {T : ℕ} {V : Type*} [Fintype V] (tree : ScenarioTree T V)

/-- Every node probability is nonnegative. -/
lemma prob_nonneg (n : V) : 0 ≤ tree.prob n := (tree.prob_pos n).le

/-- Characterization of the root node by stage value `0`. -/
@[simp]
lemma stage_val_eq_zero_iff {n : V} : (tree.stage n).val = 0 ↔ n = tree.root :=
  ⟨tree.eq_root_of_stage_zero n, fun h ↦ by rw [h, tree.stage_root]⟩

/-- Characterization of non-root nodes by strictly positive stage index. -/
lemma ne_root_iff_stage_pos {n : V} : n ≠ tree.root ↔ 0 < (tree.stage n).val := by
  rw [ne_eq, ← tree.stage_val_eq_zero_iff, Nat.pos_iff_ne_zero]

/-- Set of scenario tree nodes `𝒯_t` belonging to stage `t`. -/
def stageNodes (t : Fin T) : Finset V :=
  Finset.univ.filter (fun n ↦ tree.stage n = t)

/-- Membership characterization for `ScenarioTree.stageNodes`. -/
@[simp, grind =]
lemma mem_stageNodes_iff {t : Fin T} {n : V} :
    n ∈ tree.stageNodes t ↔ tree.stage n = t := by
  simp [stageNodes]

/-- Stage `0` consists solely of `tree.root`. -/
@[simp]
lemma stageNodes_zero : tree.stageNodes ⟨0, tree.hT⟩ = {tree.root} := by
  ext n; simp [Fin.ext_iff, tree.stage_val_eq_zero_iff]

/-- Set of leaf nodes `ℒ = 𝒯_{T-1}` in the final planning stage. -/
def leaves : Finset V :=
  tree.stageNodes ⟨T - 1, Nat.sub_lt tree.hT Nat.one_pos⟩

/-- A node belongs to `tree.leaves` iff `(tree.stage n).val + 1 = T`. -/
@[simp, grind =]
lemma mem_leaves_iff {n : V} : n ∈ tree.leaves ↔ (tree.stage n).val + 1 = T := by
  have hlt := (tree.stage n).isLt
  have hT := tree.hT
  simp only [leaves, mem_stageNodes_iff, Fin.ext_iff]; omega

/-- A node is not a leaf iff `(tree.stage n).val + 1 < T`. -/
lemma notMem_leaves_iff {n : V} : n ∉ tree.leaves ↔ (tree.stage n).val + 1 < T := by
  have hlt := (tree.stage n).isLt
  rw [mem_leaves_iff]; omega

/-- Set of non-leaf nodes `{n : V | (tree.stage n).val + 1 < T}`. -/
def nonLeaves : Finset V :=
  Finset.univ.filter (fun n ↦ (tree.stage n).val + 1 < T)

/-- Unfolding formula for `ScenarioTree.nonLeaves`. -/
lemma nonLeaves_def :
    tree.nonLeaves = Finset.univ.filter (fun n ↦ (tree.stage n).val + 1 < T) := rfl

/-- Membership in `tree.nonLeaves` is equivalent to `(tree.stage n).val + 1 < T`. -/
@[simp, grind =]
lemma mem_nonLeaves_iff {n : V} : n ∈ tree.nonLeaves ↔ (tree.stage n).val + 1 < T := by
  simp [nonLeaves]

/-- Equivalence between `n ∈ tree.nonLeaves` and `n ∉ tree.leaves`. -/
lemma mem_nonLeaves_iff_notMem_leaves {n : V} : n ∈ tree.nonLeaves ↔ n ∉ tree.leaves := by
  rw [mem_nonLeaves_iff, notMem_leaves_iff]

/-- Set of child nodes `𝒞(n)` of node `n`. -/
noncomputable def children (n : V) : Finset V :=
  @Finset.filter V (fun m ↦ m ≠ tree.root ∧ tree.parent m = n) (Classical.decPred _) Finset.univ

/-- Membership characterization for `ScenarioTree.children`. -/
@[simp, grind =]
lemma mem_children_iff {n m : V} :
    m ∈ tree.children n ↔ m ≠ tree.root ∧ tree.parent m = n :=
  (@Finset.mem_filter V (fun m ↦ m ≠ tree.root ∧ tree.parent m = n)
    (Classical.decPred _) Finset.univ m).trans (and_iff_right (Finset.mem_univ m))

/-- Every child node is distinct from `tree.root`. -/
lemma ne_root_of_mem_children {n m : V} (hm : m ∈ tree.children n) : m ≠ tree.root :=
  (tree.mem_children_iff.mp hm).1

/-- The parent of any `m ∈ tree.children n` is `n`. -/
lemma parent_eq_of_mem_children {n m : V} (hm : m ∈ tree.children n) : tree.parent m = n :=
  (tree.mem_children_iff.mp hm).2

/-- Every child of `n` lies in stage `(tree.stage n).val + 1`. -/
lemma stage_of_mem_children {n m : V} (hm : m ∈ tree.children n) :
    (tree.stage m).val = (tree.stage n).val + 1 := by
  rcases tree.mem_children_iff.mp hm with ⟨hne, hpar⟩
  have hs := tree.stage_parent m hne
  rwa [hpar, eq_comm] at hs

/-- Leaf nodes have no children. -/
@[simp]
lemma children_eq_empty_of_mem_leaves {n : V} (hn : n ∈ tree.leaves) : tree.children n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have hlt := (tree.stage m).isLt
  have hst := tree.stage_of_mem_children hm
  have hleaf := tree.mem_leaves_iff.mp hn
  omega

/-- Every node with `(tree.stage n).val + 1 < T` has at least one child. -/
lemma children_nonempty_of_lt {n : V} (hn : (tree.stage n).val + 1 < T) :
    (tree.children n).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum : ∑ m ∈ tree.children n, tree.prob m = tree.prob n := tree.sum_children_prob n hn
  rw [h, Finset.sum_empty] at hsum
  linarith [tree.prob_pos n]

/-- Every non-leaf node has at least one child. -/
lemma children_nonempty_of_notMem_leaves {n : V} (hn : n ∉ tree.leaves) :
    (tree.children n).Nonempty :=
  tree.children_nonempty_of_lt (tree.notMem_leaves_iff.mp hn)

/-- Children sets of distinct nodes are disjoint. -/
lemma disjoint_children {n₁ n₂ : V} (hne : n₁ ≠ n₂) :
    Disjoint (tree.children n₁) (tree.children n₂) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((tree.parent_eq_of_mem_children h₁).symm.trans (tree.parent_eq_of_mem_children h₂))

/-- Nodes at stage `t + 1` form the disjoint union of `tree.children n` over `n ∈ stageNodes t`. -/
lemma stageNodes_succ_eq_biUnion [DecidableEq V] (t : Fin T) (ht : t.val + 1 < T) :
    tree.stageNodes ⟨t.val + 1, ht⟩ = (tree.stageNodes t).biUnion tree.children := by
  ext m
  simp only [mem_stageNodes_iff, Finset.mem_biUnion, mem_children_iff, Fin.ext_iff]
  refine ⟨fun hm ↦ ?_, fun ⟨n, hn, hne, hpar⟩ ↦ ?_⟩
  · have hne : m ≠ tree.root := tree.ne_root_iff_stage_pos.mpr (by omega)
    have hpar_stage := tree.stage_parent m hne
    exact ⟨tree.parent m, by omega, hne, rfl⟩
  · have hpar_stage := tree.stage_parent m hne
    rw [hpar] at hpar_stage; omega

/-- At every stage `t`, node realization probabilities sum to `1`. -/
theorem sum_stageNodes_prob (t : Fin T) : ∑ n ∈ tree.stageNodes t, tree.prob n = 1 := by
  classical
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero => rw [tree.stageNodes_zero, Finset.sum_singleton, tree.prob_root]
  | succ k ih =>
    have hk' : k < T := Nat.lt_of_succ_lt hk
    rw [tree.stageNodes_succ_eq_biUnion ⟨k, hk'⟩ hk,
      Finset.sum_biUnion fun n₁ _ n₂ _ hne ↦ tree.disjoint_children hne]
    have hcongr : ∀ n ∈ tree.stageNodes ⟨k, hk'⟩,
        ∑ m ∈ tree.children n, tree.prob m = tree.prob n := fun n hn ↦ by
      have hst := tree.mem_stageNodes_iff.mp hn
      have hn_lt : (tree.stage n).val + 1 < T := by rw [hst]; exact hk
      exact tree.sum_children_prob n hn_lt
    rw [Finset.sum_congr rfl hcongr, ih hk']

/-- Leaf scenario probabilities sum to `1`. -/
theorem sum_leaves_prob : ∑ n ∈ tree.leaves, tree.prob n = 1 :=
  tree.sum_stageNodes_prob ⟨T - 1, Nat.sub_lt tree.hT Nat.one_pos⟩

/-- Every stage `t` contains at least one scenario node. -/
lemma stageNodes_nonempty (t : Fin T) : (tree.stageNodes t).Nonempty := by
  by_contra h
  have hsum := tree.sum_stageNodes_prob t
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
  linarith

/-- Conditional transition probability `p_m / p_n` of child `m ∈ tree.children n` given `n`. -/
noncomputable def condProb (n : V) (m : tree.children n) : ℝ :=
  tree.prob m.val / tree.prob n

/-- Pointwise evaluation of `ScenarioTree.condProb`. -/
@[simp, grind =]
lemma condProb_apply (n : V) (m : tree.children n) :
    tree.condProb n m = tree.prob m.val / tree.prob n := rfl

/-- Every child carries strictly positive conditional transition probability. -/
lemma condProb_pos (n : V) (m : tree.children n) : 0 < tree.condProb n m :=
  div_pos (tree.prob_pos m.val) (tree.prob_pos n)

/-- For any non-leaf node `n`, `tree.condProb n` is a finite probability distribution on
`tree.children n`. -/
lemma isProbDist_condProb {n : V} (hn : (tree.stage n).val + 1 < T) :
    ProbabilityTheory.IsProbDist (tree.condProb n) := by
  refine ⟨fun m ↦ (tree.condProb_pos n m).le, ?_⟩
  have hch : ∑ m ∈ tree.children n, tree.prob m = tree.prob n := tree.sum_children_prob n hn
  simp only [condProb_apply, div_eq_mul_inv, ← Finset.sum_mul, Finset.univ_eq_attach,
    Finset.sum_attach (tree.children n) tree.prob, hch]
  exact mul_inv_cancel₀ (tree.prob_pos n).ne'

/-- Iterating `tree.parent` `k` times from `n` reduces the stage index by `k`. -/
lemma stage_iterate_parent (n : V) {k : ℕ} (hk : k ≤ (tree.stage n).val) :
    (tree.stage (tree.parent^[k] n)).val + k = (tree.stage n).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    have hne : tree.parent^[k] n ≠ tree.root := tree.ne_root_iff_stage_pos.mpr (by omega)
    rw [Function.iterate_succ_apply']
    have hpar := tree.stage_parent (tree.parent^[k] n) hne
    omega

/-- Iterating `tree.parent` `(tree.stage n).val` times from `n` reaches `tree.root`. -/
@[simp]
lemma iterate_parent_stage_eq_root (n : V) :
    tree.parent^[(tree.stage n).val] n = tree.root :=
  tree.eq_root_of_stage_zero _ (by linarith [tree.stage_iterate_parent n le_rfl])

/-- Set of ancestor nodes `𝒫(n)` on the unique path from `tree.root` to `n` inclusive. -/
noncomputable def ancestors (n : V) : Finset V :=
  @Finset.image ℕ V (Classical.decEq V) (fun k ↦ tree.parent^[k] n)
    (Finset.range ((tree.stage n).val + 1))

/-- Membership characterization for `ScenarioTree.ancestors`. -/
lemma mem_ancestors_iff {n m : V} :
    m ∈ tree.ancestors n ↔ ∃ k ≤ (tree.stage n).val, tree.parent^[k] n = m := by
  unfold ancestors
  exact (@Finset.mem_image ℕ V (Classical.decEq V) (fun k ↦ tree.parent^[k] n)
    (Finset.range ((tree.stage n).val + 1)) m).trans (by simp)

/-- Every node belongs to its own ancestor path `tree.ancestors n`. -/
@[simp]
lemma mem_ancestors_self (n : V) : n ∈ tree.ancestors n :=
  tree.mem_ancestors_iff.mpr ⟨0, Nat.zero_le _, rfl⟩

/-- The root node belongs to `tree.ancestors n` for every node `n`. -/
@[simp]
lemma root_mem_ancestors (n : V) : tree.root ∈ tree.ancestors n :=
  tree.mem_ancestors_iff.mpr ⟨(tree.stage n).val, le_rfl, tree.iterate_parent_stage_eq_root n⟩

/-- Every ancestor set `tree.ancestors n` is nonempty. -/
lemma ancestors_nonempty (n : V) : (tree.ancestors n).Nonempty :=
  ⟨n, tree.mem_ancestors_self n⟩

/-- The ancestor set of `tree.root` is `{tree.root}`. -/
@[simp]
lemma ancestors_root : tree.ancestors tree.root = {tree.root} := by
  ext m; simp [tree.mem_ancestors_iff, tree.stage_root, eq_comm]

/-- Every ancestor of `n` has stage at most `tree.stage n`. -/
lemma stage_le_of_mem_ancestors {n m : V} (hm : m ∈ tree.ancestors n) :
    tree.stage m ≤ tree.stage n := by
  rcases tree.mem_ancestors_iff.mp hm with ⟨k, hk, rfl⟩
  rw [Fin.le_iff_val_le_val]
  linarith [tree.stage_iterate_parent n hk]

/-- Two ancestors of `n` in the same stage are equal. -/
lemma eq_of_mem_ancestors_of_stage_eq {n m₁ m₂ : V}
    (h₁ : m₁ ∈ tree.ancestors n) (h₂ : m₂ ∈ tree.ancestors n)
    (hs : tree.stage m₁ = tree.stage m₂) : m₁ = m₂ := by
  rcases tree.mem_ancestors_iff.mp h₁ with ⟨k₁, hk₁, rfl⟩
  rcases tree.mem_ancestors_iff.mp h₂ with ⟨k₂, hk₂, rfl⟩
  have hs₁ := tree.stage_iterate_parent n hk₁
  have hs₂ := tree.stage_iterate_parent n hk₂
  have hk_eq : k₁ = k₂ := by rw [hs] at hs₁; omega
  rw [hk_eq]

/-- A non-root node `n` never belongs to `tree.ancestors (tree.parent n)`. -/
lemma notMem_ancestors_parent {n : V} (hn : n ≠ tree.root) :
    n ∉ tree.ancestors (tree.parent n) := fun hmem ↦ by
  have hle := Fin.le_iff_val_le_val.mp (tree.stage_le_of_mem_ancestors hmem)
  have hpar := tree.stage_parent n hn
  omega

/-- For non-root `n`, `tree.ancestors n` equals `insert n (tree.ancestors (tree.parent n))`. -/
theorem ancestors_eq_insert_of_ne_root [DecidableEq V] {n : V} (hn : n ≠ tree.root) :
    tree.ancestors n = insert n (tree.ancestors (tree.parent n)) := by
  have hpar := tree.stage_parent n hn
  ext m
  simp only [tree.mem_ancestors_iff, Finset.mem_insert]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ?_, ?_⟩
  · cases k with
    | zero => exact Or.inl heq.symm
    | succ k => rw [Function.iterate_succ_apply] at heq; exact Or.inr ⟨k, by omega, heq⟩
  · rintro (rfl | ⟨k, hk, heq⟩)
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨k + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

/-- For non-root `n`, `tree.ancestors (tree.parent n)` is a subset of `tree.ancestors n`. -/
lemma ancestors_parent_subset {n : V} (hn : n ≠ tree.root) :
    tree.ancestors (tree.parent n) ⊆ tree.ancestors n := by
  classical
  rw [tree.ancestors_eq_insert_of_ne_root hn]
  exact Finset.subset_insert _ _

/-- Summing along `tree.ancestors n` for `n ≠ tree.root` splits off `f n`. -/
lemma sum_ancestors_of_ne_root {M : Type*} [AddCommMonoid M] {n : V} (hn : n ≠ tree.root)
    (f : V → M) :
    ∑ m ∈ tree.ancestors n, f m = f n + ∑ m ∈ tree.ancestors (tree.parent n), f m := by
  classical
  rw [tree.ancestors_eq_insert_of_ne_root hn, Finset.sum_insert (tree.notMem_ancestors_parent hn)]

/-- If `m ∈ tree.ancestors n`, then `tree.ancestors m ⊆ tree.ancestors n`. -/
theorem ancestors_subset_of_mem_ancestors {n m : V} (hm : m ∈ tree.ancestors n) :
    tree.ancestors m ⊆ tree.ancestors n := by
  rcases tree.mem_ancestors_iff.mp hm with ⟨k₁, hk₁, rfl⟩
  have hs₁ := tree.stage_iterate_parent n hk₁
  intro l hl
  rcases tree.mem_ancestors_iff.mp hl with ⟨k₂, hk₂, rfl⟩
  rw [← Function.iterate_add_apply]
  exact tree.mem_ancestors_iff.mpr ⟨k₂ + k₁, by omega, rfl⟩

/-- Unique ancestor of node `n` located at stage `s ≤ tree.stage n`. -/
def ancestorAtStage (n : V) (s : Fin T) (_hs : s ≤ tree.stage n) : V :=
  tree.parent^[(tree.stage n).val - s.val] n

/-- `tree.ancestorAtStage n s hs` belongs to `tree.ancestors n`. -/
lemma ancestorAtStage_mem_ancestors (n : V) (s : Fin T) (hs : s ≤ tree.stage n) :
    tree.ancestorAtStage n s hs ∈ tree.ancestors n :=
  tree.mem_ancestors_iff.mpr ⟨(tree.stage n).val - s.val, Nat.sub_le _ _, rfl⟩

/-- `tree.ancestorAtStage n s hs` has stage `s`. -/
@[simp]
lemma stage_ancestorAtStage (n : V) (s : Fin T) (hs : s ≤ tree.stage n) :
    tree.stage (tree.ancestorAtStage n s hs) = s := by
  have hle : s.val ≤ (tree.stage n).val := Fin.le_iff_val_le_val.mp hs
  have hs' := tree.stage_iterate_parent n (Nat.sub_le (tree.stage n).val s.val)
  unfold ancestorAtStage
  exact Fin.ext (by omega)

/-- `tree.ancestorAtStage n s hs` belongs to `tree.stageNodes s`. -/
lemma ancestorAtStage_mem_stageNodes (n : V) (s : Fin T) (hs : s ≤ tree.stage n) :
    tree.ancestorAtStage n s hs ∈ tree.stageNodes s :=
  tree.mem_stageNodes_iff.mpr (tree.stage_ancestorAtStage n s hs)

/-- For every stage `s ≤ tree.stage n`, there exists a unique ancestor of `n` at stage `s`. -/
theorem existsUnique_mem_ancestors_stage (n : V) (s : Fin T) (hs : s ≤ tree.stage n) :
    ∃! m, m ∈ tree.ancestors n ∧ tree.stage m = s :=
  ⟨tree.ancestorAtStage n s hs,
    ⟨tree.ancestorAtStage_mem_ancestors n s hs, tree.stage_ancestorAtStage n s hs⟩,
    fun _ ⟨hm, hstage⟩ ↦ tree.eq_of_mem_ancestors_of_stage_eq hm
      (tree.ancestorAtStage_mem_ancestors n s hs)
      (hstage.trans (tree.stage_ancestorAtStage n s hs).symm)⟩

/-- Telescoping sum identity along ancestor paths: if `f` equals `g` at `tree.root` and equals
`g m - g (tree.parent m)` at non-root nodes, then `∑ m ∈ tree.ancestors n, f m = g n`. -/
theorem sum_ancestors_telescope {G : Type*} [AddCommGroup G] (f g : V → G)
    (hroot : f tree.root = g tree.root)
    (hstep : ∀ m : V, m ≠ tree.root → f m = g m - g (tree.parent m)) (n : V) :
    ∑ m ∈ tree.ancestors n, f m = g n := by
  suffices ∀ d : ℕ, ∀ m : V, (tree.stage m).val = d → ∑ l ∈ tree.ancestors m, f l = g m from
    this (tree.stage n).val n rfl
  intro d
  induction d with
  | zero =>
    intro m hm
    rw [tree.eq_root_of_stage_zero m hm, tree.ancestors_root, Finset.sum_singleton, hroot]
  | succ d ih =>
    intro m hm
    have hne : m ≠ tree.root := tree.ne_root_iff_stage_pos.mpr (by omega)
    have hpar : (tree.stage (tree.parent m)).val = d := by
      have hp := tree.stage_parent m hne; omega
    rw [tree.sum_ancestors_of_ne_root hne, hstep m hne, ih (tree.parent m) hpar, sub_add_cancel]

/-- If `f` is constant across each stage, then `∑ m ∈ tree.ancestors n, f m` agrees for any two
nodes `n₁, n₂` in the same stage. -/
lemma sum_ancestors_eq_of_stage_const {M : Type*} [AddCommMonoid M] {f : V → M}
    (hf : ∀ (s : Fin T) (m₁ m₂ : V), m₁ ∈ tree.stageNodes s → m₂ ∈ tree.stageNodes s → f m₁ = f m₂)
    {t : Fin T} {n₁ n₂ : V} (h₁ : n₁ ∈ tree.stageNodes t) (h₂ : n₂ ∈ tree.stageNodes t) :
    ∑ m ∈ tree.ancestors n₁, f m = ∑ m ∈ tree.ancestors n₂, f m := by
  obtain ⟨k, hk⟩ := t
  induction k generalizing n₁ n₂ with
  | zero =>
    rw [tree.stageNodes_zero, Finset.mem_singleton] at h₁ h₂; rw [h₁, h₂]
  | succ k ih =>
    have hstage₁ := tree.mem_stageNodes_iff.mp h₁
    have hstage₂ := tree.mem_stageNodes_iff.mp h₂
    have hne₁ : n₁ ≠ tree.root := tree.ne_root_iff_stage_pos.mpr (by simp [hstage₁])
    have hne₂ : n₂ ≠ tree.root := tree.ne_root_iff_stage_pos.mpr (by simp [hstage₂])
    have hk' : k < T := Nat.lt_of_succ_lt hk
    have hp₁ : tree.parent n₁ ∈ tree.stageNodes ⟨k, hk'⟩ := by
      rw [tree.mem_stageNodes_iff, Fin.ext_iff]
      have hs := tree.stage_parent n₁ hne₁; rw [hstage₁] at hs; dsimp at hs ⊢; omega
    have hp₂ : tree.parent n₂ ∈ tree.stageNodes ⟨k, hk'⟩ := by
      rw [tree.mem_stageNodes_iff, Fin.ext_iff]
      have hs := tree.stage_parent n₂ hne₂; rw [hstage₂] at hs; dsimp at hs ⊢; omega
    rw [tree.sum_ancestors_of_ne_root hne₁, tree.sum_ancestors_of_ne_root hne₂,
      hf ⟨k + 1, hk⟩ n₁ n₂ h₁ h₂, ih hk' hp₁ hp₂]

/-- Partition of `Finset.univ : Finset V` into `{tree.root}` and the disjoint union of
`tree.children n` over `n ∈ tree.nonLeaves`. -/
lemma sum_univ_eq_root_add_sum_nonLeaves_children {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ m : V, f m = f tree.root + ∑ n ∈ tree.nonLeaves, ∑ m ∈ tree.children n, f m := by
  classical
  have huniv : (Finset.univ : Finset V) =
      insert tree.root (tree.nonLeaves.biUnion tree.children) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, mem_nonLeaves_iff, true_iff]
    rcases eq_or_ne m tree.root with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ⟨tree.parent m, ?_, tree.mem_children_iff.mpr ⟨hne, rfl⟩⟩
      rw [tree.stage_parent m hne]; exact (tree.stage m).isLt
  have hnotMem : tree.root ∉ tree.nonLeaves.biUnion tree.children := by
    simp only [Finset.mem_biUnion, not_exists, not_and]
    exact fun _ _ hm ↦ tree.ne_root_of_mem_children hm rfl
  conv_lhs => rw [huniv]
  rw [Finset.sum_insert hnotMem,
    Finset.sum_biUnion fun n₁ _ n₂ _ hne ↦ tree.disjoint_children hne]

end ScenarioTree

/-- Single-scenario deterministic chain tree over `T` stages with node set `Fin T` and unit node
probabilities. -/
def chainScenarioTree (T : ℕ) (hT : 0 < T) : ScenarioTree T (Fin T) where
  hT := hT
  root := ⟨0, hT⟩
  stage := id
  parent := fun t ↦ if h : t.val = 0 then ⟨0, hT⟩ else ⟨t.val - 1, by omega⟩
  prob := fun _ ↦ 1
  stage_root := rfl
  eq_root_of_stage_zero := by intro n hn; exact Fin.ext hn
  parent_root := by simp
  stage_parent := by
    intro n hn
    have h0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
    simp only [h0, dite_false, id_eq]; omega
  prob_pos := by intro _; exact zero_lt_one
  prob_root := rfl
  sum_children_prob := by
    intro n hn
    rw [Finset.filter_congr_decidable]
    have hfilt : Finset.univ.filter
        (fun m : Fin T ↦ m ≠ ⟨0, hT⟩ ∧
          (if h : m.val = 0 then (⟨0, hT⟩ : Fin T) else ⟨m.val - 1, by omega⟩) = n) =
        {⟨n.val + 1, hn⟩} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ↓reduceDIte]
        constructor
        · rintro ⟨hne, _⟩; exact absurd (Fin.ext hm0) hne
        · intro heq; exact absurd (congrArg Fin.val heq) (by simp [hm0])
      · simp only [hm0, ↓reduceDIte]
        constructor
        · rintro ⟨_, hpar⟩
          have hv := congrArg Fin.val hpar
          dsimp at hv
          exact Fin.ext (by dsimp; omega)
        · intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          exact ⟨fun h ↦ hm0 (congrArg Fin.val h), Fin.ext (by dsimp; omega)⟩
    rw [hfilt, Finset.sum_singleton]

@[simp] lemma chainScenarioTree_root {T : ℕ} (hT : 0 < T) :
    (chainScenarioTree T hT).root = ⟨0, hT⟩ := rfl
@[simp] lemma chainScenarioTree_stage {T : ℕ} (hT : 0 < T) (t : Fin T) :
    (chainScenarioTree T hT).stage t = t := rfl
@[simp] lemma chainScenarioTree_prob {T : ℕ} (hT : 0 < T) (t : Fin T) :
    (chainScenarioTree T hT).prob t = 1 := rfl

@[simp]
lemma chainScenarioTree_stageNodes {T : ℕ} (hT : 0 < T) (t : Fin T) :
    (chainScenarioTree T hT).stageNodes t = {t} := by
  ext s; simp

@[simp]
lemma chainScenarioTree_ancestors {T : ℕ} (hT : 0 < T) (t : Fin T) :
    (chainScenarioTree T hT).ancestors t = Finset.univ.filter (· ≤ t) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hs ↦ (chainScenarioTree T hT).stage_le_of_mem_ancestors hs, fun hs ↦ ?_⟩
  have hmem := (chainScenarioTree T hT).ancestorAtStage_mem_ancestors t s hs
  have hst := (chainScenarioTree T hT).stage_ancestorAtStage t s hs
  simpa using hst ▸ hmem

@[simp]
lemma chainScenarioTree_children {T : ℕ} (hT : 0 < T) (t : Fin T) (ht : t.val + 1 < T) :
    (chainScenarioTree T hT).children t = {⟨t.val + 1, ht⟩} := by
  ext m
  simp only [ScenarioTree.mem_children_iff, chainScenarioTree, Finset.mem_singleton]
  by_cases hm0 : m.val = 0
  · simp only [hm0, ↓reduceDIte]
    constructor
    · rintro ⟨hne, _⟩; exact absurd (Fin.ext hm0) hne
    · intro heq; exact absurd (congrArg Fin.val heq) (by simp [hm0])
  · simp only [hm0, ↓reduceDIte]
    constructor
    · rintro ⟨_, hpar⟩
      have hv := congrArg Fin.val hpar
      dsimp at hv
      exact Fin.ext (by dsimp; omega)
    · intro heq
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact ⟨fun h ↦ hm0 (congrArg Fin.val h), Fin.ext (by dsimp; omega)⟩

/-- Three-node carrier for a two-stage, two-branch scenario tree. -/
inductive TwoStageThreeNode
  | root
  | left
  | right
  deriving DecidableEq

/-- Explicit `Fintype` instance on `TwoStageThreeNode`. -/
instance instFintypeTwoStageThreeNode : Fintype TwoStageThreeNode where
  elems := {.root, .left, .right}
  complete := by rintro (_ | _ | _) <;> simp

/-- Canonical two-stage equal-probability two-branch scenario tree (`p_left = p_right = 1/2`). -/
noncomputable def twoStageTwoBranchTree : ScenarioTree 2 TwoStageThreeNode where
  hT := by decide
  root := .root
  stage := fun | .root => ⟨0, by decide⟩ | .left => ⟨1, by decide⟩ | .right => ⟨1, by decide⟩
  parent := fun _ ↦ .root
  prob := fun | .root => 1 | .left => 1 / 2 | .right => 1 / 2
  stage_root := rfl
  eq_root_of_stage_zero := by rintro (_ | _ | _) h <;> simp at h ⊢
  parent_root := rfl
  stage_parent := by rintro (_ | _ | _) h <;> first | exact absurd rfl h | rfl
  prob_pos := by rintro (_ | _ | _) <;> norm_num
  prob_root := rfl
  sum_children_prob := by
    rintro (_ | _ | _) h
    · rw [Finset.filter_congr_decidable]
      have hfilt : Finset.univ.filter
          (fun m : TwoStageThreeNode ↦ m ≠ .root ∧ (fun _ ↦ TwoStageThreeNode.root) m = .root) =
          {.left, .right} := by ext m; cases m <;> simp
      rw [hfilt]; norm_num
    · simp at h
    · simp at h

@[simp]
lemma twoStageTwoBranchTree_leaves : twoStageTwoBranchTree.leaves = {.left, .right} := by
  ext n; cases n <;> simp [twoStageTwoBranchTree]

@[simp]
lemma twoStageTwoBranchTree_children_root :
    twoStageTwoBranchTree.children .root = {.left, .right} := by
  ext n; cases n <;> simp [twoStageTwoBranchTree]

/-- Stagewise-independent (SI) demand pattern: at every non-final stage `t` (`t.val + 1 < T`), all
nodes in `tree.stageNodes t` share the exact same multiset of child demand vectors. -/
def IsStagewiseIndependentDemand {T N : ℕ} {V : Type*} [Fintype V] (tree : ScenarioTree T V)
    (demand : V → Fin N → ℝ) : Prop :=
  ∀ (t : Fin T), t.val + 1 < T → ∀ n ∈ tree.stageNodes t, ∀ m ∈ tree.stageNodes t,
    (tree.children n).val.map demand = (tree.children m).val.map demand

/-- Stagewise-dependent (SD) demand pattern: at every non-final stage `t` (`t.val + 1 < T`),
distinct nodes in `tree.stageNodes t` have distinct multisets of child demand vectors. -/
def IsStagewiseDependentDemand {T N : ℕ} {V : Type*} [Fintype V] (tree : ScenarioTree T V)
    (demand : V → Fin N → ℝ) : Prop :=
  ∀ (t : Fin T), t.val + 1 < T → ∀ n ∈ tree.stageNodes t, ∀ m ∈ tree.stageNodes t,
    n ≠ m → (tree.children n).val.map demand ≠ (tree.children m).val.map demand

/-- Whenever some non-final stage contains two distinct nodes, stagewise-dependent demand precludes
stagewise-independent demand. -/
lemma not_isStagewiseIndependentDemand_of_isStagewiseDependentDemand {T N : ℕ} {V : Type*}
    [Fintype V] {tree : ScenarioTree T V} {demand : V → Fin N → ℝ}
    (hSD : IsStagewiseDependentDemand tree demand)
    (hbranch : ∃ t : Fin T, t.val + 1 < T ∧ ∃ n ∈ tree.stageNodes t, ∃ m ∈ tree.stageNodes t,
      n ≠ m) :
    ¬ IsStagewiseIndependentDemand tree demand := by
  rcases hbranch with ⟨t, ht, n, hn, m, hm, hne⟩
  exact fun hSI ↦ hSD t ht n hn m hm hne (hSI t ht n hn m hm)

/-! ### Finite CVaR helper calculus for conditional scenario transitions -/

lemma sum_mul_le_rockafellarUryasev {Ω : Type*} [Fintype Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) (η : ℝ) :
    ∑ ω : Ω, q ω * Z ω ≤ η + (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - η) 0 := by
  have hinv_ge : 1 ≤ (1 - γ)⁻¹ := (one_le_inv₀ (sub_pos.mpr hγ.2)).mpr (by linarith [hγ.1])
  have hsum : ∑ ω : Ω, q ω * (Z ω - η) ≤ ∑ ω : Ω, q ω * ((1 - γ)⁻¹ * max (Z ω - η) 0) :=
    Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      ((le_max_left (Z ω - η) 0).trans (le_mul_of_one_le_left (le_max_right _ _) hinv_ge))
      (hq.nonneg ω)
  have hlhs : ∑ ω : Ω, q ω * (Z ω - η) = (∑ ω : Ω, q ω * Z ω) - η := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul]
  have hrhs : ∑ ω : Ω, q ω * ((1 - γ)⁻¹ * max (Z ω - η) 0) =
      (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - η) 0 := by
    simp_rw [← mul_assoc, mul_comm (q _) (1 - γ)⁻¹, mul_assoc, ← Finset.mul_sum]
  linarith

lemma finCVaR_le_rockafellarUryasev {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) (η : ℝ) :
    ProbabilityTheory.finCVaR q γ Z ≤ η + (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z ω - η) 0 := by
  rw [ProbabilityTheory.finCVaR_eq_sInf_rockafellarUryasev hq hγ Z]
  refine csInf_le ⟨∑ ω : Ω, q ω * Z ω, ?_⟩ ⟨η, rfl⟩
  rintro _ ⟨η', rfl⟩; exact sum_mul_le_rockafellarUryasev hq hγ Z η'

lemma sum_mul_le_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (Z : Ω → ℝ) :
    ∑ ω : Ω, q ω * Z ω ≤ ProbabilityTheory.finCVaR q γ Z := by
  rw [ProbabilityTheory.finCVaR_of_mem_Ioo q hγ Z]
  exact sum_mul_le_rockafellarUryasev hq hγ Z (ProbabilityTheory.finVaR q γ Z)

lemma finCVaR_const {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (c : ℝ) :
    ProbabilityTheory.finCVaR q γ (fun _ ↦ c) = c :=
  le_antisymm ((finCVaR_le_rockafellarUryasev hq hγ (fun _ ↦ c) c).trans_eq (by simp))
    ((by simp [← Finset.sum_mul, hq.sum_eq_one] : c = ∑ ω : Ω, q ω * c).trans_le
      (sum_mul_le_finCVaR hq hγ (fun _ ↦ c)))

lemma sum_mul_lt_finCVaR_iff_exists_ne {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ ω, 0 < q ω)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) :
    ∑ ω : Ω, q ω * Z ω < ProbabilityTheory.finCVaR q γ Z ↔ ∃ ω₁ ω₂ : Ω, Z ω₁ ≠ Z ω₂ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨ω₁, ω₂, hne⟩ ↦ ?_⟩
  · by_contra! hconst
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    have hZ : Z = fun _ ↦ Z ω₀ := funext fun ω ↦ hconst ω ω₀
    rw [hZ, finCVaR_const hq hγ, ← Finset.sum_mul, hq.sum_eq_one, one_mul] at hlt
    exact lt_irrefl _ hlt
  · refine lt_of_le_of_ne (sum_mul_le_finCVaR hq hγ Z) fun heq ↦ ?_
    set v := ProbabilityTheory.finVaR q γ Z
    have hinv_gt : 1 < (1 - γ)⁻¹ := (one_lt_inv₀ (sub_pos.mpr hγ.2)).mpr (by linarith [hγ.1])
    have hdiff : ∑ ω : Ω, q ω * (v - Z ω + (1 - γ)⁻¹ * max (Z ω - v) 0) = 0 := by
      have hexp : ∑ ω : Ω, q ω * (v - Z ω + (1 - γ)⁻¹ * max (Z ω - v) 0) =
          ProbabilityTheory.finCVaR q γ Z - ∑ ω : Ω, q ω * Z ω := by
        rw [ProbabilityTheory.finCVaR_of_mem_Ioo q hγ Z]
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hq.sum_eq_one, one_mul, ← mul_assoc, mul_comm (q _) (1 - γ)⁻¹,
          mul_assoc, ← Finset.mul_sum]; ring
      linarith
    have hterm_nn : ∀ ω : Ω, 0 ≤ q ω * (v - Z ω + (1 - γ)⁻¹ * max (Z ω - v) 0) := fun ω ↦ by
      refine mul_nonneg (hq.nonneg ω) ?_
      rcases le_total (Z ω) v with hle | hge
      · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, add_zero]; linarith
      · rw [max_eq_left (sub_nonneg.mpr hge)]; nlinarith
    have hall_eq : ∀ ω : Ω, Z ω = v := fun ω ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ ↦ hterm_nn ω').mp
        hdiff ω (Finset.mem_univ ω)
      have hinner := (mul_eq_zero.mp h0).resolve_left (hq_pos ω).ne'
      rcases lt_trichotomy (Z ω) v with hlt | heqv | hgt
      · rw [max_eq_right (sub_nonpos.mpr hlt.le), mul_zero, add_zero] at hinner; linarith
      · exact heqv
      · rw [max_eq_left (sub_nonneg.mpr hgt.le)] at hinner; nlinarith
    exact hne ((hall_eq ω₁).trans (hall_eq ω₂).symm)

lemma finCVaR_le_add_of_le_add {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {Z₁ Z₂ : Ω → ℝ} {c : ℝ} (hle : ∀ ω, Z₁ ω ≤ Z₂ ω + c) :
    ProbabilityTheory.finCVaR q γ Z₁ ≤ ProbabilityTheory.finCVaR q γ Z₂ + c := by
  set v := ProbabilityTheory.finVaR q γ Z₂
  have h1 := finCVaR_le_rockafellarUryasev hq hγ Z₁ (v + c)
  have hsum : ∑ ω : Ω, q ω * max (Z₁ ω - (v + c)) 0 ≤ ∑ ω : Ω, q ω * max (Z₂ ω - v) 0 :=
    Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
      (max_le_max_right 0 (by linarith [hle ω])) (hq.nonneg ω)
  have h2 : (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z₁ ω - (v + c)) 0 ≤
      (1 - γ)⁻¹ * ∑ ω : Ω, q ω * max (Z₂ ω - v) 0 :=
    mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (sub_pos.mpr hγ.2).le)
  rw [ProbabilityTheory.finCVaR_of_mem_Ioo q hγ Z₂]; linarith

lemma finCVaR_mono {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {Z₁ Z₂ : Ω → ℝ} (hle : ∀ ω, Z₁ ω ≤ Z₂ ω) :
    ProbabilityTheory.finCVaR q γ Z₁ ≤ ProbabilityTheory.finCVaR q γ Z₂ := by
  simpa using finCVaR_le_add_of_le_add hq hγ (c := 0) (by simpa using hle)

lemma continuous_finCVaR {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {q : Ω → ℝ} (hq : ProbabilityTheory.IsProbDist q) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (ProbabilityTheory.finCVaR q γ) := by
  rw [Metric.continuous_iff]
  intro Z₀ ε hε
  have hcont : Continuous (fun Z : Ω → ℝ ↦ ∑ ω : Ω, |Z ω - Z₀ ω|) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont Z₀ ε hε
  refine ⟨δ, hδ, fun Z hZ ↦ ?_⟩
  have hC := hball Z hZ
  simp only [sub_self, abs_zero, Finset.sum_const_zero, Real.dist_0_eq_abs] at hC
  set C := ∑ ω : Ω, |Z ω - Z₀ ω|
  have hω_le : ∀ ω : Ω, |Z ω - Z₀ ω| ≤ C := fun ω ↦
    Finset.single_le_sum (f := fun ω' ↦ |Z ω' - Z₀ ω'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ω)
  have hle₁ := finCVaR_le_add_of_le_add hq hγ (Z₁ := Z) (Z₂ := Z₀) (c := C)
    fun ω ↦ by linarith [hω_le ω, le_abs_self (Z ω - Z₀ ω)]
  have hle₂ := finCVaR_le_add_of_le_add hq hγ (Z₁ := Z₀) (Z₂ := Z) (c := C)
    fun ω ↦ by linarith [hω_le ω, neg_le_abs (Z ω - Z₀ ω)]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_abs_self C], by linarith [le_abs_self C]⟩

end Papers.arxiv_2411_01370
