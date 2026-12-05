module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "Hierarchical Clustering
   via Local Search", arXiv:2405.15983, https://arxiv.org/abs/2405.15983. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15983.Defs
public import Papers.arxiv_2405_15983.AverageLink
public import Papers.arxiv_2405_15983.InterchangeDistance
public import Papers.arxiv_2405_15983.IndexedTree
public import Papers.arxiv_2405_15983.DataStructure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2405_15983.LocalOptRevenue

/-!
# Concrete Non-Degenerate Witnesses (Figure 1, `n = 5`)

This module provides unconditional, non-degenerate joint-hypothesis witnesses on a 5-leaf
instance modeled on Figure 1 of Jowhari (`main.tex:205-248`), demonstrating both satisfiability
and genuine non-triviality (positive and negative instances) of `HCTree`, `IsAverageLinkTree`,
`IsLocallyOptimal`, `IsProfitableInterchange`, `interchangeDist`, `ValidDS`,
`queryBestInterchange`, and `updateDS`.

## Main definitions

* `fig1Weight`: non-constant, strictly positive off-diagonal symmetric similarity function on
  `Fin 5`.
* `fig1Tree`: the 5-leaf HC tree `((0, 1), (2, (3, 4)))` from Figure 1.
* `fig1SwappedTree`: the single-interchange neighbor `((0, 1), (3, (2, 4)))`.

## Main results

* `fig1Tree_isAverageLink`: `fig1Tree` is produced by agglomerative average link on `fig1Weight`.
* `fig1Tree_isLocallyOptimal`: `fig1Tree` is locally optimal for `fig1Weight`.
* `fig1SwappedTree_profitable_to_fig1Tree`: swapping `2` and `3` back strictly increases revenue
  by `2`, refuting local optimality and average-link membership of `fig1SwappedTree`.
* `fig1_interchangeDist_eq_one`: `interchangeDist fig1Tree fig1SwappedTree = 1`.
* `fig1Tree_data_structure_witness` and `fig1SwappedTree_data_structure_witness`: joint
  non-vacuity of `buildDS`, `queryBestInterchange` (both `none` and `some` branches), and
  `updateDS`.
-/

public section

namespace Papers.arxiv_2405_15983

/-- A non-constant, symmetric similarity function on `Fin 5` (`n = 5`) whose unique agglomerative
average-link hierarchy is Figure 1's tree `((0, 1), (2, (3, 4)))`:
`w(3, 4) = 5`, `w(0, 1) = 4`, `w(2, 3) = w(2, 4) = 3`, all other distinct pairs have weight `1`,
and diagonal entries are `0`. -/
def fig1Weight (i j : Fin 5) : ℝ :=
  if i = j then 0
  else if (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then 5
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 4
  else if (i = 2 ∧ (j = 3 ∨ j = 4)) ∨ ((i = 3 ∨ i = 4) ∧ j = 2) then 3
  else 1

theorem fig1Weight_symm (i j : Fin 5) : fig1Weight i j = fig1Weight j i := by
  fin_cases i <;> fin_cases j <;> simp [fig1Weight]

theorem fig1Weight_nonneg (i j : Fin 5) : 0 ≤ fig1Weight i j := by
  fin_cases i <;> fin_cases j <;> norm_num [fig1Weight]

private def l0 : UnorderedBTree (Fin 5) := .leaf 0
private def l1 : UnorderedBTree (Fin 5) := .leaf 1
private def l2 : UnorderedBTree (Fin 5) := .leaf 2
private def l3 : UnorderedBTree (Fin 5) := .leaf 3
private def l4 : UnorderedBTree (Fin 5) := .leaf 4
private def t01 : UnorderedBTree (Fin 5) := .node l0 l1
private def t34 : UnorderedBTree (Fin 5) := .node l3 l4
private def t234 : UnorderedBTree (Fin 5) := .node l2 t34
private def t24 : UnorderedBTree (Fin 5) := .node l2 l4
private def t324 : UnorderedBTree (Fin 5) := .node l3 t24

/-- The 5-leaf HC tree `((0, 1), (2, (3, 4)))` from Figure 1 (`main.tex:205-248`). -/
def fig1Tree : HCTree 5 where
  toUnorderedBTree := .node t01 t234
  leafCount_eq := by simp [t01, t234, t34, l0, l1, l2, l3, l4]
  leaves_eq_univ := by
    ext x
    fin_cases x <;> simp [t01, t234, t34, l0, l1, l2, l3, l4]

/-- The single-interchange neighbor `((0, 1), (3, (2, 4)))` of `fig1Tree`. -/
def fig1SwappedTree : HCTree 5 where
  toUnorderedBTree := .node t01 t324
  leafCount_eq := by simp [t01, t324, t24, l0, l1, l2, l3, l4]
  leaves_eq_univ := by
    ext x
    fin_cases x <;> simp [t01, t324, t24, l0, l1, l2, l3, l4]

private theorem cutWeight_fig1_leaves (s t : Finset (Fin 5)) :
    cutWeight fig1Weight s t = ∑ i ∈ s, ∑ j ∈ t, fig1Weight i j :=
  cutWeight_eq_sum fig1Weight s t

private theorem fig1_avgSim_t34_l0 : avgSim fig1Weight t34 l0 = 1 := by
  rw [avgSim_eq_div, cutWeight_fig1_leaves]
  have hleaves : t34.leaves = {3, 4} := by
    simp [t34, l3, l4]
  rw [hleaves]
  simp only [l0, UnorderedBTree.leaves_leaf, t34, l3, l4, UnorderedBTree.leafCount_node,
    UnorderedBTree.leafCount_leaf, Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]
  norm_num [fig1Weight]

private theorem fig1_avgSim_t34_l1 : avgSim fig1Weight t34 l1 = 1 := by
  rw [avgSim_eq_div, cutWeight_fig1_leaves]
  have hleaves : t34.leaves = {3, 4} := by
    simp [t34, l3, l4]
  rw [hleaves]
  simp only [l1, UnorderedBTree.leaves_leaf, t34, l3, l4, UnorderedBTree.leafCount_node,
    UnorderedBTree.leafCount_leaf, Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]
  norm_num [fig1Weight]

private theorem fig1_avgSim_t34_l2 : avgSim fig1Weight t34 l2 = 3 := by
  rw [avgSim_eq_div, cutWeight_fig1_leaves]
  have hleaves : t34.leaves = {3, 4} := by
    simp [t34, l3, l4]
  rw [hleaves]
  simp only [l2, UnorderedBTree.leaves_leaf, t34, l3, l4, UnorderedBTree.leafCount_node,
    UnorderedBTree.leafCount_leaf, Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]
  norm_num [fig1Weight]

private theorem fig1_avgSim_t01_l2 : avgSim fig1Weight t01 l2 = 1 := by
  rw [avgSim_eq_div, cutWeight_fig1_leaves]
  have hleaves : t01.leaves = {0, 1} := by
    simp [t01, l0, l1]
  rw [hleaves]
  simp only [l2, UnorderedBTree.leaves_leaf, t01, l0, l1, UnorderedBTree.leafCount_node,
    UnorderedBTree.leafCount_leaf, Finset.sum_singleton]
  rw [Finset.sum_pair (by decide)]
  norm_num [fig1Weight]

private theorem fig1_avgSim_t01_t34 : avgSim fig1Weight t01 t34 = 1 := by
  rw [avgSim_eq_div, cutWeight_fig1_leaves]
  have h01 : t01.leaves = {0, 1} := by simp [t01, l0, l1]
  have h34 : t34.leaves = {3, 4} := by simp [t34, l3, l4]
  rw [h01, h34]
  simp only [t01, t34, l0, l1, l3, l4, UnorderedBTree.leafCount_node,
    UnorderedBTree.leafCount_leaf]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  norm_num [fig1Weight]

private theorem leaf_ne_leaf {a b : Fin 5} (h : a ≠ b) :
    UnorderedBTree.leaf a ≠ UnorderedBTree.leaf b := by
  intro heq
  have ha : a ∈ (UnorderedBTree.leaf a).leaves := by simp
  rw [heq] at ha
  simp only [UnorderedBTree.leaves_leaf, Finset.mem_singleton] at ha
  exact h ha

private theorem t01_ne_t34 : t01 ≠ t34 := by
  intro h
  have h0 : (0 : Fin 5) ∈ t01.leaves := by simp [t01, l0, l1]
  rw [h] at h0
  simp [t34, l3, l4] at h0

private theorem t01_ne_t234 : t01 ≠ t234 := by
  intro h
  have hc := congrArg UnorderedBTree.leafCount h
  simp [t01, t234, t34, l0, l1, l2, l3, l4] at hc

/-- `fig1Tree` is an agglomerative average-link tree for `fig1Weight`. -/
theorem fig1Tree_isAverageLink : IsAverageLinkTree fig1Weight fig1Tree := by
  rw [isAverageLinkTree_iff]
  have hF0 : singletonForest 5 = {l0, l1, l2, l3, l4} := by
    ext t
    simp only [mem_singletonForest, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [l0, l1, l2, l3, l4]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  rw [hF0]
  have hstep1 : IsAverageLinkStep fig1Weight {l0, l1, l2, l3, l4} {t34, l0, l1, l2} := by
    refine IsAverageLinkStep.intro (t₁ := l3) (t₂ := l4) (by simp) (by simp)
      (leaf_ne_leaf (by decide)) ?_ ?_
    · intro u hu v hv _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        simp only [l0, l1, l2, l3, l4, avgSim_leaf_leaf] <;>
        norm_num [fig1Weight]
    · ext t
      simp only [t34, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      have hne03 : l0 ≠ l3 := leaf_ne_leaf (by decide)
      have hne04 : l0 ≠ l4 := leaf_ne_leaf (by decide)
      have hne13 : l1 ≠ l3 := leaf_ne_leaf (by decide)
      have hne14 : l1 ≠ l4 := leaf_ne_leaf (by decide)
      have hne23 : l2 ≠ l3 := leaf_ne_leaf (by decide)
      have hne24 : l2 ≠ l4 := leaf_ne_leaf (by decide)
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp [hne03, hne04, hne13, hne14, hne23, hne24]
      · rintro (rfl | ⟨h4, h3, rfl | rfl | rfl | rfl | rfl⟩) <;> simp_all
  have hstep2 : IsAverageLinkStep fig1Weight {t34, l0, l1, l2} {t01, t34, l2} := by
    refine IsAverageLinkStep.intro (t₁ := l0) (t₂ := l1) (by simp) (by simp)
      (leaf_ne_leaf (by decide)) ?_ ?_
    · intro u hu v hv huv
      have h01 : avgSim fig1Weight l0 l1 = 4 := by
        simp only [l0, l1, avgSim_leaf_leaf]; norm_num [fig1Weight]
      rw [h01]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
      · exact absurd rfl huv
      · rw [fig1_avgSim_t34_l0]; norm_num
      · rw [fig1_avgSim_t34_l1]; norm_num
      · rw [fig1_avgSim_t34_l2]; norm_num
      · rw [avgSim_comm fig1Weight_symm, fig1_avgSim_t34_l0]; norm_num
      · exact absurd rfl huv
      · simp only [l0, l1, avgSim_leaf_leaf]; norm_num [fig1Weight]
      · simp only [l0, l2, avgSim_leaf_leaf]; norm_num [fig1Weight]
      · rw [avgSim_comm fig1Weight_symm, fig1_avgSim_t34_l1]; norm_num
      · simp only [l1, l0, avgSim_leaf_leaf]; norm_num [fig1Weight]
      · exact absurd rfl huv
      · simp only [l1, l2, avgSim_leaf_leaf]; norm_num [fig1Weight]
      · rw [avgSim_comm fig1Weight_symm, fig1_avgSim_t34_l2]; norm_num
      · simp only [l2, l0, avgSim_leaf_leaf]; norm_num [fig1Weight]
      · simp only [l2, l1, avgSim_leaf_leaf]; norm_num [fig1Weight]
      · exact absurd rfl huv
    · ext t
      simp only [t01, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      have ht34_0 : t34 ≠ l0 := (UnorderedBTree.leaf_ne_node 0 l3 l4).symm
      have ht34_1 : t34 ≠ l1 := (UnorderedBTree.leaf_ne_node 1 l3 l4).symm
      have h20 : l2 ≠ l0 := leaf_ne_leaf (by decide)
      have h21 : l2 ≠ l1 := leaf_ne_leaf (by decide)
      constructor
      · rintro (rfl | rfl | rfl) <;> simp [ht34_0, ht34_1, h20, h21]
      · rintro (rfl | ⟨h1, h0, rfl | rfl | rfl | rfl⟩) <;> simp_all
  have hstep3 : IsAverageLinkStep fig1Weight {t01, t34, l2} {t234, t01} := by
    refine IsAverageLinkStep.intro (t₁ := l2) (t₂ := t34) (by simp) (by simp)
      (UnorderedBTree.leaf_ne_node 2 l3 l4) ?_ ?_
    · intro u hu v hv huv
      rw [avgSim_comm fig1Weight_symm l2 t34, fig1_avgSim_t34_l2]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · rw [fig1_avgSim_t01_t34]; norm_num
      · rw [fig1_avgSim_t01_l2]; norm_num
      · rw [avgSim_comm fig1Weight_symm, fig1_avgSim_t01_t34]; norm_num
      · exact absurd rfl huv
      · rw [fig1_avgSim_t34_l2]
      · rw [avgSim_comm fig1Weight_symm, fig1_avgSim_t01_l2]; norm_num
      · rw [avgSim_comm fig1Weight_symm, fig1_avgSim_t34_l2]
      · exact absurd rfl huv
    · ext t
      simp only [t234, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      have h01_2 : t01 ≠ l2 := (UnorderedBTree.leaf_ne_node 2 l0 l1).symm
      have h01_34 : t01 ≠ t34 := t01_ne_t34
      constructor
      · rintro (rfl | rfl) <;> simp [h01_2, h01_34]
      · rintro (rfl | ⟨h34, h2, rfl | rfl | rfl⟩) <;> simp_all
  have hstep4 : IsAverageLinkStep fig1Weight {t234, t01} {fig1Tree.toUnorderedBTree} := by
    refine IsAverageLinkStep.intro (t₁ := t01) (t₂ := t234) (by simp) (by simp) t01_ne_t234 ?_ ?_
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · rw [avgSim_comm fig1Weight_symm]
      · exact le_rfl
      · exact absurd rfl huv
    · ext t
      simp only [fig1Tree, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      tauto
  exact .step hstep1 (.step hstep2 (.step hstep3 (.step hstep4 (.done _))))

/-- `fig1Tree` is locally optimal for `fig1Weight` (via Lemma 6). -/
theorem fig1Tree_isLocallyOptimal : IsLocallyOptimal fig1Weight fig1Tree :=
  averageLink_isLocallyOptimal fig1Weight_symm fig1Tree_isAverageLink

/-- `fig1Tree` and `fig1SwappedTree` are linked by a single interchange step. -/
theorem fig1Tree_interchange_swapped : HCInterchange fig1Tree fig1SwappedTree := by
  rw [hcInterchange_iff]
  change InterchangeStep (t01.node t234) (t01.node t324)
  have h234 : t234 = (l4.node l3).node l2 := by
    simp only [t234, t34]
    rw [UnorderedBTree.node_comm l2, UnorderedBTree.node_comm l3 l4]
  have h324 : t324 = (l4.node l2).node l3 := by
    simp only [t324, t24]
    rw [UnorderedBTree.node_comm l3, UnorderedBTree.node_comm l2 l4]
  rw [h234, h324, UnorderedBTree.node_comm t01, UnorderedBTree.node_comm t01]
  exact InterchangeStep.cong t01 (.root l4 l3 l2)

/-- Exact revenue drop under the interchange `fig1Tree ↦ fig1SwappedTree`:
`mwRevenue fig1Weight fig1SwappedTree = mwRevenue fig1Weight fig1Tree - 2`. -/
theorem fig1SwappedTree_mwRevenue_eq :
    mwRevenue fig1Weight fig1SwappedTree = mwRevenue fig1Weight fig1Tree - 2 := by
  rw [mwRevenue_eq_treeMergeRev fig1Weight_symm fig1SwappedTree,
    mwRevenue_eq_treeMergeRev fig1Weight_symm fig1Tree]
  change treeMergeRev fig1Weight 5 (t01.node t324) =
    treeMergeRev fig1Weight 5 (t01.node t234) - 2
  have h234 : t234 = (l4.node l3).node l2 := by
    simp only [t234, t34]
    rw [UnorderedBTree.node_comm l2, UnorderedBTree.node_comm l3 l4]
  have h324 : t324 = (l4.node l2).node l3 := by
    simp only [t324, t24]
    rw [UnorderedBTree.node_comm l3, UnorderedBTree.node_comm l2 l4]
  have hu : ((l4.node l3).node l2).IsUniqueLeaf := by
    rw [← h234]
    exact (UnorderedBTree.isUniqueLeaf_node_iff.mp fig1Tree.isUniqueLeaf).2.1
  have hcong :
      treeMergeRev fig1Weight 5 (t01.node t324) - treeMergeRev fig1Weight 5 (t01.node t234) =
        treeMergeRev fig1Weight 5 ((l4.node l2).node l3) -
          treeMergeRev fig1Weight 5 ((l4.node l3).node l2) := by
    rw [UnorderedBTree.node_comm t01 t324, UnorderedBTree.node_comm t01 t234, h234, h324]
    exact InterchangeStep.treeMergeRev_cong_sub fig1Weight_symm 5 t01 (.root l4 l3 l2)
  have hroot := InterchangeStep.treeMergeRev_root_sub fig1Weight_symm 5 hu
  have hval :
      (l3.leafCount : ℝ) * cutWeight fig1Weight l4.leaves l2.leaves -
        (l2.leafCount : ℝ) * cutWeight fig1Weight l4.leaves l3.leaves = -2 := by
    simp only [l2, l3, l4, UnorderedBTree.leafCount_leaf, UnorderedBTree.leaves_leaf,
      cutWeight_singleton]
    norm_num [fig1Weight]
  linarith

/-- Moving from `fig1SwappedTree` to `fig1Tree` is a profitable interchange. -/
theorem fig1SwappedTree_profitable_to_fig1Tree :
    IsProfitableInterchange fig1Weight fig1SwappedTree fig1Tree :=
  IsProfitableInterchange.intro fig1Tree_interchange_swapped.symm
    (by linarith [fig1SwappedTree_mwRevenue_eq])

/-- `fig1SwappedTree` is NOT locally optimal (proving `IsLocallyOptimal` is non-trivial). -/
theorem fig1SwappedTree_not_locallyOptimal : ¬ IsLocallyOptimal fig1Weight fig1SwappedTree := by
  intro hopt
  have hle := hopt.le_of_interchange fig1Tree_interchange_swapped.symm
  linarith [fig1SwappedTree_mwRevenue_eq]

/-- `fig1SwappedTree` is NOT an average-link tree (proving `IsAverageLinkTree` is non-trivial). -/
theorem fig1SwappedTree_not_averageLink : ¬ IsAverageLinkTree fig1Weight fig1SwappedTree :=
  fun h ↦ fig1SwappedTree_not_locallyOptimal (averageLink_isLocallyOptimal fig1Weight_symm h)

/-- `fig1Tree` and `fig1SwappedTree` are distinct HC trees at interchange distance `1`. -/
theorem fig1_interchangeDist_eq_one : interchangeDist fig1Tree fig1SwappedTree = 1 := by
  have hne : fig1Tree ≠ fig1SwappedTree := by
    intro h
    have hrev := congrArg (mwRevenue fig1Weight) h
    linarith [fig1SwappedTree_mwRevenue_eq]
  have hle : interchangeDist fig1Tree fig1SwappedTree ≤ 1 :=
    interchangeDist_le_of_steps (.step fig1Tree_interchange_swapped (.zero _))
  have hne0 : interchangeDist fig1Tree fig1SwappedTree ≠ 0 := by
    intro h0
    exact hne (interchangeDist_eq_zero_iff.mp h0)
  omega

/-- Non-vacuity of the Section 5 data structure on a locally optimal 5-leaf instance:
`queryBestInterchange` returns `none`. -/
theorem fig1Tree_data_structure_witness :
    ∃ (it : IndexedTree 5) (ds : GreedyDS 5),
      IndexedTree.ValidTree it fig1Tree ∧
      ValidDS fig1Weight ds fig1Tree ∧
      (queryBestInterchange ds).ret = none := by
  obtain ⟨it, hv⟩ := IndexedTree.exists_indexedTree fig1Tree
  have hds := buildDS_valid hv fig1Weight_symm
  exact ⟨it, (buildDS it fig1Weight).ret, hv, hds,
    (queryBestInterchange_none_iff fig1Weight_symm hds).mpr fig1Tree_isLocallyOptimal⟩

/-- `fig1Tree` satisfies both the Main Theorem lower bound and the global upper bound on
`fig1Weight`. -/
theorem fig1Tree_revenue_bounds :
    ((5 - 2 : ℝ) / 3) * totalWeight fig1Weight ≤ mwRevenue fig1Weight fig1Tree ∧
    mwRevenue fig1Weight fig1Tree ≤ (5 - 2 : ℝ) * totalWeight fig1Weight :=
  ⟨locallyOptimal_mwRevenue_ge fig1Weight_symm fig1Tree_isLocallyOptimal,
    mwRevenue_le_optimal_upper_bound fig1Weight_nonneg fig1Tree⟩

/-- Non-vacuity of the Section 5 data structure on a non-locally-optimal 5-leaf instance:
`queryBestInterchange` returns `some mv`, and `updateDS` produces a valid data structure for a
strictly higher-revenue HC tree `T'`. -/
theorem fig1SwappedTree_data_structure_witness :
    ∃ (it : IndexedTree 5) (ds : GreedyDS 5) (mv : InterchangeMove 5) (T' : HCTree 5),
      IndexedTree.ValidTree it fig1SwappedTree ∧
      ValidDS fig1Weight ds fig1SwappedTree ∧
      (queryBestInterchange ds).ret = some mv ∧
      IsValidMove ds.tree mv ∧
      IsProfitableInterchange fig1Weight fig1SwappedTree T' ∧
      ValidDS fig1Weight (updateDS ds mv).ret T' := by
  obtain ⟨it, hv⟩ := IndexedTree.exists_indexedTree fig1SwappedTree
  let ds := (buildDS it fig1Weight).ret
  have hds : ValidDS fig1Weight ds fig1SwappedTree := buildDS_valid hv fig1Weight_symm
  cases hq : (queryBestInterchange ds).ret with
  | none =>
    exact absurd ((queryBestInterchange_none_iff fig1Weight_symm hds).mp hq)
      fig1SwappedTree_not_locallyOptimal
  | some mv =>
    obtain ⟨hmv, T₁, hprof₁, hvt₁, _⟩ := queryBestInterchange_some_spec fig1Weight_symm hds hq
    obtain ⟨T', hstep', _, hds'⟩ := updateDS_valid fig1Weight_symm hds hmv
    have heq_T : T' = T₁ := by
      have htree : (updateDS ds mv).ret.tree = applyMoveTree ds.tree mv := by
        cases h : moveEndpoints ds.tree mv with
        | none => rw [isValidMove_iff, h] at hmv; simp at hmv
        | some ep => exact updateDS_ret_tree_eq h
      have hvt' : IndexedTree.ValidTree (applyMoveTree ds.tree mv) T' := htree ▸ hds'.validTree
      exact HCTree.ext (hvt'.subtree_root.symm.trans hvt₁.subtree_root)
    have hgt : mwRevenue fig1Weight fig1SwappedTree < mwRevenue fig1Weight T' :=
      heq_T ▸ hprof₁.revenue_lt
    exact ⟨it, ds, mv, T', hv, hds, hq, hmv, IsProfitableInterchange.intro hstep' hgt, hds'⟩

end Papers.arxiv_2405_15983
