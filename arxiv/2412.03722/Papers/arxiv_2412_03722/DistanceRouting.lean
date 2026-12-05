module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alberto Japón, Justo Puerto,
   Peter Zhang, "Optimal probabilistic feature shifts for reclassification in tree ensembles",
   arXiv:2412.03722 (arXiv:2412.03722v1), https://arxiv.org/abs/2412.03722v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2412_03722.StochasticForest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distance-Based Leaf Routing, Big-$M$ Linearization, and the Firefighter Ensemble Example

This module proves the majority-voting, ancestor-routing, MINLP leaf-uniqueness, big-$M$
linearization, and stochastic single-tree optimality results for univariate classification tree
ensembles under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_03722.WeightedForest.sum_classVoteWeight`,
  `Papers.arxiv_2412_03722.WeightedForest.classifiesAs_bool_iff_weakMajorityVotes`.
- `Papers.arxiv_2412_03722.UnivariateTree.routedLeaf_eq_iff_ancestors`.
- `Papers.arxiv_2412_03722.eq_canonicalLeafIndicator_of_split_simplex`,
  `Papers.arxiv_2412_03722.HasLeftSplitMargin`,
  `Papers.arxiv_2412_03722.exists_isDistanceFSFeasible_iff`,
  `Papers.arxiv_2412_03722.isOptimalDistanceFS_iff_canonical`,
  `Papers.arxiv_2412_03722.isDistanceFSFeasible_iff_isDistanceBigMFeasible`.
- `Papers.arxiv_2412_03722.firefighterTree`, `Papers.arxiv_2412_03722.firefighterForest`,
  `Papers.arxiv_2412_03722.firefighterOptimalCandidate_isOptimalMaxPathProb`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`), `\eqref{cf:0}`,
`\eqref{c_1}`–`\eqref{c_4}`, and
`\label{fig:1}` (`fs_arxiv.tex:175-298`).

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

namespace WeightedForest

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq K]

/-- Distinct class labels induce disjoint subsets of voting trees at every feature vector $x$. -/
theorem disjoint_treesVotingFor (F : WeightedForest R_idx J K) {k₁ k₂ : K} (hne : k₁ ≠ k₂)
    (x : J → ℝ) : Disjoint (F.treesVotingFor k₁ x) (F.treesVotingFor k₂ x) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne ((mem_treesVotingFor.mp h₁).symm.trans
    (mem_treesVotingFor.mp h₂))

/-- The class vote weights across all classes sum to the total weight of the forest. -/
theorem sum_classVoteWeight [Fintype K] (F : WeightedForest R_idx J K) (x : J → ℝ) :
    ∑ k : K, F.classVoteWeight k x = ∑ r : R_idx, F.weight r := by
  classical
  simp_rw [classVoteWeight_apply]
  rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ F.disjoint_treesVotingFor hne x)]
  congr 1; ext r; simp [mem_treesVotingFor]

/-- In a unit-weighted forest, the vote weight of class $k$ equals its voting-tree count. -/
theorem classVoteWeight_eq_card_of_hasUnitWeights {F : WeightedForest R_idx J K}
    (hu : F.HasUnitWeights) (k : K) (x : J → ℝ) :
    F.classVoteWeight k x = ((F.treesVotingFor k x).card : ℝ) := by
  rw [classVoteWeight_apply]; simp [hasUnitWeights_iff.mp hu]

/-- A unit-weighted binary forest classifies $x$ as $k^*$ if and only if at least
`weakMajorityVotes (Fintype.card R_idx)` trees predict $k^*$. -/
theorem classifiesAs_bool_iff_weakMajorityVotes {F : WeightedForest R_idx J Bool}
    (hu : F.HasUnitWeights) (x : J → ℝ) (kStar : Bool) :
    F.ClassifiesAs x kStar ↔
      weakMajorityVotes (Fintype.card R_idx) ≤ (F.treesVotingFor kStar x).card := by
  classical
  have hpart : (F.treesVotingFor (!kStar) x).card + (F.treesVotingFor kStar x).card =
      Fintype.card R_idx := by
    rw [← Finset.card_union_of_disjoint (F.disjoint_treesVotingFor (Bool.not_ne_self kStar) x),
      show F.treesVotingFor (!kStar) x ∪ F.treesVotingFor kStar x = Finset.univ by
        ext r; simp only [Finset.mem_union, mem_treesVotingFor, Finset.mem_univ, iff_true]
        cases (F.tree r).predict x <;> cases kStar <;> simp, Finset.card_univ]
  rw [classifiesAs_iff, weakMajorityVotes_apply]
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · have hle := h (!kStar) (Bool.not_ne_self kStar)
    rw [F.classVoteWeight_eq_card_of_hasUnitWeights hu,
      F.classVoteWeight_eq_card_of_hasUnitWeights hu, Nat.cast_le] at hle; omega
  · obtain rfl : k = !kStar := by cases k <;> cases kStar <;> simp at hk ⊢
    rw [F.classVoteWeight_eq_card_of_hasUnitWeights hu,
      F.classVoteWeight_eq_card_of_hasUnitWeights hu, Nat.cast_le]; omega

end WeightedForest

namespace UnivariateTree

variable {J K : Type*}

private lemma routeFrom_ancestors_of_nodeDepth_le (T : UnivariateTree J K) (x : J → ℝ) :
    ∀ k u, nodeDepth u + k = T.depth → ∀ t ∈ branchNodes T.depth, nodeDepth u ≤ nodeDepth t →
      (T.toQueryTree.routeFrom k u x ∈ leftSubLeaves T.depth t →
        x (T.splitVar t) < T.threshold t) ∧
      (T.toQueryTree.routeFrom k u x ∈ rightSubLeaves T.depth t →
        T.threshold t ≤ x (T.splitVar t)) := by
  intro k; induction k with
  | zero => exact fun u _ t ht _ ↦ absurd (mem_branch_iff_lt.mp ht) (by omega)
  | succ k ih =>
    intro u hk t ht hle
    by_cases hdepth : nodeDepth u = nodeDepth t
    · by_cases htu : t = u
      · subst htu; have hk_sub : T.depth - 1 - nodeDepth t = k := by omega
        cases hbr : T.toQueryTree.branchLeft t x
        · have hR : T.toQueryTree.routeFrom (k + 1) t x ∈ rightSubLeaves T.depth t := by
            rw [QueryDecisionTree.routeFrom_succ, hbr, routeStepBool_false, rightSubLeaves_apply,
              hk_sub]; exact T.toQueryTree.routeFrom_mem_subtreeLeaves k (rightChild t) x
          exact ⟨fun hL ↦ absurd hR (Finset.disjoint_left.mp (disjoint_subLeaves T.depth t) hL),
            fun _ ↦ (T.toQueryTree_branchLeft_eq_false t x).mp hbr⟩
        · have hL : T.toQueryTree.routeFrom (k + 1) t x ∈ leftSubLeaves T.depth t := by
            rw [QueryDecisionTree.routeFrom_succ, hbr, routeStepBool_true, leftSubLeaves_apply,
              hk_sub]; exact T.toQueryTree.routeFrom_mem_subtreeLeaves k (leftChild t) x
          exact ⟨fun _ ↦ (T.toQueryTree_branchLeft_eq_true t x).mp hbr,
            fun hR ↦ absurd hR (Finset.disjoint_left.mp (disjoint_subLeaves T.depth t) hL)⟩
      · have hnot : T.toQueryTree.routeFrom (k + 1) u x ∉ subLeaves T.depth t := fun hmem ↦ by
          rw [subLeaves_apply, show T.depth - nodeDepth t = k + 1 by omega] at hmem
          exact Finset.disjoint_left.mp (disjoint_subtreeLeaves (k + 1) htu) hmem
            (T.toQueryTree.routeFrom_mem_subtreeLeaves (k + 1) u x)
        exact ⟨fun hL ↦ absurd (union_subLeaves ht ▸ Finset.mem_union_left _ hL) hnot,
          fun hR ↦ absurd (union_subLeaves ht ▸ Finset.mem_union_right _ hR) hnot⟩
    · have := nodeDepth_routeStepBool (T.toQueryTree.branchLeft u x) u
      rw [QueryDecisionTree.routeFrom_succ]; exact ih _ (by omega) t ht (by omega)

private lemma routeFrom_eq_of_ancestors (T : UnivariateTree J K) (x : J → ℝ) {l : ℕ}
    (hL : ∀ t ∈ leftAncestors T.depth l, x (T.splitVar t) < T.threshold t)
    (hR : ∀ t ∈ rightAncestors T.depth l, T.threshold t ≤ x (T.splitVar t)) :
    ∀ k u, nodeDepth u + k = T.depth → l ∈ subtreeLeaves k u →
      T.toQueryTree.routeFrom k u x = l := by
  intro k; induction k with
  | zero => intro u _ hl; simp [QueryDecisionTree.routeFrom_zero,
      Finset.mem_singleton.mp (subtreeLeaves_zero u ▸ hl)]
  | succ k ih =>
    intro u hk hl
    have hu : u ∈ branchNodes T.depth := mem_branch_iff_lt.mpr (by omega)
    have hk_sub : T.depth - 1 - nodeDepth u = k := by omega
    rcases Finset.mem_union.mp (subtreeLeaves_succ k u ▸ hl) with hlL | hlR
    · rw [QueryDecisionTree.routeFrom_succ, (T.toQueryTree_branchLeft_eq_true u x).mpr
        (hL u (mem_leftAncestors.mpr ⟨hu, by rwa [leftSubLeaves_apply, hk_sub]⟩)),
        routeStepBool_true]
      exact ih (leftChild u) (by rw [depth_leftChild]; omega) hlL
    · rw [QueryDecisionTree.routeFrom_succ, (T.toQueryTree_branchLeft_eq_false u x).mpr
        (hR u (mem_rightAncestors.mpr ⟨hu, by rwa [rightSubLeaves_apply, hk_sub]⟩)),
        routeStepBool_false]
      exact ih (rightChild u) (by rw [depth_rightChild]; omega) hlR

/-- A feature vector $x$ routes to leaf $l \in \mathcal{L}_D$ in $T$ if and only if $x$ satisfies
the strict left-branch inequality at every left ancestor of $l$ and the weak right-branch
inequality at every right ancestor of $l$. -/
theorem routedLeaf_eq_iff_ancestors (T : UnivariateTree J K) (x : J → ℝ) {l : ℕ}
    (hl : l ∈ leafNodes T.depth) :
    T.routedLeaf x = l ↔
      (∀ t ∈ leftAncestors T.depth l, x (T.splitVar t) < T.threshold t) ∧
      (∀ t ∈ rightAncestors T.depth l, T.threshold t ≤ x (T.splitVar t)) := by
  have hroute : T.routedLeaf x = T.toQueryTree.routeFrom T.depth 0 x := by
    rw [T.routedLeaf_apply, QueryDecisionTree.routedLeaf_apply, T.toQueryTree_depth]
  refine ⟨?_, fun ⟨hL, hR⟩ ↦ hroute.trans (routeFrom_eq_of_ancestors T x hL hR T.depth 0
    (by rw [nodeDepth_zero, zero_add]) (by rwa [subtreeLeaves_root]))⟩
  rintro rfl
  have h0 := routeFrom_ancestors_of_nodeDepth_le T x T.depth 0 (by rw [nodeDepth_zero, zero_add])
  exact ⟨fun t ht ↦ (h0 t (mem_leftAncestors.mp ht).1 (Nat.zero_le _)).1
      (hroute ▸ (mem_leftAncestors.mp ht).2),
    fun t ht ↦ (h0 t (mem_rightAncestors.mp ht).1 (Nat.zero_le _)).2
      (hroute ▸ (mem_rightAncestors.mp ht).2)⟩

end UnivariateTree

section DistanceRoutingBase

variable {R_idx J K : Type*}

/-- Under leaf-simplex and binary integrality constraints, every tree $r$ admits a unique leaf
$l \in \mathcal{L}_{D_r}$ with $z_l^r = 1$. -/
theorem existsUnique_leaf_of_isLeafSimplexFeasible {F : WeightedForest R_idx J K}
    {cand : DistanceFSCandidate R_idx J} (h : IsLeafSimplexFeasible F cand) (r : R_idx) :
    ∃! l, l ∈ leafNodes (F.tree r).depth ∧ cand.z r l = 1 := by
  obtain ⟨hsum, hbin⟩ := isLeafSimplexFeasible_iff.mp h
  have hnonneg : ∀ l ∈ leafNodes (F.tree r).depth, 0 ≤ cand.z r l := fun l hl ↦ by
    rcases isBinaryVal_iff.mp (hbin r l hl) with h0 | h1 <;> linarith
  obtain ⟨l₀, hl₀, hz₀⟩ : ∃ l, l ∈ leafNodes (F.tree r).depth ∧ cand.z r l = 1 := by
    by_contra! hall
    have h0 := Finset.sum_eq_zero fun l hl ↦
      (isBinaryVal_iff.mp (hbin r l hl)).resolve_right (hall l hl)
    linarith [hsum r]
  refine ⟨l₀, ⟨hl₀, hz₀⟩, fun l₁ ⟨hl₁, hz₁⟩ ↦ ?_⟩
  by_contra hne
  have hsub : ({l₁, l₀} : Finset ℕ) ⊆ leafNodes (F.tree r).depth := by
    intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hl₁
    · exact Finset.mem_singleton.mp hu ▸ hl₀
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ ↦ hnonneg u hu)
  rw [Finset.sum_pair hne, hz₁, hz₀, hsum r] at hle; linarith

/-- Under positive left-split margin $\varepsilon > 0$, split feasibility, and leaf-simplex
feasibility, every leaf indicator agrees with `canonicalLeafIndicator`. -/
theorem eq_canonicalLeafIndicator_of_split_simplex {F : WeightedForest R_idx J K} {ε : ℝ}
    {cand : DistanceFSCandidate R_idx J} (hε : 0 < ε) (hL : IsLeftSplitFeasible F ε cand)
    (hR : IsRightSplitFeasible F cand) (hS : IsLeafSimplexFeasible F cand) (r : R_idx) {l : ℕ}
    (hl : l ∈ leafNodes (F.tree r).depth) : cand.z r l = canonicalLeafIndicator F cand.x r l := by
  obtain ⟨l₀, ⟨hl₀, hz₀⟩, huniq⟩ := existsUnique_leaf_of_isLeafSimplexFeasible hS r
  have hroute : (F.tree r).routedLeaf cand.x = l₀ :=
    ((F.tree r).routedLeaf_eq_iff_ancestors cand.x hl₀).mpr
      ⟨fun t htL ↦ by
        have h := isLeftSplitFeasible_iff.mp hL r l₀ hl₀ t htL; rw [hz₀] at h; linarith,
       fun t htR ↦ by
        have h := isRightSplitFeasible_iff.mp hR r l₀ hl₀ t htR; rw [hz₀] at h; linarith⟩
  rw [canonicalLeafIndicator_apply, hroute]; split_ifs with heq
  · exact heq ▸ hz₀
  · exact (isBinaryVal_iff.mp ((isLeafSimplexFeasible_iff.mp hS).2 r l hl)).resolve_right
      fun h1 ↦ heq (huniq l ⟨hl, h1⟩).symm

/-- Under positive margin $\varepsilon > 0$, split feasibility, and leaf-simplex feasibility, the
routed leaf of `cand.x` in tree $r$ carries indicator value $1$. -/
theorem z_routedLeaf_eq_one_of_split_simplex {F : WeightedForest R_idx J K} {ε : ℝ}
    {cand : DistanceFSCandidate R_idx J} (hε : 0 < ε) (hL : IsLeftSplitFeasible F ε cand)
    (hR : IsRightSplitFeasible F cand) (hS : IsLeafSimplexFeasible F cand) (r : R_idx) :
    cand.z r ((F.tree r).routedLeaf cand.x) = 1 := by
  rw [eq_canonicalLeafIndicator_of_split_simplex hε hL hR hS r
    ((F.tree r).routedLeaf_mem_leafNodes cand.x)]
  exact canonicalLeafIndicator_eq_one_of_eq rfl

/-- Summing `canonicalLeafIndicator F x r` over the class-$k$ leaves of tree $r$ yields $1$ if
tree $r$ predicts $k$ on $x$ and $0$ otherwise. -/
theorem sum_classLeaves_canonicalLeafIndicator [DecidableEq K] (F : WeightedForest R_idx J K)
    (x : J → ℝ) (r : R_idx) (k : K) :
    ∑ l ∈ (F.tree r).classLeaves k, canonicalLeafIndicator F x r l =
      if (F.tree r).predict x = k then 1 else 0 := by
  simp_rw [canonicalLeafIndicator_apply]; rw [Finset.sum_ite_eq]
  simp [UnivariateTree.mem_classLeaves, (F.tree r).routedLeaf_mem_leafNodes x]

/-- Margin condition $x_{v_t^r} \le c_t^r - \varepsilon$ along all left ancestors of the routed
leaf of $x$ in every tree $r$ of the forest. -/
def HasLeftSplitMargin (F : WeightedForest R_idx J K) (ε : ℝ) (x : J → ℝ) : Prop :=
  ∀ r, ∀ t ∈ leftAncestors (F.tree r).depth ((F.tree r).routedLeaf x),
    x ((F.tree r).splitVar t) ≤ (F.tree r).threshold t - ε
lemma hasLeftSplitMargin_def (F : WeightedForest R_idx J K) (ε : ℝ) (x : J → ℝ) :
    HasLeftSplitMargin F ε x ↔
      ∀ r, ∀ t ∈ leftAncestors (F.tree r).depth ((F.tree r).routedLeaf x),
        x ((F.tree r).splitVar t) ≤ (F.tree r).threshold t - ε := by rfl
@[simp, grind =] lemma hasLeftSplitMargin_iff {F : WeightedForest R_idx J K} {ε : ℝ} {x : J → ℝ} :
    HasLeftSplitMargin F ε x ↔
      ∀ r, ∀ t ∈ leftAncestors (F.tree r).depth ((F.tree r).routedLeaf x),
        x ((F.tree r).splitVar t) ≤ (F.tree r).threshold t - ε := by rfl

/-- At any inactive leaf $z_l^r = 0$, the nonlinear left-ancestor split constraint forces the
threshold bound $\varepsilon \le c_t^r$. -/
theorem threshold_ge_eps_of_leftSplit_zero {F : WeightedForest R_idx J K} {ε : ℝ}
    {cand : DistanceFSCandidate R_idx J} (hL : IsLeftSplitFeasible F ε cand) {r : R_idx} {l t : ℕ}
    (hl : l ∈ leafNodes (F.tree r).depth) (ht : t ∈ leftAncestors (F.tree r).depth l)
    (hz : cand.z r l = 0) : ε ≤ (F.tree r).threshold t := by
  have hle := isLeftSplitFeasible_iff.mp hL r l hl t ht; rw [hz, mul_zero] at hle; linarith

end DistanceRoutingBase

section DistanceRoutingEquivalence

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq K]

private lemma sum_weight_canonicalLeafIndicator_eq_classVoteWeight (F : WeightedForest R_idx J K)
    (x : J → ℝ) (k : K) : ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves k,
      F.weight r * canonicalLeafIndicator F x r l = F.classVoteWeight k x := by
  rw [WeightedForest.classVoteWeight_apply, WeightedForest.treesVotingFor_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.mul_sum, sum_classLeaves_canonicalLeafIndicator, mul_ite, mul_one, mul_zero]

/-- Under positive margin $\varepsilon > 0$, split feasibility, and leaf-simplex feasibility, the
MINLP weighted leaf-vote sum for class $k$ equals `F.classVoteWeight k cand.x`. -/
theorem majorityVoteSum_eq_classVoteWeight {F : WeightedForest R_idx J K} {ε : ℝ}
    {cand : DistanceFSCandidate R_idx J} (hε : 0 < ε) (hL : IsLeftSplitFeasible F ε cand)
    (hR : IsRightSplitFeasible F cand) (hS : IsLeafSimplexFeasible F cand) (k : K) :
    ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves k, F.weight r * cand.z r l =
      F.classVoteWeight k cand.x := by
  rw [← sum_weight_canonicalLeafIndicator_eq_classVoteWeight F cand.x k]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  rw [eq_canonicalLeafIndicator_of_split_simplex hε hL hR hS r
    ((F.tree r).classLeaves_subset_leafNodes k hl)]

/-- Every feasible candidate for the distance-based MINLP with $\varepsilon > 0$ is classified by
the forest into the target class $k^*$. -/
theorem classifiesAs_of_isDistanceFSFeasible {F : WeightedForest R_idx J K} {ε : ℝ} {kStar : K}
    {cand : DistanceFSCandidate R_idx J} (hε : 0 < ε) (h : IsDistanceFSFeasible F ε kStar cand) :
    F.ClassifiesAs cand.x kStar := by
  obtain ⟨hL, hR, hS, hM⟩ := isDistanceFSFeasible_iff.mp h
  refine WeightedForest.classifiesAs_iff.mpr fun k hk ↦ ?_
  rw [← majorityVoteSum_eq_classVoteWeight hε hL hR hS k,
    ← majorityVoteSum_eq_classVoteWeight hε hL hR hS kStar]
  exact isMajorityVoteFeasible_iff.mp hM k hk

/-- Under strict threshold margin `F.HasThresholdMargin ε`, any feature shift $x$ satisfying
`HasLeftSplitMargin F ε x` and `F.ClassifiesAs x kStar` yields a feasible MINLP candidate via
`canonicalLeafIndicator F x`. -/
theorem isDistanceFSFeasible_canonical {F : WeightedForest R_idx J K} {ε : ℝ} {kStar : K}
    {x : J → ℝ} (hm : F.HasThresholdMargin ε) (hmargin : HasLeftSplitMargin F ε x)
    (hclass : F.ClassifiesAs x kStar) :
    IsDistanceFSFeasible F ε kStar ⟨x, canonicalLeafIndicator F x⟩ := by
  refine isDistanceFSFeasible_iff.mpr ⟨isLeftSplitFeasible_iff.mpr fun r l hl t htL ↦ ?_,
    isRightSplitFeasible_iff.mpr fun r l hl t htR ↦ ?_,
    isLeafSimplexFeasible_iff.mpr ⟨fun r ↦ sum_canonicalLeafIndicator F x r,
      fun r l _ ↦ isBinaryVal_canonicalLeafIndicator F x r l⟩,
    isMajorityVoteFeasible_iff.mpr fun k hk ↦ ?_⟩
  · simp only [canonicalLeafIndicator_apply]; split_ifs with heq
    · subst heq; rw [mul_one]; exact hasLeftSplitMargin_iff.mp hmargin r t htL
    · linarith [WeightedForest.hasThresholdMargin_iff.mp hm r l hl t
        (leftAncestors_union_rightAncestors (F.tree r).depth l ▸ Finset.mem_union_left _ htL)]
  · simp only [canonicalLeafIndicator_apply]; split_ifs with heq
    · linarith [(((F.tree r).routedLeaf_eq_iff_ancestors x hl).mp heq).2 t htR]
    · simp
  · simp only [sum_weight_canonicalLeafIndicator_eq_classVoteWeight]
    exact WeightedForest.classifiesAs_iff.mp hclass k hk

private lemma hasLeftSplitMargin_of_isDistanceFSFeasible {F : WeightedForest R_idx J K} {ε : ℝ}
    {kStar : K} {cand : DistanceFSCandidate R_idx J} (hε : 0 < ε)
    (h : IsDistanceFSFeasible F ε kStar cand) : HasLeftSplitMargin F ε cand.x := by
  obtain ⟨hL, hR, hS, _⟩ := isDistanceFSFeasible_iff.mp h
  refine hasLeftSplitMargin_iff.mpr fun r t htL ↦ ?_
  have hle := isLeftSplitFeasible_iff.mp hL r ((F.tree r).routedLeaf cand.x)
    ((F.tree r).routedLeaf_mem_leafNodes cand.x) t htL
  rwa [z_routedLeaf_eq_one_of_split_simplex hε hL hR hS r, mul_one] at hle

/-- Under $\varepsilon > 0$ and `F.HasThresholdMargin ε`, a feature vector $x$ admits a feasible
leaf-indicator assignment $z$ in the distance-based MINLP if and only if $F$ classifies $x$ as
$k^*$ with left-ancestor margin $\varepsilon$. -/
theorem exists_isDistanceFSFeasible_iff {F : WeightedForest R_idx J K} {ε : ℝ} {kStar : K}
    {x : J → ℝ} (hε : 0 < ε) (hm : F.HasThresholdMargin ε) :
    (∃ z : R_idx → ℕ → ℝ, IsDistanceFSFeasible F ε kStar ⟨x, z⟩) ↔
      F.ClassifiesAs x kStar ∧ HasLeftSplitMargin F ε x :=
  ⟨fun ⟨_, hfeas⟩ ↦ ⟨classifiesAs_of_isDistanceFSFeasible hε hfeas,
    hasLeftSplitMargin_of_isDistanceFSFeasible hε hfeas⟩,
   fun ⟨hclass, hmargin⟩ ↦
    ⟨canonicalLeafIndicator F x, isDistanceFSFeasible_canonical hm hmargin hclass⟩⟩

private lemma isDistanceFSFeasible_of_leaf_congr {F : WeightedForest R_idx J K} {ε : ℝ}
    {kStar : K} {cand₁ cand₂ : DistanceFSCandidate R_idx J} (hx : cand₁.x = cand₂.x)
    (hz : ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, cand₁.z r l = cand₂.z r l)
    (h₁ : IsDistanceFSFeasible F ε kStar cand₁) : IsDistanceFSFeasible F ε kStar cand₂ := by
  obtain ⟨hL, hR, hS, hM⟩ := isDistanceFSFeasible_iff.mp h₁
  obtain ⟨hsum, hbin⟩ := isLeafSimplexFeasible_iff.mp hS
  refine isDistanceFSFeasible_iff.mpr ⟨isLeftSplitFeasible_iff.mpr fun r l hl t htL ↦ by
      rw [← hx, ← hz r l hl]; exact isLeftSplitFeasible_iff.mp hL r l hl t htL,
    isRightSplitFeasible_iff.mpr fun r l hl t htR ↦ by
      rw [← hx, ← hz r l hl]; exact isRightSplitFeasible_iff.mp hR r l hl t htR,
    isLeafSimplexFeasible_iff.mpr ⟨fun r ↦ by
        rw [← hsum r]; exact Finset.sum_congr rfl fun l hl ↦ (hz r l hl).symm,
      fun r l hl ↦ hz r l hl ▸ hbin r l hl⟩,
    isMajorityVoteFeasible_iff.mpr fun k hk ↦ ?_⟩
  have hcongr (c : K) : ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves c, F.weight r * cand₂.z r l =
      ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves c, F.weight r * cand₁.z r l :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l hl ↦ by
      rw [hz r l ((F.tree r).classLeaves_subset_leafNodes c hl)]
  rw [hcongr k, hcongr kStar]; exact isMajorityVoteFeasible_iff.mp hM k hk

/-- Under $\varepsilon > 0$ and `F.HasThresholdMargin ε`, `IsOptimalDistanceFS` is equivalent to
canonical leaf-routing agreement on leaves together with minimum-cost optimality over all feature
shifts classified as $k^*$ with left-split margin $\varepsilon$. -/
theorem isOptimalDistanceFS_iff_canonical {F : WeightedForest R_idx J K}
    {cost : (J → ℝ) → (J → ℝ) → ℝ} {x₀ : J → ℝ} {ε : ℝ} {kStar : K}
    {candStar : DistanceFSCandidate R_idx J} (hε : 0 < ε) (hm : F.HasThresholdMargin ε) :
    IsOptimalDistanceFS F cost x₀ ε kStar candStar ↔
      (∀ r, ∀ l ∈ leafNodes (F.tree r).depth,
        candStar.z r l = canonicalLeafIndicator F candStar.x r l) ∧
      F.ClassifiesAs candStar.x kStar ∧ HasLeftSplitMargin F ε candStar.x ∧
      (∀ x : J → ℝ, F.ClassifiesAs x kStar ∧ HasLeftSplitMargin F ε x →
        cost x₀ candStar.x ≤ cost x₀ x) := by
  rw [isOptimalDistanceFS_def]
  refine ⟨fun ⟨hfeas, hopt⟩ ↦ ?_, fun ⟨hz, hclass, hmargin, hopt⟩ ↦ ?_⟩
  · obtain ⟨hL, hR, hS, _⟩ := isDistanceFSFeasible_iff.mp hfeas
    exact ⟨fun r l hl ↦ eq_canonicalLeafIndicator_of_split_simplex hε hL hR hS r hl,
      classifiesAs_of_isDistanceFSFeasible hε hfeas,
      hasLeftSplitMargin_of_isDistanceFSFeasible hε hfeas, fun x ⟨hxc, hxm⟩ ↦
        hopt ⟨x, canonicalLeafIndicator F x⟩ (isDistanceFSFeasible_canonical hm hxm hxc)⟩
  · exact ⟨isDistanceFSFeasible_of_leaf_congr (cand₁ := ⟨candStar.x,
      canonicalLeafIndicator F candStar.x⟩) rfl (fun r l hl ↦ (hz r l hl).symm)
      (isDistanceFSFeasible_canonical hm hmargin hclass), fun cand hcand ↦
      hopt cand.x ⟨classifiesAs_of_isDistanceFSFeasible hε hcand,
        hasLeftSplitMargin_of_isDistanceFSFeasible hε hcand⟩⟩

/-- On normalized feature vectors $x \in [0, 1]^J$ under strict threshold margin
`F.HasThresholdMargin ε`, the bilinear MINLP distance formulation and its big-$M$ linearization
have identical feasible sets. -/
theorem isDistanceFSFeasible_iff_isDistanceBigMFeasible {F : WeightedForest R_idx J K} {ε : ℝ}
    {kStar : K} {cand : DistanceFSCandidate R_idx J} (hx : IsNormalizedSample cand.x)
    (hm : F.HasThresholdMargin ε) :
    IsDistanceFSFeasible F ε kStar cand ↔ IsDistanceBigMFeasible F ε kStar cand := by
  rw [isDistanceFSFeasible_iff, isDistanceBigMFeasible_iff]
  have hx_b := (isNormalizedSample_iff cand.x).mp hx
  have hmargin (r : R_idx) {l t : ℕ} (hl : l ∈ leafNodes (F.tree r).depth)
      (htL : t ∈ leftAncestors (F.tree r).depth l) :=
    WeightedForest.hasThresholdMargin_iff.mp hm r l hl t
      (leftAncestors_union_rightAncestors (F.tree r).depth l ▸ Finset.mem_union_left _ htL)
  refine ⟨fun ⟨hL, hR, hS, hM⟩ ↦ ⟨fun r l hl t htL ↦ ?_, fun r l hl t htR ↦ ?_, hS, hM⟩,
    fun ⟨hBM_L, hBM_R, hS, hM⟩ ↦ ⟨isLeftSplitFeasible_iff.mpr fun r l hl t htL ↦ ?_,
      isRightSplitFeasible_iff.mpr fun r l hl t htR ↦ ?_, hS, hM⟩⟩
  · rcases isBinaryVal_iff.mp ((isLeafSimplexFeasible_iff.mp hS).2 r l hl) with hz0 | hz1
    · linarith [(hx_b ((F.tree r).splitVar t)).2, hmargin r hl htL]
    · have hle := isLeftSplitFeasible_iff.mp hL r l hl t htL; rw [hz1] at hle ⊢; linarith
  · rcases isBinaryVal_iff.mp ((isLeafSimplexFeasible_iff.mp hS).2 r l hl) with hz0 | hz1
    · rw [hz0, mul_zero]; exact (hx_b ((F.tree r).splitVar t)).1
    · have hge := isRightSplitFeasible_iff.mp hR r l hl t htR; rw [hz1] at hge ⊢; linarith
  · rcases isBinaryVal_iff.mp ((isLeafSimplexFeasible_iff.mp hS).2 r l hl) with hz0 | hz1
    · rw [hz0, mul_zero]; linarith [hmargin r hl htL]
    · have hle := hBM_L r l hl t htL; rw [hz1] at hle ⊢; linarith
  · rcases isBinaryVal_iff.mp ((isLeafSimplexFeasible_iff.mp hS).2 r l hl) with hz0 | hz1
    · rw [hz0, mul_zero]
    · have hge := hBM_R r l hl t htR; rw [hz1] at hge ⊢; linarith

end DistanceRoutingEquivalence

section FirefighterExample

/-- Depth-$2$ univariate classification tree for the firefighter academy entrance exam on strength
score (`0`) and aerobic score (`1`), testing $S \ge 7$ at root `0`, $A \ge 8$ at left child `1`,
and $A \ge 6$ at right child `2`, with acceptance (`true`) at leaves `4` and `6`. -/
noncomputable def firefighterTree : UnivariateTree (Fin 2) Bool :=
  { depth := 2, splitVar := fun t ↦ if t = 0 then 0 else 1
    threshold := fun t ↦ if t = 0 then 7 else if t = 1 then 8 else 6
    leafClass := fun l ↦ decide (l = 4 ∨ l = 6) }
lemma firefighterTree_def : firefighterTree =
    { depth := 2, splitVar := fun t ↦ if t = 0 then 0 else 1
      threshold := fun t ↦ if t = 0 then 7 else if t = 1 then 8 else 6
      leafClass := fun l ↦ decide (l = 4 ∨ l = 6) } := by rfl
@[simp] lemma firefighterTree_depth : firefighterTree.depth = 2 := by rfl
@[simp] lemma firefighterTree_splitVar (t : ℕ) :
    firefighterTree.splitVar t = if t = 0 then 0 else 1 := by rfl
@[simp] lemma firefighterTree_threshold (t : ℕ) :
    firefighterTree.threshold t = if t = 0 then 7 else if t = 1 then 8 else 6 := by rfl
@[simp] lemma firefighterTree_leafClass (l : ℕ) :
    firefighterTree.leafClass l = decide (l = 4 ∨ l = 6) := by rfl

/-- Single-tree stochastic classification forest for the firefighter entrance exam with unit tree
weight, per-feature effort cap $E = 1$, total effort budget $\eta = 1$, baseline right-branch
probabilities $(2/5, 3/10, 2/5)$, and unit-effort right-branch probabilities $(1/2, 3/5, 4/5)$. -/
noncomputable def firefighterForest : StochasticForest Unit (Fin 2) Bool where
  forest := { tree := fun _ ↦ firefighterTree, weight := fun _ ↦ 1 }
  maxUnitEffort := 1
  budget := 1
  baseProb := fun _ l t ↦
    let p : ℝ := if t = 0 then 2 / 5 else if t = 1 then 3 / 10 else 2 / 5
    if l ∈ rightSubLeaves 2 t then p else 1 - p
  effortProb := fun _ l t e ↦
    let p : ℝ := if e = 0 then (if t = 0 then 2 / 5 else if t = 1 then 3 / 10 else 2 / 5)
      else (if t = 0 then 1 / 2 else if t = 1 then 3 / 5 else 4 / 5)
    if l ∈ rightSubLeaves 2 t then p else 1 - p
lemma firefighterForest_def : firefighterForest =
    { forest := { tree := fun _ ↦ firefighterTree, weight := fun _ ↦ 1 }
      maxUnitEffort := 1, budget := 1
      baseProb := fun _ l t ↦
        let p : ℝ := if t = 0 then 2 / 5 else if t = 1 then 3 / 10 else 2 / 5
        if l ∈ rightSubLeaves 2 t then p else 1 - p
      effortProb := fun _ l t e ↦
        let p : ℝ := if e = 0 then (if t = 0 then 2 / 5 else if t = 1 then 3 / 10 else 2 / 5)
          else (if t = 0 then 1 / 2 else if t = 1 then 3 / 5 else 4 / 5)
        if l ∈ rightSubLeaves 2 t then p else 1 - p } := by rfl
@[simp] lemma firefighterForest_tree (r : Unit) :
    firefighterForest.forest.tree r = firefighterTree := by rfl
@[simp] lemma firefighterForest_weight (r : Unit) :
    firefighterForest.forest.weight r = 1 := by rfl
@[simp] lemma firefighterForest_maxUnitEffort :
    firefighterForest.maxUnitEffort = 1 := by rfl
@[simp] lemma firefighterForest_budget : firefighterForest.budget = 1 := by rfl

/-- Effort allocation $\beta$ investing $1$ unit of effort in strength (`0`) and $0$ units in
aerobic capacity (`1`). -/
noncomputable def firefighterBetaS : Unit → ℕ → ℕ → ℝ := fun _ t e ↦
  if firefighterTree.splitVar t = 0 then (if e = 1 then 1 else 0) else (if e = 0 then 1 else 0)
lemma firefighterBetaS_def : firefighterBetaS = fun _ t e ↦
    if firefighterTree.splitVar t = 0 then (if e = 1 then 1 else 0)
    else (if e = 0 then 1 else 0) := by rfl
@[simp, grind =] lemma firefighterBetaS_apply (r : Unit) (t e : ℕ) : firefighterBetaS r t e =
    if firefighterTree.splitVar t = 0 then (if e = 1 then 1 else 0)
    else (if e = 0 then 1 else 0) := by rfl

/-- Effort allocation $\beta$ investing $0$ units of effort in strength (`0`) and $1$ unit in
aerobic capacity (`1`). -/
noncomputable def firefighterBetaA : Unit → ℕ → ℕ → ℝ := fun _ t e ↦
  if firefighterTree.splitVar t = 1 then (if e = 1 then 1 else 0) else (if e = 0 then 1 else 0)
lemma firefighterBetaA_def : firefighterBetaA = fun _ t e ↦
    if firefighterTree.splitVar t = 1 then (if e = 1 then 1 else 0)
    else (if e = 0 then 1 else 0) := by rfl
@[simp, grind =] lemma firefighterBetaA_apply (r : Unit) (t e : ℕ) : firefighterBetaA r t e =
    if firefighterTree.splitVar t = 1 then (if e = 1 then 1 else 0)
    else (if e = 0 then 1 else 0) := by rfl

/-- Optimal `Max-path` candidate for `firefighterForest` allocating $1$ unit of effort to aerobic
capacity (`1`) and routing $x = (6, 8)$ to left acceptance leaf `4` with probability $9/25$. -/
noncomputable def firefighterOptimalCandidate : MaxPathCandidate Unit (Fin 2) :=
  { x := fun j ↦ if j = 0 then 6 else 8, z := fun _ l ↦ if l = 4 then 1 else 0
    beta := firefighterBetaA, gamma := fun _ ↦ 0
    theta := fun _ l ↦ if l = 4 then 9 / 25 else 0 }
lemma firefighterOptimalCandidate_def : firefighterOptimalCandidate =
    { x := fun j ↦ if j = 0 then 6 else 8, z := fun _ l ↦ if l = 4 then 1 else 0
      beta := firefighterBetaA, gamma := fun _ ↦ 0
      theta := fun _ l ↦ if l = 4 then 9 / 25 else 0 } := by rfl
@[simp] lemma firefighterOptimalCandidate_x (j : Fin 2) :
    firefighterOptimalCandidate.x j = if j = 0 then 6 else 8 := by rfl
@[simp] lemma firefighterOptimalCandidate_z (r : Unit) (l : ℕ) :
    firefighterOptimalCandidate.z r l = if l = 4 then 1 else 0 := by rfl
@[simp] lemma firefighterOptimalCandidate_beta :
    firefighterOptimalCandidate.beta = firefighterBetaA := by rfl
@[simp] lemma firefighterOptimalCandidate_gamma (r : Unit) :
    firefighterOptimalCandidate.gamma r = 0 := by rfl
@[simp] lemma firefighterOptimalCandidate_theta (r : Unit) (l : ℕ) :
    firefighterOptimalCandidate.theta r l = if l = 4 then 9 / 25 else 0 := by rfl

private lemma firefighter_leafNodes : leafNodes 2 = ({3, 4, 5, 6} : Finset ℕ) := by decide
private lemma firefighter_branchNodes : branchNodes 2 = ({0, 1, 2} : Finset ℕ) := by decide
private lemma firefighter_Iic_one : Finset.Iic (1 : ℕ) = ({0, 1} : Finset ℕ) := by decide

private lemma firefighterTree_classLeaves_true :
    firefighterTree.classLeaves true = ({4, 6} : Finset ℕ) := by
  ext l; simp only [UnivariateTree.mem_classLeaves, firefighterTree_depth, mem_leafNodes,
    firefighterTree_leafClass, Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
  norm_num; omega

private lemma firefighter_leafPathProb_yes {beta : Unit → ℕ → ℕ → ℝ}
    (h0 : beta () 0 0 + beta () 0 1 = 1) (h1 : beta () 1 0 + beta () 1 1 = 1)
    (h20 : beta () 2 0 = beta () 1 0) (h21 : beta () 2 1 = beta () 1 1) :
    firefighterForest.leafPathProb beta () 4 =
        (3 / 5 - 1 / 10 * beta () 0 1) * (3 / 10 + 3 / 10 * beta () 1 1) ∧
      firefighterForest.leafPathProb beta () 6 =
        (2 / 5 + 1 / 10 * beta () 0 1) * (2 / 5 + 2 / 5 * beta () 1 1) := by
  have hb00 : beta () 0 0 = 1 - beta () 0 1 := by linarith
  have hb10 : beta () 1 0 = 1 - beta () 1 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [StochasticForest.leafPathProb_apply, firefighterForest_tree, firefighterTree_depth,
      show ancestors 2 4 = {0, 1} by rw [ancestors_def]; decide, Finset.prod_pair (by decide),
      StochasticForest.effectiveBranchProb_apply, StochasticForest.effectiveBranchProb_apply,
      firefighterForest_maxUnitEffort, firefighter_Iic_one, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), hb00, hb10]
    norm_num [firefighterForest_def, show rightSubLeaves 2 0 = {5, 6} by decide,
      show rightSubLeaves 2 1 = {4} by decide]; ring
  · rw [StochasticForest.leafPathProb_apply, firefighterForest_tree, firefighterTree_depth,
      show ancestors 2 6 = {0, 2} by rw [ancestors_def]; decide, Finset.prod_pair (by decide),
      StochasticForest.effectiveBranchProb_apply, StochasticForest.effectiveBranchProb_apply,
      firefighterForest_maxUnitEffort, firefighter_Iic_one, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), h20, h21, hb00, hb10]
    norm_num [firefighterForest_def, show rightSubLeaves 2 0 = {5, 6} by decide,
      show rightSubLeaves 2 2 = {6} by decide]; ring

private lemma firefighter_effortBudgetSum_eq (beta : Unit → ℕ → ℕ → ℝ) :
    effortBudgetSum firefighterForest beta = beta () 0 1 + (beta () 1 1 + beta () 2 1) / 2 := by
  have hocc : firefighterForest.forest.nodeVarOccurrences () 0 = 1 ∧
      firefighterForest.forest.nodeVarOccurrences () 1 = 2 ∧
      firefighterForest.forest.nodeVarOccurrences () 2 = 2 := by
    simp only [WeightedForest.nodeVarOccurrences_apply, WeightedForest.featureOccurrences_apply,
      firefighterForest_tree, firefighterTree_depth, firefighter_branchNodes,
      firefighterTree_splitVar, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    decide
  rw [effortBudgetSum_apply, Finset.univ_unique, Finset.sum_singleton,
    show (default : Unit) = () from rfl, firefighterForest_tree, firefighterTree_depth,
    firefighter_branchNodes, firefighterForest_maxUnitEffort, firefighter_Iic_one]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, zero_ne_one]
  rw [hocc.1, hocc.2.1, hocc.2.2]; norm_num; ring

/-- `firefighterForest` satisfies zero-effort baseline consistency and unit-interval $[0, 1]$
branch probabilities. -/
theorem firefighterForest_valid :
    firefighterForest.HasBaseEffortZero ∧ firefighterForest.HasUnitBranchProbs := by
  refine ⟨StochasticForest.hasBaseEffortZero_iff.mpr fun _ _ _ _ _ ↦ by
      simp [firefighterForest_def],
    StochasticForest.hasUnitBranchProbs_iff.mpr ⟨fun _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ ?_⟩⟩
  all_goals simp only [firefighterForest_def, isUnitIntervalVal_iff]; split_ifs <;> norm_num

/-- Strength effort (`firefighterBetaS`) reaches left `YES` leaf `4` with probability $3/20$. -/
theorem firefighter_pathProb_effortS_leftYes :
    firefighterForest.leafPathProb firefighterBetaS () 4 = 3 / 20 := by
  rw [(firefighter_leafPathProb_yes (by simp) (by simp) (by simp) (by simp)).1]; norm_num

/-- Strength effort (`firefighterBetaS`) reaches right `YES` leaf `6` with probability $1/5$. -/
theorem firefighter_pathProb_effortS_rightYes :
    firefighterForest.leafPathProb firefighterBetaS () 6 = 1 / 5 := by
  rw [(firefighter_leafPathProb_yes (by simp) (by simp) (by simp) (by simp)).2]; norm_num

/-- Aerobic effort (`firefighterBetaA`) reaches left `YES` leaf `4` with probability $9/25$. -/
theorem firefighter_pathProb_effortA_leftYes :
    firefighterForest.leafPathProb firefighterBetaA () 4 = 9 / 25 := by
  rw [(firefighter_leafPathProb_yes (by simp) (by simp) (by simp) (by simp)).1]; norm_num

/-- Aerobic effort (`firefighterBetaA`) reaches right `YES` leaf `6` with probability $8/25$. -/
theorem firefighter_pathProb_effortA_rightYes :
    firefighterForest.leafPathProb firefighterBetaA () 6 = 8 / 25 := by
  rw [(firefighter_leafPathProb_yes (by simp) (by simp) (by simp) (by simp)).2]; norm_num

/-- Best-case (`max`) acceptance-leaf probability is strictly higher when investing effort in
aerobic capacity ($9/25$) than in strength ($1/5$). -/
theorem firefighter_bestCase_effortS_lt_effortA :
    max (firefighterForest.leafPathProb firefighterBetaS () 4)
        (firefighterForest.leafPathProb firefighterBetaS () 6) <
      max (firefighterForest.leafPathProb firefighterBetaA () 4)
          (firefighterForest.leafPathProb firefighterBetaA () 6) := by
  rw [firefighter_pathProb_effortS_leftYes, firefighter_pathProb_effortS_rightYes,
    firefighter_pathProb_effortA_leftYes, firefighter_pathProb_effortA_rightYes]; norm_num

/-- Worst-case (`min`) acceptance-leaf probability is strictly higher when investing effort in
aerobic capacity ($8/25$) than in strength ($3/20$). -/
theorem firefighter_worstCase_effortS_lt_effortA :
    min (firefighterForest.leafPathProb firefighterBetaS () 4)
        (firefighterForest.leafPathProb firefighterBetaS () 6) <
      min (firefighterForest.leafPathProb firefighterBetaA () 4)
          (firefighterForest.leafPathProb firefighterBetaA () 6) := by
  rw [firefighter_pathProb_effortS_leftYes, firefighter_pathProb_effortS_rightYes,
    firefighter_pathProb_effortA_leftYes, firefighter_pathProb_effortA_rightYes]; norm_num

/-- `firefighterOptimalCandidate` achieves multiplicative `Max-path` objective value $9/25$ and
routes $x = (6, 8)$ to left acceptance leaf `4` ($S < 7, A \ge 8$). -/
theorem firefighterOptimalCandidate_maxPathProbObj :
    maxPathProbObj firefighterForest firefighterOptimalCandidate = 9 / 25 ∧
      firefighterTree.routedLeaf firefighterOptimalCandidate.x = 4 := by
  refine ⟨?_, ?_⟩
  · rw [maxPathProbObj_apply, Finset.univ_unique, Finset.prod_singleton, maxPathTreeFactor_apply,
      firefighterForest_tree, firefighterTree_depth, firefighter_leafNodes]; simp
  · rw [firefighterTree.routedLeaf_eq_iff_ancestors _
      (by rw [firefighterTree_depth, firefighter_leafNodes]; decide), firefighterTree_depth,
      show leftAncestors 2 4 = {0} by rw [leftAncestors_def]; decide,
      show rightAncestors 2 4 = {1} by rw [rightAncestors_def]; decide]; simp; norm_num

/-- `firefighterOptimalCandidate` satisfies `IsMaxPathFeasible` at margin $\varepsilon = 1/2$,
target class `true`, and required vote count `1`. -/
theorem firefighterOptimalCandidate_isMaxPathFeasible :
    IsMaxPathFeasible firefighterForest (1 / 2) true 1 firefighterOptimalCandidate := by
  refine isMaxPathFeasible_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : firefighterForest.forest.HasThresholdMargin (1 / 2) :=
      WeightedForest.hasThresholdMargin_iff.mpr fun _ _ _ t _ ↦ by
        simp only [firefighterForest_tree, firefighterTree_threshold]; split_ifs <;> norm_num
    have hmargin : HasLeftSplitMargin firefighterForest.forest (1 / 2)
        firefighterOptimalCandidate.x := hasLeftSplitMargin_iff.mpr fun _ t htL ↦ by
      rw [firefighterForest_tree, firefighterOptimalCandidate_maxPathProbObj.2,
        firefighterTree_depth, show leftAncestors 2 4 = {0} by rw [leftAncestors_def]; decide,
        Finset.mem_singleton] at htL
      subst htL; simp; norm_num
    have hclass : firefighterForest.forest.ClassifiesAs firefighterOptimalCandidate.x true := by
      rw [WeightedForest.classifiesAs_bool_iff_weakMajorityVotes
        (WeightedForest.hasUnitWeights_iff.mpr fun _ ↦ rfl), Fintype.card_unit,
        weakMajorityVotes_apply]
      refine Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨(), ?_⟩)
      rw [WeightedForest.mem_treesVotingFor, firefighterForest_tree,
        firefighterTree.predict_eq_leafClass_routedLeaf,
        firefighterOptimalCandidate_maxPathProbObj.2]; decide
    exact isDistanceFSFeasible_of_leaf_congr
      (MaxPathCandidate.toDistanceCandidate_x firefighterOptimalCandidate).symm
      (fun r l _ ↦ by
        dsimp only; rw [MaxPathCandidate.toDistanceCandidate_z, canonicalLeafIndicator_apply,
          firefighterForest_tree, firefighterOptimalCandidate_maxPathProbObj.2,
          firefighterOptimalCandidate_z]; simp [eq_comm])
      (isDistanceFSFeasible_canonical hm hmargin hclass)
  · refine isEffortSimplexFeasible_iff.mpr ⟨fun _ t _ ↦ ?_, fun _ t _ e _ ↦ ?_⟩
    · simp only [firefighterForest_maxUnitEffort, firefighter_Iic_one,
        firefighterOptimalCandidate_beta, firefighterBetaA_apply, firefighterTree_splitVar]
      split_ifs <;> norm_num
    · simp only [firefighterOptimalCandidate_beta, firefighterBetaA_apply]
      split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero; exact isBinaryVal_one;
        exact isBinaryVal_zero]
  · refine isEffortConsistent_iff.mpr fun _ _ t _ t' _ e _ hsp ↦ ?_
    simp only [firefighterOptimalCandidate_beta, firefighterBetaA_apply]
    rw [show firefighterTree.splitVar t = firefighterTree.splitVar t' from hsp]
  · rw [isEffortBudgetFeasible_iff, firefighter_effortBudgetSum_eq]; simp
  · refine isNonEssentialVoteFeasible_iff.mpr ⟨fun _ ↦ ?_,
      fun _ ↦ by rw [firefighterOptimalCandidate_gamma]; exact isBinaryVal_zero⟩
    rw [favorableTreeVote_apply, firefighterForest_tree, firefighterTree_classLeaves_true]; simp
  · rw [isNonEssentialCountFeasible_iff, totalFavorableVotes_apply]
    simp_rw [favorableTreeVote_apply, firefighterForest_tree, firefighterTree_classLeaves_true]
    simp
  · refine isThetaBoundFeasible_iff.mpr ⟨fun r l _ ↦ ?_, fun _ l _ ↦ ?_⟩
    · rcases r with ⟨⟩; by_cases hl4 : l = 4
      · subst hl4; simp [firefighter_pathProb_effortA_leftYes]
      · have hp : 0 ≤ firefighterForest.leafPathProb firefighterOptimalCandidate.beta () l := by
          rw [StochasticForest.leafPathProb_apply]; refine Finset.prod_nonneg fun t _ ↦ ?_
          rw [StochasticForest.effectiveBranchProb_apply, firefighterForest_maxUnitEffort,
            firefighter_Iic_one]
          simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
            Finset.sum_singleton, firefighterOptimalCandidate_beta, firefighterBetaA_apply,
            firefighterForest_def, firefighterTree_splitVar]; split_ifs <;> norm_num
        have hm := UnivariateTree.leafClassMismatch_nonneg firefighterTree true l
        simp only [firefighterOptimalCandidate_theta, hl4, ↓reduceIte,
          firefighterOptimalCandidate_gamma, firefighterForest_tree]; linarith
    · simp only [firefighterOptimalCandidate_theta]; split_ifs <;> rw [isUnitIntervalVal_iff] <;>
        norm_num

/-- `firefighterOptimalCandidate` is globally optimal for the multiplicative `Max-path` problem on
`firefighterForest`, achieving maximum path probability $9/25$. -/
theorem firefighterOptimalCandidate_isOptimalMaxPathProb :
    IsOptimalMaxPathProb firefighterForest (1 / 2) true 1 firefighterOptimalCandidate := by
  refine isOptimalMaxPathProb_iff.mpr ⟨firefighterOptimalCandidate_isMaxPathFeasible,
    fun cand hcand ↦ ?_⟩
  rw [firefighterOptimalCandidate_maxPathProbObj.1]
  obtain ⟨hdist, heffS, heffC, heffB, hvote, hcount, htheta⟩ := isMaxPathFeasible_iff.mp hcand
  obtain ⟨hL, hR, hS, _⟩ := isDistanceFSFeasible_iff.mp hdist
  let l₀ := firefighterTree.routedLeaf cand.x
  have hl₀_mem : l₀ ∈ ({3, 4, 5, 6} : Finset ℕ) :=
    firefighter_leafNodes ▸ firefighterTree.routedLeaf_mem_leafNodes cand.x
  have hz_eq : ∀ l ∈ ({3, 4, 5, 6} : Finset ℕ), cand.z () l = if l₀ = l then 1 else 0 := by
    intro l hl; have heq := eq_canonicalLeafIndicator_of_split_simplex
      (by norm_num : (0 : ℝ) < 1 / 2) hL hR hS () (firefighter_leafNodes ▸ hl)
    rwa [MaxPathCandidate.toDistanceCandidate_z, MaxPathCandidate.toDistanceCandidate_x,
      canonicalLeafIndicator_apply, firefighterForest_tree] at heq
  have hl₀_yes : l₀ = 4 ∨ l₀ = 6 := by
    have hc := classifiesAs_of_isDistanceFSFeasible (by norm_num : (0 : ℝ) < 1 / 2) hdist
    rw [MaxPathCandidate.toDistanceCandidate_x,
      WeightedForest.classifiesAs_bool_iff_weakMajorityVotes
        (WeightedForest.hasUnitWeights_iff.mpr fun _ ↦ rfl), Fintype.card_unit,
      weakMajorityVotes_apply] at hc
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (firefighterForest.forest.treesVotingFor
      true cand.x).card)
    have hpred := WeightedForest.mem_treesVotingFor.mp hr
    rwa [firefighterForest_tree, firefighterTree.predict_eq_leafClass_routedLeaf,
      firefighterTree_leafClass, decide_eq_true_eq] at hpred
  have hfav : favorableTreeVote firefighterForest.forest true cand.z () = 1 := by
    rw [favorableTreeVote_apply, firefighterForest_tree, firefighterTree_classLeaves_true,
      Finset.sum_pair (by decide), hz_eq 4 (by decide), hz_eq 6 (by decide)]
    rcases hl₀_yes with h4 | h6 <;> [simp [h4]; simp [h6]]
  have hgamma : cand.gamma () = 0 := by
    have hc := isNonEssentialCountFeasible_iff.mp hcount
    rw [totalFavorableVotes_apply, Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      show (default : Unit) = () from rfl, hfav] at hc; norm_num at hc
    exact (isBinaryVal_iff.mp ((isNonEssentialVoteFeasible_iff.mp hvote).2 ())).resolve_right
      fun h1 ↦ by linarith
  have hobj : maxPathProbObj firefighterForest cand = cand.theta () l₀ := by
    rw [maxPathProbObj_apply, Finset.univ_unique, Finset.prod_singleton,
      show (default : Unit) = () from rfl, maxPathTreeFactor_apply, firefighterForest_tree,
      firefighterTree_depth, firefighter_leafNodes]
    have hsum : ∑ l ∈ ({3, 4, 5, 6} : Finset ℕ), cand.z () l * cand.theta () l =
        ∑ l ∈ ({3, 4, 5, 6} : Finset ℕ), (if l₀ = l then cand.theta () l else 0) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hz_eq l hl]; split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hl₀_mem h]
  have htheta_le : cand.theta () l₀ ≤ firefighterForest.leafPathProb cand.beta () l₀ := by
    have htb := (isThetaBoundFeasible_iff.mp htheta).1 () l₀ (firefighter_leafNodes ▸ hl₀_mem)
    have hmismatch : (firefighterForest.forest.tree ()).leafClassMismatch true l₀ = 0 := by
      rw [firefighterForest_tree, UnivariateTree.leafClassMismatch_eq_zero_iff,
        firefighterTree_leafClass, decide_eq_true_eq]; exact hl₀_yes
    linarith
  obtain ⟨heff_sum, heff_bin⟩ := isEffortSimplexFeasible_iff.mp heffS
  have hbr (t : ℕ) (ht : t ∈ ({0, 1, 2} : Finset ℕ)) :
      t ∈ branchNodes (firefighterForest.forest.tree ()).depth := firefighter_branchNodes ▸ ht
  have hb_sum (t : ℕ) (ht : t ∈ ({0, 1, 2} : Finset ℕ)) :
      cand.beta () t 0 + cand.beta () t 1 = 1 := by
    have hs := heff_sum () t (hbr t ht)
    rwa [firefighterForest_maxUnitEffort, firefighter_Iic_one, Finset.sum_pair (by decide)] at hs
  have hb01_bin := heff_bin () 0 (hbr 0 (by decide)) 1 (by decide)
  have hb11_bin := heff_bin () 1 (hbr 1 (by decide)) 1 (by decide)
  have hb12 (e : ℕ) (he : e ∈ Finset.Iic 1) : cand.beta () 2 e = cand.beta () 1 e :=
    isEffortConsistent_iff.mp heffC () () 2 (hbr 2 (by decide)) 1 (hbr 1 (by decide)) e he rfl
  have hbud_sum : cand.beta () 0 1 + cand.beta () 1 1 ≤ 1 := by
    have hb := isEffortBudgetFeasible_iff.mp heffB
    rw [firefighter_effortBudgetSum_eq, hb12 1 (by decide), firefighterForest_budget] at hb
    linarith
  obtain ⟨hp4, hp6⟩ := firefighter_leafPathProb_yes (hb_sum 0 (by decide)) (hb_sum 1 (by decide))
    (hb12 0 (by decide)) (hb12 1 (by decide))
  have hpath_le : firefighterForest.leafPathProb cand.beta () l₀ ≤ 9 / 25 := by
    rcases isBinaryVal_iff.mp hb01_bin with h0 | h1 <;>
      rcases isBinaryVal_iff.mp hb11_bin with g0 | g1 <;> [skip; skip; skip; linarith] <;>
      rcases hl₀_yes with h4 | h6 <;>
      [rw [h4, hp4]; rw [h6, hp6]; rw [h4, hp4]; rw [h6, hp6]; rw [h4, hp4]; rw [h6, hp6]] <;>
      norm_num [*]
  linarith

end FirefighterExample

end Papers.arxiv_2412_03722
