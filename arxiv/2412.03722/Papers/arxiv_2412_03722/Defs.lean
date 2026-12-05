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
public import PaperLib.Computability.DecisionTree.OptimalTreePrimitives
public import PaperLib.Computability.DecisionTree.QueryDecisionTree
public import Mathlib.Basic.Real.Basic

/-!
# Feature Shifts in Univariate Classification Tree Ensembles: Core Definitions

This module defines the core mathematical carriers, feasibility predicates, and optimality notions
for distance-based feature shift optimization in univariate classification tree ensembles under
standard Lean axioms:
- Breadth-first left, right, and full ancestor sets (`leftAncestors`, `rightAncestors`,
  `ancestors`) of nodes in complete binary trees, with inclusion, disjointness, and partition.
- Univariate threshold classification trees (`UnivariateTree`), induced `QueryDecisionTree`s
  (`toQueryTree`), routed leaves (`routedLeaf`), predictions (`predict`), class leaf subsets
  (`classLeaves`), and class mismatch indicators (`leafClassMismatch`).
- Weighted majority-voting tree ensembles (`WeightedForest`), class vote weights
  (`classVoteWeight`), majority classification (`ClassifiesAs`), feature split occurrence counts
  (`featureOccurrences`, `nodeVarOccurrences`), and abstract minimum-cost feature shifts
  (`IsOptimalMinCostFS`).
- Distance-based MINLP and big-$M$ feature shift models (`DistanceFSCandidate`,
  `canonicalLeafIndicator`, `IsDistanceFSFeasible`, `IsOptimalDistanceFS`,
  `IsDistanceBigMFeasible`).

## Main declarations

- `Papers.arxiv_2412_03722.leftAncestors`, `Papers.arxiv_2412_03722.rightAncestors`,
  `Papers.arxiv_2412_03722.ancestors`: breadth-first ancestor sets of a node.
- `Papers.arxiv_2412_03722.UnivariateTree`,
  `Papers.arxiv_2412_03722.WeightedForest`: univariate threshold trees and weighted forests.
- `Papers.arxiv_2412_03722.DistanceFSCandidate`,
  `Papers.arxiv_2412_03722.IsDistanceFSFeasible`,
  `Papers.arxiv_2412_03722.IsDistanceBigMFeasible`: distance-based MINLP and big-$M$ models.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`):
- `\label{sec:2}`, `\label{cf:0}`: `WeightedForest`, `WeightedForest.treesVotingFor`,
  `WeightedForest.classVoteWeight`, `WeightedForest.ClassifiesAs`,
  `WeightedForest.IsOptimalMinCostFS`, `WeightedForest.HasNonnegWeights`,
  `WeightedForest.HasUnitWeights`.
- `\label{subsect:2.1}`, `\label{tab:notation}`: `leftAncestors`, `rightAncestors`, `ancestors`,
  `UnivariateTree`, `UnivariateTree.toQueryTree`, `UnivariateTree.routedLeaf`,
  `UnivariateTree.predict`, `UnivariateTree.classLeaves`, `UnivariateTree.leafClassMismatch`,
  `WeightedForest.HasThresholdMargin`, `WeightedForest.featureOccurrences`,
  `WeightedForest.nodeVarOccurrences`, `WeightedForest.usedFeatures`.
- `\label{c_1}`, `\label{c_4}`: `IsBinaryVal`, `IsUnitIntervalVal`,
  `DistanceFSCandidate`, `canonicalLeafIndicator`, `IsLeftSplitFeasible`, `IsRightSplitFeasible`,
  `IsLeafSimplexFeasible`, `IsMajorityVoteFeasible`, `IsDistanceFSFeasible`, `IsOptimalDistanceFS`,
  `IsDistanceBigMFeasible`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

section Ancestors

/-- Left ancestors $A_L(l)$ of node $l$ in a depth-$D$ complete binary tree. -/
def leftAncestors (D l : ℕ) : Finset ℕ := (branchNodes D).filter (fun t ↦ l ∈ leftSubLeaves D t)
lemma leftAncestors_def (D l : ℕ) :
    leftAncestors D l = (branchNodes D).filter (fun t ↦ l ∈ leftSubLeaves D t) := by rfl
@[simp, grind =] lemma mem_leftAncestors {D l t : ℕ} :
    t ∈ leftAncestors D l ↔ t ∈ branchNodes D ∧ l ∈ leftSubLeaves D t := Finset.mem_filter

/-- Right ancestors $A_R(l)$ of node $l$ in a depth-$D$ complete binary tree. -/
def rightAncestors (D l : ℕ) : Finset ℕ := (branchNodes D).filter (fun t ↦ l ∈ rightSubLeaves D t)
lemma rightAncestors_def (D l : ℕ) :
    rightAncestors D l = (branchNodes D).filter (fun t ↦ l ∈ rightSubLeaves D t) := by rfl
@[simp, grind =] lemma mem_rightAncestors {D l t : ℕ} :
    t ∈ rightAncestors D l ↔ t ∈ branchNodes D ∧ l ∈ rightSubLeaves D t := Finset.mem_filter

/-- Full ancestor set $A(l)$ of node $l$ in a depth-$D$ complete binary tree. -/
def ancestors (D l : ℕ) : Finset ℕ := (branchNodes D).filter (fun t ↦ l ∈ subLeaves D t)
lemma ancestors_def (D l : ℕ) :
    ancestors D l = (branchNodes D).filter (fun t ↦ l ∈ subLeaves D t) := by rfl
@[simp, grind =] lemma mem_ancestors {D l t : ℕ} :
    t ∈ ancestors D l ↔ t ∈ branchNodes D ∧ l ∈ subLeaves D t := Finset.mem_filter

/-- Every left ancestor of $l$ is a branch node of the depth-$D$ tree. -/
lemma leftAncestors_subset_branchNodes (D l : ℕ) : leftAncestors D l ⊆ branchNodes D :=
  Finset.filter_subset _ _

/-- Every right ancestor of $l$ is a branch node of the depth-$D$ tree. -/
lemma rightAncestors_subset_branchNodes (D l : ℕ) : rightAncestors D l ⊆ branchNodes D :=
  Finset.filter_subset _ _

/-- Every ancestor of $l$ is a branch node of the depth-$D$ tree. -/
lemma ancestors_subset_branchNodes (D l : ℕ) : ancestors D l ⊆ branchNodes D :=
  Finset.filter_subset _ _

/-- The left and right ancestor sets of any node $l$ are disjoint. -/
lemma disjoint_leftAncestors_rightAncestors (D l : ℕ) :
    Disjoint (leftAncestors D l) (rightAncestors D l) := by
  rw [Finset.disjoint_left]; intro t htL htR
  exact Finset.disjoint_left.mp (disjoint_subLeaves D t)
    (mem_leftAncestors.mp htL).2 (mem_rightAncestors.mp htR).2

/-- The union of the left and right ancestor sets of $l$ equals the full ancestor set $A(l)$. -/
lemma leftAncestors_union_rightAncestors (D l : ℕ) :
    leftAncestors D l ∪ rightAncestors D l = ancestors D l := by
  ext t; simp only [Finset.mem_union, mem_leftAncestors, mem_rightAncestors, mem_ancestors]
  refine ⟨?_, fun ⟨ht, hsub⟩ ↦ ?_⟩
  · rintro (⟨ht, hl⟩ | ⟨ht, hr⟩)
    · exact ⟨ht, union_subLeaves ht ▸ Finset.mem_union_left _ hl⟩
    · exact ⟨ht, union_subLeaves ht ▸ Finset.mem_union_right _ hr⟩
  · rw [← union_subLeaves ht, Finset.mem_union] at hsub
    exact hsub.elim (fun hl ↦ Or.inl ⟨ht, hl⟩) (fun hr ↦ Or.inr ⟨ht, hr⟩)

end Ancestors

section BinaryAndUnitInterval

/-- Predicate asserting that a real decision variable $v \in \mathbb{R}$ lies in $\{0, 1\}$. -/
def IsBinaryVal (v : ℝ) : Prop := v = 0 ∨ v = 1
lemma isBinaryVal_def (v : ℝ) : IsBinaryVal v ↔ v = 0 ∨ v = 1 := by rfl
@[simp, grind =] lemma isBinaryVal_iff {v : ℝ} : IsBinaryVal v ↔ v = 0 ∨ v = 1 := by rfl
lemma isBinaryVal_zero : IsBinaryVal 0 := Or.inl rfl
lemma isBinaryVal_one : IsBinaryVal 1 := Or.inr rfl

/-- Predicate asserting that a real decision variable $v \in \mathbb{R}$ lies in $[0, 1]$. -/
def IsUnitIntervalVal (v : ℝ) : Prop := 0 ≤ v ∧ v ≤ 1
lemma isUnitIntervalVal_def (v : ℝ) : IsUnitIntervalVal v ↔ 0 ≤ v ∧ v ≤ 1 := by rfl
@[simp, grind =] lemma isUnitIntervalVal_iff {v : ℝ} : IsUnitIntervalVal v ↔ 0 ≤ v ∧ v ≤ 1 :=
  Iff.rfl
lemma isUnitIntervalVal_zero : IsUnitIntervalVal 0 := ⟨le_rfl, zero_le_one⟩
lemma isUnitIntervalVal_one : IsUnitIntervalVal 1 := ⟨zero_le_one, le_rfl⟩

/-- Every binary real value $v \in \{0, 1\}$ lies in $[0, 1]$. -/
lemma IsBinaryVal.isUnitIntervalVal {v : ℝ} (hv : IsBinaryVal v) : IsUnitIntervalVal v := by
  rcases hv with rfl | rfl
  · exact isUnitIntervalVal_zero
  · exact isUnitIntervalVal_one

/-- Coordinatewise `IsNormalizedSample` on $\mathbb{R}^J$ is equivalent to `IsUnitIntervalVal`. -/
lemma isNormalizedSample_iff_isUnitIntervalVal {J : Type*} (x : J → ℝ) :
    IsNormalizedSample x ↔ ∀ j : J, IsUnitIntervalVal (x j) := by
  simp [isNormalizedSample_iff, isUnitIntervalVal_iff]

end BinaryAndUnitInterval

/-- Complete binary classification tree with univariate threshold splits routing $x$ left when
$x_{v(t)} < c_t$ and right when $x_{v(t)} \ge c_t$. -/
@[ext]
structure UnivariateTree (J K : Type*) where
  /-- Tree depth $D \in \mathbb{N}$. -/
  depth : ℕ
  /-- Split feature $v_t \in J$ tested at breadth-first node $t \in \mathbb{N}$. -/
  splitVar : ℕ → J
  /-- Split threshold $c_t \in \mathbb{R}$ at breadth-first node $t \in \mathbb{N}$. -/
  threshold : ℕ → ℝ
  /-- Predicted class label $\iota_l \in K$ assigned at leaf node $l \in \mathbb{N}$. -/
  leafClass : ℕ → K

namespace UnivariateTree

section Basic

variable {J K : Type*}

@[simp] lemma mk_depth (D : ℕ) (v : ℕ → J) (c : ℕ → ℝ) (ι : ℕ → K) :
    (UnivariateTree.mk D v c ι).depth = D := by rfl
@[simp] lemma mk_splitVar (D : ℕ) (v : ℕ → J) (c : ℕ → ℝ) (ι : ℕ → K) :
    (UnivariateTree.mk D v c ι).splitVar = v := by rfl
@[simp] lemma mk_threshold (D : ℕ) (v : ℕ → J) (c : ℕ → ℝ) (ι : ℕ → K) :
    (UnivariateTree.mk D v c ι).threshold = c := by rfl
@[simp] lemma mk_leafClass (D : ℕ) (v : ℕ → J) (c : ℕ → ℝ) (ι : ℕ → K) :
    (UnivariateTree.mk D v c ι).leafClass = ι := by rfl

/-- Underlying `QueryDecisionTree` of $T$, branching left at node $t$ when $x_{v(t)} < c_t$. -/
noncomputable def toQueryTree (T : UnivariateTree J K) : QueryDecisionTree (J → ℝ) K :=
  QueryDecisionTree.mk T.depth (fun t x ↦ decide (x (T.splitVar t) < T.threshold t)) T.leafClass
lemma toQueryTree_def (T : UnivariateTree J K) : T.toQueryTree = QueryDecisionTree.mk T.depth
    (fun t x ↦ decide (x (T.splitVar t) < T.threshold t)) T.leafClass := by rfl
@[simp, grind =] lemma toQueryTree_depth (T : UnivariateTree J K) :
    T.toQueryTree.depth = T.depth := by rfl
@[simp, grind =] lemma toQueryTree_branchLeft (T : UnivariateTree J K) (t : ℕ) (x : J → ℝ) :
    T.toQueryTree.branchLeft t x = decide (x (T.splitVar t) < T.threshold t) := by rfl
@[simp, grind =] lemma toQueryTree_leafLabel (T : UnivariateTree J K) :
    T.toQueryTree.leafLabel = T.leafClass := by rfl

/-- Characterization of a left-branching step in `T.toQueryTree`. -/
lemma toQueryTree_branchLeft_eq_true (T : UnivariateTree J K) (t : ℕ) (x : J → ℝ) :
    T.toQueryTree.branchLeft t x = true ↔ x (T.splitVar t) < T.threshold t := by
  rw [toQueryTree_branchLeft, decide_eq_true_eq]

/-- Characterization of a right-branching step in `T.toQueryTree`. -/
lemma toQueryTree_branchLeft_eq_false (T : UnivariateTree J K) (t : ℕ) (x : J → ℝ) :
    T.toQueryTree.branchLeft t x = false ↔ T.threshold t ≤ x (T.splitVar t) := by
  rw [toQueryTree_branchLeft, decide_eq_false_iff_not, not_lt]

/-- Terminal leaf index reached by routing feature vector $x : J \to \mathbb{R}$ through $T$. -/
noncomputable def routedLeaf (T : UnivariateTree J K) (x : J → ℝ) : ℕ := T.toQueryTree.routedLeaf x
lemma routedLeaf_def (T : UnivariateTree J K) : T.routedLeaf = T.toQueryTree.routedLeaf := by rfl
@[grind =] lemma routedLeaf_apply (T : UnivariateTree J K) (x : J → ℝ) :
    T.routedLeaf x = T.toQueryTree.routedLeaf x := by rfl

/-- For every feature vector $x$, the routed leaf of $T$ belongs to `leafNodes T.depth`. -/
lemma routedLeaf_mem_leafNodes (T : UnivariateTree J K) (x : J → ℝ) :
    T.routedLeaf x ∈ leafNodes T.depth := by
  rw [routedLeaf_apply, ← T.toQueryTree_depth]; exact T.toQueryTree.routedLeaf_mem_leafNodes x

/-- Class prediction assigned to feature vector $x : J \to \mathbb{R}$ by $T$. -/
noncomputable def predict (T : UnivariateTree J K) (x : J → ℝ) : K := T.toQueryTree.eval x
lemma predict_def (T : UnivariateTree J K) : T.predict = T.toQueryTree.eval := by rfl
@[grind =] lemma predict_apply (T : UnivariateTree J K) (x : J → ℝ) :
    T.predict x = T.toQueryTree.eval x := by rfl

/-- The predicted class of $T$ at $x$ is the `leafClass` of `T.routedLeaf x`. -/
@[simp, grind =] lemma predict_eq_leafClass_routedLeaf (T : UnivariateTree J K) (x : J → ℝ) :
    T.predict x = T.leafClass (T.routedLeaf x) := by
  rw [predict_apply, QueryDecisionTree.eval_apply, toQueryTree_leafLabel, routedLeaf_apply]

end Basic

section DecidableClass

variable {J K : Type*} [DecidableEq K]

/-- Subset $L_k^r$ of leaves of $T$ whose assigned class label equals $k$. -/
def classLeaves (T : UnivariateTree J K) (k : K) : Finset ℕ :=
  (leafNodes T.depth).filter (fun l ↦ T.leafClass l = k)
lemma classLeaves_def (T : UnivariateTree J K) (k : K) :
    T.classLeaves k = (leafNodes T.depth).filter (fun l ↦ T.leafClass l = k) := by rfl
@[simp, grind =] lemma mem_classLeaves {T : UnivariateTree J K} {k : K} {l : ℕ} :
    l ∈ T.classLeaves k ↔ l ∈ leafNodes T.depth ∧ T.leafClass l = k := Finset.mem_filter

/-- Every leaf in `T.classLeaves k` belongs to `leafNodes T.depth`. -/
lemma classLeaves_subset_leafNodes (T : UnivariateTree J K) (k : K) :
    T.classLeaves k ⊆ leafNodes T.depth := Finset.filter_subset _ _

/-- Binary indicator $\phi_l^r \in \{0, 1\}$ equal to $0$ on $k^*$ and $1$ otherwise. -/
def leafClassMismatch (T : UnivariateTree J K) (kStar : K) (l : ℕ) : ℝ :=
  if T.leafClass l = kStar then 0 else 1
lemma leafClassMismatch_def (T : UnivariateTree J K) (kStar : K) :
    T.leafClassMismatch kStar = fun l ↦ if T.leafClass l = kStar then 0 else 1 := by rfl
@[grind =] lemma leafClassMismatch_apply (T : UnivariateTree J K) (kStar : K) (l : ℕ) :
    T.leafClassMismatch kStar l = if T.leafClass l = kStar then 0 else 1 := by rfl
@[simp] lemma leafClassMismatch_eq_zero_of_eq {T : UnivariateTree J K} {kStar : K} {l : ℕ}
    (h : T.leafClass l = kStar) : T.leafClassMismatch kStar l = 0 := by
  simp [leafClassMismatch_apply, h]
@[simp] lemma leafClassMismatch_eq_one_of_ne {T : UnivariateTree J K} {kStar : K} {l : ℕ}
    (h : T.leafClass l ≠ kStar) : T.leafClassMismatch kStar l = 1 := by
  simp [leafClassMismatch_apply, h]
@[simp, grind =] lemma leafClassMismatch_eq_zero_iff {T : UnivariateTree J K} {kStar : K} {l : ℕ} :
    T.leafClassMismatch kStar l = 0 ↔ T.leafClass l = kStar := by
  rw [leafClassMismatch_apply]; split_ifs with h <;> simp [h]
@[simp, grind =] lemma leafClassMismatch_eq_one_iff {T : UnivariateTree J K} {kStar : K} {l : ℕ} :
    T.leafClassMismatch kStar l = 1 ↔ T.leafClass l ≠ kStar := by
  rw [leafClassMismatch_apply]; split_ifs with h <;> simp [h]

/-- The mismatch parameter $\phi_l^r$ is nonnegative. -/
@[simp] lemma leafClassMismatch_nonneg (T : UnivariateTree J K) (kStar : K) (l : ℕ) :
    0 ≤ T.leafClassMismatch kStar l := by
  rw [leafClassMismatch_apply]; split_ifs
  · exact le_rfl
  · exact zero_le_one

/-- The mismatch parameter $\phi_l^r$ is at most $1$. -/
@[simp] lemma leafClassMismatch_le_one (T : UnivariateTree J K) (kStar : K) (l : ℕ) :
    T.leafClassMismatch kStar l ≤ 1 := by
  rw [leafClassMismatch_apply]; split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The mismatch parameter $\phi_l^r$ takes binary values in $\{0, 1\}$. -/
lemma isBinaryVal_leafClassMismatch (T : UnivariateTree J K) (kStar : K) (l : ℕ) :
    IsBinaryVal (T.leafClassMismatch kStar l) := by
  rw [leafClassMismatch_apply]; split_ifs
  · exact isBinaryVal_zero
  · exact isBinaryVal_one

/-- Disjunctive binary characterization of `leafClassMismatch`. -/
lemma leafClassMismatch_eq_zero_or_one (T : UnivariateTree J K) (kStar : K) (l : ℕ) :
    T.leafClassMismatch kStar l = 0 ∨ T.leafClassMismatch kStar l = 1 :=
  T.isBinaryVal_leafClassMismatch kStar l

end DecidableClass

end UnivariateTree

/-- Weighted ensemble of univariate classification trees with tree weights $w^r \in \mathbb{R}$. -/
@[ext]
structure WeightedForest (R_idx J K : Type*) where
  /-- Member univariate tree $T^r$ at tree index $r$. -/
  tree : R_idx → UnivariateTree J K
  /-- Voting weight $w^r \in \mathbb{R}$ assigned to tree $r$. -/
  weight : R_idx → ℝ

namespace WeightedForest

section General

variable {R_idx J K : Type*}

@[simp] lemma mk_tree (t : R_idx → UnivariateTree J K) (w : R_idx → ℝ) :
    (WeightedForest.mk t w).tree = t := by rfl
@[simp] lemma mk_weight (t : R_idx → UnivariateTree J K) (w : R_idx → ℝ) :
    (WeightedForest.mk t w).weight = w := by rfl

/-- Strict threshold margin $c_t^r > \varepsilon$ across all ancestors of all leaves in $F$. -/
def HasThresholdMargin (F : WeightedForest R_idx J K) (ε : ℝ) : Prop :=
  ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ ancestors (F.tree r).depth l,
    ε < (F.tree r).threshold t
lemma hasThresholdMargin_def (F : WeightedForest R_idx J K) (ε : ℝ) :
    F.HasThresholdMargin ε ↔ ∀ r, ∀ l ∈ leafNodes (F.tree r).depth,
      ∀ t ∈ ancestors (F.tree r).depth l, ε < (F.tree r).threshold t := by rfl
@[simp, grind =] lemma hasThresholdMargin_iff {F : WeightedForest R_idx J K} {ε : ℝ} :
    F.HasThresholdMargin ε ↔ ∀ r, ∀ l ∈ leafNodes (F.tree r).depth,
      ∀ t ∈ ancestors (F.tree r).depth l, ε < (F.tree r).threshold t := by rfl

/-- Nonnegativity $w^r \ge 0$ of all tree voting weights in the forest. -/
def HasNonnegWeights (F : WeightedForest R_idx J K) : Prop := ∀ r : R_idx, 0 ≤ F.weight r
lemma hasNonnegWeights_def (F : WeightedForest R_idx J K) :
    F.HasNonnegWeights ↔ ∀ r : R_idx, 0 ≤ F.weight r := by rfl
@[simp, grind =] lemma hasNonnegWeights_iff {F : WeightedForest R_idx J K} :
    F.HasNonnegWeights ↔ ∀ r : R_idx, 0 ≤ F.weight r := by rfl

/-- Unit-weight condition $w^r = 1$ for equally weighted classification ensembles. -/
def HasUnitWeights (F : WeightedForest R_idx J K) : Prop := ∀ r : R_idx, F.weight r = 1
lemma hasUnitWeights_def (F : WeightedForest R_idx J K) :
    F.HasUnitWeights ↔ ∀ r : R_idx, F.weight r = 1 := by rfl
@[simp, grind =] lemma hasUnitWeights_iff {F : WeightedForest R_idx J K} :
    F.HasUnitWeights ↔ ∀ r : R_idx, F.weight r = 1 := by rfl

/-- Every unit-weighted forest has nonnegative tree weights. -/
lemma HasUnitWeights.hasNonnegWeights {F : WeightedForest R_idx J K} (h : F.HasUnitWeights) :
    F.HasNonnegWeights := fun r ↦ by rw [h r]; exact zero_le_one

end General

section Voting

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq K]

/-- Subset $\Delta_k(x)$ of trees in $F$ whose prediction at $x$ equals class $k$. -/
noncomputable def treesVotingFor (F : WeightedForest R_idx J K) (k : K) (x : J → ℝ) :
    Finset R_idx := Finset.univ.filter (fun r ↦ (F.tree r).predict x = k)
lemma treesVotingFor_def (F : WeightedForest R_idx J K) (k : K) (x : J → ℝ) :
    F.treesVotingFor k x = Finset.univ.filter (fun r ↦ (F.tree r).predict x = k) := by rfl
@[simp, grind =] lemma mem_treesVotingFor {F : WeightedForest R_idx J K} {k : K} {x : J → ℝ}
    {r : R_idx} : r ∈ F.treesVotingFor k x ↔ (F.tree r).predict x = k := by
  rw [treesVotingFor_def, Finset.mem_filter]; simp

/-- Total weight $\sum_{r \in \Delta_k(x)} w^r$ of trees in $F$ classifying $x$ in class $k$. -/
noncomputable def classVoteWeight (F : WeightedForest R_idx J K) (k : K) (x : J → ℝ) : ℝ :=
  ∑ r ∈ F.treesVotingFor k x, F.weight r
lemma classVoteWeight_def (F : WeightedForest R_idx J K) (k : K) (x : J → ℝ) :
    F.classVoteWeight k x = ∑ r ∈ F.treesVotingFor k x, F.weight r := by rfl
@[grind =] lemma classVoteWeight_apply (F : WeightedForest R_idx J K) (k : K) (x : J → ℝ) :
    F.classVoteWeight k x = ∑ r ∈ F.treesVotingFor k x, F.weight r := by rfl

/-- Weighted majority-vote classification assigning target class $k^*$ to $x$. -/
def ClassifiesAs (F : WeightedForest R_idx J K) (x : J → ℝ) (kStar : K) : Prop :=
  ∀ k : K, k ≠ kStar → F.classVoteWeight k x ≤ F.classVoteWeight kStar x
lemma classifiesAs_def (F : WeightedForest R_idx J K) (x : J → ℝ) (kStar : K) :
    F.ClassifiesAs x kStar ↔ ∀ k, k ≠ kStar → F.classVoteWeight k x ≤ F.classVoteWeight kStar x :=
  Iff.rfl
@[simp, grind =] lemma classifiesAs_iff {F : WeightedForest R_idx J K} {x : J → ℝ} {kStar : K} :
    F.ClassifiesAs x kStar ↔ ∀ k, k ≠ kStar → F.classVoteWeight k x ≤ F.classVoteWeight kStar x :=
  Iff.rfl

/-- Optimality predicate for minimum-cost feature shift from $x_0$ into class $k^*$. -/
def IsOptimalMinCostFS (F : WeightedForest R_idx J K) (cost : (J → ℝ) → (J → ℝ) → ℝ)
    (x₀ : J → ℝ) (kStar : K) (xStar : J → ℝ) : Prop :=
  F.ClassifiesAs xStar kStar ∧ ∀ x : J → ℝ, F.ClassifiesAs x kStar → cost x₀ xStar ≤ cost x₀ x
lemma isOptimalMinCostFS_def (F : WeightedForest R_idx J K) (cost : (J → ℝ) → (J → ℝ) → ℝ)
    (x₀ : J → ℝ) (kStar : K) (xStar : J → ℝ) : F.IsOptimalMinCostFS cost x₀ kStar xStar ↔
      F.ClassifiesAs xStar kStar ∧ ∀ x, F.ClassifiesAs x kStar → cost x₀ xStar ≤ cost x₀ x :=
  Iff.rfl
@[simp, grind =] lemma isOptimalMinCostFS_iff {F : WeightedForest R_idx J K}
    {cost : (J → ℝ) → (J → ℝ) → ℝ} {x₀ : J → ℝ} {kStar : K} {xStar : J → ℝ} :
    F.IsOptimalMinCostFS cost x₀ kStar xStar ↔
      F.ClassifiesAs xStar kStar ∧ ∀ x, F.ClassifiesAs x kStar → cost x₀ xStar ≤ cost x₀ x :=
  Iff.rfl

end Voting

section FeatureOccurrences

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]

/-- Total number of branch-node splits across the forest $F$ that test feature $j \in J$. -/
def featureOccurrences (F : WeightedForest R_idx J K) (j : J) : ℕ :=
  ∑ r : R_idx, ((branchNodes (F.tree r).depth).filter (fun t ↦ (F.tree r).splitVar t = j)).card
lemma featureOccurrences_def (F : WeightedForest R_idx J K) (j : J) :
    F.featureOccurrences j = ∑ r,
      ((branchNodes (F.tree r).depth).filter (fun t ↦ (F.tree r).splitVar t = j)).card := by rfl
@[grind =] lemma featureOccurrences_apply (F : WeightedForest R_idx J K) (j : J) :
    F.featureOccurrences j = ∑ r,
      ((branchNodes (F.tree r).depth).filter (fun t ↦ (F.tree r).splitVar t = j)).card := by rfl

/-- Total forest-wide occurrence count $b_t^r$ of the split feature at node $t$ of tree $r$. -/
def nodeVarOccurrences (F : WeightedForest R_idx J K) (r : R_idx) (t : ℕ) : ℕ :=
  F.featureOccurrences ((F.tree r).splitVar t)
lemma nodeVarOccurrences_def (F : WeightedForest R_idx J K) (r : R_idx) (t : ℕ) :
    F.nodeVarOccurrences r t = F.featureOccurrences ((F.tree r).splitVar t) := by rfl
@[grind =] lemma nodeVarOccurrences_apply (F : WeightedForest R_idx J K) (r : R_idx) (t : ℕ) :
    F.nodeVarOccurrences r t = F.featureOccurrences ((F.tree r).splitVar t) := by rfl

/-- Every branch node $t \in \mathcal{B}_{D_r}$ of tree $r$ has $b_t^r > 0$. -/
lemma nodeVarOccurrences_pos (F : WeightedForest R_idx J K) (r : R_idx) {t : ℕ}
    (ht : t ∈ branchNodes (F.tree r).depth) : 0 < F.nodeVarOccurrences r t := by
  rw [nodeVarOccurrences_apply, featureOccurrences_apply]
  let f : R_idx → ℕ := fun r' ↦ ((branchNodes (F.tree r').depth).filter
    (fun u ↦ (F.tree r').splitVar u = (F.tree r).splitVar t)).card
  have hcard : 0 < f r := Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩
  exact hcard.trans_le (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))

/-- Set of features in $J$ tested at least once among the branch nodes of $F$. -/
def usedFeatures [Fintype J] (F : WeightedForest R_idx J K) : Finset J :=
  Finset.univ.filter (fun j ↦ 0 < F.featureOccurrences j)
lemma usedFeatures_def [Fintype J] (F : WeightedForest R_idx J K) :
    F.usedFeatures = Finset.univ.filter (fun j ↦ 0 < F.featureOccurrences j) := by rfl
@[simp, grind =] lemma mem_usedFeatures [Fintype J] {F : WeightedForest R_idx J K} {j : J} :
    j ∈ F.usedFeatures ↔ 0 < F.featureOccurrences j := by
  rw [usedFeatures_def, Finset.mem_filter]; simp

end FeatureOccurrences

end WeightedForest

/-- Candidate solution $(x, z)$ for the distance-based feature shift formulation. -/
@[ext]
structure DistanceFSCandidate (R_idx J : Type*) where
  /-- Perturbed feature vector $x : J \to \mathbb{R}$. -/
  x : J → ℝ
  /-- Leaf-routing indicator variables $z_l^r \in \mathbb{R}$. -/
  z : R_idx → ℕ → ℝ

namespace DistanceFSCandidate

@[simp] lemma mk_x {R_idx J : Type*} (x : J → ℝ) (z : R_idx → ℕ → ℝ) :
    (DistanceFSCandidate.mk x z).x = x := by rfl
@[simp] lemma mk_z {R_idx J : Type*} (x : J → ℝ) (z : R_idx → ℕ → ℝ) :
    (DistanceFSCandidate.mk x z).z = z := by rfl

end DistanceFSCandidate

section DistanceFormulations

variable {R_idx J K : Type*}

/-- Canonical binary leaf-routing indicator for `F.tree r` on input $x$. -/
noncomputable def canonicalLeafIndicator (F : WeightedForest R_idx J K) (x : J → ℝ)
    (r : R_idx) (l : ℕ) : ℝ := if (F.tree r).routedLeaf x = l then 1 else 0
lemma canonicalLeafIndicator_def (F : WeightedForest R_idx J K) (x : J → ℝ) :
    canonicalLeafIndicator F x = fun r l ↦ if (F.tree r).routedLeaf x = l then 1 else 0 := by rfl
@[grind =] lemma canonicalLeafIndicator_apply (F : WeightedForest R_idx J K) (x : J → ℝ)
    (r : R_idx) (l : ℕ) :
    canonicalLeafIndicator F x r l = if (F.tree r).routedLeaf x = l then 1 else 0 := by rfl
@[simp] lemma canonicalLeafIndicator_eq_one_of_eq {F : WeightedForest R_idx J K} {x : J → ℝ}
    {r : R_idx} {l : ℕ} (h : (F.tree r).routedLeaf x = l) :
    canonicalLeafIndicator F x r l = 1 := by simp [canonicalLeafIndicator_apply, h]
@[simp] lemma canonicalLeafIndicator_eq_zero_of_ne {F : WeightedForest R_idx J K} {x : J → ℝ}
    {r : R_idx} {l : ℕ} (h : (F.tree r).routedLeaf x ≠ l) :
    canonicalLeafIndicator F x r l = 0 := by simp [canonicalLeafIndicator_apply, h]

/-- Every value of `canonicalLeafIndicator` is binary in $\{0, 1\}$. -/
lemma isBinaryVal_canonicalLeafIndicator (F : WeightedForest R_idx J K) (x : J → ℝ)
    (r : R_idx) (l : ℕ) : IsBinaryVal (canonicalLeafIndicator F x r l) := by
  rw [canonicalLeafIndicator_apply]; split_ifs
  · exact isBinaryVal_one
  · exact isBinaryVal_zero

/-- Summing `canonicalLeafIndicator F x r` over the leaves of `F.tree r` equals $1$. -/
@[simp] lemma sum_canonicalLeafIndicator (F : WeightedForest R_idx J K) (x : J → ℝ) (r : R_idx) :
    ∑ l ∈ leafNodes (F.tree r).depth, canonicalLeafIndicator F x r l = 1 := by
  simp only [canonicalLeafIndicator_apply, Finset.sum_ite_eq,
    (F.tree r).routedLeaf_mem_leafNodes x, ↓reduceIte]

/-- Nonlinear left-ancestor split constraint $x_{v_t^r} z_l^r \le c_t^r - \varepsilon$. -/
def IsLeftSplitFeasible (F : WeightedForest R_idx J K) (ε : ℝ)
    (cand : DistanceFSCandidate R_idx J) : Prop :=
  ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ leftAncestors (F.tree r).depth l,
    cand.x ((F.tree r).splitVar t) * cand.z r l ≤ (F.tree r).threshold t - ε
lemma isLeftSplitFeasible_def (F : WeightedForest R_idx J K) (ε : ℝ)
    (cand : DistanceFSCandidate R_idx J) : IsLeftSplitFeasible F ε cand ↔
      ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ leftAncestors (F.tree r).depth l,
        cand.x ((F.tree r).splitVar t) * cand.z r l ≤ (F.tree r).threshold t - ε := by rfl
@[simp, grind =] lemma isLeftSplitFeasible_iff {F : WeightedForest R_idx J K} {ε : ℝ}
    {cand : DistanceFSCandidate R_idx J} : IsLeftSplitFeasible F ε cand ↔
      ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ leftAncestors (F.tree r).depth l,
        cand.x ((F.tree r).splitVar t) * cand.z r l ≤ (F.tree r).threshold t - ε := by rfl

/-- Nonlinear right-ancestor split constraint $(x_{v_t^r} - c_t^r) z_l^r \ge 0$. -/
def IsRightSplitFeasible (F : WeightedForest R_idx J K)
    (cand : DistanceFSCandidate R_idx J) : Prop :=
  ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ rightAncestors (F.tree r).depth l,
    0 ≤ (cand.x ((F.tree r).splitVar t) - (F.tree r).threshold t) * cand.z r l
lemma isRightSplitFeasible_def (F : WeightedForest R_idx J K) (cand : DistanceFSCandidate R_idx J) :
    IsRightSplitFeasible F cand ↔ ∀ r, ∀ l ∈ leafNodes (F.tree r).depth,
      ∀ t ∈ rightAncestors (F.tree r).depth l,
        0 ≤ (cand.x ((F.tree r).splitVar t) - (F.tree r).threshold t) * cand.z r l := by rfl
@[simp, grind =] lemma isRightSplitFeasible_iff {F : WeightedForest R_idx J K}
    {cand : DistanceFSCandidate R_idx J} : IsRightSplitFeasible F cand ↔
      ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ rightAncestors (F.tree r).depth l,
        0 ≤ (cand.x ((F.tree r).splitVar t) - (F.tree r).threshold t) * cand.z r l := by rfl

/-- Leaf assignment simplex and binary integrality constraints on $z_l^r$ in every tree $r$. -/
def IsLeafSimplexFeasible (F : WeightedForest R_idx J K)
    (cand : DistanceFSCandidate R_idx J) : Prop :=
  (∀ r, ∑ l ∈ leafNodes (F.tree r).depth, cand.z r l = 1) ∧
    ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, IsBinaryVal (cand.z r l)
lemma isLeafSimplexFeasible_def (F : WeightedForest R_idx J K)
    (cand : DistanceFSCandidate R_idx J) : IsLeafSimplexFeasible F cand ↔
      (∀ r, ∑ l ∈ leafNodes (F.tree r).depth, cand.z r l = 1) ∧
        ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, IsBinaryVal (cand.z r l) := by rfl
@[simp, grind =] lemma isLeafSimplexFeasible_iff {F : WeightedForest R_idx J K}
    {cand : DistanceFSCandidate R_idx J} : IsLeafSimplexFeasible F cand ↔
      (∀ r, ∑ l ∈ leafNodes (F.tree r).depth, cand.z r l = 1) ∧
        ∀ r, ∀ l ∈ leafNodes (F.tree r).depth, IsBinaryVal (cand.z r l) := by rfl

end DistanceFormulations

section DistanceVotingFormulations

variable {R_idx J K : Type*} [Fintype R_idx] [DecidableEq K]

/-- Weighted majority-voting constraint for all $k \ne k^*$. -/
def IsMajorityVoteFeasible (F : WeightedForest R_idx J K) (kStar : K)
    (cand : DistanceFSCandidate R_idx J) : Prop :=
  ∀ k : K, k ≠ kStar → ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves k, F.weight r * cand.z r l ≤
    ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves kStar, F.weight r * cand.z r l
lemma isMajorityVoteFeasible_def (F : WeightedForest R_idx J K) (kStar : K)
    (cand : DistanceFSCandidate R_idx J) : IsMajorityVoteFeasible F kStar cand ↔ ∀ k : K,
      k ≠ kStar → ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves k, F.weight r * cand.z r l ≤
        ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves kStar, F.weight r * cand.z r l := by rfl
@[simp, grind =] lemma isMajorityVoteFeasible_iff {F : WeightedForest R_idx J K} {kStar : K}
    {cand : DistanceFSCandidate R_idx J} : IsMajorityVoteFeasible F kStar cand ↔ ∀ k : K,
      k ≠ kStar → ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves k, F.weight r * cand.z r l ≤
        ∑ r : R_idx, ∑ l ∈ (F.tree r).classLeaves kStar, F.weight r * cand.z r l := by rfl

/-- Full MINLP feasibility predicate for the distance-based feature shift formulation. -/
def IsDistanceFSFeasible (F : WeightedForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : DistanceFSCandidate R_idx J) : Prop :=
  IsLeftSplitFeasible F ε cand ∧ IsRightSplitFeasible F cand ∧
    IsLeafSimplexFeasible F cand ∧ IsMajorityVoteFeasible F kStar cand
lemma isDistanceFSFeasible_def (F : WeightedForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : DistanceFSCandidate R_idx J) : IsDistanceFSFeasible F ε kStar cand ↔
      IsLeftSplitFeasible F ε cand ∧ IsRightSplitFeasible F cand ∧
        IsLeafSimplexFeasible F cand ∧ IsMajorityVoteFeasible F kStar cand := by rfl
@[simp, grind =] lemma isDistanceFSFeasible_iff {F : WeightedForest R_idx J K} {ε : ℝ} {kStar : K}
    {cand : DistanceFSCandidate R_idx J} : IsDistanceFSFeasible F ε kStar cand ↔
      IsLeftSplitFeasible F ε cand ∧ IsRightSplitFeasible F cand ∧
        IsLeafSimplexFeasible F cand ∧ IsMajorityVoteFeasible F kStar cand := by rfl

/-- Optimality predicate for the distance-based MINLP feature shift problem from $x_0$. -/
def IsOptimalDistanceFS (F : WeightedForest R_idx J K) (cost : (J → ℝ) → (J → ℝ) → ℝ)
    (x₀ : J → ℝ) (ε : ℝ) (kStar : K) (candStar : DistanceFSCandidate R_idx J) : Prop :=
  IsDistanceFSFeasible F ε kStar candStar ∧ ∀ cand : DistanceFSCandidate R_idx J,
    IsDistanceFSFeasible F ε kStar cand → cost x₀ candStar.x ≤ cost x₀ cand.x
lemma isOptimalDistanceFS_def (F : WeightedForest R_idx J K) (cost : (J → ℝ) → (J → ℝ) → ℝ)
    (x₀ : J → ℝ) (ε : ℝ) (kStar : K) (candStar : DistanceFSCandidate R_idx J) :
    IsOptimalDistanceFS F cost x₀ ε kStar candStar ↔ IsDistanceFSFeasible F ε kStar candStar ∧
      ∀ cand, IsDistanceFSFeasible F ε kStar cand → cost x₀ candStar.x ≤ cost x₀ cand.x := by rfl
@[simp, grind =] lemma isOptimalDistanceFS_iff {F : WeightedForest R_idx J K}
    {cost : (J → ℝ) → (J → ℝ) → ℝ} {x₀ : J → ℝ} {ε : ℝ} {kStar : K}
    {candStar : DistanceFSCandidate R_idx J} :
    IsOptimalDistanceFS F cost x₀ ε kStar candStar ↔ IsDistanceFSFeasible F ε kStar candStar ∧
      ∀ cand, IsDistanceFSFeasible F ε kStar cand → cost x₀ candStar.x ≤ cost x₀ cand.x := by rfl

/-- Big-$M$ linearized routing feasibility for normalized feature shifts $x \in [0, 1]^J$. -/
def IsDistanceBigMFeasible (F : WeightedForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : DistanceFSCandidate R_idx J) : Prop :=
  (∀ r : R_idx, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ leftAncestors (F.tree r).depth l,
    cand.x ((F.tree r).splitVar t) ≤ (F.tree r).threshold t - ε + (1 - cand.z r l)) ∧
  (∀ r : R_idx, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ rightAncestors (F.tree r).depth l,
    (F.tree r).threshold t * cand.z r l ≤ cand.x ((F.tree r).splitVar t)) ∧
  IsLeafSimplexFeasible F cand ∧ IsMajorityVoteFeasible F kStar cand
lemma isDistanceBigMFeasible_def (F : WeightedForest R_idx J K) (ε : ℝ) (kStar : K)
    (cand : DistanceFSCandidate R_idx J) : IsDistanceBigMFeasible F ε kStar cand ↔
      (∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ leftAncestors (F.tree r).depth l,
          cand.x ((F.tree r).splitVar t) ≤ (F.tree r).threshold t - ε + (1 - cand.z r l)) ∧
        (∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ rightAncestors (F.tree r).depth l,
          (F.tree r).threshold t * cand.z r l ≤ cand.x ((F.tree r).splitVar t)) ∧
        IsLeafSimplexFeasible F cand ∧ IsMajorityVoteFeasible F kStar cand := by rfl
@[simp, grind =] lemma isDistanceBigMFeasible_iff {F : WeightedForest R_idx J K} {ε : ℝ} {kStar : K}
    {cand : DistanceFSCandidate R_idx J} : IsDistanceBigMFeasible F ε kStar cand ↔
      (∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ leftAncestors (F.tree r).depth l,
          cand.x ((F.tree r).splitVar t) ≤ (F.tree r).threshold t - ε + (1 - cand.z r l)) ∧
        (∀ r, ∀ l ∈ leafNodes (F.tree r).depth, ∀ t ∈ rightAncestors (F.tree r).depth l,
          (F.tree r).threshold t * cand.z r l ≤ cand.x ((F.tree r).splitVar t)) ∧
        IsLeafSimplexFeasible F cand ∧ IsMajorityVoteFeasible F kStar cand := by rfl

end DistanceVotingFormulations

end Papers.arxiv_2412_03722
