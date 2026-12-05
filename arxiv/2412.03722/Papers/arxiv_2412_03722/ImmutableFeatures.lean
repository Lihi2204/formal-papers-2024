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
public import Papers.arxiv_2412_03722.RobustFormulations

import Mathlib.Tactic.NormNum

/-!
# Immutable Features and Effort-Zeroing Invariance

This module formalizes immutable features (such as fixed demographic attributes with zero
probability of change) and proves that resetting effort on any immutable feature to zero preserves
all branch and leaf-path probabilities, strictly reduces effort expenditure whenever positive
effort was placed on that feature, and preserves feasibility and objective values across all
`Max-path`, `Min-path`, and $\kappa$-path models under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_03722.StochasticForest.IsImmutableFeature`: predicate asserting that effort
  on feature $j$ never alters branch probabilities.
- `Papers.arxiv_2412_03722.zeroFeatureBeta`,
  `Papers.arxiv_2412_03722.MaxPathCandidate.zeroFeature`,
  `Papers.arxiv_2412_03722.MinPathCandidate.zeroFeature`,
  `Papers.arxiv_2412_03722.KappaPathNonlinearCandidate.zeroFeature`,
  `Papers.arxiv_2412_03722.KappaPathLinearCandidate.zeroFeature`: effort-zeroing operators.
- `Papers.arxiv_2412_03722.effortBudgetSum_zeroFeature_le`,
  `Papers.arxiv_2412_03722.effortBudgetSum_zeroFeature_lt`,
  `Papers.arxiv_2412_03722.isMaxPathFeasible_zeroFeature`,
  `Papers.arxiv_2412_03722.isMinPathFeasible_zeroFeature`,
  `Papers.arxiv_2412_03722.isKappaPathNonlinearFeasible_zeroFeature`,
  `Papers.arxiv_2412_03722.isKappaPathLinearFeasible_zeroFeature`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`):
- Section 2.2, `\label{tab:1}`: `StochasticForest.IsImmutableFeature`,
  `zeroFeatureBeta`, `effortBudgetSum_zeroFeature_lt`, `isMaxPathFeasible_zeroFeature`,
  `isRepairedMaxPathFeasible_zeroFeature`, `isMinPathFeasible_zeroFeature`,
  `isRepairedMinPathFeasible_zeroFeature`, `isKappaPathNonlinearFeasible_zeroFeature`,
  `isRepairedKappaPathNonlinearFeasible_zeroFeature`, `isKappaPathLinearFeasible_zeroFeature`,
  `isRepairedKappaPathLinearFeasible_zeroFeature`, `maxPathProbObj_zeroFeature`,
  `minPathProbObj_zeroFeature`, `kappaPathProbObj_zeroFeature`.

## Formalization Notes

None in Section 4.1.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

namespace StochasticForest

/-- Feature $j \in J$ is immutable in `SF` if effort at nodes splitting on $j$ never alters
branch probabilities. -/
def IsImmutableFeature {R_idx J K : Type*} (SF : StochasticForest R_idx J K) (j : J) : Prop :=
  ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
    (SF.forest.tree r).splitVar t = j → ∀ e ∈ Finset.Iic SF.maxUnitEffort,
      SF.effortProb r l t e = SF.baseProb r l t
lemma isImmutableFeature_def {R_idx J K : Type*} (SF : StochasticForest R_idx J K) (j : J) :
    SF.IsImmutableFeature j ↔
      ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
        (SF.forest.tree r).splitVar t = j → ∀ e ∈ Finset.Iic SF.maxUnitEffort,
          SF.effortProb r l t e = SF.baseProb r l t := by rfl
@[simp, grind =] lemma isImmutableFeature_iff {R_idx J K : Type*}
    {SF : StochasticForest R_idx J K} {j : J} : SF.IsImmutableFeature j ↔
      ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, ∀ t ∈ branchNodes (SF.forest.tree r).depth,
        (SF.forest.tree r).splitVar t = j → ∀ e ∈ Finset.Iic SF.maxUnitEffort,
          SF.effortProb r l t e = SF.baseProb r l t := by rfl

end StochasticForest

/-- Effort assignment resetting every branch node splitting on feature $j$ to zero effort. -/
def zeroFeatureBeta {R_idx J K : Type*} [DecidableEq J] (F : WeightedForest R_idx J K) (j : J)
    (beta : R_idx → ℕ → ℕ → ℝ) (r : R_idx) (t e : ℕ) : ℝ :=
  if (F.tree r).splitVar t = j then (if e = 0 then 1 else 0) else beta r t e
lemma zeroFeatureBeta_def {R_idx J K : Type*} [DecidableEq J] (F : WeightedForest R_idx J K)
    (j : J) (beta : R_idx → ℕ → ℕ → ℝ) : zeroFeatureBeta F j beta =
      fun r t e ↦ if (F.tree r).splitVar t = j then (if e = 0 then 1 else 0) else beta r t e := by
  rfl
@[simp, grind =] lemma zeroFeatureBeta_apply {R_idx J K : Type*} [DecidableEq J]
    (F : WeightedForest R_idx J K) (j : J) (beta : R_idx → ℕ → ℕ → ℝ) (r : R_idx) (t e : ℕ) :
    zeroFeatureBeta F j beta r t e =
      if (F.tree r).splitVar t = j then (if e = 0 then 1 else 0) else beta r t e := by rfl

namespace MaxPathCandidate

/-- Zero out effort allocated to feature $j$ in a `MaxPathCandidate`. -/
def zeroFeature {R_idx J K : Type*} [DecidableEq J] (cand : MaxPathCandidate R_idx J)
    (F : WeightedForest R_idx J K) (j : J) : MaxPathCandidate R_idx J :=
  ⟨cand.x, cand.z, zeroFeatureBeta F j cand.beta, cand.gamma, cand.theta⟩
lemma zeroFeature_def {R_idx J K : Type*} [DecidableEq J] (cand : MaxPathCandidate R_idx J)
    (F : WeightedForest R_idx J K) (j : J) : cand.zeroFeature F j =
      ⟨cand.x, cand.z, zeroFeatureBeta F j cand.beta, cand.gamma, cand.theta⟩ := by rfl
@[simp, grind =] lemma zeroFeature_x {R_idx J K : Type*} [DecidableEq J]
    (c : MaxPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).x = c.x := by rfl
@[simp, grind =] lemma zeroFeature_z {R_idx J K : Type*} [DecidableEq J]
    (c : MaxPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).z = c.z := by rfl
@[simp, grind =] lemma zeroFeature_beta {R_idx J K : Type*} [DecidableEq J]
    (c : MaxPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).beta = zeroFeatureBeta F j c.beta := by rfl
@[simp, grind =] lemma zeroFeature_gamma {R_idx J K : Type*} [DecidableEq J]
    (c : MaxPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).gamma = c.gamma := by rfl
@[simp, grind =] lemma zeroFeature_theta {R_idx J K : Type*} [DecidableEq J]
    (c : MaxPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).theta = c.theta := by rfl
@[simp, grind =] lemma toDistanceCandidate_zeroFeature {R_idx J K : Type*} [DecidableEq J]
    (c : MaxPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).toDistanceCandidate = c.toDistanceCandidate := by
  ext <;> simp

end MaxPathCandidate

namespace MinPathCandidate

/-- Zero out effort allocated to feature $j$ in a `MinPathCandidate`. -/
def zeroFeature {R_idx J K : Type*} [DecidableEq J] (cand : MinPathCandidate R_idx J)
    (F : WeightedForest R_idx J K) (j : J) : MinPathCandidate R_idx J :=
  ⟨cand.base.zeroFeature F j, cand.y⟩
lemma zeroFeature_def {R_idx J K : Type*} [DecidableEq J] (c : MinPathCandidate R_idx J)
    (F : WeightedForest R_idx J K) (j : J) :
    c.zeroFeature F j = ⟨c.base.zeroFeature F j, c.y⟩ := by rfl
@[simp, grind =] lemma zeroFeature_base {R_idx J K : Type*} [DecidableEq J]
    (c : MinPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).base = c.base.zeroFeature F j := by rfl
@[simp, grind =] lemma zeroFeature_y {R_idx J K : Type*} [DecidableEq J]
    (c : MinPathCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).y = c.y := by rfl

end MinPathCandidate

namespace KappaPathNonlinearCandidate

/-- Zero out effort allocated to feature $j$ in a `KappaPathNonlinearCandidate`. -/
def zeroFeature {R_idx J K : Type*} [DecidableEq J]
    (cand : KappaPathNonlinearCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    KappaPathNonlinearCandidate R_idx J := ⟨cand.base.zeroFeature F j, cand.alpha⟩
lemma zeroFeature_def {R_idx J K : Type*} [DecidableEq J]
    (c : KappaPathNonlinearCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    c.zeroFeature F j = ⟨c.base.zeroFeature F j, c.alpha⟩ := by rfl
@[simp, grind =] lemma zeroFeature_base {R_idx J K : Type*} [DecidableEq J]
    (c : KappaPathNonlinearCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).base = c.base.zeroFeature F j := by rfl
@[simp, grind =] lemma zeroFeature_alpha {R_idx J K : Type*} [DecidableEq J]
    (c : KappaPathNonlinearCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).alpha = c.alpha := by rfl

end KappaPathNonlinearCandidate

namespace KappaPathLinearCandidate

/-- Zero out effort allocated to feature $j$ in a `KappaPathLinearCandidate`. -/
def zeroFeature {R_idx J K : Type*} [DecidableEq J] (cand : KappaPathLinearCandidate R_idx J)
    (F : WeightedForest R_idx J K) (j : J) : KappaPathLinearCandidate R_idx J :=
  ⟨cand.nonlinear.zeroFeature F j, cand.u⟩
lemma zeroFeature_def {R_idx J K : Type*} [DecidableEq J] (c : KappaPathLinearCandidate R_idx J)
    (F : WeightedForest R_idx J K) (j : J) :
    c.zeroFeature F j = ⟨c.nonlinear.zeroFeature F j, c.u⟩ := by rfl
@[simp, grind =] lemma zeroFeature_nonlinear {R_idx J K : Type*} [DecidableEq J]
    (c : KappaPathLinearCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).nonlinear = c.nonlinear.zeroFeature F j := by rfl
@[simp, grind =] lemma zeroFeature_u {R_idx J K : Type*} [DecidableEq J]
    (c : KappaPathLinearCandidate R_idx J) (F : WeightedForest R_idx J K) (j : J) :
    (c.zeroFeature F j).u = c.u := by rfl

end KappaPathLinearCandidate

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `effectiveBranchProb`. -/
theorem StochasticForest.effectiveBranchProb_zeroFeatureBeta {R_idx J K : Type*} [DecidableEq J]
    {SF : StochasticForest R_idx J K} {j : J} (himm : SF.IsImmutableFeature j)
    (beta : R_idx → ℕ → ℕ → ℝ) {r : R_idx} {l t : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth)
    (ht : t ∈ branchNodes (SF.forest.tree r).depth) :
    SF.effectiveBranchProb (zeroFeatureBeta SF.forest j beta) r l t =
      SF.effectiveBranchProb beta r l t := by
  rw [StochasticForest.effectiveBranchProb_apply, StochasticForest.effectiveBranchProb_apply]
  by_cases hsplit : (SF.forest.tree r).splitVar t = j
  · have hzero : ∀ e ∈ Finset.Iic SF.maxUnitEffort, SF.effortProb r l t e - SF.baseProb r l t = 0 :=
      fun e he ↦ sub_eq_zero.mpr (himm r l hl t ht hsplit e he)
    rw [Finset.sum_eq_zero fun e he ↦ by rw [hzero e he, mul_zero],
      Finset.sum_eq_zero fun e he ↦ by rw [hzero e he, mul_zero]]
  · refine congrArg (SF.baseProb r l t + ·) (Finset.sum_congr rfl fun e _ ↦ ?_)
    simp only [zeroFeatureBeta_apply, hsplit, ↓reduceIte]

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `leafPathProb`. -/
theorem StochasticForest.leafPathProb_zeroFeatureBeta {R_idx J K : Type*} [DecidableEq J]
    {SF : StochasticForest R_idx J K} {j : J} (himm : SF.IsImmutableFeature j)
    (beta : R_idx → ℕ → ℕ → ℝ) {r : R_idx} {l : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth) :
    SF.leafPathProb (zeroFeatureBeta SF.forest j beta) r l = SF.leafPathProb beta r l := by
  rw [StochasticForest.leafPathProb_apply, StochasticForest.leafPathProb_apply]
  exact Finset.prod_congr rfl fun t ht ↦
    SF.effectiveBranchProb_zeroFeatureBeta himm beta hl (ancestors_subset_branchNodes _ _ ht)

/-- Zeroing effort on feature $j$ preserves `IsEffortSimplexFeasible`. -/
theorem isEffortSimplexFeasible_zeroFeature {R_idx J K : Type*} [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} (j : J)
    (hs : IsEffortSimplexFeasible SF cand) :
    IsEffortSimplexFeasible SF (cand.zeroFeature SF.forest j) := by
  rw [isEffortSimplexFeasible_iff] at hs ⊢
  refine ⟨fun r t ht ↦ ?_, fun r t ht e he ↦ ?_⟩
  · by_cases hsplit : (SF.forest.tree r).splitVar t = j
    · simp only [MaxPathCandidate.zeroFeature_beta, zeroFeatureBeta_apply, hsplit, ↓reduceIte,
        Finset.sum_ite_eq', Finset.mem_Iic, Nat.zero_le]
    · simp only [MaxPathCandidate.zeroFeature_beta, zeroFeatureBeta_apply, hsplit, ↓reduceIte]
      exact hs.1 r t ht
  · rw [MaxPathCandidate.zeroFeature_beta, zeroFeatureBeta_apply]
    split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero; exact hs.2 r t ht e he]

/-- Zeroing effort on feature $j$ preserves cross-tree effort consistency `IsEffortConsistent`. -/
theorem isEffortConsistent_zeroFeature {R_idx J K : Type*} [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} (j : J)
    (hc : IsEffortConsistent SF cand) :
    IsEffortConsistent SF (cand.zeroFeature SF.forest j) := by
  rw [isEffortConsistent_iff] at hc ⊢
  intro r r' t ht t' ht' e he hsplit
  simp only [MaxPathCandidate.zeroFeature_beta, zeroFeatureBeta_apply, hsplit]
  by_cases h1 : (SF.forest.tree r').splitVar t' = j
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]; exact hc r r' t ht t' ht' e he hsplit

private lemma zeroFeature_nodeBudget_eq_zero {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (SF : StochasticForest R_idx J K) (j : J) (beta : R_idx → ℕ → ℕ → ℝ)
    {r : R_idx} {t : ℕ} (hsplit : (SF.forest.tree r).splitVar t = j) :
    ∑ e ∈ Finset.Iic SF.maxUnitEffort,
      ((e : ℝ) * zeroFeatureBeta SF.forest j beta r t e) /
        (SF.forest.nodeVarOccurrences r t : ℝ) = 0 := by
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  simp only [zeroFeatureBeta_apply, hsplit, ↓reduceIte]
  rcases eq_or_ne e 0 with rfl | he0 <;> simp [*]

private lemma nodeBudget_nonneg_of_simplex {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J}
    (hs : IsEffortSimplexFeasible SF cand) (r : R_idx)
    {t : ℕ} (ht : t ∈ branchNodes (SF.forest.tree r).depth) (e : ℕ)
    (he : e ∈ Finset.Iic SF.maxUnitEffort) :
    0 ≤ ((e : ℝ) * cand.beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ) := by
  rw [isEffortSimplexFeasible_iff] at hs
  have hb0 := (isUnitIntervalVal_iff.mp (hs.2 r t ht e he).isUnitIntervalVal).1
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb0) (Nat.cast_nonneg _)

private lemma nodeBudget_zeroFeature_le {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} (j : J)
    (hs : IsEffortSimplexFeasible SF cand) (r : R_idx)
    {t : ℕ} (ht : t ∈ branchNodes (SF.forest.tree r).depth) :
    ∑ e ∈ Finset.Iic SF.maxUnitEffort,
        ((e : ℝ) * (cand.zeroFeature SF.forest j).beta r t e) /
          (SF.forest.nodeVarOccurrences r t : ℝ) ≤
      ∑ e ∈ Finset.Iic SF.maxUnitEffort,
        ((e : ℝ) * cand.beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ) := by
  rw [MaxPathCandidate.zeroFeature_beta]
  by_cases hsp : (SF.forest.tree r).splitVar t = j
  · rw [zeroFeature_nodeBudget_eq_zero SF j cand.beta hsp]
    exact Finset.sum_nonneg fun e he ↦ nodeBudget_nonneg_of_simplex hs r ht e he
  · exact Finset.sum_le_sum fun e _ ↦ by simp only [zeroFeatureBeta_apply, hsp, ↓reduceIte, le_rfl]

/-- Zeroing effort on feature $j$ never increases `effortBudgetSum` for simplex-feasible
candidates. -/
theorem effortBudgetSum_zeroFeature_le {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} (j : J)
    (hs : IsEffortSimplexFeasible SF cand) :
    effortBudgetSum SF (cand.zeroFeature SF.forest j).beta ≤ effortBudgetSum SF cand.beta := by
  rw [effortBudgetSum_apply, effortBudgetSum_apply]
  exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun t ht ↦
    nodeBudget_zeroFeature_le j hs r ht

/-- If positive effort is allocated at a branch node splitting on $j$, zeroing $j$ strictly
decreases `effortBudgetSum`. -/
theorem effortBudgetSum_zeroFeature_lt {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} {j : J}
    (hs : IsEffortSimplexFeasible SF cand) {r : R_idx}
    {t : ℕ} (ht : t ∈ branchNodes (SF.forest.tree r).depth)
    (hsplit : (SF.forest.tree r).splitVar t = j) {e : ℕ}
    (he : e ∈ Finset.Icc 1 SF.maxUnitEffort) (hbeta : cand.beta r t e = 1) :
    effortBudgetSum SF (cand.zeroFeature SF.forest j).beta < effortBudgetSum SF cand.beta := by
  rw [effortBudgetSum_apply, effortBudgetSum_apply]
  refine Finset.sum_lt_sum (fun r' _ ↦ Finset.sum_le_sum fun t' ht' ↦
    nodeBudget_zeroFeature_le j hs r' ht') ⟨r, Finset.mem_univ r, ?_⟩
  refine Finset.sum_lt_sum (fun t' ht' ↦ nodeBudget_zeroFeature_le j hs r ht') ⟨t, ht, ?_⟩
  rw [MaxPathCandidate.zeroFeature_beta, zeroFeature_nodeBudget_eq_zero SF j cand.beta hsplit]
  have hterm_pos : 0 < ((e : ℝ) * cand.beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ) := by
    rw [hbeta, mul_one]
    exact div_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp he).1)
      (Nat.cast_pos.mpr (WeightedForest.nodeVarOccurrences_pos SF.forest r ht))
  exact hterm_pos.trans_le (Finset.single_le_sum
    (f := fun e' : ℕ ↦ ((e' : ℝ) * cand.beta r t e') / (SF.forest.nodeVarOccurrences r t : ℝ))
    (fun e' he' ↦ nodeBudget_nonneg_of_simplex hs r ht e' he')
    (Finset.mem_Iic.mpr (Finset.mem_Icc.mp he).2))

/-- Zeroing effort on $j$ preserves `IsEffortBudgetFeasible` for simplex-feasible candidates. -/
theorem isEffortBudgetFeasible_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} (j : J)
    (hs : IsEffortSimplexFeasible SF cand) (hb : IsEffortBudgetFeasible SF cand) :
    IsEffortBudgetFeasible SF (cand.zeroFeature SF.forest j) := by
  rw [isEffortBudgetFeasible_iff] at hb ⊢; exact (effortBudgetSum_zeroFeature_le j hs).trans hb

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `IsThetaBoundFeasible`. -/
theorem isThetaBoundFeasible_zeroFeature {R_idx J K : Type*} [DecidableEq J] [DecidableEq K]
    {SF : StochasticForest R_idx J K} {kStar : K} {cand : MaxPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j) (htheta : IsThetaBoundFeasible SF kStar cand) :
    IsThetaBoundFeasible SF kStar (cand.zeroFeature SF.forest j) := by
  rw [isThetaBoundFeasible_iff] at htheta ⊢; refine ⟨fun r l hl ↦ ?_, htheta.2⟩
  simpa only [MaxPathCandidate.zeroFeature_theta, MaxPathCandidate.zeroFeature_gamma,
    MaxPathCandidate.zeroFeature_beta, SF.leafPathProb_zeroFeatureBeta himm cand.beta hl] using
    htheta.1 r l hl

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsRepairedThetaBoundFeasible`. -/
theorem isRepairedThetaBoundFeasible_zeroFeature {R_idx J K : Type*} [DecidableEq J] [DecidableEq K]
    {SF : StochasticForest R_idx J K} {kStar : K} {cand : MaxPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j) (htheta : IsRepairedThetaBoundFeasible SF kStar cand) :
    IsRepairedThetaBoundFeasible SF kStar (cand.zeroFeature SF.forest j) := by
  rw [isRepairedThetaBoundFeasible_iff] at htheta ⊢; refine ⟨fun r l hl ↦ ?_, htheta.2⟩
  simpa only [MaxPathCandidate.zeroFeature_theta, MaxPathCandidate.zeroFeature_gamma,
    MaxPathCandidate.zeroFeature_z, MaxPathCandidate.zeroFeature_beta,
    SF.leafPathProb_zeroFeatureBeta himm cand.beta hl] using htheta.1 r l hl

private lemma isNonEssentialVoteFeasible_zeroFeature {R_idx J K : Type*}
    [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {kStar : K}
    {cand : MaxPathCandidate R_idx J} (j : J) (hvote : IsNonEssentialVoteFeasible SF kStar cand) :
    IsNonEssentialVoteFeasible SF kStar (cand.zeroFeature SF.forest j) := by
  simpa [isNonEssentialVoteFeasible_iff, favorableTreeVote_apply] using hvote

private lemma isDistanceFSFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {cand : MaxPathCandidate R_idx J} (j : J)
    (hdist : IsDistanceFSFeasible SF.forest ε kStar cand.toDistanceCandidate) :
    IsDistanceFSFeasible SF.forest ε kStar (cand.zeroFeature SF.forest j).toDistanceCandidate := by
  simpa only [MaxPathCandidate.toDistanceCandidate_zeroFeature] using hdist

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves literal `Max-path`
feasibility. -/
theorem isLiteralMaxPathFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {cand : MaxPathCandidate R_idx J} {j : J} (himm : SF.IsImmutableFeature j)
    (hfeas : IsLiteralMaxPathFeasible SF ε kStar cand) :
    IsLiteralMaxPathFeasible SF ε kStar (cand.zeroFeature SF.forest j) := by
  rcases isLiteralMaxPathFeasible_iff.mp hfeas with ⟨hd, hs, hc, hb, hv, hcnt, hth⟩
  exact isLiteralMaxPathFeasible_iff.mpr ⟨isDistanceFSFeasible_zeroFeature j hd,
    isEffortSimplexFeasible_zeroFeature j hs, isEffortConsistent_zeroFeature j hc,
    isEffortBudgetFeasible_zeroFeature j hs hb, isNonEssentialVoteFeasible_zeroFeature j hv,
    by simpa [isLiteralNonEssentialCountFeasible_iff, totalFavorableVotes_apply,
      favorableTreeVote_apply] using hcnt, isThetaBoundFeasible_zeroFeature himm hth⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `IsMaxPathFeasible`. -/
theorem isMaxPathFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {cand : MaxPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j) (hfeas : IsMaxPathFeasible SF ε kStar reqVotes cand) :
    IsMaxPathFeasible SF ε kStar reqVotes (cand.zeroFeature SF.forest j) := by
  rcases isMaxPathFeasible_iff.mp hfeas with ⟨hd, hs, hc, hb, hv, hcnt, hth⟩
  exact isMaxPathFeasible_iff.mpr ⟨isDistanceFSFeasible_zeroFeature j hd,
    isEffortSimplexFeasible_zeroFeature j hs, isEffortConsistent_zeroFeature j hc,
    isEffortBudgetFeasible_zeroFeature j hs hb, isNonEssentialVoteFeasible_zeroFeature j hv,
    by simpa [isNonEssentialCountFeasible_iff, totalFavorableVotes_apply,
      favorableTreeVote_apply] using hcnt, isThetaBoundFeasible_zeroFeature himm hth⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsRepairedMaxPathFeasible`. -/
theorem isRepairedMaxPathFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {cand : MaxPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j)
    (hfeas : IsRepairedMaxPathFeasible SF ε kStar reqVotes cand) :
    IsRepairedMaxPathFeasible SF ε kStar reqVotes (cand.zeroFeature SF.forest j) := by
  rcases isRepairedMaxPathFeasible_iff.mp hfeas with ⟨hd, hs, hc, hb, hv, hcnt, hth⟩
  exact isRepairedMaxPathFeasible_iff.mpr ⟨isDistanceFSFeasible_zeroFeature j hd,
    isEffortSimplexFeasible_zeroFeature j hs, isEffortConsistent_zeroFeature j hc,
    isEffortBudgetFeasible_zeroFeature j hs hb, isNonEssentialVoteFeasible_zeroFeature j hv,
    by simpa [isNonEssentialCountFeasible_iff, totalFavorableVotes_apply,
      favorableTreeVote_apply] using hcnt, isRepairedThetaBoundFeasible_zeroFeature himm hth⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `IsMinPathFeasible`. -/
theorem isMinPathFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {cand : MinPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j) (hfeas : IsMinPathFeasible SF ε kStar reqVotes cand) :
    IsMinPathFeasible SF ε kStar reqVotes (cand.zeroFeature SF.forest j) := by
  rw [isMinPathFeasible_iff] at hfeas ⊢
  exact ⟨isMaxPathFeasible_zeroFeature himm hfeas.1,
    by simpa [isMinPathAuxFeasible_iff] using hfeas.2⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsRepairedMinPathFeasible`. -/
theorem isRepairedMinPathFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {cand : MinPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j)
    (hfeas : IsRepairedMinPathFeasible SF ε kStar reqVotes cand) :
    IsRepairedMinPathFeasible SF ε kStar reqVotes (cand.zeroFeature SF.forest j) := by
  rw [isRepairedMinPathFeasible_iff] at hfeas ⊢
  exact ⟨isRepairedMaxPathFeasible_zeroFeature himm hfeas.1,
    by simpa [isMinPathAuxFeasible_iff] using hfeas.2⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsKappaPathNonlinearFeasible`. -/
theorem isKappaPathNonlinearFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathNonlinearCandidate R_idx J} {j : J} (himm : SF.IsImmutableFeature j)
    (hfeas : IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand) :
    IsKappaPathNonlinearFeasible SF ε kStar reqVotes k μ (cand.zeroFeature SF.forest j) := by
  rw [isKappaPathNonlinearFeasible_iff] at hfeas ⊢
  exact ⟨isMaxPathFeasible_zeroFeature himm hfeas.1,
    by simpa [isLeafAssignmentFeasible_iff, isNonlinearSortingFeasible_iff,
      isNonlinearThresholdFeasible_iff, sortedPosProb_apply] using hfeas.2⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsRepairedKappaPathNonlinearFeasible`. -/
theorem isRepairedKappaPathNonlinearFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathNonlinearCandidate R_idx J} {j : J} (himm : SF.IsImmutableFeature j)
    (hfeas : IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ cand) :
    IsRepairedKappaPathNonlinearFeasible SF ε kStar reqVotes k μ
      (cand.zeroFeature SF.forest j) := by
  rw [isRepairedKappaPathNonlinearFeasible_iff] at hfeas ⊢
  exact ⟨isRepairedMaxPathFeasible_zeroFeature himm hfeas.1,
    by simpa [isLeafAssignmentFeasible_iff, isNonlinearSortingFeasible_iff,
      isNonlinearThresholdFeasible_iff, sortedPosProb_apply] using hfeas.2⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsKappaPathLinearFeasible`. -/
theorem isKappaPathLinearFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathLinearCandidate R_idx J} {j : J} (himm : SF.IsImmutableFeature j)
    (hfeas : IsKappaPathLinearFeasible SF ε kStar reqVotes k μ cand) :
    IsKappaPathLinearFeasible SF ε kStar reqVotes k μ (cand.zeroFeature SF.forest j) := by
  rw [isKappaPathLinearFeasible_iff] at hfeas ⊢
  exact ⟨isMaxPathFeasible_zeroFeature himm hfeas.1,
    by simpa [isLinearKappaAuxFeasible_iff, isLeafAssignmentFeasible_iff] using hfeas.2⟩

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsRepairedKappaPathLinearFeasible`. -/
theorem isRepairedKappaPathLinearFeasible_zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {cand : KappaPathLinearCandidate R_idx J} {j : J} (himm : SF.IsImmutableFeature j)
    (hfeas : IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ cand) :
    IsRepairedKappaPathLinearFeasible SF ε kStar reqVotes k μ
      (cand.zeroFeature SF.forest j) := by
  rw [isRepairedKappaPathLinearFeasible_iff] at hfeas ⊢
  exact ⟨isRepairedMaxPathFeasible_zeroFeature himm hfeas.1,
    by simpa [isLinearKappaAuxFeasible_iff, isLeafAssignmentFeasible_iff] using hfeas.2⟩

/-- Zeroing effort on feature $j$ preserves `maxPathProbObj`. -/
theorem maxPathProbObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) (j : J) :
    maxPathProbObj SF (cand.zeroFeature SF.forest j) = maxPathProbObj SF cand := by
  simp only [maxPathProbObj_apply, maxPathTreeFactor_apply,
    MaxPathCandidate.zeroFeature_z, MaxPathCandidate.zeroFeature_theta]

/-- Zeroing effort on feature $j$ preserves `maxPathLogObj`. -/
theorem maxPathLogObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) (j : J) :
    maxPathLogObj SF (cand.zeroFeature SF.forest j) = maxPathLogObj SF cand := by
  simp only [maxPathLogObj_apply, maxPathTreeFactor_apply,
    MaxPathCandidate.zeroFeature_z, MaxPathCandidate.zeroFeature_theta]

/-- Zeroing effort on feature $j$ preserves `minPathNonlinearProbObj`. -/
theorem minPathNonlinearProbObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) (j : J) :
    minPathNonlinearProbObj SF (cand.zeroFeature SF.forest j) =
      minPathNonlinearProbObj SF cand := by
  simp only [minPathNonlinearProbObj_apply, minPathLeafMin_apply,
    MaxPathCandidate.zeroFeature_theta]

/-- Zeroing effort on feature $j$ preserves `minPathProbObj`. -/
theorem minPathProbObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (F : WeightedForest R_idx J K) (cand : MinPathCandidate R_idx J) (j : J) :
    minPathProbObj (cand.zeroFeature F j) = minPathProbObj cand := by
  simp only [minPathProbObj_apply, MinPathCandidate.zeroFeature_y]

/-- Zeroing effort on feature $j$ preserves `minPathLogObj`. -/
theorem minPathLogObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (F : WeightedForest R_idx J K) (cand : MinPathCandidate R_idx J) (j : J) :
    minPathLogObj (cand.zeroFeature F j) = minPathLogObj cand := by
  simp only [minPathLogObj_apply, MinPathCandidate.zeroFeature_y]

/-- Zeroing effort on feature $j$ preserves `kappaPathNonlinearProbObj`. -/
theorem kappaPathNonlinearProbObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (SF : StochasticForest R_idx J K) (k : R_idx → ℕ)
    (cand : KappaPathNonlinearCandidate R_idx J) (j : J) :
    kappaPathNonlinearProbObj SF k (cand.zeroFeature SF.forest j) =
      kappaPathNonlinearProbObj SF k cand := by
  simp only [kappaPathNonlinearProbObj_apply, sortedPosProb_apply,
    KappaPathNonlinearCandidate.zeroFeature_alpha, KappaPathNonlinearCandidate.zeroFeature_base,
    MaxPathCandidate.zeroFeature_theta]

/-- Zeroing effort on feature $j$ preserves `kappaPathProbObj`. -/
theorem kappaPathProbObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (F : WeightedForest R_idx J K) (k : R_idx → ℕ) (cand : KappaPathLinearCandidate R_idx J)
    (j : J) : kappaPathProbObj k (cand.zeroFeature F j) = kappaPathProbObj k cand := by
  simp only [kappaPathProbObj_apply, KappaPathLinearCandidate.zeroFeature_u]

/-- Zeroing effort on feature $j$ preserves `kappaPathLogObj`. -/
theorem kappaPathLogObj_zeroFeature {R_idx J K : Type*} [Fintype R_idx] [DecidableEq J]
    (F : WeightedForest R_idx J K) (k : R_idx → ℕ) (cand : KappaPathLinearCandidate R_idx J)
    (j : J) : kappaPathLogObj k (cand.zeroFeature F j) = kappaPathLogObj k cand := by
  simp only [kappaPathLogObj_apply, KappaPathLinearCandidate.zeroFeature_u]

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `IsOptimalMaxPathProb`. -/
theorem IsOptimalMaxPathProb.zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j)
    (hopt : IsOptimalMaxPathProb SF ε kStar reqVotes candStar) :
    IsOptimalMaxPathProb SF ε kStar reqVotes (candStar.zeroFeature SF.forest j) := by
  obtain ⟨hf, hmax⟩ := isOptimalMaxPathProb_iff.mp hopt
  refine isOptimalMaxPathProb_iff.mpr ⟨isMaxPathFeasible_zeroFeature himm hf, fun c hc ↦ ?_⟩
  rw [maxPathProbObj_zeroFeature]; exact hmax c hc

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `IsOptimalMaxPathLog`. -/
theorem IsOptimalMaxPathLog.zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j)
    (hopt : IsOptimalMaxPathLog SF ε kStar reqVotes candStar) :
    IsOptimalMaxPathLog SF ε kStar reqVotes (candStar.zeroFeature SF.forest j) := by
  obtain ⟨hf, hp, hmax⟩ := isOptimalMaxPathLog_iff.mp hopt
  have hp' : HasPosMaxPathFactors SF (candStar.zeroFeature SF.forest j) := by
    simpa [hasPosMaxPathFactors_iff, maxPathTreeFactor_apply] using hp
  refine isOptimalMaxPathLog_iff.mpr ⟨isMaxPathFeasible_zeroFeature himm hf, hp', fun c hc hpc ↦ ?_⟩
  rw [maxPathLogObj_zeroFeature]; exact hmax c hc hpc

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsOptimalRepairedMaxPathProb`. -/
theorem IsOptimalRepairedMaxPathProb.zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MaxPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j)
    (hopt : IsOptimalRepairedMaxPathProb SF ε kStar reqVotes candStar) :
    IsOptimalRepairedMaxPathProb SF ε kStar reqVotes (candStar.zeroFeature SF.forest j) := by
  obtain ⟨hf, hmax⟩ := isOptimalRepairedMaxPathProb_iff.mp hopt
  refine isOptimalRepairedMaxPathProb_iff.mpr
    ⟨isRepairedMaxPathFeasible_zeroFeature himm hf, fun c hc ↦ ?_⟩
  rw [maxPathProbObj_zeroFeature]; exact hmax c hc

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves `IsOptimalMinPathProb`. -/
theorem IsOptimalMinPathProb.zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {candStar : MinPathCandidate R_idx J} {j : J}
    (himm : SF.IsImmutableFeature j)
    (hopt : IsOptimalMinPathProb SF ε kStar reqVotes candStar) :
    IsOptimalMinPathProb SF ε kStar reqVotes (candStar.zeroFeature SF.forest j) := by
  obtain ⟨hf, hmax⟩ := isOptimalMinPathProb_iff.mp hopt
  refine isOptimalMinPathProb_iff.mpr ⟨isMinPathFeasible_zeroFeature himm hf, fun c hc ↦ ?_⟩
  rw [minPathProbObj_zeroFeature]; exact hmax c hc

/-- Under `SF.IsImmutableFeature j`, zeroing effort on $j$ preserves
`IsOptimalKappaPathLinearLog`. -/
theorem IsOptimalKappaPathLinearLog.zeroFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] [DecidableEq K] {SF : StochasticForest R_idx J K} {ε : ℝ}
    {kStar : K} {reqVotes : ℕ} {k : R_idx → ℕ} {μ : ℝ}
    {candStar : KappaPathLinearCandidate R_idx J} {j : J} (himm : SF.IsImmutableFeature j)
    (hopt : IsOptimalKappaPathLinearLog SF ε kStar reqVotes k μ candStar) :
    IsOptimalKappaPathLinearLog SF ε kStar reqVotes k μ (candStar.zeroFeature SF.forest j) := by
  obtain ⟨hf, hp, hmax⟩ := isOptimalKappaPathLinearLog_iff.mp hopt
  have hp' : HasPosKappaLinearFactors k (candStar.zeroFeature SF.forest j) := by
    simpa [hasPosKappaLinearFactors_iff] using hp
  refine isOptimalKappaPathLinearLog_iff.mpr
    ⟨isKappaPathLinearFeasible_zeroFeature himm hf, hp', fun c hc hpc ↦ ?_⟩
  rw [kappaPathLogObj_zeroFeature]; exact hmax c hc hpc

end Papers.arxiv_2412_03722
