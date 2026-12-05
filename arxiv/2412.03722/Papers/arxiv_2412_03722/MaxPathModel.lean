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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Most-Likely-Path (`Max-path`) Model Theory, Budget Identity, and Discrepancy Analysis

Theory of the `Max-path` probabilistic feature shift model and compiling discrepancy
counterexamples under standard Lean axioms (`arXiv:2412.03722v1`):
- Multiplicative vs logarithmic `Max-path` objective and optimizer equivalences, binary simplex
  uniqueness, `effectiveBranchProb` evaluation, and $[0, 1]$ `leafPathProb` bounds.
- Per-feature discrete effort (`featureEffortUnits`), `effortBudgetSum_eq_sum_usedFeatures`,
  essential favorable tree counting, and `activeTheta` equivalence of literal and repaired models.

## Main declarations

`maxPathLogObj_eq_log_maxPathProbObj`, `isOptimalMaxPathLog_iff_isOptimalMaxPathProb`,
`isOptimalRepairedMaxPathLog_iff_isOptimalRepairedMaxPathProb`, `featureEffortUnits`,
`effectiveBranchProb_eq_effortProb`, `isUnitIntervalVal_leafPathProb`,
`effortBudgetSum_eq_sum_usedFeatures`, `essentialFavorableTrees`,
`reqVotes_le_card_essentialFavorableTrees`, `MaxPathCandidate.activeTheta`,
`IsRepairedMaxPathFeasible.activeTheta_isMaxPathFeasible`, `threeTreeErrataForest`,
`not_isLiteralMaxPathFeasible_two_of_three`, `minPath_unfavorable_tree_y_lt_one`,
`exists_repairedMinPath_unfavorable_tree_y_eq_one`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`), Section 3.1
(`fs_arxiv.tex:296-375`) and Section 3.2 (`fs_arxiv.tex:411`), `\eqref{c_5}`–`\eqref{c_10}`.

## Formalization Notes

In `arXiv:2412.03722v1` Section 3.1, `\eqref{c_9}` (`fs_arxiv.tex:344`) subtracts $\frac{R}{2}+1$
rather than `strictMajorityVotes R`, making $2$ of $3$ votes infeasible
(`not_isLiteralMaxPathFeasible_two_of_three` vs `exists_isMaxPathFeasible_two_of_three`), and
`\eqref{c_10}` (`fs_arxiv.tex:360`) omits $1 - \sum_{l' \in L_{k^*}^r} z_{l'}^r$ on unfavorable
trees, forcing $y^r < 1$ in literal `Min-path` (`minPath_unfavorable_tree_y_lt_one`) whereas
`IsRepairedMinPathFeasible` restores $y^r = 1$ (`fs_arxiv.tex:411`).
-/

public section
namespace Papers.arxiv_2412_03722
open BinaryDecisionTree

section LogObjectiveEquivalence
variable {R_idx J K : Type*} [Fintype R_idx] {SF : StochasticForest R_idx J K}
  {ε : ℝ} {kStar : K} {reqVotes : ℕ} {cand cand₁ cand₂ candStar : MaxPathCandidate R_idx J}
/-- Strict positivity of every tree factor implies strict positivity of `maxPathProbObj`. -/
theorem maxPathProbObj_pos_of_hasPosMaxPathFactors (hpos : HasPosMaxPathFactors SF cand) :
    0 < maxPathProbObj SF cand := by
  rw [maxPathProbObj_apply]; exact Finset.prod_pos fun r _ ↦ hasPosMaxPathFactors_iff.mp hpos r
/-- Under positive per-tree factors, `maxPathLogObj` equals `Real.log (maxPathProbObj)`. -/
theorem maxPathLogObj_eq_log_maxPathProbObj (hpos : HasPosMaxPathFactors SF cand) :
    maxPathLogObj SF cand = Real.log (maxPathProbObj SF cand) := by
  rw [maxPathLogObj_apply, maxPathProbObj_apply,
    Real.log_prod fun r _ ↦ (hasPosMaxPathFactors_iff.mp hpos r).ne']
/-- Non-strict order equivalence of `maxPathLogObj` and `maxPathProbObj` on positive factors. -/
theorem maxPathLogObj_le_iff_maxPathProbObj_le (hpos₁ : HasPosMaxPathFactors SF cand₁)
    (hpos₂ : HasPosMaxPathFactors SF cand₂) :
    maxPathLogObj SF cand₁ ≤ maxPathLogObj SF cand₂ ↔
      maxPathProbObj SF cand₁ ≤ maxPathProbObj SF cand₂ := by
  rw [maxPathLogObj_eq_log_maxPathProbObj hpos₁, maxPathLogObj_eq_log_maxPathProbObj hpos₂]
  exact Real.log_le_log_iff (maxPathProbObj_pos_of_hasPosMaxPathFactors hpos₁)
    (maxPathProbObj_pos_of_hasPosMaxPathFactors hpos₂)
/-- Strict order equivalence of `maxPathLogObj` and `maxPathProbObj` on positive factors. -/
theorem maxPathLogObj_lt_iff_maxPathProbObj_lt (hpos₁ : HasPosMaxPathFactors SF cand₁)
    (hpos₂ : HasPosMaxPathFactors SF cand₂) :
    maxPathLogObj SF cand₁ < maxPathLogObj SF cand₂ ↔
      maxPathProbObj SF cand₁ < maxPathProbObj SF cand₂ := by
  rw [maxPathLogObj_eq_log_maxPathProbObj hpos₁, maxPathLogObj_eq_log_maxPathProbObj hpos₂]
  exact Real.log_lt_log_iff (maxPathProbObj_pos_of_hasPosMaxPathFactors hpos₁)
    (maxPathProbObj_pos_of_hasPosMaxPathFactors hpos₂)
private lemma maxPathProbObj_le_of_log_le (hposStar : HasPosMaxPathFactors SF candStar)
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate)
    (htheta : ∀ r, ∀ l ∈ leafNodes (SF.forest.tree r).depth, IsUnitIntervalVal (cand.theta r l))
    (hlog : HasPosMaxPathFactors SF cand → maxPathLogObj SF cand ≤ maxPathLogObj SF candStar) :
    maxPathProbObj SF cand ≤ maxPathProbObj SF candStar := by
  by_cases hpos : HasPosMaxPathFactors SF cand
  · exact (maxPathLogObj_le_iff_maxPathProbObj_le hpos hposStar).mp (hlog hpos)
  · rw [hasPosMaxPathFactors_iff] at hpos; push Not at hpos; obtain ⟨r, hrle⟩ := hpos
    have hbin := (isLeafSimplexFeasible_iff.mp hleaf).2
    rw [MaxPathCandidate.toDistanceCandidate_z] at hbin
    have hr0 : maxPathTreeFactor SF cand r = 0 := le_antisymm hrle <| by
      rw [maxPathTreeFactor_apply]; exact Finset.sum_nonneg fun l hl ↦ mul_nonneg
        (isUnitIntervalVal_iff.mp (hbin r l hl).isUnitIntervalVal).1
        (isUnitIntervalVal_iff.mp (htheta r l hl)).1
    rw [maxPathProbObj_apply, Finset.prod_eq_zero (Finset.mem_univ r) hr0]
    exact (maxPathProbObj_pos_of_hasPosMaxPathFactors hposStar).le
variable [DecidableEq J] [DecidableEq K]
/-- Equivalence of logarithmic and multiplicative `Max-path` optimality on positive factors. -/
theorem isOptimalMaxPathLog_iff_isOptimalMaxPathProb : IsOptimalMaxPathLog SF ε kStar reqVotes
    candStar ↔ IsOptimalMaxPathProb SF ε kStar reqVotes candStar ∧ HasPosMaxPathFactors SF
    candStar := by
  rw [isOptimalMaxPathLog_iff, isOptimalMaxPathProb_iff]
  exact ⟨fun ⟨hfS, hpS, hmax⟩ ↦ ⟨⟨hfS, fun c hf ↦ maxPathProbObj_le_of_log_le hpS
      (isDistanceFSFeasible_iff.mp (isMaxPathFeasible_iff.mp hf).1).2.2.1
      (isThetaBoundFeasible_iff.mp (isMaxPathFeasible_iff.mp hf).2.2.2.2.2.2).2
      (hmax c hf)⟩, hpS⟩,
    fun ⟨⟨hfS, hmax⟩, hpS⟩ ↦ ⟨hfS, hpS, fun c hf hp ↦
      (maxPathLogObj_le_iff_maxPathProbObj_le hp hpS).mpr (hmax c hf)⟩⟩
/-- Every positive-factor `IsOptimalMaxPathProb` optimizer is also `IsOptimalMaxPathLog`. -/
theorem IsOptimalMaxPathProb.isOptimalMaxPathLog (hopt : IsOptimalMaxPathProb SF ε kStar reqVotes
    candStar) (hposStar : HasPosMaxPathFactors SF candStar) :
    IsOptimalMaxPathLog SF ε kStar reqVotes candStar :=
  isOptimalMaxPathLog_iff_isOptimalMaxPathProb.mpr ⟨hopt, hposStar⟩
/-- Equivalence of repaired logarithmic and multiplicative `Max-path` optimality. -/
theorem isOptimalRepairedMaxPathLog_iff_isOptimalRepairedMaxPathProb :
    IsOptimalRepairedMaxPathLog SF ε kStar reqVotes candStar ↔ IsOptimalRepairedMaxPathProb SF ε
    kStar reqVotes candStar ∧ HasPosMaxPathFactors SF candStar := by
  rw [isOptimalRepairedMaxPathLog_iff, isOptimalRepairedMaxPathProb_iff]
  exact ⟨fun ⟨hfS, hpS, hmax⟩ ↦ ⟨⟨hfS, fun c hf ↦ maxPathProbObj_le_of_log_le hpS
      (isDistanceFSFeasible_iff.mp (isRepairedMaxPathFeasible_iff.mp hf).1).2.2.1
      (isRepairedThetaBoundFeasible_iff.mp (isRepairedMaxPathFeasible_iff.mp hf).2.2.2.2.2.2).2
      (hmax c hf)⟩, hpS⟩,
    fun ⟨⟨hfS, hmax⟩, hpS⟩ ↦ ⟨hfS, hpS, fun c hf hp ↦
      (maxPathLogObj_le_iff_maxPathProbObj_le hp hpS).mpr (hmax c hf)⟩⟩
/-- Every positive-factor `IsOptimalRepairedMaxPathProb` optimizer is repaired log-optimal. -/
theorem IsOptimalRepairedMaxPathProb.isOptimalRepairedMaxPathLog
    (hopt : IsOptimalRepairedMaxPathProb SF ε kStar reqVotes candStar)
    (hposStar : HasPosMaxPathFactors SF candStar) :
    IsOptimalRepairedMaxPathLog SF ε kStar reqVotes candStar :=
  isOptimalRepairedMaxPathLog_iff_isOptimalRepairedMaxPathProb.mpr ⟨hopt, hposStar⟩
end LogObjectiveEquivalence

section SimplexAndBranchProbs
/-- A binary function on `s` summing to $1$ with `f a = 1` (`a ∈ s`) is the indicator of `a`. -/
theorem eq_ite_of_sum_isBinaryVal_eq_one {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    {a : α} (hbin : ∀ b ∈ s, IsBinaryVal (f b)) (hsum : ∑ b ∈ s, f b = 1) (ha : a ∈ s)
    (hfa : f a = 1) : ∀ b ∈ s, f b = if b = a then 1 else 0 := by
  have herase : ∑ b ∈ s.erase a, f b = 0 := by
    have hadd := Finset.add_sum_erase s f ha; rw [hfa, hsum] at hadd; linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦ (isUnitIntervalVal_iff.mp
    (hbin b (Finset.mem_of_mem_erase hb)).isUnitIntervalVal).1).mp herase
  intro b hb; split_ifs with hba; · exact hba ▸ hfa
  exact hzero b (Finset.mem_erase.mpr ⟨hba, hb⟩)
/-- Every binary-valued function on `s` summing to $1$ attains $1$ at a unique element of `s`. -/
theorem existsUnique_of_sum_isBinaryVal_eq_one {α : Type*} {s : Finset α} {f : α → ℝ}
    (hbin : ∀ a ∈ s, IsBinaryVal (f a)) (hsum : ∑ a ∈ s, f a = 1) : ∃! a, a ∈ s ∧ f a = 1 := by
  classical
  have hex : ∃ a ∈ s, f a = 1 := by
    by_contra hno; push Not at hno
    linarith [Finset.sum_eq_zero fun a ha ↦
      (isBinaryVal_iff.mp (hbin a ha)).resolve_right (hno a ha)]
  obtain ⟨a, ha, hfa⟩ := hex; refine ⟨a, ⟨ha, hfa⟩, fun b ⟨hb, hfb⟩ ↦ ?_⟩
  have hite := eq_ite_of_sum_isBinaryVal_eq_one hbin hsum ha hfa b hb
  by_contra hne; rw [hfb, ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hite; norm_num at hite
variable {R_idx J K : Type*} {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J}
/-- Selecting effort `e` (`beta r t e = 1`) sets `effectiveBranchProb` to `effortProb`. -/
theorem effectiveBranchProb_eq_effortProb (heff : IsEffortSimplexFeasible SF cand) {r : R_idx}
    {l t e : ℕ} (ht : t ∈ branchNodes (SF.forest.tree r).depth)
    (he : e ∈ Finset.Iic SF.maxUnitEffort) (hbeta : cand.beta r t e = 1) :
    SF.effectiveBranchProb cand.beta r l t = SF.effortProb r l t e := by
  obtain ⟨hsum, hbin⟩ := isEffortSimplexFeasible_iff.mp heff
  have hite := eq_ite_of_sum_isBinaryVal_eq_one (hbin r t ht) (hsum r t ht) he hbeta
  rw [StochasticForest.effectiveBranchProb_apply, Finset.sum_congr rfl fun e' he' ↦
    show cand.beta r t e' * (SF.effortProb r l t e' - SF.baseProb r l t) =
      if e' = e then SF.effortProb r l t e' - SF.baseProb r l t else 0 by
        rw [hite e' he']; split_ifs <;> ring,
    Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd he h]; ring
/-- Selecting zero effort (`beta r t 0 = 1`) under `HasBaseEffortZero` recovers `baseProb`. -/
theorem effectiveBranchProb_eq_baseProb_of_zero (hbase : SF.HasBaseEffortZero)
    (heff : IsEffortSimplexFeasible SF cand) {r : R_idx} {l t : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth) (ht : t ∈ ancestors (SF.forest.tree r).depth l)
    (hbeta : cand.beta r t 0 = 1) :
    SF.effectiveBranchProb cand.beta r l t = SF.baseProb r l t := by
  rw [effectiveBranchProb_eq_effortProb heff (ancestors_subset_branchNodes _ _ ht)
    (Finset.mem_Iic.mpr (Nat.zero_le _)) hbeta]
  exact StochasticForest.hasBaseEffortZero_iff.mp hbase r l hl t ht
/-- Unit-interval branch probabilities and effort-simplex keep `effectiveBranchProb` in $[0, 1]$. -/
theorem isUnitIntervalVal_effectiveBranchProb (hprob : SF.HasUnitBranchProbs)
    (heff : IsEffortSimplexFeasible SF cand) {r : R_idx} {l t : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth)
    (ht : t ∈ ancestors (SF.forest.tree r).depth l) :
    IsUnitIntervalVal (SF.effectiveBranchProb cand.beta r l t) := by
  have htB := ancestors_subset_branchNodes _ _ ht
  obtain ⟨hsum, hbin⟩ := isEffortSimplexFeasible_iff.mp heff; obtain ⟨e, ⟨he, hbeta⟩, _⟩ :=
    existsUnique_of_sum_isBinaryVal_eq_one (hbin r t htB) (hsum r t htB)
  rw [effectiveBranchProb_eq_effortProb heff htB he hbeta]
  exact (StochasticForest.hasUnitBranchProbs_iff.mp hprob).2 r l hl t ht e he
/-- Unit-interval branch probabilities and effort-simplex keep `leafPathProb` in $[0, 1]$. -/
theorem isUnitIntervalVal_leafPathProb (hprob : SF.HasUnitBranchProbs)
    (heff : IsEffortSimplexFeasible SF cand) (r : R_idx) {l : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth) :
    IsUnitIntervalVal (SF.leafPathProb cand.beta r l) := by
  rw [StochasticForest.leafPathProb_apply, isUnitIntervalVal_iff]
  have hb (t : ℕ) (ht : t ∈ ancestors (SF.forest.tree r).depth l) :=
    isUnitIntervalVal_iff.mp (isUnitIntervalVal_effectiveBranchProb hprob heff hl ht)
  exact ⟨Finset.prod_nonneg fun t ht ↦ (hb t ht).1,
    Finset.prod_le_one₀ (fun t ht ↦ (hb t ht).1) fun t ht ↦ (hb t ht).2⟩
end SimplexAndBranchProbs

section FeatureEffortAndBudget
variable {R_idx J K : Type*} [Fintype R_idx] [Fintype J] [DecidableEq J]
/-- Discrete effort units in $\{0, \dots, E\}$ applied to feature $j$ on `usedFeatures`. -/
noncomputable def featureEffortUnits (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) (j : J) : ℕ :=
  if j ∈ SF.forest.usedFeatures then
    if h : ∃ e ∈ Finset.Iic SF.maxUnitEffort, ∃ r : R_idx,
        ∃ t ∈ branchNodes (SF.forest.tree r).depth,
          (SF.forest.tree r).splitVar t = j ∧ cand.beta r t e = 1 then h.choose else 0
  else 0
lemma featureEffortUnits_def (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) :
    featureEffortUnits SF cand = fun j ↦ if j ∈ SF.forest.usedFeatures then if h : ∃ e ∈
      Finset.Iic SF.maxUnitEffort, ∃ r : R_idx, ∃ t ∈ branchNodes (SF.forest.tree r).depth,
      (SF.forest.tree r).splitVar t = j ∧ cand.beta r t e = 1 then h.choose else 0
      else 0 := by rfl
@[grind =] lemma featureEffortUnits_apply (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) (j : J) : featureEffortUnits SF cand j = if j ∈
      SF.forest.usedFeatures then if h : ∃ e ∈ Finset.Iic SF.maxUnitEffort, ∃ r : R_idx, ∃ t ∈
      branchNodes (SF.forest.tree r).depth, (SF.forest.tree r).splitVar t = j ∧
      cand.beta r t e = 1 then h.choose else 0 else 0 := by rfl
/-- Extracted discrete effort `featureEffortUnits` never exceeds `maxUnitEffort`. -/
theorem featureEffortUnits_le_maxUnitEffort (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) (j : J) :
    featureEffortUnits SF cand j ≤ SF.maxUnitEffort := by
  classical
  rw [featureEffortUnits_apply]; split_ifs with _ hex
  · exact Finset.mem_Iic.mp hex.choose_spec.1
  · exact Nat.zero_le _
  · exact Nat.zero_le _
/-- Under simplex and consistency, branch nodes testing `j` select `featureEffortUnits`. -/
theorem beta_featureEffortUnits_eq_one {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} (heff : IsEffortSimplexFeasible SF cand)
    (hcons : IsEffortConsistent SF cand) {r : R_idx} {t : ℕ} {j : J}
    (ht : t ∈ branchNodes (SF.forest.tree r).depth) (hsplit : (SF.forest.tree r).splitVar t = j) :
    cand.beta r t (featureEffortUnits SF cand j) = 1 := by
  classical
  have hj : j ∈ SF.forest.usedFeatures := by
    rw [WeightedForest.mem_usedFeatures, ← hsplit, ← WeightedForest.nodeVarOccurrences_apply]
    exact SF.forest.nodeVarOccurrences_pos r ht
  obtain ⟨hsum, hbin⟩ := isEffortSimplexFeasible_iff.mp heff
  obtain ⟨e₀, ⟨he₀, hb₀⟩, _⟩ := existsUnique_of_sum_isBinaryVal_eq_one (hbin r t ht) (hsum r t ht)
  have hex : ∃ e ∈ Finset.Iic SF.maxUnitEffort, ∃ r' : R_idx,
      ∃ t' ∈ branchNodes (SF.forest.tree r').depth,
        (SF.forest.tree r').splitVar t' = j ∧ cand.beta r' t' e = 1 :=
    ⟨e₀, he₀, r, t, ht, hsplit, hb₀⟩
  rw [featureEffortUnits_apply]; split_ifs; obtain ⟨he_mem, r₁, t₁, ht₁, hsplit₁, hb₁⟩ :=
    hex.choose_spec
  rw [isEffortConsistent_iff.mp hcons r r₁ t ht t₁ ht₁ hex.choose he_mem
    (hsplit.trans hsplit₁.symm), hb₁]
/-- Occurrence-normalized branch-node effort sums to total discrete effort on `usedFeatures`. -/
theorem effortBudgetSum_eq_sum_usedFeatures {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} (heff : IsEffortSimplexFeasible SF cand)
    (hcons : IsEffortConsistent SF cand) : effortBudgetSum SF cand.beta =
      ∑ j ∈ SF.forest.usedFeatures, (featureEffortUnits SF cand j : ℝ) := by
  obtain ⟨hsum, hbin⟩ := isEffortSimplexFeasible_iff.mp heff
  let g (j : J) : ℝ := (featureEffortUnits SF cand j : ℝ) / (SF.forest.featureOccurrences j : ℝ)
  have hnode (r : R_idx) (t : ℕ) (ht : t ∈ branchNodes (SF.forest.tree r).depth) :
      (∑ e ∈ Finset.Iic SF.maxUnitEffort,
        ((e : ℝ) * cand.beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ)) =
        g ((SF.forest.tree r).splitVar t) := by
    set j := (SF.forest.tree r).splitVar t
    have he_mem := Finset.mem_Iic.mpr (featureEffortUnits_le_maxUnitEffort SF cand j)
    have hite := eq_ite_of_sum_isBinaryVal_eq_one (hbin r t ht) (hsum r t ht) he_mem
      (beta_featureEffortUnits_eq_one heff hcons ht rfl)
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv,
      WeightedForest.nodeVarOccurrences_apply]; dsimp only [g]; congr 1
    have hcongr : ∑ e ∈ Finset.Iic SF.maxUnitEffort, (e : ℝ) * cand.beta r t e =
        ∑ e ∈ Finset.Iic SF.maxUnitEffort,
          if e = featureEffortUnits SF cand j then (e : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_; rw [hite e he]; split_ifs <;> ring
    rw [hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd he_mem h]
  have hstep1 (r : R_idx) : (∑ t ∈ branchNodes (SF.forest.tree r).depth,
      ∑ e ∈ Finset.Iic SF.maxUnitEffort,
        ((e : ℝ) * cand.beta r t e) / (SF.forest.nodeVarOccurrences r t : ℝ)) =
      ∑ j : J, (((branchNodes (SF.forest.tree r).depth).filter
        fun t ↦ (SF.forest.tree r).splitVar t = j).card : ℝ) * g j := by
    rw [Finset.sum_congr rfl (hnode r), ← Finset.sum_fiberwise
      (branchNodes (SF.forest.tree r).depth) (SF.forest.tree r).splitVar
      (fun t ↦ g ((SF.forest.tree r).splitVar t))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∀ t ∈ (branchNodes (SF.forest.tree r).depth).filter
        (fun t ↦ (SF.forest.tree r).splitVar t = j), g ((SF.forest.tree r).splitVar t) = g j :=
      fun _ ht ↦ congrArg g (Finset.mem_filter.mp ht).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [effortBudgetSum_apply, Finset.sum_congr rfl fun r _ ↦ hstep1 r, Finset.sum_comm]
  have hstep2 (j : J) : (∑ r : R_idx, (((branchNodes (SF.forest.tree r).depth).filter
        fun t ↦ (SF.forest.tree r).splitVar t = j).card : ℝ) * g j) =
      if j ∈ SF.forest.usedFeatures then (featureEffortUnits SF cand j : ℝ) else 0 := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← WeightedForest.featureOccurrences_apply]
    dsimp only [g]; split_ifs with hj
    · exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (WeightedForest.mem_usedFeatures.mp hj)).ne'
    · rw [WeightedForest.mem_usedFeatures, not_lt, Nat.le_zero] at hj; simp [hj]
  rw [Finset.sum_congr rfl fun j _ ↦ hstep2 j, ← Finset.sum_filter]; congr 1; ext j; simp
/-- Equivalence of `IsEffortBudgetFeasible` and bounded sum of `featureEffortUnits`. -/
theorem isEffortBudgetFeasible_iff_sum_usedFeatures {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} (heff : IsEffortSimplexFeasible SF cand)
    (hcons : IsEffortConsistent SF cand) : IsEffortBudgetFeasible SF cand ↔
      (∑ j ∈ SF.forest.usedFeatures, (featureEffortUnits SF cand j : ℝ)) ≤ SF.budget := by
  rw [isEffortBudgetFeasible_iff, effortBudgetSum_eq_sum_usedFeatures heff hcons]
end FeatureEffortAndBudget

section EssentialTreesAndThetaEquivalence
variable {R_idx J K : Type*} {SF : StochasticForest R_idx J K} {ε : ℝ} {kStar : K} {reqVotes : ℕ}
  {cand : MaxPathCandidate R_idx J}
/-- Leaf-simplex feasibility ensures a unique active leaf with $z_l^r = 1$ in every tree $r$. -/
theorem existsUnique_activeLeaf_of_maxPath
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) (r : R_idx) :
    ∃! l, l ∈ leafNodes (SF.forest.tree r).depth ∧ cand.z r l = 1 := by
  obtain ⟨hsum, hbin⟩ := isLeafSimplexFeasible_iff.mp hleaf
  rw [MaxPathCandidate.toDistanceCandidate_z] at hsum hbin
  exact existsUnique_of_sum_isBinaryVal_eq_one (hbin r) (hsum r)
/-- At the active leaf $l$ (`z r l = 1`), `maxPathTreeFactor` evaluates to `cand.theta r l`. -/
theorem maxPathTreeFactor_eq_theta_of_z_eq_one
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) {r : R_idx} {l : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth) (hz : cand.z r l = 1) :
    maxPathTreeFactor SF cand r = cand.theta r l := by
  classical
  obtain ⟨hsum, hbin⟩ := isLeafSimplexFeasible_iff.mp hleaf
  rw [MaxPathCandidate.toDistanceCandidate_z] at hsum hbin
  have hite := eq_ite_of_sum_isBinaryVal_eq_one (hbin r) (hsum r) hl hz
  rw [maxPathTreeFactor_apply, Finset.sum_congr rfl fun l' hl' ↦
    show cand.z r l' * cand.theta r l' = if l' = l then cand.theta r l' else 0 by
      rw [hite l' hl']; split_ifs <;> ring,
    Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hl h]
private lemma favorableTreeVote_eq_ite_of_z_eq_one [DecidableEq K]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) (kStar : K) {r : R_idx}
    {l : ℕ} (hl : l ∈ leafNodes (SF.forest.tree r).depth) (hz : cand.z r l = 1) :
    favorableTreeVote SF.forest kStar cand.z r =
      if (SF.forest.tree r).leafClass l = kStar then 1 else 0 := by
  classical
  obtain ⟨hsum, hbin⟩ := isLeafSimplexFeasible_iff.mp hleaf
  rw [MaxPathCandidate.toDistanceCandidate_z] at hsum hbin
  have hite := eq_ite_of_sum_isBinaryVal_eq_one (hbin r) (hsum r) hl hz
  rw [favorableTreeVote_apply, Finset.sum_congr rfl fun l' hl' ↦
    hite l' ((SF.forest.tree r).classLeaves_subset_leafNodes kStar hl'), Finset.sum_ite_eq']
  split_ifs with hmem hcls hcls <;> first
    | rfl
    | exact absurd (UnivariateTree.mem_classLeaves.mp hmem).2 hcls
    | exact absurd (UnivariateTree.mem_classLeaves.mpr ⟨hl, hcls⟩) hmem
/-- Leaf-simplex feasibility implies that `favorableTreeVote` is binary in $\{0, 1\}$. -/
theorem isBinaryVal_favorableTreeVote [DecidableEq K]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) (kStar : K) (r : R_idx) :
    IsBinaryVal (favorableTreeVote SF.forest kStar cand.z r) := by
  obtain ⟨l, ⟨hl, hz⟩, _⟩ := existsUnique_activeLeaf_of_maxPath hleaf r
  rw [favorableTreeVote_eq_ite_of_z_eq_one hleaf kStar hl hz]
  split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero]
/-- Any tree voting against $k^*$ (`favorableTreeVote = 0`) must have $\gamma^r = 0$. -/
theorem gamma_eq_zero_of_favorableTreeVote_eq_zero [DecidableEq K]
    (hvote : IsNonEssentialVoteFeasible SF kStar cand) {r : R_idx}
    (hfav : favorableTreeVote SF.forest kStar cand.z r = 0) : cand.gamma r = 0 := by
  obtain ⟨hle, hbin⟩ := isNonEssentialVoteFeasible_iff.mp hvote; have hr := hle r; rw [hfav] at hr
  exact (isBinaryVal_iff.mp (hbin r)).resolve_right (by linarith)
/-- Any non-essential positive-vote tree ($\gamma^r = 1$) casts a favorable vote. -/
theorem favorableTreeVote_eq_one_of_gamma_eq_one [DecidableEq K]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate)
    (hvote : IsNonEssentialVoteFeasible SF kStar cand) {r : R_idx} (hg : cand.gamma r = 1) :
    favorableTreeVote SF.forest kStar cand.z r = 1 := by
  have hle := (isNonEssentialVoteFeasible_iff.mp hvote).1 r; rw [hg] at hle
  exact (isBinaryVal_iff.mp (isBinaryVal_favorableTreeVote hleaf kStar r)).resolve_left
    (by linarith)
/-- Finset of essential favorable trees in `SF` voting for $k^*$ with $\gamma^r = 0$. -/
noncomputable def essentialFavorableTrees [Fintype R_idx] [DecidableEq K]
    (SF : StochasticForest R_idx J K) (kStar : K) (cand : MaxPathCandidate R_idx J) :
    Finset R_idx :=
  Finset.univ.filter fun r ↦ favorableTreeVote SF.forest kStar cand.z r = 1 ∧ cand.gamma r = 0
lemma essentialFavorableTrees_def [Fintype R_idx] [DecidableEq K]
    (SF : StochasticForest R_idx J K) (kStar : K) (cand : MaxPathCandidate R_idx J) :
    essentialFavorableTrees SF kStar cand = Finset.univ.filter
      fun r ↦ favorableTreeVote SF.forest kStar cand.z r = 1 ∧ cand.gamma r = 0 := by rfl
@[simp, grind =] lemma mem_essentialFavorableTrees [Fintype R_idx] [DecidableEq K] {r : R_idx} :
    r ∈ essentialFavorableTrees SF kStar cand ↔
      favorableTreeVote SF.forest kStar cand.z r = 1 ∧ cand.gamma r = 0 := by
  rw [essentialFavorableTrees_def, Finset.mem_filter]; simp
/-- At least `reqVotes` trees are essential favorable (`favorableTreeVote = 1 ∧ gamma = 0`). -/
theorem reqVotes_le_card_essentialFavorableTrees [Fintype R_idx] [DecidableEq K]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate)
    (hvote : IsNonEssentialVoteFeasible SF kStar cand)
    (hcnt : IsNonEssentialCountFeasible SF kStar reqVotes cand) :
    reqVotes ≤ (essentialFavorableTrees SF kStar cand).card := by
  classical
  obtain ⟨hle, hbinG⟩ := isNonEssentialVoteFeasible_iff.mp hvote
  have hdiff (r : R_idx) : favorableTreeVote SF.forest kStar cand.z r - cand.gamma r =
      if r ∈ essentialFavorableTrees SF kStar cand then 1 else 0 := by
    split_ifs with hmem; · obtain ⟨hf1, hg0⟩ := mem_essentialFavorableTrees.mp hmem; linarith
    rw [mem_essentialFavorableTrees] at hmem
    rcases isBinaryVal_iff.mp (isBinaryVal_favorableTreeVote hleaf kStar r) with hf0 | hf1 <;>
      rcases isBinaryVal_iff.mp (hbinG r) with hg0 | hg1 <;>
      first | linarith [hle r] | exact absurd ⟨hf1, hg0⟩ hmem
  have hsum : totalFavorableVotes SF.forest kStar cand.z - ∑ r : R_idx, cand.gamma r =
      ((essentialFavorableTrees SF kStar cand).card : ℝ) := by
    rw [totalFavorableVotes_apply, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun r _ ↦ hdiff r, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun r ↦ r ∈ essentialFavorableTrees SF kStar cand) =
        essentialFavorableTrees SF kStar cand := by ext r; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcnt' := isNonEssentialCountFeasible_iff.mp hcnt
  exact Nat.cast_le.mp (by linarith : (reqVotes : ℝ) ≤ _)
private lemma isRepairedThetaBound_of_thetaBound [DecidableEq K]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate)
    (htheta : IsThetaBoundFeasible SF kStar cand) :
    IsRepairedThetaBoundFeasible SF kStar cand := by
  obtain ⟨htb, hunit⟩ := isThetaBoundFeasible_iff.mp htheta
  refine isRepairedThetaBoundFeasible_iff.mpr ⟨fun r l hl ↦ ?_, hunit⟩
  linarith [htb r l hl,
    (isUnitIntervalVal_iff.mp (isBinaryVal_favorableTreeVote hleaf kStar r).isUnitIntervalVal).2]
/-- On an essential favorable tree, repaired $\theta$-bounds cap `maxPathTreeFactor`. -/
theorem maxPathTreeFactor_le_leafPathProb_of_repairedThetaBound [DecidableEq K]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate)
    (htheta : IsRepairedThetaBoundFeasible SF kStar cand) {r : R_idx} {l : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth) (hz : cand.z r l = 1)
    (hcls : (SF.forest.tree r).leafClass l = kStar) (hgamma : cand.gamma r = 0) :
    maxPathTreeFactor SF cand r ≤ SF.leafPathProb cand.beta r l := by
  rw [maxPathTreeFactor_eq_theta_of_z_eq_one hleaf hl hz]
  have hb := (isRepairedThetaBoundFeasible_iff.mp htheta).1 r l hl
  have hfav : favorableTreeVote SF.forest kStar cand.z r = 1 := by
    rw [favorableTreeVote_eq_ite_of_z_eq_one hleaf kStar hl hz,
      ite_eq_left_iff.mpr fun h ↦ absurd hcls h]
  rw [hgamma, UnivariateTree.leafClassMismatch_eq_zero_of_eq hcls, hfav] at hb; linarith
/-- On an essential favorable tree, `IsThetaBoundFeasible` caps `maxPathTreeFactor`. -/
theorem maxPathTreeFactor_le_leafPathProb_of_thetaBound [DecidableEq K]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate)
    (htheta : IsThetaBoundFeasible SF kStar cand) {r : R_idx} {l : ℕ}
    (hl : l ∈ leafNodes (SF.forest.tree r).depth) (hz : cand.z r l = 1)
    (hcls : (SF.forest.tree r).leafClass l = kStar) (hgamma : cand.gamma r = 0) :
    maxPathTreeFactor SF cand r ≤ SF.leafPathProb cand.beta r l :=
  maxPathTreeFactor_le_leafPathProb_of_repairedThetaBound hleaf
    (isRepairedThetaBound_of_thetaBound hleaf htheta) hl hz hcls hgamma
/-- Projection of `cand` resetting `theta` to $0$ outside active leaves (`z r l = 1`). -/
noncomputable def MaxPathCandidate.activeTheta (cand : MaxPathCandidate R_idx J) :
    MaxPathCandidate R_idx J :=
  { cand with theta := fun r l ↦ if cand.z r l = 1 then cand.theta r l else 0 }
lemma MaxPathCandidate.activeTheta_def (cand : MaxPathCandidate R_idx J) : cand.activeTheta =
    { cand with theta := fun r l ↦ if cand.z r l = 1 then cand.theta r l else 0 } := by rfl
@[simp] lemma MaxPathCandidate.activeTheta_x : cand.activeTheta.x = cand.x := by rfl
@[simp] lemma MaxPathCandidate.activeTheta_z : cand.activeTheta.z = cand.z := by rfl
@[simp] lemma MaxPathCandidate.activeTheta_beta : cand.activeTheta.beta = cand.beta := by rfl
@[simp] lemma MaxPathCandidate.activeTheta_gamma : cand.activeTheta.gamma = cand.gamma := by rfl
@[simp] lemma MaxPathCandidate.activeTheta_theta (r : R_idx) (l : ℕ) :
    cand.activeTheta.theta r l = if cand.z r l = 1 then cand.theta r l else 0 := by rfl
private lemma maxPathTreeFactor_activeTheta
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) (r : R_idx) :
    maxPathTreeFactor SF cand.activeTheta r = maxPathTreeFactor SF cand r := by
  have hbin := (isLeafSimplexFeasible_iff.mp hleaf).2 r
  rw [MaxPathCandidate.toDistanceCandidate_z] at hbin
  rw [maxPathTreeFactor_apply, maxPathTreeFactor_apply]; refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [MaxPathCandidate.activeTheta_z, MaxPathCandidate.activeTheta_theta]
  rcases isBinaryVal_iff.mp (hbin l hl) with h0 | h1 <;> [simp [h0]; simp [h1]]
/-- Zeroing `theta` outside active leaves preserves `maxPathProbObj`. -/
theorem maxPathProbObj_activeTheta [Fintype R_idx]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) :
    maxPathProbObj SF cand.activeTheta = maxPathProbObj SF cand := by
  rw [maxPathProbObj_apply, maxPathProbObj_apply]
  exact Finset.prod_congr rfl fun r _ ↦ maxPathTreeFactor_activeTheta hleaf r
/-- Zeroing `theta` outside active leaves preserves `maxPathLogObj`. -/
theorem maxPathLogObj_activeTheta [Fintype R_idx]
    (hleaf : IsLeafSimplexFeasible SF.forest cand.toDistanceCandidate) :
    maxPathLogObj SF cand.activeTheta = maxPathLogObj SF cand := by
  rw [maxPathLogObj_apply, maxPathLogObj_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [maxPathTreeFactor_activeTheta hleaf r]
variable [Fintype R_idx] [DecidableEq J] [DecidableEq K]
/-- Every `IsMaxPathFeasible` candidate satisfies `IsRepairedMaxPathFeasible`. -/
theorem IsMaxPathFeasible.isRepairedMaxPathFeasible
    (hfeas : IsMaxPathFeasible SF ε kStar reqVotes cand) :
    IsRepairedMaxPathFeasible SF ε kStar reqVotes cand := by
  obtain ⟨hd, he, hc, hbu, hv, hcn, hth⟩ := isMaxPathFeasible_iff.mp hfeas
  exact isRepairedMaxPathFeasible_iff.mpr ⟨hd, he, hc, hbu, hv, hcn,
    isRepairedThetaBound_of_thetaBound (isDistanceFSFeasible_iff.mp hd).2.2.1 hth⟩
private lemma nonTheta_constraints_transfer (c₁ c₂ : MaxPathCandidate R_idx J) (hx : c₂.x = c₁.x)
    (hz : c₂.z = c₁.z) (hb : c₂.beta = c₁.beta) (hg : c₂.gamma = c₁.gamma)
    (hd : IsDistanceFSFeasible SF.forest ε kStar c₁.toDistanceCandidate)
    (he : IsEffortSimplexFeasible SF c₁) (hc : IsEffortConsistent SF c₁)
    (hbu : IsEffortBudgetFeasible SF c₁) (hv : IsNonEssentialVoteFeasible SF kStar c₁)
    (hcn : IsNonEssentialCountFeasible SF kStar reqVotes c₁) :
    IsDistanceFSFeasible SF.forest ε kStar c₂.toDistanceCandidate ∧
      IsEffortSimplexFeasible SF c₂ ∧ IsEffortConsistent SF c₂ ∧ IsEffortBudgetFeasible SF c₂ ∧
      IsNonEssentialVoteFeasible SF kStar c₂ ∧
      IsNonEssentialCountFeasible SF kStar reqVotes c₂ := by
  have htd : c₂.toDistanceCandidate = c₁.toDistanceCandidate := by ext <;> simp [hx, hz]
  exact ⟨htd ▸ hd,
    by simpa only [isEffortSimplexFeasible_iff, hb] using isEffortSimplexFeasible_iff.mp he,
    by simpa only [isEffortConsistent_iff, hb] using isEffortConsistent_iff.mp hc,
    by simpa only [isEffortBudgetFeasible_iff, hb] using isEffortBudgetFeasible_iff.mp hbu,
    by simpa only [isNonEssentialVoteFeasible_iff, hz, hg] using
      isNonEssentialVoteFeasible_iff.mp hv,
    by simpa only [isNonEssentialCountFeasible_iff, hz, hg] using
      isNonEssentialCountFeasible_iff.mp hcn⟩
/-- `activeTheta` maps `IsRepairedMaxPathFeasible` candidates into `IsMaxPathFeasible`. -/
theorem IsRepairedMaxPathFeasible.activeTheta_isMaxPathFeasible (hprob : SF.HasUnitBranchProbs)
    (hrep : IsRepairedMaxPathFeasible SF ε kStar reqVotes cand) :
    IsMaxPathFeasible SF ε kStar reqVotes cand.activeTheta := by
  obtain ⟨hdist, heff, hcons, hbud, hvote, hcnt, htheta⟩ := isRepairedMaxPathFeasible_iff.mp hrep
  have hleaf := (isDistanceFSFeasible_iff.mp hdist).2.2.1
  obtain ⟨htb, hunit⟩ := isRepairedThetaBoundFeasible_iff.mp htheta
  obtain ⟨hd', he', hc', hbu', hv', hcn'⟩ := nonTheta_constraints_transfer cand cand.activeTheta
    rfl rfl rfl rfl hdist heff hcons hbud hvote hcnt
  refine isMaxPathFeasible_iff.mpr ⟨hd', he', hc', hbu', hv', hcn',
    isThetaBoundFeasible_iff.mpr ⟨fun r l hl ↦ ?_, fun r l hl ↦ ?_⟩⟩
  · rw [MaxPathCandidate.activeTheta_theta, MaxPathCandidate.activeTheta_beta,
      MaxPathCandidate.activeTheta_gamma]
    have hp0 := (isUnitIntervalVal_iff.mp (isUnitIntervalVal_leafPathProb hprob heff r hl)).1
    have hg0 := (isUnitIntervalVal_iff.mp
      ((isNonEssentialVoteFeasible_iff.mp hvote).2 r).isUnitIntervalVal).1
    split_ifs with hz
    · by_cases hcls : (SF.forest.tree r).leafClass l = kStar
      · have hfav : favorableTreeVote SF.forest kStar cand.z r = 1 := by
          rw [favorableTreeVote_eq_ite_of_z_eq_one hleaf kStar hl hz,
            ite_eq_left_iff.mpr fun h ↦ absurd hcls h]
        have hrep_bound := htb r l hl; rw [hfav] at hrep_bound; linarith
      · linarith [UnivariateTree.leafClassMismatch_eq_one_of_ne hcls,
          (isUnitIntervalVal_iff.mp (hunit r l hl)).2]
    · linarith [(SF.forest.tree r).leafClassMismatch_nonneg kStar l]
  · rw [MaxPathCandidate.activeTheta_theta]
    split_ifs <;> [exact hunit r l hl; exact isUnitIntervalVal_zero]
end EssentialTreesAndThetaEquivalence

section ErrataCounterexamples
/-- Three-tree depth-$1$ stochastic forest with interior child probabilities summing to $1$. -/
noncomputable def threeTreeErrataForest : StochasticForest (Fin 3) (Fin 2) Bool :=
  { forest := { tree := fun r ↦
                  { depth := 1, splitVar := fun _ ↦ if r = 2 then 1 else 0
                    threshold := fun _ ↦ 1 / 2, leafClass := fun l ↦ decide (l = 2) }
                weight := fun _ ↦ 1 }
    maxUnitEffort := 1, budget := 2, baseProb := fun _ l _ ↦ if l = 2 then 2 / 5 else 3 / 5
    effortProb := fun _ l _ e ↦
      if e = 0 then (if l = 2 then 2 / 5 else 3 / 5) else (if l = 2 then 3 / 4 else 1 / 4) }
lemma threeTreeErrataForest_def : threeTreeErrataForest =
    { forest := { tree := fun r ↦
                    { depth := 1, splitVar := fun _ ↦ if r = 2 then 1 else 0
                      threshold := fun _ ↦ 1 / 2, leafClass := fun l ↦ decide (l = 2) }
                  weight := fun _ ↦ 1 }
      maxUnitEffort := 1, budget := 2, baseProb := fun _ l _ ↦ if l = 2 then 2 / 5 else 3 / 5
      effortProb := fun _ l _ e ↦ if e = 0 then (if l = 2 then 2 / 5 else 3 / 5)
        else (if l = 2 then 3 / 4 else 1 / 4) } := by rfl
/-- Input $x_0 = (3 / 4, 1 / 8) \in [0, 1]^2$ classified as `true` by $2$ of $3$ trees. -/
noncomputable def threeTreeErrataInput : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 / 4 else 1 / 8
lemma threeTreeErrataInput_def :
    threeTreeErrataInput = fun j : Fin 2 ↦ if j = 0 then (3 / 4 : ℝ) else 1 / 8 := by rfl
@[simp] lemma threeTreeErrataInput_apply (j : Fin 2) :
    threeTreeErrataInput j = if j = 0 then 3 / 4 else 1 / 8 := by rfl
private lemma d1_branch : branchNodes 1 = {0} := by decide
private lemma d1_leaves : leafNodes 1 = {1, 2} := by decide
private lemma d1_leftAnc_1 : leftAncestors 1 1 = {0} := by rw [leftAncestors_def]; decide
private lemma d1_leftAnc_2 : leftAncestors 1 2 = ∅ := by rw [leftAncestors_def]; decide
private lemma d1_rightAnc_1 : rightAncestors 1 1 = ∅ := by rw [rightAncestors_def]; decide
private lemma d1_rightAnc_2 : rightAncestors 1 2 = {0} := by rw [rightAncestors_def]; decide
private lemma d1_anc_1 : ancestors 1 1 = {0} := by rw [ancestors_def]; decide
private lemma d1_anc_2 : ancestors 1 2 = {0} := by rw [ancestors_def]; decide
private lemma errataLeaves_true (r : Fin 3) :
    (threeTreeErrataForest.forest.tree r).classLeaves true = {2} := by
  ext l; simp only [UnivariateTree.mem_classLeaves, mem_leafNodes, threeTreeErrataForest_def,
    Finset.mem_singleton, decide_eq_true_eq]; norm_num; omega
private lemma errataLeaves_false (r : Fin 3) :
    (threeTreeErrataForest.forest.tree r).classLeaves false = {1} := by
  ext l; simp only [UnivariateTree.mem_classLeaves, mem_leafNodes, threeTreeErrataForest_def,
    Finset.mem_singleton, decide_eq_false_iff_not]; norm_num; omega
/-- `threeTreeErrataForest` satisfies unit-weight, margin, and branch-probability assumptions. -/
theorem threeTreeErrataForest_standing_assumptions : threeTreeErrataForest.forest.HasUnitWeights ∧
    threeTreeErrataForest.forest.HasThresholdMargin (1 / 4) ∧
    threeTreeErrataForest.HasBaseEffortZero ∧ threeTreeErrataForest.HasUnitBranchProbs ∧
    (∀ r t, 0 < threeTreeErrataForest.baseProb r 1 t ∧ 0 < threeTreeErrataForest.baseProb r 2 t ∧
      threeTreeErrataForest.baseProb r 1 t + threeTreeErrataForest.baseProb r 2 t = 1) ∧
    (∀ r t, ∀ e ∈ Finset.Iic threeTreeErrataForest.maxUnitEffort,
      0 < threeTreeErrataForest.effortProb r 1 t e ∧
      0 < threeTreeErrataForest.effortProb r 2 t e ∧
      threeTreeErrataForest.effortProb r 1 t e +
        threeTreeErrataForest.effortProb r 2 t e = 1) := by
  refine ⟨WeightedForest.hasUnitWeights_iff.mpr fun _ ↦ rfl,
    WeightedForest.hasThresholdMargin_iff.mpr fun _ _ _ _ _ ↦ by
      simp [threeTreeErrataForest_def]; norm_num,
    StochasticForest.hasBaseEffortZero_iff.mpr fun _ _ _ _ _ ↦ by
      simp [threeTreeErrataForest_def],
    StochasticForest.hasUnitBranchProbs_iff.mpr ⟨fun _ _ _ _ _ ↦ ?_, fun _ _ _ _ _ _ _ ↦ ?_⟩,
    fun _ _ ↦ by simp [threeTreeErrataForest_def]; norm_num,
    fun _ _ e _ ↦ by
      by_cases he : e = 0 <;> simp [threeTreeErrataForest_def, he] <;> norm_num⟩ <;>
    · simp only [threeTreeErrataForest_def, isUnitIntervalVal_iff]; split_ifs <;> norm_num
/-- `threeTreeErrataInput` lies in $[0, 1]^2$ and is classified into `true` by majority vote. -/
theorem threeTreeErrataInput_normalized_and_classifiesAs : IsNormalizedSample
    threeTreeErrataInput ∧
      threeTreeErrataForest.forest.ClassifiesAs threeTreeErrataInput true := by
  refine ⟨by rw [isNormalizedSample_iff]; intro j; fin_cases j <;> simp <;> norm_num, ?_⟩
  have hp (r : Fin 3) :
      (threeTreeErrataForest.forest.tree r).predict threeTreeErrataInput = decide (r ≠ 2) := by
    rw [UnivariateTree.predict_apply, QueryDecisionTree.eval_apply,
      UnivariateTree.toQueryTree_leafLabel, QueryDecisionTree.routedLeaf_apply,
      UnivariateTree.toQueryTree_depth, show (threeTreeErrataForest.forest.tree r).depth = 1 from
      rfl, QueryDecisionTree.routeFrom_succ, QueryDecisionTree.routeFrom_zero,
      UnivariateTree.toQueryTree_branchLeft]
    fin_cases r <;> simp [threeTreeErrataForest_def, routeStepBool_apply, leftChild_apply,
      rightChild_apply] <;> norm_num
  have htrue : threeTreeErrataForest.forest.treesVotingFor true threeTreeErrataInput =
      {0, 1} := by ext r; rw [WeightedForest.mem_treesVotingFor, hp]; fin_cases r <;> decide
  have hfalse : threeTreeErrataForest.forest.treesVotingFor false threeTreeErrataInput = {2} := by
    ext r; rw [WeightedForest.mem_treesVotingFor, hp]; fin_cases r <;> decide
  rw [WeightedForest.classifiesAs_iff]; intro k hk; cases k
  · rw [WeightedForest.classVoteWeight_apply, WeightedForest.classVoteWeight_apply, hfalse, htrue]
    simp [threeTreeErrataForest_def]
  · exact absurd rfl hk
private lemma errata_activeLeaves {cand : MaxPathCandidate (Fin 3) (Fin 2)}
    (hdist : IsDistanceFSFeasible threeTreeErrataForest.forest (1 / 4) true
      cand.toDistanceCandidate) (hx : cand.x = threeTreeErrataInput) :
    cand.z 0 2 = 1 ∧ cand.z 1 2 = 1 ∧ cand.z 2 2 = 0 ∧ cand.z 2 1 = 1 := by
  obtain ⟨hleft, hright, hleaf, _⟩ := isDistanceFSFeasible_iff.mp hdist
  obtain ⟨hsum, hbin⟩ := isLeafSimplexFeasible_iff.mp hleaf
  rw [MaxPathCandidate.toDistanceCandidate_z] at hsum hbin
  have hl (r : Fin 3) :
      leafNodes (threeTreeErrataForest.forest.tree r).depth = {1, 2} := d1_leaves
  have hz01 (r : Fin 3) (hr : r ≠ 2) : cand.z r 1 = 0 := by
    have hL := isLeftSplitFeasible_iff.mp hleft r 1 (by rw [hl]; decide) 0
      (by change 0 ∈ leftAncestors 1 1; rw [d1_leftAnc_1]; decide)
    rw [MaxPathCandidate.toDistanceCandidate_x, MaxPathCandidate.toDistanceCandidate_z, hx,
      show (threeTreeErrataForest.forest.tree r).splitVar 0 = 0 by
        simp [threeTreeErrataForest_def, hr],
      show (threeTreeErrataForest.forest.tree r).threshold 0 = 1 / 2 from rfl] at hL
    simp only [threeTreeErrataInput_apply, ↓reduceIte] at hL
    exact (isBinaryVal_iff.mp (hbin r 1 (by rw [hl]; decide))).resolve_right
      fun h1 ↦ by rw [h1] at hL; linarith
  have hz22 : cand.z 2 2 = 0 := by
    have hR := isRightSplitFeasible_iff.mp hright 2 2 (by rw [hl]; decide) 0
      (by change 0 ∈ rightAncestors 1 2; rw [d1_rightAnc_2]; decide)
    rw [MaxPathCandidate.toDistanceCandidate_x, MaxPathCandidate.toDistanceCandidate_z, hx,
      show (threeTreeErrataForest.forest.tree 2).splitVar 0 = 1 from rfl,
      show (threeTreeErrataForest.forest.tree 2).threshold 0 = 1 / 2 from rfl,
      show threeTreeErrataInput 1 = 1 / 8 by simp] at hR
    exact (isBinaryVal_iff.mp (hbin 2 2 (by rw [hl]; decide))).resolve_right
      fun h1 ↦ by rw [h1] at hR; linarith
  have hsum_eq (r : Fin 3) : cand.z r 1 + cand.z r 2 = 1 := by
    have hs := hsum r; rw [hl r] at hs; simpa using hs
  exact ⟨by linarith [hz01 0 (by decide), hsum_eq 0], by linarith [hz01 1 (by decide), hsum_eq 1],
    hz22, by linarith [hsum_eq 2]⟩
/-- At `threeTreeErrataInput`, NO `MaxPathCandidate` satisfies `IsLiteralMaxPathFeasible`. -/
theorem not_isLiteralMaxPathFeasible_two_of_three {cand : MaxPathCandidate (Fin 3) (Fin 2)}
    (hx : cand.x = threeTreeErrataInput) :
    ¬ IsLiteralMaxPathFeasible threeTreeErrataForest (1 / 4) true cand := by
  intro hlit; obtain ⟨hz0, hz1, hz2, _⟩ :=
    errata_activeLeaves (isLiteralMaxPathFeasible_iff.mp hlit).1 hx
  have hvotes : totalFavorableVotes threeTreeErrataForest.forest true cand.z = 2 := by
    rw [totalFavorableVotes_apply, Fin.sum_univ_three]
    simp only [favorableTreeVote_apply, errataLeaves_true, Finset.sum_singleton]; linarith
  have hvote := (isLiteralMaxPathFeasible_iff.mp hlit).2.2.2.2.1
  have hcnt := isLiteralNonEssentialCountFeasible_iff.mp
    (isLiteralMaxPathFeasible_iff.mp hlit).2.2.2.2.2.1
  have hnonneg : 0 ≤ ∑ r : Fin 3, cand.gamma r := Finset.sum_nonneg fun r _ ↦
    (isUnitIntervalVal_iff.mp ((isNonEssentialVoteFeasible_iff.mp hvote).2 r).isUnitIntervalVal).1
  rw [hvotes, show (Fintype.card (Fin 3) : ℝ) = 3 by norm_num] at hcnt; linarith
private noncomputable def errataMaxW : MaxPathCandidate (Fin 3) (Fin 2) :=
  { x := threeTreeErrataInput
    z := fun r l ↦ if r = 2 then (if l = 1 then 1 else 0) else (if l = 2 then 1 else 0)
    beta := fun _ _ e ↦ if e = 1 then 1 else 0, gamma := fun _ ↦ 0
    theta := fun r l ↦ if r = 2 then (if l = 1 then 1 else 0) else (if l = 2 then 3 / 4 else 0) }
private lemma errata_leafProb {cand : MaxPathCandidate (Fin 3) (Fin 2)}
    (heff : IsEffortSimplexFeasible threeTreeErrataForest cand)
    (hb : cand.beta = fun _ _ e ↦ if e = 1 then 1 else 0) (r : Fin 3) :
    threeTreeErrataForest.leafPathProb cand.beta r 1 = 1 / 4 ∧
      threeTreeErrataForest.leafPathProb cand.beta r 2 = 3 / 4 := by
  have ht0 : 0 ∈ branchNodes (threeTreeErrataForest.forest.tree r).depth := by
    change 0 ∈ branchNodes 1; rw [d1_branch]; decide
  have he1 : 1 ∈ Finset.Iic threeTreeErrataForest.maxUnitEffort := by
    change 1 ∈ Finset.Iic 1; decide
  have hp (l : ℕ) : threeTreeErrataForest.effectiveBranchProb cand.beta r l 0 =
      threeTreeErrataForest.effortProb r l 0 1 :=
    effectiveBranchProb_eq_effortProb heff ht0 he1 (by rw [hb]; simp)
  have hdepth : (threeTreeErrataForest.forest.tree r).depth = 1 := rfl
  exact ⟨by rw [StochasticForest.leafPathProb_apply, hdepth, d1_anc_1, Finset.prod_singleton,
              hp 1, threeTreeErrataForest_def]; norm_num,
    by rw [StochasticForest.leafPathProb_apply, hdepth, d1_anc_2, Finset.prod_singleton,
         hp 2, threeTreeErrataForest_def]; norm_num⟩
private lemma errataMaxW_feas :
    IsMaxPathFeasible threeTreeErrataForest (1 / 4) true 2 errataMaxW := by
  have hdepth (r : Fin 3) : (threeTreeErrataForest.forest.tree r).depth = 1 := rfl
  have heff : IsEffortSimplexFeasible threeTreeErrataForest errataMaxW := by
    rw [isEffortSimplexFeasible_iff]; refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
    · change ∑ e ∈ Finset.Iic 1, errataMaxW.beta _ _ e = 1
      rw [show Finset.Iic (1 : ℕ) = {0, 1} by decide]; simp [errataMaxW]
    · simp only [errataMaxW]; split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero]
  have hcons : IsEffortConsistent threeTreeErrataForest errataMaxW :=
    isEffortConsistent_iff.mpr fun _ _ _ _ _ _ _ _ _ ↦ by simp [errataMaxW]
  rw [isMaxPathFeasible_iff]; refine ⟨?_, heff, hcons, ?_, ?_, ?_, ?_⟩
  · rw [isDistanceFSFeasible_iff]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isLeftSplitFeasible_iff]; intro r l hl t htL; rw [hdepth r, d1_leaves] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · rw [hdepth r, d1_leftAnc_1, Finset.mem_singleton] at htL; subst htL
        fin_cases r <;> simp [errataMaxW, threeTreeErrataForest_def] <;> norm_num
      · rw [Finset.mem_singleton.mp hl2, hdepth r, d1_leftAnc_2] at htL; simp at htL
    · rw [isRightSplitFeasible_iff]; intro r l hl t htR; rw [hdepth r, d1_leaves] at hl
      rcases Finset.mem_insert.mp hl with rfl | hl2
      · rw [hdepth r, d1_rightAnc_1] at htR; simp at htR
      · rw [Finset.mem_singleton.mp hl2] at htR ⊢
        rw [hdepth r, d1_rightAnc_2, Finset.mem_singleton] at htR; subst htR
        fin_cases r <;> simp [errataMaxW, threeTreeErrataForest_def] <;> norm_num
    · rw [isLeafSimplexFeasible_iff]; refine ⟨fun r ↦ ?_, fun _ _ _ ↦ ?_⟩
      · rw [hdepth r, d1_leaves]; fin_cases r <;> simp [errataMaxW]
      · simp only [MaxPathCandidate.toDistanceCandidate_z, errataMaxW]
        split_ifs <;> first | exact isBinaryVal_one | exact isBinaryVal_zero
    · rw [isMajorityVoteFeasible_iff]; intro k hk; cases k
      · simp_rw [errataLeaves_false, errataLeaves_true]; rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp [threeTreeErrataForest_def, errataMaxW]
      · exact absurd rfl hk
  · rw [isEffortBudgetFeasible_iff_sum_usedFeatures heff hcons]
    have hle : (∑ j ∈ threeTreeErrataForest.forest.usedFeatures,
        (featureEffortUnits threeTreeErrataForest errataMaxW j : ℝ)) ≤ ∑ _j : Fin 2, (1 : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ Nat.cast_nonneg _).trans (Finset.sum_le_sum fun j _ ↦
          by exact_mod_cast featureEffortUnits_le_maxUnitEffort _ _ j)
    rw [show threeTreeErrataForest.budget = 2 from rfl]; norm_num at hle; linarith
  · rw [isNonEssentialVoteFeasible_iff]; refine ⟨fun r ↦ ?_, fun _ ↦ isBinaryVal_zero⟩
    rw [favorableTreeVote_apply, errataLeaves_true]; fin_cases r <;> simp [errataMaxW]
  · rw [isNonEssentialCountFeasible_iff, totalFavorableVotes_apply, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [favorableTreeVote_apply, errataLeaves_true, errataMaxW]; norm_num
  · rw [isThetaBoundFeasible_iff]; refine ⟨fun r l hl ↦ ?_, fun _ _ _ ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := errata_leafProb heff rfl r
      rw [hdepth r, d1_leaves] at hl; rcases Finset.mem_insert.mp hl with rfl | hl2
      · rw [hp1, UnivariateTree.leafClassMismatch_apply]
        fin_cases r <;> simp [errataMaxW, threeTreeErrataForest_def] <;> norm_num
      · rw [Finset.mem_singleton.mp hl2, hp2, UnivariateTree.leafClassMismatch_apply]
        fin_cases r <;> simp [errataMaxW, threeTreeErrataForest_def]; norm_num
    · simp only [errataMaxW, isUnitIntervalVal_iff]; split_ifs <;> norm_num
/-- `strictMajorityVotes 3 = 2` restores `IsMaxPathFeasible` with positive factors. -/
theorem exists_isMaxPathFeasible_two_of_three : ∃ cand : MaxPathCandidate (Fin 3) (Fin 2),
    cand.x = threeTreeErrataInput ∧
      IsMaxPathFeasible threeTreeErrataForest (1 / 4) true (strictMajorityVotes 3) cand ∧
      HasPosMaxPathFactors threeTreeErrataForest cand := by
  rw [strictMajorityVotes_apply]; refine ⟨errataMaxW, rfl, errataMaxW_feas, ?_⟩
  rw [hasPosMaxPathFactors_iff]; intro r
  rw [maxPathTreeFactor_apply, show (threeTreeErrataForest.forest.tree r).depth = 1 from rfl,
    d1_leaves]; fin_cases r <;> simp [errataMaxW]
/-- Every literal `IsMinPathFeasible` candidate at `threeTreeErrataInput` has $y^2 < 1$. -/
theorem minPath_unfavorable_tree_y_lt_one {cand : MinPathCandidate (Fin 3) (Fin 2)}
    (hmin : IsMinPathFeasible threeTreeErrataForest (1 / 4) true 2 cand)
    (hx : cand.base.x = threeTreeErrataInput) : cand.y 2 < 1 := by
  obtain ⟨hmax, haux⟩ := isMinPathFeasible_iff.mp hmin
  obtain ⟨hdist, heff, _, _, hvote, _, htheta⟩ := isMaxPathFeasible_iff.mp hmax
  obtain ⟨_, _, hz22, _⟩ := errata_activeLeaves hdist hx
  have hfav2 : favorableTreeVote threeTreeErrataForest.forest true cand.base.z 2 = 0 := by
    rw [favorableTreeVote_apply, errataLeaves_true, Finset.sum_singleton, hz22]
  have hg2 := gamma_eq_zero_of_favorableTreeVote_eq_zero hvote hfav2
  have hl2 : 2 ∈ leafNodes (threeTreeErrataForest.forest.tree 2).depth := by
    change 2 ∈ leafNodes 1; rw [d1_leaves]; decide
  have hy_le := (isMinPathAuxFeasible_iff.mp haux).2.1 2 2 hl2
  have hth_le := (isThetaBoundFeasible_iff.mp htheta).1 2 2 hl2
  rw [hg2, UnivariateTree.leafClassMismatch_eq_zero_of_eq (by rfl)] at hth_le
  have ht0 : 0 ∈ branchNodes (threeTreeErrataForest.forest.tree 2).depth := by
    change 0 ∈ branchNodes 1; rw [d1_branch]; decide
  obtain ⟨hsumB, hbinB⟩ := isEffortSimplexFeasible_iff.mp heff; obtain ⟨e, ⟨he, hbe⟩, _⟩ :=
    existsUnique_of_sum_isBinaryVal_eq_one (hbinB 2 0 ht0) (hsumB 2 0 ht0)
  have hpath_le : threeTreeErrataForest.leafPathProb cand.base.beta 2 2 ≤ 3 / 4 := by
    rw [StochasticForest.leafPathProb_apply,
      show ancestors (threeTreeErrataForest.forest.tree 2).depth 2 = {0} from d1_anc_2,
      Finset.prod_singleton, effectiveBranchProb_eq_effortProb heff ht0 he hbe]
    simp only [threeTreeErrataForest_def]; split_ifs <;> norm_num
  linarith
private noncomputable def errataMinW : MinPathCandidate (Fin 3) (Fin 2) :=
  { base := { errataMaxW with theta := fun r l ↦ if r = 2 then 1 else (if l = 1 then 1 else 3 / 4) }
    y := fun r ↦ if r = 2 then 1 else 3 / 4 }
/-- `IsRepairedMinPathFeasible` admits a positive-factor candidate attaining $y^2 = 1$. -/
theorem exists_repairedMinPath_unfavorable_tree_y_eq_one :
    ∃ candRep : MinPathCandidate (Fin 3) (Fin 2), candRep.base.x = threeTreeErrataInput ∧
      IsRepairedMinPathFeasible threeTreeErrataForest (1 / 4) true 2 candRep ∧
      HasPosMinPathFactors candRep ∧ candRep.y 2 = 1 := by
  refine ⟨errataMinW, rfl, ?_, ?_, rfl⟩
  · have hdepth (r : Fin 3) : (threeTreeErrataForest.forest.tree r).depth = 1 := rfl
    obtain ⟨hd, he, hc, hbu, hv, hcn, _⟩ := isMaxPathFeasible_iff.mp errataMaxW_feas
    obtain ⟨hd', he', hc', hbu', hv', hcn'⟩ := nonTheta_constraints_transfer errataMaxW
      errataMinW.base rfl rfl rfl rfl hd he hc hbu hv hcn
    refine isRepairedMinPathFeasible_iff.mpr
      ⟨isRepairedMaxPathFeasible_iff.mpr ⟨hd', he', hc', hbu', hv', hcn', ?_⟩, ?_⟩
    · rw [isRepairedThetaBoundFeasible_iff]; refine ⟨fun r l hl ↦ ?_, fun _ _ _ ↦ ?_⟩
      · obtain ⟨hp1, hp2⟩ := errata_leafProb he' rfl r
        rw [hdepth r, d1_leaves] at hl; rcases Finset.mem_insert.mp hl with rfl | hl2
        · rw [hp1, UnivariateTree.leafClassMismatch_apply, favorableTreeVote_apply,
            errataLeaves_true]
          fin_cases r <;> simp [errataMinW, errataMaxW, threeTreeErrataForest_def]; norm_num
        · rw [Finset.mem_singleton.mp hl2, hp2, UnivariateTree.leafClassMismatch_apply,
            favorableTreeVote_apply, errataLeaves_true]
          fin_cases r <;> simp [errataMinW, errataMaxW, threeTreeErrataForest_def]; norm_num
      · simp only [errataMinW, isUnitIntervalVal_iff]; split_ifs <;> norm_num
    · rw [isMinPathAuxFeasible_iff]; refine ⟨fun _ ↦ ?_, fun r l hl ↦ ?_, fun r l hl ↦ ?_⟩
      · simp only [errataMinW, isUnitIntervalVal_iff]; split_ifs <;> norm_num
      · rw [hdepth r, d1_leaves] at hl; rcases Finset.mem_insert.mp hl with rfl | hl2
        · fin_cases r <;> simp [errataMinW] <;> norm_num
        · rw [Finset.mem_singleton.mp hl2]; fin_cases r <;> simp [errataMinW]
      · rw [hdepth r, d1_leaves] at hl; rcases Finset.mem_insert.mp hl with rfl | hl2
        · fin_cases r <;> simp [errataMinW, errataMaxW] <;> norm_num
        · rw [Finset.mem_singleton.mp hl2]; fin_cases r <;> simp [errataMinW, errataMaxW]
  · rw [hasPosMinPathFactors_iff]; intro r; fin_cases r <;> simp [errataMinW]
end ErrataCounterexamples

end Papers.arxiv_2412_03722
