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
public import Papers.arxiv_2412_03722.ImmutableFeatures
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sample-Wide Effort Importance Rankings and Feasible-to-Change Normalization

This module formalizes sample-wide feature importance rankings induced by optimal effort
allocations, feasible-to-change baseline normalization, and a concrete three-tree ensemble witness
under standard Lean axioms:
- Feature-effort usage (`UsesEffortOnFeature`) and sample-wide selection counts
  (`sampleEffortImportanceCount`), proving that zeroing an immutable feature sets its importance
  count to $0$ while preserving counts of all other features.
- Deterministic extremal continuous shift (`extremalFavorableContinuousShift` at $\pm 1.5\sigma$)
  and feasible-to-change normalized reclassification rates (`normalizedReclassificationRate`),
  proving $[0, 1]$-bounds and strict/non-strict ranking preservation.
- Concrete three-tree depth-2 stochastic ensemble (`immutableVsMutableForest`) and feasible witness
  (`immutableVsMutableCandidate`) separating immutable feature `0` from mutable feature `1`.

## Main declarations

- `Papers.arxiv_2412_03722.UsesEffortOnFeature`,
  `Papers.arxiv_2412_03722.sampleEffortImportanceCount`,
  `Papers.arxiv_2412_03722.sampleEffortImportanceCount_zeroFeature_lt`.
- `Papers.arxiv_2412_03722.extremalFavorableContinuousShift`,
  `Papers.arxiv_2412_03722.normalizedReclassificationRate`,
  `Papers.arxiv_2412_03722.normalizedReclassificationRate_le_iff`,
  `Papers.arxiv_2412_03722.normalizedReclassificationRate_lt_iff`.
- `Papers.arxiv_2412_03722.immutableVsMutableForest`,
  `Papers.arxiv_2412_03722.immutableVsMutableSample_importance_lt`.

## Source correspondence

Corresponds to `fs_arxiv.tex` (`arXiv:2412.03722v1`):
- `\label{sec:4}`, `\label{tab:4}`: `UsesEffortOnFeature`,
  `sampleEffortImportanceCount`, `extremalFavorableContinuousShift`,
  `normalizedReclassificationRate`, `normalizedReclassificationRate_le_iff`,
  `normalizedReclassificationRate_lt_iff`, `immutableVsMutableForest`.

## Formalization Notes

None in Section 4.3.
-/

public section

namespace Papers.arxiv_2412_03722

open BinaryDecisionTree

/-- Predicate asserting that `cand` allocates positive effort ($e \in \{1, \dots, E\}$) at some
branch node splitting on feature $j \in J$. -/
def UsesEffortOnFeature {R_idx J K : Type*} (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) (j : J) : Prop :=
  ∃ r, ∃ t ∈ branchNodes (SF.forest.tree r).depth,
    (SF.forest.tree r).splitVar t = j ∧ ∃ e ∈ Finset.Icc 1 SF.maxUnitEffort, cand.beta r t e = 1
lemma usesEffortOnFeature_def {R_idx J K : Type*} (SF : StochasticForest R_idx J K)
    (cand : MaxPathCandidate R_idx J) (j : J) : UsesEffortOnFeature SF cand j ↔
      ∃ r, ∃ t ∈ branchNodes (SF.forest.tree r).depth,
        (SF.forest.tree r).splitVar t = j ∧
          ∃ e ∈ Finset.Icc 1 SF.maxUnitEffort, cand.beta r t e = 1 := by rfl
@[simp, grind =] lemma usesEffortOnFeature_iff {R_idx J K : Type*}
    {SF : StochasticForest R_idx J K} {cand : MaxPathCandidate R_idx J} {j : J} :
    UsesEffortOnFeature SF cand j ↔
      ∃ r, ∃ t ∈ branchNodes (SF.forest.tree r).depth,
        (SF.forest.tree r).splitVar t = j ∧
          ∃ e ∈ Finset.Icc 1 SF.maxUnitEffort, cand.beta r t e = 1 := by rfl

/-- Zeroing effort on feature $j$ guarantees that no positive effort unit is assigned to $j$. -/
theorem not_usesEffortOnFeature_zeroFeature {R_idx J K : Type*} [DecidableEq J]
    (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) (j : J) :
    ¬ UsesEffortOnFeature SF (cand.zeroFeature SF.forest j) j := by
  rw [usesEffortOnFeature_iff]; rintro ⟨r, t, _, hsplit, e, he, hbeta⟩
  have he_ne : e ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp he).1
  simp only [MaxPathCandidate.zeroFeature_beta, zeroFeatureBeta_apply, hsplit, ↓reduceIte,
    he_ne] at hbeta
  norm_num at hbeta

/-- Zeroing effort on feature $j$ leaves `UsesEffortOnFeature` unchanged on $j' \ne j$. -/
theorem usesEffortOnFeature_zeroFeature_of_ne {R_idx J K : Type*} [DecidableEq J]
    (SF : StochasticForest R_idx J K) (cand : MaxPathCandidate R_idx J) {j j' : J}
    (hne : j' ≠ j) :
    UsesEffortOnFeature SF (cand.zeroFeature SF.forest j) j' ↔ UsesEffortOnFeature SF cand j' := by
  simp only [usesEffortOnFeature_iff, MaxPathCandidate.zeroFeature_beta, zeroFeatureBeta_apply]
  constructor
  · rintro ⟨r, t, ht, hsplit, e, he, hbeta⟩
    have hsp : (SF.forest.tree r).splitVar t ≠ j := hsplit ▸ hne
    simp only [hsp, ↓reduceIte] at hbeta; exact ⟨r, t, ht, hsplit, e, he, hbeta⟩
  · rintro ⟨r, t, ht, hsplit, e, he, hbeta⟩
    have hsp : (SF.forest.tree r).splitVar t ≠ j := hsplit ▸ hne
    exact ⟨r, t, ht, hsplit, e, he, by simp only [hsp, ↓reduceIte, hbeta]⟩

/-- For any simplex-feasible candidate using effort on $j$, zeroing $j$ strictly reduces budget. -/
theorem effortBudgetSum_zeroFeature_lt_of_usesEffortOnFeature {R_idx J K : Type*}
    [Fintype R_idx] [DecidableEq J] {SF : StochasticForest R_idx J K}
    {cand : MaxPathCandidate R_idx J} {j : J} (hs : IsEffortSimplexFeasible SF cand)
    (huse : UsesEffortOnFeature SF cand j) :
    effortBudgetSum SF (cand.zeroFeature SF.forest j).beta < effortBudgetSum SF cand.beta := by
  rw [usesEffortOnFeature_iff] at huse
  rcases huse with ⟨r, t, ht, hsplit, e, he, hbeta⟩
  exact effortBudgetSum_zeroFeature_lt hs ht hsplit he hbeta

/-- Sample-wide feature importance count: number of individuals $i \in I$ whose optimal feature
shift allocation `alloc i` assigns positive effort to feature $j$. -/
noncomputable def sampleEffortImportanceCount {I R_idx J K : Type*} [Fintype I]
    (SF : StochasticForest R_idx J K) (alloc : I → MaxPathCandidate R_idx J) (j : J) : ℕ := by
  classical
  exact (Finset.univ.filter fun i ↦ UsesEffortOnFeature SF (alloc i) j).card
lemma sampleEffortImportanceCount_def {I R_idx J K : Type*} [Fintype I]
    (SF : StochasticForest R_idx J K) (alloc : I → MaxPathCandidate R_idx J) (j : J) :
    sampleEffortImportanceCount SF alloc j =
      @Finset.card I (@Finset.filter I (fun i ↦ UsesEffortOnFeature SF (alloc i) j)
        (Classical.decPred _) Finset.univ) := by rfl
@[simp, grind =] lemma sampleEffortImportanceCount_apply {I R_idx J K : Type*} [Fintype I]
    (SF : StochasticForest R_idx J K) (alloc : I → MaxPathCandidate R_idx J) (j : J) :
    sampleEffortImportanceCount SF alloc j =
      Nat.card {i : I // UsesEffortOnFeature SF (alloc i) j} := by
  classical
  rw [sampleEffortImportanceCount_def]
  convert (Fintype.card_subtype (fun i : I ↦ UsesEffortOnFeature SF (alloc i) j)).symm
  exact Nat.card_eq_fintype_card

/-- Every sample-wide feature importance count is at most `Fintype.card I`. -/
theorem sampleEffortImportanceCount_le_card {I R_idx J K : Type*} [Fintype I]
    (SF : StochasticForest R_idx J K) (alloc : I → MaxPathCandidate R_idx J) (j : J) :
    sampleEffortImportanceCount SF alloc j ≤ Fintype.card I := by
  classical
  rw [sampleEffortImportanceCount_def]; exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- The sample-wide importance count of $j$ is $0$ iff no individual uses effort on $j$. -/
theorem sampleEffortImportanceCount_eq_zero_iff {I R_idx J K : Type*} [Fintype I]
    (SF : StochasticForest R_idx J K) (alloc : I → MaxPathCandidate R_idx J) (j : J) :
    sampleEffortImportanceCount SF alloc j = 0 ↔
      ∀ i : I, ¬ UsesEffortOnFeature SF (alloc i) j := by
  classical
  rw [sampleEffortImportanceCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- The sample-wide importance count of $j$ is positive iff some individual uses effort on $j$. -/
theorem sampleEffortImportanceCount_pos_iff {I R_idx J K : Type*} [Fintype I]
    (SF : StochasticForest R_idx J K) (alloc : I → MaxPathCandidate R_idx J) (j : J) :
    0 < sampleEffortImportanceCount SF alloc j ↔ ∃ i : I, UsesEffortOnFeature SF (alloc i) j := by
  rw [Nat.pos_iff_ne_zero, ne_eq, sampleEffortImportanceCount_eq_zero_iff]; push Not; rfl

/-- Zeroing effort on feature $j$ across all individuals forces its importance count to $0$. -/
theorem sampleEffortImportanceCount_zeroFeature_eq_zero {I R_idx J K : Type*}
    [Fintype I] [DecidableEq J] (SF : StochasticForest R_idx J K)
    (alloc : I → MaxPathCandidate R_idx J) (j : J) :
    sampleEffortImportanceCount SF (fun i ↦ (alloc i).zeroFeature SF.forest j) j = 0 :=
  (sampleEffortImportanceCount_eq_zero_iff SF _ j).mpr fun i ↦
    not_usesEffortOnFeature_zeroFeature SF (alloc i) j

/-- Zeroing effort on feature $j$ preserves the importance count of every distinct feature
$j' \ne j$. -/
theorem sampleEffortImportanceCount_zeroFeature_of_ne {I R_idx J K : Type*}
    [Fintype I] [DecidableEq J] (SF : StochasticForest R_idx J K)
    (alloc : I → MaxPathCandidate R_idx J) {j j' : J} (hne : j' ≠ j) :
    sampleEffortImportanceCount SF (fun i ↦ (alloc i).zeroFeature SF.forest j) j' =
      sampleEffortImportanceCount SF alloc j' := by
  classical
  simp only [sampleEffortImportanceCount_def]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact usesEffortOnFeature_zeroFeature_of_ne SF (alloc i) hne

/-- An immutable feature zeroed across the sample has importance count strictly below any feature
$j'$ selected by at least one individual. -/
theorem sampleEffortImportanceCount_zeroFeature_lt {I R_idx J K : Type*}
    [Fintype I] [DecidableEq J] (SF : StochasticForest R_idx J K)
    (alloc : I → MaxPathCandidate R_idx J) (j j' : J)
    (hex : ∃ i : I, UsesEffortOnFeature SF (alloc i) j') :
    sampleEffortImportanceCount SF (fun i ↦ (alloc i).zeroFeature SF.forest j) j <
      sampleEffortImportanceCount SF alloc j' := by
  rw [sampleEffortImportanceCount_zeroFeature_eq_zero]
  exact (sampleEffortImportanceCount_pos_iff SF alloc j').mpr hex

/-- Deterministic extremal continuous shift $x \pm 1.5\sigma$ used to calibrate the
feasible-to-change baseline rate. -/
noncomputable def extremalFavorableContinuousShift (posDir : Bool) (x σ : ℝ) : ℝ :=
  if posDir then x + (3 / 2 : ℝ) * σ else x - (3 / 2 : ℝ) * σ
lemma extremalFavorableContinuousShift_def (posDir : Bool) (x σ : ℝ) :
    extremalFavorableContinuousShift posDir x σ =
      if posDir then x + (3 / 2 : ℝ) * σ else x - (3 / 2 : ℝ) * σ := by rfl
@[simp, grind =] lemma extremalFavorableContinuousShift_apply (posDir : Bool) (x σ : ℝ) :
    extremalFavorableContinuousShift posDir x σ =
      if posDir then x + (3 / 2 : ℝ) * σ else x - (3 / 2 : ℝ) * σ := by rfl

/-- Every realization in $[x, x + 1.5\sigma]$ is bounded above by the positive extremal shift. -/
theorem le_extremalFavorableContinuousShift_true {x σ y : ℝ}
    (hy : y ∈ Set.Icc x (x + (3 / 2 : ℝ) * σ)) :
    y ≤ extremalFavorableContinuousShift true x σ := by
  simpa [extremalFavorableContinuousShift_apply] using hy.2

/-- Every realization in $[x - 1.5\sigma, x]$ is bounded below by the negative extremal shift. -/
theorem extremalFavorableContinuousShift_false_le {x σ y : ℝ}
    (hy : y ∈ Set.Icc (x - (3 / 2 : ℝ) * σ) x) :
    extremalFavorableContinuousShift false x σ ≤ y := by
  simpa [extremalFavorableContinuousShift_apply] using hy.1

/-- Feasible-to-change normalized reclassification rate `rawRate / baselineRate`. -/
noncomputable def normalizedReclassificationRate (rawRate baselineRate : ℝ) : ℝ :=
  rawRate / baselineRate
lemma normalizedReclassificationRate_def (rawRate baselineRate : ℝ) :
    normalizedReclassificationRate rawRate baselineRate = rawRate / baselineRate := by rfl
@[simp, grind =] lemma normalizedReclassificationRate_apply (rawRate baselineRate : ℝ) :
    normalizedReclassificationRate rawRate baselineRate = rawRate / baselineRate := by rfl

/-- When `0 < baselineRate` and `0 ≤ rawRate ≤ baselineRate`, the normalized rate lies in
$[0, 1]$. -/
theorem isUnitIntervalVal_normalizedReclassificationRate {rawRate baselineRate : ℝ}
    (hb : 0 < baselineRate) (h0 : 0 ≤ rawRate) (h1 : rawRate ≤ baselineRate) :
    IsUnitIntervalVal (normalizedReclassificationRate rawRate baselineRate) := by
  rw [isUnitIntervalVal_iff, normalizedReclassificationRate_apply]
  exact ⟨div_nonneg h0 hb.le, (div_le_one hb).mpr h1⟩

/-- Feasible-to-change normalization preserves non-strict methodology rankings for $b > 0$. -/
theorem normalizedReclassificationRate_le_iff {r₁ r₂ b : ℝ} (hb : 0 < b) :
    normalizedReclassificationRate r₁ b ≤ normalizedReclassificationRate r₂ b ↔ r₁ ≤ r₂ := by
  rw [normalizedReclassificationRate_apply, normalizedReclassificationRate_apply,
    div_le_div_iff_of_pos_right hb]

/-- Feasible-to-change normalization preserves strict methodology rankings for $b > 0$. -/
theorem normalizedReclassificationRate_lt_iff {r₁ r₂ b : ℝ} (hb : 0 < b) :
    normalizedReclassificationRate r₁ b < normalizedReclassificationRate r₂ b ↔ r₁ < r₂ := by
  rw [normalizedReclassificationRate_apply, normalizedReclassificationRate_apply,
    div_lt_div_iff_of_pos_right hb]

/-- Concrete three-tree depth-2 stochastic forest over two features (`0` immutable, `1` mutable)
and two classes (`false` undesired, `true` desired) with effort cap $E = 1$, budget $\eta = 2$. -/
noncomputable def immutableVsMutableForest : StochasticForest (Fin 3) (Fin 2) Bool where
  forest :=
    { tree := fun _ ↦
        { depth := 2
          splitVar := fun t ↦ if t = 0 then 0 else 1
          threshold := fun _ ↦ 1 / 2
          leafClass := fun l ↦ decide (l = 4 ∨ l = 6) }
      weight := fun _ ↦ 1 }
  maxUnitEffort := 1
  budget := 2
  baseProb := fun _ _ _ ↦ 1 / 2
  effortProb := fun _ l t e ↦
    if t = 0 then 1 / 2 else if e = 0 then 1 / 2 else if l = 4 ∨ l = 6 then 3 / 4 else 1 / 4

/-- Concrete `MaxPathCandidate` for `immutableVsMutableForest` routing every tree to target leaf $4$
while spending one unit of effort on both immutable feature `0` and mutable feature `1`. -/
noncomputable def immutableVsMutableCandidate : MaxPathCandidate (Fin 3) (Fin 2) where
  x := fun j ↦ if j = 0 then 0 else 1
  z := fun _ l ↦ if l = 4 then 1 else 0
  beta := fun _ _ e ↦ if e = 1 then 1 else 0
  gamma := fun _ ↦ 0
  theta := fun _ l ↦ if l = 4 then 3 / 8 else 0

lemma immutableVsMutableForest_def : immutableVsMutableForest =
    { forest :=
        { tree := fun _ ↦
            { depth := 2
              splitVar := fun t ↦ if t = 0 then 0 else 1
              threshold := fun _ ↦ 1 / 2
              leafClass := fun l ↦ decide (l = 4 ∨ l = 6) }
          weight := fun _ ↦ 1 }
      maxUnitEffort := 1, budget := 2, baseProb := fun _ _ _ ↦ 1 / 2
      effortProb := fun _ l t e ↦ if t = 0 then 1 / 2
        else if e = 0 then 1 / 2 else if l = 4 ∨ l = 6 then 3 / 4 else 1 / 4 } := by rfl

lemma immutableVsMutableCandidate_def : immutableVsMutableCandidate =
    { x := fun j ↦ if j = 0 then 0 else 1, z := fun _ l ↦ if l = 4 then 1 else 0
      beta := fun _ _ e ↦ if e = 1 then 1 else 0, gamma := fun _ ↦ 0
      theta := fun _ l ↦ if l = 4 then 3 / 8 else 0 } := by rfl

private lemma immutableVsMutable_leafNodes : leafNodes 2 = ({3, 4, 5, 6} : Finset ℕ) := by decide
private lemma immutableVsMutable_branchNodes : branchNodes 2 = ({0, 1, 2} : Finset ℕ) := by decide
private lemma immutableVsMutable_leftAncestors_4 : leftAncestors 2 4 = ({0} : Finset ℕ) := by
  rw [leftAncestors_def]; decide
private lemma immutableVsMutable_rightAncestors_4 : rightAncestors 2 4 = ({1} : Finset ℕ) := by
  rw [rightAncestors_def]; decide
private lemma immutableVsMutable_ancestors_4 : ancestors 2 4 = ({0, 1} : Finset ℕ) := by
  rw [ancestors_def]; decide

private lemma immutableVsMutable_classLeaves_false (r : Fin 3) :
    (immutableVsMutableForest.forest.tree r).classLeaves false = ({3, 5} : Finset ℕ) := by
  ext l
  simp only [UnivariateTree.mem_classLeaves, mem_leafNodes, immutableVsMutableForest_def,
    Finset.mem_insert, Finset.mem_singleton, decide_eq_false_iff_not, not_or]
  norm_num; omega

private lemma immutableVsMutable_classLeaves_true (r : Fin 3) :
    (immutableVsMutableForest.forest.tree r).classLeaves true = ({4, 6} : Finset ℕ) := by
  ext l
  simp only [UnivariateTree.mem_classLeaves, mem_leafNodes, immutableVsMutableForest_def,
    Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq]
  norm_num; omega

private lemma immutableVsMutable_nodeVarOccurrences (r : Fin 3) :
    immutableVsMutableForest.forest.nodeVarOccurrences r 0 = 3 ∧
      immutableVsMutableForest.forest.nodeVarOccurrences r 1 = 6 ∧
      immutableVsMutableForest.forest.nodeVarOccurrences r 2 = 6 := by
  have hsp : ∀ r' u, (immutableVsMutableForest.forest.tree r').splitVar u =
      if u = 0 then (0 : Fin 2) else 1 := fun _ _ ↦ rfl
  have hf0 : (({0, 1, 2} : Finset ℕ).filter fun u ↦ (if u = 0 then (0 : Fin 2) else 1) = 0) =
      {0} := by decide
  have hf1 : (({0, 1, 2} : Finset ℕ).filter fun u ↦ (if u = 0 then (0 : Fin 2) else 1) = 1) =
      {1, 2} := by decide
  have hc0 : ∀ r' : Fin 3, ((branchNodes (immutableVsMutableForest.forest.tree r').depth).filter
      fun u ↦ (immutableVsMutableForest.forest.tree r').splitVar u = 0).card = 1 := fun r' ↦ by
    have hdepth : (immutableVsMutableForest.forest.tree r').depth = 2 := by rfl
    simp_rw [hdepth, immutableVsMutable_branchNodes, hsp, hf0]; decide
  have hc1 : ∀ r' : Fin 3, ((branchNodes (immutableVsMutableForest.forest.tree r').depth).filter
      fun u ↦ (immutableVsMutableForest.forest.tree r').splitVar u = 1).card = 2 := fun r' ↦ by
    have hdepth : (immutableVsMutableForest.forest.tree r').depth = 2 := by rfl
    simp_rw [hdepth, immutableVsMutable_branchNodes, hsp, hf1]; decide
  rw [WeightedForest.nodeVarOccurrences_apply, WeightedForest.nodeVarOccurrences_apply,
    WeightedForest.nodeVarOccurrences_apply, WeightedForest.featureOccurrences_apply,
    WeightedForest.featureOccurrences_apply, WeightedForest.featureOccurrences_apply]
  have hs0 : (immutableVsMutableForest.forest.tree r).splitVar 0 = 0 := by rfl
  have hs1 : (immutableVsMutableForest.forest.tree r).splitVar 1 = 1 := by rfl
  have hs2 : (immutableVsMutableForest.forest.tree r).splitVar 2 = 1 := by rfl
  rw [hs0, hs1, hs2]; simp [hc0, hc1]

/-- Feature `0` is immutable in `immutableVsMutableForest`. -/
theorem immutableVsMutableForest_isImmutable_zero :
    immutableVsMutableForest.IsImmutableFeature 0 := by
  rw [StochasticForest.isImmutableFeature_iff]
  intro r l _ t _ hsplit e _
  have ht0 : t = 0 := by
    by_contra hne
    have hs1 : (immutableVsMutableForest.forest.tree r).splitVar t = 1 := by
      simp [immutableVsMutableForest_def, hne]
    rw [hs1] at hsplit; exact absurd hsplit (by decide)
  simp [immutableVsMutableForest_def, ht0]

/-- Feature `1` is not immutable in `immutableVsMutableForest`. -/
theorem immutableVsMutableForest_not_isImmutable_one :
    ¬ immutableVsMutableForest.IsImmutableFeature 1 := by
  rw [StochasticForest.isImmutableFeature_iff]; push Not
  refine ⟨0, 4, ?_, 1, ?_, rfl, 1, ?_, ?_⟩
  · rw [mem_leafNodes]; norm_num [immutableVsMutableForest_def]
  · rw [mem_branchNodes]; norm_num [immutableVsMutableForest_def]
  · rw [Finset.mem_Iic]; norm_num [immutableVsMutableForest_def]
  · norm_num [immutableVsMutableForest_def]

/-- The witness candidate `immutableVsMutableCandidate` is `IsMaxPathFeasible`. -/
theorem immutableVsMutableCandidate_feasible :
    IsMaxPathFeasible immutableVsMutableForest (1 / 4) true 2 immutableVsMutableCandidate := by
  rw [isMaxPathFeasible_iff]
  have hdepth : ∀ r : Fin 3, (immutableVsMutableForest.forest.tree r).depth = 2 := fun _ ↦ rfl
  have hiic : Finset.Iic (1 : ℕ) = ({0, 1} : Finset ℕ) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDistanceFSFeasible_iff]; refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isLeftSplitFeasible_iff]; intro r l _ t htL
      by_cases hl4 : l = 4
      · subst hl4; rw [hdepth, immutableVsMutable_leftAncestors_4, Finset.mem_singleton] at htL
        subst htL; simp [immutableVsMutableCandidate_def, immutableVsMutableForest_def]; norm_num
      · simp [immutableVsMutableCandidate_def, immutableVsMutableForest_def, hl4]; norm_num
    · rw [isRightSplitFeasible_iff]; intro r l _ t htR
      by_cases hl4 : l = 4
      · subst hl4; rw [hdepth, immutableVsMutable_rightAncestors_4, Finset.mem_singleton] at htR
        subst htR; simp [immutableVsMutableCandidate_def, immutableVsMutableForest_def]; norm_num
      · simp [immutableVsMutableCandidate_def, hl4]
    · rw [isLeafSimplexFeasible_iff]; refine ⟨fun r ↦ ?_, fun r l _ ↦ ?_⟩
      · rw [hdepth, immutableVsMutable_leafNodes]; simp [immutableVsMutableCandidate_def]
      · simp only [MaxPathCandidate.toDistanceCandidate_z, immutableVsMutableCandidate_def]
        split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero]
    · rw [isMajorityVoteFeasible_iff]; intro k hk; cases k
      · simp_rw [immutableVsMutable_classLeaves_false, immutableVsMutable_classLeaves_true]
        simp [immutableVsMutableForest_def, immutableVsMutableCandidate_def]
      · exact absurd rfl hk
  · rw [isEffortSimplexFeasible_iff]; refine ⟨fun r t _ ↦ ?_, fun r t _ e _ ↦ ?_⟩
    · have hmax : immutableVsMutableForest.maxUnitEffort = 1 := by rfl
      rw [hmax, hiic]; simp [immutableVsMutableCandidate_def]
    · simp only [immutableVsMutableCandidate_def]
      split_ifs <;> [exact isBinaryVal_one; exact isBinaryVal_zero]
  · rw [isEffortConsistent_iff]; intro _ _ _ _ _ _ _ _ _; simp [immutableVsMutableCandidate_def]
  · rw [isEffortBudgetFeasible_iff, effortBudgetSum_apply]
    have hmax : immutableVsMutableForest.maxUnitEffort = 1 := by rfl
    have htree : ∀ r : Fin 3, (∑ t ∈ branchNodes 2, ∑ e ∈ Finset.Iic (1 : ℕ),
        ((e : ℝ) * immutableVsMutableCandidate.beta r t e) /
          (immutableVsMutableForest.forest.nodeVarOccurrences r t : ℝ)) = 2 / 3 := fun r ↦ by
      obtain ⟨h0, h1, h2⟩ := immutableVsMutable_nodeVarOccurrences r
      rw [immutableVsMutable_branchNodes, hiic]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton, zero_ne_one]
      rw [h0, h1, h2]; simp [immutableVsMutableCandidate_def]; norm_num
    simp only [hdepth, hmax]
    rw [Finset.sum_congr rfl fun r _ ↦ htree r]; norm_num [immutableVsMutableForest_def]
  · rw [isNonEssentialVoteFeasible_iff]; refine ⟨fun r ↦ ?_, fun _ ↦ isBinaryVal_zero⟩
    rw [favorableTreeVote_apply, immutableVsMutable_classLeaves_true]
    simp [immutableVsMutableCandidate_def]
  · rw [isNonEssentialCountFeasible_iff, totalFavorableVotes_apply]
    simp [favorableTreeVote_apply, immutableVsMutable_classLeaves_true,
      immutableVsMutableCandidate_def]; norm_num
  · rw [isThetaBoundFeasible_iff]; refine ⟨fun r l _ ↦ ?_, fun r l _ ↦ ?_⟩
    · by_cases hl4 : l = 4
      · subst hl4
        have hleaf : immutableVsMutableForest.leafPathProb immutableVsMutableCandidate.beta r 4 =
            3 / 8 := by
          rw [StochasticForest.leafPathProb_apply, hdepth, immutableVsMutable_ancestors_4]
          have hmax : immutableVsMutableForest.maxUnitEffort = 1 := by rfl
          have hb0 : immutableVsMutableForest.effectiveBranchProb
              immutableVsMutableCandidate.beta r 4 0 = 1 / 2 := by
            rw [StochasticForest.effectiveBranchProb_apply, hmax, hiic]
            simp [immutableVsMutableForest_def, immutableVsMutableCandidate_def]
          have hb1 : immutableVsMutableForest.effectiveBranchProb
              immutableVsMutableCandidate.beta r 4 1 = 3 / 4 := by
            rw [StochasticForest.effectiveBranchProb_apply, hmax, hiic]
            simp [immutableVsMutableForest_def, immutableVsMutableCandidate_def]
          rw [Finset.prod_insert (by decide), Finset.prod_singleton, hb0, hb1]; norm_num
        rw [hleaf]; simp [immutableVsMutableCandidate_def, immutableVsMutableForest_def]
      · have ht0 : immutableVsMutableCandidate.theta r l = 0 := by
          simp [immutableVsMutableCandidate_def, hl4]
        rw [ht0]
        have hp : 0 ≤ immutableVsMutableForest.leafPathProb
            immutableVsMutableCandidate.beta r l := by
          rw [StochasticForest.leafPathProb_apply]; refine Finset.prod_nonneg fun t _ ↦ ?_
          have hmax : immutableVsMutableForest.maxUnitEffort = 1 := by rfl
          rw [StochasticForest.effectiveBranchProb_apply, hmax, hiic]
          simp only [Finset.sum_insert, Finset.mem_singleton, zero_ne_one, not_false_eq_true,
            Finset.sum_singleton, immutableVsMutableCandidate_def, immutableVsMutableForest_def]
          split_ifs <;> norm_num
        have hg : 0 ≤ immutableVsMutableCandidate.gamma r := by
          simp [immutableVsMutableCandidate_def]
        have hm := UnivariateTree.leafClassMismatch_nonneg (immutableVsMutableForest.forest.tree r)
          true l
        linarith
    · simp only [immutableVsMutableCandidate_def]
      split_ifs <;> rw [isUnitIntervalVal_iff] <;> norm_num

/-- Zeroing effort on immutable feature `0` preserves `IsMaxPathFeasible`. -/
theorem immutableVsMutableCandidate_zeroFeature_feasible :
    IsMaxPathFeasible immutableVsMutableForest (1 / 4) true 2
      (immutableVsMutableCandidate.zeroFeature immutableVsMutableForest.forest 0) :=
  isMaxPathFeasible_zeroFeature immutableVsMutableForest_isImmutable_zero
    immutableVsMutableCandidate_feasible

/-- Zeroing effort on immutable feature `0` strictly decreases `effortBudgetSum`. -/
theorem immutableVsMutableCandidate_zeroFeature_budget_lt :
    effortBudgetSum immutableVsMutableForest
        (immutableVsMutableCandidate.zeroFeature immutableVsMutableForest.forest 0).beta <
      effortBudgetSum immutableVsMutableForest immutableVsMutableCandidate.beta := by
  have hs := (isMaxPathFeasible_iff.mp immutableVsMutableCandidate_feasible).2.1
  refine effortBudgetSum_zeroFeature_lt (j := (0 : Fin 2)) (r := 0) (t := 0) (e := 1) hs ?_ rfl
    ?_ ?_
  · rw [mem_branchNodes]; norm_num [immutableVsMutableForest_def]
  · rw [Finset.mem_Icc]; norm_num [immutableVsMutableForest_def]
  · simp [immutableVsMutableCandidate_def]

/-- Zeroing effort on immutable feature `0` preserves `maxPathProbObj`. -/
theorem immutableVsMutableCandidate_zeroFeature_prob_eq :
    maxPathProbObj immutableVsMutableForest
        (immutableVsMutableCandidate.zeroFeature immutableVsMutableForest.forest 0) =
      maxPathProbObj immutableVsMutableForest immutableVsMutableCandidate :=
  maxPathProbObj_zeroFeature immutableVsMutableForest immutableVsMutableCandidate 0

/-- The witness candidate achieves strictly positive occurrence probability. -/
theorem immutableVsMutableCandidate_prob_pos :
    0 < maxPathProbObj immutableVsMutableForest immutableVsMutableCandidate := by
  rw [maxPathProbObj_apply]; refine Finset.prod_pos fun r _ ↦ ?_; rw [maxPathTreeFactor_apply]
  have hdepth : (immutableVsMutableForest.forest.tree r).depth = 2 := by rfl
  rw [hdepth, immutableVsMutable_leafNodes]; simp [immutableVsMutableCandidate_def]

/-- Zeroing immutable feature `0` on a two-individual sample gives importance count $0$ strictly
below mutable feature `1`. -/
theorem immutableVsMutableSample_importance_lt :
    sampleEffortImportanceCount immutableVsMutableForest
        (fun _ : Fin 2 ↦
          immutableVsMutableCandidate.zeroFeature immutableVsMutableForest.forest 0) 0 <
      sampleEffortImportanceCount immutableVsMutableForest
        (fun _ : Fin 2 ↦
          immutableVsMutableCandidate.zeroFeature immutableVsMutableForest.forest 0) 1 := by
  rw [sampleEffortImportanceCount_zeroFeature_eq_zero]
  refine (sampleEffortImportanceCount_pos_iff _ _ _).mpr ⟨0, ?_⟩
  rw [usesEffortOnFeature_zeroFeature_of_ne _ _ (by decide), usesEffortOnFeature_iff]
  refine ⟨0, 1, ?_, rfl, 1, ?_, ?_⟩
  · rw [mem_branchNodes]; norm_num [immutableVsMutableForest_def]
  · rw [Finset.mem_Icc]; norm_num [immutableVsMutableForest_def]
  · simp [immutableVsMutableCandidate_def]

end Papers.arxiv_2412_03722
