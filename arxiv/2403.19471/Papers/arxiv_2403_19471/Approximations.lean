module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Bodur, Timothy C. Y. Chan, Ian Yihang
   Zhu, "Network Flow Models for Robust Binary Optimization with Selective Adaptability",
   arXiv:2403.19471 (v1), https://arxiv.org/abs/2403.19471. Original paper copyright (c) 2024
   Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.DecisionDiagram.KnapsackMerging
public import PaperLib.Optimization.DecisionDiagram.NetworkFlow
public import Papers.arxiv_2403_19471.SelectiveAdaptability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Network Flow Approximations, Constraint Decoupling, and Solution Evaluation

Formalizes Section 5 (`\label{sec:approximations}`) and Appendix A (`\label{appendix:proofs}`,
lines 36–41) of Merve Bodur, Timothy C. Y. Chan, and Ian Yihang Zhu, *Network Flow Models for
Robust Binary Optimization with Selective Adaptability*, `arXiv:2403.19471v1`, under standard Lean
axioms: (1) width- and distance-based approximate decision diagrams (`\label{algo:RC}`,
`\label{ex:knapsack_constraint}`, `\label{alg:QDD}`, `\label{ex:partition_function}`); (2) primal
inner-approximation bounds (`\label{model:inner_approx}`); (3) single- and multi-network dual
bounds and decoupling (`\label{model:outer_approx}`, `\label{propn:constraint_decoupling}`,
`\label{model:multi-network}`); and (4) the cut-generating evaluation oracle, finite termination,
and optimality-gap bounds (`\label{subsec:evaluation_oracle}`, `\label{ECmodel:evaluation_oracle}`,
`\label{eq:db_optgap}`).

## Main declarations

- **Approximate DDs**: `Papers.«arxiv-2403.19471».widthBasedDD`,
  `Papers.«arxiv-2403.19471».widthDiscardedDD`, `Papers.«arxiv-2403.19471».width_widthBasedDD_le`,
  `Papers.«arxiv-2403.19471».isRelaxedFor_widthBasedDD`,
  `Papers.«arxiv-2403.19471».isRestrictedFor_widthBasedDD`,
  `Papers.«arxiv-2403.19471».isRestrictedFor_widthDiscardedDD`,
  `Papers.«arxiv-2403.19471».isExactFor_widthBasedDD_of_card_le`,
  `Papers.«arxiv-2403.19471».isRelaxedFor_widthBasedDD_minStateMerge`,
  `Papers.«arxiv-2403.19471».isRestrictedFor_widthBasedDD_maxStateMerge`,
  `Papers.«arxiv-2403.19471».errata1_minStateMerge_not_restricted`,
  `Papers.«arxiv-2403.19471».errata1_maxStateMerge_not_relaxed`,
  `Papers.«arxiv-2403.19471».distanceBasedDD`,
  `Papers.«arxiv-2403.19471».greedyDistancePartition_bounds`,
  `Papers.«arxiv-2403.19471».isRelaxedFor_distanceBasedDD`,
  `Papers.«arxiv-2403.19471».isRestrictedFor_distanceBasedDD`,
  `Papers.«arxiv-2403.19471».isExactFor_distanceBasedDD_zero`,
  `Papers.«arxiv-2403.19471».isRelaxedFor_distanceBasedDD_minStateMerge`,
  `Papers.«arxiv-2403.19471».isRestrictedFor_distanceBasedDD_maxStateMerge`,
  `Papers.«arxiv-2403.19471».isExactFor_distanceBasedDD_zero_minStateMerge`,
  `Papers.«arxiv-2403.19471».isExactFor_distanceBasedDD_zero_maxStateMerge`.
- **Primal & dual bounds**: `Papers.«arxiv-2403.19471».InnerApproxFeasible`,
  `Papers.«arxiv-2403.19471».innerApproxOptVal`, `Papers.«arxiv-2403.19471».OuterApproxFeasible`,
  `Papers.«arxiv-2403.19471».innerApprox_firstStage_feasible`,
  `Papers.«arxiv-2403.19471».arboWorstCaseVal_le_of_innerApproxFeasible`,
  `Papers.«arxiv-2403.19471».arboOptVal_le_innerApproxOptVal`,
  `Papers.«arxiv-2403.19471».outerApproxOptVal`, `Papers.«arxiv-2403.19471».binarySubconstraintSet`,
  `Papers.«arxiv-2403.19471».compactMIPOptVal_le_outerApproxOptVal`,
  `Papers.«arxiv-2403.19471».outerApproxOptVal_le_arboOptVal`,
  `Papers.«arxiv-2403.19471».exists_rel_and_outer_flowProjection_incomparable`,
  `Papers.«arxiv-2403.19471».multiNetworkRecourseSet`,
  `Papers.«arxiv-2403.19471».twoKnapsackExactBDD`,
  `Papers.«arxiv-2403.19471».convexHull_subset_multiNetworkRecourse`,
  `Papers.«arxiv-2403.19471».MultiNetworkFeasible`, `Papers.«arxiv-2403.19471».multiNetworkOptVal`,
  `Papers.«arxiv-2403.19471».compactMIPOptVal_le_multiNetworkOptVal`,
  `Papers.«arxiv-2403.19471».multiNetworkOptVal_le_arboOptVal`,
  `Papers.«arxiv-2403.19471».mem_twoKnapsackSet_iff`,
  `Papers.«arxiv-2403.19471».isExactFor_twoKnapsackExactBDD`,
  `Papers.«arxiv-2403.19471».twoKnapsack_multiNetworkOptVal_sandwich`.
- **Evaluation oracle & optimality gap**: `Papers.«arxiv-2403.19471».evalTrueVal`,
  `Papers.«arxiv-2403.19471».EvalMasterFeasible`, `Papers.«arxiv-2403.19471».evalMasterVal`,
  `Papers.«arxiv-2403.19471».evalSubproblemVal`, `Papers.«arxiv-2403.19471».eval_sandwich_bounds`,
  `Papers.«arxiv-2403.19471».eval_stopping_eq`, `Papers.«arxiv-2403.19471».eval_new_cut_notMem`,
  `Papers.«arxiv-2403.19471».eval_terminates_le_card`, `Papers.«arxiv-2403.19471».minTrueOptGap`,
  `Papers.«arxiv-2403.19471».paperPrintedOptGap`, `Papers.«arxiv-2403.19471».minModelOptGap`,
  `Papers.«arxiv-2403.19471».maxTrueOptGap`,
  `Papers.«arxiv-2403.19471».minTrueOptGap_le_minModelOptGap`,
  `Papers.«arxiv-2403.19471».errata3_paperPrintedOptGap_lt_minTrueOptGap`,
  `Papers.«arxiv-2403.19471».maxTrueOptGap_le_paperPrintedOptGap`,
  `Papers.«arxiv-2403.19471».minTrueOptGap_arbo_le_minModelOptGap_outerApprox`,
  `Papers.«arxiv-2403.19471».errata3_concrete_arbo_optGap_counterexample`.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 446–626),
`DD_algorithm.tex`, `DD_newmerge_algorithm.tex`, and `Appendicies/App_Proofs.tex` (lines 36–41) of
`arXiv:2403.19471v1`.

## Formalization notes

In `arXiv:2403.19471v1`: (1) in `\label{ex:knapsack_constraint}` (`main.tex` lines 470–472), for
`0 ≤ g` `minStateMerge` is relaxed while `maxStateMerge` is restricted
(`errata1_minStateMerge_not_restricted`, `errata1_maxStateMerge_not_relaxed`); (2) dual
nonnegativity `0 ≤ lam` (explicit in `\label{model:compact_MIP}`) is included in
`\label{model:inner_approx}`, `\label{model:outer_approx}`, and `\label{model:multi-network}`; (3)
in `\label{eq:db_optgap}` (`main.tex` line 621), `paperPrintedOptGap` upper-bounds `maxTrueOptGap`
for maximization (`maxTrueOptGap_le_paperPrintedOptGap`), whereas `minModelOptGap` upper-bounds
`minTrueOptGap` for minimization (`errata3_paperPrintedOptGap_lt_minTrueOptGap`,
`errata3_concrete_arbo_optGap_counterexample`, `minTrueOptGap_le_minModelOptGap`).
-/

universe u
public section
open scoped Matrix
namespace Papers.arxiv_2403_19471
open Optimization

/-! ### 1. Approximate decision diagrams (`\label{algo:RC}`, `\label{alg:QDD}`) -/

section ApproximateDecisionDiagrams
section GeneralCompilation
variable {n : ℕ} {σ : Type u} [DecidableEq σ] (R : RecursiveFormulation n σ)

section WidthBased
variable (W : ℕ)
  (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
/-- Width-bounded top-down compilation followed by bottom-up reduction (`\label{algo:RC}`). -/
noncomputable def widthBasedDD (merge : Finset σ → σ) : DecisionDiagram.{u} n :=
  (R.compileWidthMerged W selectExcess merge).reduce
lemma widthBasedDD_def (merge : Finset σ → σ) :
    widthBasedDD R W selectExcess merge = (R.compileWidthMerged W selectExcess merge).reduce :=
  (rfl)
/-- Under a completion-relaxing merge, `widthBasedDD` is relaxed for `R.solutionSet`. -/
theorem isRelaxedFor_widthBasedDD {merge : Finset σ → σ}
    (hRelax : IsCompletionRelaxingMerge R merge) :
    (widthBasedDD R W selectExcess merge).IsRelaxedFor R.solutionSet :=
  R.isRelaxedFor_reduce_compileWidthMerged W selectExcess hRelax
/-- Under a completion-restricting merge, `widthBasedDD` is restricted for `R.solutionSet`. -/
theorem isRestrictedFor_widthBasedDD {merge : Finset σ → σ}
    (hRestr : IsCompletionRestrictingMerge R merge) :
    (widthBasedDD R W selectExcess merge).IsRestrictedFor R.solutionSet :=
  R.isRestrictedFor_reduce_compileWidthMerged W selectExcess hRestr
/-- When no raw reachable state set exceeds `W` (`main.tex` line 458), `widthBasedDD` is exact. -/
theorem isExactFor_widthBasedDD_of_card_le (merge : Finset σ → σ)
    (hWide : ∀ (i : Fin n) (S : Finset σ), (R.rawNextStates i S).card ≤ W) :
    (widthBasedDD R W selectExcess merge).IsExactFor R.solutionSet :=
  DecisionDiagram.isExactFor_reduce_iff.mpr
    (R.isExactFor_compileWidthMerged_of_card_le W selectExcess merge hWide)
end WidthBased

/-- Whenever `1 ≤ W`, `widthBasedDD R W selectExcess merge` has diagram width at most `W`. -/
theorem width_widthBasedDD_le {W : ℕ}
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ) (hW : 1 ≤ W) : (widthBasedDD R W selectExcess merge).width ≤ W :=
  R.width_reduce_compileWidthMerged_le selectExcess merge hW

section WidthDiscarded
variable (W : ℕ) (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W})
/-- Width-bounded node-discarding compilation followed by reduction (`main.tex` line 474). -/
noncomputable def widthDiscardedDD : DecisionDiagram.{u} n :=
  (R.compileWidthDiscarded W retain).reduce
lemma widthDiscardedDD_def :
    widthDiscardedDD R W retain = (R.compileWidthDiscarded W retain).reduce := (rfl)
/-- Node-discarding `widthDiscardedDD` is restricted for `R.solutionSet` (`main.tex` line 474). -/
theorem isRestrictedFor_widthDiscardedDD :
    (widthDiscardedDD R W retain).IsRestrictedFor R.solutionSet :=
  R.isRestrictedFor_reduce_compileWidthDiscarded W retain
end WidthDiscarded

/-- Whenever `1 ≤ W`, `widthDiscardedDD R W retain` has diagram width at most `W`. -/
theorem width_widthDiscardedDD_le {W : ℕ}
    (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W}) (hW : 1 ≤ W) :
    (widthDiscardedDD R W retain).width ≤ W := R.width_reduce_compileWidthDiscarded_le retain hW

/-- Distance-based top-down compilation followed by bottom-up reduction (`\label{alg:QDD}`). -/
noncomputable def distanceBasedDD (Q : ℝ) (partitionFn : ℝ → Finset σ → Finset (Finset σ))
    (merge : Finset σ → σ) : DecisionDiagram.{u} n :=
  (R.compileWithLayerMap (fun S ↦ ((partitionFn Q S).filter Finset.Nonempty).image merge)
    (fun S t ↦ ((partitionFn Q S).filter (fun C ↦ t ∈ C)).image merge)).reduce
lemma distanceBasedDD_def (Q : ℝ) (partitionFn : ℝ → Finset σ → Finset (Finset σ))
    (merge : Finset σ → σ) : distanceBasedDD R Q partitionFn merge =
      (R.compileWithLayerMap (fun S ↦ ((partitionFn Q S).filter Finset.Nonempty).image merge)
        (fun S t ↦ ((partitionFn Q S).filter (fun C ↦ t ∈ C)).image merge)).reduce := (rfl)
/-- Relaxed soundness of `distanceBasedDD` under maximal `Q`-partition (`\label{alg:QDD}`). -/
theorem isRelaxedFor_distanceBasedDD {distFn : σ → σ → ℝ} {Q : ℝ}
    {partitionFn : ℝ → Finset σ → Finset (Finset σ)}
    (hPart : ∀ S : Finset σ, IsMaximalBoundedPartition distFn Q S (partitionFn Q S))
    {merge : Finset σ → σ} (hRelax : IsCompletionRelaxingMerge R merge) :
    (distanceBasedDD R Q partitionFn merge).IsRelaxedFor R.solutionSet := by
  rw [distanceBasedDD_def, DecisionDiagram.isRelaxedFor_reduce_iff]
  refine R.isRelaxedFor_compileWithLayerMap _ _ fun k T t ht ↦ ?_
  rcases Finset.mem_biUnion.mp ((hPart T).biUnion_eq.symm ▸ ht) with ⟨C, hCPart, htC⟩
  exact ⟨merge C, Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCPart, ⟨t, htC⟩⟩, rfl⟩,
    Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCPart, htC⟩, rfl⟩,
    fun b hSuf ↦ hRelax k C ⟨t, htC⟩ t htC b hSuf⟩
/-- Restricted soundness of `distanceBasedDD` under restricting merge (`\label{alg:QDD}`). -/
theorem isRestrictedFor_distanceBasedDD (Q : ℝ) (partitionFn : ℝ → Finset σ → Finset (Finset σ))
    {merge : Finset σ → σ} (hRestr : IsCompletionRestrictingMerge R merge) :
    (distanceBasedDD R Q partitionFn merge).IsRestrictedFor R.solutionSet := by
  rw [distanceBasedDD_def, DecisionDiagram.isRestrictedFor_reduce_iff]
  refine R.isRestrictedFor_compileWithLayerMap _ _ fun k T t _ w hw b hSuf ↦ ?_
  rcases Finset.mem_image.mp hw with ⟨C, hCFilt, rfl⟩
  exact hRestr k C ⟨t, (Finset.mem_filter.mp hCFilt).2⟩ b hSuf t (Finset.mem_filter.mp hCFilt).2
/-- Exactness of `distanceBasedDD` at `Q = 0` when `distFn u v ≤ 0 → u = v` (`\label{alg:QDD}`). -/
theorem isExactFor_distanceBasedDD_zero {distFn : σ → σ → ℝ}
    {partitionFn : ℝ → Finset σ → Finset (Finset σ)}
    (hPart : ∀ S : Finset σ, IsMaximalBoundedPartition distFn 0 S (partitionFn 0 S))
    (hZeroDist : ∀ u v : σ, distFn u v ≤ 0 → u = v)
    {merge : Finset σ → σ} (hMergeSingle : ∀ s : σ, merge {s} = s) :
    (distanceBasedDD R 0 partitionFn merge).IsExactFor R.solutionSet := by
  have hCellEq : ∀ (T C : Finset σ), C ∈ partitionFn 0 T → ∀ t ∈ C, C = {t} := fun T C hC t ht ↦
    Finset.ext fun u ↦ ⟨fun hu ↦ Finset.mem_singleton.mpr
        (hZeroDist u t ((hPart T).2.2.2.1 C hC u hu t ht)),
      fun hu ↦ Finset.mem_singleton.mp hu ▸ ht⟩
  rw [distanceBasedDD_def, DecisionDiagram.isExactFor_reduce_iff,
    DecisionDiagram.isExactFor_iff_isRestrictedFor_and_isRelaxedFor]
  refine ⟨R.isRestrictedFor_compileWithLayerMap _ _ fun _ T t _ w hw _ hSuf ↦ ?_,
    R.isRelaxedFor_compileWithLayerMap _ _ fun _ T t ht ↦ ?_⟩
  · rcases Finset.mem_image.mp hw with ⟨C, hCFilt, rfl⟩
    have ⟨hCPart, htC⟩ := Finset.mem_filter.mp hCFilt
    rwa [hCellEq T C hCPart t htC, hMergeSingle t] at hSuf
  · rcases Finset.mem_biUnion.mp ((hPart T).biUnion_eq.symm ▸ ht) with ⟨C, hCPart, htC⟩
    refine ⟨merge C, Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCPart, ⟨t, htC⟩⟩, rfl⟩,
      Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCPart, htC⟩, rfl⟩, fun _ hSuf ↦ ?_⟩
    rwa [hCellEq T C hCPart t htC, hMergeSingle t]
end GeneralCompilation

/-- Intra-cell `|u - v| ≤ Q` and inter-cell `> Q` bounds (`\label{ex:partition_function}`). -/
theorem greedyDistancePartition_bounds {Q : ℝ} (hQ : 0 ≤ Q) (S : Finset ℝ) :
    IsMaximalBoundedPartition (fun u v : ℝ ↦ |u - v|) Q S (greedyDistancePartition Q S) ∧
      (∀ C ∈ greedyDistancePartition Q S, ∀ u ∈ C, ∀ v ∈ C, |u - v| ≤ Q) ∧
      (∀ C₁ ∈ greedyDistancePartition Q S, ∀ C₂ ∈ greedyDistancePartition Q S, C₁ ≠ C₂ →
        ∃ u ∈ C₁, ∃ v ∈ C₂, Q < |u - v|) :=
  let hP := isMaximalBoundedPartition_greedyDistancePartition (S := S) hQ
  ⟨hP, hP.2.2.2.1, hP.2.2.2.2⟩

section KnapsackMergingSpecialization
variable {n : ℕ} {g : Fin n → ℝ} {h : ℝ} (hg : 0 ≤ g) (hn : 1 ≤ n ∨ 0 ≤ h)
include hg hn
/-- Repaired knapsack polarity (`\label{ex:knapsack_constraint}`): `minStateMerge` is relaxed. -/
theorem isRelaxedFor_widthBasedDD_minStateMerge (W : ℕ)
    (selectExcess :
      ∀ S : Finset ℝ, W < S.card → {M : Finset ℝ // M ⊆ S ∧ M.card = S.card - W + 1}) :
    (widthBasedDD (knapsackRecursiveFormulation g h) W selectExcess minStateMerge).IsRelaxedFor
      {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} :=
  DecisionDiagram.isRelaxedFor_reduce_iff.mpr
    (isRelaxedFor_compileWidthMerged_knapsack W selectExcess hg hn)
/-- Repaired knapsack polarity (`\label{ex:knapsack_constraint}`): `maxStateMerge` is restricted. -/
theorem isRestrictedFor_widthBasedDD_maxStateMerge (W : ℕ)
    (selectExcess :
      ∀ S : Finset ℝ, W < S.card → {M : Finset ℝ // M ⊆ S ∧ M.card = S.card - W + 1}) :
    (widthBasedDD (knapsackRecursiveFormulation g h) W selectExcess maxStateMerge).IsRestrictedFor
      {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} :=
  DecisionDiagram.isRestrictedFor_reduce_iff.mpr
    (isRestrictedFor_compileWidthMerged_knapsack W selectExcess hg hn)
/-- Distance-based knapsack compilation with `minStateMerge` is relaxed (`0 ≤ g`, `0 ≤ Q`). -/
theorem isRelaxedFor_distanceBasedDD_minStateMerge {Q : ℝ} (hQ : 0 ≤ Q) :
    (distanceBasedDD (knapsackRecursiveFormulation g h) Q greedyDistancePartition
      minStateMerge).IsRelaxedFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact isRelaxedFor_distanceBasedDD _
    (fun _ ↦ isMaximalBoundedPartition_greedyDistancePartition hQ)
    (isCompletionRelaxingMerge_minStateMerge g h)
/-- Distance-based knapsack compilation with `maxStateMerge` is restricted (`0 ≤ g`). -/
theorem isRestrictedFor_distanceBasedDD_maxStateMerge (Q : ℝ) :
    (distanceBasedDD (knapsackRecursiveFormulation g h) Q greedyDistancePartition
      maxStateMerge).IsRestrictedFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact isRestrictedFor_distanceBasedDD _ Q _ (isCompletionRestrictingMerge_maxStateMerge g h)
/-- At `Q = 0`, knapsack `distanceBasedDD` with `minStateMerge` is exact. -/
theorem isExactFor_distanceBasedDD_zero_minStateMerge :
    (distanceBasedDD (knapsackRecursiveFormulation g h) 0 greedyDistancePartition
      minStateMerge).IsExactFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact isExactFor_distanceBasedDD_zero _
    (fun _ ↦ isMaximalBoundedPartition_greedyDistancePartition le_rfl)
    (fun _ _ huv ↦ sub_eq_zero.mp (abs_nonpos_iff.mp huv))
    (fun s ↦ by rw [minStateMerge_of_nonempty (Finset.singleton_nonempty s), Finset.min'_singleton])
/-- At `Q = 0`, knapsack `distanceBasedDD` with `maxStateMerge` is exact. -/
theorem isExactFor_distanceBasedDD_zero_maxStateMerge :
    (distanceBasedDD (knapsackRecursiveFormulation g h) 0 greedyDistancePartition
      maxStateMerge).IsExactFor {y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h} := by
  rw [← solutionSet_knapsackRecursiveFormulation hg hn]
  exact isExactFor_distanceBasedDD_zero _
    (fun _ ↦ isMaximalBoundedPartition_greedyDistancePartition le_rfl)
    (fun _ _ huv ↦ sub_eq_zero.mp (abs_nonpos_iff.mp huv))
    (fun s ↦ by rw [maxStateMerge_of_nonempty (Finset.singleton_nonempty s), Finset.max'_singleton])
end KnapsackMergingSpecialization

private lemma rawNextStates_zero_knapsack_one_two :
    let R := knapsackRecursiveFormulation (![1, 2] : Fin 2 → ℝ) 2
    R.rawNextStates 0 {0} = {0, 1} ∧ 1 < (R.rawNextStates 0 {R.initState}).card := by
  intro R
  have hEq : R.rawNextStates 0 {0} = {0, 1} := by
    ext t; simp only [R, RecursiveFormulation.mem_rawNextStates_iff, Finset.mem_singleton,
      exists_eq_left, mem_feasibleActions_knapsackRecursiveFormulation_iff,
      transition_knapsackRecursiveFormulation, Finset.mem_insert, Matrix.cons_val_zero]
    exact ⟨fun ⟨b, _, hb⟩ ↦ by subst hb; cases b <;> norm_num,
      fun h ↦ h.elim (fun ht ↦ by subst ht; exact ⟨false, by norm_num, by norm_num⟩)
        (fun ht ↦ by subst ht; exact ⟨true, by norm_num, by norm_num⟩)⟩
  refine ⟨hEq, ?_⟩; change 1 < (R.rawNextStates 0 {0}).card
  rw [hEq, Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)]; exact Nat.one_lt_two

/-- Counterexample to the literal minimum-merge statement in `\label{ex:knapsack_constraint}`
(`main.tex` lines 470–472): on `![1, 2] ⬝ᵥ y ≤ 2` at `W = 1`, `minStateMerge` admits `![1, 1]`. -/
theorem errata1_minStateMerge_not_restricted :
    let g : Fin 2 → ℝ := ![1, 2]
    let R := knapsackRecursiveFormulation g 2
    let D := widthBasedDD R 1 (fun S hS ↦ ⟨S, Finset.Subset.rfl, by omega⟩) minStateMerge
    0 ≤ g ∧ (![1, 1] : Fin 2 → ℝ) ∈ D.solutionSet ∧
      (![1, 1] : Fin 2 → ℝ) ∉ {y : Fin 2 → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ 2} ∧
      ¬ D.IsRestrictedFor {y : Fin 2 → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ 2} := by
  intro g R D; obtain ⟨hRaw, hCard⟩ := rawNextStates_zero_knapsack_one_two
  have hMin : minStateMerge ({0, 1} : Finset ℝ) = 0 := by
    refine le_antisymm (minStateMerge_le (by simp)) ?_
    rw [minStateMerge_of_nonempty ⟨0, by simp⟩]; refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx1 <;>
      [exact le_rfl; (rw [Finset.mem_singleton.mp hx1]; norm_num)]
  have hMem : (![1, 1] : Fin 2 → ℝ) ∈ D.solutionSet := by
    have hVec : (![1, 1] : Fin 2 → ℝ) = bitsToRealVec ![true, true] := by
      funext i; fin_cases i <;> rfl
    dsimp only [D]; rw [widthBasedDD_def, DecisionDiagram.solutionSet_reduce, hVec,
      R.bitsToRealVec_mem_solutionSet_compileWidthMerged_one_two_iff _ (fun _ _ ↦ rfl) _ hCard]
    change true ∈ R.feasibleActions 0 0 ∧
      true ∈ R.feasibleActions 1 (minStateMerge (R.rawNextStates 0 {0}))
    rw [hRaw, hMin]
    simp only [R, g, mem_feasibleActions_knapsackRecursiveFormulation_iff]; norm_num
  have hNotFeas : (![1, 1] : Fin 2 → ℝ) ∉ {y : Fin 2 → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ 2} := by
    simp only [Set.mem_ofPred_eq, not_and]; intro _
    simp only [g, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [g], hMem, hNotFeas,
    fun hRestr ↦ hNotFeas (DecisionDiagram.isRestrictedFor_iff.mp hRestr hMem)⟩

/-- Counterexample to the literal maximum-merge statement in `\label{ex:knapsack_constraint}`
(`main.tex` lines 470–472): on `![1, 2] ⬝ᵥ y ≤ 2` at `W = 1`, `maxStateMerge` excludes `![0, 1]`. -/
theorem errata1_maxStateMerge_not_relaxed :
    let g : Fin 2 → ℝ := ![1, 2]
    let R := knapsackRecursiveFormulation g 2
    let D := widthBasedDD R 1 (fun S hS ↦ ⟨S, Finset.Subset.rfl, by omega⟩) maxStateMerge
    0 ≤ g ∧ (![0, 1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ 2} ∧
      (![0, 1] : Fin 2 → ℝ) ∉ D.solutionSet ∧
      ¬ D.IsRelaxedFor {y : Fin 2 → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ 2} := by
  intro g R D; obtain ⟨hRaw, hCard⟩ := rawNextStates_zero_knapsack_one_two
  have hFeas : (![0, 1] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ 2} :=
    ⟨fun i ↦ by fin_cases i <;> [exact isBinary_zero; exact isBinary_one], by
      simp only [g, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num⟩
  have hMax : maxStateMerge ({0, 1} : Finset ℝ) = 1 := by
    refine le_antisymm ?_ (le_maxStateMerge (by simp))
    rw [maxStateMerge_of_nonempty ⟨1, by simp⟩]; refine Finset.max'_le _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx1 <;> [norm_num; rw [Finset.mem_singleton.mp hx1]]
  have hNotMem : (![0, 1] : Fin 2 → ℝ) ∉ D.solutionSet := by
    have hVec : (![0, 1] : Fin 2 → ℝ) = bitsToRealVec ![false, true] := by
      funext i; fin_cases i <;> rfl
    dsimp only [D]; rw [widthBasedDD_def, DecisionDiagram.solutionSet_reduce, hVec,
      R.bitsToRealVec_mem_solutionSet_compileWidthMerged_one_two_iff _ (fun _ _ ↦ rfl) _ hCard]
    rintro ⟨_, hb1⟩
    change true ∈ R.feasibleActions 1 (maxStateMerge (R.rawNextStates 0 {0})) at hb1
    rw [hRaw, hMax, mem_feasibleActions_knapsackRecursiveFormulation_iff] at hb1
    simp only [g, Matrix.cons_val_one] at hb1; norm_num at hb1
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [g], hFeas, hNotMem,
    fun hRelax ↦ hNotMem (DecisionDiagram.isRelaxedFor_iff.mp hRelax hFeas)⟩

end ApproximateDecisionDiagrams

/-! ### 2. Primal bounds via restricted decision diagrams (`\label{model:inner_approx}`) -/

section PrimalBounds

private lemma isUnitIntervalVec_of_mem_flowProjection {n : ℕ} {D : DecisionDiagram.{u} n}
    {y : Fin n → ℝ} (hy : y ∈ D.flowProjection) : IsUnitIntervalVec y :=
  convexHull_min (fun _ hz ↦ D.isUnitIntervalVec_of_mem_solutionSet hz)
    (convex_setOf_isUnitIntervalVec (Fin n)) (D.flowProjection_eq_convexHull_solutionSet ▸ hy)

private lemma neg_sum_abs_le_dotProduct_of_isUnitIntervalVec {ι : Type*} [Fintype ι]
    (a v : ι → ℝ) (hv : IsUnitIntervalVec v) : -∑ i : ι, |a i| ≤ a ⬝ᵥ v := by
  rw [dotProduct, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs : |a i * v i| ≤ |a i| := by
    rw [abs_mul, abs_of_nonneg (hv i).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hv i).2
  linarith [neg_abs_le (a i * v i)]

private lemma bddBelow_dual_objSet {m s : Type*} {n : ℕ} [Fintype m] [Fintype s]
    {c : m → ℝ} {d : s → ℝ} {T : Matrix s (Fin n) ℝ}
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) {Z : Set ℝ}
    (hZ : ∀ z ∈ Z, ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
      IsUnitIntervalVec x ∧ IsUnitIntervalVec y ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧
        c ⬝ᵥ x + d ⬝ᵥ lam = z) : BddBelow Z := by
  rcases hΞ_ne with ⟨ξ₀, hξ₀⟩
  refine ⟨(-∑ j : m, |c j|) + (-∑ i : Fin n, |ξ₀ i|), fun z hz ↦ ?_⟩
  rcases hZ z hz with ⟨x, y, lam, hx, hy, hlam_nn, hlam_eq, rfl⟩
  have hcx := neg_sum_abs_le_dotProduct_of_isUnitIntervalVec c x hx
  have hξy := neg_sum_abs_le_dotProduct_of_isUnitIntervalVec ξ₀ y hy
  have hweak := Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg
    ⟨lam, hlam_nn, hlam_eq, le_rfl⟩ ξ₀ hξ₀
  rw [dotProduct_comm y ξ₀, dotProduct_comm lam d] at hweak; linarith

section InnerDefs
variable {m s : Type*} {n : ℕ} [Fintype s] (c : m → ℝ) (d : s → ℝ)
  (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ) (Din : DecisionDiagram.{u} n)
  (U₁ U₂ U₃ : Set (Fin n × m))
/-- Feasibility predicate for the inner-approximation MILP (`\label{model:inner_approx}`). -/
def InnerApproxFeasible (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ) : Prop :=
  x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ y ∈ Din.flowProjection ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x
lemma innerApproxFeasible_def (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ) :
    InnerApproxFeasible X T Din U₁ U₂ U₃ x y lam = (x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧
      y ∈ Din.flowProjection ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)
/-- Objective value set of `InnerApproxFeasible` (`\label{model:inner_approx}`). -/
def innerApproxObjSet [Fintype m] : Set ℝ :=
  {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
    InnerApproxFeasible X T Din U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z}
lemma innerApproxObjSet_def [Fintype m] : innerApproxObjSet c d X T Din U₁ U₂ U₃ =
    {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
      InnerApproxFeasible X T Din U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z} := (rfl)
/-- Optimal value `sInf (innerApproxObjSet c d X T Din U₁ U₂ U₃)` (`\label{model:inner_approx}`). -/
noncomputable def innerApproxOptVal [Fintype m] : ℝ := sInf (innerApproxObjSet c d X T Din U₁ U₂ U₃)
lemma innerApproxOptVal_def [Fintype m] :
    innerApproxOptVal c d X T Din U₁ U₂ U₃ = sInf (innerApproxObjSet c d X T Din U₁ U₂ U₃) := (rfl)
@[simp, grind =] lemma innerApproxOptVal_apply [Fintype m] :
    innerApproxOptVal c d X T Din U₁ U₂ U₃ = sInf (innerApproxObjSet c d X T Din U₁ U₂ U₃) := (rfl)
end InnerDefs

section InnerTheorems
variable {m s : Type*} {n : ℕ} [Fintype s] {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
  {Din : DecisionDiagram.{u} n} {Y : Set (Fin n → ℝ)} {U₁ U₂ U₃ : Set (Fin n × m)}
@[simp, grind =] lemma innerApproxFeasible_iff {x : m → ℝ} {y : Fin n → ℝ} {lam : s → ℝ} :
    InnerApproxFeasible X T Din U₁ U₂ U₃ x y lam ↔ x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧
      y ∈ Din.flowProjection ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x := Iff.rfl
@[simp, grind =] lemma mem_innerApproxObjSet_iff [Fintype m] {c : m → ℝ} {d : s → ℝ} {z : ℝ} :
    z ∈ innerApproxObjSet c d X T Din U₁ U₂ U₃ ↔ ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
      InnerApproxFeasible X T Din U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z := Iff.rfl
/-- Primal first-stage feasibility (`\label{model:inner_approx}`): if `Din` is restricted for
`Y ⊆ {0, 1}^n` and linked coordinates of `x` are binary, `Y ∩ S(x)` is nonempty. -/
theorem innerApprox_firstStage_feasible {x : m → ℝ} {y : Fin n → ℝ} {lam : s → ℝ}
    (hRestr : Din.IsRestrictedFor Y) (hY : Y ⊆ {y | IsBinaryVec y})
    (hx_link : ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2))
    (hFeas : InnerApproxFeasible X T Din U₁ U₂ U₃ x y lam) :
    x ∈ X ∧ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty := by
  rcases innerApproxFeasible_iff.mp hFeas with ⟨hx, _, _, hy_flow, hy_link⟩
  have hy_convYS : y ∈ convexHull ℝ (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) := by
    rw [convexHull_inter_selectiveLinkingSet_of_linked_binary U₁ U₂ U₃ hY hx_link]
    exact ⟨Din.flowProjection_subset_convexHull_of_isRestrictedFor hRestr hy_flow, hy_link⟩
  exact ⟨hx, (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨y, hy_convYS⟩⟩
/-- When `Matrix.matrixPolyhedron T d` is nonempty and `X ⊆ {0, 1}^m`, `innerApproxObjSet` is
bounded below via weak LP duality. -/
theorem bddBelow_innerApproxObjSet [Fintype m] (c : m → ℝ) (d : s → ℝ)
    (Din : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) (hX : X ⊆ {x | IsBinaryVec x}) :
    BddBelow (innerApproxObjSet c d X T Din U₁ U₂ U₃) :=
  bddBelow_dual_objSet hΞ_ne fun _ ⟨x, y, lam, ⟨hx, hlam_nn, hlam_eq, hy_flow, _⟩, hz⟩ ↦
    ⟨x, y, lam, (hX hx).isUnitIntervalVec, isUnitIntervalVec_of_mem_flowProjection hy_flow,
      hlam_nn, hlam_eq, hz⟩
/-- Pointwise primal upper bound (`\label{model:inner_approx}`): `arboWorstCaseVal ≤ cᵀx + dᵀλ`. -/
theorem arboWorstCaseVal_le_of_innerApproxFeasible [Fintype m] (c : m → ℝ) (d : s → ℝ)
    {x : m → ℝ} {y : Fin n → ℝ} {lam : s → ℝ} (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hRestr : Din.IsRestrictedFor Y) (hY : Y ⊆ {y | IsBinaryVec y})
    (hx_link : ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2))
    (hFeas : InnerApproxFeasible X T Din U₁ U₂ U₃ x y lam) :
    arboWorstCaseVal c x (Matrix.matrixPolyhedron T d) (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) ≤
      c ⬝ᵥ x + d ⬝ᵥ lam := by
  let F := Y ∩ selectiveLinkingSet U₁ U₂ U₃ x
  have hF_ne : F.Nonempty := (innerApprox_firstStage_feasible hRestr hY hx_link hFeas).2
  have hF_fin : F.Finite := ((finite_setOf_isBinaryVec (Fin n)).subset hY).subset
    Set.inter_subset_left
  rcases innerApproxFeasible_iff.mp hFeas with ⟨_, hlam_nn, hlam_eq, hy_flow, hy_link⟩
  have hy_convF : y ∈ convexHull ℝ F := by
    rw [convexHull_inter_selectiveLinkingSet_of_linked_binary U₁ U₂ U₃ hY hx_link]
    exact ⟨Din.flowProjection_subset_convexHull_of_isRestrictedFor hRestr hy_flow, hy_link⟩
  rw [arboWorstCaseVal_def]; refine csSup_le (hΞ_ne.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  have hcont : Continuous (fun z : Fin n → ℝ ↦ ξ ⬝ᵥ z) := by
    change Continuous fun z : Fin n → ℝ ↦ ∑ i : Fin n, ξ i * z i; fun_prop
  have hrec_le : arboRecourseVal ξ F ≤ ξ ⬝ᵥ y := by
    rw [← arboRecourseVal_convexHull_eq ξ hF_fin hF_ne, arboRecourseVal_def]
    exact csInf_le ((hF_fin.isCompact_convexHull ℝ).image hcont).bddBelow ⟨y, hy_convF, rfl⟩
  have hweak := Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg
    ⟨lam, hlam_nn, hlam_eq, le_rfl⟩ ξ hξ
  rw [dotProduct_comm y ξ, dotProduct_comm lam d] at hweak; linarith
/-- Optimal-value primal upper bound (`\label{model:inner_approx}`): `arboOptVal ≤
innerApproxOptVal`. -/
theorem arboOptVal_le_innerApproxOptVal [Fintype m] (c : m → ℝ) (d : s → ℝ)
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty) (hRestr : Din.IsRestrictedFor Y)
    (hX : X ⊆ {x | IsBinaryVec x}) (hY : Y ⊆ {y | IsBinaryVec y})
    (hInner_ne : (innerApproxObjSet c d X T Din U₁ U₂ U₃).Nonempty) :
    arboOptVal c X (Matrix.matrixPolyhedron T d) Y (selectiveLinkingSet U₁ U₂ U₃) ≤
      innerApproxOptVal c d X T Din U₁ U₂ U₃ := by
  rw [innerApproxOptVal_def]
  have hFeasFin : {x ∈ X | (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty}.Finite :=
    ((finite_setOf_isBinaryVec m).subset hX).subset fun _ hx ↦ hx.1
  refine le_csInf hInner_ne fun z hz ↦ ?_
  rcases mem_innerApproxObjSet_iff.mp hz with ⟨x, y, lam, hFeas, rfl⟩
  have hx_bin : ∀ p ∈ U₁ ∪ U₂ ∪ U₃, IsBinary (x p.2) :=
    fun p _ ↦ hX (innerApproxFeasible_iff.mp hFeas).1 p.2
  have hopt_le : arboOptVal c X (Matrix.matrixPolyhedron T d) Y (selectiveLinkingSet U₁ U₂ U₃) ≤
      arboWorstCaseVal c x (Matrix.matrixPolyhedron T d) (Y ∩ selectiveLinkingSet U₁ U₂ U₃ x) := by
    rw [arboOptVal_def]; exact csInf_le (hFeasFin.image _).bddBelow
      ⟨x, innerApprox_firstStage_feasible hRestr hY hx_bin hFeas, rfl⟩
  exact hopt_le.trans (arboWorstCaseVal_le_of_innerApproxFeasible c d hΞ_ne hRestr hY hx_bin hFeas)
end InnerTheorems
end PrimalBounds

/-! ### 3. Dual bounds & constraint decoupling (`\label{model:outer_approx}`,
    `\label{propn:constraint_decoupling}`, `\label{model:multi-network}`) -/

section DualBounds
private lemma generalOuterApprox_sandwich {m s J : Type*} {n : ℕ} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {G : Matrix J (Fin n) ℝ} {h : J → ℝ} {R_outer : Set (Fin n → ℝ)} {U₁ U₂ U₃ : Set (Fin n × m)}
    (hConvSub : convexHull ℝ (binaryConstraintSet G h) ⊆ R_outer)
    (hSubRel : R_outer ⊆ continuousRelaxation G h) (hX : X ⊆ {x | IsBinaryVec x})
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d))
    (hfeas : ∃ x ∈ X, (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty) :
    let Z_outer : Set ℝ := {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
      x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ y ∈ R_outer ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x ∧
        c ⬝ᵥ x + d ⬝ᵥ lam = z}
    compactMIPOptVal c d X T G h U₁ U₂ U₃ ≤ sInf Z_outer ∧
      sInf Z_outer ≤ arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
        (selectiveLinkingSet U₁ U₂ U₃) := by
  intro Z_outer; let Ξ := Matrix.matrixPolyhedron T d; let Y := binaryConstraintSet G h
  have hY_bin : Y ⊆ {y | IsBinaryVec y} := fun _ hy ↦ (mem_binaryConstraintSet_iff.mp hy).1
  have hSubMIP : Z_outer ⊆ compactMIPObjSet c d X T G h U₁ U₂ U₃ := by
    rintro z ⟨x, y, lam, hx, hlam_nn, hlam_eq, hy_R, hy_S, rfl⟩
    rcases mem_continuousRelaxation_iff.mp (hSubRel hy_R) with ⟨hy_box, hy_G⟩
    exact mem_compactMIPObjSet_iff.mpr
      ⟨x, y, lam, compactMIPFeasible_iff.mpr ⟨hx, hy_box, hlam_nn, hlam_eq, hy_G, hy_S⟩, rfl⟩
  have hBddMIP : BddBelow (compactMIPObjSet c d X T G h U₁ U₂ U₃) :=
    bddBelow_dual_objSet hΞ_ne fun _ hz ↦ by
      rcases mem_compactMIPObjSet_iff.mp hz with ⟨x, y, lam, hF, rfl⟩
      rcases compactMIPFeasible_iff.mp hF with ⟨hx, hy_box, hlam_nn, hlam_eq, _, _⟩
      exact ⟨x, y, lam, (hX hx).isUnitIntervalVec, hy_box, hlam_nn, hlam_eq, rfl⟩
  have hSimp_ne : (monoSimpObjSet c X Ξ Y U₁ U₂ U₃).Nonempty := by
    rcases hfeas with ⟨x₀, hx₀, y₀, hy₀Y, hy₀S⟩
    have hcont : Continuous (fun ξ : Fin n → ℝ ↦ ξ ⬝ᵥ y₀) := by
      change Continuous fun ξ : Fin n → ℝ ↦ ∑ i : Fin n, ξ i * y₀ i; fun_prop
    rcases (hΞ_comp.image hcont).bddAbove with ⟨v₀, hv₀⟩
    exact ⟨c ⬝ᵥ x₀ + v₀, mem_monoSimpObjSet_iff.mpr ⟨v₀, x₀, y₀, monoSimpFeasible_iff.mpr
      ⟨hx₀, fun ξ hξ ↦ hv₀ ⟨ξ, hξ, rfl⟩, subset_convexHull ℝ Y hy₀Y, hy₀S⟩, rfl⟩⟩
  have hDom : ∀ z ∈ monoSimpObjSet c X Ξ Y U₁ U₂ U₃, ∃ w ∈ Z_outer, w ≤ z := by
    intro z hz; rcases mem_monoSimpObjSet_iff.mp hz with ⟨v, x, y, hF, rfl⟩
    rcases monoSimpFeasible_iff.mp hF with ⟨hx, hrob, hy_conv, hy_S⟩
    rcases (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hΞ_ne y v).mp
      (fun ξ hξ ↦ dotProduct_comm y ξ ▸ hrob ξ hξ) with ⟨lam, hlam_nn, hlam_eq, hlam_le⟩
    refine ⟨c ⬝ᵥ x + d ⬝ᵥ lam, ⟨x, y, lam, hx, hlam_nn, hlam_eq, hConvSub hy_conv, hy_S, rfl⟩, ?_⟩
    rw [dotProduct_comm lam d] at hlam_le; linarith
  have hZ_ne : Z_outer.Nonempty :=
    let ⟨z₀, hz₀⟩ := hSimp_ne; let ⟨w₀, hw₀, _⟩ := hDom z₀ hz₀; ⟨w₀, hw₀⟩
  refine ⟨compactMIPOptVal_def c d X T G h U₁ U₂ U₃ ▸ csInf_le_csInf hBddMIP hZ_ne hSubMIP, ?_⟩
  rw [arboOptVal_eq_mono1OptVal c hX hY_bin hΞ_ne hΞ_comp hfeas,
    mono1OptVal_eq_monoSimpOptVal c hΞ_ne (Matrix.convex_matrixPolyhedron T d) hX hY_bin,
    monoSimpOptVal_def]
  exact le_csInf hSimp_ne fun z hz ↦
    let ⟨w, hw, hwz⟩ := hDom z hz; (csInf_le (hBddMIP.mono hSubMIP) hw).trans hwz

section OuterDefs
variable {m s J : Type*} {n : ℕ} [Fintype s] (c : m → ℝ) (d : s → ℝ)
  (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ) (G : Matrix J (Fin n) ℝ) (h : J → ℝ)
  (Dout : DecisionDiagram.{u} n) (U₁ U₂ U₃ : Set (Fin n × m))
/-- Feasibility predicate for the outer-approximation MILP (`\label{model:outer_approx}`). -/
def OuterApproxFeasible (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ) : Prop :=
  x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ y ∈ Dout.flowProjection ∧
    y ∈ continuousRelaxation G h ∧ y ∈ selectiveLinkingSet U₁ U₂ U₃ x
lemma outerApproxFeasible_def (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ) :
    OuterApproxFeasible X T G h Dout U₁ U₂ U₃ x y lam = (x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧
      y ∈ Dout.flowProjection ∧ y ∈ continuousRelaxation G h ∧
      y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)
/-- Objective value set of `OuterApproxFeasible` (`\label{model:outer_approx}`). -/
def outerApproxObjSet [Fintype m] : Set ℝ :=
  {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
    OuterApproxFeasible X T G h Dout U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z}
lemma outerApproxObjSet_def [Fintype m] : outerApproxObjSet c d X T G h Dout U₁ U₂ U₃ =
    {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
      OuterApproxFeasible X T G h Dout U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z} := (rfl)
/-- Optimal value `sInf (outerApproxObjSet ...)` (`\label{model:outer_approx}`). -/
noncomputable def outerApproxOptVal [Fintype m] : ℝ :=
  sInf (outerApproxObjSet c d X T G h Dout U₁ U₂ U₃)
lemma outerApproxOptVal_def [Fintype m] : outerApproxOptVal c d X T G h Dout U₁ U₂ U₃ =
    sInf (outerApproxObjSet c d X T G h Dout U₁ U₂ U₃) := (rfl)
@[simp, grind =] lemma outerApproxOptVal_apply [Fintype m] :
    outerApproxOptVal c d X T G h Dout U₁ U₂ U₃ =
      sInf (outerApproxObjSet c d X T G h Dout U₁ U₂ U₃) := (rfl)
end OuterDefs

section OuterTheorems
variable {m s J : Type*} {n : ℕ} [Fintype s] {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
  {G : Matrix J (Fin n) ℝ} {h : J → ℝ} {Dout : DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)}
@[simp, grind =] lemma outerApproxFeasible_iff {x : m → ℝ} {y : Fin n → ℝ} {lam : s → ℝ} :
    OuterApproxFeasible X T G h Dout U₁ U₂ U₃ x y lam ↔ x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧
      y ∈ Dout.flowProjection ∧ y ∈ continuousRelaxation G h ∧
      y ∈ selectiveLinkingSet U₁ U₂ U₃ x := Iff.rfl
@[simp, grind =] lemma mem_outerApproxObjSet_iff [Fintype m] {c : m → ℝ} {d : s → ℝ} {z : ℝ} :
    z ∈ outerApproxObjSet c d X T G h Dout U₁ U₂ U₃ ↔
      ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
        OuterApproxFeasible X T G h Dout U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z := Iff.rfl

section OuterSandwich
variable [Fintype m] (c : m → ℝ) (d : s → ℝ)
  (hRelax : Dout.IsRelaxedFor (binaryConstraintSet G h)) (hX : X ⊆ {x | IsBinaryVec x})
  (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
  (hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d))
  (hfeas : ∃ x ∈ X, (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty)
include hRelax hX hΞ_ne hΞ_comp hfeas
private lemma outerApprox_sandwich_aux :
    compactMIPOptVal c d X T G h U₁ U₂ U₃ ≤ outerApproxOptVal c d X T G h Dout U₁ U₂ U₃ ∧
      outerApproxOptVal c d X T G h Dout U₁ U₂ U₃ ≤
        arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
          (selectiveLinkingSet U₁ U₂ U₃) := by
  have hConvSub := Set.subset_inter (Dout.convexHull_subset_flowProjection_of_isRelaxedFor hRelax)
    (convexHull_binaryConstraintSet_subset_continuousRelaxation G h)
  have hEq : outerApproxObjSet c d X T G h Dout U₁ U₂ U₃ =
      {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ), x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧
        y ∈ Dout.flowProjection ∩ continuousRelaxation G h ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z} := by
    ext z; simp only [mem_outerApproxObjSet_iff, outerApproxFeasible_iff, Set.mem_inter_iff,
      Set.mem_ofPred_eq, and_assoc]
  rw [outerApproxOptVal_def, hEq]
  exact generalOuterApprox_sandwich c d hConvSub Set.inter_subset_right hX hΞ_ne hΞ_comp hfeas
/-- Single-network outer approximation dominates LP relaxation (`main.tex` line 545). -/
theorem compactMIPOptVal_le_outerApproxOptVal :
    compactMIPOptVal c d X T G h U₁ U₂ U₃ ≤ outerApproxOptVal c d X T G h Dout U₁ U₂ U₃ :=
  (outerApprox_sandwich_aux c d hRelax hX hΞ_ne hΞ_comp hfeas).1
/-- Dual lower-bound guarantee (`\label{model:outer_approx}`): `outerApproxOptVal ≤ arboOptVal`. -/
theorem outerApproxOptVal_le_arboOptVal :
    outerApproxOptVal c d X T G h Dout U₁ U₂ U₃ ≤
      arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
        (selectiveLinkingSet U₁ U₂ U₃) :=
  (outerApprox_sandwich_aux c d hRelax hX hΞ_ne hΞ_comp hfeas).2
end OuterSandwich
end OuterTheorems

/-- Strict polyhedral incomparability (`main.tex` line 545): `continuousRelaxation G h` and
`Dout.flowProjection` can be mutually incomparable, strictly contain their intersection, and
intersect in `convexHull ℝ (binaryConstraintSet G h)`. -/
theorem exists_rel_and_outer_flowProjection_incomparable :
    ∃ (G : Matrix (Fin 3) (Fin 2) ℝ) (h : Fin 3 → ℝ) (Dout : DecisionDiagram.{u} 2),
      Dout.IsRelaxedFor (binaryConstraintSet G h) ∧
        ¬ (continuousRelaxation G h ⊆ Dout.flowProjection) ∧
        ¬ (Dout.flowProjection ⊆ continuousRelaxation G h) ∧
        continuousRelaxation G h ∩ Dout.flowProjection ⊂ continuousRelaxation G h ∧
        continuousRelaxation G h ∩ Dout.flowProjection ⊂ Dout.flowProjection ∧
        convexHull ℝ (binaryConstraintSet G h) =
          continuousRelaxation G h ∩ Dout.flowProjection := by
  have hBin : binaryConstraintSet DecisionDiagram.incompMatrix DecisionDiagram.incompRhs =
      DecisionDiagram.incompBinarySet := by
    rw [binaryConstraintSet_def, DecisionDiagram.incompBinarySet_def]
  have hRel : continuousRelaxation DecisionDiagram.incompMatrix DecisionDiagram.incompRhs =
      DecisionDiagram.incompLPRelaxSet := by
    rw [continuousRelaxation_def, DecisionDiagram.incompLPRelaxSet_def]
  refine ⟨DecisionDiagram.incompMatrix, DecisionDiagram.incompRhs,
    DecisionDiagram.incompRelaxedBDD.{u}, ?_⟩; rw [hBin, hRel]
  refine ⟨DecisionDiagram.isRelaxedFor_incompRelaxedBDD,
    DecisionDiagram.not_incompLPRelaxSet_subset_flowProjection,
    DecisionDiagram.not_flowProjection_subset_incompLPRelaxSet,
    ⟨Set.inter_subset_left, fun hS ↦ DecisionDiagram.not_incompLPRelaxSet_subset_flowProjection
      (hS.trans Set.inter_subset_right)⟩,
    ⟨Set.inter_subset_right, fun hS ↦ DecisionDiagram.not_flowProjection_subset_incompLPRelaxSet
      (hS.trans Set.inter_subset_left)⟩, ?_⟩
  rw [← hBin, ← hRel]
  refine Set.Subset.antisymm
    (Set.subset_inter (convexHull_binaryConstraintSet_subset_continuousRelaxation _ _)
      (DecisionDiagram.incompRelaxedBDD.{u}.convexHull_subset_flowProjection_of_isRelaxedFor
        (hBin.symm ▸ DecisionDiagram.isRelaxedFor_incompRelaxedBDD))) fun y ⟨hyRel, hyFlow⟩ ↦ ?_
  rcases DecisionDiagram.mem_flowProjection_iff.mp hyFlow with ⟨z, _, _, hyEq⟩
  have hEmpty : (DecisionDiagram.incompRelaxedBDD.{u}).oneArcs 1 = ∅ := Finset.ext fun e ↦
    DecisionDiagram.mem_oneArcs_iff.trans (iff_of_false Bool.false_ne_true (Finset.notMem_empty e))
  have hy1 : y 1 = 0 := by simpa [hEmpty] using hyEq 1
  rcases mem_continuousRelaxation_iff.mp hyRel with ⟨_, hIneq⟩
  have h1 := hIneq 1; have h2 := hIneq 2
  simp only [DecisionDiagram.incompRhs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, Fin.val_two, DecisionDiagram.incompMatrix_apply, hy1] at h1 h2
  norm_num at h1 h2; have hy0 : y 0 = 0 := by linarith
  have hyZero : y = 0 := by funext i; fin_cases i <;> [exact hy0; exact hy1]
  rw [hyZero]; refine subset_convexHull ℝ _ (mem_binaryConstraintSet_iff.mpr ⟨isBinaryVec_zero, ?_⟩)
  intro r; fin_cases r <;> simp [DecisionDiagram.incompRhs_apply, Matrix.mulVec, dotProduct]

section MultiDefs
variable {m s J κ₁ κ₂ : Type*} {n : ℕ} [Fintype s] (c : m → ℝ) (d : s → ℝ)
  (X : Set (m → ℝ)) (T : Matrix s (Fin n) ℝ) (G : Matrix J (Fin n) ℝ) (h : J → ℝ)
  (D_exact : κ₁ → DecisionDiagram.{u} n) (D_outer : κ₂ → DecisionDiagram.{u} n)
  (U₁ U₂ U₃ : Set (Fin n × m))
/-- Binary feasible set on row subset `J_sub : Set J` (`\label{propn:constraint_decoupling}`). -/
def binarySubconstraintSet (J_sub : Set J) : Set (Fin n → ℝ) :=
  {y | IsBinaryVec y ∧ ∀ j ∈ J_sub, h j ≤ (G *ᵥ y) j}
lemma binarySubconstraintSet_def (J_sub : Set J) :
    binarySubconstraintSet G h J_sub = {y | IsBinaryVec y ∧ ∀ j ∈ J_sub, h j ≤ (G *ᵥ y) j} := (rfl)
/-- Multi-network outer-approximation recourse set (`\label{model:multi-network}`). -/
def multiNetworkRecourseSet : Set (Fin n → ℝ) :=
  continuousRelaxation G h ∩ (⋂ i : κ₁, (D_exact i).flowProjection) ∩
    (⋂ r : κ₂, (D_outer r).flowProjection)
lemma multiNetworkRecourseSet_def : multiNetworkRecourseSet G h D_exact D_outer =
    continuousRelaxation G h ∩ (⋂ i : κ₁, (D_exact i).flowProjection) ∩
      (⋂ r : κ₂, (D_outer r).flowProjection) := (rfl)
/-- Feasibility predicate for the multi-network flow MILP (`\label{model:multi-network}`). -/
def MultiNetworkFeasible (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ) : Prop :=
  x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ (∀ i : κ₁, y ∈ (D_exact i).flowProjection) ∧
    (∀ r : κ₂, y ∈ (D_outer r).flowProjection) ∧ y ∈ continuousRelaxation G h ∧
    y ∈ selectiveLinkingSet U₁ U₂ U₃ x
lemma multiNetworkFeasible_def (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ) :
    MultiNetworkFeasible X T G h D_exact D_outer U₁ U₂ U₃ x y lam =
      (x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ (∀ i : κ₁, y ∈ (D_exact i).flowProjection) ∧
        (∀ r : κ₂, y ∈ (D_outer r).flowProjection) ∧ y ∈ continuousRelaxation G h ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x) := (rfl)
/-- Objective value set of `MultiNetworkFeasible` (`\label{model:multi-network}`). -/
def multiNetworkObjSet [Fintype m] : Set ℝ :=
  {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
    MultiNetworkFeasible X T G h D_exact D_outer U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z}
lemma multiNetworkObjSet_def [Fintype m] :
    multiNetworkObjSet c d X T G h D_exact D_outer U₁ U₂ U₃ =
      {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
        MultiNetworkFeasible X T G h D_exact D_outer U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z} :=
  (rfl)
/-- Optimal value `sInf (multiNetworkObjSet ...)` (`\label{model:multi-network}`). -/
noncomputable def multiNetworkOptVal [Fintype m] : ℝ :=
  sInf (multiNetworkObjSet c d X T G h D_exact D_outer U₁ U₂ U₃)
lemma multiNetworkOptVal_def [Fintype m] :
    multiNetworkOptVal c d X T G h D_exact D_outer U₁ U₂ U₃ =
      sInf (multiNetworkObjSet c d X T G h D_exact D_outer U₁ U₂ U₃) := (rfl)
@[simp, grind =] lemma multiNetworkOptVal_apply [Fintype m] :
    multiNetworkOptVal c d X T G h D_exact D_outer U₁ U₂ U₃ =
      sInf (multiNetworkObjSet c d X T G h D_exact D_outer U₁ U₂ U₃) := (rfl)
end MultiDefs

section MultiTheorems
variable {m s J κ₁ κ₂ : Type*} {n : ℕ} {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
  {G : Matrix J (Fin n) ℝ} {h : J → ℝ} {D_exact : κ₁ → DecisionDiagram.{u} n}
  {D_outer : κ₂ → DecisionDiagram.{u} n} {U₁ U₂ U₃ : Set (Fin n × m)}
@[simp, grind =] lemma mem_binarySubconstraintSet_iff {J_sub : Set J} {y : Fin n → ℝ} :
    y ∈ binarySubconstraintSet G h J_sub ↔ IsBinaryVec y ∧ ∀ j ∈ J_sub, h j ≤ (G *ᵥ y) j := Iff.rfl
@[simp, grind =] lemma mem_multiNetworkRecourseSet_iff {y : Fin n → ℝ} :
    y ∈ multiNetworkRecourseSet G h D_exact D_outer ↔
      y ∈ continuousRelaxation G h ∧ (∀ i : κ₁, y ∈ (D_exact i).flowProjection) ∧
        (∀ r : κ₂, y ∈ (D_outer r).flowProjection) := by
  simp only [multiNetworkRecourseSet_def, Set.mem_inter_iff, Set.mem_iInter, and_assoc]
/-- Set-theoretic outer-approximation inclusion (`\label{propn:constraint_decoupling}`). -/
theorem convexHull_subset_multiNetworkRecourse (G : Matrix J (Fin n) ℝ) (h : J → ℝ)
    (J₁ : κ₁ → Set J) (J₂ : κ₂ → Set J)
    (hExact : ∀ i : κ₁, (D_exact i).IsExactFor (binarySubconstraintSet G h (J₁ i)))
    (hOuter : ∀ r : κ₂, (D_outer r).IsRelaxedFor (binarySubconstraintSet G h (J₂ r))) :
    convexHull ℝ (binaryConstraintSet G h) ⊆ multiNetworkRecourseSet G h D_exact D_outer := by
  have hSubSub : ∀ J_sub : Set J, binaryConstraintSet G h ⊆ binarySubconstraintSet G h J_sub :=
    fun _ _ hy ↦ ⟨(mem_binaryConstraintSet_iff.mp hy).1,
      fun j _ ↦ (mem_binaryConstraintSet_iff.mp hy).2 j⟩
  refine Set.subset_inter (Set.subset_inter
    (convexHull_binaryConstraintSet_subset_continuousRelaxation G h)
    (Set.subset_iInter fun i ↦ ?_)) (Set.subset_iInter fun r ↦ ?_)
  · exact (D_exact i).convexHull_subset_flowProjection_of_isRelaxedFor
      (DecisionDiagram.isRelaxedFor_iff.mpr
        ((hSubSub (J₁ i)).trans (DecisionDiagram.isRelaxedFor_iff.mp (hExact i).isRelaxedFor)))
  · exact (D_outer r).convexHull_subset_flowProjection_of_isRelaxedFor
      (DecisionDiagram.isRelaxedFor_iff.mpr
        ((hSubSub (J₂ r)).trans (DecisionDiagram.isRelaxedFor_iff.mp (hOuter r))))
@[simp, grind =] lemma multiNetworkFeasible_iff [Fintype s] {x : m → ℝ} {y : Fin n → ℝ}
    {lam : s → ℝ} : MultiNetworkFeasible X T G h D_exact D_outer U₁ U₂ U₃ x y lam ↔
      x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧ (∀ i : κ₁, y ∈ (D_exact i).flowProjection) ∧
        (∀ r : κ₂, y ∈ (D_outer r).flowProjection) ∧ y ∈ continuousRelaxation G h ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x := Iff.rfl
@[simp, grind =] lemma mem_multiNetworkObjSet_iff [Fintype m] [Fintype s] {c : m → ℝ} {d : s → ℝ}
    {z : ℝ} : z ∈ multiNetworkObjSet c d X T G h D_exact D_outer U₁ U₂ U₃ ↔
      ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ),
        MultiNetworkFeasible X T G h D_exact D_outer U₁ U₂ U₃ x y lam ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z :=
  Iff.rfl

section MultiSandwich
variable [Fintype m] [Fintype s] (c : m → ℝ) (d : s → ℝ) (J₁ : κ₁ → Set J) (J₂ : κ₂ → Set J)
  (hExact : ∀ i : κ₁, (D_exact i).IsExactFor (binarySubconstraintSet G h (J₁ i)))
  (hOuter : ∀ r : κ₂, (D_outer r).IsRelaxedFor (binarySubconstraintSet G h (J₂ r)))
  (hX : X ⊆ {x | IsBinaryVec x}) (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
  (hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d))
  (hfeas : ∃ x ∈ X, (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ U₂ U₃ x).Nonempty)
include J₁ J₂ hExact hOuter hX hΞ_ne hΞ_comp hfeas
private lemma multiNetwork_sandwich_aux :
    compactMIPOptVal c d X T G h U₁ U₂ U₃ ≤
        multiNetworkOptVal c d X T G h D_exact D_outer U₁ U₂ U₃ ∧
      multiNetworkOptVal c d X T G h D_exact D_outer U₁ U₂ U₃ ≤
        arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
          (selectiveLinkingSet U₁ U₂ U₃) := by
  have hEq : multiNetworkObjSet c d X T G h D_exact D_outer U₁ U₂ U₃ =
      {z | ∃ (x : m → ℝ) (y : Fin n → ℝ) (lam : s → ℝ), x ∈ X ∧ 0 ≤ lam ∧ Tᵀ *ᵥ lam = y ∧
        y ∈ multiNetworkRecourseSet G h D_exact D_outer ∧
        y ∈ selectiveLinkingSet U₁ U₂ U₃ x ∧ c ⬝ᵥ x + d ⬝ᵥ lam = z} := by
    ext z; simp only [mem_multiNetworkObjSet_iff, multiNetworkFeasible_iff,
      mem_multiNetworkRecourseSet_iff, Set.mem_ofPred_eq]
    exact exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ by tauto
  rw [multiNetworkOptVal_def, hEq]
  exact generalOuterApprox_sandwich c d
    (convexHull_subset_multiNetworkRecourse G h J₁ J₂ hExact hOuter)
    (Set.inter_subset_left.trans Set.inter_subset_left) hX hΞ_ne hΞ_comp hfeas
/-- Multi-network decoupling dominates LP relaxation (`\label{propn:constraint_decoupling}`). -/
theorem compactMIPOptVal_le_multiNetworkOptVal :
    compactMIPOptVal c d X T G h U₁ U₂ U₃ ≤
      multiNetworkOptVal c d X T G h D_exact D_outer U₁ U₂ U₃ :=
  (multiNetwork_sandwich_aux c d J₁ J₂ hExact hOuter hX hΞ_ne hΞ_comp hfeas).1
/-- Multi-network dual lower-bound guarantee (`\label{model:multi-network}`). -/
theorem multiNetworkOptVal_le_arboOptVal :
    multiNetworkOptVal c d X T G h D_exact D_outer U₁ U₂ U₃ ≤
      arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
        (selectiveLinkingSet U₁ U₂ U₃) :=
  (multiNetwork_sandwich_aux c d J₁ J₂ hExact hOuter hX hΞ_ne hΞ_comp hfeas).2
end MultiSandwich
end MultiTheorems

/-- First knapsack item-weight vector `![1, 1, 1, 0, 0]` (`main.tex` lines 575–581). -/
def twoKnapsackWeight1 : Fin 5 → ℝ := ![1, 1, 1, 0, 0]
lemma twoKnapsackWeight1_def : twoKnapsackWeight1 = ![1, 1, 1, 0, 0] := (rfl)
/-- Second knapsack item-weight vector `![1, 1, 2, 2, 3]` (`main.tex` lines 575–581). -/
def twoKnapsackWeight2 : Fin 5 → ℝ := ![1, 1, 2, 2, 3]
lemma twoKnapsackWeight2_def : twoKnapsackWeight2 = ![1, 1, 2, 2, 3] := (rfl)
/-- Negated row matrix `G : Matrix (Fin 2) (Fin 5) ℝ` for the two-knapsack set (`main.tex` L578). -/
def twoKnapsackMatrix : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of fun (r : Fin 2) (j : Fin 5) ↦
    if (r : ℕ) = 0 then -twoKnapsackWeight1 j else -twoKnapsackWeight2 j
lemma twoKnapsackMatrix_def : twoKnapsackMatrix = Matrix.of fun (r : Fin 2) (j : Fin 5) ↦
    if (r : ℕ) = 0 then -twoKnapsackWeight1 j else -twoKnapsackWeight2 j := (rfl)
@[simp, grind =] lemma twoKnapsackMatrix_apply (r : Fin 2) (j : Fin 5) :
    twoKnapsackMatrix r j =
      if (r : ℕ) = 0 then -twoKnapsackWeight1 j else -twoKnapsackWeight2 j := (rfl)
/-- Right-hand side vector `![-2, -4] : Fin 2 → ℝ` for `twoKnapsackMatrix` (`main.tex` line 578). -/
def twoKnapsackRhs : Fin 2 → ℝ := ![-2, -4]
lemma twoKnapsackRhs_def : twoKnapsackRhs = ![-2, -4] := (rfl)

/-- Explicit inequality characterization of `binaryConstraintSet twoKnapsackMatrix twoKnapsackRhs`
(`main.tex` line 578). -/
theorem mem_twoKnapsackSet_iff {y : Fin 5 → ℝ} :
    y ∈ binaryConstraintSet twoKnapsackMatrix twoKnapsackRhs ↔
      IsBinaryVec y ∧ y 0 + y 1 + y 2 ≤ 2 ∧ y 0 + y 1 + 2 * y 2 + 2 * y 3 + 3 * y 4 ≤ 4 := by
  rw [mem_binaryConstraintSet_iff]; refine and_congr_right fun _ ↦ ?_
  rw [Pi.le_def, Fin.forall_fin_two]
  simp only [twoKnapsackRhs_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec,
    dotProduct, Fin.sum_univ_five, twoKnapsackMatrix_apply, Fin.val_zero, Fin.val_one,
    twoKnapsackWeight1_def, twoKnapsackWeight2_def, Fin.isValue]; norm_num
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Pair of exact reduced single-knapsack decision diagrams (`main.tex` lines 575–581). -/
noncomputable def twoKnapsackExactBDD (i : Fin 2) : DecisionDiagram 5 :=
  if (i : ℕ) = 0 then (knapsackRecursiveFormulation twoKnapsackWeight1 2).toExactBDD.reduce
  else (knapsackRecursiveFormulation twoKnapsackWeight2 4).toExactBDD.reduce
lemma twoKnapsackExactBDD_def (i : Fin 2) : twoKnapsackExactBDD i =
    if (i : ℕ) = 0 then (knapsackRecursiveFormulation twoKnapsackWeight1 2).toExactBDD.reduce
    else (knapsackRecursiveFormulation twoKnapsackWeight2 4).toExactBDD.reduce := (rfl)
/-- Each `twoKnapsackExactBDD i` is exact for the `i`-th single-knapsack constraint (`main.tex`
line 580). -/
theorem isExactFor_twoKnapsackExactBDD (i : Fin 2) :
    (twoKnapsackExactBDD i).IsExactFor
      (binarySubconstraintSet twoKnapsackMatrix twoKnapsackRhs {i}) := by
  have hg1 : 0 ≤ twoKnapsackWeight1 := fun j ↦ by fin_cases j <;> norm_num [twoKnapsackWeight1_def]
  have hg2 : 0 ≤ twoKnapsackWeight2 := fun j ↦ by fin_cases j <;> norm_num [twoKnapsackWeight2_def]
  fin_cases i
  · change (twoKnapsackExactBDD 0).IsExactFor
      (binarySubconstraintSet twoKnapsackMatrix twoKnapsackRhs {0})
    simp only [twoKnapsackExactBDD_def, Fin.val_zero, ↓reduceIte, DecisionDiagram.isExactFor_iff,
      RecursiveFormulation.solutionSet_reduce_toExactBDD]
    rw [solutionSet_knapsackRecursiveFormulation hg1 (Or.inl (by omega))]
    ext y; simp only [Set.mem_ofPred_eq, mem_binarySubconstraintSet_iff, Set.mem_singleton_iff,
      forall_eq, twoKnapsackRhs_def, Matrix.cons_val_zero, Matrix.mulVec, dotProduct,
      twoKnapsackMatrix_apply, Fin.val_zero, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · change (twoKnapsackExactBDD 1).IsExactFor
      (binarySubconstraintSet twoKnapsackMatrix twoKnapsackRhs {1})
    simp only [twoKnapsackExactBDD_def, Fin.val_one, one_ne_zero, ↓reduceIte,
      DecisionDiagram.isExactFor_iff, RecursiveFormulation.solutionSet_reduce_toExactBDD]
    rw [solutionSet_knapsackRecursiveFormulation hg2 (Or.inl (by omega))]
    ext y; simp only [Set.mem_ofPred_eq, mem_binarySubconstraintSet_iff, Set.mem_singleton_iff,
      forall_eq, twoKnapsackRhs_def, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mulVec,
      dotProduct, twoKnapsackMatrix_apply, Fin.val_one, one_ne_zero, ↓reduceIte, neg_mul,
      Finset.sum_neg_distrib]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Decoupling `twoKnapsackMatrix` into `twoKnapsackExactBDD` yields a valid outer approximation. -/
theorem convexHull_twoKnapsack_subset_multiNetworkRecourse :
    convexHull ℝ (binaryConstraintSet twoKnapsackMatrix twoKnapsackRhs) ⊆
      multiNetworkRecourseSet twoKnapsackMatrix twoKnapsackRhs twoKnapsackExactBDD Empty.elim :=
  convexHull_subset_multiNetworkRecourse twoKnapsackMatrix twoKnapsackRhs (fun i ↦ {i}) Empty.elim
    isExactFor_twoKnapsackExactBDD fun r ↦ Empty.elim r
/-- Sandwich bound for the five-variable two-knapsack multi-network model (`main.tex` L575–581). -/
theorem twoKnapsack_multiNetworkOptVal_sandwich {m s : Type*} [Fintype m] [Fintype s]
    (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s (Fin 5) ℝ}
    {U₁ U₂ U₃ : Set (Fin 5 × m)} (hX : X ⊆ {x | IsBinaryVec x})
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d))
    (hfeas : ∃ x ∈ X, (binaryConstraintSet twoKnapsackMatrix twoKnapsackRhs ∩
      selectiveLinkingSet U₁ U₂ U₃ x).Nonempty) :
    compactMIPOptVal c d X T twoKnapsackMatrix twoKnapsackRhs U₁ U₂ U₃ ≤
        multiNetworkOptVal c d X T twoKnapsackMatrix twoKnapsackRhs twoKnapsackExactBDD
          Empty.elim U₁ U₂ U₃ ∧
      multiNetworkOptVal c d X T twoKnapsackMatrix twoKnapsackRhs twoKnapsackExactBDD
          Empty.elim U₁ U₂ U₃ ≤
        arboOptVal c X (Matrix.matrixPolyhedron T d)
          (binaryConstraintSet twoKnapsackMatrix twoKnapsackRhs) (selectiveLinkingSet U₁ U₂ U₃) :=
  ⟨compactMIPOptVal_le_multiNetworkOptVal c d (fun i ↦ {i}) Empty.elim
      isExactFor_twoKnapsackExactBDD (fun r ↦ Empty.elim r) hX hΞ_ne hΞ_comp hfeas,
    multiNetworkOptVal_le_arboOptVal c d (fun i ↦ {i}) Empty.elim
      isExactFor_twoKnapsackExactBDD (fun r ↦ Empty.elim r) hX hΞ_ne hΞ_comp hfeas⟩
end DualBounds

/-! ### 4. Solution evaluation oracle and optimality gap (`\label{subsec:evaluation_oracle}`,
    `\label{ECmodel:evaluation_oracle}`, `\label{eq:db_optgap}`) -/

section EvaluationOracle
section CutDefs
variable {m n : Type*} [Fintype m] [Fintype n] (c : m → ℝ) (x_hat : m → ℝ)
/-- True worst-case objective `z(x_hat)` of `x_hat` (`\label{ECmodel:evaluation_oracle}`). -/
noncomputable def evalTrueVal (Ξ F : Set (n → ℝ)) : ℝ := arboWorstCaseVal c x_hat Ξ F
lemma evalTrueVal_def (Ξ F : Set (n → ℝ)) :
    evalTrueVal c x_hat Ξ F = arboWorstCaseVal c x_hat Ξ F := (rfl)
@[simp, grind =] lemma evalTrueVal_apply (Ξ F : Set (n → ℝ)) :
    evalTrueVal c x_hat Ξ F = arboWorstCaseVal c x_hat Ξ F := (rfl)
/-- Epigraph feasibility for the evaluation master problem `MP(cuts)` (`main.tex` line 606). -/
def EvalMasterFeasible (Ξ : Set (n → ℝ)) (cuts : Finset (n → ℝ)) (v : ℝ) (ξ : n → ℝ) : Prop :=
  ξ ∈ Ξ ∧ ∀ y ∈ cuts, v ≤ c ⬝ᵥ x_hat + ξ ⬝ᵥ y
lemma evalMasterFeasible_def (Ξ : Set (n → ℝ)) (cuts : Finset (n → ℝ)) (v : ℝ) (ξ : n → ℝ) :
    EvalMasterFeasible c x_hat Ξ cuts v ξ = (ξ ∈ Ξ ∧ ∀ y ∈ cuts, v ≤ c ⬝ᵥ x_hat + ξ ⬝ᵥ y) := (rfl)
/-- Set of master objective values `v` attained by `EvalMasterFeasible` (`main.tex` line 606). -/
def evalMasterSet (Ξ : Set (n → ℝ)) (cuts : Finset (n → ℝ)) : Set ℝ :=
  {v | ∃ ξ : n → ℝ, EvalMasterFeasible c x_hat Ξ cuts v ξ}
lemma evalMasterSet_def (Ξ : Set (n → ℝ)) (cuts : Finset (n → ℝ)) :
    evalMasterSet c x_hat Ξ cuts = {v | ∃ ξ : n → ℝ, EvalMasterFeasible c x_hat Ξ cuts v ξ} := (rfl)
/-- Optimal value `sSup (evalMasterSet c x_hat Ξ cuts)` (`main.tex` line 606). -/
noncomputable def evalMasterVal (Ξ : Set (n → ℝ)) (cuts : Finset (n → ℝ)) : ℝ :=
  sSup (evalMasterSet c x_hat Ξ cuts)
lemma evalMasterVal_def (Ξ : Set (n → ℝ)) (cuts : Finset (n → ℝ)) :
    evalMasterVal c x_hat Ξ cuts = sSup (evalMasterSet c x_hat Ξ cuts) := (rfl)
@[simp, grind =] lemma evalMasterVal_apply (Ξ : Set (n → ℝ)) (cuts : Finset (n → ℝ)) :
    evalMasterVal c x_hat Ξ cuts = sSup (evalMasterSet c x_hat Ξ cuts) := (rfl)
/-- Optimal value `c ⬝ᵥ x_hat + arboRecourseVal ξ_hat F` of `SP(ξ_hat)` (`main.tex` line 612). -/
noncomputable def evalSubproblemVal (ξ_hat : n → ℝ) (F : Set (n → ℝ)) : ℝ :=
  c ⬝ᵥ x_hat + arboRecourseVal ξ_hat F
lemma evalSubproblemVal_def (ξ_hat : n → ℝ) (F : Set (n → ℝ)) :
    evalSubproblemVal c x_hat ξ_hat F = c ⬝ᵥ x_hat + arboRecourseVal ξ_hat F := (rfl)
@[simp, grind =] lemma evalSubproblemVal_apply (ξ_hat : n → ℝ) (F : Set (n → ℝ)) :
    evalSubproblemVal c x_hat ξ_hat F = c ⬝ᵥ x_hat + arboRecourseVal ξ_hat F := (rfl)
end CutDefs

section CutTheorems
variable {m n : Type*} [Fintype m] [Fintype n]
@[simp, grind =] lemma evalMasterFeasible_iff {c : m → ℝ} {x_hat : m → ℝ} {Ξ : Set (n → ℝ)}
    {cuts : Finset (n → ℝ)} {v : ℝ} {ξ : n → ℝ} :
    EvalMasterFeasible c x_hat Ξ cuts v ξ ↔ ξ ∈ Ξ ∧ ∀ y ∈ cuts, v ≤ c ⬝ᵥ x_hat + ξ ⬝ᵥ y := Iff.rfl
@[simp, grind =] lemma mem_evalMasterSet_iff {c : m → ℝ} {x_hat : m → ℝ} {Ξ : Set (n → ℝ)}
    {cuts : Finset (n → ℝ)} {v : ℝ} :
    v ∈ evalMasterSet c x_hat Ξ cuts ↔ ∃ ξ : n → ℝ, EvalMasterFeasible c x_hat Ξ cuts v ξ := Iff.rfl
private lemma exists_upper_bound_on_compact (c : m → ℝ) (x_hat : m → ℝ) {Ξ : Set (n → ℝ)}
    (hΞ_comp : IsCompact Ξ) (y₀ : n → ℝ) : ∃ M : ℝ, ∀ ξ ∈ Ξ, c ⬝ᵥ x_hat + ξ ⬝ᵥ y₀ ≤ M := by
  have hcont : Continuous (fun ξ : n → ℝ ↦ c ⬝ᵥ x_hat + ξ ⬝ᵥ y₀) := by
    refine continuous_const.add ?_; change Continuous fun ξ : n → ℝ ↦ ∑ i : n, ξ i * y₀ i; fun_prop
  rcases (hΞ_comp.image hcont).bddAbove with ⟨M, hM⟩
  exact ⟨M, fun ξ hξ ↦ hM ⟨ξ, hξ, rfl⟩⟩

section EvalBounds
variable (c : m → ℝ) (x_hat : m → ℝ) {Ξ Y : Set (n → ℝ)} {S : (m → ℝ) → Set (n → ℝ)}
/-- Subproblem lower bound (`\label{subsec:evaluation_oracle}`). -/
theorem evalSubproblemVal_le_evalTrueVal {ξ_hat : n → ℝ} (hY : Y ⊆ {y | IsBinaryVec y})
    (hΞ_comp : IsCompact Ξ) (hF_ne : (Y ∩ S x_hat).Nonempty) (hξ : ξ_hat ∈ Ξ) :
    evalSubproblemVal c x_hat ξ_hat (Y ∩ S x_hat) ≤ evalTrueVal c x_hat Ξ (Y ∩ S x_hat) := by
  have hF_fin : (Y ∩ S x_hat).Finite :=
    ((finite_setOf_isBinaryVec n).subset hY).subset Set.inter_subset_left
  rcases hF_ne with ⟨y₀, hy₀⟩
  rcases exists_upper_bound_on_compact c x_hat hΞ_comp y₀ with ⟨M, hM⟩
  have hBdd : BddAbove ((fun ξ ↦ c ⬝ᵥ x_hat + arboRecourseVal ξ (Y ∩ S x_hat)) '' Ξ) := by
    refine ⟨M, ?_⟩; rintro _ ⟨ξ, hξ', rfl⟩
    have hrec : arboRecourseVal ξ (Y ∩ S x_hat) ≤ ξ ⬝ᵥ y₀ := by
      rw [arboRecourseVal_def]; exact csInf_le (hF_fin.image _).bddBelow ⟨y₀, hy₀, rfl⟩
    linarith [hM ξ hξ']
  rw [evalSubproblemVal_def, evalTrueVal_def, arboWorstCaseVal_def]
  exact le_csSup hBdd ⟨ξ_hat, hξ, rfl⟩
/-- Master upper bound (`\label{subsec:evaluation_oracle}`): `evalTrueVal ≤ evalMasterVal`. -/
theorem evalTrueVal_le_evalMasterVal {cuts : Finset (n → ℝ)} (hY : Y ⊆ {y | IsBinaryVec y})
    (hΞ_ne : Ξ.Nonempty) (hΞ_comp : IsCompact Ξ) (hcuts_sub : (cuts : Set (n → ℝ)) ⊆ Y ∩ S x_hat)
    (hcuts_ne : cuts.Nonempty) :
    evalTrueVal c x_hat Ξ (Y ∩ S x_hat) ≤ evalMasterVal c x_hat Ξ cuts := by
  have hF_fin : (Y ∩ S x_hat).Finite :=
    ((finite_setOf_isBinaryVec n).subset hY).subset Set.inter_subset_left
  rcases hcuts_ne with ⟨y₀, hy₀⟩
  rcases exists_upper_bound_on_compact c x_hat hΞ_comp y₀ with ⟨M, hM⟩
  have hBdd : BddAbove (evalMasterSet c x_hat Ξ cuts) :=
    ⟨M, fun _ ⟨ξ, hξ, hle⟩ ↦ (hle y₀ hy₀).trans (hM ξ hξ)⟩
  rw [evalTrueVal_def, arboWorstCaseVal_def, evalMasterVal_def]; refine csSup_le (hΞ_ne.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  refine le_csSup hBdd
    (mem_evalMasterSet_iff.mpr ⟨ξ, evalMasterFeasible_iff.mpr ⟨hξ, fun y hy ↦ ?_⟩⟩)
  have hrec_le : arboRecourseVal ξ (Y ∩ S x_hat) ≤ ξ ⬝ᵥ y := by
    rw [arboRecourseVal_def]; exact csInf_le (hF_fin.image _).bddBelow ⟨y, hcuts_sub hy, rfl⟩
  linarith
/-- Iteration sandwich bracket (`\label{subsec:evaluation_oracle}`). -/
theorem eval_sandwich_bounds {cuts : Finset (n → ℝ)} {ξ_hat : n → ℝ}
    (hY : Y ⊆ {y | IsBinaryVec y}) (hΞ_comp : IsCompact Ξ)
    (hcuts_sub : (cuts : Set (n → ℝ)) ⊆ Y ∩ S x_hat) (hcuts_ne : cuts.Nonempty) (hξ : ξ_hat ∈ Ξ) :
    evalSubproblemVal c x_hat ξ_hat (Y ∩ S x_hat) ≤ evalTrueVal c x_hat Ξ (Y ∩ S x_hat) ∧
      evalTrueVal c x_hat Ξ (Y ∩ S x_hat) ≤ evalMasterVal c x_hat Ξ cuts :=
  let ⟨y₀, hy₀⟩ := hcuts_ne
  ⟨evalSubproblemVal_le_evalTrueVal c x_hat hY hΞ_comp ⟨y₀, hcuts_sub hy₀⟩ hξ,
    evalTrueVal_le_evalMasterVal c x_hat hY ⟨ξ_hat, hξ⟩ hΞ_comp hcuts_sub ⟨y₀, hy₀⟩⟩
/-- Exact stopping criterion (`main.tex` L615): `v_k ≤ cᵀ x_hat + ξ_kᵀ y_k` yields `evalTrueVal`. -/
theorem eval_stopping_eq {cuts : Finset (n → ℝ)} {v_k : ℝ} {ξ_k y_k : n → ℝ}
    (hY : Y ⊆ {y | IsBinaryVec y}) (hΞ_comp : IsCompact Ξ)
    (hcuts_sub : (cuts : Set (n → ℝ)) ⊆ Y ∩ S x_hat) (hcuts_ne : cuts.Nonempty)
    (hMP_feas : EvalMasterFeasible c x_hat Ξ cuts v_k ξ_k)
    (hMP_opt : v_k = evalMasterVal c x_hat Ξ cuts)
    (hSP_opt : c ⬝ᵥ x_hat + ξ_k ⬝ᵥ y_k = evalSubproblemVal c x_hat ξ_k (Y ∩ S x_hat))
    (hStop : v_k ≤ c ⬝ᵥ x_hat + ξ_k ⬝ᵥ y_k) :
    c ⬝ᵥ x_hat + ξ_k ⬝ᵥ y_k = evalTrueVal c x_hat Ξ (Y ∩ S x_hat) := by
  obtain ⟨hLo, hHi⟩ := eval_sandwich_bounds c x_hat hY hΞ_comp hcuts_sub hcuts_ne
    (evalMasterFeasible_iff.mp hMP_feas).1
  linarith
end EvalBounds

/-- Strict cut progress (`main.tex` L614–615): `y_k ∉ cuts` when `cᵀ x_hat + ξ_kᵀ y_k < v_k`. -/
theorem eval_new_cut_notMem {c : m → ℝ} {x_hat : m → ℝ} {Ξ : Set (n → ℝ)}
    {cuts : Finset (n → ℝ)} {v_k : ℝ} {ξ_k y_k : n → ℝ}
    (hMP : EvalMasterFeasible c x_hat Ξ cuts v_k ξ_k) (hLt : c ⬝ᵥ x_hat + ξ_k ⬝ᵥ y_k < v_k) :
    y_k ∉ cuts ∧ (insert y_k cuts).card = cuts.card + 1 :=
  let hNotMem : y_k ∉ cuts := fun hy ↦ not_le_of_gt hLt ((evalMasterFeasible_iff.mp hMP).2 y_k hy)
  ⟨hNotMem, Finset.card_insert_of_notMem hNotMem⟩
/-- Finite termination (`\label{subsec:evaluation_oracle}`): `(cutsSeq 0).card + K ≤ |F|`. -/
theorem eval_terminates_le_card {c : m → ℝ} {x_hat : m → ℝ} {Ξ F : Set (n → ℝ)} (hF : F.Finite)
    {K : ℕ} {cutsSeq : Fin (K + 1) → Finset (n → ℝ)} {vSeq : Fin K → ℝ}
    {ξSeq ySeq : Fin K → (n → ℝ)} (hInit : (cutsSeq 0 : Set (n → ℝ)) ⊆ F)
    (hMP : ∀ k : Fin K, EvalMasterFeasible c x_hat Ξ (cutsSeq k.castSucc) (vSeq k) (ξSeq k))
    (hyMem : ∀ k : Fin K, ySeq k ∈ F)
    (hStrict : ∀ k : Fin K, c ⬝ᵥ x_hat + ξSeq k ⬝ᵥ ySeq k < vSeq k)
    (hStep : ∀ k : Fin K, cutsSeq k.succ = insert (ySeq k) (cutsSeq k.castSucc)) :
    (cutsSeq 0).card + K ≤ hF.toFinset.card ∧ K ≤ hF.toFinset.card := by
  have hInv : ∀ j : Fin (K + 1),
      (cutsSeq j : Set (n → ℝ)) ⊆ F ∧ (cutsSeq j).card = (cutsSeq 0).card + (j : ℕ) := by
    refine Fin.induction ⟨hInit, by simp⟩ fun k ih ↦ ?_
    rw [hStep k, Finset.coe_insert, Set.insert_subset_iff,
      (eval_new_cut_notMem (hMP k) (hStrict k)).2, ih.2, Fin.val_succ, Fin.val_castSucc]
    exact ⟨⟨hyMem k, ih.1⟩, by omega⟩
  obtain ⟨hSubLast, hCardLast⟩ := hInv (Fin.last K); rw [Fin.val_last K] at hCardLast
  have hLe : (cutsSeq 0).card + K ≤ hF.toFinset.card :=
    hCardLast ▸ Finset.card_le_card fun y hy ↦ hF.mem_toFinset.mpr (hSubLast hy)
  exact ⟨hLe, by omega⟩
end CutTheorems

/-- Printed optimality-gap expression `(dualBound - zHat) / zHat * 100` (`\label{eq:db_optgap}`). -/
noncomputable def paperPrintedOptGap (dualBound zHat : ℝ) : ℝ := (dualBound - zHat) / zHat * 100
lemma paperPrintedOptGap_def (dualBound zHat : ℝ) :
    paperPrintedOptGap dualBound zHat = (dualBound - zHat) / zHat * 100 := (rfl)
@[simp, grind =] lemma paperPrintedOptGap_apply (dualBound zHat : ℝ) :
    paperPrintedOptGap dualBound zHat = (dualBound - zHat) / zHat * 100 := (rfl)
/-- True minimization relative optimality gap `(zHat - zStar) / zHat * 100`. -/
noncomputable def minTrueOptGap (zStar zHat : ℝ) : ℝ := (zHat - zStar) / zHat * 100
lemma minTrueOptGap_def (zStar zHat : ℝ) :
    minTrueOptGap zStar zHat = (zHat - zStar) / zHat * 100 := (rfl)
@[simp, grind =] lemma minTrueOptGap_apply (zStar zHat : ℝ) :
    minTrueOptGap zStar zHat = (zHat - zStar) / zHat * 100 := (rfl)
/-- Model-based minimization relative optimality gap `(zHat - dualBound) / zHat * 100`. -/
noncomputable def minModelOptGap (dualBound zHat : ℝ) : ℝ := (zHat - dualBound) / zHat * 100
lemma minModelOptGap_def (dualBound zHat : ℝ) :
    minModelOptGap dualBound zHat = (zHat - dualBound) / zHat * 100 := (rfl)
@[simp, grind =] lemma minModelOptGap_apply (dualBound zHat : ℝ) :
    minModelOptGap dualBound zHat = (zHat - dualBound) / zHat * 100 := (rfl)
/-- True maximization relative optimality gap `(zStar - zHat) / zHat * 100`. -/
noncomputable def maxTrueOptGap (zStar zHat : ℝ) : ℝ := (zStar - zHat) / zHat * 100
lemma maxTrueOptGap_def (zStar zHat : ℝ) :
    maxTrueOptGap zStar zHat = (zStar - zHat) / zHat * 100 := (rfl)
@[simp, grind =] lemma maxTrueOptGap_apply (zStar zHat : ℝ) :
    maxTrueOptGap zStar zHat = (zStar - zHat) / zHat * 100 := (rfl)
/-- Sign discrepancy in `\label{eq:db_optgap}` for minimization (`0 < dualBound < zStar < zHat`). -/
theorem errata3_paperPrintedOptGap_lt_minTrueOptGap {dualBound zStar zHat : ℝ}
    (hPos : 0 < dualBound) (hDual : dualBound < zStar) (hSub : zStar < zHat) :
    paperPrintedOptGap dualBound zHat < 0 ∧ 0 < minTrueOptGap zStar zHat ∧
      paperPrintedOptGap dualBound zHat < minTrueOptGap zStar zHat := by
  have hzHatPos : 0 < zHat := hPos.trans (hDual.trans hSub)
  have hNeg : paperPrintedOptGap dualBound zHat < 0 := by
    rw [paperPrintedOptGap_def]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) hzHatPos) (by norm_num)
  have hTruePos : 0 < minTrueOptGap zStar zHat := by
    rw [minTrueOptGap_def]; exact mul_pos (div_pos (by linarith) hzHatPos) (by norm_num)
  exact ⟨hNeg, hTruePos, hNeg.trans hTruePos⟩
/-- Repaired minimization optimality-gap upper bound (`\label{eq:db_optgap}`). -/
theorem minTrueOptGap_le_minModelOptGap {dualBound zStar zHat : ℝ}
    (hDual : dualBound ≤ zStar) (hzHat : 0 < zHat) :
    minTrueOptGap zStar zHat ≤ minModelOptGap dualBound zHat := by
  rw [minTrueOptGap_def, minModelOptGap_def]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hzHat.le) (by norm_num)
/-- Maximization optimality-gap upper bound (`\label{eq:db_optgap}`, Section 6 convention). -/
theorem maxTrueOptGap_le_paperPrintedOptGap {dualBound zStar zHat : ℝ}
    (hDual : zStar ≤ dualBound) (hzHat : 0 < zHat) :
    maxTrueOptGap zStar zHat ≤ paperPrintedOptGap dualBound zHat := by
  rw [maxTrueOptGap_def, paperPrintedOptGap_def]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hzHat.le) (by norm_num)
/-- End-to-end ARBO minimization optimality-gap bound via `outerApproxOptVal_le_arboOptVal`. -/
theorem minTrueOptGap_arbo_le_minModelOptGap_outerApprox {m s J : Type*} {n : ℕ} [Fintype m]
    [Fintype s] (c : m → ℝ) (d : s → ℝ) {X : Set (m → ℝ)} {T : Matrix s (Fin n) ℝ}
    {G : Matrix J (Fin n) ℝ} {h : J → ℝ} {Dout : DecisionDiagram.{u} n}
    {U₁ U₂ U₃ : Set (Fin n × m)} {x_hat : m → ℝ}
    (hRelax : Dout.IsRelaxedFor (binaryConstraintSet G h)) (hX : X ⊆ {x | IsBinaryVec x})
    (hΞ_ne : (Matrix.matrixPolyhedron T d).Nonempty)
    (hΞ_comp : IsCompact (Matrix.matrixPolyhedron T d)) (hx_hat : x_hat ∈ X)
    (hx_rec : (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ U₂ U₃ x_hat).Nonempty)
    (hzPos : 0 < evalTrueVal c x_hat (Matrix.matrixPolyhedron T d)
      (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ U₂ U₃ x_hat)) :
    let zHat := evalTrueVal c x_hat (Matrix.matrixPolyhedron T d)
      (binaryConstraintSet G h ∩ selectiveLinkingSet U₁ U₂ U₃ x_hat)
    minTrueOptGap (arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
        (selectiveLinkingSet U₁ U₂ U₃)) zHat ≤
      minModelOptGap (outerApproxOptVal c d X T G h Dout U₁ U₂ U₃) zHat :=
  minTrueOptGap_le_minModelOptGap
    (outerApproxOptVal_le_arboOptVal c d hRelax hX hΞ_ne hΞ_comp ⟨x_hat, hx_hat, hx_rec⟩) hzPos

/-- Unconditional concrete ARBO + outer-approximation counterexample for `\label{eq:db_optgap}`
(`main.tex` line 621): on a concrete `m = Fin 2, n = 1` instance with relaxed decision diagram
`Dout`, `dualBound = 2`, `zStar = 3`, and `zHat = 4`, so `paperPrintedOptGap` is negative (`-50`)
and strictly under-approximates `minTrueOptGap` (`25`), whereas `minModelOptGap` (`50`) is valid. -/
theorem errata3_concrete_arbo_optGap_counterexample :
    let X : Set (Fin 2 → ℝ) := {x | IsBinaryVec x ∧ 1 ≤ x 0 + x 1}
    let c : Fin 2 → ℝ := ![1, 1]; let x_hat : Fin 2 → ℝ := ![1, 1]
    let T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]; let d : Fin 2 → ℝ := ![2, -2]
    let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(2 : ℝ)]]; let h : Fin 1 → ℝ := ![1]
    let U : Set (Fin 1 × Fin 2) := ∅
    let Dout : DecisionDiagram.{0} 1 := (knapsackRecursiveFormulation (0 : Fin 1 → ℝ) 0).toExactBDD
    let dualBound := outerApproxOptVal c d X T G h Dout U U U
    let zStar := arboOptVal c X (Matrix.matrixPolyhedron T d) (binaryConstraintSet G h)
      (selectiveLinkingSet U U U)
    let zHat := evalTrueVal c x_hat (Matrix.matrixPolyhedron T d)
      (binaryConstraintSet G h ∩ selectiveLinkingSet U U U x_hat)
    Dout.IsRelaxedFor (binaryConstraintSet G h) ∧ x_hat ∈ X ∧
      dualBound = 2 ∧ zStar = 3 ∧ zHat = 4 ∧
      paperPrintedOptGap dualBound zHat < 0 ∧ 0 < minTrueOptGap zStar zHat ∧
      paperPrintedOptGap dualBound zHat < minTrueOptGap zStar zHat ∧
      minTrueOptGap zStar zHat ≤ minModelOptGap dualBound zHat := by
  intro X c x_hat T d G h U Dout dualBound zStar zHat
  have hSol : Dout.solutionSet = {y : Fin 1 → ℝ | IsBinaryVec y} := by
    dsimp only [Dout]; rw [RecursiveFormulation.solutionSet_toExactBDD,
      solutionSet_knapsackRecursiveFormulation (le_rfl : 0 ≤ (0 : Fin 1 → ℝ)) (Or.inl le_rfl)]
    ext y; simp
  have hRelax : Dout.IsRelaxedFor (binaryConstraintSet G h) :=
    DecisionDiagram.isRelaxedFor_iff.mpr fun y hy ↦ hSol ▸ (mem_binaryConstraintSet_iff.mp hy).1
  have hx_hat : x_hat ∈ X := ⟨fun i ↦ by fin_cases i <;> exact isBinary_one, by norm_num [x_hat]⟩
  have hx10 : (![1, 0] : Fin 2 → ℝ) ∈ X :=
    ⟨fun i ↦ by fin_cases i <;> [exact isBinary_one; exact isBinary_zero], by norm_num⟩
  have hΞ_eq : Matrix.matrixPolyhedron T d = {![2]} := by
    ext ξ; simp only [Matrix.mem_matrixPolyhedron_iff, Set.mem_singleton_iff]; constructor
    · intro hle; have h0 := hle 0; have h1 := hle 1
      simp only [T, d, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      funext i; fin_cases i; simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith
    · rintro rfl; intro r; fin_cases r <;> simp [T, d, Matrix.mulVec, dotProduct]
  have hY_eq : binaryConstraintSet G h = {![1]} := by
    ext y; simp only [mem_binaryConstraintSet_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨hy_bin, hle⟩; have h0 := hle 0
      simp only [G, h, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero] at h0
      rcases (isBinary_iff (y 0)).mp (hy_bin 0) with hy0 | hy1
      · linarith
      · funext i; fin_cases i; simpa using hy1
    · rintro rfl; exact ⟨fun i ↦ by fin_cases i; exact isBinary_one,
        fun r ↦ by fin_cases r; simp [G, h, Matrix.mulVec, dotProduct]⟩
  have hLink : ∀ x : Fin 2 → ℝ, selectiveLinkingSet U U U x = Set.univ := fun _ ↦ by ext; simp [U]
  have hHalfFlow : (![1 / 2] : Fin 1 → ℝ) ∈ Dout.flowProjection := by
    rw [Dout.flowProjection_eq_convexHull_solutionSet, hSol]
    have h0 := subset_convexHull ℝ {y : Fin 1 → ℝ | IsBinaryVec y}
      (fun i ↦ by fin_cases i; exact isBinary_zero : IsBinaryVec (![0] : Fin 1 → ℝ))
    have h1 := subset_convexHull ℝ {y : Fin 1 → ℝ | IsBinaryVec y}
      (fun i ↦ by fin_cases i; exact isBinary_one : IsBinaryVec (![1] : Fin 1 → ℝ))
    have hComb : (1 / 2 : ℝ) • (![0] : Fin 1 → ℝ) + (1 / 2 : ℝ) • ![1] = ![1 / 2] := by
      funext i; fin_cases i; simp
    exact hComb ▸ (convex_convexHull ℝ _) h0 h1 (by norm_num) (by norm_num) (by norm_num)
  have hMem2 : (2 : ℝ) ∈ outerApproxObjSet c d X T G h Dout U U U := by
    refine mem_outerApproxObjSet_iff.mpr ⟨![1, 0], ![1 / 2], ![1 / 2, 0],
      outerApproxFeasible_iff.mpr ⟨hx10, fun i ↦ by fin_cases i <;> norm_num, ?_, hHalfFlow, ?_,
        by simp [hLink]⟩, by simp [c, d, dotProduct, Fin.sum_univ_two]; norm_num⟩
    · funext i; fin_cases i; simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · exact mem_continuousRelaxation_iff.mpr ⟨fun i ↦ by fin_cases i; constructor <;> norm_num,
        fun r ↦ by fin_cases r; simp [G, h, Matrix.mulVec, dotProduct]⟩
  have hLow2 : ∀ z ∈ outerApproxObjSet c d X T G h Dout U U U, 2 ≤ z := by
    rintro _ ⟨x, y, lam, hFeas, rfl⟩
    rcases outerApproxFeasible_iff.mp hFeas with ⟨⟨_, hx_sum⟩, _, hTy, _, hy_rel, _⟩
    have hy0_ge : 1 ≤ 2 * y 0 := by
      simpa [G, h, Matrix.mulVec, dotProduct] using (mem_continuousRelaxation_iff.mp hy_rel).2 0
    have hTy0 : lam 0 + -lam 1 = y 0 := by
      simpa [T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hTy 0
    have hcx : c ⬝ᵥ x = x 0 + x 1 := by simp [c, dotProduct, Fin.sum_univ_two]
    have hdlam : d ⬝ᵥ lam = 2 * lam 0 - 2 * lam 1 := by simp [d, dotProduct, Fin.sum_univ_two]; ring
    linarith
  have hDual : dualBound = 2 := by
    dsimp only [dualBound]; rw [outerApproxOptVal_def]
    exact le_antisymm (csInf_le ⟨2, hLow2⟩ hMem2) (le_csInf ⟨2, hMem2⟩ hLow2)
  have hWC : ∀ x : Fin 2 → ℝ, arboWorstCaseVal c x {![2]} {![1]} = c ⬝ᵥ x + 2 := fun x ↦ by
    rw [arboWorstCaseVal_def, Set.image_singleton, csSup_singleton, arboRecourseVal_def,
      Set.image_singleton, csInf_singleton]; simp [dotProduct]
  have hHat : zHat = 4 := by
    dsimp only [zHat]; rw [evalTrueVal_def, hΞ_eq, hY_eq, hLink, Set.inter_univ, hWC]
    simp [c, x_hat, dotProduct, Fin.sum_univ_two]; norm_num
  have hStar : zStar = 3 := by
    dsimp only [zStar]; rw [arboOptVal_def, hΞ_eq, hY_eq]
    have hSet : {x ∈ X | ({![1]} ∩ selectiveLinkingSet U U U x).Nonempty} = X := by
      ext x; simp [hLink]
    have hImg : ((fun x ↦ arboWorstCaseVal c x {![2]} ({![1]} ∩ selectiveLinkingSet U U U x)) ''
        {x ∈ X | ({![1]} ∩ selectiveLinkingSet U U U x).Nonempty}) =
        (fun x ↦ c ⬝ᵥ x + 2) '' X := by
      rw [hSet]; exact Set.image_congr fun x _ ↦ by rw [hLink, Set.inter_univ, hWC]
    rw [hImg]
    have h3Mem : (3 : ℝ) ∈ (fun x ↦ c ⬝ᵥ x + 2) '' X :=
      ⟨![1, 0], hx10, by simp [c, dotProduct, Fin.sum_univ_two]; norm_num⟩
    have h3Low : ∀ z ∈ (fun x ↦ c ⬝ᵥ x + 2) '' X, 3 ≤ z := by
      rintro _ ⟨x, ⟨_, hx_sum⟩, rfl⟩
      linarith [show c ⬝ᵥ x = x 0 + x 1 by simp [c, dotProduct, Fin.sum_univ_two]]
    exact le_antisymm (csInf_le ⟨3, h3Low⟩ h3Mem) (le_csInf ⟨3, h3Mem⟩ h3Low)
  obtain ⟨hNeg, hTruePos, hLt⟩ := errata3_paperPrintedOptGap_lt_minTrueOptGap
    (by linarith : 0 < dualBound) (by linarith : dualBound < zStar) (by linarith : zStar < zHat)
  exact ⟨hRelax, hx_hat, hDual, hStar, hHat, hNeg, hTruePos, hLt,
    minTrueOptGap_le_minModelOptGap (by linarith) (by linarith)⟩
end EvaluationOracle

end Papers.arxiv_2403_19471
