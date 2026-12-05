module
/- Source paper attribution (adapted work):
   Adapted from: Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta,
   "A methodology for the Cross-dock Door Platforms design under uncertainty",
   arXiv:2403.03686 (v1), https://arxiv.org/abs/2403.03686v1.
   Copyright (c) 2024 Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties (CC BY 4.0 Section 5 disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/
public import Papers.arxiv_2403_03686.StripStackRelaxation
public import Papers.arxiv_2403_03686.ScenarioSubmodel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Algorithm SCS4B: Scenario Clustering, Capacity Refinement, and Optimality Gaps

Constructive matheuristic `SCS4B` (*Scenario Clustering and Splitting for a Bounding solution*) and
evaluation metrics for the two-stage Cross-dock Door Design Problem (`CDDP-TS`):
1. **Steps 0 & 2**: singleton non-outsourcing pool (`IsSingletonNonOutsourcingScenario`,
   `step0SingletonPool`) and fallback singleton splitting (`SplitClusterIndex`, `splitClusters`,
   `splitParent`) preserving Option 1 lower bounds.
2. **Step 3**: cluster-supported completion (`clusterCompletedDesign`), used-door confinement,
   agreement of `clusterPrunedInfraCost` and `clusterPrunedTotalCost` with global pruned costs, and
   primal upper bounds $z^* \le z^c$.
3. **Step 4**: `outsourcingSum`, `outsourcingScenarioCount`, `IsAcceptableOutsourcing`,
   `updateSCS4BIncumbent`, recourse antitonicity, and strict `clusterLevelDeficit` decrease.
4. **Step 5 & Metrics**: `percentageOptimalityGap`, `goodnessRatio`, Option 1, Option 2, and
   best-of-two gap certificates, and `twoDoorExampleProblem` witnesses.

## Main declarations
- **Steps 0 & 2**: `IsSingletonNonOutsourcingScenario`, `step0SingletonPool`, `step0PoolDecision`,
  `step0PoolDecision_spec`, `exists_nonOutsourcing_of_mem_step0SingletonPool`, `SplitClusterIndex`,
  `instFintypeSplitClusterIndex`, `splitClusters`, `splitParent`,
  `isScenarioDisjointCover_splitClusters`, `isScenarioRefinement_splitClusters`,
  `singleton_of_split`, `cdOption1LB_splitClusters_le`.
- **Step 3**: `clusterCompletedDesign`, `clusterPrunedInfraCost`, `clusterPrunedTotalCost`,
  `usedStripDoors_subset_of_clusterCompletedDesign`,
  `usedStackDoors_subset_of_clusterCompletedDesign`, `clusterPrunedInfraCost_eq_prunedInfraCost`,
  `clusterPrunedTotalCost_eq_prunedTotalCost`,
  `isCDDPFeasible_prunedDecision_of_clusterCompletedDesign`,
  `cddpObj_prunedDecision_eq_clusterPrunedTotalCost`, `cddpOptVal_le_clusterPrunedTotalCost`.
- **Step 4**: `outsourcingSum`, `outsourcingScenarioCount`, `IsAcceptableOutsourcing`,
  `outsourcingSum_nonneg`, `outsourcingScenarioCount_le_outsourcingSum`,
  `outsourcingSum_le_two_mul_outsourcingScenarioCount`, `scenarioCount_le`,
  `isAcceptableOutsourcing_zero_iff`, `outsourcingSum_eq_zero_iff_scenarioCount_eq_zero`,
  `isAcceptableOutsourcing_zero_iff_not_isOutsourcingDecision`, `updateSCS4BIncumbent`,
  `isCDDPFeasible_updateSCS4BIncumbent`, `isAcceptableOutsourcing_updateSCS4BIncumbent`,
  `cddpObj_updateSCS4BIncumbent_le`, `cddpObj_updateSCS4BIncumbent_lt`, `CanIncrementClusterLevels`,
  `incrementClusterStripLevel`, `incrementClusterStackLevel`, `le_incrementClusterStripLevel`,
  `le_incrementClusterStackLevel`, `incrementClusterStripLevel_eq_zero_iff`,
  `incrementClusterStackLevel_eq_zero_iff`, `scenarioSubmodelFeasibleSet_subset_increment`,
  `scenarioSubmodelOptVal_increment_le`, `clusterLevelDeficit`, `clusterLevelDeficit_le`,
  `clusterLevelDeficit_increment_lt`, `step_bound_of_clusterLevelIncrement_trajectory`.
- **Step 5 & Witnesses**: `percentageOptimalityGap`,
  `percentageOptimalityGap_eq_mul_relativeOptimalityGap`, `percentageOptimalityGap_self`,
  `percentageOptimalityGap_nonneg`, `percentageOptimalityGap_antitone_right`,
  `percentageOptimalityGap_max_right`, `iBar_nonneg`, `jBar_nonneg`,
  `scs4b_option1_gap_certificate`, `scs4b_option2_gap_certificate`,
  `scs4b_bestOfTwo_gap_certificate`, `goodnessRatio`,
  `goodnessRatio_pos`, `goodnessRatio_lt_one_iff`, `goodnessRatio_eq_one_iff`,
  `one_lt_goodnessRatio_iff`, `twoDoorExample_scs4b_witness`, `twoDoorExample_increment_witness`,
  `step3ErratumProblem`, `erratum_clusterPrunedInfraCost_lt_prunedInfraCost`,
  `erratum_outsourcingSum_ne_outsourcingScenarioCount`.

## Source correspondence
Corresponds to Section 5 (`\label{sec:SCS4B}`, Algorithm 1 `\label{alg}`,
`\eqref{z_1}`–`\eqref{z-c}`) and Sections 6.2–6.3 (`GAP%`, `GR`) of `arXiv:2403.03686v1`.

## Formalization Notes
See `README.md#formalization-notes` (Items 2 and 3): in Step 3 (`\eqref{z_1}`–`\eqref{z-c}`,
lines 604–617), restricting door installation costs to $\hat{\mathcal{I}}^c \subseteq \mathcal{I}^c$
and $\hat{\mathcal{J}}^c \subseteq \mathcal{J}^c$ requires cluster-supported fixing
(`clusterCompletedDesign` with positive volumes) rather than global basic-capacity completion across
all doors (`erratum_clusterPrunedInfraCost_lt_prunedInfraCost`), together with cover bounds
$|\hat{\mathcal{I}}^c| \le \overline{I}, |\hat{\mathcal{J}}^c| \le \overline{J}$. In Step 4 (lines
673, 685–686, 703, 707), both the indicator sum (`outsourcingSum`) and scenario count
(`outsourcingScenarioCount`) are formalized (`erratum_outsourcingSum_ne_outsourcingScenarioCount`),
and level increments generalize to `step : I → ℕ` (`1 ≤ step i`).
-/
@[expose] public section
namespace Papers.arxiv_2403_03686

open Optimization

/-! ### 1. Step 0 singleton non-outsourcing pool and Step 2 cluster splitting -/

namespace CrossDockProblem
section Step0SingletonPool
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
/-- Step 0 condition: singleton Option 1 submodel `{ω}` admits a non-outsourcing optimum. -/
def IsSingletonNonOutsourcingScenario (ω : Ω) : Prop :=
  ∃ d : LIPDecision I J Ω KStrip KStack M N,
    P.IsCDOption1ClusterFeasible (Optimization.singletonPartition Ω ω) d ∧
      P.cdOption1ClusterObj (Optimization.singletonPartition Ω) ω d =
        P.cdOption1ClusterOptVal (Optimization.singletonPartition Ω) ω ∧
      ¬ IsScenarioOutsourcing (d.base.secondStage ω)
lemma isSingletonNonOutsourcingScenario_def (ω : Ω) :
    P.IsSingletonNonOutsourcingScenario ω = ∃ d : LIPDecision I J Ω KStrip KStack M N,
      P.IsCDOption1ClusterFeasible (Optimization.singletonPartition Ω ω) d ∧
        P.cdOption1ClusterObj (Optimization.singletonPartition Ω) ω d =
          P.cdOption1ClusterOptVal (Optimization.singletonPartition Ω) ω ∧
        ¬ IsScenarioOutsourcing (d.base.secondStage ω) := rfl
@[simp, grind =] lemma isSingletonNonOutsourcingScenario_iff {ω : Ω} :
    P.IsSingletonNonOutsourcingScenario ω ↔ ∃ d : LIPDecision I J Ω KStrip KStack M N,
      P.IsCDOption1ClusterFeasible (Optimization.singletonPartition Ω ω) d ∧
        P.cdOption1ClusterObj (Optimization.singletonPartition Ω) ω d =
          P.cdOption1ClusterOptVal (Optimization.singletonPartition Ω) ω ∧
        ¬ IsScenarioOutsourcing (d.base.secondStage ω) := Iff.rfl
section Pool
variable [Fintype Ω]
/-- Step 0 singleton scenario pool $\mathcal{S} \subseteq \Omega$ of non-outsourcing singletons. -/
noncomputable def step0SingletonPool : Finset Ω :=
  @Finset.filter Ω (fun ω ↦ P.IsSingletonNonOutsourcingScenario ω) (Classical.decPred _) Finset.univ
lemma step0SingletonPool_def : P.step0SingletonPool =
    @Finset.filter Ω (fun ω ↦ P.IsSingletonNonOutsourcingScenario ω)
      (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] lemma mem_step0SingletonPool_iff {ω : Ω} :
    ω ∈ P.step0SingletonPool ↔ P.IsSingletonNonOutsourcingScenario ω :=
  (@Finset.mem_filter Ω _ (Classical.decPred _) Finset.univ ω).trans
    (and_iff_right (Finset.mem_univ ω))
/-- Canonical optimal non-outsourcing singleton decision saved in Step 0 for `ω ∈ S`. -/
noncomputable def step0PoolDecision {ω : Ω} (hω : ω ∈ P.step0SingletonPool) :
    LIPDecision I J Ω KStrip KStack M N :=
  Classical.choose (P.isSingletonNonOutsourcingScenario_iff.mp (P.mem_step0SingletonPool_iff.mp hω))
/-- `P.step0PoolDecision hω` is optimal, first-stage feasible, and non-outsourcing for `ω`. -/
theorem step0PoolDecision_spec {P : CrossDockProblem I J Ω KStrip KStack M N} {ω : Ω}
    (hω : ω ∈ P.step0SingletonPool) :
    P.IsCDOption1ClusterFeasible (Optimization.singletonPartition Ω ω) (P.step0PoolDecision hω) ∧
      P.cdOption1ClusterObj (Optimization.singletonPartition Ω) ω (P.step0PoolDecision hω) =
        P.cdOption1ClusterOptVal (Optimization.singletonPartition Ω) ω ∧
      P.IsFirstStageFeasible (P.step0PoolDecision hω).base.firstStage ∧
      P.IsSecondStageFeasible (P.step0PoolDecision hω).base.firstStage ω
        ((P.step0PoolDecision hω).base.secondStage ω) ∧
      ((P.step0PoolDecision hω).base.secondStage ω).α0 = 0 ∧
      ((P.step0PoolDecision hω).base.secondStage ω).β0 = 0 ∧
      P.scenarioOutsourceCost ((P.step0PoolDecision hω).base.secondStage ω) = 0 := by
  have hSpec := Classical.choose_spec
    (P.isSingletonNonOutsourcingScenario_iff.mp (P.mem_step0SingletonPool_iff.mp hω))
  have hSs :=
    hSpec.1.isSecondStageFeasible (ω := ω) (by simp [Optimization.singletonPartition_apply])
  have hZero := (P.not_isScenarioOutsourcing_iff hSs).mp hSpec.2.2
  exact ⟨hSpec.1, hSpec.2.1, hSpec.1.isFirstStageFeasible, hSs, hZero.1, hZero.2,
    P.scenarioOutsourceCost_eq_zero_of_not_isScenarioOutsourcing hSs hSpec.2.2⟩
/-- Every `ω ∈ P.step0SingletonPool` admits an optimal non-outsourcing singleton `LIP` decision. -/
theorem exists_nonOutsourcing_of_mem_step0SingletonPool
    {P : CrossDockProblem I J Ω KStrip KStack M N} {ω : Ω} (hω : ω ∈ P.step0SingletonPool) :
    ∃ d : LIPDecision I J Ω KStrip KStack M N,
      P.IsCDOption1ClusterFeasible (Optimization.singletonPartition Ω ω) d ∧
        P.cdOption1ClusterObj (Optimization.singletonPartition Ω) ω d =
          P.cdOption1ClusterOptVal (Optimization.singletonPartition Ω) ω ∧
        P.IsFirstStageFeasible d.base.firstStage ∧
        P.IsSecondStageFeasible d.base.firstStage ω (d.base.secondStage ω) ∧
        (d.base.secondStage ω).α0 = 0 ∧ (d.base.secondStage ω).β0 = 0 ∧
        P.scenarioOutsourceCost (d.base.secondStage ω) = 0 :=
  ⟨P.step0PoolDecision hω, P.step0PoolDecision_spec hω⟩
end Pool
end Step0SingletonPool
end CrossDockProblem

section Step2ClusterSplitting
variable {C Ω : Type*}
/-- Refined Step 2 cluster index type keeping unsplit clusters and splitting flagged ones. -/
def SplitClusterIndex (clusters : C → Finset Ω) (splitCluster : C → Bool) :=
  {c : C // splitCluster c = false} ⊕
    {p : C × Ω // splitCluster p.1 = true ∧ p.2 ∈ clusters p.1}
/-- Finite index instance on `SplitClusterIndex` without decidable equality on `C` or `Ω`. -/
noncomputable instance instFintypeSplitClusterIndex [Fintype C] [Fintype Ω]
    (clusters : C → Finset Ω) (splitCluster : C → Bool) :
    Fintype (SplitClusterIndex clusters splitCluster) := by
  unfold SplitClusterIndex; exact Fintype.ofFinite _
section SplitDefs
variable (clusters : C → Finset Ω) (splitCluster : C → Bool)
/-- Step 2 refined cluster map sending unsplit indices to `clusters c` and split ones to `{ω}`. -/
def splitClusters : SplitClusterIndex clusters splitCluster → Finset Ω
  | Sum.inl c => clusters c.1 | Sum.inr p => {p.1.2}
lemma splitClusters_def (idx : SplitClusterIndex clusters splitCluster) :
    splitClusters clusters splitCluster idx =
      match idx with | Sum.inl c => clusters c.1 | Sum.inr p => {p.1.2} := rfl
@[simp, grind =] lemma splitClusters_inl (c) :
    splitClusters clusters splitCluster (Sum.inl c) = clusters c.1 := rfl
@[simp, grind =] lemma splitClusters_inr (p) :
    splitClusters clusters splitCluster (Sum.inr p) = {p.1.2} := rfl
/-- Parent cluster map sending each refined index in `SplitClusterIndex` to its parent in `C`. -/
def splitParent : SplitClusterIndex clusters splitCluster → C
  | Sum.inl c => c.1 | Sum.inr p => p.1.1
lemma splitParent_def (idx : SplitClusterIndex clusters splitCluster) :
    splitParent clusters splitCluster idx =
      match idx with | Sum.inl c => c.1 | Sum.inr p => p.1.1 := rfl
@[simp, grind =] lemma splitParent_inl (c) :
    splitParent clusters splitCluster (Sum.inl c) = c.1 := rfl
@[simp, grind =] lemma splitParent_inr (p) :
    splitParent clusters splitCluster (Sum.inr p) = p.1.1 := rfl
/-- `splitClusters clusters splitCluster` refines `clusters` along `splitParent`. -/
theorem isScenarioRefinement_splitClusters :
    Optimization.IsScenarioRefinement (splitClusters clusters splitCluster) clusters
      (splitParent clusters splitCluster) := by
  rw [Optimization.isScenarioRefinement_iff]
  rintro (c | p) <;> [exact Finset.Subset.refl _; exact Finset.singleton_subset_iff.mpr p.2.2]
/-- Every split right-branch subcluster `Sum.inr p` has cardinality `1`. -/
theorem singleton_of_split (p : {p : C × Ω // splitCluster p.1 = true ∧ p.2 ∈ clusters p.1}) :
    (splitClusters clusters splitCluster (Sum.inr p)).card = 1 := by
  rw [splitClusters_inr, Finset.card_singleton]
end SplitDefs
private lemma disjoint_inl_inr_splitClusters {clusters : C → Finset Ω}
    (hPart : Optimization.IsScenarioDisjointCover clusters) (splitCluster : C → Bool)
    (c : {c : C // splitCluster c = false})
    (p : {p : C × Ω // splitCluster p.1 = true ∧ p.2 ∈ clusters p.1}) :
    Disjoint (splitClusters clusters splitCluster (Sum.inl c))
      (splitClusters clusters splitCluster (Sum.inr p)) := by
  refine Finset.disjoint_left.mpr fun ω hω₁ hω₂ ↦ ?_
  rw [splitClusters_inl] at hω₁; rw [splitClusters_inr, Finset.mem_singleton] at hω₂
  exact Bool.false_ne_true (c.2.symm.trans (hPart.eq_of_mem hω₁ (hω₂ ▸ p.2.2) ▸ p.2.1))
/-- Splitting selected clusters of a scenario disjoint cover into singletons preserves covers. -/
theorem isScenarioDisjointCover_splitClusters {clusters : C → Finset Ω}
    (hPart : Optimization.IsScenarioDisjointCover clusters) (splitCluster : C → Bool) :
    Optimization.IsScenarioDisjointCover (splitClusters clusters splitCluster) := by
  rw [Optimization.isScenarioDisjointCover_iff]
  refine ⟨fun idx₁ idx₂ hne ↦ ?_, fun ω ↦ ?_⟩
  · rcases idx₁ with c₁ | p₁ <;> rcases idx₂ with c₂ | p₂
    · exact hPart.disjoint fun hEq ↦ hne (congrArg Sum.inl (Subtype.ext hEq))
    · exact disjoint_inl_inr_splitClusters hPart splitCluster c₁ p₂
    · exact (disjoint_inl_inr_splitClusters hPart splitCluster c₂ p₁).symm
    · refine Finset.disjoint_left.mpr fun ω hω₁ hω₂ ↦ ?_
      rw [splitClusters_inr, Finset.mem_singleton] at hω₁ hω₂
      have hωEq : p₁.1.2 = p₂.1.2 := hω₁.symm.trans hω₂
      exact hne (congrArg Sum.inr (Subtype.ext (Prod.ext
        (hPart.eq_of_mem p₁.2.2 (hωEq ▸ p₂.2.2)) hωEq)))
  · obtain ⟨c, hω⟩ := hPart.exists_mem ω
    cases hc : splitCluster c with
    | false => exact ⟨Sum.inl ⟨c, hc⟩, hω⟩
    | true => exact ⟨Sum.inr ⟨(c, ω), ⟨hc, hω⟩⟩, Finset.mem_singleton_self ω⟩
end Step2ClusterSplitting

namespace CrossDockProblem
section Step2LowerBoundMonotonicity
variable {I J Ω C : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [Fintype C]
  [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
/-- Step 2 singleton splitting preserves Option 1 lower bounds and monotonicity vs. `clusters`. -/
theorem cdOption1LB_splitClusters_le {clusters : C → Finset Ω} (splitCluster : C → Bool)
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart : Optimization.IsScenarioDisjointCover clusters) (hIBar : 0 ≤ P.IBar)
    (hJBar : 0 ≤ P.JBar) :
    P.cdOption1LB (splitClusters clusters splitCluster) ≤ P.cdOption1LB clusters ∧
      P.cdOption1LB (splitClusters clusters splitCluster) ≤ P.cddpOptVal := by
  have hSplitLe := P.cdOption1LB_refinement_le hw hCost
    (isScenarioDisjointCover_splitClusters hPart splitCluster) hPart
    (isScenarioRefinement_splitClusters clusters splitCluster) hIBar hJBar
  exact ⟨hSplitLe, hSplitLe.trans (P.cdOption1LB_le_cddpOptVal hw hCost hPart hIBar hJBar)⟩
end Step2LowerBoundMonotonicity
end CrossDockProblem

/-! ### 2. Step 3 cluster-supported capacity fixing and active-door pruning agreement -/

section Step3ClusterCapacityFixing
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
section CompletedDesign
variable (Ic : Finset I) (Jc : Finset J) (k0Strip : ∀ i : I, KStrip i) (k0Stack : ∀ j : J, KStack j)
  (fs : FirstStageDesign I J KStrip KStack)
/-- Step 3 cluster-supported first-stage design fixing completed levels on `Ic` and `Jc` only. -/
noncomputable def clusterCompletedDesign : FirstStageDesign I J KStrip KStack where
  α i k := @ite ℝ (i ∈ Ic ∧ k = completedStripLevel k0Strip fs i) (Classical.propDecidable _) 1 0
  β j k := @ite ℝ (j ∈ Jc ∧ k = completedStackLevel k0Stack fs j) (Classical.propDecidable _) 1 0
lemma clusterCompletedDesign_def : clusterCompletedDesign Ic Jc k0Strip k0Stack fs =
    { α := fun i k ↦ @ite ℝ (i ∈ Ic ∧ k = completedStripLevel k0Strip fs i)
        (Classical.propDecidable _) 1 0
      β := fun j k ↦ @ite ℝ (j ∈ Jc ∧ k = completedStackLevel k0Stack fs j)
        (Classical.propDecidable _) 1 0 } := rfl
lemma clusterCompletedDesign_α_def (i : I) (k : KStrip i) :
    (clusterCompletedDesign Ic Jc k0Strip k0Stack fs).α i k =
      @ite ℝ (i ∈ Ic ∧ k = completedStripLevel k0Strip fs i) (Classical.propDecidable _) 1 0 := rfl
lemma clusterCompletedDesign_β_def (j : J) (k : KStack j) :
    (clusterCompletedDesign Ic Jc k0Strip k0Stack fs).β j k =
      @ite ℝ (j ∈ Jc ∧ k = completedStackLevel k0Stack fs j) (Classical.propDecidable _) 1 0 := rfl
private lemma sum_mul_clusterIndicator {κ : Type*} [Fintype κ] (Q : Prop) (k₀ : κ) (f : κ → ℝ) :
    (∑ k : κ, f k * @ite ℝ (Q ∧ k = k₀) (Classical.propDecidable _) 1 0) =
      @ite ℝ Q (Classical.propDecidable _) (f k₀) 0 := by
  classical
  by_cases hQ : Q
  · rw [ite_eq_left hQ, Finset.sum_eq_single k₀]
    · rw [ite_eq_left ⟨hQ, rfl⟩, mul_one]
    · intro k _ hk; rw [ite_eq_right (fun h ↦ hk h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · rw [ite_eq_right hQ]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right (fun h ↦ hQ h.1), mul_zero]
/-- Weighted level sum along `(clusterCompletedDesign ...).α i` equals `f` on `Ic` and `0` else. -/
theorem sum_mul_clusterCompletedDesign_α (i : I) [Fintype (KStrip i)] (f : KStrip i → ℝ) :
    ∑ k : KStrip i, f k * (clusterCompletedDesign Ic Jc k0Strip k0Stack fs).α i k =
      @ite ℝ (i ∈ Ic) (Classical.propDecidable _) (f (completedStripLevel k0Strip fs i)) 0 :=
  sum_mul_clusterIndicator (i ∈ Ic) (completedStripLevel k0Strip fs i) f
/-- Weighted level sum along `(clusterCompletedDesign ...).β j` equals `f` on `Jc` and `0` else. -/
theorem sum_mul_clusterCompletedDesign_β (j : J) [Fintype (KStack j)] (f : KStack j → ℝ) :
    ∑ k : KStack j, f k * (clusterCompletedDesign Ic Jc k0Strip k0Stack fs).β j k =
      @ite ℝ (j ∈ Jc) (Classical.propDecidable _) (f (completedStackLevel k0Stack fs j)) 0 :=
  sum_mul_clusterIndicator (j ∈ Jc) (completedStackLevel k0Stack fs j) f
end CompletedDesign

namespace CrossDockProblem
section ClusterPrunedDefs
variable (P : CrossDockProblem I J Ω KStrip KStack M N) [Fintype I] [Fintype J]
section InfraDefs
variable (Ic : Finset I) (Jc : Finset J) (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
  (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω))
/-- Step 3 cluster-restricted door infrastructure installation cost $z_1^c$. -/
noncomputable def clusterPrunedInfraCost : ℝ :=
  (∑ i ∈ usedClusterStripDoors Ic sec, P.FStrip i (kStrip i)) +
    ∑ j ∈ usedClusterStackDoors Jc sec, P.FStack j (kStack j)
lemma clusterPrunedInfraCost_def : P.clusterPrunedInfraCost Ic Jc kStrip kStack sec =
    (∑ i ∈ usedClusterStripDoors Ic sec, P.FStrip i (kStrip i)) +
      ∑ j ∈ usedClusterStackDoors Jc sec, P.FStack j (kStack j) := rfl
@[simp, grind =] lemma clusterPrunedInfraCost_apply :
    P.clusterPrunedInfraCost Ic Jc kStrip kStack sec =
      (∑ i ∈ usedClusterStripDoors Ic sec, P.FStrip i (kStrip i)) +
        ∑ j ∈ usedClusterStackDoors Jc sec, P.FStack j (kStack j) := rfl
end InfraDefs
/-- `P.clusterPrunedInfraCost = P.prunedInfraCost` when used doors lie in `Ic` and `Jc`. -/
theorem clusterPrunedInfraCost_eq_prunedInfraCost {Ic : Finset I} {Jc : Finset J}
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSubI : usedStripDoors sec ⊆ Ic) (hSubJ : usedStackDoors sec ⊆ Jc) :
    P.clusterPrunedInfraCost Ic Jc kStrip kStack sec = P.prunedInfraCost kStrip kStack sec := by
  rw [clusterPrunedInfraCost_apply, prunedInfraCost_apply,
    usedClusterStripDoors_eq_of_subset hSubI, usedClusterStackDoors_eq_of_subset hSubJ]
section TotalCost
variable [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
section TotalDefs
variable (Ic : Finset I) (Jc : Finset J) (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
  (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω))
/-- Step 3 cluster-restricted total two-stage cost $z^c$. -/
noncomputable def clusterPrunedTotalCost : ℝ :=
  P.clusterPrunedInfraCost Ic Jc kStrip kStack sec +
    ∑ ω : Ω, P.w ω * P.scenarioRecourseCost ω (sec ω)
lemma clusterPrunedTotalCost_def : P.clusterPrunedTotalCost Ic Jc kStrip kStack sec =
    P.clusterPrunedInfraCost Ic Jc kStrip kStack sec +
      ∑ ω : Ω, P.w ω * P.scenarioRecourseCost ω (sec ω) := rfl
@[simp, grind =] lemma clusterPrunedTotalCost_apply :
    P.clusterPrunedTotalCost Ic Jc kStrip kStack sec =
      P.clusterPrunedInfraCost Ic Jc kStrip kStack sec +
        ∑ ω : Ω, P.w ω * P.scenarioRecourseCost ω (sec ω) := rfl
end TotalDefs
/-- `P.clusterPrunedTotalCost = P.prunedTotalCost` when used doors lie in `Ic` and `Jc`. -/
theorem clusterPrunedTotalCost_eq_prunedTotalCost {Ic : Finset I} {Jc : Finset J}
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSubI : usedStripDoors sec ⊆ Ic) (hSubJ : usedStackDoors sec ⊆ Jc) :
    P.clusterPrunedTotalCost Ic Jc kStrip kStack sec = P.prunedTotalCost kStrip kStack sec := by
  rw [clusterPrunedTotalCost_apply, prunedTotalCost_apply,
    P.clusterPrunedInfraCost_eq_prunedInfraCost kStrip kStack hSubI hSubJ]
end TotalCost
end ClusterPrunedDefs

section ClusterPrunedFeasibility
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
variable {Ic : Finset I} {Jc : Finset J} {k0Strip : ∀ i : I, KStrip i} {k0Stack : ∀ j : J, KStack j}
  {fs : FirstStageDesign I J KStrip KStack} {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
/-- Positive inbound volumes confine strip doors used under `clusterCompletedDesign` to `Ic`. -/
theorem usedStripDoors_subset_of_clusterCompletedDesign
    (hInPos : ∀ (ω : Ω) (m : M ω), 0 < P.inVolume ω m)
    (hSs : ∀ ω,
      P.IsSecondStageFeasible (clusterCompletedDesign Ic Jc k0Strip k0Stack fs) ω (sec ω)) :
    usedStripDoors sec ⊆ Ic := by
  intro i hi; obtain ⟨ω, m, hx1⟩ := mem_usedStripDoors_iff.mp hi; by_contra hiNot
  have hCap := (hSs ω).strip_cap_univ i
  rw [sum_mul_clusterCompletedDesign_α, ite_eq_right hiNot, mul_zero] at hCap
  have hSingle := Finset.single_le_sum
    (fun m' _ ↦ mul_nonneg (hInPos ω m').le ((hSs ω).x_binary m' (some i)).nonneg)
    (Finset.mem_univ m)
  rw [hx1, mul_one] at hSingle; linarith [hInPos ω m]
/-- Positive outbound volumes confine stack doors used under `clusterCompletedDesign` to `Jc`. -/
theorem usedStackDoors_subset_of_clusterCompletedDesign
    (hOutPos : ∀ (ω : Ω) (n : N ω), 0 < P.outVolume ω n)
    (hSs : ∀ ω,
      P.IsSecondStageFeasible (clusterCompletedDesign Ic Jc k0Strip k0Stack fs) ω (sec ω)) :
    usedStackDoors sec ⊆ Jc := by
  intro j hj; obtain ⟨ω, n, hy1⟩ := mem_usedStackDoors_iff.mp hj; by_contra hjNot
  have hCap := (hSs ω).stack_cap_univ j
  rw [sum_mul_clusterCompletedDesign_β, ite_eq_right hjNot, mul_zero] at hCap
  have hSingle := Finset.single_le_sum
    (fun n' _ ↦ mul_nonneg (hOutPos ω n').le ((hSs ω).y_binary n' (some j)).nonneg)
    (Finset.mem_univ n)
  rw [hy1, mul_one] at hSingle; linarith [hOutPos ω n]
/-- Global `CDDP-TS` feasibility of the Step 3 pruned decision from `clusterCompletedDesign`. -/
theorem isCDDPFeasible_prunedDecision_of_clusterCompletedDesign
    (hInPos : ∀ (ω : Ω) (m : M ω), 0 < P.inVolume ω m)
    (hOutPos : ∀ (ω : Ω) (n : N ω), 0 < P.outVolume ω n)
    (hSs : ∀ ω,
      P.IsSecondStageFeasible (clusterCompletedDesign Ic Jc k0Strip k0Stack fs) ω (sec ω))
    (hI : ((usedStripDoors sec).card : ℝ) ≤ P.IBar)
    (hJ : ((usedStackDoors sec).card : ℝ) ≤ P.JBar) :
    P.IsCDDPFeasible
      ⟨prunedFirstStage (completedStripLevel k0Strip fs) (completedStackLevel k0Stack fs) sec,
        sec⟩ := by
  have hSubI := P.usedStripDoors_subset_of_clusterCompletedDesign hInPos hSs
  have hSubJ := P.usedStackDoors_subset_of_clusterCompletedDesign hOutPos hSs
  let kS := completedStripLevel k0Strip fs; let kR := completedStackLevel k0Stack fs
  refine ⟨(P.isFirstStageFeasible_prunedFirstStage_iff kS kR sec).mpr ⟨hI, hJ⟩, fun ω ↦ ?_⟩
  have hω := hSs ω; rw [P.isSecondStageFeasible_iff]
  refine ⟨fun i ↦ ?_, fun m ↦ ⟨hω.x_outsource_le m, hω.x_sum_elig m⟩,
    ⟨fun m i hi ↦ hω.x_binary_elig m hi, fun m i hi ↦ hω.x_zero_not_elig m hi⟩,
    fun j ↦ ?_, fun n ↦ ⟨hω.y_outsource_le n, hω.y_sum_elig n⟩,
    ⟨fun n j hj ↦ hω.y_binary_elig n hj, fun n j hj ↦ hω.y_zero_not_elig n hj⟩,
    ⟨hω.α0_binary, hω.β0_binary⟩⟩
  · rw [sum_mul_prunedFirstStage_α kS kR sec i (P.S i)]
    by_cases hi : i ∈ usedStripDoors sec
    · rw [ite_eq_left hi]; have hCap := hω.strip_cap i
      rwa [sum_mul_clusterCompletedDesign_α, ite_eq_left (hSubI hi)] at hCap
    · rw [ite_eq_right hi, mul_zero]; refine (Finset.sum_eq_zero fun m _ ↦ ?_).le
      rw [(hω.x_binary m (some i)).eq_zero_of_ne_one
        (fun h1 ↦ hi (mem_usedStripDoors_iff.mpr ⟨ω, m, h1⟩)), mul_zero]
  · rw [sum_mul_prunedFirstStage_β kS kR sec j (P.R j)]
    by_cases hj : j ∈ usedStackDoors sec
    · rw [ite_eq_left hj]; have hCap := hω.stack_cap j
      rwa [sum_mul_clusterCompletedDesign_β, ite_eq_left (hSubJ hj)] at hCap
    · rw [ite_eq_right hj, mul_zero]; refine (Finset.sum_eq_zero fun n _ ↦ ?_).le
      rw [(hω.y_binary n (some j)).eq_zero_of_ne_one
        (fun h1 ↦ hj (mem_usedStackDoors_iff.mpr ⟨ω, n, h1⟩)), mul_zero]
/-- Under positive volumes, `P.cddpObj` of the pruned decision equals `P.clusterPrunedTotalCost`. -/
theorem cddpObj_prunedDecision_eq_clusterPrunedTotalCost [Fintype Ω]
    (hInPos : ∀ (ω : Ω) (m : M ω), 0 < P.inVolume ω m)
    (hOutPos : ∀ (ω : Ω) (n : N ω), 0 < P.outVolume ω n)
    (hSs : ∀ ω,
      P.IsSecondStageFeasible (clusterCompletedDesign Ic Jc k0Strip k0Stack fs) ω (sec ω)) :
    P.cddpObj
      ⟨prunedFirstStage (completedStripLevel k0Strip fs) (completedStackLevel k0Stack fs) sec,
        sec⟩ = P.clusterPrunedTotalCost Ic Jc
        (completedStripLevel k0Strip fs) (completedStackLevel k0Stack fs) sec := by
  rw [P.cddpObj_prunedDecision, P.clusterPrunedTotalCost_eq_prunedTotalCost
    (completedStripLevel k0Strip fs) (completedStackLevel k0Stack fs)
    (P.usedStripDoors_subset_of_clusterCompletedDesign hInPos hSs)
    (P.usedStackDoors_subset_of_clusterCompletedDesign hOutPos hSs)]
/-- Step 3 primal upper bound certificate $z^* \le z^c$ via `P.clusterPrunedTotalCost`. -/
theorem cddpOptVal_le_clusterPrunedTotalCost [Fintype Ω]
    (hInPos : ∀ (ω : Ω) (m : M ω), 0 < P.inVolume ω m)
    (hOutPos : ∀ (ω : Ω) (n : N ω), 0 < P.outVolume ω n)
    (hSs : ∀ ω,
      P.IsSecondStageFeasible (clusterCompletedDesign Ic Jc k0Strip k0Stack fs) ω (sec ω))
    (hI : ((usedStripDoors sec).card : ℝ) ≤ P.IBar)
    (hJ : ((usedStackDoors sec).card : ℝ) ≤ P.JBar) :
    P.cddpOptVal ≤ P.clusterPrunedTotalCost Ic Jc
      (completedStripLevel k0Strip fs) (completedStackLevel k0Stack fs) sec := by
  rw [← P.cddpObj_prunedDecision_eq_clusterPrunedTotalCost hInPos hOutPos hSs]
  exact P.cddpOptVal_le_cddpObj
    (P.isCDDPFeasible_prunedDecision_of_clusterCompletedDesign hInPos hOutPos hSs hI hJ)
end ClusterPrunedFeasibility
end CrossDockProblem
end Step3ClusterCapacityFixing

/-! ### 3. Step 4 outsourcing metric, incumbent updates, and capacity-level increments -/

section Step4OutsourcingAndRefinement
section OutsourcingMetrics
variable {I J Ω : Type*} {M N : Ω → Type*} [Fintype Ω]
section MetricDefs
variable (ρ : ℝ) (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω))
/-- Step 4 total outsourcing indicator sum $\sum_\omega (\alpha_0^\omega + \beta_0^\omega)$. -/
def outsourcingSum : ℝ := ∑ ω : Ω, ((sec ω).α0 + (sec ω).β0)
lemma outsourcingSum_def : outsourcingSum sec = ∑ ω : Ω, ((sec ω).α0 + (sec ω).β0) := rfl
@[simp, grind =] lemma outsourcingSum_apply :
    outsourcingSum sec = ∑ ω : Ω, ((sec ω).α0 + (sec ω).β0) := rfl
/-- Number of scenarios $\omega \in \Omega$ exhibiting outsourcing. -/
noncomputable def outsourcingScenarioCount : ℕ :=
  (@Finset.filter Ω (fun ω ↦ IsScenarioOutsourcing (sec ω)) (Classical.decPred _) Finset.univ).card
lemma outsourcingScenarioCount_def : outsourcingScenarioCount sec =
    (@Finset.filter Ω (fun ω ↦ IsScenarioOutsourcing (sec ω))
      (Classical.decPred _) Finset.univ).card := rfl
/-- Step 4 outsourcing acceptance test $out \le \rho |\Omega|$ for tolerance $\rho$. -/
def IsAcceptableOutsourcing : Prop := outsourcingSum sec ≤ ρ * (Fintype.card Ω : ℝ)
lemma isAcceptableOutsourcing_def :
    IsAcceptableOutsourcing ρ sec = (outsourcingSum sec ≤ ρ * (Fintype.card Ω : ℝ)) := rfl
end MetricDefs
@[simp, grind =] lemma isAcceptableOutsourcing_iff {ρ : ℝ}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)} :
    IsAcceptableOutsourcing ρ sec ↔ outsourcingSum sec ≤ ρ * (Fintype.card Ω : ℝ) := Iff.rfl
section OutsourcingBounds
variable {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
/-- Under binary outsourcing indicators, `outsourcingSum sec` is nonnegative. -/
theorem outsourcingSum_nonneg (hBin : ∀ ω : Ω, IsBinary (sec ω).α0 ∧ IsBinary (sec ω).β0) :
    0 ≤ outsourcingSum sec :=
  Finset.sum_nonneg fun ω _ ↦ add_nonneg (hBin ω).1.nonneg (hBin ω).2.nonneg
/-- Under binary indicators, `(outsourcingScenarioCount sec : ℝ) ≤ outsourcingSum sec`. -/
theorem outsourcingScenarioCount_le_outsourcingSum
    (hBin : ∀ ω : Ω, IsBinary (sec ω).α0 ∧ IsBinary (sec ω).β0) :
    (outsourcingScenarioCount sec : ℝ) ≤ outsourcingSum sec := by
  let S := @Finset.filter Ω (fun ω ↦ IsScenarioOutsourcing (sec ω)) (Classical.decPred _)
    Finset.univ
  have hCard : (outsourcingScenarioCount sec : ℝ) = ∑ _ ∈ S, (1 : ℝ) := by
    rw [outsourcingScenarioCount_def, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hOneLe : ∀ ω ∈ S, (1 : ℝ) ≤ (sec ω).α0 + (sec ω).β0 := fun ω hω ↦ by
    rcases isScenarioOutsourcing_iff.mp
      (((@Finset.mem_filter Ω _ (Classical.decPred _) Finset.univ ω).mp hω).2) with hα1 | hβ1 <;>
      [linarith [(hBin ω).2.nonneg]; linarith [(hBin ω).1.nonneg]]
  rw [hCard, outsourcingSum_apply]
  exact (Finset.sum_le_sum hOneLe).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ S) fun ω _ _ ↦ add_nonneg (hBin ω).1.nonneg (hBin ω).2.nonneg)
/-- Under binary indicators, `outsourcingSum sec ≤ 2 * (outsourcingScenarioCount sec : ℝ)`. -/
theorem outsourcingSum_le_two_mul_outsourcingScenarioCount
    (hBin : ∀ ω : Ω, IsBinary (sec ω).α0 ∧ IsBinary (sec ω).β0) :
    outsourcingSum sec ≤ 2 * (outsourcingScenarioCount sec : ℝ) := by
  let S := @Finset.filter Ω (fun ω ↦ IsScenarioOutsourcing (sec ω)) (Classical.decPred _)
    Finset.univ
  have hSumEq : outsourcingSum sec = ∑ ω ∈ S, ((sec ω).α0 + (sec ω).β0) := by
    rw [outsourcingSum_apply]
    refine (Finset.sum_subset (Finset.subset_univ S) fun ω _ hω ↦ ?_).symm
    have hNot : ¬ IsScenarioOutsourcing (sec ω) := fun hOut ↦ hω
      ((@Finset.mem_filter Ω _ (Classical.decPred _) Finset.univ ω).mpr ⟨Finset.mem_univ ω, hOut⟩)
    rw [isScenarioOutsourcing_iff, not_or] at hNot
    rw [(hBin ω).1.eq_zero_of_ne_one hNot.1, (hBin ω).2.eq_zero_of_ne_one hNot.2, add_zero]
  rw [hSumEq]
  refine (Finset.sum_le_sum fun ω _ ↦ by
    linarith [(hBin ω).1.le_one, (hBin ω).2.le_one] : _ ≤ ∑ _ ∈ S, (2 : ℝ)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm, outsourcingScenarioCount_def]
/-- `IsAcceptableOutsourcing ρ sec` under binary indicators implies `scenarioCount ≤ ρ * |Ω|`. -/
theorem IsAcceptableOutsourcing.scenarioCount_le {ρ : ℝ} (hAcc : IsAcceptableOutsourcing ρ sec)
    (hBin : ∀ ω : Ω, IsBinary (sec ω).α0 ∧ IsBinary (sec ω).β0) :
    (outsourcingScenarioCount sec : ℝ) ≤ ρ * (Fintype.card Ω : ℝ) :=
  (outsourcingScenarioCount_le_outsourcingSum hBin).trans hAcc
/-- At tolerance $\rho = 0$, `IsAcceptableOutsourcing 0 sec` holds iff `outsourcingSum sec = 0`. -/
theorem isAcceptableOutsourcing_zero_iff
    (hBin : ∀ ω : Ω, IsBinary (sec ω).α0 ∧ IsBinary (sec ω).β0) :
    IsAcceptableOutsourcing 0 sec ↔ outsourcingSum sec = 0 := by
  rw [isAcceptableOutsourcing_iff, zero_mul]
  exact ⟨fun h ↦ le_antisymm h (outsourcingSum_nonneg hBin), fun h ↦ h.le⟩
/-- Under binary indicators, `outsourcingSum sec = 0` iff `outsourcingScenarioCount sec = 0`. -/
theorem outsourcingSum_eq_zero_iff_scenarioCount_eq_zero
    (hBin : ∀ ω : Ω, IsBinary (sec ω).α0 ∧ IsBinary (sec ω).β0) :
    outsourcingSum sec = 0 ↔ outsourcingScenarioCount sec = 0 := by
  refine ⟨fun hSum ↦ Nat.cast_eq_zero.mp
    (le_antisymm (hSum ▸ outsourcingScenarioCount_le_outsourcingSum hBin) (Nat.cast_nonneg _)),
    fun hCnt ↦ ?_⟩
  have hLe := outsourcingSum_le_two_mul_outsourcingScenarioCount hBin
  rw [hCnt, Nat.cast_zero, mul_zero] at hLe
  exact le_antisymm hLe (outsourcingSum_nonneg hBin)
end OutsourcingBounds
end OutsourcingMetrics

namespace CrossDockProblem
section ZeroOutsourcingAndIncumbent
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
/-- Zero-tolerance outsourcing acceptance on feasible `d` iff `¬ IsOutsourcingDecision d`. -/
theorem isAcceptableOutsourcing_zero_iff_not_isOutsourcingDecision
    {P : CrossDockProblem I J Ω KStrip KStack M N}
    {d : CDDPDecision I J Ω KStrip KStack M N} (hd : P.IsCDDPFeasible d) :
    IsAcceptableOutsourcing 0 d.secondStage ↔ ¬ IsOutsourcingDecision d := by
  have hBin : ∀ ω : Ω, IsBinary (d.secondStage ω).α0 ∧ IsBinary (d.secondStage ω).β0 :=
    fun ω ↦ ⟨(hd.secondStage_feasible ω).α0_binary, (hd.secondStage_feasible ω).β0_binary⟩
  rw [isAcceptableOutsourcing_zero_iff hBin,
    outsourcingSum_eq_zero_iff_scenarioCount_eq_zero hBin,
    outsourcingScenarioCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    isOutsourcingDecision_iff, not_exists]
  exact forall_congr' fun ω ↦ by
    rw [@Finset.mem_filter Ω _ (Classical.decPred _) Finset.univ ω]
    exact ⟨fun h hOut ↦ h ⟨Finset.mem_univ ω, hOut⟩, fun h hMem ↦ h hMem.2⟩
/-- Step 4 incumbent update: accepts `dCand` if acceptable and strictly improving `P.cddpObj`. -/
noncomputable def updateSCS4BIncumbent (ρ : ℝ)
    (dInc dCand : CDDPDecision I J Ω KStrip KStack M N) : CDDPDecision I J Ω KStrip KStack M N :=
  @ite _ (IsAcceptableOutsourcing ρ dCand.secondStage ∧ P.cddpObj dCand < P.cddpObj dInc)
    (Classical.propDecidable _) dCand dInc
lemma updateSCS4BIncumbent_def (ρ : ℝ) (dInc dCand : CDDPDecision I J Ω KStrip KStack M N) :
    P.updateSCS4BIncumbent ρ dInc dCand =
      @ite _ (IsAcceptableOutsourcing ρ dCand.secondStage ∧ P.cddpObj dCand < P.cddpObj dInc)
        (Classical.propDecidable _) dCand dInc := rfl
section IncumbentProps
variable {ρ : ℝ} {dInc dCand : CDDPDecision I J Ω KStrip KStack M N}
/-- `P.updateSCS4BIncumbent` preserves global `CDDP-TS` feasibility. -/
theorem isCDDPFeasible_updateSCS4BIncumbent
    (hInc : P.IsCDDPFeasible dInc) (hCand : P.IsCDDPFeasible dCand) :
    P.IsCDDPFeasible (P.updateSCS4BIncumbent ρ dInc dCand) := by
  rw [updateSCS4BIncumbent_def]
  by_cases h : IsAcceptableOutsourcing ρ dCand.secondStage ∧ P.cddpObj dCand < P.cddpObj dInc <;>
    [rw [ite_eq_left h]; rw [ite_eq_right h]] <;> assumption
/-- `P.updateSCS4BIncumbent` preserves `IsAcceptableOutsourcing ρ`. -/
theorem isAcceptableOutsourcing_updateSCS4BIncumbent
    (hInc : IsAcceptableOutsourcing ρ dInc.secondStage) :
    IsAcceptableOutsourcing ρ (P.updateSCS4BIncumbent ρ dInc dCand).secondStage := by
  rw [updateSCS4BIncumbent_def]
  by_cases h : IsAcceptableOutsourcing ρ dCand.secondStage ∧ P.cddpObj dCand < P.cddpObj dInc
  · rw [ite_eq_left h]; exact h.1
  · rw [ite_eq_right h]; exact hInc
/-- `P.updateSCS4BIncumbent` never increases `P.cddpObj`. -/
theorem cddpObj_updateSCS4BIncumbent_le (ρ : ℝ)
    (dInc dCand : CDDPDecision I J Ω KStrip KStack M N) :
    P.cddpObj (P.updateSCS4BIncumbent ρ dInc dCand) ≤ P.cddpObj dInc := by
  rw [updateSCS4BIncumbent_def]
  by_cases h : IsAcceptableOutsourcing ρ dCand.secondStage ∧ P.cddpObj dCand < P.cddpObj dInc
  · rw [ite_eq_left h]; exact h.2.le
  · rw [ite_eq_right h]
/-- When `dCand` is acceptable and strictly better, `P.updateSCS4BIncumbent` selects `dCand`. -/
theorem cddpObj_updateSCS4BIncumbent_lt
    (hAcc : IsAcceptableOutsourcing ρ dCand.secondStage) (hLt : P.cddpObj dCand < P.cddpObj dInc) :
    P.updateSCS4BIncumbent ρ dInc dCand = dCand ∧
      P.cddpObj (P.updateSCS4BIncumbent ρ dInc dCand) < P.cddpObj dInc := by
  have hEq : P.updateSCS4BIncumbent ρ dInc dCand = dCand := by
    rw [updateSCS4BIncumbent_def, ite_eq_left ⟨hAcc, hLt⟩]
  exact ⟨hEq, by rw [hEq]; exact hLt⟩
end IncumbentProps
end ZeroOutsourcingAndIncumbent
end CrossDockProblem

section CapacityLevelIncrement
variable {I J Ω : Type*} {nStrip : I → ℕ} {nStack : J → ℕ} {M N : Ω → Type*}
section LevelDefs
variable (Ic : Finset I) (Jc : Finset J)
  (kStrip : ∀ i : I, Fin (nStrip i + 1)) (kStack : ∀ j : J, Fin (nStack j + 1))
/-- Step 4 loop continuation condition: positive non-maximal level on `Ic` or `Jc`. -/
def CanIncrementClusterLevels : Prop :=
  (∃ i ∈ Ic, 0 < (kStrip i).val ∧ (kStrip i).val < nStrip i) ∨
    (∃ j ∈ Jc, 0 < (kStack j).val ∧ (kStack j).val < nStack j)
lemma canIncrementClusterLevels_def : CanIncrementClusterLevels Ic Jc kStrip kStack =
    ((∃ i ∈ Ic, 0 < (kStrip i).val ∧ (kStrip i).val < nStrip i) ∨
      (∃ j ∈ Jc, 0 < (kStack j).val ∧ (kStack j).val < nStack j)) := rfl
/-- Nonnegative integer variant counting remaining capacity-level headroom across `Ic` and `Jc`. -/
def clusterLevelDeficit : ℕ :=
  (∑ i ∈ Ic, (nStrip i - (kStrip i).val)) + (∑ j ∈ Jc, (nStack j - (kStack j).val))
lemma clusterLevelDeficit_def : clusterLevelDeficit Ic Jc kStrip kStack =
    (∑ i ∈ Ic, (nStrip i - (kStrip i).val)) + (∑ j ∈ Jc, (nStack j - (kStack j).val)) := rfl
@[simp, grind =] lemma clusterLevelDeficit_apply : clusterLevelDeficit Ic Jc kStrip kStack =
    (∑ i ∈ Ic, (nStrip i - (kStrip i).val)) + (∑ j ∈ Jc, (nStack j - (kStack j).val)) := rfl
/-- Global finite upper bound on `clusterLevelDeficit` independent of `(kStrip, kStack)`. -/
theorem clusterLevelDeficit_le :
    clusterLevelDeficit Ic Jc kStrip kStack ≤ (∑ i ∈ Ic, nStrip i) + (∑ j ∈ Jc, nStack j) :=
  add_le_add (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _)
    (Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _)
end LevelDefs
@[simp, grind =] lemma canIncrementClusterLevels_iff {Ic : Finset I} {Jc : Finset J}
    {kStrip : ∀ i : I, Fin (nStrip i + 1)} {kStack : ∀ j : J, Fin (nStack j + 1)} :
    CanIncrementClusterLevels Ic Jc kStrip kStack ↔
      (∃ i ∈ Ic, 0 < (kStrip i).val ∧ (kStrip i).val < nStrip i) ∨
        (∃ j ∈ Jc, 0 < (kStack j).val ∧ (kStack j).val < nStack j) := Iff.rfl
/-- Equivalence of `CanIncrementClusterLevels` with $0 < k \ne |\mathcal{K}|$. -/
theorem canIncrementClusterLevels_iff_ne {Ic : Finset I} {Jc : Finset J}
    {kStrip : ∀ i : I, Fin (nStrip i + 1)} {kStack : ∀ j : J, Fin (nStack j + 1)} :
    CanIncrementClusterLevels Ic Jc kStrip kStack ↔
      (∃ i ∈ Ic, 0 < (kStrip i).val ∧ (kStrip i).val ≠ nStrip i) ∨
        (∃ j ∈ Jc, 0 < (kStack j).val ∧ (kStack j).val ≠ nStack j) := by
  rw [canIncrementClusterLevels_iff]
  refine or_congr (exists_congr fun i ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
    (exists_congr fun j ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  · have hi := (kStrip i).isLt; omega
  · have hj := (kStack j).isLt; omega
/-- Step 4 strip-door capacity-level update incrementing positive levels on `Ic`. -/
noncomputable def incrementClusterStripLevel (Ic : Finset I) (step : I → ℕ)
    (kStrip : ∀ i : I, Fin (nStrip i + 1)) (i : I) : Fin (nStrip i + 1) :=
  @ite _ (i ∈ Ic ∧ 0 < (kStrip i).val) (Classical.propDecidable _)
    ⟨min ((kStrip i).val + step i) (nStrip i), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ (kStrip i)
lemma incrementClusterStripLevel_def (Ic : Finset I) (step : I → ℕ)
    (kStrip : ∀ i : I, Fin (nStrip i + 1)) (i : I) : incrementClusterStripLevel Ic step kStrip i =
      @ite _ (i ∈ Ic ∧ 0 < (kStrip i).val) (Classical.propDecidable _)
        ⟨min ((kStrip i).val + step i) (nStrip i), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        (kStrip i) := rfl
/-- Step 4 stack-door capacity-level update incrementing positive levels on `Jc`. -/
noncomputable def incrementClusterStackLevel (Jc : Finset J) (step : J → ℕ)
    (kStack : ∀ j : J, Fin (nStack j + 1)) (j : J) : Fin (nStack j + 1) :=
  incrementClusterStripLevel Jc step kStack j
lemma incrementClusterStackLevel_def (Jc : Finset J) (step : J → ℕ)
    (kStack : ∀ j : J, Fin (nStack j + 1)) (j : J) : incrementClusterStackLevel Jc step kStack j =
      @ite _ (j ∈ Jc ∧ 0 < (kStack j).val) (Classical.propDecidable _)
        ⟨min ((kStack j).val + step j) (nStack j), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
        (kStack j) := rfl
/-- Pointwise monotonicity of `incrementClusterStripLevel`. -/
theorem le_incrementClusterStripLevel (Ic : Finset I) (step : I → ℕ)
    (kStrip : ∀ i : I, Fin (nStrip i + 1)) (i : I) :
    kStrip i ≤ incrementClusterStripLevel Ic step kStrip i := by
  rw [incrementClusterStripLevel_def]
  by_cases h : i ∈ Ic ∧ 0 < (kStrip i).val
  · rw [ite_eq_left h, Fin.le_def]; have hi := (kStrip i).isLt
    exact le_min (Nat.le_add_right _ _) (by omega)
  · rw [ite_eq_right h]
/-- Pointwise monotonicity of `incrementClusterStackLevel`. -/
theorem le_incrementClusterStackLevel (Jc : Finset J) (step : J → ℕ)
    (kStack : ∀ j : J, Fin (nStack j + 1)) (j : J) :
    kStack j ≤ incrementClusterStackLevel Jc step kStack j :=
  le_incrementClusterStripLevel Jc step kStack j
/-- `incrementClusterStripLevel` preserves basic capacity level `0` in both directions. -/
theorem incrementClusterStripLevel_eq_zero_iff (Ic : Finset I) (step : I → ℕ)
    (kStrip : ∀ i : I, Fin (nStrip i + 1)) (i : I) :
    incrementClusterStripLevel Ic step kStrip i = 0 ↔ kStrip i = 0 := by
  refine ⟨fun hZero ↦ Fin.ext (Nat.eq_zero_of_le_zero
    (Fin.le_def.mp (hZero ▸ le_incrementClusterStripLevel Ic step kStrip i))), fun hZero ↦ ?_⟩
  rw [incrementClusterStripLevel_def,
    ite_eq_right (fun h ↦ by rw [hZero, Fin.val_zero] at h; exact Nat.lt_irrefl 0 h.2), hZero]
/-- `incrementClusterStackLevel` preserves basic capacity level `0` in both directions. -/
theorem incrementClusterStackLevel_eq_zero_iff (Jc : Finset J) (step : J → ℕ)
    (kStack : ∀ j : J, Fin (nStack j + 1)) (j : J) :
    incrementClusterStackLevel Jc step kStack j = 0 ↔ kStack j = 0 :=
  incrementClusterStripLevel_eq_zero_iff Jc step kStack j
/-- **Strict Variant Decrease**: positive steps strictly decrease `clusterLevelDeficit`. -/
theorem clusterLevelDeficit_increment_lt {Ic : Finset I} {Jc : Finset J}
    {stepS : I → ℕ} {stepR : J → ℕ}
    {kStrip : ∀ i : I, Fin (nStrip i + 1)} {kStack : ∀ j : J, Fin (nStack j + 1)}
    (hCan : CanIncrementClusterLevels Ic Jc kStrip kStack)
    (hStepS : ∀ i ∈ Ic, 1 ≤ stepS i) (hStepR : ∀ j ∈ Jc, 1 ≤ stepR j) :
    clusterLevelDeficit Ic Jc (incrementClusterStripLevel Ic stepS kStrip)
      (incrementClusterStackLevel Jc stepR kStack) < clusterLevelDeficit Ic Jc kStrip kStack := by
  have hLeS : ∀ i ∈ Ic, nStrip i - (incrementClusterStripLevel Ic stepS kStrip i).val ≤
      nStrip i - (kStrip i).val := fun i _ ↦
    Nat.sub_le_sub_left (Fin.le_def.mp (le_incrementClusterStripLevel Ic stepS kStrip i)) _
  have hLeR : ∀ j ∈ Jc, nStack j - (incrementClusterStackLevel Jc stepR kStack j).val ≤
      nStack j - (kStack j).val := fun j _ ↦
    Nat.sub_le_sub_left (Fin.le_def.mp (le_incrementClusterStackLevel Jc stepR kStack j)) _
  rw [clusterLevelDeficit_apply, clusterLevelDeficit_apply]
  rcases canIncrementClusterLevels_iff.mp hCan with ⟨i₀, hi₀, hPos, hLt⟩ | ⟨j₀, hj₀, hPos, hLt⟩
  · refine Nat.add_lt_add_of_lt_of_le (Finset.sum_lt_sum hLeS ⟨i₀, hi₀, ?_⟩)
      (Finset.sum_le_sum hLeR)
    rw [incrementClusterStripLevel_def, ite_eq_left ⟨hi₀, hPos⟩]
    change nStrip i₀ - min _ _ < _; have h1 := hStepS i₀ hi₀; omega
  · refine Nat.add_lt_add_of_le_of_lt (Finset.sum_le_sum hLeS)
      (Finset.sum_lt_sum hLeR ⟨j₀, hj₀, ?_⟩)
    rw [incrementClusterStackLevel_def, ite_eq_left ⟨hj₀, hPos⟩]
    change nStack j₀ - min _ _ < _; have h1 := hStepR j₀ hj₀; omega
/-- **Finite Termination Bound**: any `T`-step valid positive-step trajectory has
`T ≤ clusterLevelDeficit` and `T ≤ (∑ i ∈ Ic, nStrip i) + (∑ j ∈ Jc, nStack j)`. -/
theorem step_bound_of_clusterLevelIncrement_trajectory {T : ℕ} {Ic : Finset I} {Jc : Finset J}
    {stepS : Fin T → I → ℕ} {stepR : Fin T → J → ℕ}
    {kS : Fin (T + 1) → ∀ i, Fin (nStrip i + 1)} {kR : Fin (T + 1) → ∀ j, Fin (nStack j + 1)}
    (hStepS : ∀ t, ∀ i ∈ Ic, 1 ≤ stepS t i) (hStepR : ∀ t, ∀ j ∈ Jc, 1 ≤ stepR t j)
    (hCan : ∀ t : Fin T, CanIncrementClusterLevels Ic Jc (kS t.castSucc) (kR t.castSucc))
    (hNextS : ∀ t : Fin T, kS t.succ = incrementClusterStripLevel Ic (stepS t) (kS t.castSucc))
    (hNextR : ∀ t : Fin T, kR t.succ = incrementClusterStackLevel Jc (stepR t) (kR t.castSucc)) :
    T ≤ clusterLevelDeficit Ic Jc (kS 0) (kR 0) ∧
      T ≤ (∑ i ∈ Ic, nStrip i) + (∑ j ∈ Jc, nStack j) := by
  have hInd : ∀ (s : ℕ) (hs : s ≤ T), clusterLevelDeficit Ic Jc (kS ⟨s, Nat.lt_succ_of_le hs⟩)
      (kR ⟨s, Nat.lt_succ_of_le hs⟩) + s ≤ clusterLevelDeficit Ic Jc (kS 0) (kR 0) := by
    intro s; induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs; let t : Fin T := ⟨s, hs⟩
      have hSuccS : kS ⟨s + 1, Nat.lt_succ_of_le hs⟩ = kS t.succ := rfl
      have hSuccR : kR ⟨s + 1, Nat.lt_succ_of_le hs⟩ = kR t.succ := rfl
      have hLt := clusterLevelDeficit_increment_lt (hCan t) (hStepS t) (hStepR t)
      rw [← hNextS t, ← hNextR t, ← hSuccS, ← hSuccR] at hLt
      have hPrev := ih (Nat.le_of_succ_le hs)
      change clusterLevelDeficit Ic Jc (kS t.castSucc) (kR t.castSucc) + s ≤ _ at hPrev; omega
  have hT : T ≤ clusterLevelDeficit Ic Jc (kS 0) (kR 0) := by have hEnd := hInd T le_rfl; omega
  exact ⟨hT, hT.trans (clusterLevelDeficit_le Ic Jc (kS 0) (kR 0))⟩
private lemma cap_le_of_increment {L : Type*} {nL : L → ℕ} {cap : ∀ l, Fin (nL l + 1) → ℝ}
    (hOrd : ∀ (l : L) {k k' : Fin (nL l + 1)}, 1 ≤ k.val → k < k' → cap l k < cap l k')
    (Lc : Finset L) (step : L → ℕ) (kL : ∀ l : L, Fin (nL l + 1)) (l : L) :
    cap l (kL l) ≤ cap l (incrementClusterStripLevel Lc step kL l) := by
  rcases eq_or_lt_of_le (le_incrementClusterStripLevel Lc step kL l) with hEq | hLt
  · rw [hEq]
  · refine (hOrd l (Nat.one_le_iff_ne_zero.mpr fun hVal0 ↦ ?_) hLt).le
    have hk0 : kL l = 0 := Fin.ext hVal0
    have hInc0 := (incrementClusterStripLevel_eq_zero_iff Lc step kL l).mpr hk0
    rw [hk0, hInc0] at hLt; exact lt_irrefl _ hLt

namespace CrossDockProblem
variable (P : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1))
  (fun j ↦ Fin (nStack j + 1)) M N)
/-- Under `P.HasOrderedPositiveLevels`, `incrementClusterStripLevel` preserves or raises $S$. -/
theorem S_le_of_incrementClusterStripLevel (hOrd : P.HasOrderedPositiveLevels)
    (Ic : Finset I) (stepS : I → ℕ) (kStrip : ∀ i : I, Fin (nStrip i + 1)) (i : I) :
    P.S i (kStrip i) ≤ P.S i (incrementClusterStripLevel Ic stepS kStrip i) :=
  cap_le_of_increment (fun _ _ _ ↦ hOrd.s_lt) Ic stepS kStrip i
/-- Under `P.HasOrderedPositiveLevels`, `incrementClusterStackLevel` preserves or raises $R$. -/
theorem R_le_of_incrementClusterStackLevel (hOrd : P.HasOrderedPositiveLevels)
    (Jc : Finset J) (stepR : J → ℕ) (kStack : ∀ j : J, Fin (nStack j + 1)) (j : J) :
    P.R j (kStack j) ≤ P.R j (incrementClusterStackLevel Jc stepR kStack j) :=
  cap_le_of_increment (fun _ _ _ ↦ hOrd.r_lt) Jc stepR kStack j
section SubmodelMono
variable [Fintype I] [Fintype J] {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
/-- Step 4 capacity-level increments preserve or enlarge scenario $\omega$-submodel feasibility. -/
theorem scenarioSubmodelFeasibleSet_subset_increment (hOrd : P.HasOrderedPositiveLevels)
    (hDS : ∀ i : I, P.DStrip ω i ≤ 1) (hDR : ∀ j : J, P.DStack ω j ≤ 1)
    (Ic : Finset I) (Jc : Finset J) (stepS : I → ℕ) (stepR : J → ℕ)
    (kStrip : ∀ i : I, Fin (nStrip i + 1)) (kStack : ∀ j : J, Fin (nStack j + 1)) :
    P.scenarioSubmodelFeasibleSet kStrip kStack ω ⊆ P.scenarioSubmodelFeasibleSet
      (incrementClusterStripLevel Ic stepS kStrip)
      (incrementClusterStackLevel Jc stepR kStack) ω :=
  P.scenarioSubmodelFeasibleSet_mono ω
    (fun i ↦ mul_le_mul_of_nonneg_left
      (P.S_le_of_incrementClusterStripLevel hOrd Ic stepS kStrip i) (sub_nonneg.mpr (hDS i)))
    (fun j ↦ mul_le_mul_of_nonneg_left
      (P.R_le_of_incrementClusterStackLevel hOrd Jc stepR kStack j) (sub_nonneg.mpr (hDR j)))
/-- Step 4 capacity-level increments never increase $z_2^\omega$ on nonempty scenario submodels. -/
theorem scenarioSubmodelOptVal_increment_le (hOrd : P.HasOrderedPositiveLevels)
    (hDS : ∀ i : I, P.DStrip ω i ≤ 1) (hDR : ∀ j : J, P.DStack ω j ≤ 1)
    (Ic : Finset I) (Jc : Finset J) (stepS : I → ℕ) (stepR : J → ℕ)
    {kStrip : ∀ i : I, Fin (nStrip i + 1)} {kStack : ∀ j : J, Fin (nStack j + 1)}
    (hNe : (P.scenarioSubmodelFeasibleSet kStrip kStack ω).Nonempty) :
    P.scenarioSubmodelOptVal (incrementClusterStripLevel Ic stepS kStrip)
      (incrementClusterStackLevel Jc stepR kStack) ω ≤
      P.scenarioSubmodelOptVal kStrip kStack ω :=
  P.scenarioSubmodelOptVal_antitone ω hNe
    (fun i ↦ mul_le_mul_of_nonneg_left
      (P.S_le_of_incrementClusterStripLevel hOrd Ic stepS kStrip i) (sub_nonneg.mpr (hDS i)))
    (fun j ↦ mul_le_mul_of_nonneg_left
      (P.R_le_of_incrementClusterStackLevel hOrd Jc stepR kStack j) (sub_nonneg.mpr (hDR j)))
end SubmodelMono
end CrossDockProblem
end CapacityLevelIncrement
end Step4OutsourcingAndRefinement

/-! ### 4. Step 5 optimality gap $GAP\%$ and Section 6.2–6.3 goodness ratio $GR(\overline{z})$ -/

section OptimalityGapAndGoodnessRatio
/-- Percentage optimality gap $GAP\% = 100 \cdot (\overline{z} - \underline{z}) / \overline{z}$. -/
noncomputable def percentageOptimalityGap (zBar zUnder : ℝ) : ℝ := 100 * ((zBar - zUnder) / zBar)
lemma percentageOptimalityGap_def (zBar zUnder : ℝ) :
    percentageOptimalityGap zBar zUnder = 100 * ((zBar - zUnder) / zBar) := rfl
@[simp, grind =] lemma percentageOptimalityGap_apply (zBar zUnder : ℝ) :
    percentageOptimalityGap zBar zUnder = 100 * ((zBar - zUnder) / zBar) := rfl
/-- Exact bridge `percentageOptimalityGap zBar zUnder = 100 * relativeOptimalityGap zBar zUnder`. -/
theorem percentageOptimalityGap_eq_mul_relativeOptimalityGap (zBar zUnder : ℝ) :
    percentageOptimalityGap zBar zUnder = 100 * Optimization.relativeOptimalityGap zBar zUnder := by
  rw [percentageOptimalityGap_apply, Optimization.relativeOptimalityGap_apply]
/-- Zero percentage optimality gap when upper and lower bounds coincide. -/
theorem percentageOptimalityGap_self (zBar : ℝ) : percentageOptimalityGap zBar zBar = 0 := by
  rw [percentageOptimalityGap_apply, sub_self, zero_div, mul_zero]
/-- Nonnegativity of `percentageOptimalityGap zBar zUnder` when `0 < zBar` and `zUnder ≤ zBar`. -/
theorem percentageOptimalityGap_nonneg {zBar zUnder : ℝ} (hz : 0 < zBar) (hLe : zUnder ≤ zBar) :
    0 ≤ percentageOptimalityGap zBar zUnder := by
  rw [percentageOptimalityGap_eq_mul_relativeOptimalityGap]
  exact mul_nonneg (by norm_num) (Optimization.relativeOptimalityGap_nonneg hz hLe)
/-- Tightening `lb₁ ≤ lb₂` monotonically decreases `percentageOptimalityGap` for `0 < zBar`. -/
theorem percentageOptimalityGap_antitone_right {zBar lb₁ lb₂ : ℝ} (hz : 0 < zBar)
    (hLe : lb₁ ≤ lb₂) : percentageOptimalityGap zBar lb₂ ≤ percentageOptimalityGap zBar lb₁ := by
  rw [percentageOptimalityGap_apply, percentageOptimalityGap_apply]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hz.le) (by norm_num)
/-- Best-of-two lower-bound identity for $\max\{\underline{z}, \underline{\underline{z}}\}$. -/
theorem percentageOptimalityGap_max_right {zBar lb₁ lb₂ : ℝ} (hz : 0 < zBar) :
    percentageOptimalityGap zBar (max lb₁ lb₂) =
      min (percentageOptimalityGap zBar lb₁) (percentageOptimalityGap zBar lb₂) := by
  rcases le_total lb₁ lb₂ with h | h <;>
    [rw [max_eq_right h, min_eq_right (percentageOptimalityGap_antitone_right hz h)];
      rw [max_eq_left h, min_eq_left (percentageOptimalityGap_antitone_right hz h)]]
/-- Goodness ratio $GR(\overline{z}) = \overline{z} / \overline{z}_{CPX}$. -/
noncomputable def goodnessRatio (zBar zBarCPX : ℝ) : ℝ := zBar / zBarCPX
lemma goodnessRatio_def (zBar zBarCPX : ℝ) : goodnessRatio zBar zBarCPX = zBar / zBarCPX := rfl
@[simp, grind =] lemma goodnessRatio_apply (zBar zBarCPX : ℝ) :
    goodnessRatio zBar zBarCPX = zBar / zBarCPX := rfl
/-- Strict positivity of `goodnessRatio zBar zBarCPX` for positive incumbent objectives. -/
theorem goodnessRatio_pos {zBar zBarCPX : ℝ} (hz : 0 < zBar) (hCPX : 0 < zBarCPX) :
    0 < goodnessRatio zBar zBarCPX := by rw [goodnessRatio_apply]; exact div_pos hz hCPX
/-- For `0 < zBarCPX`, `goodnessRatio zBar zBarCPX < 1` iff `zBar < zBarCPX`. -/
theorem goodnessRatio_lt_one_iff {zBar zBarCPX : ℝ} (hCPX : 0 < zBarCPX) :
    goodnessRatio zBar zBarCPX < 1 ↔ zBar < zBarCPX := by rw [goodnessRatio_apply, div_lt_one hCPX]
/-- For `0 < zBarCPX`, `goodnessRatio zBar zBarCPX = 1` iff `zBar = zBarCPX`. -/
theorem goodnessRatio_eq_one_iff {zBar zBarCPX : ℝ} (hCPX : 0 < zBarCPX) :
    goodnessRatio zBar zBarCPX = 1 ↔ zBar = zBarCPX := by
  rw [goodnessRatio_apply, div_eq_one_iff_eq hCPX.ne']
/-- For `0 < zBarCPX`, `1 < goodnessRatio zBar zBarCPX` iff `zBarCPX < zBar`. -/
theorem one_lt_goodnessRatio_iff {zBar zBarCPX : ℝ} (hCPX : 0 < zBarCPX) :
    1 < goodnessRatio zBar zBarCPX ↔ zBarCPX < zBar := by rw [goodnessRatio_apply, one_lt_div hCPX]

namespace CrossDockProblem
section FirstStageBounds
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
/-- Existence of a first-stage feasible design automatically implies $0 \le \overline{I}$. -/
theorem IsFirstStageFeasible.iBar_nonneg {P : CrossDockProblem I J Ω KStrip KStack M N}
    {fs : FirstStageDesign I J KStrip KStack} (h : P.IsFirstStageFeasible fs) : 0 ≤ P.IBar :=
  (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
    (h.strip_binary i k).nonneg).trans h.strip_cover
/-- Existence of a first-stage feasible design automatically implies $0 \le \overline{J}$. -/
theorem IsFirstStageFeasible.jBar_nonneg {P : CrossDockProblem I J Ω KStrip KStack M N}
    {fs : FirstStageDesign I J KStrip KStack} (h : P.IsFirstStageFeasible fs) : 0 ≤ P.JBar :=
  (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
    (h.stack_binary j k).nonneg).trans h.stack_cover
end FirstStageBounds

section GapCertificates
private lemma gap_certificate_of_lb {zBar zOpt lb : ℝ} (hPos : 0 < zBar) (hOptLe : zOpt ≤ zBar)
    (hLb : lb ≤ zOpt) :
    0 ≤ percentageOptimalityGap zBar zOpt ∧
      percentageOptimalityGap zBar zOpt ≤ percentageOptimalityGap zBar lb ∧
      zBar - zOpt ≤ (percentageOptimalityGap zBar lb / 100) * zBar := by
  have hRhsEq : (percentageOptimalityGap zBar lb / 100) * zBar = zBar - lb := by
    rw [percentageOptimalityGap_apply, mul_div_cancel_left₀ _ (by norm_num : (100 : ℝ) ≠ 0),
      div_mul_cancel₀ _ hPos.ne']
  exact ⟨percentageOptimalityGap_nonneg hPos hOptLe,
    percentageOptimalityGap_antitone_right hPos hLb, by rw [hRhsEq]; linarith⟩

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
/-- **End-to-End SCS4B Option 1 Optimality Gap Certificate** against $z^*$ using $\underline{z}$. -/
theorem scs4b_option1_gap_certificate (P : CrossDockProblem I J Ω KStrip KStack M N)
    {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    {dInc : CDDPDecision I J Ω KStrip KStack M N}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart : Optimization.IsScenarioDisjointCover clusters)
    (hdInc : P.IsCDDPFeasible dInc) (hPos : 0 < P.cddpObj dInc) :
    0 ≤ percentageOptimalityGap (P.cddpObj dInc) P.cddpOptVal ∧
      percentageOptimalityGap (P.cddpObj dInc) P.cddpOptVal ≤
        percentageOptimalityGap (P.cddpObj dInc) (P.cdOption1LB clusters) ∧
      P.cddpObj dInc - P.cddpOptVal ≤
        (percentageOptimalityGap (P.cddpObj dInc) (P.cdOption1LB clusters) / 100) *
          P.cddpObj dInc :=
  gap_certificate_of_lb hPos (P.cddpOptVal_le_cddpObj hdInc)
    (P.cdOption1LB_le_cddpOptVal hw hCost hPart
      hdInc.firstStage_feasible.iBar_nonneg hdInc.firstStage_feasible.jBar_nonneg)
/-- **End-to-End SCS4B Option 2 Optimality Gap Certificate** against $z^*$ using
$\underline{\underline{z}}$. -/
theorem scs4b_option2_gap_certificate (P : CrossDockProblem I J Ω KStrip KStack M N)
    {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    {dInc : CDDPDecision I J Ω KStrip KStack M N}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart : Optimization.IsScenarioDisjointCover clusters)
    (hdInc : P.IsCDDPFeasible dInc) (hPos : 0 < P.cddpObj dInc) :
    0 ≤ percentageOptimalityGap (P.cddpObj dInc) P.cddpOptVal ∧
      percentageOptimalityGap (P.cddpObj dInc) P.cddpOptVal ≤
        percentageOptimalityGap (P.cddpObj dInc) (P.cdOption2LB clusters) ∧
      P.cddpObj dInc - P.cddpOptVal ≤
        (percentageOptimalityGap (P.cddpObj dInc) (P.cdOption2LB clusters) / 100) *
          P.cddpObj dInc :=
  gap_certificate_of_lb hPos (P.cddpOptVal_le_cddpObj hdInc)
    (P.cdOption2LB_le_cddpOptVal hw hCost hPart
      hdInc.firstStage_feasible.iBar_nonneg hdInc.firstStage_feasible.jBar_nonneg)
/-- **Best-of-Two SCS4B Optimality Gap Certificate** for
$\underline{z}' = \max\{\underline{z}, \underline{\underline{z}}\}$ across scenario partitions
`clusters₁` and `clusters₂`. -/
theorem scs4b_bestOfTwo_gap_certificate (P : CrossDockProblem I J Ω KStrip KStack M N)
    {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω}
    {dInc : CDDPDecision I J Ω KStrip KStack M N}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart₁ : Optimization.IsScenarioDisjointCover clusters₁)
    (hPart₂ : Optimization.IsScenarioDisjointCover clusters₂)
    (hdInc : P.IsCDDPFeasible dInc) (hPos : 0 < P.cddpObj dInc) :
    P.cdBestLowerBound clusters₁ clusters₂ ≤ P.cddpOptVal ∧
      percentageOptimalityGap (P.cddpObj dInc) P.cddpOptVal ≤
        percentageOptimalityGap (P.cddpObj dInc) (P.cdBestLowerBound clusters₁ clusters₂) ∧
      percentageOptimalityGap (P.cddpObj dInc) (P.cdBestLowerBound clusters₁ clusters₂) =
        min (percentageOptimalityGap (P.cddpObj dInc) (P.cdOption1LB clusters₁))
          (percentageOptimalityGap (P.cddpObj dInc) (P.cdOption2LB clusters₂)) ∧
      P.cddpObj dInc - P.cddpOptVal ≤
        (percentageOptimalityGap (P.cddpObj dInc)
          (P.cdBestLowerBound clusters₁ clusters₂) / 100) * P.cddpObj dInc := by
  have hBest := P.cdBestLowerBound_le_cddpOptVal hw hCost hPart₁ hPart₂
    hdInc.firstStage_feasible.iBar_nonneg hdInc.firstStage_feasible.jBar_nonneg
  have hCert := gap_certificate_of_lb hPos (P.cddpOptVal_le_cddpObj hdInc) hBest
  have hMin : percentageOptimalityGap (P.cddpObj dInc) (P.cdBestLowerBound clusters₁ clusters₂) =
      min (percentageOptimalityGap (P.cddpObj dInc) (P.cdOption1LB clusters₁))
        (percentageOptimalityGap (P.cddpObj dInc) (P.cdOption2LB clusters₂)) := by
    rw [P.cdBestLowerBound_apply, percentageOptimalityGap_max_right hPos]
  exact ⟨hBest, hCert.2.1, hMin, hCert.2.2⟩
end GapCertificates
end CrossDockProblem
end OptimalityGapAndGoodnessRatio

/-! ### 5. Concrete end-to-end SCS4B witnesses on `twoDoorExampleProblem` -/

section ConcreteWitness
/-- End-to-end verification of `SCS4B` zero-outsourcing acceptance, strict incumbent objective
positivity, and singleton Option 1 percentage optimality gap bounds on `twoDoorExampleProblem`. -/
theorem twoDoorExample_scs4b_witness :
    outsourcingSum twoDoorExampleDecision.secondStage = 0 ∧
      IsAcceptableOutsourcing 0 twoDoorExampleDecision.secondStage ∧
      0 < twoDoorExampleProblem.cddpObj twoDoorExampleDecision ∧
      0 ≤ percentageOptimalityGap (twoDoorExampleProblem.cddpObj twoDoorExampleDecision)
        twoDoorExampleProblem.cddpOptVal ∧
      percentageOptimalityGap (twoDoorExampleProblem.cddpObj twoDoorExampleDecision)
        twoDoorExampleProblem.cddpOptVal ≤
        percentageOptimalityGap (twoDoorExampleProblem.cddpObj twoDoorExampleDecision)
          (twoDoorExampleProblem.cdOption1LB (Optimization.singletonPartition (Fin 2))) := by
  rcases twoDoorExample_witness with ⟨_, hCost, hWt, hFeas, hNonOut, _, _⟩
  have hAcc := (CrossDockProblem.isAcceptableOutsourcing_zero_iff_not_isOutsourcingDecision
    hFeas).mpr hNonOut
  have hBin : ∀ ω : Fin 2, IsBinary (twoDoorExampleDecision.secondStage ω).α0 ∧
      IsBinary (twoDoorExampleDecision.secondStage ω).β0 :=
    fun ω ↦ ⟨(hFeas.secondStage_feasible ω).α0_binary, (hFeas.secondStage_feasible ω).β0_binary⟩
  have hFsPos : 0 < twoDoorExampleProblem.firstStageCost twoDoorExampleDecision.firstStage := by
    rw [CrossDockProblem.firstStageCost_apply]; simp only [Fin.sum_univ_two, Fin.sum_univ_three]
    change (0 : ℝ) < ((1000 * 0 + 10 * 1 + 25 * 0) + (1000 * 0 + 10 * 0 + 25 * 1)) +
      ((1000 * 0 + 12 * 1 + 28 * 0) + (1000 * 0 + 12 * 0 + 28 * 1)); norm_num
  have hRecNonneg : 0 ≤ ∑ ω : Fin 2, twoDoorExampleProblem.w ω *
      twoDoorExampleProblem.scenarioRecourseCost ω (twoDoorExampleDecision.secondStage ω) := by
    refine Finset.sum_nonneg fun ω _ ↦ mul_nonneg ((CrossDockProblem.hasScenarioWeights_iff.mp
      hWt).1 ω) ?_
    have hSs := hFeas.secondStage_feasible ω
    rw [CrossDockProblem.scenarioRecourseCost_apply,
      twoDoorExampleProblem.scenarioOutsourceCost_eq_zero_of_not_isScenarioOutsourcing hSs
        (fun hOut ↦ hNonOut (isOutsourcingDecision_iff.mpr ⟨ω, hOut⟩)),
      zero_add, CrossDockProblem.scenarioQuadCost_apply]
    refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg ?_ (hSs.x_binary m i).nonneg) (hSs.y_binary n j).nonneg
    fin_cases ω <;> fin_cases m <;> fin_cases n <;> rcases i with _ | i <;> rcases j with _ | j <;>
      (try fin_cases i) <;> (try fin_cases j) <;>
      first | (change (0 : ℝ) ≤ 10000; norm_num)
            | (change (0 : ℝ) ≤ (if _ then _ else _) * _; norm_num)
  have hObjPos : 0 < twoDoorExampleProblem.cddpObj twoDoorExampleDecision := by
    rw [twoDoorExampleProblem.cddpObj_eq_firstStageCost_add_expectedRecourse]; linarith
  have hCert := twoDoorExampleProblem.scs4b_option1_gap_certificate hWt hCost
    (Optimization.isScenarioDisjointCover_singletonPartition _) hFeas hObjPos
  exact ⟨(isAcceptableOutsourcing_zero_iff hBin).mp hAcc, hAcc, hObjPos, hCert.1, hCert.2.1⟩
/-- Concrete Step 4 capacity-level increment witness on `twoDoorExampleProblem` at `(1, 2)`. -/
theorem twoDoorExample_increment_witness :
    let k0 : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 1 else 2
    let kS := incrementClusterStripLevel (nStrip := fun _ ↦ 2) Finset.univ (fun _ ↦ 1) k0
    let kR := incrementClusterStackLevel (nStack := fun _ ↦ 2) Finset.univ (fun _ ↦ 1) k0
    CanIncrementClusterLevels (nStrip := fun _ ↦ 2) (nStack := fun _ ↦ 2)
      Finset.univ Finset.univ k0 k0 ∧
      clusterLevelDeficit Finset.univ Finset.univ kS kR <
        clusterLevelDeficit Finset.univ Finset.univ k0 k0 ∧
      ∀ ω : Fin 2, twoDoorExampleProblem.scenarioSubmodelOptVal kS kR ω ≤
        twoDoorExampleProblem.scenarioSubmodelOptVal k0 k0 ω := by
  intro k0 kS kR; rcases twoDoorExample_witness with ⟨hOrd, _, _, _, _, _, _⟩
  have hCan : CanIncrementClusterLevels (nStrip := fun _ ↦ 2) (nStack := fun _ ↦ 2)
      Finset.univ Finset.univ k0 k0 := Or.inl ⟨0, Finset.mem_univ 0, by decide, by decide⟩
  refine ⟨hCan, clusterLevelDeficit_increment_lt hCan (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl),
    fun ω ↦ ?_⟩
  have hDS : ∀ i : Fin 2, twoDoorExampleProblem.DStrip ω i ≤ 1 := fun i ↦ by
    fin_cases ω <;> fin_cases i <;>
      first | (change (0 : ℝ) ≤ 1; norm_num) | (change (1 / 2 : ℝ) ≤ 1; norm_num)
  have hS0 : ∀ (i : Fin 2) (k : Fin 3), 0 ≤ twoDoorExampleProblem.S i k := fun i k ↦ by
    fin_cases i <;> fin_cases k <;>
      first | (change (0 : ℝ) ≤ 10; norm_num) | (change (0 : ℝ) ≤ 4; norm_num)
            | (change (0 : ℝ) ≤ 8; norm_num)
  exact twoDoorExampleProblem.scenarioSubmodelOptVal_increment_le hOrd hDS hDS
    Finset.univ Finset.univ (fun _ ↦ 1) (fun _ ↦ 1)
    (twoDoorExampleProblem.scenarioSubmodelFeasibleSet_nonempty k0 k0 ω
      (fun i ↦ mul_nonneg (sub_nonneg.mpr (hDS i)) (hS0 i (k0 i)))
      (fun j ↦ mul_nonneg (sub_nonneg.mpr (hDS j)) (hS0 j (k0 j))))

/-- Concrete two-door, two-scenario `CrossDockProblem` instance for Step 3 active-door pruning:
door `1` is fully disrupted in scenario `0` (`clusterStripDoors {0} = {0}`) while door `0` is
half-disrupted in scenario `1` (`0 ∉ eligStrip 1 0`) and door `1` has positive-level installation
costs `500, 600`. -/
noncomputable def step3ErratumProblem :
    CrossDockProblem (Fin 2) (Fin 2) (Fin 2)
      (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  E i j := if i = j then 1 else 3
  S _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  R _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  IBar := 3
  JBar := 3
  FStrip i k := if i = 0 then (if k = 0 then 1000 else if k = 1 then 10 else 25)
    else (if k = 0 then 1000 else if k = 1 then 500 else 600)
  FStack _ k := if k = 0 then 1000 else if k = 1 then 12 else 28
  F0 := 10000
  w ω := if ω = 0 then 2 / 5 else 3 / 5
  H ω m n :=
    if ω = 0 then
      if m = 0 then (if n = 0 then 3 else 2) else (if n = 0 then 1 else 2)
    else
      if m = 0 then (if n = 0 then 2 else 4) else (if n = 0 then 1 else 1)
  DStrip ω i := if ω = 0 ∧ i = 1 then 1 else if ω = 1 ∧ i = 0 then 1 / 2 else 0
  DStack ω j := if ω = 0 ∧ j = 1 then 1 else if ω = 1 ∧ j = 0 then 1 / 2 else 0
  G ω m i n j :=
    match i, j with
    | some i', some j' =>
      (if i' = j' then 1 else 3) *
        (if ω = 0 then
          if m = 0 then (if n = 0 then 3 else 2) else (if n = 0 then 1 else 2)
        else
          if m = 0 then (if n = 0 then 2 else 4) else (if n = 0 then 1 else 1))
    | _, _ => 10000

/-- Counterexample showing that in Step 3 (`\eqref{z_1}`–`\eqref{z-c}`, `CDDP-TS.tex` lines
604–617), if global basic capacities (`completedStripLevelZero`, `completedStackLevelZero`) are
enabled outside the active cluster door sets $\mathcal{I}^c, \mathcal{J}^c$ while $z_1^c$ sums only
over $\hat{\mathcal{I}}^c \subseteq \mathcal{I}^c$ and
$\hat{\mathcal{J}}^c \subseteq \mathcal{J}^c$, then optimal scenario $\omega$-submodel solutions
`secOpt` satisfy both `clusterPrunedInfraCost < prunedInfraCost` and $z^c < z^*$
(`clusterPrunedTotalCost < cddpOptVal`) on `step3ErratumProblem`. -/
theorem erratum_clusterPrunedInfraCost_lt_prunedInfraCost :
    let fs₀ : FirstStageDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) :=
      { α := fun i k ↦ if i = 0 ∧ k = 2 then 1 else 0
        β := fun j k ↦ if j = 0 ∧ k = 2 then 1 else 0 }
    let Ic := step3ErratumProblem.clusterStripDoors (Optimization.singletonPartition (Fin 2) 0)
    let Jc := step3ErratumProblem.clusterStackDoors (Optimization.singletonPartition (Fin 2) 0)
    let kS := completedStripLevelZero fs₀
    let kR := completedStackLevelZero fs₀
    step3ErratumProblem.HasOrderedPositiveLevels ∧
      step3ErratumProblem.HasNonnegInstallCosts ∧
      step3ErratumProblem.HasScenarioWeights ∧
      step3ErratumProblem.HasNonnegNetCapacities ∧
      step3ErratumProblem.IsFirstStageFeasible fs₀ ∧ Ic = {0} ∧ Jc = {0} ∧
      ∃ secOpt : Fin 2 → ScenarioAssignment (Fin 2) (Fin 2) (Fin 2) (Fin 2),
        (∀ ω, step3ErratumProblem.IsScenarioSubmodelFeasible kS kR ω (secOpt ω) ∧
          step3ErratumProblem.scenarioRecourseCost ω (secOpt ω) =
            step3ErratumProblem.scenarioSubmodelOptVal kS kR ω) ∧
        step3ErratumProblem.clusterPrunedInfraCost Ic Jc kS kR secOpt <
          step3ErratumProblem.prunedInfraCost kS kR secOpt ∧
        step3ErratumProblem.clusterPrunedTotalCost Ic Jc kS kR secOpt <
          step3ErratumProblem.cddpOptVal := by
  intro fs₀ Ic Jc kS kR
  have hOrd : step3ErratumProblem.HasOrderedPositiveLevels := by
    refine ⟨fun _ k k' hk hlt ↦ ?_, fun _ k k' hk hlt ↦ ?_⟩ <;>
      fin_cases k <;> fin_cases k' <;> simp_all [step3ErratumProblem] <;> norm_num
  have hWt : step3ErratumProblem.HasScenarioWeights :=
    ⟨fun ω ↦ by fin_cases ω <;> norm_num [step3ErratumProblem],
      by simp only [Fin.sum_univ_two, step3ErratumProblem]; norm_num⟩
  have hCost : step3ErratumProblem.HasNonnegInstallCosts :=
    ⟨fun i k ↦ by fin_cases i <;> fin_cases k <;> norm_num [step3ErratumProblem],
      fun j k ↦ by fin_cases j <;> fin_cases k <;> norm_num [step3ErratumProblem]⟩
  have hNet : step3ErratumProblem.HasNonnegNetCapacities :=
    ⟨fun ω i k ↦ by fin_cases ω <;> fin_cases i <;> fin_cases k <;>
        norm_num [step3ErratumProblem],
      fun ω j k ↦ by fin_cases ω <;> fin_cases j <;> fin_cases k <;>
        norm_num [step3ErratumProblem]⟩
  have hFs₀ : step3ErratumProblem.IsFirstStageFeasible fs₀ :=
    ⟨fun i ↦ by fin_cases i <;> simp only [Fin.sum_univ_three, fs₀] <;> norm_num,
      by simp only [Fin.sum_univ_two, Fin.sum_univ_three, step3ErratumProblem, fs₀]; norm_num,
      fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [fs₀],
      fun j ↦ by fin_cases j <;> simp only [Fin.sum_univ_three, fs₀] <;> norm_num,
      by simp only [Fin.sum_univ_two, Fin.sum_univ_three, step3ErratumProblem, fs₀]; norm_num,
      fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [fs₀]⟩
  have hIc : Ic = {0} := by
    ext i; simp only [Ic, CrossDockProblem.mem_clusterStripDoors_iff,
      Optimization.singletonPartition_apply, Finset.mem_singleton]
    fin_cases i
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, rfl, 0, step3ErratumProblem.mem_eligStrip_iff.mpr ⟨0, ?_⟩⟩⟩
      simp [Fin.sum_univ_two, CrossDockProblem.inVolume_apply, step3ErratumProblem]; norm_num
    · refine ⟨fun ⟨ω, hω, m, hm⟩ ↦ ?_, fun h ↦ by cases h⟩
      subst hω; rw [CrossDockProblem.mem_eligStrip_iff] at hm; rcases hm with ⟨k, hk⟩
      fin_cases m <;> fin_cases k <;>
        simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply,
          step3ErratumProblem] at hk <;> norm_num at hk
  have hJc : Jc = {0} := by
    ext j; simp only [Jc, CrossDockProblem.mem_clusterStackDoors_iff,
      Optimization.singletonPartition_apply, Finset.mem_singleton]
    fin_cases j
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨0, rfl, 0, step3ErratumProblem.mem_eligStack_iff.mpr ⟨0, ?_⟩⟩⟩
      simp [Fin.sum_univ_two, CrossDockProblem.outVolume_apply, step3ErratumProblem]; norm_num
    · refine ⟨fun ⟨ω, hω, n, hn⟩ ↦ ?_, fun h ↦ by cases h⟩
      subst hω; rw [CrossDockProblem.mem_eligStack_iff] at hn; rcases hn with ⟨k, hk⟩
      fin_cases n <;> fin_cases k <;>
        simp only [Fin.sum_univ_two, CrossDockProblem.outVolume_apply,
          step3ErratumProblem] at hk <;> norm_num at hk
  have hkS0 : kS 0 = 2 :=
    step3ErratumProblem.completedStripLevelZero_eq_of_eq_one hFs₀ (by simp [fs₀])
  have hkS1 : kS 1 = 0 :=
    CrossDockProblem.completedStripLevelZero_eq_zero_of_forall_zero fun k ↦ by simp [fs₀]
  have hkR0 : kR 0 = 2 :=
    step3ErratumProblem.completedStackLevelZero_eq_of_eq_one hFs₀ (by simp [fs₀])
  have hkR1 : kR 1 = 0 :=
    CrossDockProblem.completedStackLevelZero_eq_zero_of_forall_zero fun k ↦ by simp [fs₀]
  have hExOpt := fun ω : Fin 2 ↦ step3ErratumProblem.exists_scenarioSubmodel_optimal kS kR ω
    (fun i ↦ hNet.1 ω i (kS i)) (fun j ↦ hNet.2 ω j (kR j))
  let secOpt : Fin 2 → ScenarioAssignment (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    fun ω ↦ Classical.choose (hExOpt ω)
  have hOptSpec : ∀ ω, step3ErratumProblem.IsScenarioSubmodelFeasible kS kR ω (secOpt ω) ∧
      step3ErratumProblem.scenarioRecourseCost ω (secOpt ω) =
        step3ErratumProblem.scenarioSubmodelOptVal kS kR ω :=
    fun ω ↦ ⟨(Classical.choose_spec (hExOpt ω)).1, (Classical.choose_spec (hExOpt ω)).2.2⟩
  let secCand : ∀ _ : Fin 2, ScenarioAssignment (Fin 2) (Fin 2) (Fin 2) (Fin 2) := fun ω ↦
    { α0 := 0, β0 := 0
      x := fun _ i ↦ if i = some ω then 1 else 0
      y := fun _ j ↦ if j = some ω then 1 else 0 }
  have hCandFeas : ∀ ω : Fin 2,
      step3ErratumProblem.IsScenarioSubmodelFeasible kS kR ω (secCand ω) := fun ω ↦ by
    have hxZ : ∀ m i, i ∉ step3ErratumProblem.eligStripAug ω m → (secCand ω).x m i = 0 :=
      fun m i hi ↦ by
        rcases i with _ | i
        · exact absurd (step3ErratumProblem.none_mem_eligStripAug ω m) hi
        · fin_cases ω <;> fin_cases m <;> fin_cases i <;>
            first
            | (simp [secCand]; done)
            | (exfalso; apply hi
               rw [CrossDockProblem.some_mem_eligStripAug_iff, CrossDockProblem.mem_eligStrip_iff]
               refine ⟨0, ?_⟩
               simp [Fin.sum_univ_two, CrossDockProblem.inVolume_apply, step3ErratumProblem]
               norm_num)
    have hyZ : ∀ n j, j ∉ step3ErratumProblem.eligStackAug ω n → (secCand ω).y n j = 0 :=
      fun n j hj ↦ by
        rcases j with _ | j
        · exact absurd (step3ErratumProblem.none_mem_eligStackAug ω n) hj
        · fin_cases ω <;> fin_cases n <;> fin_cases j <;>
            first
            | (simp [secCand]; done)
            | (exfalso; apply hj
               rw [CrossDockProblem.some_mem_eligStackAug_iff, CrossDockProblem.mem_eligStack_iff]
               refine ⟨0, ?_⟩
               simp [Fin.sum_univ_two, CrossDockProblem.outVolume_apply, step3ErratumProblem]
               norm_num)
    refine ⟨fun i ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ ?_
        ).trans ?_,
      fun m ↦ ⟨by simp [secCand], ?_⟩,
      ⟨fun m i _ ↦ by by_cases hi : i = some ω <;> simp [secCand, hi], hxZ⟩,
      fun j ↦ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun n _ _ ↦ ?_
        ).trans ?_,
      fun n ↦ ⟨by simp [secCand], ?_⟩,
      ⟨fun n j _ ↦ by by_cases hj : j = some ω <;> simp [secCand, hj], hyZ⟩,
      ⟨isBinary_zero, isBinary_zero⟩⟩
    · fin_cases ω <;> fin_cases m <;> fin_cases i <;>
        simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply, step3ErratumProblem,
          secCand] <;> norm_num
    · fin_cases i
      · dsimp only; rw [Fin.zero_eta, hkS0]
        fin_cases ω <;> simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply,
          step3ErratumProblem, secCand] <;> norm_num
      · dsimp only; rw [Fin.mk_one, hkS1]
        fin_cases ω <;> simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply,
          step3ErratumProblem, secCand] <;> norm_num
    · refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hxZ m i hi).trans ?_
      rw [Fintype.sum_option]; fin_cases ω <;> simp [secCand]
    · fin_cases ω <;> fin_cases n <;> fin_cases j <;>
        simp only [Fin.sum_univ_two, CrossDockProblem.outVolume_apply, step3ErratumProblem,
          secCand] <;> norm_num
    · fin_cases j
      · dsimp only; rw [Fin.zero_eta, hkR0]
        fin_cases ω <;> simp only [Fin.sum_univ_two, CrossDockProblem.outVolume_apply,
          step3ErratumProblem, secCand] <;> norm_num
      · dsimp only; rw [Fin.mk_one, hkR1]
        fin_cases ω <;> simp only [Fin.sum_univ_two, CrossDockProblem.outVolume_apply,
          step3ErratumProblem, secCand] <;> norm_num
    · refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hyZ n j hj).trans ?_
      rw [Fintype.sum_option]; fin_cases ω <;> simp [secCand]
  have hInfraLe : step3ErratumProblem.clusterPrunedInfraCost Ic Jc kS kR secOpt ≤ 53 := by
    rw [step3ErratumProblem.clusterPrunedInfraCost_apply]
    have hSubI : usedClusterStripDoors Ic secOpt ⊆ {0} :=
      fun _ hi ↦ hIc ▸ (mem_usedClusterStripDoors_iff.mp hi).1
    have hSubJ : usedClusterStackDoors Jc secOpt ⊆ {0} :=
      fun _ hj ↦ hJc ▸ (mem_usedClusterStackDoors_iff.mp hj).1
    have hI53 : ∑ i ∈ usedClusterStripDoors Ic secOpt, step3ErratumProblem.FStrip i (kS i) ≤ 25 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSubI fun i _ _ ↦ hCost.1 i (kS i)).trans
        (by simp [hkS0, step3ErratumProblem])
    have hJ53 : ∑ j ∈ usedClusterStackDoors Jc secOpt, step3ErratumProblem.FStack j (kR j) ≤ 28 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSubJ fun j _ _ ↦ hCost.2 j (kR j)).trans
        (by simp [hkR0, step3ErratumProblem])
    linarith
  have hRecLe : ∀ ω : Fin 2, step3ErratumProblem.scenarioRecourseCost ω (secOpt ω) ≤ 8 := fun ω ↦ by
    rw [(hOptSpec ω).2]
    refine (step3ErratumProblem.scenarioSubmodelOptVal_le_recourseCost (hCandFeas ω)).trans ?_
    rw [CrossDockProblem.scenarioRecourseCost_apply, CrossDockProblem.scenarioOutsourceCost_apply,
      ((step3ErratumProblem.isScenarioSubmodelFeasible_iff_isSecondStageFeasible kS kR ω
        (secCand ω)).mp (hCandFeas ω)).scenarioQuadCost_eq_sum_univ]
    fin_cases ω <;>
      simp only [Fintype.sum_option, Fin.sum_univ_two, step3ErratumProblem, secCand] <;>
      norm_num
  have hTotLe : step3ErratumProblem.clusterPrunedTotalCost Ic Jc kS kR secOpt ≤ 61 := by
    rw [step3ErratumProblem.clusterPrunedTotalCost_apply, Fin.sum_univ_two]
    have h0 := hRecLe 0; have h1 := hRecLe 1
    have hw0 : step3ErratumProblem.w 0 = 2 / 5 := rfl
    have hw1 : step3ErratumProblem.w 1 = 3 / 5 := rfl
    rw [hw0, hw1]; linarith
  have hOptGe : 500 ≤ step3ErratumProblem.cddpOptVal := by
    refine le_csInf ((step3ErratumProblem.cddpFeasibleSet_nonempty
      (by norm_num [step3ErratumProblem])
      (by norm_num [step3ErratumProblem])).image step3ErratumProblem.cddpObj) ?_
    rintro _ ⟨d, hd, rfl⟩
    have hFsNN : 0 ≤ step3ErratumProblem.firstStageCost d.firstStage :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hCost.1 i k) (hd.1.strip_binary i k).nonneg)
        (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hCost.2 j k) (hd.1.stack_binary j k).nonneg)
    have hRecNN : ∀ ω : Fin 2,
        0 ≤ step3ErratumProblem.scenarioRecourseCost ω (d.secondStage ω) := fun ω ↦ by
      have hSs := hd.2 ω
      refine add_nonneg (mul_nonneg (by norm_num [step3ErratumProblem])
        (add_nonneg hSs.α0_binary.nonneg hSs.β0_binary.nonneg)) ?_
      rw [CrossDockProblem.scenarioQuadCost_apply]
      refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg ?_ (hSs.x_binary m i).nonneg) (hSs.y_binary n j).nonneg
      fin_cases ω <;> fin_cases m <;> fin_cases n <;>
        rcases i with _ | i <;> rcases j with _ | j <;>
        (try fin_cases i) <;> (try fin_cases j) <;>
        first | (change (0 : ℝ) ≤ 10000; norm_num)
              | (change (0 : ℝ) ≤ (if _ then _ else _) * _; norm_num)
    rw [step3ErratumProblem.cddpObj_eq_firstStageCost_add_expectedRecourse, Fin.sum_univ_two]
    have hw0 : step3ErratumProblem.w 0 = 2 / 5 := rfl
    have hw1 : step3ErratumProblem.w 1 = 3 / 5 := rfl
    rw [hw0, hw1]
    have hR0 := hRecNN 0; have hSs1 := hd.2 1
    by_cases hOut1 : IsScenarioOutsourcing (d.secondStage 1)
    · have hOutGe : 10000 ≤ step3ErratumProblem.scenarioRecourseCost 1 (d.secondStage 1) := by
        rw [CrossDockProblem.scenarioRecourseCost_apply,
          CrossDockProblem.scenarioOutsourceCost_apply]
        have hQuadNN : 0 ≤ step3ErratumProblem.scenarioQuadCost 1 (d.secondStage 1) := by
          rw [CrossDockProblem.scenarioQuadCost_apply]
          refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
            Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun j _ ↦
              mul_nonneg (mul_nonneg ?_ (hSs1.x_binary m i).nonneg) (hSs1.y_binary n j).nonneg
          fin_cases m <;> fin_cases n <;> rcases i with _ | i <;> rcases j with _ | j <;>
            (try fin_cases i) <;> (try fin_cases j) <;>
            first | (change (0 : ℝ) ≤ 10000; norm_num)
                  | (change (0 : ℝ) ≤ (if _ then _ else _) * _; norm_num)
        have hF0 : step3ErratumProblem.F0 = 10000 := rfl
        rw [hF0]
        rcases isScenarioOutsourcing_iff.mp hOut1 with hα1 | hβ1
        · rw [hα1]; linarith [hSs1.β0_binary.nonneg]
        · rw [hβ1]; linarith [hSs1.α0_binary.nonneg]
      linarith
    · have hSum1 :=
        step3ErratumProblem.sum_eligStrip_x_eq_one_of_not_isScenarioOutsourcing hSs1 hOut1 0
      have hNot0 : (0 : Fin 2) ∉ step3ErratumProblem.eligStrip 1 0 := by
        rw [CrossDockProblem.mem_eligStrip_iff]; rintro ⟨k, hk⟩
        fin_cases k <;> simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply,
          step3ErratumProblem] at hk <;> norm_num at hk
      have hx1 : (d.secondStage 1).x 0 (some 1) = 1 := by
        by_contra hne1
        have hx10 := (hSs1.x_binary 0 (some 1)).eq_zero_of_ne_one hne1
        have hZeroSum : ∑ i ∈ step3ErratumProblem.eligStrip 1 0,
            (d.secondStage 1).x 0 (some i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            fin_cases i
            · exact absurd hi hNot0
            · exact hx10
        linarith
      have hCap1 := hSs1.strip_cap_univ 1
      have hIn6 : 6 ≤ ∑ m : Fin 2,
          step3ErratumProblem.inVolume 1 m * (d.secondStage 1).x m (some 1) := by
        have hV0 : step3ErratumProblem.inVolume 1 0 = 6 := by
          simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply, step3ErratumProblem]
          norm_num
        have hV1 : step3ErratumProblem.inVolume 1 1 = 2 := by
          simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply, step3ErratumProblem]
          norm_num
        rw [Fin.sum_univ_two, hV0, hV1, hx1]
        linarith [(hSs1.x_binary 1 (some 1)).nonneg]
      have hExk : ∃ k : Fin 3, d.firstStage.α 1 k = 1 := by
        by_contra hNo; push Not at hNo
        have hAll0 : ∀ k : Fin 3, d.firstStage.α 1 k = 0 := fun k ↦
          (hd.1.strip_binary 1 k).eq_zero_of_ne_one (hNo k)
        simp only [Fin.sum_univ_three, hAll0, mul_zero, add_zero] at hCap1
        linarith
      rcases hExk with ⟨k, hk1⟩
      have hFs500 : 500 ≤ step3ErratumProblem.firstStageCost d.firstStage := by
        rw [CrossDockProblem.firstStageCost_apply, Fin.sum_univ_two]
        have hStackNN : 0 ≤ ∑ j : Fin 2, ∑ k' : Fin 3,
            step3ErratumProblem.FStack j k' * d.firstStage.β j k' :=
          Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k' _ ↦
            mul_nonneg (hCost.2 j k') (hd.1.stack_binary j k').nonneg
        have h0NN : 0 ≤ ∑ k' : Fin 3, step3ErratumProblem.FStrip 0 k' * d.firstStage.α 0 k' :=
          Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hCost.1 0 k') (hd.1.strip_binary 0 k').nonneg
        have h1Ge : 500 ≤ ∑ k' : Fin 3, step3ErratumProblem.FStrip 1 k' * d.firstStage.α 1 k' := by
          refine (le_trans ?_ (Finset.single_le_sum (fun k' _ ↦
            mul_nonneg (hCost.1 1 k') (hd.1.strip_binary 1 k').nonneg) (Finset.mem_univ k)))
          rw [hk1, mul_one]; fin_cases k <;> norm_num [step3ErratumProblem]
        linarith
      have hR1 := hRecNN 1
      linarith
  have hPrunedGe : step3ErratumProblem.cddpOptVal ≤
      step3ErratumProblem.prunedTotalCost kS kR secOpt :=
    step3ErratumProblem.cddpOptVal_le_prunedTotalCost (fun ω ↦ (hOptSpec ω).1)
      (by
        have h := Finset.card_le_univ (usedStripDoors secOpt)
        simp [step3ErratumProblem] at h ⊢; linarith)
      (by
        have h := Finset.card_le_univ (usedStackDoors secOpt)
        simp [step3ErratumProblem] at h ⊢; linarith)
  have hTotLt : step3ErratumProblem.clusterPrunedTotalCost Ic Jc kS kR secOpt <
      step3ErratumProblem.cddpOptVal := by linarith
  have hInfraLt : step3ErratumProblem.clusterPrunedInfraCost Ic Jc kS kR secOpt <
      step3ErratumProblem.prunedInfraCost kS kR secOpt := by
    have hTotLt2 : step3ErratumProblem.clusterPrunedTotalCost Ic Jc kS kR secOpt <
        step3ErratumProblem.prunedTotalCost kS kR secOpt := hTotLt.trans_le hPrunedGe
    rw [step3ErratumProblem.clusterPrunedTotalCost_apply,
      step3ErratumProblem.prunedTotalCost_apply] at hTotLt2
    linarith
  exact ⟨hOrd, hCost, hWt, hNet, hFs₀, hIc, hJc, secOpt, hOptSpec, hInfraLt, hTotLt⟩

/-- Concrete discrepancy between the Step 4 algebraic indicator sum `outsourcingSum`
(`CDDP-TS.tex`, line 673) and prose scenario count `outsourcingScenarioCount` (line 703) on
`twoDoorExampleProblem`: `allOutsourcingDecision` is `CDDP-TS` feasible with
`outsourcingScenarioCount = 2` (`≤ 1 * |Ω|`) versus `outsourcingSum = 4` (`¬ ≤ 1 * |Ω|`). -/
theorem erratum_outsourcingSum_ne_outsourcingScenarioCount :
    let dOut : CDDPDecision (Fin 2) (Fin 2) (Fin 2)
        (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
      allOutsourcingDecision
    twoDoorExampleProblem.IsCDDPFeasible dOut ∧
      outsourcingScenarioCount dOut.secondStage = 2 ∧
      outsourcingSum dOut.secondStage = 4 ∧
      (outsourcingScenarioCount dOut.secondStage : ℝ) ≠ outsourcingSum dOut.secondStage ∧
      (outsourcingScenarioCount dOut.secondStage : ℝ) ≤ 1 * (Fintype.card (Fin 2) : ℝ) ∧
      ¬ IsAcceptableOutsourcing 1 dOut.secondStage := by
  intro dOut
  rcases twoDoorExample_witness with ⟨_, _, _, hFeas0, _, _, _⟩
  have hFeas : twoDoorExampleProblem.IsCDDPFeasible dOut :=
    twoDoorExampleProblem.isCDDPFeasible_allOutsourcingDecision
      hFeas0.firstStage_feasible.iBar_nonneg hFeas0.firstStage_feasible.jBar_nonneg
  have hCnt : outsourcingScenarioCount dOut.secondStage = 2 := by
    rw [outsourcingScenarioCount_def]
    have hEq : @Finset.filter (Fin 2) (fun ω ↦ IsScenarioOutsourcing (dOut.secondStage ω))
        (Classical.decPred _) Finset.univ = Finset.univ :=
      Finset.eq_univ_of_forall fun ω ↦
        (@Finset.mem_filter (Fin 2) _ (Classical.decPred _) Finset.univ ω).mpr
          ⟨Finset.mem_univ ω, Or.inl rfl⟩
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  have hSum : outsourcingSum dOut.secondStage = 4 := by
    rw [outsourcingSum_apply, Fin.sum_univ_two]
    change ((1 : ℝ) + 1) + (1 + 1) = 4
    norm_num
  refine ⟨hFeas, hCnt, hSum, by rw [hCnt, hSum]; norm_num, by rw [hCnt]; norm_num, ?_⟩
  rw [isAcceptableOutsourcing_iff, hSum]; norm_num

end ConcreteWitness
end Papers.arxiv_2403_03686
