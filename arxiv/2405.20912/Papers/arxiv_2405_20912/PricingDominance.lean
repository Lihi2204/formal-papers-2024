module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.FeasibilityCheck
public import Papers.arxiv_2405_20912.PricingNetwork
public import Papers.arxiv_2405_20912.PricingLabels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pricing Dominance Rules and BPCS Switching

Formalization under standard Lean axioms of the Branch-Price-Cut-and-Switch (BPCS) node-switching
framework (Section 5, Figure 1) and the AMP and DMP pricing dominance rules (Definitions 1 and 2)
from Hagn, Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`).
Multi-step bin-dependent counterexamples, DMP soundness, Appendix E network equivalence, and the
general SPPRC network-partition abstraction live in `PricingEquivalence`.

## Main declarations

- `Papers.arxiv_2405_20912.initSingleTaskLeaveTime`,
  `Papers.arxiv_2405_20912.initSingleTask_feasible`,
  `Papers.arxiv_2405_20912.BPCSNodeState`,
  `Papers.arxiv_2405_20912.bpcs_switch_soundness`: root single-task column initialization and
  BPCS node-marking / switching soundness.
- `Papers.arxiv_2405_20912.DominatesAMP`, `Papers.arxiv_2405_20912.DominatesAMP.fsdLe`,
  `Papers.arxiv_2405_20912.dominatesAMP_step_sound`,
  `Papers.arxiv_2405_20912.dominatesAMP_close_sound`,
  `Papers.arxiv_2405_20912.dominatesAMP_suffix_of_binMono`,
  `Papers.arxiv_2405_20912.dominatesAMP_suffix_of_binInvariant`: AMP dominance rule
  (Definition 1), one-step, closing, and multi-step soundness under `IsBinFsdMonotone` and
  bin-invariance.
- `Papers.arxiv_2405_20912.DominatesDMP`,
  `Papers.arxiv_2405_20912.DominatesDMP.to_dominatesAMP`: DMP dominance rule (Definition 2) and
  implication of `DominatesAMP`.

## Source correspondence

- `sections/solution_approach.tex` (Section 5, `arXiv:2405.20912v6`).

## Formalization notes

None (see `PricingEquivalence` for Appendix E counterexamples and repairs).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Section 5: Root Column Initialization and BPCS Switching Framework -/

section RootAndBPCS

/-- Earliest depot leave time for single-task root initialization
(`sections/solution_approach.tex:2`):
$\mathrm{tl} = \min \{t \in \mathcal{T} : t + t_{d,i}^{k(t)}(\omega_{\max}) \ge \mathrm{ES}_i\}$
(with totalized fallback `P.earliestStart i` when the candidate set is empty). -/
noncomputable def initSingleTaskLeaveTime (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (i : Fin P.numTasks) : ℕ :=
  let cand := P.horizon.filter
    (fun t ↦ P.earliestStart i ≤ t + M.worstCaseTravelTime (P.binOf t) none (some i))
  if h : cand.Nonempty then cand.min' h else P.earliestStart i

/-- Definitional unfolding for `initSingleTaskLeaveTime`. -/
theorem initSingleTaskLeaveTime_def (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (i : Fin P.numTasks) :
    initSingleTaskLeaveTime P M i =
      let cand := P.horizon.filter
        (fun t ↦ P.earliestStart i ≤ t + M.worstCaseTravelTime (P.binOf t) none (some i))
      if h : cand.Nonempty then cand.min' h else P.earliestStart i := by rfl

/-- When `P.earliestStart i ∈ P.horizon`, `initSingleTaskLeaveTime P M i` lies in `P.horizon`. -/
theorem initSingleTaskLeaveTime_mem_horizon (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    {i : Fin P.numTasks} (hes : P.earliestStart i ∈ P.horizon) :
    initSingleTaskLeaveTime P M i ∈ P.horizon := by
  rw [initSingleTaskLeaveTime_def]
  dsimp only
  have hmem : P.earliestStart i ∈ P.horizon.filter
      (fun t ↦ P.earliestStart i ≤ t + M.worstCaseTravelTime (P.binOf t) none (some i)) :=
    Finset.mem_filter.mpr ⟨hes, Nat.le_add_right _ _⟩
  have hne : (P.horizon.filter
      (fun t ↦ P.earliestStart i ≤ t + M.worstCaseTravelTime (P.binOf t) none (some i))).Nonempty :=
    ⟨_, hmem⟩
  split_ifs
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

/-- The initial single-task leave time achieves `ES_i ≤ tl + t_{d,i}^{k(tl)}(ω_max)`. -/
theorem initSingleTaskLeaveTime_spec (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (i : Fin P.numTasks) :
    P.earliestStart i ≤
      initSingleTaskLeaveTime P M i +
        M.worstCaseTravelTime (P.binOf (initSingleTaskLeaveTime P M i)) none (some i) := by
  rw [initSingleTaskLeaveTime_def P M i]
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · exact Nat.le_add_right _ _

/-- When `P.earliestStart i ∈ P.horizon`, the initial single-task leave time never exceeds
`P.earliestStart i`. -/
theorem initSingleTaskLeaveTime_le (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    {i : Fin P.numTasks} (hes : P.earliestStart i ∈ P.horizon) :
    initSingleTaskLeaveTime P M i ≤ P.earliestStart i := by
  rw [initSingleTaskLeaveTime_def]
  dsimp only
  have hmem : P.earliestStart i ∈ P.horizon.filter
      (fun t ↦ P.earliestStart i ≤ t + M.worstCaseTravelTime (P.binOf t) none (some i)) :=
    Finset.mem_filter.mpr ⟨hes, Nat.le_add_right _ _⟩
  have hne : (P.horizon.filter
      (fun t ↦ P.earliestStart i ≤ t + M.worstCaseTravelTime (P.binOf t) none (some i))).Nonempty :=
    ⟨_, hmem⟩
  split_ifs
  exact Finset.min'_le _ _ hmem

private lemma add_dirac_left_eq_map (a : ℕ) (d : FinDist) :
    (FinDist.dirac a).add d = d.map (fun t ↦ a + t) := by
  apply FinDist.ext_prob
  intro z
  rw [FinDist.prob_add, FinDist.prob_map, FinDist.support_dirac, Finset.sum_singleton,
    FinDist.prob_dirac]
  simp only [↓reduceIte, one_mul]
  by_cases haz : a ≤ z
  · simp only [haz, ↓reduceIte]
    by_cases hmem : z - a ∈ d.support
    · rw [Finset.sum_eq_single (z - a)]
      · have heq : z = a + (z - a) := by omega
        simp only [← heq, ↓reduceIte]
      · intro t _ ht
        have hne : z ≠ a + t := by omega
        simp [hne]
      · intro hnot
        exact absurd hmem hnot
    · rw [d.prob_eq_zero_of_notMem_support hmem]
      symm
      apply Finset.sum_eq_zero
      intro t ht
      have hne : z ≠ a + t := by
        intro heq
        apply hmem
        have : t = z - a := by omega
        rwa [← this]
      simp [hne]
  · simp only [haz, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have hne : z ≠ a + t := by omega
    simp [hne]

private lemma stepDist_dirac_left_eq_map (a : ℕ) (d : FinDist) (es proc : ℕ) :
    FinDist.stepDist (FinDist.dirac a) d es proc = d.map (fun t ↦ max (a + t) es + proc) := by
  rw [FinDist.stepDist_eq_map_add, add_dirac_left_eq_map]
  apply FinDist.ext
  rw [FinDist.map_def, FinDist.map_def, FinDist.map_def]
  exact PMF.map_comp _ _ _

/-- Feasibility of the single-task root column `(d, i, d)` leaving at
`initSingleTaskLeaveTime P M i`, producing both a feasible `TeamRoute` and feasible initial AMP
and DMP `PricingLabel`s when service-level, extended-time-window, and horizon bounds hold. -/
theorem initSingleTask_feasible (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (i : Fin P.numTasks) (hq : q ∈ P.compatProfiles i)
    (hes_lf : P.earliestStart i + P.procTime i q ≤ P.latestFinish i)
    (hch : 0 < P.minServiceLevel →
      initSingleTaskLeaveTime P M i +
          M.serviceQuantileTravelTime (P.binOf (initSingleTaskLeaveTime P M i)) none (some i) +
          P.procTime i q ≤
        P.latestFinish i)
    (hext : initSingleTaskLeaveTime P M i +
        M.worstCaseTravelTime (P.binOf (initSingleTaskLeaveTime P M i)) none (some i) +
        P.procTime i q ≤
      P.extLatestFinish i)
    (hhor : Finset.Icc (initSingleTaskLeaveTime P M i)
      (M.routeReturnTime ⟨[i], by simp⟩ q (initSingleTaskLeaveTime P M i)) ⊆ P.horizon) :
    let tl := initSingleTaskLeaveTime P M i
    IsFeasibleTeamRoute P M ⟨[i], by simp⟩ q tl ∧
      ∀ (dual : DualSolution P) (s : Fin P.numSkills → ℕ),
        IsFeasibleAMPLabel P M dual q (initLabelAMP P M dual q tl i) ∧
        IsFeasibleDMPLabel P M dual q s (initLabelDMP P M dual q s tl i) := by
  intro tl
  let st := M.stepTimingState q (StochasticTravelModel.initTimingState P tl) i
  let travel := M.travelTimeDist (P.binOf tl) none (some i)
  have hst_dist : st.dist =
      travel.map (fun t ↦ max (tl + t) (P.earliestStart i) + P.procTime i q) := by
    dsimp only [st, travel]
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
      FinDist.median_def]
    have hmed : (FinDist.dirac tl).quantile (1 / 2) = tl := by
      refine le_antisymm ?_ ?_
      · simpa using (FinDist.dirac tl).quantile_le_maxSupport (1 / 2)
      · simpa using (FinDist.dirac tl).minSupport_le_quantile (1 / 2)
    dsimp only
    rw [hmed, stepDist_dirac_left_eq_map]
  have hstep_ch : SatisfiesChanceConstraint P i st.dist := by
    rw [satisfiesChanceConstraint_def]
    by_cases hα : 0 < P.minServiceLevel
    · have hq_le := travel.le_cdf_quantile P.alpha_le_one
      have hch' : tl + M.serviceQuantileTravelTime (P.binOf tl) none (some i) + P.procTime i q ≤
          P.latestFinish i := hch hα
      rw [travel.cdf_eq_expect_le] at hq_le
      rw [hst_dist, FinDist.cdf_map]
      refine hq_le.trans (travel.expect_mono fun t _ ↦ ?_)
      split_ifs with h₁ h₂ h₂
      · exact le_rfl
      · exfalso
        apply h₂
        have hsq : t ≤ M.serviceQuantileTravelTime (P.binOf tl) none (some i) := by
          rw [StochasticTravelModel.serviceQuantileTravelTime_def]
          exact h₁
        omega
      · exact zero_le_one
      · exact le_rfl
    · push Not at hα
      exact hα.trans (st.dist.cdf_nonneg _)
  have hstep_ext : SatisfiesExtTimeWindow P i st.dist := by
    rw [satisfiesExtTimeWindow_iff_forall_support, hst_dist, FinDist.support_map]
    intro τ hτ
    rw [Finset.mem_image] at hτ
    obtain ⟨t, ht, rfl⟩ := hτ
    have htw : t ≤ M.worstCaseTravelTime (P.binOf tl) none (some i) := by
      rw [StochasticTravelModel.worstCaseTravelTime_def]
      exact travel.le_maxSupport ht
    have hext' : tl + M.worstCaseTravelTime (P.binOf tl) none (some i) + P.procTime i q ≤
        P.extLatestFinish i := hext
    have hlf_ext : P.earliestStart i + P.procTime i q ≤ P.extLatestFinish i :=
      hes_lf.trans (P.lf_le_ext i)
    omega
  have hhor_st : Finset.Icc tl st.qTime ⊆ P.horizon := by
    have hret_eq : M.routeReturnTime ⟨[i], by simp⟩ q tl =
        st.qTime + M.quantileTravelTime (P.binOf st.dist.median) st.loc none := by
      simp only [StochasticTravelModel.routeReturnTime_def,
        StochasticTravelModel.routeFinalTaskState_def,
        StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
      rfl
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    apply hhor
    rw [Finset.mem_Icc, hret_eq]
    exact ⟨hτ.1, hτ.2.trans (Nat.le_add_right _ _)⟩
  have htr_feas : IsFeasibleTeamRoute P M ⟨[i], by simp⟩ q tl := by
    rw [isFeasibleTeamRoute_def]
    refine ⟨by simp [Route.isElementary_def], ?_, hhor, ?_⟩
    · rw [P.mem_routeProfiles_iff]
      intro j hj
      rw [Route.mem_taskSet_iff, List.mem_singleton] at hj
      subst hj
      exact hq
    · intro rec hrec
      rw [StochasticTravelModel.routeStepRecords_def] at hrec
      simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hrec
      subst hrec
      exact ⟨hstep_ch, hstep_ext⟩
  refine ⟨htr_feas, fun dual s ↦ ⟨?_, ?_⟩⟩
  · exact isFeasibleAMPLabel_initLabelAMP P M dual q tl i hq hhor_st ⟨hstep_ch, hstep_ext⟩
  · exact isFeasibleDMPLabel_initLabelDMP P M dual q s tl i hq hhor_st ⟨hstep_ch, hstep_ext⟩

/-- Construct the feasible single-task `TeamRoute` for `initSingleTaskLeaveTime P M i`. -/
noncomputable def initSingleTaskRoute (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (i : Fin P.numTasks) (hq : q ∈ P.compatProfiles i)
    (hes_lf : P.earliestStart i + P.procTime i q ≤ P.latestFinish i)
    (hch : 0 < P.minServiceLevel →
      initSingleTaskLeaveTime P M i +
          M.serviceQuantileTravelTime (P.binOf (initSingleTaskLeaveTime P M i)) none (some i) +
          P.procTime i q ≤
        P.latestFinish i)
    (hext : initSingleTaskLeaveTime P M i +
        M.worstCaseTravelTime (P.binOf (initSingleTaskLeaveTime P M i)) none (some i) +
        P.procTime i q ≤
      P.extLatestFinish i)
    (hhor : Finset.Icc (initSingleTaskLeaveTime P M i)
      (M.routeReturnTime ⟨[i], by simp⟩ q (initSingleTaskLeaveTime P M i)) ⊆ P.horizon) :
    TeamRoute P M where
  route := ⟨[i], by simp⟩
  profile := q
  leaveTime := initSingleTaskLeaveTime P M i
  feasible := (initSingleTask_feasible P M q i hq hes_lf hch hext hhor).1

/-- Master problem solved at a BPCS branch-and-bound node (`BPCS_flowchart.JPG`). -/
inductive BPCSMasterMode : Type
  | armp
  | drmp
  deriving DecidableEq

/-- Mark status of a BPCS branch-and-bound node
(`sections/solution_approach.tex`, `BPCS_flowchart.JPG`). -/
@[ext]
structure BPCSNodeState where
  /-- `true` once the node, its sibling, or an ancestor failed the feasibility check. -/
  isMarked : Bool
  deriving DecidableEq

/-- Unmarked root node state. -/
def bpcsRootState : BPCSNodeState := ⟨false⟩

/-- Definitional unfolding for `bpcsRootState`. -/
theorem bpcsRootState_def : bpcsRootState = ⟨false⟩ := by rfl

@[simp]
theorem bpcsRootState_isMarked : bpcsRootState.isMarked = false := by rfl

/-- Active restricted master problem selected at node `st` (`BPCS_flowchart.JPG`). -/
def bpcsActiveMaster (st : BPCSNodeState) : BPCSMasterMode :=
  if st.isMarked then .drmp else .armp

/-- Definitional unfolding for `bpcsActiveMaster`. -/
theorem bpcsActiveMaster_def (st : BPCSNodeState) :
    bpcsActiveMaster st = if st.isMarked then .drmp else .armp := by rfl

@[simp]
theorem bpcsActiveMaster_of_marked {st : BPCSNodeState} (h : st.isMarked = true) :
    bpcsActiveMaster st = .drmp := by
  simp [bpcsActiveMaster, h]

@[simp]
theorem bpcsActiveMaster_of_unmarked {st : BPCSNodeState} (h : st.isMarked = false) :
    bpcsActiveMaster st = .armp := by
  simp [bpcsActiveMaster, h]

/-- Parent-to-child propagation of mark status (`sections/solution_approach.tex`): children inherit
`isMarked`. -/
def bpcsChildState (parent : BPCSNodeState) : BPCSNodeState := parent

/-- Definitional unfolding for `bpcsChildState`. -/
theorem bpcsChildState_def (parent : BPCSNodeState) : bpcsChildState parent = parent := by rfl

@[simp]
theorem bpcsChildState_isMarked (parent : BPCSNodeState) :
    (bpcsChildState parent).isMarked = parent.isMarked := by rfl

/-- Node transition after running the operational feasibility check on an integer ARMP solution
(`BPCS_flowchart.JPG`): failing the check (`passed = false`) marks the node. -/
def bpcsOnFeasCheckResult (st : BPCSNodeState) (passed : Bool) : BPCSNodeState :=
  if passed then st else ⟨true⟩

/-- Definitional unfolding for `bpcsOnFeasCheckResult`. -/
theorem bpcsOnFeasCheckResult_def (st : BPCSNodeState) (passed : Bool) :
    bpcsOnFeasCheckResult st passed = if passed then st else ⟨true⟩ := by rfl

@[simp]
theorem bpcsOnFeasCheckResult_true (st : BPCSNodeState) :
    bpcsOnFeasCheckResult st true = st := by rfl

@[simp]
theorem bpcsOnFeasCheckResult_false (st : BPCSNodeState) :
    bpcsOnFeasCheckResult st false = ⟨true⟩ := by rfl

/-- Marking the sibling node when the current node fails the feasibility check
(`sections/solution_approach.tex`). -/
def bpcsMarkSibling (_ : BPCSNodeState) : BPCSNodeState := ⟨true⟩

/-- Definitional unfolding for `bpcsMarkSibling`. -/
theorem bpcsMarkSibling_def (sib : BPCSNodeState) : bpcsMarkSibling sib = ⟨true⟩ := by rfl

@[simp]
theorem bpcsMarkSibling_isMarked (sib : BPCSNodeState) :
    (bpcsMarkSibling sib).isMarked = true := by rfl

private lemma exists_zero_ampFeasCheck_of_disagg_bij (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (Rbar : Finset (TeamRoute P M))
    (lamDMP : DisaggTeamRoute P M →₀ ℕ) (hfeasD : IsFeasibleDMP P M lamDMP)
    (hsub : ∀ dtr ∈ lamDMP.support, dtr.teamRoute ∈ Rbar)
    (huniq : ∀ tr ∈ Rbar, ∃! dtr ∈ lamDMP.support, dtr.teamRoute = tr) :
    ∃ solA : AMPFeasCheckSol P M,
      IsFeasibleAMPFeasCheck P M Rbar solA ∧ ampFeasCheckObj P M Rbar solA = 0 := by
  classical
  obtain ⟨solD, _, hfeasSD, hobjD⟩ := feasibilityCheck_zero_of_dmp P M lamDMP hfeasD
  have hslackD : ∀ dtr ∈ lamDMP.support, ∀ k : Fin P.numSkills, solD.slack k dtr = 0 :=
    (dmpFeasCheckObj_eq_zero_iff P M lamDMP.support solD).mp hobjD
  let inv : TeamRoute P M → DisaggTeamRoute P M := fun tr ↦
    if h : tr ∈ Rbar then Classical.choose (huniq tr h)
    else { teamRoute := tr
           skillComp := Classical.choose
             (exists_isAssignableSkillComp_of_antitone (P.req_antitone tr.profile))
           isAssignable := Classical.choose_spec
             (exists_isAssignableSkillComp_of_antitone (P.req_antitone tr.profile)) }
  have hinv_mem : ∀ {tr}, tr ∈ Rbar → inv tr ∈ lamDMP.support := fun {tr} htr ↦ by
    simp only [inv, htr, ↓reduceDIte]
    exact (Classical.choose_spec (huniq tr htr)).1.1
  have hinv_route : ∀ {tr}, tr ∈ Rbar → (inv tr).teamRoute = tr := fun {tr} htr ↦ by
    simp only [inv, htr, ↓reduceDIte]
    exact (Classical.choose_spec (huniq tr htr)).1.2
  have hinv_left : ∀ {dtr}, dtr ∈ lamDMP.support → inv dtr.teamRoute = dtr := fun {dtr} hdtr ↦ by
    have htr := hsub dtr hdtr
    simp only [inv, htr, ↓reduceDIte]
    exact ((Classical.choose_spec (huniq dtr.teamRoute htr)).2 dtr ⟨hdtr, rfl⟩).symm
  let solA : AMPFeasCheckSol P M :=
    { tourFlow := fun k ρ r ↦ solD.tourFlow k (inv ρ) (inv r)
      depotOut := fun k r ↦ solD.depotOut k (inv r)
      depotIn := fun k r ↦ solD.depotIn k (inv r)
      depotStay := solD.depotStay
      slack := fun k r ↦ solD.slack k (inv r) }
  have hpred_eq : ∀ r ∈ Rbar, ∀ k,
      (∑ ρ ∈ predRoutes Rbar r, solA.tourFlow k ρ r) =
        ∑ ρ' ∈ disaggPredRoutes lamDMP.support (inv r), solD.tourFlow k ρ' (inv r) := by
    intro r hr k
    refine Finset.sum_bij (fun ρ _ ↦ inv ρ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ρ hρ
      rw [mem_predRoutes_iff] at hρ
      rw [mem_disaggPredRoutes_iff, hinv_route hρ.1, hinv_route hr]
      exact ⟨hinv_mem hρ.1, hρ.2⟩
    · intro ρ₁ hρ₁ ρ₂ hρ₂ heq
      rw [mem_predRoutes_iff] at hρ₁ hρ₂
      have := congrArg DisaggTeamRoute.teamRoute heq
      rwa [hinv_route hρ₁.1, hinv_route hρ₂.1] at this
    · intro ρ' hρ'
      rw [mem_disaggPredRoutes_iff] at hρ'
      refine ⟨ρ'.teamRoute, ?_, hinv_left hρ'.1⟩
      rw [mem_predRoutes_iff, hinv_route hr] at *
      exact ⟨hsub ρ' hρ'.1, hρ'.2⟩
  have hsucc_eq : ∀ r ∈ Rbar, ∀ k,
      (∑ φ ∈ succRoutes Rbar r, solA.tourFlow k r φ) =
        ∑ φ' ∈ disaggSuccRoutes lamDMP.support (inv r), solD.tourFlow k (inv r) φ' := by
    intro r hr k
    refine Finset.sum_bij (fun φ _ ↦ inv φ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro φ hφ
      rw [mem_succRoutes_iff] at hφ
      rw [mem_disaggSuccRoutes_iff, hinv_route hφ.1, hinv_route hr]
      exact ⟨hinv_mem hφ.1, hφ.2⟩
    · intro φ₁ hφ₁ φ₂ hφ₂ heq
      rw [mem_succRoutes_iff] at hφ₁ hφ₂
      have := congrArg DisaggTeamRoute.teamRoute heq
      rwa [hinv_route hφ₁.1, hinv_route hφ₂.1] at this
    · intro φ' hφ'
      rw [mem_disaggSuccRoutes_iff] at hφ'
      refine ⟨φ'.teamRoute, ?_, hinv_left hφ'.1⟩
      rw [mem_succRoutes_iff, hinv_route hr] at *
      exact ⟨hsub φ' hφ'.1, hφ'.2⟩
  have hin_eq : ∀ r ∈ Rbar, ∀ k, solA.inflow Rbar r k = solD.inflow lamDMP.support (inv r) k :=
    fun r hr k ↦ by
      rw [AMPFeasCheckSol.inflow_def, DMPFeasCheckSol.inflow_def, hpred_eq r hr k]
  have hout_eq : ∀ r ∈ Rbar, ∀ k, solA.outflow Rbar r k = solD.outflow lamDMP.support (inv r) k :=
    fun r hr k ↦ by
      rw [AMPFeasCheckSol.outflow_def, DMPFeasCheckSol.outflow_def, hsucc_eq r hr k]
  have hdepOut_eq : ∀ k, (∑ r ∈ Rbar, solA.depotOut k r) =
      ∑ dtr ∈ lamDMP.support, solD.depotOut k dtr := fun k ↦ by
    refine Finset.sum_bij (fun r _ ↦ inv r) (fun _ hr ↦ hinv_mem hr) ?_ ?_ (fun _ _ ↦ rfl)
    · intro r₁ hr₁ r₂ hr₂ heq
      have := congrArg DisaggTeamRoute.teamRoute heq
      rwa [hinv_route hr₁, hinv_route hr₂] at this
    · intro dtr hdtr
      exact ⟨dtr.teamRoute, hsub dtr hdtr, hinv_left hdtr⟩
  have hdepIn_eq : ∀ k, (∑ r ∈ Rbar, solA.depotIn k r) =
      ∑ dtr ∈ lamDMP.support, solD.depotIn k dtr := fun k ↦ by
    refine Finset.sum_bij (fun r _ ↦ inv r) (fun _ hr ↦ hinv_mem hr) ?_ ?_ (fun _ _ ↦ rfl)
    · intro r₁ hr₁ r₂ hr₂ heq
      have := congrArg DisaggTeamRoute.teamRoute heq
      rwa [hinv_route hr₁, hinv_route hr₂] at this
    · intro dtr hdtr
      exact ⟨dtr.teamRoute, hsub dtr hdtr, hinv_left hdtr⟩
  rcases (isFeasibleDMPFeasCheck_def P M lamDMP.support solD).mp hfeasSD with
    ⟨hD1, hD2, hD3, hD4⟩
  refine ⟨solA, (isFeasibleAMPFeasCheck_def P M Rbar solA).mpr
    ⟨fun r hr k ↦ ?_, fun r hr k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
  · have hreq := hD1 (inv r) (hinv_mem hr) k
    rw [hinv_route hr] at hreq
    refine hreq.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    exact (hin_eq r hr κ).symm
  · rw [hin_eq r hr k, hout_eq r hr k]
    exact hD2 (inv r) (hinv_mem hr) k
  · rw [hdepOut_eq k]
    exact hD3 k
  · rw [hdepIn_eq k]
    exact hD4 k
  · rw [ampFeasCheckObj_eq_zero_iff]
    intro r hr k
    exact hslackD (inv r) (hinv_mem hr) k

/-- BPCS switching soundness (`sections/solution_approach.tex`, `BPCS_flowchart.JPG`):
(a) marked nodes select DRMP, propagate marks to children, and any feasible DMP solution
admits a zero-slack operational worker routing `DMPFeasCheckSol`;
(b) unmarked integer binary ARMP solutions passing the zero-slack zero-gap feasibility check
keep ARMP active and lift to objective-preserving feasible binary DMP solutions;
(c) when an integer selection `Rbar` admits no zero-slack `AMPFeasCheckSol`, marking the node
and its sibling switches both and all descendants to DRMP and rules out any unit-sum-1 DMP lift
on `Rbar`. -/
theorem bpcs_switch_soundness (P : TaskRoutingProblem) (M : StochasticTravelModel P) :
    (∀ st : BPCSNodeState, st.isMarked = true →
      ∀ lamDMP : DisaggTeamRoute P M →₀ ℕ, IsFeasibleDMP P M lamDMP →
        bpcsActiveMaster st = .drmp ∧ (bpcsChildState st).isMarked = true ∧
        ∃ sol : DMPFeasCheckSol P M,
          IsExactSkillDMPFeasCheck P M lamDMP.support sol ∧
          IsFeasibleDMPFeasCheck P M lamDMP.support sol ∧
          dmpFeasCheckObj P M lamDMP.support sol = 0) ∧
    (∀ st : BPCSNodeState, st.isMarked = false →
      ∀ lamAMP : TeamRoute P M →₀ ℕ, IsFeasibleAMP P M lamAMP →
      (∀ tr : TeamRoute P M, lamAMP tr ≤ 1) →
      ∀ sol : AMPFeasCheckSol P M, IsFeasibleAMPFeasCheck P M lamAMP.support sol →
      ampFeasCheckObj P M lamAMP.support sol = 0 →
      (∀ k : Fin P.numSkills, ∀ ρ ∈ lamAMP.support, ∀ r ∈ lamAMP.support,
        ρ.returnTime = r.leaveTime → sol.tourFlow k ρ r = 0) →
        bpcsActiveMaster (bpcsOnFeasCheckResult st true) = .armp ∧
        ∃ lamDMP : DisaggTeamRoute P M →₀ ℕ,
          IsFeasibleDMP P M lamDMP ∧
          (∀ dtr : DisaggTeamRoute P M, lamDMP dtr ≤ 1) ∧
          dmpObj P M lamDMP = ampObj P M lamAMP) ∧
    (∀ (st sibling : BPCSNodeState) (Rbar : Finset (TeamRoute P M)),
      (∀ sol : AMPFeasCheckSol P M,
        IsFeasibleAMPFeasCheck P M Rbar sol → 0 < ampFeasCheckObj P M Rbar sol) →
      let st' := bpcsOnFeasCheckResult st false
      let sib' := bpcsMarkSibling sibling
      st'.isMarked = true ∧ sib'.isMarked = true ∧
      (bpcsChildState st').isMarked = true ∧ (bpcsChildState sib').isMarked = true ∧
      bpcsActiveMaster st' = .drmp ∧ bpcsActiveMaster sib' = .drmp ∧
      ¬ ∃ lamDMP : DisaggTeamRoute P M →₀ ℕ,
        IsFeasibleDMP P M lamDMP ∧
        (∀ dtr ∈ lamDMP.support, dtr.teamRoute ∈ Rbar) ∧
        (∀ tr ∈ Rbar, ∃! dtr ∈ lamDMP.support, dtr.teamRoute = tr)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st hmark lamDMP hfeasD
    exact ⟨bpcsActiveMaster_of_marked hmark, hmark, feasibilityCheck_zero_of_dmp P M lamDMP hfeasD⟩
  · intro st hunmark lamAMP hfeasA hbin sol hfeasS hzero hstrict
    exact ⟨by simp [hunmark],
      exists_binaryDMP_of_isFeasibleAMP_feasCheck_zero P M lamAMP hfeasA hbin sol hfeasS hzero
        hstrict⟩
  · intro st sibling Rbar hpos
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨lamDMP, hfeasD, hsub, huniq⟩ ↦ ?_⟩
    obtain ⟨solA, hfeasA, hobjA⟩ :=
      exists_zero_ampFeasCheck_of_disagg_bij P M Rbar lamDMP hfeasD hsub huniq
    have hlt := hpos solA hfeasA
    omega

/-- Specialized BPCS exclusion corollary for binary integer ARMP solutions `lamAMP`: if
`lamAMP.support` admits no zero-slack `AMPFeasCheckSol`, no feasible DMP solution `lamDMP`
can project onto `lamAMP` via skill-composition aggregation. -/
theorem bpcs_no_lift_of_binary_amp_infeasible (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) [DecidableEq (TeamRoute P M)]
    (lamAMP : TeamRoute P M →₀ ℕ)
    (hbin : ∀ tr : TeamRoute P M, lamAMP tr ≤ 1)
    (hinfeas : ∀ sol : AMPFeasCheckSol P M,
      IsFeasibleAMPFeasCheck P M lamAMP.support sol → 0 < ampFeasCheckObj P M lamAMP.support sol)
    (lamDMP : DisaggTeamRoute P M →₀ ℕ) (hfeasD : IsFeasibleDMP P M lamDMP)
    (hproj : ∀ tr : TeamRoute P M,
      (lamDMP.sum fun dtr v ↦ if dtr.teamRoute = tr then v else 0) = lamAMP tr) :
    False := by
  have hsub : ∀ dtr ∈ lamDMP.support, dtr.teamRoute ∈ lamAMP.support := by
    intro dtr hdtr
    rw [Finsupp.mem_support_iff] at hdtr ⊢
    have hpos : 0 < lamDMP dtr := Nat.pos_of_ne_zero hdtr
    have hle : lamDMP dtr ≤ lamAMP dtr.teamRoute := by
      rw [← hproj dtr.teamRoute, Finsupp.sum]
      have hterm : (if dtr.teamRoute = dtr.teamRoute then lamDMP dtr else 0) = lamDMP dtr := by
        simp
      exact hterm ▸ Finset.single_le_sum
        (f := fun d ↦ if d.teamRoute = dtr.teamRoute then lamDMP d else 0)
        (fun _ _ ↦ Nat.zero_le _) ((Finsupp.mem_support_iff).mpr hdtr)
    omega
  have huniq : ∀ tr ∈ lamAMP.support, ∃! dtr ∈ lamDMP.support, dtr.teamRoute = tr := by
    intro tr htr
    have htr1 : lamAMP tr = 1 := by
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp htr)
      have hle := hbin tr
      omega
    have hsum1 : (∑ dtr ∈ lamDMP.support.filter (fun dtr ↦ dtr.teamRoute = tr), lamDMP dtr) =
        1 := by
      have h := hproj tr
      rw [Finsupp.sum, Finset.sum_ite, Finset.sum_const_zero, add_zero] at h
      exact h.trans htr1
    have hne : (lamDMP.support.filter (fun dtr ↦ dtr.teamRoute = tr)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum1
      omega
    obtain ⟨d₀, hd₀⟩ := hne
    rw [Finset.mem_filter] at hd₀
    refine ⟨d₀, hd₀, fun d₁ ⟨hd₁, hr₁⟩ ↦ ?_⟩
    by_contra hne_d
    let _ : DecidableEq (DisaggTeamRoute P M) := Classical.typeDecidableEq _
    have hmem0 : d₀ ∈ lamDMP.support.filter (fun dtr ↦ dtr.teamRoute = tr) :=
      Finset.mem_filter.mpr hd₀
    have hmem1 : d₁ ∈ lamDMP.support.filter (fun dtr ↦ dtr.teamRoute = tr) :=
      Finset.mem_filter.mpr ⟨hd₁, hr₁⟩
    have hle2 : lamDMP d₀ + lamDMP d₁ ≤
        ∑ dtr ∈ lamDMP.support.filter (fun dtr ↦ dtr.teamRoute = tr), lamDMP dtr := by
      rw [← Finset.add_sum_erase _ _ hmem0]
      exact Nat.add_le_add_left
        (Finset.single_le_sum (a := d₁) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hne_d, hmem1⟩)) _
    have hp0 : 0 < lamDMP d₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd₀.1)
    have hp1 : 0 < lamDMP d₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd₁)
    omega
  exact ((bpcs_switch_soundness P M).2.2 bpcsRootState bpcsRootState lamAMP.support
    hinfeas).2.2.2.2.2.2 ⟨lamDMP, hfeasD, hsub, huniq⟩

end RootAndBPCS

/-! ### Section 5.2: Definition 1 (AMP Dominance Rule) and Soundness -/

section AMPDominance

/-- AMP label dominance rule (Definition 1, `sections/solution_approach.tex`):
`L₁` dominates `L₂` at the same terminal task if `L₁.cost ≤ L₂.cost`, task availability satisfies
`L₂.perf i ≤ L₁.perf i` for all `q`-compatible tasks `i`, `L₁.dist` dominates `L₂.dist` in FSD
on `[ES_v + p_{v,q}, LF_v^e]`, and their median and `ω_γ`-scenario finish times coincide. -/
def DominatesAMP (P : TaskRoutingProblem) (q : Fin P.numProfiles)
    (L₁ L₂ : PricingLabel P) : Prop :=
  L₁.lastTask = L₂.lastTask ∧
  L₁.cost ≤ L₂.cost ∧
  (∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂.perf i ≤ L₁.perf i) ∧
  FinDist.FsdLeOn (P.earliestStart L₁.lastTask + P.procTime L₁.lastTask q)
    (P.extLatestFinish L₁.lastTask) L₁.dist L₂.dist ∧
  L₁.dist.median = L₂.dist.median ∧
  L₁.qTime = L₂.qTime

/-- Definitional unfolding for `DominatesAMP`. -/
theorem dominatesAMP_def (P : TaskRoutingProblem) (q : Fin P.numProfiles)
    (L₁ L₂ : PricingLabel P) :
    DominatesAMP P q L₁ L₂ =
      (L₁.lastTask = L₂.lastTask ∧
       L₁.cost ≤ L₂.cost ∧
       (∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂.perf i ≤ L₁.perf i) ∧
       FinDist.FsdLeOn (P.earliestStart L₁.lastTask + P.procTime L₁.lastTask q)
         (P.extLatestFinish L₁.lastTask) L₁.dist L₂.dist ∧
       L₁.dist.median = L₂.dist.median ∧
       L₁.qTime = L₂.qTime) := by rfl

/-- Reflexivity of `DominatesAMP`. -/
theorem DominatesAMP.refl (P : TaskRoutingProblem) (q : Fin P.numProfiles)
    (L : PricingLabel P) : DominatesAMP P q L L :=
  ⟨rfl, le_rfl, fun _ _ ↦ le_rfl, (FinDist.fsdLeOn_def _ _ _ _).mpr fun _ _ ↦ le_rfl, rfl, rfl⟩

/-- Transitivity of `DominatesAMP`. -/
theorem DominatesAMP.trans {P : TaskRoutingProblem} {q : Fin P.numProfiles}
    {L₁ L₂ L₃ : PricingLabel P} (h₁₂ : DominatesAMP P q L₁ L₂)
    (h₂₃ : DominatesAMP P q L₂ L₃) : DominatesAMP P q L₁ L₃ := by
  rcases h₁₂ with ⟨ht₁, hc₁, hp₁, hfsd₁, hm₁, hq₁⟩
  rcases h₂₃ with ⟨ht₂, hc₂, hp₂, hfsd₂, hm₂, hq₂⟩
  refine ⟨ht₁.trans ht₂, hc₁.trans hc₂, fun i hi ↦ (hp₂ i hi).trans (hp₁ i hi),
    (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ hτ ↦ ?_, hm₁.trans hm₂, hq₁.trans hq₂⟩
  exact ((FinDist.fsdLeOn_def _ _ _ _).mp hfsd₂ τ (ht₁ ▸ hτ)).trans
    ((FinDist.fsdLeOn_def _ _ _ _).mp hfsd₁ τ hτ)

private lemma evalTaskSteps_last_bounds {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} (st₀ : StochasticTravelModel.PathTimingState P)
    (tasks : List (Fin P.numTasks)) (hne : tasks ≠ []) (v : Fin P.numTasks)
    (hlast : tasks.getLast? = some v)
    (hrecs : ∀ rec ∈ (M.evalTaskSteps q st₀ tasks).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) :
    (M.evalTaskSteps q st₀ tasks).2.loc = some v ∧
    P.earliestStart v + P.procTime v q ≤ (M.evalTaskSteps q st₀ tasks).2.dist.minSupport ∧
    (M.evalTaskSteps q st₀ tasks).2.dist.maxSupport ≤ P.extLatestFinish v := by
  induction tasks generalizing st₀ with
  | nil => exact absurd rfl hne
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
      refine ⟨by rw [StochasticTravelModel.stepTimingState_def],
        M.stepTimingState_minSupport_ge q st₀ i, ?_⟩
      have hmem : (⟨i, (M.stepTimingState q st₀ i).dist,
          (M.stepTimingState q st₀ i).qTime⟩ : StochasticTravelModel.TaskStepRecord P) ∈
          (M.evalTaskSteps q st₀ [i]).1 := by
        simp
      have hext := (satisfiesExtTimeWindow_iff_forall_support P i _).mp (hrecs _ hmem).2
      exact hext _ (M.stepTimingState q st₀ i).dist.maxSupport_mem_support
    | cons j rest' =>
      have hlast' : (j :: rest').getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hlast
      have hrecs' : ∀ rec ∈ (M.evalTaskSteps q (M.stepTimingState q st₀ i) (j :: rest')).1,
          SatisfiesChanceConstraint P rec.task rec.dist ∧
            SatisfiesExtTimeWindow P rec.task rec.dist := fun rec hrec ↦
        hrecs rec
          (by rw [StochasticTravelModel.evalTaskSteps_cons]; exact List.mem_cons_of_mem _ hrec)
      simpa [StochasticTravelModel.evalTaskSteps_cons] using ih _ (by simp) hlast' hrecs'

/-- Support lower bound `ES_v + p_{v,q} ≤ L.dist.minSupport` for a feasible `PricingLabel`. -/
theorem IsFeasibleLabel.minSupport_ge {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L : PricingLabel P} (hfeas : IsFeasibleLabel P M q L) :
    P.earliestStart L.lastTask + P.procTime L.lastTask q ≤ L.dist.minSupport := by
  have hb := (evalTaskSteps_last_bounds (StochasticTravelModel.initTimingState P L.leaveTime)
    L.path hfeas.path_ne_nil L.lastTask hfeas.getLast? hfeas.stepRecords_feasible).2.1
  rwa [hfeas.eval_eq, PricingLabel.toTimingState_def] at hb

/-- Support upper bound `L.dist.maxSupport ≤ LF_v^e` for a feasible `PricingLabel`. -/
theorem IsFeasibleLabel.maxSupport_le {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L : PricingLabel P} (hfeas : IsFeasibleLabel P M q L) :
    L.dist.maxSupport ≤ P.extLatestFinish L.lastTask := by
  have hb := (evalTaskSteps_last_bounds (StochasticTravelModel.initTimingState P L.leaveTime)
    L.path hfeas.path_ne_nil L.lastTask hfeas.getLast? hfeas.stepRecords_feasible).2.2
  rwa [hfeas.eval_eq, PricingLabel.toTimingState_def] at hb

/-- Every feasible `PricingLabel` satisfies `L.leaveTime < L.qTime`. -/
theorem IsFeasibleLabel.leaveTime_lt_qTime {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L : PricingLabel P} (hfeas : IsFeasibleLabel P M q L) :
    L.leaveTime < L.qTime := by
  have hlt := M.evalTaskSteps_qTime_lt_final_of_ne_nil q
    (StochasticTravelModel.initTimingState P L.leaveTime) hfeas.path_ne_nil
  rw [hfeas.eval_eq, PricingLabel.toTimingState_def] at hlt
  simpa [StochasticTravelModel.initTimingState_def] using hlt

/-- Every feasible `PricingLabel` satisfies `L.leaveTime ≤ L.qTime`. -/
theorem IsFeasibleLabel.leaveTime_le_qTime {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L : PricingLabel P} (hfeas : IsFeasibleLabel P M q L) :
    L.leaveTime ≤ L.qTime :=
  hfeas.leaveTime_lt_qTime.le

/-- Global FSD `FinDist.FsdLe L₁.dist L₂.dist` derived from `DominatesAMP` on feasible labels
via support bounds inside `[ES_v + p_{v,q}, LF_v^e]`. -/
theorem DominatesAMP.fsdLe {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L₁ L₂ : PricingLabel P}
    (hfeas₁ : IsFeasibleLabel P M q L₁) (hfeas₂ : IsFeasibleLabel P M q L₂)
    (hdom : DominatesAMP P q L₁ L₂) : FinDist.FsdLe L₁.dist L₂.dist := by
  have h1 : P.earliestStart L₁.lastTask + P.procTime L₁.lastTask q ≤ L₁.dist.minSupport :=
    hfeas₁.minSupport_ge
  have h2 : L₁.dist.maxSupport ≤ P.extLatestFinish L₁.lastTask := hfeas₁.maxSupport_le
  have h3 : P.earliestStart L₁.lastTask + P.procTime L₁.lastTask q ≤ L₂.dist.minSupport := by
    rw [hdom.1]; exact hfeas₂.minSupport_ge
  have h4 : L₂.dist.maxSupport ≤ P.extLatestFinish L₁.lastTask := by
    rw [hdom.1]; exact hfeas₂.maxSupport_le
  exact (FinDist.fsdLe_iff_fsdLeOn h1 h2 h3 h4).mpr hdom.2.2.2.1

/-- Iterated standard unreset AMP label extension along a task suffix `sfx`. -/
noncomputable def extendLabelsAMP (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) :
    PricingLabel P → List (Fin P.numTasks) → PricingLabel P
  | L, [] => L
  | L, j :: rest => extendLabelsAMP P M dual q (extendLabelAMP P M dual q L j) rest

@[simp]
theorem extendLabelsAMP_nil (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L : PricingLabel P) :
    extendLabelsAMP P M dual q L [] = L := by rfl

@[simp]
theorem extendLabelsAMP_cons (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L : PricingLabel P)
    (j : Fin P.numTasks) (rest : List (Fin P.numTasks)) :
    extendLabelsAMP P M dual q L (j :: rest) =
      extendLabelsAMP P M dual q (extendLabelAMP P M dual q L j) rest := by rfl

@[simp]
theorem extendLabelsAMP_leaveTime (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L : PricingLabel P)
    (sfx : List (Fin P.numTasks)) :
    (extendLabelsAMP P M dual q L sfx).leaveTime = L.leaveTime := by
  induction sfx generalizing L with
  | nil => rfl
  | cons j rest ih => simp [ih (extendLabelAMP P M dual q L j)]

@[simp]
theorem extendLabelsAMP_path (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L : PricingLabel P)
    (sfx : List (Fin P.numTasks)) :
    (extendLabelsAMP P M dual q L sfx).path = L.path ++ sfx := by
  induction sfx generalizing L with
  | nil => simp
  | cons j rest ih => simp [ih (extendLabelAMP P M dual q L j)]

theorem extendLabelsAMP_toTimingState (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L : PricingLabel P)
    (sfx : List (Fin P.numTasks)) :
    (extendLabelsAMP P M dual q L sfx).toTimingState =
      (M.evalTaskSteps q L.toTimingState sfx).2 := by
  induction sfx generalizing L with
  | nil => rw [extendLabelsAMP_nil, StochasticTravelModel.evalTaskSteps_nil]
  | cons j rest ih =>
    simp only [extendLabelsAMP_cons, StochasticTravelModel.evalTaskSteps_cons]
    rw [ih (extendLabelAMP P M dual q L j), extendLabelAMP_toTimingState]

theorem extendLabelsAMP_cost (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L : PricingLabel P)
    (sfx : List (Fin P.numTasks)) :
    (extendLabelsAMP P M dual q L sfx).cost =
      L.cost + chainWeightWith P M dual q (P.req q) L.toTimingState sfx := by
  induction sfx generalizing L with
  | nil => simp [chainWeightWith_nil]
  | cons j rest ih =>
    simp only [extendLabelsAMP_cons, chainWeightWith_cons]
    rw [ih (extendLabelAMP P M dual q L j), extendLabelAMP_toTimingState,
      extendLabelAMP_cost, ampArcWeightStep_def]
    ring

private lemma labelWorkforcePenalty_split_next (P : TaskRoutingProblem) (dual : DualSolution P)
    (w : Fin P.numSkills → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    labelWorkforcePenalty P dual w (a + 1) b + labelWorkforcePenalty P dual w (b + 1) c =
      labelWorkforcePenalty P dual w (a + 1) c := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · have hemp : labelWorkforcePenalty P dual w (a + 1) a = 0 := by
      simp [labelWorkforcePenalty_def]
    rw [hemp, zero_add]
  · exact labelWorkforcePenalty_split P dual w hlt hbc

private lemma extendLabelsAMP_feas_parts {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {dual : DualSolution P} {q : Fin P.numProfiles} {L : PricingLabel P}
    (hfeasL : IsFeasibleLabel P M q L) (sfx : List (Fin P.numTasks))
    (hfeasEnd : IsFeasibleLabel P M q (extendLabelsAMP P M dual q L sfx)) :
    (L.path ++ sfx).Nodup ∧
    (∀ i ∈ sfx, q ∈ P.compatProfiles i) ∧
    Finset.Icc L.leaveTime (M.evalTaskSteps q L.toTimingState sfx).2.qTime ⊆ P.horizon ∧
    (∀ rec ∈ (M.evalTaskSteps q L.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) := by
  have hpath := extendLabelsAMP_path P M dual q L sfx
  have hts := extendLabelsAMP_toTimingState P M dual q L sfx
  rw [isFeasibleLabel_def] at hfeasEnd
  rcases hfeasEnd with ⟨_, _, hnd, hc, hhor, _, hrecs, _, _⟩
  rw [extendLabelsAMP_leaveTime, hpath, M.evalTaskSteps_append] at hrecs
  dsimp only at hrecs
  rw [hfeasL.eval_eq] at hrecs
  have hq_eq : (extendLabelsAMP P M dual q L sfx).qTime =
      (M.evalTaskSteps q L.toTimingState sfx).2.qTime := by
    have := congrArg StochasticTravelModel.PathTimingState.qTime hts
    simpa [PricingLabel.toTimingState_def] using this
  refine ⟨hpath ▸ hnd, fun i hi ↦ hc i (hpath ▸ List.mem_append_right _ hi), ?_,
    fun rec hrec ↦ hrecs rec (List.mem_append_right _ hrec)⟩
  simpa [extendLabelsAMP_leaveTime, hq_eq] using hhor

private lemma closeLabelAMP_feas_parts {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {dual : DualSolution P} {q : Fin P.numProfiles} {L : PricingLabel P}
    (hfeasL : IsFeasibleLabel P M q L) (sfx : List (Fin P.numTasks))
    (hfeasS : IsFeasibleSinkLabel P M q
      (closeLabelAMP P M dual q (extendLabelsAMP P M dual q L sfx))) :
    (L.path ++ sfx).Nodup ∧
    (∀ i ∈ sfx, q ∈ P.compatProfiles i) ∧
    Finset.Icc L.leaveTime
      (closeLabelAMP P M dual q (extendLabelsAMP P M dual q L sfx)).returnTime ⊆ P.horizon ∧
    (∀ rec ∈ (M.evalTaskSteps q L.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) := by
  let L' := extendLabelsAMP P M dual q L sfx
  have hpath : L'.path = L.path ++ sfx := extendLabelsAMP_path P M dual q L sfx
  rw [isFeasibleSinkLabel_def] at hfeasS
  rcases hfeasS with ⟨_, hnd, hc, hhor, _, _, hrecs, _, _⟩
  simp only [closeLabelAMP_path, closeLabelAMP_leaveTime, extendLabelsAMP_path,
    extendLabelsAMP_leaveTime] at hnd hc hhor hrecs
  rw [M.evalTaskSteps_append] at hrecs
  dsimp only at hrecs
  rw [hfeasL.eval_eq] at hrecs
  exact ⟨hnd, fun i hi ↦ hc i (List.mem_append_right _ hi), hhor,
    fun rec hrec ↦ hrecs rec (List.mem_append_right _ hrec)⟩

private lemma nodup_append_of_fsd_forall₂ {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L₁ L₂ : PricingLabel P}
    (hfeas₁ : IsFeasibleLabel P M q L₁) (hfeas₂ : IsFeasibleLabel P M q L₂)
    (hsafe₁ : HasSafePerf P M q L₁)
    (hperf : ∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂.perf i ≤ L₁.perf i)
    {sfx : List (Fin P.numTasks)} (hnd₂ : (L₂.path ++ sfx).Nodup)
    (hcompat : ∀ i ∈ sfx, q ∈ P.compatProfiles i)
    (hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps q L₁.toTimingState sfx).1
      (M.evalTaskSteps q L₂.toTimingState sfx).1)
    (hrecs₂ : ∀ rec ∈ (M.evalTaskSteps q L₂.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) :
    (L₁.path ++ sfx).Nodup := by
  rw [List.nodup_append] at hnd₂ ⊢
  refine ⟨hfeas₁.nodup, hnd₂.2.1, fun i hi₁ j hj heq ↦ ?_⟩
  subst heq
  have hi_not₂ : i ∉ L₂.path := fun hi₂ ↦ hnd₂.2.2 i hi₂ i hj rfl
  have hp₂ : L₂.perf i = 1 := by
    have hle := hfeas₂.perf_le_one i
    have hnz : L₂.perf i ≠ 0 := fun h0 ↦ hi_not₂ (hfeas₂.perf_eq_zero_mem i h0)
    omega
  have hp₁ : L₁.perf i = 1 := by
    have hle₁ := hfeas₁.perf_le_one i
    have hle_dom := hperf i (hcompat i hj)
    omega
  rcases (hasSafePerf_def P M q L₁).mp hsafe₁ i hp₁ with hnot | hfail
  · exact hnot hi₁
  · obtain ⟨r₁, hr₁, hbad⟩ := hfail sfx hj
    rw [List.forall₂_iff_get] at hfor
    obtain ⟨hlen, hget⟩ := hfor
    obtain ⟨⟨idx, hidx₁⟩, hr₁_eq⟩ := List.mem_iff_get.mp hr₁
    have hidx₂ : idx < (M.evalTaskSteps q L₂.toTimingState sfx).1.length := hlen ▸ hidx₁
    obtain ⟨htask, hfsd_r⟩ := hget idx hidx₁ hidx₂
    obtain ⟨hch₂, hext₂⟩ := hrecs₂ _ (List.get_mem _ ⟨idx, hidx₂⟩)
    rw [hr₁_eq] at htask hfsd_r
    exact hbad ⟨htask ▸ satisfiesChanceConstraint_of_fsdLe P hfsd_r hch₂,
      htask ▸ satisfiesExtTimeWindow_of_fsdLe P hfsd_r hext₂⟩

private lemma isFeasibleAMPLabel_extendLabelsAMP {P : TaskRoutingProblem}
    {M : StochasticTravelModel P} {dual : DualSolution P} {q : Fin P.numProfiles}
    (L : PricingLabel P) (sfx : List (Fin P.numTasks))
    (hfeasL : IsFeasibleAMPLabel P M dual q L)
    (hnd : (L.path ++ sfx).Nodup)
    (hcompat : ∀ i ∈ sfx, q ∈ P.compatProfiles i)
    (hhor : Finset.Icc L.leaveTime (M.evalTaskSteps q L.toTimingState sfx).2.qTime ⊆ P.horizon)
    (hrecs : ∀ rec ∈ (M.evalTaskSteps q L.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) :
    IsFeasibleAMPLabel P M dual q (extendLabelsAMP P M dual q L sfx) := by
  induction sfx generalizing L with
  | nil => exact hfeasL
  | cons j rest ih =>
    have hj_not : j ∉ L.path := by
      rw [List.nodup_append] at hnd
      exact fun hj ↦ hnd.2.2 j hj j (by simp) rfl
    have hqj : q ∈ P.compatProfiles j := hcompat j (by simp)
    let next := M.stepTimingState q L.toTimingState j
    have hstep : SatisfiesChanceConstraint P j next.dist ∧ SatisfiesExtTimeWindow P j next.dist :=
      hrecs ⟨j, next.dist, next.qTime⟩ (by simp [next])
    have hhor_j : Finset.Icc L.leaveTime next.qTime ⊆ P.horizon := by
      intro τ hτ
      rw [Finset.mem_Icc] at hτ
      apply hhor
      rw [Finset.mem_Icc]
      refine ⟨hτ.1, hτ.2.trans ?_⟩
      simpa [StochasticTravelModel.evalTaskSteps_cons, next] using
        M.evalTaskSteps_qTime_le_final q next rest
    let L' := extendLabelAMP P M dual q L j
    have hfeasL' : IsFeasibleLabel P M q L' := by
      refine isFeasibleLabel_extend P M q L L' j hfeasL.feasible hj_not hqj
        (extendLabelAMP_leaveTime ..) (extendLabelAMP_lastTask ..) (extendLabelAMP_path ..)
        (extendLabelAMP_dist ..) (extendLabelAMP_qTime ..)
        (fun i ↦ ?_) (fun i hi ↦ ?_) hhor_j hstep
      · simp only [L', extendLabelAMP_perf]
        split_ifs
        · have := hfeasL.feasible.perf_le_one i; omega
        · exact hfeasL.feasible.perf_le_one i
      · simp only [L', extendLabelAMP_perf, extendLabelAMP_path] at hi ⊢
        rw [List.mem_append, List.mem_singleton]
        split_ifs at hi with hij
        · exact Or.inr hij
        · exact Or.inl (hfeasL.feasible.perf_eq_zero_mem i hi)
    have hcostL' : L'.cost = ampPrefixWeight P M dual q L'.leaveTime L'.path := by
      dsimp only [L']
      rw [extendLabelAMP_cost, extendLabelAMP_leaveTime, extendLabelAMP_path, hfeasL.cost_eq,
        ← hfeasL.feasible.eval_eq,
        ampPrefixWeight_append_singleton P M dual q L.leaveTime hfeasL.feasible.path_ne_nil j]
    have hts : L'.toTimingState = next := extendLabelAMP_toTimingState P M dual q L j
    have hnd' : (L'.path ++ rest).Nodup := by
      simpa [L', List.append_assoc] using hnd
    have hcompat' : ∀ i ∈ rest, q ∈ P.compatProfiles i := fun i hi ↦ hcompat i (by simp [hi])
    have hhor' : Finset.Icc L'.leaveTime (M.evalTaskSteps q L'.toTimingState rest).2.qTime ⊆
        P.horizon := by
      simpa [L', hts, StochasticTravelModel.evalTaskSteps_cons, next] using hhor
    have hrecs' : ∀ rec ∈ (M.evalTaskSteps q L'.toTimingState rest).1,
        SatisfiesChanceConstraint P rec.task rec.dist ∧
          SatisfiesExtTimeWindow P rec.task rec.dist := fun rec hrec ↦ by
      apply hrecs
      rw [StochasticTravelModel.evalTaskSteps_cons]
      exact List.mem_cons_of_mem _ (by simpa [hts, next] using hrec)
    exact ih L' ((isFeasibleAMPLabel_def P M dual q L').mpr ⟨hfeasL', hcostL'⟩)
      hnd' hcompat' hhor' hrecs'

/-- One-step soundness of `DominatesAMP` (`sections/solution_approach.tex`) without bin-invariance:
if `L₁` dominates `L₂` via `DominatesAMP`, `L₁` satisfies `HasSafePerf`, and extending `L₂` along
`j` gives a feasible AMP label `L₂'`, then `j ∉ L₁.path`, extending `L₁` along `j` gives a
feasible AMP label `L₁'` with `L₁'.cost ≤ L₂'.cost`, `FsdLe L₁'.dist L₂'.dist`,
`L₁'.qTime ≤ L₂'.qTime`, and `L₂'.perf i ≤ L₁'.perf i` for all `q ∈ P.compatProfiles i`. -/
theorem dominatesAMP_step_sound (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L₁ L₂ : PricingLabel P)
    (j : Fin P.numTasks)
    (hfeas₁ : IsFeasibleAMPLabel P M dual q L₁)
    (hfeas₂ : IsFeasibleAMPLabel P M dual q L₂)
    (hsafe₁ : HasSafePerf P M q L₁)
    (hdom : DominatesAMP P q L₁ L₂)
    (hfeas₂' : IsFeasibleAMPLabel P M dual q (extendLabelAMP P M dual q L₂ j)) :
    let L₁' := extendLabelAMP P M dual q L₁ j
    let L₂' := extendLabelAMP P M dual q L₂ j
    j ∉ L₁.path ∧ IsFeasibleAMPLabel P M dual q L₁' ∧ L₁'.cost ≤ L₂'.cost ∧
      FinDist.FsdLe L₁'.dist L₂'.dist ∧ L₁'.qTime ≤ L₂'.qTime ∧
      (∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂'.perf i ≤ L₁'.perf i) := by
  intro L₁' L₂'
  have hfeas₂'_lbl : IsFeasibleLabel P M q (extendLabelsAMP P M dual q L₂ [j]) := hfeas₂'.feasible
  obtain ⟨hnd₂, hcompat, hhor₂, hrecs₂⟩ :=
    extendLabelsAMP_feas_parts hfeas₂.feasible [j] hfeas₂'_lbl
  have hfsd := hdom.fsdLe hfeas₁.feasible hfeas₂.feasible
  have hloc : L₁.toTimingState.loc = L₂.toTimingState.loc := by
    simp [PricingLabel.toTimingState_def, hdom.1]
  have hstep_le := M.stepTimingState_fsdLe_of_median_eq q hloc (by simpa using hfsd)
    (by simpa using hdom.2.2.2.2.1) (by simpa using hdom.2.2.2.2.2.le) j
  have hq_eq : (M.stepTimingState q L₁.toTimingState j).qTime =
      (M.stepTimingState q L₂.toTimingState j).qTime := by
    rw [M.stepTimingState_def, M.stepTimingState_def, PricingLabel.toTimingState_def,
      PricingLabel.toTimingState_def, hdom.1, hdom.2.2.2.2.1, hdom.2.2.2.2.2]
  have hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps q L₁.toTimingState [j]).1
      (M.evalTaskSteps q L₂.toTimingState [j]).1 := by
    simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
    exact List.Forall₂.cons ⟨rfl, hstep_le.2.1⟩ List.Forall₂.nil
  have hnd₁ : (L₁.path ++ [j]).Nodup :=
    nodup_append_of_fsd_forall₂ hfeas₁.feasible hfeas₂.feasible hsafe₁ hdom.2.2.1 hnd₂ hcompat
      hfor hrecs₂
  have hj_not₁ : j ∉ L₁.path := by
    rw [List.nodup_append] at hnd₁
    exact fun hj ↦ hnd₁.2.2 j hj j (by simp) rfl
  have hhor₁ : Finset.Icc L₁.leaveTime (M.evalTaskSteps q L₁.toTimingState [j]).2.qTime ⊆
      P.horizon := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
      at hτ
    by_cases hle : τ ≤ L₁.qTime
    · exact hfeas₁.feasible.horizon (Finset.mem_Icc.mpr ⟨hτ.1, hle⟩)
    · apply hhor₂
      rw [Finset.mem_Icc]
      have hlt₂ := hfeas₂.feasible.leaveTime_lt_qTime
      simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
      have hq12 := hdom.2.2.2.2.2
      omega
  have hrecs₁ : ∀ rec ∈ (M.evalTaskSteps q L₁.toTimingState [j]).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := by
    intro rec hrec
    simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hrec
    subst hrec
    have hrec₂ := hrecs₂ ⟨j, (M.stepTimingState q L₂.toTimingState j).dist,
      (M.stepTimingState q L₂.toTimingState j).qTime⟩ (by simp)
    exact ⟨satisfiesChanceConstraint_of_fsdLe P hstep_le.2.1 hrec₂.1,
      satisfiesExtTimeWindow_of_fsdLe P hstep_le.2.1 hrec₂.2⟩
  have hfeas₁' := isFeasibleAMPLabel_extendLabelsAMP L₁ [j] hfeas₁ hnd₁ hcompat hhor₁ hrecs₁
  have hcost_le : L₁'.cost ≤ L₂'.cost := by
    dsimp only [L₁', L₂']
    rw [extendLabelAMP_cost, extendLabelAMP_cost, ampArcWeightStep_def, ampArcWeightStep_def]
    have htc := taskExpectedCost_le_of_fsdLe P j hstep_le.2.1
    have hq_prev : L₁.toTimingState.qTime = L₂.toTimingState.qTime := by
      simp [hdom.2.2.2.2.2]
    have hq_next : (M.stepTimingState q L₁.toTimingState j).qTime =
        (M.stepTimingState q L₂.toTimingState j).qTime := hq_eq
    rw [hq_prev, hq_next]
    linarith [hdom.2.1]
  refine ⟨hj_not₁, hfeas₁', hcost_le, by simpa [L₁', L₂'] using hstep_le.2.1,
    by simpa [L₁', L₂'] using hstep_le.2.2, fun i hi ↦ ?_⟩
  dsimp only [L₁', L₂']
  rw [extendLabelAMP_perf, extendLabelAMP_perf]
  split_ifs with hij
  · have h1 := hfeas₁.feasible.perf_le_one i
    have h2 := hfeas₂.feasible.perf_le_one i
    have hi_not₂ : i ∉ L₂.path := hij ▸ (by
      rw [List.nodup_append] at hnd₂
      exact fun h ↦ hnd₂.2.2 j h j (by simp) rfl)
    have hp2 : L₂.perf i = 1 := by
      have hnz : L₂.perf i ≠ 0 := fun h0 ↦ hi_not₂ (hfeas₂.feasible.perf_eq_zero_mem i h0)
      omega
    have hp1 : L₁.perf i = 1 := by have := hdom.2.2.1 i hi; omega
    omega
  · exact hdom.2.2.1 i hi

/-- Closing soundness of `DominatesAMP` along the sink arc `(v, o')`: if `L₁` dominates `L₂` via
`DominatesAMP` and `closeLabelAMP P M dual q L₂` is a feasible AMP sink label, then
`closeLabelAMP P M dual q L₁` is a feasible AMP sink label with cost at most
`(closeLabelAMP P M dual q L₂).cost`. -/
theorem dominatesAMP_close_sound (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L₁ L₂ : PricingLabel P)
    (hfeas₁ : IsFeasibleAMPLabel P M dual q L₁)
    (hfeas₂ : IsFeasibleAMPLabel P M dual q L₂)
    (hdom : DominatesAMP P q L₁ L₂)
    (hclose₂ : IsFeasibleAMPSinkLabel P M dual q (closeLabelAMP P M dual q L₂)) :
    IsFeasibleAMPSinkLabel P M dual q (closeLabelAMP P M dual q L₁) ∧
      (closeLabelAMP P M dual q L₁).cost ≤ (closeLabelAMP P M dual q L₂).cost := by
  have htr_eq :
      L₁.qTime + M.quantileTravelTime (P.binOf L₁.dist.median) (some L₁.lastTask) none =
        L₂.qTime + M.quantileTravelTime (P.binOf L₂.dist.median) (some L₂.lastTask) none := by
    rw [hdom.1, hdom.2.2.2.2.1, hdom.2.2.2.2.2]
  have hhor₁ : Finset.Icc L₁.leaveTime
      (L₁.qTime + M.quantileTravelTime (P.binOf L₁.dist.median) (some L₁.lastTask) none) ⊆
      P.horizon := by
    intro τ hτ
    rw [Finset.mem_Icc, htr_eq] at hτ
    by_cases hle : τ ≤ L₁.qTime
    · exact hfeas₁.feasible.horizon (Finset.mem_Icc.mpr ⟨hτ.1, hle⟩)
    · apply hclose₂.feasible.horizon
      rw [Finset.mem_Icc, closeLabelAMP_leaveTime, closeLabelAMP_returnTime]
      have hlt₂ := hfeas₂.feasible.leaveTime_lt_qTime
      have hq12 := hdom.2.2.2.2.2
      omega
  refine ⟨isFeasibleAMPSinkLabel_closeLabelAMP P M dual q L₁ hfeas₁ hhor₁, ?_⟩
  simp only [closeLabelAMP_cost, ampArcWeightEnd_def, PricingLabel.toTimingState_loc,
    PricingLabel.toTimingState_dist, PricingLabel.toTimingState_qTime]
  rw [hdom.1, hdom.2.2.2.2.1, hdom.2.2.2.2.2]
  linarith [hdom.2.1]

private lemma sum_taskExpectedCost_le_of_forall₂ (P : TaskRoutingProblem)
    {l₁ l₂ : List (StochasticTravelModel.TaskStepRecord P)}
    (hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist) l₁ l₂) :
    (l₁.map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum ≤
      (l₂.map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum := by
  induction hfor with
  | nil => exact le_rfl
  | cons h hd ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h.1 ▸ taskExpectedCost_le_of_fsdLe P _ h.2) ih

/-- Multi-step soundness of `DominatesAMP` under time-bin FSD monotonicity (`IsBinFsdMonotone`):
if `M.IsBinFsdMonotone` holds and `L₁` dominates `L₂` via `DominatesAMP` (with
`HasSafePerf P M q L₁`), then any suffix `sfx` completing `L₂` to a feasible AMP sink label also
completes `L₁` to a feasible AMP sink label (and corresponding `TeamRoute`) of cost at most `L₂`'s
completion cost. -/
theorem dominatesAMP_suffix_of_binMono (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L₁ L₂ : PricingLabel P)
    (hmono : M.IsBinFsdMonotone)
    (hfeas₁ : IsFeasibleAMPLabel P M dual q L₁)
    (hfeas₂ : IsFeasibleAMPLabel P M dual q L₂)
    (hsafe₁ : HasSafePerf P M q L₁)
    (hdom : DominatesAMP P q L₁ L₂)
    (sfx : List (Fin P.numTasks))
    (hclose₂ : IsFeasibleAMPSinkLabel P M dual q
      (closeLabelAMP P M dual q (extendLabelsAMP P M dual q L₂ sfx))) :
    let S₁ := closeLabelAMP P M dual q (extendLabelsAMP P M dual q L₁ sfx)
    let S₂ := closeLabelAMP P M dual q (extendLabelsAMP P M dual q L₂ sfx)
    IsFeasibleAMPSinkLabel P M dual q S₁ ∧ S₁.cost ≤ S₂.cost ∧
      ∃ tr₁ : TeamRoute P M, tr₁.route.tasks = L₁.path ++ sfx ∧ tr₁.profile = q ∧
        tr₁.leaveTime = L₁.leaveTime ∧ ampReducedCost P M dual tr₁ ≤ S₂.cost := by
  intro S₁ S₂
  obtain ⟨hnd₂, hcompat, hhor₂, hrecs₂⟩ :=
    closeLabelAMP_feas_parts hfeas₂.feasible sfx hclose₂.feasible
  have hfsd := hdom.fsdLe hfeas₁.feasible hfeas₂.feasible
  have hloc : L₁.toTimingState.loc = L₂.toTimingState.loc := by
    simp [PricingLabel.toTimingState_def, hdom.1]
  have hev := M.evalTaskSteps_fsdLe_of_binMono hmono q hloc (by simpa using hfsd)
    (by simpa using hdom.2.2.2.2.2.le) sfx
  have hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps q L₁.toTimingState sfx).1
      (M.evalTaskSteps q L₂.toTimingState sfx).1 :=
    hev.2.2.2.imp (fun _ _ ⟨ht, hf, _⟩ ↦ ⟨ht, hf⟩)
  have hnd₁ : (L₁.path ++ sfx).Nodup :=
    nodup_append_of_fsd_forall₂ hfeas₁.feasible hfeas₂.feasible hsafe₁ hdom.2.2.1 hnd₂ hcompat
      hfor hrecs₂
  have hrecs₁ : ∀ rec ∈ (M.evalTaskSteps q L₁.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := by
    intro rec hrec
    obtain ⟨⟨idx, hidx₁⟩, hrec_eq⟩ := List.mem_iff_get.mp hrec
    rw [List.forall₂_iff_get] at hfor
    obtain ⟨hlen, hget⟩ := hfor
    have hidx₂ : idx < (M.evalTaskSteps q L₂.toTimingState sfx).1.length := hlen ▸ hidx₁
    obtain ⟨htask, hfsd_r⟩ := hget idx hidx₁ hidx₂
    obtain ⟨hch₂, hext₂⟩ := hrecs₂ _ (List.get_mem _ ⟨idx, hidx₂⟩)
    rw [hrec_eq] at htask hfsd_r
    exact ⟨htask ▸ satisfiesChanceConstraint_of_fsdLe P hfsd_r hch₂,
      htask ▸ satisfiesExtTimeWindow_of_fsdLe P hfsd_r hext₂⟩
  let L₁' := extendLabelsAMP P M dual q L₁ sfx
  let L₂' := extendLabelsAMP P M dual q L₂ sfx
  have hq_ret_le :
      M.quantileTravelTime (P.binOf L₁'.dist.median) (some L₁'.lastTask) none ≤
        M.quantileTravelTime (P.binOf L₂'.dist.median) (some L₂'.lastTask) none := by
    have hts1 := extendLabelsAMP_toTimingState P M dual q L₁ sfx
    have hts2 := extendLabelsAMP_toTimingState P M dual q L₂ sfx
    have hloc1 : some L₁'.lastTask = (M.evalTaskSteps q L₁.toTimingState sfx).2.loc := by
      simpa [PricingLabel.toTimingState_def] using
        congrArg StochasticTravelModel.PathTimingState.loc hts1
    have hloc2 : some L₂'.lastTask = (M.evalTaskSteps q L₂.toTimingState sfx).2.loc := by
      simpa [PricingLabel.toTimingState_def] using
        congrArg StochasticTravelModel.PathTimingState.loc hts2
    have hmed' : L₁'.dist.median ≤ L₂'.dist.median := by
      have hfd1 : L₁'.dist = (M.evalTaskSteps q L₁.toTimingState sfx).2.dist := by
        simpa [PricingLabel.toTimingState_def] using
          congrArg StochasticTravelModel.PathTimingState.dist hts1
      have hfd2 : L₂'.dist = (M.evalTaskSteps q L₂.toTimingState sfx).2.dist := by
        simpa [PricingLabel.toTimingState_def] using
          congrArg StochasticTravelModel.PathTimingState.dist hts2
      rw [hfd1, hfd2, FinDist.median_def, FinDist.median_def]
      exact FinDist.quantile_le_of_fsdLe hev.2.1 (by norm_num)
    rw [hloc1, hloc2, hev.1, StochasticTravelModel.quantileTravelTime_def,
      StochasticTravelModel.quantileTravelTime_def]
    exact FinDist.quantile_le_of_fsdLe
      ((StochasticTravelModel.isBinFsdMonotone_def M).mp hmono _ _ hmed' _ none) P.gamma_le_one
  have hq1_eq : L₁'.qTime = (M.evalTaskSteps q L₁.toTimingState sfx).2.qTime := by
    simpa [PricingLabel.toTimingState_def] using
      congrArg StochasticTravelModel.PathTimingState.qTime
        (extendLabelsAMP_toTimingState P M dual q L₁ sfx)
  have hq2_eq : L₂'.qTime = (M.evalTaskSteps q L₂.toTimingState sfx).2.qTime := by
    simpa [PricingLabel.toTimingState_def] using
      congrArg StochasticTravelModel.PathTimingState.qTime
        (extendLabelsAMP_toTimingState P M dual q L₂ sfx)
  have htr_le : S₁.returnTime ≤ S₂.returnTime := by
    rw [show S₁.returnTime = L₁'.qTime + M.quantileTravelTime (P.binOf L₁'.dist.median)
        (some L₁'.lastTask) none from closeLabelAMP_returnTime P M dual q L₁',
      show S₂.returnTime = L₂'.qTime + M.quantileTravelTime (P.binOf L₂'.dist.median)
        (some L₂'.lastTask) none from closeLabelAMP_returnTime P M dual q L₂',
      hq1_eq, hq2_eq]
    exact Nat.add_le_add hev.2.2.1 hq_ret_le
  have hhor_S₁ : Finset.Icc L₁.leaveTime S₁.returnTime ⊆ P.horizon := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    by_cases hle : τ ≤ L₁.qTime
    · exact hfeas₁.feasible.horizon (Finset.mem_Icc.mpr ⟨hτ.1, hle⟩)
    · apply hhor₂
      rw [Finset.mem_Icc]
      have hlt₂ := hfeas₂.feasible.leaveTime_lt_qTime
      have hq12 := hdom.2.2.2.2.2
      have hτ_le : τ ≤ S₂.returnTime := hτ.2.trans htr_le
      exact ⟨by omega, hτ_le⟩
  have hhor_L₁' : Finset.Icc L₁.leaveTime (M.evalTaskSteps q L₁.toTimingState sfx).2.qTime ⊆
      P.horizon := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    apply hhor_S₁
    rw [Finset.mem_Icc]
    refine ⟨hτ.1, hτ.2.trans ?_⟩
    rw [show S₁.returnTime = L₁'.qTime + M.quantileTravelTime (P.binOf L₁'.dist.median)
      (some L₁'.lastTask) none from closeLabelAMP_returnTime P M dual q L₁', hq1_eq]
    exact Nat.le_add_right _ _
  have hfeas₁' := isFeasibleAMPLabel_extendLabelsAMP L₁ sfx hfeas₁ hnd₁ hcompat hhor_L₁' hrecs₁
  have hhor_close₁ : Finset.Icc L₁'.leaveTime
      (L₁'.qTime + M.quantileTravelTime (P.binOf L₁'.dist.median) (some L₁'.lastTask) none) ⊆
      P.horizon := by
    simpa [S₁, L₁', extendLabelsAMP_leaveTime] using hhor_S₁
  have hclose₁ := isFeasibleAMPSinkLabel_closeLabelAMP P M dual q L₁' hfeas₁' hhor_close₁
  have hs1_eq : S₁.cost = L₁.cost +
      ((M.evalTaskSteps q L₁.toTimingState sfx).1.map
        (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum -
      (sfx.map dual.mu).sum -
      labelWorkforcePenalty P dual (P.req q) (L₁.qTime + 1) S₁.returnTime := by
    dsimp only [S₁]
    rw [closeLabelAMP_cost, ampArcWeightEnd_def, extendLabelsAMP_cost, chainWeightWith_eq]
    simp only [PricingLabel.toTimingState_loc, PricingLabel.toTimingState_dist,
      PricingLabel.toTimingState_qTime]
    have hsplit := labelWorkforcePenalty_split_next P dual (P.req q)
      (M.evalTaskSteps_qTime_le_final q L₁.toTimingState sfx)
      (c := S₁.returnTime)
      (by simp only [S₁, closeLabelAMP_returnTime]
          rw [hq1_eq]
          exact Nat.le_add_right _ _)
    have hret1 : (extendLabelsAMP P M dual q L₁ sfx).qTime +
        M.quantileTravelTime (P.binOf (extendLabelsAMP P M dual q L₁ sfx).dist.median)
          (some (extendLabelsAMP P M dual q L₁ sfx).lastTask) none = S₁.returnTime :=
      (closeLabelAMP_returnTime P M dual q L₁').symm
    have hq1' : (extendLabelsAMP P M dual q L₁ sfx).qTime =
        (M.evalTaskSteps q L₁.toTimingState sfx).2.qTime := hq1_eq
    change _ = _ - labelWorkforcePenalty P dual (P.req q) (L₁.qTime + 1) S₁.returnTime
    rw [PricingLabel.toTimingState_qTime] at hsplit
    rw [hret1, hq1']
    linarith
  have hs2_eq : S₂.cost = L₂.cost +
      ((M.evalTaskSteps q L₂.toTimingState sfx).1.map
        (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum -
      (sfx.map dual.mu).sum -
      labelWorkforcePenalty P dual (P.req q) (L₂.qTime + 1) S₂.returnTime := by
    dsimp only [S₂]
    rw [closeLabelAMP_cost, ampArcWeightEnd_def, extendLabelsAMP_cost, chainWeightWith_eq]
    simp only [PricingLabel.toTimingState_loc, PricingLabel.toTimingState_dist,
      PricingLabel.toTimingState_qTime]
    have hsplit := labelWorkforcePenalty_split_next P dual (P.req q)
      (M.evalTaskSteps_qTime_le_final q L₂.toTimingState sfx)
      (c := S₂.returnTime)
      (by simp only [S₂, closeLabelAMP_returnTime]
          rw [hq2_eq]
          exact Nat.le_add_right _ _)
    have hret2 : (extendLabelsAMP P M dual q L₂ sfx).qTime +
        M.quantileTravelTime (P.binOf (extendLabelsAMP P M dual q L₂ sfx).dist.median)
          (some (extendLabelsAMP P M dual q L₂ sfx).lastTask) none = S₂.returnTime :=
      (closeLabelAMP_returnTime P M dual q L₂').symm
    have hq2' : (extendLabelsAMP P M dual q L₂ sfx).qTime =
        (M.evalTaskSteps q L₂.toTimingState sfx).2.qTime := hq2_eq
    change _ = _ - labelWorkforcePenalty P dual (P.req q) (L₂.qTime + 1) S₂.returnTime
    rw [PricingLabel.toTimingState_qTime] at hsplit
    rw [hret2, hq2']
    linarith
  have hpen_le :
      labelWorkforcePenalty P dual (P.req q) (L₂.qTime + 1) S₂.returnTime ≤
        labelWorkforcePenalty P dual (P.req q) (L₁.qTime + 1) S₁.returnTime :=
    labelWorkforcePenalty_mono_interval P dual (P.req q)
      (by rw [hdom.2.2.2.2.2]) htr_le
  have hcost_le : S₁.cost ≤ S₂.cost := by
    rw [hs1_eq, hs2_eq]
    have hsum := sum_taskExpectedCost_le_of_forall₂ P hfor
    linarith [hdom.2.1]
  refine ⟨hclose₁, hcost_le, teamRouteOfSinkLabel P M q S₁ hclose₁.feasible, ?_, by simp, ?_, ?_⟩
  · rw [teamRouteOfSinkLabel_tasks]; simp [S₁]
  · rw [teamRouteOfSinkLabel_leaveTime]; simp [S₁]
  · rw [ampReducedCost_teamRouteOfSinkLabel P M dual q S₁ hclose₁]
    exact hcost_le

/-- Multi-step soundness of `DominatesAMP` under bin-invariance (specialization of
`dominatesAMP_suffix_of_binMono`). -/
theorem dominatesAMP_suffix_of_binInvariant (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (L₁ L₂ : PricingLabel P)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    (hfeas₁ : IsFeasibleAMPLabel P M dual q L₁)
    (hfeas₂ : IsFeasibleAMPLabel P M dual q L₂)
    (hsafe₁ : HasSafePerf P M q L₁)
    (hdom : DominatesAMP P q L₁ L₂)
    (sfx : List (Fin P.numTasks))
    (hclose₂ : IsFeasibleAMPSinkLabel P M dual q
      (closeLabelAMP P M dual q (extendLabelsAMP P M dual q L₂ sfx))) :
    let S₁ := closeLabelAMP P M dual q (extendLabelsAMP P M dual q L₁ sfx)
    let S₂ := closeLabelAMP P M dual q (extendLabelsAMP P M dual q L₂ sfx)
    IsFeasibleAMPSinkLabel P M dual q S₁ ∧ S₁.cost ≤ S₂.cost ∧
      ∃ tr₁ : TeamRoute P M, tr₁.route.tasks = L₁.path ++ sfx ∧ tr₁.profile = q ∧
        tr₁.leaveTime = L₁.leaveTime ∧ ampReducedCost P M dual tr₁ ≤ S₂.cost :=
  dominatesAMP_suffix_of_binMono P M dual q L₁ L₂
    (StochasticTravelModel.isBinFsdMonotone_of_binInvariant hbin)
    hfeas₁ hfeas₂ hsafe₁ hdom sfx hclose₂

end AMPDominance

/-! ### Section 5.3: Definition 2 (DMP Dominance Rule) -/

section DMPDominance

/-- DMP label dominance rule (Definition 2, `sections/solution_approach.tex`):
`L₁` dominates `L₂` in $\mathcal{G}^{q,s}$ if they share the same terminal task, their reduced
costs offset by `labelWorkforcePenalty` satisfy Eq. (21), task availability satisfies
`L₂.perf i ≤ L₁.perf i` for `q`-compatible `i`, `L₁.dist` dominates `L₂.dist` in FSD on
`[ES_v + p_{v,q}, LF_v^e]`, median and `ω_γ`-scenario finish times coincide, and
`L₂.leaveTime ≤ L₁.leaveTime` (Eq. (26)). -/
def DominatesDMP (P : TaskRoutingProblem) (dual : DualSolution P) (q : Fin P.numProfiles)
    (s : Fin P.numSkills → ℕ) (L₁ L₂ : PricingLabel P) : Prop :=
  L₁.lastTask = L₂.lastTask ∧
  L₁.cost + labelWorkforcePenalty P dual s L₁.leaveTime L₁.qTime ≤
    L₂.cost + labelWorkforcePenalty P dual s L₂.leaveTime L₂.qTime ∧
  (∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂.perf i ≤ L₁.perf i) ∧
  FinDist.FsdLeOn (P.earliestStart L₁.lastTask + P.procTime L₁.lastTask q)
    (P.extLatestFinish L₁.lastTask) L₁.dist L₂.dist ∧
  L₁.dist.median = L₂.dist.median ∧
  L₁.qTime = L₂.qTime ∧
  L₂.leaveTime ≤ L₁.leaveTime

/-- Definitional unfolding for `DominatesDMP`. -/
theorem dominatesDMP_def (P : TaskRoutingProblem) (dual : DualSolution P)
    (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) (L₁ L₂ : PricingLabel P) :
    DominatesDMP P dual q s L₁ L₂ =
      (L₁.lastTask = L₂.lastTask ∧
       L₁.cost + labelWorkforcePenalty P dual s L₁.leaveTime L₁.qTime ≤
         L₂.cost + labelWorkforcePenalty P dual s L₂.leaveTime L₂.qTime ∧
       (∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂.perf i ≤ L₁.perf i) ∧
       FinDist.FsdLeOn (P.earliestStart L₁.lastTask + P.procTime L₁.lastTask q)
         (P.extLatestFinish L₁.lastTask) L₁.dist L₂.dist ∧
       L₁.dist.median = L₂.dist.median ∧
       L₁.qTime = L₂.qTime ∧
       L₂.leaveTime ≤ L₁.leaveTime) := by rfl

/-- Reflexivity of `DominatesDMP`. -/
theorem DominatesDMP.refl (P : TaskRoutingProblem) (dual : DualSolution P)
    (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) (L : PricingLabel P) :
    DominatesDMP P dual q s L L :=
  ⟨rfl, le_rfl, fun _ _ ↦ le_rfl, (FinDist.fsdLeOn_def _ _ _ _).mpr fun _ _ ↦ le_rfl,
    rfl, rfl, le_rfl⟩

/-- Transitivity of `DominatesDMP`. -/
theorem DominatesDMP.trans {P : TaskRoutingProblem} {dual : DualSolution P}
    {q : Fin P.numProfiles} {s : Fin P.numSkills → ℕ} {L₁ L₂ L₃ : PricingLabel P}
    (h₁₂ : DominatesDMP P dual q s L₁ L₂) (h₂₃ : DominatesDMP P dual q s L₂ L₃) :
    DominatesDMP P dual q s L₁ L₃ := by
  rcases h₁₂ with ⟨ht₁, hc₁, hp₁, hfsd₁, hm₁, hq₁, htl₁⟩
  rcases h₂₃ with ⟨ht₂, hc₂, hp₂, hfsd₂, hm₂, hq₂, htl₂⟩
  refine ⟨ht₁.trans ht₂, hc₁.trans hc₂, fun i hi ↦ (hp₂ i hi).trans (hp₁ i hi),
    (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ hτ ↦
      ((FinDist.fsdLeOn_def _ _ _ _).mp hfsd₂ τ (ht₁ ▸ hτ)).trans
        ((FinDist.fsdLeOn_def _ _ _ _).mp hfsd₁ τ hτ),
    hm₁.trans hm₂, hq₁.trans hq₂, htl₂.trans htl₁⟩

/-- Any `DominatesDMP` relation in $\mathcal{G}^{q,s}$ implies `DominatesAMP`
(`sections/solution_approach.tex`). -/
theorem DominatesDMP.to_dominatesAMP {P : TaskRoutingProblem} {dual : DualSolution P}
    {q : Fin P.numProfiles} {s : Fin P.numSkills → ℕ} {L₁ L₂ : PricingLabel P}
    (hdom : DominatesDMP P dual q s L₁ L₂) : DominatesAMP P q L₁ L₂ := by
  rcases hdom with ⟨ht, hcost, hperf, hfsd, hmed, hq, htl⟩
  have hpen : labelWorkforcePenalty P dual s L₂.leaveTime L₂.qTime ≤
      labelWorkforcePenalty P dual s L₁.leaveTime L₁.qTime :=
    labelWorkforcePenalty_mono_interval P dual s htl (by rw [hq])
  exact ⟨ht, by linarith, hperf, hfsd, hmed, hq⟩

end DMPDominance

end Papers.arxiv_2405_20912
