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

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Basic
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.PricingNetwork
public import Papers.arxiv_2405_20912.PricingLabels
public import Papers.arxiv_2405_20912.PricingDominance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DMP Dominance Soundness and Appendix E Label Transfer

Formalization under standard Lean axioms of DMP dominance soundness (Definition 2) and Appendix
E label transfer and Lemmas 1–2 (`sections/appendix.tex`, Appendix E) from Hagn, Kolisch,
Dall'Olio, and Weltge (`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.extendLabelsDMP`,
  `Papers.arxiv_2405_20912.DominatesDMPSink`,
  `Papers.arxiv_2405_20912.dominatesDMP_step_sound`,
  `Papers.arxiv_2405_20912.dominatesDMP_close_sound`,
  `Papers.arxiv_2405_20912.dominatesDMP_suffix_sink_of_binMono`,
  `Papers.arxiv_2405_20912.dominatesDMP_suffix_of_binMono`,
  `Papers.arxiv_2405_20912.dominatesDMP_suffix_of_binInvariant`: iterated DMP label extension,
  sink DMP dominance, and one-step / closing / multi-step soundness under `IsBinFsdMonotone` and
  bin-invariance.
- `Papers.arxiv_2405_20912.transferLabelDMP`,
  `Papers.arxiv_2405_20912.transferSinkLabelDMP`,
  `Papers.arxiv_2405_20912.isFeasibleDMPLabel_transferLabelDMP`,
  `Papers.arxiv_2405_20912.isFeasibleDMPSinkLabel_transferSinkLabelDMP`,
  `Papers.arxiv_2405_20912.dominatesDMP_transferLabelDMP_iff`,
  `Papers.arxiv_2405_20912.dominatesDMPSink_transferSinkLabelDMP_iff`: Appendix E label transfer
  and Lemmas 1–2.

## Source correspondence

- `sections/solution_approach.tex` (Section 5.3) and
  `sections/appendix.tex` (Appendix E, `arXiv:2405.20912v6`).

## Formalization notes

None (see `PricingEquivalenceCE` and `PricingEquivalence` for Appendix E Lemma 3 / Theorem 3
counterexamples and repairs).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### DMP Dominance Soundness (Definition 2) -/

section DMPSoundness

section
variable (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
variable (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)

/-- Iterated standard unreset DMP label extension along a task suffix `sfx`. -/
noncomputable def extendLabelsDMP (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    PricingLabel P :=
  match sfx with
  | [] => L
  | j :: rest => extendLabelsDMP (extendLabelDMP P M dual q s L j) rest

@[simp] theorem extendLabelsDMP_nil (L : PricingLabel P) :
    extendLabelsDMP P M dual q s L [] = L := by rfl
@[simp] theorem extendLabelsDMP_cons (L : PricingLabel P) (j : Fin P.numTasks)
    (rest : List (Fin P.numTasks)) :
    extendLabelsDMP P M dual q s L (j :: rest) =
      extendLabelsDMP P M dual q s (extendLabelDMP P M dual q s L j) rest := by rfl

/-- Definitional unfolding for `extendLabelsDMP`. -/
theorem extendLabelsDMP_def (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    extendLabelsDMP P M dual q s L sfx = match sfx with
      | [] => L
      | j :: rest => extendLabelsDMP P M dual q s (extendLabelDMP P M dual q s L j) rest := by
  cases sfx with
  | nil => rfl
  | cons j rest => exact extendLabelsDMP_cons P M dual q s L j rest
@[simp] theorem extendLabelsDMP_leaveTime (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    (extendLabelsDMP P M dual q s L sfx).leaveTime = L.leaveTime := by
  induction sfx generalizing L with | nil => rfl | cons _ _ ih => simp [ih]
@[simp] theorem extendLabelsDMP_path (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    (extendLabelsDMP P M dual q s L sfx).path = L.path ++ sfx := by
  induction sfx generalizing L with | nil => simp | cons _ _ ih => simp [ih]

/-- Timing state extracted from `extendLabelsDMP`. -/
theorem extendLabelsDMP_toTimingState (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    (extendLabelsDMP P M dual q s L sfx).toTimingState =
      (M.evalTaskSteps q L.toTimingState sfx).2 := by
  induction sfx generalizing L with
  | nil => rw [extendLabelsDMP_nil, StochasticTravelModel.evalTaskSteps_nil]
  | cons _ _ ih => simp [ih]

/-- Accumulated reduced cost of `extendLabelsDMP`. -/
theorem extendLabelsDMP_cost (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    (extendLabelsDMP P M dual q s L sfx).cost =
      L.cost + chainWeightWith P M dual q s L.toTimingState sfx := by
  induction sfx generalizing L with
  | nil => simp
  | cons _ _ ih => simp [ih, dmpArcWeightStep_def]; ring

@[simp] theorem extendLabelsDMP_qTime (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    (extendLabelsDMP P M dual q s L sfx).qTime =
      (M.evalTaskSteps q L.toTimingState sfx).2.qTime := by
  simpa [PricingLabel.toTimingState_qTime] using congrArg
    StochasticTravelModel.PathTimingState.qTime (extendLabelsDMP_toTimingState P M dual q s L sfx)

@[simp] theorem extendLabelsDMP_dist (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    (extendLabelsDMP P M dual q s L sfx).dist =
      (M.evalTaskSteps q L.toTimingState sfx).2.dist := by
  simpa [PricingLabel.toTimingState_dist] using congrArg
    StochasticTravelModel.PathTimingState.dist (extendLabelsDMP_toTimingState P M dual q s L sfx)
end

/-- Global FSD `FinDist.FsdLe L₁.dist L₂.dist` from `DominatesDMP` on feasible labels. -/
theorem DominatesDMP.fsdLe {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {dual : DualSolution P} {q : Fin P.numProfiles} {s : Fin P.numSkills → ℕ}
    {L₁ L₂ : PricingLabel P} (hfeas₁ : IsFeasibleLabel P M q L₁)
    (hfeas₂ : IsFeasibleLabel P M q L₂) (hdom : DominatesDMP P dual q s L₁ L₂) :
    FinDist.FsdLe L₁.dist L₂.dist := hdom.to_dominatesAMP.fsdLe hfeas₁ hfeas₂

/-- Sink DMP dominance in $\mathcal{G}^{q,s}$. -/
def DominatesDMPSink (P : TaskRoutingProblem) (dual : DualSolution P) (s : Fin P.numSkills → ℕ)
    (S₁ S₂ : SinkLabel P) : Prop :=
  S₁.cost + labelWorkforcePenalty P dual s S₁.leaveTime S₁.returnTime ≤
    S₂.cost + labelWorkforcePenalty P dual s S₂.leaveTime S₂.returnTime ∧
  S₂.leaveTime ≤ S₁.leaveTime ∧ S₁.returnTime ≤ S₂.returnTime

/-- Definitional unfolding for `DominatesDMPSink`. -/
theorem dominatesDMPSink_def (P : TaskRoutingProblem) (dual : DualSolution P)
    (s : Fin P.numSkills → ℕ) (S₁ S₂ : SinkLabel P) :
    DominatesDMPSink P dual s S₁ S₂ =
      (S₁.cost + labelWorkforcePenalty P dual s S₁.leaveTime S₁.returnTime ≤
        S₂.cost + labelWorkforcePenalty P dual s S₂.leaveTime S₂.returnTime ∧
       S₂.leaveTime ≤ S₁.leaveTime ∧ S₁.returnTime ≤ S₂.returnTime) := by rfl

/-- Reflexivity of `DominatesDMPSink`. -/
theorem DominatesDMPSink.refl (P : TaskRoutingProblem) (dual : DualSolution P)
    (s : Fin P.numSkills → ℕ) (S : SinkLabel P) : DominatesDMPSink P dual s S S :=
  ⟨le_rfl, le_rfl, le_rfl⟩

/-- Transitivity of `DominatesDMPSink`. -/
theorem DominatesDMPSink.trans {P : TaskRoutingProblem} {dual : DualSolution P}
    {s : Fin P.numSkills → ℕ} {S₁ S₂ S₃ : SinkLabel P}
    (h₁₂ : DominatesDMPSink P dual s S₁ S₂) (h₂₃ : DominatesDMPSink P dual s S₂ S₃) :
    DominatesDMPSink P dual s S₁ S₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.1.trans h₁₂.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

/-- Cost monotonicity of `DominatesDMPSink` from `dual.delta_nonpos`. -/
theorem DominatesDMPSink.cost_le {P : TaskRoutingProblem} {dual : DualSolution P}
    {s : Fin P.numSkills → ℕ} {S₁ S₂ : SinkLabel P}
    (h : DominatesDMPSink P dual s S₁ S₂) : S₁.cost ≤ S₂.cost := by
  have := labelWorkforcePenalty_mono_interval P dual s h.2.1 h.2.2; linarith [h.1]

private lemma labelWorkforcePenalty_split_next (P : TaskRoutingProblem) (dual : DualSolution P)
    (w : Fin P.numSkills → ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    labelWorkforcePenalty P dual w (a + 1) b + labelWorkforcePenalty P dual w (b + 1) c =
      labelWorkforcePenalty P dual w (a + 1) c := by
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · simp [labelWorkforcePenalty_def]
  · exact labelWorkforcePenalty_split P dual w hlt hbc

private lemma evalTaskSteps_feas_of_fsd {P : TaskRoutingProblem}
    {l₁ l₂ : List (StochasticTravelModel.TaskStepRecord P)}
    (hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist) l₁ l₂)
    (hrecs₂ : ∀ rec ∈ l₂,
      SatisfiesChanceConstraint P rec.task rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist) :
    ∀ rec ∈ l₁, SatisfiesChanceConstraint P rec.task rec.dist ∧
      SatisfiesExtTimeWindow P rec.task rec.dist := fun rec hrec ↦ by
  obtain ⟨⟨idx, hidx₁⟩, hrec_eq⟩ := List.mem_iff_get.mp hrec
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hfor
  obtain ⟨htask, hfsd⟩ := hget idx hidx₁ (hlen ▸ hidx₁)
  obtain ⟨hch₂, hext₂⟩ := hrecs₂ _ (List.get_mem _ ⟨idx, hlen ▸ hidx₁⟩); rw [hrec_eq] at htask hfsd
  exact ⟨htask ▸ satisfiesChanceConstraint_of_fsdLe P hfsd hch₂,
    htask ▸ satisfiesExtTimeWindow_of_fsdLe P hfsd hext₂⟩

private lemma sum_taskExpectedCost_le_of_forall₂ (P : TaskRoutingProblem)
    {l₁ l₂ : List (StochasticTravelModel.TaskStepRecord P)}
    (hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist) l₁ l₂) :
    (l₁.map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum ≤
      (l₂.map (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum := by
  induction hfor with
  | nil => exact le_rfl
  | cons h _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h.1 ▸ taskExpectedCost_le_of_fsdLe P _ h.2) ih

private lemma nodup_append_of_fsd_forall₂' {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L₁ L₂ : PricingLabel P}
    (hfeas₁ : IsFeasibleLabel P M q L₁) (hfeas₂ : IsFeasibleLabel P M q L₂)
    (hsafe₁ : HasSafePerf P M q L₁)
    (hperf : ∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂.perf i ≤ L₁.perf i)
    {sfx : List (Fin P.numTasks)} (hnd₂ : (L₂.path ++ sfx).Nodup)
    (hcompat : ∀ i ∈ sfx, q ∈ P.compatProfiles i)
    (hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps q L₁.toTimingState sfx).1 (M.evalTaskSteps q L₂.toTimingState sfx).1)
    (hrecs₂ : ∀ rec ∈ (M.evalTaskSteps q L₂.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) :
    (L₁.path ++ sfx).Nodup := by
  rw [List.nodup_append] at hnd₂ ⊢
  refine ⟨hfeas₁.nodup, hnd₂.2.1, fun i hi₁ j hj heq ↦ ?_⟩; subst heq
  have hp₂ : L₂.perf i = 1 := by
    have := hfeas₂.perf_le_one i
    have hnz : L₂.perf i ≠ 0 :=
      fun h0 ↦ hnd₂.2.2 i (hfeas₂.perf_eq_zero_mem i h0) i hj rfl; omega
  have hp₁ : L₁.perf i = 1 := by
    have := hfeas₁.perf_le_one i; have := hperf i (hcompat i hj); omega
  rcases (hasSafePerf_def P M q L₁).mp hsafe₁ i hp₁ with hnot | hfail
  · exact hnot hi₁
  · obtain ⟨r₁, hr₁, hbad⟩ := hfail sfx hj
    exact hbad (evalTaskSteps_feas_of_fsd hfor hrecs₂ r₁ hr₁)

/-- Single-step feasibility preservation for `extendLabelDMP`. -/
theorem isFeasibleDMPLabel_extendLabelDMP {P : TaskRoutingProblem}
    {M : StochasticTravelModel P} {dual : DualSolution P} {q : Fin P.numProfiles}
    {s : Fin P.numSkills → ℕ} {L : PricingLabel P} {j : Fin P.numTasks}
    (hL : IsFeasibleDMPLabel P M dual q s L) (hnot : j ∉ L.path) (hq : q ∈ P.compatProfiles j)
    (hhor : Finset.Icc L.leaveTime (M.stepTimingState q L.toTimingState j).qTime ⊆ P.horizon)
    (hstep : let next := M.stepTimingState q L.toTimingState j
      SatisfiesChanceConstraint P j next.dist ∧ SatisfiesExtTimeWindow P j next.dist) :
    IsFeasibleDMPLabel P M dual q s (extendLabelDMP P M dual q s L j) := by
  refine (isFeasibleDMPLabel_def ..).mpr ⟨isFeasibleLabel_extend P M q L _ j hL.feasible hnot hq
    (extendLabelDMP_leaveTime P M dual q s L j) (extendLabelDMP_lastTask P M dual q s L j)
    (extendLabelDMP_path P M dual q s L j) (extendLabelDMP_dist P M dual q s L j)
    (extendLabelDMP_qTime P M dual q s L j)
    (fun i ↦ by rw [extendLabelDMP_perf]; split_ifs <;> have := hL.feasible.perf_le_one i <;> omega)
    (fun i hi ↦ by rw [extendLabelDMP_perf] at hi
                   rw [extendLabelDMP_path, List.mem_append, List.mem_singleton]
                   split_ifs at hi with hij
                   · exact Or.inr hij
                   · exact Or.inl (hL.feasible.perf_eq_zero_mem i hi))
    hhor hstep, ?_⟩
  rw [extendLabelDMP_cost, extendLabelDMP_leaveTime, extendLabelDMP_path, hL.cost_eq,
    ← hL.feasible.eval_eq,
    dmpPrefixWeight_append_singleton P M dual q s L.leaveTime hL.feasible.path_ne_nil j]

/-- Multi-step feasibility preservation for `extendLabelsDMP`. -/
theorem isFeasibleDMPLabel_extendLabelsDMP {P : TaskRoutingProblem}
    {M : StochasticTravelModel P} {dual : DualSolution P} {q : Fin P.numProfiles}
    {s : Fin P.numSkills → ℕ} (L : PricingLabel P) (sfx : List (Fin P.numTasks))
    (hfeasL : IsFeasibleDMPLabel P M dual q s L) (hnd : (L.path ++ sfx).Nodup)
    (hcompat : ∀ i ∈ sfx, q ∈ P.compatProfiles i)
    (hhor : Finset.Icc L.leaveTime (M.evalTaskSteps q L.toTimingState sfx).2.qTime ⊆ P.horizon)
    (hrecs : ∀ rec ∈ (M.evalTaskSteps q L.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) :
    IsFeasibleDMPLabel P M dual q s (extendLabelsDMP P M dual q s L sfx) := by
  induction sfx generalizing L with
  | nil => exact hfeasL
  | cons j rest ih =>
    have hj_not : j ∉ L.path := by
      rw [List.nodup_append] at hnd; exact fun hj ↦ hnd.2.2 j hj j (by simp) rfl
    let next := M.stepTimingState q L.toTimingState j; let L' := extendLabelDMP P M dual q s L j
    have hhor_j : Finset.Icc L.leaveTime next.qTime ⊆ P.horizon := fun _ hτ ↦
      hhor (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1, (Finset.mem_Icc.mp hτ).2.trans
        (by simpa [StochasticTravelModel.evalTaskSteps_cons, next] using
          M.evalTaskSteps_qTime_le_final q next rest)⟩)
    exact ih L' (isFeasibleDMPLabel_extendLabelDMP hfeasL hj_not (hcompat j (by simp)) hhor_j
        (hrecs ⟨j, next.dist, next.qTime⟩ (by simp [next])))
      (by simpa [L', List.append_assoc] using hnd) (fun i hi ↦ hcompat i (by simp [hi]))
      (by simpa [L', StochasticTravelModel.evalTaskSteps_cons, next] using hhor)
      fun rec hrec ↦ hrecs rec
        (by simpa [StochasticTravelModel.evalTaskSteps_cons, L', next] using
          List.mem_cons_of_mem _ hrec)

private lemma close_extendLabelsDMP_cost (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (L : PricingLabel P) (sfx : List (Fin P.numTasks)) :
    let S := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L sfx)
    S.cost = L.cost + ((M.evalTaskSteps q L.toTimingState sfx).1.map
      (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum - (sfx.map dual.mu).sum -
      labelWorkforcePenalty P dual s (L.qTime + 1) S.returnTime := by
  intro S; let L' := extendLabelsDMP P M dual q s L sfx
  rw [show S.cost = L'.cost + dmpArcWeightEnd P M dual s L'.toTimingState from
      closeLabelDMP_cost .., dmpArcWeightEnd_def, extendLabelsDMP_cost, chainWeightWith_eq]
  simp only [PricingLabel.toTimingState_loc, PricingLabel.toTimingState_dist,
    PricingLabel.toTimingState_qTime]
  have hsplit := labelWorkforcePenalty_split_next P dual s
    (M.evalTaskSteps_qTime_le_final q L.toTimingState sfx) (c := S.returnTime)
    (by simp only [S, closeLabelDMP_returnTime, extendLabelsDMP_qTime]; exact Nat.le_add_right _ _)
  rw [PricingLabel.toTimingState_qTime] at hsplit
  rw [← closeLabelDMP_returnTime P M dual s L', extendLabelsDMP_qTime P M dual q s L sfx]; linarith

/-- One-step soundness of `DominatesDMP` (`Definition 2`, `sections/solution_approach.tex`). -/
theorem dominatesDMP_step_sound (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (L₁ L₂ : PricingLabel P) (j : Fin P.numTasks)
    (hfeas₁ : IsFeasibleDMPLabel P M dual q s L₁) (hfeas₂ : IsFeasibleDMPLabel P M dual q s L₂)
    (hsafe₁ : HasSafePerf P M q L₁) (hdom : DominatesDMP P dual q s L₁ L₂)
    (hfeas₂' : IsFeasibleDMPLabel P M dual q s (extendLabelDMP P M dual q s L₂ j)) :
    let L₁' := extendLabelDMP P M dual q s L₁ j
    let L₂' := extendLabelDMP P M dual q s L₂ j
    j ∉ L₁.path ∧ IsFeasibleDMPLabel P M dual q s L₁' ∧
      L₁'.cost + labelWorkforcePenalty P dual s L₁'.leaveTime L₁'.qTime ≤
        L₂'.cost + labelWorkforcePenalty P dual s L₂'.leaveTime L₂'.qTime ∧
      L₁'.cost ≤ L₂'.cost ∧ FinDist.FsdLe L₁'.dist L₂'.dist ∧ L₁'.qTime ≤ L₂'.qTime ∧
      (∀ i : Fin P.numTasks, q ∈ P.compatProfiles i → L₂'.perf i ≤ L₁'.perf i) ∧
      L₂'.leaveTime ≤ L₁'.leaveTime := by
  intro L₁' L₂'; have hfsd := hdom.fsdLe hfeas₁.feasible hfeas₂.feasible
  rw [dominatesDMP_def] at hdom; rcases hdom with ⟨ht, hpen_cost, hperf, _, hmed, hq, htl⟩
  have hf2 := hfeas₂'.feasible; rw [isFeasibleLabel_def] at hf2
  rcases hf2 with ⟨_, _, hnd₂, hc₂, hhor₂, _, hrecs₂, _, _⟩
  simp only [extendLabelDMP_path] at hnd₂ hc₂
  simp only [extendLabelDMP_leaveTime, extendLabelDMP_qTime] at hhor₂
  simp only [extendLabelDMP_leaveTime, extendLabelDMP_path] at hrecs₂
  rw [M.evalTaskSteps_append] at hrecs₂; dsimp only at hrecs₂
  rw [hfeas₂.feasible.eval_eq] at hrecs₂
  have hrecs₂' : ∀ rec ∈ (M.evalTaskSteps q L₂.toTimingState [j]).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := fun r hr ↦
    hrecs₂ r (List.mem_append_right _ hr)
  have hcompat : ∀ i ∈ [j], q ∈ P.compatProfiles i := fun i hi ↦ hc₂ i (List.mem_append_right _ hi)
  have hstep := M.stepTimingState_fsdLe_of_median_eq q (st₁ := L₁.toTimingState)
    (st₂ := L₂.toTimingState) (by simp [PricingLabel.toTimingState_loc, ht])
    (by simpa [PricingLabel.toTimingState_dist] using hfsd)
    (by simpa [PricingLabel.toTimingState_dist] using hmed)
    (by simpa [PricingLabel.toTimingState_qTime] using hq.le) j
  have hq_eq : (M.stepTimingState q L₁.toTimingState j).qTime =
      (M.stepTimingState q L₂.toTimingState j).qTime := by
    rw [M.stepTimingState_def, M.stepTimingState_def, PricingLabel.toTimingState_def,
      PricingLabel.toTimingState_def, ht, hmed, hq]
  have hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps q L₁.toTimingState [j]).1 (M.evalTaskSteps q L₂.toTimingState [j]).1 := by
    simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
    exact List.Forall₂.cons ⟨rfl, hstep.2.1⟩ List.Forall₂.nil
  have hnd₁ := nodup_append_of_fsd_forall₂' hfeas₁.feasible hfeas₂.feasible hsafe₁ hperf hnd₂
    hcompat hfor hrecs₂'
  have hj_not₁ : j ∉ L₁.path := by
    rw [List.nodup_append] at hnd₁; exact fun hj ↦ hnd₁.2.2 j hj j (by simp) rfl
  have hhor₁ : Finset.Icc L₁.leaveTime (M.stepTimingState q L₁.toTimingState j).qTime ⊆
      P.horizon := fun τ hτ ↦ hhor₂ (Finset.mem_Icc.mpr ⟨htl.trans (Finset.mem_Icc.mp hτ).1,
    (Finset.mem_Icc.mp hτ).2.trans_eq hq_eq⟩)
  have hrec2_j := hrecs₂' ⟨j, (M.stepTimingState q L₂.toTimingState j).dist,
    (M.stepTimingState q L₂.toTimingState j).qTime⟩ (by simp)
  have hfeas₁' := isFeasibleDMPLabel_extendLabelDMP hfeas₁ hj_not₁ (hcompat j (by simp)) hhor₁
    ⟨satisfiesChanceConstraint_of_fsdLe P hstep.2.1 hrec2_j.1,
     satisfiesExtTimeWindow_of_fsdLe P hstep.2.1 hrec2_j.2⟩
  have htc := taskExpectedCost_le_of_fsdLe P j hstep.2.1
  have hsp1 := labelWorkforcePenalty_split P dual s hfeas₁.feasible.leaveTime_le_qTime
    (by simpa [PricingLabel.toTimingState_qTime] using
      (M.stepTimingState_qTime_gt q L₁.toTimingState j).le)
  have hsp2 := labelWorkforcePenalty_split P dual s hfeas₂.feasible.leaveTime_le_qTime
    (by simpa [PricingLabel.toTimingState_qTime] using
      (M.stepTimingState_qTime_gt q L₂.toTimingState j).le)
  have hpen : L₁'.cost + labelWorkforcePenalty P dual s L₁'.leaveTime L₁'.qTime ≤
      L₂'.cost + labelWorkforcePenalty P dual s L₂'.leaveTime L₂'.qTime := by
    dsimp only [L₁', L₂']; rw [extendLabelDMP_cost, extendLabelDMP_cost, extendLabelDMP_leaveTime,
      extendLabelDMP_leaveTime, extendLabelDMP_qTime, extendLabelDMP_qTime, dmpArcWeightStep_def,
      dmpArcWeightStep_def, PricingLabel.toTimingState_qTime, PricingLabel.toTimingState_qTime]
    linarith
  have hm := labelWorkforcePenalty_mono_interval P dual s (a₁ := L₁'.leaveTime)
    (a₂ := L₂'.leaveTime) (b₁ := L₁'.qTime) (b₂ := L₂'.qTime)
    (by simpa [L₁', L₂'] using htl) (by simp [L₁', L₂', hq_eq])
  refine ⟨hj_not₁, hfeas₁', hpen, by linarith, by simpa [L₁', L₂'] using hstep.2.1,
    by simpa [L₁', L₂'] using hstep.2.2, fun i hi ↦ ?_, by simpa [L₁', L₂'] using htl⟩
  dsimp only [L₁', L₂']; rw [extendLabelDMP_perf, extendLabelDMP_perf]; split_ifs with hij
  · have := hfeas₁.feasible.perf_le_one i
    have hi_not₂ : i ∉ L₂.path := hij ▸ (by
      rw [List.nodup_append] at hnd₂; exact fun h ↦ hnd₂.2.2 j h j (by simp) rfl)
    have hnz : L₂.perf i ≠ 0 := fun h0 ↦ hi_not₂ (hfeas₂.feasible.perf_eq_zero_mem i h0)
    have := hfeas₂.feasible.perf_le_one i; have := hperf i hi; omega
  · exact hperf i hi

/-- Closing soundness of `DominatesDMP` along the sink arc `(v, o')`. -/
theorem dominatesDMP_close_sound (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (L₁ L₂ : PricingLabel P)
    (hfeas₁ : IsFeasibleDMPLabel P M dual q s L₁) (hfeas₂ : IsFeasibleDMPLabel P M dual q s L₂)
    (hdom : DominatesDMP P dual q s L₁ L₂)
    (hclose₂ : IsFeasibleDMPSinkLabel P M dual q s (closeLabelDMP P M dual s L₂)) :
    IsFeasibleDMPSinkLabel P M dual q s (closeLabelDMP P M dual s L₁) ∧
      (closeLabelDMP P M dual s L₁).cost ≤ (closeLabelDMP P M dual s L₂).cost := by
  rw [dominatesDMP_def] at hdom; rcases hdom with ⟨ht, hcost_pen, _, _, hmed, hq, htl⟩
  let tr₁ := L₁.qTime + M.quantileTravelTime (P.binOf L₁.dist.median) (some L₁.lastTask) none
  let tr₂ := L₂.qTime + M.quantileTravelTime (P.binOf L₂.dist.median) (some L₂.lastTask) none
  have htr_eq : tr₁ = tr₂ := by dsimp only [tr₁, tr₂]; rw [ht, hmed, hq]
  have hhor₁ : Finset.Icc L₁.leaveTime tr₁ ⊆ P.horizon := fun τ hτ ↦ by
    have hh := hclose₂.feasible.horizon; simp only [closeLabelDMP_leaveTime,
      closeLabelDMP_returnTime] at hh
    exact hh (Finset.mem_Icc.mpr ⟨htl.trans (Finset.mem_Icc.mp hτ).1,
      (Finset.mem_Icc.mp hτ).2.trans_eq htr_eq⟩)
  refine ⟨isFeasibleDMPSinkLabel_closeLabelDMP P M dual q s L₁ hfeas₁ hhor₁, ?_⟩
  have hsp1 := labelWorkforcePenalty_split P dual s hfeas₁.feasible.leaveTime_le_qTime
    (c := tr₁) (Nat.le_add_right _ _)
  have hsp2 := labelWorkforcePenalty_split P dual s hfeas₂.feasible.leaveTime_le_qTime
    (c := tr₂) (Nat.le_add_right _ _)
  have hm := labelWorkforcePenalty_mono_interval P dual s htl htr_eq.le
  simp only [closeLabelDMP_cost, dmpArcWeightEnd_def, PricingLabel.toTimingState_loc,
    PricingLabel.toTimingState_dist, PricingLabel.toTimingState_qTime]
  change L₁.cost + -labelWorkforcePenalty P dual s (L₁.qTime + 1) tr₁ ≤
    L₂.cost + -labelWorkforcePenalty P dual s (L₂.qTime + 1) tr₂; linarith

/-- Multi-step sink-level soundness of `DominatesDMP` under time-bin FSD monotonicity
(`IsBinFsdMonotone`): extending `L₁` and `L₂` by any suffix `sfx` completing `L₂` yields a feasible
sink label dominating `L₂`'s sink label. -/
theorem dominatesDMP_suffix_sink_of_binMono {P : TaskRoutingProblem}
    {M : StochasticTravelModel P} {dual : DualSolution P} {q : Fin P.numProfiles}
    {s : Fin P.numSkills → ℕ} {L₁ L₂ : PricingLabel P}
    (hmono : M.IsBinFsdMonotone)
    (hfeas₁ : IsFeasibleDMPLabel P M dual q s L₁) (hfeas₂ : IsFeasibleDMPLabel P M dual q s L₂)
    (hsafe₁ : HasSafePerf P M q L₁) (hdom : DominatesDMP P dual q s L₁ L₂)
    (sfx : List (Fin P.numTasks))
    (hclose₂ : IsFeasibleDMPSinkLabel P M dual q s
      (closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx))) :
    let S₁ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₁ sfx)
    let S₂ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx)
    IsFeasibleDMPSinkLabel P M dual q s S₁ ∧ DominatesDMPSink P dual s S₁ S₂ := by
  intro S₁ S₂; have hfsd := hdom.fsdLe hfeas₁.feasible hfeas₂.feasible
  rw [dominatesDMP_def] at hdom; rcases hdom with ⟨ht, hcost_pen, hperf, _, _, hq, htl⟩
  have hfs2 := hclose₂.feasible; rw [isFeasibleSinkLabel_def] at hfs2
  rcases hfs2 with ⟨_, hnd₂, hc₂, hhor₂, _, _, hrecs₂, _, _⟩
  simp only [closeLabelDMP_path, closeLabelDMP_leaveTime, extendLabelsDMP_path,
    extendLabelsDMP_leaveTime] at hnd₂ hc₂ hhor₂ hrecs₂
  rw [M.evalTaskSteps_append] at hrecs₂; dsimp only at hrecs₂
  rw [hfeas₂.feasible.eval_eq] at hrecs₂
  have hcompat : ∀ i ∈ sfx, q ∈ P.compatProfiles i := fun i hi ↦ hc₂ i (List.mem_append_right _ hi)
  have hrecs₂' : ∀ rec ∈ (M.evalTaskSteps q L₂.toTimingState sfx).1,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := fun r hr ↦
    hrecs₂ r (List.mem_append_right _ hr)
  have hev := M.evalTaskSteps_fsdLe_of_binMono hmono q (st₁ := L₁.toTimingState)
    (st₂ := L₂.toTimingState) (by simp [PricingLabel.toTimingState_loc, ht])
    (by simpa [PricingLabel.toTimingState_dist] using hfsd)
    (by simpa [PricingLabel.toTimingState_qTime] using hq.le) sfx
  have hfor : List.Forall₂ (fun r₁ r₂ ↦ r₁.task = r₂.task ∧ FinDist.FsdLe r₁.dist r₂.dist)
      (M.evalTaskSteps q L₁.toTimingState sfx).1 (M.evalTaskSteps q L₂.toTimingState sfx).1 :=
    hev.2.2.2.imp (fun _ _ ⟨ht', hf', _⟩ ↦ ⟨ht', hf'⟩)
  have hnd₁ := nodup_append_of_fsd_forall₂' hfeas₁.feasible hfeas₂.feasible hsafe₁ hperf hnd₂
    hcompat hfor hrecs₂'
  let L₁' := extendLabelsDMP P M dual q s L₁ sfx; let L₂' := extendLabelsDMP P M dual q s L₂ sfx
  have hts1 := extendLabelsDMP_toTimingState P M dual q s L₁ sfx
  have hts2 := extendLabelsDMP_toTimingState P M dual q s L₂ sfx
  have hloc1 : some L₁'.lastTask = (M.evalTaskSteps q L₁.toTimingState sfx).2.loc := by
    simpa [PricingLabel.toTimingState_def] using
      congrArg StochasticTravelModel.PathTimingState.loc hts1
  have hloc2 : some L₂'.lastTask = (M.evalTaskSteps q L₂.toTimingState sfx).2.loc := by
    simpa [PricingLabel.toTimingState_def] using
      congrArg StochasticTravelModel.PathTimingState.loc hts2
  have hmed' : L₁'.dist.median ≤ L₂'.dist.median := by
    have hfd1 : L₁'.dist = (M.evalTaskSteps q L₁.toTimingState sfx).2.dist := by
      rw [← PricingLabel.toTimingState_dist L₁', hts1]
    have hfd2 : L₂'.dist = (M.evalTaskSteps q L₂.toTimingState sfx).2.dist := by
      rw [← PricingLabel.toTimingState_dist L₂', hts2]
    rw [hfd1, hfd2, FinDist.median_def, FinDist.median_def]
    exact FinDist.quantile_le_of_fsdLe hev.2.1 (by norm_num)
  have hq_ret_le : M.quantileTravelTime (P.binOf L₁'.dist.median) (some L₁'.lastTask) none ≤
      M.quantileTravelTime (P.binOf L₂'.dist.median) (some L₂'.lastTask) none := by
    rw [hloc1, hloc2, hev.1, StochasticTravelModel.quantileTravelTime_def,
      StochasticTravelModel.quantileTravelTime_def]
    exact FinDist.quantile_le_of_fsdLe
      ((StochasticTravelModel.isBinFsdMonotone_def M).mp hmono _ _ hmed' _ none) P.gamma_le_one
  have htr_le : S₁.returnTime ≤ S₂.returnTime := by
    simp only [S₁, S₂, closeLabelDMP_returnTime]
    change L₁'.qTime + M.quantileTravelTime (P.binOf L₁'.dist.median) (some L₁'.lastTask) none ≤
      L₂'.qTime + M.quantileTravelTime (P.binOf L₂'.dist.median) (some L₂'.lastTask) none
    simp only [L₁', L₂', extendLabelsDMP_qTime]
    exact Nat.add_le_add hev.2.2.1 hq_ret_le
  have hhor_S₁ : Finset.Icc L₁.leaveTime S₁.returnTime ⊆ P.horizon := fun τ hτ ↦
    hhor₂ (Finset.mem_Icc.mpr ⟨htl.trans (Finset.mem_Icc.mp hτ).1,
      (Finset.mem_Icc.mp hτ).2.trans htr_le⟩)
  have hhor_L₁' : Finset.Icc L₁.leaveTime (M.evalTaskSteps q L₁.toTimingState sfx).2.qTime ⊆
      P.horizon := fun τ hτ ↦ hhor_S₁ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hτ).1,
    (Finset.mem_Icc.mp hτ).2.trans (by
      rw [show S₁.returnTime = _ from closeLabelDMP_returnTime .., extendLabelsDMP_qTime]
      exact Nat.le_add_right _ _)⟩)
  have hfeas₁' := isFeasibleDMPLabel_extendLabelsDMP L₁ sfx hfeas₁ hnd₁ hcompat hhor_L₁'
    (evalTaskSteps_feas_of_fsd hfor hrecs₂')
  have hclose₁ := isFeasibleDMPSinkLabel_closeLabelDMP P M dual q s L₁' hfeas₁'
    (by simpa [S₁, L₁', extendLabelsDMP_leaveTime] using hhor_S₁)
  have hs1_eq := close_extendLabelsDMP_cost P M dual q s L₁ sfx
  have hs2_eq := close_extendLabelsDMP_cost P M dual q s L₂ sfx
  have hsum := sum_taskExpectedCost_le_of_forall₂ P hfor
  have hsp1 := labelWorkforcePenalty_split P dual s hfeas₁.feasible.leaveTime_le_qTime
    (c := S₁.returnTime) (by
      rw [show S₁.returnTime = _ from closeLabelDMP_returnTime .., extendLabelsDMP_qTime]
      simpa [PricingLabel.toTimingState_qTime] using
        (M.evalTaskSteps_qTime_le_final q L₁.toTimingState sfx).trans (Nat.le_add_right _ _))
  have hsp2 := labelWorkforcePenalty_split P dual s hfeas₂.feasible.leaveTime_le_qTime
    (c := S₂.returnTime) (by
      rw [show S₂.returnTime = _ from closeLabelDMP_returnTime .., extendLabelsDMP_qTime]
      simpa [PricingLabel.toTimingState_qTime] using
        (M.evalTaskSteps_qTime_le_final q L₂.toTimingState sfx).trans (Nat.le_add_right _ _))
  refine ⟨hclose₁, ?_, by simpa [S₁, S₂] using htl, htr_le⟩
  have hl1 : S₁.leaveTime = L₁.leaveTime := by simp [S₁]
  have hl2 : S₂.leaveTime = L₂.leaveTime := by simp [S₂]
  rw [hl1, hl2]; dsimp only at hs1_eq hs2_eq; rw [hs1_eq, hs2_eq]; linarith

/-- Multi-step sink-level soundness of `DominatesDMP` under bin-invariance (specialization of
`dominatesDMP_suffix_sink_of_binMono`). -/
theorem dominatesDMP_suffix_sink_of_binInvariant {P : TaskRoutingProblem}
    {M : StochasticTravelModel P} {dual : DualSolution P} {q : Fin P.numProfiles}
    {s : Fin P.numSkills → ℕ} {L₁ L₂ : PricingLabel P}
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    (hfeas₁ : IsFeasibleDMPLabel P M dual q s L₁) (hfeas₂ : IsFeasibleDMPLabel P M dual q s L₂)
    (hsafe₁ : HasSafePerf P M q L₁) (hdom : DominatesDMP P dual q s L₁ L₂)
    (sfx : List (Fin P.numTasks))
    (hclose₂ : IsFeasibleDMPSinkLabel P M dual q s
      (closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx))) :
    let S₁ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₁ sfx)
    let S₂ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx)
    IsFeasibleDMPSinkLabel P M dual q s S₁ ∧ DominatesDMPSink P dual s S₁ S₂ :=
  dominatesDMP_suffix_sink_of_binMono (StochasticTravelModel.isBinFsdMonotone_of_binInvariant hbin)
    hfeas₁ hfeas₂ hsafe₁ hdom sfx hclose₂

/-- Multi-step soundness of `DominatesDMP` under time-bin FSD monotonicity (`IsBinFsdMonotone`). -/
theorem dominatesDMP_suffix_of_binMono (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (hs : s ∈ P.skillComps q) (L₁ L₂ : PricingLabel P)
    (hmono : M.IsBinFsdMonotone)
    (hfeas₁ : IsFeasibleDMPLabel P M dual q s L₁) (hfeas₂ : IsFeasibleDMPLabel P M dual q s L₂)
    (hsafe₁ : HasSafePerf P M q L₁) (hdom : DominatesDMP P dual q s L₁ L₂)
    (sfx : List (Fin P.numTasks))
    (hclose₂ : IsFeasibleDMPSinkLabel P M dual q s
      (closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx))) :
    let S₁ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₁ sfx)
    let S₂ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx)
    IsFeasibleDMPSinkLabel P M dual q s S₁ ∧ S₁.cost ≤ S₂.cost ∧
      ∃ dtr₁ : DisaggTeamRoute P M, dtr₁.teamRoute.route.tasks = L₁.path ++ sfx ∧
        dtr₁.teamRoute.profile = q ∧ dtr₁.skillComp = s ∧
        dtr₁.teamRoute.leaveTime = L₁.leaveTime ∧ dmpReducedCost P M dual dtr₁ ≤ S₂.cost := by
  intro S₁ S₂
  obtain ⟨hclose₁, hsink⟩ :=
    dominatesDMP_suffix_sink_of_binMono hmono hfeas₁ hfeas₂ hsafe₁ hdom sfx hclose₂
  refine ⟨hclose₁, hsink.cost_le, disaggTeamRouteOfSinkLabel P M q s hs S₁ hclose₁.feasible, ?_,
    by simp, by simp, ?_, ?_⟩
  · rw [disaggTeamRouteOfSinkLabel_teamRoute, teamRouteOfSinkLabel_tasks]; simp [S₁]
  · rw [disaggTeamRouteOfSinkLabel_teamRoute, teamRouteOfSinkLabel_leaveTime]; simp [S₁]
  · rw [dmpReducedCost_disaggTeamRouteOfSinkLabel P M dual q s hs S₁ hclose₁]; exact hsink.cost_le

/-- Multi-step soundness of `DominatesDMP` under bin-invariance (specialization of
`dominatesDMP_suffix_of_binMono`). -/
theorem dominatesDMP_suffix_of_binInvariant (P : TaskRoutingProblem) (M : StochasticTravelModel P)
    (dual : DualSolution P) (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ)
    (hs : s ∈ P.skillComps q) (L₁ L₂ : PricingLabel P)
    (hbin : ∀ b₁ b₂ u v, M.travelTimeDist b₁ u v = M.travelTimeDist b₂ u v)
    (hfeas₁ : IsFeasibleDMPLabel P M dual q s L₁) (hfeas₂ : IsFeasibleDMPLabel P M dual q s L₂)
    (hsafe₁ : HasSafePerf P M q L₁) (hdom : DominatesDMP P dual q s L₁ L₂)
    (sfx : List (Fin P.numTasks))
    (hclose₂ : IsFeasibleDMPSinkLabel P M dual q s
      (closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx))) :
    let S₁ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₁ sfx)
    let S₂ := closeLabelDMP P M dual s (extendLabelsDMP P M dual q s L₂ sfx)
    IsFeasibleDMPSinkLabel P M dual q s S₁ ∧ S₁.cost ≤ S₂.cost ∧
      ∃ dtr₁ : DisaggTeamRoute P M, dtr₁.teamRoute.route.tasks = L₁.path ++ sfx ∧
        dtr₁.teamRoute.profile = q ∧ dtr₁.skillComp = s ∧
        dtr₁.teamRoute.leaveTime = L₁.leaveTime ∧ dmpReducedCost P M dual dtr₁ ≤ S₂.cost :=
  dominatesDMP_suffix_of_binMono P M dual q s hs L₁ L₂
    (StochasticTravelModel.isBinFsdMonotone_of_binInvariant hbin)
    hfeas₁ hfeas₂ hsafe₁ hdom sfx hclose₂

end DMPSoundness

/-! ### Appendix E Label Transfer and Lemmas 1–2 -/

section AppendixETransfer

variable (P : TaskRoutingProblem) (dual : DualSolution P)

section
variable (s s' : Fin P.numSkills → ℕ)

/-- Transfer a `PricingLabel` from skill composition `s` to `s'` (Eq. (45)). -/
noncomputable def transferLabelDMP (L : PricingLabel P) : PricingLabel P :=
  ⟨L.leaveTime, L.lastTask, L.path, L.cost + labelWorkforcePenalty P dual s L.leaveTime L.qTime -
    labelWorkforcePenalty P dual s' L.leaveTime L.qTime, L.perf, L.dist, L.qTime⟩

/-- Definitional unfolding for `transferLabelDMP`. -/
theorem transferLabelDMP_def (L : PricingLabel P) :
    transferLabelDMP P dual s s' L =
      ⟨L.leaveTime, L.lastTask, L.path, L.cost + labelWorkforcePenalty P dual s L.leaveTime L.qTime
        - labelWorkforcePenalty P dual s' L.leaveTime L.qTime, L.perf, L.dist, L.qTime⟩ := by rfl

section
variable (L : PricingLabel P)
@[simp] theorem transferLabelDMP_leaveTime :
    (transferLabelDMP P dual s s' L).leaveTime = L.leaveTime := by rfl
@[simp] theorem transferLabelDMP_lastTask :
    (transferLabelDMP P dual s s' L).lastTask = L.lastTask := by rfl
@[simp] theorem transferLabelDMP_path :
    (transferLabelDMP P dual s s' L).path = L.path := by rfl
@[simp] theorem transferLabelDMP_cost : (transferLabelDMP P dual s s' L).cost =
    L.cost + labelWorkforcePenalty P dual s L.leaveTime L.qTime -
      labelWorkforcePenalty P dual s' L.leaveTime L.qTime := by rfl
@[simp] theorem transferLabelDMP_perf :
    (transferLabelDMP P dual s s' L).perf = L.perf := by rfl
@[simp] theorem transferLabelDMP_dist :
    (transferLabelDMP P dual s s' L).dist = L.dist := by rfl
@[simp] theorem transferLabelDMP_qTime :
    (transferLabelDMP P dual s s' L).qTime = L.qTime := by rfl
@[simp] theorem transferLabelDMP_toTimingState :
    (transferLabelDMP P dual s s' L).toTimingState = L.toTimingState := by
  simp [PricingLabel.toTimingState_def]
end

/-- Transfer a closed `SinkLabel` from skill composition `s` to `s'` (`sections/appendix.tex`). -/
noncomputable def transferSinkLabelDMP (L : SinkLabel P) : SinkLabel P :=
  ⟨L.leaveTime, L.path, L.cost + labelWorkforcePenalty P dual s L.leaveTime L.returnTime -
    labelWorkforcePenalty P dual s' L.leaveTime L.returnTime, L.perf, L.dist, L.returnTime⟩

/-- Definitional unfolding for `transferSinkLabelDMP`. -/
theorem transferSinkLabelDMP_def (L : SinkLabel P) :
    transferSinkLabelDMP P dual s s' L =
      ⟨L.leaveTime, L.path, L.cost + labelWorkforcePenalty P dual s L.leaveTime L.returnTime -
        labelWorkforcePenalty P dual s' L.leaveTime L.returnTime, L.perf, L.dist, L.returnTime⟩ :=
  by rfl

section
variable (L : SinkLabel P)
@[simp] theorem transferSinkLabelDMP_leaveTime :
    (transferSinkLabelDMP P dual s s' L).leaveTime = L.leaveTime := by rfl
@[simp] theorem transferSinkLabelDMP_path :
    (transferSinkLabelDMP P dual s s' L).path = L.path := by rfl
@[simp] theorem transferSinkLabelDMP_cost : (transferSinkLabelDMP P dual s s' L).cost =
    L.cost + labelWorkforcePenalty P dual s L.leaveTime L.returnTime -
      labelWorkforcePenalty P dual s' L.leaveTime L.returnTime := by rfl
@[simp] theorem transferSinkLabelDMP_perf :
    (transferSinkLabelDMP P dual s s' L).perf = L.perf := by rfl
@[simp] theorem transferSinkLabelDMP_dist :
    (transferSinkLabelDMP P dual s s' L).dist = L.dist := by rfl
@[simp] theorem transferSinkLabelDMP_returnTime :
    (transferSinkLabelDMP P dual s s' L).returnTime = L.returnTime := by rfl
end
end

@[simp] theorem transferLabelDMP_self (s : Fin P.numSkills → ℕ) (L : PricingLabel P) :
    transferLabelDMP P dual s s L = L := by cases L; ext <;> simp

@[simp] theorem transferLabelDMP_trans (s₁ s₂ s₃ : Fin P.numSkills → ℕ) (L : PricingLabel P) :
    transferLabelDMP P dual s₂ s₃ (transferLabelDMP P dual s₁ s₂ L) =
      transferLabelDMP P dual s₁ s₃ L := by cases L; ext <;> simp

@[simp] theorem transferSinkLabelDMP_self (s : Fin P.numSkills → ℕ) (L : SinkLabel P) :
    transferSinkLabelDMP P dual s s L = L := by cases L; ext <;> simp

@[simp] theorem transferSinkLabelDMP_trans (s₁ s₂ s₃ : Fin P.numSkills → ℕ) (L : SinkLabel P) :
    transferSinkLabelDMP P dual s₂ s₃ (transferSinkLabelDMP P dual s₁ s₂ L) =
      transferSinkLabelDMP P dual s₁ s₃ L := by cases L; ext <;> simp

@[simp] theorem transferLabelDMP_initLabelDMP (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (s s' : Fin P.numSkills → ℕ) (tl : ℕ) (j : Fin P.numTasks) :
    transferLabelDMP P dual s s' (initLabelDMP P M dual q s tl j) =
      initLabelDMP P M dual q s' tl j := by
  ext <;> simp [M.stepTimingState_def, dmpArcWeightStart_def]

/-- Commutativity of `transferLabelDMP` with single-step `extendLabelDMP`. -/
theorem transferLabelDMP_extendLabelDMP (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (s s' : Fin P.numSkills → ℕ) (L : PricingLabel P) (j : Fin P.numTasks)
    (hle : L.leaveTime ≤ L.qTime) :
    transferLabelDMP P dual s s' (extendLabelDMP P M dual q s L j) =
      extendLabelDMP P M dual q s' (transferLabelDMP P dual s s' L) j := by
  have hstep : L.qTime ≤ (M.stepTimingState q L.toTimingState j).qTime := by
    simpa [PricingLabel.toTimingState_qTime] using
      (M.stepTimingState_qTime_gt q L.toTimingState j).le
  have := labelWorkforcePenalty_split P dual s hle hstep
  have := labelWorkforcePenalty_split P dual s' hle hstep
  ext <;> simp [dmpArcWeightStep_def]; linarith

/-- Commutativity of `transferLabelDMP` with multi-step `extendLabelsDMP`. -/
theorem transferLabelDMP_extendLabelsDMP (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (s s' : Fin P.numSkills → ℕ) (L : PricingLabel P) (sfx : List (Fin P.numTasks))
    (hle : L.leaveTime ≤ L.qTime) :
    transferLabelDMP P dual s s' (extendLabelsDMP P M dual q s L sfx) =
      extendLabelsDMP P M dual q s' (transferLabelDMP P dual s s' L) sfx := by
  induction sfx generalizing L with
  | nil => rfl
  | cons j rest ih =>
    have hle' : (extendLabelDMP P M dual q s L j).leaveTime ≤
        (extendLabelDMP P M dual q s L j).qTime := by
      rw [extendLabelDMP_leaveTime, extendLabelDMP_qTime]
      exact hle.trans (by simpa [PricingLabel.toTimingState_qTime] using
        (M.stepTimingState_qTime_gt q L.toTimingState j).le)
    simp only [extendLabelsDMP_cons]
    rw [ih _ hle', transferLabelDMP_extendLabelDMP P dual M q s s' L j hle]

/-- Commutativity of `transferSinkLabelDMP` with `closeLabelDMP`. -/
theorem transferSinkLabelDMP_closeLabelDMP (M : StochasticTravelModel P)
    (s s' : Fin P.numSkills → ℕ) (L : PricingLabel P) (hle : L.leaveTime ≤ L.qTime) :
    transferSinkLabelDMP P dual s s' (closeLabelDMP P M dual s L) =
      closeLabelDMP P M dual s' (transferLabelDMP P dual s s' L) := by
  let tr := L.qTime + M.quantileTravelTime (P.binOf L.dist.median) (some L.lastTask) none
  have := labelWorkforcePenalty_split P dual s hle (c := tr) (Nat.le_add_right _ _)
  have := labelWorkforcePenalty_split P dual s' hle (c := tr) (Nat.le_add_right _ _)
  ext <;> simp [dmpArcWeightEnd_def]; linarith

/-- Invariance of `HasSafePerf` under `transferLabelDMP`. -/
theorem hasSafePerf_transferLabelDMP (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (s s' : Fin P.numSkills → ℕ) (L : PricingLabel P) :
    HasSafePerf P M q (transferLabelDMP P dual s s' L) ↔ HasSafePerf P M q L := by
  simp [hasSafePerf_def P M q, transferLabelDMP_path]

/-- Appendix E Lemma 1 (task labels). -/
theorem isFeasibleDMPLabel_transferLabelDMP (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (s s' : Fin P.numSkills → ℕ) (L : PricingLabel P) :
    IsFeasibleDMPLabel P M dual q s' (transferLabelDMP P dual s s' L) ↔
      IsFeasibleDMPLabel P M dual q s L := by
  have hbase : IsFeasibleLabel P M q (transferLabelDMP P dual s s' L) ↔
      IsFeasibleLabel P M q L := by simp [isFeasibleLabel_def]
  simp only [isFeasibleDMPLabel_def, hbase, and_congr_right_iff]; intro hf
  have hq : (M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).2.qTime
      = L.qTime := by
    simpa [PricingLabel.toTimingState_qTime] using
      congrArg StochasticTravelModel.PathTimingState.qTime hf.eval_eq
  rw [transferLabelDMP_cost, transferLabelDMP_leaveTime, transferLabelDMP_path,
    dmpPrefixWeight_eq P M dual q s' L.leaveTime hf.path_ne_nil,
    dmpPrefixWeight_eq P M dual q s L.leaveTime hf.path_ne_nil, hq]
  constructor <;> intro h <;> linarith

private lemma dmpPathWeight_eq_sum_sub_penalty (M : StochasticTravelModel P) (q : Fin P.numProfiles)
    (s : Fin P.numSkills → ℕ) {L : SinkLabel P} (hfeas : IsFeasibleSinkLabel P M q L) :
    dmpPathWeight P M dual q s L.leaveTime L.path =
      ((M.evalTaskSteps q (StochasticTravelModel.initTimingState P L.leaveTime) L.path).1.map
        (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum - (L.path.map dual.mu).sum -
        labelWorkforcePenalty P dual s L.leaveTime L.returnTime := by
  cases htasks : L.path with
  | nil => exact absurd htasks hfeas.path_ne_nil
  | cons j rest =>
    let st₀ := StochasticTravelModel.initTimingState P L.leaveTime
    let last := (M.evalTaskSteps q (M.stepTimingState q st₀ j) rest).2
    have hpref := dmpPrefixWeight_eq P M dual q s L.leaveTime (by simp [htasks] : L.path ≠ [])
    have hret_eq : L.returnTime =
        last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none := by
      have hr := hfeas.returnTime_eq; dsimp only at hr
      simpa [st₀, last, StochasticTravelModel.evalTaskSteps_cons, htasks] using hr.symm
    have h1 : L.leaveTime ≤ last.qTime := by
      have hgt := M.evalTaskSteps_qTime_lt_final_of_ne_nil q st₀ (by simp : j :: rest ≠ [])
      have hq0 : st₀.qTime = L.leaveTime := by
        dsimp only [st₀]; rw [StochasticTravelModel.initTimingState_def]
      rw [hq0, StochasticTravelModel.evalTaskSteps_cons] at hgt; exact hgt.le
    have hsplit := labelWorkforcePenalty_split P dual s h1 (c := L.returnTime)
      (by rw [hret_eq]; exact Nat.le_add_right _ _)
    rw [dmpPathWeight_cons, ← htasks, hpref, dmpArcWeightEnd_def]
    simp only [StochasticTravelModel.evalTaskSteps_cons, htasks] at hsplit ⊢
    change _ - labelWorkforcePenalty P dual s (last.qTime + 1)
      (last.qTime + M.quantileTravelTime (P.binOf last.dist.median) last.loc none) = _
    rw [← hret_eq]; linarith

/-- Appendix E Lemma 1 (sink labels). -/
theorem isFeasibleDMPSinkLabel_transferSinkLabelDMP (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (s s' : Fin P.numSkills → ℕ) (L : SinkLabel P) :
    IsFeasibleDMPSinkLabel P M dual q s' (transferSinkLabelDMP P dual s s' L) ↔
      IsFeasibleDMPSinkLabel P M dual q s L := by
  have hbase : IsFeasibleSinkLabel P M q (transferSinkLabelDMP P dual s s' L) ↔
      IsFeasibleSinkLabel P M q L := by simp [isFeasibleSinkLabel_def]
  simp only [isFeasibleDMPSinkLabel_def, hbase, and_congr_right_iff]; intro hf
  rw [transferSinkLabelDMP_cost, transferSinkLabelDMP_leaveTime, transferSinkLabelDMP_path,
    dmpPathWeight_eq_sum_sub_penalty P dual M q s' hf,
    dmpPathWeight_eq_sum_sub_penalty P dual M q s hf]; constructor <;> intro h <;> linarith

/-- Appendix E Lemma 2: DMP label dominance is
invariant under `transferLabelDMP`. -/
theorem dominatesDMP_transferLabelDMP_iff (q : Fin P.numProfiles) (s s' : Fin P.numSkills → ℕ)
    (L₁ L₂ : PricingLabel P) :
    DominatesDMP P dual q s L₁ L₂ ↔
      DominatesDMP P dual q s' (transferLabelDMP P dual s s' L₁)
        (transferLabelDMP P dual s s' L₂) := by
  simp only [dominatesDMP_def, transferLabelDMP_lastTask, transferLabelDMP_cost,
    transferLabelDMP_leaveTime, transferLabelDMP_qTime, transferLabelDMP_perf,
    transferLabelDMP_dist]
  constructor <;> rintro ⟨ht, hc, hp, hfsd, hm, hq, htl⟩ <;>
    exact ⟨ht, by linarith, hp, hfsd, hm, hq, htl⟩

/-- Sink DMP dominance invariance under `transferSinkLabelDMP`. -/
theorem dominatesDMPSink_transferSinkLabelDMP_iff (s s' : Fin P.numSkills → ℕ)
    (S₁ S₂ : SinkLabel P) :
    DominatesDMPSink P dual s S₁ S₂ ↔
      DominatesDMPSink P dual s' (transferSinkLabelDMP P dual s s' S₁)
        (transferSinkLabelDMP P dual s s' S₂) := by
  simp only [dominatesDMPSink_def, transferSinkLabelDMP_cost, transferSinkLabelDMP_leaveTime,
    transferSinkLabelDMP_returnTime]
  constructor <;> rintro ⟨hc, hl, hr⟩ <;> exact ⟨by linarith, hl, hr⟩

end AppendixETransfer

end Papers.arxiv_2405_20912
