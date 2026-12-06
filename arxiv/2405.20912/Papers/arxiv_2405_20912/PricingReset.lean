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

public import Papers.arxiv_2405_20912.PricingDominance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Task-Resource Reset Extensions, Soundness, and Section 5.2 Counterexample
Section 5.2 `perf` reset REFs (`arXiv:2405.20912v6`, `sections/solution_approach.tex`) under
standard Lean axioms: literal, repaired (with triangle soundness), and all-predecessor REFs.
See `README.md`. -/

public section
namespace Papers.arxiv_2405_20912
open StochasticTravelModel

/-! ### Section 1: Literal Section 5.2 Reset Resource Extension Functions -/
section LiteralResetREF
variable (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
variable (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) (L : PricingLabel P)
/-- Literal Section 5.2 AMP label extension with `perf` reset
(`sections/solution_approach.tex`). -/
noncomputable def extendLabelAMPLiteral (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.maxSupport +
        M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (∀ b, P.latestFinish i <
        next.dist.maxSupport + M.serviceQuantileTravelTime b (some j) (some i) + P.procTime i q)
    then 1 else L.perf i, next.dist, next.qTime⟩
theorem extendLabelAMPLiteral_def (j : Fin P.numTasks) :
    extendLabelAMPLiteral P M dual q L j = let next := M.stepTimingState q L.toTimingState j
    ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j,
      fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.maxSupport +
          M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (∀ b, P.latestFinish i <
          next.dist.maxSupport + M.serviceQuantileTravelTime b (some j) (some i) + P.procTime i q)
      then 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelAMPLiteral_leaveTime (j : Fin P.numTasks) :
    (extendLabelAMPLiteral P M dual q L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelAMPLiteral_lastTask (j : Fin P.numTasks) :
    (extendLabelAMPLiteral P M dual q L j).lastTask = j := by rfl
@[simp] theorem extendLabelAMPLiteral_path (j : Fin P.numTasks) :
    (extendLabelAMPLiteral P M dual q L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelAMPLiteral_cost (j) : (extendLabelAMPLiteral P M dual q L j).cost =
    L.cost + ampArcWeightStep P M dual q L.toTimingState j := by rfl
@[simp] theorem extendLabelAMPLiteral_perf (j i : Fin P.numTasks) :
  (extendLabelAMPLiteral P M dual q L j).perf i = let next := M.stepTimingState q L.toTimingState j
  if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.maxSupport +
      M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (∀ b, P.latestFinish i <
      next.dist.maxSupport + M.serviceQuantileTravelTime b (some j) (some i) + P.procTime i q)
  then 1 else L.perf i := by rfl
@[simp] theorem extendLabelAMPLiteral_dist (j) : (extendLabelAMPLiteral P M dual q L j).dist =
    (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelAMPLiteral_qTime (j) : (extendLabelAMPLiteral P M dual q L j).qTime =
    (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelAMPLiteral_toTimingState (j : Fin P.numTasks) :
    (extendLabelAMPLiteral P M dual q L j).toTimingState = M.stepTimingState q L.toTimingState j
    := by simp [PricingLabel.toTimingState_def, stepTimingState_def]
/-- Literal Section 5.2 DMP label extension with `perf` reset in $\mathcal{G}^{q,s}$. -/
noncomputable def extendLabelDMPLiteral (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.maxSupport +
        M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (∀ b, P.latestFinish i <
        next.dist.maxSupport + M.serviceQuantileTravelTime b (some j) (some i) + P.procTime i q)
    then 1 else L.perf i, next.dist, next.qTime⟩
theorem extendLabelDMPLiteral_def (j : Fin P.numTasks) :
    extendLabelDMPLiteral P M dual q s L j = let next := M.stepTimingState q L.toTimingState j
    ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j,
      fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.maxSupport +
          M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (∀ b, P.latestFinish i <
          next.dist.maxSupport + M.serviceQuantileTravelTime b (some j) (some i) + P.procTime i q)
      then 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelDMPLiteral_leaveTime (j : Fin P.numTasks) :
    (extendLabelDMPLiteral P M dual q s L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelDMPLiteral_lastTask (j : Fin P.numTasks) :
    (extendLabelDMPLiteral P M dual q s L j).lastTask = j := by rfl
@[simp] theorem extendLabelDMPLiteral_path (j : Fin P.numTasks) :
    (extendLabelDMPLiteral P M dual q s L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelDMPLiteral_cost (j) : (extendLabelDMPLiteral P M dual q s L j).cost =
    L.cost + dmpArcWeightStep P M dual q s L.toTimingState j := by rfl
@[simp] theorem extendLabelDMPLiteral_perf (j i : Fin P.numTasks) :
    (extendLabelDMPLiteral P M dual q s L j).perf i =
    let next := M.stepTimingState q L.toTimingState j
    if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.maxSupport +
        M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (∀ b, P.latestFinish i <
        next.dist.maxSupport + M.serviceQuantileTravelTime b (some j) (some i) + P.procTime i q)
    then 1 else L.perf i := by rfl
@[simp] theorem extendLabelDMPLiteral_dist (j) : (extendLabelDMPLiteral P M dual q s L j).dist =
    (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelDMPLiteral_qTime (j) : (extendLabelDMPLiteral P M dual q s L j).qTime =
    (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelDMPLiteral_toTimingState (j : Fin P.numTasks) :
  (extendLabelDMPLiteral P M dual q s L j).toTimingState = M.stepTimingState q L.toTimingState j
  := by simp [PricingLabel.toTimingState_def, stepTimingState_def]
end LiteralResetREF

/-! ### Section 2: Repaired Direct-Arc Reset REFs and Triangle-Inequality Soundness -/
section RepairedResetREF
variable (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
variable (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) (L : PricingLabel P)
/-- Repaired direct-arc AMP label extension resetting `i ≠ j` via `minSupport` & `detTravelTime`. -/
noncomputable def extendLabelAMPRepaired (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.minSupport +
        M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧
        P.latestFinish i < next.dist.minSupport + M.detTravelTime (some j) (some i) +
          P.procTime i q) then 1 else L.perf i, next.dist, next.qTime⟩
theorem extendLabelAMPRepaired_def (j : Fin P.numTasks) :
    extendLabelAMPRepaired P M dual q L j = let next := M.stepTimingState q L.toTimingState j
    ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j,
      fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.minSupport +
          M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧
          P.latestFinish i < next.dist.minSupport + M.detTravelTime (some j) (some i) +
            P.procTime i q) then 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelAMPRepaired_leaveTime (j : Fin P.numTasks) :
    (extendLabelAMPRepaired P M dual q L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelAMPRepaired_lastTask (j : Fin P.numTasks) :
    (extendLabelAMPRepaired P M dual q L j).lastTask = j := by rfl
@[simp] theorem extendLabelAMPRepaired_path (j : Fin P.numTasks) :
    (extendLabelAMPRepaired P M dual q L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelAMPRepaired_cost (j) : (extendLabelAMPRepaired P M dual q L j).cost =
    L.cost + ampArcWeightStep P M dual q L.toTimingState j := by rfl
@[simp] theorem extendLabelAMPRepaired_perf (j i : Fin P.numTasks) :
  (extendLabelAMPRepaired P M dual q L j).perf i = let next := M.stepTimingState q L.toTimingState j
  if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.minSupport +
      M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧
      P.latestFinish i < next.dist.minSupport + M.detTravelTime (some j) (some i) +
        P.procTime i q) then 1 else L.perf i := by rfl
@[simp] theorem extendLabelAMPRepaired_dist (j) : (extendLabelAMPRepaired P M dual q L j).dist =
    (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelAMPRepaired_qTime (j) : (extendLabelAMPRepaired P M dual q L j).qTime =
    (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelAMPRepaired_toTimingState (j : Fin P.numTasks) :
    (extendLabelAMPRepaired P M dual q L j).toTimingState = M.stepTimingState q L.toTimingState j
    := by simp [PricingLabel.toTimingState_def, stepTimingState_def]
/-- Repaired direct-arc DMP label extension with `perf` reset in $\mathcal{G}^{q,s}$. -/
noncomputable def extendLabelDMPRepaired (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.minSupport +
        M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧
        P.latestFinish i < next.dist.minSupport + M.detTravelTime (some j) (some i) +
          P.procTime i q) then 1 else L.perf i, next.dist, next.qTime⟩
theorem extendLabelDMPRepaired_def (j : Fin P.numTasks) :
    extendLabelDMPRepaired P M dual q s L j = let next := M.stepTimingState q L.toTimingState j
    ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j,
      fun i ↦ if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.minSupport +
          M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧
          P.latestFinish i < next.dist.minSupport + M.detTravelTime (some j) (some i) +
            P.procTime i q) then 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelDMPRepaired_leaveTime (j : Fin P.numTasks) :
    (extendLabelDMPRepaired P M dual q s L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelDMPRepaired_lastTask (j : Fin P.numTasks) :
    (extendLabelDMPRepaired P M dual q s L j).lastTask = j := by rfl
@[simp] theorem extendLabelDMPRepaired_path (j : Fin P.numTasks) :
    (extendLabelDMPRepaired P M dual q s L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelDMPRepaired_cost (j) : (extendLabelDMPRepaired P M dual q s L j).cost =
    L.cost + dmpArcWeightStep P M dual q s L.toTimingState j := by rfl
@[simp] theorem extendLabelDMPRepaired_perf (j i : Fin P.numTasks) :
    (extendLabelDMPRepaired P M dual q s L j).perf i =
    let next := M.stepTimingState q L.toTimingState j
    if i = j then L.perf i - 1 else if (∀ b, P.extLatestFinish i < next.dist.minSupport +
        M.worstCaseTravelTime b (some j) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧
        P.latestFinish i < next.dist.minSupport + M.detTravelTime (some j) (some i) +
          P.procTime i q) then 1 else L.perf i := by rfl
@[simp] theorem extendLabelDMPRepaired_dist (j) : (extendLabelDMPRepaired P M dual q s L j).dist =
    (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelDMPRepaired_qTime (j) : (extendLabelDMPRepaired P M dual q s L j).qTime =
    (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelDMPRepaired_toTimingState (j : Fin P.numTasks) :
  (extendLabelDMPRepaired P M dual q s L j).toTimingState = M.stepTimingState q L.toTimingState j
  := by simp [PricingLabel.toTimingState_def, stepTimingState_def]
end RepairedResetREF
private lemma ite_perf_imp {α : Type*} {j i : α} [Decidable (i = j)] {c : Prop} [Decidable c]
    {a b : ℕ} (ha : a ≤ 1) (h : (if i = j then a - 1 else if c then 1 else b) = 1) :
    i ≠ j ∧ (c ∨ b = 1) := by
  by_cases hij : i = j; · simp only [hij, ↓reduceIte] at h; omega
  by_cases hc : c <;> simp_all
private lemma hasSafePerf_extend_of_cond {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} {L L' : PricingLabel P} {j : Fin P.numTasks} {cond : _ → Prop}
    (hs : HasSafePerf P M q L) (hf : IsFeasibleLabel P M q L) (hf' : IsFeasibleLabel P M q L')
    (hl : L'.leaveTime = L.leaveTime) (hp : L'.path = L.path ++ [j])
    (hts : L'.toTimingState = M.stepTimingState q L.toTimingState j)
    (hperf : ∀ i, L'.perf i = 1 → i ≠ j ∧ (cond i ∨ L.perf i = 1))
    (hcond : ∀ i, i ≠ j → cond i → ∀ sfx, i ∈ sfx → ∃ rec ∈ (M.evalTaskSteps q
      (M.stepTimingState q L.toTimingState j) sfx).1, ¬ (SatisfiesChanceConstraint P rec.task
        rec.dist ∧ SatisfiesExtTimeWindow P rec.task rec.dist)) : HasSafePerf P M q L' := by
  rw [hasSafePerf_def]; intro i hi; obtain ⟨hij, hc | hpv⟩ := hperf i hi
  · exact .inr fun sfx hsfx ↦ hts ▸ hcond i hij hc sfx hsfx
  · by_cases hm : i ∈ L.path; swap; · exact .inl (by simp [hp, hm, hij])
    exact .inr fun sfx hsfx ↦ by
      obtain ⟨rec, hr, hb⟩ := ((hasSafePerf_def P M q L).mp hs i hpv).resolve_left
        (not_not.mpr hm) (j :: sfx) (by simp [hsfx])
      rw [evalTaskSteps_cons, List.mem_cons] at hr; rcases hr with rfl | hrest
      · have h := hf'.stepRecords_feasible; rw [hl, hp, M.evalTaskSteps_append] at h
        dsimp only at h; rw [hf.eval_eq] at h; exact absurd (h _ (by simp)) hb
      · exact ⟨rec, by simpa [hts] using hrest, hb⟩
private lemma step_wc_mem {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) {u : Fin P.numTasks} (hl : st.loc = some u)
    (v : Fin P.numTasks) {t : ℕ} (ht : t ∈ st.dist.support) : max (t + M.worstCaseTravelTime
      (P.binOf st.dist.median) (some u) (some v)) (P.earliestStart v) + P.procTime v q ∈
      (M.stepTimingState q st v).dist.support := by
  rw [stepTimingState_def, hl, FinDist.stepDist_eq_map_add, FinDist.support_map,
    FinDist.support_add]
  exact Finset.mem_image.mpr ⟨_, Finset.mem_image₂.mpr
    ⟨t, ht, _, (M.travelTimeDist _ _ _).maxSupport_mem_support, rfl⟩,
    by rw [worstCaseTravelTime_def]⟩
private lemma step_min_det_le {P : TaskRoutingProblem} (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : PathTimingState P) {u : Fin P.numTasks} (hl : st.loc = some u)
    (v : Fin P.numTasks) : st.dist.minSupport + M.detTravelTime (some u) (some v) +
      P.procTime v q ≤ (M.stepTimingState q st v).dist.minSupport := by
  have hm := (M.stepTimingState q st v).dist.minSupport_mem_support
  rw [stepTimingState_def, hl, FinDist.stepDist_eq_map_add, FinDist.support_map,
    FinDist.support_add, Finset.mem_image] at hm
  obtain ⟨_, harr, heq⟩ := hm; obtain ⟨a, ha, tr, htr, rfl⟩ := Finset.mem_image₂.mp harr
  have := st.dist.minSupport_le ha; have := (M.detTravelTime_le_minSupport (P.binOf st.dist.median)
    (some u) (some v)).trans ((M.travelTimeDist _ _ _).minSupport_le htr)
  rw [stepTimingState_def, hl, FinDist.stepDist_eq_map_add, ← heq]; omega
private lemma not_feas_lt_wc_det {P : TaskRoutingProblem} {rec : TaskStepRecord P}
    {i : Fin P.numTasks} (ht : rec.task = i)
    (h : (∃ t' ∈ rec.dist.support, P.extLatestFinish i < t') ∨
      (0 < P.minServiceLevel ∧ P.latestFinish i < rec.dist.minSupport)) :
    ¬ (SatisfiesChanceConstraint P rec.task rec.dist ∧
      SatisfiesExtTimeWindow P rec.task rec.dist) := fun ⟨h1, h2⟩ ↦ by
  rcases h with ⟨t', ht', _⟩ | ⟨_, hlt⟩
  · rw [ht] at h2; have := (satisfiesExtTimeWindow_iff_forall_support ..).mp h2 t' ht'; omega
  · rw [ht] at h1; have := (satisfiesChanceConstraint_def ..).mp h1
    linarith [rec.dist.cdf_eq_zero_of_lt_minSupport hlt]
private lemma repaired_reset_infeasible {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} (st : PathTimingState P) (j i : Fin P.numTasks) (hl : st.loc = some j)
    (hdet : ∀ u v w : Fin P.numTasks, M.detTravelTime (some u) (some w) ≤
      M.detTravelTime (some u) (some v) + M.detTravelTime (some v) (some w))
    (hwc : ∀ b₁ b₂ u v w, ∃ b, M.worstCaseTravelTime b (some u) (some w) ≤
      M.worstCaseTravelTime b₁ (some u) (some v) + M.worstCaseTravelTime b₂ (some v) (some w))
    (hc : (∀ b, P.extLatestFinish i < st.dist.minSupport + M.worstCaseTravelTime b (some j)
        (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ P.latestFinish i <
        st.dist.minSupport + M.detTravelTime (some j) (some i) + P.procTime i q))
    (sfx : List (Fin P.numTasks)) (hi : i ∈ sfx) : ∃ rec ∈ (M.evalTaskSteps q st sfx).1,
      ¬ (SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) := by
  suffices hgen : ∀ (st₀ : PathTimingState P) u, st₀.loc = some u → ∀ {t t₀ : ℕ},
      t ∈ st₀.dist.support → t₀ ≤ st₀.dist.minSupport →
      ∃ rec ∈ (M.evalTaskSteps q st₀ sfx).1, rec.task = i ∧ (∃ b, ∃ t' ∈ rec.dist.support,
        t + M.worstCaseTravelTime b (some u) (some i) + P.procTime i q ≤ t') ∧
        t₀ + M.detTravelTime (some u) (some i) + P.procTime i q ≤ rec.dist.minSupport by
    obtain ⟨rec, hr, htk, ⟨b, t', ht', _⟩, _⟩ := hgen st j hl st.dist.minSupport_mem_support le_rfl
    exact ⟨rec, hr, not_feas_lt_wc_det htk (hc.elim (fun h ↦ .inl ⟨t', ht', by have := h b; omega⟩)
      fun ⟨hα, h⟩ ↦ .inr ⟨hα, by omega⟩)⟩
  induction sfx with | nil => simp at hi | cons v rest ih =>
    intro st₀ u hlu t t₀ ht ht₀; let st' := M.stepTimingState q st₀ v
    have ht₁ := step_wc_mem M q st₀ hlu v ht; have hd₁ := step_min_det_le M q st₀ hlu v
    rcases eq_or_ne v i with rfl | hne
    · exact ⟨⟨v, st'.dist, st'.qTime⟩, by simp [st'], rfl,
        ⟨P.binOf st₀.dist.median, _, ht₁, by omega⟩, by dsimp [st']; omega⟩
    · obtain ⟨rec, hr, htk, ⟨b₂, t', ht', _⟩, _⟩ := ih ((List.mem_cons.mp hi).resolve_left hne.symm)
        st' v (by dsimp [st']; rw [stepTimingState_def]) ht₁ (by dsimp [st']; omega)
      obtain ⟨b, _⟩ := hwc (P.binOf st₀.dist.median) b₂ u v i; have := hdet u v i
      exact ⟨rec, by rw [evalTaskSteps_cons]; exact List.mem_cons_of_mem _ hr,
        htk, ⟨b, t', ht', by omega⟩, by omega⟩

/-- Soundness of `extendLabelAMPRepaired` under `det` and cross-bin `worstCase` triangles. -/
theorem hasSafePerf_extendLabelAMPRepaired_of_triangle (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (L : PricingLabel P) (j : Fin P.numTasks) (hsafe : HasSafePerf P M q L)
    (hfeas : IsFeasibleLabel P M q L)
    (hfeas' : IsFeasibleLabel P M q (extendLabelAMPRepaired P M dual q L j))
    (hdet : ∀ u v w : Fin P.numTasks, M.detTravelTime (some u) (some w) ≤
      M.detTravelTime (some u) (some v) + M.detTravelTime (some v) (some w))
    (hwc : ∀ b₁ b₂ u v w, ∃ b, M.worstCaseTravelTime b (some u) (some w) ≤
      M.worstCaseTravelTime b₁ (some u) (some v) + M.worstCaseTravelTime b₂ (some v) (some w)) :
    HasSafePerf P M q (extendLabelAMPRepaired P M dual q L j) :=
  hasSafePerf_extend_of_cond hsafe hfeas hfeas'
    (extendLabelAMPRepaired_leaveTime P M dual q L j)
    (extendLabelAMPRepaired_path P M dual q L j)
    (extendLabelAMPRepaired_toTimingState P M dual q L j)
    (fun i hi ↦ ite_perf_imp (hfeas.perf_le_one i) (by rwa [extendLabelAMPRepaired_perf] at hi))
    fun _ _ hc ↦ repaired_reset_infeasible _ j _ (by rw [stepTimingState_def]) hdet hwc hc

/-- Soundness of `extendLabelDMPRepaired` under `det` and cross-bin `worstCase` triangles. -/
theorem hasSafePerf_extendLabelDMPRepaired_of_triangle (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (s : Fin P.numSkills → ℕ) (L : PricingLabel P) (j : Fin P.numTasks)
    (hsafe : HasSafePerf P M q L) (hfeas : IsFeasibleLabel P M q L)
    (hfeas' : IsFeasibleLabel P M q (extendLabelDMPRepaired P M dual q s L j))
    (hdet : ∀ u v w : Fin P.numTasks, M.detTravelTime (some u) (some w) ≤
      M.detTravelTime (some u) (some v) + M.detTravelTime (some v) (some w))
    (hwc : ∀ b₁ b₂ u v w, ∃ b, M.worstCaseTravelTime b (some u) (some w) ≤
      M.worstCaseTravelTime b₁ (some u) (some v) + M.worstCaseTravelTime b₂ (some v) (some w)) :
    HasSafePerf P M q (extendLabelDMPRepaired P M dual q s L j) :=
  hasSafePerf_extend_of_cond hsafe hfeas hfeas'
    (extendLabelDMPRepaired_leaveTime P M dual q s L j)
    (extendLabelDMPRepaired_path P M dual q s L j)
    (extendLabelDMPRepaired_toTimingState P M dual q s L j)
    (fun i hi ↦ ite_perf_imp (hfeas.perf_le_one i) (by rwa [extendLabelDMPRepaired_perf] at hi))
    fun _ _ hc ↦ repaired_reset_infeasible _ j _ (by rw [stepTimingState_def]) hdet hwc hc

/-! ### Section 3: Unconditional All-Predecessor Reset REFs and Soundness -/
section AllPredResetREF
variable (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
variable (q : Fin P.numProfiles) (s : Fin P.numSkills → ℕ) (L : PricingLabel P)
/-- Unconditional AMP label extension resetting `i ≠ j` when all predecessors `u` fail timing. -/
noncomputable def extendLabelAMPResetAllPred (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else if (∀ u b, P.extLatestFinish i < next.dist.minSupport +
        M.worstCaseTravelTime b (some u) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ ∀ u,
        P.latestFinish i < next.dist.minSupport + M.detTravelTime (some u) (some i) +
          P.procTime i q) then 1 else L.perf i, next.dist, next.qTime⟩
theorem extendLabelAMPResetAllPred_def (j : Fin P.numTasks) :
  extendLabelAMPResetAllPred P M dual q L j = let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep P M dual q L.toTimingState j, fun i ↦
  if i = j then L.perf i - 1 else if (∀ u b, P.extLatestFinish i < next.dist.minSupport +
  M.worstCaseTravelTime b (some u) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ ∀ u,
  P.latestFinish i < next.dist.minSupport + M.detTravelTime (some u) (some i) + P.procTime i q)
  then 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelAMPResetAllPred_leaveTime (j : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelAMPResetAllPred_lastTask (j : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).lastTask = j := by rfl
@[simp] theorem extendLabelAMPResetAllPred_path (j : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelAMPResetAllPred_cost (j : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).cost =
      L.cost + ampArcWeightStep P M dual q L.toTimingState j := by rfl
@[simp] theorem extendLabelAMPResetAllPred_perf (j i : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).perf i =
    let next := M.stepTimingState q L.toTimingState j
    if i = j then L.perf i - 1 else if (∀ u b, P.extLatestFinish i < next.dist.minSupport +
        M.worstCaseTravelTime b (some u) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ ∀ u,
        P.latestFinish i < next.dist.minSupport + M.detTravelTime (some u) (some i) +
          P.procTime i q) then 1 else L.perf i := by rfl
@[simp] theorem extendLabelAMPResetAllPred_dist (j : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).dist =
      (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelAMPResetAllPred_qTime (j : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).qTime =
      (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelAMPResetAllPred_toTimingState (j : Fin P.numTasks) :
    (extendLabelAMPResetAllPred P M dual q L j).toTimingState =
      M.stepTimingState q L.toTimingState j := by
  simp [PricingLabel.toTimingState_def, stepTimingState_def]
/-- Unconditional DMP label extension resetting `i ≠ j` when all predecessors `u` fail timing. -/
noncomputable def extendLabelDMPResetAllPred (j : Fin P.numTasks) : PricingLabel P :=
  let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j,
    fun i ↦ if i = j then L.perf i - 1 else if (∀ u b, P.extLatestFinish i < next.dist.minSupport +
        M.worstCaseTravelTime b (some u) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ ∀ u,
        P.latestFinish i < next.dist.minSupport + M.detTravelTime (some u) (some i) +
          P.procTime i q) then 1 else L.perf i, next.dist, next.qTime⟩
theorem extendLabelDMPResetAllPred_def (j : Fin P.numTasks) :
  extendLabelDMPResetAllPred P M dual q s L j = let next := M.stepTimingState q L.toTimingState j
  ⟨L.leaveTime, j, L.path ++ [j], L.cost + dmpArcWeightStep P M dual q s L.toTimingState j, fun i ↦
  if i = j then L.perf i - 1 else if (∀ u b, P.extLatestFinish i < next.dist.minSupport +
  M.worstCaseTravelTime b (some u) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ ∀ u,
  P.latestFinish i < next.dist.minSupport + M.detTravelTime (some u) (some i) + P.procTime i q)
  then 1 else L.perf i, next.dist, next.qTime⟩ := by rfl
@[simp] theorem extendLabelDMPResetAllPred_leaveTime (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).leaveTime = L.leaveTime := by rfl
@[simp] theorem extendLabelDMPResetAllPred_lastTask (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).lastTask = j := by rfl
@[simp] theorem extendLabelDMPResetAllPred_path (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).path = L.path ++ [j] := by rfl
@[simp] theorem extendLabelDMPResetAllPred_cost (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).cost =
      L.cost + dmpArcWeightStep P M dual q s L.toTimingState j := by rfl
@[simp] theorem extendLabelDMPResetAllPred_perf (j i : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).perf i =
    let next := M.stepTimingState q L.toTimingState j
    if i = j then L.perf i - 1 else if (∀ u b, P.extLatestFinish i < next.dist.minSupport +
        M.worstCaseTravelTime b (some u) (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ ∀ u,
        P.latestFinish i < next.dist.minSupport + M.detTravelTime (some u) (some i) +
          P.procTime i q) then 1 else L.perf i := by rfl
@[simp] theorem extendLabelDMPResetAllPred_dist (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).dist =
      (M.stepTimingState q L.toTimingState j).dist := by rfl
@[simp] theorem extendLabelDMPResetAllPred_qTime (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).qTime =
      (M.stepTimingState q L.toTimingState j).qTime := by rfl
@[simp] theorem extendLabelDMPResetAllPred_toTimingState (j : Fin P.numTasks) :
    (extendLabelDMPResetAllPred P M dual q s L j).toTimingState =
      M.stepTimingState q L.toTimingState j := by
  simp [PricingLabel.toTimingState_def, stepTimingState_def]
end AllPredResetREF

private lemma allPred_reset_infeasible {P : TaskRoutingProblem} {M : StochasticTravelModel P}
    {q : Fin P.numProfiles} (st : PathTimingState P) (j i : Fin P.numTasks) (hl : st.loc = some j)
    (hc : (∀ u b, P.extLatestFinish i < st.dist.minSupport + M.worstCaseTravelTime b (some u)
        (some i) + P.procTime i q) ∨ (0 < P.minServiceLevel ∧ ∀ u, P.latestFinish i <
        st.dist.minSupport + M.detTravelTime (some u) (some i) + P.procTime i q))
    (sfx : List (Fin P.numTasks)) (hi : i ∈ sfx) : ∃ rec ∈ (M.evalTaskSteps q st sfx).1,
      ¬ (SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist) := by
  suffices hgen : ∀ (st₀ : PathTimingState P) u, st₀.loc = some u →
      st.dist.minSupport ≤ st₀.dist.minSupport → ∃ rec ∈ (M.evalTaskSteps q st₀ sfx).1, ∃ u',
        rec.task = i ∧ (∃ b, ∃ t' ∈ rec.dist.support, st.dist.minSupport + M.worstCaseTravelTime b
          (some u') (some i) + P.procTime i q ≤ t') ∧ st.dist.minSupport + M.detTravelTime
          (some u') (some i) + P.procTime i q ≤ rec.dist.minSupport by
    obtain ⟨rec, hr, u', htk, ⟨b, t', ht', _⟩, _⟩ := hgen st j hl le_rfl
    exact ⟨rec, hr, not_feas_lt_wc_det htk (hc.elim (fun h ↦ .inl ⟨t', ht',
      by have := h u' b; omega⟩) fun ⟨hα, h⟩ ↦ .inr ⟨hα, by have := h u'; omega⟩)⟩
  induction sfx with | nil => simp at hi | cons v rest ih =>
    intro st₀ u hlu hmin; let st' := M.stepTimingState q st₀ v
    have hstep := step_min_det_le M q st₀ hlu v
    rcases eq_or_ne v i with rfl | hne
    · exact ⟨⟨v, st'.dist, st'.qTime⟩, by simp [st'], u, rfl, ⟨P.binOf st₀.dist.median, _,
        step_wc_mem M q st₀ hlu v st₀.dist.minSupport_mem_support, by omega⟩,
        by dsimp [st']; omega⟩
    · obtain ⟨rec, hr, u', htk, hwc, hdet⟩ := ih ((List.mem_cons.mp hi).resolve_left hne.symm)
        st' v (by dsimp [st']; rw [stepTimingState_def]) (by dsimp [st']; omega)
      exact ⟨rec, by rw [evalTaskSteps_cons]; exact List.mem_cons_of_mem _ hr, u', htk, hwc, hdet⟩

/-- Unconditional soundness of `extendLabelAMPResetAllPred` without triangle hypotheses. -/
theorem hasSafePerf_extendLabelAMPResetAllPred (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (L : PricingLabel P) (j : Fin P.numTasks) (hsafe : HasSafePerf P M q L)
    (hfeas : IsFeasibleLabel P M q L)
    (hfeas' : IsFeasibleLabel P M q (extendLabelAMPResetAllPred P M dual q L j)) :
    HasSafePerf P M q (extendLabelAMPResetAllPred P M dual q L j) :=
  hasSafePerf_extend_of_cond hsafe hfeas hfeas'
    (extendLabelAMPResetAllPred_leaveTime P M dual q L j)
    (extendLabelAMPResetAllPred_path P M dual q L j)
    (extendLabelAMPResetAllPred_toTimingState P M dual q L j)
    (fun i hi ↦ ite_perf_imp (hfeas.perf_le_one i) (by rwa [extendLabelAMPResetAllPred_perf] at hi))
    fun _ _ hc ↦ allPred_reset_infeasible _ j _ (by rw [stepTimingState_def]) hc

/-- Unconditional soundness of `extendLabelDMPResetAllPred` without triangle hypotheses. -/
theorem hasSafePerf_extendLabelDMPResetAllPred (P : TaskRoutingProblem)
    (M : StochasticTravelModel P) (dual : DualSolution P) (q : Fin P.numProfiles)
    (s : Fin P.numSkills → ℕ) (L : PricingLabel P) (j : Fin P.numTasks)
    (hsafe : HasSafePerf P M q L) (hfeas : IsFeasibleLabel P M q L)
    (hfeas' : IsFeasibleLabel P M q (extendLabelDMPResetAllPred P M dual q s L j)) :
    HasSafePerf P M q (extendLabelDMPResetAllPred P M dual q s L j) :=
  hasSafePerf_extend_of_cond hsafe hfeas hfeas'
    (extendLabelDMPResetAllPred_leaveTime P M dual q s L j)
    (extendLabelDMPResetAllPred_path P M dual q s L j)
    (extendLabelDMPResetAllPred_toTimingState P M dual q s L j)
    (fun i hi ↦ ite_perf_imp (hfeas.perf_le_one i) (by rwa [extendLabelDMPResetAllPred_perf] at hi))
    fun _ _ hc ↦ allPred_reset_infeasible _ j _ (by rw [stepTimingState_def]) hc

/-! ### Section 4: Counterexamples -/
private lemma map_dirac (f : ℕ → ℕ) (a : ℕ) : (FinDist.dirac a).map f = FinDist.dirac (f a) := by
  apply FinDist.ext; rw [FinDist.map_def, FinDist.dirac_def, FinDist.dirac_def]
  exact PMF.pure_map f a
private lemma map_map (g f : ℕ → ℕ) (d : FinDist) : (d.map f).map g = d.map (fun x ↦ g (f x)) := by
  apply FinDist.ext; rw [FinDist.map_def, FinDist.map_def, FinDist.map_def]
  exact PMF.map_comp f d.pmf g
private lemma dirac_add_eq_map (a : ℕ) (d : FinDist) :
    (FinDist.dirac a).add d = d.map (a + ·) := by
  apply FinDist.ext; rw [FinDist.add_def, FinDist.dirac_def, FinDist.map_def]
  exact PMF.pure_bind a _
private lemma stepDist_dirac_left (a : ℕ) (tr : FinDist) (es p : ℕ) :
    FinDist.stepDist (FinDist.dirac a) tr es p = tr.map (fun t ↦ max (a + t) es + p) := by
  rw [FinDist.stepDist_eq_map_add, dirac_add_eq_map, map_map]
private lemma quantile_dirac (a : ℕ) (q : ℝ) : (FinDist.dirac a).quantile q = a :=
  le_antisymm (((FinDist.dirac a).quantile_le_maxSupport q).trans_eq (FinDist.maxSupport_dirac a))
    ((FinDist.minSupport_dirac a).symm.trans_le ((FinDist.dirac a).minSupport_le_quantile q))
private noncomputable def ceDelay : FinDist :=
  FinDist.ofFinset {0, 4} (fun n ↦ if n = 0 then (4 : ℝ) / 5 else if n = 4 then 1 / 5 else 0)
    (fun n _ ↦ by split_ifs <;> norm_num) (by rw [Finset.sum_pair (by omega)]; norm_num)
    (fun n hn ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn])
private lemma ceDelay_support : ceDelay.support = {0, 4} := by
  dsimp [ceDelay]; rw [FinDist.support_ofFinset]; ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨And.left, fun hk ↦ ⟨hk, by rcases hk with rfl | rfl <;> norm_num⟩⟩
private lemma ceDelay_map_max (k : ℕ) : (ceDelay.map (k + ·)).maxSupport = k + 4 := by
  refine le_antisymm ?_ ((ceDelay.map (k + ·)).le_maxSupport
    (by rw [FinDist.support_map, ceDelay_support]; exact Finset.mem_image.mpr ⟨4, by simp, rfl⟩))
  have hm := (ceDelay.map (k + ·)).maxSupport_mem_support
  rw [FinDist.support_map, ceDelay_support] at hm; rcases Finset.mem_image.mp hm with ⟨x, hx, _⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> omega
private lemma ceDelay_map_cdf {k τ : ℕ} (h1 : k ≤ τ) (h2 : τ < k + 4) :
    (ceDelay.map (k + ·)).cdf τ = 4 / 5 := by
  rw [FinDist.cdf_map, FinDist.expect_def, ceDelay_support, Finset.sum_pair (by omega)]
  have hp0 : ceDelay.prob 0 = 4 / 5 := by dsimp [ceDelay]; rw [FinDist.prob_ofFinset]; norm_num
  have hp4 : ceDelay.prob 4 = 1 / 5 := by dsimp [ceDelay]; rw [FinDist.prob_ofFinset]; norm_num
  simp only [add_zero, h1, show ¬ k + 4 ≤ τ by omega, ↓reduceIte, hp0, hp4]; norm_num
private noncomputable def ceProblem : TaskRoutingProblem where
  numTasks := 3; numSkills := 1; numProfiles := 1; numBins := 1; supply := fun _ ↦ 1
  supply_pos := fun _ ↦ Nat.zero_lt_one; req := fun _ _ ↦ 1; req_antitone := fun _ _ _ _ ↦ le_rfl
  compatProfiles := fun _ ↦ Finset.univ; compatProfiles_nonempty := fun _ ↦ Finset.univ_nonempty
  procTime := fun _ _ ↦ 1; procTime_pos := fun _ _ ↦ Nat.zero_lt_one; earliestStart := fun _ ↦ 0
  latestFinish := fun i ↦ if i.1 = 0 then 8 else 15; extLatestFinish := fun _ ↦ 20
  es_le_lf := fun _ ↦ Nat.zero_le _; lf_le_ext := fun _ ↦ by split_ifs <;> omega
  weight := fun _ ↦ 0; weight_nonneg := fun _ ↦ le_rfl; horizon := Finset.range 20
  binSet := fun _ ↦ Finset.range 20; binOf := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
  binSet_subset := fun _ _ h ↦ h; mem_binSet_iff := fun _ ht b ↦ by
    have := b.2; simp [ht, Fin.ext_iff]
  minServiceLevel := 1 / 2; alpha_nonneg := (by norm_num); alpha_le_one := (by norm_num)
  workforceQuantile := 1; gamma_nonneg := zero_le_one; gamma_le_one := le_rfl
private abbrev ceT0 : Fin ceProblem.numTasks := ⟨0, by decide⟩
private abbrev ceT1 : Fin ceProblem.numTasks := ⟨1, by decide⟩
private abbrev ceT2 : Fin ceProblem.numTasks := ⟨2, by decide⟩
private noncomputable def ceTravel : StochasticTravelModel ceProblem where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun _ u v ↦ if u ≠ v ∧ v = some ceT2 then ceDelay else FinDist.dirac 0
private noncomputable def ceDual : DualSolution ceProblem where
  mu := fun i ↦ if i = ceT0 then 10 else 0; delta := fun _ τ ↦ if τ = 0 then -10 else 0
  mu_nonneg := fun i ↦ by split_ifs <;> norm_num
  delta_nonpos := fun _ τ ↦ by split_ifs <;> norm_num
private lemma ce_hor {a b : ℕ} (hb : b < 20) : Finset.Icc a b ⊆ ceProblem.horizon := fun _ h ↦ by
  rw [Finset.mem_Icc] at h; dsimp [ceProblem]; exact Finset.mem_range.mpr (by omega)
private lemma ce_step_feas {M : StochasticTravelModel ceProblem} {q : Fin ceProblem.numProfiles}
    (L L' : PricingLabel ceProblem) (j : Fin ceProblem.numTasks) (c : Fin ceProblem.numTasks → Prop)
    [DecidablePred c] (hf : IsFeasibleAMPLabel ceProblem M ceDual q L) (hn : j ∉ L.path)
    (hL' : L' = ⟨L.leaveTime, j, L.path ++ [j], L.cost + ampArcWeightStep ceProblem M ceDual q
      L.toTimingState j, fun i ↦ if i = j then L.perf i - 1 else if c i then 1 else L.perf i,
      (M.stepTimingState q L.toTimingState j).dist, (M.stepTimingState q L.toTimingState j).qTime⟩)
    (hb : (M.stepTimingState q L.toTimingState j).qTime < 20)
    (hst : let next := M.stepTimingState q L.toTimingState j; SatisfiesChanceConstraint ceProblem
      j next.dist ∧ SatisfiesExtTimeWindow ceProblem j next.dist) :
    IsFeasibleAMPLabel ceProblem M ceDual q L' := by
  subst hL'; refine (isFeasibleAMPLabel_def ..).mpr ⟨isFeasibleLabel_extend ceProblem M q L _ j
    hf.feasible hn (Finset.mem_univ q) rfl rfl rfl rfl rfl
    (fun i ↦ by dsimp only; split_ifs <;> have := hf.feasible.perf_le_one i <;> omega)
    (fun i hi ↦ by dsimp only at hi; split_ifs at hi <;>
      simp_all [hf.feasible.perf_eq_zero_mem])
    (ce_hor hb) hst, by rw [hf.cost_eq, ← hf.feasible.eval_eq, ampPrefixWeight_append_singleton
      ceProblem M ceDual q L.leaveTime hf.feasible.path_ne_nil j]⟩
private lemma ce_ttd (b : Fin ceProblem.numBins) (u v : ceProblem.Location) :
    ceTravel.travelTimeDist b u v = if u = v then FinDist.dirac 0 else
      if v = some ceT2 then ceDelay.map (1 + ·) else FinDist.dirac 1 := by
  rw [travelTimeDist_def]; by_cases huv : u = v; · subst huv; simp [ceTravel, map_dirac]
  by_cases hv : v = some ceT2; · subst hv; simp [huv, ceTravel]
  · simp [huv, hv, ceTravel, map_dirac]
private lemma ce_sq_eq (b : Fin ceProblem.numBins) (u v : ceProblem.Location) :
    ceTravel.serviceQuantileTravelTime b u v = if u = v then 0 else 1 := by
  rw [serviceQuantileTravelTime_def, ce_ttd]; split_ifs; · exact quantile_dirac 0 _
  · have hm := (ceDelay.map (1 + ·)).quantile_mem_support ceProblem.minServiceLevel
    rw [FinDist.support_map, ceDelay_support] at hm; rcases Finset.mem_image.mp hm with ⟨x, _, _⟩
    refine le_antisymm (FinDist.quantile_le_of_le_cdf _
      (by rw [FinDist.support_map, ceDelay_support]; exact Finset.mem_image.mpr ⟨0, by simp, rfl⟩)
      (by rw [ceDelay_map_cdf (by omega) (by omega)]; dsimp [ceProblem]; norm_num)) (by omega)
  · exact quantile_dirac 1 _
private lemma ce_wc_eq (b : Fin ceProblem.numBins) (u v : ceProblem.Location) :
  ceTravel.worstCaseTravelTime b u v = if u = v then 0 else if v = some ceT2 then 5 else 1 := by
  rw [worstCaseTravelTime_def, ce_ttd]
  split_ifs <;> simp [FinDist.maxSupport_dirac, ceDelay_map_max]
private lemma ce_qt_eq_wc (b : Fin ceProblem.numBins) (u v : ceProblem.Location) :
    ceTravel.quantileTravelTime b u v = ceTravel.worstCaseTravelTime b u v := by
  rw [quantileTravelTime_def, worstCaseTravelTime_def]
  exact (ceTravel.travelTimeDist b u v).quantile_one_eq_maxSupport
private lemma ce_pen_pos (q : Fin ceProblem.numProfiles) {a b : ℕ} (ha : 1 ≤ a) :
    labelWorkforcePenalty ceProblem ceDual (ceProblem.req q) a b = 0 := by
  rw [labelWorkforcePenalty_def]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
    fun τ hτ ↦ by simp [ceDual, show τ ≠ 0 by rw [Finset.mem_Icc] at hτ; omega]
private lemma ce_step_cost (q) (st : PathTimingState ceProblem) (j) :
    ampArcWeightStep ceProblem ceTravel ceDual q st j = -ceDual.mu j := by
  rw [ampArcWeightStep_def, taskExpectedCost_def, ce_pen_pos q (by omega)]; simp [ceProblem]
private lemma ce_dirac_feas (x : Fin ceProblem.numTasks) {m : ℕ} (h1 : m ≤ ceProblem.latestFinish x)
    (h2 : m ≤ ceProblem.extLatestFinish x) : SatisfiesChanceConstraint ceProblem x
      (FinDist.dirac m) ∧ SatisfiesExtTimeWindow ceProblem x (FinDist.dirac m) :=
  ⟨by rw [satisfiesChanceConstraint_def]; simp only [FinDist.cdf_dirac, h1, ↓reduceIte]
      dsimp [ceProblem]; norm_num,
   by rw [satisfiesExtTimeWindow_iff_forall_support]; simpa using h2⟩
private lemma ceDelay_map_feas (x : Fin ceProblem.numTasks) {k : ℕ}
    (h1 : k ≤ ceProblem.latestFinish x) (h2 : k + 4 ≤ ceProblem.extLatestFinish x) :
    SatisfiesChanceConstraint ceProblem x (ceDelay.map (k + ·)) ∧
      SatisfiesExtTimeWindow ceProblem x (ceDelay.map (k + ·)) :=
  ⟨by have hge := (ceDelay.map (k + ·)).cdf_monotone h1
      rw [ceDelay_map_cdf le_rfl (by omega)] at hge
      rw [satisfiesChanceConstraint_def, show ceProblem.minServiceLevel = 1 / 2 from rfl]; linarith,
   by rw [satisfiesExtTimeWindow_iff_forall_support]
      exact fun t ht ↦ (ceDelay_map_max k ▸ (ceDelay.map (k + ·)).le_maxSupport ht).trans h2⟩
private lemma ce_step_dirac (q) (u : ceProblem.Location) (a : ℕ) (v : Fin ceProblem.numTasks)
    (hne : u ≠ some v) (hv : v ≠ ceT2) : ceTravel.stepTimingState q ⟨u, FinDist.dirac a, a⟩ v =
      ⟨some v, FinDist.dirac (a + 2), a + 2⟩ := by
  rw [stepTimingState_def, ce_qt_eq_wc, ce_wc_eq, ce_ttd]; simp only [hne, mt Option.some.inj hv,
    ↓reduceIte, stepDist_dirac_left, map_dirac, show ceProblem.earliestStart v = 0 from rfl,
    show ceProblem.procTime v q = 1 from rfl, Nat.max_zero]

/-- Counterexample to the literal Section 5.2 reset REF (`sections/solution_approach.tex`): with
`P.numBins = 1`, `0 < P.minServiceLevel < 1`, strictly positive distinct-arc `detTravelTime`, and
triangle inequalities for `det`, `serviceQuantile`, and `worstCase`, `extendLabelAMPLiteral` breaks
`HasSafePerf` and prunes `[1, 2]` while `[1, 2, 0]` completes feasibly to a better sink label. -/
theorem extendLabelAMPLiteral_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
      (q : Fin P.numProfiles) (L₁ L₂ : PricingLabel P) (i k j : Fin P.numTasks),
      P.numBins = 1 ∧ 0 < P.minServiceLevel ∧ P.minServiceLevel < 1 ∧
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      (∀ u v w, M.detTravelTime u w ≤ M.detTravelTime u v + M.detTravelTime v w) ∧
      (∀ b u v w, M.serviceQuantileTravelTime b u w ≤
        M.serviceQuantileTravelTime b u v + M.serviceQuantileTravelTime b v w) ∧
      (∀ b u v w, M.worstCaseTravelTime b u w ≤
        M.worstCaseTravelTime b u v + M.worstCaseTravelTime b v w) ∧
      i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ L₁.path = [i, k] ∧ L₂.path = [k] ∧
      IsFeasibleAMPLabel P M dual q L₁ ∧ IsFeasibleAMPLabel P M dual q L₂ ∧
      HasSafePerf P M q L₁ ∧ HasSafePerf P M q L₂ ∧
      let L₁' := extendLabelAMPLiteral P M dual q L₁ j
      let L₂' := extendLabelAMPLiteral P M dual q L₂ j
      let S₂ := closeLabelAMP P M dual q (extendLabelAMP P M dual q L₂' i)
      IsFeasibleAMPLabel P M dual q L₁' ∧ IsFeasibleAMPLabel P M dual q L₂' ∧
      ¬ HasSafePerf P M q L₁' ∧ L₁'.perf i = 1 ∧ i ∈ L₁'.path ∧
      (∀ rec ∈ (M.evalTaskSteps q L₁'.toTimingState [i]).1,
        SatisfiesChanceConstraint P rec.task rec.dist ∧
          SatisfiesExtTimeWindow P rec.task rec.dist) ∧
      DominatesAMP P q L₁' L₂' ∧ L₂'.path = [k, j] ∧ IsFeasibleAMPSinkLabel P M dual q S₂ ∧
      S₂.path = [k, j, i] ∧ S₂.cost < (closeLabelAMP P M dual q L₁').cost ∧
      (∀ sfx : List (Fin P.numTasks), sfx ≠ [] → ¬ (L₁'.path ++ sfx).Nodup) := by
  let q : Fin ceProblem.numProfiles := ⟨0, by decide⟩; let d6 := ceDelay.map (6 + ·)
  let d8 := ceDelay.map (8 + ·); have hne : ceT0 ≠ ceT1 ∧ ceT0 ≠ ceT2 ∧ ceT1 ≠ ceT2 := by decide
  let L₀ := initLabelAMP ceProblem ceTravel ceDual q 0 ceT0
  let L₁ := extendLabelAMPLiteral ceProblem ceTravel ceDual q L₀ ceT1
  let L₂ := initLabelAMP ceProblem ceTravel ceDual q 2 ceT1
  let L₁' := extendLabelAMPLiteral ceProblem ceTravel ceDual q L₁ ceT2
  let L₂' := extendLabelAMPLiteral ceProblem ceTravel ceDual q L₂ ceT2
  let L₂'' := extendLabelAMP ceProblem ceTravel ceDual q L₂' ceT0
  let S₂ := closeLabelAMP ceProblem ceTravel ceDual q L₂''
  have hst0 := (initTimingState_def _ 0).symm ▸ ce_step_dirac q none 0 ceT0 (by decide) hne.2.1
  have hst1a := ce_step_dirac q (some ceT0) 2 ceT1 (mt Option.some.inj hne.1) hne.2.2
  have hst1b := (initTimingState_def _ 2).symm ▸ ce_step_dirac q none 2 ceT1 (by decide) hne.2.2
  have hst2 : ceTravel.stepTimingState q ⟨some ceT1, FinDist.dirac 4, 4⟩ ceT2 =
      ⟨some ceT2, d6, 10⟩ := by
    rw [stepTimingState_def, ce_qt_eq_wc, ce_wc_eq, ce_ttd]
    simp only [mt Option.some.inj hne.2.2, ↓reduceIte, stepDist_dirac_left, map_map]
    refine congr_arg₂ _ (congr_arg (FinDist.map · ceDelay) <| funext fun _ ↦ ?_) ?_ <;>
      dsimp [ceProblem] <;> omega
  have hst0' : ceTravel.stepTimingState q ⟨some ceT2, d6, 10⟩ ceT0 = ⟨some ceT0, d8, 12⟩ := by
    rw [stepTimingState_def, ce_qt_eq_wc, ce_wc_eq, ce_ttd]
    simp only [mt Option.some.inj hne.2.1.symm, mt Option.some.inj hne.2.1, ↓reduceIte,
      FinDist.stepDist_eq_map_add]; rw [FinDist.add_comm, dirac_add_eq_map, map_map, map_map]
    refine congr_arg₂ _ (congr_arg (FinDist.map · ceDelay) <| funext fun _ ↦ ?_) ?_ <;>
      dsimp [ceProblem] <;> omega
  have hL₀_ts : L₀.toTimingState = ⟨some ceT0, FinDist.dirac 2, 2⟩ := by simp [L₀, hst0]
  have hL₁_ts : L₁.toTimingState = ⟨some ceT1, FinDist.dirac 4, 4⟩ := by simp [L₁, hL₀_ts, hst1a]
  have hL₂_ts : L₂.toTimingState = ⟨some ceT1, FinDist.dirac 4, 4⟩ := by simp [L₂, hst1b]
  have hL₁'_ts : L₁'.toTimingState = ⟨some ceT2, d6, 10⟩ := by simp [L₁', hL₁_ts, hst2]
  have hL₂'_ts : L₂'.toTimingState = ⟨some ceT2, d6, 10⟩ := by simp [L₂', hL₂_ts, hst2]
  have hL₀_feas := isFeasibleAMPLabel_initLabelAMP ceProblem ceTravel ceDual q 0 ceT0 (by decide)
    (hst0 ▸ ce_hor (by decide)) (hst0 ▸ ce_dirac_feas ceT0 (by decide) (by decide))
  have hL₂_feas := isFeasibleAMPLabel_initLabelAMP ceProblem ceTravel ceDual q 2 ceT1 (by decide)
    (hst1b ▸ ce_hor (by decide)) (hst1b ▸ ce_dirac_feas ceT1 (by decide) (by decide))
  have hL₁_feas := ce_step_feas L₀ L₁ ceT1 _ hL₀_feas (by simp [L₀, hne.1.symm]) rfl
    (by rw [hL₀_ts, hst1a]; decide) (hL₀_ts ▸ hst1a ▸ ce_dirac_feas ceT1 (by decide) (by decide))
  have hstep2 := ceDelay_map_feas ceT2 (k := 6) (by decide) (by decide)
  have hstep0 := ceDelay_map_feas ceT0 (k := 8) (by decide) (by decide)
  have hL₁'_feas := ce_step_feas L₁ L₁' ceT2 _ hL₁_feas (by simp [L₁, L₀]) rfl
    (by rw [hL₁_ts, hst2]; decide) (hL₁_ts ▸ hst2 ▸ hstep2)
  have hL₂'_feas := ce_step_feas L₂ L₂' ceT2 _ hL₂_feas (by simp [L₂, hne.2.2.symm]) rfl
    (by rw [hL₂_ts, hst2]; decide) (hL₂_ts ▸ hst2 ▸ hstep2)
  have hL₂''_feas := ce_step_feas L₂' L₂'' ceT0 (fun _ ↦ False) hL₂'_feas (by simp [L₂', L₂])
    (by simp [L₂'', extendLabelAMP_def]) (by rw [hL₂'_ts, hst0']; decide) (hL₂'_ts ▸ hst0' ▸ hstep0)
  have hS₂_feas := isFeasibleAMPSinkLabel_closeLabelAMP ceProblem ceTravel ceDual q L₂'' hL₂''_feas
    (by rw [extendLabelAMP_lastTask, ce_qt_eq_wc, ce_wc_eq, show L₂''.qTime = 12 by
          simp [L₂'', hL₂'_ts, hst0']]; simpa [L₂'', L₂', L₂] using ce_hor (by decide))
  have hce : (∀ x, ceProblem.extLatestFinish x = 20) ∧ (∀ x, ceProblem.procTime x q = 1) ∧
      ceProblem.latestFinish ceT0 = 8 ∧ ceProblem.latestFinish ceT1 = 15 ∧
      ceProblem.latestFinish ceT2 = 15 := ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩
  have hL₁_perf : ∀ x, L₁.perf x = if x = ceT0 ∨ x = ceT1 then 0 else 1 := fun x ↦ by
    simp only [L₁, extendLabelAMPLiteral_perf, hL₀_ts, hst1a, FinDist.maxSupport_dirac, ce_sq_eq,
      ce_wc_eq, forall_const, hce.1, hce.2.1]; fin_cases x <;> simp [L₀, hce, Fin.ext_iff]
  have hL₁'_perf : ∀ x, L₁'.perf x = if x = ceT0 then 1 else 0 := fun x ↦ by
    simp only [L₁', extendLabelAMPLiteral_perf, hL₁_ts, hst2, d6, ceDelay_map_max, ce_sq_eq,
      ce_wc_eq, forall_const, hce.1, hce.2.1]; fin_cases x <;> simp [hL₁_perf, hce, Fin.ext_iff]
  have hL₂'_perf : ∀ x, L₂'.perf x = if x = ceT0 then 1 else 0 := fun x ↦ by
    simp only [L₂', extendLabelAMPLiteral_perf, hL₂_ts, hst2, d6, ceDelay_map_max, ce_sq_eq,
      ce_wc_eq, forall_const, hce.1, hce.2.1]; fin_cases x <;> simp [L₂, hce, Fin.ext_iff]
  have hpen02 : labelWorkforcePenalty ceProblem ceDual (ceProblem.req q) 0 2 = -10 := by
    rw [labelWorkforcePenalty_def, Finset.sum_eq_single ⟨0, by decide⟩]
    · rw [show Finset.Icc 0 2 = {0, 1, 2} by decide]; simp [ceProblem, ceDual]
    · exact fun k _ hk ↦ absurd (Fin.ext (Nat.lt_one_iff.mp k.2)) hk
    · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
  have hL₀_cost : L₀.cost = 0 := by rw [initLabelAMP_cost, ampArcWeightStart_def, hst0,
      taskExpectedCost_def, hpen02, show ceProblem.weight ceT0 = 0 from rfl]; simp [ceDual]
  have hL₁'_cost : L₁'.cost = 0 := by rw [extendLabelAMPLiteral_cost, extendLabelAMPLiteral_cost,
      hL₀_cost, ce_step_cost, ce_step_cost]; simp [ceDual, hne.2.1.symm, hne.1.symm]
  have hL₂'_cost : L₂'.cost = 0 := by rw [extendLabelAMPLiteral_cost, initLabelAMP_cost,
    ampArcWeightStart_def, hst1b, taskExpectedCost_def, ce_pen_pos q (by decide),
    show ceProblem.weight ceT1 = 0 from rfl, ce_step_cost]; simp [ceDual, hne.1.symm, hne.2.1.symm]
  have hS₂_cost : S₂.cost = -10 := by
    rw [closeLabelAMP_cost, extendLabelAMP_cost, extendLabelAMP_toTimingState, ampArcWeightEnd_def,
      ce_pen_pos q (by omega), neg_zero, ce_step_cost, hL₂'_cost]; simp [ceDual]
  have hrec0 : ∀ r ∈ (ceTravel.evalTaskSteps q L₁'.toTimingState [ceT0]).1, r = ⟨ceT0, d8, 12⟩ :=
    fun r hr ↦ by simpa [hL₁'_ts, evalTaskSteps_cons, evalTaskSteps_nil, hst0'] using hr
  refine ⟨ceProblem, ceTravel, ceDual, q, L₁, L₂, ceT0, ceT1, ceT2, rfl,
    by dsimp [ceProblem]; norm_num, by dsimp [ceProblem]; norm_num,
    fun u v huv ↦ by dsimp [ceTravel]; simp [huv],
    fun u v w ↦ by dsimp [ceTravel]; split_ifs <;> first | omega | simp_all,
    fun b u v w ↦ by simp only [ce_sq_eq]; split_ifs <;> first | omega | simp_all,
    fun b u v w ↦ by simp only [ce_wc_eq]; split_ifs <;> first | omega | simp_all,
    hne.1, hne.2.1, hne.2.2, by simp [L₁, L₀], by simp [L₂], hL₁_feas, hL₂_feas, ?_,
    HasExactPerf.to_safe (by rw [hasExactPerf_def]; intro x; simp [L₂, eq_comm]),
    hL₁'_feas, hL₂'_feas, fun hs ↦ ?_, by rw [hL₁'_perf]; simp, by simp [L₁, L₀],
    fun r hr ↦ (hrec0 r hr).symm ▸ hstep0, ?_, by simp [L₂], hS₂_feas, by simp [L₂], ?_, ?_⟩
  · rw [hasSafePerf_def]; intro x hx; rw [hL₁_perf] at hx; fin_cases x <;> simp_all [L₁, L₀]
  · exact ((hasSafePerf_def ceProblem ceTravel q L₁').mp hs ceT0 (by rw [hL₁'_perf]; simp)).elim
      (· (by simp [L₁', L₁, L₀])) fun h ↦
        let ⟨r, hr, hb⟩ := h [ceT0] (by simp); hb ((hrec0 r hr).symm ▸ hstep0)
  · rw [dominatesAMP_def]; exact ⟨rfl, by rw [hL₁'_cost, hL₂'_cost],
      fun x _ ↦ by rw [hL₁'_perf, hL₂'_perf],
      (FinDist.fsdLeOn_def _ _ _ _).mpr fun τ _ ↦ by simp [hL₁_ts, hL₂_ts, hst2],
      by simp [hL₁_ts, hL₂_ts, hst2], by simp [hL₁_ts, hL₂_ts, hst2]⟩
  · rw [hS₂_cost, closeLabelAMP_cost, hL₁'_cost, ampArcWeightEnd_def, ce_pen_pos q (by omega)]
    norm_num
  · rintro (_ | ⟨x, _⟩) hs hnd; · exact hs rfl
    exact (List.nodup_append.mp hnd).2.2 x (by fin_cases x <;> simp [L₁, L₀]) x (by simp) rfl

private noncomputable def ntTravel : StochasticTravelModel ceProblem where
  detTravelTime := fun u v ↦ if u = some ceT2 ∧ v = some ceT0 then 20 else if u = v then 0 else 1
  delayDist := fun _ _ _ ↦ FinDist.dirac 0
private lemma nt_step_dirac (q) (u : ceProblem.Location) (a : ℕ) (v : Fin ceProblem.numTasks)
    (hne : u ≠ some v) (hnt : ¬ (u = some ceT2 ∧ v = ceT0)) :
    ntTravel.stepTimingState q ⟨u, FinDist.dirac a, a⟩ v =
      ⟨some v, FinDist.dirac (a + 2), a + 2⟩ := by
  have hd : ntTravel.detTravelTime u (some v) = 1 := by dsimp [ntTravel]; simp [hnt, hne]
  rw [stepTimingState_def, quantileTravelTime_def, travelTimeDist_def, hd]
  simp [ntTravel, map_dirac, stepDist_dirac_left, ceProblem]

/-- Counterexample showing `extendLabelAMPRepaired` requires the triangle inequality: a detour
`j → k → i` can remain feasible while direct `j → i` fails timing, breaking `HasSafePerf`. -/
theorem extendLabelAMPRepaired_needs_triangle_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P) (dual : DualSolution P)
      (q : Fin P.numProfiles) (L : PricingLabel P) (i k j : Fin P.numTasks),
      P.numBins = 1 ∧ 0 < P.minServiceLevel ∧ P.minServiceLevel < 1 ∧
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧ i ≠ k ∧ i ≠ j ∧ k ≠ j ∧ L.path = [i] ∧
      IsFeasibleAMPLabel P M dual q L ∧ HasSafePerf P M q L ∧
      let L' := extendLabelAMPRepaired P M dual q L j
      IsFeasibleAMPLabel P M dual q L' ∧ ¬ HasSafePerf P M q L' ∧
      L'.perf i = 1 ∧ i ∈ L'.path ∧
      (∀ rec ∈ (M.evalTaskSteps q L'.toTimingState [k, i]).1,
        SatisfiesChanceConstraint P rec.task rec.dist ∧
          SatisfiesExtTimeWindow P rec.task rec.dist) := by
  let q : Fin ceProblem.numProfiles := ⟨0, by decide⟩
  let L := initLabelAMP ceProblem ntTravel ceDual q 0 ceT0
  let L' := extendLabelAMPRepaired ceProblem ntTravel ceDual q L ceT2
  have hne : ceT0 ≠ ceT1 ∧ ceT0 ≠ ceT2 ∧ ceT1 ≠ ceT2 := by decide
  have hst0 := (initTimingState_def _ 0).symm ▸ nt_step_dirac q none 0 ceT0 (by decide) (by decide)
  have hst2 := nt_step_dirac q (some ceT0) 2 ceT2 (by decide) (by decide)
  have hst1 := nt_step_dirac q (some ceT2) 4 ceT1 (by decide) (by decide)
  have hst0' := nt_step_dirac q (some ceT1) 6 ceT0 (by decide) (by decide)
  have hL_ts : L.toTimingState = ⟨some ceT0, FinDist.dirac 2, 2⟩ := by simp [L, hst0]
  have hL'_ts : L'.toTimingState = ⟨some ceT2, FinDist.dirac 4, 4⟩ := by simp [L', hL_ts, hst2]
  have hL_feas := isFeasibleAMPLabel_initLabelAMP ceProblem ntTravel ceDual q 0 ceT0 (by decide)
    (hst0 ▸ ce_hor (by decide)) (hst0 ▸ ce_dirac_feas ceT0 (by decide) (by decide))
  have hL'_perf : L'.perf ceT0 = 1 := by
    simp only [L', extendLabelAMPRepaired_perf, hL_ts, hne.2.1, ↓reduceIte,
      worstCaseTravelTime_def, travelTimeDist_def, ntTravel, map_dirac, FinDist.maxSupport_dirac]
    simp [ceProblem]
  have hL'_feas := ce_step_feas L L' ceT2 _ hL_feas (by simp [L]) rfl
    (by rw [hL_ts, hst2]; decide) (hL_ts ▸ hst2 ▸ ce_dirac_feas ceT2 (by decide) (by decide))
  have hdetour : ∀ rec ∈ (ntTravel.evalTaskSteps q L'.toTimingState [ceT1, ceT0]).1,
      SatisfiesChanceConstraint ceProblem rec.task rec.dist ∧
        SatisfiesExtTimeWindow ceProblem rec.task rec.dist := fun rec hrec ↦ by
    simp only [hL'_ts, evalTaskSteps_cons, evalTaskSteps_nil, hst1, hst0', List.mem_cons,
      List.not_mem_nil, or_false] at hrec
    rcases hrec with rfl | rfl <;> exact ce_dirac_feas _ (by decide) (by decide)
  refine ⟨ceProblem, ntTravel, ceDual, q, L, ceT0, ceT1, ceT2, rfl, by dsimp [ceProblem]; norm_num,
    by dsimp [ceProblem]; norm_num, fun u v huv ↦ by dsimp [ntTravel]; split_ifs <;> omega,
    hne.1, hne.2.1, hne.2.2, by simp [L], hL_feas,
    HasExactPerf.to_safe (by rw [hasExactPerf_def]; intro x; simp [L, eq_comm]),
    hL'_feas, fun hs ↦ ?_, hL'_perf, by simp [L], hdetour⟩
  exact ((hasSafePerf_def ceProblem ntTravel q L').mp hs ceT0 hL'_perf).elim (· (by simp [L', L]))
    fun h ↦ let ⟨rec, hr, hb⟩ := h [ceT1, ceT0] (by simp); hb (hdetour rec hr)
end Papers.arxiv_2405_20912
