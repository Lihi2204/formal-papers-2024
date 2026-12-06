module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andreas Hagn, Rainer Kolisch, Giacomo Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch
Approach for Optimizing Team Formation and Routing for Airport Baggage Handling Tasks with
Stochastic Travel Times", arXiv:2405.20912 (v6), https://arxiv.org/abs/2405.20912. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2405_20912.FeasibilityCheck

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Counterexample to Zero-Gap-Free Literal AMP Feasibility Check Lift

4-task, 2-skill, 2-profile, 1-bin counterexample (`ampFeasCheck_literal_lift_counterexample`)
proving under standard Lean axioms that the strict no-zero-gap tour-transfer hypothesis
(`ρ.returnTime = r.leaveTime → sol.tourFlow k ρ r = 0`) in
`exists_binaryDMP_of_ampFeasCheck_zero`, `exists_binaryDMP_of_isFeasibleAMP_feasCheck_zero`, and
`bpcs_switch_soundness` is strictly necessary under closed-interval workforce usage
(`sections/models.tex`) and non-strict predecessor routes (`sections/appendix.tex`).

## Main declarations

- `Papers.arxiv_2405_20912.ampFeasCheck_literal_lift_counterexample`

## Source correspondence

- `sections/models.tex`, `sections/appendix.tex` (Appendix C, `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

section FeasibilityCheckCounterexample

private lemma dirac_map (n : ℕ) (f : ℕ → ℕ) : (FinDist.dirac n).map f = FinDist.dirac (f n) := by
  apply FinDist.ext_prob; intro m
  rw [FinDist.prob_map, FinDist.support_dirac, Finset.sum_singleton]; simp

private lemma dirac_add (a b : ℕ) :
    (FinDist.dirac a).add (FinDist.dirac b) = FinDist.dirac (a + b) := by
  apply FinDist.ext_prob; intro z
  rw [FinDist.prob_add, FinDist.support_dirac, Finset.sum_singleton, FinDist.prob_dirac]
  simp only [↓reduceIte, one_mul, FinDist.prob_dirac]; split_ifs <;> first | rfl | omega

private lemma stepDist_dirac (a b es proc : ℕ) :
    FinDist.stepDist (FinDist.dirac a) (FinDist.dirac b) es proc =
      FinDist.dirac (max (a + b) es + proc) := by
  rw [FinDist.stepDist_eq_map_add, dirac_add, dirac_map]

private lemma quantile_dirac (n : ℕ) (q : ℝ) : (FinDist.dirac n).quantile q = n := by
  have h := (FinDist.dirac n).quantile_mem_support q
  rwa [FinDist.support_dirac, Finset.mem_singleton] at h

private def ceProblem : TaskRoutingProblem where
  numTasks := 4; numSkills := 2; numProfiles := 2; numBins := 1
  supply _ := 1; supply_pos _ := Nat.zero_lt_one
  req q k := if q.1 = 1 ∨ k.1 = 0 then 1 else 0
  req_antitone q k₁ k₂ hk := by fin_cases q <;> fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  compatProfiles i := if i.1 = 0 ∨ i.1 = 3 then {1} else {0}
  compatProfiles_nonempty i := by split_ifs <;> simp
  procTime _ _ := 1; procTime_pos _ _ := Nat.zero_lt_one
  earliestStart i := 3 * i.1 + 1; latestFinish i := 3 * i.1 + 2; extLatestFinish i := 3 * i.1 + 2
  es_le_lf i := by omega
  lf_le_ext _ := le_rfl
  weight _ := 1; weight_nonneg _ := zero_le_one
  horizon := Finset.range 13; binSet _ := Finset.range 13; binOf _ := ⟨0, by decide⟩
  binSet_subset _ := Finset.Subset.rfl; mem_binSet_iff _ ht b := by fin_cases b; simp [ht]
  minServiceLevel := 1; alpha_nonneg := zero_le_one; alpha_le_one := le_rfl
  workforceQuantile := 1; gamma_nonneg := zero_le_one; gamma_le_one := le_rfl

private abbrev ceT0 : Fin ceProblem.numTasks := ⟨0, by decide⟩
private abbrev ceT1 : Fin ceProblem.numTasks := ⟨1, by decide⟩
private abbrev ceT2 : Fin ceProblem.numTasks := ⟨2, by decide⟩
private abbrev ceT3 : Fin ceProblem.numTasks := ⟨3, by decide⟩
private abbrev ceK0 : Fin ceProblem.numSkills := ⟨0, by decide⟩
private abbrev ceK1 : Fin ceProblem.numSkills := ⟨1, by decide⟩

@[elab_as_elim]
private lemma numSkills_cases {P : Fin ceProblem.numSkills → Prop}
    (h0 : P ceK0) (h1 : P ceK1) (k : Fin ceProblem.numSkills) : P k := by
  rcases k with ⟨_ | _ | k, hk⟩
  exacts [h0, h1, absurd hk (by have : k + 2 < 2 := hk; omega)]

@[elab_as_elim]
private lemma numTasks_cases {P : Fin ceProblem.numTasks → Prop}
    (h0 : P ceT0) (h1 : P ceT1) (h2 : P ceT2) (h3 : P ceT3) (i : Fin ceProblem.numTasks) :
    P i := by
  rcases i with ⟨_ | _ | _ | _ | i, hi⟩
  exacts [h0, h1, h2, h3, absurd hi (by have : i + 4 < 4 := hi; omega)]

private lemma sum_numSkills {α : Type*} [AddCommMonoid α] (f : Fin ceProblem.numSkills → α) :
    (∑ k : Fin ceProblem.numSkills, f k) = f ceK0 + f ceK1 := Fin.sum_univ_two f

private lemma ceProblem_supply (k : Fin ceProblem.numSkills) : ceProblem.supply k = 1 := rfl
private lemma ceProblem_req (q : Fin ceProblem.numProfiles) (k : Fin ceProblem.numSkills) :
    ceProblem.req q k = if q.1 = 1 ∨ k.1 = 0 then 1 else 0 := rfl
private lemma ceProblem_compatProfiles (i : Fin ceProblem.numTasks) :
    ceProblem.compatProfiles i =
      if i.1 = 0 ∨ i.1 = 3 then {⟨1, by decide⟩} else {⟨0, by decide⟩} := rfl
private lemma ceProblem_extLatestFinish (i : Fin ceProblem.numTasks) :
    ceProblem.extLatestFinish i = 3 * i.1 + 2 := rfl

private lemma ceProblem_cumSupply (k : Fin ceProblem.numSkills) :
    ceProblem.cumSupply k = if k.1 = 0 then 2 else 1 := by
  rw [TaskRoutingProblem.cumSupply_def, Finset.sum_filter, sum_numSkills]
  simp only [ceProblem_supply]; cases k using numSkills_cases <;> decide

private noncomputable def ceModel : StochasticTravelModel ceProblem where
  detTravelTime u v := if u = v then 0 else 1
  delayDist _ u v := if u = none ∨ v = none then FinDist.dirac 0 else FinDist.dirac 12

private lemma ceModel_travelTime_depot (b : Fin ceProblem.numBins)
    (u v : ceProblem.Location) (huv : u ≠ v) (hnone : u = none ∨ v = none) :
    ceModel.travelTimeDist b u v = FinDist.dirac 1 := by
  rw [StochasticTravelModel.travelTimeDist_def]; simp [ceModel, huv, hnone, dirac_map]

private lemma ceModel_eval_singleton (q : Fin ceProblem.numProfiles) (tl : ℕ)
    (i : Fin ceProblem.numTasks) :
    ceModel.evalTaskSteps q (StochasticTravelModel.initTimingState ceProblem tl) [i] =
      ([⟨i, FinDist.dirac (max (tl + 1) (3 * i.1 + 1) + 1),
          max (tl + 1) (3 * i.1 + 1) + 1⟩],
        ⟨some i, FinDist.dirac (max (tl + 1) (3 * i.1 + 1) + 1),
          max (tl + 1) (3 * i.1 + 1) + 1⟩) := by
  rw [StochasticTravelModel.evalTaskSteps_cons]; dsimp only
  rw [StochasticTravelModel.evalTaskSteps_nil, StochasticTravelModel.stepTimingState_def,
    StochasticTravelModel.initTimingState_def]; dsimp only
  rw [ceModel_travelTime_depot _ none (some i) (by simp) (Or.inl rfl),
    StochasticTravelModel.quantileTravelTime_def,
    ceModel_travelTime_depot _ none (some i) (by simp) (Or.inl rfl),
    quantile_dirac, stepDist_dirac]; rfl

private lemma ceModel_routeReturnTime_of_tasks {r : Route ceProblem.numTasks}
    {i : Fin ceProblem.numTasks} (hr : r.tasks = [i])
    (q : Fin ceProblem.numProfiles) (tl : ℕ) :
    ceModel.routeReturnTime r q tl = max (tl + 1) (3 * i.1 + 1) + 2 := by
  rw [StochasticTravelModel.routeReturnTime_def, StochasticTravelModel.routeFinalTaskState_def,
    hr, ceModel_eval_singleton]; dsimp only
  rw [StochasticTravelModel.quantileTravelTime_def,
    ceModel_travelTime_depot _ (some i) none (by simp) (Or.inr rfl), quantile_dirac]

private noncomputable def ceRoute (i : Fin ceProblem.numTasks) : TeamRoute ceProblem ceModel where
  route := ⟨[i], List.cons_ne_nil i []⟩
  profile := if i.1 = 0 ∨ i.1 = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  leaveTime := 3 * i.1
  feasible := by
    rw [isFeasibleTeamRoute_def]
    refine ⟨List.nodup_singleton i, ?_, ?_, ?_⟩
    · rw [ceProblem.mem_routeProfiles_iff]; intro j hj
      rw [Route.mem_taskSet_iff, List.mem_singleton] at hj; subst hj
      rw [ceProblem_compatProfiles]; split_ifs <;> simp
    · rw [ceModel_routeReturnTime_of_tasks rfl]; intro τ hτ; rw [Finset.mem_Icc] at hτ
      change τ ∈ Finset.range 13; rw [Finset.mem_range]; have hi : i.1 < 4 := i.isLt; omega
    · intro rec hrec
      rw [StochasticTravelModel.routeStepRecords_def, ceModel_eval_singleton, max_self,
        List.mem_singleton] at hrec
      subst hrec; refine ⟨?_, ?_⟩
      · rw [satisfiesChanceConstraint_def]
        change (1 : ℝ) ≤ (FinDist.dirac (3 * i.1 + 2)).cdf (3 * i.1 + 2); simp
      · rw [satisfiesExtTimeWindow_iff_forall_support]; simp [ceProblem_extLatestFinish]

private lemma ceRoute_injective : Function.Injective ceRoute := fun _ _ hij ↦
  List.singleton_inj.mp (congrArg (fun tr ↦ tr.route.tasks) hij)

private lemma ceRoute_leaveTime (i : Fin ceProblem.numTasks) : (ceRoute i).leaveTime = 3 * i.1 :=
    rfl
private lemma ceRoute_profile (i : Fin ceProblem.numTasks) :
    (ceRoute i).profile = if i.1 = 0 ∨ i.1 = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩ := rfl
private lemma ceRoute_returnTime (i : Fin ceProblem.numTasks) :
    (ceRoute i).returnTime = 3 * i.1 + 3 := by
  rw [TeamRoute.returnTime_def, ceModel_routeReturnTime_of_tasks rfl]; dsimp [ceRoute]; omega

private def isCeRoute (r : TeamRoute ceProblem ceModel) (i : Fin ceProblem.numTasks) : Bool :=
  r.route.tasks == [i] &&
    r.profile == (if i.1 = 0 ∨ i.1 = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩) &&
    r.leaveTime == 3 * i.1

private lemma isCeRoute_eq_true (r : TeamRoute ceProblem ceModel) (i : Fin ceProblem.numTasks) :
    isCeRoute r i = true ↔ r = ceRoute i := by
  simp only [isCeRoute, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨ht, hp⟩, hl⟩ ↦ TeamRoute.ext (Route.ext ht) hp hl,
    fun h ↦ by subst h; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩

private noncomputable def ceRbar : Finset (TeamRoute ceProblem ceModel) :=
  ⟨Multiset.ofList [ceRoute ceT0, ceRoute ceT1, ceRoute ceT2, ceRoute ceT3],
    Multiset.coe_nodup.mpr (by simp [ceRoute_injective.eq_iff])⟩

private lemma sum_ceRbar {M' : Type*} [AddCommMonoid M'] (f : TeamRoute ceProblem ceModel → M') :
    (∑ r ∈ ceRbar, f r) =
      f (ceRoute ceT0) + f (ceRoute ceT1) + f (ceRoute ceT2) + f (ceRoute ceT3) := by
  change (Multiset.map f
    (Multiset.ofList [ceRoute ceT0, ceRoute ceT1, ceRoute ceT2, ceRoute ceT3])).sum = _
  simp [add_assoc]

private lemma mem_ceRbar_iff (r : TeamRoute ceProblem ceModel) : r ∈ ceRbar ↔
    ((r = ceRoute ceT0 ∨ r = ceRoute ceT1) ∨ r = ceRoute ceT2) ∨ r = ceRoute ceT3 := by
  change r ∈ ([ceRoute ceT0, ceRoute ceT1, ceRoute ceT2, ceRoute ceT3] : List _) ↔ _
  simp [or_assoc]

private noncomputable def ceLamAMP : TeamRoute ceProblem ceModel →₀ ℕ where
  support := ceRbar
  toFun tr :=
    if isCeRoute tr ceT0 || isCeRoute tr ceT1 || isCeRoute tr ceT2 || isCeRoute tr ceT3
    then 1 else 0
  mem_support_toFun tr := by rw [mem_ceRbar_iff]; simp [isCeRoute_eq_true]; tauto

private lemma ceLamAMP_isFeasibleAMP : IsFeasibleAMP ceProblem ceModel ceLamAMP := by
  have hsum : ∀ f : TeamRoute ceProblem ceModel → ℕ → ℕ, ceLamAMP.sum f =
      f (ceRoute ceT0) 1 + f (ceRoute ceT1) 1 + f (ceRoute ceT2) 1 + f (ceRoute ceT3) 1 := by
    intro f; rw [Finsupp.sum]; change (∑ r ∈ ceRbar, f r (ceLamAMP r)) = _; rw [sum_ceRbar]
    have h1 : ∀ i, ceLamAMP (ceRoute i) = 1 := fun i ↦ by
      cases i using numTasks_cases <;> simp [ceLamAMP, isCeRoute_eq_true]
    simp [h1]
  rw [isFeasibleAMP_def]; refine ⟨fun i ↦ ?_, fun k τ _ ↦ ?_⟩
  · rw [hsum]; simp only [Route.mem_taskSet_iff, List.mem_singleton, ceRoute]
    cases i using numTasks_cases <;> simp
  · rw [hsum]; simp only [aggWorkforceUsage_def, ceRoute_leaveTime, ceRoute_returnTime,
      ceRoute_profile, ceProblem_req, mul_one, ceProblem_cumSupply]
    cases k using numSkills_cases <;> (dsimp; split_ifs <;> omega)

private noncomputable def ceSol : AMPFeasCheckSol ceProblem ceModel where
  tourFlow k ρ r :=
    if k.1 = 1 ∧ ((isCeRoute ρ ceT0 && isCeRoute r ceT1) ||
        (isCeRoute ρ ceT1 && isCeRoute r ceT2) ||
        (isCeRoute ρ ceT2 && isCeRoute r ceT3)) = true then 1 else 0
  depotOut k r := if k.1 = 1 ∧ isCeRoute r ceT0 = true then 1 else 0
  depotIn k r := if k.1 = 1 ∧ isCeRoute r ceT3 = true then 1 else 0
  depotStay k := if k.1 = 0 then 1 else 0
  slack _ _ := 0

private lemma ceSol_flow (j : Fin ceProblem.numTasks) (k : Fin ceProblem.numSkills) :
    ceSol.inflow ceRbar (ceRoute j) k = (if k.1 = 1 then 1 else 0) ∧
      ceSol.outflow ceRbar (ceRoute j) k = (if k.1 = 1 then 1 else 0) := by
  rw [AMPFeasCheckSol.inflow_def, AMPFeasCheckSol.outflow_def, predRoutes_def, succRoutes_def,
    Finset.sum_filter, Finset.sum_filter, sum_ceRbar, sum_ceRbar]
  simp only [ceSol, Bool.or_eq_true, Bool.and_eq_true, isCeRoute_eq_true,
    ceRoute_injective.eq_iff, ceRoute_leaveTime, ceRoute_returnTime, Fin.ext_iff, or_assoc]
  cases j using numTasks_cases <;> cases k using numSkills_cases <;> simp

private lemma ceSol_isFeasibleAMPFeasCheck :
    IsFeasibleAMPFeasCheck ceProblem ceModel ceLamAMP.support ceSol ∧
      ampFeasCheckObj ceProblem ceModel ceLamAMP.support ceSol = 0 := by
  change IsFeasibleAMPFeasCheck ceProblem ceModel ceRbar ceSol ∧
    ampFeasCheckObj ceProblem ceModel ceRbar ceSol = 0
  rw [isFeasibleAMPFeasCheck_def, ampFeasCheckObj_eq_zero_iff]
  refine ⟨⟨fun r hr k ↦ ?_, fun r hr k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩, fun _ _ _ ↦ rfl⟩
  · obtain ((rfl | rfl) | rfl) | rfl := (mem_ceRbar_iff r).mp hr <;>
    · rw [Finset.sum_filter, sum_numSkills]; simp only [(ceSol_flow _ _).1]
      change ceProblem.req (ceRoute _).profile k ≤ _ + 0; rw [ceRoute_profile, ceProblem_req]
      cases k using numSkills_cases <;> simp
  · obtain ((rfl | rfl) | rfl) | rfl := (mem_ceRbar_iff r).mp hr <;>
      rw [(ceSol_flow _ k).1, (ceSol_flow _ k).2]
  all_goals
    rw [sum_ceRbar]; simp only [ceSol, isCeRoute_eq_true, ceRoute_injective.eq_iff, Fin.ext_iff,
      ceProblem_supply]; cases k using numSkills_cases <;> simp

private lemma ceModel_route_eq_singleton_of_mem {tr : TeamRoute ceProblem ceModel}
    {i : Fin ceProblem.numTasks} (hi : i ∈ tr.route.taskSet) : tr.route.tasks = [i] := by
  cases htasks : tr.route.tasks with
  | nil => exact absurd htasks tr.route.tasks_ne_nil
  | cons a rest =>
    cases hrest : rest with
    | nil => rw [Route.mem_taskSet_iff, htasks] at hi; simp_all
    | cons j rest' =>
      exfalso
      let t₁ := max (tr.leaveTime + 1) (3 * a.1 + 1) + 1
      let st₁ : StochasticTravelModel.PathTimingState ceProblem :=
        ⟨some a, FinDist.dirac t₁, t₁⟩
      have hst₁ : ceModel.stepTimingState tr.profile
          (StochasticTravelModel.initTimingState ceProblem tr.leaveTime) a = st₁ := by
        have h := congrArg Prod.snd (ceModel_eval_singleton tr.profile tr.leaveTime a)
        simpa only [StochasticTravelModel.evalTaskSteps_cons,
          StochasticTravelModel.evalTaskSteps_nil] using h
      let st₂ := ceModel.stepTimingState tr.profile st₁ j
      let t₂ := max (t₁ + (ceModel.detTravelTime (some a) (some j) + 12)) (3 * j.1 + 1) + 1
      have hdelay : ceModel.delayDist (ceProblem.binOf (FinDist.dirac t₁).median)
          (some a) (some j) = FinDist.dirac 12 := by simp [ceModel]
      have hst₂ : st₂.dist = FinDist.dirac t₂ := by
        dsimp only [st₁, st₂]; rw [StochasticTravelModel.stepTimingState_def]; dsimp only
        rw [StochasticTravelModel.travelTimeDist_def, hdelay, dirac_map, stepDist_dirac]; rfl
      have hmem : ⟨j, st₂.dist, st₂.qTime⟩ ∈
          ceModel.routeStepRecords tr.route tr.profile tr.leaveTime := by
        rw [StochasticTravelModel.routeStepRecords_def, htasks, hrest]
        simp [StochasticTravelModel.evalTaskSteps_cons, hst₁, st₂]
      have hw := (satisfiesExtTimeWindow_iff_forall_support ceProblem j st₂.dist).mp
        (tr.stepRecords_feasible _ hmem).2 t₂ (by rw [hst₂]; simp)
      rw [ceProblem_extLatestFinish] at hw; have hj_lt : j.1 < 4 := j.isLt; omega

private lemma ceModel_disagg_usage_of_mem {dtr : DisaggTeamRoute ceProblem ceModel}
    {i : Fin ceProblem.numTasks} (hi : i ∈ dtr.teamRoute.route.taskSet)
    (k : Fin ceProblem.numSkills) {τ : ℕ} (hlo : 3 * i.1 ≤ τ) (hhi : τ ≤ 3 * i.1 + 3) :
    disaggWorkforceUsage ceProblem ceModel dtr k τ = dtr.skillComp k := by
  have htasks := ceModel_route_eq_singleton_of_mem hi
  let t₁ := max (dtr.teamRoute.leaveTime + 1) (3 * i.1 + 1) + 1
  have hmem : ⟨i, FinDist.dirac t₁, t₁⟩ ∈ ceModel.routeStepRecords
      dtr.teamRoute.route dtr.teamRoute.profile dtr.teamRoute.leaveTime := by
    rw [StochasticTravelModel.routeStepRecords_def, htasks, ceModel_eval_singleton]
    exact List.mem_singleton.mpr rfl
  have hw := (satisfiesExtTimeWindow_iff_forall_support ceProblem i (FinDist.dirac t₁)).mp
    (dtr.teamRoute.stepRecords_feasible _ hmem).2 t₁ (by simp)
  rw [ceProblem_extLatestFinish] at hw
  exact disaggWorkforceUsage_of_mem ceProblem ceModel (by omega)
    (by rw [TeamRoute.returnTime_def, ceModel_routeReturnTime_of_tasks htasks]; omega) k

private lemma ceModel_disagg_skill_of_mem {dtr : DisaggTeamRoute ceProblem ceModel}
    {i : Fin ceProblem.numTasks} (hi : i ∈ dtr.teamRoute.route.taskSet) :
    (i.1 = 0 ∨ i.1 = 3 → 1 ≤ dtr.skillComp ceK1) ∧
      (¬(i.1 = 0 ∨ i.1 = 3) → dtr.skillComp ceK0 + dtr.skillComp ceK1 = 1) := by
  have hp := (ceProblem.mem_routeProfiles_iff dtr.teamRoute.route dtr.teamRoute.profile).mp
    dtr.teamRoute.profile_mem_routeProfiles i hi
  rw [ceProblem_compatProfiles] at hp
  have hprof : dtr.teamRoute.profile =
      if i.1 = 0 ∨ i.1 = 3 then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
    split_ifs at hp ⊢ <;> simpa using hp
  have hass := dtr.isAssignable; rw [hprof] at hass
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := hass.2 ceK1; rw [Finset.sum_filter, sum_numSkills, ceProblem_req] at h1
    simpa [h] using h1
  · have h0 := hass.1; rw [sum_numSkills, ceProblem_req] at h0; simpa [h] using h0

private lemma skill_pair_le_one (lamDMP : DisaggTeamRoute ceProblem ceModel →₀ ℕ)
    (hfeas : IsFeasibleDMP ceProblem ceModel lamDMP) {d₁ d₂ : DisaggTeamRoute ceProblem ceModel}
    (hd₁ : d₁ ∈ lamDMP.support) (hd₂ : d₂ ∈ lamDMP.support) {i₁ i₂ : Fin ceProblem.numTasks}
    (hi₁ : i₁ ∈ d₁.teamRoute.route.taskSet) (hi₂ : i₂ ∈ d₂.teamRoute.route.taskSet)
    (hne : i₁ ≠ i₂) (k : Fin ceProblem.numSkills) (τ : ℕ)
    (hτ : τ < 13 ∧ (3 * i₁.1 ≤ τ ∧ τ ≤ 3 * i₁.1 + 3) ∧ (3 * i₂.1 ≤ τ ∧ τ ≤ 3 * i₂.1 + 3)) :
    d₁.skillComp k + d₂.skillComp k ≤ 1 := by
  have hne_d : d₁ ≠ d₂ := fun heq ↦ hne (List.singleton_inj.mp (by
    have ht := congrArg (fun d ↦ d.teamRoute.route.tasks) heq
    rwa [ceModel_route_eq_singleton_of_mem hi₁, ceModel_route_eq_singleton_of_mem hi₂] at ht))
  have hmul₁ := Nat.le_mul_of_pos_right (disaggWorkforceUsage ceProblem ceModel d₁ k τ)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd₁))
  have hmul₂ := Nat.le_mul_of_pos_right (disaggWorkforceUsage ceProblem ceModel d₂ k τ)
    (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hd₂))
  have hpair := Finset.add_le_sum (f := fun d ↦ disaggWorkforceUsage ceProblem ceModel d k τ *
    lamDMP d) (fun _ _ ↦ Nat.zero_le _) hd₁ hd₂ hne_d
  have hcap : (∑ d ∈ lamDMP.support, disaggWorkforceUsage ceProblem ceModel d k τ * lamDMP d) ≤
      1 := ((isFeasibleDMP_def ceProblem ceModel lamDMP).mp hfeas).2 k τ
    (Finset.mem_range.mpr hτ.1)
  rw [ceModel_disagg_usage_of_mem hi₁ k hτ.2.1.1 hτ.2.1.2] at hmul₁ hpair
  rw [ceModel_disagg_usage_of_mem hi₂ k hτ.2.2.1 hτ.2.2.2] at hmul₂ hpair
  omega

private lemma ceModel_not_isFeasibleDMP :
    ¬ ∃ lamDMP : DisaggTeamRoute ceProblem ceModel →₀ ℕ,
      IsFeasibleDMP ceProblem ceModel lamDMP := by
  classical
  rintro ⟨lamDMP, hfeas⟩
  have hcov : ∀ i : Fin ceProblem.numTasks,
      ∃ dtr ∈ lamDMP.support, i ∈ dtr.teamRoute.route.taskSet := fun i ↦ by
    have hc := ((isFeasibleDMP_def ceProblem ceModel lamDMP).mp hfeas).1 i
    by_contra hnot; push Not at hnot
    rw [Finsupp.sum, Finset.sum_eq_zero fun dtr hdtr ↦ ite_eq_right (hnot dtr hdtr)] at hc
    omega
  obtain ⟨d₀, hd₀, hi₀⟩ := hcov ceT0; obtain ⟨d₁, hd₁, hi₁⟩ := hcov ceT1
  obtain ⟨d₂, hd₂, hi₂⟩ := hcov ceT2; obtain ⟨d₃, hd₃, hi₃⟩ := hcov ceT3
  have hs₀ := (ceModel_disagg_skill_of_mem hi₀).1 (by decide)
  have hs₁ := (ceModel_disagg_skill_of_mem hi₁).2 (by decide)
  have hs₂ := (ceModel_disagg_skill_of_mem hi₂).2 (by decide)
  have hs₃ := (ceModel_disagg_skill_of_mem hi₃).1 (by decide)
  have hp₀₁ := skill_pair_le_one lamDMP hfeas hd₀ hd₁ hi₀ hi₁ (by decide) ceK1 3 (by decide)
  have hp₁₂ := skill_pair_le_one lamDMP hfeas hd₁ hd₂ hi₁ hi₂ (by decide) ceK0 6 (by decide)
  have hp₂₃ := skill_pair_le_one lamDMP hfeas hd₂ hd₃ hi₂ hi₃ (by decide) ceK1 9 (by decide)
  omega

/-- Counterexample showing that the `hstrict` no-zero-gap tour-transfer hypothesis in
`exists_binaryDMP_of_ampFeasCheck_zero`, `exists_binaryDMP_of_isFeasibleAMP_feasCheck_zero`, and
`bpcs_switch_soundness` is strictly necessary under closed-interval workforce usage
(`sections/models.tex`) and non-strict predecessor routes (`sections/appendix.tex`):
a 4-task instance admits a binary feasible AMP solution and a zero-slack `AMPFeasCheckSol`,
while no feasible DMP solution exists. -/
theorem ampFeasCheck_literal_lift_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (lamAMP : TeamRoute P M →₀ ℕ) (sol : AMPFeasCheckSol P M),
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧
      (∀ b₁ b₂ : Fin P.numBins, (P.binSet b₁).card = (P.binSet b₂).card) ∧
      IsFeasibleAMP P M lamAMP ∧
      (∀ tr : TeamRoute P M, lamAMP tr ≤ 1) ∧
      IsFeasibleAMPFeasCheck P M lamAMP.support sol ∧
      ampFeasCheckObj P M lamAMP.support sol = 0 ∧
      (¬ ∃ lamDMP : DisaggTeamRoute P M →₀ ℕ, IsFeasibleDMP P M lamDMP) :=
  ⟨ceProblem, ceModel, ceLamAMP, ceSol, fun _ _ huv ↦ by simp [ceModel, huv],
    fun _ _ ↦ by simp [ceProblem], ceLamAMP_isFeasibleAMP,
    fun tr ↦ by change (if _ then 1 else 0) ≤ 1; split_ifs <;> omega,
    ceSol_isFeasibleAMPFeasCheck.1, ceSol_isFeasibleAMPFeasCheck.2, ceModel_not_isFeasibleDMP⟩

end FeasibilityCheckCounterexample

end Papers.arxiv_2405_20912
