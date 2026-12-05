module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Hagn, Rainer Kolisch, Giacomo
   Dall'Olio, Stefan Weltge, "A Branch-Price-Cut-And-Switch Approach for Optimizing Team
   Formation and Routing for Airport Baggage Handling Tasks with Stochastic Travel Times",
   arXiv:2405.20912 (v1), https://arxiv.org/abs/2405.20912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Aggregated and Disaggregated Master Problems

Formalization of the Aggregated Master Problem (AMP / ARMP) and Disaggregated Master Problem
(DMP / DRMP) from Section 4 and the existence of optimal binary
solutions from Appendix B of Hagn, Kolisch, Dall'Olio,
and Weltge (`arXiv:2405.20912v1`).

## Main declarations

- `Papers.arxiv_2405_20912.aggWorkforceUsage`,
  `Papers.arxiv_2405_20912.DisaggTeamRoute`,
  `Papers.arxiv_2405_20912.disaggWorkforceUsage`: aggregated workforce occupation
  $b_{k,\tau}^{r,q}(\omega_\gamma)$, disaggregated team routes
  $(r, q, s) \in \mathcal{R}^{\mathrm{D}}$, and disaggregated workforce occupation
  $\beta_{k,\tau}^{r,s}(\omega_\gamma)$.
- `Papers.arxiv_2405_20912.instFiniteTeamRoute`,
  `Papers.arxiv_2405_20912.instFiniteDisaggTeamRoute`: finiteness of the sets of feasible team
  routes $\mathcal{R}$ and disaggregated team routes $\mathcal{R}^{\mathrm{D}}$.
- `Papers.arxiv_2405_20912.ampObj`, `Papers.arxiv_2405_20912.IsFeasibleAMP`,
  `Papers.arxiv_2405_20912.IsOptimalAMP`, `Papers.arxiv_2405_20912.IsFeasibleAMPLP`,
  `Papers.arxiv_2405_20912.IsFeasibleUnitAMPLP`, `Papers.arxiv_2405_20912.IsFeasibleARMP`:
  AMP (`\eqref{model:obj_aggregated_mp}`–`\eqref{model:lambda_binary_aggregated_mp}`), its LP
  relaxation, and the restricted master problem ARMP.
- `Papers.arxiv_2405_20912.dmpObj`, `Papers.arxiv_2405_20912.IsFeasibleDMP`,
  `Papers.arxiv_2405_20912.IsOptimalDMP`, `Papers.arxiv_2405_20912.IsFeasibleDMPLP`,
  `Papers.arxiv_2405_20912.IsFeasibleUnitDMPLP`, `Papers.arxiv_2405_20912.IsFeasibleDRMP`:
  DMP (`\eqref{model:obj_disaggregated_mp}`–`\eqref{model:lambda_binary_disaggregated_mp}`), its LP
  relaxation, and the restricted master problem DRMP.
- `Papers.arxiv_2405_20912.DualSolution`, `Papers.arxiv_2405_20912.ampReducedCost`,
  `Papers.arxiv_2405_20912.dmpReducedCost`: dual variables $(\mu, \delta)$ and column reduced
  costs (`\eqref{reduced_cost_formula_amp}`).
- `Papers.arxiv_2405_20912.exists_binary_optimal_amp`,
  `Papers.arxiv_2405_20912.exists_binary_optimal_dmp`: existence of optimal binary solutions for
  any feasible AMP or DMP instance (Appendix B).

## Source correspondence

- `main.tex` (`\label{section:models}`,
  `\eqref{model:obj_aggregated_mp}`–`\eqref{model:lambda_binary_aggregated_mp}`,
  `\eqref{model:obj_disaggregated_mp}`–`\eqref{model:lambda_binary_disaggregated_mp}`,
  `\eqref{reduced_cost_formula_amp}`,
  `\eqref{b_beta_inequality}`, `arXiv:2405.20912v1`).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Workforce Usage and Disaggregated Team Routes -/

section WorkforceUsage

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Aggregated workforce requirement $b_{k,\tau}^{r,q}(\omega_\gamma) \in \{0, \xi_{q,k}\}$ of
team route `tr` for skill level at least `k` at time `τ`. -/
noncomputable def aggWorkforceUsage (tr : TeamRoute P M) (k : Fin P.numSkills) (τ : ℕ) : ℕ :=
  if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then P.req tr.profile k else 0

/-- Definitional unfolding for `aggWorkforceUsage`. -/
theorem aggWorkforceUsage_def (tr : TeamRoute P M) (k : Fin P.numSkills) (τ : ℕ) :
    aggWorkforceUsage P M tr k τ =
      if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then P.req tr.profile k else 0 :=
  rfl

/-- Evaluation of `aggWorkforceUsage` inside `[tr.leaveTime, tr.returnTime]`. -/
theorem aggWorkforceUsage_of_mem {tr : TeamRoute P M} {τ : ℕ}
    (hlo : tr.leaveTime ≤ τ) (hhi : τ ≤ tr.returnTime) (k : Fin P.numSkills) :
    aggWorkforceUsage P M tr k τ = P.req tr.profile k := by
  simp [aggWorkforceUsage, hlo, hhi]

/-- Evaluation of `aggWorkforceUsage` outside `[tr.leaveTime, tr.returnTime]`. -/
theorem aggWorkforceUsage_of_not_mem {tr : TeamRoute P M} {τ : ℕ}
    (hnot : ¬ (tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime)) (k : Fin P.numSkills) :
    aggWorkforceUsage P M tr k τ = 0 := by
  simp [aggWorkforceUsage, hnot]

/-- A disaggregated team route $(r, q, s) \in \mathcal{R}^{\mathrm{D}}$ pairing a feasible team
route $(r, q) \in \mathcal{R}$ with an assignable skill composition $s \in \mathcal{S}_q$. -/
@[ext]
structure DisaggTeamRoute where
  /-- Underlying feasible team route $(r, q) \in \mathcal{R}$. -/
  teamRoute : TeamRoute P M
  /-- Skill composition $s \in \mathcal{S}_q$ specifying workers per exact skill level. -/
  skillComp : Fin P.numSkills → ℕ
  /-- Assignability of `skillComp` to `teamRoute.profile`. -/
  isAssignable : IsAssignableSkillComp (P.req teamRoute.profile) skillComp

/-- Disaggregated workforce requirement $\beta_{k,\tau}^{r,s}(\omega_\gamma) \in \{0, s_{q,k}\}$ of
disaggregated team route `dtr` for exact skill level `k` at time `τ`. -/
noncomputable def disaggWorkforceUsage (dtr : DisaggTeamRoute P M)
    (k : Fin P.numSkills) (τ : ℕ) : ℕ :=
  if dtr.teamRoute.leaveTime ≤ τ ∧ τ ≤ dtr.teamRoute.returnTime then dtr.skillComp k else 0

/-- Definitional unfolding for `disaggWorkforceUsage`. -/
theorem disaggWorkforceUsage_def (dtr : DisaggTeamRoute P M) (k : Fin P.numSkills) (τ : ℕ) :
    disaggWorkforceUsage P M dtr k τ =
      if dtr.teamRoute.leaveTime ≤ τ ∧ τ ≤ dtr.teamRoute.returnTime then dtr.skillComp k else 0 :=
  rfl

/-- Evaluation of `disaggWorkforceUsage` inside `[leaveTime, returnTime]`. -/
theorem disaggWorkforceUsage_of_mem {dtr : DisaggTeamRoute P M} {τ : ℕ}
    (hlo : dtr.teamRoute.leaveTime ≤ τ) (hhi : τ ≤ dtr.teamRoute.returnTime)
    (k : Fin P.numSkills) :
    disaggWorkforceUsage P M dtr k τ = dtr.skillComp k := by
  simp [disaggWorkforceUsage, hlo, hhi]

/-- Evaluation of `disaggWorkforceUsage` outside `[leaveTime, returnTime]`. -/
theorem disaggWorkforceUsage_of_not_mem {dtr : DisaggTeamRoute P M} {τ : ℕ}
    (hnot : ¬ (dtr.teamRoute.leaveTime ≤ τ ∧ τ ≤ dtr.teamRoute.returnTime))
    (k : Fin P.numSkills) :
    disaggWorkforceUsage P M dtr k τ = 0 := by
  simp [disaggWorkforceUsage, hnot]

/-- Key skill-aggregation inequality `\eqref{b_beta_inequality}`:
$b_{k,\tau}^{r,q}(\omega_\gamma) \le
\sum_{\kappa \ge k} \beta_{\kappa,\tau}^{r,s}(\omega_\gamma)$. -/
theorem aggWorkforceUsage_le_sum_disaggWorkforceUsage (dtr : DisaggTeamRoute P M)
    (k : Fin P.numSkills) (τ : ℕ) :
    aggWorkforceUsage P M dtr.teamRoute k τ ≤
      ∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
        disaggWorkforceUsage P M dtr l τ := by
  by_cases hmem : dtr.teamRoute.leaveTime ≤ τ ∧ τ ≤ dtr.teamRoute.returnTime
  · rw [aggWorkforceUsage_of_mem P M hmem.1 hmem.2]
    have hsum :
        (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
          disaggWorkforceUsage P M dtr l τ) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l), dtr.skillComp l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      exact disaggWorkforceUsage_of_mem P M hmem.1 hmem.2 l
    rw [hsum]
    exact dtr.isAssignable.2 k
  · rw [aggWorkforceUsage_of_not_mem P M hmem]
    exact Nat.zero_le _

end WorkforceUsage

/-! ### Finiteness of Feasible Team Routes -/

section RouteFiniteness

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

private def maxExtFinish : ℕ :=
  Finset.univ.sup P.extLatestFinish

private lemma extLatestFinish_le_maxExtFinish (i : Fin P.numTasks) :
    P.extLatestFinish i ≤ maxExtFinish P :=
  Finset.le_sup (f := P.extLatestFinish) (Finset.mem_univ i)

private lemma evalTaskSteps_minSupport_add_length (q : Fin P.numProfiles)
    (st : StochasticTravelModel.PathTimingState P) (tasks : List (Fin P.numTasks)) :
    st.dist.minSupport + tasks.length ≤ (M.evalTaskSteps q st tasks).2.dist.minSupport := by
  induction tasks generalizing st with
  | nil =>
    simp
  | cons i rest ih =>
    simp only [StochasticTravelModel.evalTaskSteps_cons, List.length_cons]
    let st' := M.stepTimingState q st i
    have hstep : st.dist.minSupport + 1 ≤ st'.dist.minSupport := by
      have hmem := st'.dist.minSupport_mem_support
      dsimp only [st'] at hmem
      rw [M.stepTimingState_def, FinDist.stepDist_eq_map_add, FinDist.support_map,
        FinDist.support_add, Finset.mem_image] at hmem
      obtain ⟨arr, harr, heq⟩ := hmem
      rw [Finset.mem_image₂] at harr
      obtain ⟨a, ha, t, _, rfl⟩ := harr
      have ha_ge : st.dist.minSupport ≤ a := st.dist.minSupport_le ha
      have hp : 1 ≤ P.procTime i q := P.procTime_pos i q
      dsimp only [st']
      rw [M.stepTimingState_def, FinDist.stepDist_eq_map_add, ← heq]
      omega
    have hrest := ih st'
    dsimp only [st'] at hstep hrest
    omega

private lemma evalTaskSteps_final_minSupport_le (q : Fin P.numProfiles)
    (st : StochasticTravelModel.PathTimingState P) (tasks : List (Fin P.numTasks))
    (hne : tasks ≠ [])
    (hext : ∀ rec ∈ (M.evalTaskSteps q st tasks).1, SatisfiesExtTimeWindow P rec.task rec.dist) :
    (M.evalTaskSteps q st tasks).2.dist.minSupport ≤ maxExtFinish P := by
  induction tasks generalizing st with
  | nil => exact absurd rfl hne
  | cons i rest ih =>
    cases rest with
    | nil =>
      simp only [StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil]
      have hrec : ⟨i, (M.stepTimingState q st i).dist, (M.stepTimingState q st i).qTime⟩ ∈
          (M.evalTaskSteps q st [i]).1 := by
        simp
      have hw := (satisfiesExtTimeWindow_iff_forall_support P i _).mp (hext _ hrec)
        _ (M.stepTimingState q st i).dist.minSupport_mem_support
      exact hw.trans (extLatestFinish_le_maxExtFinish P i)
    | cons j rest' =>
      simp only [StochasticTravelModel.evalTaskSteps_cons]
      refine ih (M.stepTimingState q st i) (by simp) fun rec hrec ↦ ?_
      apply hext
      rw [StochasticTravelModel.evalTaskSteps_cons, List.mem_cons]
      exact Or.inr hrec

private lemma teamRoute_leaveTime_add_length_le (tr : TeamRoute P M) :
    tr.leaveTime + tr.route.tasks.length ≤ maxExtFinish P := by
  have h1 := evalTaskSteps_minSupport_add_length P M tr.profile
    (StochasticTravelModel.initTimingState P tr.leaveTime) tr.route.tasks
  have h2 := evalTaskSteps_final_minSupport_le P M tr.profile
    (StochasticTravelModel.initTimingState P tr.leaveTime) tr.route.tasks
    tr.route.tasks_ne_nil
    (by simpa [StochasticTravelModel.routeStepRecords_def] using fun rec hrec ↦
      (tr.stepRecords_feasible rec hrec).2)
  rw [StochasticTravelModel.initTimingState_def, FinDist.minSupport_dirac] at h1
  exact h1.trans h2

noncomputable instance instFiniteTeamRoute : Finite (TeamRoute P M) := by
  let B := maxExtFinish P
  let embed : TeamRoute P M →
      (Fin B → Option (Fin P.numTasks)) × Fin P.numProfiles × Fin (B + 1) :=
    fun tr ↦
      (fun k ↦ tr.route.tasks[k.1]?, tr.profile,
        ⟨tr.leaveTime, Nat.lt_succ_of_le
          (by have := teamRoute_leaveTime_add_length_le P M tr; omega)⟩)
  refine Finite.of_injective embed fun tr₁ tr₂ heq ↦ ?_
  have htasks_fn : (fun k : Fin B ↦ tr₁.route.tasks[k.1]?) =
      (fun k : Fin B ↦ tr₂.route.tasks[k.1]?) :=
    congrArg Prod.fst heq
  have hprof : tr₁.profile = tr₂.profile := congrArg (fun x ↦ x.2.1) heq
  have hleave_fin :
      (⟨tr₁.leaveTime, Nat.lt_succ_of_le
        (by have := teamRoute_leaveTime_add_length_le P M tr₁; omega)⟩ : Fin (B + 1)) =
      ⟨tr₂.leaveTime, Nat.lt_succ_of_le
        (by have := teamRoute_leaveTime_add_length_le P M tr₂; omega)⟩ :=
    congrArg (fun x ↦ x.2.2) heq
  have hleave : tr₁.leaveTime = tr₂.leaveTime := congrArg Fin.val hleave_fin
  have hlen₁ : tr₁.route.tasks.length ≤ B := by
    have := teamRoute_leaveTime_add_length_le P M tr₁; omega
  have hlen₂ : tr₂.route.tasks.length ≤ B := by
    have := teamRoute_leaveTime_add_length_le P M tr₂; omega
  have htasks : tr₁.route.tasks = tr₂.route.tasks := by
    refine List.ext_getElem? fun n ↦ ?_
    by_cases hn : n < B
    · exact congrFun htasks_fn ⟨n, hn⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hroute : tr₁.route = tr₂.route := Route.ext htasks
  exact TeamRoute.ext hroute hprof hleave

noncomputable instance instFiniteDisaggTeamRoute : Finite (DisaggTeamRoute P M) := by
  let embed : DisaggTeamRoute P M →
      (tr : TeamRoute P M) × ↥(P.skillComps tr.profile) :=
    fun dtr ↦
      ⟨dtr.teamRoute, ⟨dtr.skillComp,
        (P.mem_skillComps_iff dtr.teamRoute.profile dtr.skillComp).mpr dtr.isAssignable⟩⟩
  refine Finite.of_injective embed fun d₁ d₂ heq ↦ ?_
  cases d₁ with
  | mk tr₁ s₁ hs₁ =>
    cases d₂ with
    | mk tr₂ s₂ hs₂ =>
      simp only [embed, Sigma.mk.inj_iff] at heq
      obtain ⟨rfl, hs_eq⟩ := heq
      have hs_val : s₁ = s₂ := congrArg Subtype.val (eq_of_heq hs_eq)
      subst hs_val
      rfl

end RouteFiniteness

/-! ### Aggregated and Disaggregated Master Problems (AMP / ARMP & DMP / DRMP) -/

section MasterFormulations

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Objective value $\sum_{(r,q) \in \mathcal{R}} \mathbb{E}(c^r) \lambda^r_q$ of an integer AMP
solution (`\eqref{model:obj_aggregated_mp}`). -/
noncomputable def ampObj (lam : TeamRoute P M →₀ ℕ) : ℝ :=
  lam.sum fun tr v ↦ expectedRouteCost P M tr.route tr.profile tr.leaveTime * (v : ℝ)

/-- Definitional unfolding for `ampObj`. -/
theorem ampObj_def (lam : TeamRoute P M →₀ ℕ) :
    ampObj P M lam =
      lam.sum fun tr v ↦ expectedRouteCost P M tr.route tr.profile tr.leaveTime * (v : ℝ) :=
  rfl

/-- Objective value $\sum_{(r,q) \in \mathcal{R}} \mathbb{E}(c^r) \lambda^r_q$ of a real-valued
AMP-LP / ARMP solution. -/
noncomputable def ampLPObj (lam : TeamRoute P M →₀ ℝ) : ℝ :=
  lam.sum fun tr v ↦ expectedRouteCost P M tr.route tr.profile tr.leaveTime * v

/-- Definitional unfolding for `ampLPObj`. -/
theorem ampLPObj_def (lam : TeamRoute P M →₀ ℝ) :
    ampLPObj P M lam =
      lam.sum fun tr v ↦ expectedRouteCost P M tr.route tr.profile tr.leaveTime * v :=
  rfl

/-- Feasibility of an integer solution $\lambda \in \mathbb{N}^{\mathcal{R}}$ for the
Aggregated Master Problem
(`\eqref{model:tasksdone_aggregated_mp}`–`\eqref{model:lambda_binary_aggregated_mp}`). -/
def IsFeasibleAMP (lam : TeamRoute P M →₀ ℕ) : Prop :=
  (∀ i : Fin P.numTasks,
    1 ≤ lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) ∧
  (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
    (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)

/-- Definitional unfolding for `IsFeasibleAMP`. -/
theorem isFeasibleAMP_def (lam : TeamRoute P M →₀ ℕ) :
    IsFeasibleAMP P M lam =
      ((∀ i : Fin P.numTasks,
        1 ≤ lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) ∧
      (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
        (lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) ≤ P.cumSupply k)) :=
  rfl

/-- Feasibility of a nonnegative continuous solution $\lambda \in \mathbb{R}_{\ge 0}^{\mathcal{R}}$
for the LP relaxation of AMP. -/
def IsFeasibleAMPLP (lam : TeamRoute P M →₀ ℝ) : Prop :=
  (∀ tr : TeamRoute P M, 0 ≤ lam tr) ∧
  (∀ i : Fin P.numTasks,
    1 ≤ lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) ∧
  (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
    (lam.sum fun tr v ↦ (aggWorkforceUsage P M tr k τ : ℝ) * v) ≤ (P.cumSupply k : ℝ))

/-- Definitional unfolding for `IsFeasibleAMPLP`. -/
theorem isFeasibleAMPLP_def (lam : TeamRoute P M →₀ ℝ) :
    IsFeasibleAMPLP P M lam =
      ((∀ tr : TeamRoute P M, 0 ≤ lam tr) ∧
      (∀ i : Fin P.numTasks,
        1 ≤ lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) ∧
      (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
        (lam.sum fun tr v ↦ (aggWorkforceUsage P M tr k τ : ℝ) * v) ≤ (P.cumSupply k : ℝ))) :=
  rfl

/-- Feasibility of a $[0, 1]$-bounded AMP-LP solution ($\lambda^r_q \in [0, 1]$ as in Remark 1). -/
def IsFeasibleUnitAMPLP (lam : TeamRoute P M →₀ ℝ) : Prop :=
  IsFeasibleAMPLP P M lam ∧ ∀ tr : TeamRoute P M, lam tr ≤ 1

/-- Definitional unfolding for `IsFeasibleUnitAMPLP`. -/
theorem isFeasibleUnitAMPLP_def (lam : TeamRoute P M →₀ ℝ) :
    IsFeasibleUnitAMPLP P M lam = (IsFeasibleAMPLP P M lam ∧ ∀ tr : TeamRoute P M, lam tr ≤ 1) :=
  rfl

/-- Feasibility of a solution to the Aggregated Restricted Master Problem (ARMP) over a finite
column pool `pool : Finset (TeamRoute P M)`. -/
def IsFeasibleARMP (pool : Finset (TeamRoute P M)) (lam : TeamRoute P M →₀ ℝ) : Prop :=
  (∀ tr : TeamRoute P M, tr ∉ pool → lam tr = 0) ∧ IsFeasibleAMPLP P M lam

/-- Definitional unfolding for `IsFeasibleARMP`. -/
theorem isFeasibleARMP_def (pool : Finset (TeamRoute P M)) (lam : TeamRoute P M →₀ ℝ) :
    IsFeasibleARMP P M pool lam =
      ((∀ tr : TeamRoute P M, tr ∉ pool → lam tr = 0) ∧ IsFeasibleAMPLP P M lam) :=
  rfl

/-- Optimality of an integer AMP solution `lam`. -/
def IsOptimalAMP (lam : TeamRoute P M →₀ ℕ) : Prop :=
  IsFeasibleAMP P M lam ∧ ∀ lam' : TeamRoute P M →₀ ℕ, IsFeasibleAMP P M lam' →
    ampObj P M lam ≤ ampObj P M lam'

/-- Definitional unfolding for `IsOptimalAMP`. -/
theorem isOptimalAMP_def (lam : TeamRoute P M →₀ ℕ) :
    IsOptimalAMP P M lam =
      (IsFeasibleAMP P M lam ∧ ∀ lam' : TeamRoute P M →₀ ℕ, IsFeasibleAMP P M lam' →
        ampObj P M lam ≤ ampObj P M lam') :=
  rfl

/-- Objective value $\sum_{(r,q,s) \in \mathcal{R}^{\mathrm{D}}} \mathbb{E}(c^r) \lambda^r_{q,s}$
of an integer DMP solution (`\eqref{model:obj_disaggregated_mp}`). -/
noncomputable def dmpObj (lam : DisaggTeamRoute P M →₀ ℕ) : ℝ :=
  lam.sum fun dtr v ↦
    expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile dtr.teamRoute.leaveTime *
      (v : ℝ)

/-- Definitional unfolding for `dmpObj`. -/
theorem dmpObj_def (lam : DisaggTeamRoute P M →₀ ℕ) :
    dmpObj P M lam =
      lam.sum fun dtr v ↦
        expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile dtr.teamRoute.leaveTime *
          (v : ℝ) :=
  rfl

/-- Objective value of a real-valued DMP-LP / DRMP solution. -/
noncomputable def dmpLPObj (lam : DisaggTeamRoute P M →₀ ℝ) : ℝ :=
  lam.sum fun dtr v ↦
    expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile dtr.teamRoute.leaveTime * v

/-- Definitional unfolding for `dmpLPObj`. -/
theorem dmpLPObj_def (lam : DisaggTeamRoute P M →₀ ℝ) :
    dmpLPObj P M lam =
      lam.sum fun dtr v ↦
        expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile dtr.teamRoute.leaveTime *
          v :=
  rfl

/-- Feasibility of an integer solution $\lambda \in \mathbb{N}^{\mathcal{R}^{\mathrm{D}}}$ for
the Disaggregated Master Problem
(`\eqref{model:tasksdone_disaggregated_mp}`–`\eqref{model:lambda_binary_disaggregated_mp}`). -/
def IsFeasibleDMP (lam : DisaggTeamRoute P M →₀ ℕ) : Prop :=
  (∀ i : Fin P.numTasks,
    1 ≤ lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0) ∧
  (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
    (lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr k τ * v) ≤ P.supply k)

/-- Definitional unfolding for `IsFeasibleDMP`. -/
theorem isFeasibleDMP_def (lam : DisaggTeamRoute P M →₀ ℕ) :
    IsFeasibleDMP P M lam =
      ((∀ i : Fin P.numTasks,
        1 ≤ lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0) ∧
      (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
        (lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr k τ * v) ≤ P.supply k)) :=
  rfl

/-- Feasibility of a nonnegative continuous solution for the LP relaxation of DMP. -/
def IsFeasibleDMPLP (lam : DisaggTeamRoute P M →₀ ℝ) : Prop :=
  (∀ dtr : DisaggTeamRoute P M, 0 ≤ lam dtr) ∧
  (∀ i : Fin P.numTasks,
    1 ≤ lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0) ∧
  (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
    (lam.sum fun dtr v ↦ (disaggWorkforceUsage P M dtr k τ : ℝ) * v) ≤ (P.supply k : ℝ))

/-- Definitional unfolding for `IsFeasibleDMPLP`. -/
theorem isFeasibleDMPLP_def (lam : DisaggTeamRoute P M →₀ ℝ) :
    IsFeasibleDMPLP P M lam =
      ((∀ dtr : DisaggTeamRoute P M, 0 ≤ lam dtr) ∧
      (∀ i : Fin P.numTasks,
        1 ≤ lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0) ∧
      (∀ k : Fin P.numSkills, ∀ τ ∈ P.horizon,
        (lam.sum fun dtr v ↦ (disaggWorkforceUsage P M dtr k τ : ℝ) * v) ≤ (P.supply k : ℝ))) :=
  rfl

/-- Feasibility of a $[0, 1]$-bounded DMP-LP solution
($\lambda^r_{q,s} \in [0, 1]$ as in Remark 1). -/
def IsFeasibleUnitDMPLP (lam : DisaggTeamRoute P M →₀ ℝ) : Prop :=
  IsFeasibleDMPLP P M lam ∧ ∀ dtr : DisaggTeamRoute P M, lam dtr ≤ 1

/-- Definitional unfolding for `IsFeasibleUnitDMPLP`. -/
theorem isFeasibleUnitDMPLP_def (lam : DisaggTeamRoute P M →₀ ℝ) :
    IsFeasibleUnitDMPLP P M lam =
      (IsFeasibleDMPLP P M lam ∧ ∀ dtr : DisaggTeamRoute P M, lam dtr ≤ 1) :=
  rfl

/-- Feasibility of a solution to the Disaggregated Restricted Master Problem (DRMP) over a finite
column pool `pool : Finset (DisaggTeamRoute P M)`. -/
def IsFeasibleDRMP (pool : Finset (DisaggTeamRoute P M))
    (lam : DisaggTeamRoute P M →₀ ℝ) : Prop :=
  (∀ dtr : DisaggTeamRoute P M, dtr ∉ pool → lam dtr = 0) ∧ IsFeasibleDMPLP P M lam

/-- Definitional unfolding for `IsFeasibleDRMP`. -/
theorem isFeasibleDRMP_def (pool : Finset (DisaggTeamRoute P M))
    (lam : DisaggTeamRoute P M →₀ ℝ) :
    IsFeasibleDRMP P M pool lam =
      ((∀ dtr : DisaggTeamRoute P M, dtr ∉ pool → lam dtr = 0) ∧ IsFeasibleDMPLP P M lam) :=
  rfl

/-- Optimality of an integer DMP solution `lam`. -/
def IsOptimalDMP (lam : DisaggTeamRoute P M →₀ ℕ) : Prop :=
  IsFeasibleDMP P M lam ∧ ∀ lam' : DisaggTeamRoute P M →₀ ℕ, IsFeasibleDMP P M lam' →
    dmpObj P M lam ≤ dmpObj P M lam'

/-- Definitional unfolding for `IsOptimalDMP`. -/
theorem isOptimalDMP_def (lam : DisaggTeamRoute P M →₀ ℕ) :
    IsOptimalDMP P M lam =
      (IsFeasibleDMP P M lam ∧ ∀ lam' : DisaggTeamRoute P M →₀ ℕ, IsFeasibleDMP P M lam' →
        dmpObj P M lam ≤ dmpObj P M lam') :=
  rfl

/-- Dual variables $(\mu, \delta)$ associated with the task covering constraints ($\mu_i \ge 0$)
and workforce capacity constraints ($\delta_{k,\tau} \le 0$). -/
@[ext]
structure DualSolution (P : TaskRoutingProblem) where
  /-- Dual variables $\mu_i \ge 0$ for task covering constraints. -/
  mu : Fin P.numTasks → ℝ
  /-- Dual variables $\delta_{k,\tau} \le 0$ for workforce capacity constraints. -/
  delta : Fin P.numSkills → ℕ → ℝ
  /-- Nonnegativity $\mu_i \ge 0$. -/
  mu_nonneg : ∀ i : Fin P.numTasks, 0 ≤ mu i
  /-- Nonpositivity $\delta_{k,\tau} \le 0$. -/
  delta_nonpos : ∀ (k : Fin P.numSkills) (τ : ℕ), delta k τ ≤ 0

/-- Column reduced cost in the AMP / ARMP (`\eqref{reduced_cost_formula_amp}`):
$\mathbb{E}(c^r) - \sum_{i \in \mathcal{I}^r} \mu_i - \sum_{k \in \mathcal{K}} \sum_{\tau =
\mathrm{tl}^{r,q}}^{\mathrm{tr}^{r,q}} \delta_{k,\tau} b_{k,\tau}^{r,q}(\omega_\gamma)$. -/
noncomputable def ampReducedCost (dual : DualSolution P) (tr : TeamRoute P M) : ℝ :=
  expectedRouteCost P M tr.route tr.profile tr.leaveTime -
    (∑ i ∈ tr.route.taskSet, dual.mu i) -
    ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
      dual.delta k τ * (aggWorkforceUsage P M tr k τ : ℝ)

/-- Definitional unfolding for `ampReducedCost`. -/
theorem ampReducedCost_def (dual : DualSolution P) (tr : TeamRoute P M) :
    ampReducedCost P M dual tr =
      expectedRouteCost P M tr.route tr.profile tr.leaveTime -
        (∑ i ∈ tr.route.taskSet, dual.mu i) -
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc tr.leaveTime tr.returnTime,
          dual.delta k τ * (aggWorkforceUsage P M tr k τ : ℝ) :=
  rfl

/-- Column reduced cost in the DMP / DRMP:
$\mathbb{E}(c^r) - \sum_{i \in \mathcal{I}^r} \mu_i - \sum_{k \in \mathcal{K}} \sum_{\tau =
\mathrm{tl}^{r,q}}^{\mathrm{tr}^{r,q}} \delta_{k,\tau} \beta_{k,\tau}^{r,s}(\omega_\gamma)$. -/
noncomputable def dmpReducedCost (dual : DualSolution P) (dtr : DisaggTeamRoute P M) : ℝ :=
  expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile dtr.teamRoute.leaveTime -
    (∑ i ∈ dtr.teamRoute.route.taskSet, dual.mu i) -
    ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc dtr.teamRoute.leaveTime dtr.teamRoute.returnTime,
      dual.delta k τ * (disaggWorkforceUsage P M dtr k τ : ℝ)

/-- Definitional unfolding for `dmpReducedCost`. -/
theorem dmpReducedCost_def (dual : DualSolution P) (dtr : DisaggTeamRoute P M) :
    dmpReducedCost P M dual dtr =
      expectedRouteCost P M dtr.teamRoute.route dtr.teamRoute.profile dtr.teamRoute.leaveTime -
        (∑ i ∈ dtr.teamRoute.route.taskSet, dual.mu i) -
        ∑ k : Fin P.numSkills, ∑ τ ∈ Finset.Icc dtr.teamRoute.leaveTime dtr.teamRoute.returnTime,
          dual.delta k τ * (disaggWorkforceUsage P M dtr k τ : ℝ) :=
  rfl

/-- For an elementary route ($r$ visiting each task at most once), summing $\mu_i$ over
`r.taskSet` agrees with summing $\mu_i$ over the sequence `r.tasks`. -/
theorem sum_mu_taskSet_eq_list_of_isElementary (dual : DualSolution P) {r : Route P.numTasks}
    (helem : r.IsElementary) :
    (∑ i ∈ r.taskSet, dual.mu i) = (r.tasks.map dual.mu).sum := by
  have haux : ∀ (l : List (Fin P.numTasks)), l.Nodup →
      ∀ (s : Finset (Fin P.numTasks)), (∀ x, x ∈ s ↔ x ∈ l) →
        (∑ i ∈ s, dual.mu i) = (l.map dual.mu).sum := by
    intro l
    induction l with
    | nil =>
      intro _ s hs
      have hemp : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
        simpa using (hs x).mp hx
      subst hemp
      simp
    | cons hd tl ih =>
      intro hnodup s hs
      rw [List.nodup_cons] at hnodup
      have hhd_mem : hd ∈ s := (hs hd).mpr (List.mem_cons_self ..)
      have hs_eq : s = insert hd (s.erase hd) := (Finset.insert_erase hhd_mem).symm
      rw [hs_eq, Finset.sum_insert (Finset.notMem_erase hd s), List.map_cons, List.sum_cons]
      congr 1
      refine ih hnodup.2 (s.erase hd) fun x ↦ ?_
      rw [Finset.mem_erase, hs x, List.mem_cons]
      constructor
      · rintro ⟨hne, hmem⟩
        exact hmem.resolve_left hne
      · intro hmem
        exact ⟨fun h ↦ hnodup.1 (h ▸ hmem), Or.inr hmem⟩
  exact haux r.tasks ((r.isElementary_def).mp helem) r.taskSet (Route.mem_taskSet_iff r)

/-- Any feasible `TeamRoute` has elementary task set, so its dual sum matches the task list. -/
theorem sum_mu_taskSet_eq_list_of_teamRoute (dual : DualSolution P) (tr : TeamRoute P M) :
    (∑ i ∈ tr.route.taskSet, dual.mu i) = (tr.route.tasks.map dual.mu).sum :=
  sum_mu_taskSet_eq_list_of_isElementary P dual tr.isElementary

end MasterFormulations

/-! ### Existence of Optimal Binary Solutions (Appendix B) -/

section BinaryOptimalExistence

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

private noncomputable def clampNatToBinary {α : Type*} (lam : α →₀ ℕ) : α →₀ ℕ :=
  lam.mapRange (fun v ↦ min v 1) (by simp)

private lemma clampNatToBinary_apply {α : Type*} (lam : α →₀ ℕ) (a : α) :
    clampNatToBinary lam a = min (lam a) 1 :=
  Finsupp.mapRange_apply

private lemma clampNatToBinary_le_one {α : Type*} (lam : α →₀ ℕ) (a : α) :
    clampNatToBinary lam a ≤ 1 := by
  rw [clampNatToBinary_apply]
  exact Nat.min_le_right _ _

private lemma clampNatToBinary_le {α : Type*} (lam : α →₀ ℕ) (a : α) :
    clampNatToBinary lam a ≤ lam a := by
  rw [clampNatToBinary_apply]
  exact Nat.min_le_left _ _

private lemma clampNatToBinary_isFeasibleAMP {lam : TeamRoute P M →₀ ℕ}
    (hfeas : IsFeasibleAMP P M lam) :
    IsFeasibleAMP P M (clampNatToBinary lam) := by
  classical
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  rcases hfeas with ⟨hcov, hwork⟩
  refine ⟨fun i ↦ ?_, fun k τ hτ ↦ ?_⟩
  · have hpos : 0 < lam.sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0 :=
      lt_of_lt_of_le Nat.zero_lt_one (hcov i)
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)] at hpos
    have hex : ∃ tr : TeamRoute P M, 0 < if i ∈ tr.route.taskSet then lam tr else 0 := by
      by_contra hnot
      push Not at hnot
      have hsum0 : (∑ tr : TeamRoute P M, if i ∈ tr.route.taskSet then lam tr else 0) = 0 :=
        Finset.sum_eq_zero fun tr _ ↦ Nat.eq_zero_of_le_zero (hnot tr)
      omega
    obtain ⟨tr, htr_pos⟩ := hex
    split_ifs at htr_pos with hi
    · rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
      have hmin_eq : min (lam tr) 1 = 1 := by omega
      have hterm : (if i ∈ tr.route.taskSet then clampNatToBinary lam tr else 0) = 1 := by
        simp [clampNatToBinary_apply, hi, hmin_eq]
      exact hterm ▸ Finset.single_le_sum
        (f := fun tr : TeamRoute P M ↦ if i ∈ tr.route.taskSet then clampNatToBinary lam tr else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ tr)
    · omega
  · refine le_trans ?_ (hwork k τ hτ)
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
      Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
    exact Finset.sum_le_sum fun tr _ ↦
      Nat.mul_le_mul_left _ (clampNatToBinary_le lam tr)

private lemma clampNatToBinary_ampObj_le (lam : TeamRoute P M →₀ ℕ) :
    ampObj P M (clampNatToBinary lam) ≤ ampObj P M lam := by
  classical
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  rw [ampObj_def, ampObj_def,
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
  refine Finset.sum_le_sum fun tr _ ↦ ?_
  have hcost := expectedRouteCost_nonneg P M tr.route tr.profile tr.leaveTime
    tr.profile_mem_routeProfiles
  have hle : ((clampNatToBinary lam tr : ℕ) : ℝ) ≤ ((lam tr : ℕ) : ℝ) := by
    exact_mod_cast clampNatToBinary_le lam tr
  exact mul_le_mul_of_nonneg_left hle hcost

private lemma clampNatToBinary_isFeasibleDMP {lam : DisaggTeamRoute P M →₀ ℕ}
    (hfeas : IsFeasibleDMP P M lam) :
    IsFeasibleDMP P M (clampNatToBinary lam) := by
  classical
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  rcases hfeas with ⟨hcov, hwork⟩
  refine ⟨fun i ↦ ?_, fun k τ hτ ↦ ?_⟩
  · have hpos : 0 < lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0 :=
      lt_of_lt_of_le Nat.zero_lt_one (hcov i)
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)] at hpos
    have hex : ∃ dtr : DisaggTeamRoute P M,
        0 < if i ∈ dtr.teamRoute.route.taskSet then lam dtr else 0 := by
      by_contra hnot
      push Not at hnot
      have hsum0 :
          (∑ dtr : DisaggTeamRoute P M, if i ∈ dtr.teamRoute.route.taskSet then lam dtr else 0) =
            0 :=
        Finset.sum_eq_zero fun dtr _ ↦ Nat.eq_zero_of_le_zero (hnot dtr)
      omega
    obtain ⟨dtr, hdtr_pos⟩ := hex
    split_ifs at hdtr_pos with hi
    · rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
      have hmin_eq : min (lam dtr) 1 = 1 := by omega
      have hterm :
          (if i ∈ dtr.teamRoute.route.taskSet then clampNatToBinary lam dtr else 0) = 1 := by
        simp [clampNatToBinary_apply, hi, hmin_eq]
      exact hterm ▸ Finset.single_le_sum
        (f := fun dtr : DisaggTeamRoute P M ↦
          if i ∈ dtr.teamRoute.route.taskSet then clampNatToBinary lam dtr else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ dtr)
    · omega
  · refine le_trans ?_ (hwork k τ hτ)
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
      Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
    exact Finset.sum_le_sum fun dtr _ ↦
      Nat.mul_le_mul_left _ (clampNatToBinary_le lam dtr)

private lemma clampNatToBinary_dmpObj_le (lam : DisaggTeamRoute P M →₀ ℕ) :
    dmpObj P M (clampNatToBinary lam) ≤ dmpObj P M lam := by
  classical
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  rw [dmpObj_def, dmpObj_def,
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
  refine Finset.sum_le_sum fun dtr _ ↦ ?_
  have hcost := expectedRouteCost_nonneg P M dtr.teamRoute.route dtr.teamRoute.profile
    dtr.teamRoute.leaveTime dtr.teamRoute.profile_mem_routeProfiles
  have hle : ((clampNatToBinary lam dtr : ℕ) : ℝ) ≤ ((lam dtr : ℕ) : ℝ) := by
    exact_mod_cast clampNatToBinary_le lam dtr
  exact mul_le_mul_of_nonneg_left hle hcost

private noncomputable def finsuppOfBoundedFn {α : Type*} [Fintype α]
    (f : α → Fin 2) : α →₀ ℕ :=
  Finsupp.onFinset Finset.univ (fun a ↦ (f a).val) (fun _ _ ↦ Finset.mem_univ _)

private lemma finsuppOfBoundedFn_apply {α : Type*} [Fintype α]
    (f : α → Fin 2) (a : α) :
    finsuppOfBoundedFn f a = (f a).val :=
  Finsupp.onFinset_apply

private lemma finsuppOfBoundedFn_clamp {α : Type*} [Fintype α]
    (lam : α →₀ ℕ) :
    finsuppOfBoundedFn (fun a ↦ ⟨clampNatToBinary lam a, Nat.lt_succ_of_le
      (clampNatToBinary_le_one lam a)⟩) = clampNatToBinary lam := by
  ext a
  rw [finsuppOfBoundedFn_apply]

/-- Appendix B Theorem 1: for any feasible instance of
the AMP, there exists an optimal solution $(\bar{\lambda}^r_q)_{(r,q)\in\mathcal{R}}$ with
$\bar{\lambda}^r_q \in \{0, 1\}$ for all $(r, q) \in \mathcal{R}$. -/
theorem exists_binary_optimal_amp (hfeas : ∃ lam : TeamRoute P M →₀ ℕ, IsFeasibleAMP P M lam) :
    ∃ lam_opt : TeamRoute P M →₀ ℕ,
      IsOptimalAMP P M lam_opt ∧ ∀ tr : TeamRoute P M, lam_opt tr ≤ 1 := by
  classical
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  obtain ⟨lam₀, hlam₀⟩ := hfeas
  let candSet : Finset (TeamRoute P M → Fin 2) :=
    Finset.univ.filter (fun f ↦ IsFeasibleAMP P M (finsuppOfBoundedFn f))
  let f₀ : TeamRoute P M → Fin 2 :=
    fun tr ↦ ⟨clampNatToBinary lam₀ tr, Nat.lt_succ_of_le (clampNatToBinary_le_one lam₀ tr)⟩
  have hf₀_mem : f₀ ∈ candSet := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [finsuppOfBoundedFn_clamp]
    exact clampNatToBinary_isFeasibleAMP P M hlam₀
  obtain ⟨f_opt, hf_opt_mem, hf_opt_min⟩ :=
    Finset.exists_min_image candSet (fun f ↦ ampObj P M (finsuppOfBoundedFn f)) ⟨f₀, hf₀_mem⟩
  rw [Finset.mem_filter] at hf_opt_mem
  refine ⟨finsuppOfBoundedFn f_opt, ⟨hf_opt_mem.2, fun lam' hlam' ↦ ?_⟩, fun tr ↦ ?_⟩
  · let f' : TeamRoute P M → Fin 2 :=
      fun tr ↦ ⟨clampNatToBinary lam' tr, Nat.lt_succ_of_le (clampNatToBinary_le_one lam' tr)⟩
    have hf'_mem : f' ∈ candSet := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [finsuppOfBoundedFn_clamp]
      exact clampNatToBinary_isFeasibleAMP P M hlam'
    have h1 := hf_opt_min f' hf'_mem
    rw [finsuppOfBoundedFn_clamp] at h1
    exact h1.trans (clampNatToBinary_ampObj_le P M lam')
  · rw [finsuppOfBoundedFn_apply]
    exact Nat.lt_succ_iff.mp (f_opt tr).2

/-- Appendix B Corollary 1: for any feasible instance of the DMP, there exists an optimal solution
$(\bar{\lambda}^r_{q,s})_{(r,q,s)\in\mathcal{R}^{\mathrm{D}}}$ with
$\bar{\lambda}^r_{q,s} \in \{0, 1\}$ for all $(r, q, s) \in \mathcal{R}^{\mathrm{D}}$. -/
theorem exists_binary_optimal_dmp
    (hfeas : ∃ lam : DisaggTeamRoute P M →₀ ℕ, IsFeasibleDMP P M lam) :
    ∃ lam_opt : DisaggTeamRoute P M →₀ ℕ,
      IsOptimalDMP P M lam_opt ∧ ∀ dtr : DisaggTeamRoute P M, lam_opt dtr ≤ 1 := by
  classical
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  obtain ⟨lam₀, hlam₀⟩ := hfeas
  let candSet : Finset (DisaggTeamRoute P M → Fin 2) :=
    Finset.univ.filter (fun f ↦ IsFeasibleDMP P M (finsuppOfBoundedFn f))
  let f₀ : DisaggTeamRoute P M → Fin 2 :=
    fun dtr ↦ ⟨clampNatToBinary lam₀ dtr, Nat.lt_succ_of_le (clampNatToBinary_le_one lam₀ dtr)⟩
  have hf₀_mem : f₀ ∈ candSet := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [finsuppOfBoundedFn_clamp]
    exact clampNatToBinary_isFeasibleDMP P M hlam₀
  obtain ⟨f_opt, hf_opt_mem, hf_opt_min⟩ :=
    Finset.exists_min_image candSet (fun f ↦ dmpObj P M (finsuppOfBoundedFn f)) ⟨f₀, hf₀_mem⟩
  rw [Finset.mem_filter] at hf_opt_mem
  refine ⟨finsuppOfBoundedFn f_opt, ⟨hf_opt_mem.2, fun lam' hlam' ↦ ?_⟩, fun dtr ↦ ?_⟩
  · let f' : DisaggTeamRoute P M → Fin 2 :=
      fun dtr ↦ ⟨clampNatToBinary lam' dtr, Nat.lt_succ_of_le (clampNatToBinary_le_one lam' dtr)⟩
    have hf'_mem : f' ∈ candSet := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [finsuppOfBoundedFn_clamp]
      exact clampNatToBinary_isFeasibleDMP P M hlam'
    have h1 := hf_opt_min f' hf'_mem
    rw [finsuppOfBoundedFn_clamp] at h1
    exact h1.trans (clampNatToBinary_dmpObj_le P M lam')
  · rw [finsuppOfBoundedFn_apply]
    exact Nat.lt_succ_iff.mp (f_opt dtr).2

end BinaryOptimalExistence

end Papers.arxiv_2405_20912
