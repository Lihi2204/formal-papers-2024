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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pricing Graph Arc Removal and Counterexamples (Section 5.1)

Formalization of the arc-removal graph-reduction rule from Section 5.1 (Eq. (15)) of Hagn, Kolisch,
Dall'Olio, and Weltge (`arXiv:2405.20912v6`):

- Repaired route-splitting theorem: if direct arrival is clamped at `ES_j` across all bins and a
  depot round-trip with `+ 1` strict interval separation is clamped at `ES_j` using worst-case
  `(d, j)` travel time `t_{d,j}^{b₂}(\omega_{\max})` across all bin pairs `(b₁, b₂)`, any
  feasible team route traversing `(i, j)` splits into two feasible non-overlapping team routes of
  equal combined expected cost and at most the same workforce occupation at every time step.
- Counterexamples to literal Eq. (15) showing why (1) $\omega_{\max}$ is required on `(d, j)` when
  $\gamma < 1$, and (2) strict `+ 1` non-overlap is required even when $\gamma = \alpha = 1$ and
  travel times are deterministic.

## Main declarations

- `Papers.arxiv_2405_20912.splitTeamRoute_feasible_and_eq_cost_of_arcRemoval`: repaired
  route-splitting theorem under arc removal.
- `Papers.arxiv_2405_20912.arcRemoval_literal_counterexample`: counterexamples to literal Eq. (15).

## Source correspondence

- `sections/solution_approach.tex` (Section 5.1, Eq. (15), `arXiv:2405.20912v6`).

## Formalization notes

- Section 5.1 (Eq. (15)): using `\omega_\gamma` instead of `\omega_{\max}` on `(d, j)`, identical
  bins `k`, and non-strict inequality without `+ 1` or direct `(i, j)` dominance fails to
  guarantee a feasible non-overlapping equal-cost split (see `arcRemoval_literal_counterexample`
  and `Papers/arxiv_2405_20912/README.md`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Repaired Arc Removal (Section 5.1, Eq. (15)) -/

section ArcRemoval

variable (P : TaskRoutingProblem)

private lemma evalTaskSteps_cost_append (M : StochasticTravelModel P)
    (q : Fin P.numProfiles) (st : StochasticTravelModel.PathTimingState P)
    (tasks₁ tasks₂ : List (Fin P.numTasks)) :
    ((M.evalTaskSteps q st (tasks₁ ++ tasks₂)).1.map
        (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum =
      ((M.evalTaskSteps q st tasks₁).1.map
          (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum +
        ((M.evalTaskSteps q (M.evalTaskSteps q st tasks₁).2 tasks₂).1.map
          (fun rec ↦ taskExpectedCost P rec.task rec.dist)).sum := by
  rw [M.evalTaskSteps_append, List.map_append, List.sum_append]

/-- Repaired route-splitting theorem for arc removal (Section 5.1, Eq. (15)):
if a feasible team route `tr` visits `tasks₁ ++ tasks₂` (`i` last in `tasks₁`, `j` first in
`tasks₂`), and if (1) direct arrival satisfies `LF_i^e + t_{i,j}^b(\omega_{\max}) \le \mathrm{ES}_j`
and (2) round-trip via depot with a 1-step separation satisfies
`LF_i^e + t_{i,d}^{b_1}(\omega_\gamma) + 1 + t_{d,j}^{b_2}(\omega_{\max}) \le \mathrm{ES}_j`
for all time bins `b_1, b_2`, then splitting `tr` at `(i, j)` with `tl₂ := tr₁.returnTime + 1`
yields two feasible non-overlapping team routes `tr₁, tr₂` whose occupation intervals lie inside
`[tr.leaveTime, tr.returnTime]`, whose combined expected cost equals `expectedRouteCost tr`, and
whose combined workforce occupation never exceeds `tr`'s at any time `τ`. -/
theorem splitTeamRoute_feasible_and_eq_cost_of_arcRemoval (M : StochasticTravelModel P)
    (tr : TeamRoute P M) (tasks₁ tasks₂ : List (Fin P.numTasks))
    (hne₁ : tasks₁ ≠ []) (hne₂ : tasks₂ ≠ [])
    (hsplit_tasks : tr.route.tasks = tasks₁ ++ tasks₂)
    (hdir : ∀ b : Fin P.numBins,
      P.extLatestFinish (tasks₁.getLast hne₁) +
        M.worstCaseTravelTime b (some (tasks₁.getLast hne₁)) (some (tasks₂.head hne₂)) ≤
        P.earliestStart (tasks₂.head hne₂))
    (hsplit : ∀ b₁ b₂ : Fin P.numBins,
      P.extLatestFinish (tasks₁.getLast hne₁) +
        M.quantileTravelTime b₁ (some (tasks₁.getLast hne₁)) none + 1 +
        M.worstCaseTravelTime b₂ none (some (tasks₂.head hne₂)) ≤
        P.earliestStart (tasks₂.head hne₂)) :
    let r₁ : Route P.numTasks := ⟨tasks₁, hne₁⟩
    let r₂ : Route P.numTasks := ⟨tasks₂, hne₂⟩
    let tl₁ := tr.leaveTime
    let tr₁_ret := M.routeReturnTime r₁ tr.profile tl₁
    let tl₂ := tr₁_ret + 1
    ∃ (h₁ : IsFeasibleTeamRoute P M r₁ tr.profile tl₁)
      (h₂ : IsFeasibleTeamRoute P M r₂ tr.profile tl₂),
      let tr₁ : TeamRoute P M := ⟨r₁, tr.profile, tl₁, h₁⟩
      let tr₂ : TeamRoute P M := ⟨r₂, tr.profile, tl₂, h₂⟩
      tr₁.returnTime < tr₂.leaveTime ∧
      tr₂.returnTime = tr.returnTime ∧
      Disjoint (Finset.Icc tr₁.leaveTime tr₁.returnTime)
        (Finset.Icc tr₂.leaveTime tr₂.returnTime) ∧
      expectedRouteCost P M tr₁.route tr₁.profile tr₁.leaveTime +
          expectedRouteCost P M tr₂.route tr₂.profile tr₂.leaveTime =
        expectedRouteCost P M tr.route tr.profile tr.leaveTime ∧
      ∀ (k : Fin P.numSkills) (τ : ℕ),
        aggWorkforceUsage P M tr₁ k τ + aggWorkforceUsage P M tr₂ k τ ≤
          aggWorkforceUsage P M tr k τ := by
  intro r₁ r₂ tl₁ tr₁_ret tl₂
  let st₀ := StochasticTravelModel.initTimingState P tl₁
  let res₁ := M.evalTaskSteps tr.profile st₀ tasks₁
  have hres_app :
      M.evalTaskSteps tr.profile st₀ (tasks₁ ++ tasks₂) =
        let res₂ := M.evalTaskSteps tr.profile res₁.2 tasks₂
        (res₁.1 ++ res₂.1, res₂.2) :=
    M.evalTaskSteps_append tr.profile st₀ tasks₁ tasks₂
  have helem : tr.route.tasks.Nodup := (tr.route.isElementary_def).mp tr.isElementary
  rw [hsplit_tasks, List.nodup_append] at helem
  have hprof := tr.profile_mem_routeProfiles
  rw [TaskRoutingProblem.mem_routeProfiles_iff] at hprof
  have hprof₁ : tr.profile ∈ P.routeProfiles r₁ := by
    rw [TaskRoutingProblem.mem_routeProfiles_iff]
    intro u hu
    apply hprof u
    rw [Route.mem_taskSet_iff, hsplit_tasks, List.mem_append]
    exact Or.inl ((r₁.mem_taskSet_iff u).mp hu)
  have hprof₂ : tr.profile ∈ P.routeProfiles r₂ := by
    rw [TaskRoutingProblem.mem_routeProfiles_iff]
    intro u hu
    apply hprof u
    rw [Route.mem_taskSet_iff, hsplit_tasks, List.mem_append]
    exact Or.inr ((r₂.mem_taskSet_iff u).mp hu)
  have hrecs := tr.stepRecords_feasible
  rw [StochasticTravelModel.routeStepRecords_def, hsplit_tasks] at hrecs
  change ∀ rec ∈ (M.evalTaskSteps tr.profile st₀ (tasks₁ ++ tasks₂)).1, _ at hrecs
  rw [hres_app] at hrecs
  dsimp only at hrecs
  have hrecs₁ : ∀ rec ∈ M.routeStepRecords r₁ tr.profile tl₁,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := by
    intro rec hrec
    rw [StochasticTravelModel.routeStepRecords_def] at hrec
    exact hrecs rec (List.mem_append_left _ hrec)
  have hst0_le : st₀.qTime ≤ st₀.dist.maxSupport := by
    simp [st₀, StochasticTravelModel.initTimingState_def]
  have hres₁_qmax : res₁.2.qTime ≤ res₁.2.dist.maxSupport :=
    (M.evalTaskSteps_qTime_le_maxSupport tr.profile hst0_le tasks₁).1
  have hlast_eq : ∀ (l : List (Fin P.numTasks)) (hl : l ≠ [])
      (st : StochasticTravelModel.PathTimingState P),
      (M.evalTaskSteps tr.profile st l).2.loc = some (l.getLast hl) ∧
      ∃ rec ∈ (M.evalTaskSteps tr.profile st l).1,
        rec.task = l.getLast hl ∧
        rec.dist = (M.evalTaskSteps tr.profile st l).2.dist ∧
        rec.qTime = (M.evalTaskSteps tr.profile st l).2.qTime := by
    intro l
    induction l with
    | nil => intro hl _; exact absurd rfl hl
    | cons a t ih =>
      intro _ st
      cases t with
      | nil =>
        simp only [StochasticTravelModel.evalTaskSteps_cons,
          StochasticTravelModel.evalTaskSteps_nil]
        refine ⟨by rw [StochasticTravelModel.stepTimingState_def]; simp,
          ⟨a, (M.stepTimingState tr.profile st a).dist,
            (M.stepTimingState tr.profile st a).qTime⟩,
          by simp, rfl, rfl, rfl⟩
      | cons b t' =>
        obtain ⟨hloc', rec, hmem, ht, hd, hq⟩ :=
          ih (by simp) (M.stepTimingState tr.profile st a)
        rw [StochasticTravelModel.evalTaskSteps_cons]
        refine ⟨hloc', rec, List.mem_cons_of_mem _ hmem, ht, hd, hq⟩
  obtain ⟨hloc₁, rec_last, hrec_last_mem, hrec_last_t, hrec_last_d, _⟩ :=
    hlast_eq tasks₁ hne₁ st₀
  have hres₁_max_le : res₁.2.dist.maxSupport ≤ P.extLatestFinish (tasks₁.getLast hne₁) := by
    have hrec_last_mem' : rec_last ∈ M.routeStepRecords r₁ tr.profile tl₁ := by
      rw [StochasticTravelModel.routeStepRecords_def]; exact hrec_last_mem
    have hext_last := (hrecs₁ rec_last hrec_last_mem').2
    rw [satisfiesExtTimeWindow_iff_forall_support] at hext_last
    rw [← hrec_last_t, ← hrec_last_d]
    exact hext_last _ rec_last.dist.maxSupport_mem_support
  have hres₁_q_le : res₁.2.qTime ≤ P.extLatestFinish (tasks₁.getLast hne₁) :=
    hres₁_qmax.trans hres₁_max_le
  have htr₁_lt_tl₂ : tr₁_ret < tl₂ := Nat.lt_succ_self tr₁_ret
  let j := tasks₂.head hne₂
  let tail₂ := tasks₂.tail
  have htasks₂_cons : tasks₂ = j :: tail₂ := (List.cons_head_tail hne₂).symm
  let travel_dir := M.travelTimeDist (P.binOf res₁.2.dist.median) res₁.2.loc (some j)
  let travel_dep := M.travelTimeDist (P.binOf (FinDist.dirac tl₂).median) none (some j)
  have hj_dir_max : res₁.2.dist.maxSupport + travel_dir.maxSupport ≤ P.earliestStart j := by
    have h1 := hdir (P.binOf res₁.2.dist.median)
    dsimp only [travel_dir, j]
    rw [hloc₁]
    rw [StochasticTravelModel.worstCaseTravelTime_def] at h1
    omega
  have hj_dep_max : tl₂ + travel_dep.maxSupport ≤ P.earliestStart j := by
    have htr₁_eq : tr₁_ret = res₁.2.qTime +
        M.quantileTravelTime (P.binOf res₁.2.dist.median) res₁.2.loc none := by
      dsimp only [tr₁_ret]
      rw [StochasticTravelModel.routeReturnTime_def, StochasticTravelModel.routeFinalTaskState_def]
    have h1 := hsplit (P.binOf res₁.2.dist.median) (P.binOf (FinDist.dirac tl₂).median)
    rw [hloc₁] at htr₁_eq
    rw [StochasticTravelModel.worstCaseTravelTime_def] at h1
    have htl₂_le : tl₂ + travel_dep.maxSupport ≤
        P.extLatestFinish (tasks₁.getLast hne₁) +
          M.quantileTravelTime (P.binOf res₁.2.dist.median)
            (some (tasks₁.getLast hne₁)) none + 1 + travel_dep.maxSupport := by
      dsimp only [tl₂]
      omega
    exact htl₂_le.trans h1
  have hstep_clamp : ∀ (d trav : FinDist),
      d.maxSupport + trav.maxSupport ≤ P.earliestStart j →
      FinDist.stepDist d trav (P.earliestStart j) (P.procTime j tr.profile) =
        FinDist.dirac (P.earliestStart j + P.procTime j tr.profile) := by
    intro d trav hle
    apply FinDist.ext_prob
    intro z
    rw [FinDist.stepDist_eq_map_add, FinDist.prob_map, FinDist.prob_dirac]
    have hall : ∀ arr ∈ (d.add trav).support, arr ≤ P.earliestStart j := by
      intro arr harr
      rw [FinDist.support_add, Finset.mem_image₂] at harr
      obtain ⟨a, ha, t, ht, rfl⟩ := harr
      exact (Nat.add_le_add (d.le_maxSupport ha) (trav.le_maxSupport ht)).trans hle
    by_cases hz : z = P.earliestStart j + P.procTime j tr.profile
    · subst hz
      simp only [↓reduceIte]
      have hsub :
          (∑ arr ∈ (d.add trav).support,
            if P.earliestStart j + P.procTime j tr.profile = max arr (P.earliestStart j) +
                P.procTime j tr.profile then (d.add trav).prob arr else 0) =
            ∑ arr ∈ (d.add trav).support, (d.add trav).prob arr := by
        refine Finset.sum_congr rfl fun arr harr ↦ ?_
        have hle' := hall arr harr
        have heq : P.earliestStart j + P.procTime j tr.profile =
            max arr (P.earliestStart j) + P.procTime j tr.profile := by omega
        simp [heq]
      rw [hsub, FinDist.sum_prob_eq_one]
    · simp only [hz, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro arr harr
      have hle' := hall arr harr
      have hne' : z ≠ max arr (P.earliestStart j) + P.procTime j tr.profile := by omega
      simp [hne']
  have hst_j_dir_dist :
      (M.stepTimingState tr.profile res₁.2 j).dist =
        FinDist.dirac (P.earliestStart j + P.procTime j tr.profile) := by
    rw [StochasticTravelModel.stepTimingState_def]
    exact hstep_clamp res₁.2.dist travel_dir hj_dir_max
  have hst_j_dep_dist :
      (M.stepTimingState tr.profile (StochasticTravelModel.initTimingState P tl₂) j).dist =
        FinDist.dirac (P.earliestStart j + P.procTime j tr.profile) := by
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
    exact hstep_clamp (FinDist.dirac tl₂) travel_dep (by
      simpa [StochasticTravelModel.initTimingState_def] using hj_dep_max)
  have hst_j_dir_q :
      (M.stepTimingState tr.profile res₁.2 j).qTime =
        P.earliestStart j + P.procTime j tr.profile := by
    rw [StochasticTravelModel.stepTimingState_def]
    dsimp only
    have hq_le : res₁.2.qTime + M.quantileTravelTime (P.binOf res₁.2.dist.median) res₁.2.loc
        (some j) ≤ P.earliestStart j := by
      have hle_wc := M.quantileTravelTime_le_worstCase (P.binOf res₁.2.dist.median)
        res₁.2.loc (some j)
      rw [StochasticTravelModel.worstCaseTravelTime_def] at hle_wc
      exact (Nat.add_le_add hres₁_qmax hle_wc).trans hj_dir_max
    omega
  have hst_j_dep_q :
      (M.stepTimingState tr.profile (StochasticTravelModel.initTimingState P tl₂) j).qTime =
        P.earliestStart j + P.procTime j tr.profile := by
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
    dsimp only
    have hq_le : tl₂ + M.quantileTravelTime (P.binOf (FinDist.dirac tl₂).median) none (some j) ≤
        P.earliestStart j := by
      have hle_wc := M.quantileTravelTime_le_worstCase (P.binOf (FinDist.dirac tl₂).median)
        none (some j)
      rw [StochasticTravelModel.worstCaseTravelTime_def] at hle_wc
      exact (Nat.add_le_add_left hle_wc tl₂).trans hj_dep_max
    omega
  have hst_j_eq :
      M.stepTimingState tr.profile (StochasticTravelModel.initTimingState P tl₂) j =
        M.stepTimingState tr.profile res₁.2 j := by
    cases h1 : M.stepTimingState tr.profile (StochasticTravelModel.initTimingState P tl₂) j with
    | mk l1 d1 q1 =>
      cases h2 : M.stepTimingState tr.profile res₁.2 j with
      | mk l2 d2 q2 =>
        have hl1 : l1 = some j := by
          have h := congrArg StochasticTravelModel.PathTimingState.loc h1
          simpa [StochasticTravelModel.stepTimingState_def] using h.symm
        have hl2 : l2 = some j := by
          have h := congrArg StochasticTravelModel.PathTimingState.loc h2
          simpa [StochasticTravelModel.stepTimingState_def] using h.symm
        have hd : d1 = d2 := by
          have h1' := congrArg StochasticTravelModel.PathTimingState.dist h1
          have h2' := congrArg StochasticTravelModel.PathTimingState.dist h2
          dsimp only at h1' h2'
          rw [← h1', ← h2', hst_j_dep_dist, hst_j_dir_dist]
        have hq : q1 = q2 := by
          have h1' := congrArg StochasticTravelModel.PathTimingState.qTime h1
          have h2' := congrArg StochasticTravelModel.PathTimingState.qTime h2
          dsimp only at h1' h2'
          rw [← h1', ← h2', hst_j_dep_q, hst_j_dir_q]
        rw [hl1, hl2, hd, hq]
  have heval₂_eq :
      M.evalTaskSteps tr.profile (StochasticTravelModel.initTimingState P tl₂) tasks₂ =
        M.evalTaskSteps tr.profile res₁.2 tasks₂ := by
    rw [htasks₂_cons, StochasticTravelModel.evalTaskSteps_cons,
      StochasticTravelModel.evalTaskSteps_cons, hst_j_eq]
  have hret₂_eq : M.routeReturnTime r₂ tr.profile tl₂ = tr.returnTime := by
    rw [StochasticTravelModel.routeReturnTime_def, StochasticTravelModel.routeFinalTaskState_def,
      TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
      StochasticTravelModel.routeFinalTaskState_def, hsplit_tasks,
      StochasticTravelModel.evalTaskSteps_append]
    dsimp only [r₂, st₀, res₁] at heval₂_eq ⊢
    rw [heval₂_eq]
  have htr₁_lt_tr : tr₁_ret < tr.returnTime := by
    have hlt₂ := M.leaveTime_lt_routeReturnTime r₂ tr.profile tl₂
    rw [hret₂_eq] at hlt₂
    omega
  have hhor := tr.interval_subset_horizon
  have hhor₁ : Finset.Icc tl₁ tr₁_ret ⊆ P.horizon := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    exact hhor (Finset.mem_Icc.mpr ⟨hτ.1, hτ.2.trans htr₁_lt_tr.le⟩)
  have hhor₂ : Finset.Icc tl₂ (M.routeReturnTime r₂ tr.profile tl₂) ⊆ P.horizon := by
    intro τ hτ
    rw [hret₂_eq, Finset.mem_Icc] at hτ
    have hlt₁ := M.leaveTime_lt_routeReturnTime r₁ tr.profile tl₁
    exact hhor (Finset.mem_Icc.mpr ⟨by omega, hτ.2⟩)
  have hrecs₂ : ∀ rec ∈ M.routeStepRecords r₂ tr.profile tl₂,
      SatisfiesChanceConstraint P rec.task rec.dist ∧
        SatisfiesExtTimeWindow P rec.task rec.dist := by
    intro rec hrec
    rw [StochasticTravelModel.routeStepRecords_def] at hrec
    dsimp only [r₂] at hrec
    rw [heval₂_eq] at hrec
    exact hrecs rec (List.mem_append_right _ hrec)
  have hfeas₁ : IsFeasibleTeamRoute P M r₁ tr.profile tl₁ :=
    (isFeasibleTeamRoute_def ..).mpr ⟨helem.1, hprof₁, hhor₁, hrecs₁⟩
  have hfeas₂ : IsFeasibleTeamRoute P M r₂ tr.profile tl₂ :=
    (isFeasibleTeamRoute_def ..).mpr ⟨helem.2.1, hprof₂, hhor₂, hrecs₂⟩
  refine ⟨hfeas₁, hfeas₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TeamRoute.returnTime_def]; exact htr₁_lt_tl₂
  · rw [TeamRoute.returnTime_def]; exact hret₂_eq
  · rw [Finset.disjoint_left]
    intro τ hτ₁ hτ₂
    rw [Finset.mem_Icc] at hτ₁ hτ₂
    rw [TeamRoute.returnTime_def] at hτ₁ hτ₂
    dsimp only [tl₂] at hτ₁ hτ₂
    omega
  · rw [expectedRouteCost_def, expectedRouteCost_def, expectedRouteCost_def,
      StochasticTravelModel.routeStepRecords_def, StochasticTravelModel.routeStepRecords_def,
      StochasticTravelModel.routeStepRecords_def, hsplit_tasks]
    dsimp only [r₁, r₂]
    rw [heval₂_eq, evalTaskSteps_cost_append]
  · intro k τ
    by_cases hm₁ : tl₁ ≤ τ ∧ τ ≤ tr₁_ret
    · have hlt₁_ret : (⟨r₁, tr.profile, tl₁, hfeas₁⟩ : TeamRoute P M).returnTime = tr₁_ret := by
        rw [TeamRoute.returnTime_def]
      have hnot₂ : ¬ (tl₂ ≤ τ ∧
          τ ≤ (⟨r₂, tr.profile, tl₂, hfeas₂⟩ : TeamRoute P M).returnTime) := by
        rw [TeamRoute.returnTime_def, hret₂_eq]; dsimp only [tl₂]; omega
      rw [aggWorkforceUsage_of_mem P M (tr := ⟨r₁, tr.profile, tl₁, hfeas₁⟩) hm₁.1
          (hlt₁_ret ▸ hm₁.2) k,
        aggWorkforceUsage_of_not_mem P M (tr := ⟨r₂, tr.profile, tl₂, hfeas₂⟩) hnot₂ k,
        aggWorkforceUsage_of_mem P M (tr := tr) hm₁.1 (hm₁.2.trans htr₁_lt_tr.le) k]
      exact Nat.le_refl _
    · have hnot₁ : ¬ (tl₁ ≤ τ ∧
          τ ≤ (⟨r₁, tr.profile, tl₁, hfeas₁⟩ : TeamRoute P M).returnTime) := by
        rw [TeamRoute.returnTime_def]; exact hm₁
      rw [aggWorkforceUsage_of_not_mem P M (tr := ⟨r₁, tr.profile, tl₁, hfeas₁⟩) hnot₁ k,
        zero_add]
      by_cases hm₂ : tl₂ ≤ τ ∧ τ ≤ tr.returnTime
      · have hle₂ : τ ≤ (⟨r₂, tr.profile, tl₂, hfeas₂⟩ : TeamRoute P M).returnTime := by
          rw [TeamRoute.returnTime_def, hret₂_eq]; exact hm₂.2
        have hlt₁ := M.leaveTime_lt_routeReturnTime r₁ tr.profile tl₁
        rw [aggWorkforceUsage_of_mem P M (tr := ⟨r₂, tr.profile, tl₂, hfeas₂⟩) hm₂.1 hle₂ k,
          aggWorkforceUsage_of_mem P M (tr := tr) (by omega) hm₂.2 k]
      · have hnot₂ : ¬ (tl₂ ≤ τ ∧
            τ ≤ (⟨r₂, tr.profile, tl₂, hfeas₂⟩ : TeamRoute P M).returnTime) := by
          rw [TeamRoute.returnTime_def, hret₂_eq]; exact hm₂
        rw [aggWorkforceUsage_of_not_mem P M (tr := ⟨r₂, tr.profile, tl₂, hfeas₂⟩) hnot₂ k]
        exact Nat.zero_le _

end ArcRemoval

/-! ### Counterexamples to Literal Eq. (15) (Section 5.1) -/

section ArcRemovalCounterexample

private noncomputable def arProblemA : TaskRoutingProblem where
  numTasks := 2
  numSkills := 1
  numProfiles := 1
  numBins := 1
  supply := fun _ ↦ 1
  supply_pos := fun _ ↦ Nat.zero_lt_one
  req := fun _ _ ↦ 1
  req_antitone := fun _ _ _ _ ↦ le_rfl
  compatProfiles := fun _ ↦ {0}
  compatProfiles_nonempty := fun _ ↦ ⟨0, by simp⟩
  procTime := fun _ _ ↦ 1
  procTime_pos := fun _ _ ↦ Nat.zero_lt_one
  earliestStart := fun i ↦ if i.1 = 0 then 0 else 4
  latestFinish := fun i ↦ if i.1 = 0 then 2 else 6
  extLatestFinish := fun i ↦ if i.1 = 0 then 2 else 6
  es_le_lf := fun i ↦ by fin_cases i <;> simp
  lf_le_ext := fun _ ↦ le_rfl
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  horizon := Finset.range 10
  binSet := fun _ ↦ Finset.range 10
  binOf := fun _ ↦ 0
  binSet_subset := fun _ ↦ Finset.Subset.refl _
  mem_binSet_iff := fun _ ht b ↦ ⟨fun _ ↦ Subsingleton.elim 0 b, fun _ ↦ ht⟩
  minServiceLevel := 1
  alpha_nonneg := zero_le_one
  alpha_le_one := le_rfl
  workforceQuantile := 1 / 2
  gamma_nonneg := by norm_num
  gamma_le_one := by norm_num

private abbrev arTask0 : Fin arProblemA.numTasks := ⟨0, show 0 < 2 by decide⟩
private abbrev arTask1 : Fin arProblemA.numTasks := ⟨1, show 1 < 2 by decide⟩
private abbrev arProf0 : Fin arProblemA.numProfiles := ⟨0, Nat.zero_lt_one⟩

private noncomputable def arDelayDepot1 : FinDist :=
  FinDist.ofFinset {0, 10} (fun n ↦ if n = 0 ∨ n = 10 then (1 : ℝ) / 2 else 0)
    (fun n _ ↦ by split_ifs <;> norm_num)
    (by rw [Finset.sum_pair (by omega)]; norm_num)
    (fun n hn ↦ by
      have h0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have h10 : n ≠ 10 := fun h ↦ hn (by simp [h])
      simp [h0, h10])

private lemma arDelayDepot1_support : arDelayDepot1.support = {0, 10} := by
  dsimp only [arDelayDepot1]
  rw [FinDist.support_ofFinset]
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, _⟩; exact hk
  · intro hk; refine ⟨hk, ?_⟩; rcases hk with rfl | rfl <;> norm_num

private noncomputable def arTravelA : StochasticTravelModel arProblemA where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun _ u v ↦
    if u = none ∧ v = some arTask1 then arDelayDepot1 else FinDist.dirac 0

private noncomputable def arProblemB : TaskRoutingProblem where
  numTasks := 2
  numSkills := 1
  numProfiles := 1
  numBins := 1
  supply := fun _ ↦ 1
  supply_pos := fun _ ↦ Nat.zero_lt_one
  req := fun _ _ ↦ 1
  req_antitone := fun _ _ _ _ ↦ le_rfl
  compatProfiles := fun _ ↦ {0}
  compatProfiles_nonempty := fun _ ↦ ⟨0, by simp⟩
  procTime := fun _ _ ↦ 1
  procTime_pos := fun _ _ ↦ Nat.zero_lt_one
  earliestStart := fun i ↦ if i.1 = 0 then 0 else 4
  latestFinish := fun i ↦ if i.1 = 0 then 2 else 5
  extLatestFinish := fun i ↦ if i.1 = 0 then 2 else 5
  es_le_lf := fun i ↦ by fin_cases i <;> simp
  lf_le_ext := fun _ ↦ le_rfl
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  horizon := Finset.range 10
  binSet := fun _ ↦ Finset.range 10
  binOf := fun _ ↦ 0
  binSet_subset := fun _ ↦ Finset.Subset.refl _
  mem_binSet_iff := fun _ ht b ↦ ⟨fun _ ↦ Subsingleton.elim 0 b, fun _ ↦ ht⟩
  minServiceLevel := 1
  alpha_nonneg := zero_le_one
  alpha_le_one := le_rfl
  workforceQuantile := 1
  gamma_nonneg := zero_le_one
  gamma_le_one := le_rfl

private abbrev arBTask0 : Fin arProblemB.numTasks := ⟨0, show 0 < 2 by decide⟩
private abbrev arBTask1 : Fin arProblemB.numTasks := ⟨1, show 1 < 2 by decide⟩
private abbrev arBProf0 : Fin arProblemB.numProfiles := ⟨0, Nat.zero_lt_one⟩

private noncomputable def arTravelB : StochasticTravelModel arProblemB where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun _ _ _ ↦ FinDist.dirac 0

private lemma ar_map_dirac (n : ℕ) (f : ℕ → ℕ) :
    (FinDist.dirac n).map f = FinDist.dirac (f n) := by
  apply FinDist.ext_prob
  intro m
  rw [FinDist.prob_map, FinDist.support_dirac, Finset.sum_singleton, FinDist.prob_dirac,
    FinDist.prob_dirac]
  simp

private lemma ar_dirac_add_dirac (a b : ℕ) :
    (FinDist.dirac a).add (FinDist.dirac b) = FinDist.dirac (a + b) := by
  apply FinDist.ext_prob
  intro z
  rw [FinDist.prob_add, FinDist.support_dirac, Finset.sum_singleton, FinDist.prob_dirac,
    FinDist.prob_dirac, FinDist.prob_dirac]
  simp only [↓reduceIte, one_mul]
  by_cases hza : a ≤ z
  · simp only [hza, ↓reduceIte]
    by_cases hzb : z - a = b
    · have hz : z = a + b := by omega
      simp [hz]
    · have hz : z ≠ a + b := by omega
      simp [hzb, hz]
  · have hz : z ≠ a + b := by omega
    simp [hza, hz]

private lemma ar_stepDist_dirac_dirac (a b es proc : ℕ) :
    FinDist.stepDist (FinDist.dirac a) (FinDist.dirac b) es proc =
      FinDist.dirac (max (a + b) es + proc) := by
  rw [FinDist.stepDist_eq_map_add, ar_dirac_add_dirac, ar_map_dirac]

private lemma ar_quantile_dirac_eq (n : ℕ) {q : ℝ} (hq : q ≤ 1) :
    (FinDist.dirac n).quantile q = n :=
  le_antisymm
    ((FinDist.dirac n).quantile_le_of_le_cdf (by simp) (by simp [hq]))
    (by simpa using (FinDist.dirac n).minSupport_le_quantile q)

/-- Counterexample to the literal arc-removal condition (Section 5.1, Eq. (15)):
(1) when $\gamma < 1$, there exists a feasible two-task route `[i₀, i₁]` satisfying
$t_{i_0,d}^b(\omega_\gamma) + t_{d,i_1}^b(\omega_\gamma) \le \mathrm{ES}_{i_1} -
\mathrm{LF}_{i_0}^{\mathrm{e}}$ for all bins $b$, for which no depot leave time makes the second
split route `[i₁]` feasible;
(2) even with $\gamma = \alpha = 1$ and deterministic travel times, when equality holds in
Eq. (15), every pair of feasible single-task routes overlapping at $\tau = \mathrm{tr}_1$ violates
the combined workforce bound. -/
theorem arcRemoval_literal_counterexample :
    (∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (_ : ∀ u v, u ≠ v → 0 < M.detTravelTime u v)
      (i₀ i₁ : Fin P.numTasks) (tr : TeamRoute P M),
      i₀ ≠ i₁ ∧
      tr.route.tasks = [i₀, i₁] ∧
      (∀ b : Fin P.numBins,
        M.quantileTravelTime b (some i₀) none +
          M.quantileTravelTime b none (some i₁) ≤
          P.earliestStart i₁ - P.extLatestFinish i₀) ∧
      ∀ tl₂ : ℕ, ¬ IsFeasibleTeamRoute P M ⟨[i₁], by simp⟩ tr.profile tl₂) ∧
    (∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (_ : ∀ u v, u ≠ v → 0 < M.detTravelTime u v)
      (i₀ i₁ : Fin P.numTasks) (tr : TeamRoute P M),
      i₀ ≠ i₁ ∧
      tr.route.tasks = [i₀, i₁] ∧
      (∀ b : Fin P.numBins,
        M.quantileTravelTime b (some i₀) none +
          M.quantileTravelTime b none (some i₁) ≤
          P.earliestStart i₁ - P.extLatestFinish i₀) ∧
      ∀ (tl₁ tl₂ : ℕ)
        (h₁ : IsFeasibleTeamRoute P M ⟨[i₀], by simp⟩ tr.profile tl₁)
        (h₂ : IsFeasibleTeamRoute P M ⟨[i₁], by simp⟩ tr.profile tl₂),
        ∃ (k : Fin P.numSkills) (τ : ℕ),
          aggWorkforceUsage P M tr k τ <
            aggWorkforceUsage P M ⟨_, tr.profile, tl₁, h₁⟩ k τ +
              aggWorkforceUsage P M ⟨_, tr.profile, tl₂, h₂⟩ k τ) := by
  constructor
  · have hA01 : arTask0 ≠ arTask1 := by
      intro h; exact absurd (congrArg Fin.val h) (by decide)
    have htr_d0 : ∀ b, arTravelA.travelTimeDist b none (some arTask0) = FinDist.dirac 1 := by
      intro b
      apply FinDist.ext_prob
      intro m
      rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
      simp [arTravelA, hA01]
    have htr_01 : ∀ b, arTravelA.travelTimeDist b (some arTask0) (some arTask1) =
        FinDist.dirac 1 := by
      intro b
      apply FinDist.ext_prob
      intro m
      rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
      simp [arTravelA, hA01]
    have htr_0d : ∀ b, arTravelA.travelTimeDist b (some arTask0) none = FinDist.dirac 1 := by
      intro b
      apply FinDist.ext_prob
      intro m
      rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
      simp [arTravelA]
    have htr_1d : ∀ b, arTravelA.travelTimeDist b (some arTask1) none = FinDist.dirac 1 := by
      intro b
      apply FinDist.ext_prob
      intro m
      rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
      simp [arTravelA]
    have htr_d1_probs : ∀ b m, (arTravelA.travelTimeDist b none (some arTask1)).prob m =
        if m = 1 ∨ m = 11 then (1 : ℝ) / 2 else 0 := by
      intro b m
      rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
      have hdelay_eq : arTravelA.delayDist b none (some arTask1) = arDelayDepot1 := by
        simp [arTravelA]
      rw [hdelay_eq, arDelayDepot1_support, Finset.sum_pair (by omega)]
      simp only [arTravelA, arDelayDepot1, FinDist.prob_ofFinset]
      norm_num
      rcases eq_or_ne m 1 with rfl | h1
      · norm_num
      · rcases eq_or_ne m 11 with rfl | h11
        · norm_num
        · simp [h1, h11]
    have hq_d1 : ∀ b, arTravelA.quantileTravelTime b none (some arTask1) = 1 := by
      intro b
      rw [StochasticTravelModel.quantileTravelTime_def]
      let d := arTravelA.travelTimeDist b none (some arTask1)
      have hsupp : d.support = {1, 11} := by
        ext m
        rw [FinDist.mem_support_iff_prob_pos]
        dsimp only [d]
        rw [htr_d1_probs]
        rcases eq_or_ne m 1 with rfl | h1
        · norm_num
        · rcases eq_or_ne m 11 with rfl | h11
          · norm_num
          · simp [h1, h11]
      have hcdf1 : d.cdf 1 = 1 / 2 := by
        rw [FinDist.cdf_def]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        dsimp only [d]
        rw [htr_d1_probs b 0, htr_d1_probs b 1]
        norm_num
      have hle : d.quantile arProblemA.workforceQuantile ≤ 1 :=
        d.quantile_le_of_le_cdf (by rw [hsupp]; simp) (by rw [hcdf1]; simp [arProblemA])
      have hge : 1 ≤ d.quantile arProblemA.workforceQuantile := by
        have hmem := d.quantile_mem_support arProblemA.workforceQuantile
        rw [hsupp] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
      exact le_antisymm hle hge
    have hq_0d : ∀ b, arTravelA.quantileTravelTime b (some arTask0) none = 1 := by
      intro b
      rw [StochasticTravelModel.quantileTravelTime_def, htr_0d]
      exact ar_quantile_dirac_eq 1 arProblemA.gamma_le_one
    have hst0_eq :
        arTravelA.stepTimingState arProf0
          (StochasticTravelModel.initTimingState arProblemA 0) arTask0 =
          ⟨some arTask0, FinDist.dirac 2, 2⟩ := by
      rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
      dsimp only
      rw [htr_d0, ar_stepDist_dirac_dirac, StochasticTravelModel.quantileTravelTime_def, htr_d0,
        ar_quantile_dirac_eq 1 arProblemA.gamma_le_one]
      simp [arProblemA]
    have hst1_eq :
        arTravelA.stepTimingState arProf0 ⟨some arTask0, FinDist.dirac 2, 2⟩ arTask1 =
          ⟨some arTask1, FinDist.dirac 5, 5⟩ := by
      rw [StochasticTravelModel.stepTimingState_def]
      dsimp only
      rw [htr_01, ar_stepDist_dirac_dirac, StochasticTravelModel.quantileTravelTime_def, htr_01,
        ar_quantile_dirac_eq 1 arProblemA.gamma_le_one]
      simp [arProblemA]
    let trA : TeamRoute arProblemA arTravelA :=
      { route := ⟨[arTask0, arTask1], by simp⟩
        profile := arProf0
        leaveTime := 0
        feasible := by
          rw [isFeasibleTeamRoute_def]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Route.isElementary_def]
            simp [hA01]
          · rw [TaskRoutingProblem.mem_routeProfiles_iff]
            intro i _; dsimp only [arProblemA, arProf0]; exact Finset.mem_singleton_self 0
          · simp only [StochasticTravelModel.routeReturnTime_def,
              StochasticTravelModel.routeFinalTaskState_def,
              StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
              hst0_eq, hst1_eq, StochasticTravelModel.quantileTravelTime_def, htr_1d,
              ar_quantile_dirac_eq 1 arProblemA.gamma_le_one]
            intro τ hτ
            rw [Finset.mem_Icc] at hτ
            dsimp only [arProblemA]
            rw [Finset.mem_range]
            omega
          · intro rec hrec
            simp only [StochasticTravelModel.routeStepRecords_def,
              StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
              hst0_eq, hst1_eq, List.mem_cons, List.not_mem_nil, or_false] at hrec
            rcases hrec with rfl | rfl
            · refine ⟨?_, ?_⟩
              · rw [satisfiesChanceConstraint_def, FinDist.cdf_dirac]
                simp [arProblemA]
              · rw [satisfiesExtTimeWindow_iff_forall_support]
                intro t ht
                rw [FinDist.support_dirac, Finset.mem_singleton] at ht
                subst ht
                simp [arProblemA]
            · refine ⟨?_, ?_⟩
              · rw [satisfiesChanceConstraint_def, FinDist.cdf_dirac]
                simp [arProblemA]
              · rw [satisfiesExtTimeWindow_iff_forall_support]
                intro t ht
                rw [FinDist.support_dirac, Finset.mem_singleton] at ht
                subst ht
                simp [arProblemA] }
    have hposA : ∀ u v, u ≠ v → 0 < arTravelA.detTravelTime u v := by
      intro u v huv; simp [arTravelA, huv]
    refine ⟨arProblemA, arTravelA, hposA, arTask0, arTask1, trA, hA01, rfl, ?_, ?_⟩
    · intro b
      rw [hq_0d b, hq_d1 b]
      simp [arProblemA]
    · intro tl₂ hfeas
      let st := arTravelA.stepTimingState arProf0
        (StochasticTravelModel.initTimingState arProblemA tl₂) arTask1
      have hrec_mem : ⟨arTask1, st.dist, st.qTime⟩ ∈
          arTravelA.routeStepRecords ⟨[arTask1], by simp⟩ arProf0 tl₂ := by
        simp [StochasticTravelModel.routeStepRecords_def, st]
      have hext := (satisfiesExtTimeWindow_iff_forall_support arProblemA arTask1 st.dist).mp
        (((isFeasibleTeamRoute_def ..).mp hfeas).2.2.2 _ hrec_mem).2
      have h11_mem : 11 ∈ (arTravelA.travelTimeDist
          (arProblemA.binOf (FinDist.dirac tl₂).median) none (some arTask1)).support := by
        rw [FinDist.mem_support_iff_prob_pos, htr_d1_probs]
        norm_num
      have hst_mem : max (tl₂ + 11) (arProblemA.earliestStart arTask1) +
          arProblemA.procTime arTask1 arProf0 ∈ st.dist.support := by
        dsimp only [st]
        rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
          FinDist.stepDist_eq_map_add, FinDist.support_map, FinDist.support_add]
        exact Finset.mem_image.mpr
          ⟨tl₂ + 11, Finset.mem_image₂.mpr
            ⟨tl₂, by simp, 11, h11_mem, rfl⟩, rfl⟩
      have hle := hext _ hst_mem
      simp [arProblemA] at hle
      omega
  · have hB01 : arBTask0 ≠ arBTask1 := by
      intro h; exact absurd (congrArg Fin.val h) (by decide)
    have htr_distinct : ∀ b {u v : arProblemB.Location}, u ≠ v →
        arTravelB.travelTimeDist b u v = FinDist.dirac 1 := by
      intro b u v huv
      apply FinDist.ext_prob
      intro m
      rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
      simp [arTravelB, huv]
    have htr_dB0 : ∀ b, arTravelB.travelTimeDist b none (some arBTask0) = FinDist.dirac 1 :=
      fun b ↦ htr_distinct b (by simp)
    have htr_dB1 : ∀ b, arTravelB.travelTimeDist b none (some arBTask1) = FinDist.dirac 1 :=
      fun b ↦ htr_distinct b (by simp)
    have htr_B0d : ∀ b, arTravelB.travelTimeDist b (some arBTask0) none = FinDist.dirac 1 :=
      fun b ↦ htr_distinct b (by simp)
    have htr_B1d : ∀ b, arTravelB.travelTimeDist b (some arBTask1) none = FinDist.dirac 1 :=
      fun b ↦ htr_distinct b (by simp)
    have htr_B01 : ∀ b, arTravelB.travelTimeDist b (some arBTask0) (some arBTask1) =
        FinDist.dirac 1 :=
      fun b ↦ htr_distinct b (by simp [hB01])
    have hq_B0d : ∀ b, arTravelB.quantileTravelTime b (some arBTask0) none = 1 := by
      intro b
      rw [StochasticTravelModel.quantileTravelTime_def, htr_B0d b,
        ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
    have hq_dB1 : ∀ b, arTravelB.quantileTravelTime b none (some arBTask1) = 1 := by
      intro b
      rw [StochasticTravelModel.quantileTravelTime_def, htr_dB1 b,
        ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
    have hst0_eq :
        arTravelB.stepTimingState arBProf0
          (StochasticTravelModel.initTimingState arProblemB 0) arBTask0 =
          ⟨some arBTask0, FinDist.dirac 2, 2⟩ := by
      rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
      dsimp only
      rw [htr_dB0, ar_stepDist_dirac_dirac,
        StochasticTravelModel.quantileTravelTime_def, htr_dB0,
        ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
      simp [arProblemB]
    have hst1_eq :
        arTravelB.stepTimingState arBProf0 ⟨some arBTask0, FinDist.dirac 2, 2⟩ arBTask1 =
          ⟨some arBTask1, FinDist.dirac 5, 5⟩ := by
      rw [StochasticTravelModel.stepTimingState_def]
      dsimp only
      rw [htr_B01, ar_stepDist_dirac_dirac,
        StochasticTravelModel.quantileTravelTime_def, htr_B01,
        ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
      simp [arProblemB]
    let trB : TeamRoute arProblemB arTravelB :=
      { route := ⟨[arBTask0, arBTask1], by simp⟩
        profile := arBProf0
        leaveTime := 0
        feasible := by
          rw [isFeasibleTeamRoute_def]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Route.isElementary_def]
            simp [hB01]
          · rw [TaskRoutingProblem.mem_routeProfiles_iff]
            intro i _; dsimp only [arProblemB, arBProf0]; exact Finset.mem_singleton_self 0
          · simp only [StochasticTravelModel.routeReturnTime_def,
              StochasticTravelModel.routeFinalTaskState_def,
              StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
              hst0_eq, hst1_eq, StochasticTravelModel.quantileTravelTime_def, htr_B1d,
              ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
            intro τ hτ
            rw [Finset.mem_Icc] at hτ
            dsimp only [arProblemB]
            rw [Finset.mem_range]
            omega
          · intro rec hrec
            simp only [StochasticTravelModel.routeStepRecords_def,
              StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
              hst0_eq, hst1_eq, List.mem_cons, List.not_mem_nil, or_false] at hrec
            rcases hrec with rfl | rfl
            · refine ⟨?_, ?_⟩
              · rw [satisfiesChanceConstraint_def, FinDist.cdf_dirac]
                simp [arProblemB]
              · rw [satisfiesExtTimeWindow_iff_forall_support]
                intro t ht
                rw [FinDist.support_dirac, Finset.mem_singleton] at ht
                subst ht
                simp [arProblemB]
            · refine ⟨?_, ?_⟩
              · rw [satisfiesChanceConstraint_def, FinDist.cdf_dirac]
                simp [arProblemB]
              · rw [satisfiesExtTimeWindow_iff_forall_support]
                intro t ht
                rw [FinDist.support_dirac, Finset.mem_singleton] at ht
                subst ht
                simp [arProblemB] }
    have hposB : ∀ u v, u ≠ v → 0 < arTravelB.detTravelTime u v := by
      intro u v huv; simp [arTravelB, huv]
    refine ⟨arProblemB, arTravelB, hposB, arBTask0, arBTask1, trB, hB01, rfl, ?_, ?_⟩
    · intro b
      rw [hq_B0d b, hq_dB1 b]
      simp [arProblemB]
    · intro tl₁ tl₂ h₁ h₂
      let tr₁ : TeamRoute arProblemB arTravelB := ⟨⟨[arBTask0], by simp⟩, trB.profile, tl₁, h₁⟩
      let tr₂ : TeamRoute arProblemB arTravelB := ⟨⟨[arBTask1], by simp⟩, trB.profile, tl₂, h₂⟩
      have hst₁_eq : ∀ t : ℕ,
          arTravelB.stepTimingState arBProf0
            (StochasticTravelModel.initTimingState arProblemB t) arBTask0 =
            ⟨some arBTask0, FinDist.dirac (t + 2), t + 2⟩ := by
        intro t
        rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
        dsimp only
        rw [htr_dB0, ar_stepDist_dirac_dirac,
          StochasticTravelModel.quantileTravelTime_def, htr_dB0,
          ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
        simp [arProblemB]
      have htl₁_zero : tl₁ = 0 := by
        have hrec_mem : ⟨arBTask0, FinDist.dirac (tl₁ + 2), tl₁ + 2⟩ ∈
            arTravelB.routeStepRecords tr₁.route tr₁.profile tl₁ := by
          simp [StochasticTravelModel.routeStepRecords_def, tr₁, trB, hst₁_eq]
        have hext := (satisfiesExtTimeWindow_iff_forall_support arProblemB arBTask0 _).mp
          (((isFeasibleTeamRoute_def ..).mp h₁).2.2.2 _ hrec_mem).2
        have hle := hext (tl₁ + 2) (by simp)
        simp [arProblemB] at hle
        omega
      have hret₁_eq : tr₁.returnTime = 3 := by
        rw [TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
          StochasticTravelModel.routeFinalTaskState_def]
        dsimp only [tr₁, trB]
        rw [htl₁_zero]
        simp only [StochasticTravelModel.evalTaskSteps_cons,
          StochasticTravelModel.evalTaskSteps_nil,
          hst₁_eq, StochasticTravelModel.quantileTravelTime_def, htr_B0d,
          ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
      have hst₂_eq :
          arTravelB.stepTimingState arBProf0
            (StochasticTravelModel.initTimingState arProblemB tl₂) arBTask1 =
            ⟨some arBTask1, FinDist.dirac (max (tl₂ + 1) 4 + 1), max (tl₂ + 1) 4 + 1⟩ := by
        rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
        dsimp only
        rw [htr_dB1, ar_stepDist_dirac_dirac,
          StochasticTravelModel.quantileTravelTime_def, htr_dB1,
          ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
        simp [arProblemB]
      have htl₂_le : tl₂ ≤ 3 := by
        have hrec_mem : ⟨arBTask1, FinDist.dirac (max (tl₂ + 1) 4 + 1), max (tl₂ + 1) 4 + 1⟩ ∈
            arTravelB.routeStepRecords tr₂.route tr₂.profile tl₂ := by
          simp [StochasticTravelModel.routeStepRecords_def, tr₂, trB, hst₂_eq]
        have hext := (satisfiesExtTimeWindow_iff_forall_support arProblemB arBTask1 _).mp
          (((isFeasibleTeamRoute_def ..).mp h₂).2.2.2 _ hrec_mem).2
        have hle := hext (max (tl₂ + 1) 4 + 1) (by simp)
        simp [arProblemB] at hle
        omega
      have hret₂_ge : 6 ≤ tr₂.returnTime := by
        rw [TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
          StochasticTravelModel.routeFinalTaskState_def]
        dsimp only [tr₂, trB]
        simp only [StochasticTravelModel.evalTaskSteps_cons,
          StochasticTravelModel.evalTaskSteps_nil,
          hst₂_eq, StochasticTravelModel.quantileTravelTime_def, htr_B1d,
          ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
        omega
      have hretB_eq : trB.returnTime = 6 := by
        rw [TeamRoute.returnTime_def, StochasticTravelModel.routeReturnTime_def,
          StochasticTravelModel.routeFinalTaskState_def]
        dsimp only [trB]
        simp only [StochasticTravelModel.evalTaskSteps_cons,
          StochasticTravelModel.evalTaskSteps_nil,
          hst0_eq, hst1_eq, StochasticTravelModel.quantileTravelTime_def, htr_B1d,
          ar_quantile_dirac_eq 1 arProblemB.gamma_le_one]
      let k₀ : Fin arProblemB.numSkills := ⟨0, Nat.zero_lt_one⟩
      refine ⟨k₀, 3, ?_⟩
      rw [aggWorkforceUsage_of_mem arProblemB arTravelB (tr := trB) (by simp [trB]) (by omega) k₀,
        aggWorkforceUsage_of_mem arProblemB arTravelB (tr := tr₁)
          (by dsimp only [tr₁]; omega) (by rw [hret₁_eq]) k₀,
        aggWorkforceUsage_of_mem arProblemB arTravelB (tr := tr₂)
          (by dsimp only [tr₂]; exact htl₂_le) (by omega) k₀]
      simp [arProblemB]

end ArcRemovalCounterexample

end Papers.arxiv_2405_20912
