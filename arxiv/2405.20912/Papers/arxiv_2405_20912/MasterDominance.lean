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
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.StochasticTiming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection of Disaggregated Master Solutions into Aggregated Master Solutions (Appendix F)

Formalization of Appendix F of Hagn, Kolisch, Dall'Olio, and
Weltge (`arXiv:2405.20912v6`): projection of feasible DMP and DMP-LP solutions into AMP and AMP-LP
solutions preserving objective values, the counterexample to the $[0, 1]$ bound in Remark 1 when
multiple skill compositions share a team route, and the sharp repair under
$\sum_{s \in \mathcal{S}_q} \bar{\lambda}^r_{q,s} \le 1$.

## Main declarations

- `Papers.arxiv_2405_20912.projectToAMP`, `Papers.arxiv_2405_20912.projectToAMPLP`: projection
  $\hat{\lambda}^r_q = \sum_{s \in \mathcal{S}_q} \bar{\lambda}^r_{q,s}$.
- `Papers.arxiv_2405_20912.ampObj_projectToAMP`,
  `Papers.arxiv_2405_20912.ampLPObj_projectToAMPLP`: objective preservation.
- `Papers.arxiv_2405_20912.isFeasibleAMP_projectToAMP`: Appendix F Theorem 4 and Corollary 2.
- `Papers.arxiv_2405_20912.isFeasibleAMPLP_projectToAMPLP`,
  `Papers.arxiv_2405_20912.isFeasibleUnitAMPLP_projectToAMPLP_of_le_one`,
  `Papers.arxiv_2405_20912.remark1_counterexample`: counterexample to the $[0, 1]$ claim of
  Appendix F Remark 1 (with strictly positive travel times on all distinct arcs) and sharp repair.

## Source correspondence

- `sections/appendix.tex` (Appendix F, `arXiv:2405.20912v6`).

## Formalization notes

- Appendix F (Theorem 4 proof and Remark 1): because task covering constraints are $\ge 1$, a
  feasible binary DMP or $[0, 1]$-DMP-LP solution can assign
  $\bar{\lambda}^r_{q,s_1} = \bar{\lambda}^r_{q,s_2} = 1$ to two skill compositions of the same
  team route $(r, q)$, yielding $\hat{\lambda}^r_q = 2 \notin [0, 1]$ (see
  `remark1_counterexample` and `Papers/arxiv_2405_20912/README.md`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Projection of DMP into AMP and Sharp Repair (Appendix F) -/

section DMPDominance

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Projection $\hat{\lambda}^r_q \coloneqq \sum_{s \in \mathcal{S}_q} \bar{\lambda}^r_{q,s}$ of
an integer DMP solution into an integer AMP solution (Appendix F). -/
noncomputable def projectToAMP (lam : DisaggTeamRoute P M →₀ ℕ) : TeamRoute P M →₀ ℕ :=
  lam.sum fun dtr v ↦ Finsupp.single dtr.teamRoute v

/-- Projection $\hat{\lambda}^r_q \coloneqq \sum_{s \in \mathcal{S}_q} \bar{\lambda}^r_{q,s}$ of
a continuous DMP-LP solution into a continuous AMP-LP solution (Appendix F Remark 1). -/
noncomputable def projectToAMPLP (lam : DisaggTeamRoute P M →₀ ℝ) : TeamRoute P M →₀ ℝ :=
  lam.sum fun dtr v ↦ Finsupp.single dtr.teamRoute v

/-- Pointwise evaluation of `projectToAMP`. -/
theorem projectToAMP_apply [DecidableEq (TeamRoute P M)]
    (lam : DisaggTeamRoute P M →₀ ℕ) (tr : TeamRoute P M) :
    projectToAMP P M lam tr =
      lam.sum fun dtr v ↦ if dtr.teamRoute = tr then v else 0 := by
  change (lam.sum fun dtr v ↦ Finsupp.single dtr.teamRoute v) tr = _
  rw [Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun dtr _ ↦ ?_
  dsimp only
  rw [Finsupp.single_apply (a' := tr)]

/-- Pointwise evaluation of `projectToAMPLP`. -/
theorem projectToAMPLP_apply [DecidableEq (TeamRoute P M)]
    (lam : DisaggTeamRoute P M →₀ ℝ) (tr : TeamRoute P M) :
    projectToAMPLP P M lam tr =
      lam.sum fun dtr v ↦ if dtr.teamRoute = tr then v else 0 := by
  change (lam.sum fun dtr v ↦ Finsupp.single dtr.teamRoute v) tr = _
  rw [Finsupp.sum_apply]
  refine Finset.sum_congr rfl fun dtr _ ↦ ?_
  dsimp only
  rw [Finsupp.single_apply (a' := tr)]

private lemma sum_projectToAMP_eq {β : Type*} [AddCommMonoid β]
    (lam : DisaggTeamRoute P M →₀ ℕ)
    (g : TeamRoute P M → ℕ → β) (hg0 : ∀ tr, g tr 0 = 0)
    (hg_add : ∀ tr a b, g tr (a + b) = g tr a + g tr b) :
    (projectToAMP P M lam).sum g = lam.sum fun dtr v ↦ g dtr.teamRoute v := by
  classical
  let _ : DecidableEq (TeamRoute P M) := Classical.typeDecidableEq _
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun tr _ ↦ hg0 tr),
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun dtr _ ↦ hg0 dtr.teamRoute)]
  have hterm : ∀ tr : TeamRoute P M,
      g tr (projectToAMP P M lam tr) =
        ∑ dtr : DisaggTeamRoute P M, if dtr.teamRoute = tr then g tr (lam dtr) else 0 := by
    intro tr
    rw [projectToAMP_apply]
    rw [Finsupp.sum_of_support_subset lam (Finset.subset_univ _)
      (fun dtr v ↦ if dtr.teamRoute = tr then v else 0) (fun dtr _ ↦ by simp)]
    induction (Finset.univ : Finset (DisaggTeamRoute P M)) using Finset.induction_on with
    | empty => simp [hg0 tr]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hg_add, ih]
      split_ifs <;> simp [hg0 tr]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dtr _ ↦ ?_
  rw [Finset.sum_eq_single dtr.teamRoute]
  · simp
  · intro tr _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact absurd (Finset.mem_univ dtr.teamRoute) hnot

private lemma sum_projectToAMPLP_eq (lam : DisaggTeamRoute P M →₀ ℝ)
    (g : TeamRoute P M → ℝ → ℝ) (hg0 : ∀ tr, g tr 0 = 0)
    (hg_add : ∀ tr a b, g tr (a + b) = g tr a + g tr b) :
    (projectToAMPLP P M lam).sum g = lam.sum fun dtr v ↦ g dtr.teamRoute v := by
  classical
  let _ : DecidableEq (TeamRoute P M) := Classical.typeDecidableEq _
  let _ : Fintype (TeamRoute P M) := Fintype.ofFinite (TeamRoute P M)
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun tr _ ↦ hg0 tr),
    Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun dtr _ ↦ hg0 dtr.teamRoute)]
  have hterm : ∀ tr : TeamRoute P M,
      g tr (projectToAMPLP P M lam tr) =
        ∑ dtr : DisaggTeamRoute P M, if dtr.teamRoute = tr then g tr (lam dtr) else 0 := by
    intro tr
    rw [projectToAMPLP_apply]
    rw [Finsupp.sum_of_support_subset lam (Finset.subset_univ _)
      (fun dtr v ↦ if dtr.teamRoute = tr then v else 0) (fun dtr _ ↦ by simp)]
    induction (Finset.univ : Finset (DisaggTeamRoute P M)) using Finset.induction_on with
    | empty => simp [hg0 tr]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hg_add, ih]
      split_ifs <;> simp [hg0 tr]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun dtr _ ↦ ?_
  rw [Finset.sum_eq_single dtr.teamRoute]
  · simp
  · intro tr _ hne
    simp [Ne.symm hne]
  · intro hnot
    exact absurd (Finset.mem_univ dtr.teamRoute) hnot

/-- Objective preservation under DMP-to-AMP projection (Appendix F):
$\sum_{(r,q) \in \mathcal{R}} \mathbb{E}(c^r) \hat{\lambda}^r_q =
\sum_{(r,q,s) \in \mathcal{R}^{\mathrm{D}}} \mathbb{E}(c^r) \bar{\lambda}^r_{q,s}$. -/
theorem ampObj_projectToAMP (lam : DisaggTeamRoute P M →₀ ℕ) :
    ampObj P M (projectToAMP P M lam) = dmpObj P M lam := by
  rw [ampObj_def, dmpObj_def]
  exact sum_projectToAMP_eq P M lam _ (fun _ ↦ by simp) (fun tr a b ↦ by push_cast; ring)

/-- Objective preservation under continuous DMP-LP-to-AMP-LP projection. -/
theorem ampLPObj_projectToAMPLP (lam : DisaggTeamRoute P M →₀ ℝ) :
    ampLPObj P M (projectToAMPLP P M lam) = dmpLPObj P M lam := by
  rw [ampLPObj_def, dmpLPObj_def]
  exact sum_projectToAMPLP_eq P M lam _ (fun _ ↦ by simp) (fun tr a b ↦ by ring)

/-- Appendix F Theorem 4 & Corollary 2: every feasible integer DMP solution projects to a
feasible integer AMP solution with identical objective value. -/
theorem isFeasibleAMP_projectToAMP {lam : DisaggTeamRoute P M →₀ ℕ}
    (hfeas : IsFeasibleDMP P M lam) :
    IsFeasibleAMP P M (projectToAMP P M lam) := by
  classical
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  rw [isFeasibleDMP_def] at hfeas
  rw [isFeasibleAMP_def]
  rcases hfeas with ⟨hcov, hwork⟩
  refine ⟨fun i ↦ ?_, fun k τ hτ ↦ ?_⟩
  · have hcov_eq :
        ((projectToAMP P M lam).sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) =
          lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0 := by
      refine sum_projectToAMP_eq P M lam _ (fun _ ↦ by simp) (fun tr a b ↦ ?_)
      split_ifs <;> simp
    rw [hcov_eq]
    exact hcov i
  · have hwork_eq :
        ((projectToAMP P M lam).sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v) =
          lam.sum fun dtr v ↦ aggWorkforceUsage P M dtr.teamRoute k τ * v :=
      sum_projectToAMP_eq P M lam _ (fun _ ↦ by simp) (fun tr a b ↦ by ring)
    rw [hwork_eq]
    have hstep1 :
        (lam.sum fun dtr v ↦ aggWorkforceUsage P M dtr.teamRoute k τ * v) ≤
          lam.sum fun dtr v ↦
            (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
              disaggWorkforceUsage P M dtr l τ) * v := by
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
      exact Finset.sum_le_sum fun dtr _ ↦
        Nat.mul_le_mul_right _ (aggWorkforceUsage_le_sum_disaggWorkforceUsage P M dtr k τ)
    have hstep2 :
        (lam.sum fun dtr v ↦
          (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
            disaggWorkforceUsage P M dtr l τ) * v) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
            lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr l τ * v := by
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
    have hstep3 :
        (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
          lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr l τ * v) ≤ P.cumSupply k := by
      rw [P.cumSupply_def]
      exact Finset.sum_le_sum fun l _ ↦ hwork l τ hτ
    exact (hstep1.trans_eq hstep2).trans hstep3

/-- Continuous projection of a feasible DMP-LP solution into a nonnegative AMP-LP solution. -/
theorem isFeasibleAMPLP_projectToAMPLP {lam : DisaggTeamRoute P M →₀ ℝ}
    (hfeas : IsFeasibleDMPLP P M lam) :
    IsFeasibleAMPLP P M (projectToAMPLP P M lam) := by
  classical
  let _ : DecidableEq (TeamRoute P M) := Classical.typeDecidableEq _
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  rw [isFeasibleDMPLP_def] at hfeas
  rw [isFeasibleAMPLP_def]
  rcases hfeas with ⟨hnonneg, hcov, hwork⟩
  refine ⟨fun tr ↦ ?_, fun i ↦ ?_, fun k τ hτ ↦ ?_⟩
  · rw [projectToAMPLP_apply]
    rw [Finsupp.sum_of_support_subset lam (Finset.subset_univ _)
      (fun dtr v ↦ if dtr.teamRoute = tr then v else 0) (fun dtr _ ↦ by simp)]
    refine Finset.sum_nonneg fun dtr _ ↦ ?_
    split_ifs
    · exact hnonneg dtr
    · exact le_rfl
  · have hcov_eq :
        ((projectToAMPLP P M lam).sum fun tr v ↦ if i ∈ tr.route.taskSet then v else 0) =
          lam.sum fun dtr v ↦ if i ∈ dtr.teamRoute.route.taskSet then v else 0 := by
      refine sum_projectToAMPLP_eq P M lam _ (fun _ ↦ by simp) (fun tr a b ↦ ?_)
      split_ifs <;> simp
    rw [hcov_eq]
    exact hcov i
  · have hwork_eq :
        ((projectToAMPLP P M lam).sum fun tr v ↦ (aggWorkforceUsage P M tr k τ : ℝ) * v) =
          lam.sum fun dtr v ↦ (aggWorkforceUsage P M dtr.teamRoute k τ : ℝ) * v :=
      sum_projectToAMPLP_eq P M lam _ (fun _ ↦ by simp) (fun tr a b ↦ by ring)
    rw [hwork_eq]
    have hstep1 :
        (lam.sum fun dtr v ↦ (aggWorkforceUsage P M dtr.teamRoute k τ : ℝ) * v) ≤
          lam.sum fun dtr v ↦
            (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
              (disaggWorkforceUsage P M dtr l τ : ℝ)) * v := by
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
      refine Finset.sum_le_sum fun dtr _ ↦ mul_le_mul_of_nonneg_right ?_ (hnonneg dtr)
      exact_mod_cast aggWorkforceUsage_le_sum_disaggWorkforceUsage P M dtr k τ
    have hstep2 :
        (lam.sum fun dtr v ↦
          (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
            (disaggWorkforceUsage P M dtr l τ : ℝ)) * v) =
          ∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
            lam.sum fun dtr v ↦ (disaggWorkforceUsage P M dtr l τ : ℝ) * v := by
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
    have hstep3 :
        (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
          lam.sum fun dtr v ↦ (disaggWorkforceUsage P M dtr l τ : ℝ) * v) ≤
            (P.cumSupply k : ℝ) := by
      rw [P.cumSupply_def, Nat.cast_sum]
      exact Finset.sum_le_sum fun l _ ↦ hwork l τ hτ
    exact (hstep1.trans_eq hstep2).trans hstep3

/-- Sharp repair for Appendix F Remark 1: if a feasible DMP-LP solution satisfies
$\sum_{s \in \mathcal{S}_q} \bar{\lambda}^r_{q,s} \le 1$ for every $(r, q) \in \mathcal{R}$, its
projection `projectToAMPLP P M lam` is feasible for $[0, 1]$-AMP-LP with identical objective
value. -/
theorem isFeasibleUnitAMPLP_projectToAMPLP_of_le_one {lam : DisaggTeamRoute P M →₀ ℝ}
    (hfeas : IsFeasibleDMPLP P M lam)
    (hle : ∀ tr : TeamRoute P M, projectToAMPLP P M lam tr ≤ 1) :
    IsFeasibleUnitAMPLP P M (projectToAMPLP P M lam) :=
  (isFeasibleUnitAMPLP_def ..).mpr ⟨isFeasibleAMPLP_projectToAMPLP P M hfeas, hle⟩

end DMPDominance

/-! ### Counterexample to Appendix F Remark 1 (`\hat{\lambda}^r_q \in [0, 1]`) -/

section Remark1Counterexample

private def remark1Problem : TaskRoutingProblem where
  numTasks := 1
  numSkills := 2
  numProfiles := 1
  numBins := 1
  supply := fun _ ↦ 1
  supply_pos := fun _ ↦ Nat.zero_lt_one
  req := fun _ k ↦ if k.1 = 0 then 1 else 0
  req_antitone := by
    intro _ k₁ k₂ hk
    fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  compatProfiles := fun _ ↦ {0}
  compatProfiles_nonempty := fun _ ↦ ⟨0, by simp⟩
  procTime := fun _ _ ↦ 2
  procTime_pos := fun _ _ ↦ by omega
  earliestStart := fun _ ↦ 0
  latestFinish := fun _ ↦ 3
  extLatestFinish := fun _ ↦ 3
  es_le_lf := fun _ ↦ by omega
  lf_le_ext := fun _ ↦ le_rfl
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  horizon := Finset.range 5
  binSet := fun _ ↦ Finset.range 5
  binOf := fun _ ↦ 0
  binSet_subset := fun _ ↦ Finset.Subset.refl _
  mem_binSet_iff := fun _ hτ b ↦ ⟨fun _ ↦ Subsingleton.elim 0 b, fun _ ↦ hτ⟩
  minServiceLevel := 1
  alpha_nonneg := zero_le_one
  alpha_le_one := le_rfl
  workforceQuantile := 1
  gamma_nonneg := zero_le_one
  gamma_le_one := le_rfl

private abbrev r1Task0 : Fin remark1Problem.numTasks := ⟨0, Nat.zero_lt_one⟩
private abbrev r1Prof0 : Fin remark1Problem.numProfiles := ⟨0, Nat.zero_lt_one⟩
private abbrev r1Skill0 : Fin remark1Problem.numSkills := ⟨0, Nat.zero_lt_two⟩
private abbrev r1Skill1 : Fin remark1Problem.numSkills := ⟨1, Nat.one_lt_two⟩

private noncomputable def remark1Travel : StochasticTravelModel remark1Problem where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun _ _ _ ↦ FinDist.dirac 0

private lemma remark1_travelTimeDist_distinct (b : Fin remark1Problem.numBins)
    {u v : remark1Problem.Location} (huv : u ≠ v) :
    remark1Travel.travelTimeDist b u v = FinDist.dirac 1 := by
  apply FinDist.ext_prob
  intro n
  rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
  simp [remark1Travel, huv]

private lemma remark1_step_dist_depot (tl : ℕ) (i : Fin remark1Problem.numTasks) :
    (remark1Travel.stepTimingState r1Prof0
      (StochasticTravelModel.initTimingState remark1Problem tl) i).dist =
      FinDist.dirac (tl + 3) := by
  rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
  dsimp only
  rw [remark1_travelTimeDist_distinct (huv := by simp)]
  apply FinDist.ext_prob
  intro n
  rw [FinDist.stepDist_eq_map_add, FinDist.prob_map]
  simp only [FinDist.support_add, FinDist.support_dirac]
  have himg : Finset.image₂ (· + ·) ({tl} : Finset ℕ) ({1} : Finset ℕ) = {tl + 1} := by
    ext x; simp
  rw [himg, Finset.sum_singleton]
  have hadd : ((FinDist.dirac tl).add (FinDist.dirac 1)).prob (tl + 1) = 1 := by
    rw [FinDist.prob_add]
    simp
  rw [hadd, FinDist.prob_dirac]
  simp [remark1Problem]

private lemma remark1_step_qTime_depot (tl : ℕ) (i : Fin remark1Problem.numTasks) :
    (remark1Travel.stepTimingState r1Prof0
      (StochasticTravelModel.initTimingState remark1Problem tl) i).qTime = tl + 3 := by
  rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
    StochasticTravelModel.quantileTravelTime_def]
  dsimp only
  rw [remark1_travelTimeDist_distinct (huv := by simp)]
  have h1 : (FinDist.dirac 1).quantile remark1Problem.workforceQuantile = 1 := by
    have hq : remark1Problem.workforceQuantile = 1 := rfl
    rw [hq, FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
  rw [h1]
  simp [remark1Problem]

private noncomputable def remark1TeamRoute : TeamRoute remark1Problem remark1Travel where
  route := ⟨[r1Task0], by simp⟩
  profile := r1Prof0
  leaveTime := 0
  feasible := by
    rw [isFeasibleTeamRoute_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Route.isElementary_def]
      exact List.nodup_singleton r1Task0
    · rw [TaskRoutingProblem.mem_routeProfiles_iff]
      intro i _
      dsimp only [remark1Problem, r1Prof0]
      exact Finset.mem_singleton_self 0
    · simp only [StochasticTravelModel.routeReturnTime_def,
        StochasticTravelModel.routeFinalTaskState_def,
        StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
        StochasticTravelModel.quantileTravelTime_def]
      rw [remark1_step_qTime_depot,
        remark1_travelTimeDist_distinct
          (huv := by rw [StochasticTravelModel.stepTimingState_def]; simp)]
      have hq : remark1Problem.workforceQuantile = 1 := rfl
      rw [hq, FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
      intro τ hτ
      rw [Finset.mem_Icc] at hτ
      dsimp only [remark1Problem]
      rw [Finset.mem_range]
      omega
    · intro rec hrec
      have hrec_eq : rec = ⟨r1Task0,
          (remark1Travel.stepTimingState r1Prof0
            (StochasticTravelModel.initTimingState remark1Problem 0) r1Task0).dist,
          (remark1Travel.stepTimingState r1Prof0
            (StochasticTravelModel.initTimingState remark1Problem 0) r1Task0).qTime⟩ := by
        simpa [StochasticTravelModel.routeStepRecords_def] using hrec
      subst hrec_eq
      rw [remark1_step_dist_depot]
      refine ⟨?_, ?_⟩
      · rw [satisfiesChanceConstraint_def, FinDist.cdf_dirac]
        simp [remark1Problem]
      · rw [satisfiesExtTimeWindow_iff_forall_support]
        intro t ht
        rw [FinDist.support_dirac, Finset.mem_singleton] at ht
        subst ht
        simp [remark1Problem]

private lemma remark1_teamRoute_unique (tr : TeamRoute remark1Problem remark1Travel) :
    tr = remark1TeamRoute := by
  have hnt : remark1Problem.numTasks = 1 := rfl
  have hnp : remark1Problem.numProfiles = 1 := rfl
  have hprof : tr.profile = r1Prof0 := Fin.ext (by have := tr.profile.2; omega)
  have helem : tr.route.tasks.Nodup := (tr.route.isElementary_def).mp tr.isElementary
  have hfeas := tr.stepRecords_feasible
  rw [StochasticTravelModel.routeStepRecords_def] at hfeas
  cases htasks : tr.route.tasks with
  | nil => exact absurd htasks tr.route.tasks_ne_nil
  | cons i₀ rest =>
    rw [htasks] at helem hfeas
    have hi₀ : i₀ = r1Task0 := Fin.ext (by have := i₀.2; omega)
    subst hi₀
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons i₁ rest' =>
        exfalso
        have hi₁ : i₁ = r1Task0 := Fin.ext (by have := i₁.2; omega)
        subst hi₁
        rw [List.nodup_cons] at helem
        exact helem.1 (List.mem_cons_self ..)
    subst hrest
    have hrec₀ :
        ⟨r1Task0, (remark1Travel.stepTimingState tr.profile
            (StochasticTravelModel.initTimingState remark1Problem tr.leaveTime) r1Task0).dist,
          (remark1Travel.stepTimingState tr.profile
            (StochasticTravelModel.initTimingState remark1Problem tr.leaveTime) r1Task0).qTime⟩ ∈
          (remark1Travel.evalTaskSteps tr.profile
            (StochasticTravelModel.initTimingState remark1Problem tr.leaveTime) [r1Task0]).1 := by
      simp
    have hw₀ := (satisfiesExtTimeWindow_iff_forall_support remark1Problem r1Task0 _).mp
      (hfeas _ hrec₀).2
    rw [hprof, remark1_step_dist_depot] at hw₀
    have htl0 : tr.leaveTime = 0 := by
      have h3 := hw₀ (tr.leaveTime + 3) (by simp)
      simp [remark1Problem] at h3
      omega
    have hroute : tr.route = remark1TeamRoute.route := by
      apply Route.ext
      rw [htasks]
      rfl
    exact TeamRoute.ext hroute hprof htl0

private lemma sum_r1Skills (f : Fin remark1Problem.numSkills → ℕ) :
    (∑ k : Fin remark1Problem.numSkills, f k) = f r1Skill0 + f r1Skill1 := by
  have huniv : (Finset.univ : Finset (Fin remark1Problem.numSkills)) = {r1Skill0, r1Skill1} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hns : remark1Problem.numSkills = 2 := rfl
    have hk : k.1 < 2 := by have := k.2; omega
    omega
  rw [huniv, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)]

private noncomputable def remark1Disagg1 : DisaggTeamRoute remark1Problem remark1Travel where
  teamRoute := remark1TeamRoute
  skillComp := fun k ↦ if k.1 = 0 then 1 else 0
  isAssignable := by
    rw [isAssignableSkillComp_def]
    refine ⟨?_, ?_⟩
    · rw [sum_r1Skills]
      simp [remark1Problem]
    · intro k'
      rw [Finset.sum_filter, sum_r1Skills]
      have hns : remark1Problem.numSkills = 2 := rfl
      have hk' : k'.1 < 2 := by have := k'.2; omega
      simp only [remark1Problem, r1Skill0, r1Skill1]
      split_ifs <;> omega

private noncomputable def remark1Disagg2 : DisaggTeamRoute remark1Problem remark1Travel where
  teamRoute := remark1TeamRoute
  skillComp := fun k ↦ if k.1 = 1 then 1 else 0
  isAssignable := by
    rw [isAssignableSkillComp_def]
    refine ⟨?_, ?_⟩
    · rw [sum_r1Skills]
      simp [remark1Problem]
    · intro k'
      rw [Finset.sum_filter, sum_r1Skills]
      have hns : remark1Problem.numSkills = 2 := rfl
      have hk' : k'.1 < 2 := by have := k'.2; omega
      simp only [remark1Problem, r1Skill0, r1Skill1]
      split_ifs <;> omega

private lemma remark1Disagg1_usage (k : Fin remark1Problem.numSkills) (τ : ℕ) :
    disaggWorkforceUsage remark1Problem remark1Travel remark1Disagg1 k τ ≤
      if k.1 = 0 then 1 else 0 := by
  rw [disaggWorkforceUsage_def]
  by_cases h : remark1Disagg1.teamRoute.leaveTime ≤ τ ∧
      τ ≤ remark1Disagg1.teamRoute.returnTime
  · simp only [h]
    exact le_rfl
  · simp only [h, ↓reduceIte]
    exact Nat.zero_le _

private lemma remark1Disagg2_usage (k : Fin remark1Problem.numSkills) (τ : ℕ) :
    disaggWorkforceUsage remark1Problem remark1Travel remark1Disagg2 k τ ≤
      if k.1 = 1 then 1 else 0 := by
  rw [disaggWorkforceUsage_def]
  by_cases h : remark1Disagg2.teamRoute.leaveTime ≤ τ ∧
      τ ≤ remark1Disagg2.teamRoute.returnTime
  · simp only [h]
    exact le_rfl
  · simp only [h, ↓reduceIte]
    exact Nat.zero_le _

/-- Counterexample to Appendix F Remark 1 (and the `[0, 1]` claim in the proof of Theorem 4):
there exists a feasible binary DMP (and `[0, 1]`-DMP-LP) solution `lam` on an instance with
strictly positive travel times on all distinct arcs whose projection `projectToAMPLP` assigns
value `2 ∉ [0, 1]` to `tr`, and no `[0, 1]`-valued AMP-LP solution can match its objective
value. -/
theorem remark1_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (_ : ∀ u v, u ≠ v → 0 < M.detTravelTime u v)
      (tr : TeamRoute P M)
      (lam : DisaggTeamRoute P M →₀ ℕ)
      (lamLP : DisaggTeamRoute P M →₀ ℝ),
      IsFeasibleDMP P M lam ∧
      (∀ dtr, lam dtr ≤ 1) ∧
      IsFeasibleUnitDMPLP P M lamLP ∧
      1 < projectToAMPLP P M lamLP tr ∧
      ∀ lamAMP : TeamRoute P M →₀ ℝ,
        IsFeasibleUnitAMPLP P M lamAMP →
        ampLPObj P M lamAMP ≠ dmpLPObj P M lamLP := by
  classical
  let _ : DecidableEq (TeamRoute remark1Problem remark1Travel) := Classical.typeDecidableEq _
  have hnt : remark1Problem.numTasks = 1 := rfl
  have hns : remark1Problem.numSkills = 2 := rfl
  have hne : remark1Disagg1 ≠ remark1Disagg2 := by
    intro h
    have h0 := congrFun (congrArg DisaggTeamRoute.skillComp h) r1Skill0
    simp [remark1Disagg1, remark1Disagg2, r1Skill0] at h0
  let lam : DisaggTeamRoute remark1Problem remark1Travel →₀ ℕ :=
    Finsupp.single remark1Disagg1 1 + Finsupp.single remark1Disagg2 1
  let lamLP : DisaggTeamRoute remark1Problem remark1Travel →₀ ℝ :=
    Finsupp.single remark1Disagg1 1 + Finsupp.single remark1Disagg2 1
  have hlam1 : lam remark1Disagg1 = 1 := by simp [lam, hne]
  have hlam2 : lam remark1Disagg2 = 1 := by simp [lam, Ne.symm hne]
  have hlam_other : ∀ dtr, dtr ≠ remark1Disagg1 → dtr ≠ remark1Disagg2 → lam dtr = 0 := by
    intro dtr h1 h2; simp [lam, Ne.symm h1, Ne.symm h2]
  have hlamLP1 : lamLP remark1Disagg1 = 1 := by simp [lamLP, hne]
  have hlamLP2 : lamLP remark1Disagg2 = 1 := by simp [lamLP, Ne.symm hne]
  have hlamLP_other : ∀ dtr, dtr ≠ remark1Disagg1 → dtr ≠ remark1Disagg2 → lamLP dtr = 0 := by
    intro dtr h1 h2; simp [lamLP, Ne.symm h1, Ne.symm h2]
  have hsupp : lam.support ⊆ {remark1Disagg1, remark1Disagg2} := by
    intro dtr hdtr
    rw [Finsupp.mem_support_iff] at hdtr
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    exact hdtr (hlam_other dtr hnot.1 hnot.2)
  have hsuppLP : lamLP.support ⊆ {remark1Disagg1, remark1Disagg2} := by
    intro dtr hdtr
    rw [Finsupp.mem_support_iff] at hdtr
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hnot
    push Not at hnot
    exact hdtr (hlamLP_other dtr hnot.1 hnot.2)
  have hsup_eq : ∀ k : Fin remark1Problem.numSkills, remark1Problem.supply k = 1 := fun _ ↦ rfl
  have hfeasDMP : IsFeasibleDMP remark1Problem remark1Travel lam := by
    rw [isFeasibleDMP_def]
    refine ⟨fun i ↦ ?_, fun k τ _ ↦ ?_⟩
    · have hi : i = r1Task0 := Fin.ext (by have := i.2; omega)
      subst hi
      rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; simp),
        Finset.sum_pair hne, hlam1, hlam2]
      simp [remark1Disagg1, remark1Disagg2, remark1TeamRoute, r1Task0]
    · rw [Finsupp.sum_of_support_subset _ hsupp _ (by intro _ _; simp),
        Finset.sum_pair hne, hlam1, hlam2, hsup_eq]
      have h1 := remark1Disagg1_usage k τ
      have h2 := remark1Disagg2_usage k τ
      have hk : k.1 < 2 := by have := k.2; omega
      by_cases hk0 : k.1 = 0
      · simp only [hk0, ↓reduceIte] at h1
        simp only [show k.1 ≠ 1 by omega, ↓reduceIte] at h2
        omega
      · simp only [hk0, ↓reduceIte] at h1
        simp only [show k.1 = 1 by omega, ↓reduceIte] at h2
        omega
  have hfeasUnitLP : IsFeasibleUnitDMPLP remark1Problem remark1Travel lamLP := by
    rw [isFeasibleUnitDMPLP_def, isFeasibleDMPLP_def]
    refine ⟨⟨fun dtr ↦ ?_, fun i ↦ ?_, fun k τ _ ↦ ?_⟩, fun dtr ↦ ?_⟩
    · by_cases h1 : dtr = remark1Disagg1
      · rw [h1, hlamLP1]; exact zero_le_one
      · by_cases h2 : dtr = remark1Disagg2
        · rw [h2, hlamLP2]; exact zero_le_one
        · rw [hlamLP_other dtr h1 h2]
    · have hi : i = r1Task0 := Fin.ext (by have := i.2; omega)
      subst hi
      rw [Finsupp.sum_of_support_subset _ hsuppLP _ (by intro _ _; simp),
        Finset.sum_pair hne, hlamLP1, hlamLP2]
      simp [remark1Disagg1, remark1Disagg2, remark1TeamRoute, r1Task0]
    · rw [Finsupp.sum_of_support_subset _ hsuppLP _ (by intro _ _; simp),
        Finset.sum_pair hne, hlamLP1, hlamLP2, hsup_eq]
      have h1 := remark1Disagg1_usage k τ
      have h2 := remark1Disagg2_usage k τ
      have hk : k.1 < 2 := by have := k.2; omega
      have hnat : disaggWorkforceUsage remark1Problem remark1Travel remark1Disagg1 k τ +
          disaggWorkforceUsage remark1Problem remark1Travel remark1Disagg2 k τ ≤ 1 := by
        by_cases hk0 : k.1 = 0
        · simp only [hk0, ↓reduceIte] at h1
          simp only [show k.1 ≠ 1 by omega, ↓reduceIte] at h2
          omega
        · simp only [hk0, ↓reduceIte] at h1
          simp only [show k.1 = 1 by omega, ↓reduceIte] at h2
          omega
      have hreal : ((disaggWorkforceUsage remark1Problem remark1Travel remark1Disagg1 k τ +
          disaggWorkforceUsage remark1Problem remark1Travel remark1Disagg2 k τ : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith [show (↑(1 : ℕ) : ℝ) = 1 from Nat.cast_one]
    · by_cases h1 : dtr = remark1Disagg1
      · rw [h1, hlamLP1]
      · by_cases h2 : dtr = remark1Disagg2
        · rw [h2, hlamLP2]
        · rw [hlamLP_other dtr h1 h2]; exact zero_le_one
  have hproj_gt : 1 < projectToAMPLP remark1Problem remark1Travel lamLP remark1TeamRoute := by
    rw [projectToAMPLP_apply]
    rw [Finsupp.sum_of_support_subset lamLP hsuppLP
      (fun dtr v ↦ if dtr.teamRoute = remark1TeamRoute then v else 0) (fun dtr _ ↦ by simp)]
    rw [Finset.sum_pair hne, hlamLP1, hlamLP2]
    simp [remark1Disagg1, remark1Disagg2]
  have hcost_eq :
      expectedRouteCost remark1Problem remark1Travel remark1TeamRoute.route
        remark1TeamRoute.profile remark1TeamRoute.leaveTime = 1 := by
    rw [expectedRouteCost_def]
    simp only [StochasticTravelModel.routeStepRecords_def, remark1TeamRoute,
      StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [remark1_step_dist_depot, taskExpectedCost_def, FinDist.expect_dirac]
    have hef : remark1Problem.earliestPossibleFinish r1Task0 = 2 := by
      rw [TaskRoutingProblem.earliestPossibleFinish_def]
      simp [remark1Problem]
    rw [hef]
    have hpen : remark1Problem.delayPenalty r1Task0 3 = 0 :=
      remark1Problem.delayPenalty_of_le r1Task0 (by simp [remark1Problem])
    rw [hpen]
    have hw1 : remark1Problem.weight r1Task0 = 1 := rfl
    rw [hw1]
    norm_num
  have hpos_det : ∀ u v, u ≠ v → 0 < remark1Travel.detTravelTime u v := by
    intro u v huv
    simp [remark1Travel, huv]
  refine ⟨remark1Problem, remark1Travel, hpos_det, remark1TeamRoute, lam, lamLP,
    hfeasDMP, fun dtr ↦ ?_, hfeasUnitLP, hproj_gt, fun lamAMP hunit heq ↦ ?_⟩
  · by_cases h1 : dtr = remark1Disagg1
    · rw [h1, hlam1]
    · by_cases h2 : dtr = remark1Disagg2
      · rw [h2, hlam2]
      · rw [hlam_other dtr h1 h2]; exact Nat.zero_le 1
  · have hdmp_val : dmpLPObj remark1Problem remark1Travel lamLP = 2 := by
      rw [dmpLPObj_def, Finsupp.sum_of_support_subset _ hsuppLP _ (by intro _ _; simp),
        Finset.sum_pair hne, hlamLP1, hlamLP2]
      simp only [remark1Disagg1, remark1Disagg2, hcost_eq]
      norm_num
    have hamp_le : ampLPObj remark1Problem remark1Travel lamAMP ≤ 1 := by
      let _ : Fintype (TeamRoute remark1Problem remark1Travel) := Fintype.ofFinite _
      have huniv : (Finset.univ : Finset (TeamRoute remark1Problem remark1Travel)) =
          {remark1TeamRoute} := by
        ext tr
        simp [remark1_teamRoute_unique tr]
      rw [ampLPObj_def,
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp),
        huniv, Finset.sum_singleton, hcost_eq, one_mul]
      exact ((isFeasibleUnitAMPLP_def ..).mp hunit).2 remark1TeamRoute
    linarith

end Remark1Counterexample

end Papers.arxiv_2405_20912
