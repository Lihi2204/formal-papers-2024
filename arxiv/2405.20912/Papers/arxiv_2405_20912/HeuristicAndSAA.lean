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

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2405_20912.Defs
public import Papers.arxiv_2405_20912.FinDist
public import Papers.arxiv_2405_20912.MasterProblems
public import Papers.arxiv_2405_20912.StochasticOrder
public import Papers.arxiv_2405_20912.StochasticTiming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Early Termination Heuristic, Non-Unique Backward Extension, and SAA Stopping Criterion

Formalization under standard Lean axioms of the early termination heuristic from Section 5.7,
the uncountable backward label-extension non-uniqueness
example from Appendix G, and the Sample Average Approximation
(SAA) scenario-count stopping criterion from Appendix K (Eq. (52)) of Hagn, Kolisch,
Dall'Olio, and Weltge (`arXiv:2405.20912v6`).

## Main declarations

- `Papers.arxiv_2405_20912.heuristicColumnSet`,
  `Papers.arxiv_2405_20912.isFeasibleDRMP_heuristic_of_rDmp`,
  `Papers.arxiv_2405_20912.isFeasibleAMP_of_heuristicDMP`,
  `Papers.arxiv_2405_20912.heuristic_feasible_of_singleSkill_rAmp`: heuristic disaggregated
  column pool $\mathcal{R}^{\mathrm{D},\mathrm{H}}$ and primal feasibility transfers between ARMP,
  DRMP, DMP, and AMP.
- `Papers.arxiv_2405_20912.example4TravelDist`,
  `Papers.arxiv_2405_20912.backwardCandDist`,
  `Papers.arxiv_2405_20912.backward_extension_uncountable`: continuum family of distinct
  predecessor finish-time distributions collapsing under hard-time-window left truncation to the
  same target finish-time distribution, both with zero processing time and inside a genuine
  `TaskRoutingProblem` / `StochasticTravelModel` (`procTime > 0`).
- `Papers.arxiv_2405_20912.saaBatchAvg`, `Papers.arxiv_2405_20912.saaGrandAvg`,
  `Papers.arxiv_2405_20912.saaSampleStdDev`, `Papers.arxiv_2405_20912.saaCIHalfWidth`,
  `Papers.arxiv_2405_20912.saaNormalQuantile95`, `Papers.arxiv_2405_20912.saaCIHalfWidth95`,
  `Papers.arxiv_2405_20912.SatisfiesSAACriterion`,
  `Papers.arxiv_2405_20912.SatisfiesSAACriterion95`,
  `Papers.arxiv_2405_20912.saa_hybrid_criterion_prevents_false_rejection`: SAA batch statistics,
  canonical standard normal $0.975$-quantile $\phi(0.975)$ via
  `ProbabilityTheory.stdNormalQuantile`, domain-guarded (`0 < N` and `1 < M`) hybrid stopping
  criterion, and proof that pure relative (`0.05 * grand`) and pure absolute (`0.5`) criteria
  falsely reject stable scenario counts at the `[0, 250]` objective endpoints.

## Source correspondence

- `sections/solution_approach.tex`, `sections/appendix.tex` (Section 5.7, Appendix K, Eq. (52),
  `arXiv:2405.20912v6`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Section 5.7: Early Termination Heuristic (`\mathcal{R}^{\mathrm{D},\mathrm{H}}`) -/

section HeuristicProcedure

variable (P : TaskRoutingProblem) (M : StochasticTravelModel P)

/-- Heuristic disaggregated column pool $\mathcal{R}^{\mathrm{D},\mathrm{H}}$ expanding every
team route in `rAmp` or underlying `rDmp` across all assignable skill compositions. -/
noncomputable def heuristicColumnSet (rAmp : Finset (TeamRoute P M))
    (rDmp : Finset (DisaggTeamRoute P M)) : Finset (DisaggTeamRoute P M) :=
  let _ := Fintype.ofFinite (DisaggTeamRoute P M)
  @Finset.filter _
    (fun dtr ↦ dtr.teamRoute ∈ rAmp ∨ ∃ dtr' ∈ rDmp, dtr'.teamRoute = dtr.teamRoute)
    (Classical.decPred _) Finset.univ

theorem heuristicColumnSet_def (rAmp : Finset (TeamRoute P M))
    (rDmp : Finset (DisaggTeamRoute P M)) :
    heuristicColumnSet P M rAmp rDmp =
      let _ := Fintype.ofFinite (DisaggTeamRoute P M)
      @Finset.filter _
        (fun dtr ↦ dtr.teamRoute ∈ rAmp ∨ ∃ dtr' ∈ rDmp, dtr'.teamRoute = dtr.teamRoute)
        (Classical.decPred _) Finset.univ := by rfl

@[grind =]
theorem mem_heuristicColumnSet_iff (rAmp : Finset (TeamRoute P M))
    (rDmp : Finset (DisaggTeamRoute P M)) (dtr : DisaggTeamRoute P M) :
    dtr ∈ heuristicColumnSet P M rAmp rDmp ↔
      dtr.teamRoute ∈ rAmp ∨ ∃ dtr' ∈ rDmp, dtr'.teamRoute = dtr.teamRoute := by
  let _ := dtr.teamRoute
  rw [heuristicColumnSet_def P M rAmp rDmp, @Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Every already-generated DRMP column in `rDmp` belongs to `heuristicColumnSet`. -/
theorem subset_heuristicColumnSet (rAmp : Finset (TeamRoute P M))
    (rDmp : Finset (DisaggTeamRoute P M)) : rDmp ⊆ heuristicColumnSet P M rAmp rDmp :=
  fun dtr hdtr ↦ (mem_heuristicColumnSet_iff P M rAmp rDmp dtr).mpr (Or.inr ⟨dtr, hdtr, rfl⟩)

/-- Every aggregated column `tr ∈ rAmp` admits at least one disaggregated lift in
`heuristicColumnSet`. -/
theorem exists_mem_heuristicColumnSet_of_mem (rAmp : Finset (TeamRoute P M))
    (rDmp : Finset (DisaggTeamRoute P M)) {tr : TeamRoute P M} (htr : tr ∈ rAmp) :
    ∃ dtr ∈ heuristicColumnSet P M rAmp rDmp, dtr.teamRoute = tr := by
  obtain ⟨s, hs⟩ := P.skillComps_nonempty tr.profile
  rw [P.mem_skillComps_iff] at hs
  exact ⟨⟨tr, s, hs⟩, (mem_heuristicColumnSet_iff P M rAmp rDmp _).mpr (Or.inl htr), rfl⟩

/-- Any feasible DRMP solution over `rDmp` remains feasible over `heuristicColumnSet`. -/
theorem isFeasibleDRMP_heuristic_of_rDmp (rAmp : Finset (TeamRoute P M))
    (rDmp : Finset (DisaggTeamRoute P M)) {lam : DisaggTeamRoute P M →₀ ℝ}
    (hfeas : IsFeasibleDRMP P M rDmp lam) :
    IsFeasibleDRMP P M (heuristicColumnSet P M rAmp rDmp) lam := by
  rw [isFeasibleDRMP_def] at hfeas ⊢
  exact ⟨fun dtr hdtr ↦ hfeas.1 dtr fun hm ↦ hdtr (subset_heuristicColumnSet P M rAmp rDmp hm),
    hfeas.2⟩

/-- Any integer DMP solution supported on `heuristicColumnSet` projects to a feasible integer AMP
solution supported on `rAmp` and the underlying team routes of `rDmp`. -/
theorem isFeasibleAMP_of_heuristicDMP (rAmp : Finset (TeamRoute P M))
    (rDmp : Finset (DisaggTeamRoute P M)) {lam : DisaggTeamRoute P M →₀ ℕ}
    (hsupp : ∀ dtr, lam dtr ≠ 0 → dtr ∈ heuristicColumnSet P M rAmp rDmp)
    (hfeas : IsFeasibleDMP P M lam) :
    let lamAMP : TeamRoute P M →₀ ℕ := lam.mapDomain DisaggTeamRoute.teamRoute
    IsFeasibleAMP P M lamAMP ∧
      ∀ tr, lamAMP tr ≠ 0 → tr ∈ rAmp ∨ ∃ dtr' ∈ rDmp, dtr'.teamRoute = tr := by
  classical
  let _ : Fintype (DisaggTeamRoute P M) := Fintype.ofFinite (DisaggTeamRoute P M)
  intro lamAMP
  rcases (isFeasibleDMP_def P M lam).mp hfeas with ⟨hcov, hwork⟩
  refine ⟨?_, fun tr hnz ↦ ?_⟩
  · rw [isFeasibleAMP_def]
    refine ⟨fun i ↦ ?_, fun k τ hτ ↦ ?_⟩
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]
      exact hcov i
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
      have h1 : (lam.sum fun dtr v ↦ aggWorkforceUsage P M dtr.teamRoute k τ * v) ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
            lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr l τ * v := by
        rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)]
        refine (Finset.sum_le_sum fun dtr _ ↦ Nat.mul_le_mul_right _
          (aggWorkforceUsage_le_sum_disaggWorkforceUsage P M dtr k τ)).trans_eq ?_
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦
          (Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by intro _ _; simp)).symm
      have h2 :
          (∑ l ∈ Finset.univ.filter (fun l : Fin P.numSkills ↦ k ≤ l),
            lam.sum fun dtr v ↦ disaggWorkforceUsage P M dtr l τ * v) ≤ P.cumSupply k := by
        rw [P.cumSupply_def]; exact Finset.sum_le_sum fun l _ ↦ hwork l τ hτ
      exact h1.trans h2
  · obtain ⟨dtr, hdtr, rfl⟩ :=
      Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hnz))
    exact (mem_heuristicColumnSet_iff P M rAmp rDmp dtr).mp
      (hsupp dtr (Finsupp.mem_support_iff.mp hdtr))

/-- In the single-skill regime (`P.numSkills = 1`), any integer AMP solution supported on `rAmp`
lifts to an objective-preserving feasible integer DMP solution on `heuristicColumnSet`. -/
theorem heuristic_feasible_of_singleSkill_rAmp (hs1 : P.numSkills = 1)
    (rAmp : Finset (TeamRoute P M)) (rDmp : Finset (DisaggTeamRoute P M))
    {lam : TeamRoute P M →₀ ℕ} (hsupp : ∀ tr, lam tr ≠ 0 → tr ∈ rAmp)
    (hfeas : IsFeasibleAMP P M lam) :
    ∃ lamD : DisaggTeamRoute P M →₀ ℕ,
      (∀ dtr, lamD dtr ≠ 0 → dtr ∈ heuristicColumnSet P M rAmp rDmp) ∧
      IsFeasibleDMP P M lamD ∧ dmpObj P M lamD = ampObj P M lam := by
  classical
  let k0 : Fin P.numSkills := ⟨0, hs1 ▸ Nat.zero_lt_one⟩
  have hk_uniq : ∀ k : Fin P.numSkills, k = k0 := fun k ↦ Fin.ext (by have := k.2; omega)
  have hlift (tr : TeamRoute P M) :
      IsAssignableSkillComp (P.req tr.profile) (P.req tr.profile) := by
    rw [isAssignableSkillComp_def]
    have huniv : (Finset.univ : Finset (Fin P.numSkills)) = {k0} := by ext k; simp [hk_uniq k]
    have hk0_eq : k0 = 0 := Fin.ext (by simp [k0])
    refine ⟨by rw [huniv, Finset.sum_singleton, hk0_eq], fun k' ↦ ?_⟩
    have hk' := hk_uniq k'; subst hk'
    have hf : (Finset.univ.filter fun k : Fin P.numSkills ↦ k0 ≤ k) = {k0} := by
      ext k; simp [hk_uniq k]
    rw [hf, Finset.sum_singleton]
  let mkD : TeamRoute P M → DisaggTeamRoute P M := fun tr ↦ ⟨tr, P.req tr.profile, hlift tr⟩
  let lamD : DisaggTeamRoute P M →₀ ℕ := lam.mapDomain mkD
  rcases (isFeasibleAMP_def P M lam).mp hfeas with ⟨hcov, hwork⟩
  refine ⟨lamD, fun dtr hdtr ↦ ?_, ?_, ?_⟩
  · obtain ⟨tr, htr, rfl⟩ :=
      Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hdtr))
    exact (mem_heuristicColumnSet_iff P M rAmp rDmp (mkD tr)).mpr
      (Or.inl (hsupp tr (Finsupp.mem_support_iff.mp htr)))
  · rw [isFeasibleDMP_def]
    refine ⟨fun i ↦ ?_, fun k τ hτ ↦ ?_⟩
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]
      exact hcov i
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
      simp only [disaggWorkforceUsage_def]
      have hdis : (lam.sum fun tr v ↦ (if tr.leaveTime ≤ τ ∧ τ ≤ tr.returnTime then
          P.req tr.profile k else 0) * v) =
          lam.sum fun tr v ↦ aggWorkforceUsage P M tr k τ * v :=
        Finsupp.sum_congr fun tr _ ↦ by rw [aggWorkforceUsage_def]
      rw [hdis]
      have hk := hk_uniq k; subst hk
      have hsup_eq : P.cumSupply k0 = P.supply k0 := by
        rw [TaskRoutingProblem.cumSupply_def]
        have hf : (Finset.univ.filter fun l : Fin P.numSkills ↦ k0 ≤ l) = {k0} := by
          ext l; simp [hk_uniq l]
        rw [hf, Finset.sum_singleton]
      rw [← hsup_eq]; exact hwork k0 τ hτ
  · rw [dmpObj_def, ampObj_def,
      Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]

end HeuristicProcedure

/-! ### Appendix G: Non-Unique Backward Label Extension -/

section AppendixG

/-- Travel-time distribution $t_{v',v}$ equally supported on `{2, 3}` with probability `1 / 2`. -/
noncomputable def example4TravelDist : FinDist :=
  FinDist.ofFinset {2, 3} (fun n ↦ if n = 2 ∨ n = 3 then (1 : ℝ) / 2 else 0)
    (fun n _ ↦ by split_ifs <;> norm_num) (by rw [Finset.sum_pair (by omega)]; norm_num)
    (fun n hn ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn])

private lemma example4TravelDist_support : example4TravelDist.support = {2, 3} := by
  rw [example4TravelDist, FinDist.support_ofFinset]
  ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-- Predecessor finish-time family $F_{v'}$ supported on `{3, 4}` with $\mathbb{P}(F_{v'} = 3) = p$.
-/
noncomputable def backwardCandDist (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : FinDist :=
  FinDist.ofFinset {3, 4} (fun n ↦ if n = 3 then p else if n = 4 then 1 - p else 0)
    (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl
      · simp [hp.1]
      · simp; linarith [hp.2])
    (by rw [Finset.sum_pair (by omega)]; simp)
    (fun n hn ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn])

/-- Distinct parameters $p \in [0, 1]$ yield distinct distributions `backwardCandDist p hp`. -/
theorem backwardCandDist_injective :
    Function.Injective (fun a : Set.Icc (0 : ℝ) 1 ↦ backwardCandDist a.1 a.2) := by
  rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
  have hprob := congrArg (fun d : FinDist ↦ d.prob 3) heq
  dsimp only [backwardCandDist] at hprob
  rw [FinDist.prob_ofFinset, FinDist.prob_ofFinset] at hprob
  simp only [↓reduceIte] at hprob
  exact Subtype.ext hprob

private lemma backwardCandDist_support_subset (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (backwardCandDist p hp).support ⊆ {3, 4} := by
  rw [backwardCandDist, FinDist.support_ofFinset]; exact Finset.filter_subset _ _

private lemma stepDist_backwardCand_eq_dirac (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (proc : ℕ) :
    FinDist.stepDist (backwardCandDist p hp) example4TravelDist 10 proc =
      FinDist.dirac (10 + proc) := by
  apply FinDist.ext_prob; intro z
  rw [FinDist.stepDist_eq_map_add, FinDist.prob_map, FinDist.prob_dirac]
  have hall : ∀ arr ∈ ((backwardCandDist p hp).add example4TravelDist).support, arr ≤ 10 := by
    intro arr harr; rw [FinDist.support_add, Finset.mem_image₂] at harr
    obtain ⟨a, ha, t, ht, rfl⟩ := harr
    have ha' := backwardCandDist_support_subset p hp ha
    rw [example4TravelDist_support] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha' ht; omega
  by_cases hz : z = 10 + proc
  · subst hz; simp only [↓reduceIte]
    have hsum : (∑ arr ∈ ((backwardCandDist p hp).add example4TravelDist).support,
        if 10 + proc = max arr 10 + proc then
          ((backwardCandDist p hp).add example4TravelDist).prob arr else 0) =
        ∑ arr ∈ ((backwardCandDist p hp).add example4TravelDist).support,
          ((backwardCandDist p hp).add example4TravelDist).prob arr :=
      Finset.sum_congr rfl fun arr harr ↦ by
        have hle := hall arr harr; simp [(by omega : 10 + proc = max arr 10 + proc)]
    rw [hsum, FinDist.sum_prob_eq_one]
  · simp only [hz, ↓reduceIte]
    exact Finset.sum_eq_zero fun arr harr ↦ by
      have hle := hall arr harr
      have hne : z ≠ max arr 10 + proc := by omega
      simp [hne]

private def ex4Problem : TaskRoutingProblem where
  numTasks := 2; numSkills := 1; numProfiles := 1; numBins := 1
  supply := fun _ ↦ 1; supply_pos := fun _ ↦ Nat.zero_lt_one
  req := fun _ _ ↦ 1; req_antitone := fun _ _ _ _ ↦ le_rfl
  compatProfiles := fun _ ↦ {0}; compatProfiles_nonempty := fun _ ↦ ⟨0, by simp⟩
  procTime := fun _ _ ↦ 1; procTime_pos := fun _ _ ↦ Nat.zero_lt_one
  earliestStart := fun i ↦ if i.1 = 0 then 2 else 10
  latestFinish := fun i ↦ if i.1 = 0 then 5 else 12
  extLatestFinish := fun i ↦ if i.1 = 0 then 5 else 12
  es_le_lf := fun i ↦ by fin_cases i <;> simp
  lf_le_ext := fun _ ↦ le_rfl; weight := fun _ ↦ 1; weight_nonneg := fun _ ↦ zero_le_one
  horizon := Finset.range 15; binSet := fun _ ↦ Finset.range 15
  binOf := fun _ ↦ 0; binSet_subset := fun _ ↦ Finset.Subset.refl _
  mem_binSet_iff := fun _ hτ b ↦ ⟨fun _ ↦ Subsingleton.elim 0 b, fun _ ↦ hτ⟩
  minServiceLevel := 1; alpha_nonneg := zero_le_one; alpha_le_one := le_rfl
  workforceQuantile := 1; gamma_nonneg := zero_le_one; gamma_le_one := le_rfl

private noncomputable def ex4Delay12 : FinDist :=
  FinDist.ofFinset {1, 2} (fun n ↦ if n = 1 ∨ n = 2 then (1 : ℝ) / 2 else 0)
    (fun n _ ↦ by split_ifs <;> norm_num) (by rw [Finset.sum_pair (by omega)]; norm_num)
    (fun n hn ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hn])

private noncomputable def ex4Travel : StochasticTravelModel ex4Problem where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun _ _ _ ↦ ex4Delay12

private lemma ex4_travelTimeDist_eq (b : Fin ex4Problem.numBins)
    {u v : ex4Problem.Location} (huv : u ≠ v) :
    ex4Travel.travelTimeDist b u v = example4TravelDist := by
  apply FinDist.ext_prob; intro n
  rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map, example4TravelDist,
    FinDist.prob_ofFinset]
  have hsup : ex4Delay12.support = {1, 2} := by
    rw [ex4Delay12, FinDist.support_ofFinset]; ext m
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  simp only [ex4Travel, huv, ↓reduceIte, hsup]
  rw [Finset.sum_pair (by omega)]
  simp only [ex4Delay12, FinDist.prob_ofFinset]
  norm_num
  rcases eq_or_ne n 2 with rfl | h2
  · norm_num
  · rcases eq_or_ne n 3 with rfl | h3
    · norm_num
    · simp [(by omega : n ≠ 1 + 1), (by omega : n ≠ 1 + 2)]

/-- Uncountable non-uniqueness of backward label extension under hard-time-window left truncation:
every $p \in [0, 1]$ induces a distinct feasible predecessor finish-time distribution mapping to
`FinDist.dirac 10` (`proc = 0`) and, inside a genuine `TaskRoutingProblem` / `StochasticTravelModel`
with positive processing times (`proc = 1`), to `FinDist.dirac 11`. -/
theorem backward_extension_uncountable :
    Function.Injective (fun a : Set.Icc (0 : ℝ) 1 ↦ backwardCandDist a.1 a.2) ∧
    (∀ a : Set.Icc (0 : ℝ) 1,
      FinDist.stepDist (backwardCandDist a.1 a.2) example4TravelDist 10 0 = FinDist.dirac 10) ∧
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (i₀ i₁ : Fin P.numTasks) (q : Fin P.numProfiles),
      (∀ u v, u ≠ v → 0 < M.detTravelTime u v) ∧ i₀ ≠ i₁ ∧
      ∀ a : Set.Icc (0 : ℝ) 1,
        SatisfiesChanceConstraint P i₀ (backwardCandDist a.1 a.2) ∧
        SatisfiesExtTimeWindow P i₀ (backwardCandDist a.1 a.2) ∧
        (M.stepTimingState q ⟨some i₀, backwardCandDist a.1 a.2, 4⟩ i₁).dist =
          FinDist.dirac 11 := by
  let i₀ : Fin ex4Problem.numTasks := ⟨0, by decide⟩
  let i₁ : Fin ex4Problem.numTasks := ⟨1, by decide⟩
  let q₀ : Fin ex4Problem.numProfiles := ⟨0, Nat.zero_lt_one⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by decide)
  refine ⟨backwardCandDist_injective, fun a ↦ stepDist_backwardCand_eq_dirac a.1 a.2 0,
    ex4Problem, ex4Travel, i₀, i₁, q₀, fun u v huv ↦ by simp [ex4Travel, huv], h01, fun a ↦ ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfiesChanceConstraint_def]
    have hcdf : (backwardCandDist a.1 a.2).cdf (ex4Problem.latestFinish i₀) = 1 := by
      rw [FinDist.cdf_def]
      apply FinDist.sum_prob_subset_eq_one
      intro t ht; have ht' := backwardCandDist_support_subset a.1 a.2 ht
      rw [Finset.mem_range]; simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
      simp only [ex4Problem, i₀, ↓reduceIte]; omega
    rw [hcdf]; simp [ex4Problem]
  · rw [satisfiesExtTimeWindow_iff_forall_support]
    intro t ht; have ht' := backwardCandDist_support_subset a.1 a.2 ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    simp only [ex4Problem, i₀, ↓reduceIte]; omega
  · rw [StochasticTravelModel.stepTimingState_def]; dsimp only
    rw [ex4_travelTimeDist_eq _ (by simp [h01])]
    exact stepDist_backwardCand_eq_dirac a.1 a.2 1

end AppendixG

/-! ### Appendix J: Sample Average Approximation (SAA) Criterion -/

section SAACriterion

/-- Empirical batch average $\bar{v}_{N,i}^m = \frac{1}{N} \sum_{n=1}^N F_i(\lambda, \zeta_n^m)$.
-/
noncomputable def saaBatchAvg {N : ℕ} (eval : Fin N → ℝ) : ℝ := (∑ n : Fin N, eval n) / (N : ℝ)

theorem saaBatchAvg_def {N : ℕ} (eval : Fin N → ℝ) :
    saaBatchAvg eval = (∑ n : Fin N, eval n) / (N : ℝ) := by rfl

/-- Grand average across batches $\bar{v}_{N,i} = \frac{1}{M} \sum_{m=1}^M \bar{v}_{N,i}^m$. -/
noncomputable def saaGrandAvg {M : ℕ} (batchAvgs : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, batchAvgs m) / (M : ℝ)

theorem saaGrandAvg_def {M : ℕ} (batchAvgs : Fin M → ℝ) :
    saaGrandAvg batchAvgs = (∑ m : Fin M, batchAvgs m) / (M : ℝ) := by rfl

/-- Empirical sample standard deviation $s_{v,i}$ across `M` batches (`1 < M`). -/
noncomputable def saaSampleStdDev {M : ℕ} (batchAvgs : Fin M → ℝ) : ℝ :=
  Real.sqrt ((∑ m : Fin M, (batchAvgs m - saaGrandAvg batchAvgs) ^ 2) / ((M - 1 : ℕ) : ℝ))

theorem saaSampleStdDev_def {M : ℕ} (batchAvgs : Fin M → ℝ) :
    saaSampleStdDev batchAvgs =
      Real.sqrt ((∑ m : Fin M, (batchAvgs m - saaGrandAvg batchAvgs) ^ 2) /
        ((M - 1 : ℕ) : ℝ)) := by rfl

/-- Normal confidence-interval half-width $\mathrm{CI}_i = z \frac{s_{v,i}}{\sqrt{M}}$. -/
noncomputable def saaCIHalfWidth {M : ℕ} (z : ℝ) (batchAvgs : Fin M → ℝ) : ℝ :=
  z * (saaSampleStdDev batchAvgs / Real.sqrt (M : ℝ))

theorem saaCIHalfWidth_def {M : ℕ} (z : ℝ) (batchAvgs : Fin M → ℝ) :
    saaCIHalfWidth z batchAvgs = z * (saaSampleStdDev batchAvgs / Real.sqrt (M : ℝ)) := by rfl

/-- Canonical standard normal $0.975$-quantile $\phi(0.975)$ for two-sided 95% SAA confidence
intervals. -/
noncomputable def saaNormalQuantile95 : ℝ :=
  ProbabilityTheory.stdNormalQuantile (975 / 1000)

theorem saaNormalQuantile95_def :
    saaNormalQuantile95 = ProbabilityTheory.stdNormalQuantile (975 / 1000) := by rfl

/-- Strict positivity $0 < \phi(0.975)$ of the standard normal $0.975$-quantile. -/
theorem saaNormalQuantile95_pos : 0 < saaNormalQuantile95 := by
  rw [saaNormalQuantile95_def]
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h975 : (975 / 1000 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hlt := ProbabilityTheory.strictMonoOn_stdNormalQuantile h12 h975
    (by norm_num : (1 / 2 : ℝ) < 975 / 1000)
  rwa [ProbabilityTheory.stdNormalQuantile_one_half] at hlt

/-- 95% standard-normal confidence-interval half-width
$\mathrm{CI}_i = \phi(0.975) \frac{s_{v,i}}{\sqrt{M}}$. -/
noncomputable def saaCIHalfWidth95 {M : ℕ} (batchAvgs : Fin M → ℝ) : ℝ :=
  saaCIHalfWidth saaNormalQuantile95 batchAvgs

theorem saaCIHalfWidth95_def {M : ℕ} (batchAvgs : Fin M → ℝ) :
    saaCIHalfWidth95 batchAvgs = saaCIHalfWidth saaNormalQuantile95 batchAvgs := by rfl

/-- Domain-guarded (`0 < N` and `1 < M`) combined relative-absolute SAA stopping criterion across
heterogeneous instances. -/
def SatisfiesSAACriterion {I M N : ℕ} (z : ℝ) (evals : Fin I → Fin M → Fin N → ℝ) : Prop :=
  0 < N ∧ 1 < M ∧
    ∀ i : Fin I,
      let batchAvgs : Fin M → ℝ := fun m ↦ saaBatchAvg (evals i m)
      let grand := saaGrandAvg batchAvgs
      saaSampleStdDev batchAvgs ≤ max ((1 / 20 : ℝ) * grand) (1 / 2) ∧
        saaCIHalfWidth z batchAvgs ≤ max ((1 / 20 : ℝ) * grand) (1 / 2)

theorem satisfiesSAACriterion_def {I M N : ℕ} (z : ℝ) (evals : Fin I → Fin M → Fin N → ℝ) :
    SatisfiesSAACriterion z evals =
      (0 < N ∧ 1 < M ∧
        ∀ i : Fin I,
          let batchAvgs : Fin M → ℝ := fun m ↦ saaBatchAvg (evals i m)
          let grand := saaGrandAvg batchAvgs
          saaSampleStdDev batchAvgs ≤ max ((1 / 20 : ℝ) * grand) (1 / 2) ∧
            saaCIHalfWidth z batchAvgs ≤ max ((1 / 20 : ℝ) * grand) (1 / 2)) := by rfl

/-- Specialization of `SatisfiesSAACriterion` to the canonical 95% normal quantile
`saaNormalQuantile95 = ProbabilityTheory.stdNormalQuantile (975 / 1000)`. -/
def SatisfiesSAACriterion95 {I M N : ℕ} (evals : Fin I → Fin M → Fin N → ℝ) : Prop :=
  SatisfiesSAACriterion saaNormalQuantile95 evals

theorem satisfiesSAACriterion95_def {I M N : ℕ} (evals : Fin I → Fin M → Fin N → ℝ) :
    SatisfiesSAACriterion95 evals = SatisfiesSAACriterion saaNormalQuantile95 evals := by rfl

@[simp, grind =]
theorem satisfiesSAACriterion95_iff {I M N : ℕ} (evals : Fin I → Fin M → Fin N → ℝ) :
    SatisfiesSAACriterion95 evals ↔ SatisfiesSAACriterion saaNormalQuantile95 evals := by rfl

/-- Nonnegativity of `saaSampleStdDev`. -/
theorem saaSampleStdDev_nonneg {M : ℕ} (batchAvgs : Fin M → ℝ) :
    0 ≤ saaSampleStdDev batchAvgs := Real.sqrt_nonneg _

/-- Nonnegativity of `saaCIHalfWidth` for `0 ≤ z`. -/
theorem saaCIHalfWidth_nonneg {M : ℕ} {z : ℝ} (hz : 0 ≤ z) (batchAvgs : Fin M → ℝ) :
    0 ≤ saaCIHalfWidth z batchAvgs := by
  rw [saaCIHalfWidth_def]
  exact mul_nonneg hz (div_nonneg (saaSampleStdDev_nonneg batchAvgs) (Real.sqrt_nonneg _))

/-- Nonnegativity of `saaCIHalfWidth95`. -/
theorem saaCIHalfWidth95_nonneg {M : ℕ} (batchAvgs : Fin M → ℝ) :
    0 ≤ saaCIHalfWidth95 batchAvgs := by
  rw [saaCIHalfWidth95_def]
  exact saaCIHalfWidth_nonneg saaNormalQuantile95_pos.le batchAvgs

/-- Constant scenario evaluations of size `0 < N` have batch average equal to the constant. -/
theorem saaBatchAvg_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    saaBatchAvg (fun _ : Fin N ↦ c) = c := by
  rw [saaBatchAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm, mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr hN.ne')]

/-- Constant batch averages over `0 < M` batches have grand average equal to the constant. -/
theorem saaGrandAvg_const {M : ℕ} (hM : 0 < M) (c : ℝ) :
    saaGrandAvg (fun _ : Fin M ↦ c) = c := by
  rw [saaGrandAvg_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_comm, mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr hM.ne')]

/-- For `1 < M`, empirical sample standard deviation is zero iff all batch averages are equal. -/
theorem saaSampleStdDev_eq_zero_iff_const {M : ℕ} (hM : 1 < M) (batchAvgs : Fin M → ℝ) :
    saaSampleStdDev batchAvgs = 0 ↔ ∀ m₁ m₂ : Fin M, batchAvgs m₁ = batchAvgs m₂ := by
  rw [saaSampleStdDev_def, Real.sqrt_eq_zero]
  · have hpos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · intro hle m₁ m₂
      have h0 : ∑ m : Fin M, (batchAvgs m - saaGrandAvg batchAvgs) ^ 2 = 0 := by
        by_contra hne
        have hnum : 0 < ∑ m : Fin M, (batchAvgs m - saaGrandAvg batchAvgs) ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hne)
        linarith [div_pos hnum hpos]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h0
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 m₁ (Finset.mem_univ m₁))),
        sub_eq_zero.mp (sq_eq_zero_iff.mp (h0 m₂ (Finset.mem_univ m₂)))]
    · intro hconst
      have hfun : batchAvgs = fun _ ↦ batchAvgs ⟨0, by omega⟩ :=
        funext fun m ↦ hconst m ⟨0, by omega⟩
      rw [hfun, saaGrandAvg_const (by omega)]; simp
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Constant batch averages over `1 < M` batches have sample standard deviation `0`. -/
theorem saaSampleStdDev_of_const {M : ℕ} (hM : 1 < M) (c : ℝ) :
    saaSampleStdDev (fun _ : Fin M ↦ c) = 0 :=
  (saaSampleStdDev_eq_zero_iff_const hM _).mpr fun _ _ ↦ rfl

/-- When `1 < M` and `z ≤ √M`, `saaCIHalfWidth z` is bounded by `saaSampleStdDev`. -/
theorem saaCIHalfWidth_le_saaSampleStdDev {M : ℕ} (hM : 1 < M) {z : ℝ}
    (hzM : z ≤ Real.sqrt (M : ℝ)) (batchAvgs : Fin M → ℝ) :
    saaCIHalfWidth z batchAvgs ≤ saaSampleStdDev batchAvgs := by
  rw [saaCIHalfWidth_def]
  have hsqrt : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hrew : z * (saaSampleStdDev batchAvgs / Real.sqrt (M : ℝ)) =
      (z / Real.sqrt (M : ℝ)) * saaSampleStdDev batchAvgs := by ring
  rw [hrew]
  exact mul_le_of_le_one_left (saaSampleStdDev_nonneg batchAvgs) ((div_le_one hsqrt).mpr hzM)

/-- For `0 < N` and `1 < M`, batch-invariant empirical evaluations satisfy the SAA criterion. -/
theorem satisfiesSAACriterion_of_const_batches {I M N : ℕ} (hN : 0 < N) (hM : 1 < M) (z : ℝ)
    (evals : Fin I → Fin M → Fin N → ℝ)
    (hconst : ∀ (i : Fin I) (m₁ m₂ : Fin M),
      saaBatchAvg (evals i m₁) = saaBatchAvg (evals i m₂)) :
    SatisfiesSAACriterion z evals := by
  rw [satisfiesSAACriterion_def]
  refine ⟨hN, hM, fun i ↦ ?_⟩
  dsimp only
  have h0 : 0 < M := by omega
  have hfun : (fun m : Fin M ↦ saaBatchAvg (evals i m)) = fun _ ↦ saaBatchAvg (evals i ⟨0, h0⟩) :=
    funext fun m ↦ hconst i m ⟨0, h0⟩
  rw [hfun, saaSampleStdDev_of_const hM, saaCIHalfWidth_def, saaSampleStdDev_of_const hM,
    zero_div, mul_zero]
  exact ⟨le_max_of_le_right (by norm_num), le_max_of_le_right (by norm_num)⟩

/-- When `0 < N`, `1 < M`, and `z ≤ √M`, bounding `saaSampleStdDev` suffices for
`SatisfiesSAACriterion`. -/
theorem satisfiesSAACriterion_of_stdDev_le {I M N : ℕ} (hN : 0 < N) (hM : 1 < M) {z : ℝ}
    (hzM : z ≤ Real.sqrt (M : ℝ)) (evals : Fin I → Fin M → Fin N → ℝ)
    (hle : ∀ i : Fin I,
      let batchAvgs := fun m ↦ saaBatchAvg (evals i m)
      saaSampleStdDev batchAvgs ≤ max ((1 / 20 : ℝ) * saaGrandAvg batchAvgs) (1 / 2)) :
    SatisfiesSAACriterion z evals := by
  rw [satisfiesSAACriterion_def]
  exact ⟨hN, hM, fun i ↦ ⟨hle i, (saaCIHalfWidth_le_saaSampleStdDev hM hzM _).trans (hle i)⟩⟩

private noncomputable def symBatchProfile (K : ℕ) (c δ : ℝ) (m : Fin (2 * K + 1)) : ℝ :=
  c + if m.1 = 0 then -(δ * Real.sqrt (K : ℝ))
      else if m.1 = 1 then δ * Real.sqrt (K : ℝ) else 0

private lemma symBatchProfile_stats {K : ℕ} (hK : 0 < K) (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    saaGrandAvg (symBatchProfile K c δ) = c ∧
      saaSampleStdDev (symBatchProfile K c δ) = δ := by
  let m₀ : Fin (2 * K + 1) := ⟨0, by omega⟩
  let m₁ : Fin (2 * K + 1) := ⟨1, by omega⟩
  have hne : m₁ ≠ m₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [m₁, m₀] at hv; omega
  let pert : Fin (2 * K + 1) → ℝ := fun m ↦
    if m.1 = 0 then -(δ * Real.sqrt (K : ℝ))
    else if m.1 = 1 then δ * Real.sqrt (K : ℝ) else 0
  have hsum_pert : (∑ m : Fin (2 * K + 1), pert m) = 0 := by
    have h0 := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * K + 1))) pert
      (Finset.mem_univ m₀)
    have h1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀) pert
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩)
    have hrest : (∑ m ∈ ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀).erase m₁,
        pert m) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hm
        have hv0 : m.1 ≠ 0 := fun h ↦ hm.2.1 (Fin.ext h)
        have hv1 : m.1 ≠ 1 := fun h ↦ hm.1 (Fin.ext h)
        dsimp only [pert]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv1)]
    rw [hrest, add_zero] at h1
    rw [← h0, ← h1]
    simp [pert, m₀, m₁]
  have hgrand : saaGrandAvg (symBatchProfile K c δ) = c := by
    rw [saaGrandAvg_def]
    have hsplit : (∑ m : Fin (2 * K + 1), symBatchProfile K c δ m) =
        (∑ _ : Fin (2 * K + 1), c) + ∑ m : Fin (2 * K + 1), pert m := by
      rw [← Finset.sum_add_distrib]; rfl
    rw [hsplit, hsum_pert, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr (by omega))]
  refine ⟨hgrand, ?_⟩
  rw [saaSampleStdDev_def, hgrand]
  have hdiff : ∀ m : Fin (2 * K + 1), (symBatchProfile K c δ m - c) ^ 2 = (pert m) ^ 2 :=
    fun m ↦ by dsimp only [symBatchProfile, pert]; ring
  simp_rw [hdiff]
  have hsq0 := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * K + 1)))
    (fun m ↦ (pert m) ^ 2) (Finset.mem_univ m₀)
  have hsq1 := Finset.add_sum_erase ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀)
    (fun m ↦ (pert m) ^ 2) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m₁⟩)
  have hsq_rest : (∑ m ∈ ((Finset.univ : Finset (Fin (2 * K + 1))).erase m₀).erase m₁,
      (pert m) ^ 2) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hm
      have hv0 : m.1 ≠ 0 := fun h ↦ hm.2.1 (Fin.ext h)
      have hv1 : m.1 ≠ 1 := fun h ↦ hm.1 (Fin.ext h)
      dsimp only [pert]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hv0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hv1)]
      norm_num
  rw [hsq_rest, add_zero] at hsq1
  have hnum : (∑ m : Fin (2 * K + 1), (pert m) ^ 2) = 2 * (K : ℝ) * δ ^ 2 := by
    rw [← hsq0, ← hsq1]
    simp only [pert, m₀, m₁, ↓reduceIte, Nat.one_ne_zero]
    calc
      (-(δ * Real.sqrt (K : ℝ))) ^ 2 + (δ * Real.sqrt (K : ℝ)) ^ 2
          = 2 * δ ^ 2 * (Real.sqrt (K : ℝ)) ^ 2 := by ring
      _ = 2 * (K : ℝ) * δ ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg K)]; ring
  have hden : ((2 * K + 1 - 1 : ℕ) : ℝ) = 2 * (K : ℝ) := by
    have hsub : 2 * K + 1 - 1 = 2 * K := by omega
    rw [hsub, Nat.cast_mul, Nat.cast_ofNat]
  have h2K_ne : (2 * (K : ℝ)) ≠ 0 := by positivity
  rw [hnum, hden, mul_div_cancel_left₀ (δ ^ 2) h2K_ne, Real.sqrt_sq hδ]

/-- Justification of the hybrid relative-absolute SAA threshold `max (0.05 * grand) 0.5`: across
objective values in `[0, 250]`, there exist valid scenario-batch evaluations (`N = 500`, `1 < M`)
satisfying `SatisfiesSAACriterion95` (at the canonical standard normal quantile
`ProbabilityTheory.stdNormalQuantile (975 / 1000)`) that a pure relative threshold `0.05 * grand`
falsely rejects near `0` (`grand = 1 / 5`) and a pure absolute threshold `0.5` falsely rejects
near `250` (`grand = 250`, `1%` standard deviation `5 / 2`). -/
theorem saa_hybrid_criterion_prevents_false_rejection :
    ∃ (M : ℕ) (evalsLow evalsHigh : Fin 1 → Fin M → Fin 500 → ℝ),
      1 < M ∧
      SatisfiesSAACriterion95 evalsLow ∧
      (let bLow := fun m ↦ saaBatchAvg (evalsLow 0 m)
       saaGrandAvg bLow ∈ Set.Icc (0 : ℝ) 250 ∧
         (1 / 20 : ℝ) * saaGrandAvg bLow < saaSampleStdDev bLow) ∧
      SatisfiesSAACriterion95 evalsHigh ∧
      (let bHigh := fun m ↦ saaBatchAvg (evalsHigh 0 m)
       saaGrandAvg bHigh ∈ Set.Icc (0 : ℝ) 250 ∧
         (1 / 2 : ℝ) < saaSampleStdDev bHigh) := by
  let K : ℕ := ⌈saaNormalQuantile95 ^ 2⌉₊ + 1
  have hK : 0 < K := Nat.succ_pos _
  let M : ℕ := 2 * K + 1
  have hM : 1 < M := by dsimp only [M]; omega
  have hzM : saaNormalQuantile95 ≤ Real.sqrt (M : ℝ) := by
    have hq_pos := saaNormalQuantile95_pos.le
    have hceil : saaNormalQuantile95 ^ 2 ≤ (⌈saaNormalQuantile95 ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have hK_le : ((⌈saaNormalQuantile95 ^ 2⌉₊ : ℝ)) ≤ (M : ℝ) := by
      dsimp only [M, K]; push_cast; linarith
    exact (Real.sqrt_sq hq_pos).symm.trans_le (Real.sqrt_le_sqrt (hceil.trans hK_le))
  let evalsLow : Fin 1 → Fin M → Fin 500 → ℝ := fun _ m _ ↦ symBatchProfile K (1 / 5) (1 / 5) m
  let evalsHigh : Fin 1 → Fin M → Fin 500 → ℝ := fun _ m _ ↦ symBatchProfile K 250 (5 / 2) m
  have hbLow : (fun m ↦ saaBatchAvg (evalsLow 0 m)) = symBatchProfile K (1 / 5) (1 / 5) :=
    funext fun m ↦ saaBatchAvg_const (by decide) _
  have hbHigh : (fun m ↦ saaBatchAvg (evalsHigh 0 m)) = symBatchProfile K 250 (5 / 2) :=
    funext fun m ↦ saaBatchAvg_const (by decide) _
  obtain ⟨hgLow, hsdLow⟩ := symBatchProfile_stats hK (1 / 5) (by norm_num : (0 : ℝ) ≤ 1 / 5)
  obtain ⟨hgHigh, hsdHigh⟩ := symBatchProfile_stats hK 250 (by norm_num : (0 : ℝ) ≤ 5 / 2)
  refine ⟨M, evalsLow, evalsHigh, hM, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesSAACriterion95_iff]
    refine satisfiesSAACriterion_of_stdDev_le (by decide) hM hzM evalsLow fun i ↦ ?_
    fin_cases i
    dsimp only
    rw [hbLow, hgLow, hsdLow]
    exact le_max_of_le_right (by norm_num)
  · dsimp only
    rw [hbLow, hgLow, hsdLow]
    exact ⟨by norm_num, by norm_num⟩
  · rw [satisfiesSAACriterion95_iff]
    refine satisfiesSAACriterion_of_stdDev_le (by decide) hM hzM evalsHigh fun i ↦ ?_
    fin_cases i
    dsimp only
    rw [hbHigh, hgHigh, hsdHigh]
    exact le_max_of_le_left (by norm_num)
  · dsimp only
    rw [hbHigh, hgHigh, hsdHigh]
    exact ⟨by norm_num, by norm_num⟩

end SAACriterion

end Papers.arxiv_2405_20912
