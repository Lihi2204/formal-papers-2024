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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pricing Graph Arc Pruning Soundness and Counterexample (Section 5.1)

Formalization of the arc-pruning graph-reduction rule from Section 5.1 (Eq. (14)) of Hagn,
Kolisch, Dall'Olio, and Weltge (`arXiv:2405.20912v6`):

- Soundness of arc pruning under both the dynamic median-bin travel time `P.binOf prev.median` and
  the static all-bins condition `∀ b : Fin P.numBins`.
- Counterexample showing that evaluating the bin index `P.binOf t` pointwise across
  `t ∈ [ES_i + p_{i,q}, LF_i^e + p_{i,q}]` (literal Eq. (14)) can prune an
  arc along a feasible team route when `prev.minSupport` and `prev.median` lie in different time
  bins.

## Main declarations

- `Papers.arxiv_2405_20912.not_satisfiesExtTimeWindow_stepDist_of_worstCase_gt`,
  `Papers.arxiv_2405_20912.not_satisfiesChanceConstraint_stepDist_of_serviceQuantile_gt`,
  `Papers.arxiv_2405_20912.not_feasible_step_of_arcPruning`,
  `Papers.arxiv_2405_20912.not_feasible_step_of_arcPruning_all_bins`: arc-pruning soundness.
- `Papers.arxiv_2405_20912.arcPruning_literal_counterexample`: counterexample to literal
  Eq. (14) using pointwise `P.binOf t`.

## Source correspondence

- `sections/solution_approach.tex` (Section 5.1, Eq. (14), `arXiv:2405.20912v6`).

## Formalization notes

- Section 5.1 (Eq. (14)): evaluating the bin index `k(t)` at each
  `t ∈ [ES_i + p_{i,q}, LF_i^e + p_{i,q}]` can falsely prune an arc along a feasible route when
  `minSupport F_i` lies in a slow bin while `\bar{F}_i` lies in a faster bin (see
  `arcPruning_literal_counterexample` and `Papers/arxiv_2405_20912/README.md`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2405_20912

/-! ### Arc-Pruning Soundness (Eq. (14)) -/

section ArcPruning

variable (P : TaskRoutingProblem)

/-- Worst-case travel time bound: if $t_0 \in \mathrm{supp}(F_i)$ satisfies
$t_0 + t_{i,j}^{k(\bar{F}_i)}(\omega_{\max}) + p_{j,q} > \mathrm{LF}_j^{\mathrm{e}}$, then the
extended time-window constraint Eq. (4) fails at task $j$. -/
theorem not_satisfiesExtTimeWindow_stepDist_of_worstCase_gt (M : StochasticTravelModel P)
    {i j : Fin P.numTasks} {q : Fin P.numProfiles} {prev : FinDist}
    {t₀ : ℕ} (ht₀ : t₀ ∈ prev.support)
    (hgt : P.extLatestFinish j <
      t₀ + M.worstCaseTravelTime (P.binOf prev.median) (some i) (some j) + P.procTime j q) :
    ¬ SatisfiesExtTimeWindow P j
      (FinDist.stepDist prev
        (M.travelTimeDist (P.binOf prev.median) (some i) (some j))
        (P.earliestStart j) (P.procTime j q)) := by
  rw [satisfiesExtTimeWindow_iff_forall_support]
  intro hall
  let travel := M.travelTimeDist (P.binOf prev.median) (some i) (some j)
  let tw := M.worstCaseTravelTime (P.binOf prev.median) (some i) (some j)
  have htw_mem : tw ∈ travel.support := by
    dsimp only [tw]
    rw [StochasticTravelModel.worstCaseTravelTime_def]
    exact travel.maxSupport_mem_support
  have hmem :
      max (t₀ + tw) (P.earliestStart j) + P.procTime j q ∈
        (FinDist.stepDist prev travel (P.earliestStart j) (P.procTime j q)).support := by
    rw [FinDist.stepDist_eq_map_add, FinDist.support_map, FinDist.support_add]
    exact Finset.mem_image.mpr
      ⟨t₀ + tw, Finset.mem_image₂.mpr ⟨t₀, ht₀, tw, htw_mem, rfl⟩, rfl⟩
  have hle := hall _ hmem
  omega

/-- Service-level quantile travel time bound: if $0 < \alpha$ and $t_0 = \min(\mathrm{supp}(F_i))$
satisfies $t_0 + t_{i,j}^{k(\bar{F}_i)}(\omega_\alpha) + p_{j,q} > \mathrm{LF}_j$, then the
chance constraint Eq. (3) fails at task $j$. -/
theorem not_satisfiesChanceConstraint_stepDist_of_serviceQuantile_gt (M : StochasticTravelModel P)
    (hα : 0 < P.minServiceLevel) {i j : Fin P.numTasks} {q : Fin P.numProfiles} {prev : FinDist}
    (hgt : P.latestFinish j <
      prev.minSupport + M.serviceQuantileTravelTime (P.binOf prev.median) (some i) (some j) +
        P.procTime j q) :
    ¬ SatisfiesChanceConstraint P j
      (FinDist.stepDist prev
        (M.travelTimeDist (P.binOf prev.median) (some i) (some j))
        (P.earliestStart j) (P.procTime j q)) := by
  rw [satisfiesChanceConstraint_def]
  intro hchance
  let travel := M.travelTimeDist (P.binOf prev.median) (some i) (some j)
  let step := FinDist.stepDist prev travel (P.earliestStart j) (P.procTime j q)
  let dStep := FinDist.stepDist (FinDist.dirac prev.minSupport) travel
    (P.earliestStart j) (P.procTime j q)
  have hdirac_fsd : FinDist.FsdLe (FinDist.dirac prev.minSupport) prev := by
    rw [FinDist.fsdLe_def]
    intro τ
    rw [FinDist.cdf_dirac]
    split_ifs with hle
    · exact prev.cdf_le_one τ
    · rw [prev.cdf_eq_zero_of_lt_minSupport (Nat.not_le.mp hle)]
  have hstep_fsd : FinDist.FsdLe dStep step :=
    hdirac_fsd.stepDist (FinDist.FsdLe.refl travel) _ _
  have hcdf_dstep : P.minServiceLevel ≤ dStep.cdf (P.latestFinish j) :=
    hchance.trans ((FinDist.fsdLe_def _ _).mp hstep_fsd (P.latestFinish j))
  have hdStep_eq :
      dStep = travel.map (fun tr ↦ max (prev.minSupport + tr) (P.earliestStart j) +
        P.procTime j q) := by
    apply FinDist.ext_prob
    intro z
    dsimp only [dStep]
    rw [FinDist.stepDist_eq_map_add, FinDist.prob_map, FinDist.prob_map]
    simp only [FinDist.support_add, FinDist.support_dirac]
    have himg :
        Finset.image₂ (· + ·) ({prev.minSupport} : Finset ℕ) travel.support =
          travel.support.image (fun tr ↦ prev.minSupport + tr) := by
      ext x
      simp
    rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    refine Finset.sum_congr rfl fun tr _ ↦ ?_
    have hprob_add : ((FinDist.dirac prev.minSupport).add travel).prob (prev.minSupport + tr) =
        travel.prob tr := by
      rw [FinDist.prob_add]
      simp
    rw [hprob_add]
  rw [hdStep_eq, FinDist.cdf_map] at hcdf_dstep
  have hq_pos : 0 < travel.quantile P.minServiceLevel := by
    by_contra hq0
    have hq_eq : travel.quantile P.minServiceLevel = 0 := by omega
    rw [StochasticTravelModel.serviceQuantileTravelTime_def] at hgt
    change P.latestFinish j <
      prev.minSupport + travel.quantile P.minServiceLevel + P.procTime j q at hgt
    rw [hq_eq] at hgt
    have hexp0 :
        travel.expect (fun tr ↦
          if max (prev.minSupport + tr) (P.earliestStart j) + P.procTime j q ≤ P.latestFinish j
          then (1 : ℝ) else 0) = 0 := by
      rw [FinDist.expect_def]
      apply Finset.sum_eq_zero
      intro tr _
      have hnot : ¬ (max (prev.minSupport + tr) (P.earliestStart j) + P.procTime j q ≤
          P.latestFinish j) := by omega
      simp [hnot]
    linarith
  have hexp_le :
      travel.expect (fun tr ↦
        if max (prev.minSupport + tr) (P.earliestStart j) + P.procTime j q ≤ P.latestFinish j
        then (1 : ℝ) else 0) ≤ travel.cdf (travel.quantile P.minServiceLevel - 1) := by
    rw [travel.cdf_eq_expect_le (travel.quantile P.minServiceLevel - 1)]
    refine travel.expect_mono fun tr _ ↦ ?_
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exfalso
      rw [StochasticTravelModel.serviceQuantileTravelTime_def] at hgt
      change P.latestFinish j <
        prev.minSupport + travel.quantile P.minServiceLevel + P.procTime j q at hgt
      omega
    · exact zero_le_one
    · exact le_rfl
  have hlt_q : travel.cdf (travel.quantile P.minServiceLevel - 1) < P.minServiceLevel :=
    travel.lt_quantile_imp_cdf_lt hα (by omega)
  linarith

/-- Dynamic median-bin soundness of arc pruning (Eq. (14)): when `prev` is
supported on $[\mathrm{ES}_i + p_{i,q}, \mathrm{LF}_i^{\mathrm{e}}]$ and at every
$t \in [\mathrm{ES}_i + p_{i,q}, \mathrm{LF}_i^{\mathrm{e}}]$ either (1) $\alpha > 0$ and
$t + t_{i,j}^{k(\bar{F}_i)}(\omega_\alpha) + p_{j,q} > \mathrm{LF}_j$, or (2)
$t + t_{i,j}^{k(\bar{F}_i)}(\omega_{\max}) + p_{j,q} > \mathrm{LF}_j^{\mathrm{e}}$,
no feasible extension along $(i, j)$ exists. -/
theorem not_feasible_step_of_arcPruning (M : StochasticTravelModel P)
    {i j : Fin P.numTasks} {q : Fin P.numProfiles} {prev : FinDist}
    (hmin : P.earliestStart i + P.procTime i q ≤ prev.minSupport)
    (hmax : prev.maxSupport ≤ P.extLatestFinish i)
    (hprune : ∀ t ∈ Finset.Icc (P.earliestStart i + P.procTime i q) (P.extLatestFinish i),
      (0 < P.minServiceLevel ∧
        P.latestFinish j <
          t + M.serviceQuantileTravelTime (P.binOf prev.median) (some i) (some j) +
            P.procTime j q) ∨
      P.extLatestFinish j <
        t + M.worstCaseTravelTime (P.binOf prev.median) (some i) (some j) +
          P.procTime j q) :
    let next := FinDist.stepDist prev
      (M.travelTimeDist (P.binOf prev.median) (some i) (some j))
      (P.earliestStart j) (P.procTime j q)
    ¬ (SatisfiesChanceConstraint P j next ∧ SatisfiesExtTimeWindow P j next) := by
  intro next ⟨hchance, hext⟩
  have hmin_mem :
      prev.minSupport ∈ Finset.Icc (P.earliestStart i + P.procTime i q) (P.extLatestFinish i) :=
    Finset.mem_Icc.mpr ⟨hmin, prev.minSupport_le_maxSupport.trans hmax⟩
  rcases hprune prev.minSupport hmin_mem with ⟨hα, hgt_α⟩ | hgt_max
  · exact not_satisfiesChanceConstraint_stepDist_of_serviceQuantile_gt P M hα hgt_α hchance
  · exact not_satisfiesExtTimeWindow_stepDist_of_worstCase_gt
      P M prev.minSupport_mem_support hgt_max hext

/-- Static all-bins repair of Eq. (14): if at every
$t \in [\mathrm{ES}_i + p_{i,q}, \mathrm{LF}_i^{\mathrm{e}}]$ and every time bin $b$, either
(1) $\alpha > 0$ and $t + t_{i,j}^b(\omega_\alpha) + p_{j,q} > \mathrm{LF}_j$, or
(2) $t + t_{i,j}^b(\omega_{\max}) + p_{j,q} > \mathrm{LF}_j^{\mathrm{e}}$,
no feasible extension along $(i, j)$ exists regardless of the median finish time bin. -/
theorem not_feasible_step_of_arcPruning_all_bins (M : StochasticTravelModel P)
    {i j : Fin P.numTasks} {q : Fin P.numProfiles} {prev : FinDist}
    (hmin : P.earliestStart i + P.procTime i q ≤ prev.minSupport)
    (hmax : prev.maxSupport ≤ P.extLatestFinish i)
    (hprune : ∀ t ∈ Finset.Icc (P.earliestStart i + P.procTime i q) (P.extLatestFinish i),
      ∀ b : Fin P.numBins,
        (0 < P.minServiceLevel ∧
          P.latestFinish j <
            t + M.serviceQuantileTravelTime b (some i) (some j) + P.procTime j q) ∨
        P.extLatestFinish j <
          t + M.worstCaseTravelTime b (some i) (some j) + P.procTime j q) :
    let next := FinDist.stepDist prev
      (M.travelTimeDist (P.binOf prev.median) (some i) (some j))
      (P.earliestStart j) (P.procTime j q)
    ¬ (SatisfiesChanceConstraint P j next ∧ SatisfiesExtTimeWindow P j next) :=
  not_feasible_step_of_arcPruning P M hmin hmax
    fun t ht ↦ hprune t ht (P.binOf prev.median)

end ArcPruning

/-! ### Counterexample to Literal Eq. (14) -/

section ArcPruningCounterexample

private noncomputable def apProblem : TaskRoutingProblem where
  numTasks := 2
  numSkills := 1
  numProfiles := 1
  numBins := 5
  supply := fun _ ↦ 1
  supply_pos := fun _ ↦ Nat.zero_lt_one
  req := fun _ _ ↦ 1
  req_antitone := fun _ _ _ _ ↦ le_rfl
  compatProfiles := fun _ ↦ {0}
  compatProfiles_nonempty := fun _ ↦ ⟨0, by simp⟩
  procTime := fun _ _ ↦ 1
  procTime_pos := fun _ _ ↦ Nat.zero_lt_one
  earliestStart := fun _ ↦ 0
  latestFinish := fun i ↦ if i.1 = 0 then 3 else 6
  extLatestFinish := fun i ↦ if i.1 = 0 then 3 else 7
  es_le_lf := fun i ↦ by fin_cases i <;> simp
  lf_le_ext := fun i ↦ by fin_cases i <;> simp
  weight := fun _ ↦ 1
  weight_nonneg := fun _ ↦ zero_le_one
  horizon := Finset.range 15
  binSet := fun b ↦ Finset.Ico (3 * b.1) (3 * b.1 + 3)
  binOf := fun t ↦ ⟨min (t / 3) 4, by omega⟩
  binSet_subset := fun b t ht ↦ by
    rw [Finset.mem_Ico] at ht
    rw [Finset.mem_range]
    have hb := b.2
    omega
  mem_binSet_iff := fun t ht b ↦ by
    rw [Finset.mem_range] at ht
    simp only [Finset.mem_Ico, Fin.ext_iff]
    have hb := b.2
    omega
  minServiceLevel := 1 / 2
  alpha_nonneg := by norm_num
  alpha_le_one := by norm_num
  workforceQuantile := 1
  gamma_nonneg := zero_le_one
  gamma_le_one := le_rfl

private abbrev apTask0 : Fin apProblem.numTasks := ⟨0, show 0 < 2 by decide⟩
private abbrev apTask1 : Fin apProblem.numTasks := ⟨1, show 1 < 2 by decide⟩
private abbrev apProf0 : Fin apProblem.numProfiles := ⟨0, Nat.zero_lt_one⟩
private abbrev apBin0 : Fin apProblem.numBins := ⟨0, show 0 < 5 by decide⟩
private abbrev apBin1 : Fin apProblem.numBins := ⟨1, show 1 < 5 by decide⟩

private noncomputable def apDelayDepot0 : FinDist :=
  FinDist.ofFinset {0, 1} (fun n ↦ if n = 0 then (2 : ℝ) / 5 else if n = 1 then 3 / 5 else 0)
    (fun n _ ↦ by split_ifs <;> norm_num)
    (by rw [Finset.sum_pair (by omega)]; norm_num)
    (fun n hn ↦ by
      have h0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have h1 : n ≠ 1 := fun h ↦ hn (by simp [h])
      simp [h0, h1])

private noncomputable def apDelayArc01Bin1 : FinDist :=
  FinDist.ofFinset {0, 2} (fun n ↦ if n = 0 then (3 : ℝ) / 10 else if n = 2 then 7 / 10 else 0)
    (fun n _ ↦ by split_ifs <;> norm_num)
    (by rw [Finset.sum_pair (by omega)]; norm_num)
    (fun n hn ↦ by
      have h0 : n ≠ 0 := fun h ↦ hn (by simp [h])
      have h2 : n ≠ 2 := fun h ↦ hn (by simp [h])
      simp [h0, h2])

private lemma apDelayDepot0_support : apDelayDepot0.support = {0, 1} := by
  dsimp only [apDelayDepot0]
  rw [FinDist.support_ofFinset]
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, _⟩; exact hk
  · intro hk; refine ⟨hk, ?_⟩; rcases hk with rfl | rfl <;> norm_num

private lemma apDelayArc01Bin1_support : apDelayArc01Bin1.support = {0, 2} := by
  dsimp only [apDelayArc01Bin1]
  rw [FinDist.support_ofFinset]
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, _⟩; exact hk
  · intro hk; refine ⟨hk, ?_⟩; rcases hk with rfl | rfl <;> norm_num

private noncomputable def apTravel : StochasticTravelModel apProblem where
  detTravelTime := fun u v ↦ if u = v then 0 else 1
  delayDist := fun b u v ↦
    if u = none ∧ v = some apTask0 then apDelayDepot0
    else if b = apBin0 ∧ u = some apTask0 ∧ v = some apTask1 then FinDist.dirac 9
    else if b = apBin1 ∧ u = some apTask0 ∧ v = some apTask1 then apDelayArc01Bin1
    else FinDist.dirac 0

private lemma ap_f0_probs (n : ℕ) :
    (apTravel.stepTimingState apProf0 (StochasticTravelModel.initTimingState apProblem 0)
      apTask0).dist.prob n =
      if n = 2 then (2 : ℝ) / 5 else if n = 3 then 3 / 5 else 0 := by
  rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def]
  dsimp only
  have htr : apTravel.travelTimeDist (apProblem.binOf (FinDist.dirac 0).median) none
      (some apTask0) = apDelayDepot0.map (fun δ ↦ 1 + δ) := by
    apply FinDist.ext_prob
    intro m
    rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map, FinDist.prob_map]
    simp [apTravel]
  rw [htr, FinDist.stepDist_eq_map_add, FinDist.prob_map]
  have hsupp : ((FinDist.dirac 0).add (apDelayDepot0.map (fun δ ↦ 1 + δ))).support = {1, 2} := by
    rw [FinDist.support_add, FinDist.support_dirac, FinDist.support_map, apDelayDepot0_support]
    ext k
    simp only [Finset.mem_image₂, Finset.mem_singleton, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨a, ha, b, ⟨d, hd, rfl⟩, rfl⟩
      rcases hd with rfl | rfl <;> omega
    · intro hk
      rcases hk with rfl | rfl
      · exact ⟨0, rfl, 1, ⟨0, by simp, rfl⟩, rfl⟩
      · exact ⟨0, rfl, 2, ⟨1, by simp, rfl⟩, rfl⟩
  rw [hsupp, Finset.sum_pair (by omega)]
  have hp1 : ((FinDist.dirac 0).add (apDelayDepot0.map (fun δ ↦ 1 + δ))).prob 1 = 2 / 5 := by
    rw [FinDist.prob_add]
    simp only [FinDist.support_dirac, Finset.sum_singleton, FinDist.prob_dirac, ↓reduceIte,
      one_mul]
    rw [FinDist.prob_map, apDelayDepot0_support, Finset.sum_pair (by omega)]
    simp [apDelayDepot0]
  have hp2 : ((FinDist.dirac 0).add (apDelayDepot0.map (fun δ ↦ 1 + δ))).prob 2 = 3 / 5 := by
    rw [FinDist.prob_add]
    simp only [FinDist.support_dirac, Finset.sum_singleton, FinDist.prob_dirac, ↓reduceIte,
      one_mul]
    rw [FinDist.prob_map, apDelayDepot0_support, Finset.sum_pair (by omega)]
    simp [apDelayDepot0]
  rw [hp1, hp2]
  simp only [apProblem]
  rcases eq_or_ne n 2 with rfl | hn2
  · simp
  · rcases eq_or_ne n 3 with rfl | hn3
    · simp
    · simp [hn2, hn3]

private lemma ap_f0_support :
    (apTravel.stepTimingState apProf0 (StochasticTravelModel.initTimingState apProblem 0)
      apTask0).dist.support = {2, 3} := by
  ext n
  rw [FinDist.mem_support_iff_prob_pos, ap_f0_probs]
  rcases eq_or_ne n 2 with rfl | h2
  · norm_num
  · rcases eq_or_ne n 3 with rfl | h3
    · norm_num
    · simp [h2, h3]

private lemma ap_f0_median :
    (apTravel.stepTimingState apProf0 (StochasticTravelModel.initTimingState apProblem 0)
      apTask0).dist.median = 3 := by
  let f0 := (apTravel.stepTimingState apProf0
    (StochasticTravelModel.initTimingState apProblem 0) apTask0).dist
  have hcdf2 : f0.cdf 2 = 2 / 5 := by
    rw [FinDist.cdf_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [f0]
    rw [ap_f0_probs 0, ap_f0_probs 1, ap_f0_probs 2]
    norm_num
  have hcdf3 : f0.cdf 3 = 1 := by
    rw [FinDist.cdf_def, Finset.sum_range_succ, ← FinDist.cdf_def, hcdf2]
    dsimp only [f0]
    rw [ap_f0_probs 3]
    norm_num
  have hle : f0.median ≤ 3 := by
    rw [FinDist.median_def]
    exact FinDist.quantile_le_of_le_cdf f0 (by dsimp only [f0]; rw [ap_f0_support]; simp)
      (by rw [hcdf3]; norm_num)
  have hlt : ¬ (f0.median < 3) := by
    intro hlt
    have hle_half : (1 : ℝ) / 2 ≤ f0.cdf f0.median := by
      rw [FinDist.median_def]
      exact f0.le_cdf_quantile (q := 1 / 2) (by norm_num)
    have hmem := f0.quantile_mem_support (1 / 2)
    rw [← FinDist.median_def] at hmem
    dsimp only [f0] at hmem
    rw [ap_f0_support] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hm2 | hm3
    · change f0.median = 2 at hm2
      rw [hm2, hcdf2] at hle_half
      norm_num at hle_half
    · change f0.median = 3 at hm3
      omega
  exact le_antisymm hle (Nat.not_lt.mp hlt)

/-- Counterexample to the literal arc-pruning condition Eq. (14):
there exists an instance with equal-cardinality time bins, strictly positive travel times on
distinct arcs, and a feasible two-task route `[i₀, i₁]` whose literal pruning condition
Eq. (14) (using `P.binOf t` instead of `P.binOf \bar{F}_{i₀}`) holds for
every `t` in `[ES_{i₀} + p_{i₀,q}, LF_{i₀}^e + p_{i₀,q}]`. -/
theorem arcPruning_literal_counterexample :
    ∃ (P : TaskRoutingProblem) (M : StochasticTravelModel P)
      (_ : ∀ u v, u ≠ v → 0 < M.detTravelTime u v)
      (i₀ i₁ : Fin P.numTasks)
      (r : Route P.numTasks) (q : Fin P.numProfiles) (tl : ℕ),
      (∀ b₁ b₂ : Fin P.numBins, (P.binSet b₁).card = (P.binSet b₂).card) ∧
      i₀ ≠ i₁ ∧
      r.tasks = [i₀, i₁] ∧
      IsFeasibleTeamRoute P M r q tl ∧
      ∀ t ∈ Finset.Icc (P.earliestStart i₀ + P.procTime i₀ q)
        (P.extLatestFinish i₀ + P.procTime i₀ q),
        (0 < P.minServiceLevel ∧
          P.latestFinish i₁ <
            t + M.serviceQuantileTravelTime (P.binOf t) (some i₀) (some i₁) +
              P.procTime i₁ q) ∨
        P.extLatestFinish i₁ <
          t + M.worstCaseTravelTime (P.binOf t) (some i₀) (some i₁) + P.procTime i₁ q := by
  let st0 := apTravel.stepTimingState apProf0
    (StochasticTravelModel.initTimingState apProblem 0) apTask0
  let st1 := apTravel.stepTimingState apProf0 st0 apTask1
  have h01 : apTask0 ≠ apTask1 := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have hb01 : apBin0 ≠ apBin1 := by
    intro h; exact absurd (congrArg Fin.val h) (by decide)
  have htr0 : apTravel.travelTimeDist apBin0 (some apTask0) (some apTask1) =
      FinDist.dirac 10 := by
    apply FinDist.ext_prob
    intro m
    rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
    simp [apTravel, h01]
  have htr1_probs : ∀ m, (apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1)).prob m =
      if m = 1 then (3 : ℝ) / 10 else if m = 3 then 7 / 10 else 0 := by
    intro m
    rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
    have hdelay_eq :
        apTravel.delayDist apBin1 (some apTask0) (some apTask1) = apDelayArc01Bin1 := by
      have hb10 : apBin1 ≠ 0 := by
        intro h; exact absurd (congrArg Fin.val h) (by decide)
      simp [apTravel, hb10]
    rw [hdelay_eq, apDelayArc01Bin1_support, Finset.sum_pair (by omega)]
    simp only [apDelayArc01Bin1, FinDist.prob_ofFinset, apTravel, Option.some.injEq, h01,
      ↓reduceIte]
    norm_num
    rcases eq_or_ne m 1 with rfl | hm1
    · norm_num
    · rcases eq_or_ne m 3 with rfl | hm3
      · norm_num
      · simp [hm1, hm3]
  have hsq0 : apTravel.serviceQuantileTravelTime apBin0 (some apTask0) (some apTask1) = 10 := by
    rw [StochasticTravelModel.serviceQuantileTravelTime_def, htr0]
    have hmin_le : (FinDist.dirac 10).quantile apProblem.minServiceLevel ≤ 10 :=
      FinDist.quantile_le_of_le_cdf _ (by simp) (by simp [apProblem]; norm_num)
    have hge : 10 ≤ (FinDist.dirac 10).quantile apProblem.minServiceLevel := by
      simpa using (FinDist.dirac 10).minSupport_le_quantile apProblem.minServiceLevel
    omega
  have hsq1 : apTravel.serviceQuantileTravelTime apBin1 (some apTask0) (some apTask1) = 3 := by
    rw [StochasticTravelModel.serviceQuantileTravelTime_def]
    let d := apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1)
    have hsupp : d.support = {1, 3} := by
      ext m
      rw [FinDist.mem_support_iff_prob_pos]
      dsimp only [d]
      rw [htr1_probs]
      rcases eq_or_ne m 1 with rfl | h1
      · norm_num
      · rcases eq_or_ne m 3 with rfl | h3
        · norm_num
        · simp [h1, h3]
    have hcdf1 : d.cdf 1 = 3 / 10 := by
      rw [FinDist.cdf_def]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      dsimp only [d]
      rw [htr1_probs 0, htr1_probs 1]
      norm_num
    have hcdf3 : d.cdf 3 = 1 := by
      rw [FinDist.cdf_def]
      apply d.sum_prob_subset_eq_one
      rw [hsupp]
      intro k hk
      rw [Finset.mem_range]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    have hle : d.quantile apProblem.minServiceLevel ≤ 3 :=
      d.quantile_le_of_le_cdf (by rw [hsupp]; simp) (by rw [hcdf3]; simp [apProblem]; norm_num)
    have hlt : ¬ (d.quantile apProblem.minServiceLevel < 3) := by
      intro hlt
      have hge := d.le_cdf_quantile (q := apProblem.minServiceLevel) (by simp [apProblem]; norm_num)
      have hmem := d.quantile_mem_support apProblem.minServiceLevel
      rw [hsupp] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h3
      · rw [h1, hcdf1] at hge
        simp [apProblem] at hge
        norm_num at hge
      · omega
    exact le_antisymm hle (Nat.not_lt.mp hlt)
  have hst0_q : st0.qTime = 3 := by
    dsimp only [st0]
    rw [StochasticTravelModel.stepTimingState_def, StochasticTravelModel.initTimingState_def,
      StochasticTravelModel.quantileTravelTime_def]
    dsimp only
    have htr_d0 : apTravel.travelTimeDist (apProblem.binOf (FinDist.dirac 0).median) none
        (some apTask0) = apDelayDepot0.map (fun δ ↦ 1 + δ) := by
      apply FinDist.ext_prob
      intro m
      rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map, FinDist.prob_map]
      simp [apTravel]
    rw [htr_d0]
    have hq : apProblem.workforceQuantile = 1 := rfl
    rw [hq, FinDist.quantile_one_eq_maxSupport]
    have hmax : (apDelayDepot0.map (fun δ ↦ 1 + δ)).maxSupport = 2 := by
      have hs : (apDelayDepot0.map (fun δ ↦ 1 + δ)).support = {1, 2} := by
        rw [FinDist.support_map, apDelayDepot0_support]
        ext k
        simp
      refine le_antisymm ?_ ?_
      · have hm := (apDelayDepot0.map (fun δ ↦ 1 + δ)).maxSupport_mem_support
        rw [hs] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · exact (apDelayDepot0.map (fun δ ↦ 1 + δ)).le_maxSupport (by rw [hs]; simp)
    rw [hmax]
    simp [apProblem]
  have hst1_probs : ∀ n, st1.dist.prob n =
      if n = 4 then (6 : ℝ) / 50
      else if n = 6 then 14 / 50
      else if n = 5 then 9 / 50
      else if n = 7 then 21 / 50
      else 0 := by
    intro n
    dsimp only [st1]
    rw [StochasticTravelModel.stepTimingState_def]
    dsimp only
    have hmed : st0.dist.median = 3 := ap_f0_median
    have hbin : apProblem.binOf st0.dist.median = apBin1 := by
      rw [hmed]
      ext
      simp [apProblem]
    have hloc : st0.loc = some apTask0 := by
      dsimp only [st0]; rw [StochasticTravelModel.stepTimingState_def]
    rw [hbin, hloc, FinDist.stepDist_eq_map_add, FinDist.prob_map]
    let dadd := st0.dist.add (apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1))
    have htr1_supp :
        (apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1)).support = {1, 3} := by
      ext m
      rw [FinDist.mem_support_iff_prob_pos, htr1_probs]
      rcases eq_or_ne m 1 with rfl | h1
      · norm_num
      · rcases eq_or_ne m 3 with rfl | h3
        · norm_num
        · simp [h1, h3]
    have hsupp_add : dadd.support = {3, 4, 5, 6} := by
      dsimp only [dadd]
      rw [FinDist.support_add, ap_f0_support, htr1_supp]
      ext k
      simp only [Finset.mem_image₂, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
      · intro hk
        rcases hk with rfl | rfl | rfl | rfl
        · exact ⟨2, Or.inl rfl, 1, Or.inl rfl, rfl⟩
        · exact ⟨3, Or.inr rfl, 1, Or.inl rfl, rfl⟩
        · exact ⟨2, Or.inl rfl, 3, Or.inr rfl, rfl⟩
        · exact ⟨3, Or.inr rfl, 3, Or.inr rfl, rfl⟩
    have hp3 : dadd.prob 3 = 6 / 50 := by
      dsimp only [dadd]
      rw [FinDist.prob_add, ap_f0_support, Finset.sum_pair (by omega), ap_f0_probs 2,
        ap_f0_probs 3, htr1_probs 1, htr1_probs 0]
      norm_num
    have hp4 : dadd.prob 4 = 9 / 50 := by
      dsimp only [dadd]
      rw [FinDist.prob_add, ap_f0_support, Finset.sum_pair (by omega), ap_f0_probs 2,
        ap_f0_probs 3, htr1_probs 2, htr1_probs 1]
      norm_num
    have hp5 : dadd.prob 5 = 14 / 50 := by
      dsimp only [dadd]
      rw [FinDist.prob_add, ap_f0_support, Finset.sum_pair (by omega), ap_f0_probs 2,
        ap_f0_probs 3, htr1_probs 3, htr1_probs 2]
      norm_num
    have hp6 : dadd.prob 6 = 21 / 50 := by
      dsimp only [dadd]
      rw [FinDist.prob_add, ap_f0_support, Finset.sum_pair (by omega), ap_f0_probs 2,
        ap_f0_probs 3, htr1_probs 4, htr1_probs 3]
      norm_num
    change ∑ k ∈ dadd.support, (if n = max k (apProblem.earliestStart apTask1) +
        apProblem.procTime apTask1 apProf0 then dadd.prob k else 0) = _
    rw [hsupp_add]
    simp only [Finset.sum_insert (by simp : (3 : ℕ) ∉ ({4, 5, 6} : Finset ℕ)),
      Finset.sum_insert (by simp : (4 : ℕ) ∉ ({5, 6} : Finset ℕ)),
      Finset.sum_insert (by simp : (5 : ℕ) ∉ ({6} : Finset ℕ)),
      Finset.sum_singleton, hp3, hp4, hp5, hp6]
    simp only [apProblem]
    rcases eq_or_ne n 4 with rfl | h4
    · norm_num
    · rcases eq_or_ne n 6 with rfl | h6
      · norm_num
      · rcases eq_or_ne n 5 with rfl | h5
        · norm_num
        · rcases eq_or_ne n 7 with rfl | h7
          · norm_num
          · simp [h4, h6, h5, h7]
  have hst1_supp : st1.dist.support = {4, 5, 6, 7} := by
    ext n
    rw [FinDist.mem_support_iff_prob_pos, hst1_probs]
    rcases eq_or_ne n 4 with rfl | h4
    · norm_num
    · rcases eq_or_ne n 5 with rfl | h5
      · norm_num
      · rcases eq_or_ne n 6 with rfl | h6
        · norm_num
        · rcases eq_or_ne n 7 with rfl | h7
          · norm_num
          · simp [h4, h5, h6, h7]
  have hst1_q : st1.qTime = 7 := by
    dsimp only [st1]
    rw [StochasticTravelModel.stepTimingState_def]
    dsimp only
    have hmed : st0.dist.median = 3 := ap_f0_median
    have hbin : apProblem.binOf st0.dist.median = apBin1 := by
      rw [hmed]; ext; simp [apProblem]
    have hloc : st0.loc = some apTask0 := by
      dsimp only [st0]; rw [StochasticTravelModel.stepTimingState_def]
    rw [hbin, hloc, hst0_q, StochasticTravelModel.quantileTravelTime_def]
    have hq : apProblem.workforceQuantile = 1 := rfl
    rw [hq, FinDist.quantile_one_eq_maxSupport]
    have htr1_supp :
        (apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1)).support = {1, 3} := by
      ext m
      rw [FinDist.mem_support_iff_prob_pos, htr1_probs]
      rcases eq_or_ne m 1 with rfl | h1
      · norm_num
      · rcases eq_or_ne m 3 with rfl | h3
        · norm_num
        · simp [h1, h3]
    have hmax3 :
        (apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1)).maxSupport = 3 := by
      refine le_antisymm ?_ ?_
      · have hm :=
          (apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1)).maxSupport_mem_support
        rw [htr1_supp] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      · exact (apTravel.travelTimeDist apBin1 (some apTask0) (some apTask1)).le_maxSupport
          (by rw [htr1_supp]; simp)
    rw [hmax3]
    simp [apProblem]
  let r : Route apProblem.numTasks := ⟨[apTask0, apTask1], by simp⟩
  have hpos_det : ∀ u v, u ≠ v → 0 < apTravel.detTravelTime u v := by
    intro u v huv; simp [apTravel, huv]
  have hbins_eq : ∀ b₁ b₂ : Fin apProblem.numBins,
      (apProblem.binSet b₁).card = (apProblem.binSet b₂).card := by
    intro b₁ b₂
    simp [apProblem]
  refine ⟨apProblem, apTravel, hpos_det, apTask0, apTask1, r, apProf0, 0,
    hbins_eq, by simp [apTask0, apTask1, Fin.ext_iff], rfl, ?_, ?_⟩
  · rw [isFeasibleTeamRoute_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Route.isElementary_def]
      simp [r, apTask0, apTask1, Fin.ext_iff]
    · rw [TaskRoutingProblem.mem_routeProfiles_iff]
      intro i _
      dsimp only [apProblem, apProf0]
      exact Finset.mem_singleton_self 0
    · simp only [StochasticTravelModel.routeReturnTime_def,
        StochasticTravelModel.routeFinalTaskState_def, r,
        StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
        StochasticTravelModel.quantileTravelTime_def]
      change Finset.Icc 0 (st1.qTime + (apTravel.travelTimeDist
        (apProblem.binOf st1.dist.median) st1.loc none).quantile apProblem.workforceQuantile) ⊆
        apProblem.horizon
      have htr_ret : apTravel.travelTimeDist (apProblem.binOf st1.dist.median) st1.loc none =
          FinDist.dirac 1 := by
        apply FinDist.ext_prob
        intro m
        rw [StochasticTravelModel.travelTimeDist_def, FinDist.prob_map]
        have hloc : st1.loc = some apTask1 := by
          dsimp only [st1]; rw [StochasticTravelModel.stepTimingState_def]
        simp [apTravel, hloc]
      rw [htr_ret, hst1_q]
      have hq : apProblem.workforceQuantile = 1 := rfl
      rw [hq, FinDist.quantile_one_eq_maxSupport, FinDist.maxSupport_dirac]
      intro τ hτ
      rw [Finset.mem_Icc] at hτ
      dsimp only [apProblem]
      rw [Finset.mem_range]
      omega
    · intro rec hrec
      simp only [StochasticTravelModel.routeStepRecords_def, r,
        StochasticTravelModel.evalTaskSteps_cons, StochasticTravelModel.evalTaskSteps_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hrec
      rcases hrec with rfl | rfl
      · refine ⟨?_, ?_⟩
        · rw [satisfiesChanceConstraint_def]
          have h1 : (apTravel.stepTimingState apProf0
              (StochasticTravelModel.initTimingState apProblem 0) apTask0).dist.cdf
              (apProblem.latestFinish apTask0) = 1 := by
            rw [FinDist.cdf_def]
            apply FinDist.sum_prob_subset_eq_one
            rw [ap_f0_support]
            intro t ht
            rw [Finset.mem_range]
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            simp [apProblem, apTask0]
            omega
          rw [h1]
          simp [apProblem]
          norm_num
        · rw [satisfiesExtTimeWindow_iff_forall_support]
          intro t ht
          rw [ap_f0_support] at ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          simp [apProblem, apTask0]
          omega
      · refine ⟨?_, ?_⟩
        · rw [satisfiesChanceConstraint_def]
          have hcdf6 : st1.dist.cdf 6 = 29 / 50 := by
            rw [FinDist.cdf_def]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
            rw [hst1_probs 0, hst1_probs 1, hst1_probs 2, hst1_probs 3, hst1_probs 4,
              hst1_probs 5, hst1_probs 6]
            norm_num
          change apProblem.minServiceLevel ≤ st1.dist.cdf (apProblem.latestFinish apTask1)
          have hlf1 : apProblem.latestFinish apTask1 = 6 := rfl
          rw [hlf1, hcdf6]
          simp [apProblem]
          norm_num
        · rw [satisfiesExtTimeWindow_iff_forall_support]
          intro t ht
          change t ∈ st1.dist.support at ht
          rw [hst1_supp] at ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          simp [apProblem, apTask1]
          omega
  · intro t ht
    rw [Finset.mem_Icc] at ht
    simp [apProblem] at ht
    left
    refine ⟨by simp [apProblem], ?_⟩
    by_cases ht2 : t ≤ 2
    · have hbin : apProblem.binOf t = apBin0 := by
        ext
        simp only [apProblem]
        omega
      rw [hbin, hsq0]
      simp [apProblem]
    · have hbin : apProblem.binOf t = apBin1 := by
        ext
        simp only [apProblem]
        omega
      rw [hbin, hsq1]
      simp [apProblem]
      omega

end ArcPruningCounterexample

end Papers.arxiv_2405_20912
