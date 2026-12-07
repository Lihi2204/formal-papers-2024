module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: The Anh Han, Manh Hong Duong, and Matjaz Perc,
"Evolutionary mechanisms that promote cooperation may not promote social welfare",
arXiv:2408.05373 (v2), https://arxiv.org/abs/2408.05373 (J. R. Soc. Interface 21, 20240547, 2024,
DOI 10.1098/rsif.2024.0547). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
equations, and analytical results translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2408_05373.PrisonersDilemma
public import Papers.arxiv_2408_05373.StationaryDistribution
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Institutional Incentives: Cooperation Equivalence, Efficiency Trichotomy, and Welfare Optimality

This module formalizes the institutional reward and institutional punishment models, universal
cooperation equivalence, closed-form net social welfare identities, one-dimensional birth-death
stationary product representation, monotonicity in incentive impact, efficiency trichotomy, and
welfare-optimality versus cost-minimization analysis from Section 3.2, Discussion, and Supporting
Information Figures S4–S6 of Han, Duong, and Perc (`arXiv:2408.05373v2`):

- **Institutional reward and punishment models (`instRewardFitness`, `instPunishFitness`,
  `instRewardPolicy`, `instPunishPolicy`)**: two-strategy well-mixed PD population (`0` = $C$,
  `1` = $D$) adding $\delta$ to cooperators at per-capita cost $\delta / a$ or subtracting $\delta$
  from defectors at per-capita cost $\delta / b$.
- **Universal cooperation equivalence (`instRewardCoopFreq_eq_instPunishCoopFreq`)**: for all
  $N \ge 1$, $\mu \in (0, 1]$, $\beta, R, S, T, P, \delta \in \mathbb{R}$, reward and punishment
  with equal recipient impact $\delta$ induce identical pairwise fitness differences, transition
  matrices, stationary distributions, and equilibrium cooperation frequencies.
- **Closed-form net welfare and equal-efficiency superiority**: exact formulas
  `instRewardNetWelfare_eq` and `instPunishNetWelfare_eq`, proving strictly higher net social
  welfare under reward than punishment at every equal efficiency $a = b \ge 1$ and $\delta > 0$
  (`instRewardNetWelfare_gt_instPunishNetWelfare_of_ge_one`), and for $0 < a < 1$ whenever
  $f_C < (1 + a) / 2$ (in particular $f_C \le 1 / 2$).
- **1D birth-death stationary product and strict monotonicity in $\delta$**: identification
  `populationStateTwoEquivFin` of $\Delta^2_N$ with $\mathrm{Fin}\,(N + 1)$, detailed balance
  (`stationaryDist_two_detailed_balance`), explicit product formula (`stationaryDist_two_eq_prod`),
  and strict monotonicity of equilibrium cooperation (`strictMono_instRewardCoopFreq_delta`) and
  expected institutional cost (`strictMono_instRewardExpectedCost_delta`) in $\delta$.
- **Three-regime efficiency trichotomy, interior welfare optimum, cost-minimization misalignment,
  dilemma-strength monotonicity, and dimensional consistency**: limits as $\delta \to +\infty$ for
  $a > 1$ ($+\infty$), $a = 1$ (pure PD welfare), $0 < a < 1$ ($-\infty$), and $b > 0$ ($-\infty$);
  interior global welfare maximizer at sub-maximal cooperation; misalignment between minimal-cost
  threshold control and social-welfare maximization for $a > 1$; $+c$ additive payoff-shift
  covariance under $(R + c, P + c)$ (see `WeakerDilemmaWelfare.lean` for genuine weaker-dilemma
  monotonicity as $R - P$ increases); and the benchmark witness separating `unnormalizedNetWelfare`
  from `netSocialWelfare`.

## Source correspondence

Anchored to `revised1_-_clean.tex` (`arXiv:2408.05373v2`),
Section 3.2 (*Institutional incentives*, lines 341–365), Discussion (line 408), and Supporting
Information Figures S4–S6 (lines 510–539).

## Formalization Notes

See `README.md#formalization-notes` for the dimensional mismatch in Section 2.3 (line 267)
between `unnormalizedNetWelfare` and per-capita `netSocialWelfare`, witnessed here by
`benchmark_unnormalized_vs_net_welfare_counterexample`.
-/

public section

namespace Papers.arxiv_2408_05373

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

section InstitutionalModels

/-- Effective fitness under institutional reward adding `δ` to cooperators (`0`). -/
noncomputable def instRewardFitness (R S T P δ : ℝ) {N : ℕ}
    (n : PopulationState 2 N) (i : Fin 2) : ℝ :=
  pairwiseFitness (pdPayoffMatrix R S T P) n i + if i = 0 then δ else 0

/-- Definitional equality for `instRewardFitness`. -/
theorem instRewardFitness_def (R S T P δ : ℝ) {N : ℕ}
    (n : PopulationState 2 N) (i : Fin 2) :
    instRewardFitness R S T P δ n i =
      pairwiseFitness (pdPayoffMatrix R S T P) n i + if i = 0 then δ else 0 := by rfl

@[simp] theorem instRewardFitness_zero (R S T P δ : ℝ) {N : ℕ} (n : PopulationState 2 N) :
    instRewardFitness R S T P δ n 0 = pairwiseFitness (pdPayoffMatrix R S T P) n 0 + δ := by
  simp [instRewardFitness]

@[simp] theorem instRewardFitness_one (R S T P δ : ℝ) {N : ℕ} (n : PopulationState 2 N) :
    instRewardFitness R S T P δ n 1 = pairwiseFitness (pdPayoffMatrix R S T P) n 1 := by
  simp [instRewardFitness]

/-- Effective fitness under institutional punishment subtracting `δ` from defectors (`1`). -/
noncomputable def instPunishFitness (R S T P δ : ℝ) {N : ℕ}
    (n : PopulationState 2 N) (i : Fin 2) : ℝ :=
  pairwiseFitness (pdPayoffMatrix R S T P) n i - if i = 1 then δ else 0

/-- Definitional equality for `instPunishFitness`. -/
theorem instPunishFitness_def (R S T P δ : ℝ) {N : ℕ}
    (n : PopulationState 2 N) (i : Fin 2) :
    instPunishFitness R S T P δ n i =
      pairwiseFitness (pdPayoffMatrix R S T P) n i - if i = 1 then δ else 0 := by rfl

@[simp] theorem instPunishFitness_zero (R S T P δ : ℝ) {N : ℕ} (n : PopulationState 2 N) :
    instPunishFitness R S T P δ n 0 = pairwiseFitness (pdPayoffMatrix R S T P) n 0 := by
  simp [instPunishFitness]

@[simp] theorem instPunishFitness_one (R S T P δ : ℝ) {N : ℕ} (n : PopulationState 2 N) :
    instPunishFitness R S T P δ n 1 = pairwiseFitness (pdPayoffMatrix R S T P) n 1 - δ := by
  simp [instPunishFitness]

/-- Per-capita institutional budget policy spending `δ / a` per cooperator (`0`). -/
noncomputable def instRewardPolicy (δ a : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 0 then δ / a else 0

@[simp] theorem instRewardPolicy_zero (δ a : ℝ) : instRewardPolicy δ a 0 = δ / a := by rfl
@[simp] theorem instRewardPolicy_one (δ a : ℝ) : instRewardPolicy δ a 1 = 0 := by rfl

/-- Per-capita institutional budget policy spending `δ / b` per defector (`1`). -/
noncomputable def instPunishPolicy (δ b : ℝ) : Fin 2 → ℝ := fun i ↦ if i = 1 then δ / b else 0

@[simp] theorem instPunishPolicy_zero (δ b : ℝ) : instPunishPolicy δ b 0 = 0 := by rfl
@[simp] theorem instPunishPolicy_one (δ b : ℝ) : instPunishPolicy δ b 1 = δ / b := by rfl

/-- Equilibrium cooperation frequency $f_C$ under institutional reward. -/
noncomputable def instRewardCoopFreq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ : ℝ) : ℝ :=
  strategyFreq (stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ)) 0

/-- Definitional equality for `instRewardCoopFreq`. -/
theorem instRewardCoopFreq_def {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ : ℝ) :
    instRewardCoopFreq hN hμ0 hμ1 β R S T P δ =
      strategyFreq (stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ)) 0 := by
  rfl

/-- Equilibrium cooperation frequency $f_C$ under institutional punishment. -/
noncomputable def instPunishCoopFreq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ : ℝ) : ℝ :=
  strategyFreq (stationaryDist (by omega) hN hμ0 hμ1 β (instPunishFitness R S T P δ)) 0

/-- Expected total institutional cost per evolutionary step under institutional reward. -/
noncomputable def instRewardExpectedCost {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ a : ℝ) : ℝ :=
  expectedInstCost (instRewardPolicy δ a)
    (stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ))

/-- Expected total institutional cost per evolutionary step under institutional punishment. -/
noncomputable def instPunishExpectedCost {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ b : ℝ) : ℝ :=
  expectedInstCost (instPunishPolicy δ b)
    (stationaryDist (by omega) hN hμ0 hμ1 β (instPunishFitness R S T P δ))

/-- Per-capita net social welfare $SW(\Theta) - E(\Theta) / N$ under institutional reward. -/
noncomputable def instRewardNetWelfare {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ a : ℝ) : ℝ :=
  netSocialWelfare (stateTotalPayoff (instRewardFitness R S T P δ)) (instRewardPolicy δ a)
    (stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ))

/-- Per-capita net social welfare $SW(\Theta) - E(\Theta) / N$ under institutional punishment. -/
noncomputable def instPunishNetWelfare {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ b : ℝ) : ℝ :=
  netSocialWelfare (stateTotalPayoff (instPunishFitness R S T P δ)) (instPunishPolicy δ b)
    (stationaryDist (by omega) hN hμ0 hμ1 β (instPunishFitness R S T P δ))

/-- Literal Section 2.3 unnormalized expression $SW(\Theta) - E(\Theta)$ under institutional
reward. -/
noncomputable def instRewardUnnormalizedNetWelfare {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R S T P δ a : ℝ) : ℝ :=
  unnormalizedNetWelfare (stateTotalPayoff (instRewardFitness R S T P δ)) (instRewardPolicy δ a)
    (stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ))

end InstitutionalModels

section CooperationEquivalence

/-- Cooperator-minus-defector fitness difference is identical under institutional reward and
institutional punishment with equal recipient impact `δ`. -/
theorem instRewardFitness_sub_eq_instPunishFitness_sub (R S T P δ : ℝ) {N : ℕ}
    (n : PopulationState 2 N) :
    instRewardFitness R S T P δ n 0 - instRewardFitness R S T P δ n 1 =
      instPunishFitness R S T P δ n 0 - instPunishFitness R S T P δ n 1 := by
  simp only [instRewardFitness_zero, instRewardFitness_one,
    instPunishFitness_zero, instPunishFitness_one]; ring

private lemma instRewardFitness_diff_congr (R S T P δ : ℝ) {N : ℕ}
    (n : PopulationState 2 N) (i j : Fin 2) (hij : i ≠ j) :
    instRewardFitness R S T P δ n i - instRewardFitness R S T P δ n j =
      instPunishFitness R S T P δ n i - instPunishFitness R S T P δ n j := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact absurd rfl hij
  · exact instRewardFitness_sub_eq_instPunishFitness_sub R S T P δ n
  · linarith [instRewardFitness_sub_eq_instPunishFitness_sub R S T P δ n]
  · exact absurd rfl hij

/-- Institutional reward and punishment with equal recipient impact `δ` generate the exact same
evolutionary Markov transition matrix. -/
theorem instRewardTransitionMatrix_eq_instPunishTransitionMatrix (N : ℕ) (μ β R S T P δ : ℝ) :
    evolTransitionMatrix 2 N μ β (instRewardFitness R S T P δ) =
      evolTransitionMatrix 2 N μ β (instPunishFitness R S T P δ) :=
  evolTransitionMatrix_congr_fitness_diff 2 N μ β fun n i j hij _ _ ↦
    instRewardFitness_diff_congr R S T P δ n i j hij

/-- Institutional reward and punishment with equal recipient impact `δ` induce the exact same
unique stationary distribution. -/
theorem instRewardStationaryDist_eq_instPunishStationaryDist {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β R S T P δ : ℝ) :
    stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ) =
      stationaryDist (by omega) hN hμ0 hμ1 β (instPunishFitness R S T P δ) :=
  stationaryDist_congr_fitness_diff (by omega) hN hμ0 hμ1 β fun n i j hij _ _ ↦
    instRewardFitness_diff_congr R S T P δ n i j hij

/-- **Universal cooperation equivalence**: for all `1 ≤ N`, `0 < μ ≤ 1`, `β, R, S, T, P, δ`,
institutional reward and institutional punishment yield the exact same equilibrium cooperation
frequency. -/
theorem instRewardCoopFreq_eq_instPunishCoopFreq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β R S T P δ : ℝ) :
    instRewardCoopFreq hN hμ0 hμ1 β R S T P δ = instPunishCoopFreq hN hμ0 hμ1 β R S T P δ := by
  simp only [instRewardCoopFreq, instPunishCoopFreq,
    instRewardStationaryDist_eq_instPunishStationaryDist]

/-- When efficiencies match (`a = b`) and per-recipient budget `θ` is fixed (`δ = θ * a = θ * b`),
institutional reward and punishment induce the exact same equilibrium cooperation frequency. -/
theorem instRewardCoopFreq_eq_instPunishCoopFreq_of_eq_eff {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β R S T P θ a b : ℝ) (hab : a = b) :
    instRewardCoopFreq hN hμ0 hμ1 β R S T P (θ * a) =
      instPunishCoopFreq hN hμ0 hμ1 β R S T P (θ * b) := by
  subst hab; exact instRewardCoopFreq_eq_instPunishCoopFreq hN hμ0 hμ1 β R S T P (θ * a)

end CooperationEquivalence

section NetWelfareComparison

private lemma one_le_real_of_nat {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- Closed-form expected institutional cost under `instRewardPolicy δ a`. -/
theorem expectedInstCost_instRewardPolicy {N : ℕ} (hN : 1 ≤ N) (δ a : ℝ)
    (p : PopulationState 2 N → ℝ) :
    expectedInstCost (instRewardPolicy δ a) p = (N : ℝ) * (δ / a) * strategyFreq p 0 := by
  have hNpos := one_le_real_of_nat hN
  simp only [expectedInstCost_def, stateInstBudget_def, Fin.sum_univ_two,
    instRewardPolicy_zero, instRewardPolicy_one, mul_zero, add_zero, strategyFreq_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hNpos.ne']

/-- Closed-form expected institutional cost under `instPunishPolicy δ b`. -/
theorem expectedInstCost_instPunishPolicy {N : ℕ} (hN : 1 ≤ N) (δ b : ℝ)
    {p : PopulationState 2 N → ℝ} (hp : IsProbDist p) :
    expectedInstCost (instPunishPolicy δ b) p =
      (N : ℝ) * (δ / b) * (1 - strategyFreq p 0) := by
  have hNpos := one_le_real_of_nat hN
  have hsum := sum_strategyFreq_eq_one hN hp; rw [Fin.sum_univ_two] at hsum
  have hcost1 : expectedInstCost (instPunishPolicy δ b) p =
      (N : ℝ) * (δ / b) * strategyFreq p 1 := by
    simp only [expectedInstCost_def, stateInstBudget_def, Fin.sum_univ_two,
      instPunishPolicy_zero, instPunishPolicy_one, mul_zero, zero_add, strategyFreq_def,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hNpos.ne']
  rw [hcost1, show strategyFreq p 1 = 1 - strategyFreq p 0 by linarith]

/-- Closed-form population welfare (before subtracting institutional cost) under
`instRewardFitness`. -/
theorem socialWelfare_stateTotalPayoff_instReward {N : ℕ} (hN : 1 ≤ N) (R S T P δ : ℝ)
    (p : PopulationState 2 N → ℝ) :
    socialWelfare (stateTotalPayoff (instRewardFitness R S T P δ)) p =
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P)) p +
        δ * strategyFreq p 0 := by
  have hNpos := one_le_real_of_nat hN
  simp only [socialWelfare_def, matrixStateTotalPayoff_def, stateTotalPayoff_def,
    Fin.sum_univ_two, instRewardFitness_zero, instRewardFitness_one, strategyFreq_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hNpos.ne']; ring

/-- Closed-form population welfare (before subtracting institutional cost) under
`instPunishFitness`. -/
theorem socialWelfare_stateTotalPayoff_instPunish {N : ℕ} (hN : 1 ≤ N) (R S T P δ : ℝ)
    {p : PopulationState 2 N → ℝ} (hp : IsProbDist p) :
    socialWelfare (stateTotalPayoff (instPunishFitness R S T P δ)) p =
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P)) p -
        δ * (1 - strategyFreq p 0) := by
  have hNpos := one_le_real_of_nat hN
  have hsum := sum_strategyFreq_eq_one hN hp; rw [Fin.sum_univ_two] at hsum
  have hsw1 : socialWelfare (stateTotalPayoff (instPunishFitness R S T P δ)) p =
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P)) p -
        δ * strategyFreq p 1 := by
    simp only [socialWelfare_def, matrixStateTotalPayoff_def, stateTotalPayoff_def,
      Fin.sum_univ_two, instPunishFitness_zero, instPunishFitness_one, strategyFreq_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hNpos.ne']; ring
  rw [hsw1, show strategyFreq p 1 = 1 - strategyFreq p 0 by linarith]

/-- Exact closed-form per-capita net social welfare under institutional reward. -/
theorem instRewardNetWelfare_eq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ a : ℝ) :
    instRewardNetWelfare hN hμ0 hμ1 β R S T P δ a =
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P))
        (stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ)) +
        δ * (1 - 1 / a) * instRewardCoopFreq hN hμ0 hμ1 β R S T P δ := by
  have hNpos := one_le_real_of_nat hN
  simp only [instRewardNetWelfare, netSocialWelfare_def, instRewardCoopFreq,
    socialWelfare_stateTotalPayoff_instReward hN, expectedInstCost_instRewardPolicy hN]
  field_simp [hNpos.ne']; ring

/-- Exact closed-form per-capita net social welfare under institutional punishment. -/
theorem instPunishNetWelfare_eq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ b : ℝ) :
    instPunishNetWelfare hN hμ0 hμ1 β R S T P δ b =
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P))
        (stationaryDist (by omega) hN hμ0 hμ1 β (instPunishFitness R S T P δ)) -
        δ * (1 + 1 / b) * (1 - instPunishCoopFreq hN hμ0 hμ1 β R S T P δ) := by
  have hNpos := one_le_real_of_nat hN
  have hp := stationaryDist_isProbDist (by omega : 2 ≤ 2) hN hμ0 hμ1 β
    (instPunishFitness R S T P δ)
  simp only [instPunishNetWelfare, netSocialWelfare_def, instPunishCoopFreq,
    socialWelfare_stateTotalPayoff_instPunish hN R S T P δ hp,
    expectedInstCost_instPunishPolicy hN δ b hp]
  field_simp [hNpos.ne']; ring

/-- Exact net social welfare gap between institutional reward and punishment at equal efficiency
`a = b`. -/
theorem instRewardNetWelfare_sub_instPunishNetWelfare_of_eq_eff {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β R S T P δ a : ℝ) :
    instRewardNetWelfare hN hμ0 hμ1 β R S T P δ a -
      instPunishNetWelfare hN hμ0 hμ1 β R S T P δ a =
      δ * (1 + (1 - 2 * instRewardCoopFreq hN hμ0 hμ1 β R S T P δ) / a) := by
  rw [instRewardNetWelfare_eq, instPunishNetWelfare_eq,
    ← instRewardStationaryDist_eq_instPunishStationaryDist,
    ← instRewardCoopFreq_eq_instPunishCoopFreq]
  ring

/-- Universal positive mutation lower bound on `instRewardCoopFreq`. -/
theorem instRewardCoopFreq_ge_floor {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ : ℝ) :
    μ / ((N : ℝ) * (μ + 1)) ≤ instRewardCoopFreq hN hμ0 hμ1 β R S T P δ := by
  have h := strategyFreq_stationaryDist_ge_floor (by omega : 2 ≤ 2) hN hμ0 hμ1 β
    (instRewardFitness R S T P δ) 0
  rwa [show μ + ((2 : ℕ) : ℝ) - 1 = μ + 1 by push_cast; ring] at h

/-- Universal positive mutation lower bound on `1 - instRewardCoopFreq`. -/
theorem one_sub_instRewardCoopFreq_ge_floor {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R S T P δ : ℝ) :
    μ / ((N : ℝ) * (μ + 1)) ≤ 1 - instRewardCoopFreq hN hμ0 hμ1 β R S T P δ := by
  have hsum := sum_strategyFreq_eq_one hN
    (stationaryDist_isProbDist (by omega : 2 ≤ 2) hN hμ0 hμ1 β (instRewardFitness R S T P δ))
  rw [Fin.sum_univ_two] at hsum
  have h1 := strategyFreq_stationaryDist_ge_floor (by omega : 2 ≤ 2) hN hμ0 hμ1 β
    (instRewardFitness R S T P δ) 1
  rw [show μ + ((2 : ℕ) : ℝ) - 1 = μ + 1 by push_cast; ring] at h1
  change μ / ((N : ℝ) * (μ + 1)) ≤ strategyFreq _ 1 at h1
  change μ / ((N : ℝ) * (μ + 1)) ≤ 1 - strategyFreq _ 0; linarith

/-- Strict positivity of `instRewardCoopFreq` for `1 ≤ N` and `0 < μ ≤ 1`. -/
theorem instRewardCoopFreq_pos {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ : ℝ) :
    0 < instRewardCoopFreq hN hμ0 hμ1 β R S T P δ :=
  lt_of_lt_of_le (div_pos hμ0 (mul_pos (one_le_real_of_nat hN) (by linarith)))
    (instRewardCoopFreq_ge_floor hN hμ0 hμ1 β R S T P δ)

/-- Strict upper bound `instRewardCoopFreq < 1` for `1 ≤ N` and `0 < μ ≤ 1`. -/
theorem instRewardCoopFreq_lt_one {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ : ℝ) :
    instRewardCoopFreq hN hμ0 hμ1 β R S T P δ < 1 := by
  have hfloor : 0 < μ / ((N : ℝ) * (μ + 1)) :=
    div_pos hμ0 (mul_pos (one_le_real_of_nat hN) (by linarith))
  linarith [one_sub_instRewardCoopFreq_ge_floor hN hμ0 hμ1 β R S T P δ]

/-- **Equal-efficiency welfare superiority (`1 ≤ a`)**: for all `1 ≤ N`, `0 < μ ≤ 1`,
`β, R, S, T, P`, `0 < δ`, and `1 ≤ a`, institutional reward achieves strictly higher per-capita
net social welfare than institutional punishment at equal efficiency `a = b`. -/
theorem instRewardNetWelfare_gt_instPunishNetWelfare_of_ge_one {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β R S T P δ a : ℝ) (hδ : 0 < δ) (ha : 1 ≤ a) :
    instPunishNetWelfare hN hμ0 hμ1 β R S T P δ a <
      instRewardNetWelfare hN hμ0 hμ1 β R S T P δ a := by
  have hlt1 := instRewardCoopFreq_lt_one hN hμ0 hμ1 β R S T P δ
  have hapos : 0 < a := by linarith
  have hpos : 0 < 1 + (1 - 2 * instRewardCoopFreq hN hμ0 hμ1 β R S T P δ) / a := by
    rw [one_add_div hapos.ne']; exact div_pos (by linarith) hapos
  have hdiff := instRewardNetWelfare_sub_instPunishNetWelfare_of_eq_eff hN hμ0 hμ1 β R S T P δ a
  linarith [mul_pos hδ hpos]

/-- For `0 < a` and `0 < δ`, institutional reward achieves strictly higher net social welfare than
institutional punishment whenever `instRewardCoopFreq < (1 + a) / 2`. -/
theorem instRewardNetWelfare_gt_instPunishNetWelfare_of_lt_one {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β R S T P δ a : ℝ) (hδ : 0 < δ) (ha : 0 < a)
    (hf : instRewardCoopFreq hN hμ0 hμ1 β R S T P δ < (1 + a) / 2) :
    instPunishNetWelfare hN hμ0 hμ1 β R S T P δ a <
      instRewardNetWelfare hN hμ0 hμ1 β R S T P δ a := by
  have hpos : 0 < 1 + (1 - 2 * instRewardCoopFreq hN hμ0 hμ1 β R S T P δ) / a := by
    rw [one_add_div ha.ne']; exact div_pos (by linarith) ha
  have hdiff := instRewardNetWelfare_sub_instPunishNetWelfare_of_eq_eff hN hμ0 hμ1 β R S T P δ a
  linarith [mul_pos hδ hpos]

/-- In particular, for any `0 < a` and `0 < δ`, institutional reward outperforms institutional
punishment in net social welfare whenever `instRewardCoopFreq ≤ 1 / 2`. -/
theorem instRewardNetWelfare_gt_instPunishNetWelfare_of_le_half {N : ℕ} (hN : 1 ≤ N) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β R S T P δ a : ℝ) (hδ : 0 < δ) (ha : 0 < a)
    (hf : instRewardCoopFreq hN hμ0 hμ1 β R S T P δ ≤ 1 / 2) :
    instPunishNetWelfare hN hμ0 hμ1 β R S T P δ a <
      instRewardNetWelfare hN hμ0 hμ1 β R S T P δ a :=
  instRewardNetWelfare_gt_instPunishNetWelfare_of_lt_one hN hμ0 hμ1 β R S T P δ a hδ ha
    (by linarith)

end NetWelfareComparison

section OneDimBirthDeath

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (g1 g2 : ι → ℝ)
    (hg1 : ∀ i ∈ s, 0 ≤ g1 i) (hg12 : ∀ i ∈ s, g1 i ≤ g2 i) :
    ∏ i ∈ s, g1 i ≤ ∏ i ∈ s, g2 i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hg12 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg12 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hg1 i (Finset.mem_insert_of_mem hi))
      ((hg1 a (Finset.mem_insert_self a s)).trans (hg12 a (Finset.mem_insert_self a s)))

/-- Construct `(k, N - k) : PopulationState 2 N` from cooperator count `k : Fin (N + 1)`. -/
def stateOfCoopCount (N : ℕ) (k : Fin (N + 1)) : PopulationState 2 N :=
  Subtype.mk (fun i ↦ if i = 0 then k else ⟨N - (k : ℕ), by omega⟩)
    (by rw [Fin.sum_univ_two]; simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]; omega)

@[simp]
theorem stateOfCoopCount_zero (N : ℕ) (k : Fin (N + 1)) :
    ((stateOfCoopCount N k).1 0 : ℕ) = (k : ℕ) := by rfl

@[simp]
theorem stateOfCoopCount_one (N : ℕ) (k : Fin (N + 1)) :
    ((stateOfCoopCount N k).1 1 : ℕ) = N - (k : ℕ) := by rfl

/-- Equivalence between `PopulationState 2 N` and `Fin (N + 1)` indexed by cooperator count. -/
def populationStateTwoEquivFin (N : ℕ) : PopulationState 2 N ≃ Fin (N + 1) where
  toFun n := n.1 0
  invFun k := stateOfCoopCount N k
  left_inv n := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · have hsum := n.2
      rw [Fin.sum_univ_two] at hsum
      simp only [Fin.mk_one, stateOfCoopCount, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)]
      omega
  right_inv _ := rfl

/-- Natural-number-indexed state `(k, N - k) : PopulationState 2 N` for `k ≤ N`. -/
def coopState (N k : ℕ) (hk : k ≤ N) : PopulationState 2 N :=
  stateOfCoopCount N ⟨k, Nat.lt_succ_of_le hk⟩

@[simp]
theorem coopState_zero (N k : ℕ) (hk : k ≤ N) : ((coopState N k hk).1 0 : ℕ) = k := by rfl

@[simp]
theorem coopState_one (N k : ℕ) (hk : k ≤ N) : ((coopState N k hk).1 1 : ℕ) = N - k := by rfl

/-- Any state `n : PopulationState 2 N` equals `coopState N (n.1 0 : ℕ) (popCount_le n 0)`. -/
theorem eq_coopState {N : ℕ} (n : PopulationState 2 N) :
    n = coopState N (n.1 0 : ℕ) (popCount_le n 0) := by
  exact (populationStateTwoEquivFin N).injective rfl

private lemma coopState_eq_of_zero_eq {N k : ℕ} (hk : k ≤ N) {n : PopulationState 2 N}
    (h : (n.1 0 : ℕ) = k) : n = coopState N k hk := by
  apply (populationStateTwoEquivFin N).injective
  apply Fin.ext
  exact h

private lemma coopState_ne_of_ne {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hab : a ≠ b) :
    coopState N a ha ≠ coopState N b hb := fun h ↦ hab (by
  have := congrArg (fun s : PopulationState 2 N ↦ (s.1 0 : ℕ)) h
  simpa using this)

theorem popStep_coopState_up {N k : ℕ} (hk : k < N) :
    popStep (coopState N k (by omega)) 1 0 (by decide)
      (by simp only [coopState_one]; omega) = coopState N (k + 1) (by omega) :=
  coopState_eq_of_zero_eq _ (by simp)

theorem popStep_coopState_down {N k : ℕ} (hk : k < N) :
    popStep (coopState N (k + 1) (by omega)) 0 1 (by decide)
      (by simp only [coopState_zero]; omega) = coopState N k (by omega) :=
  coopState_eq_of_zero_eq _ (by simp)

/-- Off-diagonal transition probability vanishes whenever cooperator counts differ by at least `2`.
-/
theorem evolTransitionMatrix_two_eq_zero_of_dist_ge_two (N : ℕ) (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (n n' : PopulationState 2 N)
    (hdist : (n.1 0 : ℕ) + 2 ≤ (n'.1 0 : ℕ) ∨ (n'.1 0 : ℕ) + 2 ≤ (n.1 0 : ℕ)) :
    evolTransitionMatrix 2 N μ β f n n' = 0 := by
  have hne : n ≠ n' := fun h ↦ by subst h; omega
  apply evolTransitionMatrix_eq_zero_of_not_step 2 N μ β f hne
  intro i j hij hi heq
  have h0 := congrArg (fun s : PopulationState 2 N ↦ (s.1 0 : ℕ)) heq
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · change (n'.1 0 : ℕ) = ((popStep n 0 1 hij hi).1 0 : ℕ) at h0
    change 1 ≤ (n.1 0 : ℕ) at hi
    rw [popStep_apply_left] at h0
    omega
  · change (n'.1 0 : ℕ) = ((popStep n 1 0 hij hi).1 0 : ℕ) at h0
    rw [popStep_apply_right] at h0
    omega
  · exact absurd rfl hij

/-- One-step birth rate increasing cooperators from `k` to `k + 1`. -/
noncomputable def twoStrategyBirthRate {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) : ℝ :=
  stepTransitionProb μ β f (coopState N k (by omega)) 1 0

/-- Definitional equality for `twoStrategyBirthRate`. -/
theorem twoStrategyBirthRate_def {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    twoStrategyBirthRate μ β f k hk =
      stepTransitionProb μ β f (coopState N k (by omega)) 1 0 := by rfl

/-- One-step death rate decreasing cooperators from `k + 1` to `k`. -/
noncomputable def twoStrategyDeathRate {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) : ℝ :=
  stepTransitionProb μ β f (coopState N (k + 1) (by omega)) 0 1

/-- Definitional equality for `twoStrategyDeathRate`. -/
theorem twoStrategyDeathRate_def {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    twoStrategyDeathRate μ β f k hk =
      stepTransitionProb μ β f (coopState N (k + 1) (by omega)) 0 1 := by rfl

theorem evolTransitionMatrix_coopState_succ {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    evolTransitionMatrix 2 N μ β f (coopState N k (by omega)) (coopState N (k + 1) (by omega)) =
      twoStrategyBirthRate μ β f k hk := by
  rw [← popStep_coopState_up hk, evolTransitionMatrix_popStep]
  rfl

theorem evolTransitionMatrix_succ_coopState {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    evolTransitionMatrix 2 N μ β f (coopState N (k + 1) (by omega)) (coopState N k (by omega)) =
      twoStrategyDeathRate μ β f k hk := by
  rw [← popStep_coopState_down hk, evolTransitionMatrix_popStep]
  rfl

theorem twoStrategyBirthRate_pos {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    0 < twoStrategyBirthRate μ β f k hk :=
  stepTransitionProb_pos (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1 β f _ 1 0
    (by simp only [coopState_one]; omega)

theorem twoStrategyDeathRate_pos {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    0 < twoStrategyDeathRate μ β f k hk :=
  stepTransitionProb_pos (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1 β f _ 0 1
    (by simp only [coopState_zero]; omega)

/-- Birth-to-death ratio `b_j / d_j` for step `j → j + 1` (`0` for `N ≤ j`). -/
noncomputable def twoStrategyStepRatio {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (j : ℕ) : ℝ :=
  if hj : j < N then
    twoStrategyBirthRate μ β f j hj / twoStrategyDeathRate μ β f j hj
  else 0

/-- Definitional equality for `twoStrategyStepRatio`. -/
theorem twoStrategyStepRatio_def {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (j : ℕ) :
    twoStrategyStepRatio μ β f j =
      if hj : j < N then
        twoStrategyBirthRate μ β f j hj / twoStrategyDeathRate μ β f j hj
      else 0 := by rfl

/-- Evaluation of `twoStrategyStepRatio` for `j < N`. -/
theorem twoStrategyStepRatio_of_lt {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) {j : ℕ} (hj : j < N) :
    twoStrategyStepRatio μ β f j =
      twoStrategyBirthRate μ β f j hj / twoStrategyDeathRate μ β f j hj := by
  simp [twoStrategyStepRatio, hj]

/-- Unnormalized birth-death stationary weight `w_k = ∏_{j < k} (b_j / d_j)`. -/
noncomputable def twoStrategyUnnormWeight {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, twoStrategyStepRatio μ β f j

/-- Definitional equality for `twoStrategyUnnormWeight`. -/
theorem twoStrategyUnnormWeight_def {N : ℕ} (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) :
    twoStrategyUnnormWeight μ β f k = ∏ j ∈ Finset.range k, twoStrategyStepRatio μ β f j := by rfl

/-- Partition function `Z = ∑_{k=0}^N w_k` normalizing the 1D birth-death stationary weights. -/
noncomputable def twoStrategyPartitionFn (N : ℕ) (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), twoStrategyUnnormWeight μ β f k

/-- Definitional equality for `twoStrategyPartitionFn`. -/
theorem twoStrategyPartitionFn_def (N : ℕ) (μ β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) :
    twoStrategyPartitionFn N μ β f =
      ∑ k ∈ Finset.range (N + 1), twoStrategyUnnormWeight μ β f k := by rfl

theorem twoStrategyStepRatio_pos {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (j : ℕ) (hj : j < N) :
    0 < twoStrategyStepRatio μ β f j := by
  simp only [twoStrategyStepRatio, hj, ↓reduceDIte]
  exact div_pos (twoStrategyBirthRate_pos hμ0 hμ1 β f j hj)
    (twoStrategyDeathRate_pos hμ0 hμ1 β f j hj)

theorem twoStrategyUnnormWeight_pos {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k ≤ N) :
    0 < twoStrategyUnnormWeight μ β f k :=
  Finset.prod_pos fun j hj ↦ twoStrategyStepRatio_pos hμ0 hμ1 β f j
    (by rw [Finset.mem_range] at hj; omega)

theorem twoStrategyPartitionFn_pos (N : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (β : ℝ)
    (f : PopulationState 2 N → Fin 2 → ℝ) :
    0 < twoStrategyPartitionFn N μ β f :=
  Finset.sum_pos (fun k hk ↦ twoStrategyUnnormWeight_pos hμ0 hμ1 β f k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩

private lemma weight_mul_birth_eq_succ_mul_death {N : ℕ} {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β : ℝ) (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    twoStrategyUnnormWeight μ β f k * twoStrategyBirthRate μ β f k hk =
      twoStrategyUnnormWeight μ β f (k + 1) * twoStrategyDeathRate μ β f k hk := by
  have hd_pos := twoStrategyDeathRate_pos hμ0 hμ1 β f k hk
  conv_rhs => rw [twoStrategyUnnormWeight, Finset.prod_range_succ, ← twoStrategyUnnormWeight]
  simp only [twoStrategyStepRatio, hk, ↓reduceDIte, mul_assoc, div_mul_cancel₀ _ hd_pos.ne']

/-- **Explicit 1D birth-death product formula** for the stationary distribution on
`PopulationState 2 N`. -/
theorem stationaryDist_two_eq_prod {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k ≤ N) :
    stationaryDist (by omega) hN hμ0 hμ1 β f (coopState N k hk) =
      twoStrategyUnnormWeight μ β f k / twoStrategyPartitionFn N μ β f := by
  let P := evolTransitionMatrix 2 N μ β f; let Z := twoStrategyPartitionFn N μ β f
  have hZpos : 0 < Z := twoStrategyPartitionFn_pos N hμ0 hμ1 β f
  have hStoch := isStochasticMatrix_evolTransitionMatrix (by omega : 2 ≤ 2) hN hμ0.le hμ1 β f
  let q : PopulationState 2 N → ℝ := fun n ↦ twoStrategyUnnormWeight μ β f (n.1 0 : ℕ) / Z
  have hq_prob : IsProbDist q := by
    refine ⟨fun n ↦ div_nonneg (twoStrategyUnnormWeight_pos hμ0 hμ1 β f _ (popCount_le n 0)).le
      hZpos.le, ?_⟩
    simp only [q]
    rw [← Equiv.sum_comp (populationStateTwoEquivFin N).symm]
    have hidx0 (i : Fin (N + 1)) : (((populationStateTwoEquivFin N).symm i).1 0 : ℕ) = (i : ℕ) :=
      rfl
    simp only [hidx0]; rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range]
    exact div_self hZpos.ne'
  have hsupp (S : Finset (PopulationState 2 N)) (g : PopulationState 2 N → ℝ)
      (hg : ∀ n ∉ S, g n = 0) : ∑ n : PopulationState 2 N, g n = ∑ n ∈ S, g n :=
    (Finset.sum_subset (Finset.subset_univ S) fun n _ hn ↦ hg n hn).symm
  have hP0 {a b : PopulationState 2 N}
      (h : (a.1 0 : ℕ) + 2 ≤ (b.1 0 : ℕ) ∨ (b.1 0 : ℕ) + 2 ≤ (a.1 0 : ℕ)) : P a b = 0 :=
    evolTransitionMatrix_two_eq_zero_of_dist_ge_two N μ β f a b h
  have hq_stat : IsStationaryMeasure P q := by
    ext s; obtain ⟨m, hm, rfl⟩ : ∃ (m : ℕ) (hm : m ≤ N), s = coopState N m hm :=
      ⟨(s.1 0 : ℕ), popCount_le s 0, eq_coopState s⟩
    simp only [Matrix.vecMul, dotProduct, q]
    have hrow := hStoch.row_sum (coopState N m hm)
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have h0N : 0 < N := by omega
      let s0 := coopState N 0 hm; let s1 := coopState N 1 (by omega)
      have hout : ∀ n ∉ ({s0, s1} : Finset (PopulationState 2 N)),
          (n.1 0 : ℕ) ≠ 0 ∧ (n.1 0 : ℕ) ≠ 1 := fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact ⟨fun h ↦ hn.1 (coopState_eq_of_zero_eq _ h),
          fun h ↦ hn.2 (coopState_eq_of_zero_eq _ h)⟩
      have hsum_in := hsupp {s0, s1}
        (fun n ↦ (twoStrategyUnnormWeight μ β f (n.1 0 : ℕ) / Z) * P n s0) fun n hn ↦ by
        obtain ⟨_, _⟩ := hout n hn
        rw [hP0 (Or.inr (by simp only [s0, coopState_zero]; omega)), mul_zero]
      have hrow0 := hsupp {s0, s1} (fun n ↦ P s0 n) fun n hn ↦ by
        obtain ⟨_, _⟩ := hout n hn
        exact hP0 (Or.inl (by simp only [s0, coopState_zero]; omega))
      rw [Finset.sum_pair (coopState_ne_of_ne _ _ (by omega))] at hsum_in hrow0
      change ∑ n, _ = (twoStrategyUnnormWeight μ β f (s0.1 0 : ℕ) / Z) * P s0 s0 +
        (twoStrategyUnnormWeight μ β f (s1.1 0 : ℕ) / Z) * P s1 s0 at hsum_in
      have hPs0 : P s0 s0 + P s0 s1 = 1 :=
        (show ∑ n, P s0 n = P s0 s0 + P s0 s1 from hrow0).symm.trans hrow
      have hdb0 := weight_mul_birth_eq_succ_mul_death hμ0 hμ1 β f 0 h0N
      rw [hsum_in, show P s0 s0 = 1 - P s0 s1 by linarith,
        show P s0 s1 = twoStrategyBirthRate μ β f 0 h0N from
          evolTransitionMatrix_coopState_succ μ β f 0 h0N,
        show P s1 s0 = twoStrategyDeathRate μ β f 0 h0N from
          evolTransitionMatrix_succ_coopState μ β f 0 h0N,
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hZpos.ne',
        div_mul_cancel₀ _ hZpos.ne']
      simp only [s0, s1, coopState_zero]; linarith
    · rcases eq_or_lt_of_le hm with hm_eq | hm_lt
      · subst m
        let sN1 := coopState N (N - 1) (by omega); let sN := coopState N N hm
        have hout : ∀ n ∉ ({sN1, sN} : Finset (PopulationState 2 N)),
            (n.1 0 : ℕ) ≠ N - 1 ∧ (n.1 0 : ℕ) ≠ N := fun n hn ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          exact ⟨fun h ↦ hn.1 (coopState_eq_of_zero_eq _ h),
            fun h ↦ hn.2 (coopState_eq_of_zero_eq _ h)⟩
        have hsum_in := hsupp {sN1, sN}
          (fun n ↦ (twoStrategyUnnormWeight μ β f (n.1 0 : ℕ) / Z) * P n sN) fun n hn ↦ by
          obtain ⟨_, _⟩ := hout n hn; have hle := popCount_le n 0
          rw [hP0 (Or.inl (by simp only [sN, coopState_zero]; omega)), mul_zero]
        have hrowN := hsupp {sN1, sN} (fun n ↦ P sN n) fun n hn ↦ by
          obtain ⟨_, _⟩ := hout n hn; have hle := popCount_le n 0
          exact hP0 (Or.inr (by simp only [sN, coopState_zero]; omega))
        rw [Finset.sum_pair (coopState_ne_of_ne _ _ (by omega))] at hsum_in hrowN
        change ∑ n, _ = (twoStrategyUnnormWeight μ β f (sN1.1 0 : ℕ) / Z) * P sN1 sN +
          (twoStrategyUnnormWeight μ β f (sN.1 0 : ℕ) / Z) * P sN sN at hsum_in
        have hPsN : P sN sN1 + P sN sN = 1 :=
          (show ∑ n, P sN n = P sN sN1 + P sN sN from hrowN).symm.trans hrow
        have hidxN : N - 1 + 1 = N := by omega
        have hdbN := hidxN ▸ weight_mul_birth_eq_succ_mul_death hμ0 hμ1 β f (N - 1) (by omega)
        have hP_up : P sN1 sN = twoStrategyBirthRate μ β f (N - 1) (by omega) := by
          simpa [hidxN] using evolTransitionMatrix_coopState_succ μ β f (N - 1) (by omega)
        have hP_dn : P sN sN1 = twoStrategyDeathRate μ β f (N - 1) (by omega) := by
          simpa [hidxN] using evolTransitionMatrix_succ_coopState μ β f (N - 1) (by omega)
        rw [hsum_in, show P sN sN = 1 - P sN sN1 by linarith, hP_up, hP_dn,
          div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hZpos.ne',
          div_mul_cancel₀ _ hZpos.ne']
        simp only [sN1, sN, coopState_zero]; linarith
      · let s0 := coopState N (m - 1) (by omega); let s1 := coopState N m hm
        let s2 := coopState N (m + 1) (by omega)
        have hout : ∀ n ∉ ({s0, s1, s2} : Finset (PopulationState 2 N)),
            (n.1 0 : ℕ) ≠ m - 1 ∧ (n.1 0 : ℕ) ≠ m ∧ (n.1 0 : ℕ) ≠ m + 1 := fun n hn ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          exact ⟨fun h ↦ hn.1 (coopState_eq_of_zero_eq _ h),
            fun h ↦ hn.2.1 (coopState_eq_of_zero_eq _ h),
            fun h ↦ hn.2.2 (coopState_eq_of_zero_eq _ h)⟩
        have hsum_in := hsupp {s0, s1, s2}
          (fun n ↦ (twoStrategyUnnormWeight μ β f (n.1 0 : ℕ) / Z) * P n s1) fun n hn ↦ by
          obtain ⟨_, _, _⟩ := hout n hn
          rw [hP0 (by simp only [s1, coopState_zero]; omega), mul_zero]
        have hrow1 := hsupp {s0, s1, s2} (fun n ↦ P s1 n) fun n hn ↦ by
          obtain ⟨_, _, _⟩ := hout n hn; exact hP0 (by simp only [s1, coopState_zero]; omega)
        have h012 : s0 ∉ ({s1, s2} : Finset (PopulationState 2 N)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨coopState_ne_of_ne _ _ (by omega), coopState_ne_of_ne _ _ (by omega)⟩
        rw [Finset.sum_insert h012,
          Finset.sum_pair (coopState_ne_of_ne _ _ (by omega))] at hsum_in hrow1
        change ∑ n, _ = (twoStrategyUnnormWeight μ β f (s0.1 0 : ℕ) / Z) * P s0 s1 +
          ((twoStrategyUnnormWeight μ β f (s1.1 0 : ℕ) / Z) * P s1 s1 +
            (twoStrategyUnnormWeight μ β f (s2.1 0 : ℕ) / Z) * P s2 s1) at hsum_in
        have hPs1 : P s1 s0 + (P s1 s1 + P s1 s2) = 1 :=
          (show ∑ n, P s1 n = P s1 s0 + (P s1 s1 + P s1 s2) from hrow1).symm.trans hrow
        have hidxm : m - 1 + 1 = m := by omega
        have hdb1 := hidxm ▸ weight_mul_birth_eq_succ_mul_death hμ0 hμ1 β f (m - 1) (by omega)
        have hdb2 := weight_mul_birth_eq_succ_mul_death hμ0 hμ1 β f m hm_lt
        have hP01 : P s0 s1 = twoStrategyBirthRate μ β f (m - 1) (by omega) := by
          simpa [hidxm] using evolTransitionMatrix_coopState_succ μ β f (m - 1) (by omega)
        have hP10 : P s1 s0 = twoStrategyDeathRate μ β f (m - 1) (by omega) := by
          simpa [hidxm] using evolTransitionMatrix_succ_coopState μ β f (m - 1) (by omega)
        rw [hsum_in, hP01, show P s2 s1 = twoStrategyDeathRate μ β f m hm_lt from
            evolTransitionMatrix_succ_coopState μ β f m hm_lt,
          show P s1 s1 = 1 - P s1 s0 - P s1 s2 by linarith, hP10,
          show P s1 s2 = twoStrategyBirthRate μ β f m hm_lt from
            evolTransitionMatrix_coopState_succ μ β f m hm_lt,
          div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
          div_eq_iff hZpos.ne', div_mul_cancel₀ _ hZpos.ne']
        simp only [s0, s1, s2, coopState_zero]; linarith
  exact (congrFun (stationaryDist_eq_of_isStationary (by omega : 2 ≤ 2) hN hμ0 hμ1 β f
    hq_prob hq_stat) (coopState N k hk)).symm

/-- **Detailed balance** for the 1D two-strategy birth-death Markov chain:
`p(k) * b_k = p(k + 1) * d_k` for every `k < N`. -/
theorem stationaryDist_two_detailed_balance {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 2 N → Fin 2 → ℝ) (k : ℕ) (hk : k < N) :
    stationaryDist (by omega) hN hμ0 hμ1 β f (coopState N k (by omega)) *
        twoStrategyBirthRate μ β f k hk =
      stationaryDist (by omega) hN hμ0 hμ1 β f (coopState N (k + 1) (by omega)) *
        twoStrategyDeathRate μ β f k hk := by
  rw [stationaryDist_two_eq_prod hN hμ0 hμ1 β f k (by omega),
    stationaryDist_two_eq_prod hN hμ0 hμ1 β f (k + 1) (by omega),
    div_mul_eq_mul_div, div_mul_eq_mul_div, weight_mul_birth_eq_succ_mul_death hμ0 hμ1 β f k hk]

/-- Equilibrium cooperation frequency expressed as the normalized weight-averaged cooperator count
over `0 ≤ k ≤ N`. -/
theorem strategyFreq_two_eq_sum_weights {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState 2 N → Fin 2 → ℝ) :
    strategyFreq (stationaryDist (by omega) hN hμ0 hμ1 β f) 0 =
      (∑ k ∈ Finset.range (N + 1), (k : ℝ) * twoStrategyUnnormWeight μ β f k) /
        ((N : ℝ) * twoStrategyPartitionFn N μ β f) := by
  simp only [strategyFreq_def]
  rw [← Equiv.sum_comp (populationStateTwoEquivFin N).symm, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjN : (j : ℕ) ≤ N := Nat.lt_succ_iff.mp j.isLt
  have hst : (populationStateTwoEquivFin N).symm j = coopState N (j : ℕ) hjN := rfl
  rw [hst, coopState_zero, stationaryDist_two_eq_prod hN hμ0 hμ1 β f (j : ℕ) hjN]; ring

/-- **Dominance reflection lower bound (`1 / 2 ≤ f_C`)**: whenever cooperators have at least as
high fitness as defectors in every population state (`f n 1 ≤ f n 0`) and `0 ≤ β`, the equilibrium
cooperation frequency is at least `1 / 2`. -/
theorem half_le_strategyFreq_of_coop_ge_defect {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) (f : PopulationState 2 N → Fin 2 → ℝ)
    (hdom : ∀ n : PopulationState 2 N, f n 1 ≤ f n 0) :
    1 / 2 ≤ strategyFreq (stationaryDist (by omega) hN hμ0 hμ1 β f) 0 := by
  have hNpos := one_le_real_of_nat hN
  have hZpos := twoStrategyPartitionFn_pos N hμ0 hμ1 β f
  have hfermi (n₁ n₂ : PopulationState 2 N) :
      fermiProb β (f n₁ 0) (f n₁ 1) ≤ fermiProb β (f n₂ 1) (f n₂ 0) := by
    rw [fermiProb_def, fermiProb_def]
    refine inv_anti₀ (by positivity) (add_le_add_right (Real.exp_le_exp.mpr ?_) 1)
    nlinarith [hdom n₁, hdom n₂]
  have hbd (m : ℕ) (hm : m < N) :
      twoStrategyDeathRate μ β f (N - 1 - m) (by omega) ≤ twoStrategyBirthRate μ β f m hm := by
    have hst : coopState N (N - 1 - m + 1) (by omega) = coopState N (N - m) (by omega) :=
      coopState_eq_of_zero_eq _ (by simp; omega)
    rw [twoStrategyBirthRate, twoStrategyDeathRate, hst]
    simp only [stepTransitionProb_def, coopState_zero, coopState_one, show N - (N - m) = m by omega]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
      (div_nonneg (Nat.cast_nonneg _) hNpos.le)
    exact mul_le_mul_of_nonneg_left (hfermi _ _)
      (mul_nonneg (sub_nonneg.mpr hμ1) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
  have hdeath_congr {a b : ℕ} (hab : a = b) (ha : a < N) (hb : b < N) :
      twoStrategyDeathRate μ β f a ha = twoStrategyDeathRate μ β f b hb := by subst hab; rfl
  have hstep_refl (j : ℕ) (hj : j < N) :
      1 ≤ twoStrategyStepRatio μ β f j * twoStrategyStepRatio μ β f (N - 1 - j) := by
    have hj' : N - 1 - j < N := by omega
    simp only [twoStrategyStepRatio, hj, hj', ↓reduceDIte]
    have hd1 := twoStrategyDeathRate_pos hμ0 hμ1 β f j hj
    have hd2 := twoStrategyDeathRate_pos hμ0 hμ1 β f (N - 1 - j) hj'
    rw [div_mul_div_comm, one_le_div (mul_pos hd1 hd2)]
    have h1 := hbd j hj
    have h2 := hbd (N - 1 - j) hj'
    rw [hdeath_congr (by omega : N - 1 - (N - 1 - j) = j) _ hj] at h2
    have hb1 := (twoStrategyBirthRate_pos hμ0 hμ1 β f j hj).le
    nlinarith [hd1.le, hd2.le]
  let w := twoStrategyUnnormWeight μ β f; let R := Finset.range (N + 1)
  have hw_le_of_add {a b : ℕ} (hab : a ≤ b) (hsum : a + b = N) : w a ≤ w b := by
    let P := ∏ m ∈ Finset.Ico a b, twoStrategyStepRatio μ β f m
    have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun m hm ↦
      (twoStrategyStepRatio_pos hμ0 hμ1 β f m (by rw [Finset.mem_Ico] at hm; omega)).le
    have hP_refl : ∏ m ∈ Finset.Ico a b, twoStrategyStepRatio μ β f (N - 1 - m) = P :=
      Finset.prod_bij (fun m _ ↦ N - 1 - m) (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
        (fun m₁ hm₁ m₂ hm₂ heq ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
        (fun m hm ↦ by
          rw [Finset.mem_Ico] at hm
          exact ⟨N - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    have hP_sq : 1 ≤ P * P := by
      calc 1 = ∏ _m ∈ Finset.Ico a b, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ m ∈ Finset.Ico a b,
              (twoStrategyStepRatio μ β f m * twoStrategyStepRatio μ β f (N - 1 - m)) :=
            prod_le_prod_nonneg (Finset.Ico a b) _ _ (fun _ _ ↦ zero_le_one)
              (fun m hm ↦ hstep_refl m (by rw [Finset.mem_Ico] at hm; omega))
        _ = P * P := by rw [Finset.prod_mul_distrib, hP_refl]
    have hP_ge : 1 ≤ P := by nlinarith
    calc w a = w a * 1 := (mul_one _).symm
      _ ≤ w a * P :=
          mul_le_mul_of_nonneg_left hP_ge (twoStrategyUnnormWeight_pos hμ0 hμ1 β f a (by omega)).le
      _ = w b := Finset.prod_range_mul_prod_Ico _ hab
  have hpair_nonneg : 0 ≤ ∑ k ∈ R, (2 * (k : ℝ) - (N : ℝ)) * (w k - w (N - k)) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hle : k ≤ N - k
    · have hw := hw_le_of_add hle (by omega)
      have hk_real : (k : ℝ) ≤ ((N - k : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub hkN] at hk_real; nlinarith
    · have hw := hw_le_of_add (by omega : N - k ≤ k) (by omega)
      have hk_real : ((N - k : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : N - k ≤ k)
      rw [Nat.cast_sub hkN] at hk_real; nlinarith
  have hrefl_sum : ∑ k ∈ R, (2 * (k : ℝ) - (N : ℝ)) * w (N - k) =
      -(∑ k ∈ R, (2 * (k : ℝ) - (N : ℝ)) * w k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ N - k) (fun k hk ↦ by rw [Finset.mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [Finset.mem_range] at hk₁ hk₂; omega)
      (fun m hm ↦ by
        rw [Finset.mem_range] at hm; exact ⟨N - m, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun k hk ↦ by rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring)
  have hdiff_sum : ∑ k ∈ R, (2 * (k : ℝ) - (N : ℝ)) * (w k - w (N - k)) =
      2 * ∑ k ∈ R, (2 * (k : ℝ) - (N : ℝ)) * w k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hrefl_sum]; ring
  have hnum_ge : (N : ℝ) * twoStrategyPartitionFn N μ β f ≤ 2 * ∑ k ∈ R, (k : ℝ) * w k := by
    have h0 : 0 ≤ ∑ k ∈ R, (2 * (k : ℝ) - (N : ℝ)) * w k := by linarith
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc (2 : ℝ), ← Finset.mul_sum] at h0
    dsimp only [twoStrategyPartitionFn]; linarith
  rw [strategyFreq_two_eq_sum_weights hN hμ0 hμ1 β f, le_div_iff₀ (mul_pos hNpos hZpos)]; linarith

end OneDimBirthDeath

section ImpactMonotonicityAndContinuity

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∏ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Continuity of `δ ↦ stationaryDist ... (instRewardFitness R S T P δ) n`. -/
theorem continuous_stationaryDist_instReward {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R S T P : ℝ) (n : PopulationState 2 N) :
    Continuous
      (fun δ ↦ stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ) n) := by
  have hfermi1 (k : ℕ) (hk : k < N) :
      Continuous fun δ ↦ fermiProb β (instRewardFitness R S T P δ (coopState N k (by omega)) 1)
        (instRewardFitness R S T P δ (coopState N k (by omega)) 0) := by
    simp only [fermiProb_def, instRewardFitness_one, instRewardFitness_zero]
    refine Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (continuous_const.add continuous_id)))))
      fun _ ↦ by positivity
  have hfermi0 (k : ℕ) (hk : k < N) :
      Continuous fun δ ↦
        fermiProb β (instRewardFitness R S T P δ (coopState N (k + 1) (by omega)) 0)
          (instRewardFitness R S T P δ (coopState N (k + 1) (by omega)) 1) := by
    simp only [fermiProb_def, instRewardFitness_one, instRewardFitness_zero]
    refine Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.add continuous_id).sub continuous_const))))
      fun _ ↦ by positivity
  have hratio (j : ℕ) :
      Continuous fun δ ↦ twoStrategyStepRatio μ β (instRewardFitness (N := N) R S T P δ) j := by
    by_cases hj : j < N
    · simp only [twoStrategyStepRatio, twoStrategyBirthRate, twoStrategyDeathRate,
        stepTransitionProb_def, hj, ↓reduceDIte]
      refine (continuous_const.mul (continuous_const.add (continuous_const.mul (hfermi1 j hj)))).div
        (continuous_const.mul (continuous_const.add (continuous_const.mul (hfermi0 j hj))))
        fun δ ↦ by
          simpa only [twoStrategyDeathRate_def, stepTransitionProb_def] using
            (twoStrategyDeathRate_pos hμ0 hμ1 β (instRewardFitness (N := N) R S T P δ) j hj).ne'
    · simp only [twoStrategyStepRatio, hj, ↓reduceDIte]; exact continuous_const
  have hw (k : ℕ) : Continuous fun δ ↦
      twoStrategyUnnormWeight μ β (instRewardFitness (N := N) R S T P δ) k :=
    continuous_prod_finset _ _ fun j _ ↦ hratio j
  have hZ : Continuous fun δ ↦
      twoStrategyPartitionFn N μ β (instRewardFitness (N := N) R S T P δ) :=
    continuous_sum_finset _ _ fun k _ ↦ hw k
  have heq : (fun δ ↦ stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ) n) =
      fun δ ↦ twoStrategyUnnormWeight μ β (instRewardFitness (N := N) R S T P δ) (n.1 0 : ℕ) /
        twoStrategyPartitionFn N μ β (instRewardFitness (N := N) R S T P δ) := by
    ext δ; rw [eq_coopState n]
    exact stationaryDist_two_eq_prod hN hμ0 hμ1 β (instRewardFitness (N := N) R S T P δ)
      (n.1 0 : ℕ) (popCount_le n 0)
  rw [heq]; exact (hw (n.1 0 : ℕ)).div hZ fun δ ↦ (twoStrategyPartitionFn_pos N hμ0 hμ1 β _).ne'

/-- Continuity of `δ ↦ instRewardCoopFreq hN hμ0 hμ1 β R S T P δ`. -/
theorem continuous_instRewardCoopFreq {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P : ℝ) :
    Continuous (fun δ ↦ instRewardCoopFreq hN hμ0 hμ1 β R S T P δ) := by
  simp only [instRewardCoopFreq_def, strategyFreq_def]
  exact continuous_sum_finset _ _ fun n _ ↦
    (continuous_const.mul (continuous_stationaryDist_instReward hN hμ0 hμ1 β R S T P n)).div_const _

/-- Continuity of `δ ↦ instRewardNetWelfare hN hμ0 hμ1 β R S T P δ a`. -/
theorem continuous_instRewardNetWelfare {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P a : ℝ) :
    Continuous (fun δ ↦ instRewardNetWelfare hN hμ0 hμ1 β R S T P δ a) := by
  simp_rw [instRewardNetWelfare_eq, socialWelfare_def]
  exact (continuous_sum_finset _ _ fun n _ ↦ (continuous_const.mul
    (continuous_stationaryDist_instReward hN hμ0 hμ1 β R S T P n)).div_const _).add
    ((continuous_id.mul continuous_const).mul (continuous_instRewardCoopFreq hN hμ0 hμ1 β R S T P))

/-- Continuity of `δ ↦ instPunishNetWelfare hN hμ0 hμ1 β R S T P δ b`. -/
theorem continuous_instPunishNetWelfare {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P b : ℝ) :
    Continuous (fun δ ↦ instPunishNetWelfare hN hμ0 hμ1 β R S T P δ b) := by
  simp_rw [instPunishNetWelfare_eq, ← instRewardStationaryDist_eq_instPunishStationaryDist,
    ← instRewardCoopFreq_eq_instPunishCoopFreq, socialWelfare_def]
  exact (continuous_sum_finset _ _ fun n _ ↦ (continuous_const.mul
    (continuous_stationaryDist_instReward hN hμ0 hμ1 β R S T P n)).div_const _).sub
    ((continuous_id.mul continuous_const).mul
      (continuous_const.sub (continuous_instRewardCoopFreq hN hμ0 hμ1 β R S T P)))

/-- **Strict monotonicity of equilibrium cooperation in `δ`**: for `2 ≤ N`, `0 < μ < 1`, and
`0 < β`, `δ ↦ instRewardCoopFreq hN hμ0 hμ1.le β R S T P δ` is strictly increasing on `ℝ`. -/
theorem strictMono_instRewardCoopFreq_delta {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {β : ℝ} (hβ : 0 < β) (R S T P : ℝ) :
    StrictMono (fun δ ↦ instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ) := by
  intro δ₁ δ₂ hδ
  have hNpos := one_le_real_of_nat (by omega : 1 ≤ N)
  let f1 := instRewardFitness (N := N) R S T P δ₁
  let f2 := instRewardFitness (N := N) R S T P δ₂
  have hd_le (j : ℕ) (hj : j < N) :
      twoStrategyDeathRate μ β f2 j hj ≤ twoStrategyDeathRate μ β f1 j hj := by
    simp only [twoStrategyDeathRate, stepTransitionProb_def, f1, f2,
      instRewardFitness_one, instRewardFitness_zero]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
      (div_nonneg (Nat.cast_nonneg _) hNpos.le)
    exact mul_le_mul_of_nonneg_left (fermiProb_strictAnti_left hβ _ (by linarith)).le
      (mul_nonneg (sub_nonneg.mpr hμ1.le) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
  have hratio_le (j : ℕ) (hj : j < N) :
      twoStrategyStepRatio μ β f1 j ≤ twoStrategyStepRatio μ β f2 j := by
    simp only [twoStrategyStepRatio, hj, ↓reduceDIte]
    have hb2 := twoStrategyBirthRate_pos hμ0 hμ1.le β f2 j hj
    have hd2 := twoStrategyDeathRate_pos hμ0 hμ1.le β f2 j hj
    have hb_le : twoStrategyBirthRate μ β f1 j hj ≤ twoStrategyBirthRate μ β f2 j hj := by
      simp only [twoStrategyBirthRate, stepTransitionProb_def, f1, f2,
        instRewardFitness_one, instRewardFitness_zero]
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
        (div_nonneg (Nat.cast_nonneg _) hNpos.le)
      exact mul_le_mul_of_nonneg_left (fermiProb_strictMono_right hβ _ (by linarith)).le
        (mul_nonneg (sub_nonneg.mpr hμ1.le) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
    exact div_le_div₀ hb2.le hb_le hd2 (hd_le j hj)
  have hratio_one_lt : twoStrategyStepRatio μ β f1 1 < twoStrategyStepRatio μ β f2 1 := by
    have h1N : 1 < N := by omega
    simp only [twoStrategyStepRatio, h1N, ↓reduceDIte]
    have hb1 := twoStrategyBirthRate_pos hμ0 hμ1.le β f1 1 h1N
    have hd1 := twoStrategyDeathRate_pos hμ0 hμ1.le β f1 1 h1N
    have hd2 := twoStrategyDeathRate_pos hμ0 hμ1.le β f2 1 h1N
    have hb_lt : twoStrategyBirthRate μ β f1 1 h1N < twoStrategyBirthRate μ β f2 1 h1N := by
      simp only [twoStrategyBirthRate, stepTransitionProb_def, coopState_zero, coopState_one,
        f1, f2, instRewardFitness_one, instRewardFitness_zero, Nat.cast_one]
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpref : 0 < (((N - 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; exact div_pos (by linarith) hNpos
      refine mul_lt_mul_of_pos_left (add_lt_add_right ?_ _) hpref
      refine mul_lt_mul_of_pos_left ?_ (mul_pos (sub_pos.mpr hμ1) (div_pos one_pos hNpos))
      exact fermiProb_strictMono_right hβ _ (by linarith)
    rw [div_lt_div_iff₀ hd1 hd2]; have hdl := hd_le 1 h1N; nlinarith
  have hcross_le {k₁ k₂ : ℕ} (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ N) :
      twoStrategyUnnormWeight μ β f2 k₁ * twoStrategyUnnormWeight μ β f1 k₂ ≤
        twoStrategyUnnormWeight μ β f1 k₁ * twoStrategyUnnormWeight μ β f2 k₂ := by
    have hIco : ∏ j ∈ Finset.Ico k₁ k₂, twoStrategyStepRatio μ β f1 j ≤
        ∏ j ∈ Finset.Ico k₁ k₂, twoStrategyStepRatio μ β f2 j :=
      prod_le_prod_nonneg (Finset.Ico k₁ k₂) _ _
        (fun j hj ↦ (twoStrategyStepRatio_pos hμ0 hμ1.le β f1 j
          (by rw [Finset.mem_Ico] at hj; omega)).le)
        (fun j hj ↦ hratio_le j (by rw [Finset.mem_Ico] at hj; omega))
    dsimp only [twoStrategyUnnormWeight]
    rw [← Finset.prod_range_mul_prod_Ico _ hk12, ← Finset.prod_range_mul_prod_Ico _ hk12]
    have hp1 := (twoStrategyUnnormWeight_pos hμ0 hμ1.le β f1 k₁ (by omega)).le
    have hp2 := (twoStrategyUnnormWeight_pos hμ0 hμ1.le β f2 k₁ (by omega)).le
    dsimp only [twoStrategyUnnormWeight] at hp1 hp2
    nlinarith [mul_nonneg hp1 hp2]
  have hcross_02 :
      twoStrategyUnnormWeight μ β f2 0 * twoStrategyUnnormWeight μ β f1 2 <
        twoStrategyUnnormWeight μ β f1 0 * twoStrategyUnnormWeight μ β f2 2 := by
    simp only [twoStrategyUnnormWeight, Finset.range_zero, Finset.prod_empty, one_mul,
      Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton]
    have hr0_pos := twoStrategyStepRatio_pos hμ0 hμ1.le β f1 0 (by omega)
    have hr0_le := hratio_le 0 (by omega)
    have hr1_pos := twoStrategyStepRatio_pos hμ0 hμ1.le β f1 1 (by omega)
    nlinarith
  let w1 := twoStrategyUnnormWeight μ β f1; let w2 := twoStrategyUnnormWeight μ β f2
  let R := Finset.range (N + 1)
  have hdiff_pos : 0 < ∑ k₁ ∈ R, ∑ k₂ ∈ R, ((k₂ : ℝ) - (k₁ : ℝ)) * w1 k₁ * w2 k₂ := by
    have hadd : ∑ k₁ ∈ R, ∑ k₂ ∈ R, ((k₂ : ℝ) - (k₁ : ℝ)) * w1 k₁ * w2 k₂ +
        ∑ k₁ ∈ R, ∑ k₂ ∈ R, ((k₁ : ℝ) - (k₂ : ℝ)) * w1 k₂ * w2 k₁ =
        ∑ k₁ ∈ R, ∑ k₂ ∈ R, ((k₂ : ℝ) - (k₁ : ℝ)) * (w1 k₁ * w2 k₂ - w2 k₁ * w1 k₂) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
    have hsym : ∑ k₁ ∈ R, ∑ k₂ ∈ R, ((k₂ : ℝ) - (k₁ : ℝ)) * w1 k₁ * w2 k₂ =
        ∑ k₁ ∈ R, ∑ k₂ ∈ R, ((k₁ : ℝ) - (k₂ : ℝ)) * w1 k₂ * w2 k₁ := Finset.sum_comm
    have hnonneg : ∀ k₁ ∈ R, ∀ k₂ ∈ R,
        0 ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * (w1 k₁ * w2 k₂ - w2 k₁ * w1 k₂) := fun k₁ hk₁ k₂ hk₂ ↦ by
      have hk1N : k₁ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
      have hk2N : k₂ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      rcases le_total k₁ k₂ with hle | hge
      · have hc := hcross_le hle hk2N; have : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hle
        nlinarith
      · have hc := hcross_le hge hk1N; have : (k₂ : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hge
        nlinarith
    have hstrict02 : 0 < ((2 : ℝ) - (0 : ℝ)) * (w1 0 * w2 2 - w2 0 * w1 2) := by
      change 0 < (2 - 0) * (twoStrategyUnnormWeight μ β f1 0 * twoStrategyUnnormWeight μ β f2 2 -
        twoStrategyUnnormWeight μ β f2 0 * twoStrategyUnnormWeight μ β f1 2); linarith
    have hsum_pos : 0 < ∑ k₁ ∈ R, ∑ k₂ ∈ R,
        ((k₂ : ℝ) - (k₁ : ℝ)) * (w1 k₁ * w2 k₂ - w2 k₁ * w1 k₂) :=
      Finset.sum_pos' (fun k₁ hk₁ ↦ Finset.sum_nonneg fun k₂ hk₂ ↦ hnonneg k₁ hk₁ k₂ hk₂)
        ⟨0, Finset.mem_range.mpr (by omega), Finset.sum_pos' (fun k₂ hk₂ ↦
          hnonneg 0 (Finset.mem_range.mpr (by omega)) k₂ hk₂)
          ⟨2, Finset.mem_range.mpr (by omega), by simpa using hstrict02⟩⟩
    linarith
  have hprod_lt : (∑ k₁ ∈ R, (k₁ : ℝ) * w1 k₁) * twoStrategyPartitionFn N μ β f2 <
      (∑ k₂ ∈ R, (k₂ : ℝ) * w2 k₂) * twoStrategyPartitionFn N μ β f1 := by
    change (∑ k₁ ∈ R, (k₁ : ℝ) * w1 k₁) * (∑ k₂ ∈ R, w2 k₂) <
      (∑ k₂ ∈ R, (k₂ : ℝ) * w2 k₂) * (∑ k₁ ∈ R, w1 k₁)
    rw [← sub_pos]; simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := R) (t := R) (f := fun x i ↦ (i : ℝ) * w1 i * w2 x)]
    simp_rw [← Finset.sum_sub_distrib,
      show ∀ x i : ℕ, (i : ℝ) * w2 i * w1 x - (x : ℝ) * w1 x * w2 i =
        ((i : ℝ) - (x : ℝ)) * w1 x * w2 i from fun _ _ ↦ by ring]
    exact hdiff_pos
  dsimp only [instRewardCoopFreq]
  rw [strategyFreq_two_eq_sum_weights (by omega : 1 ≤ N) hμ0 hμ1.le β f1,
    strategyFreq_two_eq_sum_weights (by omega : 1 ≤ N) hμ0 hμ1.le β f2,
    div_lt_div_iff₀ (mul_pos hNpos (twoStrategyPartitionFn_pos N hμ0 hμ1.le β f1))
      (mul_pos hNpos (twoStrategyPartitionFn_pos N hμ0 hμ1.le β f2))]
  nlinarith

/-- **Strict monotonicity of expected institutional cost on `[0, ∞)`** (Fig. S6). -/
theorem strictMono_instRewardExpectedCost_delta {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {β : ℝ} (hβ : 0 < β) (R S T P : ℝ) {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun δ ↦ instRewardExpectedCost (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ a)
      (Set.Ici (0 : ℝ)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  have hNpos := one_le_real_of_nat (by omega : 1 ≤ N)
  have hf1_pos := instRewardCoopFreq_pos (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ₁
  have hf_lt := strictMono_instRewardCoopFreq_delta hN hμ0 hμ1 hβ R S T P hlt
  simp only [instRewardExpectedCost, expectedInstCost_instRewardPolicy (by omega : 1 ≤ N),
    instRewardCoopFreq] at hf1_pos hf_lt ⊢
  set c₁ := strategyFreq (stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1.le β
    (instRewardFitness R S T P δ₁)) 0
  set c₂ := strategyFreq (stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1.le β
    (instRewardFitness R S T P δ₂)) 0
  have h01 : (0 : ℝ) ≤ δ₁ := hδ₁
  have hprod : δ₁ * c₁ < δ₂ * c₂ := by nlinarith
  have hmul := mul_lt_mul_of_pos_left hprod (div_pos hNpos ha)
  linarith [show ((N : ℝ) / a) * (δ₁ * c₁) = (N : ℝ) * (δ₁ / a) * c₁ by ring,
    show ((N : ℝ) / a) * (δ₂ * c₂) = (N : ℝ) * (δ₂ / a) * c₂ by ring]

end ImpactMonotonicityAndContinuity

section EfficiencyTrichotomyAndOptimality

/-- Uniform baseline social welfare bounds `L ≤ socialWelfare (matrixStateTotalPayoff ...) p ≤ U`
independent of the distribution `p`. -/
theorem socialWelfare_pdPayoffMatrix_bounds {N : ℕ} (hN : 2 ≤ N) (R S T P : ℝ)
    {p : PopulationState 2 N → ℝ} (hp : IsProbDist p) :
    min (min R S) (min T P) ≤ socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P)) p ∧
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P)) p ≤
        max (max R S) (max T P) := by
  have hNpos := one_le_real_of_nat (by omega : 1 ≤ N)
  have hA : ∀ i j : Fin 2,
      min (min R S) (min T P) ≤ pdPayoffMatrix R S T P i j ∧
        pdPayoffMatrix R S T P i j ≤ max (max R S) (max T P) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [pdPayoffMatrix_apply] <;>
      refine ⟨?_, ?_⟩ <;> simp [le_max_iff, min_le_iff]
  have hsw := matrixStateTotalPayoff_bounds hN hA
  have hconst (c : ℝ) :
      ∑ n : PopulationState 2 N, (((N : ℝ) * c) * p n) / (N : ℝ) = c := by
    simp only [mul_assoc, mul_div_cancel_left₀ _ hNpos.ne',
      ← Finset.mul_sum, hp.sum_eq_one, mul_one]
  rw [socialWelfare_def]
  refine ⟨?_, ?_⟩
  · rw [← hconst (min (min R S) (min T P))]
    exact Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsw n).1 (hp.nonneg n)) hNpos.le
  · rw [← hconst (max (max R S) (max T P))]
    exact Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hsw n).2 (hp.nonneg n)) hNpos.le

/-- **Efficiency trichotomy (Regime 1, `1 < a`)**: cost-efficient institutional reward drives
per-capita net social welfare to `+∞` as `δ → +∞`. -/
theorem tendsto_instRewardNetWelfare_atTop_of_gt_one {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R S T P : ℝ) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun δ ↦ instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ a)
      atTop atTop := by
  have hNpos := one_le_real_of_nat (by omega : 1 ≤ N)
  let L := min (min R S) (min T P); let c₀ := μ / ((N : ℝ) * (μ + 1))
  have hc₀ : 0 < c₀ := div_pos hμ0 (mul_pos hNpos (by linarith))
  have ha1_pos : 0 < 1 - 1 / a := by rw [sub_pos, div_lt_one (by linarith)]; exact ha
  refine tendsto_atTop_mono' atTop ?_ (Filter.tendsto_atTop_add_const_left atTop L
    (tendsto_id.atTop_mul_const (mul_pos ha1_pos hc₀)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
  rw [instRewardNetWelfare_eq]
  have hsw := (socialWelfare_pdPayoffMatrix_bounds hN R S T P (stationaryDist_isProbDist
    (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1 β (instRewardFitness R S T P δ))).1
  have hfreq := instRewardCoopFreq_ge_floor (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ
  have hterm : δ * ((1 - 1 / a) * c₀) ≤
      δ * (1 - 1 / a) * instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hfreq (mul_nonneg hδ ha1_pos.le)
  dsimp only [id]
  linarith

/-- **Efficiency trichotomy (Regime 2, `a = 1`)**: at break-even efficiency `a = 1`, per-capita
net social welfare equals pure PD social welfare for every `δ`. -/
theorem instRewardNetWelfare_one {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R S T P δ : ℝ) :
    instRewardNetWelfare hN hμ0 hμ1 β R S T P δ 1 =
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R S T P))
        (stationaryDist (by omega) hN hμ0 hμ1 β (instRewardFitness R S T P δ)) := by
  rw [instRewardNetWelfare_eq]; norm_num

/-- **Efficiency trichotomy (Regime 3, `0 < a < 1`)**: cost-inefficient institutional reward
drives per-capita net social welfare to `-∞` as `δ → +∞`. -/
theorem tendsto_instRewardNetWelfare_atBot_of_lt_one {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R S T P : ℝ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Tendsto (fun δ ↦ instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ a)
      atTop atBot := by
  have hNpos := one_le_real_of_nat (by omega : 1 ≤ N)
  let U := max (max R S) (max T P); let c₀ := μ / ((N : ℝ) * (μ + 1))
  have hc₀ : 0 < c₀ := div_pos hμ0 (mul_pos hNpos (by linarith))
  have hneg : 1 - 1 / a < 0 := by rw [sub_neg, one_lt_div ha0]; exact ha1
  refine tendsto_atBot_mono' atTop ?_ (Filter.tendsto_atBot_add_const_left atTop U
    (tendsto_id.atTop_mul_const_of_neg (mul_neg_of_neg_of_pos hneg hc₀)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
  rw [instRewardNetWelfare_eq]
  have hsw := (socialWelfare_pdPayoffMatrix_bounds hN R S T P (stationaryDist_isProbDist
    (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1 β (instRewardFitness R S T P δ))).2
  have hfreq := instRewardCoopFreq_ge_floor (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ
  have hterm : δ * (1 - 1 / a) * instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ ≤
      δ * ((1 - 1 / a) * c₀) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonpos_left hfreq (mul_nonpos_of_nonneg_of_nonpos hδ hneg.le)
  dsimp only [id]
  linarith

/-- **Universal over-punishment divergence**: for EVERY efficiency `b > 0` (even `b = 3`),
excessively strong institutional punishment drives per-capita net social welfare to `-∞` as
`δ → +∞`. -/
theorem tendsto_instPunishNetWelfare_atBot {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R S T P : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun δ ↦ instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ b)
      atTop atBot := by
  have hNpos := one_le_real_of_nat (by omega : 1 ≤ N)
  let U := max (max R S) (max T P); let c₀ := μ / ((N : ℝ) * (μ + 1))
  have hc₀ : 0 < c₀ := div_pos hμ0 (mul_pos hNpos (by linarith))
  have hbpos : 0 < 1 + 1 / b := by positivity
  refine tendsto_atBot_mono' atTop ?_ (Filter.tendsto_atBot_add_const_left atTop U
    (tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr (mul_pos hbpos hc₀))))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with δ hδ
  rw [instPunishNetWelfare_eq]
  have hsw := (socialWelfare_pdPayoffMatrix_bounds hN R S T P (stationaryDist_isProbDist
    (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1 β (instPunishFitness R S T P δ))).2
  have hdef : c₀ ≤ 1 - instPunishCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ := by
    rw [← instRewardCoopFreq_eq_instPunishCoopFreq]
    exact one_sub_instRewardCoopFreq_ge_floor (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ
  have hterm : δ * ((1 + 1 / b) * c₀) ≤
      δ * (1 + 1 / b) * (1 - instPunishCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hdef (mul_nonneg hδ hbpos.le)
  dsimp only [id]
  linarith

/-- Any continuous welfare curve on `[0, ∞)` exceeding `W 0` at some `δ₀ > 0` and diverging to
`-∞` as `δ → +∞` attains a global maximum at a strictly interior impact `δ_opt > 0`. -/
theorem exists_interior_global_max_of_tendsto_atBot {W : ℝ → ℝ}
    (hcont : ContinuousOn W (Set.Ici (0 : ℝ))) (hbot : Tendsto W atTop atBot)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hgt : W 0 < W δ₀) :
    ∃ δ_opt > 0, ∀ δ ≥ 0, W δ ≤ W δ_opt := by
  rw [tendsto_atTop_atBot] at hbot
  obtain ⟨M, hM⟩ := hbot (W 0)
  let B := max M (max δ₀ 1)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨δ_opt, hopt_mem, hopt_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hB_pos.le) (hcont.mono Set.Icc_subset_Ici_self)
  have h0_lt_opt : W 0 < W δ_opt :=
    lt_of_lt_of_le hgt (hopt_max ⟨hδ₀.le, le_trans (le_max_left _ _) (le_max_right _ _)⟩)
  have hopt_ne0 : δ_opt ≠ 0 := fun h ↦ by rw [h] at h0_lt_opt; exact lt_irrefl _ h0_lt_opt
  refine ⟨δ_opt, lt_of_le_of_ne hopt_mem.1 hopt_ne0.symm, fun δ hδ ↦ ?_⟩
  by_cases hδB : δ ≤ B
  · exact hopt_max ⟨hδ, hδB⟩
  · push Not at hδB; exact (hM δ (le_trans (le_max_left _ _) hδB.le)).trans h0_lt_opt.le

/-- **Interior global welfare optimum at sub-maximal cooperation** for institutional punishment
(Section 3.2, lines 358, 362). -/
theorem exists_interior_global_max_instPunish {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R S T P : ℝ) {b : ℝ} (hb : 0 < b) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hgt : instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P 0 b <
      instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ₀ b) :
    ∃ δ_opt > 0,
      (∀ δ ≥ 0, instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ b ≤
        instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ_opt b) ∧
      instPunishCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ_opt < 1 := by
  obtain ⟨δ_opt, hopt_pos, hopt_max⟩ := exists_interior_global_max_of_tendsto_atBot
    (continuous_instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R S T P b).continuousOn
    (tendsto_instPunishNetWelfare_atBot hN hμ0 hμ1 β R S T P hb) hδ₀ hgt
  refine ⟨δ_opt, hopt_pos, hopt_max, ?_⟩
  rw [← instRewardCoopFreq_eq_instPunishCoopFreq]
  exact instRewardCoopFreq_lt_one (by omega : 1 ≤ N) hμ0 hμ1 β R S T P δ_opt

/-- Concrete PD witness (`N = 2, μ = 1 / 1000, β = 2 * Real.log 2, b = 10`,
`(R, S, T, P) = (3, 1, 4, 2)`) establishing `W(0) < 21 / 10 < 5 / 2 < W(6)` and yielding an
interior global welfare maximizer `δ_opt > 0` with strictly sub-maximal cooperation. -/
theorem exists_interior_global_max_instPunish_benchmark_witness :
    let hN : 1 ≤ 2 := by omega
    let hμ0 : (0 : ℝ) < 1 / 1000 := by norm_num
    let hμ1 : (1 / 1000 : ℝ) ≤ 1 := by norm_num
    ∃ δ_opt > 0,
      (∀ δ ≥ 0, instPunishNetWelfare hN hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 δ 10 ≤
        instPunishNetWelfare hN hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 δ_opt 10) ∧
      5 / 2 < instPunishNetWelfare hN hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 δ_opt 10 ∧
      instPunishCoopFreq hN hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 δ_opt < 1 := by
  intro hN hμ0 hμ1
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp_pos6 : Real.exp (6 * Real.log 2) = 64 := by
    rw [show (6 : ℝ) * Real.log 2 = (6 : ℕ) * Real.log 2 by norm_num, Real.exp_nat_mul, hexp2]
    norm_num
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hunfold (δ : ℝ) :
      instPunishNetWelfare hN hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 δ 10 =
        (let w1 := (1 / 1000) / (1 / 2 * (1 / 1000 + 999 / 2000 *
            (1 + Real.exp (-(Real.log 2 * 6) + Real.log 2 * δ * 2))⁻¹))
         let w2 := w1 * ((1 / 2 * (1 / 1000 + 999 / 2000 *
              (1 + Real.exp (Real.log 2 * 6 - Real.log 2 * δ * 2))⁻¹)) / (1 / 1000))
         let Z := 1 + w1 + w2
         2 * (1 / Z) + (5 / 2) * (w1 / Z) + 3 * (w2 / Z) -
           δ * (11 / 10) * (1 - (w1 / Z + 2 * (w2 / Z)) / 2)) := by
    rw [instPunishNetWelfare_eq, ← instRewardStationaryDist_eq_instPunishStationaryDist,
      ← instRewardCoopFreq_eq_instPunishCoopFreq]
    simp only [instRewardCoopFreq, strategyFreq_def, socialWelfare_def]
    rw [← Equiv.sum_comp (populationStateTwoEquivFin 2).symm,
      ← Equiv.sum_comp (populationStateTwoEquivFin 2).symm, Fin.sum_univ_three, Fin.sum_univ_three,
      show (populationStateTwoEquivFin 2).symm 0 = coopState 2 0 (by omega) from rfl,
      show (populationStateTwoEquivFin 2).symm 1 = coopState 2 1 (by omega) from rfl,
      show (populationStateTwoEquivFin 2).symm 2 = coopState 2 2 (by omega) from rfl,
      stationaryDist_two_eq_prod hN hμ0 hμ1 _ _ 0 (by omega),
      stationaryDist_two_eq_prod hN hμ0 hμ1 _ _ 1 (by omega),
      stationaryDist_two_eq_prod hN hμ0 hμ1 _ _ 2 (by omega)]
    simp only [twoStrategyPartitionFn, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, twoStrategyUnnormWeight, Finset.prod_empty, Finset.prod_range_succ,
      twoStrategyStepRatio, twoStrategyBirthRate, twoStrategyDeathRate, stepTransitionProb_def,
      matrixStateTotalPayoff_def, stateTotalPayoff_def, Fin.sum_univ_two, pairwiseFitness_def,
      pdPayoffMatrix_apply, instRewardFitness_zero, instRewardFitness_one, coopState_zero,
      coopState_one, herase0, herase1, Finset.sum_singleton, fermiProb_def]
    norm_num; ring_nf
  have hW0 : instPunishNetWelfare hN hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 0 10 < 21 / 10 := by
    rw [hunfold 0]; dsimp only
    simp only [show -(Real.log 2 * 6) + Real.log 2 * 0 * 2 = -(6 * Real.log 2) by ring,
      show Real.log 2 * 6 - Real.log 2 * 0 * 2 = 6 * Real.log 2 by ring, Real.exp_neg, hexp_pos6]
    norm_num
  have hW6 : 5 / 2 < instPunishNetWelfare hN hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 6 10 := by
    rw [hunfold 6]; dsimp only
    simp only [show -(Real.log 2 * 6) + Real.log 2 * 6 * 2 = 6 * Real.log 2 by ring,
      show Real.log 2 * 6 - Real.log 2 * 6 * 2 = -(6 * Real.log 2) by ring, Real.exp_neg, hexp_pos6]
    norm_num
  obtain ⟨δ_opt, hopt_pos, hopt_max, hopt_lt1⟩ := exists_interior_global_max_instPunish
    (by omega : 2 ≤ 2) hμ0 hμ1 (2 * Real.log 2) 3 1 4 2 (by norm_num : (0 : ℝ) < 10)
    (by norm_num : (0 : ℝ) < 6) (by linarith)
  exact ⟨δ_opt, hopt_pos, hopt_max, by linarith [hopt_max 6 (by norm_num)], hopt_lt1⟩

/-- **Cost-minimization vs. social-welfare-maximization misalignment (`1 < a`, Discussion line 408
& Fig. S6)**. -/
theorem costMin_vs_welfareMax_misalignment {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {β : ℝ} (hβ : 0 < β) (R S T P : ℝ) {a : ℝ} (ha : 1 < a)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo
      (instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P 0)
      (instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ₁)) :
    ∃ δ_min ∈ Set.Ioo (0 : ℝ) δ₁,
      instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ_min = τ ∧
      (∀ δ ≥ 0, τ ≤ instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ →
        instRewardExpectedCost (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ_min a ≤
          instRewardExpectedCost (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ a) ∧
      instRewardExpectedCost (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ_min a <
        instRewardExpectedCost (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ₁ a ∧
      ∀ W_target : ℝ, ∃ δ_hi > δ_min,
        W_target < instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ_hi a := by
  let fC := fun δ ↦ instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P δ
  have hfC_cont := continuous_instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R S T P
  have hfC_mono := strictMono_instRewardCoopFreq_delta hN hμ0 hμ1 hβ R S T P
  have hcost_mono :=
    strictMono_instRewardExpectedCost_delta hN hμ0 hμ1 hβ R S T P (by linarith : 0 < a)
  have hivt : Set.Icc (fC 0) (fC δ₁) ⊆ fC '' Set.Icc 0 δ₁ :=
    isPreconnected_Icc.intermediate_value ⟨le_rfl, hδ₁.le⟩ ⟨hδ₁.le, le_rfl⟩ hfC_cont.continuousOn
  obtain ⟨δ_min, hδ_mem, hδ_eq⟩ := hivt (Set.Ioo_subset_Icc_self hτ)
  have h0_lt : 0 < δ_min := lt_of_le_of_ne hδ_mem.1 fun h ↦ by rw [← h] at hδ_eq; linarith [hτ.1]
  have hlt_1 : δ_min < δ₁ := lt_of_le_of_ne hδ_mem.2 fun h ↦ by rw [h] at hδ_eq; linarith [hτ.2]
  refine ⟨δ_min, ⟨h0_lt, hlt_1⟩, hδ_eq, ?_, hcost_mono hδ_mem.1 hδ₁.le hlt_1, fun W_target ↦ ?_⟩
  · intro δ hδ hτ_le; rw [← hδ_eq] at hτ_le
    exact hcost_mono.monotoneOn hδ_mem.1 hδ (hfC_mono.le_iff_le.mp hτ_le)
  · obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp
      (tendsto_instRewardNetWelfare_atTop_of_gt_one hN hμ0 hμ1.le β R S T P ha))
      (max W_target 0 + 1))
    refine ⟨max M (δ_min + 1), by linarith [le_max_right M (δ_min + 1)], ?_⟩
    have h1 := hM (max M (δ_min + 1)) (le_max_left M (δ_min + 1))
    linarith [le_max_left W_target 0]

/-- **Additive payoff-shift covariance** (`scaledPDPayoffMatrix`): shifting
`(R, P) ↦ (R + c, P + c)` preserves the dilemma-strength gap `R - P` and leaves equilibrium
cooperation invariant while shifting both `instRewardNetWelfare` and `instPunishNetWelfare` by
`+c` (see `WeakerDilemmaWelfare.lean` for weaker-dilemma monotonicity as `R - P` increases). -/
theorem scaledPDPayoffMatrix_shift_welfare {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R P c δ a b : ℝ) :
    instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β (R + c) (P + c - 1) (R + c + 1) (P + c) δ =
      instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ ∧
    instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β (R + c) (P + c - 1) (R + c + 1) (P + c) δ a =
      instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ a + c ∧
    instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β (R + c) (P + c - 1) (R + c + 1) (P + c) δ b =
      instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ b + c := by
  have hNpos := one_le_real_of_nat (by omega : 1 ≤ N)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hfit_shift (n : PopulationState 2 N) (i : Fin 2) (hi : 1 ≤ (n.1 i : ℕ)) :
      pairwiseFitness (pdPayoffMatrix (R + c) (P + c - 1) (R + c + 1) (P + c)) n i =
        pairwiseFitness (pdPayoffMatrix R (P - 1) (R + 1) P) n i + c := by
    have hsum_opp : (((n.1 i : ℕ) - 1 : ℕ) : ℝ) +
        ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have htot : ∑ k : Fin 2, ((n.1 k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot
      rw [Nat.cast_sub hi, Nat.cast_one]; linarith
    simp only [pairwiseFitness_def]
    rw [div_eq_iff hN1pos.ne', add_mul, div_mul_cancel₀ _ hN1pos.ne']
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, pdPayoffMatrix_apply, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), herase0, herase1, Finset.sum_singleton] at hsum_opp ⊢ <;>
      linear_combination c * hsum_opp
  let p0 := stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
    (instRewardFitness R (P - 1) (R + 1) P δ)
  have hstat_eq : stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
      (instRewardFitness (R + c) (P + c - 1) (R + c + 1) (P + c) δ) = p0 :=
    stationaryDist_congr_fitness_diff (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β fun n i j _ hi hj ↦ by
      simp only [instRewardFitness_def, hfit_shift n i hi, hfit_shift n j hj]; ring
  have hfreq_eq :
      instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β (R + c) (P + c - 1) (R + c + 1) (P + c) δ =
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ := by
    simp only [instRewardCoopFreq, hstat_eq, p0]
  have hmul_shift (n : PopulationState 2 N) (i : Fin 2) :
      ((n.1 i : ℕ) : ℝ) *
        pairwiseFitness (pdPayoffMatrix (R + c) (P + c - 1) (R + c + 1) (P + c)) n i =
      ((n.1 i : ℕ) : ℝ) * (pairwiseFitness (pdPayoffMatrix R (P - 1) (R + 1) P) n i + c) := by
    rcases Nat.eq_zero_or_pos (n.1 i : ℕ) with hi0 | hipos
    · simp [hi0]
    · rw [hfit_shift n i hipos]
  have hsw_shift : socialWelfare
      (matrixStateTotalPayoff (pdPayoffMatrix (R + c) (P + c - 1) (R + c + 1) (P + c))) p0 =
      socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix R (P - 1) (R + 1) P)) p0 + c := by
    have hp : IsProbDist p0 := stationaryDist_isProbDist (by omega : 2 ≤ 2) (by omega : 1 ≤ N)
      hμ0 hμ1 β (instRewardFitness R (P - 1) (R + 1) P δ)
    simp only [socialWelfare_def, matrixStateTotalPayoff_def, stateTotalPayoff_def,
      Fin.sum_univ_two, hmul_shift]
    have hterm (n : PopulationState 2 N) :
        ((((n.1 0 : ℕ) : ℝ) * (pairwiseFitness (pdPayoffMatrix R (P - 1) (R + 1) P) n 0 + c) +
          ((n.1 1 : ℕ) : ℝ) * (pairwiseFitness (pdPayoffMatrix R (P - 1) (R + 1) P) n 1 + c)) *
          p0 n) / (N : ℝ) =
        ((((n.1 0 : ℕ) : ℝ) * pairwiseFitness (pdPayoffMatrix R (P - 1) (R + 1) P) n 0 +
          ((n.1 1 : ℕ) : ℝ) * pairwiseFitness (pdPayoffMatrix R (P - 1) (R + 1) P) n 1) *
          p0 n) / (N : ℝ) + c * p0 n := by
      have hn : ((n.1 0 : ℕ) : ℝ) + ((n.1 1 : ℕ) : ℝ) = (N : ℝ) := by
        have h := n.2; rw [Fin.sum_univ_two] at h; exact_mod_cast h
      field_simp [hNpos.ne']; linear_combination c * p0 n * hn
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_eq_one, mul_one]
  refine ⟨hfreq_eq, ?_, ?_⟩
  · rw [instRewardNetWelfare_eq, instRewardNetWelfare_eq, hstat_eq, hfreq_eq, hsw_shift]; ring
  · rw [instPunishNetWelfare_eq, instPunishNetWelfare_eq,
      ← instRewardStationaryDist_eq_instPunishStationaryDist,
      ← instRewardStationaryDist_eq_instPunishStationaryDist,
      ← instRewardCoopFreq_eq_instPunishCoopFreq,
      ← instRewardCoopFreq_eq_instPunishCoopFreq, hstat_eq, hfreq_eq, hsw_shift]; ring

/-- **Dimensional-consistency counterexample (`README.md#formalization-notes`, Section 2.3 line
267)**: on `benchmarkPDMatrix` (`(1, -1, 2, 0)`) at
`N = 50, μ = 1 / 1000, β = 1 / 10, a = 7 / 10, δ = 6 / 5`, `unnormalizedNetWelfare < -2` while
`0 < netSocialWelfare`. -/
theorem benchmark_unnormalized_vs_net_welfare_counterexample :
    let hN : 1 ≤ 50 := by omega
    let hμ0 : (0 : ℝ) < 1 / 1000 := by norm_num
    let hμ1 : (1 / 1000 : ℝ) ≤ 1 := by norm_num
    instRewardUnnormalizedNetWelfare hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) (7 / 10) < -2 ∧
      0 < instRewardNetWelfare hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) (7 / 10) := by
  intro hN hμ0 hμ1
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hcast_sub (x : ℕ) : (((x - 1 : ℕ) : ℝ)) = if x = 0 then 0 else (x : ℝ) - 1 := by
    cases x with | zero => simp | succ k => simp
  have hdom : ∀ n : PopulationState 2 50,
      instRewardFitness 1 (-1) 2 0 (6 / 5) n 1 ≤ instRewardFitness 1 (-1) 2 0 (6 / 5) n 0 := by
    intro n
    simp only [instRewardFitness_zero, instRewardFitness_one, pairwiseFitness_def,
      pdPayoffMatrix_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
      herase0, herase1, Finset.sum_singleton, hcast_sub]
    have hsum : ((n.1 0 : ℕ) : ℝ) + ((n.1 1 : ℕ) : ℝ) = 50 := by
      have h := n.2; rw [Fin.sum_univ_two] at h; exact_mod_cast h
    split_ifs <;> simp_all <;> norm_num; linarith
  have hf_half : 1 / 2 ≤ instRewardCoopFreq hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) :=
    half_le_strategyFreq_of_coop_ge_defect hN hμ0 hμ1 (by norm_num) _ hdom
  have hsw_eq : socialWelfare (matrixStateTotalPayoff (pdPayoffMatrix 1 (-1) 2 0))
      (stationaryDist (by omega) hN hμ0 hμ1 (1 / 10) (instRewardFitness 1 (-1) 2 0 (6 / 5))) =
      instRewardCoopFreq hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) := by
    simp only [socialWelfare_def, matrixStateTotalPayoff_def, stateTotalPayoff_def,
      instRewardCoopFreq, strategyFreq_def, Fin.sum_univ_two, pairwiseFitness_def,
      pdPayoffMatrix_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
      herase0, herase1, Finset.sum_singleton, hcast_sub]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsum : ((n.1 0 : ℕ) : ℝ) + ((n.1 1 : ℕ) : ℝ) = 50 := by
      have h := n.2; rw [Fin.sum_univ_two] at h; exact_mod_cast h
    push_cast; split_ifs with h0 h1 h2
    · simp only [h0, h1, Nat.cast_zero, zero_add] at hsum; norm_num at hsum
    · simp [h0]
    · simp only [h2, Nat.cast_zero, add_zero] at hsum ⊢; rw [hsum]; norm_num
    · rw [show ((n.1 1 : ℕ) : ℝ) = 50 - ((n.1 0 : ℕ) : ℝ) by linarith]; ring
  have hnet : instRewardNetWelfare hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) (7 / 10) =
      (17 / 35) * instRewardCoopFreq hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) := by
    rw [instRewardNetWelfare_eq, hsw_eq]; ring
  have hunnorm : instRewardUnnormalizedNetWelfare hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) (7 / 10) =
      (-2923 / 35) * instRewardCoopFreq hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) := by
    have hsub := unnormalizedNetWelfare_sub_netSocialWelfare
      (stateTotalPayoff (instRewardFitness 1 (-1) 2 0 (6 / 5)))
      (instRewardPolicy (6 / 5) (7 / 10))
      (stationaryDist (by omega) hN hμ0 hμ1 (1 / 10) (instRewardFitness 1 (-1) 2 0 (6 / 5)))
    change instRewardUnnormalizedNetWelfare hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) (7 / 10) -
        instRewardNetWelfare hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) (7 / 10) =
      (1 / ((50 : ℕ) : ℝ) - 1) *
        instRewardExpectedCost hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) (7 / 10) at hsub
    rw [instRewardExpectedCost, expectedInstCost_instRewardPolicy hN, hnet] at hsub
    change _ - (17 / 35) * instRewardCoopFreq hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5) =
      (1 / ((50 : ℕ) : ℝ) - 1) * (((50 : ℕ) : ℝ) * ((6 / 5) / (7 / 10)) *
        instRewardCoopFreq hN hμ0 hμ1 (1 / 10) 1 (-1) 2 0 (6 / 5)) at hsub
    ring_nf at hsub; linarith
  rw [hunnorm, hnet]; exact ⟨by linarith, by linarith⟩

end EfficiencyTrichotomyAndOptimality
end Papers.arxiv_2408_05373
end
