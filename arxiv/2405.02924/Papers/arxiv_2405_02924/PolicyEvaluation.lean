module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xiaomeng Chen, Aimin Li, Shaohua Wu,
"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
arXiv:2405.02924 (v1), https://arxiv.org/abs/2405.02924.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_02924/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2405_02924.BellmanEquations
public import Papers.arxiv_2405_02924.DinkelbachBisection

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Embedded Markov Chain Policy Evaluation, Bellman Telescoping, and Renewal-Reward Equivalence

This module formalizes stationary and non-stationary policy evaluation on the embedded two-state
Markov chain of sampled source states, general $n$-epoch SMDP Bellman telescoping and verification
bounds (including a global `liminf` lower bound over arbitrary finite-mean non-stationary
policies), and slot-by-slot trajectory and renewal-reward Cesàro convergence from Sections II–IV
and Appendices B–C of Xiaomeng Chen, Aimin Li, and Shaohua Wu, *"Optimal Sampling for
Uncertainty-of-Information Minimization in a Remote Monitoring System"* (`arXiv:2405.02924v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_02924.policyTrans01`, `policyTrans10`, `policyStationaryProb1`,
  `policyStationaryProb0`, `policyStationaryProb_invariant`, `policyEpochCostByState`,
  `policyEpochDurationByState`, `policyStationaryUoI`, `policyStationaryDuration`,
  `policyLongRunAvgUoI`, `policyLongRunAvgUoI_zeroWait`: embedded two-state Markov chain transition
  probabilities, stationary distribution, and long-run average UoI evaluation.
* `Papers.arxiv_2405_02924.IsFiniteMeanWait`, `IsFiniteMeanWait.of_bdd`,
  `summable_policyEpochDurationByState`, `summable_policyEpochCostByState`,
  `policyStationaryDuration_pos`, `policyLongRunAvgUoI_mem_Icc`: finite-mean waiting predicate
  and uniform $[0, 1]$ bounds on stationary average UoI.
* `Papers.arxiv_2405_02924.strategyStateProb1`, `strategyEpochUoI`, `strategyEpochDuration`,
  `strategyCumUoI`, `strategyCumDuration`, `strategyAvgUoI`,
  `tendsto_strategyStateProb1_stationary`, `tendsto_strategyAvgUoI_stationary`: non-stationary
  policy sequence evolution and geometric/Cesàro convergence under stationary policies.
* `Papers.arxiv_2405_02924.bellman_telescope_le`, `bellman_telescope_eq`,
  `policyStationaryNetCost_ge_of_bellman`, `policyStationaryNetCost_eq_of_bellman`,
  `liminf_strategyAvgUoI_ge_of_bellman`: $n$-epoch Bellman telescoping, stationary verification,
  and global `liminf` optimality bound.
* `Papers.arxiv_2405_02924.epochIndex`, `slotBelief`, `slotUoI`,
  `sum_slotUoI_Ico_eq_epochCumEntropy`, `tendsto_slotAvg_of_epochAvg`,
  `tendsto_expectedSlotAvg_of_bounded`: slot-by-slot trajectory definitions and deterministic
  and expectation-level renewal-reward
  equivalence.
-/

public section

namespace Papers.arxiv_2405_02924

open Filter MeasureTheory
open scoped Topology ENNReal

/-! ### 1. Embedded Two-State Markov Chain and Stationary Policy Evaluation -/

/-- Transition probability $\alpha_{01}(d) = \mathbb{E}[p^{(Y + d(p^{(Y)}))}]$ from sampled
source state $0$ to $1$ under stationary waiting policy $d : \mathbb{R} \to \mathbb{N}$. -/
noncomputable def policyTrans01 (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * pStep p q (y + d (pStep p q y))

theorem policyTrans01_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    policyTrans01 p q ν d = ∑' y : ℕ, (ν y).toReal * pStep p q (y + d (pStep p q y)) := by rfl

/-- Transition probability $\alpha_{10}(d) = \mathbb{E}[q^{(Y + d(1 - q^{(Y)}))}]$ from sampled
source state $1$ to $0$ under stationary waiting policy $d : \mathbb{R} \to \mathbb{N}$. -/
noncomputable def policyTrans10 (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * qStep p q (y + d (1 - qStep p q y))

theorem policyTrans10_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    policyTrans10 p q ν d = ∑' y : ℕ, (ν y).toReal * qStep p q (y + d (1 - qStep p q y)) := by rfl

private theorem summable_policyTrans01 {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    (d : ℝ → ℕ) : Summable (fun y : ℕ ↦ (ν y).toReal * pStep p q (y + d (pStep p q y))) :=
  summable_pmf_toReal_mul_of_bdd ν (C := 1) fun _ ↦ by
    rw [abs_of_nonneg (pStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one _)]
    exact pStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one _

private theorem summable_policyTrans10 {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    (d : ℝ → ℕ) : Summable (fun y : ℕ ↦ (ν y).toReal * qStep p q (y + d (1 - qStep p q y))) :=
  summable_pmf_toReal_mul_of_bdd ν (C := 1) fun _ ↦ by
    rw [abs_of_nonneg (qStep_nonneg h.p_pos h.p_lt_one h.q_pos h.q_lt_one _)]
    exact qStep_le_one h.p_pos h.p_lt_one h.q_pos h.q_lt_one _

/-- Under valid source parameters and delay PMF, `policyTrans01` lies in
$[\delta_0, 1 - \delta_0]$. -/
theorem policyTrans01_mem_Icc_margin {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) :
    policyTrans01 p q ν d ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q) := by
  rw [policyTrans01_def]
  refine tsum_pmf_mem_Icc (summable_policyTrans01 h ν d) fun y hy ↦ ?_
  have hy1 : 1 ≤ y + d (pStep p q y) := le_add_right (hν.one_le_of_mem_support y hy)
  simpa only [beliefAtAge_zero] using beliefAtAge_mem_Icc_margin h 0 hy1

/-- Under valid source parameters and delay PMF, `policyTrans10` lies in
$[\delta_0, 1 - \delta_0]$. -/
theorem policyTrans10_mem_Icc_margin {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) :
    policyTrans10 p q ν d ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q) := by
  rw [policyTrans10_def]
  refine tsum_pmf_mem_Icc (summable_policyTrans10 h ν d) fun y hy ↦ ?_
  have hy1 : 1 ≤ y + d (1 - qStep p q y) := le_add_right (hν.one_le_of_mem_support y hy)
  have hb := beliefAtAge_mem_Icc_margin h 1 hy1
  rw [beliefAtAge_one] at hb; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

private theorem policyTrans_add_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) : 0 < policyTrans01 p q ν d + policyTrans10 p q ν d := by
  linarith [beliefMargin_pos h, (policyTrans01_mem_Icc_margin h hν d).1,
    (policyTrans10_mem_Icc_margin h hν d).1]

/-- Stationary probability $\pi_1(d) = \alpha_{01}(d) / (\alpha_{01}(d) + \alpha_{10}(d))$ of
sampled state $1$ under stationary policy $d$. -/
noncomputable def policyStationaryProb1 (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : ℝ :=
  policyTrans01 p q ν d / (policyTrans01 p q ν d + policyTrans10 p q ν d)

theorem policyStationaryProb1_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    policyStationaryProb1 p q ν d =
      policyTrans01 p q ν d / (policyTrans01 p q ν d + policyTrans10 p q ν d) := by rfl

/-- Stationary probability $\pi_0(d) = \alpha_{10}(d) / (\alpha_{01}(d) + \alpha_{10}(d))$ of
sampled state $0$ under stationary policy $d$. -/
noncomputable def policyStationaryProb0 (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : ℝ :=
  policyTrans10 p q ν d / (policyTrans01 p q ν d + policyTrans10 p q ν d)

theorem policyStationaryProb0_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    policyStationaryProb0 p q ν d =
      policyTrans10 p q ν d / (policyTrans01 p q ν d + policyTrans10 p q ν d) := by rfl

/-- The stationary probabilities $\pi_0(d)$ and $\pi_1(d)$ sum to $1$. -/
theorem policyStationaryProb0_add_prob1 {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) :
    policyStationaryProb0 p q ν d + policyStationaryProb1 p q ν d = 1 := by
  rw [policyStationaryProb0_def, policyStationaryProb1_def, ← add_div, add_comm,
    div_self (policyTrans_add_pos h hν d).ne']

/-- Under valid parameters, $\pi_0(d) > 0$. -/
theorem policyStationaryProb0_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) : 0 < policyStationaryProb0 p q ν d :=
  div_pos (lt_of_lt_of_le (beliefMargin_pos h) (policyTrans10_mem_Icc_margin h hν d).1)
    (policyTrans_add_pos h hν d)

/-- Under valid parameters, $\pi_1(d) > 0$. -/
theorem policyStationaryProb1_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) : 0 < policyStationaryProb1 p q ν d :=
  div_pos (lt_of_lt_of_le (beliefMargin_pos h) (policyTrans01_mem_Icc_margin h hν d).1)
    (policyTrans_add_pos h hν d)

/-- Stationarity (invariance) of $(\pi_0(d), \pi_1(d))$ under one embedded chain transition. -/
theorem policyStationaryProb_invariant {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) :
    policyStationaryProb1 p q ν d =
      policyStationaryProb1 p q ν d * (1 - policyTrans10 p q ν d) +
        policyStationaryProb0 p q ν d * policyTrans01 p q ν d := by
  have hden := (policyTrans_add_pos h hν d).ne'
  rw [policyStationaryProb1_def, policyStationaryProb0_def]; field_simp [hden]; ring

/-- Expected single-epoch UoI cost given prior sampled state $s \in \mathrm{Fin}\;2$ under $d$. -/
noncomputable def policyEpochCostByState (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) (s : Fin 2) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * epochExpectedUoI p q ν (beliefAtAge p q s y) (d (beliefAtAge p q s y))

theorem policyEpochCostByState_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) (s : Fin 2) :
    policyEpochCostByState p q ν d s =
      ∑' y : ℕ, (ν y).toReal *
        epochExpectedUoI p q ν (beliefAtAge p q s y) (d (beliefAtAge p q s y)) := by rfl

/-- Expected single-epoch duration given prior sampled state $s \in \mathrm{Fin}\;2$ under $d$. -/
noncomputable def policyEpochDurationByState (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) (s : Fin 2) : ℝ :=
  ∑' y : ℕ, (ν y).toReal * epochExpectedDuration ν (d (beliefAtAge p q s y))

theorem policyEpochDurationByState_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) (s : Fin 2) :
    policyEpochDurationByState p q ν d s =
      ∑' y : ℕ, (ν y).toReal * epochExpectedDuration ν (d (beliefAtAge p q s y)) := by rfl

/-- Stationary expected per-epoch UoI under policy $d$. -/
noncomputable def policyStationaryUoI (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : ℝ :=
  policyStationaryProb0 p q ν d * policyEpochCostByState p q ν d 0 +
    policyStationaryProb1 p q ν d * policyEpochCostByState p q ν d 1

theorem policyStationaryUoI_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    policyStationaryUoI p q ν d =
      policyStationaryProb0 p q ν d * policyEpochCostByState p q ν d 0 +
        policyStationaryProb1 p q ν d * policyEpochCostByState p q ν d 1 := by rfl

/-- Stationary expected per-epoch duration under policy $d$. -/
noncomputable def policyStationaryDuration (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : ℝ :=
  policyStationaryProb0 p q ν d * policyEpochDurationByState p q ν d 0 +
    policyStationaryProb1 p q ν d * policyEpochDurationByState p q ν d 1

theorem policyStationaryDuration_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    policyStationaryDuration p q ν d =
      policyStationaryProb0 p q ν d * policyEpochDurationByState p q ν d 0 +
        policyStationaryProb1 p q ν d * policyEpochDurationByState p q ν d 1 := by rfl

/-- Long-run average UoI $\bar{p}(d) = \text{policyStationaryUoI}(d) /
\text{policyStationaryDuration}(d)$ of stationary policy $d$. -/
noncomputable def policyLongRunAvgUoI (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : ℝ :=
  policyStationaryUoI p q ν d / policyStationaryDuration p q ν d

theorem policyLongRunAvgUoI_def (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    policyLongRunAvgUoI p q ν d =
      policyStationaryUoI p q ν d / policyStationaryDuration p q ν d := by rfl

/-- Under the zero-wait policy $d \equiv 0$, $\pi_1(d) = \omega^* = p / (p + q)$. -/
theorem policyStationaryProb1_zeroWait {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) : policyStationaryProb1 p q ν (fun _ ↦ 0) = equilibriumBelief p q := by
  have hpq := h.add_ne_zero
  have h01 : policyTrans01 p q ν (fun _ ↦ 0) =
      equilibriumBelief p q * ∑' y : ℕ, (ν y).toReal * (1 - (1 - p - q) ^ y) := by
    rw [policyTrans01_def, ← tsum_mul_left]; congr 1; ext y
    rw [add_zero, pStep_def, equilibriumBelief_def]; field_simp [hpq]
  have h10 : policyTrans10 p q ν (fun _ ↦ 0) =
      (1 - equilibriumBelief p q) * ∑' y : ℕ, (ν y).toReal * (1 - (1 - p - q) ^ y) := by
    rw [policyTrans10_def, ← tsum_mul_left]; congr 1; ext y
    rw [add_zero, qStep_def, equilibriumBelief_def]; field_simp [hpq]; ring
  have hsum : policyTrans01 p q ν (fun _ ↦ 0) + policyTrans10 p q ν (fun _ ↦ 0) =
      ∑' y : ℕ, (ν y).toReal * (1 - (1 - p - q) ^ y) := by rw [h01, h10]; ring
  have hS_ne : (∑' y : ℕ, (ν y).toReal * (1 - (1 - p - q) ^ y)) ≠ 0 := by
    rw [← hsum]; exact (policyTrans_add_pos h hν (fun _ ↦ 0)).ne'
  rw [policyStationaryProb1_def, hsum, h01]; exact mul_div_cancel_right₀ _ hS_ne

/-- Under the zero-wait policy $d \equiv 0$, `policyLongRunAvgUoI` equals
`zeroWaitStationaryAvgUoI`. -/
theorem policyLongRunAvgUoI_zeroWait {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) :
    policyLongRunAvgUoI p q ν (fun _ ↦ 0) = zeroWaitStationaryAvgUoI p q ν := by
  have hp1 := policyStationaryProb1_zeroWait h hν
  have hp0 : policyStationaryProb0 p q ν (fun _ ↦ 0) = 1 - equilibriumBelief p q := by
    linarith [policyStationaryProb0_add_prob1 h hν (fun _ ↦ 0)]
  have hdur : policyStationaryDuration p q ν (fun _ ↦ 0) = expectedDelay ν := by
    have hs : ∀ s : Fin 2, policyEpochDurationByState p q ν (fun _ ↦ 0) s = expectedDelay ν :=
      fun s ↦ by
        rw [policyEpochDurationByState_def]
        simp only [epochExpectedDuration_zero, tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]
    rw [policyStationaryDuration_def, hs 0, hs 1, hp0, hp1]; ring
  have hb_sum : ∀ f : ℕ → ℝ, (∀ y, f y ∈ Set.Icc 0 1) →
      Summable (fun y : ℕ ↦ (ν y).toReal * epochExpectedUoI p q ν (f y) 0) := fun f hf ↦
    summable_pmf_toReal_mul_of_bdd ν (C := expectedDelay ν) fun y ↦ by
      rw [abs_of_nonneg (epochExpectedUoI_nonneg h ν (hf y) 0), ← epochExpectedDuration_zero ν]
      exact epochExpectedUoI_le_epochExpectedDuration h hν (hf y) 0
  have hs0 := hb_sum _ fun y ↦ reachableBeliefs_subset_Icc h (pStep_mem_reachableBeliefs p q y)
  have hs1 := hb_sum _ fun y ↦
    reachableBeliefs_subset_Icc h (one_sub_qStep_mem_reachableBeliefs p q y)
  have huoi : policyStationaryUoI p q ν (fun _ ↦ 0) = zeroWaitStationaryUoI p q ν := by
    rw [policyStationaryUoI_def, policyEpochCostByState_def, policyEpochCostByState_def, hp0, hp1,
      zeroWaitStationaryUoI_def, stationaryPostDelayExpect_def]
    simp only [beliefAtAge_zero, beliefAtAge_one]
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0.mul_left _).tsum_add (hs1.mul_left _)]
    congr 1; ext y; ring
  rw [policyLongRunAvgUoI_def, huoi, hdur, zeroWaitStationaryAvgUoI_def]

/-! ### 2. Finite-Mean Waiting Predicate and Stationary Uniform Bounds -/

/-- A stationary waiting policy $d : \mathbb{R} \to \mathbb{N}$ has finite mean waiting time under
$(\nu, p, q)$ if $\sum_{y \in \mathbb{N}} \nu(y) d(\Omega_s(y)) < \infty$ for both $s \in \{0, 1\}$.
-/
def IsFiniteMeanWait (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) : Prop :=
  ∀ s : Fin 2, Summable (fun y : ℕ ↦ (ν y).toReal * (d (beliefAtAge p q s y) : ℝ))

@[simp]
theorem isFiniteMeanWait_iff (p q : ℝ) (ν : PMF ℕ) (d : ℝ → ℕ) :
    IsFiniteMeanWait p q ν d ↔
      ∀ s : Fin 2, Summable (fun y : ℕ ↦ (ν y).toReal * (d (beliefAtAge p q s y) : ℝ)) := by rfl

/-- Every uniformly bounded waiting policy on $[0, 1]$ satisfies `IsFiniteMeanWait`. -/
theorem IsFiniteMeanWait.of_bdd {p q : ℝ} (h : IsValidMarkovSource p q) (ν : PMF ℕ)
    {d : ℝ → ℕ} (hbdd : ∃ Zmax, ∀ ω ∈ Set.Icc 0 1, d ω ≤ Zmax) : IsFiniteMeanWait p q ν d := by
  rcases hbdd with ⟨Zmax, hZmax⟩
  refine fun s ↦ summable_pmf_toReal_mul_of_bdd ν (C := (Zmax : ℝ)) fun y ↦ ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr
    (hZmax _ (reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)))

/-- Summability of the per-state expected epoch duration series under `IsFiniteMeanWait`. -/
theorem summable_policyEpochDurationByState {p q : ℝ} {ν : PMF ℕ} (hν : IsValidDelayPMF ν)
    {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) (s : Fin 2) :
    Summable (fun y : ℕ ↦ (ν y).toReal * epochExpectedDuration ν (d (beliefAtAge p q s y))) := by
  have hfun : (fun y : ℕ ↦ (ν y).toReal * epochExpectedDuration ν (d (beliefAtAge p q s y))) =
      fun y : ℕ ↦ (ν y).toReal * (d (beliefAtAge p q s y) : ℝ) +
        (ν y).toReal * expectedDelay ν := by
    ext y; rw [epochExpectedDuration_eq_add hν, mul_add]
  rw [hfun]; exact (hd s).add ((summable_pmf_toReal ν).mul_right _)

/-- Summability of the per-state expected epoch UoI series under `IsFiniteMeanWait`. -/
theorem summable_policyEpochCostByState {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) (s : Fin 2) :
    Summable (fun y : ℕ ↦
      (ν y).toReal * epochExpectedUoI p q ν (beliefAtAge p q s y) (d (beliefAtAge p q s y))) :=
  Summable.of_nonneg_of_le
    (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (epochExpectedUoI_nonneg h ν
      (reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)) _))
    (fun y ↦ mul_le_mul_of_nonneg_left (epochExpectedUoI_le_epochExpectedDuration h hν
      (reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)) _)
      ENNReal.toReal_nonneg)
    (summable_policyEpochDurationByState hν hd s)

/-- Each state-conditioned expected epoch duration is at least $1$. -/
theorem one_le_policyEpochDurationByState {p q : ℝ} {ν : PMF ℕ} (hν : IsValidDelayPMF ν)
    {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) (s : Fin 2) :
    1 ≤ policyEpochDurationByState p q ν d s := by
  rw [policyEpochDurationByState_def, ← tsum_pmf_toReal_eq_one ν]
  exact (summable_pmf_toReal ν).tsum_le_tsum
    (fun y ↦ le_mul_of_one_le_right ENNReal.toReal_nonneg (one_le_epochExpectedDuration hν _))
    (summable_policyEpochDurationByState hν hd s)

/-- Under `IsFiniteMeanWait`, the stationary expected epoch duration is strictly positive. -/
theorem policyStationaryDuration_pos {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) :
    0 < policyStationaryDuration p q ν d := by
  have hp0 := policyStationaryProb0_pos h hν d
  have hp1 := policyStationaryProb1_pos h hν d
  have hsum := policyStationaryProb0_add_prob1 h hν d
  have hd0 := one_le_policyEpochDurationByState hν hd 0
  have hd1 := one_le_policyEpochDurationByState hν hd 1
  rw [policyStationaryDuration_def]; nlinarith

/-- Under `IsFiniteMeanWait`, the stationary long-run average UoI lies in $[0, 1]$. -/
theorem policyLongRunAvgUoI_mem_Icc {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) :
    policyLongRunAvgUoI p q ν d ∈ Set.Icc 0 1 := by
  have hcost_nonneg : ∀ s : Fin 2, 0 ≤ policyEpochCostByState p q ν d s := fun s ↦ by
    rw [policyEpochCostByState_def]
    exact tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (epochExpectedUoI_nonneg h ν
      (reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)) _)
  have hcost_le_dur : ∀ s : Fin 2,
      policyEpochCostByState p q ν d s ≤ policyEpochDurationByState p q ν d s := fun s ↦ by
    rw [policyEpochCostByState_def, policyEpochDurationByState_def]
    exact (summable_policyEpochCostByState h hν hd s).tsum_le_tsum (fun y ↦
      mul_le_mul_of_nonneg_left (epochExpectedUoI_le_epochExpectedDuration h hν
        (reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)) _)
        ENNReal.toReal_nonneg) (summable_policyEpochDurationByState hν hd s)
  have hp0 := (policyStationaryProb0_pos h hν d).le
  have hp1 := (policyStationaryProb1_pos h hν d).le
  have hdur_pos := policyStationaryDuration_pos h hν hd
  rw [policyLongRunAvgUoI_def, policyStationaryUoI_def, policyStationaryDuration_def]
  exact ⟨div_nonneg (add_nonneg (mul_nonneg hp0 (hcost_nonneg 0)) (mul_nonneg hp1 (hcost_nonneg 1)))
      hdur_pos.le,
    (div_le_one hdur_pos).mpr (add_le_add (mul_le_mul_of_nonneg_left (hcost_le_dur 0) hp0)
      (mul_le_mul_of_nonneg_left (hcost_le_dur 1) hp1))⟩

/-! ### 3. Non-Stationary Policy Evolution and Cesàro Convergence -/

/-- Marginal probability $\mathrm{P}[S(G_i) = 1]$ at packet $i$ under policy sequence $\sigma$. -/
noncomputable def strategyStateProb1 (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) : ℕ → ℝ
  | 0 => μ₁
  | i + 1 =>
      let π₁ := strategyStateProb1 p q ν σ μ₁ i
      π₁ * (1 - policyTrans10 p q ν (σ i)) + (1 - π₁) * policyTrans01 p q ν (σ i)

@[simp]
theorem strategyStateProb1_zero (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) :
    strategyStateProb1 p q ν σ μ₁ 0 = μ₁ := by rfl

theorem strategyStateProb1_succ (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (i : ℕ) :
    strategyStateProb1 p q ν σ μ₁ (i + 1) =
      strategyStateProb1 p q ν σ μ₁ i * (1 - policyTrans10 p q ν (σ i)) +
        (1 - strategyStateProb1 p q ν σ μ₁ i) * policyTrans01 p q ν (σ i) := by rfl

private theorem strategyStateProb1_mem_Icc {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (σ : ℕ → ℝ → ℕ) {μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc 0 1) (i : ℕ) :
    strategyStateProb1 p q ν σ μ₁ i ∈ Set.Icc 0 1 := by
  induction i with
  | zero => exact hμ₁
  | succ i ih =>
    rw [strategyStateProb1_succ]
    have h01 := policyTrans01_mem_Icc_margin h hν (σ i)
    have h10 := policyTrans10_mem_Icc_margin h hν (σ i)
    have hm := (beliefMargin_pos h).le
    constructor <;> nlinarith [ih.1, ih.2, h01.1, h01.2, h10.1, h10.2]

/-- Expected UoI incurred during epoch $i$ under non-stationary policy sequence $\sigma$. -/
noncomputable def strategyEpochUoI (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (i : ℕ) : ℝ :=
  (1 - strategyStateProb1 p q ν σ μ₁ i) * policyEpochCostByState p q ν (σ i) 0 +
    strategyStateProb1 p q ν σ μ₁ i * policyEpochCostByState p q ν (σ i) 1

theorem strategyEpochUoI_def (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (i : ℕ) :
    strategyEpochUoI p q ν σ μ₁ i =
      (1 - strategyStateProb1 p q ν σ μ₁ i) * policyEpochCostByState p q ν (σ i) 0 +
        strategyStateProb1 p q ν σ μ₁ i * policyEpochCostByState p q ν (σ i) 1 := by rfl

/-- Expected duration of epoch $i$ under non-stationary policy sequence $\sigma$. -/
noncomputable def strategyEpochDuration (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ)
    (i : ℕ) : ℝ :=
  (1 - strategyStateProb1 p q ν σ μ₁ i) * policyEpochDurationByState p q ν (σ i) 0 +
    strategyStateProb1 p q ν σ μ₁ i * policyEpochDurationByState p q ν (σ i) 1

theorem strategyEpochDuration_def (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (i : ℕ) :
    strategyEpochDuration p q ν σ μ₁ i =
      (1 - strategyStateProb1 p q ν σ μ₁ i) * policyEpochDurationByState p q ν (σ i) 0 +
        strategyStateProb1 p q ν σ μ₁ i * policyEpochDurationByState p q ν (σ i) 1 := by rfl

/-- Cumulative expected UoI over the first $n$ epochs under $\sigma$. -/
noncomputable def strategyCumUoI (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, strategyEpochUoI p q ν σ μ₁ i

theorem strategyCumUoI_def (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (n : ℕ) :
    strategyCumUoI p q ν σ μ₁ n = ∑ i ∈ Finset.range n, strategyEpochUoI p q ν σ μ₁ i := by rfl

/-- Cumulative expected duration over the first $n$ epochs under $\sigma$. -/
noncomputable def strategyCumDuration (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ)
    (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, strategyEpochDuration p q ν σ μ₁ i

theorem strategyCumDuration_def (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (n : ℕ) :
    strategyCumDuration p q ν σ μ₁ n =
      ∑ i ∈ Finset.range n, strategyEpochDuration p q ν σ μ₁ i := by rfl

/-- $n$-epoch expected time-average UoI under $\sigma$. -/
noncomputable def strategyAvgUoI (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (n : ℕ) : ℝ :=
  strategyCumUoI p q ν σ μ₁ n / strategyCumDuration p q ν σ μ₁ n

theorem strategyAvgUoI_def (p q : ℝ) (ν : PMF ℕ) (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (n : ℕ) :
    strategyAvgUoI p q ν σ μ₁ n =
      strategyCumUoI p q ν σ μ₁ n / strategyCumDuration p q ν σ μ₁ n := by rfl

private theorem strategyCumDuration_ge_natCast {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {σ : ℕ → ℝ → ℕ} (hσ : ∀ i, IsFiniteMeanWait p q ν (σ i))
    {μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc 0 1) (n : ℕ) : (n : ℝ) ≤ strategyCumDuration p q ν σ μ₁ n := by
  rw [strategyCumDuration_def]
  calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range n, strategyEpochDuration p q ν σ μ₁ i :=
        Finset.sum_le_sum fun i _ ↦ by
          have hp := strategyStateProb1_mem_Icc h hν σ hμ₁ i
          have hd0 := one_le_policyEpochDurationByState hν (hσ i) 0
          have hd1 := one_le_policyEpochDurationByState hν (hσ i) 1
          rw [strategyEpochDuration_def]; nlinarith [hp.1, hp.2]

/-- Under a stationary policy $d$, the state-$1$ probability converges geometrically to
`policyStationaryProb1 p q ν d`. -/
theorem tendsto_strategyStateProb1_stationary {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (d : ℝ → ℕ) (μ₁ : ℝ) :
    Tendsto (strategyStateProb1 p q ν (fun _ ↦ d) μ₁) atTop
      (𝓝 (policyStationaryProb1 p q ν d)) := by
  have hinv := policyStationaryProb_invariant h hν d
  have hp0 : policyStationaryProb0 p q ν d = 1 - policyStationaryProb1 p q ν d := by
    linarith [policyStationaryProb0_add_prob1 h hν d]
  set α01 := policyTrans01 p q ν d; set α10 := policyTrans10 p q ν d
  set π1 := policyStationaryProb1 p q ν d; set ρ := 1 - α01 - α10
  have hdiff : ∀ i : ℕ, strategyStateProb1 p q ν (fun _ ↦ d) μ₁ i - π1 = ρ ^ i * (μ₁ - π1) := by
    intro i; induction i with
    | zero => simp [ρ]
    | succ i ih =>
      rw [hp0] at hinv
      rw [strategyStateProb1_succ, pow_succ', mul_assoc, ← ih]
      linarith [show (strategyStateProb1 p q ν (fun _ ↦ d) μ₁ i * (1 - α10) +
          (1 - strategyStateProb1 p q ν (fun _ ↦ d) μ₁ i) * α01) -
          (π1 * (1 - α10) + (1 - π1) * α01) =
          ρ * (strategyStateProb1 p q ν (fun _ ↦ d) μ₁ i - π1) by dsimp only [ρ]; ring]
  have habs : |ρ| < 1 := by
    have h01 := policyTrans01_mem_Icc_margin h hν d
    have h10 := policyTrans10_mem_Icc_margin h hν d
    have hm := beliefMargin_pos h
    rw [abs_lt]; dsimp only [ρ, α01, α10]; constructor <;> linarith [h01.1, h01.2, h10.1, h10.2]
  have hzero : Tendsto (fun i : ℕ ↦ ρ ^ i * (μ₁ - π1)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).mul_const (μ₁ - π1)
    rwa [zero_mul] at h1
  have hlim : Tendsto (fun i : ℕ ↦ strategyStateProb1 p q ν (fun _ ↦ d) μ₁ i - π1) atTop (𝓝 0) := by
    simpa only [hdiff] using hzero
  simpa using hlim.add_const π1

private theorem tendsto_cesaro_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, a i) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at ha ⊢; intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (half_pos hε)
  set B := ∑ i ∈ Finset.range N, |a i - L|
  refine ⟨max (N + 1) (Nat.ceil (2 * B / ε) + 1), fun n hn ↦ ?_⟩
  have hnN : N < n := lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, a i) - L =
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (a i - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp [hn_pos.ne']
  have htail : |∑ i ∈ Finset.Ico N n, (a i - L)| ≤ ((n - N : ℕ) : ℝ) * (ε / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi ↦
      (hN i (Finset.mem_Ico.mp hi).1).le).trans (by simp [Nat.card_Ico]))
  have hB_le : B / (n : ℝ) < ε / 2 := by
    have hc : 2 * B / ε ≤ (Nat.ceil (2 * B / ε) : ℝ) := Nat.le_ceil _
    have hc2 : (Nat.ceil (2 * B / ε) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hn
    rw [div_lt_iff₀ hn_pos]; have :=
      (div_lt_iff₀ hε).mp (by linarith : 2 * B / ε < (n : ℝ)); linarith
  rw [Real.dist_eq, hsum_eq, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos),
    ← Finset.sum_range_add_sum_Ico _ hnN.le]
  have hsub : ((n - N : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n N)
  have hstep : (1 / (n : ℝ)) * (((n - N : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    rw [one_div, inv_mul_le_iff₀ hn_pos]; nlinarith
  calc (1 / (n : ℝ)) * |(∑ i ∈ Finset.range N, (a i - L)) + ∑ i ∈ Finset.Ico N n, (a i - L)|
      ≤ (1 / (n : ℝ)) * (B + ((n - N : ℕ) : ℝ) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
          (add_le_add (Finset.abs_sum_le_sum_abs _ _) htail)) (one_div_nonneg.mpr hn_pos.le)
    _ = B / (n : ℝ) + (1 / (n : ℝ)) * (((n - N : ℕ) : ℝ) * (ε / 2)) := by ring
    _ < ε := by linarith

/-- Under a stationary policy $d$ with finite mean waiting time, `strategyAvgUoI` converges to
`policyLongRunAvgUoI p q ν d`. -/
theorem tendsto_strategyAvgUoI_stationary {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {d : ℝ → ℕ} (hd : IsFiniteMeanWait p q ν d) (μ₁ : ℝ) :
    Tendsto (strategyAvgUoI p q ν (fun _ ↦ d) μ₁) atTop
      (𝓝 (policyLongRunAvgUoI p q ν d)) := by
  have hp1 := tendsto_strategyStateProb1_stationary h hν d μ₁
  have hp0 : Tendsto (fun i : ℕ ↦ 1 - strategyStateProb1 p q ν (fun _ ↦ d) μ₁ i) atTop
      (𝓝 (policyStationaryProb0 p q ν d)) := by
    have heq : policyStationaryProb0 p q ν d = 1 - policyStationaryProb1 p q ν d := by
      linarith [policyStationaryProb0_add_prob1 h hν d]
    rw [heq]; exact tendsto_const_nhds.sub hp1
  have huoi_ces := tendsto_cesaro_of_tendsto (L := policyStationaryUoI p q ν d)
    (by rw [policyStationaryUoI_def]; exact (hp0.mul_const _).add (hp1.mul_const _))
  have hdur_ces := tendsto_cesaro_of_tendsto (L := policyStationaryDuration p q ν d)
    (by rw [policyStationaryDuration_def]; exact (hp0.mul_const _).add (hp1.mul_const _))
  have hdiv := huoi_ces.div hdur_ces (policyStationaryDuration_pos h hν hd).ne'
  rw [policyLongRunAvgUoI_def]; refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [Pi.div_apply]
  simp only [strategyAvgUoI_def, strategyCumUoI_def, strategyCumDuration_def, one_div,
    inv_mul_eq_div, div_div_div_cancel_right₀ hn_pos.ne']
  rfl

/-! ### 4. General $n$-Epoch Bellman Telescoping and Stationary Verification -/

/-- Expected post-delay value function at the end of epoch $i$ under policy sequence $\sigma$. -/
noncomputable def strategyPostDelayVal (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ)
    (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (i : ℕ) : ℝ :=
  (1 - strategyStateProb1 p q ν σ μ₁ i) * expectedPostDelayVal p q ν V 0 +
    strategyStateProb1 p q ν σ μ₁ i * expectedPostDelayVal p q ν V 1

theorem strategyPostDelayVal_def (p q : ℝ) (ν : PMF ℕ) (V : ℝ → ℝ)
    (σ : ℕ → ℝ → ℕ) (μ₁ : ℝ) (i : ℕ) :
    strategyPostDelayVal p q ν V σ μ₁ i =
      (1 - strategyStateProb1 p q ν σ μ₁ i) * expectedPostDelayVal p q ν V 0 +
        strategyStateProb1 p q ν σ μ₁ i * expectedPostDelayVal p q ν V 1 := by rfl

private theorem abs_expectedPostDelayVal_le (p q : ℝ) (ν : PMF ℕ) {V : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x, |V x| ≤ M) (s : Fin 2) : |expectedPostDelayVal p q ν V s| ≤ |M| := by
  rw [expectedPostDelayVal_def]
  calc |∑' y : ℕ, (ν y).toReal * V (beliefAtAge p q s y)|
      ≤ ∑' y : ℕ, |(ν y).toReal * V (beliefAtAge p q s y)| :=
        norm_tsum_le_tsum_norm (summable_expectedPostDelayVal p q ν ⟨M, hM⟩ s).norm
    _ ≤ ∑' y : ℕ, (ν y).toReal * |M| :=
        (summable_expectedPostDelayVal p q ν ⟨M, hM⟩ s).norm.tsum_le_tsum
          (fun y ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]; exact
            mul_le_mul_of_nonneg_left ((hM _).trans (le_abs_self M)) ENNReal.toReal_nonneg)
          ((summable_pmf_toReal ν).mul_right |M|)
    _ = |M| := by rw [tsum_mul_right, tsum_pmf_toReal_eq_one ν, one_mul]

private theorem tsum_pmf_convex_comb (ν : PMF ℕ) {f : ℕ → ℝ}
    (hf : Summable fun y ↦ (ν y).toReal * f y) (a b : ℝ) :
    (∑' y : ℕ, (ν y).toReal * (f y * a + (1 - f y) * b)) =
      (∑' y : ℕ, (ν y).toReal * f y) * a + (1 - ∑' y : ℕ, (ν y).toReal * f y) * b := by
  have h1 := hf.mul_right a
  have h2 := ((summable_pmf_toReal ν).sub hf).mul_right b
  have hsp : (fun y : ℕ ↦ (ν y).toReal * (f y * a + (1 - f y) * b)) =
      fun y : ℕ ↦ ((ν y).toReal * f y) * a + ((ν y).toReal - (ν y).toReal * f y) * b := by
    ext y; ring
  rw [hsp, h1.tsum_add h2, tsum_mul_right, tsum_mul_right,
    (summable_pmf_toReal ν).tsum_sub hf, tsum_pmf_toReal_eq_one ν]

private theorem state_expected_bellmanActionObj {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {d : ℝ → ℕ}
    (hd : IsFiniteMeanWait p q ν d) (β : ℝ) (s : Fin 2) :
    (∑' y : ℕ, (ν y).toReal * bellmanActionObj p q ν V (beliefAtAge p q s y) β
      (d (beliefAtAge p q s y))) =
      policyEpochCostByState p q ν d s - β * policyEpochDurationByState p q ν d s +
        (if s = 0 then
          policyTrans01 p q ν d * expectedPostDelayVal p q ν V 1 +
            (1 - policyTrans01 p q ν d) * expectedPostDelayVal p q ν V 0
        else
          (1 - policyTrans10 p q ν d) * expectedPostDelayVal p q ν V 1 +
            policyTrans10 p q ν d * expectedPostDelayVal p q ν V 0) := by
  have hs_cost := summable_policyEpochCostByState h hν hd s
  have hs_dur := summable_policyEpochDurationByState hν hd s
  have hterm : ∀ y : ℕ, (ν y).toReal * bellmanActionObj p q ν V (beliefAtAge p q s y) β
      (d (beliefAtAge p q s y)) =
      (ν y).toReal * epochExpectedUoI p q ν (beliefAtAge p q s y) (d (beliefAtAge p q s y)) -
        β * ((ν y).toReal * epochExpectedDuration ν (d (beliefAtAge p q s y))) +
        (ν y).toReal * (beliefAtAge p q s (y + d (beliefAtAge p q s y)) *
          expectedPostDelayVal p q ν V 1 +
          (1 - beliefAtAge p q s (y + d (beliefAtAge p q s y))) *
            expectedPostDelayVal p q ν V 0) := fun y ↦ by
    have hmem := reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)
    rw [bellmanActionObj_def, stageCost_eq_epochExpectedUoI_sub h hν hmem,
      expectedRelFutureVal_eq_convex_comb ν hV, beliefAtAge_add h.add_ne_zero]; ring
  have hs_fut : Summable (fun y : ℕ ↦ (ν y).toReal *
      (beliefAtAge p q s (y + d (beliefAtAge p q s y)) * expectedPostDelayVal p q ν V 1 +
        (1 - beliefAtAge p q s (y + d (beliefAtAge p q s y))) *
          expectedPostDelayVal p q ν V 0)) :=
    summable_pmf_toReal_mul_of_bdd ν
      (C := |expectedPostDelayVal p q ν V 1| + |expectedPostDelayVal p q ν V 0|) fun y ↦ by
        have hmem := reachableBeliefs_subset_Icc h
          (beliefAtAge_mem_reachableBeliefs p q s (y + d (beliefAtAge p q s y)))
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hmem.1, abs_of_nonneg (sub_nonneg.mpr hmem.2)]
        nlinarith [hmem.1, hmem.2, abs_nonneg (expectedPostDelayVal p q ν V 1),
          abs_nonneg (expectedPostDelayVal p q ν V 0)]
  simp_rw [hterm]
  rw [(hs_cost.sub (hs_dur.mul_left β)).tsum_add hs_fut, hs_cost.tsum_sub (hs_dur.mul_left β),
    tsum_mul_left, ← policyEpochCostByState_def, ← policyEpochDurationByState_def]
  congr 1; fin_cases s
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, beliefAtAge_zero, policyTrans01_def]
    exact tsum_pmf_convex_comb ν (summable_policyTrans01 h ν d) _ _
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, beliefAtAge_one,
      policyTrans10_def]
    have hsp : (fun y : ℕ ↦ (ν y).toReal *
        ((1 - qStep p q (y + d (1 - qStep p q y))) * expectedPostDelayVal p q ν V 1 +
          (1 - (1 - qStep p q (y + d (1 - qStep p q y)))) * expectedPostDelayVal p q ν V 0)) =
        fun y : ℕ ↦ (ν y).toReal * (qStep p q (y + d (1 - qStep p q y)) *
          expectedPostDelayVal p q ν V 0 +
          (1 - qStep p q (y + d (1 - qStep p q y))) * expectedPostDelayVal p q ν V 1) := by
      ext y; ring
    rw [hsp, tsum_pmf_convex_comb ν (summable_policyTrans10 h ν d) _ _]; ring

private theorem summable_state_bellmanActionObj {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {d : ℝ → ℕ}
    (hd : IsFiniteMeanWait p q ν d) (β : ℝ) (s : Fin 2) :
    Summable (fun y : ℕ ↦ (ν y).toReal * bellmanActionObj p q ν V (beliefAtAge p q s y) β
      (d (beliefAtAge p q s y))) := by
  rcases hV with ⟨M, hM⟩
  have hs_fut : Summable (fun y : ℕ ↦ (ν y).toReal *
      expectedRelFutureVal p q ν V (beliefAtAge p q s y) (d (beliefAtAge p q s y))) :=
    summable_pmf_toReal_mul_of_bdd ν (C := |M|) fun y ↦ by
      have hmem := reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)
      rw [expectedRelFutureVal_eq_convex_comb ν ⟨M, hM⟩]
      have hev := beliefEvol_mem_Icc h.p_pos h.p_lt_one h.q_pos h.q_lt_one hmem
        (d (beliefAtAge p q s y))
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hev.1, abs_of_nonneg (sub_nonneg.mpr hev.2)]
      nlinarith [hev.1, hev.2, abs_expectedPostDelayVal_le p q ν hM 1,
        abs_expectedPostDelayVal_le p q ν hM 0]
  have hfun : (fun y : ℕ ↦ (ν y).toReal * bellmanActionObj p q ν V (beliefAtAge p q s y) β
      (d (beliefAtAge p q s y))) =
      fun y : ℕ ↦ ((ν y).toReal * epochExpectedUoI p q ν (beliefAtAge p q s y)
        (d (beliefAtAge p q s y)) -
        β * ((ν y).toReal * epochExpectedDuration ν (d (beliefAtAge p q s y)))) +
        (ν y).toReal * expectedRelFutureVal p q ν V (beliefAtAge p q s y)
          (d (beliefAtAge p q s y)) := by
    ext y; have hmem := reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q s y)
    rw [bellmanActionObj_def, stageCost_eq_epochExpectedUoI_sub h hν hmem]; ring
  rw [hfun]; exact ((summable_policyEpochCostByState h hν hd s).sub
    ((summable_policyEpochDurationByState hν hd s).mul_left β)).add hs_fut

private theorem expectedPostDelayVal_add_const_eq {p q : ℝ} (ν : PMF ℕ) {V : ℝ → ℝ}
    (hV : ∃ M, ∀ x, |V x| ≤ M) (g : ℝ) (s : Fin 2) :
    g + expectedPostDelayVal p q ν V s =
      ∑' y : ℕ, (ν y).toReal * (g + V (beliefAtAge p q s y)) := by
  have hfun : (fun y : ℕ ↦ (ν y).toReal * (g + V (beliefAtAge p q s y))) =
      fun y : ℕ ↦ (ν y).toReal * g + (ν y).toReal * V (beliefAtAge p q s y) := by ext y; ring
  rw [hfun, ((summable_pmf_toReal ν).mul_right g).tsum_add
    (summable_expectedPostDelayVal p q ν hV s), tsum_mul_right, tsum_pmf_toReal_eq_one ν,
    one_mul, expectedPostDelayVal_def]

private theorem bellman_one_step_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {σ : ℕ → ℝ → ℕ}
    (hσ : ∀ i, IsFiniteMeanWait p q ν (σ i)) {μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc 0 1) {g β : ℝ}
    (i : ℕ)
    (hB : ∀ ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q),
      g + V ω ≤ bellmanActionObj p q ν V ω β (σ i ω)) :
    g + strategyPostDelayVal p q ν V σ μ₁ i ≤
      strategyEpochUoI p q ν σ μ₁ i - β * strategyEpochDuration p q ν σ μ₁ i +
        strategyPostDelayVal p q ν V σ μ₁ (i + 1) := by
  have hs_step : ∀ s : Fin 2, g + expectedPostDelayVal p q ν V s ≤
      ∑' y : ℕ, (ν y).toReal * bellmanActionObj p q ν V (beliefAtAge p q s y) β
        (σ i (beliefAtAge p q s y)) := fun s ↦ by
    have hsum1 : Summable (fun y : ℕ ↦ (ν y).toReal * (g + V (beliefAtAge p q s y))) := by
      have hfun : (fun y : ℕ ↦ (ν y).toReal * (g + V (beliefAtAge p q s y))) =
          fun y : ℕ ↦ (ν y).toReal * g + (ν y).toReal * V (beliefAtAge p q s y) := by
        ext y; ring
      rw [hfun]; exact ((summable_pmf_toReal ν).mul_right g).add
        (summable_expectedPostDelayVal p q ν hV s)
    rw [expectedPostDelayVal_add_const_eq ν hV g s]
    refine hsum1.tsum_le_tsum (fun y ↦ ?_) (summable_state_bellmanActionObj h hν hV (hσ i) β s)
    by_cases hy : y ∈ ν.support
    · exact mul_le_mul_of_nonneg_left
        (hB _ (beliefAtAge_mem_Icc_margin h s (hν.one_le_of_mem_support y hy)))
        ENNReal.toReal_nonneg
    · simp [pmf_toReal_eq_zero_of_notMem_support hy]
  have hp := strategyStateProb1_mem_Icc h hν σ hμ₁ i
  have h0 := hs_step 0; have h1 := hs_step 1
  rw [state_expected_bellmanActionObj h hν hV (hσ i) β 0] at h0
  rw [state_expected_bellmanActionObj h hν hV (hσ i) β 1] at h1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  rw [strategyPostDelayVal_def, strategyPostDelayVal_def, strategyStateProb1_succ,
    strategyEpochUoI_def, strategyEpochDuration_def]; nlinarith [hp.1, hp.2]

private theorem bellman_one_step_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {σ : ℕ → ℝ → ℕ}
    (hσ : ∀ i, IsFiniteMeanWait p q ν (σ i)) (μ₁ g β : ℝ) (i : ℕ)
    (hB : ∀ ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q),
      g + V ω = bellmanActionObj p q ν V ω β (σ i ω)) :
    g + strategyPostDelayVal p q ν V σ μ₁ i =
      strategyEpochUoI p q ν σ μ₁ i - β * strategyEpochDuration p q ν σ μ₁ i +
        strategyPostDelayVal p q ν V σ μ₁ (i + 1) := by
  have hs_step : ∀ s : Fin 2, g + expectedPostDelayVal p q ν V s =
      ∑' y : ℕ, (ν y).toReal * bellmanActionObj p q ν V (beliefAtAge p q s y) β
        (σ i (beliefAtAge p q s y)) := fun s ↦ by
    rw [expectedPostDelayVal_add_const_eq ν hV g s]; congr 1; ext y
    by_cases hy : y ∈ ν.support
    · rw [hB _ (beliefAtAge_mem_Icc_margin h s (hν.one_le_of_mem_support y hy))]
    · simp [pmf_toReal_eq_zero_of_notMem_support hy]
  have h0 := hs_step 0; have h1 := hs_step 1
  rw [state_expected_bellmanActionObj h hν hV (hσ i) β 0] at h0
  rw [state_expected_bellmanActionObj h hν hV (hσ i) β 1] at h1
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  rw [strategyPostDelayVal_def, strategyPostDelayVal_def, strategyStateProb1_succ,
    strategyEpochUoI_def, strategyEpochDuration_def]
  linear_combination (1 - strategyStateProb1 p q ν σ μ₁ i) * h0 +
    strategyStateProb1 p q ν σ μ₁ i * h1

/-- General $n$-epoch Bellman telescoping inequality for any finite-mean policy sequence $\sigma$.
-/
theorem bellman_telescope_le {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {σ : ℕ → ℝ → ℕ}
    (hσ : ∀ i, IsFiniteMeanWait p q ν (σ i)) {μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc 0 1) {g β : ℝ}
    (hB : ∀ i : ℕ, ∀ ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q),
      g + V ω ≤ bellmanActionObj p q ν V ω β (σ i ω)) (n : ℕ) :
    (n : ℝ) * g + strategyPostDelayVal p q ν V σ μ₁ 0 ≤
      strategyCumUoI p q ν σ μ₁ n - β * strategyCumDuration p q ν σ μ₁ n +
        strategyPostDelayVal p q ν V σ μ₁ n := by
  induction n with
  | zero => simp [strategyCumUoI_def, strategyCumDuration_def]
  | succ n ih =>
    have hstep := bellman_one_step_le h hν hV hσ hμ₁ n (hB n)
    rw [Nat.cast_add, Nat.cast_one, strategyCumUoI_def, strategyCumDuration_def,
      Finset.sum_range_succ, Finset.sum_range_succ, ← strategyCumUoI_def,
      ← strategyCumDuration_def]; linarith

/-- General $n$-epoch Bellman telescoping equality when the Bellman equation holds with equality at
each stage of $\sigma$. -/
theorem bellman_telescope_eq {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {σ : ℕ → ℝ → ℕ}
    (hσ : ∀ i, IsFiniteMeanWait p q ν (σ i)) (μ₁ : ℝ) {g β : ℝ}
    (hB : ∀ i : ℕ, ∀ ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q),
      g + V ω = bellmanActionObj p q ν V ω β (σ i ω)) (n : ℕ) :
    (n : ℝ) * g + strategyPostDelayVal p q ν V σ μ₁ 0 =
      strategyCumUoI p q ν σ μ₁ n - β * strategyCumDuration p q ν σ μ₁ n +
        strategyPostDelayVal p q ν V σ μ₁ n := by
  induction n with
  | zero => simp [strategyCumUoI_def, strategyCumDuration_def]
  | succ n ih =>
    have hstep := bellman_one_step_eq h hν hV hσ μ₁ g β n (hB n)
    rw [Nat.cast_add, Nat.cast_one, strategyCumUoI_def, strategyCumDuration_def,
      Finset.sum_range_succ, Finset.sum_range_succ, ← strategyCumUoI_def,
      ← strategyCumDuration_def]; linarith

private theorem stationary_one_epoch_identities {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) (V : ℝ → ℝ) (d : ℝ → ℕ) :
    let π1 := policyStationaryProb1 p q ν d
    π1 ∈ Set.Icc 0 1 ∧
      strategyPostDelayVal p q ν V (fun _ ↦ d) π1 1 =
        strategyPostDelayVal p q ν V (fun _ ↦ d) π1 0 ∧
      strategyCumUoI p q ν (fun _ ↦ d) π1 1 = policyStationaryUoI p q ν d ∧
      strategyCumDuration p q ν (fun _ ↦ d) π1 1 = policyStationaryDuration p q ν d := by
  set π1 := policyStationaryProb1 p q ν d
  have hp0 : 1 - π1 = policyStationaryProb0 p q ν d := by
    linarith [policyStationaryProb0_add_prob1 h hν d]
  have hst1 : strategyStateProb1 p q ν (fun _ ↦ d) π1 1 = π1 := by
    rw [strategyStateProb1_succ, strategyStateProb1_zero, hp0]
    exact (policyStationaryProb_invariant h hν d).symm
  refine ⟨⟨(policyStationaryProb1_pos h hν d).le,
      by linarith [policyStationaryProb0_pos h hν d, policyStationaryProb0_add_prob1 h hν d]⟩,
    by rw [strategyPostDelayVal_def, strategyPostDelayVal_def, hst1, strategyStateProb1_zero],
    by rw [strategyCumUoI_def, Finset.sum_range_one, strategyEpochUoI_def, strategyStateProb1_zero,
      hp0, policyStationaryUoI_def],
    by rw [strategyCumDuration_def, Finset.sum_range_one, strategyEpochDuration_def,
      strategyStateProb1_zero, hp0, policyStationaryDuration_def]⟩

/-- Stationary Bellman inequality verification: $g + V(\omega) \le Q(\omega, d(\omega); \beta)$
on the invariant margin implies $g \le \text{policyStationaryUoI}(d) -
\beta\,\text{policyStationaryDuration}(d)$. -/
theorem policyStationaryNetCost_ge_of_bellman {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {d : ℝ → ℕ}
    (hd : IsFiniteMeanWait p q ν d) {g β : ℝ}
    (hB : ∀ ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q),
      g + V ω ≤ bellmanActionObj p q ν V ω β (d ω)) :
    g ≤ policyStationaryUoI p q ν d - β * policyStationaryDuration p q ν d := by
  obtain ⟨hπ1, hpd1, hcumU, hcumL⟩ := stationary_one_epoch_identities h hν V d
  have htel := bellman_telescope_le h hν hV (fun _ ↦ hd) hπ1 (fun _ ↦ hB) 1
  rw [Nat.cast_one, one_mul, hpd1, hcumU, hcumL] at htel; linarith

/-- Stationary Bellman equality verification: $g + V(\omega) = Q(\omega, d(\omega); \beta)$ on
the invariant margin implies $g = \text{policyStationaryUoI}(d) -
\beta\,\text{policyStationaryDuration}(d)$. -/
theorem policyStationaryNetCost_eq_of_bellman {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {d : ℝ → ℕ}
    (hd : IsFiniteMeanWait p q ν d) {g β : ℝ}
    (hB : ∀ ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q),
      g + V ω = bellmanActionObj p q ν V ω β (d ω)) :
    g = policyStationaryUoI p q ν d - β * policyStationaryDuration p q ν d := by
  obtain ⟨_, hpd1, hcumU, hcumL⟩ := stationary_one_epoch_identities h hν V d
  have htel := bellman_telescope_eq h hν hV (fun _ ↦ hd)
    (policyStationaryProb1 p q ν d) (fun _ ↦ hB) 1
  rw [Nat.cast_one, one_mul, hpd1, hcumU, hcumL] at htel; linarith

/-- Global SMDP optimality lower bound: if $V$ is bounded and satisfies the zero-gain SMDP Bellman
inequality $V(\omega) \le Q(\omega, Z; \bar{p}_{\mathrm{opt}})$ on the invariant margin, then
$\bar{p}_{\mathrm{opt}} \le \liminf_{n \to \infty} \text{strategyAvgUoI}(\sigma, n)$ for every
non-stationary finite-mean policy sequence $\sigma$ and initial distribution $\mu_1 \in [0, 1]$. -/
theorem liminf_strategyAvgUoI_ge_of_bellman {p q : ℝ} (h : IsValidMarkovSource p q) {ν : PMF ℕ}
    (hν : IsValidDelayPMF ν) {V : ℝ → ℝ} (hV : ∃ M, ∀ x, |V x| ≤ M) {pOpt : ℝ}
    (hB : ∀ ω ∈ Set.Icc (beliefMargin p q) (1 - beliefMargin p q),
      ∀ Z : ℕ, V ω ≤ bellmanActionObj p q ν V ω pOpt Z)
    {σ : ℕ → ℝ → ℕ} (hσ : ∀ i, IsFiniteMeanWait p q ν (σ i))
    {μ₁ : ℝ} (hμ₁ : μ₁ ∈ Set.Icc 0 1) :
    pOpt ≤ Filter.liminf (strategyAvgUoI p q ν σ μ₁) atTop := by
  rcases hV with ⟨M, hM⟩
  have hpd_bdd : ∀ i : ℕ, |strategyPostDelayVal p q ν V σ μ₁ i| ≤ |M| := fun i ↦ by
    have hp := strategyStateProb1_mem_Icc h hν σ hμ₁ i
    rw [strategyPostDelayVal_def]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hp.2]), abs_of_nonneg hp.1]
    nlinarith [hp.1, hp.2, abs_expectedPostDelayVal_le p q ν hM 0,
      abs_expectedPostDelayVal_le p q ν hM 1]
  have htel := bellman_telescope_le h hν ⟨M, hM⟩ hσ hμ₁ (g := 0) (β := pOpt)
    (fun i ω hω ↦ by simpa using hB ω hω (σ i ω))
  have hev : ∀ᶠ n : ℕ in atTop, pOpt - (2 * |M|) / (n : ℝ) ≤ strategyAvgUoI p q ν σ μ₁ n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcumL_ge := strategyCumDuration_ge_natCast h hν hσ hμ₁ n
    have hcumL_pos : 0 < strategyCumDuration p q ν σ μ₁ n := lt_of_lt_of_le hn_pos hcumL_ge
    have htn := htel n; simp only [mul_zero, zero_add] at htn
    have h0 := (abs_le.mp (hpd_bdd 0)).1; have hn_pd := (abs_le.mp (hpd_bdd n)).2
    have hnet : -(2 * |M|) ≤
        strategyCumUoI p q ν σ μ₁ n - strategyCumDuration p q ν σ μ₁ n * pOpt := by linarith
    have hdiv1 : -(2 * |M|) / strategyCumDuration p q ν σ μ₁ n ≤
        strategyAvgUoI p q ν σ μ₁ n - pOpt := by
      rw [strategyAvgUoI_def, div_sub' hcumL_pos.ne']
      exact div_le_div_of_nonneg_right hnet hcumL_pos.le
    have hdiv2 : -(2 * |M|) / (n : ℝ) ≤ -(2 * |M|) / strategyCumDuration p q ν σ μ₁ n := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hn_pos hcumL_ge
    have hdiv := hdiv2.trans hdiv1; rw [neg_div] at hdiv; linarith
  have hlim_lb : Tendsto (fun n : ℕ ↦ pOpt - (2 * |M|) / (n : ℝ)) atTop (𝓝 pOpt) := by
    simpa using (tendsto_const_nhds (x := pOpt)).sub
      ((tendsto_const_nhds (x := 2 * |M|)).div_atTop tendsto_natCast_atTop_atTop)
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop (strategyAvgUoI p q ν σ μ₁) := by
    refine ⟨1, (eventually_ge_atTop (1 : ℕ)).mono fun n hn ↦ ?_⟩
    change strategyAvgUoI p q ν σ μ₁ n ≤ 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcumL_pos : 0 < strategyCumDuration p q ν σ μ₁ n :=
      lt_of_lt_of_le hn_pos (strategyCumDuration_ge_natCast h hν hσ hμ₁ n)
    rw [strategyAvgUoI_def, div_le_one hcumL_pos, strategyCumUoI_def, strategyCumDuration_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hp := strategyStateProb1_mem_Icc h hν σ hμ₁ i
    have h0 : policyEpochCostByState p q ν (σ i) 0 ≤ policyEpochDurationByState p q ν (σ i) 0 := by
      rw [policyEpochCostByState_def, policyEpochDurationByState_def]
      exact (summable_policyEpochCostByState h hν (hσ i) 0).tsum_le_tsum (fun y ↦
        mul_le_mul_of_nonneg_left (epochExpectedUoI_le_epochExpectedDuration h hν
          (reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q 0 y)) _)
          ENNReal.toReal_nonneg) (summable_policyEpochDurationByState hν (hσ i) 0)
    have h1 : policyEpochCostByState p q ν (σ i) 1 ≤ policyEpochDurationByState p q ν (σ i) 1 := by
      rw [policyEpochCostByState_def, policyEpochDurationByState_def]
      exact (summable_policyEpochCostByState h hν (hσ i) 1).tsum_le_tsum (fun y ↦
        mul_le_mul_of_nonneg_left (epochExpectedUoI_le_epochExpectedDuration h hν
          (reachableBeliefs_subset_Icc h (beliefAtAge_mem_reachableBeliefs p q 1 y)) _)
          ENNReal.toReal_nonneg) (summable_policyEpochDurationByState hν (hσ i) 1)
    rw [strategyEpochUoI_def, strategyEpochDuration_def]; nlinarith [hp.1, hp.2]
  calc pOpt = Filter.liminf (fun n : ℕ ↦ pOpt - (2 * |M|) / (n : ℝ)) atTop := hlim_lb.liminf_eq.symm
    _ ≤ Filter.liminf (strategyAvgUoI p q ν σ μ₁) atTop :=
        Filter.liminf_le_liminf hev hlim_lb.isBoundedUnder_ge hbdd_above.isCoboundedUnder_ge

/-! ### 5. Slot-by-Slot Trajectory and Renewal-Reward Equivalence -/

private theorem lt_receptionTime_succ_self {Y Z : ℕ → ℕ} (hY : ∀ i, 1 ≤ Y i) (t : ℕ) :
    t < receptionTime Y Z (t + 1) := by
  have hstep : ∀ k : ℕ, k ≤ receptionTime Y Z k := fun k ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk := receptionTime_strictMono (Z := Z) hY (Nat.lt_succ_self k)
      simp only [Nat.succ_eq_add_one] at hk; omega
  have h1 := hstep (t + 1); omega

/-- Index $i \in \mathbb{N}$ of the most recently received packet at time slot $t$
(`receptionTime Y Z i ≤ t < receptionTime Y Z (i + 1)` whenever `∀ i, 1 ≤ Y i` and `Y 0 ≤ t`). -/
noncomputable def epochIndex (Y Z : ℕ → ℕ) (t : ℕ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, t < receptionTime Y Z (i + 1) then Nat.find h else 0

/-- Specification of `epochIndex`: for $Y_i \ge 1$ and $t \ge Y_0 = R_0$, `epochIndex Y Z t`
satisfies $R_i \le t < R_{i+1}$. -/
theorem epochIndex_spec {Y Z : ℕ → ℕ} (hY : ∀ i, 1 ≤ Y i) {t : ℕ} (ht : Y 0 ≤ t) :
    receptionTime Y Z (epochIndex Y Z t) ≤ t ∧
      t < receptionTime Y Z (epochIndex Y Z t + 1) := by
  classical
  have hex : ∃ i : ℕ, t < receptionTime Y Z (i + 1) := ⟨t, lt_receptionTime_succ_self hY t⟩
  simp only [epochIndex, hex, ↓reduceDIte]
  refine ⟨?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => rw [receptionTime_def, samplingTime_zero, zero_add]; exact ht
  | succ j => exact Nat.not_lt.mp (Nat.find_min hex (m := j) (by omega))

/-- Uniqueness characterization of `epochIndex` on each half-open epoch $[R_i, R_{i+1})$. -/
theorem epochIndex_eq_of_mem_Ico {Y Z : ℕ → ℕ} (hY : ∀ i, 1 ≤ Y i) {i t : ℕ}
    (hlo : receptionTime Y Z i ≤ t) (hhi : t < receptionTime Y Z (i + 1)) :
    epochIndex Y Z t = i := by
  have hmono := receptionTime_strictMono (Z := Z) hY
  have ht0 : Y 0 ≤ t := by
    have h0 := hmono.monotone (Nat.zero_le i)
    rw [receptionTime_def, samplingTime_zero, zero_add] at h0; exact h0.trans hlo
  obtain ⟨hlo', hhi'⟩ := epochIndex_spec (Z := Z) hY ht0
  by_contra hne
  rcases Nat.lt_trichotomy (epochIndex Y Z t) i with hlt | heq | hgt
  · have h1 := hmono.monotone (Nat.succ_le_of_lt hlt)
    simp only [Nat.succ_eq_add_one] at h1; omega
  · exact hne heq
  · have h1 := hmono.monotone (Nat.succ_le_of_lt hgt)
    simp only [Nat.succ_eq_add_one] at h1; omega

/-- Slot-by-slot belief state $\Omega(t)$. -/
noncomputable def slotBelief (p q : ℝ) (S : ℕ → Fin 2) (Y Z : ℕ → ℕ) (t : ℕ) : ℝ :=
  let i := epochIndex Y Z t
  beliefAtAge p q (S (samplingTime Y Z i)) (t - samplingTime Y Z i)

theorem slotBelief_def (p q : ℝ) (S : ℕ → Fin 2) (Y Z : ℕ → ℕ) (t : ℕ) :
    slotBelief p q S Y Z t =
      beliefAtAge p q (S (samplingTime Y Z (epochIndex Y Z t)))
        (t - samplingTime Y Z (epochIndex Y Z t)) := by rfl

/-- Slot-by-slot Uncertainty of Information $U(t)$. -/
noncomputable def slotUoI (p q : ℝ) (S : ℕ → Fin 2) (Y Z : ℕ → ℕ) (t : ℕ) : ℝ :=
  let i := epochIndex Y Z t
  uoiAtAge p q (S (samplingTime Y Z i)) (t - samplingTime Y Z i)

theorem slotUoI_def (p q : ℝ) (S : ℕ → Fin 2) (Y Z : ℕ → ℕ) (t : ℕ) :
    slotUoI p q S Y Z t =
      uoiAtAge p q (S (samplingTime Y Z (epochIndex Y Z t)))
        (t - samplingTime Y Z (epochIndex Y Z t)) := by rfl

/-- Explicit piecewise formula for $\Omega(t)$ on $[R_i, R_{i+1})$. -/
theorem slotBelief_eq_beliefAtAge {p q : ℝ} (S : ℕ → Fin 2) {Y Z : ℕ → ℕ}
    (hY : ∀ i, 1 ≤ Y i) {i t : ℕ} (hlo : receptionTime Y Z i ≤ t)
    (hhi : t < receptionTime Y Z (i + 1)) :
    slotBelief p q S Y Z t = beliefAtAge p q (S (samplingTime Y Z i)) (t - samplingTime Y Z i) := by
  rw [slotBelief_def, epochIndex_eq_of_mem_Ico hY hlo hhi]

/-- Explicit piecewise formula for $U(t)$ on $[R_i, R_{i+1})$. -/
theorem slotUoI_eq_uoiAtAge {p q : ℝ} (S : ℕ → Fin 2) {Y Z : ℕ → ℕ}
    (hY : ∀ i, 1 ≤ Y i) {i t : ℕ} (hlo : receptionTime Y Z i ≤ t)
    (hhi : t < receptionTime Y Z (i + 1)) :
    slotUoI p q S Y Z t = uoiAtAge p q (S (samplingTime Y Z i)) (t - samplingTime Y Z i) := by
  rw [slotUoI_def, epochIndex_eq_of_mem_Ico hY hlo hhi]

/-- At every slot $t$, $U(t) = H(\Omega(t))$. -/
theorem slotUoI_eq_binaryEntropy_slotBelief (p q : ℝ) (S : ℕ → Fin 2) (Y Z : ℕ → ℕ) (t : ℕ) :
    slotUoI p q S Y Z t = binaryEntropy (slotBelief p q S Y Z t) :=
  uoiAtAge_eq_binaryEntropy_beliefAtAge p q _ _

/-- Cumulative UoI over the $i$-th inter-reception epoch $[R_i, R_{i+1})$ equals
`epochCumEntropy`. -/
theorem sum_slotUoI_Ico_eq_epochCumEntropy {p q : ℝ} (hpq : p + q ≠ 0) (S : ℕ → Fin 2)
    {Y Z : ℕ → ℕ} (hY : ∀ i, 1 ≤ Y i) (i : ℕ) :
    (∑ t ∈ Finset.Ico (receptionTime Y Z i) (receptionTime Y Z (i + 1)),
      slotUoI p q S Y Z t) =
      epochCumEntropy p q (beliefAtAge p q (S (samplingTime Y Z i)) (Y i))
        (Z i + Y (i + 1)) := by
  have hsub := receptionTime_succ_sub_receptionTime Y Z i
  rw [Finset.sum_Ico_eq_sum_range, hsub, epochCumEntropy_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hlo : receptionTime Y Z i ≤ receptionTime Y Z i + k := Nat.le_add_right _ _
  have hhi : receptionTime Y Z i + k < receptionTime Y Z (i + 1) := by omega
  rw [slotUoI_eq_binaryEntropy_slotBelief, slotBelief_eq_beliefAtAge S hY hlo hhi,
    receptionTime_def, show samplingTime Y Z i + Y i + k - samplingTime Y Z i = Y i + k by omega,
    beliefAtAge_add hpq]

private theorem tendsto_increment_div_of_tendsto_cesaro {L : ℕ → ℝ} {Lbar : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, L i) atTop (𝓝 Lbar)) :
    Tendsto (fun n : ℕ ↦ L n / (n : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hn_pos.ne']
  have hdiff := (hratio.mul (hL.comp (tendsto_add_atTop_nat 1))).sub hL
  rw [one_mul, sub_self] at hdiff; refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Function.comp_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  field_simp [hn_pos.ne', hn1_pos.ne']; ring

private theorem tendsto_renewal_sandwich {idx : ℕ → ℕ} (hidx_top : Tendsto idx atTop atTop)
    {S F L : ℕ → ℝ} {c0 bar : ℝ}
    (hF : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * F n) atTop (𝓝 bar))
    (hL_inc : Tendsto (fun n : ℕ ↦ L n / (n : ℝ)) atTop (𝓝 0))
    (hlo : ∀ᶠ T : ℕ in atTop, F (idx T) ≤ S T)
    (hhi : ∀ᶠ T : ℕ in atTop, S T ≤ c0 + F (idx T) + L (idx T)) :
    Tendsto (fun T : ℕ ↦ S T / (idx T : ℝ)) atTop (𝓝 bar) := by
  have h1 : Tendsto (fun T : ℕ ↦ (1 / (idx T : ℝ)) * F (idx T)) atTop (𝓝 bar) :=
    hF.comp hidx_top
  have h2 : Tendsto (fun T : ℕ ↦ c0 / (idx T : ℝ) +
      ((1 / (idx T : ℝ)) * F (idx T)) + L (idx T) / (idx T : ℝ)) atTop (𝓝 bar) := by
    have h0 : Tendsto (fun T : ℕ ↦ c0 / (idx T : ℝ)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := c0)).div_atTop tendsto_natCast_atTop_atTop).comp hidx_top
    simpa using (h0.add h1).add (hL_inc.comp hidx_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [hlo, hidx_top.eventually_ge_atTop (1 : ℕ)] with T hT hn
    have hn_pos : (0 : ℝ) < (idx T : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [one_div, inv_mul_eq_div]; exact div_le_div_of_nonneg_right hT hn_pos.le
  · filter_upwards [hhi, hidx_top.eventually_ge_atTop (1 : ℕ)] with T hT hn
    have hn_pos : (0 : ℝ) < (idx T : ℝ) := Nat.cast_pos.mpr (by omega)
    calc S T / (idx T : ℝ)
        ≤ (c0 + F (idx T) + L (idx T)) / (idx T : ℝ) := div_le_div_of_nonneg_right hT hn_pos.le
      _ = c0 / (idx T : ℝ) + ((1 / (idx T : ℝ)) * F (idx T)) + L (idx T) / (idx T : ℝ) := by ring

/-- Deterministic slot-by-slot Cesàro renewal-reward convergence. -/
theorem tendsto_slotAvg_of_epochAvg {u : ℕ → ℝ} (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1)
    {R : ℕ → ℕ} (hR : ∀ i, R i < R (i + 1)) {Lbar Cbar : ℝ} (hLbar : 0 < Lbar)
    (hL : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ((R (i + 1) - R i : ℕ) : ℝ)) atTop (𝓝 Lbar))
    (hC : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ∑ t ∈ Finset.Ico (R i) (R (i + 1)), u t) atTop (𝓝 Cbar)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, u t) atTop (𝓝 (Cbar / Lbar)) := by
  have hR_mono : StrictMono R := strictMono_nat_of_lt_succ hR
  have hR_ge : ∀ n : ℕ, R 0 + n ≤ R n := fun n ↦ by
    induction n with | zero => simp | succ n ih => have := hR n; omega
  let idx : ℕ → ℕ := fun T ↦ by
    classical exact if h : ∃ n : ℕ, T < R (n + 1) then Nat.find h else 0
  have hidx_spec : ∀ T : ℕ, R 0 ≤ T → R (idx T) ≤ T ∧ T < R (idx T + 1) := fun T hT0 ↦ by
    classical
    have hex : ∃ n : ℕ, T < R (n + 1) := ⟨T, by have := hR_ge (T + 1); omega⟩
    simp only [idx, hex, ↓reduceDIte]; refine ⟨?_, Nat.find_spec hex⟩
    cases h : Nat.find hex with
    | zero => exact hT0
    | succ m => exact Nat.not_lt.mp (Nat.find_min hex (m := m) (by omega))
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]; refine fun N ↦ ⟨R (N + 1), fun T hT ↦ ?_⟩
    have hT0 : R 0 ≤ T := (hR_mono.monotone (Nat.zero_le (N + 1))).trans hT
    have hlt := hR_mono.lt_iff_lt.mp (lt_of_le_of_lt hT (hidx_spec T hT0).2); omega
  set L : ℕ → ℝ := fun i ↦ ((R (i + 1) - R i : ℕ) : ℝ)
  set C : ℕ → ℝ := fun i ↦ ∑ t ∈ Finset.Ico (R i) (R (i + 1)), u t
  have hsumL : ∀ n : ℕ, ∑ i ∈ Finset.range n, L i = ((R n - R 0 : ℕ) : ℝ) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h0n := hR_mono.monotone (Nat.zero_le n); have hnn1 := (hR n).le
      dsimp only [L]; exact_mod_cast (show R n - R 0 + (R (n + 1) - R n) = R (n + 1) - R 0 by omega)
  have hsumC : ∀ n : ℕ, ∑ i ∈ Finset.range n, C i = ∑ t ∈ Finset.Ico (R 0) (R n), u t := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ico_consecutive u (hR_mono.monotone (Nat.zero_le n)) (hR n).le
  have hnum := tendsto_renewal_sandwich hidx_top
    (S := fun T ↦ ∑ t ∈ Finset.range T, u t) (F := fun n ↦ ∑ i ∈ Finset.range n, C i)
    (L := L) (c0 := (R 0 : ℝ)) hC (tendsto_increment_div_of_tendsto_cesaro hL)
    (by
      filter_upwards [eventually_ge_atTop (R 0 + 1)] with T hT
      obtain ⟨hlo, _⟩ := hidx_spec T (by omega)
      have h0n : R 0 ≤ R (idx T) := hR_mono.monotone (Nat.zero_le _); rw [hsumC]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun t _ _ ↦ hu0 t)
      rw [Finset.mem_Ico] at ht; rw [Finset.mem_range]; omega)
    (by
      filter_upwards [eventually_ge_atTop (R 0 + 1)] with T hT
      obtain ⟨hlo, hhi⟩ := hidx_spec T (by omega)
      have h0n : R 0 ≤ R (idx T) := hR_mono.monotone (Nat.zero_le _); rw [hsumC]
      have hs1 := Finset.sum_range_add_sum_Ico u hlo
      have hs2 := Finset.sum_range_add_sum_Ico u h0n
      have hb1 : ∑ t ∈ Finset.range (R 0), u t ≤ (R 0 : ℝ) :=
        (Finset.sum_le_sum fun t _ ↦ hu1 t).trans (by simp)
      have hb2 : ∑ t ∈ Finset.Ico (R (idx T)) T, u t ≤ L (idx T) :=
        (Finset.sum_le_sum fun t _ ↦ hu1 t).trans
          (by simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, L]
              exact Nat.cast_le.mpr (by omega))
      calc ∑ t ∈ Finset.range T, u t
          = ∑ t ∈ Finset.range (R (idx T)), u t + ∑ t ∈ Finset.Ico (R (idx T)) T, u t := hs1.symm
        _ = ∑ t ∈ Finset.range (R 0), u t + ∑ t ∈ Finset.Ico (R 0) (R (idx T)), u t +
              ∑ t ∈ Finset.Ico (R (idx T)) T, u t := by rw [← hs2]
        _ ≤ (R 0 : ℝ) + ∑ t ∈ Finset.Ico (R 0) (R (idx T)), u t + L (idx T) := by linarith)
  have hden := tendsto_renewal_sandwich hidx_top
    (S := fun T : ℕ ↦ (T : ℝ)) (F := fun n ↦ ∑ i ∈ Finset.range n, L i)
    (L := L) (c0 := (R 0 : ℝ)) hL (tendsto_increment_div_of_tendsto_cesaro hL)
    (by
      filter_upwards [eventually_ge_atTop (R 0 + 1)] with T hT
      obtain ⟨hlo, _⟩ := hidx_spec T (by omega)
      have h0n : R 0 ≤ R (idx T) := hR_mono.monotone (Nat.zero_le _)
      rw [hsumL]; exact Nat.cast_le.mpr (by omega))
    (by
      filter_upwards [eventually_ge_atTop (R 0 + 1)] with T hT
      obtain ⟨hlo, hhi⟩ := hidx_spec T (by omega)
      have h0n : R 0 ≤ R (idx T) := hR_mono.monotone (Nat.zero_le _)
      rw [hsumL]; dsimp only [L]
      exact_mod_cast (show T ≤ R 0 + (R (idx T) - R 0) + (R (idx T + 1) - R (idx T)) by omega))
  refine (hnum.div hden hLbar.ne').congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ), hidx_top.eventually_ge_atTop (1 : ℕ)] with T hT hn
  have hn_pos : (0 : ℝ) < (idx T : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp only [Pi.div_apply]; rw [one_div, inv_mul_eq_div, div_div_div_cancel_right₀ hn_pos.ne']

/-- Expectation-level slot-by-slot Cesàro renewal-reward convergence via dominated convergence on
a probability space. -/
theorem tendsto_expectedSlotAvg_of_bounded {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {u : ℕ → Ω → ℝ} (hu_meas : ∀ t : ℕ, Measurable (u t))
    (hu0 : ∀ t ω, 0 ≤ u t ω) (hu1 : ∀ t ω, u t ω ≤ 1)
    {R : ℕ → Ω → ℕ} (hR : ∀ i ω, R i ω < R (i + 1) ω) {Lbar Cbar : ℝ} (hLbar : 0 < Lbar)
    (hL : ∀ᵐ ω ∂ℙ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ((R (i + 1) ω - R i ω : ℕ) : ℝ)) atTop (𝓝 Lbar))
    (hC : ∀ᵐ ω ∂ℙ, Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
      ∑ t ∈ Finset.Ico (R i ω) (R (i + 1) ω), u t ω) atTop (𝓝 Cbar)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∫ ω, ∑ t ∈ Finset.range T, u t ω ∂ℙ)
      atTop (𝓝 (Cbar / Lbar)) := by
  let F : ℕ → Ω → ℝ := fun T ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, u t ω
  have hmeas : ∀ T : ℕ, AEStronglyMeasurable (F T) ℙ := fun T ↦
    ((Finset.measurable_sum _ fun t _ ↦ hu_meas t).const_mul _).aestronglyMeasurable
  have hbound : ∀ T : ℕ, ∀ᵐ ω ∂ℙ, ‖F T ω‖ ≤ (1 : ℝ) := fun T ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp
      · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        have hs0 : 0 ≤ ∑ t ∈ Finset.range T, u t ω := Finset.sum_nonneg fun t _ ↦ hu0 t ω
        have hs1 : ∑ t ∈ Finset.range T, u t ω ≤ (T : ℝ) :=
          (Finset.sum_le_sum fun t _ ↦ hu1 t ω).trans (by simp)
        rw [abs_of_nonneg (one_div_nonneg.mpr hT_pos.le), abs_of_nonneg hs0, one_div,
          inv_mul_le_iff₀ hT_pos]; linarith
  have hae : ∀ᵐ ω ∂ℙ, Tendsto (fun T : ℕ ↦ F T ω) atTop (𝓝 (Cbar / Lbar)) := by
    filter_upwards [hL, hC] with ω hLω hCω
    exact tendsto_slotAvg_of_epochAvg (fun t ↦ hu0 t ω) (fun t ↦ hu1 t ω)
      (fun i ↦ hR i ω) hLbar hLω hCω
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ (1 : ℝ))
    hmeas (integrable_const (1 : ℝ)) hbound hae
  rw [show (∫ _ : Ω, (Cbar / Lbar) ∂ℙ) = Cbar / Lbar by simp] at hdct
  refine hdct.congr fun T ↦ ?_; dsimp only [F]; rw [MeasureTheory.integral_const_mul]

end Papers.arxiv_2405_02924
