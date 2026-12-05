module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harley Wiltzer, Marc G. Bellemare, David
   Meger, Patrick Shafto, Yash Jhaveri, "Action Gaps and Advantages in Continuous-Time
   Distributional Reinforcement Learning", arXiv:2410.11022 (v1),
   https://arxiv.org/abs/2410.11022. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import Papers.arxiv_2410_11022.DistributionalSuperiority
public import Papers.arxiv_2410_11022.GaussianReturnLaw
public import Papers.arxiv_2410_11022.ItoSDESolution
public import Papers.arxiv_2410_11022.Setting
public import Papers.arxiv_2410_11022.WitnessActionGap

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Analytical Benchmark, Algorithms, and Option-Trading Setup

This module formalizes the analytical two-action continuous-time benchmark (Section 5.1) and the
algorithmic and experimental definitions (Appendices C–D) of Wiltzer, Bellemare, Meger, Shafto,
and Jhaveri, *Action Gaps and Advantages in Continuous-Time Distributional Reinforcement Learning*
(`arXiv:2410.11022v1`), under standard Lean axioms:

1. **Analytical benchmark (`sec51MDP`)**: the two-action `1`-dimensional MDP with horizon `10`,
   undiscounted return (`γ = 1`), constant drift `10` and diffusion `1` under action `1`, zero
   drift/diffusion under action `0`, running reward `r(t, x) = x 0`, and zero terminal reward;
   strong Wiener-space solutions `sec51PolicyProcess` and `sec51ActionProcess`; exact Gaussian
   return laws and rescaled superiority distributions at `(t, x) = (0, 0)` for `0 ≤ h ≤ 10`;
   exact `q = 0`, `q = 1`, and `q = 1 / 2` vanishing-`h` limits; and the exact rescaled advantage
   `100 - 5 * h` (`experiments.tex:34`).
2. **Exploration policies, quantile Huber regression, and DSUP/DAU+DSUP objectives**:
   `epsilonGreedyExplore`, Ornstein–Uhlenbeck action-noise kernel `ouNoiseKernel` and `ouExplore`,
   `quantileHuberTerm`, `quantileHuberLoss`, `dsupQuantileLoss`, and `dauDsupAdvantageError`
   together with nonnegativity theorems (`pseudocode.tex:17-31, 93, 159-169`).
3. **Option-trading terminal payoff and hyperparameters**: `optionTradingTerminalReward`, its
   `1`-Lipschitzness and nonnegativity, and `OptionTradingHyperparams` capturing Table 1
   (`experiment-details.tex:6, 17-42`).

## Main declarations

* `Papers.«arxiv-2410.11022».sec51MDP`, `Papers.«arxiv-2410.11022».isFiniteHorizonMDP_sec51MDP`,
  `Papers.«arxiv-2410.11022».isActionItoRegular_sec51MDP`,
  `Papers.«arxiv-2410.11022».isAveragedItoRegular_sec51MDP_alwaysZeroPolicy`,
  `Papers.«arxiv-2410.11022».sec51PolicyProcess`, `Papers.«arxiv-2410.11022».sec51ActionProcess`.
* `Papers.«arxiv-2410.11022».sec51ReturnDist_zero_zero`,
  `Papers.«arxiv-2410.11022».sec51ActionReturnDist_zero_zero_zero`,
  `Papers.«arxiv-2410.11022».sec51ActionReturnDist_zero_zero_one`,
  `Papers.«arxiv-2410.11022».sec51_rescaledSuperiorityDist_one`,
  `Papers.«arxiv-2410.11022».sec51_rescaledSuperiorityDist_q_zero`,
  `Papers.«arxiv-2410.11022».sec51_rescaledSuperiorityDist_q_one`,
  `Papers.«arxiv-2410.11022».sec51_rescaledSuperiorityDist_q_half`,
  `Papers.«arxiv-2410.11022».sec51_rescaledAdvantage_one`,
  `Papers.«arxiv-2410.11022».sec51_rescaledAdvantage_ne_hundred`,
  `Papers.«arxiv-2410.11022».tendsto_sec51_rescaledAdvantage_one`,
  `Papers.«arxiv-2410.11022».sec51_integral_advantageShiftedSuperiorityDist`.
* `Papers.«arxiv-2410.11022».epsilonGreedyExplore`, `Papers.«arxiv-2410.11022».ouNoiseKernel`,
  `Papers.«arxiv-2410.11022».ouExplore`, `Papers.«arxiv-2410.11022».quantileHuberTerm`,
  `Papers.«arxiv-2410.11022».quantileHuberLoss`, `Papers.«arxiv-2410.11022».dsupQuantileLoss`,
  `Papers.«arxiv-2410.11022».dauDsupAdvantageError`.
* `Papers.«arxiv-2410.11022».optionTradingTerminalReward`,
  `Papers.«arxiv-2410.11022».OptionTradingHyperparams`,
  `Papers.«arxiv-2410.11022».optionTradingHyperparams`.

## Source correspondence

* `sections/experiments.tex` (Section 5.1, lines 5–35).
* `sections/appendix/pseudocode.tex` (Equations `(17)`–`(24)` and
  `(30)`, Algorithms 1 and 3, lines 17–31, 91–93, 159–169).
* `sections/appendix/experiment-details.tex` (Option-trading payoff
  and Table 1 `\label{table:hparams}`, lines 6 and 17–42).

## Formalization notes

In `arXiv:2410.11022v1` (`sections/experiments.tex:34`), the discussion of the Section 5.1
benchmark states that the `DAU+DSUP(1/2)` mean estimates oscillate rather than uniformly equaling
`100`. Under the exact benchmark dynamics (horizon `10`, drift `10` for time `h ∈ (0, 10]` under
action `1`, and `0` thereafter), the true expected return at `(t, x) = (0, 0)` is
`Q_h^π(0, 0, 1) = 100 * h - 5 * h ^ 2` while `V^π(0, 0) = 0`, so the exact rescaled advantage is
`A_h^π(0, 0, 1) = 100 - 5 * h` (`sec51_rescaledAdvantage_one`). Thus the exact mean of
`advantageShiftedSuperiorityDist` equals `100 - 5 * h ≠ 100` for all `h ∈ (0, 10]`
(`sec51_rescaledAdvantage_ne_hundred`, `sec51_integral_advantageShiftedSuperiorityDist`) and
converges to `100` only in the `h ↓ 0` limit (`tendsto_sec51_rescaledAdvantage_one`). Also note
that action-level linear-growth regularity for `sec51MDP` holds sharply with constant `11`
(`‖b(t, x, 1)‖ + ‖σ(t, x, 1)‖ = 10 + 1 = 11`, `isActionItoRegular_sec51MDP`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology Matrix
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_11022

/-! ### 1. Analytical Two-Action Benchmark (`sec51MDP`) -/

section AnalyticalBenchmark

/-- Two-action `1`-dimensional continuous-time MDP from the analytical benchmark: horizon `10`,
discount `1`, drift `10` and diffusion `1` under action `1` (and `0` under action `0`), running
reward `x 0`, and zero terminal reward. -/
def sec51MDP : ContinuousTimeMDP 1 (Fin 2) where
  horizon := 10
  discount := 1
  drift := fun _ _ a ↦ if a = 0 then 0 else EuclideanSpace.single 0 10
  diffusion := fun _ _ a ↦ if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ)
  reward := fun _ x ↦ x 0
  terminalReward := fun _ ↦ 0

/-- Definitional expansion of `sec51MDP`. -/
theorem sec51MDP_def :
    sec51MDP =
      { horizon := 10, discount := 1,
        drift := fun _ _ a ↦ if a = 0 then 0 else EuclideanSpace.single 0 10,
        diffusion := fun _ _ a ↦ if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ),
        reward := fun _ x ↦ x 0, terminalReward := fun _ ↦ 0 } := by rfl

/-- Horizon of `sec51MDP` is `10`. -/
@[simp, grind =] theorem sec51MDP_horizon : sec51MDP.horizon = 10 := by rfl

/-- Discount factor of `sec51MDP` is `1`. -/
@[simp, grind =] theorem sec51MDP_discount : sec51MDP.discount = 1 := by rfl

/-- Drift of `sec51MDP` at `(s, y, a)`. -/
@[simp, grind =] theorem sec51MDP_drift (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    sec51MDP.drift s y a = if a = 0 then 0 else EuclideanSpace.single 0 10 := by rfl

/-- Diffusion matrix of `sec51MDP` at `(s, y, a)`. -/
@[simp, grind =] theorem sec51MDP_diffusion (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    sec51MDP.diffusion s y a = if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl

/-- Running reward of `sec51MDP` at `(s, y)`. -/
@[simp, grind =] theorem sec51MDP_reward (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    sec51MDP.reward s y = y 0 := by rfl

/-- Terminal reward of `sec51MDP` is `0`. -/
@[simp, grind =] theorem sec51MDP_terminalReward (y : EuclideanSpace ℝ (Fin 1)) :
    sec51MDP.terminalReward y = 0 := by rfl

/-- `sec51MDP` is a valid finite-horizon MDP (`0 < 10`, `0 < 1 ≤ 1`). -/
theorem isFiniteHorizonMDP_sec51MDP : IsFiniteHorizonMDP sec51MDP := by
  norm_num [isFiniteHorizonMDP_iff]

/-- `sec51MDP` satisfies `IsActionItoRegular` with constant `11` (`‖b‖ + ‖σ‖ ≤ 10 + 1 = 11`). -/
theorem isActionItoRegular_sec51MDP :
    IsActionItoRegular sec51MDP.drift sec51MDP.diffusion 11 := by
  refine isActionItoRegular_iff.mpr ⟨by norm_num, fun t x a ↦ ?_, fun t x y a ↦ ?_⟩
  · simp only [sec51MDP_drift, sec51MDP_diffusion]
    have hsum : ‖if a = 0 then 0 else EuclideanSpace.single (0 : Fin 1) (10 : ℝ)‖ +
        ‖if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 11 := by
      split_ifs
      · simp
      · have hb : ‖EuclideanSpace.single (0 : Fin 1) (10 : ℝ)‖ = 10 := by
          rw [EuclideanSpace.single, PiLp.norm_single]; norm_num
        have hσ : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
        linarith
    exact hsum.trans (le_mul_of_one_le_right (by norm_num) (by linarith [norm_nonneg x]))
  · simp

private lemma actionDiffCov_sec51MDP (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    actionDiffCov sec51MDP.diffusion s y a =
      if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [actionDiffCov_def, sec51MDP_diffusion]; split_ifs <;> simp

private lemma sqrt_actionDiffCov_sec51MDP (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    CFC.sqrt (actionDiffCov sec51MDP.diffusion s y a) =
      if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [actionDiffCov_sec51MDP]; split_ifs
  · exact CFC.sqrt_zero
  · exact CFC.sqrt_one

/-- Policy-averaged drift of `sec51MDP` under `alwaysZeroPolicy` is `0`. -/
@[simp] theorem avgDrift_sec51MDP_alwaysZeroPolicy (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDrift sec51MDP.drift alwaysZeroPolicy s y = 0 := by
  rw [alwaysZeroPolicy_def, avgDrift_dirac, sec51MDP_drift]; simp

/-- Policy-averaged diffusion covariance of `sec51MDP` under `alwaysZeroPolicy` is `0`. -/
@[simp] theorem avgDiffCov_sec51MDP_alwaysZeroPolicy (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffCov sec51MDP.diffusion alwaysZeroPolicy s y = 0 := by
  rw [alwaysZeroPolicy_def, avgDiffCov_dirac, actionDiffCov_sec51MDP]; simp

/-- Policy-averaged diffusion matrix of `sec51MDP` under `alwaysZeroPolicy` is `0`. -/
@[simp] theorem avgDiffusion_sec51MDP_alwaysZeroPolicy (s : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffusion sec51MDP.diffusion alwaysZeroPolicy s y = 0 := by
  rw [avgDiffusion_def, avgDiffCov_sec51MDP_alwaysZeroPolicy]; exact CFC.sqrt_zero

/-- `sec51MDP` and `alwaysZeroPolicy` satisfy `IsAveragedItoRegular 1`. -/
theorem isAveragedItoRegular_sec51MDP_alwaysZeroPolicy :
    IsAveragedItoRegular sec51MDP.drift sec51MDP.diffusion alwaysZeroPolicy 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun t x y ↦ ?_⟩
  simp [norm_nonneg]

/-- On `[t, t + h)`, policy-averaged drift under `persistentMod` is
`if a = 0 then 0 else EuclideanSpace.single 0 10`. -/
theorem avgDrift_sec51MDP_persistentMod_of_mem_Ico {h : ℝ} (a : Fin 2) {t s : ℝ}
    (hs : s ∈ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDrift sec51MDP.drift (persistentMod alwaysZeroPolicy h a t) s y =
      if a = 0 then 0 else EuclideanSpace.single 0 10 := by
  rw [avgDrift_persistentMod_of_mem_Ico _ _ a hs y, sec51MDP_drift]

/-- Outside `[t, t + h)`, policy-averaged drift under `persistentMod` vanishes. -/
theorem avgDrift_sec51MDP_persistentMod_of_notMem_Ico {h : ℝ} (a : Fin 2) {t s : ℝ}
    (hs : s ∉ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDrift sec51MDP.drift (persistentMod alwaysZeroPolicy h a t) s y = 0 := by
  rw [avgDrift_persistentMod_of_notMem_Ico _ _ a hs y, avgDrift_sec51MDP_alwaysZeroPolicy]

/-- On `[t, t + h)`, policy-averaged diffusion under `persistentMod` is `if a = 0 then 0 else 1`. -/
theorem avgDiffusion_sec51MDP_persistentMod_of_mem_Ico {h : ℝ} (a : Fin 2) {t s : ℝ}
    (hs : s ∈ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffusion sec51MDP.diffusion (persistentMod alwaysZeroPolicy h a t) s y =
      if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [avgDiffusion_persistentMod_of_mem_Ico _ _ a hs y, sqrt_actionDiffCov_sec51MDP]

/-- Outside `[t, t + h)`, policy-averaged diffusion under `persistentMod` vanishes. -/
theorem avgDiffusion_sec51MDP_persistentMod_of_notMem_Ico {h : ℝ} (a : Fin 2) {t s : ℝ}
    (hs : s ∉ Set.Ico t (t + h)) (y : EuclideanSpace ℝ (Fin 1)) :
    avgDiffusion sec51MDP.diffusion (persistentMod alwaysZeroPolicy h a t) s y = 0 := by
  rw [avgDiffusion_persistentMod_of_notMem_Ico _ _ a hs y,
    avgDiffusion_sec51MDP_alwaysZeroPolicy]

/-- Every `(h, a)`-persistent modification of `alwaysZeroPolicy` on `sec51MDP` is
`IsAveragedItoRegular 1`. -/
theorem isAveragedItoRegular_sec51MDP_persistentMod (h : ℝ) (a : Fin 2) (t : ℝ) :
    IsAveragedItoRegular sec51MDP.drift sec51MDP.diffusion
      (persistentMod alwaysZeroPolicy h a t) 1 := by
  refine isAveragedItoRegular_iff.mpr ⟨zero_lt_one, fun s x y ↦ ?_⟩
  by_cases hs : s ∈ Set.Ico t (t + h)
  · simp [avgDrift_sec51MDP_persistentMod_of_mem_Ico a hs,
      avgDiffusion_sec51MDP_persistentMod_of_mem_Ico a hs, norm_nonneg]
  · simp [avgDrift_sec51MDP_persistentMod_of_notMem_Ico a hs,
      avgDiffusion_sec51MDP_persistentMod_of_notMem_Ico a hs, norm_nonneg]

/-- Canonical policy-induced strong SDE solution path for `sec51MDP` under `alwaysZeroPolicy`. -/
def sec51PolicyProcess (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  constCoeffWienerProcess t x 0 0

/-- Definitional expansion of `sec51PolicyProcess`. -/
theorem sec51PolicyProcess_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    sec51PolicyProcess t x = constCoeffWienerProcess t x 0 0 := by rfl

/-- Pointwise evaluation of `sec51PolicyProcess`. -/
@[simp, grind =] theorem sec51PolicyProcess_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    sec51PolicyProcess t x s ω = constCoeffWienerProcess t x 0 0 s ω := by rfl

/-- Under `alwaysZeroPolicy`, `sec51PolicyProcess` remains fixed at `x`. -/
theorem sec51PolicyProcess_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ)
    (ω : MultiWienerSpace (Fin 1)) : sec51PolicyProcess t x s ω = x := by
  rw [sec51PolicyProcess_apply, constCoeffWienerProcess_apply]; ext i; simp

/-- `sec51PolicyProcess t x` is a strong Itô SDE solution for `sec51MDP` under `alwaysZeroPolicy`.
-/
theorem isStrongItoSDESolution_sec51PolicyProcess {t : ℝ} (ht : 0 ≤ t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift sec51MDP.drift alwaysZeroPolicy)
      (avgDiffusion sec51MDP.diffusion alwaysZeroPolicy)
      (sec51PolicyProcess t x) :=
  isStrongItoSDESolution_constCoeffWienerProcess ht x 0 0
    (fun u _ y ↦ avgDrift_sec51MDP_alwaysZeroPolicy u y)
    (fun u _ y ↦ avgDiffusion_sec51MDP_alwaysZeroPolicy u y)

/-- Canonical `(h, a)`-persistent strong SDE solution path for `sec51MDP` under
`persistentMod alwaysZeroPolicy h a t` on `MultiWienerSpace (Fin 1)`. -/
def sec51ActionProcess (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    ℝ → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  piecewiseConstWienerProcess t h x
    (if a = 0 then 0 else EuclideanSpace.single 0 10) (if a = 0 then 0 else 1) 0 0

/-- Definitional expansion of `sec51ActionProcess`. -/
theorem sec51ActionProcess_def (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    sec51ActionProcess t h x a =
      piecewiseConstWienerProcess t h x
        (if a = 0 then 0 else EuclideanSpace.single 0 10) (if a = 0 then 0 else 1) 0 0 := by rfl

/-- Pointwise evaluation of `sec51ActionProcess`. -/
@[simp, grind =] theorem sec51ActionProcess_apply (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1))
    (a : Fin 2) (s : ℝ) (ω : MultiWienerSpace (Fin 1)) :
    sec51ActionProcess t h x a s ω =
      piecewiseConstWienerProcess t h x
        (if a = 0 then 0 else EuclideanSpace.single 0 10) (if a = 0 then 0 else 1)
        0 0 s ω := by rfl

/-- At action `a = 0`, `sec51ActionProcess` stays fixed at `x`. -/
theorem sec51ActionProcess_zero_eq (t h : ℝ) (x : EuclideanSpace ℝ (Fin 1)) (s : ℝ)
    (ω : MultiWienerSpace (Fin 1)) : sec51ActionProcess t h x 0 s ω = x := by
  rw [sec51ActionProcess_apply, piecewiseConstWienerProcess_apply]; ext i; simp

/-- At action `a = 1`, on `[t, t + h]`, `sec51ActionProcess` equals
`x 0 + 10 * (s - t) + (W_s - W_t)`. -/
theorem sec51ActionProcess_one_mem_Icc {t h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1))
    {s : ℝ} (hs : s ∈ Set.Icc t (t + h)) (ω : MultiWienerSpace (Fin 1)) :
    sec51ActionProcess t h x 1 s ω 0 = x 0 + 10 * (s - t) +
      (multiWienerCoord (0 : Fin 1) s.toNNReal ω -
        multiWienerCoord (0 : Fin 1) t.toNNReal ω) := by
  rw [sec51ActionProcess_apply, piecewiseConstWienerProcess_mem_Icc hh x _ _ 0 0 hs ω]
  simp [EuclideanSpace.single, mul_comm]

/-- At action `a = 1`, on `[t + h, ∞)`, `sec51ActionProcess` freezes at
`x 0 + 10 * h + (W_{t+h} - W_t)`. -/
theorem sec51ActionProcess_one_of_add_le {t h : ℝ} (hh : 0 ≤ h) (x : EuclideanSpace ℝ (Fin 1))
    {s : ℝ} (hs : t + h ≤ s) (ω : MultiWienerSpace (Fin 1)) :
    sec51ActionProcess t h x 1 s ω 0 = x 0 + 10 * h +
      (multiWienerCoord (0 : Fin 1) (t + h).toNNReal ω -
        multiWienerCoord (0 : Fin 1) t.toNNReal ω) := by
  rw [sec51ActionProcess_apply, piecewiseConstWienerProcess_of_add_le hh x _ _ 0 0 hs ω]
  simp [EuclideanSpace.single, mul_comm]

/-- `sec51ActionProcess t h x a` is a strong Itô SDE solution for `sec51MDP` under
`persistentMod alwaysZeroPolicy h a t`. -/
theorem isStrongItoSDESolution_sec51ActionProcess {t h : ℝ} (ht : 0 ≤ t) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 1)) (a : Fin 2) :
    IsStrongItoSDESolution (isFilteredIndepPreBrownian_multiWienerCoord (Fin 1)) t x
      (avgDrift sec51MDP.drift (persistentMod alwaysZeroPolicy h a t))
      (avgDiffusion sec51MDP.diffusion (persistentMod alwaysZeroPolicy h a t))
      (sec51ActionProcess t h x a) := by
  refine isStrongItoSDESolution_piecewiseConstWienerProcess ht hh x
    (if a = 0 then 0 else EuclideanSpace.single 0 10)
    (if a = 0 then 0 else (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
    (fun u hu y ↦ avgDrift_sec51MDP_persistentMod_of_mem_Ico a ⟨hu.1.le, hu.2⟩ y)
    (fun u hu y ↦ avgDiffusion_sec51MDP_persistentMod_of_mem_Ico a ⟨hu.1.le, hu.2⟩ y)
    (fun u hu y ↦ avgDrift_sec51MDP_persistentMod_of_notMem_Ico a
      (fun hm ↦ hu.not_ge hm.2.le) y)
    (fun u hu y ↦ avgDiffusion_sec51MDP_persistentMod_of_notMem_Ico a
      (fun hm ↦ hu.not_ge hm.2.le) y)
    fun _ ↦ by
      rw [show avgDiffusion sec51MDP.diffusion
          (persistentMod alwaysZeroPolicy h a t) (t + h) = fun _ ↦ 0 from funext fun y ↦
        avgDiffusion_sec51MDP_persistentMod_of_notMem_Ico a (fun hm ↦ lt_irrefl _ hm.2) y]
      exact measurable_const

/-! ### 2. Exact Return Laws, Superiority Regimes, and Rescaled Advantage at `(0, 0)` -/

private lemma continuous_sec51ActionProcess_one_zero_zero (h : ℝ)
    (ω : MultiWienerSpace (Fin 1)) :
    Continuous (fun s : ℝ ↦ sec51ActionProcess 0 h 0 1 s ω 0) := by
  have heq : (fun s : ℝ ↦ sec51ActionProcess 0 h 0 1 s ω 0) = fun s : ℝ ↦
      10 * min (max s 0) (max h 0) +
        (multiWienerCoord 0 (min (max s 0) (max h 0)).toNNReal ω -
          multiWienerCoord 0 0 ω) := by
    ext s
    simp [sec51ActionProcess_apply, piecewiseConstWienerProcess_apply,
      EuclideanSpace.single, mul_comm]
  rw [heq]
  exact (continuous_const.mul ((continuous_id.max continuous_const).min continuous_const)).add
    (((continuous_multiWienerCoord 0 ω).comp (continuous_real_toNNReal.comp
      ((continuous_id.max continuous_const).min continuous_const))).sub continuous_const)

/-- Under `alwaysZeroPolicy`, the trajectory return of `sec51MDP` from `(0, 0)` is identically `0`.
-/
theorem trajectoryReturn_sec51PolicyProcess_zero_zero (ω : MultiWienerSpace (Fin 1)) :
    trajectoryReturn sec51MDP (sec51PolicyProcess 0 0) 0 ω = 0 := by
  simp [trajectoryReturn_def]

/-- Under action `0`, the trajectory return of `sec51MDP` from `(0, 0)` is identically `0`. -/
theorem trajectoryReturn_sec51ActionProcess_zero_zero_zero (h : ℝ)
    (ω : MultiWienerSpace (Fin 1)) :
    trajectoryReturn sec51MDP (sec51ActionProcess 0 h 0 0) 0 ω = 0 := by
  simp [trajectoryReturn_def]

/-- Under action `1` at `(0, 0)` for `0 ≤ h ≤ 10`, the trajectory return decomposes as
`(100 * h - 5 * h ^ 2) + singlePhaseBrownianFunctional 1 1 (10 - h) 0 h ω`. -/
theorem trajectoryReturn_sec51ActionProcess_zero_zero_one {h : ℝ} (hh : 0 ≤ h) (hh10 : h ≤ 10)
    (ω : MultiWienerSpace (Fin 1)) :
    trajectoryReturn sec51MDP (sec51ActionProcess 0 h 0 1) 0 ω =
      (100 * h - 5 * h ^ 2) + singlePhaseBrownianFunctional 1 1 (10 - h) 0 h ω := by
  have hf_int : ∀ a b : ℝ, IntervalIntegrable
      (fun s : ℝ ↦ sec51ActionProcess 0 h 0 1 s ω 0) volume a b :=
    fun a b ↦ (continuous_sec51ActionProcess_one_zero_zero h ω).intervalIntegrable a b
  have hW_int : IntervalIntegrable (fun s : ℝ ↦
      multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord (0 : Fin 1) 0 ω)
      volume 0 h :=
    (((continuous_multiWienerCoord 0 ω).comp continuous_real_toNNReal).sub
      continuous_const).intervalIntegrable 0 h
  have h10_int : IntervalIntegrable (fun s : ℝ ↦ 10 * s) volume 0 h :=
    (Continuous.intervalIntegrable (by fun_prop) 0 h)
  have hI₁ : (∫ s in (0 : ℝ)..h, sec51ActionProcess 0 h 0 1 s ω 0) = 5 * h ^ 2 +
      ∫ u in (0 : ℝ)..h, (1 : ℝ) ^ u *
        (multiWienerCoord (0 : Fin 1) (0 + u).toNNReal ω -
          multiWienerCoord (0 : Fin 1) 0 ω) := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ 10 * s +
        (multiWienerCoord (0 : Fin 1) s.toNNReal ω - multiWienerCoord (0 : Fin 1) 0 ω))
      fun s hs ↦ by
        rw [uIcc_of_le hh] at hs
        have hs0 : s ∈ Set.Icc (0 : ℝ) (0 + h) := ⟨hs.1, by linarith [hs.2]⟩
        simpa using sec51ActionProcess_one_mem_Icc hh 0 hs0 ω,
      intervalIntegral.integral_add h10_int hW_int,
      intervalIntegral.integral_const_mul, integral_id]
    simp only [zero_add, Real.one_rpow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero]
    ring
  have hI₂ : (∫ s in h..10, sec51ActionProcess 0 h 0 1 s ω 0) = (100 * h - 10 * h ^ 2) +
      (10 - h) * (multiWienerCoord (0 : Fin 1) h.toNNReal ω -
        multiWienerCoord (0 : Fin 1) 0 ω) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 10 * h +
        (multiWienerCoord (0 : Fin 1) h.toNNReal ω - multiWienerCoord (0 : Fin 1) 0 ω))
      fun s hs ↦ by
        rw [uIcc_of_le hh10] at hs
        have hle : (0 : ℝ) + h ≤ s := by linarith [hs.1]
        simpa using sec51ActionProcess_one_of_add_le hh 0 hle ω,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [trajectoryReturn_def, sec51MDP_horizon, sec51MDP_discount, sec51MDP_terminalReward,
    mul_zero, add_zero]
  simp only [Real.one_rpow, one_mul, sec51MDP_reward]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf_int 0 h) (hf_int h 10), hI₁, hI₂,
    singlePhaseBrownianFunctional_apply]
  simp only [one_mul, zero_add, Real.toNNReal_zero]
  ring

/-- Return distribution of `sec51MDP` under `alwaysZeroPolicy` at `(0, 0)` is `Measure.dirac 0`. -/
theorem sec51ReturnDist_zero_zero :
    returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0 =
      Measure.dirac 0 := by
  have hfn : (fun ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess 0 0) 0 ω) = fun _ ↦ 0 :=
    funext trajectoryReturn_sec51PolicyProcess_zero_zero
  rw [returnDist_def, hfn, Measure.map_const, measure_univ, one_smul]

/-- Action-return distribution of `sec51MDP` at `(0, 0, 0)` is `Measure.dirac 0`. -/
theorem sec51ActionReturnDist_zero_zero_zero (h : ℝ) :
    actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 0 =
      Measure.dirac 0 := by
  have hfn : (fun ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess 0 h 0 0) 0 ω) =
      fun _ ↦ 0 := funext (trajectoryReturn_sec51ActionProcess_zero_zero_zero h)
  rw [actionReturnDist_def, hfn, Measure.map_const, measure_univ, one_smul]

private lemma sec51Var_eq_singlePhaseBrownianVar {h : ℝ} (hh : 0 ≤ h) :
    100 * h - 10 * h ^ 2 + h ^ 3 / 3 = singlePhaseBrownianVar 1 1 (10 - h) h := by
  rw [singlePhaseBrownianVar_one_eq_sq_add 1 (10 - h) hh]
  ring

private lemma sec51Var_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ 100 * h - 10 * h ^ 2 + h ^ 3 / 3 := by
  rw [sec51Var_eq_singlePhaseBrownianVar hh]
  exact singlePhaseBrownianVar_nonneg zero_lt_one hh 1 (10 - h)

/-- Exact Gaussian law of the action-return distribution of `sec51MDP` at `(0, 0, 1)` for
`0 ≤ h ≤ 10`. -/
theorem sec51ActionReturnDist_zero_zero_one {h : ℝ} (hh : 0 ≤ h) (hh10 : h ≤ 10) :
    actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1 =
      gaussianReal (100 * h - 5 * h ^ 2) (100 * h - 10 * h ^ 2 + h ^ 3 / 3).toNNReal := by
  have hlaw := hasLaw_add_const_singlePhaseBrownianFunctional
    (100 * h - 5 * h ^ 2) 1 1 (10 - h) zero_lt_one le_rfl hh
  rw [one_pow, one_mul, ← sec51Var_eq_singlePhaseBrownianVar hh] at hlaw
  have hfn : (fun ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess 0 h 0 1) 0 ω) =
      fun ω ↦ (100 * h - 5 * h ^ 2) + 1 * singlePhaseBrownianFunctional 1 1 (10 - h) 0 h ω :=
    funext fun ω ↦ by rw [one_mul, trajectoryReturn_sec51ActionProcess_zero_zero_one hh hh10 ω]
  rw [actionReturnDist_def, hfn, hlaw.map_eq]

/-- Exact Gaussian law of `rescaledSuperiorityDist h q` at `(0, 0, 1)` for `0 < h ≤ 10`. -/
theorem sec51_rescaledSuperiorityDist_one {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) (q : ℝ) :
    rescaledSuperiorityDist h q
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0) =
      gaussianReal (h ^ (-q) * (100 * h - 5 * h ^ 2))
        ((h ^ (-2 * q) * (100 * h - 10 * h ^ 2 + h ^ 3 / 3)).toNNReal) := by
  rw [sec51ActionReturnDist_zero_zero_one hh.le hh10, sec51ReturnDist_zero_zero,
    ← gaussianReal_zero_var 0, rescaledSuperiorityDist_gaussianReal, sub_zero]
  congr 1
  apply NNReal.eq
  have hv0 : 0 ≤ 100 * h - 10 * h ^ 2 + h ^ 3 / 3 := sec51Var_nonneg hh.le
  rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _
    (mul_nonneg (Real.rpow_nonneg hh.le _) hv0)]
  simp only [NNReal.coe_zero, Real.sqrt_zero, sub_zero, mul_pow]
  rw [Real.sq_sqrt (by rw [Real.coe_toNNReal _ hv0]; exact hv0), Real.coe_toNNReal _ hv0,
    sq, ← Real.rpow_add hh, show -q + -q = -2 * q by ring]

/-- At `q = 0`, `rescaledSuperiorityDist` at `(0, 0, 1)` equals the unscaled Gaussian law
`gaussianReal (100 * h - 5 * h ^ 2) (100 * h - 10 * h ^ 2 + h ^ 3 / 3).toNNReal`. -/
theorem sec51_rescaledSuperiorityDist_q_zero {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    rescaledSuperiorityDist h 0
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0) =
      gaussianReal (100 * h - 5 * h ^ 2) (100 * h - 10 * h ^ 2 + h ^ 3 / 3).toNNReal := by
  simpa using sec51_rescaledSuperiorityDist_one hh hh10 0

/-- At `q = 0`, the mean of `rescaledSuperiorityDist` at `(0, 0, 1)` converges to `0` as `h ↓ 0`.
-/
theorem tendsto_sec51_rescaledSuperiorityDist_q_zero_mean :
    Tendsto (fun h : ℝ ↦ ∫ r, r ∂(rescaledSuperiorityDist h 0
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun h : ℝ ↦ ∫ r, r ∂(rescaledSuperiorityDist h 0
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)))
      =ᶠ[𝓝[>] 0] fun h ↦ 100 * h - 5 * h ^ 2 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    rw [sec51_rescaledSuperiorityDist_q_zero hh.1 hh.2, integral_id_gaussianReal]
  refine Tendsto.congr' hev.symm ?_
  have hc : Continuous (fun h : ℝ ↦ 100 * h - 5 * h ^ 2) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- At `q = 0`, the variance of `rescaledSuperiorityDist` at `(0, 0, 1)` converges to `0` as
`h ↓ 0`. -/
theorem tendsto_sec51_rescaledSuperiorityDist_q_zero_var :
    Tendsto (fun h : ℝ ↦ Var[id; rescaledSuperiorityDist h 0
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)])
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun h : ℝ ↦ Var[id; rescaledSuperiorityDist h 0
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)])
      =ᶠ[𝓝[>] 0] fun h ↦ 100 * h - 10 * h ^ 2 + h ^ 3 / 3 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    rw [sec51_rescaledSuperiorityDist_q_zero hh.1 hh.2, variance_id_gaussianReal,
      Real.coe_toNNReal _ (sec51Var_nonneg hh.1.le)]
  refine Tendsto.congr' hev.symm ?_
  have hc : Continuous (fun h : ℝ ↦ 100 * h - 10 * h ^ 2 + h ^ 3 / 3) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- At `q = 0`, `rescaledSuperiorityDist` at `(0, 0, 1)` collapses in `W_p` to `Measure.dirac 0`
as `h ↓ 0` for all `p ≥ 1`. -/
theorem tendsto_wassersteinDist_sec51_rescaledSuperiorityDist_q_zero_dirac {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun h : ℝ ↦ wassersteinDist p (rescaledSuperiorityDist h 0
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0))
      (Measure.dirac 0)) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := wassersteinDist p (gaussianReal 0 1) (Measure.dirac 0)
  let B (h : ℝ) : ℝ :=
    |100 * h - 5 * h ^ 2| + Real.sqrt (100 * h - 10 * h ^ 2 + h ^ 3 / 3) * c
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous B := by fun_prop
    simpa [B] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ h in 𝓝[>] (0 : ℝ), wassersteinDist p (rescaledSuperiorityDist h 0
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0))
      (Measure.dirac 0) ≤ B h := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    rw [sec51_rescaledSuperiorityDist_q_zero hh.1 hh.2, ← gaussianReal_zero_var 0]
    have hbound := wassersteinDist_gaussianReal_gaussianReal_le
      (100 * h - 5 * h ^ 2) 0 (100 * h - 10 * h ^ 2 + h ^ 3 / 3).toNNReal 0 hp
    simpa [B, c, Real.coe_toNNReal _ (sec51Var_nonneg hh.1.le),
      abs_of_nonneg (Real.sqrt_nonneg _)] using hbound
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Filter.Eventually.of_forall fun _ ↦ wassersteinDist_nonneg _ _ _) hle

/-- At `q = 1`, `rescaledSuperiorityDist` at `(0, 0, 1)` equals
`gaussianReal (100 - 5 * h) (100 * h⁻¹ - 10 + h / 3).toNNReal`. -/
theorem sec51_rescaledSuperiorityDist_q_one {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    rescaledSuperiorityDist h 1
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0) =
      gaussianReal (100 - 5 * h) (100 * h⁻¹ - 10 + h / 3).toNNReal := by
  rw [sec51_rescaledSuperiorityDist_one hh hh10 1]
  have hμ : h ^ (-(1 : ℝ)) * (100 * h - 5 * h ^ 2) = 100 - 5 * h := by
    rw [Real.rpow_neg hh.le, Real.rpow_one]; field_simp [hh.ne']
  have hv : h ^ (-2 * (1 : ℝ)) * (100 * h - 10 * h ^ 2 + h ^ 3 / 3) =
      100 * h⁻¹ - 10 + h / 3 := by
    rw [show (-2 * (1 : ℝ)) = -(2 : ℕ) by norm_num, Real.rpow_neg hh.le, Real.rpow_natCast]
    field_simp [hh.ne']
  rw [hμ, hv]

private lemma sec51_q_one_var_nonneg {h : ℝ} (hh : 0 < h) :
    0 ≤ 100 * h⁻¹ - 10 + h / 3 := by
  have heq : 100 * h⁻¹ - 10 + h / 3 = (h ^ 2)⁻¹ * (100 * h - 10 * h ^ 2 + h ^ 3 / 3) := by
    field_simp [hh.ne']
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr (sq_nonneg h)) (sec51Var_nonneg hh.le)

/-- At `q = 1`, the mean of `rescaledSuperiorityDist` at `(0, 0, 1)` equals `100 - 5 * h`. -/
theorem sec51_rescaledSuperiorityDist_q_one_mean {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    ∫ r, r ∂(rescaledSuperiorityDist h 1
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)) =
      100 - 5 * h := by
  rw [sec51_rescaledSuperiorityDist_q_one hh hh10, integral_id_gaussianReal]

/-- At `q = 1`, the mean of `rescaledSuperiorityDist` at `(0, 0, 1)` converges to `100` as
`h ↓ 0`. -/
theorem tendsto_sec51_rescaledSuperiorityDist_q_one_mean :
    Tendsto (fun h : ℝ ↦ ∫ r, r ∂(rescaledSuperiorityDist h 1
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)))
      (𝓝[>] 0) (𝓝 100) := by
  have hev : (fun h : ℝ ↦ ∫ r, r ∂(rescaledSuperiorityDist h 1
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)))
      =ᶠ[𝓝[>] 0] fun h ↦ 100 - 5 * h := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    exact sec51_rescaledSuperiorityDist_q_one_mean hh.1 hh.2
  refine Tendsto.congr' hev.symm ?_
  have hc : Continuous (fun h : ℝ ↦ 100 - 5 * h) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- At `q = 1`, the variance of `rescaledSuperiorityDist` at `(0, 0, 1)` equals
`100 * h⁻¹ - 10 + h / 3`. -/
theorem sec51_rescaledSuperiorityDist_q_one_var {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    Var[id; rescaledSuperiorityDist h 1
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)] =
      100 * h⁻¹ - 10 + h / 3 := by
  rw [sec51_rescaledSuperiorityDist_q_one hh hh10, variance_id_gaussianReal,
    Real.coe_toNNReal _ (sec51_q_one_var_nonneg hh)]

/-- At `q = 1`, the variance of `rescaledSuperiorityDist` at `(0, 0, 1)` diverges to `+∞` as
`h ↓ 0`. -/
theorem tendsto_sec51_rescaledSuperiorityDist_q_one_var :
    Tendsto (fun h : ℝ ↦ Var[id; rescaledSuperiorityDist h 1
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)])
      (𝓝[>] 0) atTop := by
  have hev : (fun h : ℝ ↦ Var[id; rescaledSuperiorityDist h 1
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)])
      =ᶠ[𝓝[>] 0] fun h ↦ 100 * h⁻¹ - 10 + h / 3 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    exact sec51_rescaledSuperiorityDist_q_one_var hh.1 hh.2
  refine Tendsto.congr' hev.symm ?_
  have hinv : Tendsto (fun h : ℝ ↦ 100 * h⁻¹ - 10) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 100)).atTop_add
      tendsto_const_nhds
  exact tendsto_atTop_mono' _ (Filter.Eventually.mono (self_mem_nhdsWithin)
    fun h (hh : 0 < h) ↦ le_add_of_nonneg_right (by positivity)) hinv

/-- At `q = 1 / 2`, `rescaledSuperiorityDist` at `(0, 0, 1)` equals
`gaussianReal (h ^ (1 / 2 : ℝ) * (100 - 5 * h)) (100 - 10 * h + h ^ 2 / 3).toNNReal`. -/
theorem sec51_rescaledSuperiorityDist_q_half {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0) =
      gaussianReal (h ^ (1 / 2 : ℝ) * (100 - 5 * h)) (100 - 10 * h + h ^ 2 / 3).toNNReal := by
  rw [sec51_rescaledSuperiorityDist_one hh hh10 (1 / 2)]
  have hμ : h ^ (-(1 / 2 : ℝ)) * (100 * h - 5 * h ^ 2) = h ^ (1 / 2 : ℝ) * (100 - 5 * h) := by
    calc h ^ (-(1 / 2 : ℝ)) * (100 * h - 5 * h ^ 2)
        = (h ^ (-(1 / 2 : ℝ)) * h ^ (1 : ℝ)) * (100 - 5 * h) := by
            rw [Real.rpow_one]; ring
      _ = h ^ (-(1 / 2 : ℝ) + 1) * (100 - 5 * h) := by rw [← Real.rpow_add hh]
      _ = h ^ (1 / 2 : ℝ) * (100 - 5 * h) := by norm_num
  have hv : h ^ (-2 * (1 / 2 : ℝ)) * (100 * h - 10 * h ^ 2 + h ^ 3 / 3) =
      100 - 10 * h + h ^ 2 / 3 := by
    rw [show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg hh.le, Real.rpow_one]
    field_simp [hh.ne']
  rw [hμ, hv]

private lemma sec51_q_half_var_nonneg {h : ℝ} (hh : 0 < h) :
    0 ≤ 100 - 10 * h + h ^ 2 / 3 := by
  have heq : 100 - 10 * h + h ^ 2 / 3 = h⁻¹ * (100 * h - 10 * h ^ 2 + h ^ 3 / 3) := by
    field_simp [hh.ne']
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr hh.le) (sec51Var_nonneg hh.le)

/-- At `q = 1 / 2`, the mean of `rescaledSuperiorityDist` at `(0, 0, 1)` equals
`h ^ (1 / 2 : ℝ) * (100 - 5 * h)`. -/
theorem sec51_rescaledSuperiorityDist_q_half_mean {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    ∫ r, r ∂(rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)) =
      h ^ (1 / 2 : ℝ) * (100 - 5 * h) := by
  rw [sec51_rescaledSuperiorityDist_q_half hh hh10, integral_id_gaussianReal]

/-- At `q = 1 / 2`, the mean of `rescaledSuperiorityDist` at `(0, 0, 1)` vanishes as `h ↓ 0`. -/
theorem tendsto_sec51_rescaledSuperiorityDist_q_half_mean :
    Tendsto (fun h : ℝ ↦ ∫ r, r ∂(rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)))
      (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun h : ℝ ↦ ∫ r, r ∂(rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)))
      =ᶠ[𝓝[>] 0] fun h ↦ h ^ (1 / 2 : ℝ) * (100 - 5 * h) := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    exact sec51_rescaledSuperiorityDist_q_half_mean hh.1 hh.2
  refine Tendsto.congr' hev.symm ?_
  have hrpow : Tendsto (fun h : ℝ ↦ h ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
  have hpoly : Tendsto (fun h : ℝ ↦ 100 - 5 * h) (𝓝 0) (𝓝 100) := by
    have hc : Continuous (fun h : ℝ ↦ 100 - 5 * h) := by fun_prop
    simpa using hc.tendsto 0
  simpa using (hrpow.mul hpoly).mono_left nhdsWithin_le_nhds

/-- At `q = 1 / 2`, the variance of `rescaledSuperiorityDist` at `(0, 0, 1)` equals
`100 - 10 * h + h ^ 2 / 3`. -/
theorem sec51_rescaledSuperiorityDist_q_half_var {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    Var[id; rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)] =
      100 - 10 * h + h ^ 2 / 3 := by
  rw [sec51_rescaledSuperiorityDist_q_half hh hh10, variance_id_gaussianReal,
    Real.coe_toNNReal _ (sec51_q_half_var_nonneg hh)]

/-- At `q = 1 / 2`, the variance of `rescaledSuperiorityDist` at `(0, 0, 1)` converges to `100`
as `h ↓ 0`. -/
theorem tendsto_sec51_rescaledSuperiorityDist_q_half_var :
    Tendsto (fun h : ℝ ↦ Var[id; rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)])
      (𝓝[>] 0) (𝓝 100) := by
  have hev : (fun h : ℝ ↦ Var[id; rescaledSuperiorityDist h (1 / 2)
      (actionReturnDist (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1)
      (returnDist (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0)])
      =ᶠ[𝓝[>] 0] fun h ↦ 100 - 10 * h + h ^ 2 / 3 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    exact sec51_rescaledSuperiorityDist_q_half_var hh.1 hh.2
  refine Tendsto.congr' hev.symm ?_
  have hc : Continuous (fun h : ℝ ↦ 100 - 10 * h + h ^ 2 / 3) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Expected value of `sec51MDP` under `alwaysZeroPolicy` at `(0, 0)` is `0`. -/
theorem sec51_valueFn_zero_zero :
    valueFn (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0 = 0 := by
  rw [valueFn_def]
  simp [trajectoryReturn_sec51PolicyProcess_zero_zero]

/-- Expected action-value of `sec51MDP` at `(0, 0, 0)` is `0`. -/
theorem sec51_actionValueFn_zero (h : ℝ) :
    actionValueFn (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 0 =
      0 := by
  rw [actionValueFn_def]
  simp [trajectoryReturn_sec51ActionProcess_zero_zero_zero]

private lemma aemeasurable_sec51ActionReturn_zero_zero_one {h : ℝ} (hh : 0 ≤ h) (hh10 : h ≤ 10) :
    AEMeasurable
      (fun ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess 0 h 0 1) 0 ω)
      (multiWienerMeasure (Fin 1)) := by
  have hfn : (fun ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess 0 h 0 1) 0 ω) =
      fun ω ↦ (100 * h - 5 * h ^ 2) + singlePhaseBrownianFunctional 1 1 (10 - h) 0 h ω :=
    funext (trajectoryReturn_sec51ActionProcess_zero_zero_one hh hh10)
  rw [hfn]
  exact (measurable_const.add
    (measurable_singlePhaseBrownianFunctional 1 1 (10 - h) zero_lt_one le_rfl hh)).aemeasurable

/-- Expected action-value of `sec51MDP` at `(0, 0, 1)` equals `100 * h - 5 * h ^ 2`. -/
theorem sec51_actionValueFn_one {h : ℝ} (hh : 0 ≤ h) (hh10 : h ≤ 10) :
    actionValueFn (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1 =
      100 * h - 5 * h ^ 2 := by
  rw [← integral_id_actionReturnDist (multiWienerMeasure (Fin 1))
      (aemeasurable_sec51ActionReturn_zero_zero_one hh hh10),
    sec51ActionReturnDist_zero_zero_one hh hh10, integral_id_gaussianReal]

/-- Exact rescaled advantage `A_h^π(0, 0, 1)` of `sec51MDP` equals `100 - 5 * h` for `0 < h ≤ 10`.
-/
theorem sec51_rescaledAdvantage_one {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10) :
    rescaledAdvantage
      (actionValueFn (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω))
      (valueFn (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω))
      h 0 0 1 = 100 - 5 * h := by
  rw [rescaledAdvantage_apply, sec51_actionValueFn_one hh.le hh10, sec51_valueFn_zero_zero,
    sub_zero]
  field_simp [hh.ne']

/-- Refutation of uniform `100`: for every `h ∈ (0, 10]`, `A_h^π(0, 0, 1) ≠ 100`. -/
theorem sec51_rescaledAdvantage_ne_hundred :
    ∀ h ∈ Set.Ioc (0 : ℝ) 10,
      rescaledAdvantage
        (actionValueFn (multiWienerMeasure (Fin 1))
          (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω))
        (valueFn (multiWienerMeasure (Fin 1))
          (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω))
        h 0 0 1 ≠ 100 := by
  rintro h ⟨hh0, hh10⟩
  rw [sec51_rescaledAdvantage_one hh0 hh10]
  linarith

/-- As `h ↓ 0`, the rescaled advantage `A_h^π(0, 0, 1)` converges to `100`. -/
theorem tendsto_sec51_rescaledAdvantage_one :
    Tendsto (fun h : ℝ ↦ rescaledAdvantage
      (actionValueFn (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω))
      (valueFn (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω))
      h 0 0 1) (𝓝[>] 0) (𝓝 100) := by
  have hev : (fun h : ℝ ↦ rescaledAdvantage
      (actionValueFn (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω))
      (valueFn (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω))
      h 0 0 1) =ᶠ[𝓝[>] 0] fun h ↦ 100 - 5 * h := by
    filter_upwards [inter_mem_nhdsWithin (Set.Ioi 0) (Iic_mem_nhds (by norm_num : (0 : ℝ) < 10))]
      with h hh
    exact sec51_rescaledAdvantage_one hh.1 hh.2
  refine Tendsto.congr' hev.symm ?_
  have hc : Continuous (fun h : ℝ ↦ 100 - 5 * h) := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For every `q : ℝ` and `0 < h ≤ 10`, the exact mean of `advantageShiftedSuperiorityDist` at
`(0, 0, 1)` equals `100 - 5 * h`. -/
theorem sec51_integral_advantageShiftedSuperiorityDist {h : ℝ} (hh : 0 < h) (hh10 : h ≤ 10)
    (q : ℝ) :
    let ζ := actionReturnDist (multiWienerMeasure (Fin 1))
      (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω) 0 0 1
    let η := returnDist (multiWienerMeasure (Fin 1))
      (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω) 0 0
    let adv := rescaledAdvantage
      (actionValueFn (multiWienerMeasure (Fin 1))
        (fun t' x' a' ω ↦ trajectoryReturn sec51MDP (sec51ActionProcess t' h x' a') t' ω))
      (valueFn (multiWienerMeasure (Fin 1))
        (fun t' x' ω ↦ trajectoryReturn sec51MDP (sec51PolicyProcess t' x') t' ω)) h 0 0 1
    ∫ r, r ∂(advantageShiftedSuperiorityDist h q adv ζ η) = 100 - 5 * h := by
  intro ζ η adv
  have hζ_eq : ζ = gaussianReal (100 * h - 5 * h ^ 2)
      (100 * h - 10 * h ^ 2 + h ^ 3 / 3).toNNReal :=
    sec51ActionReturnDist_zero_zero_one hh.le hh10
  have hη_eq : η = Measure.dirac 0 := sec51ReturnDist_zero_zero
  have hζ_int : Integrable id ζ := by
    rw [hζ_eq]; exact (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  have hη_int : Integrable id η := by
    rw [hη_eq]; exact integrable_dirac (by simp)
  have hadv : adv = ((∫ z, z ∂ζ) - (∫ w, w ∂η)) / h := by
    rw [hζ_eq, hη_eq, integral_id_gaussianReal, integral_dirac, sub_zero,
      show adv = 100 - 5 * h from sec51_rescaledAdvantage_one hh hh10]
    field_simp [hh.ne']
  have hζ_prob : IsProbabilityMeasure ζ := by rw [hζ_eq]; infer_instance
  have hη_prob : IsProbabilityMeasure η := by rw [hη_eq]; infer_instance
  rw [hadv, @integral_advantageShiftedSuperiorityDist h hh q ζ η hζ_prob hη_prob hζ_int hη_int,
    ← hadv]
  exact sec51_rescaledAdvantage_one hh hh10

end AnalyticalBenchmark

/-! ### 2. Exploration Policies, Quantile Huber Regression, and Algorithmic Objectives -/

section ExplorationAndLosses

/-- `ε`-greedy exploration policy selecting `argmaxAction v` when `ξ₁ ≤ ε` and `unifIdx ξ₂`
otherwise. -/
def epsilonGreedyExplore {A : Type*} (ε : ℝ) (argmaxAction : (A → ℝ) → A)
    (unifIdx : ℝ → A) (v : A → ℝ) (ξ₁ ξ₂ : ℝ) : A :=
  if ξ₁ ≤ ε then argmaxAction v else unifIdx ξ₂

/-- Definitional expansion of `epsilonGreedyExplore`. -/
theorem epsilonGreedyExplore_def {A : Type*} (ε : ℝ) (argmaxAction : (A → ℝ) → A)
    (unifIdx : ℝ → A) (v : A → ℝ) (ξ₁ ξ₂ : ℝ) :
    epsilonGreedyExplore ε argmaxAction unifIdx v ξ₁ ξ₂ =
      if ξ₁ ≤ ε then argmaxAction v else unifIdx ξ₂ := by rfl

/-- Pointwise evaluation of `epsilonGreedyExplore`. -/
@[simp, grind =] theorem epsilonGreedyExplore_apply {A : Type*} (ε : ℝ)
    (argmaxAction : (A → ℝ) → A) (unifIdx : ℝ → A) (v : A → ℝ) (ξ₁ ξ₂ : ℝ) :
    epsilonGreedyExplore ε argmaxAction unifIdx v ξ₁ ξ₂ =
      if ξ₁ ≤ ε then argmaxAction v else unifIdx ξ₂ := by rfl

/-- Product Ornstein–Uhlenbeck action-noise law on `A → ℝ` over a finite action space `A`. -/
def ouNoiseKernel {A : Type*} [Fintype A] (γ : ℝ) (μ : A → ℝ) (σ : ℝ) (t : ℝ) (x : A → ℝ) :
    Measure (A → ℝ) :=
  Measure.pi fun a ↦ ProbabilityTheory.ornsteinUhlenbeckKernel γ (μ a) σ t (x a)

/-- Definitional expansion of `ouNoiseKernel`. -/
theorem ouNoiseKernel_def {A : Type*} [Fintype A] (γ : ℝ) (μ : A → ℝ) (σ : ℝ) (t : ℝ)
    (x : A → ℝ) :
    ouNoiseKernel γ μ σ t x =
      Measure.pi fun a ↦ ProbabilityTheory.ornsteinUhlenbeckKernel γ (μ a) σ t (x a) := by rfl

/-- Every `ouNoiseKernel γ μ σ t x` is a probability measure. -/
instance instIsProbabilityMeasureOuNoiseKernel {A : Type*} [Fintype A] (γ : ℝ) (μ : A → ℝ)
    (σ t : ℝ) (x : A → ℝ) : IsProbabilityMeasure (ouNoiseKernel γ μ σ t x) := by
  rw [ouNoiseKernel_def]; infer_instance

/-- At time horizon `t = 0`, `ouNoiseKernel` concentrates as `Measure.dirac x`. -/
@[simp] theorem ouNoiseKernel_zero {A : Type*} [Fintype A] (γ : ℝ) (μ : A → ℝ) (σ : ℝ)
    (x : A → ℝ) : ouNoiseKernel γ μ σ 0 x = Measure.dirac x := by
  rw [ouNoiseKernel_def]
  simp only [ProbabilityTheory.ornsteinUhlenbeckKernel_zero, Kernel.id_apply]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hx : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hx i (Set.mem_univ i)),
        Pi.one_apply]).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi])).symm

/-- Ornstein–Uhlenbeck exploration policy selecting `argmaxAction (v + ξ)`. -/
def ouExplore {A : Type*} (argmaxAction : (A → ℝ) → A) (v ξ : A → ℝ) : A :=
  argmaxAction (v + ξ)

/-- Definitional expansion of `ouExplore`. -/
theorem ouExplore_def {A : Type*} (argmaxAction : (A → ℝ) → A) (v ξ : A → ℝ) :
    ouExplore argmaxAction v ξ = argmaxAction (v + ξ) := by rfl

/-- Pointwise evaluation of `ouExplore`. -/
@[simp, grind =] theorem ouExplore_apply {A : Type*} (argmaxAction : (A → ℝ) → A)
    (v ξ : A → ℝ) : ouExplore argmaxAction v ξ = argmaxAction (v + ξ) := by rfl

/-- Pairwise quantile Huber regression term
`|τ - 1_{u < 0}| * (κ * VariationalAnalysis.huberLoss κ u)`. -/
def quantileHuberTerm (τ κ u : ℝ) : ℝ :=
  |τ - (if u < 0 then 1 else 0)| * (κ * VariationalAnalysis.huberLoss κ u)

/-- Definitional expansion of `quantileHuberTerm`. -/
theorem quantileHuberTerm_def (τ κ u : ℝ) :
    quantileHuberTerm τ κ u =
      |τ - (if u < 0 then 1 else 0)| * (κ * VariationalAnalysis.huberLoss κ u) := by rfl

/-- Pointwise evaluation of `quantileHuberTerm`. -/
@[simp, grind =] theorem quantileHuberTerm_apply (τ κ u : ℝ) :
    quantileHuberTerm τ κ u =
      |τ - (if u < 0 then 1 else 0)| * (κ * VariationalAnalysis.huberLoss κ u) := by rfl

/-- Every `quantileHuberTerm` is nonnegative when `0 < κ`. -/
theorem quantileHuberTerm_nonneg (τ : ℝ) {κ : ℝ} (hκ : 0 < κ) (u : ℝ) :
    0 ≤ quantileHuberTerm τ κ u := by
  rw [quantileHuberTerm_apply]
  refine mul_nonneg (abs_nonneg _) (mul_nonneg hκ.le ?_)
  by_cases h : |u| ≤ κ
  · rw [VariationalAnalysis.huberLoss_of_abs_le h]; positivity
  · rw [VariationalAnalysis.huberLoss_of_lt_abs (lt_of_not_ge h)]
    linarith [lt_of_not_ge h]

/-- Full `m × m` quantile Huber regression loss between quantile vectors `pred` and `target`. -/
def quantileHuberLoss {m : ℕ} (κ : ℝ) (pred target : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, quantileHuberTerm (quantileLevel m i) κ (target j - pred i)

/-- Definitional expansion of `quantileHuberLoss`. -/
theorem quantileHuberLoss_def {m : ℕ} (κ : ℝ) (pred target : Fin m → ℝ) :
    quantileHuberLoss κ pred target =
      ∑ i : Fin m, ∑ j : Fin m,
        quantileHuberTerm (quantileLevel m i) κ (target j - pred i) := by rfl

/-- Pointwise evaluation of `quantileHuberLoss`. -/
@[simp, grind =] theorem quantileHuberLoss_apply {m : ℕ} (κ : ℝ) (pred target : Fin m → ℝ) :
    quantileHuberLoss κ pred target =
      ∑ i : Fin m, ∑ j : Fin m,
        quantileHuberTerm (quantileLevel m i) κ (target j - pred i) := by rfl

/-- `quantileHuberLoss` is nonnegative whenever `0 < κ`. -/
theorem quantileHuberLoss_nonneg {m : ℕ} {κ : ℝ} (hκ : 0 < κ) (pred target : Fin m → ℝ) :
    0 ≤ quantileHuberLoss κ pred target := by
  rw [quantileHuberLoss_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    quantileHuberTerm_nonneg (quantileLevel m i) hκ (target j - pred i)

/-- Distributional superiority quantile Huber loss between `dsupQuantilePrediction` and
`dsupQuantileTarget`. -/
def dsupQuantileLoss {T X A : Type*} {m : ℕ} (h q γ κ : ℝ)
    (r : T → X → ℝ) (θ θBar : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ))
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) : ℝ :=
  quantileHuberLoss κ (dsupQuantilePrediction h q θ ϕ aStar t x a)
    (dsupQuantileTarget h γ r θBar tNext t x xNext)

/-- Definitional expansion of `dsupQuantileLoss`. -/
theorem dsupQuantileLoss_def {T X A : Type*} {m : ℕ} (h q γ κ : ℝ)
    (r : T → X → ℝ) (θ θBar : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ))
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) :
    dsupQuantileLoss h q γ κ r θ θBar ϕ aStar tNext t x xNext a =
      quantileHuberLoss κ (dsupQuantilePrediction h q θ ϕ aStar t x a)
        (dsupQuantileTarget h γ r θBar tNext t x xNext) := by rfl

/-- Pointwise evaluation of `dsupQuantileLoss`. -/
@[simp, grind =] theorem dsupQuantileLoss_apply {T X A : Type*} {m : ℕ} (h q γ κ : ℝ)
    (r : T → X → ℝ) (θ θBar : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ))
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) :
    dsupQuantileLoss h q γ κ r θ θBar ϕ aStar tNext t x xNext a =
      quantileHuberLoss κ (dsupQuantilePrediction h q θ ϕ aStar t x a)
        (dsupQuantileTarget h γ r θBar tNext t x xNext) := by rfl

/-- At the greedy action `aStar t x`, `dsupQuantileLoss` reduces to `quantileHuberLoss` between
`θ t x` and `dsupQuantileTarget`. -/
theorem dsupQuantileLoss_self {T X A : Type*} {m : ℕ} (h q γ κ : ℝ)
    (r : T → X → ℝ) (θ θBar : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ))
    (aStar : T → X → A) (tNext t : T) (x xNext : X) :
    dsupQuantileLoss h q γ κ r θ θBar ϕ aStar tNext t x xNext (aStar t x) =
      quantileHuberLoss κ (θ t x) (dsupQuantileTarget h γ r θBar tNext t x xNext) := by
  simp [dsupQuantileLoss_apply]

/-- `dsupQuantileLoss` is nonnegative whenever `0 < κ`. -/
theorem dsupQuantileLoss_nonneg {T X A : Type*} {m : ℕ} (h q γ : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (r : T → X → ℝ) (θ θBar : T → X → (Fin m → ℝ)) (ϕ : T → X → A → (Fin m → ℝ))
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) :
    0 ≤ dsupQuantileLoss h q γ κ r θ θBar ϕ aStar tNext t x xNext a :=
  quantileHuberLoss_nonneg hκ _ _

/-- Squared Bellman advantage error `(Q(t, x, a) - 𝒯Q(t, x, a)) ^ 2` for the two-timescale
advantage-shifted algorithm. -/
def dauDsupAdvantageError {T X A : Type*} {m : ℕ} (h γ : ℝ)
    (r : T → X → ℝ) (θ : T → X → (Fin m → ℝ)) (advTilde : T → X → A → ℝ)
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) : ℝ :=
  let adv := advTilde t x a - advTilde t x (aStar t x)
  let v := (m : ℝ)⁻¹ * ∑ n : Fin m, θ t x n
  let qVal := v + h * adv
  let targetQ := h * r t x + γ ^ h * ((m : ℝ)⁻¹ * ∑ n : Fin m, θ tNext xNext n)
  (qVal - targetQ) ^ 2

/-- Definitional expansion of `dauDsupAdvantageError`. -/
theorem dauDsupAdvantageError_def {T X A : Type*} {m : ℕ} (h γ : ℝ)
    (r : T → X → ℝ) (θ : T → X → (Fin m → ℝ)) (advTilde : T → X → A → ℝ)
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) :
    dauDsupAdvantageError h γ r θ advTilde aStar tNext t x xNext a =
      (((m : ℝ)⁻¹ * ∑ n : Fin m, θ t x n + h * (advTilde t x a - advTilde t x (aStar t x))) -
        (h * r t x + γ ^ h * ((m : ℝ)⁻¹ * ∑ n : Fin m, θ tNext xNext n))) ^ 2 := by rfl

/-- Pointwise evaluation of `dauDsupAdvantageError`. -/
@[simp, grind =] theorem dauDsupAdvantageError_apply {T X A : Type*} {m : ℕ} (h γ : ℝ)
    (r : T → X → ℝ) (θ : T → X → (Fin m → ℝ)) (advTilde : T → X → A → ℝ)
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) :
    dauDsupAdvantageError h γ r θ advTilde aStar tNext t x xNext a =
      (((m : ℝ)⁻¹ * ∑ n : Fin m, θ t x n + h * (advTilde t x a - advTilde t x (aStar t x))) -
        (h * r t x + γ ^ h * ((m : ℝ)⁻¹ * ∑ n : Fin m, θ tNext xNext n))) ^ 2 := by rfl

/-- `dauDsupAdvantageError` is always nonnegative. -/
theorem dauDsupAdvantageError_nonneg {T X A : Type*} {m : ℕ} (h γ : ℝ)
    (r : T → X → ℝ) (θ : T → X → (Fin m → ℝ)) (advTilde : T → X → A → ℝ)
    (aStar : T → X → A) (tNext t : T) (x xNext : X) (a : A) :
    0 ≤ dauDsupAdvantageError h γ r θ advTilde aStar tNext t x xNext a :=
  sq_nonneg _

end ExplorationAndLosses

/-! ### 3. Option-Trading Terminal Payoff and Experimental Hyperparameters -/

section OptionTradingSetup

/-- American option-trading terminal exercise payoff `f(x) = max 0 (1 - x)`. -/
def optionTradingTerminalReward (x : ℝ) : ℝ := max 0 (1 - x)

/-- Definitional expansion of `optionTradingTerminalReward`. -/
theorem optionTradingTerminalReward_def (x : ℝ) :
    optionTradingTerminalReward x = max 0 (1 - x) := by rfl

/-- Pointwise evaluation of `optionTradingTerminalReward`. -/
@[simp, grind =] theorem optionTradingTerminalReward_apply (x : ℝ) :
    optionTradingTerminalReward x = max 0 (1 - x) := by rfl

/-- The option-trading terminal payoff is nonnegative for every price `x`. -/
theorem optionTradingTerminalReward_nonneg (x : ℝ) : 0 ≤ optionTradingTerminalReward x :=
  le_max_left 0 (1 - x)

/-- The option-trading terminal payoff is `1`-Lipschitz: `|f(x) - f(y)| ≤ |x - y|`. -/
theorem abs_optionTradingTerminalReward_sub_le (x y : ℝ) :
    |optionTradingTerminalReward x - optionTradingTerminalReward y| ≤ |x - y| := by
  rw [optionTradingTerminalReward_apply, optionTradingTerminalReward_apply, max_comm 0 (1 - x),
    max_comm 0 (1 - y)]
  calc |max (1 - x) 0 - max (1 - y) 0|
      ≤ |(1 - x) - (1 - y)| := abs_max_sub_max_le_abs (1 - x) (1 - y) 0
    _ = |x - y| := by rw [show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]

/-- Hyperparameters for the high-frequency option-trading simulations. -/
structure OptionTradingHyperparams where
  /-- Discount factor `γ`. -/
  discountFactor : ℝ
  /-- Replay buffer capacity. -/
  replayBufferCapacity : ℕ
  /-- Minibatch size `N`. -/
  batchSize : ℕ
  /-- Adam step size `α`. -/
  learningRate : ℝ
  /-- Target network update period `n_θ`. -/
  targetUpdatePeriod : ℕ
  /-- Number of quantile atoms `m`. -/
  numAtoms : ℕ
  /-- Quantile Huber threshold `κ`. -/
  huberKappa : ℝ
  /-- Initial `ε`-greedy exploration rate. -/
  epsilonStart : ℝ
  /-- Final `ε`-greedy exploration rate. -/
  epsilonEnd : ℝ
  /-- Terminal time horizon `T`. -/
  horizon : ℝ
  /-- Initial option price `X_0`. -/
  initPrice : ℝ

/-- Numerical hyperparameters used in the option-trading experiments. -/
def optionTradingHyperparams : OptionTradingHyperparams where
  discountFactor := 0.999
  replayBufferCapacity := 20000
  batchSize := 32
  learningRate := 1e-4
  targetUpdatePeriod := 1000
  numAtoms := 100
  huberKappa := 1
  epsilonStart := 1
  epsilonEnd := 0.02
  horizon := 100
  initPrice := 1

/-- Definitional expansion of `optionTradingHyperparams`. -/
theorem optionTradingHyperparams_def :
    optionTradingHyperparams =
      { discountFactor := 0.999, replayBufferCapacity := 20000, batchSize := 32,
        learningRate := 1e-4, targetUpdatePeriod := 1000, numAtoms := 100, huberKappa := 1,
        epsilonStart := 1, epsilonEnd := 0.02, horizon := 100, initPrice := 1 } := by rfl

/-- Verification of every numerical entry in `optionTradingHyperparams`. -/
theorem optionTradingHyperparams_spec :
    optionTradingHyperparams.discountFactor = 0.999 ∧
      optionTradingHyperparams.replayBufferCapacity = 20000 ∧
      optionTradingHyperparams.batchSize = 32 ∧
      optionTradingHyperparams.learningRate = 1e-4 ∧
      optionTradingHyperparams.targetUpdatePeriod = 1000 ∧
      optionTradingHyperparams.numAtoms = 100 ∧
      optionTradingHyperparams.huberKappa = 1 ∧
      optionTradingHyperparams.epsilonStart = 1 ∧
      optionTradingHyperparams.epsilonEnd = 0.02 ∧
      optionTradingHyperparams.horizon = 100 ∧
      optionTradingHyperparams.initPrice = 1 := by
  rw [optionTradingHyperparams_def]
  norm_num

end OptionTradingSetup

end Papers.arxiv_2410_11022

end
