module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Papers.arxiv_2408_08240.Defs
public import Papers.arxiv_2408_08240.FouMeanBounds
public import Papers.arxiv_2408_08240.FouVarianceBounds
public import Papers.arxiv_2408_08240.GaussianInequalities
public import Papers.arxiv_2408_08240.HittingCounterexamples

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Repaired Upper Bounds for Fractional Ornstein–Uhlenbeck Hitting Times

This module formalizes the main hitting-time and running-maximum upper bounds of
`\section{An upper bound}` (lines 158–204) and `\section{Proofs for the upper bounds}`
(lines 458–513) of `main.tex` (arXiv:2408.08240v1) in Lean with
standard axioms:

1. **Direct all-horizon Borell–TIS upper bounds**: for every fractional Brownian motion `B` with
   `H ∈ (0, 1]`, every `ε > 0`, every `T > 0`, and every level `u > E[sup_{t ∈ [0, T]} X^ε_t]`,
   proves `fou_borell_runningMax_le` and `fou_borell_hittingTime_le` using the sharp all-horizon
   variance bound `ε^2 * (T^(2H) + T^(2H + 1) / (2 * (2H + 1)))`.
2. **Repaired Theorem 1 (`\label{teo_prin}`, lines 163–174 & 463–478)**: for `H ∈ [1 / 2, 1]`,
   `ε > 0`, `(4 * H + 2) / (4 * H + 1) ≤ T`, and `u ≥ fouMeanBoundHigh H T ε`, proves
   `P(sup_{t ∈ [0, T]} X^ε_t > u) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_H - c_H)`
   (`theorem_one_runningMax_le`) and
   `P(τ_u < T) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_H - c_H)` (`theorem_one_hittingTime_le`).
3. **Repaired Theorem 2 (`\label{teo_prin_2}`, lines 183–195 & 489–504)**: for all `H ∈ (0, 1]`,
   `ε > 0`, `(4 * H + 2) / (4 * H + 1) ≤ T`, and `u ≥ fouMeanBoundAllRepaired H T ε`, proves
   `P(sup_{t ∈ [0, T]} X^ε_t > u) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_{H,rep} - c_{H,rep})`
   (`theorem_two_runningMax_le`) and
   `P(τ_u < T) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_{H,rep} - c_{H,rep})`
   (`theorem_two_hittingTime_le`), as well as the strict-threshold corollary
   `theorem_two_hittingTime_le_of_gt`.
4. **Joint intended-domain non-vacuity witnesses**: instantiates
   `ProbabilityTheory.exists_continuous_isFractionalBrownianMotion` at non-Markovian Hurst
   parameters `H = 3 / 4 ∈ [1 / 2, 1]` (`nonvacuity_theorem_one_superdiffusive`) and
   `H = 1 / 4 ∈ (0, 1 / 2)` (`nonvacuity_theorem_two_subdiffusive`), verifying that all hypotheses
   of the repaired main theorems hold jointly and yield strictly nontrivial tail bounds `< 1`.

## Main declarations

* `Papers.«arxiv-2408.08240».fou_borell_runningMax_le`
* `Papers.«arxiv-2408.08240».fou_borell_hittingTime_le`
* `Papers.«arxiv-2408.08240».theorem_one_runningMax_le`
* `Papers.«arxiv-2408.08240».theorem_one_hittingTime_le`
* `Papers.«arxiv-2408.08240».theorem_two_runningMax_le`
* `Papers.«arxiv-2408.08240».theorem_two_hittingTime_le`
* `Papers.«arxiv-2408.08240».theorem_two_hittingTime_le_of_gt`
* `Papers.«arxiv-2408.08240».nonvacuity_theorem_one_superdiffusive`
* `Papers.«arxiv-2408.08240».nonvacuity_theorem_two_subdiffusive`

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * Theorem `\label{teo_prin}` (lines 163–174) and proof (lines 463–478):
    `theorem_one_runningMax_le`, `theorem_one_hittingTime_le`,
    `nonvacuity_theorem_one_superdiffusive`.
  * Theorem `\label{teo_prin_2}` (lines 183–195) and proof (lines 489–504):
    `theorem_two_runningMax_le`, `theorem_two_hittingTime_le`, `theorem_two_hittingTime_le_of_gt`,
    `nonvacuity_theorem_two_subdiffusive`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2408_08240

section RepairedHittingBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ} {B : ℝ≥0 → Ω → ℝ}

/-- **Direct all-horizon Borell–TIS running-maximum tail bound** for `fracOrnsteinUhlenbeckStd`:
valid for every `H ∈ (0, 1]`, `0 < ε`, `0 < T`, and `u ≥ E[sup_{t ∈ [0, T]} X^ε_t]`. -/
theorem fou_borell_runningMax_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0} (hT : 0 < T) {u : ℝ}
    (hu : ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤ u) :
    P.real {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} ≤
      Real.exp (-((u -
          ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P) ^ 2) /
        (2 * ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1))))) := by
  have := hB.isProbabilityMeasure
  let X := fracOrnsteinUhlenbeckStd ε B
  have hX_gauss : IsGaussianProcess X P :=
    isGaussianProcess_fracOrnsteinUhlenbeck hB hH.1 1 ε 0
  have hX_mean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0 := fun t _ ↦
    integral_fracOrnsteinUhlenbeckStd_eq_zero hB hH.1 ε t
  have hX_cont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T) :=
    hB.ae_continuous.mono fun _ hω ↦ (continuous_fracOrnsteinUhlenbeckStd ε hω).continuousOn
  let V : ℝ := ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1)))
  have hV_nonneg : 0 ≤ V := by
    dsimp only [V]
    have h1 : 0 ≤ (T : ℝ) ^ (2 * H) := Real.rpow_nonneg T.coe_nonneg _
    have h2 : 0 ≤ (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1)) := by
      have : 0 < 2 * (2 * H + 1) := by linarith [hH.1]
      exact div_nonneg (Real.rpow_nonneg T.coe_nonneg _) this.le
    positivity
  have hvar : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P ≤ (√V) ^ 2 := fun t ht ↦ by
    rw [Real.sq_sqrt hV_nonneg]
    exact integral_sq_fracOrnsteinUhlenbeckStd_le_all_time hB hH ε ht.2
  have hbt := measureReal_processRunningMax_gt_le_of_isGaussianProcess hX_gauss hX_mean hX_cont
    (Real.sqrt_nonneg V) hvar hu
  rw [Real.sq_sqrt hV_nonneg] at hbt
  convert hbt using 2
  ring

/-- **Direct all-horizon Borell–TIS hitting-time tail bound** for `fracOrnsteinUhlenbeckStd`:
valid for every `H ∈ (0, 1]`, `0 < ε`, `0 < T`, and `u > E[sup_{t ∈ [0, T]} X^ε_t]`. -/
theorem fou_borell_hittingTime_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0} (hT : 0 < T) {u : ℝ}
    (hu : ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P < u) :
    P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} ≤
      Real.exp (-((u -
          ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P) ^ 2) /
        (2 * ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1))))) := by
  have := hB.isProbabilityMeasure
  let X := fracOrnsteinUhlenbeckStd ε B
  let M : ℝ := ∫ ω, ProbabilityTheory.processRunningMax X T ω ∂P
  let D : ℝ := 2 * ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1)))
  let Φ : ℝ → ℝ := fun v ↦ Real.exp (-((v - M) ^ 2) / D)
  have hΦ_tend : Tendsto Φ (𝓝[<] u) (𝓝 (Φ u)) := by
    have hcont : Continuous Φ :=
      Real.continuous_exp.comp (((continuous_id.sub continuous_const).pow 2).neg.div_const D)
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (measureReal_hittingTimeFOU_lt_le_of_forall_lt
    (hB.ae_continuous.mono fun _ hω ↦ continuous_fracOrnsteinUhlenbeckStd ε hω)
    (aemeasurable_processRunningMax_fracOrnsteinUhlenbeckStd hB hH.1 ε T) hu hΦ_tend
    fun v hv0 _ ↦ fou_borell_runningMax_le hB hH hε hT hv0.le).2

private lemma allTimeVarBound_pos_and_le {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) {T : ℝ≥0}
    (hT : (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ)) :
    0 < ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1))) ∧
      ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1))) ≤
        ε ^ 2 * (T : ℝ) ^ (2 * H + 1) := by
  have h4H1 : 0 < 4 * H + 1 := by linarith
  have h4H2 : 0 < 4 * H + 2 := by linarith
  have hTR_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  refine ⟨?_, ?_⟩
  · have h1 : 0 < (T : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos hTR_pos _
    have h2 : 0 ≤ (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1)) := by
      have : 0 < 2 * (2 * H + 1) := by linarith
      exact div_nonneg (Real.rpow_nonneg T.coe_nonneg _) this.le
    positivity
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
    have hTH_nn : 0 ≤ (T : ℝ) ^ (2 * H) := Real.rpow_nonneg T.coe_nonneg _
    rw [Real.rpow_add_one hTR_pos.ne' (2 * H)]
    have h_lin : 1 + (T : ℝ) / (2 * (2 * H + 1)) ≤ (T : ℝ) := by
      rw [div_le_iff₀ h4H1] at hT
      have h_div_le : (T : ℝ) / (2 * (2 * H + 1)) ≤ (T : ℝ) - 1 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    calc (T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H) * (T : ℝ) / (2 * (2 * H + 1))
        = (T : ℝ) ^ (2 * H) * (1 + (T : ℝ) / (2 * (2 * H + 1))) := by ring
      _ ≤ (T : ℝ) ^ (2 * H) * (T : ℝ) := mul_le_mul_of_nonneg_left h_lin hTH_nn

private lemma exp_borell_den_eq (H ε : ℝ) (T : ℝ≥0) (u M : ℝ) :
    Real.exp (-((u - M) ^ 2) /
        (2 * ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1))))) =
      Real.exp (-(u - M) ^ 2 /
        (2 * (ε ^ 2 * ((T : ℝ) ^ (2 * H) + (T : ℝ) ^ (2 * H + 1) / (2 * (2 * H + 1)))))) := by
  congr 2; ring

/-- **Repaired Theorem 1 (`\label{teo_prin}`, running-maximum tail bound)**:
for `H ∈ [1 / 2, 1]`, `0 < ε`, `(4 * H + 2) / (4 * H + 1) ≤ T` (in particular `6 / 5 ≤ T`),
and `u ≥ fouMeanBoundHigh H T ε`,
`P(sup_{t ∈ [0, T]} X^ε_t > u) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_H - c_H)`. -/
theorem theorem_one_runningMax_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Icc (1 / 2 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    (hT : (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ)) {u : ℝ}
    (hu : fouMeanBoundHigh H (T : ℝ) ε ≤ u) :
    P.real {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} ≤
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
        (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  have hH_ioc : H ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hH.1], hH.2⟩
  have hTR_pos : (0 : ℝ) < (T : ℝ) :=
    lt_of_lt_of_le (by have := hH_ioc.1; positivity) hT
  have hT_pos : 0 < T := NNReal.coe_pos.mp hTR_pos
  have hmean_le :
      ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤
        fouMeanBoundHigh H (T : ℝ) ε :=
    prop_one_a_le hB hH hε.le T
  obtain ⟨hV_pos, hV_le⟩ := allTimeVarBound_pos_and_le hH_ioc.1 hε hT
  have hbt := fou_borell_runningMax_le hB hH_ioc hε hT_pos (hmean_le.trans hu)
  have hbridge :=
    exp_fouExponentHigh_le_of_mean_var_le hH_ioc.1 hTR_pos hε hmean_le hu hV_pos hV_le
  exact (hbt.trans_eq (exp_borell_den_eq H ε T u _)).trans hbridge

/-- **Repaired Theorem 1 (`\label{teo_prin}`, hitting-time tail bound)**:
for `H ∈ [1 / 2, 1]`, `0 < ε`, `(4 * H + 2) / (4 * H + 1) ≤ T` (in particular `6 / 5 ≤ T`),
and `u ≥ fouMeanBoundHigh H T ε`,
`P(τ_u < T) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_H - c_H)`. -/
theorem theorem_one_hittingTime_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Icc (1 / 2 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    (hT : (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ)) {u : ℝ}
    (hu : fouMeanBoundHigh H (T : ℝ) ε ≤ u) :
    P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} ≤
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
        (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  have hH_ioc : H ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hH.1], hH.2⟩
  have hTR_pos : (0 : ℝ) < (T : ℝ) :=
    lt_of_lt_of_le (by have := hH_ioc.1; positivity) hT
  have hT_pos : 0 < T := NNReal.coe_pos.mp hTR_pos
  have hmean_lt :
      ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P <
        fouMeanBoundHigh H (T : ℝ) ε :=
    prop_one_a_lt hB hH hε hT_pos
  obtain ⟨hV_pos, hV_le⟩ := allTimeVarBound_pos_and_le hH_ioc.1 hε hT
  have hbt := fou_borell_hittingTime_le hB hH_ioc hε hT_pos (hmean_lt.trans_le hu)
  have hbridge :=
    exp_fouExponentHigh_le_of_mean_var_le hH_ioc.1 hTR_pos hε hmean_lt.le hu hV_pos hV_le
  exact (hbt.trans_eq (exp_borell_den_eq H ε T u _)).trans hbridge

/-- **Repaired Theorem 2 (`\label{teo_prin_2}`, running-maximum tail bound for all `H ∈ (0, 1]`)**:
for all `H ∈ (0, 1]`, `0 < ε`, `(4 * H + 2) / (4 * H + 1) ≤ T` (in particular `6 / 5 ≤ T`),
and `u ≥ fouMeanBoundAllRepaired H T ε`,
`P(sup_{t ∈ [0, T]} X^ε_t > u) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_{H,rep} - c_{H,rep})`. -/
theorem theorem_two_runningMax_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    (hT : (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ)) {u : ℝ}
    (hu : fouMeanBoundAllRepaired H (T : ℝ) ε ≤ u) :
    P.real {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} ≤
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
        (u / ε) * fouCoeffBAllRepaired H (T : ℝ) - fouCoeffCAllRepaired H (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  have hTR_pos : (0 : ℝ) < (T : ℝ) :=
    lt_of_lt_of_le (by have := hH.1; positivity) hT
  have hT_pos : 0 < T := NNReal.coe_pos.mp hTR_pos
  have hmean_le :
      ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤
        fouMeanBoundAllRepaired H (T : ℝ) ε :=
    prop_one_b_repaired_le hB hH hε.le T
  obtain ⟨hV_pos, hV_le⟩ := allTimeVarBound_pos_and_le hH.1 hε hT
  have hbt := fou_borell_runningMax_le hB hH hε hT_pos (hmean_le.trans hu)
  have hbridge := exp_fouExponentAllRepaired_le_of_mean_var_le hTR_pos hε hV_pos hV_le hmean_le hu
  exact (hbt.trans_eq (exp_borell_den_eq H ε T u _)).trans hbridge

/-- **Repaired Theorem 2 (`\label{teo_prin_2}`, hitting-time tail bound for all `H ∈ (0, 1]`)**:
for all `H ∈ (0, 1]`, `0 < ε`, `(4 * H + 2) / (4 * H + 1) ≤ T` (in particular `6 / 5 ≤ T`),
and `u ≥ fouMeanBoundAllRepaired H T ε`,
`P(τ_u < T) ≤ exp (-(u / ε)^2 * a_H + (u / ε) * b_{H,rep} - c_{H,rep})`. -/
theorem theorem_two_hittingTime_le (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    (hT : (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ)) {u : ℝ}
    (hu : fouMeanBoundAllRepaired H (T : ℝ) ε ≤ u) :
    P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} ≤
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
        (u / ε) * fouCoeffBAllRepaired H (T : ℝ) - fouCoeffCAllRepaired H (T : ℝ)) := by
  have := hB.isProbabilityMeasure
  have hTR_pos : (0 : ℝ) < (T : ℝ) :=
    lt_of_lt_of_le (by have := hH.1; positivity) hT
  have hT_pos : 0 < T := NNReal.coe_pos.mp hTR_pos
  have hmean_le :
      ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P ≤
        fouMeanBoundAllRepaired H (T : ℝ) ε :=
    prop_one_b_repaired_le hB hH hε.le T
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · rw [← fouExponentAllRepaired_eq hTR_pos hε (fouMeanBoundAllRepaired H (T : ℝ) ε)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero]
    exact measureReal_le_one
  · obtain ⟨hV_pos, hV_le⟩ := allTimeVarBound_pos_and_le hH.1 hε hT
    have hbt := fou_borell_hittingTime_le hB hH hε hT_pos (hmean_le.trans_lt hu_lt)
    have hbridge := exp_fouExponentAllRepaired_le_of_mean_var_le hTR_pos hε hV_pos hV_le hmean_le hu
    exact (hbt.trans_eq (exp_borell_den_eq H ε T u _)).trans hbridge

/-- **Strict-threshold corollary of Repaired Theorem 2** matching the strict inequality
`u > fouMeanBoundAllRepaired H T ε` of line 491. -/
theorem theorem_two_hittingTime_le_of_gt (hB : IsFractionalBrownianMotion H B P)
    (hH : H ∈ Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {T : ℝ≥0}
    (hT : (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ)) {u : ℝ}
    (hu : fouMeanBoundAllRepaired H (T : ℝ) ε < u) :
    P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} ≤
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
        (u / ε) * fouCoeffBAllRepaired H (T : ℝ) - fouCoeffCAllRepaired H (T : ℝ)) :=
  theorem_two_hittingTime_le hB hH hε hT hu.le

end RepairedHittingBounds

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Joint intended-domain non-vacuity witness for Theorem 1 (`H = 3 / 4 ∈ [1 / 2, 1]`)**:
there exists a genuine continuous fractional Brownian motion `B` with strictly non-Markovian
superdiffusive Hurst parameter `H = 3 / 4`, horizon `T = 2 ≥ (4 * H + 2) / (4 * H + 1) = 5 / 4`,
noise intensity `ε = 1`, and level `u = 10` satisfying all hypotheses of
`theorem_one_hittingTime_le` jointly and yielding a strictly nontrivial tail upper bound `< 1`. -/
theorem nonvacuity_theorem_one_superdiffusive :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → Ω → ℝ),
      let H : ℝ := 3 / 4
      let T : ℝ≥0 := 2
      let ε : ℝ := 1
      let u : ℝ := 10
      IsFractionalBrownianMotion H B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      H ∈ Icc (1 / 2 : ℝ) 1 ∧
      (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ) ∧
      0 < ε ∧
      fouMeanBoundHigh H (T : ℝ) ε < u ∧
      P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} ≤
        Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
        (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) < 1 := by
  obtain ⟨P, hP, B, hB, hcont, _⟩ :=
    ProbabilityTheory.exists_continuous_isFractionalBrownianMotion (H := 3 / 4)
      (by norm_num) (by norm_num)
  have hu_gt : fouMeanBoundHigh (3 / 4) ((2 : ℝ≥0) : ℝ) 1 < 10 := by
    rw [fouMeanBoundHigh_apply, NNReal.coe_ofNat]
    have h2H : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsqrt : √(2 / Real.pi) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_d2]))
    nlinarith [Real.rpow_pos_of_pos (zero_lt_two : (0 : ℝ) < 2) (3 / 4 : ℝ),
      Real.sqrt_nonneg (2 / Real.pi)]
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, B, hB, hcont, by norm_num, by norm_num, one_pos,
    hu_gt, ?_, ?_⟩
  · exact theorem_one_hittingTime_le hB (by norm_num) one_pos (by norm_num) hu_gt.le
  · rw [← exp_fouExponentHigh_eq (by norm_num) (by norm_num) one_pos 10, Real.exp_lt_one_iff]
    have hnum_pos : 0 < (10 - fouMeanBoundHigh (3 / 4) ((2 : ℝ≥0) : ℝ) 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr hu_gt)
    have hden_pos : 0 < 2 * 1 ^ 2 * ((2 : ℝ≥0) : ℝ) ^ (2 * (3 / 4 : ℝ) + 1) := by
      have : 0 < ((2 : ℝ≥0) : ℝ) ^ (2 * (3 / 4 : ℝ) + 1) :=
        Real.rpow_pos_of_pos (by norm_num) _
      positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos

/-- **Joint intended-domain non-vacuity witness for Theorem 2 (`H = 1 / 4 ∈ (0, 1 / 2)`)**:
there exists a genuine continuous fractional Brownian motion `B` with strictly non-Markovian
subdiffusive Hurst parameter `H = 1 / 4`, horizon `T = 2 ≥ (4 * H + 2) / (4 * H + 1) = 3 / 2`,
noise intensity `ε = 1`, and level `u = 100` satisfying all hypotheses of
`theorem_two_hittingTime_le` jointly and yielding a strictly nontrivial tail upper bound `< 1`. -/
theorem nonvacuity_theorem_two_subdiffusive :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → Ω → ℝ),
      let H : ℝ := 1 / 4
      let T : ℝ≥0 := 2
      let ε : ℝ := 1
      let u : ℝ := 100
      IsFractionalBrownianMotion H B P ∧
      (∀ ω, Continuous (B · ω)) ∧
      H ∈ Ioc (0 : ℝ) 1 ∧
      (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ) ∧
      0 < ε ∧
      fouMeanBoundAllRepaired H (T : ℝ) ε < u ∧
      P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} ≤
        Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBAllRepaired H (T : ℝ) - fouCoeffCAllRepaired H (T : ℝ)) ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
        (u / ε) * fouCoeffBAllRepaired H (T : ℝ) - fouCoeffCAllRepaired H (T : ℝ)) < 1 := by
  obtain ⟨P, hP, B, hB, hcont, _⟩ :=
    ProbabilityTheory.exists_continuous_isFractionalBrownianMotion (H := 1 / 4)
      (by norm_num) (by norm_num)
  have hu_gt : fouMeanBoundAllRepaired (1 / 4) ((2 : ℝ≥0) : ℝ) 1 < 100 := by
    rw [fouMeanBoundAllRepaired_apply, NNReal.coe_ofNat]
    have hsqrt_qtr : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2H : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hsqrt : √(2 / Real.pi) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_d2]))
    have hterm : √(2 / Real.pi) * 2 / (1 / 4 + 1) ≤ 2 := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    rw [hsqrt_qtr]
    nlinarith [Real.rpow_pos_of_pos (zero_lt_two : (0 : ℝ) < 2) (1 / 4 : ℝ)]
  refine ⟨ℝ≥0 → ℝ, inferInstance, P, hP, B, hB, hcont, by norm_num, by norm_num, one_pos,
    hu_gt, ?_, ?_⟩
  · exact theorem_two_hittingTime_le hB (by norm_num) one_pos (by norm_num) hu_gt.le
  · rw [← fouExponentAllRepaired_eq (by norm_num) one_pos 100, Real.exp_lt_one_iff]
    have hnum_pos : 0 < (100 - fouMeanBoundAllRepaired (1 / 4) ((2 : ℝ≥0) : ℝ) 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr hu_gt)
    have hden_pos : 0 < 2 * 1 ^ 2 * ((2 : ℝ≥0) : ℝ) ^ (2 * (1 / 4 : ℝ) + 1) := by
      have : 0 < ((2 : ℝ≥0) : ℝ) ^ (2 * (1 / 4 : ℝ) + 1) :=
        Real.rpow_pos_of_pos (by norm_num) _
      positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos

end NonVacuityWitnesses

end Papers.arxiv_2408_08240
