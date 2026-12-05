module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zih-Syuan Huang, Ching-pei Lee,
   "Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for
   Training Structured Neural Network", arXiv:2403.14398 (v1), https://arxiv.org/abs/2403.14398.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2403_14398.Defs

import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RAMDA Stationarity and Active Manifold Identification (`arXiv:2403.14398v1`)

This module formalizes the stochastic convergence, stationarity, and finite-iteration active
manifold identification theory of RAMDA (Algorithm 1) from Zih-Syuan Huang and Ching-pei Lee,
*Regularized Adaptive Momentum Dual Averaging with an Efficient Inexact Subproblem Solver for
Training Structured Neural Network*, `arXiv:2403.14398v1` (2024). All declarations reside in
`namespace Papers.arxiv_2403_14398` under standard Lean axioms.

## Source correspondence

* `ramda.tex`:681–683, 1208–1210: `hasLipschitzGrad_expectedLoss`,
  `continuous_expectedHadamardSq`.
* `\label{eq:normchange}` (`ramda.tex`:698, 1229–1258): `tendsto_ramdaMomentum_of_tendsto`,
  `tendsto_W_of_mem_ramdaConvergentEvent`.
* `\label{eq:convU}`, `\label{eq:convV}` (`ramda.tex`:1260–1295, 1321–1345):
  `not_summable_ramdaWeight`, `tendsto_ramdaAlpha_atTop`,
  `memLp_two_and_integral_norm_sq_le_sqrt`,
  `memLp_two_hadamardSq_and_integral_sq_le`, `isMartingaleDifference_ramdaGradDiff`,
  `ae_tendsto_ramdaGradAccum_tracking_zero`,
  `ae_tendsto_ramdaGradAccum_div_alpha_on_convergent_event`,
  `ae_tendsto_ramdaSqAccum_div_alpha_on_convergent_event`,
  `ae_tendsto_ramdaPrecond_div_alpha_zero`.
* `\label{eq:firstorder}` (`ramda.tex`:1298–1305): `hasLipschitzGrad_ramdaSmoothPart`,
  `mem_innerLimitingSubdiff_psi_of_subproblem`,
  `mem_innerLimitingSubdiff_compositeObjective_of_subproblem`.
* `\label{thm:stationary}` (`ramda.tex`:676–699, 1204–1357):
  `ramda_stationary_of_convergent_event`, `ramda_stationary_of_convergent_event_cond`,
  `ramda_stationarySet_nonempty`, `ramda_stationary_without_drift_rate`.
* `\label{thm:identify}` (`ramda.tex`:746–765, 1359–1498):
  `ae_tendsto_infDist_compositeObjective_zero`, `ae_mem_manifold_of_ramdaConvergentEvent`,
  `ramda_active_manifold_identification`, `ramda_active_manifold_identification_of_c_ne_zero`.

## Formalization Notes

See `README.md#formalization-notes` (Eq. (14) at `ramda.tex`:1265 omits `∘ ∇f_{ξ_t}` in the
`U^t / α_t` update; Theorem 2 drops the redundant assumption that `stationarySet f ψ` is nonempty
since `wBar ∈ stationarySet f ψ` is proved directly; Theorem 3 drops the redundant outer
semicontinuity assumption on `innerLimitingSubdiff ψ` at `wBar` since relative-interior
nondegeneracy already implies stationarity at `wBar`).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2403_14398

/-! ### Expectation Smoothness and Second-Moment Continuity -/

section ExpectationSmoothness

/-- Expected loss `expectedLoss ν fLoss` inherits `L`-Lipschitz Fréchet gradient
`w ↦ ∫ ξ, gradLoss ξ w ∂ν` whenever `fLoss ξ` has `L`-Lipschitz gradient `gradLoss ξ` a.s. -/
theorem hasLipschitzGrad_expectedLoss {Ξ H : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : ℝ} {fLoss : Ξ → H → ℝ} {gradLoss : Ξ → H → H}
    (hsmooth : ∀ᵐ ξ ∂ν, TauCeti.HasLipschitzGrad L (fLoss ξ) (gradLoss ξ))
    (hf_int : ∀ w, Integrable (fun ξ ↦ fLoss ξ w) ν)
    (hg_int : ∀ w, Integrable (fun ξ ↦ gradLoss ξ w) ν) :
    TauCeti.HasLipschitzGrad L (expectedLoss ν fLoss) (fun w ↦ ∫ ξ, gradLoss ξ w ∂ν) := by
  obtain ⟨_, hξ₀⟩ := hsmooth.exists
  refine ⟨hξ₀.nonneg, fun w ↦ ?_, fun x y ↦ ?_⟩
  · let bound : Ξ → ℝ := fun ξ ↦ ‖gradLoss ξ w‖ + L / 2
    have h_lip : ∀ᵐ ξ ∂ν, ∀ x ∈ Metric.ball w 1, ‖fLoss ξ x - fLoss ξ w‖ ≤ bound ξ * ‖x - w‖ := by
      filter_upwards [hsmooth] with ξ hξ x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hxw_sq : ‖x - w‖ ^ 2 ≤ 1 * ‖x - w‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg (x - w))
      have hL := hξ.nonneg
      rw [Real.norm_eq_abs]
      calc |fLoss ξ x - fLoss ξ w|
          = |(fLoss ξ x - fLoss ξ w - ⟪gradLoss ξ w, x - w⟫) + ⟪gradLoss ξ w, x - w⟫| := by
            congr 1; ring
        _ ≤ L / 2 * ‖x - w‖ ^ 2 + ‖gradLoss ξ w‖ * ‖x - w‖ :=
            (abs_add_le _ _).trans (add_le_add (hξ.abs_sub_sub_inner_le w x)
              (abs_real_inner_le_norm _ _))
        _ ≤ L / 2 * (1 * ‖x - w‖) + ‖gradLoss ξ w‖ * ‖x - w‖ := by gcongr
        _ = bound ξ * ‖x - w‖ := by dsimp only [bound]; ring
    have hmain := (hasFDerivAt_integral_of_dominated_loc_of_lip' (Metric.ball_mem_nhds w one_pos)
      (fun x _ ↦ (hf_int x).aestronglyMeasurable) (hf_int w)
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable (hg_int w).aestronglyMeasurable)
      h_lip ((hg_int w).norm.add (integrable_const (L / 2)))
      (hsmooth.mono fun _ hξ ↦ hξ.hasFDerivAt w)).2
    rw [(innerSL ℝ : H →L[ℝ] (H →L[ℝ] ℝ)).integral_comp_comm (hg_int w)] at hmain
    exact hmain.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by rw [expectedLoss_apply])
  · calc ‖(∫ ξ, gradLoss ξ x ∂ν) - ∫ ξ, gradLoss ξ y ∂ν‖
        = ‖∫ ξ, gradLoss ξ x - gradLoss ξ y ∂ν‖ := by rw [integral_sub (hg_int x) (hg_int y)]
      _ ≤ ∫ ξ, ‖gradLoss ξ x - gradLoss ξ y‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ξ, L * ‖x - y‖ ∂ν := integral_mono_ae ((hg_int x).sub (hg_int y)).norm
          (integrable_const _) (hsmooth.mono fun _ hξ ↦ hξ.lipschitz x y)
      _ = L * ‖x - y‖ := by simp [measureReal_def]

/-- Continuity of `hadamardSq` on `EuclideanSpace ℝ ι`. -/
theorem continuous_hadamardSq {ι : Type*} [Finite ι] :
    Continuous (hadamardSq : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  have heq : (hadamardSq : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
      fun u ↦ Optimization.hadamardProd u u := funext hadamardSq_def
  rw [heq]
  exact Optimization.continuous_hadamardProd.comp (continuous_id.prodMk continuous_id)

/-- Under samplewise `L`-Lipschitz gradients and finite second moment at `w₀`, the expected
Hadamard-square map `w ↦ ∫ ξ, hadamardSq (gradLoss ξ w) ∂ν` is continuous on `EuclideanSpace`. -/
theorem continuous_expectedHadamardSq {Ξ ι : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [Fintype ι] {L : ℝ} {fLoss : Ξ → EuclideanSpace ℝ ι → ℝ}
    {gradLoss : Ξ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {w₀ : EuclideanSpace ℝ ι}
    (hsmooth : ∀ᵐ ξ ∂ν, TauCeti.HasLipschitzGrad L (fLoss ξ) (gradLoss ξ))
    (hg_meas : ∀ w, AEStronglyMeasurable (fun ξ ↦ gradLoss ξ w) ν)
    (hg_L2 : MemLp (fun ξ ↦ gradLoss ξ w₀) 2 ν) :
    Continuous (fun w ↦ ∫ ξ, hadamardSq (gradLoss ξ w) ∂ν) := by
  have hg_L2_all : ∀ w, MemLp (fun ξ ↦ gradLoss ξ w) 2 ν := fun w ↦ by
    refine (hg_L2.norm.add (memLp_const (L * ‖w - w₀‖))).mono (hg_meas w) ?_
    filter_upwards [hsmooth] with ξ hξ
    have htri : ‖gradLoss ξ w‖ ≤ ‖gradLoss ξ w₀‖ + ‖gradLoss ξ w - gradLoss ξ w₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le (gradLoss ξ w₀) (gradLoss ξ w - gradLoss ξ w₀)
    have hle : ‖gradLoss ξ w‖ ≤ ‖gradLoss ξ w₀‖ + L * ‖w - w₀‖ :=
      htri.trans (add_le_add le_rfl (hξ.lipschitz w w₀))
    simpa only [Pi.add_apply, Real.norm_of_nonneg ((norm_nonneg _).trans hle)] using hle
  have hsq_int : ∀ w, Integrable (fun ξ ↦ hadamardSq (gradLoss ξ w)) ν := fun w ↦
    ((hg_L2_all w).integrable_norm_pow two_ne_zero).mono'
      (continuous_hadamardSq.comp_aestronglyMeasurable (hg_meas w))
      (Eventually.of_forall fun ξ ↦ norm_hadamardSq_le_norm_sq (gradLoss ξ w))
  rw [continuous_iff_continuousAt]
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 2 * ∫ ξ, ‖gradLoss ξ y‖ ∂ν
  have hM_nn : 0 ≤ M := mul_nonneg zero_le_two (integral_nonneg fun _ ↦ norm_nonneg _)
  obtain ⟨_, hξ₀⟩ := hsmooth.exists
  have hL := hξ₀.nonneg
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1
    (by fun_prop : ContinuousAt (fun r : ℝ ↦ (M + L * r) * (L * r)) 0) ε hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hy_int1 : Integrable (fun ξ ↦ gradLoss ξ y) ν := (hg_L2_all y).integrable one_le_two
  have hcalc : ‖(∫ ξ, hadamardSq (gradLoss ξ x) ∂ν) - ∫ ξ, hadamardSq (gradLoss ξ y) ∂ν‖ ≤
      (M + L * ‖x - y‖) * (L * ‖x - y‖) := by
    calc ‖(∫ ξ, hadamardSq (gradLoss ξ x) ∂ν) - ∫ ξ, hadamardSq (gradLoss ξ y) ∂ν‖
        = ‖∫ ξ, hadamardSq (gradLoss ξ x) - hadamardSq (gradLoss ξ y) ∂ν‖ := by
          rw [integral_sub (hsq_int x) (hsq_int y)]
      _ ≤ ∫ ξ, ‖hadamardSq (gradLoss ξ x) - hadamardSq (gradLoss ξ y)‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, (2 * ‖gradLoss ξ y‖ + L * ‖x - y‖) * (L * ‖x - y‖) ∂ν := by
          refine integral_mono_ae ((hsq_int x).sub (hsq_int y)).norm
            (((hy_int1.norm.const_mul 2).add (integrable_const _)).mul_const _) ?_
          filter_upwards [hsmooth] with ξ hξ
          have htri : ‖gradLoss ξ x‖ ≤ ‖gradLoss ξ y‖ + ‖gradLoss ξ x - gradLoss ξ y‖ := by
            simpa only [add_sub_cancel] using
              norm_add_le (gradLoss ξ y) (gradLoss ξ x - gradLoss ξ y)
          have hx_le : ‖gradLoss ξ x‖ ≤ ‖gradLoss ξ y‖ + L * ‖x - y‖ :=
            htri.trans (add_le_add le_rfl (hξ.lipschitz x y))
          calc ‖hadamardSq (gradLoss ξ x) - hadamardSq (gradLoss ξ y)‖
              ≤ (‖gradLoss ξ x‖ + ‖gradLoss ξ y‖) * ‖gradLoss ξ x - gradLoss ξ y‖ :=
                norm_hadamardSq_sub_le _ _
            _ ≤ (‖gradLoss ξ y‖ + L * ‖x - y‖ + ‖gradLoss ξ y‖) * (L * ‖x - y‖) :=
                mul_le_mul (add_le_add hx_le le_rfl) (hξ.lipschitz x y)
                  (norm_nonneg _) (by positivity)
            _ = (2 * ‖gradLoss ξ y‖ + L * ‖x - y‖) * (L * ‖x - y‖) := by ring
      _ = (M + L * ‖x - y‖) * (L * ‖x - y‖) := by
          rw [integral_mul_const, integral_add (hy_int1.norm.const_mul 2) (integrable_const _),
            integral_const_mul]
          simp [M, measureReal_def]
  have h0_eval := hδ_lt
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (x - y))]; exact hx)
  rw [Real.dist_eq, mul_zero, add_zero, mul_zero, sub_zero,
    abs_of_nonneg (mul_nonneg (add_nonneg hM_nn (by positivity)) (by positivity))] at h0_eval
  exact hcalc.trans_lt h0_eval

end ExpectationSmoothness

/-! ### Momentum Iterate Convergence -/

section MomentumConvergence

/-- Deterministic pathwise convergence of the RAMDA primal momentum averaging recursion: whenever
`c t ∈ [0, 1]`, `¬ Summable c`, `W (t + 1) = ramdaMomentumStep (c t) (W t) (WHat t)`, and
`WHat t → wBar`, the averaged sequence `W t` also converges to `wBar`. -/
theorem tendsto_ramdaMomentum_of_tendsto {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℕ → ℝ} {W WHat : ℕ → E} {wBar : E}
    (hc_mem : ∀ t, c t ∈ Set.Icc (0 : ℝ) 1) (hc_ns : ¬ Summable c)
    (hW : ∀ᶠ t in atTop, W (t + 1) = ramdaMomentumStep (c t) (W t) (WHat t))
    (hWHat : Tendsto WHat atTop (𝓝 wBar)) :
    Tendsto W atTop (𝓝 wBar) :=
  ProbabilityTheory.tendsto_tracking_of_tendsto (fun t ↦ (hc_mem t).1) hc_ns
    (Eventually.of_forall fun t ↦ (hc_mem t).2)
    (hW.mono fun _ ht ↦ by simpa only [ramdaMomentumStep_def] using ht) hWHat

/-- Along any sample path in `ramdaConvergentEvent WHat wBar` of an `IsRamdaTrajectory` with
`¬ Summable c`, the averaged iterates `W t s` converge to `wBar`. -/
theorem tendsto_W_of_mem_ramdaConvergentEvent {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {w₀ : EuclideanSpace ℝ ι} {εStab : ℝ}
    {η c εSeq : ℕ → ℝ} {G W WHat : ℕ → Ω → EuclideanSpace ℝ ι} {wBar : EuclideanSpace ℝ ι}
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) {s : Ω} (hs : s ∈ ramdaConvergentEvent WHat wBar) :
    Tendsto (fun t ↦ W t s) atTop (𝓝 wBar) :=
  tendsto_ramdaMomentum_of_tendsto htraj.c_mem hc_ns
    (Eventually.of_forall fun t ↦ htraj.update_W t s)
    (mem_ramdaConvergentEvent_iff.mp hs)

end MomentumConvergence

/-! ### Step-Schedule Divergence, Moment Bounds, and Dual-Averaging Tracking -/

section VarianceReduction

/-- If `η t > 0` for all `t` and `ramdaStepRatio η` is not summable, then `ramdaWeight η`
is not summable. -/
theorem not_summable_ramdaWeight {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hns : ¬ Summable (ramdaStepRatio η)) : ¬ Summable (ramdaWeight η) := by
  intro hsum
  have hw_pos := ramdaWeight_pos hη
  have hw_nn : ∀ t, 0 ≤ ramdaWeight η t := fun t ↦ (hw_pos t).le
  have hle : ∀ t, ramdaStepRatio η t ≤ (ramdaWeight η 0)⁻¹ * ramdaWeight η t := fun t ↦ by
    have hclock_ge : ramdaWeight η 0 ≤ ramdaAlpha η (t + 1) := by
      rw [ramdaAlpha_def, ← ProbabilityTheory.stepClock_one (ramdaWeight η)]
      exact ProbabilityTheory.stepClock_mono hw_nn (Nat.succ_le_succ (Nat.zero_le t))
    rw [ramdaStepRatio_apply, div_eq_mul_inv, mul_comm (ramdaWeight η 0)⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (hw_pos 0) hclock_ge) (hw_nn t)
  exact hns (Summable.of_nonneg_of_le (fun t ↦ by
    rw [ramdaStepRatio_apply]; exact div_nonneg (hw_nn t) (ramdaAlpha_succ_pos hη t).le)
    hle (hsum.mul_left (ramdaWeight η 0)⁻¹))

/-- If `η t > 0` for all `t` and `ramdaStepRatio η` is not summable, then `ramdaAlpha η`
diverges to `+∞`. -/
theorem tendsto_ramdaAlpha_atTop {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (hns : ¬ Summable (ramdaStepRatio η)) : Tendsto (ramdaAlpha η) atTop atTop := by
  rw [ramdaAlpha_def,
    ProbabilityTheory.tendsto_stepClock_atTop_iff_not_summable fun t ↦ (ramdaWeight_pos hη t).le]
  exact not_summable_ramdaWeight hη hns

/-- Fourth-moment bound implies second-moment membership and `∫ s, ‖g s‖ ^ 2 ∂μ ≤ Real.sqrt C`
on any probability space. -/
theorem memLp_two_and_integral_norm_sq_le_sqrt {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] {g : Ω → E} {C : ℝ}
    (hg4 : MemLp g 4 μ) (hbdd : ∫ s, ‖g s‖ ^ 4 ∂μ ≤ C) :
    MemLp g 2 μ ∧ ∫ s, ‖g s‖ ^ 2 ∂μ ≤ Real.sqrt C := by
  have hg2 : MemLp g 2 μ := hg4.mono_exponent (by norm_num)
  refine ⟨hg2, ?_⟩
  have h4_int : Integrable (fun s ↦ ‖g s‖ ^ 4) μ := hg4.integrable_norm_pow (by norm_num)
  have h2_int : Integrable (fun s ↦ ‖g s‖ ^ 2) μ := hg2.integrable_norm_pow two_ne_zero
  rcases le_or_gt C 0 with hC0 | hC_pos
  · have h4_ae0 : (fun s ↦ ‖g s‖ ^ 4) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) h4_int).mp
        (le_antisymm (hbdd.trans hC0) (integral_nonneg fun _ ↦ by positivity))
    have h2_ae0 : (fun s ↦ ‖g s‖ ^ 2) =ᵐ[μ] 0 := h4_ae0.mono fun s hs ↦ by
      have : (‖g s‖ ^ 2) ^ 2 = 0 := by
        simpa only [Pi.zero_apply, show (‖g s‖ ^ 2) ^ 2 = ‖g s‖ ^ 4 by ring] using hs
      exact sq_eq_zero_iff.mp this
    rw [integral_congr_ae h2_ae0]; simp [Real.sqrt_eq_zero'.mpr hC0]
  · have hint := integral_mono (h2_int.const_mul (2 * Real.sqrt C))
      (h4_int.add (integrable_const C)) fun s ↦ by
        have hsqC : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC_pos.le
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g s‖ ^ 2 - Real.sqrt C)]
    simp only [Pi.add_apply] at hint
    rw [integral_const_mul, integral_add h4_int (integrable_const C), integral_const] at hint
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
    have h2C : 2 * Real.sqrt C * ∫ s, ‖g s‖ ^ 2 ∂μ ≤ 2 * Real.sqrt C * Real.sqrt C := by
      have hsqC : Real.sqrt C * Real.sqrt C = C := Real.mul_self_sqrt hC_pos.le
      linarith
    exact le_of_mul_le_mul_left h2C (by positivity)

/-- Fourth-moment integrability of `g` implies `MemLp` exponent `2` and second-moment bound `C`
for the Hadamard square `s ↦ hadamardSq (g s)`. -/
theorem memLp_two_hadamardSq_and_integral_sq_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Fintype ι] {g : Ω → EuclideanSpace ℝ ι} {C : ℝ}
    (hg4 : MemLp g 4 μ) (hbdd : ∫ s, ‖g s‖ ^ 4 ∂μ ≤ C) :
    MemLp (fun s ↦ hadamardSq (g s)) 2 μ ∧ ∫ s, ‖hadamardSq (g s)‖ ^ 2 ∂μ ≤ C := by
  have h4_int : Integrable (fun s ↦ ‖g s‖ ^ 4) μ := hg4.integrable_norm_pow (by norm_num)
  have hmeas := continuous_hadamardSq.comp_aestronglyMeasurable hg4.aestronglyMeasurable
  have hnorm_sq_le : ∀ s, ‖hadamardSq (g s)‖ ^ 2 ≤ ‖g s‖ ^ 4 := fun s ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_hadamardSq_le_norm_sq _) 2).trans_eq (by ring)
  have hsq_int : Integrable (fun s ↦ ‖hadamardSq (g s)‖ ^ 2) μ := by
    refine h4_int.mono (hmeas.norm.pow 2) (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    exact hnorm_sq_le s
  exact ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hsq_int,
    (integral_mono hsq_int h4_int hnorm_sq_le).trans hbdd⟩

private lemma condExp_four_implies_integral_le {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] [NormedAddCommGroup E] (hm : m ≤ mΩ)
    {g : Ω → E} {C : ℝ} (hg4 : MemLp g 4 μ)
    (hcond : μ[fun s ↦ ‖g s‖ ^ 4 | m] ≤ᵐ[μ] fun _ ↦ C) :
    ∫ s, ‖g s‖ ^ 4 ∂μ ≤ C := by
  have _ := hg4.integrable_norm_pow (by norm_num)
  calc ∫ s, ‖g s‖ ^ 4 ∂μ
      = ∫ s, (μ[fun s' ↦ ‖g s'‖ ^ 4 | m]) s ∂μ := (integral_condExp hm).symm
    _ ≤ ∫ _ : Ω, C ∂μ := integral_mono_ae integrable_condExp (integrable_const C) hcond
    _ = C := by simp [measureReal_def]

private lemma condExp_diff_martingale_and_sq_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {X Y : ℕ → Ω → E} {B : ℝ}
    (hX_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (X t))
    (hY_meas : ∀ t, StronglyMeasurable[ℱ t] (Y t))
    (hX_L2 : ∀ t, MemLp (X t) 2 μ) (hce : ∀ t, μ[X t | ℱ t] =ᵐ[μ] Y t)
    (hX_bdd : ∀ t, ∫ s, ‖X t s‖ ^ 2 ∂μ ≤ B) :
    IsMartingaleDifference (fun t s ↦ X t s - Y t s) ℱ μ ∧
      (∀ t, MemLp (fun s ↦ X t s - Y t s) 2 μ) ∧
      ∀ t, ∫ s, ‖X t s - Y t s‖ ^ 2 ∂μ ≤ 4 * B := by
  have hX_int : ∀ t, Integrable (X t) μ := fun t ↦ (hX_L2 t).integrable one_le_two
  have hY_L2 : ∀ t, MemLp (Y t) 2 μ := fun t ↦ ((hX_L2 t).condExp one_le_two).ae_eq (hce t)
  have hY_int : ∀ t, Integrable (Y t) μ := fun t ↦ integrable_condExp.congr (hce t)
  have hmd : IsMartingaleDifference (fun t s ↦ X t s - Y t s) ℱ μ := by
    refine isMartingaleDifference_iff.mpr ⟨fun t ↦ ?_, fun t ↦ (hX_int t).sub (hY_int t), ?_⟩
    · exact (hX_meas t).sub ((hY_meas t).mono (ℱ.mono (Nat.le_succ t)))
    · intro t
      change μ[X t - Y t | ℱ t] =ᵐ[μ] 0
      have hsub := condExp_sub (hX_int t) (hY_int t) (ℱ t)
      have hsame := condExp_of_stronglyMeasurable (ℱ.le t) (hY_meas t) (hY_int t)
      filter_upwards [hsub, hce t] with s hs hc
      simp only [Pi.sub_apply, Pi.zero_apply] at hs hc ⊢
      rw [hs, hc, hsame, sub_self]
  refine ⟨hmd, fun t ↦ (hX_L2 t).sub (hY_L2 t), fun t ↦ ?_⟩
  have hX2 := (hX_L2 t).integrable_norm_pow two_ne_zero
  have hY2 := (hY_L2 t).integrable_norm_pow two_ne_zero
  have hY_sq : ∫ s, ‖Y t s‖ ^ 2 ∂μ ≤ B := by
    have heq : ∫ s, ‖Y t s‖ ^ 2 ∂μ = ∫ s, ‖(μ[X t | ℱ t]) s‖ ^ (2 : ℝ) ∂μ :=
      integral_congr_ae ((hce t).mono fun s hs ↦ by dsimp only; rw [hs, Real.rpow_two])
    rw [heq]
    have hXr : Integrable (fun s ↦ ‖X t s‖ ^ (2 : ℝ)) μ := by simpa only [Real.rpow_two] using hX2
    exact (integral_norm_condExp_rpow_le (m := ℱ t) (by norm_num : (1 : ℝ) ≤ 2) hXr).trans
      (by simpa only [Real.rpow_two] using hX_bdd t)
  have hint := integral_mono (((hX_L2 t).sub (hY_L2 t)).integrable_norm_pow two_ne_zero)
    ((hX2.const_mul 2).add (hY2.const_mul 2)) fun s ↦ by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (X t s) (Y t s)) 2
      dsimp only [Pi.add_apply, Pi.sub_apply]
      nlinarith [sq_nonneg (‖X t s‖ - ‖Y t s‖)]
  simp only [Pi.add_apply, Pi.sub_apply] at hint
  rw [integral_add (hX2.const_mul 2) (hY2.const_mul 2), integral_const_mul,
    integral_const_mul] at hint
  linarith [hX_bdd t]

section VarianceDecls

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {ψ : EuclideanSpace ℝ ι → EReal} {w₀ : EuclideanSpace ℝ ι} {εStab C : ℝ} {η c εSeq : ℕ → ℝ}
  {G W WHat : ℕ → Ω → EuclideanSpace ℝ ι}

/-- Stochastic gradient noise `G t s - gradF (W t s)` is a square-integrable martingale
difference with uniformly bounded second moments `≤ 4 * Real.sqrt C`. -/
theorem isMartingaleDifference_ramdaGradDiff {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ}
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C) :
    IsMartingaleDifference (fun t s ↦ G t s - gradF (W t s)) ℱ μ ∧
      (∀ t, MemLp (fun s ↦ G t s - gradF (W t s)) 2 μ) ∧
      ∀ t, ∫ s, ‖G t s - gradF (W t s)‖ ^ 2 ∂μ ≤ 4 * Real.sqrt C :=
  condExp_diff_martingale_and_sq_le htraj.measurable_G
    (fun t ↦ hf.continuous_grad.comp_stronglyMeasurable (htraj.adapted_W t))
    (fun t ↦ (hG_L4 t).mono_exponent (by norm_num)) htraj.condExp_G fun t ↦
    (memLp_two_and_integral_norm_sq_le_sqrt (hG_L4 t)
      (condExp_four_implies_integral_le (ℱ.le t) (hG_L4 t) (hG_cond4 t))).2

/-- Global stochastic gradient tracking: under the drift-rate condition on
`W`, `(ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) - gradF (W t s) → 0`
and `- gradF (W (t + 1) s) → 0` almost surely. -/
theorem ae_tendsto_ramdaGradAccum_tracking_zero {f : EuclideanSpace ℝ ι → ℝ} {L : ℝ}
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0)) :
    (∀ᵐ s ∂μ, Tendsto (fun t ↦
        (ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) - gradF (W t s))
      atTop (𝓝 0)) ∧
    (∀ᵐ s ∂μ, Tendsto (fun t ↦
        (ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) -
          gradF (W (t + 1) s)) atTop (𝓝 0)) := by
  obtain ⟨hmd, hd_L2, hd_bdd⟩ := isMartingaleDifference_ramdaGradDiff htraj hf hG_L4 hG_cond4
  have hs_pos := ramdaWeight_pos htraj.eta_pos
  have hdrift : ∀ᵐ s ∂μ, Tendsto (fun t ↦
      (ProbabilityTheory.weightedAvgStepSize (ramdaWeight η) t)⁻¹ *
        ‖gradF (W (t + 1) s) - gradF (W t s)‖) atTop (𝓝 0) := by
    filter_upwards [hW_drift] with s hs
    refine squeeze_zero' (Eventually.of_forall fun t ↦ mul_nonneg (inv_nonneg.mpr
      (ProbabilityTheory.weightedAvgStepSize_nonneg (fun k ↦ (hs_pos k).le) t)) (norm_nonneg _))
      (Eventually.of_forall fun t ↦ ?_) (by simpa only [mul_zero] using hs.const_mul L)
    rw [← ramdaStepRatio_def]
    calc (ramdaStepRatio η t)⁻¹ * ‖gradF (W (t + 1) s) - gradF (W t s)‖
        ≤ (ramdaStepRatio η t)⁻¹ * (L * ‖W (t + 1) s - W t s‖) :=
          mul_le_mul_of_nonneg_left (hf.lipschitz _ _) (inv_nonneg.mpr (by
            rw [ramdaStepRatio_apply]; exact div_nonneg (hs_pos t).le
              (ramdaAlpha_succ_pos htraj.eta_pos t).le))
      _ = L * ((ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) := by ring
  simpa only [← ramdaAlpha_def] using
    ProbabilityTheory.ae_tendsto_weightedAvg_tracking_zero hs_pos
      (not_summable_ramdaWeight htraj.eta_pos hη_ns)
      (by simpa only [← ramdaStepRatio_def] using hη_sq)
      (V := fun t s ↦ ramdaGradAccum η (fun k ↦ G k s) t)
      (g := fun t s ↦ gradF (W t s)) hmd hd_L2 ⟨4 * Real.sqrt C, hd_bdd⟩
      (Eventually.of_forall fun _ ↦ ramdaGradAccum_zero _ _)
      (Eventually.of_forall fun _ t ↦ by rw [ramdaGradAccum_succ, add_sub_cancel]) hdrift

/-- Eventwise dual-averaging convergence for `ramdaGradAccum` without any drift-rate
condition: whenever `gradF (W t s) → gBar`, almost surely
`(ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) → gBar`. -/
theorem ae_tendsto_ramdaGradAccum_div_alpha_on_convergent_event {f : EuclideanSpace ℝ ι → ℝ}
    {L : ℝ} (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2) :
    ∀ᵐ s ∂μ, ∀ gBar : EuclideanSpace ℝ ι, Tendsto (fun t ↦ gradF (W t s)) atTop (𝓝 gBar) →
      Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1))
        atTop (𝓝 gBar) := by
  obtain ⟨hmd, hd_L2, hd_bdd⟩ := isMartingaleDifference_ramdaGradDiff htraj hf hG_L4 hG_cond4
  simpa only [← ramdaAlpha_def] using
    ProbabilityTheory.ae_tendsto_weightedAvg_on_convergent_event (ramdaWeight_pos htraj.eta_pos)
      (not_summable_ramdaWeight htraj.eta_pos hη_ns)
      (by simpa only [← ramdaStepRatio_def] using hη_sq)
      (V := fun t s ↦ ramdaGradAccum η (fun k ↦ G k s) t)
      (g := fun t s ↦ gradF (W t s)) hmd hd_L2 ⟨4 * Real.sqrt C, hd_bdd⟩
      (Eventually.of_forall fun _ ↦ ramdaGradAccum_zero _ _)
      (Eventually.of_forall fun _ t ↦ by rw [ramdaGradAccum_succ, add_sub_cancel])

/-- Eventwise convergence for the normalized Hadamard-square dual-averaging
accumulator when `μ[fun s ↦ hadamardSq (G t s) | ℱ t] =ᵐ[μ] fun s ↦ sqMomF (W t s)`. -/
theorem ae_tendsto_ramdaSqAccum_div_alpha_on_convergent_event
    {sqMomF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hsqMom_meas : ∀ t, StronglyMeasurable[ℱ t] (fun s ↦ sqMomF (W t s)))
    (hsqMom_eq : ∀ t, μ[fun s ↦ hadamardSq (G t s) | ℱ t] =ᵐ[μ] fun s ↦ sqMomF (W t s)) :
    ∀ᵐ s ∂μ, ∀ hBar : EuclideanSpace ℝ ι, Tendsto (fun t ↦ sqMomF (W t s)) atTop (𝓝 hBar) →
      Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ • ramdaSqAccum η (fun k ↦ G k s) (t + 1))
        atTop (𝓝 hBar) := by
  have hU_pair : ∀ t, MemLp (fun s ↦ hadamardSq (G t s)) 2 μ ∧
      ∫ s, ‖hadamardSq (G t s)‖ ^ 2 ∂μ ≤ C := fun t ↦
    memLp_two_hadamardSq_and_integral_sq_le (hG_L4 t)
      (condExp_four_implies_integral_le (ℱ.le t) (hG_L4 t) (hG_cond4 t))
  obtain ⟨hd_md, hd_L2, hd_bdd⟩ := condExp_diff_martingale_and_sq_le
    (fun t ↦ continuous_hadamardSq.comp_stronglyMeasurable (htraj.measurable_G t))
    hsqMom_meas (fun t ↦ (hU_pair t).1) hsqMom_eq (fun t ↦ (hU_pair t).2)
  simpa only [← ramdaAlpha_def] using
    ProbabilityTheory.ae_tendsto_weightedAvg_on_convergent_event (ramdaWeight_pos htraj.eta_pos)
      (not_summable_ramdaWeight htraj.eta_pos hη_ns)
      (by simpa only [← ramdaStepRatio_def] using hη_sq)
      (V := fun t s ↦ ramdaSqAccum η (fun k ↦ G k s) t)
      (g := fun t s ↦ sqMomF (W t s)) hd_md hd_L2 ⟨4 * C, hd_bdd⟩
      (Eventually.of_forall fun _ ↦ ramdaSqAccum_zero _ _)
      (Eventually.of_forall fun _ t ↦ by rw [ramdaSqAccum_succ, add_sub_cancel])

/-- Almost-sure decay of the normalized RAMDA preconditioner entries:
`|(ramdaAlpha η (t + 1))⁻¹ * ramdaPrecondDiag (U (t + 1) s) εStab i| ≤ M t` with `M t → 0`
almost surely under conditional fourth-moment boundedness of `G`. -/
theorem ae_tendsto_ramdaPrecond_div_alpha_zero
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2) :
    ∀ᵐ s ∂μ, ∃ M : ℕ → ℝ, (∀ t, 0 ≤ M t) ∧ Tendsto M atTop (𝓝 0) ∧
      ∀ t i, |(ramdaAlpha η (t + 1))⁻¹ *
        ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab i| ≤ M t := by
  let U_in : ℕ → Ω → EuclideanSpace ℝ ι := fun t s ↦ hadamardSq (G t s)
  let h_U : ℕ → Ω → EuclideanSpace ℝ ι := fun t s ↦ (μ[U_in t | ℱ t]) s
  let d_U : ℕ → Ω → EuclideanSpace ℝ ι := fun t s ↦ U_in t s - h_U t s
  have hU_pair : ∀ t, MemLp (U_in t) 2 μ ∧ ∫ s, ‖U_in t s‖ ^ 2 ∂μ ≤ C := fun t ↦
    memLp_two_hadamardSq_and_integral_sq_le (hG_L4 t)
      (condExp_four_implies_integral_le (ℱ.le t) (hG_L4 t) (hG_cond4 t))
  obtain ⟨hd_md, hd_L2, hd_bdd⟩ := condExp_diff_martingale_and_sq_le
    (fun t ↦ continuous_hadamardSq.comp_stronglyMeasurable (htraj.measurable_G t))
    (fun t ↦ stronglyMeasurable_condExp (m := ℱ t))
    (fun t ↦ (hU_pair t).1) (fun _ ↦ EventuallyEq.rfl) (fun t ↦ (hU_pair t).2)
  have hs_pos := ramdaWeight_pos htraj.eta_pos
  have hrm : ProbabilityTheory.IsRobbinsMonroStepSize (ramdaStepRatio η) := by
    simpa only [ramdaStepRatio_def] using
      ProbabilityTheory.isRobbinsMonroStepSize_weightedAvgStepSize (fun t ↦ (hs_pos t).le)
        (not_summable_ramdaWeight htraj.eta_pos hη_ns)
        (by simpa only [← ramdaStepRatio_def] using hη_sq)
  have hv_zero :=
    ProbabilityTheory.ae_tendsto_ruszczynski_noise_zero hrm hd_md hd_L2 ⟨4 * C, hd_bdd⟩
  let B : ℝ := max 0 ((C + 1) / 2)
  have hB_nn : 0 ≤ B := le_max_left 0 _
  have hh_ae_bdd : ∀ᵐ s ∂μ, ∀ t, ‖h_U t s‖ ≤ B := by
    rw [ae_all_iff]; intro t
    have h4_int := (hG_L4 t).integrable_norm_pow (by norm_num)
    have hmono := condExp_mono (m := ℱ t) ((hU_pair t).1.integrable one_le_two).norm
      ((h4_int.const_mul (1 / 2)).add (integrable_const (1 / 2)))
      (Eventually.of_forall fun s ↦ by
        dsimp only [Pi.add_apply]
        nlinarith [norm_hadamardSq_le_norm_sq (G t s), sq_nonneg (‖G t s‖ ^ 2 - 1)])
    have hlin := condExp_add (h4_int.const_mul (1 / 2)) (integrable_const (1 / 2)) (ℱ t)
    have hsmul := condExp_smul (m₀ := mΩ) (μ := μ) (1 / 2 : ℝ) (fun s ↦ ‖G t s‖ ^ 4) (ℱ t)
    have hconst := condExp_const (ℱ.le t) (1 / 2 : ℝ) (μ := μ)
    filter_upwards [norm_condExp_le (m := ℱ t) (U_in t), hmono, hlin, hsmul, hG_cond4 t] with
      s hn hm hl hs h4c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hn hm hl hs h4c
    have hle_half : ‖h_U t s‖ ≤ (C + 1) / 2 := by
      dsimp only [h_U]
      calc ‖(μ[U_in t | ℱ t]) s‖
          ≤ (μ[fun a ↦ ‖U_in t a‖ | ℱ t]) s := hn
        _ ≤ (μ[(fun x ↦ (1 / 2 : ℝ) * ‖G t x‖ ^ 4) + fun _ ↦ (1 / 2 : ℝ) | ℱ t]) s := hm
        _ = (1 / 2 : ℝ) * (μ[fun x ↦ ‖G t x‖ ^ 4 | ℱ t]) s + 1 / 2 := by
            rw [hl, hconst]; dsimp only; rw [← hs]; rfl
        _ ≤ (C + 1) / 2 := by linarith
    exact hle_half.trans (le_max_right 0 _)
  have hα_top := tendsto_ramdaAlpha_atTop htraj.eta_pos hη_ns
  filter_upwards [hv_zero, hh_ae_bdd] with s hvs hhs
  let Z : ℕ → EuclideanSpace ℝ ι := Nat.rec 0 fun t _ ↦
    (ramdaAlpha η (t + 1))⁻¹ • ramdaSqAccum η (fun k ↦ G k s) (t + 1)
  let v := fun t ↦ ProbabilityTheory.ruszczynskiNoise (ramdaStepRatio η) d_U t s
  let u : ℕ → EuclideanSpace ℝ ι := fun t ↦ Z t - v t
  have hu_bdd : ∀ t, ‖u t‖ ≤ B := fun t ↦ by
    induction t with
    | zero => simpa [u, Z, v] using hB_nn
    | succ k ih =>
      have hZ_rec : Z (k + 1) = (1 - ramdaStepRatio η k) • Z k +
          ramdaStepRatio η k • (h_U k s + d_U k s) := by
        simpa only [ramdaStepRatio_def, ramdaAlpha_def] using
          ProbabilityTheory.weightedAvg_succ_eq (V := fun m ↦ ramdaSqAccum η (fun j ↦ G j s) m)
            (G := fun m ↦ h_U m s + d_U m s) (Z := Z) hs_pos (ramdaSqAccum_zero _ _)
            (fun m ↦ by rw [ramdaSqAccum_succ]; dsimp only [U_in, d_U]; rw [add_sub_cancel])
            (fun _ ↦ by dsimp only [Z]; rw [ramdaAlpha_def]) k
      have hu_rec :
          u (k + 1) = (1 - ramdaStepRatio η k) • u k + ramdaStepRatio η k • h_U k s := by
        dsimp only [u, v]; rw [hZ_rec, ProbabilityTheory.ruszczynskiNoise_succ]; module
      have hγ_nn := hrm.nonneg k
      have h1_nn : 0 ≤ 1 - ramdaStepRatio η k := sub_nonneg.mpr (by
        rw [ramdaStepRatio_def]
        exact ProbabilityTheory.weightedAvgStepSize_le_one (fun j ↦ (hs_pos j).le) k)
      calc ‖u (k + 1)‖
          = ‖(1 - ramdaStepRatio η k) • u k + ramdaStepRatio η k • h_U k s‖ := by rw [hu_rec]
        _ ≤ (1 - ramdaStepRatio η k) * ‖u k‖ + ramdaStepRatio η k * ‖h_U k s‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1_nn, Real.norm_of_nonneg hγ_nn]
        _ ≤ (1 - ramdaStepRatio η k) * B + ramdaStepRatio η k * B :=
            add_le_add (mul_le_mul_of_nonneg_left ih h1_nn)
              (mul_le_mul_of_nonneg_left (hhs k) hγ_nn)
        _ = B := by ring
  obtain ⟨N, hN⟩ := Eventually.exists_forall_of_atTop
    (hvs.eventually (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) one_pos))
  let B' : ℝ := max (B + 1) (∑ t ∈ Finset.range (N + 1), ‖Z t‖)
  have hB'_nn : 0 ≤ B' := le_trans (by linarith) (le_max_left _ _)
  have hZ_bdd : ∀ t, ‖Z (t + 1)‖ ≤ B' := fun t ↦ by
    rcases le_or_gt N (t + 1) with htN | htN
    · have hv_lt : ‖v (t + 1)‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hN (t + 1) htN
      have htri : ‖Z (t + 1)‖ ≤ ‖u (t + 1)‖ + ‖v (t + 1)‖ := by
        simpa only [u, sub_add_cancel] using norm_add_le (u (t + 1)) (v (t + 1))
      exact (htri.trans (by linarith [hu_bdd (t + 1)])).trans (le_max_left _ _)
    · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
  let M : ℕ → ℝ := fun t ↦
    (ramdaAlpha η (t + 1)) ^ (-(2 / 3 : ℝ)) * B' ^ (1 / 3 : ℝ) +
      εStab * (ramdaAlpha η (t + 1))⁻¹
  refine ⟨M, fun t ↦ ?_, ?_, fun t i ↦ ?_⟩
  · have hα_pos := ramdaAlpha_succ_pos htraj.eta_pos t
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hB'_nn _))
      (mul_nonneg htraj.epsStab_pos.le (inv_nonneg.mpr hα_pos.le))
  · have hα1_top := hα_top.comp (tendsto_add_atTop_nat 1)
    dsimp only [M]
    simpa only [Function.comp_apply, zero_mul, mul_zero, add_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hα1_top).mul_const
        (B' ^ (1 / 3 : ℝ))).add ((tendsto_inv_atTop_zero.comp hα1_top).const_mul εStab)
  · have hα_pos := ramdaAlpha_succ_pos htraj.eta_pos t
    have hu_nn := ramdaSqAccum_nonneg (fun k ↦ (htraj.eta_pos k).le) (fun k ↦ G k s) (t + 1) i
    have hscaled_nn : 0 ≤ (ramdaAlpha η (t + 1))⁻¹ * ramdaSqAccum η (fun k ↦ G k s) (t + 1) i :=
      mul_nonneg (inv_nonneg.mpr hα_pos.le) hu_nn
    have hscaled_le :
        (ramdaAlpha η (t + 1))⁻¹ * ramdaSqAccum η (fun k ↦ G k s) (t + 1) i ≤ B' := by
      have hcoord : (ramdaAlpha η (t + 1))⁻¹ * ramdaSqAccum η (fun k ↦ G k s) (t + 1) i =
          Z (t + 1) i := by dsimp only [Z]; rw [PiLp.smul_apply, smul_eq_mul]
      rw [hcoord]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
        ((PiLp.norm_apply_le (Z (t + 1)) i).trans (hZ_bdd t)))
    have hrpow_id : (ramdaAlpha η (t + 1))⁻¹ *
        (ramdaSqAccum η (fun k ↦ G k s) (t + 1) i) ^ (1 / 3 : ℝ) =
        (ramdaAlpha η (t + 1)) ^ (-(2 / 3 : ℝ)) *
          ((ramdaAlpha η (t + 1))⁻¹ *
            ramdaSqAccum η (fun k ↦ G k s) (t + 1) i) ^ (1 / 3 : ℝ) := by
      have hmul : ramdaSqAccum η (fun k ↦ G k s) (t + 1) i = ramdaAlpha η (t + 1) *
          ((ramdaAlpha η (t + 1))⁻¹ * ramdaSqAccum η (fun k ↦ G k s) (t + 1) i) := by
        field_simp [hα_pos.ne']
      conv_lhs => rw [hmul]
      rw [Real.mul_rpow hα_pos.le hscaled_nn, ← mul_assoc]
      congr 1
      rw [← Real.rpow_neg_one, ← Real.rpow_add hα_pos]
      norm_num
    have hdiag_nn : 0 ≤ (ramdaAlpha η (t + 1))⁻¹ *
        ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab i := by
      rw [ramdaPrecondDiag_apply]
      exact mul_nonneg (inv_nonneg.mpr hα_pos.le)
        (add_nonneg (Real.rpow_nonneg hu_nn _) htraj.epsStab_pos.le)
    rw [abs_of_nonneg hdiag_nn, ramdaPrecondDiag_apply, mul_add]
    change (ramdaAlpha η (t + 1))⁻¹ *
        (ramdaSqAccum η (fun k ↦ G k s) (t + 1) i) ^ (1 / 3 : ℝ) +
        (ramdaAlpha η (t + 1))⁻¹ * εStab ≤ _
    rw [hrpow_id, mul_comm _ εStab]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hscaled_nn hscaled_le (by norm_num))
      (Real.rpow_nonneg hα_pos.le _)) le_rfl

end VarianceDecls

end VarianceReduction

/-! ### First-Order Subproblem Inclusion -/

section FirstOrderSubproblem

/-- The quadratic smooth part `ramdaSmoothPart w₀ v p` has `‖diagLin p‖`-Lipschitz Fréchet
gradient `ramdaSmoothGrad w₀ v p`. -/
theorem hasLipschitzGrad_ramdaSmoothPart {ι : Type*} [Fintype ι] (w₀ v : EuclideanSpace ℝ ι)
    (p : ι → ℝ) :
    TauCeti.HasLipschitzGrad ‖diagLin p‖ (ramdaSmoothPart w₀ v p) (ramdaSmoothGrad w₀ v p) := by
  refine ⟨norm_nonneg _, fun w ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [ramdaSmoothPart_def, ramdaSmoothGrad_def] using hasFDerivAt_quad_diagLin p w₀ v w
  · have hsub : ramdaSmoothGrad w₀ v p x - ramdaSmoothGrad w₀ v p y = diagLin p (x - y) := by
      rw [ramdaSmoothGrad_apply, ramdaSmoothGrad_apply, add_sub_add_left_eq_sub, ← map_sub]
      congr 1; abel
    rw [hsub]
    exact (diagLin p).le_opNorm (x - y)

/-- First-order inclusion for an approximate stationary point `wHat` of
`ramdaSubproblemObj ψ α w₀ v p`. -/
theorem mem_innerLimitingSubdiff_psi_of_subproblem {ι : Type*} [Fintype ι]
    {ψ : EuclideanSpace ℝ ι → EReal} {α : ℝ} (hα : 0 < α)
    {w₀ v wHat s : EuclideanSpace ℝ ι} {p : ι → ℝ} {εTol : ℝ}
    (hs_mem : s ∈ VariationalAnalysis.innerLimitingSubdiff (ramdaSubproblemObj ψ α w₀ v p) wHat)
    (hs_le : ‖s‖ ≤ εTol) :
    ∃ z : EuclideanSpace ℝ ι, ‖z‖ ≤ εTol ∧
      -(α⁻¹ • v + α⁻¹ • z + diagLin (α⁻¹ • p) (wHat - w₀)) ∈
        VariationalAnalysis.innerLimitingSubdiff ψ wHat := by
  have hobj_eq : ramdaSubproblemObj ψ α w₀ v p =
      TauCeti.erealCompositeObj (ramdaSmoothPart w₀ v p) (fun w ↦ (α : EReal) * ψ w) := by
    ext w; rw [ramdaSubproblemObj_apply, TauCeti.erealCompositeObj_def]
  rw [hobj_eq,
    VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad
      (hasLipschitzGrad_ramdaSmoothPart w₀ v p),
    VariationalAnalysis.innerLimitingSubdiff_smul_of_pos hα,
    Set.mem_smul_set_iff_inv_smul_mem₀ hα.ne'] at hs_mem
  refine ⟨-s, by rwa [norm_neg], ?_⟩
  have hrew : α⁻¹ • (s - ramdaSmoothGrad w₀ v p wHat) =
      -(α⁻¹ • v + α⁻¹ • (-s) + diagLin (α⁻¹ • p) (wHat - w₀)) := by
    rw [ramdaSmoothGrad_apply, smul_sub, smul_add, diagLin_smul]
    simp only [smul_neg, smul_apply]; abel
  rwa [← hrew]

/-- Composite limiting subgradient inclusion deduced from
`mem_innerLimitingSubdiff_psi_of_subproblem` when `f` has `L`-Lipschitz gradient `gradF`. -/
theorem mem_innerLimitingSubdiff_compositeObjective_of_subproblem {ι : Type*} [Fintype ι]
    {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} (hf : TauCeti.HasLipschitzGrad L f gradF)
    {α : ℝ} (hα : 0 < α) {w₀ v wHat s : EuclideanSpace ℝ ι} {p : ι → ℝ} {εTol : ℝ}
    (hs_mem : s ∈ VariationalAnalysis.innerLimitingSubdiff (ramdaSubproblemObj ψ α w₀ v p) wHat)
    (hs_le : ‖s‖ ≤ εTol) :
    ∃ z : EuclideanSpace ℝ ι, ‖z‖ ≤ εTol ∧
      gradF wHat - (α⁻¹ • v + α⁻¹ • z + diagLin (α⁻¹ • p) (wHat - w₀)) ∈
        VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) wHat := by
  obtain ⟨z, hz_le, hz_mem⟩ := mem_innerLimitingSubdiff_psi_of_subproblem hα hs_mem hs_le
  refine ⟨z, hz_le, ?_⟩
  rw [compositeObjective_def,
    VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad hf]
  have heq : gradF wHat - (α⁻¹ • v + α⁻¹ • z + diagLin (α⁻¹ • p) (wHat - w₀)) - gradF wHat =
      -(α⁻¹ • v + α⁻¹ • z + diagLin (α⁻¹ • p) (wHat - w₀)) := by abel
  rwa [heq]

end FirstOrderSubproblem

/-! ### Stationarity and Active Manifold Identification (Theorems 2 and 3) -/

section ConvergentEventMeasurability

/-- Measurability of `ramdaConvergentEvent WHat wBar` when every `WHat t` is measurable. -/
theorem measurableSet_ramdaConvergentEvent {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Finite ι]
    {WHat : ℕ → Ω → EuclideanSpace ℝ ι} {wBar : EuclideanSpace ℝ ι}
    (hWHat : ∀ t, Measurable (WHat t)) :
    MeasurableSet (ramdaConvergentEvent WHat wBar) := by
  cases nonempty_fintype ι
  rw [ramdaConvergentEvent_def]
  exact MeasureTheory.measurableSet_tendsto_fun hWHat measurable_const

/-- Null-measurability of `ramdaConvergentEvent WHat wBar` when every `WHat t` is
a.e.-measurable. -/
theorem nullMeasurableSet_ramdaConvergentEvent_of_aemeasurable {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Finite ι] {WHat : ℕ → Ω → EuclideanSpace ℝ ι}
    {wBar : EuclideanSpace ℝ ι} (hWHat : ∀ t, AEMeasurable (WHat t) μ) :
    NullMeasurableSet (ramdaConvergentEvent WHat wBar) μ := by
  have hmeas : MeasurableSet (ramdaConvergentEvent (fun t ↦ (hWHat t).mk (WHat t)) wBar) :=
    measurableSet_ramdaConvergentEvent fun t ↦ (hWHat t).measurable_mk
  refine hmeas.nullMeasurableSet.congr ?_
  filter_upwards [ae_all_iff.mpr fun t ↦ (hWHat t).ae_eq_mk] with s hs
  simp only [ramdaConvergentEvent_def, Set.mem_ofPred_eq, hs]

/-- Measurability of `ramdaConvergentEvent WHat wBar` along an `IsRamdaTrajectory` whenever
`c t ≠ 0` eventually. -/
theorem measurableSet_ramdaConvergentEvent_of_c_ne_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
    {w₀ : EuclideanSpace ℝ ι} {εStab : ℝ} {η c εSeq : ℕ → ℝ}
    {G W WHat : ℕ → Ω → EuclideanSpace ℝ ι} {wBar : EuclideanSpace ℝ ι}
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ne : ∀ᶠ t in atTop, c t ≠ 0) :
    MeasurableSet (ramdaConvergentEvent WHat wBar) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc_ne
  let g : ℕ → Ω → EuclideanSpace ℝ ι := fun k ↦ WHat (k + N)
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    have hfun : g k = fun s ↦ (c (k + N))⁻¹ •
        (W (k + N + 1) s - (1 - c (k + N)) • W (k + N) s) := by
      ext s
      rw [show g k s = WHat (k + N) s from rfl, htraj.update_W (k + N) s, ramdaMomentumStep_def,
        add_sub_cancel_left, inv_smul_smul₀ (hN (k + N) (Nat.le_add_left N k))]
    have hW1 : Measurable (W (k + N + 1)) :=
      ((htraj.adapted_W (k + N + 1)).mono (ℱ.le _)).measurable
    have hW0 : Measurable (W (k + N)) := ((htraj.adapted_W (k + N)).mono (ℱ.le _)).measurable
    rw [hfun]
    exact (hW1.sub (hW0.const_smul (1 - c (k + N)))).const_smul (c (k + N))⁻¹
  have heq : ramdaConvergentEvent WHat wBar = ramdaConvergentEvent g wBar := by
    ext s; simp only [ramdaConvergentEvent_def, Set.mem_ofPred_eq, g]
    exact (tendsto_add_atTop_iff_nat N).symm
  rw [heq]
  exact measurableSet_ramdaConvergentEvent hg_meas

end ConvergentEventMeasurability

private lemma tendsto_div_ramdaAlpha_zero_of_summable_sq {η εSeq : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) (hη_ns : ¬ Summable (ramdaStepRatio η))
    (hε_sum : Summable fun t ↦ εSeq t ^ 2) :
    Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ * εSeq t) atTop (𝓝 0) := by
  have hε_abs_zero : Tendsto (fun t ↦ |εSeq t|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hε_sum.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs _
  have hα_zero : Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_ramdaAlpha_atTop hη hη_ns).comp (tendsto_add_atTop_nat 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hmul : Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ * |εSeq t|) atTop (𝓝 0) := by
    simpa only [mul_zero] using hα_zero.mul hε_abs_zero
  exact hmul.congr fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (ramdaAlpha_succ_pos hη t))]

private lemma stationary_of_path_limits {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {ψ : EuclideanSpace ℝ ι → EReal} {w₀ wBar : EuclideanSpace ℝ ι} {εStab L : ℝ}
    {η εSeq : ℕ → ℝ} {G W WHat : ℕ → EuclideanSpace ℝ ι} {M : ℕ → ℝ}
    (hη : ∀ t, 0 < η t) (hη_ns : ¬ Summable (ramdaStepRatio η))
    (hε_sum : Summable fun t ↦ εSeq t ^ 2) (hf : TauCeti.HasLipschitzGrad L f gradF)
    (hψ_osc : Dynamics.IsOuterSemicontinuousAt (VariationalAnalysis.innerLimitingSubdiff ψ) wBar)
    (hWHat_lim : Tendsto WHat atTop (𝓝 wBar))
    (hterm1 : Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η G (t + 1))
      atTop (𝓝 (gradF wBar)))
    (hM_nn : ∀ t, 0 ≤ M t) (hM_lim : Tendsto M atTop (𝓝 0))
    (hPs : ∀ t i, |(ramdaAlpha η (t + 1))⁻¹ *
      ramdaPrecondDiag (ramdaSqAccum η G (t + 1)) εStab i| ≤ M t)
    (hinex : ∀ t, SatisfiesInexactSubproblem
      (ramdaSubproblemObj ψ (ramdaAlpha η (t + 1)) w₀ (ramdaGradAccum η G (t + 1))
        (ramdaPrecondDiag (ramdaSqAccum η G (t + 1)) εStab))
      (W t) (WHat t) (εSeq t)) :
    wBar ∈ stationarySet f ψ := by
  choose sSub hsSub_mem hsSub_le using fun t ↦ (satisfiesInexactSubproblem_iff.mp (hinex t)).1
  choose z hz_le hy_mem using fun t ↦ mem_innerLimitingSubdiff_psi_of_subproblem
    (ramdaAlpha_succ_pos hη t) (hsSub_mem t) (hsSub_le t)
  have hz_zero : Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ • z t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (tendsto_div_ramdaAlpha_zero_of_summable_sq hη hη_ns hε_sum)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ramdaAlpha_succ_pos hη t).le)]
    exact mul_le_mul_of_nonneg_left (hz_le t) (inv_nonneg.mpr (ramdaAlpha_succ_pos hη t).le)
  have hdiag_zero : Tendsto (fun t ↦ diagLin ((ramdaAlpha η (t + 1))⁻¹ •
      ramdaPrecondDiag (ramdaSqAccum η G (t + 1)) εStab) (WHat t - w₀)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ norm_diagLin_apply_le (hM_nn t) (hPs t) (WHat t - w₀))
      (by simpa only [zero_mul] using hM_lim.mul (hWHat_lim.sub_const w₀).norm)
  have hstat_psi := hψ_osc hWHat_lim hy_mem
    (by simpa only [add_zero] using ((hterm1.add hz_zero).add hdiag_zero).neg)
  rw [mem_stationarySet_iff, compositeObjective_def,
    VariationalAnalysis.mem_innerLimitingSubdiff_erealCompositeObj_iff_of_hasLipschitzGrad hf,
    zero_sub]
  exact hstat_psi

section RamdaMainTheorems

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {f : EuclideanSpace ℝ ι → ℝ}
  {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {ψ : EuclideanSpace ℝ ι → EReal}
  {M : Set (EuclideanSpace ℝ ι)} {w₀ wBar : EuclideanSpace ℝ ι} {εStab L C : ℝ}
  {η c εSeq : ℕ → ℝ} {G W WHat : ℕ → Ω → EuclideanSpace ℝ ι}

/-- **Theorem 2**: along any `IsRamdaTrajectory` under the step-size,
moment, and outer semicontinuity hypotheses, if `μ (ramdaConvergentEvent WHat wBar) ≠ 0`, then
`wBar ∈ stationarySet f ψ` and `W t s → wBar` for every `s ∈ ramdaConvergentEvent WHat wBar`. -/
theorem ramda_stationary_of_convergent_event
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0))
    (hψ_osc : Dynamics.IsOuterSemicontinuousAt (VariationalAnalysis.innerLimitingSubdiff ψ) wBar)
    (hevent : μ (ramdaConvergentEvent WHat wBar) ≠ 0) :
    wBar ∈ stationarySet f ψ ∧
      (∀ s ∈ ramdaConvergentEvent WHat wBar, Tendsto (fun t ↦ W t s) atTop (𝓝 wBar)) ∧
      (∀ᵐ _ ∂(μ[|ramdaConvergentEvent WHat wBar]), wBar ∈ stationarySet f ψ) := by
  have hgood :=
    (ae_tendsto_ramdaGradAccum_tracking_zero htraj hf hG_L4 hG_cond4 hη_ns hη_sq hW_drift).1.and
      ((ae_tendsto_ramdaPrecond_div_alpha_zero htraj hG_L4 hG_cond4 hη_ns hη_sq).and
        (ae_all_iff.mpr htraj.inexact))
  have hex : ∃ s ∈ ramdaConvergentEvent WHat wBar,
      Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) -
        gradF (W t s)) atTop (𝓝 0) ∧
      (∃ M : ℕ → ℝ, (∀ t, 0 ≤ M t) ∧ Tendsto M atTop (𝓝 0) ∧
        ∀ t i, |(ramdaAlpha η (t + 1))⁻¹ *
          ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab i| ≤ M t) ∧
      ∀ t, SatisfiesInexactSubproblem
        (ramdaSubproblemObj ψ (ramdaAlpha η (t + 1)) w₀
          (ramdaGradAccum η (fun k ↦ G k s) (t + 1))
          (ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab))
        (W t s) (WHat t s) (εSeq t) := by
    by_contra hnot
    refine hevent (measure_mono_null ?_ (ae_iff.mp hgood))
    intro s hs hp; exact hnot ⟨s, hs, hp⟩
  obtain ⟨s, hs_conv, hVs, ⟨M, hM_nn, hM_lim, hPs⟩, hinex⟩ := hex
  have hW_lim := tendsto_W_of_mem_ramdaConvergentEvent htraj hc_ns hs_conv
  have hgrad_lim : Tendsto (fun t ↦ gradF (W t s)) atTop (𝓝 (gradF wBar)) :=
    hf.continuous_grad.continuousAt.tendsto.comp hW_lim
  have hterm1 : Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ •
      ramdaGradAccum η (fun k ↦ G k s) (t + 1)) atTop (𝓝 (gradF wBar)) := by
    simpa only [sub_add_cancel, zero_add] using hVs.add hgrad_lim
  have hstat := stationary_of_path_limits htraj.eta_pos hη_ns hε_sum hf hψ_osc
    (mem_ramdaConvergentEvent_iff.mp hs_conv) hterm1 hM_nn hM_lim hPs hinex
  exact ⟨hstat, fun s' hs' ↦ tendsto_W_of_mem_ramdaConvergentEvent htraj hc_ns hs',
    Eventually.of_forall fun _ ↦ hstat⟩

/-- Conditional-probability form of Theorem 2. -/
theorem ramda_stationary_of_convergent_event_cond
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0))
    (hψ_osc : Dynamics.IsOuterSemicontinuousAt (VariationalAnalysis.innerLimitingSubdiff ψ) wBar)
    (hevent : μ (ramdaConvergentEvent WHat wBar) ≠ 0)
    (hE_meas : NullMeasurableSet (ramdaConvergentEvent WHat wBar) μ) :
    IsProbabilityMeasure (μ[|ramdaConvergentEvent WHat wBar]) ∧
      ∀ᵐ s ∂(μ[|ramdaConvergentEvent WHat wBar]),
        wBar ∈ stationarySet f ψ ∧ Tendsto (fun t ↦ W t s) atTop (𝓝 wBar) := by
  obtain ⟨hstat, hW_all, _⟩ := ramda_stationary_of_convergent_event htraj hc_ns hε_sum hf
    hG_L4 hG_cond4 hη_ns hη_sq hW_drift hψ_osc hevent
  refine ⟨cond_isProbabilityMeasure hevent, ?_⟩
  filter_upwards [ae_cond_mem₀ hE_meas] with s hs
  exact ⟨hstat, hW_all s hs⟩

/-- Nonemptiness of `stationarySet f ψ` deduced as a corollary of Theorem 2. -/
theorem ramda_stationarySet_nonempty
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0))
    (hψ_osc : Dynamics.IsOuterSemicontinuousAt (VariationalAnalysis.innerLimitingSubdiff ψ) wBar)
    (hevent : μ (ramdaConvergentEvent WHat wBar) ≠ 0) :
    (stationarySet f ψ).Nonempty :=
  ⟨wBar, (ramda_stationary_of_convergent_event htraj hc_ns hε_sum hf hG_L4 hG_cond4 hη_ns
    hη_sq hW_drift hψ_osc hevent).1⟩

/-- Eventwise strengthening of Theorem 2 without the drift-rate hypothesis. -/
theorem ramda_stationary_without_drift_rate
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hψ_osc : Dynamics.IsOuterSemicontinuousAt (VariationalAnalysis.innerLimitingSubdiff ψ) wBar)
    (hevent : μ (ramdaConvergentEvent WHat wBar) ≠ 0) :
    wBar ∈ stationarySet f ψ ∧
      ∀ s ∈ ramdaConvergentEvent WHat wBar, Tendsto (fun t ↦ W t s) atTop (𝓝 wBar) := by
  have hgood :=
    (ae_tendsto_ramdaGradAccum_div_alpha_on_convergent_event
      htraj hf hG_L4 hG_cond4 hη_ns hη_sq).and
      ((ae_tendsto_ramdaPrecond_div_alpha_zero htraj hG_L4 hG_cond4 hη_ns hη_sq).and
        (ae_all_iff.mpr htraj.inexact))
  have hex : ∃ s ∈ ramdaConvergentEvent WHat wBar,
      (∀ gBar, Tendsto (fun t ↦ gradF (W t s)) atTop (𝓝 gBar) →
        Tendsto (fun t ↦ (ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1))
          atTop (𝓝 gBar)) ∧
      (∃ M : ℕ → ℝ, (∀ t, 0 ≤ M t) ∧ Tendsto M atTop (𝓝 0) ∧
        ∀ t i, |(ramdaAlpha η (t + 1))⁻¹ *
          ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab i| ≤ M t) ∧
      ∀ t, SatisfiesInexactSubproblem
        (ramdaSubproblemObj ψ (ramdaAlpha η (t + 1)) w₀
          (ramdaGradAccum η (fun k ↦ G k s) (t + 1))
          (ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab))
        (W t s) (WHat t s) (εSeq t) := by
    by_contra hnot
    refine hevent (measure_mono_null ?_ (ae_iff.mp hgood))
    intro s hs hp; exact hnot ⟨s, hs, hp⟩
  obtain ⟨s, hs_conv, hVs, ⟨M, hM_nn, hM_lim, hPs⟩, hinex⟩ := hex
  have hW_lim := tendsto_W_of_mem_ramdaConvergentEvent htraj hc_ns hs_conv
  have hstat := stationary_of_path_limits htraj.eta_pos hη_ns hε_sum hf hψ_osc
    (mem_ramdaConvergentEvent_iff.mp hs_conv)
    (hVs (gradF wBar) (hf.continuous_grad.continuousAt.tendsto.comp hW_lim))
    hM_nn hM_lim hPs hinex
  exact ⟨hstat, fun s' hs' ↦ tendsto_W_of_mem_ramdaConvergentEvent htraj hc_ns hs'⟩

/-- Composite limiting subgradient distance-to-zero decay: almost surely
for every `s ∈ ramdaConvergentEvent WHat wBar`, there exists `Y t ∈ ∂F(WHat t s)` tending to `0`,
and hence `dist(0, ∂F(WHat t s)) → 0`. -/
theorem ae_tendsto_infDist_compositeObjective_zero
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0)) :
    ∀ᵐ s ∂μ, s ∈ ramdaConvergentEvent WHat wBar →
      (∃ Y : ℕ → EuclideanSpace ℝ ι,
        (∀ t,
          Y t ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (WHat t s)) ∧
        Tendsto Y atTop (𝓝 0)) ∧
      Tendsto (fun t ↦ Metric.infDist (0 : EuclideanSpace ℝ ι)
        (VariationalAnalysis.innerLimitingSubdiff (compositeObjective f ψ) (WHat t s)))
        atTop (𝓝 0) := by
  have hV_track :=
    (ae_tendsto_ramdaGradAccum_tracking_zero htraj hf hG_L4 hG_cond4 hη_ns hη_sq hW_drift).1
  have hP_zero := ae_tendsto_ramdaPrecond_div_alpha_zero htraj hG_L4 hG_cond4 hη_ns hη_sq
  filter_upwards [hV_track, hP_zero, ae_all_iff.mpr htraj.inexact] with
    s hVs ⟨M, hM_nn, hM_lim, hPs⟩ hinex hs_conv
  have hW_lim := tendsto_W_of_mem_ramdaConvergentEvent htraj hc_ns hs_conv
  have hWHat_lim := mem_ramdaConvergentEvent_iff.mp hs_conv
  choose sSub hsSub_mem hsSub_le using fun t ↦ (satisfiesInexactSubproblem_iff.mp (hinex t)).1
  choose z hz_le hY_mem using fun t ↦ mem_innerLimitingSubdiff_compositeObjective_of_subproblem hf
    (ramdaAlpha_succ_pos htraj.eta_pos t) (hsSub_mem t) (hsSub_le t)
  let Y : ℕ → EuclideanSpace ℝ ι := fun t ↦ gradF (WHat t s) -
    ((ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) +
      (ramdaAlpha η (t + 1))⁻¹ • z t +
      diagLin ((ramdaAlpha η (t + 1))⁻¹ •
        ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab) (WHat t s - w₀))
  have hY_bound : ∀ t, ‖Y t‖ ≤ L * ‖WHat t s - W t s‖ +
      ‖(ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) - gradF (W t s)‖ +
      (ramdaAlpha η (t + 1))⁻¹ * εSeq t + M t * ‖WHat t s - w₀‖ := fun t ↦ by
    have hsplit : Y t = (gradF (WHat t s) - gradF (W t s)) -
        ((ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) - gradF (W t s)) -
        (ramdaAlpha η (t + 1))⁻¹ • z t -
        diagLin ((ramdaAlpha η (t + 1))⁻¹ •
          ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ G k s) (t + 1)) εStab) (WHat t s - w₀) := by
      dsimp only [Y]; abel
    have h4 : ‖(ramdaAlpha η (t + 1))⁻¹ • z t‖ ≤ (ramdaAlpha η (t + 1))⁻¹ * εSeq t := by
      have hα_inv_nn := inv_nonneg.mpr (ramdaAlpha_succ_pos htraj.eta_pos t).le
      rw [norm_smul, Real.norm_of_nonneg hα_inv_nn]
      exact mul_le_mul_of_nonneg_left (hz_le t) hα_inv_nn
    rw [hsplit]
    calc ‖_‖ ≤ ‖(gradF (WHat t s) - gradF (W t s)) -
          ((ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) - gradF (W t s)) -
          (ramdaAlpha η (t + 1))⁻¹ • z t‖ + M t * ‖WHat t s - w₀‖ :=
          (norm_sub_le _ _).trans (add_le_add le_rfl (norm_diagLin_apply_le (hM_nn t) (hPs t) _))
      _ ≤ ‖(gradF (WHat t s) - gradF (W t s)) -
          ((ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) - gradF (W t s))‖ +
          (ramdaAlpha η (t + 1))⁻¹ * εSeq t + M t * ‖WHat t s - w₀‖ := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add le_rfl h4)
      _ ≤ L * ‖WHat t s - W t s‖ +
          ‖(ramdaAlpha η (t + 1))⁻¹ • ramdaGradAccum η (fun k ↦ G k s) (t + 1) - gradF (W t s)‖ +
          (ramdaAlpha η (t + 1))⁻¹ * εSeq t + M t * ‖WHat t s - w₀‖ := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add (hf.lipschitz _ _) le_rfl)
  have hY_zero : Tendsto Y atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa only [sub_self] using hWHat_lim.sub hW_lim)).const_mul L
    have h2 := tendsto_zero_iff_norm_tendsto_zero.mp hVs
    have h3 := tendsto_div_ramdaAlpha_zero_of_summable_sq htraj.eta_pos hη_ns hε_sum
    have h4 := hM_lim.mul (hWHat_lim.sub_const w₀).norm
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hY_bound
      (by simpa only [mul_zero, zero_mul, add_zero] using ((h1.add h2).add h3).add h4)
  refine ⟨⟨Y, hY_mem, hY_zero⟩, squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp hY_zero)⟩
  exact (Metric.infDist_le_dist_of_mem (hY_mem t)).trans_eq (dist_zero_left _)

/-- Pathwise finite-iteration active manifold identification. -/
theorem ae_mem_manifold_of_ramdaConvergentEvent
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0))
    (hprox : VariationalAnalysis.IsProxRegularAt ψ wBar)
    (hsub : VariationalAnalysis.IsSubdiffContinuousAt ψ wBar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M wBar)
    (hri : -gradF wBar ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ wBar)) :
    ∀ᵐ s ∂μ, s ∈ ramdaConvergentEvent WHat wBar → ∃ T₀ : ℕ, ∀ t ≥ T₀, WHat t s ∈ M := by
  filter_upwards [ae_tendsto_infDist_compositeObjective_zero
    htraj hc_ns hε_sum hf hG_L4 hG_cond4 hη_ns hη_sq hW_drift] with s hs hs_conv
  obtain ⟨⟨Y, hY_mem, hY_zero⟩, _⟩ := hs hs_conv
  rw [compositeObjective_def] at hY_mem
  exact eventually_atTop.mp (hps.eventually_mem_of_erealCompositeObj_hasLipschitzGrad hf hprox
    hsub hri (Eventually.of_forall hY_mem) (mem_ramdaConvergentEvent_iff.mp hs_conv) hY_zero)

/-- **Theorem 3**: conditional on a null-measurable non-null convergent
event `ramdaConvergentEvent WHat wBar`, almost surely `WHat t s ∈ M` for all sufficiently large
`t`. -/
theorem ramda_active_manifold_identification
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0))
    (hprox : VariationalAnalysis.IsProxRegularAt ψ wBar)
    (hsub : VariationalAnalysis.IsSubdiffContinuousAt ψ wBar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M wBar)
    (hri : -gradF wBar ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ wBar))
    (hevent : μ (ramdaConvergentEvent WHat wBar) ≠ 0)
    (hE_meas : NullMeasurableSet (ramdaConvergentEvent WHat wBar) μ) :
    IsProbabilityMeasure (μ[|ramdaConvergentEvent WHat wBar]) ∧
      ∀ᵐ s ∂(μ[|ramdaConvergentEvent WHat wBar]), ∃ T₀ : ℕ, ∀ t ≥ T₀, WHat t s ∈ M := by
  refine ⟨cond_isProbabilityMeasure hevent, ?_⟩
  have hae := (ProbabilityTheory.cond_absolutelyContinuous
    (μ := μ) (s := ramdaConvergentEvent WHat wBar)).ae_le
    (ae_mem_manifold_of_ramdaConvergentEvent htraj hc_ns hε_sum hf hG_L4 hG_cond4
      hη_ns hη_sq hW_drift hprox hsub hps hri)
  filter_upwards [hae, ae_cond_mem₀ hE_meas] with s hs hmem
  exact hs hmem

/-- Variant of Theorem 3 deducing measurability of `ramdaConvergentEvent WHat wBar` automatically
whenever `c t ≠ 0` eventually. -/
theorem ramda_active_manifold_identification_of_c_ne_zero
    (htraj : IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat)
    (hc_ns : ¬ Summable c) (hc_ne : ∀ᶠ t in atTop, c t ≠ 0)
    (hε_sum : Summable fun t ↦ εSeq t ^ 2)
    (hf : TauCeti.HasLipschitzGrad L f gradF) (hG_L4 : ∀ t, MemLp (G t) 4 μ)
    (hG_cond4 : ∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C)
    (hη_ns : ¬ Summable (ramdaStepRatio η)) (hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2)
    (hW_drift : ∀ᵐ s ∂μ,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0))
    (hprox : VariationalAnalysis.IsProxRegularAt ψ wBar)
    (hsub : VariationalAnalysis.IsSubdiffContinuousAt ψ wBar)
    (hps : VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M wBar)
    (hri : -gradF wBar ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ wBar))
    (hevent : μ (ramdaConvergentEvent WHat wBar) ≠ 0) :
    IsProbabilityMeasure (μ[|ramdaConvergentEvent WHat wBar]) ∧
      ∀ᵐ s ∂(μ[|ramdaConvergentEvent WHat wBar]), ∃ T₀ : ℕ, ∀ t ≥ T₀, WHat t s ∈ M :=
  ramda_active_manifold_identification htraj hc_ns hε_sum hf hG_L4 hG_cond4 hη_ns hη_sq
    hW_drift hprox hsub hps hri hevent
    (measurableSet_ramdaConvergentEvent_of_c_ne_zero htraj hc_ne).nullMeasurableSet

end RamdaMainTheorems

/-! ### Genuine 2D Joint Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def witFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def witMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_witMeasure : IsProbabilityMeasure witMeasure where
  measure_univ := by simp [witMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_witMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂witMeasure = (1 / 2 : ℝ) • g true + (1 / 2 : ℝ) • g false := by
  rw [witMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]

private noncomputable def witRec (s : Bool) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, if s then 1 else -1, 1)
  | t + 1 =>
    let st := witRec s t
    let wNext := -st.2.1 / (st.2.2 ^ (1 / 3 : ℝ) + 2)
    (wNext, st.2.1 + wNext, st.2.2 + wNext ^ 2)

private noncomputable def witVec (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, 0]

private lemma norm_witVec (x : ℝ) : ‖witVec x‖ = |x| := by
  have hsq : ‖witVec x‖ ^ 2 = |x| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [witVec, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private noncomputable def witW (t : ℕ) (s : Bool) : EuclideanSpace ℝ (Fin 2) :=
  witVec (witRec s t).1

private noncomputable def witG : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, s => witVec (if s then 1 else -1)
  | t + 1, s => witW (t + 1) s

private noncomputable def witWHat (t : ℕ) (s : Bool) : EuclideanSpace ℝ (Fin 2) :=
  witVec (-(witRec s t).2.1 / ((witRec s t).2.2 ^ (1 / 3 : ℝ) + 2))

private lemma ramdaWeight_witEta (t : ℕ) :
    ramdaWeight (fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)) t = 1 := by
  rw [ramdaWeight_apply, one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma ramdaAlpha_witEta (k : ℕ) :
    ramdaAlpha (fun j ↦ 1 / Real.sqrt ((j : ℝ) + 1)) k = k := by
  induction k with
  | zero => simp
  | succ _ ih => rw [ramdaAlpha_succ, ih, ramdaWeight_witEta, Nat.cast_succ]

private lemma ramdaStepRatio_witEta (t : ℕ) :
    ramdaStepRatio (fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)) t = 1 / ((t : ℝ) + 1) := by
  rw [ramdaStepRatio_apply, ramdaWeight_witEta, ramdaAlpha_witEta, Nat.cast_succ]

private lemma wit_accum_eq (s : Bool) : ∀ t : ℕ,
    ramdaGradAccum (fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)) (fun k ↦ witG k s) (t + 1) =
      witVec (witRec s t).2.1 ∧
    ramdaSqAccum (fun k ↦ 1 / Real.sqrt ((k : ℝ) + 1)) (fun k ↦ witG k s) (t + 1) =
      witVec (witRec s t).2.2 := by
  intro t
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [ramdaGradAccum_succ, ramdaGradAccum_zero, zero_add, ramdaWeight_witEta, one_smul]
      ext i; fin_cases i <;> simp [witG, witRec, witVec]
    · rw [ramdaSqAccum_succ, ramdaSqAccum_zero, zero_add, ramdaWeight_witEta, one_smul]
      ext i; fin_cases i <;> cases s <;> simp [witG, witRec, witVec, hadamardSq_apply]
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [ramdaGradAccum_succ, ih.1, ramdaWeight_witEta, one_smul]
      ext i; fin_cases i <;> simp [witG, witW, witRec, witVec]
    · rw [ramdaSqAccum_succ, ih.2, ramdaWeight_witEta, one_smul]
      ext i; fin_cases i <;> simp [witG, witW, witRec, witVec, hadamardSq_apply]

private lemma witRec_bounds (s : Bool) : ∀ t : ℕ,
    1 ≤ (witRec s t).2.2 ∧
    (witRec s t).2.2 ≤ 1 + (16 / 63 : ℝ) * (1 - (9 / 16 : ℝ) ^ t) ∧
    |(witRec s t).2.1| ≤ (3 / 4 : ℝ) ^ t ∧ (witRec s t).2.1 ≠ 0 := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simp [witRec], by simp [witRec], ?_, ?_⟩ <;> cases s <;> simp [witRec]
  | succ k ih =>
    obtain ⟨hu1, hu2, hv_le, hv_ne⟩ := ih
    have hu_lt8 : (witRec s k).2.2 ≤ 8 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 16) k]
    have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
      rw [show (8 : ℝ) = ((2 : ℝ) ^ (3 : ℝ)) by norm_num, ← Real.rpow_mul (by positivity)]
      norm_num
    let p := (witRec s k).2.2 ^ (1 / 3 : ℝ) + 2
    have hp_lo : 3 ≤ p := by
      have h1 : (1 : ℝ) ≤ (witRec s k).2.2 ^ (1 / 3 : ℝ) := by
        simpa using Real.rpow_le_rpow zero_le_one hu1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      dsimp only [p]; linarith
    have hp_hi : p ≤ 4 := by
      have h2 :=
        (Real.rpow_le_rpow (by linarith) hu_lt8 (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq h8
      dsimp only [p]; linarith
    let wNext := -(witRec s k).2.1 / p
    have hv_sq : (witRec s k).2.1 ^ 2 ≤ (9 / 16 : ℝ) ^ k := by
      calc (witRec s k).2.1 ^ 2 = |(witRec s k).2.1| ^ 2 := (sq_abs _).symm
        _ ≤ ((3 / 4 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv_le 2
        _ = (9 / 16 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hw_sq : wNext ^ 2 ≤ (1 / 9 : ℝ) * (9 / 16 : ℝ) ^ k := by
      calc wNext ^ 2 = (witRec s k).2.1 ^ 2 / p ^ 2 := by dsimp only [wNext]; rw [div_pow, neg_sq]
        _ ≤ (9 / 16 : ℝ) ^ k / 9 := div_le_div₀ (by positivity) hv_sq (by norm_num) (by nlinarith)
        _ = (1 / 9 : ℝ) * (9 / 16 : ℝ) ^ k := by ring
    have hcoeff_eq : (witRec s (k + 1)).2.1 = (1 - 1 / p) * (witRec s k).2.1 := by
      change (witRec s k).2.1 + wNext = _; dsimp only [wNext]; ring
    have hcoeff_lo : (2 / 3 : ℝ) ≤ 1 - 1 / p := by
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 3) hp_lo]
    have hcoeff_hi : 1 - 1 / p ≤ 3 / 4 := by
      linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hp_hi]
    refine ⟨by change 1 ≤ (witRec s k).2.2 + wNext ^ 2; linarith [sq_nonneg wNext], ?_, ?_, ?_⟩
    · change (witRec s k).2.2 + wNext ^ 2 ≤ _
      have hgap : (16 / 63 : ℝ) * (1 - (9 / 16 : ℝ) ^ k) + (1 / 9 : ℝ) * (9 / 16 : ℝ) ^ k =
          (16 / 63 : ℝ) * (1 - (9 / 16 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      linarith
    · rw [hcoeff_eq, abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul hcoeff_hi hv_le (abs_nonneg _) (by norm_num)).trans_eq
        (pow_succ' _ _).symm
    · rw [hcoeff_eq]; exact mul_ne_zero (by linarith) hv_ne

private lemma witWHat_norm_le (t : ℕ) (s : Bool) : ‖witWHat t s‖ ≤ (3 / 4 : ℝ) ^ t := by
  have hp_ge : 1 ≤ (witRec s t).2.2 ^ (1 / 3 : ℝ) + 2 := by
    linarith [Real.rpow_nonneg (by linarith [(witRec_bounds s t).1] : 0 ≤ (witRec s t).2.2)
      (1 / 3 : ℝ)]
  rw [witWHat, norm_witVec, abs_div, abs_neg,
    abs_of_pos (by linarith : 0 < (witRec s t).2.2 ^ (1 / 3 : ℝ) + 2)]
  exact (div_le_self (abs_nonneg _) hp_ge).trans (witRec_bounds s t).2.2.1

private lemma witW_norm_le (t : ℕ) (s : Bool) : ‖witW t s‖ ≤ 1 := by
  cases t with
  | zero => simp [witW, witRec, norm_witVec]
  | succ k => exact (witWHat_norm_le k s).trans (pow_le_one₀ (by norm_num) (by norm_num))

/-- Concrete 2D non-vacuity witness on the fair-coin probability space over `Bool`: jointly
satisfies every hypothesis of Theorems 2 and 3, while exhibiting genuinely random gradients
`G 0 true ≠ G 0 false`, distinct random iterates `W 1 true ≠ W 1 false`, and strictly
non-degenerate asymptotic convergence `∀ t s, WHat t s ≠ wBar`. -/
theorem exists_nontrivial_ramda_stationary_and_manifold_witness :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → EReal) (M : Set (EuclideanSpace ℝ (Fin 2)))
      (w₀ wBar : EuclideanSpace ℝ (Fin 2)) (εStab L C : ℝ) (η c εSeq : ℕ → ℝ)
      (G W WHat : ℕ → Bool → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      IsRamdaTrajectory μ ℱ gradF ψ w₀ εStab η c εSeq G W WHat ∧
      ¬ Summable c ∧
      Summable (fun t ↦ εSeq t ^ 2) ∧
      TauCeti.HasLipschitzGrad L f gradF ∧
      (∀ t, MemLp (G t) 4 μ) ∧
      (∀ t, μ[fun s ↦ ‖G t s‖ ^ 4 | ℱ t] ≤ᵐ[μ] fun _ ↦ C) ∧
      ¬ Summable (ramdaStepRatio η) ∧
      Summable (fun t ↦ ramdaStepRatio η t ^ 2) ∧
      (∀ᵐ s ∂μ, Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖W (t + 1) s - W t s‖) atTop (𝓝 0)) ∧
      Dynamics.IsOuterSemicontinuousAt (VariationalAnalysis.innerLimitingSubdiff ψ) wBar ∧
      VariationalAnalysis.IsProxRegularAt ψ wBar ∧
      VariationalAnalysis.IsSubdiffContinuousAt ψ wBar ∧
      VariationalAnalysis.IsEmbeddedPartlySmoothAt ψ M wBar ∧
      -gradF wBar ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ wBar) ∧
      μ (ramdaConvergentEvent WHat wBar) ≠ 0 ∧
      NullMeasurableSet (ramdaConvergentEvent WHat wBar) μ ∧
      G 0 true ≠ G 0 false ∧
      W 1 true ≠ W 1 false ∧
      (∀ t s, WHat t s ≠ wBar) := by
  let _ : IsProbabilityMeasure witMeasure := isProbabilityMeasure_witMeasure
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ w
  let ψ : EuclideanSpace ℝ (Fin 2) → EReal := fun w ↦ ((|w 1| : ℝ) : EReal)
  let M : Set (EuclideanSpace ℝ (Fin 2)) := {w | w 1 = 0}
  let η : ℕ → ℝ := fun t ↦ 1 / Real.sqrt ((t : ℝ) + 1)
  let c : ℕ → ℝ := fun _ ↦ 1
  let εSeq : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) + 1)
  have hf_lip : TauCeti.HasLipschitzGrad 1 f gradF := by
    refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ by simp [gradF]⟩
    refine ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp [gradF, innerSL_apply_apply]
  have hcond_G : ∀ t,
      witMeasure[witG t | witFiltration t] =ᵐ[witMeasure] fun s ↦ gradF (witW t s) := by
    intro t
    cases t with
    | zero =>
      change witMeasure[witG 0 | ⊥] =ᵐ[witMeasure] fun s ↦ gradF (witW 0 s)
      rw [condExp_bot]
      refine Eventually.of_forall fun _ ↦ ?_
      rw [integral_witMeasure]
      ext i; fin_cases i <;> simp [witG, witW, witRec, witVec, gradF]
    | succ k =>
      rw [condExp_of_stronglyMeasurable (witFiltration.le (k + 1))
        (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable Integrable.of_finite]
      exact Eventually.of_forall fun _ ↦ rfl
  have hinexact : ∀ t s, SatisfiesInexactSubproblem
      (ramdaSubproblemObj ψ (ramdaAlpha η (t + 1)) 0
        (ramdaGradAccum η (fun k ↦ witG k s) (t + 1))
        (ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ witG k s) (t + 1)) 2))
      (witW t s) (witWHat t s) (εSeq t) := fun t s ↦ by
    obtain ⟨hV, hU⟩ := wit_accum_eq s t
    let Q := ramdaSubproblemObj ψ (ramdaAlpha η (t + 1)) 0
      (ramdaGradAccum η (fun k ↦ witG k s) (t + 1))
      (ramdaPrecondDiag (ramdaSqAccum η (fun k ↦ witG k s) (t + 1)) 2)
    have hQ_min : IsMinOn Q Set.univ (witWHat t s) := fun w _ ↦ by
      change Q (witWHat t s) ≤ Q w
      simp only [Q, ramdaSubproblemObj_apply, ramdaSmoothPart_apply, sub_zero]
      rw [hV, hU]
      let p0 := (witRec s t).2.2 ^ (1 / 3 : ℝ) + 2
      let p1 := (0 : ℝ) ^ (1 / 3 : ℝ) + 2
      have hp0_pos : 0 < p0 := by
        have hu0 : 0 ≤ (witRec s t).2.2 := by linarith [(witRec_bounds s t).1]
        dsimp only [p0]; linarith [Real.rpow_nonneg hu0 (1 / 3 : ℝ)]
      have hp1_nn : 0 ≤ p1 := by dsimp only [p1]; linarith [Real.rpow_nonneg le_rfl (1 / 3 : ℝ)]
      have hα_nn : 0 ≤ ramdaAlpha η (t + 1) := (ramdaAlpha_succ_pos (fun _ ↦ by positivity) t).le
      have hi1 : ⟪witVec (witRec s t).2.1, witWHat t s⟫ = -(witRec s t).2.1 ^ 2 / p0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [witVec, witWHat, p0]; ring
      have hq1 : ⟪witWHat t s, diagLin (ramdaPrecondDiag (witVec (witRec s t).2.2) 2)
          (witWHat t s)⟫ = p0 * (-(witRec s t).2.1 / p0) ^ 2 := by
        rw [inner_diagLin_self, Fin.sum_univ_two]; simp [witWHat, witVec, p0]
      have hi2 : ⟪witVec (witRec s t).2.1, w⟫ = (witRec s t).2.1 * w 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [witVec, mul_comm]
      have hq2 : ⟪w, diagLin (ramdaPrecondDiag (witVec (witRec s t).2.2) 2) w⟫ =
          p0 * w 0 ^ 2 + p1 * w 1 ^ 2 := by
        rw [inner_diagLin_self, Fin.sum_univ_two]; simp [witVec, p0, p1]
      have hpsi1 : ψ (witWHat t s) = (0 : EReal) := by dsimp only [ψ, witWHat]; simp [witVec]
      rw [hi1, hq1, hi2, hq2, hpsi1, mul_zero, add_zero]
      dsimp only [ψ]; rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hcsq : -((witRec s t).2.1 ^ 2 / (2 * p0)) +
          (1 / 2 : ℝ) * p0 * (w 0 + (witRec s t).2.1 / p0) ^ 2 =
          (witRec s t).2.1 * w 0 + (1 / 2 : ℝ) * (p0 * w 0 ^ 2) := by
        field_simp [hp0_pos.ne']; ring
      have hlhs : -(witRec s t).2.1 ^ 2 / p0 +
          (1 / 2 : ℝ) * (p0 * (-(witRec s t).2.1 / p0) ^ 2) =
          -((witRec s t).2.1 ^ 2 / (2 * p0)) := by field_simp [hp0_pos.ne']; ring
      nlinarith [mul_nonneg hα_nn (abs_nonneg (w 1)),
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (mul_nonneg hp1_nn (sq_nonneg (w 1))),
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hp0_pos.le)
          (sq_nonneg (w 0 + (witRec s t).2.1 / p0))]
    have hbot : Q (witWHat t s) ≠ ⊥ := by
      dsimp only [Q]; rw [ramdaSubproblemObj_apply]
      exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, by
        dsimp only [ψ]; rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _⟩
    have htop : Q (witWHat t s) ≠ ⊤ := by
      dsimp only [Q]; rw [ramdaSubproblemObj_apply]
      exact EReal.add_ne_top (EReal.coe_ne_top _) (by
        dsimp only [ψ]; rw [← EReal.coe_mul]; exact EReal.coe_ne_top _)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ VariationalAnalysis.innerLimitingSubdiff Q
        (witWHat t s) := by
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
      exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isMinOn hbot htop Filter.univ_mem
        hQ_min
    exact satisfiesInexactSubproblem_iff.mpr
      ⟨⟨0, h0_mem, by rw [norm_zero]; positivity⟩, hQ_min (Set.mem_univ _)⟩
  have htraj : IsRamdaTrajectory witMeasure witFiltration gradF ψ 0 2 η c εSeq witG witW
      witWHat :=
    { init_eq := fun _ ↦ by ext i; fin_cases i <;> simp [witW, witRec, witVec]
      adapted_W := fun t ↦ by
        cases t with
        | zero =>
          change StronglyMeasurable[⊥] (witW 0)
          rw [show witW 0 = fun _ ↦ 0 by ext _ i; fin_cases i <;> simp [witW, witRec, witVec]]
          exact stronglyMeasurable_const
        | succ _ => exact (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
      measurable_G := fun _ ↦ (@Measurable.of_discrete Bool _ ⊤ _ _ _).stronglyMeasurable
      integrable_G := fun _ ↦ Integrable.of_finite
      condExp_G := hcond_G
      eta_pos := fun _ ↦ by positivity
      epsStab_pos := by norm_num
      c_mem := fun _ ↦ ⟨zero_le_one, le_rfl⟩
      eps_nonneg := fun _ ↦ by dsimp only [εSeq]; positivity
      inexact := fun t ↦ Eventually.of_forall (hinexact t)
      update_W := fun _ _ ↦ by rw [ramdaMomentumStep_def]; simp [c, witW, witWHat, witRec] }
  have hc_ns : ¬ Summable c := fun hsum ↦ by
    linarith [tendsto_nhds_unique hsum.tendsto_atTop_zero
      (tendsto_const_nhds : Tendsto c atTop (𝓝 1))]
  have hε_sum : Summable fun t ↦ εSeq t ^ 2 :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun t ↦ by dsimp only [εSeq]; push_cast; field_simp
  have hG_L4 : ∀ t, MemLp (witG t) 4 witMeasure := fun t ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ by
      cases t with
      | zero => cases s <;> simp [witG, norm_witVec]
      | succ k => exact witW_norm_le _ s)
  have hG_cond4 : ∀ t, witMeasure[fun s ↦ ‖witG t s‖ ^ 4 | witFiltration t] ≤ᵐ[witMeasure]
      fun _ ↦ (1 : ℝ) := fun t ↦ by
    have hpt : (fun s ↦ ‖witG t s‖ ^ 4) ≤ᵐ[witMeasure] fun _ ↦ (1 : ℝ) := Eventually.of_forall
      fun s ↦ by
        have hn1 : ‖witG t s‖ ≤ 1 := by
          cases t with
          | zero => cases s <;> simp [witG, norm_witVec]
          | succ k => exact witW_norm_le _ s
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hn1 4
    have hmono := condExp_mono (m := witFiltration t)
      ((hG_L4 t).integrable_norm_pow (by norm_num)) (integrable_const (1 : ℝ)) hpt
    rwa [condExp_const (witFiltration.le t)] at hmono
  have hrat : ramdaStepRatio η = fun t : ℕ ↦ 1 / ((t : ℝ) + 1) := funext ramdaStepRatio_witEta
  have hη_ns : ¬ Summable (ramdaStepRatio η) := by
    rw [hrat]
    simpa only [← Nat.cast_add_one] using
      (summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast
  have hη_sq : Summable fun t ↦ ramdaStepRatio η t ^ 2 := by rw [hrat]; exact hε_sum
  have hW_drift : ∀ᵐ s ∂witMeasure,
      Tendsto (fun t ↦ (ramdaStepRatio η t)⁻¹ * ‖witW (t + 1) s - witW t s‖) atTop (𝓝 0) := by
    refine Eventually.of_forall fun s ↦ ?_
    let b := Real.log (4 / 3)
    have hb : 0 < b := Real.log_pos (by norm_num)
    have hexp_eq : ∀ t : ℕ, Real.exp (-b * (t : ℝ)) = (3 / 4 : ℝ) ^ t := fun t ↦ by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity)]; norm_num
    have hlim_t : Tendsto (fun t : ℕ ↦ (t : ℝ) * (3 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
      ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp
        tendsto_natCast_atTop_atTop).congr fun t ↦ by
        simp only [Function.comp_def, Real.rpow_one, hexp_eq]
    have hlim_1 : Tendsto (fun t : ℕ ↦ (3 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hupper : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * (4 * (3 / 4 : ℝ) ^ t)) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using ((hlim_t.add hlim_1).const_mul 4).congr
        fun t ↦ by ring
    refine squeeze_zero (fun t ↦ by rw [ramdaStepRatio_witEta]; positivity) (fun t ↦ ?_) hupper
    rw [ramdaStepRatio_witEta, one_div, inv_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    cases t with
    | zero =>
      have hw0 : witW 0 s = 0 := by ext i; fin_cases i <;> simp [witW, witRec, witVec]
      simpa only [hw0, sub_zero, pow_zero, mul_one] using
        (witW_norm_le 1 s).trans (by norm_num : (1 : ℝ) ≤ 4)
    | succ k =>
      have htri : ‖witW (k + 2) s - witW (k + 1) s‖ ≤ ‖witWHat (k + 1) s‖ + ‖witWHat k s‖ :=
        norm_sub_le (witWHat (k + 1) s) (witWHat k s)
      have hk1 : (3 / 4 : ℝ) ^ (k + 1) + (3 / 4 : ℝ) ^ k ≤ 4 * (3 / 4 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k]
      exact htri.trans ((add_le_add (witWHat_norm_le (k + 1) s) (witWHat_norm_le k s)).trans hk1)
  have hψ_osc :
      Dynamics.IsOuterSemicontinuousAt (VariationalAnalysis.innerLimitingSubdiff ψ) 0 := by
    intro xs ys y hxst hys hyt
    have hc_psi : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1| :=
      continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (by simp [ψ]) (by simp [ψ]) hys hxst
      (by simpa only [ψ, EReal.toReal_coe, Function.comp_def] using (hc_psi.tendsto 0).comp hxst)
      ((innerSL ℝ).continuous.tendsto y |>.comp hyt)
  have hprox : VariationalAnalysis.IsProxRegularAt ψ 0 :=
    VariationalAnalysis.isProxRegularAt_of_convexOn_continuousAt
      ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
        dsimp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
          _ = a * |x 1| + b * |y 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]⟩
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).continuousAt
  have hsub : VariationalAnalysis.IsSubdiffContinuousAt ψ 0 :=
    VariationalAnalysis.isSubdiffContinuousAt_coe_of_continuousAt
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)).continuousAt
  have hri : -gradF 0 ∈ intrinsicInterior ℝ (VariationalAnalysis.innerLimitingSubdiff ψ 0) := by
    simpa only [gradF, neg_zero] using
      VariationalAnalysis.zero_mem_intrinsicInterior_innerLimitingSubdiff_abs_snd_eucl2
  have hconv_univ : ramdaConvergentEvent witWHat 0 = Set.univ := by
    ext s
    simp only [mem_ramdaConvergentEvent_iff, Set.mem_univ, iff_true]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ witWHat_norm_le t s)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1))
  refine ⟨witMeasure, witFiltration, f, gradF, ψ, M, 0, 0, 2, 1, 1, η, c, εSeq, witG, witW,
    witWHat, isProbabilityMeasure_witMeasure, htraj, hc_ns, hε_sum, hf_lip, hG_L4, hG_cond4,
    hη_ns, hη_sq, hW_drift, hψ_osc, hprox, hsub,
    VariationalAnalysis.isEmbeddedPartlySmoothAt_abs_snd_eucl2,
    hri, by rw [hconv_univ, measure_univ]; exact one_ne_zero,
    by rw [hconv_univ]; exact nullMeasurableSet_univ, ?_, ?_, ?_⟩
  · intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [witG, witVec] at h0; norm_num at h0
  · intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [witW, witRec, witVec] at h0; norm_num at h0
  · intro t s heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [witWHat, witVec, PiLp.zero_apply, Matrix.cons_val_zero, div_eq_zero_iff,
      neg_eq_zero] at h0
    rcases h0 with h | h
    · exact (witRec_bounds s t).2.2.2 h
    · linarith [Real.rpow_nonneg (by linarith [(witRec_bounds s t).1] : 0 ≤ (witRec s t).2.2)
        (1 / 3 : ℝ)]

end NonVacuityWitness

end Papers.arxiv_2403_14398
