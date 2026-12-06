module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Beckett Y. Zhou, Tim
   Albring, Nicolas R. Gauger, "Windowing Regularization Techniques for Unsteady Aerodynamic
   Shape Optimization", arXiv:2412.00604, https://arxiv.org/abs/2412.00604, DOI:
   https://doi.org/10.2514/1.J059983. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2412_00604.WindowingDefs
public import Papers.arxiv_2412_00604.ConvergenceRates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sensitivity Convergence of Windowed Time Averages (`arXiv:2412.00604`, Section 2 & Section 5)

This module formalizes the sensitivity analysis of period-averaged and windowed objective
functions for limit-cycle dynamical systems (`arXiv:2412.00604`, Section 2, Eqs.
(5)–(12), and Section 5, line 606) in standard Lean axioms:

1. **Chain rule, non-commutativity, and Leibniz differentiation (scalar & vector $\sigma$)**:
   - `hasDerivAt_limitCycleOutput`, `hasDerivAt_periodAverage_limitCycle`,
     `hasDerivAt_windowedAverage_limitCycle`, `periodAverage_deriv_ne_integral_deriv_witness`:
     scalar parameter differentiation and strict non-commutativity witness (`≠` in Eq. (5)).
   - `windowedAverageVec`, `hasGradientAt_limitCycleOutput`,
     `hasGradientAt_periodAverage_limitCycle`, `hasGradientAt_windowedAverage_limitCycle`:
     Banach/Hilbert-space generalizations for multidimensional parameter vectors
     $\sigma \in \mathbb{R}^{n_d}$ (`main.tex` line 86).
2. **Sensitivity convergence theorem (Theorem 1, Eq. (12))**:
   - `windowedSensitivity_sub_periodSensitivity_vec_le`,
     `windowedSensitivity_sub_periodSensitivity_le`,
     `hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le`,
     `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_le`, and
     `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le`:
     for any $C^l(\mathbb{R})$ window $w$ vanishing outside $(0, 1)$ that is piecewise
     $C^{l+2}$ on $[0, 1]$ (`PiecewiseContDiffOn (l + 2) w`), there exists $C > 0$ depending only
     on $l$ and $w$ such that for $\sigma \in \mathbb{R}^{n_d}$,
     $$\left\|\frac{\mathrm{d}}{\mathrm{d}\sigma} J_w(\sigma, M) -
       \frac{\mathrm{d}}{\mathrm{d}\sigma} J(\sigma)\right\|_1
     \le C \left(\|\partial_\sigma h\|_\infty k^{-p} +
       \left\|\frac{1}{T(\sigma)} \frac{\mathrm{d}T}{\mathrm{d}\sigma}(\sigma)\right\|_1
       \|\partial_s h\|_\infty k^{-(p - 1)}\right),$$
     where $p = \mathrm{windowConvergenceOrder}(l)$ and $k = \lceil M / T \rceil$.
   - `windowedSensitivity_sub_periodSensitivity_bv_le` and
     `windowedSensitivity_sub_periodSensitivity_piecewiseC1_le`: $l = -1$ ($p = 1$) class for all
     normalized bounded-variation and piecewise-$C^1$ windows (where the period-drift term is
     $\mathcal{O}(|\frac{T'}{T}|)$).
   - Super-polynomial convergence (`windowedSensitivity_superpolynomial`) for $C^\infty$ windows
     with uniform constant $C_{w,m} > 0$, plus concrete rates for `hannWindow` ($p_s = 2$) and
     `hannSquareWindow` ($p_s = 4$).
3. **Square-window non-convergence vs. Section 5 period-independent collapse**:
   - `squareWindow_sensitivity_nonconvergence_witness` and `not_tendsto_squareWindow_sensitivity`.
   - `periodIndependent_sensitivity_rate`, `periodIndependent_sensitivity_bv_rate`, and
     `squareWindow_sensitivity_rate_of_deriv_period_eq_zero`: when $T'(\sigma) = 0$, the
     period-drift term vanishes and sensitivity convergence upgrades to full $k^{-p}$ (or $k^{-1}$
     even for bounded-variation / `squareWindow`).

## Main declarations

- `Papers.arxiv_2412_00604.limitCycleOutput`, `Papers.arxiv_2412_00604.limitCycleOutputDeriv`,
  `Papers.arxiv_2412_00604.windowedAverageVec`
- `Papers.arxiv_2412_00604.hasDerivAt_limitCycleOutput`,
  `Papers.arxiv_2412_00604.hasDerivAt_periodAverage_limitCycle`,
  `Papers.arxiv_2412_00604.hasDerivAt_windowedAverage_limitCycle`,
  `Papers.arxiv_2412_00604.hasGradientAt_limitCycleOutput`,
  `Papers.arxiv_2412_00604.hasGradientAt_periodAverage_limitCycle`,
  `Papers.arxiv_2412_00604.hasGradientAt_windowedAverage_limitCycle`,
  `Papers.arxiv_2412_00604.periodAverage_deriv_ne_integral_deriv_witness`
- `Papers.arxiv_2412_00604.windowedSensitivity_sub_periodSensitivity_vec_le`,
  `Papers.arxiv_2412_00604.windowedSensitivity_sub_periodSensitivity_le`,
  `Papers.arxiv_2412_00604.windowedSensitivity_sub_periodSensitivity_bv_le`,
  `Papers.arxiv_2412_00604.windowedSensitivity_sub_periodSensitivity_piecewiseC1_le`,
  `Papers.arxiv_2412_00604.hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le`,
  `Papers.arxiv_2412_00604.hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_le`,
  `Papers.arxiv_2412_00604.hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le`,
  `Papers.arxiv_2412_00604.windowedSensitivity_superpolynomial`,
  `Papers.arxiv_2412_00604.hannWindow_sensitivity_rate`,
  `Papers.arxiv_2412_00604.hannSquareWindow_sensitivity_rate`
- `Papers.arxiv_2412_00604.squareWindow_sensitivity_nonconvergence_witness`,
  `Papers.arxiv_2412_00604.not_tendsto_squareWindow_sensitivity`,
  `Papers.arxiv_2412_00604.periodIndependent_sensitivity_rate`,
  `Papers.arxiv_2412_00604.periodIndependent_sensitivity_bv_rate`,
  `Papers.arxiv_2412_00604.squareWindow_sensitivity_rate_of_deriv_period_eq_zero`

## Source correspondence

- `main.tex` (Section 2, lines 86, 98–145; Section 5.1, lines 601–611):
  - `Eq. (5)`: `hasDerivAt_limitCycleOutput`, `hasDerivAt_periodAverage_limitCycle`,
    `periodAverage_deriv_ne_integral_deriv_witness`.
  - `Eq. (9)`: `hasDerivAt_windowedAverage_limitCycle`,
    `hasGradientAt_windowedAverage_limitCycle`.
  - `Theorem 1`, `Eq. (12)` (general $\sigma \in \mathbb{R}^{n_d}$ with
    $\|\frac{1}{T}\frac{\mathrm{d}T}{\mathrm{d}\sigma}\|_1$, piecewise $C^{l+2}$ and BV/$l=-1$):
    `windowedSensitivity_sub_periodSensitivity_le`,
    `windowedSensitivity_sub_periodSensitivity_bv_le`,
    `hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le`,
    `windowedSensitivity_superpolynomial`, `hannWindow_sensitivity_rate`,
    `hannSquareWindow_sensitivity_rate`.
  - Line 141 & Section 5.1 (line 606): `squareWindow_sensitivity_nonconvergence_witness`,
    `not_tendsto_squareWindow_sensitivity`, `periodIndependent_sensitivity_rate`,
    `periodIndependent_sensitivity_bv_rate`,
    `squareWindow_sensitivity_rate_of_deriv_period_eq_zero`.

## Formalization Notes

- Theorem 1 (`Eq. (12)`) is proved in full generality for
  both piecewise-$C^{l+2}$ windows (`PiecewiseContDiffOn (l + 2) w`) and $l = -1$
  bounded-variation / piecewise-$C^1$ windows, with uniform window-only constant $C_{l,w} > 0$,
  and for multidimensional $\sigma \in \mathbb{R}^{n_d}$ (`EuclideanSpace ℝ (Fin nd)`) with the
  exact $\ell_1$-norm period-drift term $\|\frac{1}{T}\frac{\mathrm{d}T}{\mathrm{d}\sigma}\|_1$.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2412_00604

/-! ### 1. Limit-Cycle Output Parametrization and Chain-Rule Sensitivities -/

section LimitCycleChainRule

/-- Limit-cycle output $g(t, \sigma) = h(t / T(\sigma), \sigma)$ parametrized by its $1$-periodic
profile $h(s, \sigma)$ and parameter-dependent period $T(\sigma)$. -/
@[expose] noncomputable def limitCycleOutput (h : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (t σ : ℝ) : ℝ :=
  h (t / T σ) σ

/-- Definitional expansion of `limitCycleOutput`. -/
theorem limitCycleOutput_def (h : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (t σ : ℝ) :
    limitCycleOutput h T t σ = h (t / T σ) σ :=
  rfl

/-- Exact point-wise design sensitivity $\frac{\mathrm{d}}{\mathrm{d}\sigma} g(t, \sigma)$ from
the chain rule on $g(t, \sigma) = h(t / T(\sigma), \sigma)$:
$\partial_\sigma h(t / T(\sigma), \sigma) -
\frac{T'(\sigma)}{T(\sigma)} \frac{t}{T(\sigma)} \partial_s h(t / T(\sigma), \sigma)$. -/
@[expose] noncomputable def limitCycleOutputDeriv (hs hσ : ℝ → ℝ → ℝ) (T T' : ℝ → ℝ)
    (t σ : ℝ) : ℝ :=
  hσ (t / T σ) σ - (T' σ / T σ) * (t / T σ) * hs (t / T σ) σ

/-- Definitional expansion of `limitCycleOutputDeriv`. -/
theorem limitCycleOutputDeriv_def (hs hσ : ℝ → ℝ → ℝ) (T T' : ℝ → ℝ) (t σ : ℝ) :
    limitCycleOutputDeriv hs hσ T T' t σ =
      hσ (t / T σ) σ - (T' σ / T σ) * (t / T σ) * hs (t / T σ) σ :=
  rfl

/-- When the period is independent of $\sigma$ ($T'(\sigma) = 0$), `limitCycleOutputDeriv`
reduces to the partial design derivative $\partial_\sigma h(t / T(\sigma), \sigma)$ alone. -/
theorem limitCycleOutputDeriv_of_deriv_period_eq_zero (hs hσ : ℝ → ℝ → ℝ) (T T' : ℝ → ℝ)
    {t σ : ℝ} (hT' : T' σ = 0) :
    limitCycleOutputDeriv hs hσ T T' t σ = hσ (t / T σ) σ := by
  simp [limitCycleOutputDeriv_def, hT']

/-- Chain-rule derivative of $\sigma' \mapsto h(t / T(\sigma'), \sigma')$ via total Fréchet
differentiability of the uncurried profile $(s, \sigma') \mapsto h(s, \sigma')$. -/
theorem hasDerivAt_limitCycleOutput {h : ℝ × ℝ → ℝ} {hs hσ : ℝ → ℝ → ℝ} {T : ℝ → ℝ}
    (t : ℝ) {σ : ℝ} (hT_pos : 0 < T σ) {T' : ℝ} (hT_deriv : HasDerivAt T T' σ)
    (hh_diff : HasFDerivAt h
      ((hs (t / T σ) σ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (hσ (t / T σ) σ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t / T σ, σ)) :
    HasDerivAt (fun σ' : ℝ ↦ h (t / T σ', σ'))
      (hσ (t / T σ) σ - (T' / T σ) * (t / T σ) * hs (t / T σ) σ) σ := by
  have hdiv : HasDerivAt (fun σ' : ℝ ↦ t / T σ') (-t * T' / (T σ) ^ 2) σ := by
    have hinv := hT_deriv.inv hT_pos.ne'
    have hmul := hinv.const_mul t
    refine (hmul.congr_of_eventuallyEq
      (Eventually.of_forall fun σ' ↦ (div_eq_mul_inv t (T σ')).symm)).congr_deriv ?_
    ring
  have hpair : HasDerivAt (fun σ' : ℝ ↦ (t / T σ', σ')) (-t * T' / (T σ) ^ 2, (1 : ℝ)) σ :=
    hdiv.prodMk (hasDerivAt_id σ)
  have hcomp := hh_diff.comp_hasDerivAt_of_eq σ hpair rfl
  convert hcomp using 1 <;> [rfl; (simp; field_simp [hT_pos.ne']; ring)]

/-- For any profile $h$ and $T(\sigma) > 0$, the period average of `limitCycleOutput` over
$[0, T(\sigma)]$ equals the fixed unit-interval integral $\int_0^1 h(s, \sigma)\,\mathrm{d}s$. -/
theorem periodAverage_limitCycleOutput_eq (h : ℝ → ℝ → ℝ) (T : ℝ → ℝ) {σ : ℝ}
    (hT : 0 < T σ) :
    periodAverage (fun t : ℝ ↦ limitCycleOutput h T t σ) 0 (T σ) =
      ∫ s in (0 : ℝ)..1, h s σ := by
  rw [periodAverage_eq_unit_integral (fun t : ℝ ↦ limitCycleOutput h T t σ) hT]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [periodRescaled_def, limitCycleOutput_def, mul_div_cancel_right₀ s hT.ne']

private lemma hasGradientAt_iff_hasDerivAt_real {f : ℝ → ℝ} {f' x : ℝ} :
    HasGradientAt f f' x ↔ HasDerivAt f f' x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasDerivAt_iff_hasFDerivAt]
  constructor <;> intro h <;> refine h.congr_fderiv (by ext; simp)

/-- Windowed time average for a vector-valued observable $g : \mathbb{R} \to E$ in any Banach space
$E$: $\frac{1}{M} \int_0^M w(t / M) \, g(t) \, \mathrm{d}t$. -/
@[expose] noncomputable def windowedAverageVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → ℝ) (g : ℝ → E) (M : ℝ) : E :=
  M⁻¹ • ∫ t in (0 : ℝ)..M, w (t / M) • g t

/-- Definitional expansion of `windowedAverageVec`. -/
theorem windowedAverageVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → ℝ) (g : ℝ → E) (M : ℝ) :
    windowedAverageVec w g M = M⁻¹ • ∫ t in (0 : ℝ)..M, w (t / M) • g t :=
  rfl

/-- Rescaled unit-interval form of `windowedAverageVec`: for $M > 0$,
`windowedAverageVec w g M = ∫ u in 0..1, w u • g (M * u)`. -/
theorem windowedAverageVec_eq_unit_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : ℝ → ℝ) (g : ℝ → E) {M : ℝ} (hM : 0 < M) :
    windowedAverageVec w g M = ∫ u in (0 : ℝ)..1, w u • g (M * u) := by
  rw [windowedAverageVec_def]
  have hsubst := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ w (u / M) • g u) hM.ne'
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [mul_zero, mul_one] at hsubst
  have heq : (∫ x in (0 : ℝ)..1, w ((M * x) / M) • g (M * x)) =
      ∫ u in (0 : ℝ)..1, w u • g (M * u) :=
    intervalIntegral.integral_congr fun u _ ↦ by rw [mul_div_cancel_left₀ u hM.ne']
  rw [heq] at hsubst
  exact hsubst.symm

/-- Helper: differentiate under a fixed interval integral over $[a, b]$ with respect to a Hilbert
parameter `σ' : Param`. -/
private lemma hasGradientAt_integral_of_dominated_loc {Param : Type*}
    [NormedAddCommGroup Param] [InnerProductSpace ℝ Param] [CompleteSpace Param]
    {F : ℝ → Param → ℝ} {gradF : ℝ → Param → Param} {a b ε B_grad : ℝ} {σ₀ : Param}
    (hab : a ≤ b) (hε : 0 < ε)
    (hF_int : ∀ σ' ∈ Metric.ball σ₀ ε, IntervalIntegrable (fun t : ℝ ↦ F t σ') volume a b)
    (hgradF_diff : ∀ t ∈ uIcc a b, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasGradientAt (fun x : Param ↦ F t x) (gradF t σ') σ')
    (hgradF_int0 : IntervalIntegrable (fun t : ℝ ↦ gradF t σ₀) volume a b)
    (hgradF_meas0 : AEStronglyMeasurable (fun t : ℝ ↦ gradF t σ₀) (volume.restrict (Ι a b)))
    (hgradF_bd : ∀ t ∈ Icc a b, ∀ σ' ∈ Metric.ball σ₀ (ε / 2), ‖gradF t σ'‖ ≤ B_grad) :
    HasGradientAt (fun σ' : Param ↦ ∫ t in a..b, F t σ') (∫ t in a..b, gradF t σ₀) σ₀ := by
  let L : Param →L[ℝ] StrongDual ℝ Param :=
    (InnerProductSpace.toDual ℝ Param).toContinuousLinearEquiv.toContinuousLinearMap
  have hL_norm : ∀ v : Param, ‖L v‖ = ‖v‖ := fun v ↦
    (InnerProductSpace.toDual ℝ Param).norm_map v
  let Bpos : ℝ := max B_grad 0
  have hBpos_nn : 0 ≤ Bpos := le_max_right _ _
  have hF_meas : ∀ᶠ σ' in 𝓝 σ₀,
      AEStronglyMeasurable (fun t : ℝ ↦ F t σ') (volume.restrict (Ι a b)) := by
    filter_upwards [Metric.ball_mem_nhds σ₀ hε] with σ' hσ'
    rw [uIoc_of_le hab]
    exact (hF_int σ' hσ').1.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ L (gradF t σ₀))
      (volume.restrict (Ι a b)) :=
    L.continuous.comp_aestronglyMeasurable hgradF_meas0
  have h_lip : ∀ᵐ t ∂volume, t ∈ Ι a b →
      LipschitzOnWith (Real.nnabs Bpos) (fun σ' : Param ↦ F t σ') (Metric.ball σ₀ (ε / 2)) := by
    refine ae_of_all volume fun t ht ↦ ?_
    rw [uIoc_of_le hab] at ht
    have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
    refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun σ' ↦ L (gradF t σ'))
      (fun σ' hσ' ↦ (hasGradientAt_iff_hasFDerivAt.mp
        (hgradF_diff t (Icc_subset_uIcc ht_Icc) σ'
          (Metric.ball_subset_ball (by linarith) hσ'))).hasFDerivWithinAt)
      (fun σ' hσ' ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, abs_of_nonneg hBpos_nn, hL_norm]
        exact (hgradF_bd t ht_Icc σ' hσ').trans (le_max_left _ _))
      (convex_ball σ₀ (ε / 2))
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι a b →
      HasFDerivAt (fun σ' : Param ↦ F t σ') (L (gradF t σ₀)) σ₀ := by
    refine ae_of_all volume fun t ht ↦ ?_
    exact hasGradientAt_iff_hasFDerivAt.mp
      (hgradF_diff t (uIoc_subset_uIcc ht) σ₀ (Metric.mem_ball_self hε))
  have hint_rule := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (F := fun σ' t ↦ F t σ') (F' := fun t ↦ L (gradF t σ₀))
    (Metric.ball_mem_nhds σ₀ (half_pos hε)) hF_meas (hF_int σ₀ (Metric.mem_ball_self hε))
    hF'_meas h_lip intervalIntegrable_const h_diff
  have hcomm := L.intervalIntegral_comp_comm hgradF_int0
  exact hasGradientAt_iff_hasFDerivAt.mpr (hcomm ▸ hint_rule.2)

/-- Chain-rule gradient of $\sigma' \mapsto h(t / T(\sigma'), \sigma')$ over any Hilbert parameter
space `Param` ($\sigma \in \mathbb{R}^{n_d}$). -/
theorem hasGradientAt_limitCycleOutput {Param : Type*}
    [NormedAddCommGroup Param] [InnerProductSpace ℝ Param] [CompleteSpace Param]
    {h : ℝ × Param → ℝ} {hs : ℝ → Param → ℝ} {hσ : ℝ → Param → Param} {T : Param → ℝ}
    (t : ℝ) {σ : Param} (hT_pos : 0 < T σ) {gradT : Param}
    (hT_grad : HasGradientAt T gradT σ)
    (hh_diff : HasFDerivAt h
      ((hs (t / T σ) σ) • ContinuousLinearMap.fst ℝ ℝ Param +
        ((InnerProductSpace.toDual ℝ Param) (hσ (t / T σ) σ)).comp
          (ContinuousLinearMap.snd ℝ ℝ Param))
      (t / T σ, σ)) :
    HasGradientAt (fun σ' : Param ↦ h (t / T σ', σ'))
      (hσ (t / T σ) σ - ((t / T σ) * hs (t / T σ) σ) • ((T σ)⁻¹ • gradT)) σ := by
  have hT_fderiv : HasFDerivAt T ((InnerProductSpace.toDual ℝ Param) gradT) σ :=
    hasGradientAt_iff_hasFDerivAt.mp hT_grad
  have hinv_outer : HasDerivAt (fun y : ℝ ↦ t * y⁻¹) (-(t / (T σ) ^ 2)) (T σ) := by
    refine ((hasDerivAt_inv hT_pos.ne').const_mul t).congr_deriv ?_
    ring
  have hdiv : HasFDerivAt (fun σ' : Param ↦ t / T σ')
      ((-(t / (T σ) ^ 2)) • (InnerProductSpace.toDual ℝ Param) gradT) σ := by
    have hcomp := hinv_outer.comp_hasFDerivAt σ hT_fderiv
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun σ' ↦ ?_)).congr_fderiv ?_
    · exact (div_eq_mul_inv t (T σ')).symm
    · ext v; simp [smul_eq_mul]
  have hp : HasFDerivAt (fun σ' : Param ↦ (t / T σ', σ'))
      (((-(t / (T σ) ^ 2)) • (InnerProductSpace.toDual ℝ Param) gradT).prod
        (ContinuousLinearMap.id ℝ Param)) σ :=
    hdiv.prodMk (hasFDerivAt_id σ)
  have hcomp := HasFDerivAt.comp (f := fun σ' : Param ↦ (t / T σ', σ')) σ hh_diff hp
  refine hasGradientAt_iff_hasFDerivAt.mpr (hcomp.congr_fderiv ?_)
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_smul, sub_apply]
  ring

/-- Differentiating the period average $J(\sigma') = \int_0^1 h(s, \sigma')\,\mathrm{d}s$ over a
finite-dimensional Hilbert parameter space `Param` yields $\int_0^1 \partial_\sigma h(s, \sigma)\,
\mathrm{d}s$. -/
theorem hasGradientAt_periodAverage_limitCycle {Param : Type*}
    [NormedAddCommGroup Param] [InnerProductSpace ℝ Param] [CompleteSpace Param]
    [FiniteDimensional ℝ Param]
    {h : ℝ → Param → ℝ} {hσ : ℝ → Param → Param} {T : Param → ℝ}
    {σ₀ : Param} {ε : ℝ} (hε : 0 < ε)
    (hT_pos : ∀ σ' ∈ Metric.ball σ₀ ε, 0 < T σ')
    (h_int : ∀ σ' ∈ Metric.ball σ₀ ε, IntervalIntegrable (fun s : ℝ ↦ h s σ') volume 0 1)
    (hh_grad : ∀ s ∈ uIcc (0 : ℝ) 1, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasGradientAt (fun x : Param ↦ h s x) (hσ s σ') σ')
    (hσ_cont : ContinuousOn (fun p : ℝ × Param ↦ hσ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall σ₀ (ε / 2))) :
    HasGradientAt
      (fun σ' : Param ↦ periodAverage (fun t : ℝ ↦ h (t / T σ') σ') 0 (T σ'))
      (∫ s in (0 : ℝ)..1, hσ s σ₀) σ₀ := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall σ₀ (ε / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall σ₀ (ε / 2))
  have hne : (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall σ₀ (ε / 2)).Nonempty :=
    ⟨(0, σ₀), left_mem_Icc.mpr zero_le_one, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨⟨s₀, σ₁⟩, _, hmax⟩ := hcomp.exists_isMaxOn hne hσ_cont.norm
  have hcont0 : ContinuousOn (fun s : ℝ ↦ hσ s σ₀) (Icc (0 : ℝ) 1) :=
    hσ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ mk_mem_prod hy (Metric.mem_closedBall_self (by positivity))
  have hint0 : IntervalIntegrable (fun s : ℝ ↦ hσ s σ₀) volume 0 1 :=
    hcont0.intervalIntegrable_of_Icc zero_le_one
  have hmeas0 : AEStronglyMeasurable (fun s : ℝ ↦ hσ s σ₀) (volume.restrict (Ι (0 : ℝ) 1)) := by
    rw [uIoc_of_le zero_le_one]
    exact (hcont0.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ' ∈ Metric.ball σ₀ (ε / 2),
      ‖hσ s σ'‖ ≤ ‖hσ s₀ σ₁‖ := fun s hs σ' hσ' ↦
    hmax (mk_mem_prod hs (Metric.ball_subset_closedBall hσ'))
  have hrule :=
    hasGradientAt_integral_of_dominated_loc zero_le_one hε h_int hh_grad hint0 hmeas0 hbd
  refine hrule.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds σ₀ hε] with σ' hσ'
  rw [periodAverage_eq_unit_integral (fun t : ℝ ↦ h (t / T σ') σ') (hT_pos σ' hσ')]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [periodRescaled_def, mul_div_cancel_right₀ s (hT_pos σ' hσ').ne']

/-- Differentiating the windowed time average $\sigma' \mapsto J_w(\sigma', M)$ over a
finite-dimensional Hilbert parameter space `Param` (Eq. (9)). -/
theorem hasGradientAt_windowedAverage_limitCycle {Param : Type*}
    [NormedAddCommGroup Param] [InnerProductSpace ℝ Param] [CompleteSpace Param]
    [FiniteDimensional ℝ Param]
    {w : ℝ → ℝ} {g : ℝ → Param → ℝ} {gradG : ℝ → Param → Param}
    {M : ℝ} {σ₀ : Param} {ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hw_cont : Continuous w)
    (hg_int : ∀ σ' ∈ Metric.ball σ₀ ε, IntervalIntegrable (fun t : ℝ ↦ g t σ') volume 0 M)
    (hg_grad : ∀ t ∈ uIcc (0 : ℝ) M, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasGradientAt (fun x : Param ↦ g t x) (gradG t σ') σ')
    (hgradG_cont : ContinuousOn (fun p : ℝ × Param ↦ gradG p.1 p.2)
      (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2))) :
    HasGradientAt
      (fun σ' : Param ↦ windowedAverage w (fun t : ℝ ↦ g t σ') M)
      (windowedAverageVec w (fun t : ℝ ↦ gradG t σ₀) M) σ₀ := by
  let f : ℝ → Param → ℝ := fun t σ' ↦ w (t / M) * g t σ'
  let gf : ℝ → Param → Param := fun t σ' ↦ w (t / M) • gradG t σ'
  have hf_cont_w : Continuous (fun t : ℝ ↦ w (t / M)) := hw_cont.comp (continuous_id.div_const M)
  have hf_int : ∀ σ' ∈ Metric.ball σ₀ ε,
      IntervalIntegrable (fun t : ℝ ↦ f t σ') volume 0 M := fun σ' hσ' ↦
    (hg_int σ' hσ').continuousOn_mul hf_cont_w.continuousOn
  have hgf_diff : ∀ t ∈ uIcc (0 : ℝ) M, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasGradientAt (fun x : Param ↦ f t x) (gf t σ') σ' := fun t ht σ' hσ' ↦ by
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hg_grad t ht σ' hσ')).const_smul (w (t / M))
    refine hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv ?_)
    ext v; simp [gf]
  have hgf_joint : ContinuousOn (fun p : ℝ × Param ↦ gf p.1 p.2)
      (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)) :=
    (hf_cont_w.comp continuous_fst).continuousOn.smul hgradG_cont
  have hcomp : IsCompact (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall σ₀ (ε / 2))
  have hne : (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)).Nonempty :=
    ⟨(0, σ₀), left_mem_Icc.mpr hM.le, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨⟨t₀, σ₁⟩, _, hmax⟩ := hcomp.exists_isMaxOn hne hgf_joint.norm
  have hcont0 : ContinuousOn (fun t : ℝ ↦ gf t σ₀) (Icc (0 : ℝ) M) :=
    hgf_joint.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ mk_mem_prod hy (Metric.mem_closedBall_self (by positivity))
  have hint0 : IntervalIntegrable (fun t : ℝ ↦ gf t σ₀) volume 0 M :=
    hcont0.intervalIntegrable_of_Icc hM.le
  have hmeas0 : AEStronglyMeasurable (fun t : ℝ ↦ gf t σ₀) (volume.restrict (Ι (0 : ℝ) M)) := by
    rw [uIoc_of_le hM.le]
    exact (hcont0.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbd : ∀ t ∈ Icc (0 : ℝ) M, ∀ σ' ∈ Metric.ball σ₀ (ε / 2),
      ‖gf t σ'‖ ≤ ‖gf t₀ σ₁‖ := fun t ht σ' hσ' ↦
    hmax (mk_mem_prod ht (Metric.ball_subset_closedBall hσ'))
  have hrule := hasGradientAt_integral_of_dominated_loc hM.le hε hf_int hgf_diff hint0 hmeas0 hbd
  refine hasGradientAt_iff_hasFDerivAt.mpr
    ((((hasGradientAt_iff_hasFDerivAt.mp hrule).const_smul M⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [windowedAverage_def, f])).congr_fderiv ?_)
  ext v; simp [windowedAverageVec_def, gf]

/-- Differentiating the true period average
$J(\sigma') = \frac{1}{T(\sigma')} \int_0^{T(\sigma')} h(t / T(\sigma'), \sigma')\,\mathrm{d}t
= \int_0^1 h(s, \sigma')\,\mathrm{d}s$ under the fixed unit integral yields
$\int_0^1 \partial_\sigma h(s, \sigma)\,\mathrm{d}s$. -/
theorem hasDerivAt_periodAverage_limitCycle {h hσ : ℝ → ℝ → ℝ} {T : ℝ → ℝ}
    {σ₀ ε : ℝ} (hε : 0 < ε)
    (hT_pos : ∀ σ' ∈ Metric.ball σ₀ ε, 0 < T σ')
    (h_int : ∀ σ' ∈ Metric.ball σ₀ ε, IntervalIntegrable (fun s : ℝ ↦ h s σ') volume 0 1)
    (hh_deriv : ∀ s ∈ uIcc (0 : ℝ) 1, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasDerivAt (fun x : ℝ ↦ h s x) (hσ s σ') σ')
    (hσ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ hσ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall σ₀ (ε / 2))) :
    HasDerivAt
      (fun σ' : ℝ ↦ periodAverage (fun t : ℝ ↦ limitCycleOutput h T t σ') 0 (T σ'))
      (∫ s in (0 : ℝ)..1, hσ s σ₀) σ₀ :=
  hasGradientAt_iff_hasDerivAt_real.mp <|
    hasGradientAt_periodAverage_limitCycle hε hT_pos h_int
      (fun s hs σ' hσ' ↦ hasGradientAt_iff_hasDerivAt_real.mpr (hh_deriv s hs σ' hσ')) hσ_cont

/-- Differentiating the windowed time average (Eq. (9), `main.tex` line 117)
under the fixed $[0, M]$ integral sign:
$\frac{\mathrm{d}}{\mathrm{d}\sigma} J_w(\sigma, M) =
\frac{1}{M} \int_0^M w(t / M) \frac{\partial g}{\partial \sigma}(t, \sigma)\,\mathrm{d}t$. -/
theorem hasDerivAt_windowedAverage_limitCycle {w : ℝ → ℝ} {g gσ : ℝ → ℝ → ℝ}
    {M σ₀ ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hw_cont : Continuous w)
    (hg_int : ∀ σ' ∈ Metric.ball σ₀ ε, IntervalIntegrable (fun t : ℝ ↦ g t σ') volume 0 M)
    (hg_deriv : ∀ t ∈ uIcc (0 : ℝ) M, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasDerivAt (fun x : ℝ ↦ g t x) (gσ t σ') σ')
    (hgσ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ gσ p.1 p.2)
      (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2))) :
    HasDerivAt
      (fun σ' : ℝ ↦ windowedAverage w (fun t : ℝ ↦ g t σ') M)
      (windowedAverage w (fun t : ℝ ↦ gσ t σ₀) M) σ₀ :=
  hasGradientAt_iff_hasDerivAt_real.mp <| by
    simpa only [windowedAverageVec_def, smul_eq_mul, ← windowedAverage_def] using
      hasGradientAt_windowedAverage_limitCycle hM hε hw_cont hg_int
        (fun t ht σ' hσ' ↦ hasGradientAt_iff_hasDerivAt_real.mpr (hg_deriv t ht σ' hσ')) hgσ_cont

/-- Helper: $\int_0^M \cos(2\pi t / x)\,\mathrm{d}t = \frac{x}{2\pi} \sin(2\pi M / x)$ for
$x > 0$. -/
private lemma intervalIntegral_cos_two_pi_div {x M : ℝ} (hx : 0 < x) :
    (∫ t in (0 : ℝ)..M, Real.cos (2 * Real.pi * t / x)) =
      (x / (2 * Real.pi)) * Real.sin (2 * Real.pi * M / x) := by
  let F : ℝ → ℝ := fun t ↦ (x / (2 * Real.pi)) * Real.sin (2 * Real.pi * t / x)
  have hF : ∀ t ∈ uIcc (0 : ℝ) M, HasDerivAt F (Real.cos (2 * Real.pi * t / x)) t := by
    intro t _
    have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u / x) (2 * Real.pi / x) t := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_id t).const_mul (2 * Real.pi / x)
    have hsin := hlin.sin.const_mul (x / (2 * Real.pi))
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    refine hsin.congr_deriv ?_
    field_simp [hx.ne', hpi]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * t / x)) volume 0 M := by
    have hcont : Continuous (fun t : ℝ ↦ Real.cos (2 * Real.pi * t / x)) := by fun_prop
    exact hcont.intervalIntegrable 0 M
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  simp [F]

/-- **Non-commutativity of differentiation and integration (Eq. (5), `main.tex`
line 100)**: for $g(t, \sigma) = 1 + \cos(2\pi t / \sigma)$ of period $T(\sigma) = \sigma > 0$,
$\frac{\mathrm{d}}{\mathrm{d}\sigma}\!\left(\frac{1}{\sigma} \int_0^\sigma g(t, \sigma)\,
\mathrm{d}t\right) = 0$, whereas $\frac{1}{\sigma} \int_0^\sigma \frac{\partial g}{\partial
\sigma}(t, \sigma)\,\mathrm{d}t = -\frac{1}{\sigma} \ne 0$. -/
theorem periodAverage_deriv_ne_integral_deriv_witness {σ : ℝ} (hσ : 0 < σ) :
    let g : ℝ → ℝ → ℝ := fun t x ↦ 1 + Real.cos (2 * Real.pi * t / x)
    let gσ : ℝ → ℝ → ℝ := fun t x ↦ (2 * Real.pi * t / x ^ 2) * Real.sin (2 * Real.pi * t / x)
    deriv (fun x : ℝ ↦ periodAverage (fun t : ℝ ↦ g t x) 0 x) σ ≠
      periodAverage (fun t : ℝ ↦ gσ t σ) 0 σ := by
  intro g gσ
  have h_ev : (fun x : ℝ ↦ periodAverage (fun t : ℝ ↦ g t x) 0 x) =ᶠ[𝓝 σ]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hσ] with x (hx : 0 < x)
    rw [periodAverage_def, zero_add]
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 x := intervalIntegrable_const
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * t / x)) volume 0 x := by
      have hcont : Continuous (fun t : ℝ ↦ Real.cos (2 * Real.pi * t / x)) := by fun_prop
      exact hcont.intervalIntegrable 0 x
    have hcos_int : (∫ t in (0 : ℝ)..x, Real.cos (2 * Real.pi * t / x)) = 0 := by
      rw [intervalIntegral_cos_two_pi_div hx, mul_div_cancel_right₀ _ hx.ne', Real.sin_two_pi,
        mul_zero]
    have hadd : (∫ t in (0 : ℝ)..x, (1 + Real.cos (2 * Real.pi * t / x))) =
        (∫ _ in (0 : ℝ)..x, (1 : ℝ)) + ∫ t in (0 : ℝ)..x, Real.cos (2 * Real.pi * t / x) :=
      intervalIntegral.integral_add hint1 hint2
    dsimp [g]
    rw [hadd, hcos_int, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      inv_mul_cancel₀ hx.ne']
  have hlhs : deriv (fun x : ℝ ↦ periodAverage (fun t : ℝ ↦ g t x) 0 x) σ = 0 := by
    rw [h_ev.deriv_eq]
    simp
  have hrhs : periodAverage (fun t : ℝ ↦ gσ t σ) 0 σ = -σ⁻¹ := by
    rw [periodAverage_def, zero_add]
    let P : ℝ → ℝ := fun t ↦
      (1 / (2 * Real.pi)) * Real.sin (2 * Real.pi * t / σ) -
        (t / σ) * Real.cos (2 * Real.pi * t / σ)
    have hP : ∀ t ∈ uIcc (0 : ℝ) σ, HasDerivAt P (gσ t σ) t := by
      intro t _
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u / σ) (2 * Real.pi / σ) t := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (hasDerivAt_id t).const_mul (2 * Real.pi / σ)
      have hterm1 := hlin.sin.const_mul (1 / (2 * Real.pi))
      have hterm2 := ((hasDerivAt_id t).div_const σ).mul hlin.cos
      have hsub := hterm1.sub hterm2
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp [gσ, id]
      field_simp [hσ.ne', hpi]
      ring
    have hgσ_int : IntervalIntegrable (fun t : ℝ ↦ gσ t σ) volume 0 σ := by
      have hcont : Continuous (fun t : ℝ ↦ gσ t σ) := by
        dsimp [gσ]
        fun_prop
      exact hcont.intervalIntegrable 0 σ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hgσ_int]
    have hPσ : P σ = -1 := by
      simp [P, div_self hσ.ne', mul_div_cancel_right₀ _ hσ.ne', Real.sin_two_pi, Real.cos_two_pi]
    have hP0 : P 0 = 0 := by
      simp [P]
    rw [hPσ, hP0, sub_zero, mul_neg, mul_one]
  rw [hlhs, hrhs]
  simp [hσ.ne']

end LimitCycleChainRule

/-! ### 2. Sensitivity Convergence Theorem (Theorem 1, Eq. (12)) -/

section SensitivityConvergenceRate

/-- For any $1$-periodic function $h : \mathbb{R} \to \mathbb{R}$ with continuous derivative
$h_s : \mathbb{R} \to \mathbb{R}$, $h_s$ is $1$-periodic and has zero unit-period integral. -/
theorem periodic_and_integral_eq_zero_of_hasDerivAt {h hs : ℝ → ℝ}
    (hh_per : Function.Periodic h 1) (hh_deriv : ∀ s : ℝ, HasDerivAt h (hs s) s)
    (hs_cont : Continuous hs) :
    Function.Periodic hs 1 ∧ (∫ s in (0 : ℝ)..1, hs s) = 0 := by
  have hs_eq : hs = deriv h := funext fun s ↦ (hh_deriv s).deriv.symm
  refine ⟨?_, ?_⟩
  · rw [hs_eq]
    intro s
    rw [← deriv_comp_add_const h 1 s, show (fun x : ℝ ↦ h (x + 1)) = h from funext hh_per]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hh_deriv s)
      (hs_cont.intervalIntegrable 0 1)]
    have h10 : h 1 = h 0 := by simpa using hh_per 0
    rw [h10, sub_self]

private lemma self_le_windowConvergenceOrder (l : ℕ) : l ≤ windowConvergenceOrder l := by
  change l ≤ if l % 2 = 0 then l + 1 else l + 2
  split_ifs <;> omega

private lemma windowConvergenceOrder_one : windowConvergenceOrder 1 = 3 := rfl

private lemma windowConvergenceOrder_three : windowConvergenceOrder 3 = 5 := rfl

private lemma rescaled_hσ_props {hσ : ℝ → ℝ} {T Bσ : ℝ} (hT : 0 < T)
    (hσ_cont : Continuous hσ) (hσ_per : Function.Periodic hσ 1)
    (hBσ : ∀ s : ℝ, |hσ s| ≤ Bσ) :
    Continuous (fun t : ℝ ↦ hσ (t / T)) ∧
      Function.Periodic (fun t : ℝ ↦ hσ (t / T)) T ∧
      (∀ s : ℝ, |periodRescaled (fun t : ℝ ↦ hσ (t / T)) T s| ≤ Bσ) ∧
      periodAverage (fun t : ℝ ↦ hσ (t / T)) 0 T = ∫ s in (0 : ℝ)..1, hσ s := by
  have hcont : Continuous (fun t : ℝ ↦ hσ (t / T)) := hσ_cont.comp (continuous_id.div_const T)
  have hper : Function.Periodic (fun t : ℝ ↦ hσ (t / T)) T := fun t ↦ by
    change hσ ((t + T) / T) = hσ (t / T)
    rw [add_div, div_self hT.ne']
    exact hσ_per (t / T)
  have hres : ∀ s : ℝ, periodRescaled (fun t : ℝ ↦ hσ (t / T)) T s = hσ s := fun s ↦ by
    rw [periodRescaled_def]
    exact congrArg hσ (mul_div_cancel_right₀ s hT.ne')
  have hB' : ∀ s : ℝ, |periodRescaled (fun t : ℝ ↦ hσ (t / T)) T s| ≤ Bσ := fun s ↦ by
    rw [hres s]
    exact hBσ s
  have havg : periodAverage (fun t : ℝ ↦ hσ (t / T)) 0 T = ∫ s in (0 : ℝ)..1, hσ s := by
    rw [periodAverage_eq_unit_integral (fun t : ℝ ↦ hσ (t / T)) hT]
    exact intervalIntegral.integral_congr fun s _ ↦ hres s
  exact ⟨hcont, hper, hB', havg⟩

/-- Algebraic exponent comparison `windowConvergenceOrder l - 1 ≤ l + 1` for every
$l \in \mathbb{N}$. -/
theorem windowConvergenceOrder_sub_one_le (l : ℕ) :
    windowConvergenceOrder l - 1 ≤ l + 1 := by
  have h := windowConvergenceOrder_le_add_two l
  omega

/-- Exact unit-interval splitting of the vector-valued windowed sensitivity error in any Banach
space `E`. -/
theorem windowedSensitivity_sub_integral_vec_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {w hs : ℝ → ℝ} {hσ : ℝ → E} {T : ℝ} {gT : E} {M : ℝ}
    (hw_cont : Continuous w) (_hT : 0 < T) (hM : 0 < M)
    (hs_cont : Continuous hs) (hσ_cont : Continuous hσ) :
    windowedAverageVec w
        (fun t : ℝ ↦ hσ (t / T) - ((t / T) * hs (t / T)) • gT) M -
      (∫ s in (0 : ℝ)..1, hσ s) =
      (windowedAverageVec w (fun t : ℝ ↦ hσ (t / T)) M - ∫ s in (0 : ℝ)..1, hσ s) -
      ((M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)) • gT := by
  rw [windowedAverageVec_eq_unit_integral w _ hM, windowedAverageVec_eq_unit_integral w _ hM]
  have hc1 : Continuous (fun u : ℝ ↦ w u • hσ ((M * u) / T)) :=
    hw_cont.smul (hσ_cont.comp ((continuous_const.mul continuous_id).div_const T))
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ w u • hσ ((M * u) / T)) volume 0 1 :=
    hc1.intervalIntegrable 0 1
  have hc2 : Continuous (fun u : ℝ ↦ ((M / T) * (u * w u) * hs ((M / T) * u)) • gT) :=
    ((continuous_const.mul (continuous_id.mul hw_cont)).mul
      (hs_cont.comp (continuous_const.mul continuous_id))).smul continuous_const
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (((M / T) * (u * w u) * hs ((M / T) * u))) • gT) volume 0 1 :=
    hc2.intervalIntegrable 0 1
  have hcongr1 : ∫ u in (0 : ℝ)..1,
      w u • (hσ ((M * u) / T) - (((M * u) / T) * hs ((M * u) / T)) • gT) =
      ∫ u in (0 : ℝ)..1,
        (w u • hσ ((M * u) / T) -
          ((M / T) * (u * w u) * hs ((M / T) * u)) • gT) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [smul_sub, smul_smul]; congr 2
    rw [show (M * u) / T = (M / T) * u by ring]; ring
  rw [hcongr1, intervalIntegral.integral_sub hint1 hint2]
  have hint_s : (∫ u in (0 : ℝ)..1, ((M / T) * (u * w u) * hs ((M / T) * u)) • gT) =
      ((M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)) • gT := by
    rw [intervalIntegral.integral_smul_const, ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hint_s]; abel

/-- Exact unit-interval splitting of the scalar windowed sensitivity error. -/
theorem windowedSensitivity_sub_integral_eq {w hs hσ : ℝ → ℝ} {T T' M : ℝ}
    (hw_cont : Continuous w) (hT : 0 < T) (hM : 0 < M)
    (hs_cont : Continuous hs) (hσ_cont : Continuous hσ) :
    windowedAverage w
        (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
      (∫ s in (0 : ℝ)..1, hσ s) =
      (windowedAverage w (fun t : ℝ ↦ hσ (t / T)) M -
        periodAverage (fun t : ℝ ↦ hσ (t / T)) 0 T) -
      (T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u) := by
  have hper_eq : periodAverage (fun t : ℝ ↦ hσ (t / T)) 0 T = ∫ s in (0 : ℝ)..1, hσ s := by
    rw [periodAverage_eq_unit_integral _ hT]
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [periodRescaled_def, mul_div_cancel_right₀ s hT.ne']
  have hvec := windowedSensitivity_sub_integral_vec_eq (E := ℝ) hw_cont hT hM hs_cont hσ_cont
    (gT := T' / T) (hσ := hσ)
  simp only [windowedAverageVec_def, smul_eq_mul, ← windowedAverage_def] at hvec
  have hfun : (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) =
      (fun t : ℝ ↦ hσ (t / T) - ((t / T) * hs (t / T)) * (T' / T)) := by ext t; ring
  rw [hfun, hvec, hper_eq]; ring

/-- **Banach-space Sensitivity Convergence Theorem (Theorem 1, Eq. (12))**:
for any $C^l(\mathbb{R})$ window $w$ vanishing outside $(0, 1)$ that is piecewise $C^{l+2}$ on
$[0, 1]$, there exists $C > 0$ depending only on $l, w$ such that for every Banach space $E$,
direction $g_T \in E$, continuous $1$-periodic $\partial_\sigma h : \mathbb{R} \to E$ bounded by
$B_\sigma$, and continuous zero-mean $1$-periodic $\partial_s h : \mathbb{R} \to \mathbb{R}$
bounded by $B_s$:
$$\left\|\text{windowedAverageVec}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h\right\|_E
\le C \left(B_\sigma k^{-p} + \|g_T\|_E B_s k^{-(p - 1)}\right)$$
for all $M \ge T > 0$. -/
theorem windowedSensitivity_sub_periodSensitivity_vec_le {l : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {hs : ℝ → ℝ} {hσ : ℝ → E} {T Bσ Bs : ℝ} {gT : E},
      0 < T → Continuous hs → Function.Periodic hs 1 → (∫ s in (0 : ℝ)..1, hs s) = 0 →
      Continuous hσ → Function.Periodic hσ 1 →
      (∀ s : ℝ, ‖hσ s‖ ≤ Bσ) → (∀ s : ℝ, |hs s| ≤ Bs) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        ‖windowedAverageVec w
            (fun t : ℝ ↦ hσ (t / T) - ((t / T) * hs (t / T)) • gT) M -
          (∫ s in (0 : ℝ)..1, hσ s)‖ ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
            ‖gT‖ * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
  have hw_vanish : ∀ u : ℝ, u ∉ Ioo (0 : ℝ) 1 → w u = 0 :=
    fun u hu ↦ hw.isWindowFunction.eq_zero_of_notMem_Ioo hu
  let wMul : ℝ → ℝ := fun u ↦ u * w u
  have hwMul_vanish : ∀ u : ℝ, u ∉ Ioo (0 : ℝ) 1 → wMul u = 0 := fun u hu ↦ by
    dsimp [wMul]; rw [hw_vanish u hu, mul_zero]
  obtain ⟨C1, hC1_pos, hC1⟩ := norm_integral_smul_rescaled_piecewise_le hw_vanish hw.contDiff hpw
  obtain ⟨C2, hC2_pos, hC2⟩ := norm_integral_smul_rescaled_piecewise_le hwMul_vanish
    (contDiff_id.mul hw.contDiff) hpw.id_mul
  let C : ℝ := max (2 * C1 * 2 ^ (l + 2)) (C2 * 2 ^ (l + 1)) + 1
  have hC_pos : 0 < C := by positivity
  have hC1_le : 2 * C1 * 2 ^ (l + 2) ≤ C :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hC2_le : C2 * 2 ^ (l + 1) ≤ C :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨C, hC_pos, fun {E} _ _ _ {hs} {hσ} {T} {Bσ} {Bs} {gT}
      hT hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs M hMT ↦ ?_⟩
  dsimp only
  let k : ℕ := Nat.ceil (M / T)
  have hM : 0 < M := lt_of_lt_of_le hT hMT
  have hMT_pos : 0 < M / T := div_pos hM hT
  have hw_cont : Continuous w := hw.contDiff.continuous
  rw [windowedSensitivity_sub_integral_vec_eq hw_cont hT hM hs_cont hσ_cont]
  obtain ⟨hr_le, hk_one⟩ := inv_ratio_le_two_inv_ceil hT hMT
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_one
  have hk_inv_nn : 0 ≤ ((k : ℝ)⁻¹) := inv_nonneg.mpr hk_pos.le
  have hk_inv_le1 : ((k : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk_one)
  have hBσ_nn : 0 ≤ Bσ := le_trans (norm_nonneg (hσ 0)) (hBσ 0)
  have hBs_nn : 0 ≤ Bs := le_trans (abs_nonneg (hs 0)) (hBs 0)
  let φσ : ℝ → E := periodicZeroMean hσ
  have hφσ_cont : Continuous φσ := continuous_periodicZeroMean hσ_cont
  have hφσ_per : Function.Periodic φσ 1 := periodic_one_periodicZeroMean hσ_per
  have hφσ_int : (∫ s in (0 : ℝ)..1, φσ s) = 0 :=
    integral_periodicZeroMean (hσ_cont.intervalIntegrable 0 1)
  have hφσ_bd : ∀ s : ℝ, ‖φσ s‖ ≤ 2 * Bσ := fun s ↦ norm_periodicZeroMean_le hBσ s
  have hterm1 : ‖windowedAverageVec w (fun t : ℝ ↦ hσ (t / T)) M - ∫ s in (0 : ℝ)..1, hσ s‖ ≤
      C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l)) := by
    rw [windowedAverageVec_eq_unit_integral w _ hM]
    let J : E := ∫ s in (0 : ℝ)..1, hσ s
    have hci1 : Continuous (fun u : ℝ ↦ w u • hσ ((M * u) / T)) :=
      hw_cont.smul (hσ_cont.comp ((continuous_const.mul continuous_id).div_const T))
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ w u • hσ ((M * u) / T)) volume 0 1 :=
      hci1.intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ w u • J) volume 0 1 :=
      (hw_cont.smul continuous_const).intervalIntegrable 0 1
    have hsub_eq : (∫ u in (0 : ℝ)..1, w u • hσ ((M * u) / T)) - J =
        ∫ u in (0 : ℝ)..1, w u • φσ ((M / T) * u) := by
      have hJ : (∫ u in (0 : ℝ)..1, w u • J) = J := by
        rw [intervalIntegral.integral_smul_const, hw.isWindowFunction.integral_eq_one, one_smul]
      rw [← hJ, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      dsimp [φσ, periodicZeroMean_def, J]
      rw [show (M * u) / T = (M / T) * u by ring, smul_sub]
    rw [hsub_eq]
    have h_osc1 := hC1 hφσ_cont hφσ_per hφσ_int hφσ_bd hMT_pos
    have hp_le := windowConvergenceOrder_le_add_two l
    have hpow1 : ((M / T)⁻¹) ^ (l + 2) ≤ (2 * (k : ℝ)⁻¹) ^ (l + 2) :=
      pow_le_pow_left₀ (inv_nonneg.mpr hMT_pos.le) hr_le (l + 2)
    have hpow2 : ((k : ℝ)⁻¹) ^ (l + 2) ≤ ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) :=
      pow_le_pow_of_le_one hk_inv_nn hk_inv_le1 hp_le
    calc ‖∫ u in (0 : ℝ)..1, w u • φσ ((M / T) * u)‖
        ≤ C1 * (2 * Bσ) * ((M / T)⁻¹) ^ (l + 2) := h_osc1
      _ ≤ C1 * (2 * Bσ) * (2 * (k : ℝ)⁻¹) ^ (l + 2) :=
          mul_le_mul_of_nonneg_left hpow1 (by positivity)
      _ = (2 * C1 * 2 ^ (l + 2)) * (Bσ * ((k : ℝ)⁻¹) ^ (l + 2)) := by rw [mul_pow]; ring
      _ ≤ C * (Bσ * ((k : ℝ)⁻¹) ^ (l + 2)) :=
          mul_le_mul_of_nonneg_right hC1_le (by positivity)
      _ ≤ C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l)) := by gcongr
  have hterm2 : ‖((M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)) • gT‖ ≤
      C * (‖gT‖ * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
    have h_osc2 := hC2 (E := ℝ) hs_cont hs_per hs_int
      (fun s ↦ by simpa [Real.norm_eq_abs] using hBs s) hMT_pos
    simp only [Real.norm_eq_abs, smul_eq_mul] at h_osc2
    have hmul_osc : (M / T) * |∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)| ≤
        C2 * Bs * ((M / T)⁻¹) ^ (l + 1) := by
      calc (M / T) * |∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)|
          ≤ (M / T) * (C2 * Bs * ((M / T)⁻¹) ^ (l + 2)) :=
            mul_le_mul_of_nonneg_left h_osc2 hMT_pos.le
        _ = C2 * Bs * ((M / T)⁻¹) ^ (l + 1) := by rw [pow_succ]; field_simp [hMT_pos.ne']
    have hpow1 : ((M / T)⁻¹) ^ (l + 1) ≤ (2 * (k : ℝ)⁻¹) ^ (l + 1) :=
      pow_le_pow_left₀ (inv_nonneg.mpr hMT_pos.le) hr_le (l + 1)
    have hpow2 : ((k : ℝ)⁻¹) ^ (l + 1) ≤ ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1) :=
      pow_le_pow_of_le_one hk_inv_nn hk_inv_le1 (windowConvergenceOrder_sub_one_le l)
    have hscalar : |(M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)| ≤
        C * (Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
      rw [abs_mul, abs_of_pos hMT_pos]
      calc (M / T) * |∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)|
          ≤ C2 * Bs * ((M / T)⁻¹) ^ (l + 1) := hmul_osc
        _ ≤ C2 * Bs * (2 * (k : ℝ)⁻¹) ^ (l + 1) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
        _ = (C2 * 2 ^ (l + 1)) * (Bs * ((k : ℝ)⁻¹) ^ (l + 1)) := by rw [mul_pow]; ring
        _ ≤ C * (Bs * ((k : ℝ)⁻¹) ^ (l + 1)) :=
            mul_le_mul_of_nonneg_right hC2_le (by positivity)
        _ ≤ C * (Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by gcongr
    rw [norm_smul, Real.norm_eq_abs]
    calc |(M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)| * ‖gT‖
        ≤ (C * (Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1))) * ‖gT‖ :=
          mul_le_mul_of_nonneg_right hscalar (norm_nonneg gT)
      _ = C * (‖gT‖ * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by ring
  calc ‖(windowedAverageVec w (fun t : ℝ ↦ hσ (t / T)) M - ∫ s in (0 : ℝ)..1, hσ s) -
          ((M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)) • gT‖
      ≤ ‖windowedAverageVec w (fun t : ℝ ↦ hσ (t / T)) M - ∫ s in (0 : ℝ)..1, hσ s‖ +
          ‖((M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)) • gT‖ := norm_sub_le _ _
    _ ≤ C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l)) +
          C * (‖gT‖ * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) :=
          add_le_add hterm1 hterm2
    _ = C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
          ‖gT‖ * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by ring

/-- **Sensitivity Convergence Theorem (Theorem 1, Eq. (12), `main.tex`
line 128)**: for any $C^l(\mathbb{R})$ window $w$ vanishing outside $(0, 1)$ that is piecewise
$C^{l+2}$ on $[0, 1]$ (`PiecewiseContDiffOn (l + 2) w`), there exists $C > 0$ depending only on
$l$ and $w$ such that for all $g_s, g_\sigma, T, T', B_\sigma, B_s$ and $M \ge T > 0$,
$$\left|\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h(s)\,\mathrm{d}s\right|
\le C \left(B_\sigma \, k^{-p} + \left|\frac{T'}{T}\right| B_s \, k^{-(p - 1)}\right).$$ -/
theorem windowedSensitivity_sub_periodSensitivity_le {l : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {hs hσ : ℝ → ℝ} {T T' Bσ Bs : ℝ},
      0 < T → Continuous hs → Function.Periodic hs 1 → (∫ s in (0 : ℝ)..1, hs s) = 0 →
      Continuous hσ → Function.Periodic hσ 1 →
      (∀ s : ℝ, |hσ s| ≤ Bσ) → (∀ s : ℝ, |hs s| ≤ Bs) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w
            (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
          (∫ s in (0 : ℝ)..1, hσ s)| ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
            |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_vec_le hw hpw
  refine ⟨C, hC_pos, fun {hs} {hσ} {T} {T'} {Bσ} {Bs} hT hs_c hs_p hs_i hσ_c hσ_p hBσ hBs M hMT ↦
    ?_⟩
  have h := hC (E := ℝ) (gT := T' / T) hT hs_c hs_p hs_i hσ_c hσ_p
    (fun s ↦ by simpa [Real.norm_eq_abs] using hBσ s) hBs M hMT
  simpa only [windowedAverageVec_def, smul_eq_mul, ← windowedAverage_def, Real.norm_eq_abs,
    show ∀ t : ℝ, hσ (t / T) - (T' / T) * (t / T) * hs (t / T) =
      hσ (t / T) - ((t / T) * hs (t / T)) * (T' / T) from fun t ↦ by ring] using h

/-- **Sensitivity Convergence Theorem ($l = -1$, bounded-variation window class)**:
for every normalized windowing function $w$ of bounded variation on $[0, 1]$, there exists
$C > 0$ depending only on $w$ such that for all $M \ge T > 0$,
$$\left|\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h(s)\,\mathrm{d}s\right|
\le C \left(B_\sigma \, k^{-1} + \left|\frac{T'}{T}\right| B_s\right)$$
exhibiting the $\mathcal{O}(|\frac{T'}{T}|)$ non-vanishing period-drift term (`main.tex` line
141). -/
theorem windowedSensitivity_sub_periodSensitivity_bv_le {w : ℝ → ℝ}
    (hw : IsWindowFunction w) (hw_bv : BoundedVariationOn w (Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ {hs hσ : ℝ → ℝ} {T T' Bσ Bs : ℝ},
      0 < T → Continuous hs → Function.Periodic hs 1 → (∫ s in (0 : ℝ)..1, hs s) = 0 →
      Continuous hσ → Function.Periodic hσ 1 →
      (∀ s : ℝ, |hσ s| ≤ Bσ) → (∀ s : ℝ, |hs s| ≤ Bs) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w
            (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
          (∫ s in (0 : ℝ)..1, hσ s)| ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ 1 + |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (1 - 1)) := by
  have hid_bv : BoundedVariationOn (fun u : ℝ ↦ u) (Icc (0 : ℝ) 1) :=
    (PiecewiseContDiffOn.of_contDiffOn
      (contDiff_id (n := (1 : ℕ))).contDiffOn).boundedVariationOn
  have hwMul_bv : BoundedVariationOn (fun u : ℝ ↦ u * w u) (Icc (0 : ℝ) 1) :=
    hid_bv.mul hw_bv
  obtain ⟨C1, hC1_pos, hC1⟩ := norm_integral_smul_rescaled_bv_le hw_bv
  obtain ⟨C2, hC2_pos, hC2⟩ := norm_integral_smul_rescaled_bv_le hwMul_bv
  let C : ℝ := max (4 * C1) C2 + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {hs} {hσ} {T} {T'} {Bσ} {Bs} hT hs_cont hs_per hs_int
      hσ_cont hσ_per hBσ hBs M hMT ↦ ?_⟩
  dsimp only
  have hM : 0 < M := lt_of_lt_of_le hT hMT
  have hMT_pos : 0 < M / T := div_pos hM hT
  have hBσ_nn : 0 ≤ Bσ := le_trans (abs_nonneg (hσ 0)) (hBσ 0)
  have hBs_nn : 0 ≤ Bs := le_trans (abs_nonneg (hs 0)) (hBs 0)
  obtain ⟨hr_le, _⟩ := inv_ratio_le_two_inv_ceil hT hMT
  rw [windowedAverage_eq_unit_integral w _ hM]
  have hsplit1 : IntervalIntegrable (fun u : ℝ ↦ w u * hσ ((M * u) / T)) volume 0 1 :=
    intervalIntegrable_smul_of_bv hw_bv
      (ψ := fun u : ℝ ↦ hσ ((M * u) / T))
      (hσ_cont.comp ((continuous_const.mul continuous_id).div_const T)).continuousOn
  have hsplit2 : IntervalIntegrable
      (fun u : ℝ ↦ (T' / T) * (M / T) * ((u * w u) * hs ((M / T) * u))) volume 0 1 := by
    have hi := intervalIntegrable_smul_of_bv hwMul_bv
      (ψ := fun u : ℝ ↦ hs ((M / T) * u))
      (hs_cont.comp (continuous_const.mul continuous_id)).continuousOn
    simpa [smul_eq_mul] using hi.const_mul ((T' / T) * (M / T))
  have hcongr : (∫ u in (0 : ℝ)..1,
      w u * (hσ ((M * u) / T) - (T' / T) * ((M * u) / T) * hs ((M * u) / T))) =
      (∫ u in (0 : ℝ)..1, w u * hσ ((M * u) / T)) -
        (T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u) := by
    have hfun : (fun u : ℝ ↦
        w u * (hσ ((M * u) / T) - (T' / T) * ((M * u) / T) * hs ((M * u) / T))) =
        (fun u : ℝ ↦ w u * hσ ((M * u) / T) -
          (T' / T) * (M / T) * ((u * w u) * hs ((M / T) * u))) := by
      ext u; rw [show (M * u) / T = (M / T) * u by ring]; ring
    rw [hfun, intervalIntegral.integral_sub hsplit1 hsplit2, intervalIntegral.integral_const_mul]
  rw [hcongr]
  have hJ : (∫ u in (0 : ℝ)..1, w u * (∫ s in (0 : ℝ)..1, hσ s)) = ∫ s in (0 : ℝ)..1, hσ s := by
    rw [intervalIntegral.integral_mul_const, hw.integral_eq_one, one_mul]
  have hterm1 : |(∫ u in (0 : ℝ)..1, w u * hσ ((M * u) / T)) - ∫ s in (0 : ℝ)..1, hσ s| ≤
      C * (Bσ * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1) := by
    rw [← hJ, ← intervalIntegral.integral_sub hsplit1 (hw.intervalIntegrable.mul_const _)]
    have hfun : (fun u : ℝ ↦ w u * hσ ((M * u) / T) - w u * ∫ s in (0 : ℝ)..1, hσ s) =
        fun u : ℝ ↦ w u * periodicZeroMean hσ ((M / T) * u) := by
      ext u; simp [periodicZeroMean_def, show (M * u) / T = (M / T) * u by ring]; ring
    rw [hfun]
    have h1 := hC1 (E := ℝ) (continuous_periodicZeroMean hσ_cont)
      (periodic_one_periodicZeroMean hσ_per)
      (integral_periodicZeroMean (hσ_cont.intervalIntegrable 0 1))
      (fun s ↦ by simpa [Real.norm_eq_abs] using abs_periodicZeroMean_le hBσ s) hMT_pos
    simp only [Real.norm_eq_abs, smul_eq_mul] at h1
    calc |∫ x in (0 : ℝ)..1, w x * periodicZeroMean hσ ((M / T) * x)|
        ≤ C1 * (2 * Bσ) * (M / T)⁻¹ := h1
      _ ≤ C1 * (2 * Bσ) * (2 * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = (4 * C1) * (Bσ * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1) := by ring
      _ ≤ C * (Bσ * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1) := by
          gcongr; exact (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hterm2 : |(T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)| ≤
      C * (|T' / T| * Bs * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (1 - 1)) := by
    have h2 := hC2 (E := ℝ) hs_cont hs_per hs_int
      (fun s ↦ by simpa [Real.norm_eq_abs] using hBs s) hMT_pos
    simp only [Real.norm_eq_abs, smul_eq_mul] at h2
    rw [abs_mul, abs_mul, abs_of_pos hMT_pos, Nat.sub_self, pow_zero, mul_one]
    have hmul_osc : (M / T) * |∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)| ≤ C2 * Bs := by
      calc (M / T) * |∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)|
          ≤ (M / T) * (C2 * Bs * (M / T)⁻¹) := mul_le_mul_of_nonneg_left h2 hMT_pos.le
        _ = C2 * Bs := by field_simp [hMT_pos.ne']
    calc |T' / T| * (M / T) * |∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)|
        = |T' / T| * ((M / T) * |∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)|) := by ring
      _ ≤ |T' / T| * (C2 * Bs) := mul_le_mul_of_nonneg_left hmul_osc (abs_nonneg _)
      _ = C2 * (|T' / T| * Bs) := by ring
      _ ≤ C * (|T' / T| * Bs) := by
          gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  calc |(∫ u in (0 : ℝ)..1, w u * hσ ((M * u) / T)) -
          (T' / T) * (M / T) * (∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)) -
          ∫ s in (0 : ℝ)..1, hσ s|
      = |((∫ u in (0 : ℝ)..1, w u * hσ ((M * u) / T)) - ∫ s in (0 : ℝ)..1, hσ s) -
          (T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)| := by
          congr 1; ring
    _ ≤ |(∫ u in (0 : ℝ)..1, w u * hσ ((M * u) / T)) - ∫ s in (0 : ℝ)..1, hσ s| +
          |(T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u)| := abs_sub _ _
    _ ≤ C * (Bσ * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1) +
          C * (|T' / T| * Bs * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (1 - 1)) :=
          add_le_add hterm1 hterm2
    _ = C * (Bσ * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ 1 +
          |T' / T| * Bs * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (1 - 1)) := by ring

/-- **Sensitivity Convergence Theorem ($l = -1$, general piecewise-$C^1$ window class)**. -/
theorem windowedSensitivity_sub_periodSensitivity_piecewiseC1_le {w : ℝ → ℝ}
    (hw : IsWindowFunction w) (hpw : PiecewiseContDiffOn 1 w) :
    ∃ C > 0, ∀ {hs hσ : ℝ → ℝ} {T T' Bσ Bs : ℝ},
      0 < T → Continuous hs → Function.Periodic hs 1 → (∫ s in (0 : ℝ)..1, hs s) = 0 →
      Continuous hσ → Function.Periodic hσ 1 →
      (∀ s : ℝ, |hσ s| ≤ Bσ) → (∀ s : ℝ, |hs s| ≤ Bs) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w
            (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
          (∫ s in (0 : ℝ)..1, hσ s)| ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ 1 + |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (1 - 1)) :=
  windowedSensitivity_sub_periodSensitivity_bv_le hw hpw.boundedVariationOn

/-- Helper: extract `1`-periodicity and zero mean of $\partial_s h(\cdot, \sigma_0)$ and
`1`-periodicity of $\partial_\sigma h(\cdot, \sigma_0)$, plus exact gradients of $J_w$ and $J$,
for a finite-dimensional Hilbert parameter space `Param`. -/
private lemma limitCycle_grad_windowed_and_period {w : ℝ → ℝ}
    {Param : Type*} [NormedAddCommGroup Param] [InnerProductSpace ℝ Param]
    [CompleteSpace Param] [FiniteDimensional ℝ Param]
    {h : ℝ × Param → ℝ} {hs : ℝ → Param → ℝ} {hσ : ℝ → Param → Param}
    {T : Param → ℝ} {gradT : Param → Param} {σ₀ : Param} {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hw_cont : Continuous w)
    (hT_pos : ∀ σ' ∈ Metric.ball σ₀ ε, 0 < T σ')
    (hT_grad : ∀ σ' ∈ Metric.ball σ₀ ε, HasGradientAt T (gradT σ') σ')
    (hgradT_cont : Continuous gradT) (hh_cont : Continuous h)
    (hh_per : ∀ σ' ∈ Metric.ball σ₀ ε, Function.Periodic (fun s : ℝ ↦ h (s, σ')) 1)
    (hh_diff : ∀ s : ℝ, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasFDerivAt h
        ((hs s σ') • ContinuousLinearMap.fst ℝ ℝ Param +
          ((InnerProductSpace.toDual ℝ Param) (hσ s σ')).comp
            (ContinuousLinearMap.snd ℝ ℝ Param))
        (s, σ'))
    (hs_cont : Continuous (fun p : ℝ × Param ↦ hs p.1 p.2))
    (hσ_cont : Continuous (fun p : ℝ × Param ↦ hσ p.1 p.2)) :
    Function.Periodic (fun s : ℝ ↦ hs s σ₀) 1 ∧
      (∫ s in (0 : ℝ)..1, hs s σ₀) = 0 ∧
      Function.Periodic (fun s : ℝ ↦ hσ s σ₀) 1 ∧
      HasGradientAt
        (fun σ' : Param ↦ windowedAverage w (fun t : ℝ ↦ h (t / T σ', σ')) M)
        (windowedAverageVec w (fun t : ℝ ↦
          hσ (t / T σ₀) σ₀ - ((t / T σ₀) * hs (t / T σ₀) σ₀) • ((T σ₀)⁻¹ • gradT σ₀)) M) σ₀ ∧
      HasGradientAt
        (fun σ' : Param ↦ periodAverage (fun t : ℝ ↦ h (t / T σ', σ')) 0 (T σ'))
        (∫ s in (0 : ℝ)..1, hσ s σ₀) σ₀ := by
  have hs0_cont : Continuous (fun s : ℝ ↦ hs s σ₀) :=
    hs_cont.comp (continuous_id.prodMk continuous_const)
  have h_s0_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ h (x, σ₀)) (hs s σ₀) s := fun s ↦ by
    have hpair : HasDerivAt (fun x : ℝ ↦ (x, σ₀)) ((1 : ℝ), (0 : Param)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s σ₀)
    refine ((hh_diff s σ₀ (Metric.mem_ball_self hε)).comp_hasDerivAt s hpair).congr_deriv ?_
    simp
  obtain ⟨hs0_per, hs0_int⟩ :=
    periodic_and_integral_eq_zero_of_hasDerivAt (hh_per σ₀ (Metric.mem_ball_self hε))
      h_s0_deriv hs0_cont
  have hd_at : ∀ u : ℝ, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasGradientAt (fun x : Param ↦ h (u, x)) (hσ u σ') σ' := fun u σ' hσ' ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hp : HasFDerivAt (fun x : Param ↦ (u, x))
        ((0 : Param →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Param)) σ' :=
      (hasFDerivAt_const u σ').prodMk (hasFDerivAt_id σ')
    refine ((hh_diff u σ' hσ').comp σ' hp).congr_fderiv ?_
    ext v; simp
  have hσ0_per : Function.Periodic (fun s : ℝ ↦ hσ s σ₀) 1 := fun s ↦ by
    have h_ev : (fun σ' : Param ↦ h (s + 1, σ')) =ᶠ[𝓝 σ₀] fun σ' : Param ↦ h (s, σ') := by
      filter_upwards [Metric.ball_mem_nhds σ₀ hε] with σ' hσ'; exact hh_per σ' hσ' s
    exact ((hd_at (s + 1) σ₀ (Metric.mem_ball_self hε)).congr_of_eventuallyEq h_ev.symm).unique
      (hd_at s σ₀ (Metric.mem_ball_self hε))
  have hJ_grad : HasGradientAt
      (fun σ' : Param ↦ periodAverage (fun t : ℝ ↦ h (t / T σ', σ')) 0 (T σ'))
      (∫ s in (0 : ℝ)..1, hσ s σ₀) σ₀ := by
    have h_int : ∀ σ' ∈ Metric.ball σ₀ ε,
        IntervalIntegrable (fun s : ℝ ↦ h (s, σ')) volume 0 1 := fun σ' _ ↦
      (hh_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    exact hasGradientAt_periodAverage_limitCycle (h := fun s σ' ↦ h (s, σ'))
      hε hT_pos h_int (fun s _ σ' hσ' ↦ hd_at s σ' hσ') hσ_cont.continuousOn
  have hT_contOn : ContinuousOn T (Metric.ball σ₀ ε) :=
    fun σ' hσ' ↦ (hasGradientAt_iff_hasFDerivAt.mp (hT_grad σ' hσ')).continuousAt.continuousWithinAt
  have hJw_grad : HasGradientAt
      (fun σ' : Param ↦ windowedAverage w (fun t : ℝ ↦ h (t / T σ', σ')) M)
      (windowedAverageVec w (fun t : ℝ ↦
        hσ (t / T σ₀) σ₀ - ((t / T σ₀) * hs (t / T σ₀) σ₀) • ((T σ₀)⁻¹ • gradT σ₀)) M) σ₀ := by
    let g : ℝ → Param → ℝ := fun t σ' ↦ h (t / T σ', σ')
    let gσ : ℝ → Param → Param := fun t σ' ↦
      hσ (t / T σ') σ' - ((t / T σ') * hs (t / T σ') σ') • ((T σ')⁻¹ • gradT σ')
    have hg_int : ∀ σ' ∈ Metric.ball σ₀ ε,
        IntervalIntegrable (fun t : ℝ ↦ g t σ') volume 0 M := fun σ' _ ↦
      (hh_cont.comp
        ((continuous_id.div_const (T σ')).prodMk continuous_const)).intervalIntegrable 0 M
    have hg_grad : ∀ t ∈ uIcc (0 : ℝ) M, ∀ σ' ∈ Metric.ball σ₀ ε,
        HasGradientAt (fun x : Param ↦ g t x) (gσ t σ') σ' := fun t _ σ' hσ' ↦
      hasGradientAt_limitCycleOutput t (hT_pos σ' hσ') (hT_grad σ' hσ')
        (hh_diff (t / T σ') σ' hσ')
    have hgσ_cont : ContinuousOn (fun p : ℝ × Param ↦ gσ p.1 p.2)
        (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)) := by
      let S : Set (ℝ × Param) := Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)
      have hS_sub : ∀ p ∈ S, p.2 ∈ Metric.ball σ₀ ε := fun p hp ↦
        Metric.closedBall_subset_ball (half_lt_self hε) hp.2
      have hT_snd : ContinuousOn (fun p : ℝ × Param ↦ T p.2) S :=
        hT_contOn.comp continuousOn_snd hS_sub
      have hT_ne : ∀ p ∈ S, T p.2 ≠ 0 := fun p hp ↦ (hT_pos p.2 (hS_sub p hp)).ne'
      have hdiv : ContinuousOn (fun p : ℝ × Param ↦ p.1 / T p.2) S :=
        continuousOn_fst.div hT_snd hT_ne
      have harg : ContinuousOn (fun p : ℝ × Param ↦ (p.1 / T p.2, p.2)) S :=
        hdiv.prodMk continuousOn_snd
      exact (hσ_cont.comp_continuousOn harg).sub
        ((hdiv.mul (hs_cont.comp_continuousOn harg)).smul
          ((hT_snd.inv₀ hT_ne).smul (hgradT_cont.comp_continuousOn continuousOn_snd)))
    exact hasGradientAt_windowedAverage_limitCycle hM hε hw_cont hg_int hg_grad hgσ_cont
  exact ⟨hs0_per, hs0_int, hσ0_per, hJw_grad, hJ_grad⟩

/-- **End-to-end differentiable flow sensitivity convergence (scalar parameter $\sigma \in
\mathbb{R}$)**. -/
theorem hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le {l : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {h : ℝ × ℝ → ℝ} {hs hσ : ℝ → ℝ → ℝ} {T T' : ℝ → ℝ} {σ₀ ε Bσ Bs : ℝ},
      0 < ε → (∀ σ' ∈ Metric.ball σ₀ ε, 0 < T σ') →
      (∀ σ' ∈ Metric.ball σ₀ ε, HasDerivAt T (T' σ') σ') →
      Continuous T' → Continuous h →
      (∀ σ' ∈ Metric.ball σ₀ ε, Function.Periodic (fun s : ℝ ↦ h (s, σ')) 1) →
      (∀ s : ℝ, ∀ σ' ∈ Metric.ball σ₀ ε,
        HasFDerivAt h
          ((hs s σ') • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (hσ s σ') • ContinuousLinearMap.snd ℝ ℝ ℝ)
          (s, σ')) →
      Continuous (fun p : ℝ × ℝ ↦ hs p.1 p.2) →
      Continuous (fun p : ℝ × ℝ ↦ hσ p.1 p.2) →
      (∀ s : ℝ, |hσ s σ₀| ≤ Bσ) → (∀ s : ℝ, |hs s σ₀| ≤ Bs) →
      ∀ M : ℝ, T σ₀ ≤ M →
        let k : ℕ := Nat.ceil (M / T σ₀)
        |deriv (fun σ' : ℝ ↦ windowedAverage w (fun t : ℝ ↦ h (t / T σ', σ')) M) σ₀ -
          deriv (fun σ' : ℝ ↦
            periodAverage (fun t : ℝ ↦ h (t / T σ', σ')) 0 (T σ')) σ₀| ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
            |T' σ₀ / T σ₀| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_le hw hpw
  refine ⟨C, hC_pos, fun {h} {hs} {hσ} {T} {T'} {σ₀} {ε} {Bσ} {Bs}
      hε hT_pos hT_deriv hT'_cont hh_cont hh_per hh_diff hs_cont hσ_cont hBσ hBs M hMT ↦ ?_⟩
  have hT0_pos : 0 < T σ₀ := hT_pos σ₀ (Metric.mem_ball_self hε)
  have hM : 0 < M := lt_of_lt_of_le hT0_pos hMT
  have hh_diff' : ∀ s : ℝ, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasFDerivAt h
        ((hs s σ') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((InnerProductSpace.toDual ℝ ℝ) (hσ s σ')).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        (s, σ') := fun s σ' hσ' ↦ by
    refine (hh_diff s σ' hσ').congr_fderiv ?_
    ext <;> simp [InnerProductSpace.toDual_apply_apply]
  obtain ⟨hs0_per, hs0_int, hσ0_per, hJw_grad, hJ_grad⟩ :=
    limitCycle_grad_windowed_and_period hε hM hw.contDiff.continuous hT_pos
      (fun σ' hσ' ↦ hasGradientAt_iff_hasDerivAt_real.mpr (hT_deriv σ' hσ'))
      hT'_cont hh_cont hh_per hh_diff' hs_cont hσ_cont
  rw [(hasGradientAt_iff_hasDerivAt_real.mp hJw_grad).deriv,
    (hasGradientAt_iff_hasDerivAt_real.mp hJ_grad).deriv]
  simp only [windowedAverageVec_def, smul_eq_mul, ← windowedAverage_def]
  have hfun : (fun t : ℝ ↦ hσ (t / T σ₀) σ₀ - t / T σ₀ * hs (t / T σ₀) σ₀ * ((T σ₀)⁻¹ * T' σ₀)) =
      fun t : ℝ ↦ hσ (t / T σ₀) σ₀ - (T' σ₀ / T σ₀) * (t / T σ₀) * hs (t / T σ₀) σ₀ := by
    ext t; ring
  rw [hfun]
  exact hC hT0_pos (hs_cont.comp (continuous_id.prodMk continuous_const)) hs0_per hs0_int
    (hσ_cont.comp (continuous_id.prodMk continuous_const)) hσ0_per hBσ hBs M hMT

/-- **End-to-end multidimensional differentiable flow sensitivity convergence (Hilbert parameter
space `Param`)**:
computes the true Fréchet gradients of $J_w(\sigma, M)$ and $J(\sigma)$ and bounds
`‖gradient J_w σ₀ - gradient J σ₀‖` in any finite-dimensional Hilbert space `Param`. -/
theorem hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_le {l : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {Param : Type*} [NormedAddCommGroup Param] [InnerProductSpace ℝ Param]
      [CompleteSpace Param] [FiniteDimensional ℝ Param]
      {h : ℝ × Param → ℝ} {hs : ℝ → Param → ℝ} {hσ : ℝ → Param → Param}
      {T : Param → ℝ} {gradT : Param → Param} {σ₀ : Param} {ε Bσ Bs : ℝ},
      0 < ε → (∀ σ' ∈ Metric.ball σ₀ ε, 0 < T σ') →
      (∀ σ' ∈ Metric.ball σ₀ ε, HasGradientAt T (gradT σ') σ') →
      Continuous gradT → Continuous h →
      (∀ σ' ∈ Metric.ball σ₀ ε, Function.Periodic (fun s : ℝ ↦ h (s, σ')) 1) →
      (∀ s : ℝ, ∀ σ' ∈ Metric.ball σ₀ ε,
        HasFDerivAt h
          ((hs s σ') • ContinuousLinearMap.fst ℝ ℝ Param +
            ((InnerProductSpace.toDual ℝ Param) (hσ s σ')).comp
              (ContinuousLinearMap.snd ℝ ℝ Param))
          (s, σ')) →
      Continuous (fun p : ℝ × Param ↦ hs p.1 p.2) →
      Continuous (fun p : ℝ × Param ↦ hσ p.1 p.2) →
      (∀ s : ℝ, ‖hσ s σ₀‖ ≤ Bσ) → (∀ s : ℝ, |hs s σ₀| ≤ Bs) →
      ∀ M : ℝ, T σ₀ ≤ M →
        let k : ℕ := Nat.ceil (M / T σ₀)
        ‖gradient (fun σ' : Param ↦ windowedAverage w (fun t : ℝ ↦ h (t / T σ', σ')) M) σ₀ -
          gradient (fun σ' : Param ↦
            periodAverage (fun t : ℝ ↦ h (t / T σ', σ')) 0 (T σ')) σ₀‖ ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
            ‖(T σ₀)⁻¹ • gradT σ₀‖ * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_vec_le hw hpw
  refine ⟨C, hC_pos, fun {Param} _ _ _ _ {h} {hs} {hσ} {T} {gradT} {σ₀} {ε} {Bσ} {Bs}
      hε hT_pos hT_grad hgradT_cont hh_cont hh_per hh_diff hs_cont hσ_cont hBσ hBs M hMT ↦ ?_⟩
  have hT0_pos : 0 < T σ₀ := hT_pos σ₀ (Metric.mem_ball_self hε)
  have hM : 0 < M := lt_of_lt_of_le hT0_pos hMT
  obtain ⟨hs0_per, hs0_int, hσ0_per, hJw_grad, hJ_grad⟩ :=
    limitCycle_grad_windowed_and_period hε hM hw.contDiff.continuous hT_pos hT_grad hgradT_cont
      hh_cont hh_per hh_diff hs_cont hσ_cont
  rw [hJw_grad.gradient, hJ_grad.gradient]
  exact hC hT0_pos (hs_cont.comp (continuous_id.prodMk continuous_const)) hs0_per hs0_int
    (hσ_cont.comp (continuous_id.prodMk continuous_const)) hσ0_per hBσ hBs M hMT

/-- **Exact Multidimensional Theorem 1 Eq. (12) ($\sigma \in \mathbb{R}^{n_d}$, $\ell_1$-norm)**:
for $\sigma \in \mathbb{R}^{n_d}$ (`EuclideanSpace ℝ (Fin nd)`), any $C^l(\mathbb{R})$ window $w$
vanishing outside $(0, 1)$ with `PiecewiseContDiffOn (l + 2) w`, there exists a dimension-free
constant $C > 0$ depending only on $l$ and $w$ such that
$$\sum_{i=1}^{n_d} \left|\frac{\partial J_w}{\partial \sigma_i}(\sigma_0, M) -
  \frac{\partial J}{\partial \sigma_i}(\sigma_0)\right|
\le C \left(B_\sigma k^{-p} +
  \left(\sum_{i=1}^{n_d} \left|\frac{\partial_i T(\sigma_0)}{T(\sigma_0)}\right|\right)
  B_s k^{-(p - 1)}\right)$$
matching `main.tex` line 86 ($\sigma \in \mathbb{R}^{n_d}$) and Eq. (12) (line 128)
with explicit $\|\frac{1}{T}\frac{\mathrm{d}T}{\mathrm{d}\sigma}\|_1$. -/
theorem hasGradientAt_windowedAverage_sub_hasGradientAt_periodAverage_l1_le {l : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {nd : ℕ} {h : ℝ × EuclideanSpace ℝ (Fin nd) → ℝ}
      {hs : ℝ → EuclideanSpace ℝ (Fin nd) → ℝ}
      {hσ : ℝ → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nd)}
      {T : EuclideanSpace ℝ (Fin nd) → ℝ}
      {gradT : EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nd)}
      {σ₀ : EuclideanSpace ℝ (Fin nd)} {ε Bσ Bs : ℝ},
      0 < ε → (∀ σ' ∈ Metric.ball σ₀ ε, 0 < T σ') →
      (∀ σ' ∈ Metric.ball σ₀ ε, HasGradientAt T (gradT σ') σ') →
      Continuous gradT → Continuous h →
      (∀ σ' ∈ Metric.ball σ₀ ε, Function.Periodic (fun s : ℝ ↦ h (s, σ')) 1) →
      (∀ s : ℝ, ∀ σ' ∈ Metric.ball σ₀ ε,
        HasFDerivAt h
          ((hs s σ') • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin nd)) +
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin nd)))
              (hσ s σ')).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin nd))))
          (s, σ')) →
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin nd) ↦ hs p.1 p.2) →
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin nd) ↦ hσ p.1 p.2) →
      (∀ s : ℝ, (∑ i : Fin nd, |(hσ s σ₀).ofLp i|) ≤ Bσ) →
      (∀ s : ℝ, |hs s σ₀| ≤ Bs) →
      ∀ M : ℝ, T σ₀ ≤ M →
        let k : ℕ := Nat.ceil (M / T σ₀)
        (∑ i : Fin nd,
          |(gradient (fun σ' ↦ windowedAverage w (fun t : ℝ ↦ h (t / T σ', σ')) M) σ₀).ofLp i -
            (gradient (fun σ' ↦
              periodAverage (fun t : ℝ ↦ h (t / T σ', σ')) 0 (T σ')) σ₀).ofLp i|) ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
            (∑ i : Fin nd, |(gradT σ₀).ofLp i / T σ₀|) * Bs *
              ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_vec_le hw hpw
  refine ⟨C, hC_pos, fun {nd} {h} {hs} {hσ} {T} {gradT} {σ₀} {ε} {Bσ} {Bs}
      hε hT_pos hT_grad hgradT_cont hh_cont hh_per hh_diff hs_cont hσ_cont hBσ hBs M hMT ↦ ?_⟩
  have hT0_pos : 0 < T σ₀ := hT_pos σ₀ (Metric.mem_ball_self hε)
  have hM : 0 < M := lt_of_lt_of_le hT0_pos hMT
  have hs0_cont : Continuous (fun s : ℝ ↦ hs s σ₀) :=
    hs_cont.comp (continuous_id.prodMk continuous_const)
  have hσ0_cont : Continuous (fun s : ℝ ↦ hσ s σ₀) :=
    hσ_cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨hs0_per, hs0_int, hσ0_per, hJw_grad, hJ_grad⟩ :=
    limitCycle_grad_windowed_and_period hε hM hw.contDiff.continuous hT_pos hT_grad hgradT_cont
      hh_cont hh_per hh_diff hs_cont hσ_cont
  let toL1 : EuclideanSpace ℝ (Fin nd) ≃L[ℝ] PiLp 1 (fun _ : Fin nd ↦ ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin nd ↦ ℝ)).trans
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin nd ↦ ℝ)).symm
  let L1map : EuclideanSpace ℝ (Fin nd) →L[ℝ] PiLp 1 (fun _ : Fin nd ↦ ℝ) :=
    toL1.toContinuousLinearMap
  have h_l1_norm : ∀ x : EuclideanSpace ℝ (Fin nd),
      ‖L1map x‖ = ∑ i : Fin nd, |x.ofLp i| := fun x ↦ by
    rw [PiLp.norm_eq_of_L1]; simp [L1map, toL1, Real.norm_eq_abs]
  let hσL1 : ℝ → PiLp 1 (fun _ : Fin nd ↦ ℝ) := fun s ↦ L1map (hσ s σ₀)
  let gTL1 : PiLp 1 (fun _ : Fin nd ↦ ℝ) := L1map ((T σ₀)⁻¹ • gradT σ₀)
  have hvec := hC (E := PiLp 1 (fun _ : Fin nd ↦ ℝ)) (hs := fun s ↦ hs s σ₀) (hσ := hσL1)
    (gT := gTL1) hT0_pos hs0_cont hs0_per hs0_int (L1map.continuous.comp hσ0_cont)
    (fun s ↦ congrArg L1map (hσ0_per s))
    (fun s ↦ by dsimp [hσL1]; rw [h_l1_norm]; exact hBσ s) hBs M hMT
  have hw_cont : Continuous w := hw.contDiff.continuous
  have hc_gσ : Continuous (fun t : ℝ ↦ w (t / M) • (hσ (t / T σ₀) σ₀ -
      ((t / T σ₀) * hs (t / T σ₀) σ₀) • ((T σ₀)⁻¹ • gradT σ₀))) :=
    (hw_cont.comp (continuous_id.div_const M)).smul
      ((hσ0_cont.comp (continuous_id.div_const (T σ₀))).sub
        (((continuous_id.div_const (T σ₀)).mul
          (hs0_cont.comp (continuous_id.div_const (T σ₀)))).smul continuous_const))
  have hint_gσ : IntervalIntegrable
      (fun t : ℝ ↦ w (t / M) • (hσ (t / T σ₀) σ₀ -
        ((t / T σ₀) * hs (t / T σ₀) σ₀) • ((T σ₀)⁻¹ • gradT σ₀))) volume 0 M :=
    hc_gσ.intervalIntegrable 0 M
  have hJw_comm :
      L1map (windowedAverageVec w (fun t : ℝ ↦ hσ (t / T σ₀) σ₀ -
          ((t / T σ₀) * hs (t / T σ₀) σ₀) • ((T σ₀)⁻¹ • gradT σ₀)) M) =
        windowedAverageVec w
          (fun t : ℝ ↦ hσL1 (t / T σ₀) - ((t / T σ₀) * hs (t / T σ₀) σ₀) • gTL1) M := by
    rw [windowedAverageVec_def, windowedAverageVec_def, map_smul,
      ← L1map.intervalIntegral_comp_comm hint_gσ]
    exact congrArg (M⁻¹ • ·) (intervalIntegral.integral_congr fun t _ ↦ by simp [hσL1, gTL1])
  have hJ_comm :
      L1map (∫ s in (0 : ℝ)..1, hσ s σ₀) = ∫ s in (0 : ℝ)..1, hσL1 s :=
    (L1map.intervalIntegral_comp_comm (hσ0_cont.intervalIntegrable 0 1)).symm
  rw [hJw_grad.gradient, hJ_grad.gradient]
  have h_lhs_eq :
      (∑ i : Fin nd,
        |(windowedAverageVec w (fun t : ℝ ↦ hσ (t / T σ₀) σ₀ -
            ((t / T σ₀) * hs (t / T σ₀) σ₀) • ((T σ₀)⁻¹ • gradT σ₀)) M).ofLp i -
          (∫ s in (0 : ℝ)..1, hσ s σ₀).ofLp i|) =
        ‖L1map (windowedAverageVec w (fun t : ℝ ↦ hσ (t / T σ₀) σ₀ -
            ((t / T σ₀) * hs (t / T σ₀) σ₀) • ((T σ₀)⁻¹ • gradT σ₀)) M) -
          L1map (∫ s in (0 : ℝ)..1, hσ s σ₀)‖ := by
    rw [← map_sub, h_l1_norm]
    rfl
  have h_gT_norm : ‖gTL1‖ = ∑ i : Fin nd, |(gradT σ₀).ofLp i / T σ₀| := by
    dsimp [gTL1]
    rw [h_l1_norm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [h_lhs_eq, hJw_comm, hJ_comm, ← h_gT_norm]
  exact hvec

/-- Super-polynomial $\mathcal{O}(k^{-m})$ sensitivity convergence for $C^\infty$ windows
(`bumpWindow`) with uniform constant $C_{w,m} > 0$: for every order $m \in \mathbb{N}$,
$$|\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h| \le
C_{w,m} \left(B_\sigma k^{-m} + \left|\frac{T'}{T}\right| B_s k^{-(m - 1)}\right).$$ -/
theorem windowedSensitivity_superpolynomial {w : ℝ → ℝ}
    (hw_win : IsWindowFunction w) (hw_smooth : ContDiff ℝ ∞ w) (m : ℕ) :
    ∃ C > 0, ∀ {hs hσ : ℝ → ℝ} {T T' Bσ Bs : ℝ},
      0 < T → Continuous hs → Function.Periodic hs 1 → (∫ s in (0 : ℝ)..1, hs s) = 0 →
      Continuous hσ → Function.Periodic hσ 1 →
      (∀ s : ℝ, |hσ s| ≤ Bσ) → (∀ s : ℝ, |hs s| ≤ Bs) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w
            (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
          (∫ s in (0 : ℝ)..1, hσ s)| ≤
          C * (Bσ * ((k : ℝ)⁻¹) ^ m + |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (m - 1)) := by
  have hw_m : IsSmoothWindow m w := ⟨hw_win, hw_smooth.of_le (by simp)⟩
  have hpw : PiecewiseContDiffOn (m + 2) w :=
    PiecewiseContDiffOn.of_contDiffOn (hw_smooth.of_le (by simp)).contDiffOn
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_le hw_m hpw
  refine ⟨C, hC_pos, fun {hs} {hσ} {T} {T'} {Bσ} {Bs}
      hT hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs M hMT ↦ ?_⟩
  have hk_one : 1 ≤ Nat.ceil (M / T) := (inv_ratio_le_two_inv_ceil hT hMT).2
  have hk_inv_nonneg : 0 ≤ ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hk_inv_le_one : ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hk_one)
  have hm_le : m ≤ windowConvergenceOrder m := self_le_windowConvergenceOrder m
  have hm1_le : m - 1 ≤ windowConvergenceOrder m - 1 := by omega
  have hBσ_nonneg : 0 ≤ Bσ := le_trans (abs_nonneg (hσ 0)) (hBσ 0)
  have hBs_nonneg : 0 ≤ Bs := le_trans (abs_nonneg (hs 0)) (hBs 0)
  have hpow1 : ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder m) ≤
      ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m :=
    pow_le_pow_of_le_one hk_inv_nonneg hk_inv_le_one hm_le
  have hpow2 : ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder m - 1) ≤
      ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (m - 1) :=
    pow_le_pow_of_le_one hk_inv_nonneg hk_inv_le_one hm1_le
  have h_sum_le :
      Bσ * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder m) +
        |T' / T| * Bs * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (windowConvergenceOrder m - 1) ≤
      Bσ * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ m +
        |T' / T| * Bs * ((Nat.ceil (M / T) : ℕ) : ℝ)⁻¹ ^ (m - 1) := by
    gcongr
  exact (hC hT hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs M hMT).trans
    (mul_le_mul_of_nonneg_left h_sum_le hC_pos.le)

/-- Concrete sensitivity rate for the Hann window $w_h \in C^1(\mathbb{R})$:
$p = 3, p_s = 2$ ($\mathcal{O}(k^{-3})$ for $\partial_\sigma h$ and
$|\frac{T'}{T}| \mathcal{O}(k^{-2})$ for $\partial_s h$). -/
theorem hannWindow_sensitivity_rate {hs hσ : ℝ → ℝ} {T T' Bσ Bs : ℝ} (hT : 0 < T)
    (hs_cont : Continuous hs) (hs_per : Function.Periodic hs 1)
    (hs_int : (∫ s in (0 : ℝ)..1, hs s) = 0)
    (hσ_cont : Continuous hσ) (hσ_per : Function.Periodic hσ 1)
    (hBσ : ∀ s : ℝ, |hσ s| ≤ Bσ) (hBs : ∀ s : ℝ, |hs s| ≤ Bs) :
    ∃ C > 0, ∀ M : ℝ, T ≤ M →
      let k : ℕ := Nat.ceil (M / T)
      |windowedAverage hannWindow
          (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
        (∫ s in (0 : ℝ)..1, hσ s)| ≤
        C * (Bσ * ((k : ℝ)⁻¹) ^ 3 + |T' / T| * Bs * ((k : ℝ)⁻¹) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_le isSmoothWindow_hannWindow
    (PiecewiseContDiffOn.of_contDiffOn (contDiffOn_hannWindow_Icc 3))
  rw [← windowConvergenceOrder_one]
  exact ⟨C, hC_pos, fun M hMT ↦ hC hT hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs M hMT⟩

/-- Concrete sensitivity rate for the Hann-Square window $w_{\mathrm{hsq}} \in C^3(\mathbb{R})$:
$p = 5, p_s = 4$ ($\mathcal{O}(k^{-5})$ for $\partial_\sigma h$ and
$|\frac{T'}{T}| \mathcal{O}(k^{-4})$ for $\partial_s h$). -/
theorem hannSquareWindow_sensitivity_rate {hs hσ : ℝ → ℝ} {T T' Bσ Bs : ℝ} (hT : 0 < T)
    (hs_cont : Continuous hs) (hs_per : Function.Periodic hs 1)
    (hs_int : (∫ s in (0 : ℝ)..1, hs s) = 0)
    (hσ_cont : Continuous hσ) (hσ_per : Function.Periodic hσ 1)
    (hBσ : ∀ s : ℝ, |hσ s| ≤ Bσ) (hBs : ∀ s : ℝ, |hs s| ≤ Bs) :
    ∃ C > 0, ∀ M : ℝ, T ≤ M →
      let k : ℕ := Nat.ceil (M / T)
      |windowedAverage hannSquareWindow
          (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
        (∫ s in (0 : ℝ)..1, hσ s)| ≤
        C * (Bσ * ((k : ℝ)⁻¹) ^ 5 + |T' / T| * Bs * ((k : ℝ)⁻¹) ^ 4) := by
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_le
    isSmoothWindow_hannSquareWindow
    (PiecewiseContDiffOn.of_contDiffOn (contDiffOn_hannSquareWindow_Icc 5))
  rw [← windowConvergenceOrder_three]
  exact ⟨C, hC_pos, fun M hMT ↦ hC hT hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs M hMT⟩

end SensitivityConvergenceRate

/-! ### 3. Square-Window Non-Convergence vs. Section 5 Period-Independent Collapse -/

section SquareWindowAndSectionFive

/-- **Non-convergence of Square-windowed sensitivity when $T'(\sigma) \ne 0$ (`main.tex` line
141)**:
for $g(t, \sigma) = \cos(2\pi t / \sigma)$ of period $T(\sigma) = \sigma$ around $\sigma = 1$,
$\frac{\mathrm{d}}{\mathrm{d}\sigma} J(1) = 0$, whereas for every positive integer $n \ge 1$ (an
exact integer number of periods $M = n$),
$\frac{\mathrm{d}}{\mathrm{d}\sigma} J_{w_{\mathrm{sq}}}(1, n) = -1$. -/
theorem squareWindow_sensitivity_nonconvergence_witness (n : ℕ) (hn : 1 ≤ n) :
    let g : ℝ → ℝ → ℝ := fun t σ ↦ Real.cos (2 * Real.pi * t / σ)
    deriv (fun σ : ℝ ↦ windowedAverage squareWindow (fun t : ℝ ↦ g t σ) (n : ℝ)) 1 -
      deriv (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) 1 = -1 := by
  intro g
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_Jw_ev :
      (fun σ : ℝ ↦ windowedAverage squareWindow (fun t : ℝ ↦ g t σ) (n : ℝ)) =ᶠ[𝓝 (1 : ℝ)]
        fun σ : ℝ ↦ (σ / (2 * Real.pi * n)) * Real.sin (2 * Real.pi * n / σ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with σ (hσ : 0 < σ)
    rw [windowedAverage_squareWindow_eq hn_pos, unwindowedAverage_def]
    dsimp [g]; rw [intervalIntegral_cos_two_pi_div hσ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hn_pos.ne', hpi]
  have h_J_ev : (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) =ᶠ[𝓝 (1 : ℝ)]
      fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with σ (hσ : 0 < σ)
    rw [periodAverage_def, zero_add]; dsimp [g]
    rw [intervalIntegral_cos_two_pi_div hσ, mul_div_cancel_right₀ _ hσ.ne', Real.sin_two_pi,
      mul_zero, mul_zero]
  have h_deriv_Jw :
      deriv (fun σ : ℝ ↦ windowedAverage squareWindow (fun t : ℝ ↦ g t σ) (n : ℝ)) 1 = -1 := by
    rw [h_Jw_ev.deriv_eq]
    have h1 : HasDerivAt (fun σ : ℝ ↦ σ / (2 * Real.pi * n)) (1 / (2 * Real.pi * n)) 1 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id (1 : ℝ)).div_const (2 * Real.pi * n)
    have hinv : HasDerivAt (fun σ : ℝ ↦ σ⁻¹) (-1 : ℝ) 1 := by
      simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
    have h2 : HasDerivAt (fun σ : ℝ ↦ 2 * Real.pi * n / σ) (-(2 * Real.pi * n)) 1 := by
      have hmul := hinv.const_mul (2 * Real.pi * n)
      refine (hmul.congr_of_eventuallyEq
        (Eventually.of_forall fun σ ↦ (div_eq_mul_inv (2 * Real.pi * n) σ).symm)).congr_deriv ?_
      ring
    have hprod := h1.mul h2.sin
    have hsin2 : Real.sin (2 * Real.pi * n / 1) = 0 := by
      rw [div_one, show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * n)
    have hcos2 : Real.cos (2 * Real.pi * n / 1) = 1 := by
      rw [div_one, show 2 * Real.pi * (n : ℝ) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi]; norm_num
    have hprod_eq : (fun σ : ℝ ↦ (σ / (2 * Real.pi * n)) * Real.sin (2 * Real.pi * n / σ)) =
        (fun σ : ℝ ↦ σ / (2 * Real.pi * n)) * fun σ : ℝ ↦ Real.sin (2 * Real.pi * n / σ) := rfl
    rw [hprod_eq, hprod.deriv, hsin2, hcos2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hn_pos.ne', hpi]; ring
  have h_deriv_J : deriv (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) 1 = 0 := by
    rw [h_J_ev.deriv_eq]; simp
  rw [h_deriv_Jw, h_deriv_J, sub_zero]

/-- `squareWindow` sensitivity error does **not** converge to $0$ as $M \to \infty$ when
$T'(\sigma) \ne 0$. -/
theorem not_tendsto_squareWindow_sensitivity :
    let g : ℝ → ℝ → ℝ := fun t σ ↦ Real.cos (2 * Real.pi * t / σ)
    ¬ Tendsto
      (fun M : ℝ ↦
        deriv (fun σ : ℝ ↦ windowedAverage squareWindow (fun t : ℝ ↦ g t σ) M) 1 -
          deriv (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) 1)
      atTop (𝓝 0) := by
  intro g htend
  have hcomp : Tendsto (fun n : ℕ ↦
      deriv (fun σ : ℝ ↦ windowedAverage squareWindow (fun t : ℝ ↦ g t σ) (n : ℝ)) 1 -
        deriv (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) 1)
      atTop (𝓝 0) :=
    htend.comp tendsto_natCast_atTop_atTop
  have hev : (fun n : ℕ ↦
      deriv (fun σ : ℝ ↦ windowedAverage squareWindow (fun t : ℝ ↦ g t σ) (n : ℝ)) 1 -
        deriv (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) 1) =ᶠ[atTop]
      fun _ : ℕ ↦ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact squareWindow_sensitivity_nonconvergence_witness n hn
  have h01 : (-1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hcomp
  norm_num at h01

/-- **Section 5 Period-Independent Simplification (`main.tex` line 606)**:
when the period length is independent of the design variable ($T'(\sigma) = 0$, as in the pitching
airfoil test case of Section 5), the period-drift term in Eq. (12) vanishes
identically, upgrading the sensitivity convergence rate from $k^{-(p - 1)}$ to the full objective
exponent $k^{-p}$ with a uniform constant $C_{l,w} > 0$:
$$\left|\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h(s)\,\mathrm{d}s\right|
\le C_{l,w} \, B_\sigma \, k^{-p} \qquad (\forall M \ge T).$$ -/
theorem periodIndependent_sensitivity_rate {l : ℕ} {w : ℝ → ℝ}
    (hw : IsSmoothWindow l w) (hpw : PiecewiseContDiffOn (l + 2) w) :
    ∃ C > 0, ∀ {hs hσ : ℝ → ℝ} {T Bσ : ℝ},
      0 < T → Continuous hσ → Function.Periodic hσ 1 → (∀ s : ℝ, |hσ s| ≤ Bσ) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w
            (fun t : ℝ ↦
              limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t
                0)
            M -
          (∫ s in (0 : ℝ)..1, hσ s)| ≤
          C * Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := by
  obtain ⟨C, hC_pos, hC⟩ := windowedAverage_sub_periodAverage_le hw hpw
  refine ⟨C, hC_pos, fun {hs} {hσ} {T} {Bσ} hT hσ_cont hσ_per hBσ M hMT ↦ ?_⟩
  obtain ⟨hg0_cont, hg0_per, hBσ', hper_eq⟩ := rescaled_hσ_props hT hσ_cont hσ_per hBσ
  have hderiv_eq :
      (fun t : ℝ ↦
        limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t 0) =
      fun t ↦ hσ (t / T) := by
    ext t; simp [limitCycleOutputDeriv_def]
  rw [hderiv_eq, ← hper_eq]
  exact hC hT hg0_cont hg0_per hBσ' M hMT

/-- **Section 5 Period-Independent Simplification ($l = -1$, bounded-variation windows)**:
when $T'(\sigma) = 0$, every normalized window of bounded variation on $[0, 1]$ recovers the full
$\mathcal{O}(k^{-1})$ sensitivity convergence rate with a uniform constant $C_w > 0$. -/
theorem periodIndependent_sensitivity_bv_rate {w : ℝ → ℝ}
    (hw : IsWindowFunction w) (hw_bv : BoundedVariationOn w (Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ {hs hσ : ℝ → ℝ} {T Bσ : ℝ},
      0 < T → Continuous hσ → Function.Periodic hσ 1 → (∀ s : ℝ, |hσ s| ≤ Bσ) →
      ∀ M : ℝ, T ≤ M →
        let k : ℕ := Nat.ceil (M / T)
        |windowedAverage w
            (fun t : ℝ ↦
              limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t
                0)
            M -
          (∫ s in (0 : ℝ)..1, hσ s)| ≤
          C * Bσ * ((k : ℝ)⁻¹) ^ 1 := by
  obtain ⟨C, hC_pos, hC⟩ := windowedAverage_sub_periodAverage_bv_le hw hw_bv
  refine ⟨C, hC_pos, fun {hs} {hσ} {T} {Bσ} hT hσ_cont hσ_per hBσ M hMT ↦ ?_⟩
  obtain ⟨hg0_cont, hg0_per, hBσ', hper_eq⟩ := rescaled_hσ_props hT hσ_cont hσ_per hBσ
  have hderiv_eq :
      (fun t : ℝ ↦
        limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t 0) =
      fun t ↦ hσ (t / T) := by
    ext t; simp [limitCycleOutputDeriv_def]
  rw [hderiv_eq, ← hper_eq]
  exact hC hT hg0_cont hg0_per hBσ' M hMT

/-- In the period-independent case ($T'(\sigma) = 0$), even the Square window $w_{\mathrm{sq}}$
recovers the full $\mathcal{O}(k^{-1})$ sensitivity convergence rate (`main.tex` line 606 &
Fig. 10b):
$$\left|\text{windowedAverage}\,\mathrm{squareWindow}\,g_\sigma\,M -
  \int_0^1 \partial_\sigma h(s)\,\mathrm{d}s\right| \le 4 \, B_\sigma \, k^{-1}
  \qquad (\forall M \ge T).$$ -/
theorem squareWindow_sensitivity_rate_of_deriv_period_eq_zero {hs hσ : ℝ → ℝ} {T Bσ : ℝ}
    (hT : 0 < T) (hσ_cont : Continuous hσ) (hσ_per : Function.Periodic hσ 1)
    (hBσ : ∀ s : ℝ, |hσ s| ≤ Bσ) {M : ℝ} (hMT : T ≤ M) :
    let k : ℕ := Nat.ceil (M / T)
    |windowedAverage squareWindow
        (fun t : ℝ ↦
          limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t 0)
        M -
      (∫ s in (0 : ℝ)..1, hσ s)| ≤
      4 * Bσ * ((k : ℝ)⁻¹) ^ 1 := by
  let g0 : ℝ → ℝ := fun t ↦ hσ (t / T)
  obtain ⟨hg0_cont, hg0_per, hBσ', hper_eq⟩ := rescaled_hσ_props hT hσ_cont hσ_per hBσ
  have hderiv_eq :
      (fun t : ℝ ↦
        limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t 0) =
      g0 := by
    ext t
    simp [limitCycleOutputDeriv_def, g0]
  rw [hderiv_eq, ← hper_eq]
  exact windowedAverage_sub_periodAverage_squareWindow_le hT hg0_cont hg0_per hBσ' hMT

end SquareWindowAndSectionFive

end Papers.arxiv_2412_00604
