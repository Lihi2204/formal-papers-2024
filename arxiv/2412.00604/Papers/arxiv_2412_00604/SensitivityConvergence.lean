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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2412_00604.WindowingDefs
public import Papers.arxiv_2412_00604.ConvergenceRates

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sensitivity Convergence of Windowed Time Averages (`arXiv:2412.00604`, Section 2 & Section 5)

This module formalizes the sensitivity analysis of period-averaged and windowed objective
functions for limit-cycle dynamical systems (`arXiv:2412.00604`, Section 2, Eqs.
`\label{eq_avgSens1}`, and Section 5, line 606) in
standard Lean axioms:

1. **Chain rule, non-commutativity, and Leibniz differentiation**:
   - `hasDerivAt_limitCycleOutput`: differentiates $\sigma' \mapsto h(t / T(\sigma'), \sigma')$
     via total-derivative composition, obtaining the explicit period-variation drift
     $\partial_\sigma h(t / T(\sigma), \sigma) - \frac{T'(\sigma)}{T(\sigma)} \frac{t}{T(\sigma)}
     \partial_s h(t / T(\sigma), \sigma)$.
   - `hasDerivAt_periodAverage_limitCycle`: differentiates the true period average
     $J(\sigma') = \frac{1}{T(\sigma')} \int_0^{T(\sigma')} h(t / T(\sigma'), \sigma')\,\mathrm{d}t
     = \int_0^1 h(s, \sigma')\,\mathrm{d}s$ under the fixed unit integral.
   - `hasDerivAt_windowedAverage_limitCycle`: interchanges
     $\mathrm{d}/\mathrm{d}\sigma$ and the fixed-$M$ windowed integral
     $\frac{1}{M} \int_0^M w(t / M) g(t, \sigma)\,\mathrm{d}t$.
   - `periodAverage_deriv_ne_integral_deriv_witness`: proves the strict inequality `≠` in Eq.
     `\label{eq_avgSens1}` on an explicit periodic flow with parameter-dependent period.
2. **Sensitivity convergence theorem (`\label{theo1}`, Eq. `\label{eq_convSens}`)**:
   - `windowedSensitivity_sub_periodSensitivity_le` and
     `hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le`: proves that for any
     $C^l(\mathbb{R})$ window $w$ vanishing outside $(0, 1)$ with
     $w|_{[0,1]} \in C^{l+2}([0, 1])$,
     $$\left|\frac{\mathrm{d}}{\mathrm{d}\sigma} J_w(\sigma, M) -
       \frac{\mathrm{d}}{\mathrm{d}\sigma} J(\sigma)\right|
     \le C \left(\|\partial_\sigma h\|_\infty k^{-p} +
       \left|\frac{T'(\sigma)}{T(\sigma)}\right| \|\partial_s h\|_\infty k^{-(p - 1)}\right),$$
     where $p = \mathrm{windowConvergenceOrder}(l)$.
   - Super-polynomial $\mathcal{O}(k^{-m})$ sensitivity convergence
     (`windowedSensitivity_superpolynomial`) for $C^\infty$ windows such as `bumpWindow`, and
     concrete rates for `hannWindow` ($p_s = 2$) and `hannSquareWindow` ($p_s = 4$).
3. **Square-window non-convergence vs. Section 5 period-independent collapse**:
   - `squareWindow_sensitivity_nonconvergence_witness` and
     `not_tendsto_squareWindow_sensitivity`: proves that for `squareWindow` ($p_s = 0$) on
     $g(t, \sigma) = \cos(2\pi t / \sigma)$ with period $T(\sigma) = \sigma$, at every integer
     period count $M = n \in \mathbb{N}_{\ge 1}$,
     $\frac{\mathrm{d}}{\mathrm{d}\sigma} J_{w_{\mathrm{sq}}}(1, n) -
     \frac{\mathrm{d}}{\mathrm{d}\sigma} J(1) = -1$,
     so the unwindowed sensitivity fails to converge as $M \to \infty$ (Section 2, line 141).
   - `periodIndependent_sensitivity_rate` and
     `squareWindow_sensitivity_rate_of_deriv_period_eq_zero`: proves Section 5 (`main.tex` line 606)
     that when $T'(\sigma) = 0$ (as for a pitching airfoil with design-independent pitching
     frequency), the second term in Eq. `\label{eq_avgSens1}` vanishes, sensitivity convergence
     upgrades from $k^{-(p-1)}$ to full $k^{-p}$, and even `squareWindow` recovers
     $\mathcal{O}(k^{-1})$ sensitivity convergence.

## Main declarations

- `Papers.arxiv_2412_00604.limitCycleOutput`, `Papers.arxiv_2412_00604.limitCycleOutputDeriv`
- `Papers.arxiv_2412_00604.hasDerivAt_limitCycleOutput`,
  `Papers.arxiv_2412_00604.hasDerivAt_periodAverage_limitCycle`,
  `Papers.arxiv_2412_00604.hasDerivAt_windowedAverage_limitCycle`,
  `Papers.arxiv_2412_00604.periodAverage_deriv_ne_integral_deriv_witness`
- `Papers.arxiv_2412_00604.windowedSensitivity_sub_periodSensitivity_le`,
  `Papers.arxiv_2412_00604.hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le`,
  `Papers.arxiv_2412_00604.windowedSensitivity_superpolynomial`,
  `Papers.arxiv_2412_00604.hannWindow_sensitivity_rate`,
  `Papers.arxiv_2412_00604.hannSquareWindow_sensitivity_rate`
- `Papers.arxiv_2412_00604.squareWindow_sensitivity_nonconvergence_witness`,
  `Papers.arxiv_2412_00604.not_tendsto_squareWindow_sensitivity`,
  `Papers.arxiv_2412_00604.periodIndependent_sensitivity_rate`,
  `Papers.arxiv_2412_00604.squareWindow_sensitivity_rate_of_deriv_period_eq_zero`

## Source correspondence

- `main.tex` (Section 2, lines 98–145; Section 5.1, lines 601–611):
  - `\label{eq_avgSens1}`: `hasDerivAt_limitCycleOutput`, `hasDerivAt_periodAverage_limitCycle`,
    `periodAverage_deriv_ne_integral_deriv_witness`.
  - `\label{eq_wndAvg2}`: `hasDerivAt_windowedAverage_limitCycle`.
  - `\label{theo1}`, `\label{eq_convSens}`: `windowedSensitivity_sub_periodSensitivity_le`,
    `hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le`,
    `windowedSensitivity_superpolynomial`, `hannWindow_sensitivity_rate`,
    `hannSquareWindow_sensitivity_rate`.
  - Line 141 & Section 5.1 (line 606): `squareWindow_sensitivity_nonconvergence_witness`,
    `not_tendsto_squareWindow_sensitivity`, `periodIndependent_sensitivity_rate`,
    `squareWindow_sensitivity_rate_of_deriv_period_eq_zero`.

## Formalization Notes

- As in `ConvergenceRates.lean`, Theorem 1 (`\label{theo1}`, `main.tex` lines 124–139) is proved
  with the sharp $w|_{[0,1]} \in C^{l+2}([0, 1])$ interior regularity hypothesis and
  super-polynomial rate for $C^\infty$ windows.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2412_00604

/-! ### 1. Limit-Cycle Output Parametrization and Chain-Rule Sensitivities -/

section LimitCycleChainRule

/-- Limit-cycle output $g(t, \sigma) = h(t / T(\sigma), \sigma)$ parametrized by its $1$-periodic
profile $h(s, \sigma)$ and parameter-dependent period $T(\sigma)$. -/
noncomputable def limitCycleOutput (h : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (t σ : ℝ) : ℝ :=
  h (t / T σ) σ

/-- Definitional expansion of `limitCycleOutput`. -/
theorem limitCycleOutput_def (h : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (t σ : ℝ) :
    limitCycleOutput h T t σ = h (t / T σ) σ :=
  rfl

/-- Exact point-wise design sensitivity $\frac{\mathrm{d}}{\mathrm{d}\sigma} g(t, \sigma)$ from
the chain rule on $g(t, \sigma) = h(t / T(\sigma), \sigma)$:
$\partial_\sigma h(t / T(\sigma), \sigma) -
\frac{T'(\sigma)}{T(\sigma)} \frac{t}{T(\sigma)} \partial_s h(t / T(\sigma), \sigma)$. -/
noncomputable def limitCycleOutputDeriv (hs hσ : ℝ → ℝ → ℝ) (T T' : ℝ → ℝ) (t σ : ℝ) : ℝ :=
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

private lemma hasDerivAt_fst_of_hasFDerivAt {h : ℝ × ℝ → ℝ} {a b s σ : ℝ}
    (hf : HasFDerivAt h
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, σ)) :
    HasDerivAt (fun x : ℝ ↦ h (x, σ)) a s := by
  have hpair : HasDerivAt (fun x : ℝ ↦ (x, σ)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s σ)
  have hcomp := hf.comp_hasDerivAt s hpair
  convert hcomp using 1 <;> [rfl; simp]

private lemma hasDerivAt_snd_of_hasFDerivAt {h : ℝ × ℝ → ℝ} {a b s σ : ℝ}
    (hf : HasFDerivAt h
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, σ)) :
    HasDerivAt (fun y : ℝ ↦ h (s, y)) b σ := by
  have hpair : HasDerivAt (fun y : ℝ ↦ (s, y)) ((0 : ℝ), (1 : ℝ)) σ :=
    (hasDerivAt_const σ s).prodMk (hasDerivAt_id σ)
  have hcomp := hf.comp_hasDerivAt σ hpair
  convert hcomp using 1 <;> [rfl; simp]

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
      (∫ s in (0 : ℝ)..1, hσ s σ₀) σ₀ := by
  have hcomp_compact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall σ₀ (ε / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall σ₀ (ε / 2))
  have hne : (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall σ₀ (ε / 2)).Nonempty :=
    ⟨(0, σ₀), left_mem_Icc.mpr zero_le_one, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨⟨s₀, σ₁⟩, _, hmax⟩ := hcomp_compact.exists_isMaxOn hne hσ_cont.norm
  let bound : ℝ → ℝ := fun _ ↦ ‖hσ s₀ σ₁‖
  have hint_bound : IntervalIntegrable bound volume 0 1 := intervalIntegrable_const
  have hh_meas : ∀ᶠ σ' in 𝓝 σ₀,
      AEStronglyMeasurable (fun s : ℝ ↦ h s σ') (volume.restrict (Ι (0 : ℝ) 1)) := by
    filter_upwards [Metric.ball_mem_nhds σ₀ hε] with σ' hσ'
    rw [uIoc_of_le zero_le_one]
    exact (h_int σ' hσ').1.aestronglyMeasurable
  have h_diff_ball : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 →
      ∀ σ' ∈ Metric.ball σ₀ (ε / 2), HasDerivAt (fun x : ℝ ↦ h s x) (hσ s σ') σ' := by
    refine ae_of_all volume fun s hs σ' hσ' ↦ ?_
    have hσ'_ball : σ' ∈ Metric.ball σ₀ ε := Metric.ball_subset_ball (by linarith) hσ'
    exact hh_deriv s (uIoc_subset_uIcc hs) σ' hσ'_ball
  have h_le_bound : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 →
      ∀ σ' ∈ Metric.ball σ₀ (ε / 2), ‖hσ s σ'‖ ≤ bound s := by
    refine ae_of_all volume fun s hs σ' hσ' ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact hmax (mk_mem_prod (Ioc_subset_Icc_self hs) (Metric.ball_subset_closedBall hσ'))
  have h_meas_0 : AEStronglyMeasurable (fun s : ℝ ↦ hσ s σ₀)
      (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hcont0 : ContinuousOn (fun s : ℝ ↦ hσ s σ₀) (Icc (0 : ℝ) 1) :=
      hσ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hy ↦ mk_mem_prod hy
          (Metric.mem_closedBall_self (by positivity) : σ₀ ∈ Metric.closedBall σ₀ (ε / 2))
    rw [uIoc_of_le zero_le_one]
    exact (hcont0.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_int_rule := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun σ' s ↦ h s σ') (F' := fun σ' s ↦ hσ s σ')
    (Metric.ball_mem_nhds σ₀ (half_pos hε)) hh_meas (h_int σ₀ (Metric.mem_ball_self hε))
    h_meas_0 h_le_bound hint_bound h_diff_ball
  refine h_int_rule.2.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds σ₀ hε] with σ' hσ'
  rw [periodAverage_limitCycleOutput_eq h T (hT_pos σ' hσ')]

/-- Differentiating the windowed time average (`\label{eq_wndAvg2}`, `main.tex` line 117)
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
      (windowedAverage w (fun t : ℝ ↦ gσ t σ₀) M) σ₀ := by
  let f : ℝ → ℝ → ℝ := fun σ' t ↦ w (t / M) * g t σ'
  let f' : ℝ → ℝ → ℝ := fun σ' t ↦ w (t / M) * gσ t σ'
  have hf_cont_w : Continuous (fun t : ℝ ↦ w (t / M)) :=
    hw_cont.comp (continuous_id.div_const M)
  have hf_meas : ∀ᶠ σ' in 𝓝 σ₀,
      AEStronglyMeasurable (f σ') (volume.restrict (Ι (0 : ℝ) M)) := by
    filter_upwards [Metric.ball_mem_nhds σ₀ hε] with σ' hσ'
    rw [uIoc_of_le hM.le]
    exact hf_cont_w.aestronglyMeasurable.mul (hg_int σ' hσ').1.aestronglyMeasurable
  have hf_int0 : IntervalIntegrable (f σ₀) volume 0 M :=
    (hg_int σ₀ (Metric.mem_ball_self hε)).continuousOn_mul hf_cont_w.continuousOn
  have hf'_joint_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.2 p.1)
      (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)) :=
    (hf_cont_w.comp continuous_fst).continuousOn.mul hgσ_cont
  have hf'_meas : AEStronglyMeasurable (f' σ₀) (volume.restrict (Ι (0 : ℝ) M)) := by
    have hcont0 : ContinuousOn (fun t : ℝ ↦ f' σ₀ t) (Icc (0 : ℝ) M) :=
      hf'_joint_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) M) ↦ mk_mem_prod ht
          (Metric.mem_closedBall_self (by positivity) : σ₀ ∈ Metric.closedBall σ₀ (ε / 2))
    rw [uIoc_of_le hM.le]
    exact (hcont0.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hcomp_compact : IsCompact (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)) :=
    isCompact_Icc.prod (isCompact_closedBall σ₀ (ε / 2))
  have hne : (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)).Nonempty :=
    ⟨(0, σ₀), left_mem_Icc.mpr hM.le, Metric.mem_closedBall_self (by positivity)⟩
  obtain ⟨⟨t₀, σ₁⟩, _, hmax⟩ :=
    hcomp_compact.exists_isMaxOn hne hf'_joint_cont.norm
  let bound : ℝ → ℝ := fun _ ↦ ‖f' σ₁ t₀‖
  have h_le_bound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) M →
      ∀ σ' ∈ Metric.ball σ₀ (ε / 2), ‖f' σ' t‖ ≤ bound t := by
    refine ae_of_all volume fun t ht σ' hσ' ↦ ?_
    rw [uIoc_of_le hM.le] at ht
    exact hmax (mk_mem_prod (Ioc_subset_Icc_self ht) (Metric.ball_subset_closedBall hσ'))
  have h_diff_ball : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) M →
      ∀ σ' ∈ Metric.ball σ₀ (ε / 2), HasDerivAt (fun x : ℝ ↦ f x t) (f' σ' t) σ' := by
    refine ae_of_all volume fun t ht σ' hσ' ↦ ?_
    have hσ'_ball : σ' ∈ Metric.ball σ₀ ε := Metric.ball_subset_ball (by linarith) hσ'
    exact (hg_deriv t (uIoc_subset_uIcc ht) σ' hσ'_ball).const_mul (w (t / M))
  have hint_rule := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := f')
    (Metric.ball_mem_nhds σ₀ (half_pos hε)) hf_meas hf_int0 hf'_meas
    h_le_bound intervalIntegrable_const h_diff_ball
  have hsmul := hint_rule.2.const_mul M⁻¹
  refine hsmul.congr_of_eventuallyEq (Eventually.of_forall fun σ' ↦ ?_)
  simp [windowedAverage_def, f]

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

/-- **Non-commutativity of differentiation and integration (`\label{eq_avgSens1}`, `main.tex`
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

/-! ### 2. Sensitivity Convergence Theorem (`\label{theo1}`, Eq. `\label{eq_convSens}`) -/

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

/-- Exact unit-interval splitting of the windowed sensitivity error:
$$\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 h_\sigma(s)\,\mathrm{d}s
= \left(\text{windowedAverage}\,w\,(t \mapsto h_\sigma(t / T))\,M -
  \text{periodAverage}\,(t \mapsto h_\sigma(t / T))\,0\,T\right)
  - \frac{T'}{T} \cdot \frac{M}{T} \int_0^1 (u \cdot w(u))\,h_s\!\left(\frac{M}{T} u\right)
  \mathrm{d}u.$$ -/
theorem windowedSensitivity_sub_integral_eq {w hs hσ : ℝ → ℝ} {T T' M : ℝ}
    (hw_cont : Continuous w) (hT : 0 < T) (hM : 0 < M)
    (hs_cont : Continuous hs) (hσ_cont : Continuous hσ) :
    windowedAverage w
        (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
      (∫ s in (0 : ℝ)..1, hσ s) =
      (windowedAverage w (fun t : ℝ ↦ hσ (t / T)) M -
        periodAverage (fun t : ℝ ↦ hσ (t / T)) 0 T) -
      (T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, (u * w u) * hs ((M / T) * u) := by
  rw [windowedAverage_eq_unit_integral w _ hM, windowedAverage_eq_unit_integral w _ hM]
  have hper_eq : periodAverage (fun t : ℝ ↦ hσ (t / T)) 0 T = ∫ s in (0 : ℝ)..1, hσ s := by
    rw [periodAverage_eq_unit_integral (fun t : ℝ ↦ hσ (t / T)) hT]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [periodRescaled_def, mul_div_cancel_right₀ s hT.ne']
  rw [hper_eq]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ w u * hσ ((M * u) / T)) volume 0 1 := by
    have hcont : Continuous (fun u : ℝ ↦ w u * hσ ((M * u) / T)) :=
      hw_cont.mul (hσ_cont.comp ((continuous_const.mul continuous_id).div_const T))
    exact hcont.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ (u * w u) * hs ((M / T) * u)) volume 0 1 := by
    have hcont : Continuous (fun u : ℝ ↦ (u * w u) * hs ((M / T) * u)) :=
      (continuous_id.mul hw_cont).mul (hs_cont.comp (continuous_const.mul continuous_id))
    exact hcont.intervalIntegrable 0 1
  have hcongr1 : ∫ u in (0 : ℝ)..1,
      w u * (hσ ((M * u) / T) - (T' / T) * ((M * u) / T) * hs ((M * u) / T)) =
      ∫ u in (0 : ℝ)..1,
        (w u * hσ ((M * u) / T) -
          ((T' / T) * (M / T)) * ((u * w u) * hs ((M / T) * u))) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hu_div : (M * u) / T = (M / T) * u := by ring
    rw [hu_div]
    ring
  rw [hcongr1, intervalIntegral.integral_sub hint1 (hint2.const_mul ((T' / T) * (M / T))),
    intervalIntegral.integral_const_mul]
  ring

/-- **Sensitivity Convergence Theorem (`\label{theo1}`, Eq. `\label{eq_convSens}`, `main.tex`
line 128)**: for any $C^l(\mathbb{R})$ window $w$ vanishing outside $(0, 1)$ with
$w|_{[0,1]} \in C^{l+2}([0, 1])$, continuous $1$-periodic $\partial_\sigma h$ with
$|\partial_\sigma h| \le B_\sigma$, and continuous zero-mean $1$-periodic $\partial_s h$ with
$|\partial_s h| \le B_s$, the windowed time-averaged sensitivity converges to
$\int_0^1 \partial_\sigma h(s)\,\mathrm{d}s$ with rate:
$$\left|\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h(s)\,\mathrm{d}s\right|
\le C \left(B_\sigma \, k^{-p} + \left|\frac{T'}{T}\right| B_s \, k^{-(p - 1)}\right)$$
for all $M \ge T > 0$, where $p = \mathrm{windowConvergenceOrder}(l)$ and
$k = \lceil M / T \rceil$. -/
theorem windowedSensitivity_sub_periodSensitivity_le {l : ℕ} {w hs hσ : ℝ → ℝ}
    {T T' Bσ Bs : ℝ} (hw : IsSmoothWindow l w)
    (hcd_Icc : ContDiffOn ℝ (l + 2) w (Icc (0 : ℝ) 1)) (hT : 0 < T)
    (hs_cont : Continuous hs) (hs_per : Function.Periodic hs 1)
    (hs_int : (∫ s in (0 : ℝ)..1, hs s) = 0)
    (hσ_cont : Continuous hσ) (hσ_per : Function.Periodic hσ 1)
    (hBσ : ∀ s : ℝ, |hσ s| ≤ Bσ) (hBs : ∀ s : ℝ, |hs s| ≤ Bs) :
    ∃ C > 0, ∀ M : ℝ, T ≤ M →
      let k : ℕ := Nat.ceil (M / T)
      |windowedAverage w
          (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
        (∫ s in (0 : ℝ)..1, hσ s)| ≤
        C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
          |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
  let g0 : ℝ → ℝ := fun t ↦ hσ (t / T)
  obtain ⟨hg0_cont, hg0_per, hBσ', hper_eq⟩ := rescaled_hσ_props hT hσ_cont hσ_per hBσ
  obtain ⟨C1, hC1_pos, hC1⟩ :=
    windowedAverage_sub_periodAverage_le hw hcd_Icc hT hg0_cont hg0_per hBσ'
  let wMul : ℝ → ℝ := fun u ↦ u * w u
  have hwMul_vanish : ∀ u : ℝ, u ∉ Ioo (0 : ℝ) 1 → wMul u = 0 := fun u hu ↦ by
    dsimp [wMul]
    rw [hw.isWindowFunction.eq_zero_of_notMem_Ioo hu, mul_zero]
  have hwMul_cd : ContDiff ℝ l wMul := contDiff_id.mul hw.contDiff
  have hwMul_Icc : ContDiffOn ℝ (l + 2) wMul (Icc (0 : ℝ) 1) :=
    (contDiff_id (n := (l + 2 : ℕ))).contDiffOn.mul hcd_Icc
  let C2 : ℝ := smoothWindowErrorConst l wMul * 2 ^ (l + 1)
  let C : ℝ := max C1 (C2 + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC1_pos (le_max_left _ _)
  have hC1_le : C1 ≤ C := le_max_left _ _
  have hC2_le : C2 ≤ C := by linarith [le_max_right C1 (C2 + 1)]
  refine ⟨C, hC_pos, fun M hMT ↦ ?_⟩
  dsimp only
  let k : ℕ := Nat.ceil (M / T)
  have hM : 0 < M := lt_of_lt_of_le hT hMT
  have hMT_pos : 0 < M / T := div_pos hM hT
  have hw_cont : Continuous w := hw.contDiff.continuous
  rw [windowedSensitivity_sub_integral_eq hw_cont hT hM hs_cont hσ_cont]
  have hterm1 : |windowedAverage w g0 M - ∫ s in (0 : ℝ)..1, hσ s| ≤
      C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l)) := by
    rw [← hper_eq]
    have h1 := hC1 M hMT
    have hk_pow_nonneg : 0 ≤ Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) :=
      mul_nonneg (le_trans (abs_nonneg (hσ 0)) (hBσ 0))
        (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _)
    calc |windowedAverage w g0 M - periodAverage g0 0 T|
        ≤ C1 * Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := h1
      _ = C1 * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l)) := by ring
      _ ≤ C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l)) :=
          mul_le_mul_of_nonneg_right hC1_le hk_pow_nonneg
  have h_osc := abs_integral_mul_rescaled_le hwMul_vanish hwMul_cd hwMul_Icc
    hs_cont hs_per hs_int hBs hMT_pos
  obtain ⟨hr_le, hk_one⟩ := inv_ratio_le_two_inv_ceil hT hMT
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_one
  have hk_inv_nonneg : 0 ≤ ((k : ℝ)⁻¹) := inv_nonneg.mpr hk_pos.le
  have hk_inv_le_one : ((k : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hk_one)
  have hp_sub : windowConvergenceOrder l - 1 ≤ l + 1 := windowConvergenceOrder_sub_one_le l
  have hpow1 : ((M / T)⁻¹) ^ (l + 1) ≤ (2 * (k : ℝ)⁻¹) ^ (l + 1) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hMT_pos.le) hr_le (l + 1)
  have hpow2 : ((k : ℝ)⁻¹) ^ (l + 1) ≤ ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1) :=
    pow_le_pow_of_le_one hk_inv_nonneg hk_inv_le_one hp_sub
  have hBs_nonneg : 0 ≤ Bs := le_trans (abs_nonneg (hs 0)) (hBs 0)
  have hterm2 : |(T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)| ≤
      C * (|T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
    rw [abs_mul, abs_mul, abs_of_pos hMT_pos]
    have hmul_osc : (M / T) * |∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)| ≤
        smoothWindowErrorConst l wMul * Bs * ((M / T)⁻¹) ^ (l + 1) := by
      have h1 := mul_le_mul_of_nonneg_left h_osc hMT_pos.le
      calc (M / T) * |∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)|
          ≤ (M / T) * (smoothWindowErrorConst l wMul * Bs * ((M / T)⁻¹) ^ (l + 2)) := h1
        _ = smoothWindowErrorConst l wMul * Bs * ((M / T)⁻¹) ^ (l + 1) := by
            rw [pow_succ]
            field_simp [hMT_pos.ne']
    have hstep_pow : smoothWindowErrorConst l wMul * Bs * ((M / T)⁻¹) ^ (l + 1) ≤
        C2 * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1) := by
      have hnn : 0 ≤ smoothWindowErrorConst l wMul * Bs :=
        mul_nonneg (smoothWindowErrorConst_nonneg l wMul) hBs_nonneg
      calc smoothWindowErrorConst l wMul * Bs * ((M / T)⁻¹) ^ (l + 1)
          ≤ smoothWindowErrorConst l wMul * Bs * (2 * (k : ℝ)⁻¹) ^ (l + 1) :=
              mul_le_mul_of_nonneg_left hpow1 hnn
        _ = C2 * Bs * ((k : ℝ)⁻¹) ^ (l + 1) := by
              dsimp [C2]
              rw [mul_pow]
              ring
        _ ≤ C2 * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1) := by
              have hC2_nonneg : 0 ≤ C2 :=
                mul_nonneg (smoothWindowErrorConst_nonneg l wMul) (by positivity)
              exact mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hC2_nonneg hBs_nonneg)
    have hfull := mul_le_mul_of_nonneg_left (hmul_osc.trans hstep_pow) (abs_nonneg (T' / T))
    have h_rhs_nonneg : 0 ≤ |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1) :=
      mul_nonneg (mul_nonneg (abs_nonneg _) hBs_nonneg) (pow_nonneg hk_inv_nonneg _)
    calc |T' / T| * (M / T) * |∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)|
        = |T' / T| * ((M / T) * |∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)|) := by ring
      _ ≤ |T' / T| * (C2 * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := hfull
      _ = C2 * (|T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by ring
      _ ≤ C * (|T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) :=
          mul_le_mul_of_nonneg_right hC2_le h_rhs_nonneg
  have htri := abs_sub
    (windowedAverage w g0 M - ∫ s in (0 : ℝ)..1, hσ s)
    ((T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u))
  have hmain :
      |(windowedAverage w g0 M - periodAverage g0 0 T) -
          (T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)| ≤
        C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
          |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
    rw [hper_eq]
    calc |(windowedAverage w g0 M - ∫ s in (0 : ℝ)..1, hσ s) -
            (T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)|
        ≤ |windowedAverage w g0 M - ∫ s in (0 : ℝ)..1, hσ s| +
            |(T' / T) * (M / T) * ∫ u in (0 : ℝ)..1, wMul u * hs ((M / T) * u)| := htri
      _ ≤ C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l)) +
            C * (|T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) :=
          add_le_add hterm1 hterm2
      _ = C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
            |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by ring
  simpa [g0, wMul] using hmain

/-- **End-to-end differentiable flow sensitivity convergence**:
connects the true `deriv` of the windowed average $\sigma' \mapsto J_w(\sigma', M)$ and the true
`deriv` of the period average $\sigma' \mapsto J(\sigma')$ directly to the Eq. `\label{eq_convSens}`
bound for any differentiable limit-cycle family $(s, \sigma') \mapsto h(s, \sigma')$ with period
$T(\sigma')$. -/
theorem hasDerivAt_windowedAverage_sub_hasDerivAt_periodAverage_le {l : ℕ}
    {w : ℝ → ℝ} {h : ℝ × ℝ → ℝ} {hs hσ : ℝ → ℝ → ℝ} {T T' : ℝ → ℝ}
    {σ₀ ε Bσ Bs : ℝ} (hw : IsSmoothWindow l w)
    (hcd_Icc : ContDiffOn ℝ (l + 2) w (Icc (0 : ℝ) 1))
    (hε : 0 < ε) (hT_pos : ∀ σ' ∈ Metric.ball σ₀ ε, 0 < T σ')
    (hT_deriv : ∀ σ' ∈ Metric.ball σ₀ ε, HasDerivAt T (T' σ') σ')
    (hT'_cont : Continuous T')
    (hh_cont : Continuous h)
    (hh_per : ∀ σ' ∈ Metric.ball σ₀ ε, Function.Periodic (fun s : ℝ ↦ h (s, σ')) 1)
    (hh_diff : ∀ s : ℝ, ∀ σ' ∈ Metric.ball σ₀ ε,
      HasFDerivAt h
        ((hs s σ') • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (hσ s σ') • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (s, σ'))
    (hs_cont : Continuous (fun p : ℝ × ℝ ↦ hs p.1 p.2))
    (hσ_cont : Continuous (fun p : ℝ × ℝ ↦ hσ p.1 p.2))
    (hBσ : ∀ s : ℝ, |hσ s σ₀| ≤ Bσ) (hBs : ∀ s : ℝ, |hs s σ₀| ≤ Bs) :
    ∃ C > 0, ∀ M : ℝ, T σ₀ ≤ M →
      let k : ℕ := Nat.ceil (M / T σ₀)
      |deriv (fun σ' : ℝ ↦ windowedAverage w (fun t : ℝ ↦ h (t / T σ', σ')) M) σ₀ -
        deriv (fun σ' : ℝ ↦
          periodAverage (fun t : ℝ ↦ h (t / T σ', σ')) 0 (T σ')) σ₀| ≤
        C * (Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) +
          |T' σ₀ / T σ₀| * Bs * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l - 1)) := by
  have hT0_pos : 0 < T σ₀ := hT_pos σ₀ (Metric.mem_ball_self hε)
  have hs0_cont : Continuous (fun s : ℝ ↦ hs s σ₀) :=
    hs_cont.comp (continuous_id.prodMk continuous_const)
  have hσ0_cont : Continuous (fun s : ℝ ↦ hσ s σ₀) :=
    hσ_cont.comp (continuous_id.prodMk continuous_const)
  have h_s0_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ h (x, σ₀)) (hs s σ₀) s :=
    fun s ↦ hasDerivAt_fst_of_hasFDerivAt (hh_diff s σ₀ (Metric.mem_ball_self hε))
  obtain ⟨hs0_per, hs0_int⟩ :=
    periodic_and_integral_eq_zero_of_hasDerivAt (hh_per σ₀ (Metric.mem_ball_self hε))
      h_s0_deriv hs0_cont
  have hσ0_per : Function.Periodic (fun s : ℝ ↦ hσ s σ₀) 1 := by
    intro s
    have h_ev : (fun σ' : ℝ ↦ h (s + 1, σ')) =ᶠ[𝓝 σ₀] fun σ' : ℝ ↦ h (s, σ') := by
      filter_upwards [Metric.ball_mem_nhds σ₀ hε] with σ' hσ'
      exact hh_per σ' hσ' s
    have hd1 : HasDerivAt (fun σ' : ℝ ↦ h (s + 1, σ')) (hσ (s + 1) σ₀) σ₀ :=
      hasDerivAt_snd_of_hasFDerivAt (hh_diff (s + 1) σ₀ (Metric.mem_ball_self hε))
    have hd0 : HasDerivAt (fun σ' : ℝ ↦ h (s, σ')) (hσ s σ₀) σ₀ :=
      hasDerivAt_snd_of_hasFDerivAt (hh_diff s σ₀ (Metric.mem_ball_self hε))
    exact (hd1.congr_of_eventuallyEq h_ev.symm).unique hd0
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_le hw hcd_Icc hT0_pos
    hs0_cont hs0_per hs0_int hσ0_cont hσ0_per hBσ hBs
  have hJ_deriv : HasDerivAt
      (fun σ' : ℝ ↦ periodAverage (fun t : ℝ ↦ h (t / T σ', σ')) 0 (T σ'))
      (∫ s in (0 : ℝ)..1, hσ s σ₀) σ₀ := by
    have h_int : ∀ σ' ∈ Metric.ball σ₀ ε,
        IntervalIntegrable (fun s : ℝ ↦ h (s, σ')) volume 0 1 := fun σ' _ ↦
      (hh_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
    have h_diff_s : ∀ s ∈ uIcc (0 : ℝ) 1, ∀ σ' ∈ Metric.ball σ₀ ε,
        HasDerivAt (fun x : ℝ ↦ h (s, x)) (hσ s σ') σ' :=
      fun s _ σ' hσ' ↦ hasDerivAt_snd_of_hasFDerivAt (hh_diff s σ' hσ')
    have h_base := hasDerivAt_periodAverage_limitCycle (h := fun s σ' ↦ h (s, σ'))
      hε hT_pos h_int h_diff_s hσ_cont.continuousOn
    refine h_base.congr_of_eventuallyEq (Eventually.of_forall fun σ' ↦ ?_)
    simp [periodAverage_def, limitCycleOutput_def]
  have hT_contOn : ContinuousOn T (Metric.ball σ₀ ε) :=
    fun σ' hσ' ↦ (hT_deriv σ' hσ').continuousAt.continuousWithinAt
  refine ⟨C, hC_pos, fun M hMT ↦ ?_⟩
  have hM : 0 < M := lt_of_lt_of_le hT0_pos hMT
  have hJw_deriv : HasDerivAt
      (fun σ' : ℝ ↦ windowedAverage w (fun t : ℝ ↦ h (t / T σ', σ')) M)
      (windowedAverage w
        (fun t : ℝ ↦ hσ (t / T σ₀) σ₀ - (T' σ₀ / T σ₀) * (t / T σ₀) * hs (t / T σ₀) σ₀) M) σ₀ := by
    let g : ℝ → ℝ → ℝ := fun t σ' ↦ h (t / T σ', σ')
    let gσ : ℝ → ℝ → ℝ := fun t σ' ↦
      hσ (t / T σ') σ' - (T' σ' / T σ') * (t / T σ') * hs (t / T σ') σ'
    have hg_int : ∀ σ' ∈ Metric.ball σ₀ ε,
        IntervalIntegrable (fun t : ℝ ↦ g t σ') volume 0 M := fun σ' _ ↦
      (hh_cont.comp
        ((continuous_id.div_const (T σ')).prodMk continuous_const)).intervalIntegrable 0 M
    have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) M, ∀ σ' ∈ Metric.ball σ₀ ε,
        HasDerivAt (fun x : ℝ ↦ g t x) (gσ t σ') σ' := by
      intro t _ σ' hσ'
      exact hasDerivAt_limitCycleOutput t (hT_pos σ' hσ') (hT_deriv σ' hσ')
        (hh_diff (t / T σ') σ' hσ')
    have hgσ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ gσ p.1 p.2)
        (Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)) := by
      let S : Set (ℝ × ℝ) := Icc (0 : ℝ) M ×ˢ Metric.closedBall σ₀ (ε / 2)
      have hS_sub : ∀ p ∈ S, p.2 ∈ Metric.ball σ₀ ε := fun p hp ↦
        Metric.closedBall_subset_ball (half_lt_self hε) hp.2
      have hT_snd : ContinuousOn (fun p : ℝ × ℝ ↦ T p.2) S :=
        hT_contOn.comp continuousOn_snd hS_sub
      have hT_ne : ∀ p ∈ S, T p.2 ≠ 0 := fun p hp ↦ (hT_pos p.2 (hS_sub p hp)).ne'
      have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / T p.2) S :=
        continuousOn_fst.div hT_snd hT_ne
      have harg : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 / T p.2, p.2)) S :=
        hdiv.prodMk continuousOn_snd
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ hσ (p.1 / T p.2) p.2) S :=
        hσ_cont.comp_continuousOn harg
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦
          (T' p.2 / T p.2) * (p.1 / T p.2) * hs (p.1 / T p.2) p.2) S :=
        (((hT'_cont.comp_continuousOn continuousOn_snd).div
          hT_snd hT_ne).mul hdiv).mul (hs_cont.comp_continuousOn harg)
      exact h1.sub h2
    exact hasDerivAt_windowedAverage_limitCycle hM hε hw.contDiff.continuous
      hg_int hg_deriv hgσ_cont
  rw [hJw_deriv.deriv, hJ_deriv.deriv]
  exact hC M hMT

/-- Super-polynomial $\mathcal{O}(k^{-m})$ sensitivity convergence for $C^\infty$ windows
(`bumpWindow`): for every order $m \in \mathbb{N}$ ($m \ge 1$),
$$|\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h| \le
C \left(B_\sigma k^{-m} + \left|\frac{T'}{T}\right| B_s k^{-(m - 1)}\right).$$ -/
theorem windowedSensitivity_superpolynomial {w hs hσ : ℝ → ℝ} {T T' Bσ Bs : ℝ}
    (hw_win : IsWindowFunction w) (hw_smooth : ContDiff ℝ ∞ w) (hT : 0 < T)
    (hs_cont : Continuous hs) (hs_per : Function.Periodic hs 1)
    (hs_int : (∫ s in (0 : ℝ)..1, hs s) = 0)
    (hσ_cont : Continuous hσ) (hσ_per : Function.Periodic hσ 1)
    (hBσ : ∀ s : ℝ, |hσ s| ≤ Bσ) (hBs : ∀ s : ℝ, |hs s| ≤ Bs) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ M : ℝ, T ≤ M →
      let k : ℕ := Nat.ceil (M / T)
      |windowedAverage w
          (fun t : ℝ ↦ hσ (t / T) - (T' / T) * (t / T) * hs (t / T)) M -
        (∫ s in (0 : ℝ)..1, hσ s)| ≤
        C * (Bσ * ((k : ℝ)⁻¹) ^ m + |T' / T| * Bs * ((k : ℝ)⁻¹) ^ (m - 1)) := by
  have hw_m : IsSmoothWindow m w := ⟨hw_win, hw_smooth.of_le (by simp)⟩
  have hcd_Icc : ContDiffOn ℝ (m + 2) w (Icc (0 : ℝ) 1) :=
    (hw_smooth.of_le (by simp)).contDiffOn
  obtain ⟨C, hC_pos, hC⟩ := windowedSensitivity_sub_periodSensitivity_le hw_m hcd_Icc hT
    hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs
  refine ⟨C, hC_pos, fun M hMT ↦ ?_⟩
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
  exact (hC M hMT).trans (mul_le_mul_of_nonneg_left h_sum_le hC_pos.le)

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
  rw [← windowConvergenceOrder_one]
  exact windowedSensitivity_sub_periodSensitivity_le isSmoothWindow_hannWindow
    (contDiffOn_hannWindow_Icc 3) hT hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs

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
  rw [← windowConvergenceOrder_three]
  exact windowedSensitivity_sub_periodSensitivity_le isSmoothWindow_hannSquareWindow
    (contDiffOn_hannSquareWindow_Icc 5) hT hs_cont hs_per hs_int hσ_cont hσ_per hBσ hBs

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
    dsimp [g]
    rw [intervalIntegral_cos_two_pi_div hσ]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hn_pos.ne', hpi]
  have h_J_ev : (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) =ᶠ[𝓝 (1 : ℝ)]
      fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with σ (hσ : 0 < σ)
    rw [periodAverage_def, zero_add]
    dsimp [g]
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
        Real.cos_nat_mul_pi]
      norm_num
    have hprod_eq : (fun σ : ℝ ↦ (σ / (2 * Real.pi * n)) * Real.sin (2 * Real.pi * n / σ)) =
        (fun σ : ℝ ↦ σ / (2 * Real.pi * n)) * fun σ : ℝ ↦ Real.sin (2 * Real.pi * n / σ) := rfl
    rw [hprod_eq, hprod.deriv, hsin2, hcos2]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hn_pos.ne', hpi]
    ring
  have h_deriv_J : deriv (fun σ : ℝ ↦ periodAverage (fun t : ℝ ↦ g t σ) 0 σ) 1 = 0 := by
    rw [h_J_ev.deriv_eq]
    simp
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
airfoil test case of Section 5), the period-drift term in Eq. `\label{eq_convSens}` vanishes
identically, upgrading the sensitivity convergence rate from $k^{-(p - 1)}$ to the full objective
exponent $k^{-p}$:
$$\left|\text{windowedAverage}\,w\,g_\sigma\,M - \int_0^1 \partial_\sigma h(s)\,\mathrm{d}s\right|
\le C \, B_\sigma \, k^{-p} \qquad (\forall M \ge T).$$ -/
theorem periodIndependent_sensitivity_rate {l : ℕ} {w hs hσ : ℝ → ℝ}
    {T Bσ : ℝ} (hw : IsSmoothWindow l w)
    (hcd_Icc : ContDiffOn ℝ (l + 2) w (Icc (0 : ℝ) 1)) (hT : 0 < T)
    (hσ_cont : Continuous hσ) (hσ_per : Function.Periodic hσ 1)
    (hBσ : ∀ s : ℝ, |hσ s| ≤ Bσ) :
    ∃ C > 0, ∀ M : ℝ, T ≤ M →
      let k : ℕ := Nat.ceil (M / T)
      |windowedAverage w
          (fun t : ℝ ↦
            limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t 0)
          M -
        (∫ s in (0 : ℝ)..1, hσ s)| ≤
        C * Bσ * ((k : ℝ)⁻¹) ^ (windowConvergenceOrder l) := by
  let g0 : ℝ → ℝ := fun t ↦ hσ (t / T)
  obtain ⟨hg0_cont, hg0_per, hBσ', hper_eq⟩ := rescaled_hσ_props hT hσ_cont hσ_per hBσ
  obtain ⟨C, hC_pos, hC⟩ :=
    windowedAverage_sub_periodAverage_le hw hcd_Icc hT hg0_cont hg0_per hBσ'
  refine ⟨C, hC_pos, fun M hMT ↦ ?_⟩
  have hderiv_eq :
      (fun t : ℝ ↦
        limitCycleOutputDeriv (fun s _ ↦ hs s) (fun s _ ↦ hσ s) (fun _ ↦ T) (fun _ ↦ 0) t 0) =
      g0 := by
    ext t
    simp [limitCycleOutputDeriv_def, g0]
  rw [hderiv_eq, ← hper_eq]
  exact hC M hMT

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
