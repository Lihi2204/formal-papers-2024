module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On Policy Evaluation Algorithms in Distributional Reinforcement Learning",
   arXiv:2407.14175 (v1), https://arxiv.org/abs/2407.14175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2407_14175.MetricSpaces
public import Papers.arxiv_2407_14175.QuantizationProjection

import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Cauchy.Affine
import TauCeti.Probability.Distributions.HalfStudentT.Moments

/-!
# Adaptive DDP Algorithms, Convolution Quantile Bounds, and Analytical Cyclic MDPs

This module formalizes the Adaptive Plain Parameter Algorithm (ADP), the Quantile-Spline Parameter
Algorithm (QSP), convolution quantile and polynomial-moment quantile bounds, mesh-width bounds and
exponent optimization for ADP, and the analytical three-state cyclic Gaussian and Cauchy MDPs under
standard Lean axioms.

## Main declarations

- `intervalGrid`, `intervalGrid_center`, `intervalGrid_halfWidth`, `intervalGrid_delta`: evenly
  spaced linear quantization grid on $[x_{\min}, x_{\max}]$.
- `quantile_convProb_le`, `le_upperQuantile_convProb`, `DistributionalMDP.adpXmin`,
  `DistributionalMDP.adpXmax`, `DistributionalMDP.dbo_Iio_adpXmin_le`,
  `DistributionalMDP.dbo_Ioi_adpXmax_le`, `DistributionalMDP.dbo_Icc_adpXmin_adpXmax_ge`:
  convolution quantile bounds and guaranteed-mass interval bounds for $\mathcal{T}_s \eta$.
- `DistributionalMDP.adpGrid`, `DistributionalMDP.adpIter`, `quantile_bounds_of_hasFiniteMoment`,
  `DistributionalMDP.adpDelta_le`, `DistributionalMDP.adpDelta_isBigO`, `adpExponent`,
  `adpExponent_ge`, `adpExponent_eq_min`: ADP iteration, polynomial-moment quantile bounds,
  mesh-width bounds, and optimal exponent $\beta = \alpha / (\alpha + 1)$.
- `dedupKnots`, `evalLinearSpline`, `DistributionalMDP.qspSpline`, `DistributionalMDP.qspGrid`,
  `DistributionalMDP.qspIter`: deduplicated piecewise-linear quantile spline and QSP.
- `cyclicMDP`, `gaussianCyclicMDP`, `returnDist_gaussianCyclicMDP`, `cauchyCyclicMDP`,
  `returnDist_cauchyCyclicMDP`: analytical three-state cyclic Gaussian and Cauchy MDPs, exact
  closed-form return distributions, and $w_1$ vs. $\ell_2$ domain membership.

## Source correspondence and formalization notes

Corresponds to `main.tex` (`arXiv:2407.14175v1`), Sections 4.1–4.4
(`\label{sec:plain}`, `\label{sec:plain-adaptive}`, `\label{lemma:range}`, `\label{def:plain-adap}`,
`\label{eq:choice}`, `\label{sec:quantile}`, `\label{def:quantile-adap}`, `\label{eq:choice2}`,
`\label{sec:simulation}`) and Appendices C–D (`\label{app:range}`, `\label{app_hyper_choice}`,
`\label{thm:delta-bound}`, `\label{lemma:quantile-bound}`).

In the proof of `\label{thm:delta-bound}` (lines 1107–1113), when $(a, \bar{s})$ attaining
$x_{\max}(n, s)$ differs from $(a', \bar{s}')$ attaining $x_{\min}(n, s)$, cross-transition
differences are controlled via the global spread $\max_s x_{\max}(n, s) - \min_s x_{\min}(n, s)$
with $C_\alpha = 2 \max_{sa\bar{s}} \mathbb{E}[|R_{sa\bar{s}}|^\alpha]^{1/\alpha}$, yielding both
line 1118 (`adpDelta_le`) and `\label{thm:delta-bound}` (`adpDelta_isBigO`) unchanged.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2407_14175

/-! ### 1. Evenly Spaced Interval Linear Grid -/

private lemma sub_one_pos_of_two_le {m : ℕ} (hm2 : 2 ≤ m) : (0 : ℝ) < (m : ℝ) - 1 := by
  linarith [(Nat.ofNat_le_cast.mpr hm2 : (2 : ℝ) ≤ m)]

/-- Evenly spaced linear quantization grid on $[x_{\min}, x_{\max}]$, equal to
$\xi_{\mathrm{lin}}(m, \frac{x_{\max} - x_{\min}}{2}, \frac{x_{\max} + x_{\min}}{2})$
(`\label{sec:plain}`, `\label{def:plain-adap}`). -/
def intervalGrid (m : ℕ) (hm : 1 ≤ m) (xmin xmax : ℝ) (hle : xmin ≤ xmax) : GridParam m where
  hm := hm
  x i := if 2 ≤ m then xmin + ((i.1 : ℝ) / ((m : ℝ) - 1)) * (xmax - xmin) else (xmax + xmin) / 2
  y i := xmin + ((2 * (i.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1))) * (xmax - xmin)
  x_le_y i := by
    have hm2 : 2 ≤ m := by have := i.2; omega
    have hm1 := sub_one_pos_of_two_le hm2; simp only [hm2, ↓reduceIte]
    have hfrac : (i.1 : ℝ) / ((m : ℝ) - 1) ≤ (2 * (i.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) := by
      rw [div_le_div_iff₀ hm1 (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hle)]
  y_le_x i := by
    have hm2 : 2 ≤ m := by have := i.2; omega
    have hm1 := sub_one_pos_of_two_le hm2; simp only [hm2, ↓reduceIte]
    have hfrac : (2 * (i.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)) ≤
        (((i.1 + 1 : ℕ) : ℝ)) / ((m : ℝ) - 1) := by
      rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) hm1]; linarith
    linarith [mul_le_mul_of_nonneg_right hfrac (sub_nonneg.mpr hle)]

lemma intervalGrid_x_of_two_le {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) (xmin xmax : ℝ)
    (hle : xmin ≤ xmax) (i : Fin m) : (intervalGrid m hm xmin xmax hle).x i =
      xmin + ((i.1 : ℝ) / ((m : ℝ) - 1)) * (xmax - xmin) := by unfold intervalGrid; simp [hm2]

lemma intervalGrid_x_of_eq_one {m : ℕ} (hm : 1 ≤ m) (h1 : m = 1) (xmin xmax : ℝ)
    (hle : xmin ≤ xmax) (i : Fin m) :
    (intervalGrid m hm xmin xmax hle).x i = (xmax + xmin) / 2 := by
  have hnot : ¬ (2 ≤ m) := by omega
  unfold intervalGrid; simp [hnot]

lemma intervalGrid_y_apply {m : ℕ} (hm : 1 ≤ m) (xmin xmax : ℝ) (hle : xmin ≤ xmax)
    (i : Fin (m - 1)) : (intervalGrid m hm xmin xmax hle).y i =
      xmin + ((2 * (i.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1))) * (xmax - xmin) := by
  unfold intervalGrid; rfl

/-- Center-and-half-width representation matching
$\xi_{\mathrm{lin}}(m, \frac{x_{\max} - x_{\min}}{2}, \frac{x_{\max} + x_{\min}}{2})$ for $m \ge 2$
(`\label{sec:plain}`). -/
theorem intervalGrid_x_eq_center_add {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) (xmin xmax : ℝ)
    (hle : xmin ≤ xmax) (i : Fin m) : (intervalGrid m hm xmin xmax hle).x i = (xmax + xmin) / 2 +
      ((2 * (i.1 : ℝ) - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * ((xmax - xmin) / 2) := by
  rw [intervalGrid_x_of_two_le hm hm2 xmin xmax hle i]
  field_simp [(sub_one_pos_of_two_le hm2).ne']; ring

/-- Center-and-half-width representation of cutpoints $y_i$ for $m \ge 2$ (`\label{sec:plain}`). -/
theorem intervalGrid_y_eq_center_add {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) (xmin xmax : ℝ)
    (hle : xmin ≤ xmax) (i : Fin (m - 1)) : (intervalGrid m hm xmin xmax hle).y i =
      (xmax + xmin) / 2 +
        ((2 * (i.1 : ℝ) + 1 - ((m : ℝ) - 1)) / ((m : ℝ) - 1)) * ((xmax - xmin) / 2) := by
  rw [intervalGrid_y_apply hm xmin xmax hle i]; field_simp [(sub_one_pos_of_two_le hm2).ne']; ring

/-- The midpoint `center` of `intervalGrid` equals $(x_{\max} + x_{\min}) / 2$ for all $m \ge 1$. -/
@[simp] theorem intervalGrid_center {m : ℕ} (hm : 1 ≤ m) (xmin xmax : ℝ) (hle : xmin ≤ xmax) :
    (intervalGrid m hm xmin xmax hle).center = (xmax + xmin) / 2 := by
  rw [GridParam.center_def]; rcases (by omega : m = 1 ∨ 2 ≤ m) with h1 | hm2
  · rw [intervalGrid_x_of_eq_one hm h1, intervalGrid_x_of_eq_one hm h1]; ring
  · rw [intervalGrid_x_of_two_le hm hm2, intervalGrid_x_of_two_le hm hm2]; dsimp only
    rw [Nat.cast_sub hm, Nat.cast_one, div_self (sub_one_pos_of_two_le hm2).ne', Nat.cast_zero,
      zero_div]; ring

/-- The half-width of `intervalGrid` equals $(x_{\max} - x_{\min}) / 2$ when $m \ge 2$ (`0` when
$m = 1$). -/
theorem intervalGrid_halfWidth {m : ℕ} (hm : 1 ≤ m) (xmin xmax : ℝ) (hle : xmin ≤ xmax) :
    (intervalGrid m hm xmin xmax hle).halfWidth = if 2 ≤ m then (xmax - xmin) / 2 else 0 := by
  rw [GridParam.halfWidth_def]; split_ifs with hm2
  · rw [intervalGrid_x_of_two_le hm hm2, intervalGrid_x_of_two_le hm hm2]; dsimp only
    rw [Nat.cast_sub hm, Nat.cast_one, div_self (sub_one_pos_of_two_le hm2).ne', Nat.cast_zero,
      zero_div]; ring
  · have h1 : m = 1 := by omega
    rw [intervalGrid_x_of_eq_one hm h1, intervalGrid_x_of_eq_one hm h1]; ring

/-- The mesh width `delta` of `intervalGrid` equals $(x_{\max} - x_{\min}) / (m - 1)$ when $m \ge 2$
(`0` when $m = 1$) (`\label{sec:plain}`). -/
theorem intervalGrid_delta {m : ℕ} (hm : 1 ≤ m) (xmin xmax : ℝ) (hle : xmin ≤ xmax) :
    (intervalGrid m hm xmin xmax hle).delta =
      if 2 ≤ m then (xmax - xmin) / ((m : ℝ) - 1) else 0 := by
  rw [GridParam.delta_def]; split_ifs with hm2
  · have hm1_pos := sub_one_pos_of_two_le hm2
    have hstep : ∀ i : Fin (m - 1), |(intervalGrid m hm xmin xmax hle).x ⟨i.1 + 1, by omega⟩ -
        (intervalGrid m hm xmin xmax hle).x ⟨i.1, by omega⟩| = (xmax - xmin) / ((m : ℝ) - 1) :=
      fun i ↦ by
        rw [intervalGrid_x_of_two_le hm hm2, intervalGrid_x_of_two_le hm hm2]; dsimp only
        rw [Nat.cast_add, Nat.cast_one]
        have hdiff : xmin + ((i.1 : ℝ) + 1) / ((m : ℝ) - 1) * (xmax - xmin) -
            (xmin + (i.1 : ℝ) / ((m : ℝ) - 1) * (xmax - xmin)) =
              (xmax - xmin) / ((m : ℝ) - 1) := by field_simp [hm1_pos.ne']; ring
        rw [hdiff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hle) hm1_pos.le)]
    simp_rw [hstep]; exact Finset.sup'_const _ _
  · rfl

lemma ae_quantProj_intervalGrid_mem_Icc {m : ℕ} (hm : 1 ≤ m) (xmin xmax : ℝ) (hle : xmin ≤ xmax)
    (μ : ProbabilityMeasure ℝ) :
    ∀ᵐ t ∂(quantProj μ (intervalGrid m hm xmin xmax hle) : Measure ℝ), t ∈ Set.Icc xmin xmax := by
  refine (ae_quantProj_mem_Icc μ (intervalGrid m hm xmin xmax hle)).mono fun t ht ↦ ?_
  rw [intervalGrid_center, intervalGrid_halfWidth] at ht
  split_ifs at ht <;> exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ### 2. Quantiles of Convolutions and Guaranteed-Mass Interval Bounds (`\label{app:range}`) -/

private lemma sqrt_lt_one_of_lt_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) : Real.sqrt v < 1 :=
  (Real.sqrt_lt_sqrt hv0 hv1).trans_eq Real.sqrt_one

/-- Lower quantile subadditivity for convolutions (`\label{app:range}`): for every $u \in (0, 1)$,
$F_{\mu * \nu}^{-1}(u) \le F_\mu^{-1}(\sqrt{u}) + F_\nu^{-1}(\sqrt{u})$. -/
theorem quantile_convProb_le (μ ν : ProbabilityMeasure ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (convProb μ ν : Measure ℝ).quantile u ≤
      (μ : Measure ℝ).quantile (Real.sqrt u) + (ν : Measure ℝ).quantile (Real.sqrt u) := by
  have hsu0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsu1 : Real.sqrt u < 1 := sqrt_lt_one_of_lt_one hu0.le hu1
  set x := (μ : Measure ℝ).quantile (Real.sqrt u)
  set y := (ν : Measure ℝ).quantile (Real.sqrt u)
  rw [(convProb μ ν : Measure ℝ).quantile_le_iff hu0 hu1, coe_convProb, Measure.cdf_conv]
  have hx : Real.sqrt u ≤ cdf (μ : Measure ℝ) x := Measure.le_cdf_quantile (μ : Measure ℝ) hsu1
  have hy : Real.sqrt u ≤ cdf (ν : Measure ℝ) y := Measure.le_cdf_quantile (ν : Measure ℝ) hsu1
  have hmeas : Measurable (fun t : ℝ ↦ cdf (ν : Measure ℝ) (x + y - t)) :=
    (monotone_cdf _).measurable.comp (measurable_const.sub measurable_id)
  have hint : Integrable (fun t : ℝ ↦ cdf (ν : Measure ℝ) (x + y - t)) (μ : Measure ℝ) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hmono_int := integral_mono
    ((integrable_const (cdf (ν : Measure ℝ) y)).indicator measurableSet_Iic) hint fun t ↦ by
      by_cases ht : t ∈ Set.Iic x
      · rw [Set.indicator_of_mem ht]
        exact monotone_cdf (ν : Measure ℝ) (by linarith [Set.mem_Iic.mp ht])
      · rw [Set.indicator_of_notMem ht]; exact cdf_nonneg _ _
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, ← cdf_eq_real]
    at hmono_int
  calc u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu0.le).symm
    _ ≤ cdf (μ : Measure ℝ) x * cdf (ν : Measure ℝ) y := mul_le_mul hx hy hsu0.le (cdf_nonneg _ _)
    _ ≤ ∫ t : ℝ, cdf (ν : Measure ℝ) (x + y - t) ∂(μ : Measure ℝ) := hmono_int

/-- Upper quantile superadditivity for convolutions (`\label{app:range}`): for every $u \in (0, 1)$,
$F_\mu^{+1}(1 - \sqrt{1 - u}) + F_\nu^{+1}(1 - \sqrt{1 - u}) \le F_{\mu * \nu}^{+1}(u)$. -/
theorem le_upperQuantile_convProb (μ ν : ProbabilityMeasure ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (μ : Measure ℝ).upperQuantile (1 - Real.sqrt (1 - u)) +
        (ν : Measure ℝ).upperQuantile (1 - Real.sqrt (1 - u)) ≤
      (convProb μ ν : Measure ℝ).upperQuantile u := by
  have hv0 : 0 < 1 - u := sub_pos.mpr hu1
  have hv1 : 1 - u < 1 := by linarith
  have hsv0 : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr hv0
  have hsv1 : Real.sqrt (1 - u) < 1 := sqrt_lt_one_of_lt_one hv0.le hv1
  have hstep := quantile_convProb_le (scaleProb (-1) μ) (scaleProb (-1) ν) hv0 hv1
  let L : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  have hfn : (fun x : ℝ ↦ (-1 : ℝ) * x) = ⇑L := by ext x; simp [L]
  have hfn0 : (fun x : ℝ ↦ (0 : ℝ) + (-1 : ℝ) * x) = (fun x : ℝ ↦ (-1 : ℝ) * x) := by ext x; ring
  have hconv_neg : (convProb (scaleProb (-1) μ) (scaleProb (-1) ν) : Measure ℝ) =
      (convProb μ ν : Measure ℝ).map (fun x : ℝ ↦ (0 : ℝ) + (-1 : ℝ) * x) := by
    rw [coe_convProb, coe_convProb, hfn0, coe_scaleProb, coe_scaleProb, hfn,
      Measure.map_conv_continuousLinearMap L]
  have hq_conv : (convProb (scaleProb (-1) μ) (scaleProb (-1) ν) : Measure ℝ).quantile (1 - u) =
      -(convProb μ ν : Measure ℝ).upperQuantile u := by
    rw [hconv_neg, TauCeti.Probability.quantile_map_affine_neg (by norm_num) hv0 hv1]; ring_nf
  have hq_neg : ∀ ρ : ProbabilityMeasure ℝ,
      (scaleProb (-1) ρ : Measure ℝ).quantile (Real.sqrt (1 - u)) =
        -(ρ : Measure ℝ).upperQuantile (1 - Real.sqrt (1 - u)) := fun ρ ↦ by
    rw [coe_scaleProb, ← hfn0,
      TauCeti.Probability.quantile_map_affine_neg (by norm_num) hsv0 hsv1]; ring
  rw [hq_conv, hq_neg μ, hq_neg ν] at hstep; linarith

namespace DistributionalMDP

section AdaptiveRange

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Finite set of active action-next-state pairs $(a, \bar{s})$ at state `s` satisfying
$\pi(a \mid s) p(\bar{s} \mid s, a) > 0$. -/
def activeTransitions (s : S) : Finset (A × S) :=
  @Finset.filter (A × S) (fun p ↦ 0 < mdp.transitionWeight s p.1 p.2) (Classical.decPred _)
    Finset.univ

@[simp]
lemma mem_activeTransitions_iff (s : S) (p : A × S) :
    p ∈ mdp.activeTransitions s ↔ 0 < mdp.transitionWeight s p.1 p.2 := by
  unfold activeTransitions; simp

lemma activeTransitions_nonempty (s : S) : (mdp.activeTransitions s).Nonempty := by
  obtain ⟨a, s', hpos⟩ := mdp.exists_pos_transitionWeight s
  exact ⟨(a, s'), (mdp.mem_activeTransitions_iff s (a, s')).mpr hpos⟩

/-- Lower adaptive endpoint $x_{\min}$ (`\label{eq:xmin}`) at state `s` and tail tolerance `εu`. -/
def adpXmin (η : S → ProbabilityMeasure ℝ) (εu : ℝ) (s : S) : ℝ :=
  (mdp.activeTransitions s).inf' (mdp.activeTransitions_nonempty s) fun p ↦
    mdp.rewardQuantile s p.1 p.2 (1 - Real.sqrt (1 - εu)) +
      mdp.γ * (η p.2 : Measure ℝ).quantile (1 - Real.sqrt (1 - εu))

lemma adpXmin_def (η : S → ProbabilityMeasure ℝ) (εu : ℝ) (s : S) :
    mdp.adpXmin η εu s = (mdp.activeTransitions s).inf' (mdp.activeTransitions_nonempty s) fun p ↦
      mdp.rewardQuantile s p.1 p.2 (1 - Real.sqrt (1 - εu)) +
        mdp.γ * (η p.2 : Measure ℝ).quantile (1 - Real.sqrt (1 - εu)) := by unfold adpXmin; rfl

/-- Upper adaptive endpoint $x_{\max}$ (`\label{eq:xmax}`) at state `s` and tail tolerance `εu`. -/
def adpXmax (η : S → ProbabilityMeasure ℝ) (εu : ℝ) (s : S) : ℝ :=
  (mdp.activeTransitions s).sup' (mdp.activeTransitions_nonempty s) fun p ↦
    mdp.rewardQuantile s p.1 p.2 (Real.sqrt (1 - εu)) +
      mdp.γ * (η p.2 : Measure ℝ).quantile (Real.sqrt (1 - εu))

lemma adpXmax_def (η : S → ProbabilityMeasure ℝ) (εu : ℝ) (s : S) :
    mdp.adpXmax η εu s = (mdp.activeTransitions s).sup' (mdp.activeTransitions_nonempty s) fun p ↦
      mdp.rewardQuantile s p.1 p.2 (Real.sqrt (1 - εu)) +
        mdp.γ * (η p.2 : Measure ℝ).quantile (Real.sqrt (1 - εu)) := by unfold adpXmax; rfl

private lemma adpXmin_le_of_mem (η : S → ProbabilityMeasure ℝ) (εu : ℝ) {s : S} {p : A × S}
    (hp : p ∈ mdp.activeTransitions s) :
    mdp.adpXmin η εu s ≤ mdp.rewardQuantile s p.1 p.2 (1 - Real.sqrt (1 - εu)) +
      mdp.γ * (η p.2 : Measure ℝ).quantile (1 - Real.sqrt (1 - εu)) := by
  rw [adpXmin_def]
  exact Finset.inf'_le (f := fun q ↦ mdp.rewardQuantile s q.1 q.2 (1 - Real.sqrt (1 - εu)) +
    mdp.γ * (η q.2 : Measure ℝ).quantile (1 - Real.sqrt (1 - εu))) hp

private lemma le_adpXmax_of_mem (η : S → ProbabilityMeasure ℝ) (εu : ℝ) {s : S} {p : A × S}
    (hp : p ∈ mdp.activeTransitions s) :
    mdp.rewardQuantile s p.1 p.2 (Real.sqrt (1 - εu)) +
      mdp.γ * (η p.2 : Measure ℝ).quantile (Real.sqrt (1 - εu)) ≤ mdp.adpXmax η εu s := by
  rw [adpXmax_def]
  exact Finset.le_sup' (f := fun q ↦ mdp.rewardQuantile s q.1 q.2 (Real.sqrt (1 - εu)) +
    mdp.γ * (η q.2 : Measure ℝ).quantile (Real.sqrt (1 - εu))) hp

private lemma sqrt_one_sub_bounds {εu : ℝ} (hε0 : 0 < εu) (hεhalf : εu ≤ 1 / 2) :
    0 < 1 - Real.sqrt (1 - εu) ∧ 1 - Real.sqrt (1 - εu) ≤ Real.sqrt (1 - εu) ∧
      Real.sqrt (1 - εu) < 1 := by
  have hsq_lt : Real.sqrt (1 - εu) < 1 := sqrt_lt_one_of_lt_one (by linarith) (by linarith)
  have hhalf_le : 1 / 2 ≤ Real.sqrt (1 - εu) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      Real.sqrt_le_sqrt (by linarith : (1 / 2 : ℝ) ^ 2 ≤ 1 - εu)
  exact ⟨by linarith, by linarith, hsq_lt⟩

/-- Ordering $x_{\min} \le x_{\max}$ whenever $\varepsilon_u \in (0, 1 / 2]$. -/
theorem adpXmin_le_adpXmax (η : S → ProbabilityMeasure ℝ) {εu : ℝ} (hε0 : 0 < εu)
    (hεhalf : εu ≤ 1 / 2) (s : S) : mdp.adpXmin η εu s ≤ mdp.adpXmax η εu s := by
  obtain ⟨hq0, hqle, hq1⟩ := sqrt_one_sub_bounds hε0 hεhalf
  obtain ⟨p, hp⟩ := mdp.activeTransitions_nonempty s
  have hlo := mdp.adpXmin_le_of_mem η εu hp
  have hhi := mdp.le_adpXmax_of_mem η εu hp
  have hm1 : mdp.rewardQuantile s p.1 p.2 (1 - Real.sqrt (1 - εu)) ≤
      mdp.rewardQuantile s p.1 p.2 (Real.sqrt (1 - εu)) := by
    rw [mdp.rewardQuantile_apply, mdp.rewardQuantile_apply]
    exact Measure.monotoneOn_quantile _ ⟨hq0, by linarith⟩ ⟨by linarith, hq1⟩ hqle
  have hm2 : (η p.2 : Measure ℝ).quantile (1 - Real.sqrt (1 - εu)) ≤
      (η p.2 : Measure ℝ).quantile (Real.sqrt (1 - εu)) :=
    Measure.monotoneOn_quantile _ ⟨hq0, by linarith⟩ ⟨by linarith, hq1⟩ hqle
  linarith [mul_le_mul_of_nonneg_left hm2 mdp.γ_nonneg]

private lemma dbo_measureReal_le_of_active (η : S → ProbabilityMeasure ℝ) (s : S) {B : Set ℝ}
    {εu : ℝ} (hε0 : 0 ≤ εu)
    (hact : ∀ a s', (a, s') ∈ mdp.activeTransitions s →
      (convProb (mdp.r s a s') (scaleProb mdp.γ (η s')) : Measure ℝ).real B ≤ εu) :
    (mdp.dbo η s : Measure ℝ).real B ≤ εu := by
  have he : (mdp.dbo η s : Measure ℝ) B ≤ ENNReal.ofReal εu := by
    rw [mdp.dbo_apply_set]
    calc ∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s' *
            ((mdp.r s a s' : Measure ℝ) ∗ ((η s' : Measure ℝ).map (fun y ↦ mdp.γ * y))) B
        ≤ ∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s' * ENNReal.ofReal εu := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
          rcases (mdp.transitionWeight_nonneg s a s').eq_or_lt with hz | hpos
          · rw [← mdp.ofReal_transitionWeight, ← hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
          · refine mul_le_mul_right ?_ _
            rw [← coe_scaleProb, ← coe_convProb, ← ofReal_measureReal]
            exact ENNReal.ofReal_le_ofReal
              (hact a s' ((mdp.mem_activeTransitions_iff s _).mpr hpos))
      _ = (∑ a : A, ∑ s' : S, mdp.transitionEWeight s a s') * ENNReal.ofReal εu := by
          simp_rw [← Finset.sum_mul]
      _ = ENNReal.ofReal εu := by rw [mdp.sum_transitionEWeight, one_mul]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hε0)

/-- Left-tail guarantee $(\mathcal{T}_s \eta)(-\infty, x_{\min}) \le \varepsilon_u$ in `ℝ`
(`\label{lemma:range}`). -/
theorem dbo_measureReal_Iio_adpXmin_le (η : S → ProbabilityMeasure ℝ) {εu : ℝ} (hε0 : 0 < εu)
    (hεhalf : εu ≤ 1 / 2) (s : S) :
    (mdp.dbo η s : Measure ℝ).real (Set.Iio (mdp.adpXmin η εu s)) ≤ εu := by
  obtain ⟨hq0, _, hq1⟩ := sqrt_one_sub_bounds hε0 hεhalf
  have hε1 : εu < 1 := by linarith
  have hq1_lt : 1 - Real.sqrt (1 - εu) < 1 := by linarith
  refine mdp.dbo_measureReal_le_of_active η s hε0.le fun a s' hp ↦ ?_
  let ν_sc : ProbabilityMeasure ℝ := scaleProb mdp.γ (η s')
  rw [← (convProb (mdp.r s a s') ν_sc : Measure ℝ).le_upperQuantile_iff hε0 hε1]
  have hmin_le : mdp.adpXmin η εu s ≤ (mdp.r s a s' : Measure ℝ).quantile (1 - Real.sqrt (1 - εu)) +
      mdp.γ * (η s' : Measure ℝ).quantile (1 - Real.sqrt (1 - εu)) := by
    simpa only [mdp.rewardQuantile_apply] using mdp.adpXmin_le_of_mem η εu hp
  have huq_r := (mdp.r s a s' : Measure ℝ).quantile_le_upperQuantile hq0 hq1_lt
  have huq_η := (η s' : Measure ℝ).quantile_le_upperQuantile hq0 hq1_lt
  have hfn : (fun y : ℝ ↦ mdp.γ * y) = (fun y : ℝ ↦ (0 : ℝ) + mdp.γ * y) := by ext y; ring
  have hsc_uq : (ν_sc : Measure ℝ).upperQuantile (1 - Real.sqrt (1 - εu)) =
      mdp.γ * (η s' : Measure ℝ).upperQuantile (1 - Real.sqrt (1 - εu)) := by
    dsimp [ν_sc]
    rw [coe_scaleProb, hfn,
      TauCeti.Probability.upperQuantile_map_affine_pos mdp.γ_pos hq0 hq1_lt, zero_add]
  linarith [le_upperQuantile_convProb (mdp.r s a s') ν_sc hε0 hε1,
    mul_le_mul_of_nonneg_left huq_η mdp.γ_nonneg]

/-- Left-tail guarantee $(\mathcal{T}_s \eta)(-\infty, x_{\min}) \le \varepsilon_u$ in `ℝ≥0∞`
(`\label{lemma:range}`). -/
theorem dbo_Iio_adpXmin_le (η : S → ProbabilityMeasure ℝ) {εu : ℝ} (hε0 : 0 < εu)
    (hεhalf : εu ≤ 1 / 2) (s : S) :
    (mdp.dbo η s : Measure ℝ) (Set.Iio (mdp.adpXmin η εu s)) ≤ ENNReal.ofReal εu := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (mdp.dbo_measureReal_Iio_adpXmin_le η hε0 hεhalf s)

/-- Right-tail guarantee $(\mathcal{T}_s \eta)(x_{\max}, \infty) \le \varepsilon_u$ in `ℝ`
(`\label{lemma:range}`). -/
theorem dbo_measureReal_Ioi_adpXmax_le (η : S → ProbabilityMeasure ℝ) {εu : ℝ} (hε0 : 0 < εu)
    (hεhalf : εu ≤ 1 / 2) (s : S) :
    (mdp.dbo η s : Measure ℝ).real (Set.Ioi (mdp.adpXmax η εu s)) ≤ εu := by
  obtain ⟨_, _, hq1⟩ := sqrt_one_sub_bounds hε0 hεhalf
  have h1ε0 : 0 < 1 - εu := by linarith
  have h1ε1 : 1 - εu < 1 := by linarith
  have hsq0 : 0 < Real.sqrt (1 - εu) := Real.sqrt_pos.mpr h1ε0
  refine mdp.dbo_measureReal_le_of_active η s hε0.le fun a s' hp ↦ ?_
  let ν_sc : ProbabilityMeasure ℝ := scaleProb mdp.γ (η s')
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hfn : (fun y : ℝ ↦ mdp.γ * y) = (fun y : ℝ ↦ (0 : ℝ) + mdp.γ * y) := by ext y; ring
  have hsc_q : (ν_sc : Measure ℝ).quantile (Real.sqrt (1 - εu)) =
      mdp.γ * (η s' : Measure ℝ).quantile (Real.sqrt (1 - εu)) := by
    dsimp [ν_sc]
    rw [coe_scaleProb, hfn, TauCeti.Probability.quantile_map_affine_pos mdp.γ_pos hsq0 hq1,
      zero_add]
  have hle_max : (mdp.r s a s' : Measure ℝ).quantile (Real.sqrt (1 - εu)) +
      mdp.γ * (η s' : Measure ℝ).quantile (Real.sqrt (1 - εu)) ≤ mdp.adpXmax η εu s := by
    simpa only [mdp.rewardQuantile_apply] using mdp.le_adpXmax_of_mem η εu hp
  have hq_conv := quantile_convProb_le (mdp.r s a s') ν_sc h1ε0 h1ε1
  rw [hsc_q] at hq_conv
  linarith [((convProb (mdp.r s a s') ν_sc : Measure ℝ).quantile_le_iff h1ε0 h1ε1).mp
    (hq_conv.trans hle_max)]

/-- Right-tail guarantee $(\mathcal{T}_s \eta)(x_{\max}, \infty) \le \varepsilon_u$ in `ℝ≥0∞`
(`\label{lemma:range}`). -/
theorem dbo_Ioi_adpXmax_le (η : S → ProbabilityMeasure ℝ) {εu : ℝ} (hε0 : 0 < εu)
    (hεhalf : εu ≤ 1 / 2) (s : S) :
    (mdp.dbo η s : Measure ℝ) (Set.Ioi (mdp.adpXmax η εu s)) ≤ ENNReal.ofReal εu := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (mdp.dbo_measureReal_Ioi_adpXmax_le η hε0 hεhalf s)

/-- Central interval mass guarantee
$1 - 2 \varepsilon_u \le (\mathcal{T}_s \eta)[x_{\min}, x_{\max}]$ in `ℝ`
(`\label{lemma:range}`). -/
theorem dbo_measureReal_Icc_adpXmin_adpXmax_ge (η : S → ProbabilityMeasure ℝ) {εu : ℝ}
    (hε0 : 0 < εu) (hεhalf : εu ≤ 1 / 2) (s : S) :
    1 - 2 * εu ≤
      (mdp.dbo η s : Measure ℝ).real (Set.Icc (mdp.adpXmin η εu s) (mdp.adpXmax η εu s)) := by
  set xmin := mdp.adpXmin η εu s; set xmax := mdp.adpXmax η εu s
  have hcompl : (Set.Icc xmin xmax)ᶜ = Set.Iio xmin ∪ Set.Ioi xmax := by
    ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hpart : (mdp.dbo η s : Measure ℝ).real (Set.Icc xmin xmax) +
      (mdp.dbo η s : Measure ℝ).real (Set.Icc xmin xmax)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl measurableSet_Icc, probReal_univ]
  have hcup : (mdp.dbo η s : Measure ℝ).real (Set.Icc xmin xmax)ᶜ ≤
      (mdp.dbo η s : Measure ℝ).real (Set.Iio xmin) +
        (mdp.dbo η s : Measure ℝ).real (Set.Ioi xmax) := hcompl ▸ measureReal_union_le _ _
  linarith [mdp.dbo_measureReal_Iio_adpXmin_le η hε0 hεhalf s,
    mdp.dbo_measureReal_Ioi_adpXmax_le η hε0 hεhalf s]

/-- Central interval mass guarantee
$1 - 2 \varepsilon_u \le (\mathcal{T}_s \eta)[x_{\min}, x_{\max}]$ in `ℝ≥0∞`
(`\label{lemma:range}`). -/
theorem dbo_Icc_adpXmin_adpXmax_ge (η : S → ProbabilityMeasure ℝ) {εu : ℝ} (hε0 : 0 < εu)
    (hεhalf : εu ≤ 1 / 2) (s : S) :
    ENNReal.ofReal (1 - 2 * εu) ≤
      (mdp.dbo η s : Measure ℝ) (Set.Icc (mdp.adpXmin η εu s) (mdp.adpXmax η εu s)) := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (mdp.dbo_measureReal_Icc_adpXmin_adpXmax_ge η hε0 hεhalf s)

end AdaptiveRange

end DistributionalMDP

/-! ### 3. Adaptive Plain Parameter Algorithm (ADP) and Mesh-Width Analysis -/

private lemma hasFiniteMoment_iff_integrable_rpow {α : ℝ} (hα : 0 < α) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    TauCeti.HasFiniteMoment (ENNReal.ofReal α) ν ↔ Integrable (fun y : ℝ ↦ |y| ^ α) ν := by
  have hp0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 ENNReal.ofReal_ne_top (0 : ℝ),
    ENNReal.toReal_ofReal hα.le]
  have heq : (∫⁻ y : ℝ, edist (0 : ℝ) y ^ α ∂ν) = ∫⁻ y : ℝ, ‖|y| ^ α‖ₑ ∂ν :=
    lintegral_congr fun y ↦ by
      rw [edist_dist, Real.dist_eq, zero_sub, abs_neg,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) hα.le, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  rw [heq]; exact ⟨fun h ↦ ⟨by fun_prop, h.lt_top⟩, fun h ↦ h.2.ne⟩

/-- Polynomial-moment quantile bounds (`\label{lemma:quantile-bound}`): for every
$\mu \in \mathscr{P}_\alpha(\mathbb{R})$ ($\alpha > 0$) and $u \in (0, 1)$,
$-\mathbb{E}[|X|^\alpha]^{1/\alpha} / u^{1/\alpha} \le F_\mu^{-1}(u) \le
\mathbb{E}[|X|^\alpha]^{1/\alpha} / (1 - u)^{1/\alpha}$. -/
theorem quantile_bounds_of_hasFiniteMoment {α : ℝ} (hα : 0 < α) (μ : ProbabilityMeasure ℝ)
    (hfin : TauCeti.HasFiniteMoment (ENNReal.ofReal α) (μ : Measure ℝ)) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) :
    -((∫ x : ℝ, |x| ^ α ∂(μ : Measure ℝ)) ^ (1 / α) / u ^ (1 / α)) ≤ (μ : Measure ℝ).quantile u ∧
      (μ : Measure ℝ).quantile u ≤
        (∫ x : ℝ, |x| ^ α ∂(μ : Measure ℝ)) ^ (1 / α) / (1 - u) ^ (1 / α) := by
  have hint := (hasFiniteMoment_iff_integrable_rpow hα (μ : Measure ℝ)).mp hfin
  set D : ℝ := ∫ x : ℝ, |x| ^ α ∂(μ : Measure ℝ)
  have hD_nn : 0 ≤ D := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) α
  have hpow_div : ∀ {v c : ℝ}, 0 < v → D ^ (1 / α) / v ^ (1 / α) < c → D / v < c ^ α :=
    fun {v c} hv hlt ↦ by
      have hv_pos : 0 < v ^ (1 / α) := Real.rpow_pos_of_pos hv _
      have h1 := Real.rpow_lt_rpow (div_nonneg (Real.rpow_nonneg hD_nn _) hv_pos.le) hlt hα
      rwa [Real.div_rpow (Real.rpow_nonneg hD_nn _) hv_pos.le, ← Real.rpow_mul hD_nn,
        ← Real.rpow_mul hv.le, one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_one] at h1
  constructor
  · by_contra hlt; rw [not_le] at hlt; set y := (μ : Measure ℝ).quantile u
    have hcdf_ge : u ≤ (μ : Measure ℝ).real (Set.Iic y) := by
      rw [← cdf_eq_real]; exact Measure.le_cdf_quantile (μ : Measure ℝ) hu1
    have hpow_lt := hpow_div hu0 (by linarith : D ^ (1 / α) / u ^ (1 / α) < -y)
    have hle := integral_mono ((integrable_const ((-y) ^ α)).indicator measurableSet_Iic) hint
      fun t ↦ by
        by_cases ht : t ∈ Set.Iic y
        · rw [Set.indicator_of_mem ht]
          exact Real.rpow_le_rpow
            ((div_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_pos_of_pos hu0 _).le).trans
              (by linarith))
            ((by linarith [Set.mem_Iic.mp ht] : -y ≤ -t).trans (neg_le_abs t)) hα.le
        · rw [Set.indicator_of_notMem ht]; exact Real.rpow_nonneg (abs_nonneg t) α
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul] at hle
    have hpos_ny : 0 < (-y) ^ α := lt_of_le_of_lt (div_nonneg hD_nn hu0.le) hpow_lt
    linarith [(mul_div_cancel₀ D hu0.ne').symm.trans_lt (mul_lt_mul_of_pos_left hpow_lt hu0),
      mul_le_mul_of_nonneg_right hcdf_ge hpos_ny.le]
  · by_contra hgt; rw [not_le] at hgt
    have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
    set y := (μ : Measure ℝ).quantile u; set b := D ^ (1 / α) / (1 - u) ^ (1 / α)
    have hb_nn : 0 ≤ b := div_nonneg (Real.rpow_nonneg hD_nn _) (Real.rpow_pos_of_pos h1u_pos _).le
    let x : ℝ := (b + y) / 2
    have hbx : b < x := by dsimp [x]; linarith
    have hcdf_lt : cdf (μ : Measure ℝ) x < u :=
      ((μ : Measure ℝ).lt_quantile_iff hu0 hu1).mp (by dsimp [x]; linarith)
    have htail_gt : 1 - u < (μ : Measure ℝ).real (Set.Ioi x) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf]; linarith
    have hpow_lt := hpow_div h1u_pos hbx
    have hle := integral_mono ((integrable_const (x ^ α)).indicator measurableSet_Ioi) hint
      fun t ↦ by
        by_cases ht : t ∈ Set.Ioi x
        · rw [Set.indicator_of_mem ht]
          exact Real.rpow_le_rpow (hb_nn.trans hbx.le)
            ((Set.mem_Ioi.mp ht).le.trans (le_abs_self t)) hα.le
        · rw [Set.indicator_of_notMem ht]; exact Real.rpow_nonneg (abs_nonneg t) α
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul] at hle
    have hpos_x : 0 < x ^ α := lt_of_le_of_lt (div_nonneg hD_nn h1u_pos.le) hpow_lt
    have h1 : D < (1 - u) * x ^ α :=
      (mul_div_cancel₀ D h1u_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left hpow_lt h1u_pos)
    linarith [mul_le_mul_of_nonneg_right htail_gt.le hpos_x.le]

namespace DistributionalMDP

section ADP

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Adaptive Plain Parameter Algorithm grid $A(\eta, s, k) \in \Xi_m$ (`\label{def:plain-adap}`). -/
def adpGrid (m : ℕ) (hm : 1 ≤ m) (εu : ℝ) (hε : εu ∈ Set.Ioc 0 (1 / 2))
    (η : S → ProbabilityMeasure ℝ) (s : S) : GridParam m :=
  intervalGrid m hm (mdp.adpXmin η εu s) (mdp.adpXmax η εu s)
    (mdp.adpXmin_le_adpXmax η hε.1 hε.2 s)

lemma adpGrid_def (m : ℕ) (hm : 1 ≤ m) (εu : ℝ) (hε : εu ∈ Set.Ioc 0 (1 / 2))
    (η : S → ProbabilityMeasure ℝ) (s : S) :
    mdp.adpGrid m hm εu hε η s = intervalGrid m hm (mdp.adpXmin η εu s) (mdp.adpXmax η εu s)
      (mdp.adpXmin_le_adpXmax η hε.1 hε.2 s) := by unfold adpGrid; rfl

/-- Iterative approximation sequence $\eta^{(n)}$ produced by ADP (`\label{def:plain-adap}`). -/
def adpIter (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (Eu : ℕ → ℝ)
    (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (η0 : S → ProbabilityMeasure ℝ) :
    ℕ → S → ProbabilityMeasure ℝ
  | 0 => η0
  | n + 1 => fun s ↦ quantProj (mdp.dbo (adpIter M hM Eu hEu η0 n) s)
      (mdp.adpGrid (M (n + 1)) (hM (n + 1) (by omega)) (Eu (n + 1)) (hEu (n + 1) (by omega))
        (adpIter M hM Eu hEu η0 n) s)

@[simp]
lemma adpIter_zero (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (Eu : ℕ → ℝ)
    (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (η0 : S → ProbabilityMeasure ℝ) :
    mdp.adpIter M hM Eu hEu η0 0 = η0 := by rw [adpIter]

lemma adpIter_succ (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (Eu : ℕ → ℝ)
    (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (η0 : S → ProbabilityMeasure ℝ) (n : ℕ)
    (s : S) :
    mdp.adpIter M hM Eu hEu η0 (n + 1) s =
      quantProj (mdp.dbo (mdp.adpIter M hM Eu hEu η0 n) s)
        (mdp.adpGrid (M (n + 1)) (hM (n + 1) (by omega)) (Eu (n + 1)) (hEu (n + 1) (by omega))
          (mdp.adpIter M hM Eu hEu η0 n) s) := by rw [adpIter]

/-- Recommended heuristic rate $\theta = (\gamma + 1) / 2 \in (\gamma, 1)$ (`\label{eq:choice}`). -/
def adpTheta : ℝ := (mdp.γ + 1) / 2

lemma adpTheta_pos : 0 < mdp.adpTheta := by unfold adpTheta; linarith [mdp.γ_pos]
lemma adpTheta_lt_one : mdp.adpTheta < 1 := by unfold adpTheta; linarith [mdp.γ_lt_one]

/-- Recommended ADP grid-size schedule $M(k) = \lceil (1 / \theta)^k \rceil$ (`\label{eq:choice}`).
-/
def adpRecommendedM (k : ℕ) : ℕ := ⌈(1 / mdp.adpTheta) ^ k⌉₊

/-- Recommended ADP tail schedule $\mathcal{E}_u(k) = 1 / (2 M(k))$ (`\label{eq:choice}`). -/
def adpRecommendedEu (k : ℕ) : ℝ := 1 / (2 * (mdp.adpRecommendedM k : ℝ))

lemma one_le_adpRecommendedM (k : ℕ) : 1 ≤ mdp.adpRecommendedM k := by
  unfold adpRecommendedM
  have h1 : (1 : ℝ) ≤ (1 / mdp.adpTheta) ^ k :=
    one_le_pow₀ ((one_le_div mdp.adpTheta_pos).mpr mdp.adpTheta_lt_one.le)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'

lemma two_le_adpRecommendedM_of_one_le {k : ℕ} (hk : 1 ≤ k) : 2 ≤ mdp.adpRecommendedM k := by
  unfold adpRecommendedM
  have hgt1 : (1 : ℝ) < 1 / mdp.adpTheta := (one_lt_div mdp.adpTheta_pos).mpr mdp.adpTheta_lt_one
  exact Nat.lt_ceil.mpr (by simpa only [Nat.cast_one] using one_lt_pow₀ hgt1 (by omega))

lemma adpRecommendedEu_mem_Ioc (k : ℕ) : mdp.adpRecommendedEu k ∈ Set.Ioc 0 (1 / 2) := by
  unfold adpRecommendedEu
  have hm : (1 : ℝ) ≤ (mdp.adpRecommendedM k : ℝ) :=
    Nat.one_le_cast.mpr (mdp.one_le_adpRecommendedM k)
  exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)⟩

/-- Statewise mesh width $\delta(n, s) = \delta(A(\eta^{(n-1)}, s, n))$ for $n \ge 1$ (`0` at
$n = 0$) (`\label{app_hyper_choice}`). -/
def adpDelta (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (Eu : ℕ → ℝ)
    (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (η0 : S → ProbabilityMeasure ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, s => (mdp.adpGrid (M (n + 1)) (hM (n + 1) (by omega)) (Eu (n + 1))
      (hEu (n + 1) (by omega)) (mdp.adpIter M hM Eu hEu η0 n) s).delta

/-- State-maximum mesh width $\delta(n) = \max_{s \in \mathcal{S}} \delta(n, s)$ (`0` if $S$ is
empty or $n = 0$) (`\label{thm:delta-bound}`). -/
def adpMaxDelta (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (Eu : ℕ → ℝ)
    (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  if hS : (Finset.univ : Finset S).Nonempty then
    Finset.univ.sup' hS (fun s ↦ mdp.adpDelta M hM Eu hEu η0 n s)
  else 0

lemma adpDelta_le_adpMaxDelta (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (Eu : ℕ → ℝ)
    (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) (s : S) :
    mdp.adpDelta M hM Eu hEu η0 n s ≤ mdp.adpMaxDelta M hM Eu hEu η0 n := by
  unfold adpMaxDelta
  have hS : (Finset.univ : Finset S).Nonempty := ⟨s, Finset.mem_univ s⟩
  rw [dite_eq_left hS]
  exact Finset.le_sup' (f := fun s' ↦ mdp.adpDelta M hM Eu hEu η0 n s') (Finset.mem_univ s)

lemma adpMaxDelta_nonneg (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (Eu : ℕ → ℝ)
    (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (η0 : S → ProbabilityMeasure ℝ) (n : ℕ) :
    0 ≤ mdp.adpMaxDelta M hM Eu hEu η0 n := by
  unfold adpMaxDelta; split_ifs with hS
  · obtain ⟨s, hs⟩ := hS
    refine le_trans ?_ (Finset.le_sup' (f := fun s' ↦ mdp.adpDelta M hM Eu hEu η0 n s') hs)
    cases n <;> [exact le_rfl; exact GridParam.delta_nonneg _]
  · exact le_rfl

/-- Constant $C_\alpha = 2 \max_{(s, a, \bar{s})} \mathbb{E}[|R_{sa\bar{s}}|^\alpha]^{1/\alpha}$
controlling immediate-reward quantile spreads under `(A1.P\alpha)`. -/
def adpMomentConst (α : ℝ) : ℝ :=
  if hSA : (Finset.univ : Finset (S × A × S)).Nonempty then
    2 * Finset.univ.sup' hSA
      (fun p ↦ (∫ x : ℝ, |x| ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)) ^ (1 / α))
  else 0

lemma adpMomentConst_nonneg {α : ℝ} : 0 ≤ mdp.adpMomentConst α := by
  unfold adpMomentConst; split_ifs with hSA
  · obtain ⟨p, hp⟩ := hSA
    have h0 : 0 ≤ (∫ x : ℝ, |x| ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)) ^ (1 / α) :=
      Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) α) _
    exact mul_nonneg zero_le_two (h0.trans (Finset.le_sup'
      (f := fun q : S × A × S ↦
        (∫ x : ℝ, |x| ^ α ∂(mdp.r q.1 q.2.1 q.2.2 : Measure ℝ)) ^ (1 / α)) hp))
  · exact le_rfl

private lemma one_div_one_sub_sqrt_le_two_div {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    1 / (1 - Real.sqrt (1 - u)) ≤ 2 / u := by
  have h1u_nn : 0 ≤ 1 - u := by linarith
  rw [div_le_div_iff₀ (sub_pos.mpr (sqrt_lt_one_of_lt_one h1u_nn (by linarith))) hu0]
  have hsq : Real.sqrt (1 - u) * Real.sqrt (1 - u) = 1 - u := Real.mul_self_sqrt h1u_nn
  have hsq_le : Real.sqrt (1 - u) ≤ 1 - u / 2 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - u / 2)]; exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Non-asymptotic ADP mesh-width bound (`\label{thm:delta-bound}`, line 1118): under `(A1.P\alpha)`
($\alpha > 0$), initial support $[a, b]$, and $M(n) \ge 2$, for every $n \ge 1$,
$\max_{s \in \mathcal{S}} \delta(n, s) \le \frac{1}{M(n) - 1} \sum_{k=1}^n \gamma^{n - k} C_\alpha
(2 / \mathcal{E}_u(k))^{1/\alpha} + \gamma^n \frac{b - a}{M(n) - 1}$. -/
theorem adpDelta_le {α : ℝ} (hα : 0 < α) (hpoly : mdp.HasPolyMoment α)
    (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (hM2 : ∀ k, 1 ≤ k → 2 ≤ M k)
    (Eu : ℕ → ℝ) (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2))
    {a b : ℝ} (hab : a ≤ b) (η0 : S → ProbabilityMeasure ℝ)
    (hη0 : ∀ s, ∀ᵐ x ∂(η0 s : Measure ℝ), x ∈ Set.Icc a b) {n : ℕ} (hn : 1 ≤ n) :
    mdp.adpMaxDelta M hM Eu hEu η0 n ≤
      (1 / ((M n : ℝ) - 1)) *
        (∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
      mdp.γ ^ n * ((b - a) / ((M n : ℝ) - 1)) := by
  have hm1_pos : (0 : ℝ) < (M n : ℝ) - 1 := sub_one_pos_of_two_le (hM2 n hn)
  by_cases hS : (Finset.univ : Finset S).Nonempty
  · have ⟨s₀, _⟩ := hS
    obtain ⟨a₀, s₀', _⟩ := mdp.exists_pos_transitionWeight s₀
    have hSA : (Finset.univ : Finset (S × A × S)).Nonempty := ⟨(s₀, a₀, s₀'), Finset.mem_univ _⟩
    let Mα : ℝ := Finset.univ.sup' hSA
      (fun p ↦ (∫ x : ℝ, |x| ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)) ^ (1 / α))
    have hC_eq : mdp.adpMomentConst α = 2 * Mα := by unfold adpMomentConst; rw [dite_eq_left hSA]
    have hMα_nn : 0 ≤ Mα :=
      (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) α) _).trans
        (Finset.le_sup' (f := fun p : S × A × S ↦
          (∫ x : ℝ, |x| ^ α ∂(mdp.r p.1 p.2.1 p.2.2 : Measure ℝ)) ^ (1 / α))
          (Finset.mem_univ (s₀, a₀, s₀')))
    let η := mdp.adpIter M hM Eu hEu η0
    let hiSeq : ℕ → ℝ := fun k ↦
      if 1 ≤ k then Finset.univ.sup' hS (fun s ↦ mdp.adpXmax (η (k - 1)) (Eu k) s) else b
    let loSeq : ℕ → ℝ := fun k ↦
      if 1 ≤ k then Finset.univ.inf' hS (fun s ↦ mdp.adpXmin (η (k - 1)) (Eu k) s) else a
    have hsupp : ∀ k : ℕ, ∀ s : S, ∀ᵐ x ∂(η k s : Measure ℝ), x ∈ Set.Icc (loSeq k) (hiSeq k) := by
      intro k s; cases k with
      | zero => simpa [η, loSeq, hiSeq] using hη0 s
      | succ m =>
        have hm1 : 1 ≤ m + 1 := by omega
        have hae : ∀ᵐ x ∂(η (m + 1) s : Measure ℝ),
            x ∈ Set.Icc (mdp.adpXmin (η m) (Eu (m + 1)) s)
              (mdp.adpXmax (η m) (Eu (m + 1)) s) := by
          dsimp [η]; rw [mdp.adpIter_succ, mdp.adpGrid_def]
          exact ae_quantProj_intervalGrid_mem_Icc (hM (m + 1) hm1) _ _ _ _
        refine hae.mono fun x hx ↦ ?_
        simp only [loSeq, hiSeq, hm1, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨(Finset.inf'_le (f := fun s' ↦ mdp.adpXmin (η m) (Eu (m + 1)) s')
            (Finset.mem_univ s)).trans hx.1,
          hx.2.trans (Finset.le_sup' (f := fun s' ↦ mdp.adpXmax (η m) (Eu (m + 1)) s')
            (Finset.mem_univ s))⟩
    let W : ℕ → ℝ := fun k ↦ hiSeq k - loSeq k
    have hstep : ∀ k : ℕ, 1 ≤ k →
        W k ≤ mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α) + mdp.γ * W (k - 1) := by
      intro k hk
      have hEk0 : 0 < Eu k := (hEu k hk).1
      have hEk2 : Eu k ≤ 1 / 2 := (hEu k hk).2
      obtain ⟨hq0, _, hq1⟩ := sqrt_one_sub_bounds hEk0 hEk2
      have hsq0 : 0 < Real.sqrt (1 - Eu k) := Real.sqrt_pos.mpr (by linarith)
      have hq1_lt : 1 - Real.sqrt (1 - Eu k) < 1 := by linarith
      have hr_spread : ∀ s a s',
          (∫ x : ℝ, |x| ^ α ∂(mdp.r s a s' : Measure ℝ)) ^ (1 / α) /
              (1 - Real.sqrt (1 - Eu k)) ^ (1 / α) ≤ Mα * (2 / Eu k) ^ (1 / α) := fun s a s' ↦ by
        have hm_le : (∫ x : ℝ, |x| ^ α ∂(mdp.r s a s' : Measure ℝ)) ^ (1 / α) ≤ Mα :=
          Finset.le_sup' (f := fun q : S × A × S ↦
            (∫ x : ℝ, |x| ^ α ∂(mdp.r q.1 q.2.1 q.2.2 : Measure ℝ)) ^ (1 / α))
            (Finset.mem_univ (s, a, s'))
        have h1div_pow : (1 / (1 - Real.sqrt (1 - Eu k))) ^ (1 / α) ≤ (2 / Eu k) ^ (1 / α) :=
          Real.rpow_le_rpow (by positivity)
            (one_div_one_sub_sqrt_le_two_div hEk0 (by linarith)) (one_div_pos.mpr hα).le
        calc (∫ x : ℝ, |x| ^ α ∂(mdp.r s a s' : Measure ℝ)) ^ (1 / α) /
                (1 - Real.sqrt (1 - Eu k)) ^ (1 / α)
            ≤ Mα / (1 - Real.sqrt (1 - Eu k)) ^ (1 / α) :=
              div_le_div_of_nonneg_right hm_le (by positivity)
          _ = Mα * (1 / (1 - Real.sqrt (1 - Eu k))) ^ (1 / α) := by
              rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, div_eq_mul_one_div]
          _ ≤ Mα * (2 / Eu k) ^ (1 / α) := mul_le_mul_of_nonneg_left h1div_pow hMα_nn
      have hhi_le : hiSeq k ≤ Mα * (2 / Eu k) ^ (1 / α) + mdp.γ * hiSeq (k - 1) := by
        simp only [hiSeq, hk, ↓reduceIte]; rw [Finset.sup'_le_iff]; intro s _
        rw [adpXmax_def, Finset.sup'_le_iff]; intro p _; rw [mdp.rewardQuantile_apply]
        have hfin_p := (mdp.hasPolyMoment_def α ▸ hpoly) s p.1 p.2
        have hqb := (quantile_bounds_of_hasFiniteMoment hα (mdp.r s p.1 p.2) hfin_p hsq0 hq1).2
        have hη_mem := Set.ordConnected_Icc.quantile_mem (hsupp (k - 1) p.2) hsq0 hq1
        linarith [hqb.trans (hr_spread s p.1 p.2),
          mul_le_mul_of_nonneg_left hη_mem.2 mdp.γ_nonneg]
      have hlo_ge : -(Mα * (2 / Eu k) ^ (1 / α)) + mdp.γ * loSeq (k - 1) ≤ loSeq k := by
        simp only [loSeq, hk, ↓reduceIte]; rw [Finset.le_inf'_iff]; intro s _
        rw [adpXmin_def, Finset.le_inf'_iff]; intro p _; rw [mdp.rewardQuantile_apply]
        have hfin_p := (mdp.hasPolyMoment_def α ▸ hpoly) s p.1 p.2
        have hqb := (quantile_bounds_of_hasFiniteMoment hα (mdp.r s p.1 p.2) hfin_p hq0 hq1_lt).1
        have hη_mem := Set.ordConnected_Icc.quantile_mem (hsupp (k - 1) p.2) hq0 hq1_lt
        linarith [hr_spread s p.1 p.2, hqb, mul_le_mul_of_nonneg_left hη_mem.1 mdp.γ_nonneg]
      dsimp [W]; rw [hC_eq]; linarith
    have hW_ind : ∀ m : ℕ, W m ≤
        (∑ k ∈ Finset.Icc 1 m, mdp.γ ^ (m - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
          mdp.γ ^ m * (b - a) := by
      intro m; induction m with
      | zero => dsimp [W, loSeq, hiSeq]; simp
      | succ m ih =>
        have hs1 := hstep (m + 1) (by omega); rw [Nat.add_sub_cancel] at hs1
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
        have hsum_scale : mdp.γ * (∑ k ∈ Finset.Icc 1 m,
              mdp.γ ^ (m - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) =
            ∑ k ∈ Finset.Icc 1 m,
              mdp.γ ^ (m + 1 - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm := (Finset.mem_Icc.mp hk).2
          rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ']; ring
        calc W (m + 1) ≤ mdp.adpMomentConst α * (2 / Eu (m + 1)) ^ (1 / α) + mdp.γ * W m := hs1
          _ ≤ mdp.adpMomentConst α * (2 / Eu (m + 1)) ^ (1 / α) +
                mdp.γ * ((∑ k ∈ Finset.Icc 1 m,
                  mdp.γ ^ (m - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
                  mdp.γ ^ m * (b - a)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left ih mdp.γ_nonneg)
          _ = mdp.adpMomentConst α * (2 / Eu (m + 1)) ^ (1 / α) +
                (∑ k ∈ Finset.Icc 1 m,
                  mdp.γ ^ (m + 1 - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
                mdp.γ ^ (m + 1) * (b - a) := by
              rw [mul_add, hsum_scale, ← mul_assoc, ← pow_succ']; ring
    have hdelta_le_W : mdp.adpMaxDelta M hM Eu hEu η0 n ≤ W n / ((M n : ℝ) - 1) := by
      unfold adpMaxDelta; rw [dite_eq_left hS, Finset.sup'_le_iff]; intro s _
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      change (mdp.adpGrid (M (m + 1)) _ (Eu (m + 1)) _ (η m) s).delta ≤
        W (m + 1) / ((M (m + 1) : ℝ) - 1)
      rw [adpGrid_def, intervalGrid_delta, ite_eq_left (hM2 (m + 1) hn)]
      refine div_le_div_of_nonneg_right ?_ hm1_pos.le; dsimp [W, hiSeq, loSeq]
      exact sub_le_sub
        (Finset.le_sup' (f := fun s' ↦ mdp.adpXmax (η m) (Eu (m + 1)) s') (Finset.mem_univ s))
        (Finset.inf'_le (f := fun s' ↦ mdp.adpXmin (η m) (Eu (m + 1)) s') (Finset.mem_univ s))
    calc mdp.adpMaxDelta M hM Eu hEu η0 n ≤ W n / ((M n : ℝ) - 1) := hdelta_le_W
      _ ≤ ((∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
            mdp.γ ^ n * (b - a)) / ((M n : ℝ) - 1) :=
          div_le_div_of_nonneg_right (hW_ind n) hm1_pos.le
      _ = (1 / ((M n : ℝ) - 1)) *
            (∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
          mdp.γ ^ n * ((b - a) / ((M n : ℝ) - 1)) := by field_simp [hm1_pos.ne']; ring
  · unfold adpMaxDelta; rw [dite_eq_right hS]
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
        mdp.γ ^ (n - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α) :=
      Finset.sum_nonneg fun k hk ↦ by
        have hEk_pos : 0 < Eu k := (hEu k (Finset.mem_Icc.mp hk).1).1
        exact mul_nonneg (mul_nonneg (pow_nonneg mdp.γ_nonneg _) mdp.adpMomentConst_nonneg)
          (Real.rpow_nonneg (by positivity) _)
    exact add_nonneg (mul_nonneg (by positivity) hsum_nn)
      (mul_nonneg (pow_nonneg mdp.γ_nonneg _) (div_nonneg (sub_nonneg.mpr hab) hm1_pos.le))

/-- Asymptotic ADP mesh-width bound (`\label{thm:delta-bound}`). -/
theorem adpDelta_isBigO {α : ℝ} (hα : 0 < α) (hpoly : mdp.HasPolyMoment α)
    (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (hM2 : ∀ k, 1 ≤ k → 2 ≤ M k)
    (Eu : ℕ → ℝ) (hEu : ∀ k, 1 ≤ k → Eu k ∈ Set.Ioc 0 (1 / 2)) (hEu0 : Eu 0 = 1)
    {a b : ℝ} (hab : a ≤ b) (η0 : S → ProbabilityMeasure ℝ)
    (hη0 : ∀ s, ∀ᵐ x ∂(η0 s : Measure ℝ), x ∈ Set.Icc a b) :
    (fun n ↦ mdp.adpMaxDelta M hM Eu hEu η0 n) =O[atTop] (fun n ↦ (1 / (M n : ℝ)) *
      ∑ k ∈ Finset.range (n + 1), mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α)) := by
  let Lmax : ℝ := max (mdp.adpMomentConst α * (2 : ℝ) ^ (1 / α)) (b - a)
  have hLmax_nn : 0 ≤ Lmax := (sub_nonneg.mpr hab).trans (le_max_right _ _)
  refine Asymptotics.IsBigO.of_bound (2 * Lmax) (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hm1_pos : (0 : ℝ) < (M n : ℝ) - 1 := sub_one_pos_of_two_le (hM2 n hn)
  have hdiv_le : 1 / ((M n : ℝ) - 1) ≤ 2 / (M n : ℝ) := by
    rw [div_le_div_iff₀ hm1_pos (by linarith)]
    linarith [(Nat.ofNat_le_cast.mpr (hM2 n hn) : (2 : ℝ) ≤ M n)]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α) :=
    Finset.sum_nonneg fun k _ ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hEu0, Real.one_rpow, mul_one]; exact pow_nonneg mdp.γ_nonneg _
      · exact mul_nonneg (pow_nonneg mdp.γ_nonneg _) (Real.rpow_nonneg (hEu k hkpos).1.le _)
  rw [Real.norm_of_nonneg (mdp.adpMaxDelta_nonneg M hM Eu hEu η0 n),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hsum_nn)]
  have hbase := mdp.adpDelta_le hα hpoly M hM hM2 Eu hEu hab η0 hη0 hn
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have htot_num :
      (∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
        mdp.γ ^ n * (b - a) ≤
      Lmax * ∑ k ∈ Finset.range (n + 1), mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α) := by
    rw [hrange, Finset.sum_insert (by simp), mul_add, add_comm (Lmax * _), Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) ?_
    · have hEk : 0 < Eu k := (hEu k (Finset.mem_Icc.mp hk).1).1
      have hpow_eq : (2 / Eu k) ^ (1 / α) = (2 : ℝ) ^ (1 / α) * (Eu k) ^ (-1 / α) := by
        rw [div_eq_mul_inv, Real.mul_rpow zero_le_two (inv_nonneg.mpr hEk.le),
          Real.inv_rpow hEk.le, ← Real.rpow_neg hEk.le, neg_div]
      rw [hpow_eq]
      calc mdp.γ ^ (n - k) * mdp.adpMomentConst α * ((2 : ℝ) ^ (1 / α) * (Eu k) ^ (-1 / α))
          = (mdp.adpMomentConst α * (2 : ℝ) ^ (1 / α)) *
              (mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α)) := by ring
        _ ≤ Lmax * (mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg (pow_nonneg mdp.γ_nonneg _) (Real.rpow_nonneg hEk.le _))
    · rw [Nat.sub_zero, hEu0, Real.one_rpow, mul_one, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg mdp.γ_nonneg _)
  calc mdp.adpMaxDelta M hM Eu hEu η0 n
      ≤ (1 / ((M n : ℝ) - 1)) *
          ((∑ k ∈ Finset.Icc 1 n, mdp.γ ^ (n - k) * mdp.adpMomentConst α * (2 / Eu k) ^ (1 / α)) +
            mdp.γ ^ n * (b - a)) := hbase.trans_eq (by ring)
    _ ≤ (1 / ((M n : ℝ) - 1)) *
          (Lmax * ∑ k ∈ Finset.range (n + 1), mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α)) :=
        mul_le_mul_of_nonneg_left htot_num (by positivity)
    _ ≤ (2 / (M n : ℝ)) *
          (Lmax * ∑ k ∈ Finset.range (n + 1), mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α)) :=
        mul_le_mul_of_nonneg_right hdiv_le (mul_nonneg hLmax_nn hsum_nn)
    _ = (2 * Lmax) * ((1 / (M n : ℝ)) *
          ∑ k ∈ Finset.range (n + 1), mdp.γ ^ (n - k) * (Eu k) ^ (-1 / α)) := by ring

end ADP

end DistributionalMDP

/-- Complexity trade-off exponent $r(\beta, \alpha) = \max\{1 / \beta, \alpha / (\alpha - \beta)\}$
for $\beta \in (0, \alpha)$ in the ADP hyper-parameter analysis (`\label{app_hyper_choice}`,
line 1123). -/
def adpExponent (α β : ℝ) : ℝ := max (1 / β) (α / (α - β))

lemma adpExponent_def (α β : ℝ) : adpExponent α β = max (1 / β) (α / (α - β)) := by
  unfold adpExponent; rfl

/-- For all $\alpha > 0$ and $\beta \in (0, \alpha)$, $(\alpha + 1) / \alpha \le r(\beta, \alpha)$
(`\label{app_hyper_choice}`). -/
theorem adpExponent_ge {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβα : β < α) :
    (α + 1) / α ≤ adpExponent α β := by
  rw [adpExponent_def]
  rcases le_total β (α / (α + 1)) with hle | hge
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_div_iff₀ hα hβ0, one_mul]; linarith [(le_div_iff₀ (by linarith)).mp hle]
  · refine le_trans ?_ (le_max_right _ _)
    rw [div_le_div_iff₀ hα (sub_pos.mpr hβα)]; nlinarith [(div_le_iff₀ (by linarith)).mp hge]

/-- The minimum of `adpExponent α` over $\beta \in (0, \alpha)$ is uniquely attained at
$\beta = \alpha / (\alpha + 1) \in (0, \alpha)$, with value $(\alpha + 1) / \alpha$
(`\label{app_hyper_choice}`). -/
theorem adpExponent_eq_min {α : ℝ} (hα : 0 < α) :
    (α / (α + 1)) ∈ Set.Ioo 0 α ∧ adpExponent α (α / (α + 1)) = (α + 1) / α ∧
      ∀ β ∈ Set.Ioo 0 α, adpExponent α β = (α + 1) / α ↔ β = α / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hmem : α / (α + 1) ∈ Set.Ioo 0 α := ⟨div_pos hα hα1, (div_lt_iff₀ hα1).mpr (by nlinarith)⟩
  have hval : adpExponent α (α / (α + 1)) = (α + 1) / α := by
    rw [adpExponent_def, one_div_div]
    have h2 : α / (α - α / (α + 1)) = (α + 1) / α := by field_simp [hα.ne', hα1.ne']; ring
    rw [h2, max_self]
  refine ⟨hmem, hval, fun β hβ ↦ ⟨fun heq ↦ ?_, fun h ↦ h ▸ hval⟩⟩
  have hge_β : α / (α + 1) ≤ β := by
    rw [div_le_iff₀ hα1]; linarith [(div_le_div_iff₀ hβ.1 hα).mp ((le_max_left _ _).trans heq.le)]
  have hle_β : β ≤ α / (α + 1) := by
    rw [le_div_iff₀ hα1]
    nlinarith [(div_le_div_iff₀ (sub_pos.mpr hβ.2) hα).mp ((le_max_right _ _).trans heq.le)]
  exact le_antisymm hle_β hge_β

/-! ### 4. Quantile-Spline Parameter Algorithm (QSP) (`\label{sec:quantile}`) -/

private def dedupKnotsAux (seen : List ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | kz :: rest => @ite _ (kz.1 ∈ seen) (Classical.propDecidable _)
      (dedupKnotsAux seen rest) (kz :: dedupKnotsAux (kz.1 :: seen) rest)

/-- Remove from a list of `(p, z)` knots every pair whose first coordinate `p` already appeared in
an earlier entry (Footnote 8 of `\label{def:quantile-adap}`). -/
def dedupKnots (knots : List (ℝ × ℝ)) : List (ℝ × ℝ) := dedupKnotsAux [] knots

private lemma dedupKnotsAux_sublist (seen : List ℝ) (knots : List (ℝ × ℝ)) :
    (dedupKnotsAux seen knots).Sublist knots := by
  induction knots generalizing seen with
  | nil => simp [dedupKnotsAux]
  | cons kz rest ih =>
    unfold dedupKnotsAux
    split_ifs <;> [exact (ih seen).cons _; exact (ih (kz.1 :: seen)).cons_cons _]

/-- `dedupKnots knots` is a sublist of `knots`. -/
theorem dedupKnots_sublist (knots : List (ℝ × ℝ)) : (dedupKnots knots).Sublist knots := by
  unfold dedupKnots; exact dedupKnotsAux_sublist [] knots

private lemma dedupKnotsAux_forall_gt_of_mem {seen : List ℝ} {knots : List (ℝ × ℝ)}
    (hpw : knots.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2))
    (hseen : ∀ s ∈ seen, ∀ q ∈ knots, s ≤ q.1) :
    ∀ p ∈ dedupKnotsAux seen knots, ∀ s ∈ seen, s < p.1 := by
  induction knots generalizing seen with
  | nil => simp [dedupKnotsAux]
  | cons kz rest ih =>
    rw [List.pairwise_cons] at hpw
    have hseen_rest : ∀ s ∈ seen, ∀ q ∈ rest, s ≤ q.1 :=
      fun s hs q hq ↦ hseen s hs q (List.mem_cons_of_mem _ hq)
    unfold dedupKnotsAux; split_ifs with hmem
    · exact ih hpw.2 hseen_rest
    · intro p hp s hs; rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact lt_of_le_of_ne (hseen s hs p List.mem_cons_self) fun heq ↦ hmem (heq ▸ hs)
      · have hseen' : ∀ s' ∈ kz.1 :: seen, ∀ q ∈ rest, s' ≤ q.1 := fun s' hs' q hq ↦ by
          rcases List.mem_cons.mp hs' with rfl | hs_old
          · exact (hpw.1 q hq).1
          · exact hseen_rest s' hs_old q hq
        exact ih hpw.2 hseen' p hp_rest s (List.mem_cons_of_mem _ hs)

private lemma dedupKnotsAux_pairwise {seen : List ℝ} {knots : List (ℝ × ℝ)}
    (hpw : knots.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2))
    (hseen : ∀ s ∈ seen, ∀ q ∈ knots, s ≤ q.1) :
    (dedupKnotsAux seen knots).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 ≤ b.2) := by
  induction knots generalizing seen with
  | nil => simp [dedupKnotsAux]
  | cons kz rest ih =>
    rw [List.pairwise_cons] at hpw
    have hseen_rest : ∀ s ∈ seen, ∀ q ∈ rest, s ≤ q.1 :=
      fun s hs q hq ↦ hseen s hs q (List.mem_cons_of_mem _ hq)
    unfold dedupKnotsAux; split_ifs with hmem
    · exact ih hpw.2 hseen_rest
    · have hseen' : ∀ s' ∈ kz.1 :: seen, ∀ q ∈ rest, s' ≤ q.1 := fun s' hs' q hq ↦ by
        rcases List.mem_cons.mp hs' with rfl | hs_old
        · exact (hpw.1 q hq).1
        · exact hseen_rest s' hs_old q hq
      rw [List.pairwise_cons]
      exact ⟨fun q hq ↦ ⟨dedupKnotsAux_forall_gt_of_mem hpw.2 hseen' q hq kz.1 List.mem_cons_self,
        (hpw.1 q ((dedupKnotsAux_sublist (kz.1 :: seen) rest).subset hq)).2⟩, ih hpw.2 hseen'⟩

/-- On a coordinatewise non-decreasing list of knots, `dedupKnots` produces knots with strictly
increasing first coordinates and non-decreasing second coordinates. -/
theorem dedupKnots_pairwise {knots : List (ℝ × ℝ)}
    (hpw : knots.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2)) :
    (dedupKnots knots).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 ≤ b.2) := by
  unfold dedupKnots; exact dedupKnotsAux_pairwise hpw (by simp)

lemma dedupKnots_cons_nonempty (kz : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    dedupKnots (kz :: rest) ≠ [] := by
  have : kz.1 ∉ ([] : List ℝ) := by simp
  unfold dedupKnots; simp [dedupKnotsAux, this]

/-- Piecewise-linear spline through a list of `(p, z)` knots (`\label{def:quantile-adap}`), clamped
constant outside the outer knots. -/
def evalLinearSpline : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [(_, w₀)], _ => w₀
  | (q₀, w₀) :: (q₁, w₁) :: rest, u =>
      if u ≤ q₀ then w₀
      else if u ≤ q₁ then w₀ + (w₁ - w₀) * ((u - q₀) / (q₁ - q₀))
      else evalLinearSpline ((q₁, w₁) :: rest) u

/-- When `pts` is nonempty and its second coordinates lie in `[xmin, xmax]`,
`evalLinearSpline pts u ∈ [xmin, xmax]` for every `u : ℝ`. -/
theorem evalLinearSpline_mem_Icc {pts : List (ℝ × ℝ)} (hne : pts ≠ [])
    (hpw : pts.Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 ≤ b.2)) {xmin xmax : ℝ}
    (hbds : ∀ p ∈ pts, p.2 ∈ Set.Icc xmin xmax) (u : ℝ) :
    evalLinearSpline pts u ∈ Set.Icc xmin xmax := by
  induction pts with
  | nil => exact absurd rfl hne
  | cons p₀ rest ih =>
    cases rest with
    | nil => simpa [evalLinearSpline] using hbds p₀ List.mem_cons_self
    | cons p₁ tail =>
      rcases p₀ with ⟨q₀, w₀⟩; rcases p₁ with ⟨q₁, w₁⟩; rw [List.pairwise_cons] at hpw
      have h01 := hpw.1 (q₁, w₁) List.mem_cons_self
      have hw₀ := hbds (q₀, w₀) List.mem_cons_self
      have hw₁ := hbds (q₁, w₁) (List.mem_cons_of_mem _ List.mem_cons_self)
      unfold evalLinearSpline; split_ifs with hu0 hu1
      · exact hw₀
      · have hq_pos : 0 < q₁ - q₀ := sub_pos.mpr h01.1
        have ht0 : 0 ≤ (u - q₀) / (q₁ - q₀) := div_nonneg (by linarith [not_le.mp hu0]) hq_pos.le
        have ht1 : (u - q₀) / (q₁ - q₀) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
        have hw_nn : 0 ≤ w₁ - w₀ := sub_nonneg.mpr h01.2
        exact ⟨hw₀.1.trans (le_add_of_nonneg_right (mul_nonneg hw_nn ht0)),
          by linarith [mul_le_of_le_one_right hw_nn ht1, hw₁.2]⟩
      · exact ih (List.cons_ne_nil _ _) hpw.2 (fun p hp ↦ hbds p (List.mem_cons_of_mem _ hp))

private lemma evalLinearSpline_head_le {q₀ w₀ : ℝ} {rest : List (ℝ × ℝ)}
    (hpw : ((q₀, w₀) :: rest).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 ≤ b.2)) (u : ℝ) :
    w₀ ≤ evalLinearSpline ((q₀, w₀) :: rest) u := by
  induction rest generalizing q₀ w₀ with
  | nil => simp [evalLinearSpline]
  | cons p₁ tail ih =>
    rcases p₁ with ⟨q₁, w₁⟩; rw [List.pairwise_cons] at hpw
    have h01 := hpw.1 (q₁, w₁) List.mem_cons_self
    unfold evalLinearSpline; split_ifs with hu0 _
    · exact le_rfl
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h01.2)
        (div_nonneg (by linarith [not_le.mp hu0]) (sub_pos.mpr h01.1).le))
    · exact h01.2.trans (ih hpw.2)

/-- For knots with strictly increasing first coordinates and non-decreasing second coordinates,
`evalLinearSpline pts` is monotone on `ℝ` (`\label{def:quantile-adap}`). -/
theorem monotone_evalLinearSpline {pts : List (ℝ × ℝ)}
    (hpw : pts.Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 ≤ b.2)) : Monotone (evalLinearSpline pts) := by
  induction pts with
  | nil => intro _ _ _; simp [evalLinearSpline]
  | cons p₀ rest ih =>
    cases rest with
    | nil => intro _ _ _; simp [evalLinearSpline]
    | cons p₁ tail =>
      rcases p₀ with ⟨q₀, w₀⟩; rcases p₁ with ⟨q₁, w₁⟩; rw [List.pairwise_cons] at hpw
      have h01 := hpw.1 (q₁, w₁) List.mem_cons_self
      have hq_pos : 0 < q₁ - q₀ := sub_pos.mpr h01.1
      have hw_nn : 0 ≤ w₁ - w₀ := sub_nonneg.mpr h01.2
      intro u₁ u₂ hu; unfold evalLinearSpline
      split_ifs with h10 h20 h21 h11 h20' h21' h20'' h21''
      · exact le_rfl
      · exact le_add_of_nonneg_right (mul_nonneg hw_nn
          (div_nonneg (by linarith [not_le.mp h20]) hq_pos.le))
      · exact h01.2.trans (evalLinearSpline_head_le hpw.2 u₂)
      · linarith [not_le.mp h10]
      · linarith [mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith : u₁ - q₀ ≤ u₂ - q₀) hq_pos.le) hw_nn]
      · have ht1 : (u₁ - q₀) / (q₁ - q₀) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
        exact (by linarith [mul_le_of_le_one_right hw_nn ht1] :
          w₀ + (w₁ - w₀) * ((u₁ - q₀) / (q₁ - q₀)) ≤ w₁).trans (evalLinearSpline_head_le hpw.2 u₂)
      · linarith [not_le.mp h10]
      · linarith [not_le.mp h11]
      · exact ih hpw.2 hu

/-- `evalLinearSpline pts` interpolates every knot `(q, w) ∈ pts` when `pts` has strictly
increasing first coordinates. -/
theorem evalLinearSpline_apply_mem {pts : List (ℝ × ℝ)}
    (hpw : pts.Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 ≤ b.2)) {p : ℝ × ℝ} (hp : p ∈ pts) :
    evalLinearSpline pts p.1 = p.2 := by
  induction pts with
  | nil => cases hp
  | cons p₀ rest ih =>
    cases rest with
    | nil => rcases List.mem_singleton.mp hp with rfl; simp [evalLinearSpline]
    | cons p₁ tail =>
      rcases p₀ with ⟨q₀, w₀⟩; rcases p₁ with ⟨q₁, w₁⟩; rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · simp [evalLinearSpline]
      · have hgt : q₀ < p.1 := (hpw.1 p hp_rest).1
        rcases List.mem_cons.mp hp_rest with rfl | hp_tail
        · simp [evalLinearSpline, not_le.mpr hgt, div_self (sub_pos.mpr hgt).ne']
        · rw [List.pairwise_cons] at hpw; unfold evalLinearSpline
          rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_le.mpr (hpw.2.1 p hp_tail).1)]
          exact ih (List.pairwise_cons.mpr hpw.2) hp_rest

namespace DistributionalMDP

section QSP

variable {S A : Type*} [Fintype S] [Fintype A] (mdp : DistributionalMDP S A)

/-- Raw QSP knots $(p_l, z_l)$ for $l = 0, \dots, m' + 1$ with $\varepsilon_u = 1 / (2 m)$
(`\label{def:quantile-adap}`). -/
def qspRawKnots (m : ℕ) (_hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ) (s : S) :
    List (ℝ × ℝ) :=
  let εu : ℝ := 1 / (2 * (m : ℝ))
  let xmin := mdp.adpXmin η εu s; let xmax := mdp.adpXmax η εu s
  List.ofFn fun l : Fin (m' + 2) ↦
    let z := xmin + (xmax - xmin) * ((l.1 : ℝ) / ((m' : ℝ) + 1))
    (if l.1 = 0 then (0 : ℝ) else if l.1 = m' + 1 then (1 : ℝ)
      else cdf (mdp.dbo η s : Measure ℝ) z, z)

private lemma qspEps_mem_Ioc {m : ℕ} (hm : 1 ≤ m) :
    (1 / (2 * (m : ℝ))) ∈ Set.Ioc 0 (1 / 2) := by
  have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)⟩

/-- Guaranteed mass $1 - 1 / m \le (\mathcal{T}_s \eta)[x_{\min}, x_{\max}]$ at the QSP tail
parameter $\varepsilon_u = 1 / (2 m)$ (`\label{sec:quantile}`, line 717). -/
theorem dbo_measureReal_Icc_qsp_ge {m : ℕ} (hm : 1 ≤ m) (η : S → ProbabilityMeasure ℝ) (s : S) :
    1 - 1 / (m : ℝ) ≤
      (mdp.dbo η s : Measure ℝ).real
        (Set.Icc (mdp.adpXmin η (1 / (2 * (m : ℝ))) s)
          (mdp.adpXmax η (1 / (2 * (m : ℝ))) s)) := by
  have hε := qspEps_mem_Ioc hm
  have hge := mdp.dbo_measureReal_Icc_adpXmin_adpXmax_ge η hε.1 hε.2 s
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [show 1 - 2 * (1 / (2 * (m : ℝ))) = 1 - 1 / (m : ℝ) by field_simp [hm_ne]] at hge

private lemma qspRawKnots_pairwise {m : ℕ} (hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ)
    (s : S) :
    (mdp.qspRawKnots m hm m' η s).Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ a.2 ≤ b.2) := by
  unfold qspRawKnots; rw [List.pairwise_ofFn]; intro i j hij
  have hε := qspEps_mem_Ioc hm
  set εu : ℝ := 1 / (2 * (m : ℝ))
  set xmin := mdp.adpXmin η εu s; set xmax := mdp.adpXmax η εu s
  have hle : xmin ≤ xmax := mdp.adpXmin_le_adpXmax η hε.1 hε.2 s
  let z : Fin (m' + 2) → ℝ := fun l ↦ xmin + (xmax - xmin) * ((l.1 : ℝ) / ((m' : ℝ) + 1))
  have hz_le : z i ≤ z j := by
    dsimp [z]
    linarith [mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij.le) (by positivity : (0 : ℝ) ≤ m' + 1))
      (sub_nonneg.mpr hle)]
  refine ⟨?_, hz_le⟩; dsimp only
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact cdf_nonneg _ _
  · omega
  · omega
  · have := i.2; omega
  · omega
  · exact cdf_le_one _ _
  · exact monotone_cdf _ hz_le

/-- Deduplicated QSP quantile-spline $L : \mathbb{R} \to \mathbb{R}$ (`\label{def:quantile-adap}`,
Step 4 and Footnote 8). -/
def qspSpline (m : ℕ) (hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ) (s : S) : ℝ → ℝ :=
  evalLinearSpline (dedupKnots (mdp.qspRawKnots m hm m' η s))

lemma qspSpline_def (m : ℕ) (hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ) (s : S) :
    mdp.qspSpline m hm m' η s = evalLinearSpline (dedupKnots (mdp.qspRawKnots m hm m' η s)) := by
  unfold qspSpline; rfl

/-- `mdp.qspSpline` is monotone on `ℝ` (`\label{def:quantile-adap}`). -/
theorem monotone_qspSpline {m : ℕ} (hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ) (s : S) :
    Monotone (mdp.qspSpline m hm m' η s) := by
  rw [qspSpline_def]
  exact monotone_evalLinearSpline (dedupKnots_pairwise (mdp.qspRawKnots_pairwise hm m' η s))

/-- For every `u : ℝ` (and in particular every $u \in [0, 1]$), `mdp.qspSpline` takes values in
$[x_{\min}, x_{\max}]$ (`\label{def:quantile-adap}`). -/
theorem qspSpline_mem_Icc {m : ℕ} (hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ) (s : S)
    (u : ℝ) :
    mdp.qspSpline m hm m' η s u ∈
      Set.Icc (mdp.adpXmin η (1 / (2 * (m : ℝ))) s) (mdp.adpXmax η (1 / (2 * (m : ℝ))) s) := by
  rw [qspSpline_def]
  have hne_raw : mdp.qspRawKnots m hm m' η s ≠ [] := by unfold qspRawKnots; simp
  obtain ⟨hd, tl, hcons⟩ := List.exists_cons_of_ne_nil hne_raw
  refine evalLinearSpline_mem_Icc (hcons ▸ dedupKnots_cons_nonempty hd tl)
    (dedupKnots_pairwise (mdp.qspRawKnots_pairwise hm m' η s)) (fun p hp ↦ ?_) u
  have hp_raw := (dedupKnots_sublist _).subset hp
  unfold qspRawKnots at hp_raw; rw [List.mem_ofFn] at hp_raw; obtain ⟨l, rfl⟩ := hp_raw
  have hε := qspEps_mem_Ioc hm
  have hle := mdp.adpXmin_le_adpXmax η hε.1 hε.2 s
  have hl1 : (l.1 : ℝ) / ((m' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (by have := l.2; omega : l.1 ≤ m' + 1)
  dsimp only
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hle) (by positivity)),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hle) hl1]⟩

/-- Quantile-Spline Parameter Algorithm grid $A(\eta, s, k) \in \Xi_m$
(`\label{def:quantile-adap}`). -/
def qspGrid (m : ℕ) (hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ) (s : S) : GridParam m where
  hm := hm
  x i := if 2 ≤ m then mdp.qspSpline m hm m' η s ((i.1 : ℝ) / ((m : ℝ) - 1))
    else mdp.qspSpline m hm m' η s 0
  y i := mdp.qspSpline m hm m' η s ((2 * (i.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1)))
  x_le_y i := by
    have hm2 : 2 ≤ m := by have := i.2; omega
    have hm1 := sub_one_pos_of_two_le hm2; simp only [hm2, ↓reduceIte]
    exact mdp.monotone_qspSpline hm m' η s (by rw [div_le_div_iff₀ hm1 (by positivity)]; linarith)
  y_le_x i := by
    have hm2 : 2 ≤ m := by have := i.2; omega
    have hm1 := sub_one_pos_of_two_le hm2; simp only [hm2, ↓reduceIte]
    exact mdp.monotone_qspSpline hm m' η s
      (by rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) hm1]; linarith)

lemma qspGrid_x_of_two_le {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) (m' : ℕ)
    (η : S → ProbabilityMeasure ℝ) (s : S) (i : Fin m) :
    (mdp.qspGrid m hm m' η s).x i = mdp.qspSpline m hm m' η s ((i.1 : ℝ) / ((m : ℝ) - 1)) := by
  unfold qspGrid; simp [hm2]

lemma qspGrid_y_apply {m : ℕ} (hm : 1 ≤ m) (m' : ℕ) (η : S → ProbabilityMeasure ℝ) (s : S)
    (i : Fin (m - 1)) :
    (mdp.qspGrid m hm m' η s).y i =
      mdp.qspSpline m hm m' η s ((2 * (i.1 : ℝ) + 1) / (2 * ((m : ℝ) - 1))) := by
  unfold qspGrid; rfl

/-- Iterative approximation sequence $\eta^{(n)}$ produced by QSP (`\label{def:quantile-adap}`). -/
def qspIter (M : ℕ → ℕ) (hM : ∀ k, 1 ≤ k → 1 ≤ M k) (M' : ℕ → ℕ) (η0 : S → ProbabilityMeasure ℝ) :
    ℕ → S → ProbabilityMeasure ℝ
  | 0 => η0
  | n + 1 => fun s ↦ quantProj (mdp.dbo (qspIter M hM M' η0 n) s)
      (mdp.qspGrid (M (n + 1)) (hM (n + 1) (by omega)) (M' (n + 1)) (qspIter M hM M' η0 n) s)

/-- Recommended QSP grid-size schedule $M(k) = \lceil (1 / \theta)^k \rceil$ (`\label{eq:choice2}`).
-/
def qspRecommendedM (k : ℕ) : ℕ := mdp.adpRecommendedM k

/-- Recommended QSP spline-evaluation schedule $M'(k) = \lceil \frac{1}{4} (1 / \theta)^k \rceil$
(`\label{eq:choice2}`). -/
def qspRecommendedM' (k : ℕ) : ℕ := ⌈(1 / 4 : ℝ) * (1 / mdp.adpTheta) ^ k⌉₊

end QSP

end DistributionalMDP

/-! ### 5. Analytical Three-State Cyclic Gaussian and Cauchy MDPs (`\label{sec:simulation}`) -/

/-- Deterministic circular successor $0 \mapsto 1 \mapsto 2 \mapsto 0$ on `Fin 3`
(`\label{sec:simulation}`). -/
def cyclicNext (s : Fin 3) : Fin 3 := ⟨(s.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩

@[simp] lemma cyclicNext_zero : cyclicNext 0 = 1 := by unfold cyclicNext; rfl
@[simp] lemma cyclicNext_one : cyclicNext 1 = 2 := by unfold cyclicNext; rfl
@[simp] lemma cyclicNext_two : cyclicNext 2 = 0 := by unfold cyclicNext; rfl

lemma cyclicNext_three (s : Fin 3) : cyclicNext (cyclicNext (cyclicNext s)) = s := by
  fin_cases s <;> simp

/-- Three-state (`Fin 3`), single-action (`Unit`) deterministic circular MDP ($0 \to 1 \to 2 \to 0$)
with discount factor $\gamma \in (0, 1)$, active cycle reward distributions `R`, and $\delta_0$ on
all off-cycle transitions (`\label{sec:simulation}`). -/
def cyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (R : Fin 3 → ProbabilityMeasure ℝ) :
    DistributionalMDP (Fin 3) Unit where
  p s _ := PMF.pure (cyclicNext s)
  π _ := PMF.pure ()
  γ := γ
  γ_pos := hγ0
  γ_lt_one := hγ1
  r s _ s' := if s' = cyclicNext s then R s else diracProb 0

/-- On `cyclicMDP`, the Bellman update at state `s` simplifies to the convolution
$R_s * (\gamma^\# \eta_{\mathrm{cyclicNext}(s)})$. -/
theorem dbo_cyclicMDP_apply (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (R : Fin 3 → ProbabilityMeasure ℝ)
    (η : Fin 3 → ProbabilityMeasure ℝ) (s : Fin 3) :
    (cyclicMDP γ hγ0 hγ1 R).dbo η s = convProb (R s) (scaleProb γ (η (cyclicNext s))) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [DistributionalMDP.dbo_apply_measure, coe_convProb, coe_scaleProb]
  simp only [Fintype.univ_punit, Finset.sum_singleton]
  have hw : ∀ s' : Fin 3, (cyclicMDP γ hγ0 hγ1 R).transitionEWeight s () s' =
      if s' = cyclicNext s then 1 else 0 := fun s' ↦ by
    rw [DistributionalMDP.transitionEWeight_def]; simp [cyclicMDP, PMF.pure_apply]
  simp_rw [hw]; rw [Finset.sum_eq_single (cyclicNext s)]
  · simp [cyclicMDP]
  · intro s' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `gaussianReal μ v` packaged as a `ProbabilityMeasure ℝ`. -/
def gaussianProb (μ : ℝ) (v : ℝ≥0) : ProbabilityMeasure ℝ := ⟨gaussianReal μ v, inferInstance⟩

@[simp] lemma coe_gaussianProb (μ : ℝ) (v : ℝ≥0) :
    (gaussianProb μ v : Measure ℝ) = gaussianReal μ v := by unfold gaussianProb; rfl

/-- Version (i) of the controlled experiment (`\label{sec:simulation}`, line 744): three-state
cyclic MDP with Gaussian cycle rewards $\mathrm{N}(\mu_i, v_i)$. -/
def gaussianCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ) (v : Fin 3 → ℝ≥0) :
    DistributionalMDP (Fin 3) Unit := cyclicMDP γ hγ0 hγ1 (fun s ↦ gaussianProb (μ s) (v s))

/-- Every Gaussian cyclic MDP has finite exponential moments (for $\lambda = 1$), hence finite
polynomial moments of all orders $\alpha > 0$ (`\label{sec:simulation}`). -/
theorem hasPolyMoment_gaussianCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ)
    (v : Fin 3 → ℝ≥0) {α : ℝ} (hα : 0 < α) :
    (gaussianCyclicMDP γ hγ0 hγ1 μ v).HasPolyMoment α := by
  have hexp : (gaussianCyclicMDP γ hγ0 hγ1 μ v).HasExpMoment 1 := by
    rw [DistributionalMDP.hasExpMoment_def]; intro s _ s'
    have hgauss : ∃ m₀ : ℝ, ∃ v₀ : ℝ≥0,
        ((gaussianCyclicMDP γ hγ0 hγ1 μ v).r s () s' : Measure ℝ) = gaussianReal m₀ v₀ := by
      dsimp [gaussianCyclicMDP, cyclicMDP]; split_ifs
      · exact ⟨μ s, v s, coe_gaussianProb _ _⟩
      · exact ⟨0, 0, (coe_diracProb 0).trans (gaussianReal_zero_var 0).symm⟩
    obtain ⟨m₀, v₀, heq⟩ := hgauss; rw [heq]
    refine ((ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := m₀) (v := v₀) 1).add
      (ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := m₀) (v := v₀) (-1))).mono'
        (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-1 : ℝ) * x)]
    · rw [abs_of_neg hx, show (1 : ℝ) * (-x) = (-1 : ℝ) * x by ring]
      linarith [Real.exp_pos ((1 : ℝ) * x)]
  exact (gaussianCyclicMDP γ hγ0 hγ1 μ v).hasPolyMoment_of_hasExpMoment zero_lt_one hα hexp

theorem hasLogMoment_gaussianCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ)
    (v : Fin 3 → ℝ≥0) : (gaussianCyclicMDP γ hγ0 hγ1 μ v).HasLogMoment :=
  (gaussianCyclicMDP γ hγ0 hγ1 μ v).hasLogMoment_of_hasPolyMoment zero_lt_one
    (hasPolyMoment_gaussianCyclicMDP γ hγ0 hγ1 μ v zero_lt_one)

/-- Discounted cycle mean $(\mu_s + \gamma \mu_{s+1} + \gamma^2 \mu_{s+2}) / (1 - \gamma^3)$. -/
def cyclicReturnMean (γ : ℝ) (μ : Fin 3 → ℝ) (s : Fin 3) : ℝ :=
  (μ s + γ * μ (cyclicNext s) + γ ^ 2 * μ (cyclicNext (cyclicNext s))) / (1 - γ ^ 3)

/-- Discounted cycle variance $(v_s + \gamma^2 v_{s+1} + \gamma^4 v_{s+2}) / (1 - \gamma^6)$. -/
def cyclicReturnVar (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (v : Fin 3 → ℝ≥0) (s : Fin 3) : ℝ≥0 :=
  ⟨((v s : ℝ) + γ ^ 2 * (v (cyclicNext s) : ℝ) +
      γ ^ 4 * (v (cyclicNext (cyclicNext s)) : ℝ)) / (1 - γ ^ 6), by
    have := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by decide : 6 ≠ 0)); positivity⟩

@[simp] lemma coe_cyclicReturnVar (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (v : Fin 3 → ℝ≥0)
    (s : Fin 3) : (cyclicReturnVar γ hγ0 hγ1 v s : ℝ) =
      ((v s : ℝ) + γ ^ 2 * (v (cyclicNext s) : ℝ) +
        γ ^ 4 * (v (cyclicNext (cyclicNext s)) : ℝ)) / (1 - γ ^ 6) := by
  unfold cyclicReturnVar; rfl

/-- Exact analytical return distributions of the Gaussian three-state cyclic MDP
(`\label{sec:simulation}`, line 744). -/
theorem returnDist_gaussianCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ)
    (v : Fin 3 → ℝ≥0) (s : Fin 3) : (gaussianCyclicMDP γ hγ0 hγ1 μ v).returnDist s =
      gaussianProb (cyclicReturnMean γ μ s) (cyclicReturnVar γ hγ0 hγ1 v s) := by
  let ηstar : Fin 3 → ProbabilityMeasure ℝ :=
    fun q ↦ gaussianProb (cyclicReturnMean γ μ q) (cyclicReturnVar γ hγ0 hγ1 v q)
  suffices hfix : (gaussianCyclicMDP γ hγ0 hγ1 μ v).dbo ηstar = ηstar by
    exact congrFun (((gaussianCyclicMDP γ hγ0 hγ1 μ v).eq_returnDist_of_dbo_eq
      (hasLogMoment_gaussianCyclicMDP γ hγ0 hγ1 μ v)).mp hfix).symm s
  ext q : 1; apply ProbabilityMeasure.toMeasure_injective
  rw [gaussianCyclicMDP, dbo_cyclicMDP_apply, coe_convProb, coe_scaleProb]
  simp only [ηstar, coe_gaussianProb, ProbabilityTheory.gaussianReal_map_const_mul,
    ProbabilityTheory.gaussianReal_conv_gaussianReal, ProbabilityTheory.gaussianReal_ext_iff]
  have h1γ3 : 1 - γ ^ 3 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by decide)).ne'
  have h1γ6 : 1 - γ ^ 6 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by decide)).ne'
  refine ⟨by unfold cyclicReturnMean; rw [cyclicNext_three q]; field_simp [h1γ3]; ring, ?_⟩
  ext; simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, coe_cyclicReturnVar]
  rw [cyclicNext_three q]; field_simp [h1γ6]; ring

/-- `cauchyMeasure μ s` packaged as a `ProbabilityMeasure ℝ`. -/
def cauchyProb (μ : ℝ) (s : ℝ≥0) : ProbabilityMeasure ℝ := ⟨cauchyMeasure μ s, inferInstance⟩

@[simp] lemma coe_cauchyProb (μ : ℝ) (s : ℝ≥0) :
    (cauchyProb μ s : Measure ℝ) = cauchyMeasure μ s := by unfold cauchyProb; rfl

/-- Version (ii) of the controlled experiment (`\label{sec:simulation}`, line 745): three-state
cyclic MDP with Cauchy cycle rewards $\mathrm{Cauchy}(\mu_i, s_i)$. -/
def cauchyCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ) (scale : Fin 3 → ℝ≥0) :
    DistributionalMDP (Fin 3) Unit := cyclicMDP γ hγ0 hγ1 (fun s ↦ cauchyProb (μ s) (scale s))

private lemma hasFiniteMoment_cauchyMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x₀ : ℝ)
    (s : ℝ≥0) : TauCeti.HasFiniteMoment (ENNReal.ofReal α) (cauchyMeasure x₀ s) := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs_pos
  · rw [cauchyMeasure_zero_scale]; exact TauCeti.hasFiniteMoment_dirac _ _
  · have hp0 : ENNReal.ofReal α ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hα0
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 ENNReal.ofReal_ne_top x₀,
      ENNReal.toReal_ofReal hα0.le]
    have hmap_add : cauchyMeasure x₀ s = (cauchyMeasure 0 s).map (· + x₀) := by
      have h := (TauCeti.Probability.cauchyMeasure_map_add_const 0 x₀ s).symm; rwa [zero_add] at h
    rw [hmap_add, lintegral_map (by fun_prop) (by fun_prop)]
    have hed : (∫⁻ x : ℝ, edist x₀ (x + x₀) ^ α ∂cauchyMeasure 0 s) =
        ∫⁻ x : ℝ, edist (0 : ℝ) x ^ α ∂cauchyMeasure 0 s :=
      lintegral_congr fun x ↦ by simp [edist_dist, dist_eq_norm]
    rw [hed, ← ENNReal.toReal_ofReal hα0.le,
      ← TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 ENNReal.ofReal_ne_top (0 : ℝ),
      hasFiniteMoment_iff_integrable_rpow hα0]
    have hs_real : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hint_half : Integrable (fun u : ℝ ↦ u ^ α) (TauCeti.Probability.halfCauchyMeasure s) :=
      (TauCeti.Probability.integrable_rpow_halfStudentTMeasure_iff zero_lt_one hs_real α).mpr
        ⟨by linarith, hα1⟩
    rwa [← TauCeti.Probability.cauchyMeasure_map_abs hs_pos,
      integrable_map_measure (by fun_prop) (by fun_prop)] at hint_half

private lemma not_hasFiniteMoment_one_cauchyMeasure (x₀ : ℝ) {s : ℝ≥0} (hs : 0 < s) :
    ¬ TauCeti.HasFiniteMoment (ENNReal.ofReal 1) (cauchyMeasure x₀ s) := by
  rw [hasFiniteMoment_iff_integrable_rpow zero_lt_one]; intro hint
  simp only [Real.rpow_one] at hint
  exact TauCeti.Probability.not_integrable_id_cauchyMeasure x₀ hs.ne'
    ((integrable_norm_iff measurable_id.aestronglyMeasurable).mp
      (by simpa [Real.norm_eq_abs] using hint))

/-- The Cauchy cyclic MDP satisfies `(A1.P\alpha)` for every $\alpha \in (0, 1)$
(`\label{sec:simulation}`). -/
theorem hasPolyMoment_cauchyCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ)
    (scale : Fin 3 → ℝ≥0) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (cauchyCyclicMDP γ hγ0 hγ1 μ scale).HasPolyMoment α := by
  rw [DistributionalMDP.hasPolyMoment_def]; intro s _ s'
  dsimp [cauchyCyclicMDP, cyclicMDP]; split_ifs
  · rw [coe_cauchyProb]; exact hasFiniteMoment_cauchyMeasure hα0 hα1 (μ s) (scale s)
  · rw [coe_diracProb]; exact TauCeti.hasFiniteMoment_dirac _ _

theorem hasLogMoment_cauchyCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ)
    (scale : Fin 3 → ℝ≥0) : (cauchyCyclicMDP γ hγ0 hγ1 μ scale).HasLogMoment :=
  (cauchyCyclicMDP γ hγ0 hγ1 μ scale).hasLogMoment_of_hasPolyMoment (by norm_num : (0 : ℝ) < 1 / 2)
    (hasPolyMoment_cauchyCyclicMDP γ hγ0 hγ1 μ scale (by norm_num) (by norm_num))

/-- When at least one active Cauchy reward has positive scale, the Cauchy cyclic MDP fails
`(A1.P1)` (`\label{sec:simulation}`, `\label{fig:sim-cauchy}`). -/
theorem not_hasPolyMoment_one_cauchyCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ)
    {scale : Fin 3 → ℝ≥0} {s : Fin 3} (hs : 0 < scale s) :
    ¬ (cauchyCyclicMDP γ hγ0 hγ1 μ scale).HasPolyMoment 1 := by
  rw [DistributionalMDP.hasPolyMoment_def]; intro h
  have h1 := h s () (cyclicNext s)
  simp only [cauchyCyclicMDP, cyclicMDP, ↓reduceIte, coe_cauchyProb] at h1
  exact not_hasFiniteMoment_one_cauchyMeasure (μ s) hs h1

/-- Discounted Cauchy cycle scale $(s_i + \gamma s_{i+1} + \gamma^2 s_{i+2}) / (1 - \gamma^3)$. -/
def cyclicReturnScale (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (scale : Fin 3 → ℝ≥0) (s : Fin 3) :
    ℝ≥0 :=
  ⟨((scale s : ℝ) + γ * (scale (cyclicNext s) : ℝ) +
      γ ^ 2 * (scale (cyclicNext (cyclicNext s)) : ℝ)) / (1 - γ ^ 3), by
    have := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by decide : 3 ≠ 0)); positivity⟩

@[simp] lemma coe_cyclicReturnScale (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (scale : Fin 3 → ℝ≥0)
    (s : Fin 3) : (cyclicReturnScale γ hγ0 hγ1 scale s : ℝ) =
      ((scale s : ℝ) + γ * (scale (cyclicNext s) : ℝ) +
        γ ^ 2 * (scale (cyclicNext (cyclicNext s)) : ℝ)) / (1 - γ ^ 3) := by
  unfold cyclicReturnScale; rfl

lemma cyclicReturnScale_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {scale : Fin 3 → ℝ≥0}
    (hscale : ∀ i, 0 < scale i) (s : Fin 3) : 0 < cyclicReturnScale γ hγ0 hγ1 scale s := by
  change (0 : ℝ) < (cyclicReturnScale γ hγ0 hγ1 scale s : ℝ); rw [coe_cyclicReturnScale]
  have hden : 0 < 1 - γ ^ 3 := sub_pos.mpr (pow_lt_one₀ hγ0.le hγ1 (by decide))
  have hs0 : (0 : ℝ) < (scale s : ℝ) := by exact_mod_cast hscale s
  exact div_pos (by positivity) hden

/-- Exact analytical return distributions of the Cauchy three-state cyclic MDP
(`\label{sec:simulation}`, line 745). -/
theorem returnDist_cauchyCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (μ : Fin 3 → ℝ)
    (scale : Fin 3 → ℝ≥0) (s : Fin 3) : (cauchyCyclicMDP γ hγ0 hγ1 μ scale).returnDist s =
      cauchyProb (cyclicReturnMean γ μ s) (cyclicReturnScale γ hγ0 hγ1 scale s) := by
  let ηstar : Fin 3 → ProbabilityMeasure ℝ :=
    fun q ↦ cauchyProb (cyclicReturnMean γ μ q) (cyclicReturnScale γ hγ0 hγ1 scale q)
  suffices hfix : (cauchyCyclicMDP γ hγ0 hγ1 μ scale).dbo ηstar = ηstar by
    exact congrFun (((cauchyCyclicMDP γ hγ0 hγ1 μ scale).eq_returnDist_of_dbo_eq
      (hasLogMoment_cauchyCyclicMDP γ hγ0 hγ1 μ scale)).mp hfix).symm s
  ext q : 1; apply ProbabilityMeasure.toMeasure_injective
  rw [cauchyCyclicMDP, dbo_cyclicMDP_apply, coe_convProb, coe_scaleProb]; dsimp only [ηstar]
  have hfn : (fun y : ℝ ↦ γ * y) = (fun y : ℝ ↦ (0 : ℝ) + γ * y) := by ext y; ring
  rw [coe_cauchyProb, coe_cauchyProb, hfn, TauCeti.Probability.cauchyMeasure_map_affine,
    TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure]
  have h1γ3 : 1 - γ ^ 3 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hγ0.le hγ1 (by decide)).ne'
  have hloc : μ q + (0 + γ * cyclicReturnMean γ μ (cyclicNext q)) = cyclicReturnMean γ μ q := by
    unfold cyclicReturnMean; rw [cyclicNext_three q]; field_simp [h1γ3]; ring
  have hsc : scale q + ‖γ‖₊ * cyclicReturnScale γ hγ0 hγ1 scale (cyclicNext q) =
      cyclicReturnScale γ hγ0 hγ1 scale q := by
    ext; rw [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hγ0,
      coe_cyclicReturnScale, coe_cyclicReturnScale, cyclicNext_three q]; field_simp [h1γ3]; ring
  rw [hloc, hsc, coe_cauchyProb]

/-- For positive Cauchy reward scales, the return distribution at every state does not lie in
$\mathscr{P}_{w_1}(\mathbb{R})$ (`\label{fig:sim-cauchy}`). -/
theorem not_inMetricSpace_wOT_one_returnDist_cauchyCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (μ : Fin 3 → ℝ) {scale : Fin 3 → ℝ≥0} (hscale : ∀ i, 0 < scale i) (s : Fin 3) :
    ¬ inMetricSpace (wOT 1) ((cauchyCyclicMDP γ hγ0 hγ1 μ scale).returnDist s) := by
  rw [inMetricSpace_wOT_iff zero_lt_one, returnDist_cauchyCyclicMDP, coe_cauchyProb]
  exact not_hasFiniteMoment_one_cauchyMeasure _ (cyclicReturnScale_pos hγ0 hγ1 hscale s)

/-- Every return distribution of the Cauchy cyclic MDP has finite $(1/2)$-th moment and therefore
lies in the Birnbaum–Orlicz space $\mathscr{P}_{\ell_2}(\mathbb{R})$ (`\label{fig:sim-cauchy}`). -/
theorem inMetricSpace_lBeta_two_returnDist_cauchyCyclicMDP (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (μ : Fin 3 → ℝ) (scale : Fin 3 → ℝ≥0) (s : Fin 3) :
    inMetricSpace (lBeta 2) ((cauchyCyclicMDP γ hγ0 hγ1 μ scale).returnDist s) := by
  refine inMetricSpace_lBeta_of_hasFiniteMoment (by norm_num : (1 : ℝ) ≤ 2) ?_
  rw [returnDist_cauchyCyclicMDP, coe_cauchyProb]
  exact hasFiniteMoment_cauchyMeasure (by norm_num) (by norm_num) _ _

/-- For positive Cauchy reward scales and any finitely supported quantization projection $\nu$,
$w_1(\nu, \eta^*_s) = \infty$ while $\ell_2(\nu, \eta^*_s) < \infty$ (`\label{fig:sim-cauchy}`). -/
theorem wOT_one_eq_top_and_lBeta_two_lt_top_cauchyCyclicMDP {m : ℕ} (γ : ℝ) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (μ : Fin 3 → ℝ) {scale : Fin 3 → ℝ≥0} (hscale : ∀ i, 0 < scale i)
    (ρ : ProbabilityMeasure ℝ) (ξ : GridParam m) (s : Fin 3) :
    wOT 1 (quantProj ρ ξ) ((cauchyCyclicMDP γ hγ0 hγ1 μ scale).returnDist s) = ∞ ∧
      lBeta 2 (quantProj ρ ξ) ((cauchyCyclicMDP γ hγ0 hγ1 μ scale).returnDist s) < ∞ := by
  let ν := quantProj ρ ξ; have hν_supp := ae_quantProj_mem_Icc ρ ξ
  have hbdd := Metric.isBounded_Icc (ξ.center - ξ.halfWidth) (ξ.center + ξ.halfWidth)
  have hν_w1 : wOT 1 ν (diracProb 0) ≠ ∞ := (inMetricSpace_iff _ _).mp
    ((inMetricSpace_wOT_iff zero_lt_one ν).mpr
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) hbdd hν_supp))
  have hν_l2 : lBeta 2 ν (diracProb 0) ≠ ∞ := (inMetricSpace_iff _ _).mp
    (inMetricSpace_lBeta_of_hasFiniteMoment (by norm_num)
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) hbdd hν_supp))
  constructor
  · by_contra hne
    have hret : inMetricSpace (wOT 1) ((cauchyCyclicMDP γ hγ0 hγ1 μ scale).returnDist s) := by
      rw [inMetricSpace_iff]
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨?_, hν_w1⟩)
        (wOT_triangle zero_lt_one _ ν (diracProb 0)); rwa [wOT_symm]
    exact not_inMetricSpace_wOT_one_returnDist_cauchyCyclicMDP γ hγ0 hγ1 μ hscale s hret
  · have hret_l2 : lBeta 2 ((cauchyCyclicMDP γ hγ0 hγ1 μ scale).returnDist s) (diracProb 0) ≠ ∞ :=
      (inMetricSpace_iff _ _).mp
        (inMetricSpace_lBeta_two_returnDist_cauchyCyclicMDP γ hγ0 hγ1 μ scale s)
    refine lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hν_l2, ?_⟩)
      (lBeta_triangle zero_lt_two ν (diracProb 0) _)); rwa [lBeta_symm]

end Papers.arxiv_2407_14175
