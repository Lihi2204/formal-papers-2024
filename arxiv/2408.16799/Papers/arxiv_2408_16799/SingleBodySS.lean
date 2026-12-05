module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Takashi Takahashi, "Replica Analysis for Ensemble Techniques in Variable Selection",
arXiv:2408.16799 (v1), https://arxiv.org/abs/2408.16799 (published in J. Phys. Soc. Jpn. 94,
031011 (2025), DOI: 10.7566/JPSJ.94.031011). Original paper copyright (c) 2024 Takashi Takahashi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2408_16799.Setup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Effective Single-Body Estimator, Selection Rates, and Poisson Moments for Stability Selection

Formalizes Section 4.1 (`main.tex`, `arXiv:2408.16799v1`,
lines 407–509) of Takashi Takahashi, *Replica Analysis for Ensemble Techniques in Variable
Selection*: the single-body $\ell_1$-regularized cost and soft-thresholding estimator for stability
selection (SS), regularity and piecewise derivatives, two-tail Gaussian selection probabilities,
asymptotic TPR, FPR, and FDR ($\mathrm{FPR}_{\mathrm{SS}} \le \mathrm{TPR}_{\mathrm{SS}}$,
$\mathrm{FDR}_{\mathrm{SS}} \le 1 - \rho$), and Poisson resampling moments $f_1, f_2$.

## Main declarations

- **Single-body estimator**: `singleBodyCost`, `singleBodyCost_def`, `singleBodyEstimator`,
  `singleBodyEstimator_def`, `singleBodyEstimator_eq_softThreshold_div`,
  `singleBodyEstimator_zero_lam`, `singleBodyEstimator_neg`, `abs_singleBodyEstimator_le`,
  `abs_singleBodyEstimator_sub_le`, `isMinOn_singleBodyCost_iff`,
  `singleBodyEstimator_ne_zero_iff`, `hasDerivAt_singleBodyEstimator_zero_lam`,
  `hasDerivAt_singleBodyEstimator_of_gt`, `hasDerivAt_singleBodyEstimator_of_lt`,
  `continuous_singleBodyEstimator`, `ssLocalField`, `ssLocalField_def`, `continuous_ssLocalField`,
  `ssEffectiveEstimator`, `ssEffectiveEstimator_def`, `continuous_ssEffectiveEstimator`,
  `measurable_ssEffectiveEstimator`.
- **Selection probability and asymptotic rates**: `ssSelectionProb`, `ssSelectionProb_def`,
  `ssSelectionProb_eq_selectionProb`, `ssSelectionProb_nonneg`, `ssSelectionProb_le_one`,
  `ssSelectionProb_mem_Icc`, `ssSelectionProb_eq_gaussianQ_add`, `ssSelectionProb_mem_Ioo`,
  `ssSelectionProb_neg_arg`, `ssSelectionProb_even_mu`, `ssSelectionProb_strictMono_abs_mu`,
  `ssSelectionProb_mono_abs_mu`, `ssSelectionProb_ge_zero_mu`,
  `stronglyMeasurable_ssSelectionProb`, `ssTPR`, `ssTPR_def`, `ssFPR`, `ssFPR_def`, `ssFDR`,
  `ssFDR_def`, `integral_indicator_ssSelectionProb_gaussBernoulli`, `ssFDR_eq_div`,
  `ssTPR_nonneg`, `ssTPR_le_one`, `ssFPR_nonneg`, `ssFPR_le_one`, `ssFDR_nonneg`, `ssFDR_le_one`,
  `ssTPR_anti_threshold`, `ssFPR_anti_threshold`, `ssFPR_le_ssTPR`, `ssFDR_le_one_sub_rho`.
- **Poisson bootstrap resampling moments**: `ssPoissonF1`, `ssPoissonF1_def`, `ssPoissonF2`,
  `ssPoissonF2_def`, `ssPoissonF1_nonneg`, `ssPoissonF2_nonneg`,
  `sq_ssPoissonF1_le_ssPoissonF2`, `sq_ssPoissonF1_lt_ssPoissonF2`, `ssPoissonF1_pos`,
  `ssPoissonF2_pos`, `ssPoissonF1_zero`, `ssPoissonF2_zero`, `ssPoissonF1_le_one_div`,
  `mul_ssPoissonF2_lt_ssPoissonF1`, `antitoneOn_ssPoissonF1`, `antitoneOn_ssPoissonF2`,
  `continuousOn_ssPoissonF1`, `continuousOn_ssPoissonF2`, `continuousOn_mul_ssPoissonF1`,
  `tendsto_mul_ssPoissonF1_atTop`, `quarter_lt_ssPoissonF1_one_one`.

## Source correspondence

Source: `main.tex` (`arXiv:2408.16799v1`, Section 4.1,
lines 407–509):
- `\label{eq: effective single body description of SS}` (lines 409–418): `singleBodyCost`,
  `singleBodyEstimator`, `singleBodyEstimator_eq_softThreshold_div`, `isMinOn_singleBodyCost_iff`,
  `singleBodyEstimator_ne_zero_iff`, `hasDerivAt_singleBodyEstimator_zero_lam`,
  `hasDerivAt_singleBodyEstimator_of_gt`, `hasDerivAt_singleBodyEstimator_of_lt`,
  `continuous_singleBodyEstimator`, `ssLocalField`, `continuous_ssLocalField`,
  `ssEffectiveEstimator`, `continuous_ssEffectiveEstimator`, `measurable_ssEffectiveEstimator`.
- `\label{eq: selection probability SS}`, `\label{eq: FDR SS}`
  (lines 477–497): `ssSelectionProb`, `ssSelectionProb_eq_selectionProb`,
  `ssSelectionProb_eq_gaussianQ_add`, `ssSelectionProb_mem_Ioo`, `ssSelectionProb_neg_arg`,
  `ssSelectionProb_even_mu`, `ssSelectionProb_strictMono_abs_mu`, `ssSelectionProb_mono_abs_mu`,
  `ssSelectionProb_ge_zero_mu`, `stronglyMeasurable_ssSelectionProb`, `ssTPR`, `ssFPR`, `ssFDR`,
  `integral_indicator_ssSelectionProb_gaussBernoulli`, `ssFDR_eq_div`, `ssFPR_le_ssTPR`,
  `ssFDR_le_one_sub_rho`.
- `\label{eq: self-consistent ss f}` (lines 500–508): `ssPoissonF1`, `ssPoissonF2`,
  `sq_ssPoissonF1_le_ssPoissonF2`, `sq_ssPoissonF1_lt_ssPoissonF2`, `ssPoissonF1_pos`,
  `ssPoissonF2_pos`, `ssPoissonF1_zero`, `ssPoissonF2_zero`, `ssPoissonF1_le_one_div`,
  `mul_ssPoissonF2_lt_ssPoissonF1`, `antitoneOn_ssPoissonF1`, `antitoneOn_ssPoissonF2`,
  `continuousOn_ssPoissonF1`, `continuousOn_ssPoissonF2`, `continuousOn_mul_ssPoissonF1`,
  `tendsto_mul_ssPoissonF1_atTop`, `quarter_lt_ssPoissonF1_one_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_16799

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Effective Single-Body Cost, Estimator, and Local Field -/

section SingleBody

/-- Single-body effective cost $\frac{1}{2}\widehat{Q} w^2 - h w + \lambda |w|$. -/
noncomputable def singleBodyCost (qHat h lam w : ℝ) : ℝ := (qHat / 2) * w ^ 2 - h * w + lam * |w|
/-- Defining formula for `Papers.arxiv_2408_16799.singleBodyCost`. -/
lemma singleBodyCost_def (qHat h lam w : ℝ) :
    singleBodyCost qHat h lam w = (qHat / 2) * w ^ 2 - h * w + lam * |w| := rfl

/-- Closed-form single-body soft-thresholding estimator $\widehat{Q}^{-1} S_\lambda(h)$. -/
noncomputable def singleBodyEstimator (qHat h lam : ℝ) : ℝ := (1 / qHat) * Real.softThreshold lam h
/-- Defining formula for `Papers.arxiv_2408_16799.singleBodyEstimator`. -/
lemma singleBodyEstimator_def (qHat h lam : ℝ) :
    singleBodyEstimator qHat h lam = (1 / qHat) * Real.softThreshold lam h := rfl

/-- Rescaled soft-thresholding identity for $\widehat{Q} > 0$. -/
theorem singleBodyEstimator_eq_softThreshold_div {qHat : ℝ} (hq : 0 < qHat) (h lam : ℝ) :
    singleBodyEstimator qHat h lam = Real.softThreshold (lam / qHat) (h / qHat) := by
  have hq_nn : 0 ≤ 1 / qHat := div_nonneg zero_le_one hq.le
  rw [singleBodyEstimator_def, Real.softThreshold_def, Real.softThreshold_def, mul_sub,
    mul_comm (1 / qHat), mul_comm (1 / qHat), max_mul_of_nonneg _ _ hq_nn,
    max_mul_of_nonneg _ _ hq_nn, zero_mul]
  congr 2 <;> ring

/-- At zero regularization $\lambda = 0$, `singleBodyEstimator` equals $h / \widehat{Q}$. -/
@[simp, grind =]
lemma singleBodyEstimator_zero_lam (qHat h : ℝ) : singleBodyEstimator qHat h 0 = h / qHat := by
  rw [singleBodyEstimator_def, Real.softThreshold_zero_left]; ring
/-- `Papers.arxiv_2408_16799.singleBodyEstimator` is odd in the local field $h$. -/
@[simp, grind =]
lemma singleBodyEstimator_neg (qHat h lam : ℝ) :
    singleBodyEstimator qHat (-h) lam = -singleBodyEstimator qHat h lam := by
  rw [singleBodyEstimator_def, singleBodyEstimator_def, Real.softThreshold_neg, mul_neg]

/-- Shrinkage bound $|w(\widehat{Q}, h, \lambda)| \le |h| / \widehat{Q}$ for $\widehat{Q} > 0$,
$\lambda \ge 0$. -/
theorem abs_singleBodyEstimator_le {qHat : ℝ} (hq : 0 < qHat) {lam : ℝ} (hlam : 0 ≤ lam) (h : ℝ) :
    |singleBodyEstimator qHat h lam| ≤ |h| / qHat := by
  rw [singleBodyEstimator_def, abs_mul, abs_of_pos (one_div_pos.mpr hq), one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (Real.abs_softThreshold_le_abs hlam h) hq.le
/-- Lipschitz bound in $h$ with factor $\widehat{Q}^{-1}$ for $\widehat{Q} > 0, \lambda \ge 0$. -/
theorem abs_singleBodyEstimator_sub_le {qHat : ℝ} (hq : 0 < qHat) {lam : ℝ} (hlam : 0 ≤ lam)
    (h₁ h₂ : ℝ) : |singleBodyEstimator qHat h₁ lam - singleBodyEstimator qHat h₂ lam| ≤
      (1 / qHat) * |h₁ - h₂| := by
  rw [singleBodyEstimator_def, singleBodyEstimator_def, ← mul_sub, abs_mul,
    abs_of_pos (one_div_pos.mpr hq)]
  exact mul_le_mul_of_nonneg_left (Real.abs_softThreshold_sub_softThreshold_le hlam h₁ h₂)
    (one_div_pos.mpr hq).le
private lemma singleBodyCost_eq_mul_proximal {qHat : ℝ} (hq : 0 < qHat) (h lam w : ℝ) :
    singleBodyCost qHat h lam w =
      qHat * ((1 / 2 : ℝ) * (h / qHat - w) ^ 2 + (lam / qHat) * |w|) - h ^ 2 / (2 * qHat) := by
  rw [singleBodyCost_def]; field_simp [hq.ne']; ring
/-- Unique global optimality of `singleBodyEstimator` for $\widehat{Q} > 0$ and $\lambda \ge 0$. -/
theorem isMinOn_singleBodyCost_iff {qHat h lam w : ℝ} (hq : 0 < qHat) (hlam : 0 ≤ lam) :
    IsMinOn (singleBodyCost qHat h lam) Set.univ w ↔ w = singleBodyEstimator qHat h lam := by
  rw [isMinOn_univ_iff]
  have heq : (∀ w' : ℝ, singleBodyCost qHat h lam w ≤ singleBodyCost qHat h lam w') ↔
      ∀ w' : ℝ, (1 / 2 : ℝ) * (h / qHat - w) ^ 2 + (lam / qHat) * |w| ≤
        (1 / 2 : ℝ) * (h / qHat - w') ^ 2 + (lam / qHat) * |w'| :=
    forall_congr' fun w' ↦ by
      rw [singleBodyCost_eq_mul_proximal hq h lam w, singleBodyCost_eq_mul_proximal hq h lam w',
        sub_le_sub_iff_right, mul_le_mul_iff_right₀ hq]
  rw [heq, Real.proximal_le_forall_iff_eq_softThreshold (div_nonneg hlam hq.le),
    singleBodyEstimator_eq_softThreshold_div hq]
/-- Active-support criterion `singleBodyEstimator qHat h lam ≠ 0 ↔ lam < |h|` for $\widehat{Q} > 0$,
$\lambda \ge 0$. -/
theorem singleBodyEstimator_ne_zero_iff {qHat h lam : ℝ} (hq : 0 < qHat) (hlam : 0 ≤ lam) :
    singleBodyEstimator qHat h lam ≠ 0 ↔ lam < |h| := by
  rw [singleBodyEstimator_def, ne_eq, mul_eq_zero, or_iff_right (one_div_ne_zero hq.ne'),
    Real.softThreshold_eq_zero_iff hlam, not_le]
private lemma hasDerivAt_const_mul_linear (c d h : ℝ) :
    HasDerivAt (fun x : ℝ ↦ c * (x + d)) c h :=
  ((hasDerivAt_const h c).mul ((hasDerivAt_id h).add (hasDerivAt_const h d))).congr_deriv (by ring)
/-- At $\lambda = 0$, `singleBodyEstimator qHat · 0` has derivative $1 / \widehat{Q}$ at $h$. -/
theorem hasDerivAt_singleBodyEstimator_zero_lam (qHat h : ℝ) :
    HasDerivAt (fun x ↦ singleBodyEstimator qHat x 0) (1 / qHat) h := by
  have hfun : (fun x ↦ singleBodyEstimator qHat x 0) = fun x ↦ (1 / qHat) * (x + 0) := by
    ext x; rw [singleBodyEstimator_zero_lam, add_zero, one_div_mul_eq_div]
  rw [hfun]; exact hasDerivAt_const_mul_linear (1 / qHat) 0 h
/-- On $\lambda < |h|$ with $\lambda \ge 0$, `singleBodyEstimator qHat · lam` has derivative
$1 / \widehat{Q}$ at $h$. -/
theorem hasDerivAt_singleBodyEstimator_of_gt {qHat h lam : ℝ} (hlam : 0 ≤ lam) (hh : lam < |h|) :
    HasDerivAt (fun x ↦ singleBodyEstimator qHat x lam) (1 / qHat) h := by
  rcases lt_abs.mp hh with hl | hr
  · refine (hasDerivAt_const_mul_linear (1 / qHat) (-lam) h).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hl] with x hx
    rw [singleBodyEstimator_def, Real.softThreshold_of_ge hlam hx.le, sub_eq_add_neg]
  · refine (hasDerivAt_const_mul_linear (1 / qHat) lam h).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds (by linarith : h < -lam)] with x hx
    rw [singleBodyEstimator_def, Real.softThreshold_of_le_neg hlam hx.le]
/-- On the deadzone $|h| < \lambda$, `singleBodyEstimator qHat · lam` has derivative $0$ at $h$. -/
theorem hasDerivAt_singleBodyEstimator_of_lt {qHat h lam : ℝ} (hh : |h| < lam) :
    HasDerivAt (fun x ↦ singleBodyEstimator qHat x lam) 0 h := by
  refine (hasDerivAt_const h (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hh)] with x hx
  rw [singleBodyEstimator_def, Real.softThreshold_of_abs_le (abs_le.mpr ⟨hx.1.le, hx.2.le⟩),
    mul_zero]

/-- Continuity of `Papers.arxiv_2408_16799.singleBodyEstimator` in the local field $h$. -/
@[continuity, fun_prop]
theorem continuous_singleBodyEstimator (qHat lam : ℝ) :
    Continuous (fun h ↦ singleBodyEstimator qHat h lam) := by unfold singleBodyEstimator; fun_prop
/-- Local field $\widehat{m} w_0 + \sqrt{\widehat{\chi}} \xi + \sqrt{\widehat{v}} \eta$. -/
noncomputable def ssLocalField (mHat chiHat vHat ξ w₀ η : ℝ) : ℝ :=
  mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η
/-- Defining formula for `Papers.arxiv_2408_16799.ssLocalField`. -/
lemma ssLocalField_def (mHat chiHat vHat ξ w₀ η : ℝ) :
    ssLocalField mHat chiHat vHat ξ w₀ η =
      mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η := rfl
/-- Joint continuity of `ssLocalField` on $(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$. -/
theorem continuous_ssLocalField (mHat chiHat vHat : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ssLocalField mHat chiHat vHat q.1.1 q.1.2 q.2) := by
  unfold ssLocalField; fun_prop
/-- Effective estimator $\widehat{Q}^{-1} S_\lambda(h_{\mathrm{SS}}(\xi, w_0, \eta))$. -/
noncomputable def ssEffectiveEstimator (qHat mHat chiHat vHat lam ξ w₀ η : ℝ) : ℝ :=
  singleBodyEstimator qHat (ssLocalField mHat chiHat vHat ξ w₀ η) lam
/-- Defining formula for `Papers.arxiv_2408_16799.ssEffectiveEstimator`. -/
lemma ssEffectiveEstimator_def (qHat mHat chiHat vHat lam ξ w₀ η : ℝ) :
    ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η =
      singleBodyEstimator qHat (ssLocalField mHat chiHat vHat ξ w₀ η) lam := rfl
/-- Joint continuity of `ssEffectiveEstimator` on $(\mathbb{R}^2) \times \mathbb{R}$. -/
theorem continuous_ssEffectiveEstimator (qHat mHat chiHat vHat lam : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × ℝ ↦
      ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2) :=
  (continuous_singleBodyEstimator qHat lam).comp (continuous_ssLocalField mHat chiHat vHat)
/-- Joint measurability of `ssEffectiveEstimator` on $(\mathbb{R}^2) \times \mathbb{R}$. -/
theorem measurable_ssEffectiveEstimator (qHat mHat chiHat vHat lam : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2) :=
  (continuous_ssEffectiveEstimator qHat mHat chiHat vHat lam).measurable

end SingleBody

/-! ## Selection Probability, TPR, FPR, FDR, and Stochastic Dominance -/

section SelectionAndRates

/-- Stability selection probability $\Pi_{\mathrm{SS}}(\xi, w_0) =
\mathbb{E}_{\eta \sim \mathcal{N}(0, 1)}[\mathbf{1}(\hat{\mathsf{w}}_{\mathrm{SS}}(\xi, w_0,
\eta) \neq 0)]$. -/
noncomputable def ssSelectionProb (qHat mHat chiHat vHat lam ξ w₀ : ℝ) : ℝ :=
  ∫ η, (if ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ≠ 0 then (1 : ℝ) else 0)
    ∂(ProbabilityTheory.gaussianReal 0 1)
/-- Defining formula for `Papers.arxiv_2408_16799.ssSelectionProb`. -/
lemma ssSelectionProb_def (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ =
      ∫ η, (if ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ≠ 0 then (1 : ℝ) else 0)
        ∂(ProbabilityTheory.gaussianReal 0 1) := rfl

/-- Identification of `ssSelectionProb` with `selectionProb` under `gaussianReal 0 1`. -/
theorem ssSelectionProb_eq_selectionProb (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ =
      selectionProb (gaussianReal 0 1)
        (fun η ↦ ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ≠ 0) := by
  rw [ssSelectionProb_def, selectionProb_def]; congr 1 with η
  by_cases h : ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ≠ 0 <;> simp [h]
/-- `Papers.arxiv_2408_16799.ssSelectionProb` is always nonnegative. -/
theorem ssSelectionProb_nonneg (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    0 ≤ ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ := by
  rw [ssSelectionProb_eq_selectionProb]; exact selectionProb_nonneg _ _
/-- `Papers.arxiv_2408_16799.ssSelectionProb` is always at most $1$. -/
theorem ssSelectionProb_le_one (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ ≤ 1 := by
  rw [ssSelectionProb_eq_selectionProb]; exact selectionProb_le_one _ _
/-- `Papers.arxiv_2408_16799.ssSelectionProb` takes values in $[0, 1]$. -/
theorem ssSelectionProb_mem_Icc (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ ∈ Set.Icc 0 1 :=
  ⟨ssSelectionProb_nonneg _ _ _ _ _ _ _, ssSelectionProb_le_one _ _ _ _ _ _ _⟩

/-- Exact Gaussian-tail closed form for `ssSelectionProb` when $\widehat{Q} > 0$, $\lambda \ge 0$,
and $\widehat{v} > 0$. -/
theorem ssSelectionProb_eq_gaussianQ_add {qHat : ℝ} (hq : 0 < qHat) (mHat chiHat : ℝ)
    {vHat lam : ℝ} (hv : 0 < vHat) (hlam : 0 ≤ lam) (ξ w₀ : ℝ) :
    ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ =
      gaussianQ ((lam - (mHat * w₀ + Real.sqrt chiHat * ξ)) / Real.sqrt vHat) +
        gaussianQ ((lam + (mHat * w₀ + Real.sqrt chiHat * ξ)) / Real.sqrt vHat) := by
  set μ : ℝ := mHat * w₀ + Real.sqrt chiHat * ξ; set σ : ℝ := Real.sqrt vHat
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have hset : {η : ℝ | ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ≠ 0} =
      Set.Ioi ((lam - μ) / σ) ∪ Set.Iio ((-lam - μ) / σ) := by
    ext η; rw [Set.mem_ofPred_eq, ssEffectiveEstimator_def, ssLocalField_def,
      singleBodyEstimator_ne_zero_iff hq hlam, lt_abs, Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
      div_lt_iff₀ hσ, lt_div_iff₀ hσ]
    exact or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hdisj : Disjoint (Set.Ioi ((lam - μ) / σ)) (Set.Iio ((-lam - μ) / σ)) := by
    rw [Set.disjoint_iff]; intro η ⟨h1, h2⟩
    linarith [(div_lt_div_iff_of_pos_right hσ).mp (lt_trans h1 h2)]
  have hind : (fun η ↦ if ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ≠ 0 then (1 : ℝ)
      else 0) = (Set.Ioi ((lam - μ) / σ) ∪ Set.Iio ((-lam - μ) / σ)).indicator (1 : ℝ → ℝ) := by
    ext η; rw [← hset]; by_cases h : ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η ≠ 0
    <;> simp [h]
  have hm2 : MeasurableSet (Set.Iio ((-lam - μ) / σ)) := measurableSet_Iio
  have hneg_map : (gaussianReal 0 1).map (fun η : ℝ ↦ -η) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hpre : (fun η : ℝ ↦ -η) ⁻¹' Set.Ioi ((lam + μ) / σ) = Set.Iio ((-lam - μ) / σ) := by
    ext η; rw [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, div_lt_iff₀ hσ, lt_div_iff₀ hσ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [ssSelectionProb_def, hind, integral_indicator_one (measurableSet_Ioi.union hm2),
    measureReal_union hdisj hm2, ← gaussianQ_eq_measureReal_Ioi, ← hpre,
    ← MeasureTheory.map_measureReal_apply measurable_neg measurableSet_Ioi, hneg_map,
    ← gaussianQ_eq_measureReal_Ioi]
/-- Strict enclosure `ssSelectionProb ∈ (0, 1)` when $\widehat{Q}, \lambda, \widehat{v} > 0$. -/
theorem ssSelectionProb_mem_Ioo {qHat : ℝ} (hq : 0 < qHat) (mHat chiHat : ℝ)
    {vHat lam : ℝ} (hv : 0 < vHat) (hlam : 0 < lam) (ξ w₀ : ℝ) :
    ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ ∈ Set.Ioo 0 1 := by
  set μ : ℝ := mHat * w₀ + Real.sqrt chiHat * ξ; set σ : ℝ := Real.sqrt vHat
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  rw [ssSelectionProb_eq_gaussianQ_add hq mHat chiHat hv hlam.le]
  refine ⟨add_pos (gaussianQ_pos _) (gaussianQ_pos _), ?_⟩
  have hlt : -((lam + μ) / σ) < (lam - μ) / σ := by
    rw [← neg_div, div_lt_div_iff_of_pos_right hσ]; linarith
  have hq_lt := strictAnti_gaussianQ hlt; rw [gaussianQ_neg] at hq_lt; linarith
/-- Joint sign-flip invariance $\Pi_{\mathrm{SS}}(-\xi, -w_0) = \Pi_{\mathrm{SS}}(\xi, w_0)$. -/
theorem ssSelectionProb_neg_arg (qHat mHat chiHat vHat lam ξ w₀ : ℝ) :
    ssSelectionProb qHat mHat chiHat vHat lam (-ξ) (-w₀) =
      ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ := by
  have hneg_map : (gaussianReal 0 1).map (fun η : ℝ ↦ -η) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hest : ∀ η : ℝ, ssEffectiveEstimator qHat mHat chiHat vHat lam (-ξ) (-w₀) (-η) =
      -ssEffectiveEstimator qHat mHat chiHat vHat lam ξ w₀ η := fun η ↦ by
    rw [ssEffectiveEstimator_def, ssEffectiveEstimator_def, ssLocalField_def, ssLocalField_def,
      show mHat * -w₀ + Real.sqrt chiHat * -ξ + Real.sqrt vHat * -η =
        -(mHat * w₀ + Real.sqrt chiHat * ξ + Real.sqrt vHat * η) by ring,
      singleBodyEstimator_neg]
  have hest_cont : Continuous (fun η : ℝ ↦
      ssEffectiveEstimator qHat mHat chiHat vHat lam (-ξ) (-w₀) η) :=
    (continuous_ssEffectiveEstimator qHat mHat chiHat vHat lam).comp
      ((continuous_const (y := (-ξ, -w₀))).prodMk continuous_id')
  have hm : Measurable (fun η : ℝ ↦
      if ssEffectiveEstimator qHat mHat chiHat vHat lam (-ξ) (-w₀) η ≠ 0
      then (1 : ℝ) else 0) :=
    Measurable.ite ((measurableSet_singleton 0).compl.preimage hest_cont.measurable)
      measurable_const measurable_const
  rw [ssSelectionProb_def, ← hneg_map,
    integral_map measurable_neg.aemeasurable hm.aestronglyMeasurable]
  simp_rw [hest, neg_ne_zero]; rfl

/-- Even symmetry of the two-tail Gaussian formula in the local mean $\mu \mapsto -\mu$. -/
theorem ssSelectionProb_even_mu (lam μ σ : ℝ) :
    gaussianQ ((lam - (-μ)) / σ) + gaussianQ ((lam + (-μ)) / σ) =
      gaussianQ ((lam - μ) / σ) + gaussianQ ((lam + μ) / σ) := by
  rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

private lemma strictMonoOn_twoTail_nonneg {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun x : ℝ ↦ gaussianQ (a - x) + gaussianQ (a + x)) (Set.Ici 0) := by
  have hcont : Continuous (fun x : ℝ ↦ gaussianQ (a - x) + gaussianQ (a + x)) :=
    (continuous_gaussianQ.comp (continuous_const.sub continuous_id)).add
      (continuous_gaussianQ.comp (continuous_const.add continuous_id))
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hd1 : HasDerivAt (fun t ↦ gaussianQ (a - t)) (gaussianPDFReal 0 1 (a - x)) x :=
    ((hasDerivAt_gaussianQ (a - x)).comp x
      ((hasDerivAt_const x a).sub (hasDerivAt_id x))).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t ↦ gaussianQ (a + t)) (-gaussianPDFReal 0 1 (a + x)) x :=
    ((hasDerivAt_gaussianQ (a + x)).comp x
      ((hasDerivAt_const x a).add (hasDerivAt_id x))).congr_deriv (by ring)
  rw [(hd1.fun_add hd2).deriv]
  have hsq : -((a + x) ^ 2 / 2) < -((a - x) ^ 2 / 2) := by
    have h4ax : 0 < 4 * a * x := by positivity
    linarith [show (a + x) ^ 2 - (a - x) ^ 2 = 4 * a * x by ring]
  have hφ : gaussianPDFReal 0 1 (a + x) < gaussianPDFReal 0 1 (a - x) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hsq) (by positivity)
  linarith

/-- Strict monotonicity in $|\mu|$ of the two-tail Gaussian formula for $\lambda > 0$ and
$\widehat{v} > 0$. -/
theorem ssSelectionProb_strictMono_abs_mu {lam vHat μ₁ μ₂ : ℝ} (hlam : 0 < lam) (hv : 0 < vHat)
    (hμ : |μ₁| < |μ₂|) :
    gaussianQ ((lam - μ₁) / Real.sqrt vHat) + gaussianQ ((lam + μ₁) / Real.sqrt vHat) <
      gaussianQ ((lam - μ₂) / Real.sqrt vHat) + gaussianQ ((lam + μ₂) / Real.sqrt vHat) := by
  set σ : ℝ := Real.sqrt vHat
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  have heven : ∀ x : ℝ, gaussianQ (lam / σ - x) + gaussianQ (lam / σ + x) =
      gaussianQ (lam / σ - |x|) + gaussianQ (lam / σ + |x|) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  have harg : ∀ μ : ℝ, gaussianQ ((lam - μ) / σ) + gaussianQ ((lam + μ) / σ) =
      gaussianQ (lam / σ - μ / σ) + gaussianQ (lam / σ + μ / σ) := fun μ ↦ by rw [sub_div, add_div]
  have hx_lt : |μ₁ / σ| < |μ₂ / σ| := by
    rw [abs_div, abs_div, abs_of_pos hσ]; exact div_lt_div_of_pos_right hμ hσ
  rw [harg μ₁, harg μ₂, heven (μ₁ / σ), heven (μ₂ / σ)]
  exact strictMonoOn_twoTail_nonneg (div_pos hlam hσ) (abs_nonneg _) (abs_nonneg _) hx_lt
/-- Non-strict monotonicity in $|\mu|$ of the two-tail Gaussian formula for $\lambda \ge 0$ and
$\widehat{v} > 0$. -/
theorem ssSelectionProb_mono_abs_mu {lam vHat μ₁ μ₂ : ℝ} (hlam : 0 ≤ lam) (hv : 0 < vHat)
    (hμ : |μ₁| ≤ |μ₂|) :
    gaussianQ ((lam - μ₁) / Real.sqrt vHat) + gaussianQ ((lam + μ₁) / Real.sqrt vHat) ≤
      gaussianQ ((lam - μ₂) / Real.sqrt vHat) + gaussianQ ((lam + μ₂) / Real.sqrt vHat) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_sub, zero_add, neg_div]
    rw [add_comm (gaussianQ (-(μ₁ / Real.sqrt vHat))), gaussianQ_add_gaussianQ_neg,
      add_comm (gaussianQ (-(μ₂ / Real.sqrt vHat))), gaussianQ_add_gaussianQ_neg]
  · rcases eq_or_lt_of_le hμ with heq | hlt
    · rcases abs_eq_abs.mp heq with h | h
      · rw [h]
      · rw [h, ssSelectionProb_even_mu]
    · exact (ssSelectionProb_strictMono_abs_mu hlam_pos hv hlt).le
/-- Lower bound $2 Q(\lambda / \sqrt{\widehat{v}}) \le \Pi_{\mathrm{SS}}(\xi, w_0)$ for
$\widehat{Q} > 0$, $\lambda \ge 0$, and $\widehat{v} > 0$. -/
theorem ssSelectionProb_ge_zero_mu {qHat : ℝ} (hq : 0 < qHat) (mHat chiHat : ℝ)
    {vHat lam : ℝ} (hv : 0 < vHat) (hlam : 0 ≤ lam) (ξ w₀ : ℝ) :
    2 * gaussianQ (lam / Real.sqrt vHat) ≤ ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ := by
  rw [ssSelectionProb_eq_gaussianQ_add hq mHat chiHat hv hlam]
  have hmono := ssSelectionProb_mono_abs_mu hlam hv (μ₁ := 0)
    (μ₂ := mHat * w₀ + Real.sqrt chiHat * ξ) (by rw [abs_zero]; exact abs_nonneg _)
  simp only [sub_zero, add_zero] at hmono; linarith

/-- Strong measurability of `ssSelectionProb` on $\mathbb{R} \times \mathbb{R}$. -/
theorem stronglyMeasurable_ssSelectionProb (qHat mHat chiHat vHat lam : ℝ) :
    StronglyMeasurable (fun p : ℝ × ℝ ↦ ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2) := by
  have hm : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      if ssEffectiveEstimator qHat mHat chiHat vHat lam q.1.1 q.1.2 q.2 ≠ 0
      then (1 : ℝ) else 0) :=
    Measurable.ite ((measurableSet_singleton 0).compl.preimage
      (measurable_ssEffectiveEstimator qHat mHat chiHat vHat lam))
      measurable_const measurable_const
  exact hm.stronglyMeasurable.integral_prod_right

/-- Asymptotic true-positive rate $\mathrm{TPR}_{\mathrm{SS}}$ under $\mathcal{N}(0, 1)^2$. -/
noncomputable def ssTPR (qHat mHat chiHat vHat lam piTh : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, (if piTh < ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2 then (1 : ℝ) else 0)
    ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
/-- Defining formula for `Papers.arxiv_2408_16799.ssTPR`. -/
lemma ssTPR_def (qHat mHat chiHat vHat lam piTh : ℝ) :
    ssTPR qHat mHat chiHat vHat lam piTh = ∫ p : ℝ × ℝ,
      (if piTh < ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2 then (1 : ℝ) else 0)
      ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) := rfl
/-- Asymptotic false-positive rate $\mathrm{FPR}_{\mathrm{SS}}$ on null coordinates $w_0 = 0$. -/
noncomputable def ssFPR (qHat mHat chiHat vHat lam piTh : ℝ) : ℝ :=
  ∫ ξ : ℝ, (if piTh < ssSelectionProb qHat mHat chiHat vHat lam ξ 0 then (1 : ℝ) else 0)
    ∂(ProbabilityTheory.gaussianReal 0 1)
/-- Defining formula for `Papers.arxiv_2408_16799.ssFPR`. -/
lemma ssFPR_def (qHat mHat chiHat vHat lam piTh : ℝ) :
    ssFPR qHat mHat chiHat vHat lam piTh = ∫ ξ : ℝ,
      (if piTh < ssSelectionProb qHat mHat chiHat vHat lam ξ 0 then (1 : ℝ) else 0)
      ∂(ProbabilityTheory.gaussianReal 0 1) := rfl
/-- Asymptotic false-discovery rate $\mathrm{FDR}_{\mathrm{SS}}$ ($0 / 0 = 0$ on empty support). -/
noncomputable def ssFDR (ρ qHat mHat chiHat vHat lam piTh : ℝ) : ℝ :=
  ((1 - ρ) * ssFPR qHat mHat chiHat vHat lam piTh) /
    ∫ p : ℝ × ℝ, (if piTh < ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2 then (1 : ℝ) else 0)
      ∂((ProbabilityTheory.gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))
/-- Defining formula for `Papers.arxiv_2408_16799.ssFDR`. -/
lemma ssFDR_def (ρ qHat mHat chiHat vHat lam piTh : ℝ) :
    ssFDR ρ qHat mHat chiHat vHat lam piTh = ((1 - ρ) * ssFPR qHat mHat chiHat vHat lam piTh) /
      ∫ p : ℝ × ℝ, (if piTh < ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2 then (1 : ℝ) else 0)
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (gaussBernoulliMeasure ρ)) := rfl
private lemma integrable_indicator_ssSelectionProb {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (qHat mHat chiHat vHat lam piTh : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      if piTh < ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2 then (1 : ℝ) else 0) μ :=
  Integrable.of_bound (Measurable.ite (measurableSet_Ioi.preimage
      (stronglyMeasurable_ssSelectionProb qHat mHat chiHat vHat lam).measurable)
      measurable_const measurable_const).aestronglyMeasurable
    1 (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
private lemma integrable_indicator_ssSelectionProb_1d {f : ℝ → ℝ × ℝ} (hf : Measurable f)
    (qHat mHat chiHat vHat lam piTh : ℝ) :
    Integrable (fun x : ℝ ↦
      if piTh < ssSelectionProb qHat mHat chiHat vHat lam (f x).1 (f x).2 then (1 : ℝ) else 0)
      (gaussianReal 0 1) :=
  Integrable.of_bound (Measurable.ite (measurableSet_Ioi.preimage
      ((stronglyMeasurable_ssSelectionProb qHat mHat chiHat vHat lam).measurable.comp hf))
      measurable_const measurable_const).aestronglyMeasurable
    1 (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
private lemma integrable_indicator_ssSelectionProb_zero (qHat mHat chiHat vHat lam piTh : ℝ) :
    Integrable (fun ξ : ℝ ↦
      if piTh < ssSelectionProb qHat mHat chiHat vHat lam ξ 0 then (1 : ℝ) else 0)
      (gaussianReal 0 1) :=
  integrable_indicator_ssSelectionProb_1d (f := fun ξ : ℝ ↦ (ξ, (0 : ℝ)))
    (measurable_id'.prodMk measurable_const) qHat mHat chiHat vHat lam piTh

/-- Exact Bayes mixture decomposition of the selection denominator for $\rho \in [0, 1]$. -/
theorem integral_indicator_ssSelectionProb_gaussBernoulli {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (qHat mHat chiHat vHat lam piTh : ℝ) :
    (∫ p : ℝ × ℝ, (if piTh < ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2 then (1 : ℝ) else 0)
      ∂((gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))) =
      ρ * ssTPR qHat mHat chiHat vHat lam piTh +
        (1 - ρ) * ssFPR qHat mHat chiHat vHat lam piTh := by
  have hprob_gb := isProbabilityMeasure_gaussBernoulliMeasure hρ
  have hprod_int := integrable_indicator_ssSelectionProb qHat mHat chiHat vHat lam piTh
    (μ := (gaussianReal 0 1).prod (gaussBernoulliMeasure ρ))
  have h1_int := (integrable_indicator_ssSelectionProb qHat mHat chiHat vHat lam piTh
    (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))).integral_prod_left
  have h0_int := integrable_indicator_ssSelectionProb_zero qHat mHat chiHat vHat lam piTh
  have hslice : ∀ ξ : ℝ,
      (∫ w₀ : ℝ, (if piTh < ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ then (1 : ℝ) else 0)
        ∂(gaussBernoulliMeasure ρ)) =
      ρ * (∫ w₀ : ℝ, (if piTh < ssSelectionProb qHat mHat chiHat vHat lam ξ w₀ then (1 : ℝ) else 0)
        ∂(gaussianReal 0 1)) +
      (1 - ρ) * (if piTh < ssSelectionProb qHat mHat chiHat vHat lam ξ 0 then (1 : ℝ) else 0) :=
    fun ξ ↦ integral_gaussBernoulliMeasure hρ
      (integrable_indicator_ssSelectionProb_1d (f := fun w₀ : ℝ ↦ (ξ, w₀))
        ((measurable_const (a := ξ)).prodMk measurable_id') qHat mHat chiHat vHat lam piTh)
  rw [integral_prod _ hprod_int]; simp_rw [hslice]
  rw [integral_add (h1_int.const_mul ρ) (h0_int.const_mul (1 - ρ)), integral_const_mul,
    integral_const_mul, ← integral_prod _ (integrable_indicator_ssSelectionProb _ _ _ _ _ _),
    ssTPR_def, ssFPR_def]

/-- Exact Bayes formula for `Papers.arxiv_2408_16799.ssFDR` when $\rho \in [0, 1]$. -/
theorem ssFDR_eq_div {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (qHat mHat chiHat vHat lam piTh : ℝ) :
    ssFDR ρ qHat mHat chiHat vHat lam piTh =
      ((1 - ρ) * ssFPR qHat mHat chiHat vHat lam piTh) /
        (ρ * ssTPR qHat mHat chiHat vHat lam piTh +
          (1 - ρ) * ssFPR qHat mHat chiHat vHat lam piTh) := by
  rw [ssFDR_def, integral_indicator_ssSelectionProb_gaussBernoulli hρ]

/-- `Papers.arxiv_2408_16799.ssTPR` is always nonnegative. -/
theorem ssTPR_nonneg (qHat mHat chiHat vHat lam piTh : ℝ) :
    0 ≤ ssTPR qHat mHat chiHat vHat lam piTh := integral_nonneg fun _ ↦ by split_ifs <;> norm_num
/-- `Papers.arxiv_2408_16799.ssTPR` is always at most $1$. -/
theorem ssTPR_le_one (qHat mHat chiHat vHat lam piTh : ℝ) :
    ssTPR qHat mHat chiHat vHat lam piTh ≤ 1 := by
  rw [ssTPR_def]
  refine (integral_mono (integrable_indicator_ssSelectionProb _ _ _ _ _ _) (integrable_const 1)
    fun _ ↦ by split_ifs <;> norm_num).trans_eq (by simp)
/-- `Papers.arxiv_2408_16799.ssFPR` is always nonnegative. -/
theorem ssFPR_nonneg (qHat mHat chiHat vHat lam piTh : ℝ) :
    0 ≤ ssFPR qHat mHat chiHat vHat lam piTh := integral_nonneg fun _ ↦ by split_ifs <;> norm_num
/-- `Papers.arxiv_2408_16799.ssFPR` is always at most $1$. -/
theorem ssFPR_le_one (qHat mHat chiHat vHat lam piTh : ℝ) :
    ssFPR qHat mHat chiHat vHat lam piTh ≤ 1 := by
  rw [ssFPR_def]
  refine (integral_mono (integrable_indicator_ssSelectionProb_zero _ _ _ _ _ _)
    (integrable_const 1) fun _ ↦ by split_ifs <;> norm_num).trans_eq (by simp)
/-- For $\rho \in [0, 1]$, `Papers.arxiv_2408_16799.ssFDR` is nonnegative. -/
theorem ssFDR_nonneg {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (qHat mHat chiHat vHat lam piTh : ℝ) :
    0 ≤ ssFDR ρ qHat mHat chiHat vHat lam piTh := by
  rw [ssFDR_eq_div hρ]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hρ.2) (ssFPR_nonneg _ _ _ _ _ _))
    (add_nonneg (mul_nonneg hρ.1 (ssTPR_nonneg _ _ _ _ _ _))
      (mul_nonneg (sub_nonneg.mpr hρ.2) (ssFPR_nonneg _ _ _ _ _ _)))
/-- For $\rho \in [0, 1]$, `Papers.arxiv_2408_16799.ssFDR` is at most $1$. -/
theorem ssFDR_le_one {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (qHat mHat chiHat vHat lam piTh : ℝ) :
    ssFDR ρ qHat mHat chiHat vHat lam piTh ≤ 1 := by
  rw [ssFDR_eq_div hρ]
  have h1 := mul_nonneg (sub_nonneg.mpr hρ.2) (ssFPR_nonneg qHat mHat chiHat vHat lam piTh)
  have h2 := mul_nonneg hρ.1 (ssTPR_nonneg qHat mHat chiHat vHat lam piTh)
  exact div_le_one_of_le₀ (le_add_of_nonneg_left h2) (add_nonneg h2 h1)

/-- `Papers.arxiv_2408_16799.ssTPR` is antitone in the selection threshold $\Pi_{\mathrm{th}}$. -/
theorem ssTPR_anti_threshold (qHat mHat chiHat vHat lam : ℝ) {piTh₁ piTh₂ : ℝ}
    (h : piTh₁ ≤ piTh₂) :
    ssTPR qHat mHat chiHat vHat lam piTh₂ ≤ ssTPR qHat mHat chiHat vHat lam piTh₁ := by
  rw [ssTPR_def, ssTPR_def]
  refine integral_mono (integrable_indicator_ssSelectionProb _ _ _ _ _ _)
    (integrable_indicator_ssSelectionProb _ _ _ _ _ _) fun p ↦ ?_
  by_cases h₂ : piTh₂ < ssSelectionProb qHat mHat chiHat vHat lam p.1 p.2
  · simp [h₂, lt_of_le_of_lt h h₂]
  · simp only [h₂, ↓reduceIte]; split_ifs <;> norm_num
/-- `Papers.arxiv_2408_16799.ssFPR` is antitone in the selection threshold $\Pi_{\mathrm{th}}$. -/
theorem ssFPR_anti_threshold (qHat mHat chiHat vHat lam : ℝ) {piTh₁ piTh₂ : ℝ}
    (h : piTh₁ ≤ piTh₂) :
    ssFPR qHat mHat chiHat vHat lam piTh₂ ≤ ssFPR qHat mHat chiHat vHat lam piTh₁ := by
  rw [ssFPR_def, ssFPR_def]
  refine integral_mono (integrable_indicator_ssSelectionProb_zero _ _ _ _ _ _)
    (integrable_indicator_ssSelectionProb_zero _ _ _ _ _ _) fun ξ ↦ ?_
  by_cases h₂ : piTh₂ < ssSelectionProb qHat mHat chiHat vHat lam ξ 0
  · simp [h₂, lt_of_le_of_lt h h₂]
  · simp only [h₂, ↓reduceIte]; split_ifs <;> norm_num

/-- Stochastic dominance $\mathrm{FPR}_{\mathrm{SS}} \le \mathrm{TPR}_{\mathrm{SS}}$ for
$\widehat{Q} > 0$, $\lambda \ge 0$, $\widehat{\chi} \ge 0$, and $\widehat{v} > 0$. -/
theorem ssFPR_le_ssTPR {qHat : ℝ} (hq : 0 < qHat) (mHat : ℝ) {chiHat vHat lam : ℝ}
    (hchi : 0 ≤ chiHat) (hv : 0 < vHat) (hlam : 0 ≤ lam) (piTh : ℝ) :
    ssFPR qHat mHat chiHat vHat lam piTh ≤ ssTPR qHat mHat chiHat vHat lam piTh := by
  let γ : Measure ℝ := gaussianReal 0 1; let σ : ℝ := Real.sqrt vHat
  let g : ℝ → ℝ := fun μ ↦ gaussianQ ((lam - μ) / σ) + gaussianQ ((lam + μ) / σ)
  let φ : ℝ → ℝ := fun μ ↦ if piTh < g μ then (1 : ℝ) else 0
  have hg_cont : Continuous g :=
    (continuous_gaussianQ.comp ((continuous_const.sub continuous_id).div_const σ)).add
      (continuous_gaussianQ.comp ((continuous_const.add continuous_id).div_const σ))
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_Ioi.preimage hg_cont.measurable) measurable_const measurable_const
  have hφ_int : ∀ f : ℝ → ℝ, Measurable f → Integrable (fun z : ℝ ↦ φ (f z)) γ := fun f hf ↦
    Integrable.of_bound (hφ_meas.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      dsimp only [φ]; split_ifs <;> norm_num)
  have hfpr_eq : ssFPR qHat mHat chiHat vHat lam piTh = ∫ z : ℝ, φ (Real.sqrt chiHat * z) ∂γ := by
    rw [ssFPR_def]; congr 1 with z
    simp only [φ, g, σ, ssSelectionProb_eq_gaussianQ_add hq mHat chiHat hv hlam z 0, mul_zero,
      zero_add]
  have htpr_eq_g : ssTPR qHat mHat chiHat vHat lam piTh =
      ∫ p : ℝ × ℝ, φ (mHat * p.2 + Real.sqrt chiHat * p.1) ∂(γ.prod γ) := by
    rw [ssTPR_def]; congr 1 with p
    simp only [φ, g, σ, ssSelectionProb_eq_gaussianQ_add hq mHat chiHat hv hlam p.1 p.2]
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg mHat) hchi) with hs_zero | hs_pos
  · have hm0 : mHat = 0 := by nlinarith [sq_nonneg mHat]
    have hchi0 : chiHat = 0 := by nlinarith [sq_nonneg mHat]
    rw [hfpr_eq, htpr_eq_g, hm0, hchi0, Real.sqrt_zero]
    simp only [zero_mul, add_zero, integral_const, probReal_univ, one_smul]; exact le_rfl
  · set s : ℝ := Real.sqrt (mHat ^ 2 + chiHat)
    have hs : 0 < s := Real.sqrt_pos.mpr hs_pos
    let a : ℝ := Real.sqrt chiHat / s; let b : ℝ := mHat / s
    have hab : a ^ 2 + b ^ 2 = 1 := by
      dsimp only [a, b, s]; rw [div_pow, div_pow, Real.sq_sqrt hchi, Real.sq_sqrt hs_pos.le,
        ← add_div, add_comm chiHat (mHat ^ 2), div_self hs_pos.ne']
    have hmap : (γ.prod γ).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) = γ :=
      TauCeti.Probability.gaussianReal_map_linear_combination a b hab
    have hlin : ∀ p : ℝ × ℝ, mHat * p.2 + Real.sqrt chiHat * p.1 = s * (a * p.1 + b * p.2) :=
      fun p ↦ by dsimp only [a, b]; field_simp [hs.ne']; ring
    have hproj_m : Measurable (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) :=
      (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
    have himg : ∫ z : ℝ, φ (s * z) ∂((γ.prod γ).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2)) =
        ∫ p : ℝ × ℝ, φ (s * (a * p.1 + b * p.2)) ∂(γ.prod γ) :=
      integral_map hproj_m.aemeasurable
        (hφ_meas.comp (measurable_const.mul measurable_id')).aestronglyMeasurable
    rw [hmap] at himg; rw [hfpr_eq, htpr_eq_g]; simp_rw [hlin]; rw [← himg]
    refine integral_mono (hφ_int _ (by fun_prop)) (hφ_int _ (by fun_prop)) fun z ↦ ?_
    have habs : |Real.sqrt chiHat * z| ≤ |s * z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg mHat)))
        (abs_nonneg z)
    have hg_le : g (Real.sqrt chiHat * z) ≤ g (s * z) := ssSelectionProb_mono_abs_mu hlam hv habs
    dsimp only [φ]
    by_cases h1 : piTh < g (Real.sqrt chiHat * z)
    · have h2 : piTh < g (s * z) := lt_of_lt_of_le h1 hg_le
      simp [h1, h2]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num

/-- Null-prior false-discovery bound $\mathrm{FDR}_{\mathrm{SS}} \le 1 - \rho$ for
$\rho \in [0, 1]$, $\widehat{Q} > 0$, $\lambda \ge 0$, $\widehat{\chi} \ge 0$, $\widehat{v} > 0$. -/
theorem ssFDR_le_one_sub_rho {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) {qHat : ℝ} (hq : 0 < qHat)
    (mHat : ℝ) {chiHat vHat lam : ℝ} (hchi : 0 ≤ chiHat) (hv : 0 < vHat) (hlam : 0 ≤ lam)
    (piTh : ℝ) : ssFDR ρ qHat mHat chiHat vHat lam piTh ≤ 1 - ρ := by
  rw [ssFDR_eq_div hρ]
  set F : ℝ := ssFPR qHat mHat chiHat vHat lam piTh
  set T : ℝ := ssTPR qHat mHat chiHat vHat lam piTh
  have hFT : F ≤ T := ssFPR_le_ssTPR hq mHat hchi hv hlam piTh
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hden_nn : 0 ≤ ρ * T + (1 - ρ) * F := add_nonneg
    (mul_nonneg hρ.1 (ssTPR_nonneg _ _ _ _ _ _)) (mul_nonneg h1ρ (ssFPR_nonneg _ _ _ _ _ _))
  rcases eq_or_lt_of_le hden_nn with hzero | hpos
  · rw [← hzero, div_zero]; exact h1ρ
  · rw [div_le_iff₀ hpos]; linarith [mul_nonneg (mul_nonneg h1ρ hρ.1) (sub_nonneg.mpr hFT)]

end SelectionAndRates

/-! ## Poisson Bootstrap Resampling Moments -/

section PoissonMoments

/-- First Poisson moment $\mathbb{E}_{c \sim \mathrm{Poi}(\mu_B)}[c / (1 + \chi c)]$. -/
noncomputable def ssPoissonF1 (μB : NNReal) (χ : ℝ) : ℝ :=
  ∫ c : ℕ, ((c : ℝ) / (1 + χ * (c : ℝ))) ∂(ProbabilityTheory.poissonMeasure μB)
/-- Defining formula for `Papers.arxiv_2408_16799.ssPoissonF1`. -/
lemma ssPoissonF1_def (μB : NNReal) (χ : ℝ) : ssPoissonF1 μB χ =
    ∫ c : ℕ, ((c : ℝ) / (1 + χ * (c : ℝ))) ∂(ProbabilityTheory.poissonMeasure μB) := rfl
/-- Second Poisson moment $\mathbb{E}_{c \sim \mathrm{Poi}(\mu_B)}[(c / (1 + \chi c))^2]$. -/
noncomputable def ssPoissonF2 (μB : NNReal) (χ : ℝ) : ℝ :=
  ∫ c : ℕ, ((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2 ∂(ProbabilityTheory.poissonMeasure μB)
/-- Defining formula for `Papers.arxiv_2408_16799.ssPoissonF2`. -/
lemma ssPoissonF2_def (μB : NNReal) (χ : ℝ) : ssPoissonF2 μB χ =
    ∫ c : ℕ, ((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2 ∂(ProbabilityTheory.poissonMeasure μB) := rfl
private lemma hasSum_poisson_nat (μB : NNReal) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ n / (Nat.factorial n : ℝ)) *
      (n : ℝ)) (μB : ℝ) := by
  have hshift : HasSum (fun k : ℕ ↦ (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ (k + 1) /
      (Nat.factorial (k + 1) : ℝ)) * ((k + 1 : ℕ) : ℝ)) (μB : ℝ) := by
    have hmul := (hasSum_one_poissonMeasure μB).mul_left (μB : ℝ); rw [mul_one] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [pow_succ, Nat.factorial_succ]; push_cast
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
  refine (hasSum_nat_add_iff'
    (f := fun n : ℕ ↦ (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ n / (Nat.factorial n : ℝ)) * (n : ℝ))
    1).mp ?_
  simpa only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero] using hshift
private lemma hasSum_poisson_nat_sq (μB : NNReal) :
    HasSum (fun n : ℕ ↦ (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ n / (Nat.factorial n : ℝ)) *
      (n : ℝ) ^ 2) ((μB : ℝ) ^ 2 + (μB : ℝ)) := by
  have hshift2 : HasSum (fun k : ℕ ↦ (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ (k + 2) /
      (Nat.factorial (k + 2) : ℝ)) * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)))
      ((μB : ℝ) ^ 2) := by
    have hmul := (hasSum_one_poissonMeasure μB).mul_left ((μB : ℝ) ^ 2); rw [mul_one] at hmul
    refine hmul.congr_fun fun k ↦ ?_
    rw [show k + 2 = (k + 1) + 1 by ring, pow_succ, pow_succ, Nat.factorial_succ,
      Nat.factorial_succ]; push_cast
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]; ring
  have hfall : HasSum (fun n : ℕ ↦ (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ n /
      (Nat.factorial n : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1))) ((μB : ℝ) ^ 2) := by
    refine (hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ n / (Nat.factorial n : ℝ)) *
        ((n : ℝ) * ((n : ℝ) - 1))) 2).mp ?_
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, sub_self, mul_zero, zero_mul, sub_zero] using hshift2
  exact (hfall.add (hasSum_poisson_nat μB)).congr_fun fun n ↦ by ring
private lemma integrable_poisson_id (μB : NNReal) :
    Integrable (fun c : ℕ ↦ (c : ℝ)) (poissonMeasure μB) :=
  integrable_poissonMeasure_iff.mpr <| (hasSum_poisson_nat μB).summable.congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
private lemma integrable_poisson_sq (μB : NNReal) :
    Integrable (fun c : ℕ ↦ (c : ℝ) ^ 2) (poissonMeasure μB) :=
  integrable_poissonMeasure_iff.mpr <| (hasSum_poisson_nat_sq μB).summable.congr fun n ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
private lemma integrable_ssPoissonF2 (μB : NNReal) {χ : ℝ} (hχ : 0 ≤ χ) :
    Integrable (fun c : ℕ ↦ ((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2) (poissonMeasure μB) := by
  refine (integrable_poisson_sq μB).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg c) (by positivity))
    (div_le_self (Nat.cast_nonneg c) (le_add_of_nonneg_right (mul_nonneg hχ (Nat.cast_nonneg c)))) 2
private lemma integrable_ssPoissonF1 (μB : NNReal) {χ : ℝ} (hχ : 0 ≤ χ) :
    Integrable (fun c : ℕ ↦ (c : ℝ) / (1 + χ * (c : ℝ))) (poissonMeasure μB) := by
  refine (integrable_poisson_id μB).mono'
    (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun c ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg c) (by positivity))]
  exact div_le_self (Nat.cast_nonneg c)
    (le_add_of_nonneg_right (mul_nonneg hχ (Nat.cast_nonneg c)))
private lemma sum_le_integral_poissonMeasure {μB : NNReal} {g : ℕ → ℝ}
    (hg_int : Integrable g (poissonMeasure μB)) (hg_nn : ∀ n, 0 ≤ g n) (s : Finset ℕ) :
    ∑ n ∈ s, (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ n / (Nat.factorial n : ℝ)) * g n ≤
      ∫ n, g n ∂(poissonMeasure μB) := by
  rw [integral_poissonMeasure' hg_int]
  simpa only [smul_eq_mul] using
    (hasSum_integral_poissonMeasure hg_int).summable.sum_le_tsum s fun n _ ↦ by
      rw [smul_eq_mul]; exact mul_nonneg (by positivity) (hg_nn n)
private lemma integral_ne_zero_poissonMeasure (μB : NNReal) :
    ∫ c : ℕ, (if c = 0 then (0 : ℝ) else 1) ∂(poissonMeasure μB) = 1 - Real.exp (-(μB : ℝ)) := by
  have hind : (fun c : ℕ ↦ if c = 0 then (0 : ℝ) else 1) =
      (({0} : Set ℕ)ᶜ).indicator (1 : ℕ → ℝ) := by ext c; by_cases hc : c = 0 <;> simp [hc]
  rw [hind, integral_indicator_one (measurableSet_singleton 0).compl,
    probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton,
    pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]

/-- For $\chi \ge 0$, `Papers.arxiv_2408_16799.ssPoissonF1` is nonnegative. -/
theorem ssPoissonF1_nonneg (μB : NNReal) {χ : ℝ} (hχ : 0 ≤ χ) : 0 ≤ ssPoissonF1 μB χ :=
  integral_nonneg fun c ↦ div_nonneg (Nat.cast_nonneg c) (by positivity)
/-- `Papers.arxiv_2408_16799.ssPoissonF2` is always nonnegative. -/
theorem ssPoissonF2_nonneg (μB : NNReal) (χ : ℝ) : 0 ≤ ssPoissonF2 μB χ :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma integral_sq_sub_ssPoissonF1 (μB : NNReal) {χ : ℝ} (hχ : 0 ≤ χ) :
    ∫ c : ℕ, (((c : ℝ) / (1 + χ * (c : ℝ))) - ssPoissonF1 μB χ) ^ 2 ∂(poissonMeasure μB) =
      ssPoissonF2 μB χ - ssPoissonF1 μB χ ^ 2 := by
  set m : ℝ := ssPoissonF1 μB χ
  have h1 := integrable_ssPoissonF1 μB hχ; have h2 := integrable_ssPoissonF2 μB hχ
  have hexp : (fun c : ℕ ↦ (((c : ℝ) / (1 + χ * (c : ℝ))) - m) ^ 2) =
      fun c : ℕ ↦ (((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2 -
        2 * m * ((c : ℝ) / (1 + χ * (c : ℝ)))) + m ^ 2 := by ext c; ring
  have hsub_int : Integrable (fun c : ℕ ↦ ((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2 -
      2 * m * ((c : ℝ) / (1 + χ * (c : ℝ)))) (poissonMeasure μB) := h2.sub (h1.const_mul (2 * m))
  have hsub : ∫ c : ℕ, (((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2 -
      2 * m * ((c : ℝ) / (1 + χ * (c : ℝ)))) ∂(poissonMeasure μB) =
      ssPoissonF2 μB χ - 2 * m ^ 2 := by
    rw [integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul, ← ssPoissonF2_def,
      ← ssPoissonF1_def]
    change ssPoissonF2 μB χ - 2 * m * m = ssPoissonF2 μB χ - 2 * m ^ 2; ring
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)), hsub, integral_const,
    probReal_univ, one_smul]; ring

/-- Exact Poisson variance inequality $f_1(\mu_B, \chi)^2 \le f_2(\mu_B, \chi)$ for $\chi \ge 0$. -/
theorem sq_ssPoissonF1_le_ssPoissonF2 (μB : NNReal) {χ : ℝ} (hχ : 0 ≤ χ) :
    ssPoissonF1 μB χ ^ 2 ≤ ssPoissonF2 μB χ := by
  have hnn : 0 ≤ ∫ c : ℕ, (((c : ℝ) / (1 + χ * (c : ℝ))) - ssPoissonF1 μB χ) ^ 2
      ∂(poissonMeasure μB) := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sq_sub_ssPoissonF1 μB hχ] at hnn; linarith
/-- Strict Poisson variance inequality $f_1(\mu_B, \chi)^2 < f_2(\mu_B, \chi)$ for $\mu_B > 0$,
$\chi \ge 0$. -/
theorem sq_ssPoissonF1_lt_ssPoissonF2 {μB : NNReal} (hμ : 0 < μB) {χ : ℝ} (hχ : 0 ≤ χ) :
    ssPoissonF1 μB χ ^ 2 < ssPoissonF2 μB χ := by
  refine lt_of_le_of_ne (sq_ssPoissonF1_le_ssPoissonF2 μB hχ) fun heq ↦ ?_
  set m : ℝ := ssPoissonF1 μB χ
  have h1 := integrable_ssPoissonF1 μB hχ; have h2 := integrable_ssPoissonF2 μB hχ
  have hsq_int : Integrable (fun c : ℕ ↦ (((c : ℝ) / (1 + χ * (c : ℝ))) - m) ^ 2)
      (poissonMeasure μB) := by
    have hexp : (fun c : ℕ ↦ (((c : ℝ) / (1 + χ * (c : ℝ))) - m) ^ 2) = fun c : ℕ ↦
        (((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2 - 2 * m * ((c : ℝ) / (1 + χ * (c : ℝ)))) + m ^ 2 := by
      ext c; ring
    rw [hexp]; exact (h2.sub (h1.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hzero : ∫ c : ℕ, (((c : ℝ) / (1 + χ * (c : ℝ))) - m) ^ 2 ∂(poissonMeasure μB) = 0 := by
    rw [integral_sq_sub_ssPoissonF1 μB hχ]; linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hzero
  have hpt : ∀ c : ℕ, (((c : ℝ) / (1 + χ * (c : ℝ))) - m) ^ 2 = 0 := fun c ↦ by
    by_contra hne; have hp := poissonMeasure_real_singleton_pos c hμ
    have hpos_m : poissonMeasure μB {c} ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hp
    exact hpos_m (nonpos_iff_eq_zero.mp
      ((measure_mono (Set.singleton_subset_iff.mpr hne)).trans (ae_iff.mp hae).le))
  have h0 : (0 : ℝ) - m = 0 := by simpa using sq_eq_zero_iff.mp (hpt 0)
  have h1_val : (1 : ℝ) / (1 + χ) - m = 0 := by simpa using sq_eq_zero_iff.mp (hpt 1)
  linarith [(by positivity : (0 : ℝ) < 1 / (1 + χ))]

/-- Strict positivity of `ssPoissonF1` for $\mu_B > 0$ and $\chi \ge 0$. -/
theorem ssPoissonF1_pos {μB : NNReal} (hμ : 0 < μB) {χ : ℝ} (hχ : 0 ≤ χ) :
    0 < ssPoissonF1 μB χ := by
  have hle := sum_le_integral_poissonMeasure (integrable_ssPoissonF1 μB hχ)
    (fun n ↦ div_nonneg (Nat.cast_nonneg n) (by positivity)) {1}
  rw [Finset.sum_singleton, ← ssPoissonF1_def] at hle
  have hμ_pos : (0 : ℝ) < (μB : ℝ) := hμ
  exact lt_of_lt_of_le (by push_cast; positivity) hle
/-- Strict positivity of `ssPoissonF2` for $\mu_B > 0$ and $\chi \ge 0$. -/
theorem ssPoissonF2_pos {μB : NNReal} (hμ : 0 < μB) {χ : ℝ} (hχ : 0 ≤ χ) :
    0 < ssPoissonF2 μB χ :=
  (sq_pos_of_pos (ssPoissonF1_pos hμ hχ)).trans_le (sq_ssPoissonF1_le_ssPoissonF2 μB hχ)
/-- At $\chi = 0$, `ssPoissonF1` equals the Poisson mean $\mu_B$. -/
@[simp, grind =]
theorem ssPoissonF1_zero (μB : NNReal) : ssPoissonF1 μB 0 = (μB : ℝ) := by
  rw [ssPoissonF1_def, integral_poissonMeasure' (integrable_ssPoissonF1 μB le_rfl)]
  simpa only [zero_mul, add_zero, div_one, smul_eq_mul] using (hasSum_poisson_nat μB).tsum_eq
/-- At $\chi = 0$, `ssPoissonF2` equals $\mu_B^2 + \mu_B$. -/
@[simp, grind =]
theorem ssPoissonF2_zero (μB : NNReal) : ssPoissonF2 μB 0 = (μB : ℝ) ^ 2 + (μB : ℝ) := by
  rw [ssPoissonF2_def, integral_poissonMeasure' (integrable_ssPoissonF2 μB le_rfl)]
  simpa only [zero_mul, add_zero, div_one, smul_eq_mul] using (hasSum_poisson_nat_sq μB).tsum_eq

/-- Upper bound $f_1(\mu_B, \chi) \le (1 - e^{-\mu_B}) / \chi$ for $\chi > 0$. -/
theorem ssPoissonF1_le_one_div (μB : NNReal) {χ : ℝ} (hχ : 0 < χ) :
    ssPoissonF1 μB χ ≤ (1 - Real.exp (-(μB : ℝ))) / χ := by
  let b : ℕ → ℝ := fun c ↦ (1 / χ) * (if c = 0 then (0 : ℝ) else 1)
  have hb_int : Integrable b (poissonMeasure μB) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (1 / χ)
      (ae_of_all _ fun c ↦ by
        dsimp only [b]; split_ifs
        · rw [mul_zero, norm_zero]; exact (one_div_pos.mpr hχ).le
        · rw [mul_one, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hχ)])
  have hle : ∀ c : ℕ, (c : ℝ) / (1 + χ * (c : ℝ)) ≤ b c := fun c ↦ by
    cases c with
    | zero => simp [b]
    | succ k =>
      dsimp only [b]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one]
      have hk : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      rw [div_le_div_iff₀ (by positivity) hχ]; linarith
  have hb_val : ∫ c : ℕ, b c ∂(poissonMeasure μB) = (1 - Real.exp (-(μB : ℝ))) / χ := by
    dsimp only [b]; rw [integral_const_mul, integral_ne_zero_poissonMeasure]; ring
  rw [ssPoissonF1_def, ← hb_val]; exact integral_mono (integrable_ssPoissonF1 μB hχ.le) hb_int hle

/-- For $\mu_B > 0$ and $\chi > 0$, $\chi f_2(\mu_B, \chi) < f_1(\mu_B, \chi)$. -/
theorem mul_ssPoissonF2_lt_ssPoissonF1 {μB : NNReal} (hμ : 0 < μB) {χ : ℝ} (hχ : 0 < χ) :
    χ * ssPoissonF2 μB χ < ssPoissonF1 μB χ := by
  have h1 := integrable_ssPoissonF1 μB hχ.le; have h2 := integrable_ssPoissonF2 μB hχ.le
  have hle : ∀ c : ℕ, χ * ((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2 ≤ (c : ℝ) / (1 + χ * (c : ℝ)) :=
    fun c ↦ by
      have hden : 0 < 1 + χ * (c : ℝ) := by positivity
      calc χ * ((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2
          = ((c : ℝ) / (1 + χ * (c : ℝ))) * ((χ * (c : ℝ)) / (1 + χ * (c : ℝ))) := by ring
        _ ≤ ((c : ℝ) / (1 + χ * (c : ℝ))) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hden).mpr (by linarith)) (div_nonneg (Nat.cast_nonneg c) hden.le)
        _ = (c : ℝ) / (1 + χ * (c : ℝ)) := mul_one _
  have hstrict : χ * (((1 : ℕ) : ℝ) / (1 + χ * ((1 : ℕ) : ℝ))) ^ 2 <
      ((1 : ℕ) : ℝ) / (1 + χ * ((1 : ℕ) : ℝ)) := by
    push_cast; have hden : 0 < 1 + χ := by linarith
    calc χ * (1 / (1 + χ * 1)) ^ 2 = (1 / (1 + χ)) * (χ / (1 + χ)) := by ring
      _ < (1 / (1 + χ)) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith))
          (by positivity)
      _ = 1 / (1 + χ * 1) := by ring
  have hdiff_int : Integrable (fun c : ℕ ↦
      (c : ℝ) / (1 + χ * (c : ℝ)) - χ * ((c : ℝ) / (1 + χ * (c : ℝ))) ^ 2)
      (poissonMeasure μB) := h1.sub (h2.const_mul χ)
  have hsum_le := sum_le_integral_poissonMeasure hdiff_int (fun n ↦ sub_nonneg.mpr (hle n)) {1}
  rw [Finset.sum_singleton, integral_sub h1 (h2.const_mul χ), integral_const_mul,
    ← ssPoissonF1_def, ← ssPoissonF2_def] at hsum_le
  have hμ_pos : (0 : ℝ) < (μB : ℝ) := hμ
  have hpos : 0 < (Real.exp (-(μB : ℝ)) * (μB : ℝ) ^ 1 / (Nat.factorial 1 : ℝ)) *
      (((1 : ℕ) : ℝ) / (1 + χ * ((1 : ℕ) : ℝ)) -
        χ * (((1 : ℕ) : ℝ) / (1 + χ * ((1 : ℕ) : ℝ))) ^ 2) :=
    mul_pos (by positivity) (sub_pos.mpr hstrict)
  linarith

/-- `Papers.arxiv_2408_16799.ssPoissonF1` is antitone on $[0, \infty)$. -/
theorem antitoneOn_ssPoissonF1 (μB : NNReal) : AntitoneOn (ssPoissonF1 μB) (Set.Ici 0) := by
  intro χ₁ hχ₁ χ₂ hχ₂ hle; rw [ssPoissonF1_def, ssPoissonF1_def]
  refine integral_mono (integrable_ssPoissonF1 μB hχ₂) (integrable_ssPoissonF1 μB hχ₁)
    fun c ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by have : 0 ≤ χ₁ := hχ₁; positivity) ?_
  linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg c)]
/-- `Papers.arxiv_2408_16799.ssPoissonF2` is antitone on $[0, \infty)$. -/
theorem antitoneOn_ssPoissonF2 (μB : NNReal) : AntitoneOn (ssPoissonF2 μB) (Set.Ici 0) := by
  intro χ₁ hχ₁ χ₂ hχ₂ hle
  have hχ₁_nn : 0 ≤ χ₁ := hχ₁; have hχ₂_nn : 0 ≤ χ₂ := hχ₂
  rw [ssPoissonF2_def, ssPoissonF2_def]
  refine integral_mono (integrable_ssPoissonF2 μB hχ₂_nn) (integrable_ssPoissonF2 μB hχ₁_nn)
    fun c ↦ pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg c) (by positivity)) ?_ 2
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg c)])
/-- `Papers.arxiv_2408_16799.ssPoissonF1` is continuous on $[0, \infty)$. -/
theorem continuousOn_ssPoissonF1 (μB : NNReal) : ContinuousOn (ssPoissonF1 μB) (Set.Ici 0) := by
  intro χ₀ hχ₀; have hχ₀_nn : 0 ≤ χ₀ := hχ₀
  rw [ContinuousWithinAt, funext (ssPoissonF1_def μB)]
  refine tendsto_integral_filter_of_dominated_convergence (fun c : ℕ ↦ (c : ℝ))
    (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun χ (hχ : 0 ≤ χ) ↦ ae_of_all _ fun c ↦ ?_)
    (integrable_poisson_id μB) (ae_of_all _ fun c ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg c) (by positivity))]
    exact div_le_self (Nat.cast_nonneg c)
      (le_add_of_nonneg_right (mul_nonneg hχ (Nat.cast_nonneg c)))
  · exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).continuousWithinAt
/-- `Papers.arxiv_2408_16799.ssPoissonF2` is continuous on $[0, \infty)$. -/
theorem continuousOn_ssPoissonF2 (μB : NNReal) : ContinuousOn (ssPoissonF2 μB) (Set.Ici 0) := by
  intro χ₀ hχ₀; have hχ₀_nn : 0 ≤ χ₀ := hχ₀
  rw [ContinuousWithinAt, funext (ssPoissonF2_def μB)]
  refine tendsto_integral_filter_of_dominated_convergence (fun c : ℕ ↦ (c : ℝ) ^ 2)
    (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun χ (hχ : 0 ≤ χ) ↦ ae_of_all _ fun c ↦ ?_)
    (integrable_poisson_sq μB) (ae_of_all _ fun c ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg c) (by positivity))
      (div_le_self (Nat.cast_nonneg c)
        (le_add_of_nonneg_right (mul_nonneg hχ (Nat.cast_nonneg c)))) 2
  · exact ((ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)).pow 2).continuousWithinAt
/-- Continuity of $\chi \mapsto \chi f_1(\mu_B, \chi)$ on $[0, \infty)$. -/
theorem continuousOn_mul_ssPoissonF1 (μB : NNReal) :
    ContinuousOn (fun χ : ℝ ↦ χ * ssPoissonF1 μB χ) (Set.Ici 0) :=
  continuousOn_id.mul (continuousOn_ssPoissonF1 μB)

/-- High-susceptibility limit $\lim_{\chi \to \infty} \chi f_1(\mu_B, \chi) = 1 - e^{-\mu_B}$. -/
theorem tendsto_mul_ssPoissonF1_atTop (μB : NNReal) :
    Tendsto (fun χ : ℝ ↦ χ * ssPoissonF1 μB χ) atTop (𝓝 (1 - Real.exp (-(μB : ℝ)))) := by
  have hlim : Tendsto (fun χ : ℝ ↦ ∫ c : ℕ, (χ * (c : ℝ)) / (1 + χ * (c : ℝ))
      ∂(poissonMeasure μB)) atTop
      (𝓝 (∫ c : ℕ, (if c = 0 then (0 : ℝ) else 1) ∂(poissonMeasure μB))) := by
    refine tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
      ⟨1, eventually_atTop.mpr ⟨0, fun χ hχ ↦ ae_of_all _ fun c ↦ ?_⟩⟩ (ae_of_all _ fun c ↦ ?_)
    · have hden : 0 < 1 + χ * (c : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hχ (Nat.cast_nonneg c)) hden.le)]
      exact (div_le_one hden).mpr (by linarith)
    · cases c with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hk : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        have hrew : (fun χ : ℝ ↦ 1 - 1 / (1 + χ * ((k + 1 : ℕ) : ℝ))) =ᶠ[atTop]
            (fun χ : ℝ ↦ (χ * ((k + 1 : ℕ) : ℝ)) / (1 + χ * ((k + 1 : ℕ) : ℝ))) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with χ hχ
          have hden : 1 + χ * ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hden]; ring
        refine Tendsto.congr' hrew ?_
        have hden_top : Tendsto (fun χ : ℝ ↦ 1 + χ * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hk)
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden_top)
  have heq : ∀ χ : ℝ, χ * ssPoissonF1 μB χ =
      ∫ c : ℕ, (χ * (c : ℝ)) / (1 + χ * (c : ℝ)) ∂(poissonMeasure μB) := fun χ ↦ by
    rw [ssPoissonF1_def, ← integral_const_mul]; congr 1 with c; ring
  simpa only [heq, integral_ne_zero_poissonMeasure] using hlim

/-- Certified numerical lower bound $1 / 4 < f_1(1, 1)$ at $\mu_B = 1$ and $\chi = 1$. -/
theorem quarter_lt_ssPoissonF1_one_one : (1 / 4 : ℝ) < ssPoissonF1 1 1 := by
  have hpair_le := sum_le_integral_poissonMeasure (integrable_ssPoissonF1 1 zero_le_one)
    (fun n ↦ div_nonneg (Nat.cast_nonneg n) (by positivity)) {1, 2}
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Nat.factorial_one, Nat.factorial_two,
    ← ssPoissonF1_def] at hpair_le
  simp only [NNReal.coe_one] at hpair_le
  have hexp_ge : (81 / 256 : ℝ) ≤ Real.exp (-1 : ℝ) := by
    have hq : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hq 4
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (-1 / 4 : ℝ) = -1 by norm_num] at hp
    linarith [show (3 / 4 : ℝ) ^ 4 = 81 / 256 by norm_num]
  push_cast at hpair_le; linarith

end PoissonMoments

end Papers.arxiv_2408_16799
