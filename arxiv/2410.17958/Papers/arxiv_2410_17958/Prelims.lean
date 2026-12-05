module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Quantile
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Geometric and Probabilistic Preliminaries (`prelims.tex`)

This module formalizes the core Gaussian, chi-squared, and spherical-cap preliminaries of Section 2
(`sections/prelims.tex`) of `arXiv:2410.17958`:

* **Lemma 4 (`lem:spherical-cap`, `prelims.tex:21-25`)**: `spherical_cap`,
  `spherical_cap_inner`, and `spherical_cap_general` — for $u \sim \mathbb{S}^{n-1}$ and unit
  $v \in \mathbb{R}^n$, $\Pr[\langle v, u \rangle \ge \varepsilon] =
  \frac{1}{2}\Pr[|\langle v, u \rangle| \ge \varepsilon] \le e^{-n \varepsilon^2 / 2}$.
* **Proposition 5 (`prop:gaussian-tails`, `prelims.tex:35-50`)**: `gaussian_tail_lower`,
  `gaussian_tail_upper`, and `gaussian_tail_le_mills` — two-sided asymptotic bounds for
  $1 - \Phi(r)$ for all $r > 0$.
* **Proposition 6 (`prop:chi-squared-tail`, `prelims.tex:57-64`)**: `chiSquared_upper_tail`,
  `chiSquared_lower_tail`, and `chiSquared_lower_window_prob_ge` — Laurent–Massart exponential
  tail bounds and lower-window anti-concentration for $\chi^2(n)$.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Standard Gaussian CDF and PDF shorthands -/

/-- Cumulative distribution function $\Phi(r) = \Pr_{g \sim N(0, 1)}[g \le r]$ of the univariate
standard Gaussian (`prelims.tex:35`). -/
noncomputable abbrev stdPhi (r : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) r

theorem stdPhi_eq_cdf (r : ℝ) : stdPhi r = cdf (gaussianReal 0 1) r :=
  rfl

theorem stdPhi_neg (r : ℝ) : stdPhi (-r) = 1 - stdPhi r :=
  cdf_gaussianReal_neg one_ne_zero r

/-- Density $\varphi(r) = \frac{1}{\sqrt{2\pi}} e^{-r^2 / 2}$ of the univariate standard
Gaussian. -/
noncomputable abbrev stdPdf (r : ℝ) : ℝ :=
  gaussianPDFReal 0 1 r

theorem stdPdf_eq_gaussianPDFReal (r : ℝ) : stdPdf r = gaussianPDFReal 0 1 r :=
  rfl

theorem stdPdf_eq (r : ℝ) : stdPdf r = (√(2 * π))⁻¹ * Real.exp (-r ^ 2 / 2) := by
  simp [stdPdf, gaussianPDFReal_def]

theorem stdPdf_neg (r : ℝ) : stdPdf (-r) = stdPdf r := by
  simp [stdPdf_eq]

theorem hasDerivAt_stdPdf (x : ℝ) : HasDerivAt stdPdf (-x * stdPdf x) x := by
  have heq : stdPdf = fun y ↦ (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) :=
    funext stdPdf_eq
  rw [heq]
  have hd : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  convert (hd.exp.const_mul (√(2 * π))⁻¹) using 1
  ring

theorem one_sub_stdPhi_eq_integral_Ioi (r : ℝ) :
    1 - stdPhi r = ∫ x in Ioi r, stdPdf x := by
  have h1 : 1 - stdPhi r = (gaussianReal 0 1).real (Ioi r) := by
    rw [stdPhi, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [h1, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Ioi r),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun _ _ ↦ gaussianPDFReal_nonneg 0 1 _)]

/-! ### Proposition 5 (`prop:gaussian-tails`, `prelims.tex:35-50`): Gaussian tail bounds -/

private theorem tendsto_pow_neg_mul_stdPdf_atTop (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ (-(k : ℤ)) * stdPdf x) atTop (𝓝 0) := by
  have hpdf : Tendsto stdPdf atTop (𝓝 0) := by
    have heq : stdPdf = fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := funext stdPdf_eq
    rw [heq]
    have hq : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_neg
        (by norm_num : (-1 / 2 : ℝ) < 0) tendsto_const_nhds).congr fun x ↦ by ring
    simpa using (Real.tendsto_exp_atBot.comp hq).const_mul (√(2 * π))⁻¹
  have hpow : ∀ᶠ x : ℝ in atTop, ‖x ^ (-(k : ℤ))‖ ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.norm_eq_abs, zpow_neg, abs_inv, zpow_natCast, abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hx)
  refine squeeze_zero_norm' ?_ hpdf
  filter_upwards [hpow] with x hx
  rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
  exact mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 1 x) hx

/-- **Mills' simple upper bound**: $1 - \Phi(r) \le \frac{1}{\sqrt{2\pi}\, r} e^{-r^2 / 2}$ for
all $r > 0$. -/
theorem gaussian_tail_le_mills {r : ℝ} (hr : 0 < r) :
    1 - stdPhi r ≤ (√(2 * π))⁻¹ * (1 / r) * Real.exp (-r ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦ -(x⁻¹ * stdPdf x)
  let g' : ℝ → ℝ := fun x ↦ (1 + x ^ (-2 : ℤ)) * stdPdf x
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hr.trans hx).ne'
    have h1 := ((hasDerivAt_inv hx0).mul (hasDerivAt_stdPdf x)).neg
    refine h1.congr_deriv ?_
    have hz : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
    dsimp [g']
    rw [hz]
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (tendsto_pow_neg_mul_stdPdf_atTop 1).neg
  have hcont_r : ContinuousWithinAt g (Ici r) r := by
    have hr0 : r ≠ 0 := hr.ne'
    exact (((continuousAt_inv₀ hr0).mul
      (continuous_gaussianPDFReal 0 1).continuousAt).neg).continuousWithinAt
  have hint_g' : IntegrableOn g' (Ioi r) := by
    refine integrableOn_Ioi_deriv_of_nonneg hcont_r hderiv (fun x hx ↦ ?_) htend
    have hxpos : 0 < x := hr.trans hx
    exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 x)
  have hval : ∫ x in Ioi r, g' x = 0 - g r :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont_r hderiv hint_g' htend
  rw [one_sub_stdPhi_eq_integral_Ioi]
  calc ∫ x in Ioi r, stdPdf x
      ≤ ∫ x in Ioi r, g' x := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_g'
          measurableSet_Ioi fun x hx ↦ ?_
        have hxpos : 0 < x := hr.trans hx
        have hpos2 : 0 ≤ x ^ (-2 : ℤ) := zpow_nonneg hxpos.le _
        dsimp [g']
        nlinarith [gaussianPDFReal_nonneg 0 1 x]
    _ = -g r := by linarith [hval]
    _ = (√(2 * π))⁻¹ * (1 / r) * Real.exp (-r ^ 2 / 2) := by
        simp only [g, neg_neg, stdPdf_eq]
        ring

/-- **Proposition 5, lower bound (`prop:gaussian-tails`, `prelims.tex:35-50`)**:
for every $r > 0$,
$\frac{1}{\sqrt{2\pi}} \left(\frac{1}{r} - \frac{1}{r^3}\right) e^{-r^2 / 2} \le 1 - \Phi(r)$. -/
theorem gaussian_tail_lower {r : ℝ} (hr : 0 < r) :
    1 / √(2 * π) * (1 / r - 1 / r ^ 3) * Real.exp (-r ^ 2 / 2) ≤ 1 - stdPhi r := by
  let g : ℝ → ℝ := fun x ↦ -((x ^ (-1 : ℤ) - x ^ (-3 : ℤ)) * stdPdf x)
  let g' : ℝ → ℝ := fun x ↦ (1 - 3 * x ^ (-4 : ℤ)) * stdPdf x
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hr.trans hx).ne'
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (-1 : ℤ)) ((-1 : ℤ) * x ^ (-2 : ℤ)) x :=
      hasDerivAt_zpow (-1) x (Or.inl hx0)
    have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ (-3 : ℤ)) ((-3 : ℤ) * x ^ (-4 : ℤ)) x :=
      hasDerivAt_zpow (-3) x (Or.inl hx0)
    have h1 := ((hp1.sub hp3).mul (hasDerivAt_stdPdf x)).neg
    refine h1.congr_deriv ?_
    have hz1 : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
    have hz2 : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
    have hz3 : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by norm_num [zpow_neg]
    have hz4 : x ^ (-4 : ℤ) = (x ^ 4)⁻¹ := by norm_num [zpow_neg]
    dsimp [g']
    rw [hz1, hz2, hz3, hz4]
    push_cast
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := (tendsto_pow_neg_mul_stdPdf_atTop 1).sub (tendsto_pow_neg_mul_stdPdf_atTop 3)
    simpa [g, sub_mul] using h.neg
  have hint_g' : IntegrableOn g' (Ioi r) := by
    have hb : ∀ x ∈ Ioi r, ‖g' x‖ ≤ (1 + 3 * r ^ (-4 : ℤ)) * stdPdf x := fun x hx ↦ by
      have hxpos : 0 < x := hr.trans hx
      have hle4 : x ^ (-4 : ℤ) ≤ r ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_neg]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hr.le hx.out.le 4)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (gaussianPDFReal_nonneg 0 1 x)
      · have : 0 ≤ r ^ (-4 : ℤ) := by positivity
        linarith
      · have : 0 ≤ x ^ (-4 : ℤ) := by positivity
        linarith
    have hgm : AEStronglyMeasurable g' (volume.restrict (Ioi r)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hx0 : x ≠ 0 := (hr.trans hx).ne'
      exact ((continuousAt_const.sub
        (continuousAt_const.mul (continuousAt_id.zpow₀ (-4) (Or.inl hx0)))).mul
        (continuous_gaussianPDFReal 0 1).continuousAt).continuousWithinAt
    exact Integrable.mono' (((integrable_gaussianPDFReal 0 1).integrableOn).const_mul _) hgm
      ((ae_restrict_mem measurableSet_Ioi).mono hb)
  have hcont_r : ContinuousWithinAt g (Ici r) r := by
    have hr0 : r ≠ 0 := hr.ne'
    exact ((((continuousAt_id.zpow₀ (-1) (Or.inl hr0)).sub
      (continuousAt_id.zpow₀ (-3) (Or.inl hr0))).mul
      (continuous_gaussianPDFReal 0 1).continuousAt).neg).continuousWithinAt
  have hval : ∫ x in Ioi r, g' x = 0 - g r :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont_r hderiv hint_g' htend
  rw [one_sub_stdPhi_eq_integral_Ioi]
  calc 1 / √(2 * π) * (1 / r - 1 / r ^ 3) * Real.exp (-r ^ 2 / 2)
      = -g r := by
        have hz1 : r ^ (-1 : ℤ) = r⁻¹ := zpow_neg_one r
        have hz3 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by norm_num [zpow_neg]
        simp only [g, neg_neg, hz1, hz3, stdPdf_eq]
        ring
    _ = ∫ x in Ioi r, g' x := by linarith [hval]
    _ ≤ ∫ x in Ioi r, stdPdf x := by
        refine setIntegral_mono_on hint_g' (integrable_gaussianPDFReal 0 1).integrableOn
          measurableSet_Ioi fun x hx ↦ ?_
        have hxpos : 0 < x := hr.trans hx
        have hpos4 : 0 ≤ x ^ (-4 : ℤ) := zpow_nonneg hxpos.le _
        dsimp [g']
        nlinarith [gaussianPDFReal_nonneg 0 1 x]

/-- **Proposition 5, upper bound (`prop:gaussian-tails`, `prelims.tex:35-50`)**:
for every $r > 0$,
$1 - \Phi(r) \le \frac{1}{\sqrt{2\pi}} \left(\frac{1}{r} - \frac{1}{r^3} + \frac{3}{r^5}\right)
e^{-r^2 / 2}$. -/
theorem gaussian_tail_upper {r : ℝ} (hr : 0 < r) :
    1 - stdPhi r ≤
      1 / √(2 * π) * (1 / r - 1 / r ^ 3 + 3 / r ^ 5) * Real.exp (-r ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x ↦ -((x ^ (-1 : ℤ) - x ^ (-3 : ℤ) + 3 * x ^ (-5 : ℤ)) * stdPdf x)
  let g' : ℝ → ℝ := fun x ↦ (1 + 15 * x ^ (-6 : ℤ)) * stdPdf x
  have hderiv : ∀ x ∈ Ioi r, HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hr.trans hx).ne'
    have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ (-1 : ℤ)) ((-1 : ℤ) * x ^ (-2 : ℤ)) x :=
      hasDerivAt_zpow (-1) x (Or.inl hx0)
    have hp3 : HasDerivAt (fun y : ℝ ↦ y ^ (-3 : ℤ)) ((-3 : ℤ) * x ^ (-4 : ℤ)) x :=
      hasDerivAt_zpow (-3) x (Or.inl hx0)
    have hp5 : HasDerivAt (fun y : ℝ ↦ y ^ (-5 : ℤ)) ((-5 : ℤ) * x ^ (-6 : ℤ)) x :=
      hasDerivAt_zpow (-5) x (Or.inl hx0)
    have h1 := (((hp1.sub hp3).add (hp5.const_mul 3)).mul (hasDerivAt_stdPdf x)).neg
    refine h1.congr_deriv ?_
    have hz1 : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
    have hz2 : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
    have hz3 : x ^ (-3 : ℤ) = (x ^ 3)⁻¹ := by norm_num [zpow_neg]
    have hz4 : x ^ (-4 : ℤ) = (x ^ 4)⁻¹ := by norm_num [zpow_neg]
    have hz5 : x ^ (-5 : ℤ) = (x ^ 5)⁻¹ := by norm_num [zpow_neg]
    have hz6 : x ^ (-6 : ℤ) = (x ^ 6)⁻¹ := by norm_num [zpow_neg]
    dsimp [g']
    rw [hz1, hz2, hz3, hz4, hz5, hz6]
    push_cast
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have h := ((tendsto_pow_neg_mul_stdPdf_atTop 1).sub (tendsto_pow_neg_mul_stdPdf_atTop 3)).add
      ((tendsto_pow_neg_mul_stdPdf_atTop 5).const_mul 3)
    simpa [g, sub_mul, add_mul, mul_assoc] using h.neg
  have hcont_r : ContinuousWithinAt g (Ici r) r := by
    have hr0 : r ≠ 0 := hr.ne'
    exact (((((continuousAt_id.zpow₀ (-1) (Or.inl hr0)).sub
      (continuousAt_id.zpow₀ (-3) (Or.inl hr0))).add
      (continuousAt_const.mul (continuousAt_id.zpow₀ (-5) (Or.inl hr0)))).mul
      (continuous_gaussianPDFReal 0 1).continuousAt).neg).continuousWithinAt
  have hint_g' : IntegrableOn g' (Ioi r) := by
    refine integrableOn_Ioi_deriv_of_nonneg hcont_r hderiv (fun x hx ↦ ?_) htend
    have hxpos : 0 < x := hr.trans hx
    exact mul_nonneg (by positivity) (gaussianPDFReal_nonneg 0 1 x)
  have hval : ∫ x in Ioi r, g' x = 0 - g r :=
    integral_Ioi_of_hasDerivAt_of_tendsto hcont_r hderiv hint_g' htend
  rw [one_sub_stdPhi_eq_integral_Ioi]
  calc ∫ x in Ioi r, stdPdf x
      ≤ ∫ x in Ioi r, g' x := by
        refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hint_g'
          measurableSet_Ioi fun x hx ↦ ?_
        have hxpos : 0 < x := hr.trans hx
        have hpos6 : 0 ≤ x ^ (-6 : ℤ) := zpow_nonneg hxpos.le _
        dsimp [g']
        nlinarith [gaussianPDFReal_nonneg 0 1 x]
    _ = -g r := by linarith [hval]
    _ = 1 / √(2 * π) * (1 / r - 1 / r ^ 3 + 3 / r ^ 5) * Real.exp (-r ^ 2 / 2) := by
        have hz1 : r ^ (-1 : ℤ) = r⁻¹ := zpow_neg_one r
        have hz3 : r ^ (-3 : ℤ) = (r ^ 3)⁻¹ := by norm_num [zpow_neg]
        have hz5 : r ^ (-5 : ℤ) = (r ^ 5)⁻¹ := by norm_num [zpow_neg]
        simp only [g, neg_neg, hz1, hz3, hz5, stdPdf_eq]
        ring

/-! ### Proposition 6 (`prop:chi-squared-tail`, `prelims.tex:57-64`): Laurent–Massart tail bounds -/

private theorem neg_log_one_sub_two_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1 / 2) :
    -Real.log (1 - 2 * u) - 2 * u ≤ 2 * u ^ 2 / (1 - 2 * u) := by
  let f : ℝ → ℝ := fun x ↦ 2 * x ^ 2 / (1 - 2 * x) + Real.log (1 - 2 * x) + 2 * x
  have hderiv_f : ∀ x ∈ Icc 0 u,
      HasDerivAt f (4 * x ^ 2 / (1 - 2 * x) ^ 2) x := fun x hx ↦ by
    have hx1 : 0 < 1 - 2 * x := by linarith [hx.2]
    have hnum : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by push_cast; ring)
    have hden : HasDerivAt (fun y : ℝ ↦ 1 - 2 * y) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (2 : ℝ))).congr_deriv (by ring)
    have hd1 := hnum.div hden hx1.ne'
    have hd2 := hden.log hx1.ne'
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x :=
      ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by ring)
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    have hne : 1 - 2 * x ≠ 0 := hx1.ne'
    have hsq_ne : (1 - 2 * x) ^ 2 ≠ 0 := pow_ne_zero 2 hne
    rw [eq_div_iff hsq_ne, add_mul, add_mul, div_mul_cancel₀ _ hsq_ne]
    have h2 : -2 / (1 - 2 * x) * (1 - 2 * x) ^ 2 = -2 * (1 - 2 * x) := by
      rw [sq, ← mul_assoc, div_mul_cancel₀ _ hne]
    rw [h2]
    ring
  have hmono : MonotoneOn f (Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x hx ↦ (hderiv_f x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv_f x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hderiv_f x (interior_subset hx)).deriv]
        have hx1 : 0 < 1 - 2 * x := by linarith [(interior_subset hx).2]
        positivity
  have h0 : f 0 ≤ f u := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

private theorem neg_log_one_add_two_le {u : ℝ} (hu0 : 0 ≤ u) :
    -Real.log (1 + 2 * u) + 2 * u ≤ 2 * u ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ 2 * x ^ 2 + Real.log (1 + 2 * x) - 2 * x
  have hderiv_f : ∀ x ∈ Icc 0 u,
      HasDerivAt f (8 * x ^ 2 / (1 + 2 * x)) x := fun x hx ↦ by
    have hx1 : 0 < 1 + 2 * x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).congr_deriv (by push_cast; ring)
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + 2 * y) 2 x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))).congr_deriv (by ring)
    have hd2 := hden.log hx1.ne'
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x :=
      ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by ring)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    have hne : 1 + 2 * x ≠ 0 := hx1.ne'
    rw [eq_div_iff hne, sub_mul, add_mul, div_mul_cancel₀ _ hne]
    ring
  have hmono : MonotoneOn f (Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun x hx ↦ (hderiv_f x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv_f x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hderiv_f x (interior_subset hx)).deriv]
        have hx0 : 0 ≤ x := (interior_subset hx).1
        positivity
  have h0 : f 0 ≤ f u := hmono (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0) hu0
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at h0
  dsimp only [f] at h0
  linarith

/-- **Proposition 6, upper tail (`prop:chi-squared-tail`, `prelims.tex:57-64`, Laurent–Massart)**:
for $\boldsymbol{y} \sim \chi^2(n)$ ($n \ge 1$) and any $t > 0$,
$\Pr[\boldsymbol{y} - n \ge 2\sqrt{nt} + 2t] \le e^{-t}$. -/
theorem chiSquared_upper_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.chiSquaredMeasure n).real
      {y | 2 * √((n : ℝ) * t) + 2 * t ≤ y - (n : ℝ)} ≤ Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  let sn := √(n : ℝ)
  let st := √t
  have hsn_pos : 0 < sn := Real.sqrt_pos.2 hn_pos
  have hst_pos : 0 < st := Real.sqrt_pos.2 ht
  let u : ℝ := st / (sn + 2 * st)
  have hu_pos : 0 < u := div_pos hst_pos (by positivity)
  have hu_lt : u < 2⁻¹ := by
    dsimp [u]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hint : Integrable (fun y : ℝ ↦ Real.exp (u * y))
      (TauCeti.Probability.chiSquaredMeasure n) := by
    change u ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure n)
    rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hn_pos]
    simpa [one_div] using hu_lt
  have hsub : {y : ℝ | 2 * √((n : ℝ) * t) + 2 * t ≤ y - (n : ℝ)} =
      {y : ℝ | (n : ℝ) + 2 * √((n : ℝ) * t) + 2 * t ≤ y} := by
    ext y
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hsub]
  refine (ProbabilityTheory.measure_ge_le_exp_cgf
    ((n : ℝ) + 2 * √((n : ℝ) * t) + 2 * t) hu_pos.le hint).trans ?_
  have hcgf_id : cgf (fun y : ℝ ↦ y) (TauCeti.Probability.chiSquaredMeasure n) u =
      cgf id (TauCeti.Probability.chiSquaredMeasure n) u := rfl
  rw [hcgf_id, TauCeti.Probability.cgf_id_chiSquaredMeasure hn_pos.le hu_lt, Real.exp_le_exp]
  have h12u : 1 - 2 * u = sn / (sn + 2 * st) := by
    dsimp [u]
    field_simp
    ring
  have hlog := neg_log_one_sub_two_le hu_pos.le (by simpa [one_div] using hu_lt)
  have hmul : -((n : ℝ) / 2) * Real.log (1 - 2 * u) ≤
      (n : ℝ) * u + (n : ℝ) * u ^ 2 / (1 - 2 * u) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) / 2 by positivity)
    have h2 : (n : ℝ) / 2 * (2 * u ^ 2 / (1 - 2 * u)) = (n : ℝ) * u ^ 2 / (1 - 2 * u) := by ring
    linarith
  have hnt : √((n : ℝ) * t) = sn * st := Real.sqrt_mul hn_pos.le t
  have hsn2 : sn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hst2 : st ^ 2 = t := Real.sq_sqrt ht.le
  calc -u * ((n : ℝ) + 2 * √((n : ℝ) * t) + 2 * t) + -((n : ℝ) / 2) * Real.log (1 - 2 * u)
      ≤ -u * ((n : ℝ) + 2 * (sn * st) + 2 * t) +
          ((n : ℝ) * u + (n : ℝ) * u ^ 2 / (1 - 2 * u)) := by
        rw [hnt]
        linarith
    _ = -t := by
        rw [h12u]
        dsimp [u]
        rw [← hsn2, ← hst2]
        field_simp
        ring

/-- **Proposition 6, lower tail (`prop:chi-squared-tail`, `prelims.tex:57-64`, Laurent–Massart)**:
for $\boldsymbol{y} \sim \chi^2(n)$ ($n \ge 1$) and any $t > 0$,
$\Pr[\boldsymbol{y} - n \le -2\sqrt{nt}] \le e^{-t}$. -/
theorem chiSquared_lower_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    (TauCeti.Probability.chiSquaredMeasure n).real
      {y | y - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} ≤ Real.exp (-t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure n) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  let sn := √(n : ℝ)
  let st := √t
  have hsn_pos : 0 < sn := Real.sqrt_pos.2 hn_pos
  have hst_pos : 0 < st := Real.sqrt_pos.2 ht
  let u : ℝ := st / sn
  have hu_pos : 0 < u := div_pos hst_pos hsn_pos
  have hneg_lt : -u < 2⁻¹ := by linarith
  have hint : Integrable (fun y : ℝ ↦ Real.exp (u * -y))
      (TauCeti.Probability.chiSquaredMeasure n) := by
    have hmem : -u ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure n) := by
      rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hn_pos]
      simpa [one_div] using hneg_lt
    simpa [integrableExpSet, mul_neg, neg_mul] using hmem
  have hsub : {y : ℝ | y - (n : ℝ) ≤ -2 * √((n : ℝ) * t)} =
      {y : ℝ | 2 * √((n : ℝ) * t) - (n : ℝ) ≤ -y} := by
    ext y
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hsub]
  refine (ProbabilityTheory.measure_ge_le_exp_cgf
    (2 * √((n : ℝ) * t) - (n : ℝ)) hu_pos.le hint).trans ?_
  have hcgf : cgf (fun y : ℝ ↦ -y) (TauCeti.Probability.chiSquaredMeasure n) u =
      cgf id (TauCeti.Probability.chiSquaredMeasure n) (-u) := by
    simp [cgf, mgf, mul_neg, neg_mul]
  rw [hcgf, TauCeti.Probability.cgf_id_chiSquaredMeasure hn_pos.le hneg_lt, Real.exp_le_exp]
  have h12u : 1 - 2 * (-u) = 1 + 2 * u := by ring
  rw [h12u]
  have hlog := neg_log_one_add_two_le hu_pos.le
  have hmul : -((n : ℝ) / 2) * Real.log (1 + 2 * u) ≤ -(n : ℝ) * u + (n : ℝ) * u ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) / 2 by positivity)
    linarith
  have hnt : √((n : ℝ) * t) = sn * st := Real.sqrt_mul hn_pos.le t
  have hsn2 : sn ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hst2 : st ^ 2 = t := Real.sq_sqrt ht.le
  calc -u * (2 * √((n : ℝ) * t) - (n : ℝ)) + -((n : ℝ) / 2) * Real.log (1 + 2 * u)
      ≤ -u * (2 * (sn * st) - (n : ℝ)) + (-(n : ℝ) * u + (n : ℝ) * u ^ 2) := by
        rw [hnt]
        linarith
    _ = -t := by
        dsimp [u]
        rw [← hsn2, ← hst2]
        field_simp
        ring

/-! ### Gamma ratio, chi-squared lower-window anti-concentration, and Lemma 4 (`prelims.tex:21`) -/

private theorem double_factorial_identity :
    ∀ k : ℕ, ((2 * k)! : ℝ) = 2 ^ k * (k ! : ℝ) * ∏ j ∈ range k, (2 * (j : ℝ) + 1)
  | 0 => by simp
  | k + 1 => by
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ k,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        double_factorial_identity k, Finset.prod_range_succ, pow_succ]
      push_cast
      ring

private theorem gamma_ratio_nat (a : ℝ) (ha : 0 < a) :
    ∀ k : ℕ, 2 ^ (k : ℝ) * Real.Gamma (a + k) / Real.Gamma a =
      ∏ j ∈ range k, (2 * a + 2 * (j : ℝ))
  | 0 => by simp [(Real.Gamma_pos_of_pos ha).ne']
  | k + 1 => by
      have hak : 0 < a + (k : ℝ) := by positivity
      have hstep : a + ((k + 1 : ℕ) : ℝ) = (a + (k : ℝ)) + 1 := by push_cast; ring
      rw [hstep, Real.Gamma_add_one hak.ne', Finset.prod_range_succ,
        show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl,
        Real.rpow_add_one two_ne_zero]
      have ih := gamma_ratio_nat a ha k
      calc 2 ^ (k : ℝ) * 2 * ((a + (k : ℝ)) * Real.Gamma (a + (k : ℝ))) / Real.Gamma a
          = (2 ^ (k : ℝ) * Real.Gamma (a + (k : ℝ)) / Real.Gamma a) *
              (2 * a + 2 * (k : ℝ)) := by ring
        _ = (∏ j ∈ range k, (2 * a + 2 * (j : ℝ))) * (2 * a + 2 * (k : ℝ)) := by rw [ih]

private theorem integral_pow_chiSquaredMeasure {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∫ y : ℝ, y ^ k ∂TauCeti.Probability.chiSquaredMeasure d =
      ∏ j ∈ range k, (d + 2 * (j : ℝ)) := by
  have heq : (fun y : ℝ ↦ y ^ k) = fun y : ℝ ↦ y ^ (k : ℝ) :=
    funext fun y ↦ (Real.rpow_natCast y k).symm
  rw [heq, TauCeti.Probability.integral_rpow_chiSquaredMeasure hd
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : -(d / 2) < (k : ℝ)),
    gamma_ratio_nat (d / 2) (half_pos hd) k]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

private theorem integrable_pow_chiSquaredMeasure {d : ℝ} (hd : 0 < d) (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k) (TauCeti.Probability.chiSquaredMeasure d) := by
  have heq : (fun y : ℝ ↦ y ^ k) = fun y : ℝ ↦ y ^ (k : ℝ) :=
    funext fun y ↦ (Real.rpow_natCast y k).symm
  rw [heq, TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Uniform lower-window anti-concentration for $\chi^2(n)$ ($n \ge 1$): with probability at
least $\frac{1}{10368}$, a draw $Y \sim \chi^2(n)$ falls in $[n - 144\sqrt{n},\, n]$. -/
theorem chiSquared_lower_window_prob_ge {n : ℕ} (hn : 1 ≤ n) :
    (1 / 10368 : ℝ) ≤ (TauCeti.Probability.chiSquaredMeasure n).real
      {y | (n : ℝ) - 144 * √(n : ℝ) ≤ y ∧ y ≤ (n : ℝ)} := by
  let m : ℝ := (n : ℝ)
  let μ := TauCeti.Probability.chiSquaredMeasure m
  have hn_pos : (0 : ℝ) < m := Nat.cast_pos.2 hn
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hn_pos.le
  have hm1 : 1 ≤ m := Nat.one_le_cast.2 hn
  have hi1 := integrable_pow_chiSquaredMeasure (d := m) hn_pos 1
  have hi2 := integrable_pow_chiSquaredMeasure (d := m) hn_pos 2
  have hi3 := integrable_pow_chiSquaredMeasure (d := m) hn_pos 3
  have hi4 := integrable_pow_chiSquaredMeasure (d := m) hn_pos 4
  have hm_int : ∫ y, y ∂μ = m := by
    have h := integral_pow_chiSquaredMeasure (d := m) hn_pos 1
    simpa [Finset.prod_range_succ] using h
  have hm2_int : ∫ y, y ^ 2 ∂μ = m * (m + 2) := by
    rw [integral_pow_chiSquaredMeasure (d := m) hn_pos 2]
    simp [Finset.prod_range_succ]
  have hm3_int : ∫ y, y ^ 3 ∂μ = m * (m + 2) * (m + 4) := by
    rw [integral_pow_chiSquaredMeasure (d := m) hn_pos 3]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, mul_zero, add_zero,
      one_mul, Nat.cast_one, mul_one, Nat.cast_ofNat]
    ring
  have hm4_int : ∫ y, y ^ 4 ∂μ = m * (m + 2) * (m + 4) * (m + 6) := by
    rw [integral_pow_chiSquaredMeasure (d := m) hn_pos 4]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, mul_zero, add_zero,
      one_mul, Nat.cast_one, mul_one, Nat.cast_ofNat]
    ring
  have hi_id : Integrable (fun y : ℝ ↦ y) μ := by simpa using hi1
  have hw2_int : Integrable (fun y : ℝ ↦ (y - m) ^ 2) μ := by
    have heq : (fun y : ℝ ↦ (y - m) ^ 2) = fun y ↦ (y ^ 2 - 2 * m * y) + m ^ 2 :=
      funext fun y ↦ by ring
    rw [heq]
    exact (hi2.sub (hi_id.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hw2_val : ∫ y, (y - m) ^ 2 ∂μ = 2 * m := by
    have heq : (fun y : ℝ ↦ (y - m) ^ 2) = fun y ↦ (y ^ 2 - 2 * m * y) + m ^ 2 :=
      funext fun y ↦ by ring
    have h1 : Integrable (fun y : ℝ ↦ y ^ 2 - 2 * m * y) μ := hi2.sub (hi_id.const_mul (2 * m))
    rw [heq, integral_add h1 (integrable_const (m ^ 2)),
      integral_sub hi2 (hi_id.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hm2_int, hm_int]
    ring
  have hw4_int : Integrable (fun y : ℝ ↦ (y - m) ^ 4) μ := by
    have heq : (fun y : ℝ ↦ (y - m) ^ 4) =
        fun y ↦ (((y ^ 4 - 4 * m * y ^ 3) + 6 * m ^ 2 * y ^ 2) - 4 * m ^ 3 * y) + m ^ 4 :=
      funext fun y ↦ by ring
    rw [heq]
    exact (((hi4.sub (hi3.const_mul (4 * m))).add (hi2.const_mul (6 * m ^ 2))).sub
      (hi_id.const_mul (4 * m ^ 3))).add (integrable_const (m ^ 4))
  have hw4_val : ∫ y, (y - m) ^ 4 ∂μ ≤ 60 * m ^ 2 := by
    have heq : (fun y : ℝ ↦ (y - m) ^ 4) =
        fun y ↦ (((y ^ 4 - 4 * m * y ^ 3) + 6 * m ^ 2 * y ^ 2) - 4 * m ^ 3 * y) + m ^ 4 :=
      funext fun y ↦ by ring
    have h1 : Integrable (fun y : ℝ ↦ y ^ 4 - 4 * m * y ^ 3) μ :=
      hi4.sub (hi3.const_mul (4 * m))
    have h2 : Integrable (fun y : ℝ ↦ (y ^ 4 - 4 * m * y ^ 3) + 6 * m ^ 2 * y ^ 2) μ :=
      h1.add (hi2.const_mul (6 * m ^ 2))
    have h3 : Integrable
        (fun y : ℝ ↦ ((y ^ 4 - 4 * m * y ^ 3) + 6 * m ^ 2 * y ^ 2) - 4 * m ^ 3 * y) μ :=
      h2.sub (hi_id.const_mul (4 * m ^ 3))
    rw [heq, integral_add h3 (integrable_const (m ^ 4)),
      integral_sub h2 (hi_id.const_mul (4 * m ^ 3)),
      integral_add h1 (hi2.const_mul (6 * m ^ 2)),
      integral_sub hi4 (hi3.const_mul (4 * m)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hm4_int, hm3_int, hm2_int, hm_int]
    nlinarith
  have hw_abs_int : Integrable (fun y : ℝ ↦ |y - m|) μ := by
    have hi_id : Integrable (fun y : ℝ ↦ y) μ := by simpa using hi1
    exact (hi_id.sub (integrable_const m)).abs
  have hsm_pos : 0 < √m := Real.sqrt_pos.2 hn_pos
  have hsm_sq : √m ^ 2 = m := Real.sq_sqrt hn_pos.le
  -- Pointwise: `(y - m)^2 ≤ 6 √m |y - m| + (y - m)^4 / (36 m)`
  have hl1_lb : √m / 18 ≤ ∫ y, |y - m| ∂μ := by
    have hpt : ∀ y : ℝ, (y - m) ^ 2 ≤ 6 * √m * |y - m| + (y - m) ^ 4 / (36 * m) := fun y ↦ by
      by_cases h : |y - m| ≤ 6 * √m
      · have h1 : (y - m) ^ 2 ≤ 6 * √m * |y - m| := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (y - m)]
        have h2 : 0 ≤ (y - m) ^ 4 / (36 * m) := by positivity
        linarith
      · push Not at h
        have hsq : 36 * m ≤ (y - m) ^ 2 := by
          have := mul_self_le_mul_self (by positivity) h.le
          rw [abs_mul_abs_self] at this
          calc 36 * m = (6 * √m) * (6 * √m) := by nlinarith [hsm_sq]
            _ ≤ (y - m) ^ 2 := by simpa [sq] using this
        have h1 : (y - m) ^ 2 ≤ (y - m) ^ 4 / (36 * m) := by
          rw [le_div_iff₀ (by positivity)]
          calc (y - m) ^ 2 * (36 * m) ≤ (y - m) ^ 2 * (y - m) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
            _ = (y - m) ^ 4 := by ring
        have h2 : 0 ≤ 6 * √m * |y - m| := by positivity
        linarith
    have hint_rhs : Integrable (fun y : ℝ ↦ 6 * √m * |y - m| + (y - m) ^ 4 / (36 * m)) μ :=
      (hw_abs_int.const_mul (6 * √m)).add (hw4_int.div_const (36 * m))
    have hmono := integral_mono hw2_int hint_rhs hpt
    rw [hw2_val, integral_add (hw_abs_int.const_mul _) (hw4_int.div_const _),
      integral_const_mul, integral_div] at hmono
    have h4div : (∫ y, (y - m) ^ 4 ∂μ) / (36 * m) ≤ 5 * m / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hcomb : m / 3 ≤ 6 * √m * ∫ y, |y - m| ∂μ := by linarith
    rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 18)]
    nlinarith [hsm_sq]
  -- `∫ max(m - y, 0) = (1 / 2) ∫ |y - m|` since `∫ (y - m) = 0`
  have hneg_part : √m / 36 ≤ ∫ y, max (m - y) 0 ∂μ := by
    have heq : (fun y : ℝ ↦ max (m - y) 0) = fun y ↦ (1 / 2 : ℝ) * (|y - m| - (y - m)) := by
      funext y
      by_cases h : y ≤ m
      · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [max_eq_right (by linarith), abs_of_pos (by linarith)]
        ring
    have hsub1 : ∫ y, (|y - m| - (y - m)) ∂μ = ∫ y, |y - m| ∂μ - ∫ y, (y - m) ∂μ :=
      integral_sub hw_abs_int (hi_id.sub (integrable_const m))
    have hsub2 : ∫ y, (y - m) ∂μ = 0 := by
      rw [integral_sub hi_id (integrable_const m), hm_int, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    rw [heq, integral_const_mul, hsub1, hsub2, sub_zero]
    linarith
  -- Upper bound `max(m - y, 0)` on `[m - 144 √m, m]` vs `< m - 144 √m`
  set S : Set ℝ := {y | m - 144 * √m ≤ y ∧ y ≤ m}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  have hpt2 : ∀ y : ℝ, max (m - y) 0 ≤
      144 * √m * S.indicator (1 : ℝ → ℝ) y + (y - m) ^ 2 / (144 * √m) := fun y ↦ by
    by_cases hy1 : m < y
    · rw [max_eq_right (by linarith)]
      have h1 : 0 ≤ 144 * √m * S.indicator (1 : ℝ → ℝ) y :=
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
      positivity
    · push Not at hy1
      rw [max_eq_left (by linarith)]
      by_cases hy2 : m - 144 * √m ≤ y
      · have hyS : y ∈ S := ⟨hy2, hy1⟩
        rw [indicator_of_mem hyS, Pi.one_apply, mul_one]
        have : 0 ≤ (y - m) ^ 2 / (144 * √m) := by positivity
        linarith
      · push Not at hy2
        have h1 : m - y ≤ (y - m) ^ 2 / (144 * √m) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have h2 : 0 ≤ 144 * √m * S.indicator (1 : ℝ → ℝ) y :=
          mul_nonneg (by positivity) (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
        linarith
  have hi_max : Integrable (fun y : ℝ ↦ max (m - y) 0) μ :=
    ((integrable_const m).sub hi_id).sup (integrable_const 0)
  have hi_ind : Integrable (fun y : ℝ ↦ 144 * √m * S.indicator (1 : ℝ → ℝ) y) μ :=
    ((integrable_const (1 : ℝ)).indicator hSm).const_mul (144 * √m)
  have hint_rhs2 : Integrable
      (fun y : ℝ ↦ 144 * √m * S.indicator (1 : ℝ → ℝ) y + (y - m) ^ 2 / (144 * √m)) μ :=
    hi_ind.add (hw2_int.div_const (144 * √m))
  have hmono2 := integral_mono hi_max hint_rhs2 hpt2
  rw [integral_add hi_ind (hw2_int.div_const _), integral_const_mul,
    integral_indicator_one hSm, integral_div, hw2_val] at hmono2
  have htail_div : 2 * m / (144 * √m) = √m / 72 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [hsm_sq]
  rw [htail_div] at hmono2
  have hfin : √m / 72 ≤ 144 * √m * μ.real S := by linarith
  have hdiv := (div_le_iff₀' (by positivity : 0 < 144 * √m)).2 hfin
  calc (1 / 10368 : ℝ) = (√m / 72) / (144 * √m) := by
        rw [div_eq_div_iff (by norm_num) (by positivity)]
        ring
    _ ≤ μ.real S := hdiv

/-- Exact even moment of a linear projection of a uniform unit vector on $\mathbb{S}^{n-1}$:
$\mathbb{E}_{u \sim \mathbb{S}^{n-1}}[\langle v, u \rangle^{2k}] =
\prod_{j=0}^{k-1} \frac{2j + 1}{n + 2j}$ for unit $v$. -/
theorem integral_pow_even_inner_uniformSphere {n : ℕ} (hn : 1 ≤ n) {v : Euc n} (hv : ‖v‖ = 1)
    (k : ℕ) :
    ∫ u : sphere (0 : Euc n) 1, ⟪v, (u : Euc n)⟫ ^ (2 * k)
      ∂TauCeti.Probability.uniformSphereMeasure (Euc n) =
      (∏ j ∈ range k, (2 * (j : ℝ) + 1)) / ∏ j ∈ range k, ((n : ℝ) + 2 * (j : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hfin : Module.finrank ℝ (Euc n) = n := finrank_euclideanSpace_fin
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure n 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hn_pos.le zero_lt_one
  let e₀ : sphere (0 : Euc n) 1 := ⟨v, by simp [hv]⟩
  have hae_ne : ∀ᵐ x ∂stdGaussian (Euc n), x ≠ 0 := by
    let i0 : Fin n := ⟨0, hn⟩
    have hmp := measurePreserving_toLp_pi_gaussianReal (Fin n)
    have hnull : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) {y | y i0 = 0} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have hpre : (Function.eval i0) ⁻¹' ({0} : Set ℝ) = {y : Fin n → ℝ | y i0 = 0} := rfl
      rw [← hpre, (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i0).measure_preimage
        (measurableSet_singleton 0).nullMeasurableSet]
      exact measure_singleton 0
    rw [ae_iff]
    have hzero : stdGaussian (Euc n) {0} = 0 := by
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable (measurableSet_singleton 0)]
      refine measure_mono_null (fun y hy ↦ ?_) hnull
      have hy0 : WithLp.toLp 2 y = 0 := hy
      exact congrFun (congrArg WithLp.ofLp hy0) i0
    simpa using hzero
  have hpolar : ∫ x : Euc n, ⟪v, x⟫ ^ (2 * k) ∂stdGaussian (Euc n) =
      (∫ u : sphere (0 : Euc n) 1, ⟪v, (u : Euc n)⟫ ^ (2 * k)
        ∂TauCeti.Probability.uniformSphereMeasure (Euc n)) *
      ∫ r : ℝ, r ^ (2 * k) ∂TauCeti.Probability.chiMeasure n 1 := by
    have hcongr : (fun x : Euc n ↦ ⟪v, x⟫ ^ (2 * k)) =ᵐ[stdGaussian (Euc n)]
        fun x ↦ ⟪v, (TauCeti.sphereDirection e₀ x : Euc n)⟫ ^ (2 * k) * ‖x‖ ^ (2 * k) := by
      filter_upwards [hae_ne] with x hx
      have hdir : (TauCeti.sphereDirection e₀ x : Euc n) = ‖x‖⁻¹ • x :=
        TauCeti.coe_sphereDirection_of_ne_zero e₀ hx
      have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      rw [hdir, real_inner_smul_right, mul_pow, inv_pow, mul_right_comm,
        inv_mul_cancel₀ (pow_ne_zero _ hnx), one_mul]
    rw [integral_congr_ae hcongr]
    let Φ : Euc n → sphere (0 : Euc n) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e₀ x, ‖x‖)
    have hΦm : Measurable Φ := (TauCeti.measurable_sphereDirection e₀).prodMk measurable_norm
    have hlaw : (stdGaussian (Euc n)).map Φ =
        (TauCeti.Probability.uniformSphereMeasure (Euc n)).prod
          (TauCeti.Probability.chiMeasure n 1) := by
      simpa [Φ, hfin] using TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀
    let g_prod : sphere (0 : Euc n) 1 × ℝ → ℝ :=
      fun p ↦ ⟪v, (p.1 : Euc n)⟫ ^ (2 * k) * p.2 ^ (2 * k)
    have hg_asm : AEStronglyMeasurable g_prod ((stdGaussian (Euc n)).map Φ) :=
      (Continuous.aestronglyMeasurable (by fun_prop))
    have hmap_int := (integral_map hΦm.aemeasurable hg_asm).symm
    refine hmap_int.trans ?_
    rw [hlaw]
    exact integral_prod_mul (f := fun u : sphere (0 : Euc n) 1 ↦ ⟪v, (u : Euc n)⟫ ^ (2 * k))
      (g := fun r : ℝ ↦ r ^ (2 * k))
  have hlhs : ∫ x : Euc n, ⟪v, x⟫ ^ (2 * k) ∂stdGaussian (Euc n) =
      ∏ j ∈ range k, (2 * (j : ℝ) + 1) := by
    have h1 : (stdGaussian (Euc n)).map (fun x ↦ ⟪v, x⟫ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure 1 := by
      have hm : (fun x : Euc n ↦ ⟪v, x⟫ ^ 2) = (fun y : ℝ ↦ y ^ 2) ∘ fun x ↦ ⟪v, x⟫ := rfl
      rw [hm, ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_inner,
        show ‖v‖₊ ^ 2 = (1 : ℝ≥0) from NNReal.eq (by simp [hv]),
        TauCeti.Probability.gaussianReal_map_sq]
    have hφ1 : Measurable fun x : Euc n ↦ ⟪v, x⟫ ^ 2 := by fun_prop
    have hmap1 := (integral_map (μ := stdGaussian (Euc n))
      (f := fun s : ℝ ↦ s ^ k) hφ1.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))).symm
    have hpow : (∫ x : Euc n, ⟪v, x⟫ ^ (2 * k) ∂stdGaussian (Euc n)) =
        ∫ x : Euc n, (⟪v, x⟫ ^ 2) ^ k ∂stdGaussian (Euc n) := by
      simp_rw [← pow_mul]
    rw [hpow, hmap1, h1, integral_pow_chiSquaredMeasure zero_lt_one k]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hrhs : ∫ r : ℝ, r ^ (2 * k) ∂TauCeti.Probability.chiMeasure n 1 =
      ∏ j ∈ range k, ((n : ℝ) + 2 * (j : ℝ)) := by
    have hchi : (TauCeti.Probability.chiMeasure n 1).map (fun r ↦ r ^ 2) =
        TauCeti.Probability.chiSquaredMeasure n := by
      simpa using TauCeti.Probability.chiMeasure_map_sq (k := (n : ℝ)) zero_lt_one
    have hφ2 : Measurable fun r : ℝ ↦ r ^ 2 := by fun_prop
    have hmap2 := (integral_map (μ := TauCeti.Probability.chiMeasure n 1)
      (f := fun s : ℝ ↦ s ^ k) hφ2.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))).symm
    have hpow : (∫ r : ℝ, r ^ (2 * k) ∂TauCeti.Probability.chiMeasure n 1) =
        ∫ r : ℝ, (r ^ 2) ^ k ∂TauCeti.Probability.chiMeasure n 1 := by
      simp_rw [← pow_mul]
    rw [hpow, hmap2, hchi, integral_pow_chiSquaredMeasure hn_pos k]
  have hpos_prod : 0 < ∏ j ∈ range k, ((n : ℝ) + 2 * (j : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  rw [hlhs, hrhs] at hpolar
  exact (eq_div_iff hpos_prod.ne').2 hpolar.symm

private theorem sum_pow_div_factorial_le_exp {z : ℝ} (hz : 0 ≤ z) :
    ∀ M : ℕ, ∑ k ∈ range M, z ^ k / (k ! : ℝ) ≤ Real.exp z
  | 0 => by simp [(Real.exp_pos z).le]
  | M + 1 => by
      exact Real.sum_le_exp_of_nonneg hz (M + 1)

private theorem abs_exp_sub_sum_le {T : ℝ} (hT : 0 ≤ T) :
    ∀ d : ℕ, ∀ x : ℝ, |x| ≤ T →
      |Real.exp x - ∑ m ∈ range d, x ^ m / (m ! : ℝ)| ≤ Real.exp T * |x| ^ d / (d ! : ℝ)
  | 0, x, hx => by
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, mul_one, div_one, abs_of_pos (Real.exp_pos x), Real.exp_le_exp]
      exact (le_abs_self x).trans hx
  | d + 1, x, hx => by
      let R : ℕ → ℝ → ℝ := fun k z ↦ Real.exp z - ∑ m ∈ range k, z ^ m / (m ! : ℝ)
      have hderiv_R : ∀ z : ℝ, HasDerivAt (R (d + 1)) (R d z) z := fun z ↦ by
        have hsum : (fun w : ℝ ↦ ∑ m ∈ range (d + 1), w ^ m / (m ! : ℝ)) =
            fun w ↦ 1 + ∑ m ∈ range d, w ^ (m + 1) / ((m + 1)! : ℝ) := by
          funext w
          rw [Finset.sum_range_succ']
          simp [add_comm]
        have h1 : HasDerivAt (fun w : ℝ ↦ ∑ m ∈ range d, w ^ (m + 1) / ((m + 1)! : ℝ))
            (∑ m ∈ range d, z ^ m / (m ! : ℝ)) z := by
          refine HasDerivAt.fun_sum fun m _ ↦ ?_
          refine ((hasDerivAt_pow (m + 1) z).div_const ((m + 1)! : ℝ)).congr_deriv ?_
          simp only [Nat.add_sub_cancel]
          rw [Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity)]
        have h2 : HasDerivAt (fun w : ℝ ↦ ∑ m ∈ range (d + 1), w ^ m / (m ! : ℝ))
            (∑ m ∈ range d, z ^ m / (m ! : ℝ)) z := by
          rw [hsum]
          exact ((hasDerivAt_const z (1 : ℝ)).add h1).congr_deriv (zero_add _)
        exact (Real.hasDerivAt_exp z).sub h2
      have hbound_pos : ∀ s : ℝ, |s| = 1 → ∀ y : ℝ, 0 ≤ y → y ≤ T →
          s * R (d + 1) y ≤ Real.exp T * y ^ (d + 1) / ((d + 1)! : ℝ) ∧
            s * R (d + 1) (-y) ≤ Real.exp T * y ^ (d + 1) / ((d + 1)! : ℝ) := by
        intro s hs y hy0 hyT
        have h1 : MonotoneOn (fun w : ℝ ↦ Real.exp T * w ^ (d + 1) / ((d + 1)! : ℝ) -
            s * R (d + 1) w) (Icc 0 y) := by
          have hdw_all : ∀ w : ℝ, HasDerivAt
              (fun u : ℝ ↦ Real.exp T * u ^ (d + 1) / ((d + 1)! : ℝ) - s * R (d + 1) u)
              (Real.exp T * w ^ d / (d ! : ℝ) - s * R d w) w := fun w ↦ by
            refine (((hasDerivAt_pow (d + 1) w).const_mul (Real.exp T) |>.div_const _).sub
              ((hderiv_R w).const_mul s)).congr_deriv ?_
            simp only [Nat.add_sub_cancel]
            rw [Nat.factorial_succ, Nat.cast_mul]
            field_simp
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
            (fun w _ ↦ (hdw_all w).continuousAt.continuousWithinAt)
            (fun w _ ↦ (hdw_all w).differentiableAt.differentiableWithinAt) fun w hw ↦ ?_
          rw [interior_Icc] at hw
          rw [(hdw_all w).deriv]
          have hih := abs_exp_sub_sum_le hT d w (by rw [abs_of_pos hw.1]; exact hw.2.le.trans hyT)
          have hsR : s * R d w ≤ |R d w| := by
            calc s * R d w ≤ |s * R d w| := le_abs_self _
              _ = |R d w| := by rw [abs_mul, hs, one_mul]
          rw [abs_of_pos hw.1] at hih
          linarith
        have h2 : MonotoneOn (fun w : ℝ ↦ Real.exp T * w ^ (d + 1) / ((d + 1)! : ℝ) -
            s * R (d + 1) (-w)) (Icc 0 y) := by
          have hdw_all : ∀ w : ℝ, HasDerivAt
              (fun u : ℝ ↦ Real.exp T * u ^ (d + 1) / ((d + 1)! : ℝ) - s * R (d + 1) (-u))
              (Real.exp T * w ^ d / (d ! : ℝ) + s * R d (-w)) w := fun w ↦ by
            refine (((hasDerivAt_pow (d + 1) w).const_mul (Real.exp T) |>.div_const _).sub
              (((hderiv_R (-w)).comp w (hasDerivAt_neg w)).const_mul s)).congr_deriv ?_
            simp only [Nat.add_sub_cancel]
            rw [Nat.factorial_succ, Nat.cast_mul]
            field_simp; ring
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
            (fun w _ ↦ (hdw_all w).continuousAt.continuousWithinAt)
            (fun w _ ↦ (hdw_all w).differentiableAt.differentiableWithinAt) fun w hw ↦ ?_
          rw [interior_Icc] at hw
          rw [(hdw_all w).deriv]
          have hih := abs_exp_sub_sum_le hT d (-w)
            (by rw [abs_neg, abs_of_pos hw.1]; exact hw.2.le.trans hyT)
          have hsR : -|R d (-w)| ≤ s * R d (-w) := by
            have := neg_abs_le (s * R d (-w))
            rwa [abs_mul, hs, one_mul] at this
          rw [abs_neg, abs_of_pos hw.1] at hih
          linarith
        have hR0 : R (d + 1) 0 = 0 := by simp [R, Finset.sum_range_succ']
        have hp := h1 (left_mem_Icc.2 hy0) (right_mem_Icc.2 hy0) hy0
        have hm := h2 (left_mem_Icc.2 hy0) (right_mem_Icc.2 hy0) hy0
        simp only [zero_pow (Nat.succ_ne_zero d), mul_zero, zero_div, neg_zero, hR0,
          sub_zero] at hp hm
        exact ⟨by linarith, by linarith⟩
      change |R (d + 1) x| ≤ _
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx ⊢
        exact abs_le.2 ⟨by linarith [(hbound_pos (-1) (by norm_num) x hx0 hx).1],
          by simpa using (hbound_pos 1 (by norm_num) x hx0 hx).1⟩
      · have hnx : 0 ≤ -x := by linarith
        have hnxT : -x ≤ T := by rwa [abs_of_nonpos hx0] at hx
        rw [abs_of_nonpos hx0]
        refine abs_le.2 ⟨?_, ?_⟩
        · have := (hbound_pos (-1) (by norm_num) (-x) hnx hnxT).2
          rw [neg_neg] at this
          linarith
        · have := (hbound_pos 1 (by norm_num) (-x) hnx hnxT).2
          simpa using this

private theorem even_sum_cosh_identity (x : ℝ) :
    ∀ M : ℕ, ∑ m ∈ range (2 * M), (x ^ m + (-x) ^ m) / (2 * (m ! : ℝ)) =
      ∑ k ∈ range M, x ^ (2 * k) / ((2 * k)! : ℝ)
  | 0 => by simp
  | M + 1 => by
      have h2M : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
      rw [h2M, Finset.sum_range_succ, Finset.sum_range_succ, even_sum_cosh_identity x M,
        Finset.sum_range_succ]
      have heven : (-x) ^ (2 * M) = x ^ (2 * M) := by rw [pow_mul, pow_mul, neg_sq]
      have hodd : (-x) ^ (2 * M + 1) = -(x ^ (2 * M + 1)) := by
        rw [pow_succ, pow_succ, heven]
        ring
      rw [heven, hodd]
      ring

private theorem integral_exp_inner_uniformSphere_le {n : ℕ} (hn : 1 ≤ n) {v : Euc n}
    (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u : sphere (0 : Euc n) 1, Real.exp (t * ⟪v, (u : Euc n)⟫)
      ∂TauCeti.Probability.uniformSphereMeasure (Euc n) ≤
      Real.exp (t ^ 2 / (2 * (n : ℝ))) := by
  set μ := TauCeti.Probability.uniformSphereMeasure (Euc n)
  have : Nontrivial (Euc n) := ⟨⟨v, 0, fun h ↦ by simp [h] at hv⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- Negation symmetry `u ↦ -u` gives `∫ exp(t ⟪v, u⟫) = ∫ (exp(t ⟪v, u⟫) + exp(-t ⟪v, u⟫)) / 2`
  let negSph : sphere (0 : Euc n) 1 → sphere (0 : Euc n) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
  have hmap_neg : μ.map negSph = μ := (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have hint_pos : Integrable (fun u : sphere (0 : Euc n) 1 ↦ Real.exp (t * ⟪v,
    (u : Euc n)⟫)) μ := by
    simpa [real_inner_smul_left] using
      TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (t • v)
  have hint_neg : Integrable (fun u : sphere (0 : Euc n) 1 ↦
      Real.exp (-(t * ⟪v, (u : Euc n)⟫))) μ := by
    simpa [real_inner_smul_left, neg_mul] using
      TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure ((-t) • v)
  have hsymm : ∫ u : sphere (0 : Euc n) 1, Real.exp (-(t * ⟪v, (u : Euc n)⟫)) ∂μ =
      ∫ u : sphere (0 : Euc n) 1, Real.exp (t * ⟪v, (u : Euc n)⟫) ∂μ := by
    conv_rhs => rw [← hmap_neg]
    rw [integral_map ((LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _).aemeasurable
      (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp [Subtype.map_coe, inner_neg_right, mul_neg]
  have hcosh_eq : ∫ u : sphere (0 : Euc n) 1, Real.exp (t * ⟪v, (u : Euc n)⟫) ∂μ =
      ∫ u : sphere (0 : Euc n) 1,
        (Real.exp (t * ⟪v, (u : Euc n)⟫) + Real.exp (-(t * ⟪v, (u : Euc n)⟫))) / 2 ∂μ := by
    rw [integral_div, integral_add hint_pos hint_neg, hsymm]
    ring
  -- Bound via degree-`2M` Taylor expansion for arbitrary `M`
  have hbound_M : ∀ M : ℕ, ∫ u : sphere (0 : Euc n) 1, Real.exp (t * ⟪v, (u : Euc n)⟫) ∂μ ≤
      Real.exp (t ^ 2 / (2 * (n : ℝ))) + Real.exp t * t ^ (2 * M) / ((2 * M)! : ℝ) := fun M ↦ by
    have hpt : ∀ u : sphere (0 : Euc n) 1,
        (Real.exp (t * ⟪v, (u : Euc n)⟫) + Real.exp (-(t * ⟪v, (u : Euc n)⟫))) / 2 ≤
          (∑ k ∈ range M, (t * ⟪v, (u : Euc n)⟫) ^ (2 * k) / ((2 * k)! : ℝ)) +
            Real.exp t * t ^ (2 * M) / ((2 * M)! : ℝ) := fun u ↦ by
      set x := t * ⟪v, (u : Euc n)⟫
      have hx : |x| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht]
        have hcs := abs_real_inner_le_norm v (u : Euc n)
        rw [hv, norm_eq_of_mem_sphere u, mul_one] at hcs
        exact mul_le_of_le_one_right ht hcs
      have h1 := abs_exp_sub_sum_le ht (2 * M) x hx
      have h2 := abs_exp_sub_sum_le ht (2 * M) (-x) (by rwa [abs_neg])
      have h3 : (Real.exp x + Real.exp (-x)) / 2 -
          ∑ m ∈ range (2 * M), (x ^ m + (-x) ^ m) / (2 * (m ! : ℝ)) ≤
            Real.exp t * |x| ^ (2 * M) / ((2 * M)! : ℝ) := by
        have hsum_split : ∑ m ∈ range (2 * M), (x ^ m + (-x) ^ m) / (2 * (m ! : ℝ)) =
            ((∑ m ∈ range (2 * M), x ^ m / (m ! : ℝ)) +
              ∑ m ∈ range (2 * M), (-x) ^ m / (m ! : ℝ)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsum_split]
        have ha := (abs_le.1 h1).2
        have hb := (abs_le.1 h2).2
        rw [abs_neg] at hb
        linarith
      rw [even_sum_cosh_identity x M] at h3
      have hpow_le : |x| ^ (2 * M) ≤ t ^ (2 * M) := pow_le_pow_left₀ (abs_nonneg x) hx (2 * M)
      have hrem : Real.exp t * |x| ^ (2 * M) / ((2 * M)! : ℝ) ≤
          Real.exp t * t ^ (2 * M) / ((2 * M)! : ℝ) := by gcongr
      linarith
    have hint_poly : ∀ k ∈ range M, Integrable (fun u : sphere (0 : Euc n) 1 ↦
        (t * ⟪v, (u : Euc n)⟫) ^ (2 * k) / ((2 * k)! : ℝ)) μ := fun k _ ↦ by
      refine Integrable.of_bound (by fun_prop) (t ^ (2 * k) / ((2 * k)! : ℝ))
        (ae_of_all _ fun u ↦ ?_)
      have hfac_pos : (0 : ℝ) < ((2 * k)! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos (2 * k))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hfac_pos, abs_pow, abs_mul, abs_of_nonneg ht]
      gcongr
      have hcs := abs_real_inner_le_norm v (u : Euc n)
      rw [hv, norm_eq_of_mem_sphere u, mul_one] at hcs
      exact mul_le_of_le_one_right ht hcs
    rw [hcosh_eq]
    have hint_rhs_M : Integrable (fun u : sphere (0 : Euc n) 1 ↦
        (∑ k ∈ range M, (t * ⟪v, (u : Euc n)⟫) ^ (2 * k) / ((2 * k)! : ℝ)) +
          Real.exp t * t ^ (2 * M) / ((2 * M)! : ℝ)) μ :=
      (integrable_finsetSum _ hint_poly).add (integrable_const _)
    refine (integral_mono ((hint_pos.add hint_neg).div_const 2) hint_rhs_M hpt).trans ?_
    rw [integral_add (integrable_finsetSum _ hint_poly) (integrable_const _),
      integral_finsetSum _ hint_poly, integral_const, probReal_univ, smul_eq_mul, one_mul]
    refine add_le_add ?_ le_rfl
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
      (sum_pow_div_factorial_le_exp (z := t ^ 2 / (2 * (n : ℝ))) (by positivity) M)
    have hmul_pow : (fun u : sphere (0 : Euc n) 1 ↦
        (t * ⟪v, (u : Euc n)⟫) ^ (2 * k) / ((2 * k)! : ℝ)) =
        fun u : sphere (0 : Euc n) 1 ↦
          (t ^ (2 * k) / ((2 * k)! : ℝ)) * ⟪v, (u : Euc n)⟫ ^ (2 * k) :=
      funext fun u ↦ by rw [mul_pow]; ring
    rw [hmul_pow, integral_const_mul, integral_pow_even_inner_uniformSphere hn hv k,
      double_factorial_identity k]
    have hprod1 : 0 < ∏ j ∈ range k, (2 * (j : ℝ) + 1) :=
      Finset.prod_pos fun j _ ↦ by positivity
    have hprod_le_all : ∀ m : ℕ, (n : ℝ) ^ m ≤ ∏ j ∈ range m, ((n : ℝ) + 2 * (j : ℝ)) :=
      fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Finset.prod_range_succ]
          exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
            hn_pos.le (Finset.prod_nonneg fun j _ ↦ by positivity)
    have hprod_le : (n : ℝ) ^ k ≤ ∏ j ∈ range k, ((n : ℝ) + 2 * (j : ℝ)) := hprod_le_all k
    have hpos_nk : 0 < (n : ℝ) ^ k := pow_pos hn_pos k
    calc t ^ (2 * k) / (2 ^ k * (k ! : ℝ) * ∏ j ∈ range k, (2 * (j : ℝ) + 1)) *
          ((∏ j ∈ range k, (2 * (j : ℝ) + 1)) / ∏ j ∈ range k, ((n : ℝ) + 2 * (j : ℝ)))
        = t ^ (2 * k) / (2 ^ k * (k ! : ℝ) * ∏ j ∈ range k, ((n : ℝ) + 2 * (j : ℝ))) := by
          field_simp
      _ ≤ t ^ (2 * k) / (2 ^ k * (k ! : ℝ) * (n : ℝ) ^ k) := by
          gcongr
      _ = (t ^ 2 / (2 * (n : ℝ))) ^ k / (k ! : ℝ) := by
          rw [pow_mul, div_pow, mul_pow]
          ring
  -- Let `M → ∞`: `(t + 1)^(2M) / (2M)! ≤ exp(t + 1)`, so `t^(2M) / (2M)! → 0`
  have htend_rem : Tendsto (fun M : ℕ ↦ Real.exp t * t ^ (2 * M) / ((2 * M)! : ℝ))
      atTop (𝓝 0) := by
    let r : ℝ := t / (t + 1)
    have hr0 : 0 ≤ r := div_nonneg ht (by positivity)
    have hr1 : r < 1 := (div_lt_one (by positivity)).2 (by linarith)
    have hdom : ∀ M : ℕ, Real.exp t * t ^ (2 * M) / ((2 * M)! : ℝ) ≤
        Real.exp t * Real.exp (t + 1) * (r ^ 2) ^ M := fun M ↦ by
      have hterm : (t + 1) ^ (2 * M) / ((2 * M)! : ℝ) ≤ Real.exp (t + 1) := by
        have hsum := sum_pow_div_factorial_le_exp (z := t + 1) (by positivity) (2 * M + 1)
        rw [Finset.sum_range_succ] at hsum
        have hnonneg : 0 ≤ ∑ k ∈ range (2 * M), (t + 1) ^ k / (k ! : ℝ) :=
          Finset.sum_nonneg fun k _ ↦ by positivity
        linarith
      have htr : t ^ (2 * M) = (t + 1) ^ (2 * M) * (r ^ 2) ^ M := by
        rw [← pow_mul, ← mul_pow]
        congr 1
        dsimp [r]
        field_simp
      rw [htr]
      calc Real.exp t * ((t + 1) ^ (2 * M) * (r ^ 2) ^ M) / ((2 * M)! : ℝ)
          = Real.exp t * ((t + 1) ^ (2 * M) / ((2 * M)! : ℝ)) * (r ^ 2) ^ M := by ring
        _ ≤ Real.exp t * Real.exp (t + 1) * (r ^ 2) ^ M := by gcongr
    refine squeeze_zero (fun M ↦ by positivity) hdom ?_
    have hr2_lt : r ^ 2 < 1 := by nlinarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2_lt).const_mul
      (Real.exp t * Real.exp (t + 1))
  have htend_add : Tendsto
      (fun M : ℕ ↦ Real.exp (t ^ 2 / (2 * (n : ℝ))) + Real.exp t * t ^ (2 * M) / ((2 * M)! : ℝ))
      atTop (𝓝 (Real.exp (t ^ 2 / (2 * (n : ℝ))) + 0)) :=
    tendsto_const_nhds.add htend_rem
  rw [add_zero] at htend_add
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend_add (Eventually.of_forall hbound_M)

/-- **Lemma 4, one-sided tail (`lem:spherical-cap`, `prelims.tex:21-25`)**:
for any unit vector $v \in \mathbb{R}^n$ ($n \ge 1$) and $\varepsilon \ge 0$,
$\Pr_{u \sim \mathbb{S}^{n-1}}[\langle v, u \rangle \ge \varepsilon] \le e^{-n\varepsilon^2/2}$. -/
theorem spherical_cap_inner {n : ℕ} (hn : 1 ≤ n) {v : Euc n} (hv : ‖v‖ = 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (TauCeti.Probability.uniformSphereMeasure (Euc n)).real
      {u : sphere (0 : Euc n) 1 | ε ≤ ⟪v, (u : Euc n)⟫} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
  set μ := TauCeti.Probability.uniformSphereMeasure (Euc n)
  have : Nontrivial (Euc n) := ⟨⟨v, 0, fun h ↦ by simp [h] at hv⟩⟩
  set t : ℝ := (n : ℝ) * ε
  have ht : 0 ≤ t := by positivity
  let S : Set (sphere (0 : Euc n) 1) := {u | ε ≤ ⟪v, (u : Euc n)⟫}
  have hSm : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hint : Integrable (fun u : sphere (0 : Euc n) 1 ↦ Real.exp (t * ⟪v, (u : Euc n)⟫)) μ := by
    simpa [real_inner_smul_left] using
      TauCeti.Probability.integrable_exp_inner_uniformSphereMeasure (t • v)
  have hmarkov : Real.exp (t * ε) * μ.real S ≤
      ∫ u : sphere (0 : Euc n) 1, Real.exp (t * ⟪v, (u : Euc n)⟫) ∂μ := by
    rw [← integral_indicator_one hSm, ← integral_const_mul]
    refine integral_mono (((integrable_const _).indicator hSm).const_mul _) hint fun u ↦ ?_
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply, mul_one, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left hu ht
    · rw [indicator_of_notMem hu, mul_zero]
      exact (Real.exp_pos _).le
  have hmgf := integral_exp_inner_uniformSphere_le hn hv ht
  have hle : Real.exp (t * ε) * μ.real S ≤ Real.exp (t ^ 2 / (2 * (n : ℝ))) :=
    hmarkov.trans hmgf
  rw [← le_div_iff₀' (Real.exp_pos (t * ε)), ← Real.exp_sub] at hle
  refine hle.trans_eq ?_
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp [t]
  field_simp
  ring

/-- **Lemma 4 (`lem:spherical-cap`, `prelims.tex:21-25`)**:
for any unit vector $v \in \mathbb{R}^n$ ($n \ge 1$) and $\varepsilon > 0$,
$\Pr_{u \sim \mathbb{S}^{n-1}}[\langle v, u \rangle \ge \varepsilon] =
\frac{1}{2} \Pr_{u \sim \mathbb{S}^{n-1}}[|\langle v, u \rangle| \ge \varepsilon] \le
e^{-n\varepsilon^2 / 2}$. -/
theorem spherical_cap {n : ℕ} (hn : 1 ≤ n) {v : Euc n} (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    (TauCeti.Probability.uniformSphereMeasure (Euc n)).real
        {u : sphere (0 : Euc n) 1 | ε ≤ ⟪v, (u : Euc n)⟫} =
      (1 / 2) * (TauCeti.Probability.uniformSphereMeasure (Euc n)).real
        {u : sphere (0 : Euc n) 1 | ε ≤ |⟪v, (u : Euc n)⟫|} ∧
    (TauCeti.Probability.uniformSphereMeasure (Euc n)).real
        {u : sphere (0 : Euc n) 1 | ε ≤ ⟪v, (u : Euc n)⟫} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
  refine ⟨?_, spherical_cap_inner hn hv hε.le⟩
  set μ := TauCeti.Probability.uniformSphereMeasure (Euc n)
  let Spos : Set (sphere (0 : Euc n) 1) := {u | ε ≤ ⟪v, (u : Euc n)⟫}
  let Sneg : Set (sphere (0 : Euc n) 1) := {u | ε ≤ -⟪v, (u : Euc n)⟫}
  have hSm_neg : MeasurableSet Sneg := measurableSet_le measurable_const (by fun_prop)
  have hdisj : Disjoint Spos Sneg := Set.disjoint_left.2 fun u h1 h2 ↦ by
    dsimp [Spos, Sneg] at h1 h2
    linarith
  have hunion : {u : sphere (0 : Euc n) 1 | ε ≤ |⟪v, (u : Euc n)⟫|} = Spos ∪ Sneg := by
    ext u
    simp only [mem_ofPred_eq, mem_union, Spos, Sneg, le_abs]
  let negSph : sphere (0 : Euc n) 1 → sphere (0 : Euc n) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
  have hmap_neg : μ.map negSph = μ := (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have heq_neg : μ.real Sneg = μ.real Spos := by
    have hpre : negSph ⁻¹' Sneg = Spos := by
      ext u
      simp [Sneg, Spos, negSph, Subtype.map, inner_neg_right]
    rw [← hpre, ← map_measureReal_apply
      ((LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _) hSm_neg, hmap_neg]
  rw [hunion, measureReal_union hdisj hSm_neg, heq_neg]
  ring

/-- General-norm version of **Lemma 4 (`lem:spherical-cap`, `prelims.tex:21-25`)**: for any
nonzero $v \in \mathbb{R}^n$ ($n \ge 1$) and $\varepsilon \ge 0$,
$\Pr_{u \sim \mathbb{S}^{n-1}}[\langle v, u \rangle \ge \varepsilon \|v\|] \le
e^{-n\varepsilon^2 / 2}$. -/
theorem spherical_cap_general {n : ℕ} (hn : 1 ≤ n) {v : Euc n} (hv : v ≠ 0) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (TauCeti.Probability.uniformSphereMeasure (Euc n)).real
      {u : sphere (0 : Euc n) 1 | ε * ‖v‖ ≤ ⟪v, (u : Euc n)⟫} ≤
      Real.exp (-(n : ℝ) * ε ^ 2 / 2) := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  let v₀ : Euc n := ‖v‖⁻¹ • v
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, norm_smul, hnv.ne']
  have hset : {u : sphere (0 : Euc n) 1 | ε * ‖v‖ ≤ ⟪v, (u : Euc n)⟫} =
      {u : sphere (0 : Euc n) 1 | ε ≤ ⟪v₀, (u : Euc n)⟫} := by
    ext u
    simp only [mem_ofPred_eq, v₀, real_inner_smul_left]
    exact ⟨fun h ↦ by
      have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hnv.le)
      have heq : ‖v‖⁻¹ * (ε * ‖v‖) = ε := by field_simp
      rwa [heq] at h1,
      fun h ↦ by
        have h1 := mul_le_mul_of_nonneg_right h hnv.le
        have heq : ‖v‖⁻¹ * ⟪v, (u : Euc n)⟫ * ‖v‖ = ⟪v, (u : Euc n)⟫ := by field_simp
        rwa [heq] at h1⟩
  rw [hset]
  exact spherical_cap_inner hn hv₀ hε

end Papers.arxiv_2410_17958
