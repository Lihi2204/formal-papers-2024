module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Shoom, "Computation of the
   Schläfli Function", arXiv:2401.11517, https://arxiv.org/abs/2401.11517, DOI:
   https://doi.org/10.1109/tit.2024.3511134. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11517.SchlafliProperties
public import PaperLib.Analysis.SpecialFunctions.HyperbolicTangentSeries
import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Right Orthant Limit, Hyperbolic-Tangent Series, and Packing / Quantizer Bounds

This module formalizes the Laplace--Gaussian right-branch integral representation, the right
orthant asymptotic limit $\lim_{x \to +\infty} f_n(x) = 1 / n!$, continuity of the angular
Schläfli function at $\alpha = \pi / 4$, the odd-order hyperbolic-tangent series expansion and
even-order diagonal reduction, the explicit Leech--Coxeter formulas for $n \in \{4, 5, 6\}$,
the closed form and twelve-digit Table 1 enclosure for $q_4(4)$, and the Rogers sphere-packing,
Coxeter kissing-number, and Conway--Sloane quantizer bounds from Sections 1, 2, and 3 of
A. A. Shoom, *Computation of the Schläfli Function* (`arXiv:2401.11517`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2401_11517.tendsto_schlafliFn_atTop`,
  `Papers.arxiv_2401_11517.continuousAt_schlafliAngleFn_pi_div_four`: right orthant limit
  $\lim_{x \to +\infty} f_n(x) = 1 / n!$ and continuity of $F_n(\alpha)$ at $\alpha = \pi / 4$.
* `Papers.arxiv_2401_11517.schlafliFn_odd_eq_sum_tanhCoeff`,
  `Papers.arxiv_2401_11517.schlafliFn_even_at_self_eq_sum_tanhCoeff`: odd-index reduction to
  even-index Schläfli functions with hyperbolic-tangent coefficients and even diagonal reduction.
* `Papers.arxiv_2401_11517.schlafliFn_four_at_four`,
  `Papers.arxiv_2401_11517.schlafliFn_five_eq`,
  `Papers.arxiv_2401_11517.schlafliFn_six_at_six`: explicit Leech--Coxeter reductions for
  $f_4(4)$, $f_5(x)$, and $f_6(6)$.
* `Papers.arxiv_2401_11517.schlafliRegFn_four_at_four`,
  `Papers.arxiv_2401_11517.abs_schlafliRegFn_four_at_four_sub_table1_lt`: exact closed form
  $q_4(4) = 3 \pi \mathrm{arcsec}(4) - \frac{6}{5} \pi^2$ and rigorous twelve-decimal-place
  enclosure $|q_4(4) - 0.579426020542| < 5 \times 10^{-13}$.
* `Papers.arxiv_2401_11517.rogersSpherePackingBound_pos`,
  `Papers.arxiv_2401_11517.rogersSpherePackingBound_one`,
  `Papers.arxiv_2401_11517.rogersSpherePackingBound_two`,
  `Papers.arxiv_2401_11517.rogersSpherePackingBound_three`,
  `Papers.arxiv_2401_11517.coxeterKissingBound_nonneg`,
  `Papers.arxiv_2401_11517.coxeterKissingBound_one`,
  `Papers.arxiv_2401_11517.coxeterKissingBound_two`,
  `Papers.arxiv_2401_11517.coxeterKissingBound_three`,
  `Papers.arxiv_2401_11517.harmonic_cast_eq_sum_Icc`,
  `Papers.arxiv_2401_11517.conwaySloaneQuantizerBound_pos`,
  `Papers.arxiv_2401_11517.conwaySloaneQuantizerBound_one`: positivity and low-dimensional
  evaluations of the Rogers, Coxeter, and Conway--Sloane geometric quantities.

## Source correspondence

* `main.tex` (`arXiv:2401.11517`, Sections 1--3):
  - `\label{0.4}` (`main.tex:65-68`): `rogersSpherePackingBound_pos`,
    `rogersSpherePackingBound_one`, `rogersSpherePackingBound_two`,
    `rogersSpherePackingBound_three`.
  - `\label{0.5}` (`main.tex:71-74`): `coxeterKissingBound_nonneg`, `coxeterKissingBound_one`,
    `coxeterKissingBound_two`, `coxeterKissingBound_three`.
  - `\label{0.6}` (`main.tex:77-80`): `harmonic_cast_eq_sum_Icc`,
    `conwaySloaneQuantizerBound_pos`, `conwaySloaneQuantizerBound_one`.
  - `\label{1.4}` (`main.tex:127-130`): `tendsto_schlafliFn_atTop`,
    `continuousAt_schlafliAngleFn_pi_div_four`.
  - `\label{1.7}`, `\label{1.8}` (`main.tex:89-93, 142-151`): `schlafliFn_odd_eq_sum_tanhCoeff`,
    `schlafliFn_even_at_self_eq_sum_tanhCoeff`, `schlafliFn_four_at_four`, `schlafliFn_five_eq`,
    `schlafliFn_six_at_six`.
  - Table 1 (`\label{T1}`, `main.tex:271`): `schlafliRegFn_four_at_four`,
    `abs_schlafliRegFn_four_at_four_sub_table1_lt`.

## Formalization Notes

* In `\label{1.7}` (`main.tex:144` in `arXiv:2401.11517`), for odd $n = 2m + 1$ the identity
  holds on the geometric branches $x \le -1$ and $x \ge 2m$ (`schlafliFn_odd_eq_sum_tanhCoeff`),
  where all constituent even-order functions $f_{2k}(x)$ ($k \le m$) lie on their domains. In
  `\label{1.8}` (`main.tex:148`), the diagonal reduction for even $n = 2m$ requires $m \ge 1$
  (`schlafliFn_even_at_self_eq_sum_tanhCoeff`), since $f_0(0) = 1$.
-/

public section

namespace Papers.arxiv_2401_11517

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Laplace--Gaussian right-branch representation and right orthant limit -/

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) : f a = f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨_, _, h⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hderiv
    linarith [(div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

private lemma integral_exp_neg_mul_sq_div_two {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-a * t ^ 2 / 2) = Real.sqrt (2 * Real.pi / a) := by
  have h1 : ∀ t : ℝ, -(a / 2) * t ^ 2 = -a * t ^ 2 / 2 := fun _ ↦ by ring
  have h2 : Real.pi / (a / 2) = 2 * Real.pi / a := by field_simp [ha.ne']
  simpa only [h1, h2] using integral_gaussian (a / 2)

private lemma integral_stdNormal : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
  simpa using integral_exp_neg_mul_sq_div_two one_pos

private lemma integral_Ioi_stdNormal :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  have h1 : ∀ t : ℝ, -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 := fun _ ↦ by ring
  have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  simpa only [h1, h2] using integral_gaussian_Ioi (1 / 2)

private lemma integrable_stdNormal : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr <|
    Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 1; ring

private noncomputable def halfGaussianFourier (z : ℂ) : ℂ :=
  ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
    ∫ y in Ioi (0 : ℝ), Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))

private lemma norm_exp_halfGaussian (z : ℂ) (y : ℝ) :
    ‖Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))‖ =
      Real.exp (-y ^ 2 / 2 - z.im * y) := by
  rw [Complex.norm_exp]; congr 1
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sq]; ring

private lemma integrable_exp_shift (C : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2 + C * y)) :=
  (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right C).const_mul
    (Real.exp (C ^ 2 / 2))).congr (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [← Real.exp_add]; congr 1; ring)

private lemma integrable_abs_mul_exp_shift (C : ℝ) :
    Integrable (fun y : ℝ ↦ |y| * Real.exp (-y ^ 2 / 2 + C * y)) := by
  have h0 : Integrable (fun y : ℝ ↦ |y| * Real.exp (-(1 / 2) * y ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).norm.congr
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
  refine (((h0.comp_sub_right C).add (((integrable_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right C).const_mul |C|)).const_mul
    (Real.exp (C ^ 2 / 2))).mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _),
    show Real.exp (-y ^ 2 / 2 + C * y) = Real.exp (C ^ 2 / 2) *
      Real.exp (-(1 / 2 : ℝ) * (y - C) ^ 2) by rw [← Real.exp_add]; congr 1; ring]
  have : |y| ≤ |y - C| + |C| := by simpa using abs_add_le (y - C) C
  nlinarith [show 0 ≤ Real.exp (C ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * (y - C) ^ 2) by positivity]

private lemma integrableOn_halfGaussian_integrand (z : ℂ) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ)))
      (Ioi 0) volume :=
  (integrable_exp_shift (-z.im)).integrableOn.mono' (by fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [norm_exp_halfGaussian]; apply le_of_eq; congr 1; ring)

private lemma halfGaussianFourier_zero : halfGaussianFourier 0 = (1 / 2 : ℂ) := by
  dsimp [halfGaussianFourier]
  rw [show ∫ y in Ioi (0 : ℝ), Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * 0 * (y : ℂ)) =
      ((∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) : ℝ) : ℂ) by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun y ↦ Complex.ofRealCLM (Real.exp (-y ^ 2 / 2)))
      fun _ _ ↦ by simp [Complex.ofReal_exp, sq],
      Complex.ofRealCLM.integral_comp_comm integrable_stdNormal.integrableOn]; rfl,
    integral_Ioi_stdNormal]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne']

private lemma norm_halfGaussianFourier_le_half {z : ℂ} (hz : 0 ≤ z.im) :
    ‖halfGaussianFourier z‖ ≤ 1 / 2 := by
  have hbnd : ∀ y ∈ Ioi (0 : ℝ),
      ‖Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))‖ ≤ Real.exp (-y ^ 2 / 2) :=
    fun y hy ↦ by
      rw [norm_exp_halfGaussian]; exact Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hy])
  dsimp [halfGaussianFourier]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
  calc _ ≤ (1 / Real.sqrt (2 * Real.pi)) * ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
          (integrableOn_halfGaussian_integrand z).norm integrable_stdNormal.integrableOn
          measurableSet_Ioi hbnd) (by positivity [Real.pi_pos])
    _ = 1 / 2 := by
        rw [integral_Ioi_stdNormal]
        field_simp [(Real.sqrt_pos.mpr (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne']

private lemma halfGaussian_ibp (z : ℂ) :
    (∫ y in Ioi (0 : ℝ), Complex.I * (y : ℂ) *
        Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))) +
      z * (∫ y in Ioi (0 : ℝ), Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))) =
      Complex.I := by
  let F : ℝ → ℂ := fun y ↦ Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))
  have h1 : IntegrableOn (fun y : ℝ ↦ Complex.I * (y : ℂ) * F y) (Ioi 0) volume :=
    (integrable_abs_mul_exp_shift (-z.im)).integrableOn.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp [F]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, norm_exp_halfGaussian]; apply le_of_eq; congr 2; ring)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
    (f := fun t : ℝ ↦ -Complex.I * F t)
    (f' := fun y : ℝ ↦ Complex.I * (y : ℂ) * F y + z * F y)
    (by fun_prop : Continuous (fun t : ℝ ↦ -Complex.I * F t)).continuousWithinAt
    (fun y _ ↦ by
      have ha : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) ^ 2) / 2) (-(y : ℂ)) y :=
        (((Complex.ofRealCLM.hasDerivAt (x := y)).pow 2).neg.div_const 2).congr_deriv
          (by simp; ring)
      have hb : HasDerivAt (fun t : ℝ ↦ Complex.I * z * (t : ℂ)) (Complex.I * z) y := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * z)
      refine ((ha.add hb).cexp.const_mul (-Complex.I)).congr_deriv ?_
      dsimp [F]; ring_nf; rw [Complex.I_sq]; ring)
    (h1.add ((integrableOn_halfGaussian_integrand z).const_mul z))
    (squeeze_zero_norm' (a := fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 - z.im * t))
      (Filter.Eventually.of_forall fun _ ↦ by
        dsimp [F]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_exp_halfGaussian])
      (Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_atTop₀
        ((tendsto_id.atTop_div_const two_pos).atTop_add tendsto_const_nhds))).congr fun _ ↦ by
          dsimp only [Function.comp_def, id_eq]; ring))
  rw [integral_add h1 ((integrableOn_halfGaussian_integrand z).const_mul z),
    integral_const_mul] at hftc
  simpa [F] using hftc

private lemma hasDerivAt_halfGaussianFourier (z₀ : ℂ) :
    HasDerivAt halfGaussianFourier
      (Complex.I / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) - z₀ * halfGaussianFourier z₀) z₀ := by
  let F : ℂ → ℝ → ℂ := fun z y ↦ Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z y ↦ Complex.I * (y : ℂ) * F z y
  obtain ⟨_, hd⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
      (Filter.Eventually.of_forall fun z ↦ (integrableOn_halfGaussian_integrand z).1)
      (integrableOn_halfGaussian_integrand z₀)
      (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy z hz ↦ by
        dsimp [F', F]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_exp_halfGaussian]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg y)
        have hdz : |z.im - z₀.im| ≤ 1 := (Complex.abs_im_le_norm (z - z₀)).trans
          (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz).le)
        nlinarith [mem_Ioi.mp hy, (abs_le.mp hdz).1, neg_abs_le z₀.im])
      (integrable_abs_mul_exp_shift (|z₀.im| + 1)).integrableOn
      (Filter.Eventually.of_forall fun y z _ ↦ by
        have hlin : HasDerivAt (fun w : ℂ ↦ -(y : ℂ) ^ 2 / 2 + Complex.I * w * (y : ℂ))
            (Complex.I * (y : ℂ)) z := by
          simpa using (((hasDerivAt_id z).const_mul Complex.I).mul_const (y : ℂ)).const_add
            (-(y : ℂ) ^ 2 / 2)
        simpa [F, F', mul_comm, mul_assoc] using hlin.cexp)
  refine (hd.const_mul ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ)).congr_deriv ?_
  dsimp [halfGaussianFourier, F', F]
  rw [eq_sub_of_add_eq (halfGaussian_ibp z₀)]; push_cast; ring

private lemma continuous_halfGaussianFourier : Continuous halfGaussianFourier :=
  (show Differentiable ℂ halfGaussianFourier from
    fun z ↦ (hasDerivAt_halfGaussianFourier z).differentiableAt).continuous

private lemma halfGaussianFourier_re_ofReal (u : ℝ) :
    (halfGaussianFourier (u : ℂ)).re = (1 / 2) * Real.exp (-u ^ 2 / 2) := by
  have hd : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2) *
      (halfGaussianFourier (t : ℂ)).re) 0 v := fun v ↦ by
    have he : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) (v * Real.exp (v ^ 2 / 2)) v := by
      simpa [mul_comm] using (((hasDerivAt_pow 2 v).div_const 2).congr_deriv (by ring)).exp
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_halfGaussianFourier (v : ℂ)).comp_ofReal)
    refine (he.mul hr).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.sub_re, Complex.re_ofReal_mul, Complex.div_ofReal_re,
      Complex.I_re, zero_div]
    dsimp [Function.comp_def]; ring
  have hc := is_const_of_deriv_eq_zero (fun v ↦ (hd v).differentiableAt) (fun v ↦ (hd v).deriv) u 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    one_mul, Complex.ofReal_zero, halfGaussianFourier_zero] at hc
  rw [show (1 / 2 : ℂ).re = 1 / 2 by norm_num] at hc
  rw [show (halfGaussianFourier (u : ℂ)).re = Real.exp (-u ^ 2 / 2) *
      (Real.exp (u ^ 2 / 2) * (halfGaussianFourier (u : ℂ)).re) by
    rw [← mul_assoc, ← Real.exp_add, show -u ^ 2 / 2 + u ^ 2 / 2 = 0 by ring, Real.exp_zero,
      one_mul], hc]; ring

private lemma norm_halfGaussianFourier_le_div_norm {z : ℂ} (hz0 : z ≠ 0) (hz : 0 ≤ z.im) :
    ‖halfGaussianFourier z‖ ≤ Real.sqrt (2 / Real.pi) / ‖z‖ := by
  let F : ℝ → ℂ := fun y ↦ Complex.exp (-(y : ℂ) ^ 2 / 2 + Complex.I * z * (y : ℂ))
  have hy_dom : IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / 2)) (Ioi 0) volume :=
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 2; ring)
  have hy_int : ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / 2) = 1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
      (f := fun y : ℝ ↦ -Real.exp (-y ^ 2 / 2))
      (by fun_prop : Continuous (fun y : ℝ ↦ -Real.exp (-y ^ 2 / 2))).continuousWithinAt
      (fun y _ ↦ (((hasDerivAt_pow 2 y).fun_neg.div_const 2).exp.fun_neg).congr_deriv (by ring))
      hy_dom (by simpa using (Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)).congr fun _ ↦ by
          dsimp only [Function.comp_def]; ring).neg)
    simpa using h
  have h1_bnd : ∀ y ∈ Ioi (0 : ℝ), ‖Complex.I * (y : ℂ) * F y‖ ≤ y * Real.exp (-y ^ 2 / 2) :=
    fun y hy ↦ by
      dsimp [F]; rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (mem_Ioi.mp hy).le, norm_exp_halfGaussian]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hy]))
        (mem_Ioi.mp hy).le
  have hnorm1 : ‖∫ y in Ioi (0 : ℝ), Complex.I * (y : ℂ) * F y‖ ≤ 1 := by
    rw [← hy_int]
    exact (norm_integral_le_integral_norm _).trans <| setIntegral_mono_on
      (hy_dom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono h1_bnd)).norm
      hy_dom measurableSet_Ioi h1_bnd
  refine (le_div_iff₀' (norm_pos_iff.mpr hz0)).mpr ?_
  rw [← norm_mul, show z * halfGaussianFourier z =
      ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * (z * ∫ y in Ioi (0 : ℝ), F y) by
    dsimp [halfGaussianFourier, F]; ring, eq_sub_of_add_eq' (halfGaussian_ibp z), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity [Real.pi_pos])]
  have htri : ‖Complex.I - ∫ y in Ioi (0 : ℝ), Complex.I * (y : ℂ) * F y‖ ≤ 2 := by
    linarith [norm_sub_le Complex.I (∫ y in Ioi (0 : ℝ), Complex.I * (y : ℂ) * F y), Complex.norm_I]
  calc _ ≤ 1 / Real.sqrt (2 * Real.pi) * 2 :=
        mul_le_mul_of_nonneg_left htri (by positivity [Real.pi_pos])
    _ = Real.sqrt (2 / Real.pi) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
        field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
        rw [Real.sq_sqrt (by norm_num)]

private lemma integrable_halfGaussianFourier_pow {n : ℕ} (hn : 2 ≤ n) :
    Integrable (fun u : ℝ ↦ halfGaussianFourier (u : ℂ) ^ n) := by
  let C : ℝ := max (1 / 2) (Real.sqrt (2 / Real.pi))
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  refine (integrable_inv_one_add_sq.const_mul (2 * C ^ n)).mono'
    ((continuous_halfGaussianFourier.comp Complex.continuous_ofReal).pow n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_pow]
  by_cases hu : |u| ≤ 1
  · have h1 : ‖halfGaussianFourier (u : ℂ)‖ ≤ C :=
      (norm_halfGaussianFourier_le_half (z := (u : ℂ)) (by simp)).trans (le_max_left _ _)
    have h2 : 1 ≤ 2 * (1 + u ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; nlinarith [sq_abs u, abs_nonneg u]
    linarith [pow_le_pow_left₀ (norm_nonneg _) h1 n, mul_le_mul_of_nonneg_left h2 (pow_nonneg hC n)]
  · push Not at hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rintro rfl; simp at hu; linarith)
    have h1 : ‖halfGaussianFourier (u : ℂ)‖ ≤ C / |u| := by
      have hb := norm_halfGaussianFourier_le_div_norm hu0 (by simp)
      rw [Complex.norm_real, Real.norm_eq_abs] at hb
      exact hb.trans (div_le_div_of_nonneg_right (le_max_right _ _) (abs_nonneg u))
    have hpow : (1 / |u|) ^ n ≤ (1 / |u|) ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by rw [div_le_one (by linarith)]; exact hu.le) hn
    have h2 : (1 / |u|) ^ 2 ≤ 2 * (1 + u ^ 2)⁻¹ := by
      rw [div_pow, one_pow, sq_abs, ← div_eq_mul_inv,
        div_le_div_iff₀ (by rw [← sq_abs]; nlinarith : 0 < u ^ 2) (by positivity)]
      nlinarith [sq_abs u]
    calc ‖halfGaussianFourier (u : ℂ)‖ ^ n ≤ (C / |u|) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
      _ = C ^ n * (1 / |u|) ^ n := by rw [div_pow, one_div, inv_pow, div_eq_mul_inv]
      _ ≤ 2 * C ^ n * (1 + u ^ 2)⁻¹ := by
          linarith [mul_le_mul_of_nonneg_left (hpow.trans h2) (pow_nonneg hC n)]

private lemma integral_halfGaussianFourier_pow_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∫ u : ℝ, halfGaussianFourier (u : ℂ) ^ n = 0 := by
  let g : ℂ → ℂ := fun z ↦ halfGaussianFourier z ^ n
  let K : ℝ := Real.sqrt (2 / Real.pi)
  have hg_bnd : ∀ {R : ℝ} {z : ℂ}, 1 ≤ R → R ≤ ‖z‖ → 0 ≤ z.im → ‖g z‖ ≤ K ^ n / R ^ 2 :=
    fun {R z} hR hzn hzim ↦ by
      dsimp [g]; rw [norm_pow]
      calc _ ≤ K ^ n / ‖z‖ ^ n := by
            rw [← div_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_halfGaussianFourier_le_div_norm (norm_pos_iff.mp (by linarith)) hzim) n
        _ ≤ K ^ n / R ^ 2 := div_le_div_of_nonneg_left (pow_nonneg (Real.sqrt_nonneg _) n)
            (by positivity) ((pow_le_pow_right₀ hR hn).trans (pow_le_pow_left₀ (by linarith) hzn n))
  have hnorm_bnd : ∀ R : ℝ, 1 ≤ R → ‖∫ u in (-R)..R, g (u : ℂ)‖ ≤ 4 * K ^ n / R := fun R hR ↦ by
    have hRpos : 0 < R := by linarith
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      ((-R : ℝ) : ℂ) ((R : ℂ) + (R : ℂ) * Complex.I)
      ((show Differentiable ℂ halfGaussianFourier from
        fun z ↦ (hasDerivAt_halfGaussianFourier z).differentiableAt).pow n).differentiableOn
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, neg_zero,
      Complex.ofReal_zero, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero, zero_add,
      smul_eq_mul, Complex.ofReal_neg] at hc
    set Itop : ℂ := ∫ u in (-R)..R, g ((u : ℂ) + (R : ℂ) * Complex.I)
    set Ir : ℂ := ∫ y in (0 : ℝ)..R, g ((R : ℂ) + (y : ℂ) * Complex.I)
    set Il : ℂ := ∫ y in (0 : ℝ)..R, g ((-R : ℂ) + (y : ℂ) * Complex.I)
    rw [show ∫ u in (-R)..R, g (u : ℂ) = Itop - Complex.I * Ir + Complex.I * Il by
      dsimp [Itop, Ir, Il]; linear_combination hc]
    have htop : ‖Itop‖ ≤ 2 * K ^ n / R := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := K ^ n / R ^ 2)
        (a := -R) (b := R) (f := fun u : ℝ ↦ g ((u : ℂ) + (R : ℂ) * Complex.I)) fun u _ ↦
        hg_bnd hR (by
          calc R = |((u : ℂ) + (R : ℂ) * Complex.I).im| := by simp [abs_of_pos hRpos]
            _ ≤ ‖(u : ℂ) + (R : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _) (by simp [hRpos.le])
      rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)] at h1
      calc _ ≤ K ^ n / R ^ 2 * (R + R) := h1
        _ = 2 * K ^ n / R := by field_simp [hRpos.ne']; ring
    have hside : ∀ s : ℝ, |s| = 1 →
        ‖∫ y in (0 : ℝ)..R, g ((s * R : ℝ) + (y : ℂ) * Complex.I)‖ ≤ K ^ n / R := fun s hs ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := K ^ n / R ^ 2)
        (a := 0) (b := R) (f := fun y : ℝ ↦ g ((s * R : ℝ) + (y : ℂ) * Complex.I)) fun y hy ↦ by
        rw [uIoc_of_le hRpos.le] at hy
        exact hg_bnd hR (by
          calc R = |((s * R : ℝ) + (y : ℂ) * Complex.I).re| := by
                simp [abs_mul, hs, abs_of_pos hRpos]
            _ ≤ ‖(s * R : ℝ) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _) (by simp [hy.1.le])
      rw [sub_zero, abs_of_pos hRpos] at h1
      calc _ ≤ K ^ n / R ^ 2 * R := h1
        _ = K ^ n / R := by field_simp [hRpos.ne']
    have hs1 : ‖Ir‖ ≤ K ^ n / R := by simpa [Ir, one_mul] using hside 1 (by norm_num)
    have hs2 : ‖Il‖ ≤ K ^ n / R := by
      simpa [Il, neg_one_mul, Complex.ofReal_neg] using hside (-1) (by norm_num)
    have htri1 := norm_add_le (Itop - Complex.I * Ir) (Complex.I * Il)
    have htri2 := norm_sub_le Itop (Complex.I * Ir)
    simp only [norm_mul, Complex.norm_I, one_mul] at htri1 htri2
    linarith [show 2 * K ^ n / R + K ^ n / R + K ^ n / R = 4 * K ^ n / R by ring]
  exact tendsto_nhds_unique
    (intervalIntegral_tendsto_integral (integrable_halfGaussianFourier_pow hn)
      tendsto_neg_atTop_atBot tendsto_id)
    (squeeze_zero_norm' (by filter_upwards [Ici_mem_atTop (1 : ℝ)] with R hR; exact hnorm_bnd R hR)
      (tendsto_const_nhds.div_atTop tendsto_id))

private lemma norm_halfGaussianFourier_pow_le_one (k : ℕ) (u : ℝ) :
    ‖halfGaussianFourier (u : ℂ)‖ ^ k ≤ 1 :=
  (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_halfGaussianFourier_le_half (by simp)).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) k).trans
    (by simp)

private lemma integrable_pow_mul_exp_halfGaussian {b : ℝ} (hb : 0 < b) (j k : ℕ) :
    Integrable (fun u : ℝ ↦ (u : ℂ) ^ j * ((Real.exp (-b * u ^ 2 / 2) : ℝ) : ℂ) *
      halfGaussianFourier (u : ℂ) ^ k) :=
  (Real.integrable_pow_mul_exp_neg_mul_sq j (half_pos hb)).norm.mono'
    (by have := continuous_halfGaussianFourier; fun_prop) (Filter.Eventually.of_forall fun u ↦ by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
        show -b * u ^ 2 / 2 = -(b / 2) * u ^ 2 by ring]
      exact mul_le_of_le_one_right (by positivity) (norm_halfGaussianFourier_pow_le_one k u))

private noncomputable def laplaceInt (n : ℕ) (b : ℝ) : ℂ :=
  ∫ u : ℝ, ((Real.exp (-b * u ^ 2 / 2) : ℝ) : ℂ) * halfGaussianFourier (u : ℂ) ^ n

private noncomputable def laplaceRight (n : ℕ) (x : ℝ) : ℝ :=
  ((2 : ℝ) ^ n * Real.sqrt (x + 1) / ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi))) *
    (laplaceInt n (x - (n : ℝ) + 1)).re

private lemma laplaceRight_zero {x : ℝ} (hx : -1 < x) : laplaceRight 0 x = 1 := by
  dsimp [laplaceRight, laplaceInt]
  simp only [pow_zero, one_mul, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one]
  have hx1 : 0 < x + 1 := by linarith
  have hint : Integrable (fun u : ℝ ↦ Real.exp (-(x + 1) * u ^ 2 / 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hx1)).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; congr 1; ring)
  have hre : (∫ u : ℝ, ((Real.exp (-(x + 1) * u ^ 2 / 2) : ℝ) : ℂ)).re =
      ∫ u : ℝ, Real.exp (-(x + 1) * u ^ 2 / 2) :=
    (Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hint)).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl))
  rw [hre, integral_exp_neg_mul_sq_div_two hx1, Real.sqrt_div (by positivity [Real.pi_pos])]
  field_simp [(Real.sqrt_pos.mpr hx1).ne',
    (Real.sqrt_pos.mpr (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne']

private lemma laplaceRight_one {x : ℝ} (hx : 0 < x) : laplaceRight 1 x = 1 := by
  dsimp [laplaceRight, laplaceInt]; simp only [pow_one, Nat.cast_one, sub_add_cancel]
  have hx1 : 0 < x + 1 := by linarith
  have hint_c : Integrable (fun u : ℝ ↦
      ((Real.exp (-x * u ^ 2 / 2) : ℝ) : ℂ) * halfGaussianFourier (u : ℂ)) :=
    (integrable_pow_mul_exp_halfGaussian hx 0 1).congr (Filter.Eventually.of_forall fun _ ↦ by simp)
  have hre : (∫ u : ℝ, ((Real.exp (-x * u ^ 2 / 2) : ℝ) : ℂ) * halfGaussianFourier (u : ℂ)).re =
      (1 / 2) * ∫ u : ℝ, Real.exp (-(x + 1) * u ^ 2 / 2) := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, halfGaussianFourier_re_ofReal]
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring)
  rw [hre, integral_exp_neg_mul_sq_div_two hx1, Real.sqrt_div (by positivity [Real.pi_pos])]
  field_simp [(Real.sqrt_pos.mpr hx1).ne',
    (Real.sqrt_pos.mpr (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne']

private lemma laplaceRight_self_sub_one {n : ℕ} (hn : 2 ≤ n) :
    laplaceRight n ((n : ℝ) - 1) = 0 := by
  dsimp [laplaceRight, laplaceInt]
  rw [show (n : ℝ) - 1 - (n : ℝ) + 1 = 0 by ring]
  simp [integral_halfGaussianFourier_pow_eq_zero hn]

private lemma hasDerivAt_laplaceInt (n : ℕ) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    HasDerivAt (laplaceInt n)
      (-(1 / 2 : ℂ) * ∫ u : ℝ, (u : ℂ) ^ 2 * ((Real.exp (-b₀ * u ^ 2 / 2) : ℝ) : ℂ) *
        halfGaussianFourier (u : ℂ) ^ n) b₀ := by
  let h : ℝ → ℂ := fun u ↦ halfGaussianFourier (u : ℂ)
  have hh : Continuous h := continuous_halfGaussianFourier.comp Complex.continuous_ofReal
  let F' : ℝ → ℝ → ℂ := fun b u ↦ ((-(u ^ 2 / 2) * Real.exp (-b * u ^ 2 / 2) : ℝ) : ℂ) * h u ^ n
  let δ : ℝ := b₀ / 2
  have hδ : 0 < δ := half_pos hb₀
  have hF_int : ∀ b : ℝ, 0 < b → Integrable (fun u ↦ ((Real.exp (-b * u ^ 2 / 2) : ℝ) : ℂ) *
      h u ^ n) := fun b hb ↦ (integrable_pow_mul_exp_halfGaussian hb 0 n).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [h])
  obtain ⟨_, hderiv⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds b₀ hδ)
      (by
      filter_upwards [Metric.ball_mem_nhds b₀ hδ] with b hb
      have hd : |b - b₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb
      exact (hF_int b (by dsimp [δ] at hd; linarith [(abs_lt.mp hd).1])).1)
    (hF_int b₀ hb₀) (by fun_prop : Continuous (F' b₀)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u b hb ↦ by
      have hd : |b - b₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hb
      have hbd : δ ≤ b := by dsimp [δ] at hd ⊢; linarith [(abs_lt.mp hd).1]
      dsimp [F']
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2), abs_of_pos (Real.exp_pos _), norm_pow]
      exact (mul_le_of_le_one_right (by positivity) (norm_halfGaussianFourier_pow_le_one n u)).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (show -b * u ^ 2 / 2 ≤ -δ * u ^ 2 / 2 by nlinarith [sq_nonneg u]))
          (by positivity)))
    (((Real.integrable_pow_mul_exp_neg_mul_sq 2 (half_pos hδ)).const_mul (1 / 2)).congr
      (Filter.Eventually.of_forall fun u ↦ by
        dsimp only; rw [show -(δ / 2) * u ^ 2 = -δ * u ^ 2 / 2 by ring]; ring))
    (Filter.Eventually.of_forall fun u b _ ↦ by
      have hp : HasDerivAt (fun y : ℝ ↦ -y * u ^ 2 / 2) (-(u ^ 2 / 2)) b :=
        (((hasDerivAt_id b).neg.mul_const (u ^ 2)).div_const 2).congr_deriv (by ring)
      exact (by simpa [mul_comm] using hp.exp.ofReal_comp : HasDerivAt
        (fun y : ℝ ↦ ((Real.exp (-y * u ^ 2 / 2) : ℝ) : ℂ))
        (((-(u ^ 2 / 2) * Real.exp (-b * u ^ 2 / 2) : ℝ) : ℂ)) b).mul_const (h u ^ n))
  refine hderiv.congr_deriv ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by dsimp [F', h]; push_cast; ring)

private lemma hasDerivAt_laplaceRight_add_two (n : ℕ) {x₀ : ℝ} (hx₀ : (n : ℝ) + 1 < x₀) :
    HasDerivAt (laplaceRight (n + 2))
      (laplaceRight n (x₀ - 2) * deriv (schlafliFn 2) x₀) x₀ := by
  set b : ℝ := x₀ - (n : ℝ) - 1
  have hb₀ : 0 < b := by dsimp [b]; linarith
  have hx1 : 0 < x₀ + 1 := by linarith
  have hxabs : 1 < |x₀| := by rw [abs_of_pos (by linarith)]; linarith
  let h : ℝ → ℂ := fun u ↦ halfGaussianFourier (u : ℂ)
  let cI : ℂ := Complex.I / ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)
  let E : ℝ → ℂ := fun u ↦ ((Real.exp (-b * u ^ 2 / 2) : ℝ) : ℂ)
  let J : ℕ → ℕ → ℂ := fun j k ↦ ∫ u : ℝ, (u : ℂ) ^ j * E u * h u ^ k
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (cI - (u : ℂ) * h u) u := fun u ↦ by
    simpa [h, cI] using (hasDerivAt_halfGaussianFourier (u : ℂ)).comp_ofReal
  have hE_deriv : ∀ u : ℝ, HasDerivAt E (-(b : ℂ) * (u : ℂ) * E u) u := fun u ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ -b * s ^ 2 / 2) (-b * u) u :=
      (((hasDerivAt_pow 2 u).const_mul (-b)).div_const 2).congr_deriv (by ring)
    refine hp.exp.ofReal_comp.congr_deriv ?_; dsimp [E]; push_cast; ring
  have hint := fun j k ↦ integrable_pow_mul_exp_halfGaussian hb₀ j k
  have hIBP1 : J 0 (n + 2) - ((x₀ + 1 : ℝ) : ℂ) * J 2 (n + 2) +
      ((n + 2 : ℕ) : ℂ) * cI * J 1 (n + 1) = 0 := by
    have hderiv1 : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 1 * E s * h s ^ (n + 2))
        (((u : ℂ) ^ 0 * E u * h u ^ (n + 2) -
          ((x₀ + 1 : ℝ) : ℂ) * ((u : ℂ) ^ 2 * E u * h u ^ (n + 2))) +
          ((n + 2 : ℕ) : ℂ) * cI * ((u : ℂ) ^ 1 * E u * h u ^ (n + 1))) u := fun u ↦ by
      have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 1) 1 u := by
        simpa using (hasDerivAt_id u).ofReal_comp
      refine ((hs.mul (hE_deriv u)).mul ((hh_deriv u).pow (n + 2))).congr_deriv ?_
      rw [show ((x₀ + 1 : ℝ) : ℂ) = (b : ℂ) + ((n + 2 : ℕ) : ℂ) by dsimp [b]; push_cast; ring]
      simp only [Pi.mul_apply, Pi.pow_apply, show n + 2 - 1 = n + 1 by omega]; ring
    have hsub : Integrable (fun u : ℝ ↦ (u : ℂ) ^ 0 * E u * h u ^ (n + 2) -
        ((x₀ + 1 : ℝ) : ℂ) * ((u : ℂ) ^ 2 * E u * h u ^ (n + 2))) :=
      (hint 0 (n + 2)).sub ((hint 2 (n + 2)).const_mul ((x₀ + 1 : ℝ) : ℂ))
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv1
      (hsub.add ((hint 1 (n + 1)).const_mul (((n + 2 : ℕ) : ℂ) * cI))) (hint 1 (n + 2))
    rwa [integral_add hsub ((hint 1 (n + 1)).const_mul _),
      integral_sub (hint 0 (n + 2)) ((hint 2 (n + 2)).const_mul _),
      integral_const_mul, integral_const_mul] at h0
  have hIBP2 : -((x₀ : ℝ) : ℂ) * J 1 (n + 1) + ((n + 1 : ℕ) : ℂ) * cI * J 0 n = 0 := by
    have hderiv2 : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 0 * E s * h s ^ (n + 1))
        (-((x₀ : ℝ) : ℂ) * ((u : ℂ) ^ 1 * E u * h u ^ (n + 1)) +
          ((n + 1 : ℕ) : ℂ) * cI * ((u : ℂ) ^ 0 * E u * h u ^ n)) u := fun u ↦ by
      have hE0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 0 * E s) (-(b : ℂ) * (u : ℂ) * E u) u := by
        simpa using hE_deriv u
      refine (hE0.mul ((hh_deriv u).pow (n + 1))).congr_deriv ?_
      rw [show ((x₀ : ℝ) : ℂ) = (b : ℂ) + ((n + 1 : ℕ) : ℂ) by dsimp [b]; push_cast; ring]
      simp only [Pi.pow_apply, Nat.add_sub_cancel]; ring
    have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv2
      (((hint 1 (n + 1)).const_mul _).add ((hint 0 n).const_mul _)) (hint 0 (n + 1))
    rwa [integral_add ((hint 1 (n + 1)).const_mul _) ((hint 0 n).const_mul _),
      integral_const_mul, integral_const_mul] at h0
  have hI_deriv : HasDerivAt (fun x : ℝ ↦ (laplaceInt (n + 2) (x - ((n + 2 : ℕ) : ℝ) + 1)).re)
      ((-(1 / 2 : ℂ) * J 2 (n + 2)).re) x₀ := by
    have hb_eq : x₀ - ((n + 2 : ℕ) : ℝ) + 1 = b := by dsimp [b]; push_cast; ring
    have hL : HasDerivAt (laplaceInt (n + 2)) (-(1 / 2 : ℂ) * J 2 (n + 2))
        (x₀ - ((n + 2 : ℕ) : ℝ) + 1) := by rw [hb_eq]; exact hasDerivAt_laplaceInt (n + 2) hb₀
    have h1 := hL.scomp x₀ (((hasDerivAt_id x₀).sub_const ((n + 2 : ℕ) : ℝ)).add_const 1)
    rw [one_smul] at h1
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ h1
  have hsqrt_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x + 1))
      (1 / (2 * Real.sqrt (x₀ + 1))) x₀ :=
    (((hasDerivAt_id x₀).add_const 1).sqrt hx1.ne').congr_deriv (by simp)
  have hprod := (hsqrt_deriv.mul hI_deriv).const_mul
    ((2 : ℝ) ^ (n + 2) / (((n + 2).factorial : ℝ) * Real.sqrt (2 * Real.pi)))
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    dsimp [laplaceRight]; ring)).congr_deriv ?_
  have hcomb_cx : ((1 / (2 * (x₀ + 1)) : ℝ) : ℂ) * J 0 (n + 2) + (-(1 / 2 : ℂ) * J 2 (n + 2)) =
      ((((n + 2 : ℕ) * (n + 1 : ℕ) : ℝ) / (4 * Real.pi * x₀ * (x₀ + 1)) : ℝ) : ℂ) * J 0 n := by
    have hx0_ne : ((x₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hx1_ne : ((x₀ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx1.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : J 1 (n + 1) = (((n + 1 : ℕ) : ℂ) * cI / ((x₀ : ℝ) : ℂ)) * J 0 n := by
      apply eq_of_sub_eq_zero; field_simp [hx0_ne]; linear_combination -hIBP2
    have h1 : J 2 (n + 2) = (1 / ((x₀ + 1 : ℝ) : ℂ)) * J 0 (n + 2) +
        (((n + 2 : ℕ) : ℂ) * cI / ((x₀ + 1 : ℝ) : ℂ)) * J 1 (n + 1) := by
      apply eq_of_sub_eq_zero; field_simp [hx1_ne]; linear_combination -hIBP1
    rw [h1, h2]; push_cast
    have hx1' : (x₀ : ℂ) + 1 ≠ 0 := by exact_mod_cast hx1_ne
    field_simp [hpi_ne, hx0_ne, hx1']
    rw [show cI ^ 2 = -((1 / (2 * Real.pi) : ℝ) : ℂ) by
      dsimp [cI]; rw [div_pow, Complex.I_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by positivity [Real.pi_pos])]; push_cast; ring]
    push_cast; field_simp [hpi_ne]; ring
  have hcomb_re := congrArg Complex.re hcomb_cx
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hcomb_re
  have hsq1 : Real.sqrt (x₀ + 1) ^ 2 = x₀ + 1 := Real.sq_sqrt hx1.le
  have hL_eq : ∀ k : ℕ, laplaceInt k b = J 0 k := fun k ↦ by
    dsimp [laplaceInt, J, E, h]; simp_rw [pow_zero, one_mul]
  rw [show x₀ - ((n + 2 : ℕ) : ℝ) + 1 = b by dsimp [b]; push_cast; ring, hL_eq (n + 2),
    show 1 / (2 * Real.sqrt (x₀ + 1)) * (J 0 (n + 2)).re +
        Real.sqrt (x₀ + 1) * (-(1 / 2 : ℂ) * J 2 (n + 2)).re = Real.sqrt (x₀ + 1) *
        ((((n + 2 : ℕ) * (n + 1 : ℕ) : ℝ) / (4 * Real.pi * x₀ * (x₀ + 1))) * (J 0 n).re) by
      rw [← hcomb_re]; field_simp [(Real.sqrt_pos.mpr hx1).ne', hx1.ne']; rw [hsq1],
    deriv_schlafliFn_two hxabs, abs_of_pos (by linarith : 0 < x₀)]
  dsimp [laplaceRight]
  rw [show x₀ - 2 - (n : ℝ) + 1 = b by dsimp [b]; ring, hL_eq n, show x₀ - 2 + 1 = x₀ - 1 by ring,
    show Real.sqrt (x₀ ^ 2 - 1) = Real.sqrt (x₀ - 1) * Real.sqrt (x₀ + 1) by
      rw [← Real.sqrt_mul (by linarith), show (x₀ - 1) * (x₀ + 1) = x₀ ^ 2 - 1 by ring],
    show ((n + 2).factorial : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring,
    show (2 : ℝ) ^ (n + 2) = 4 * (2 : ℝ) ^ n by ring]
  field_simp [Real.pi_ne_zero, (by linarith : x₀ ≠ 0), hx1.ne',
    (Real.sqrt_pos.mpr (by linarith : 0 < x₀ - 1)).ne', (Real.sqrt_pos.mpr hx1).ne',
    (Real.sqrt_pos.mpr (by positivity [Real.pi_pos] : 0 < 2 * Real.pi)).ne',
    (by positivity : ((n + 2 : ℕ) : ℝ) ≠ 0), (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0),
    (by positivity : (n.factorial : ℝ) ≠ 0)]
  rw [hsq1]

private lemma continuousOn_laplaceRight {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (laplaceRight n) (Ici ((n : ℝ) - 1)) := fun x hx ↦ by
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxgt
  · rw [ContinuousWithinAt, laplaceRight_self_sub_one hn]
    have hint_lim : Tendsto (fun y : ℝ ↦ laplaceInt n (y - (n : ℝ) + 1))
        (𝓝[≥] ((n : ℝ) - 1)) (𝓝 0) := by
      rw [← integral_halfGaussianFourier_pow_eq_zero hn]
      exact tendsto_integral_filter_of_dominated_convergence
        (fun u : ℝ ↦ ‖halfGaussianFourier (u : ℂ) ^ n‖)
        (Filter.Eventually.of_forall fun y ↦
          (by have := continuous_halfGaussianFourier; fun_prop : Continuous fun u : ℝ ↦
            ((Real.exp (-(y - (n : ℝ) + 1) * u ^ 2 / 2) : ℝ) : ℂ) *
              halfGaussianFourier (u : ℂ) ^ n).aestronglyMeasurable)
        (by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact Filter.Eventually.of_forall fun u ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hy, sq_nonneg u])))
        (integrable_halfGaussianFourier_pow hn).norm
        (Filter.Eventually.of_forall fun u ↦ by
          have hc : Continuous
              (fun y : ℝ ↦ ((Real.exp (-(y - (n : ℝ) + 1) * u ^ 2 / 2) : ℝ) : ℂ)) := by fun_prop
          simpa using ((hc.continuousAt (x := (n : ℝ) - 1)).tendsto.mono_left
            nhdsWithin_le_nhds).mul_const (halfGaussianFourier (u : ℂ) ^ n))
    have hre : Tendsto (fun y : ℝ ↦ (laplaceInt n (y - (n : ℝ) + 1)).re)
        (𝓝[≥] ((n : ℝ) - 1)) (𝓝 0) := by
      simpa only [Function.comp_def, Complex.zero_re] using
        Complex.continuous_re.continuousAt.tendsto.comp hint_lim
    have hmul := ((by fun_prop : ContinuousAt (fun y : ℝ ↦ (2 : ℝ) ^ n * Real.sqrt (y + 1) /
      ((n.factorial : ℝ) * Real.sqrt (2 * Real.pi))) ((n : ℝ) - 1)).tendsto.mono_left
      nhdsWithin_le_nhds).mul hre
    rwa [mul_zero] at hmul
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (hasDerivAt_laplaceRight_add_two m (by push_cast at hxgt; linarith)).continuousAt
      |>.continuousWithinAt

private lemma schlafliFn_eq_laplaceRight {n : ℕ} {x : ℝ}
    (hx : (n = 0 ∧ -1 < x) ∨ (n = 1 ∧ 0 < x) ∨ (2 ≤ n ∧ (n : ℝ) - 1 ≤ x)) :
    schlafliFn n x = laplaceRight n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases n with _ | _ | m
    · rcases hx with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; · rw [schlafliFn_zero, laplaceRight_zero h]
      all_goals omega
    · rcases hx with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩; · omega
      · rw [schlafliFn_one, laplaceRight_one h]
      · omega
    · rcases hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hge⟩
      · omega
      · omega
      · have hD_eq := eq_of_continuousOn_Icc_of_hasDerivAt_zero (a := ((m + 2 : ℕ) : ℝ) - 1)
          (b := x) hge (((continuousOn_schlafliFn_Ici (by omega)).sub
            (continuousOn_laplaceRight (by omega))).mono Icc_subset_Ici_self)
          fun t ht ↦ by
            have hmt : (m : ℝ) + 1 < t := by push_cast at ht; linarith [ht.1]
            have hprev : schlafliFn m (t - 2) = laplaceRight m (t - 2) := ih m (by omega) <| by
              rcases m with _ | _ | k
              · exact Or.inl ⟨rfl, by linarith⟩
              · exact Or.inr (Or.inl ⟨rfl, by push_cast at hmt; linarith⟩)
              · exact Or.inr (Or.inr ⟨by omega, by push_cast at hmt ⊢; linarith⟩)
            refine ((hasDerivAt_schlafliFn_of_gt (n := m + 2) (by omega) ht.1).sub
              (hasDerivAt_laplaceRight_add_two m hmt)).congr_deriv ?_
            simp only [Nat.add_sub_cancel, hprev, sub_self]
        dsimp only [Pi.sub_apply] at hD_eq
        rw [schlafliFn_self_sub_one (by omega), laplaceRight_self_sub_one (by omega), sub_self]
          at hD_eq
        linarith

/-- Right orthant asymptotic limit $\lim_{x \to +\infty} f_n(x) = 1 / n!$. -/
theorem tendsto_schlafliFn_atTop (n : ℕ) :
    Tendsto (schlafliFn n) atTop (𝓝 (1 / (n.factorial : ℝ))) := by
  rcases n with _ | _ | m
  · simp [schlafliFn_zero_def]
  · simp [schlafliFn_one_def]
  · set N : ℕ := m + 2
    have hrescaled : ∀ᶠ x : ℝ in atTop,
        schlafliFn N x = ((2 : ℝ) ^ N / ((N.factorial : ℝ) * Real.sqrt (2 * Real.pi))) *
          Real.sqrt ((x + 1) / (x - (N : ℝ) + 1)) *
          (∫ t : ℝ, ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) *
            halfGaussianFourier ((t / Real.sqrt (x - (N : ℝ) + 1) : ℝ) : ℂ) ^ N).re := by
      filter_upwards [Ioi_mem_atTop ((N : ℝ) - 1)] with x hx
      rw [schlafliFn_eq_laplaceRight (Or.inr (Or.inr ⟨by omega, hx.le⟩))]
      dsimp [laplaceRight, laplaceInt]
      have hb : 0 < x - (N : ℝ) + 1 := by linarith [mem_Ioi.mp hx]
      set s := Real.sqrt (x - (N : ℝ) + 1)
      have hs : 0 < s := Real.sqrt_pos.mpr hb
      have hcomp := congrArg Complex.re <| Measure.integral_comp_mul_left
        (fun u : ℝ ↦ ((Real.exp (-(x - (N : ℝ) + 1) * u ^ 2 / 2) : ℝ) : ℂ) *
          halfGaussianFourier (u : ℂ) ^ N) s⁻¹
      rw [inv_inv, abs_of_pos hs, Complex.real_smul, Complex.re_ofReal_mul,
        integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
          have hsq : (x - (N : ℝ) + 1) * (s⁻¹ * t) ^ 2 = t ^ 2 := by
            rw [mul_pow, inv_pow, Real.sq_sqrt hb.le]; field_simp [hb.ne']
          rw [show -(x - (N : ℝ) + 1) * (s⁻¹ * t) ^ 2 / 2 = -t ^ 2 / 2 by linarith,
            show s⁻¹ * t = t / s by ring])] at hcomp
      rw [show (∫ u : ℝ, ((Real.exp (-(x - (N : ℝ) + 1) * u ^ 2 / 2) : ℝ) : ℂ) *
            halfGaussianFourier (u : ℂ) ^ N).re =
          s⁻¹ * (∫ t : ℝ, ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) *
            halfGaussianFourier ((t / s : ℝ) : ℂ) ^ N).re by
          rw [hcomp, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul],
        Real.sqrt_div (by linarith)]; dsimp [s]; ring
    have hratio : Tendsto (fun x : ℝ ↦ Real.sqrt ((x + 1) / (x - (N : ℝ) + 1))) atTop (𝓝 1) := by
      have hlin : ∀ c : ℝ, Tendsto (fun x : ℝ ↦ 1 + c / x) atTop (𝓝 (1 : ℝ)) := fun c ↦ by
        simpa only [add_zero, id_eq] using
          (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
      have hdiv : Tendsto (fun x : ℝ ↦ (1 + 1 / x) / (1 + (1 - (N : ℝ)) / x)) atTop (𝓝 1) := by
        have h := (hlin 1).div (hlin (1 - (N : ℝ))) one_ne_zero
        rw [div_one] at h; exact h.congr fun _ ↦ rfl
      have h2 : Tendsto (fun x : ℝ ↦ (x + 1) / (x - (N : ℝ) + 1)) atTop (𝓝 1) := hdiv.congr' (by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx; field_simp [(mem_Ioi.mp hx).ne']; ring)
      simpa only [Function.comp_def, Real.sqrt_one] using
        Real.continuous_sqrt.continuousAt.tendsto.comp h2
    have hdct : Tendsto
        (fun x : ℝ ↦ (∫ t : ℝ, ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) *
          halfGaussianFourier ((t / Real.sqrt (x - (N : ℝ) + 1) : ℝ) : ℂ) ^ N).re)
        atTop (𝓝 (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ N)) := by
      have hlim :=
        tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
          (Filter.Eventually.of_forall fun x ↦
            (by have := continuous_halfGaussianFourier; fun_prop : Continuous fun t : ℝ ↦
              ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) *
                halfGaussianFourier ((t / Real.sqrt (x - (N : ℝ) + 1) : ℝ) : ℂ) ^ N)
              |>.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow]
            exact mul_le_of_le_one_right (Real.exp_pos _).le
              (norm_halfGaussianFourier_pow_le_one N _))
          integrable_stdNormal (Filter.Eventually.of_forall fun t ↦ by
            have harg : Tendsto (fun x : ℝ ↦ t / Real.sqrt (x - (N : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
                ((tendsto_id.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
            have hlim_t := ((by have := continuous_halfGaussianFourier; fun_prop :
              Continuous fun u : ℝ ↦ halfGaussianFourier (u : ℂ) ^ N).continuousAt
                (x := 0)).tendsto.comp harg
            rw [Function.comp_def, Complex.ofReal_zero, halfGaussianFourier_zero] at hlim_t
            exact hlim_t.const_mul ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ))
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
      have hval : (∫ t : ℝ, ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * (1 / 2 : ℂ) ^ N).re =
          Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ N := by
        rw [integral_mul_const, show (∫ t : ℝ, ((Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) =
            ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) by
          rw [← integral_stdNormal]
          simpa using Complex.ofRealCLM.integral_comp_comm integrable_stdNormal,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rwa [Function.comp_def, hval] at hre
    have hmul := (hratio.const_mul
      ((2 : ℝ) ^ N / ((N.factorial : ℝ) * Real.sqrt (2 * Real.pi)))).mul hdct
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity [Real.pi_pos])).ne'
    rw [show ((2 : ℝ) ^ N / ((N.factorial : ℝ) * Real.sqrt (2 * Real.pi))) * 1 *
        (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ N) = 1 / (N.factorial : ℝ) by
      calc _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ N *
            (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) / (N.factorial : ℝ) := by
            rw [mul_pow]; ring
        _ = 1 / (N.factorial : ℝ) := by rw [div_self hne]; norm_num] at hmul
    exact hmul.congr' (hrescaled.mono fun _ h ↦ h.symm)

/-- Continuity of the angular Schläfli function $F_n(\alpha)$ at $\alpha = \pi / 4$. -/
theorem continuousAt_schlafliAngleFn_pi_div_four (n : ℕ) :
    ContinuousAt (schlafliAngleFn n) (Real.pi / 4) := by
  rw [ContinuousAt, schlafliAngleFn_of_cos_eq_zero n (by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]),
    Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (tendsto_schlafliFn_atTop n) ε hε
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp
    ((tendsto_schlafliFn_atBot n).comp tendsto_neg_atTop_atBot) ε hε
  let M : ℝ := max (max M₁ M₂) 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ, hδ, hδ_cos⟩ := Metric.continuousAt_iff.mp
    (by fun_prop : ContinuousAt (fun α : ℝ ↦ Real.cos (2 * α)) (Real.pi / 4))
    (1 / M) (one_div_pos.mpr hMpos)
  refine ⟨δ, hδ, fun α hα ↦ ?_⟩
  by_cases hcos : Real.cos (2 * α) = 0
  · rw [schlafliAngleFn_of_cos_eq_zero n hcos, dist_self]; exact hε
  · rw [schlafliAngleFn_of_cos_ne_zero n hcos]
    have hsec_gt : M < |Real.sec (2 * α)| := by
      rw [Real.sec_def, abs_inv, lt_inv_comm₀ hMpos (abs_pos.mpr hcos)]
      simpa [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, Real.dist_eq,
        one_div] using hδ_cos hα
    rcases lt_or_gt_of_ne hcos with hneg | hpos
    · rw [Real.sec_def, abs_of_neg (inv_lt_zero.mpr hneg)] at hsec_gt
      simpa [Function.comp_def, neg_neg] using hM₂ (-Real.sec (2 * α)) (by
        rw [Real.sec_def]; linarith [(le_max_right M₁ M₂).trans (le_max_left _ (1 : ℝ))])
    · rw [Real.sec_def, abs_of_pos (inv_pos.mpr hpos)] at hsec_gt
      exact hM₁ (Real.sec (2 * α)) (by
        rw [Real.sec_def]; linarith [(le_max_left M₁ M₂).trans (le_max_left _ (1 : ℝ))])

/-! ### Hyperbolic-tangent series expansions and Leech--Coxeter values -/

/-- Hyperbolic-tangent expansion of odd-index Schläfli functions in terms of even-index Schläfli
functions for all $m \in \mathbb{N}$ and $x \le -1$ or $x \ge 2 m$. -/
theorem schlafliFn_odd_eq_sum_tanhCoeff (m : ℕ) {x : ℝ} (hx : x ≤ -1 ∨ (2 * m : ℝ) ≤ x) :
    schlafliFn (2 * m + 1) x =
      ∑ k ∈ Finset.Icc 1 (m + 1), Real.tanhCoeff k * schlafliFn (2 * (m + 1 - k)) x := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    let D : ℝ → ℝ := fun y ↦ schlafliFn (2 * (m + 1) + 1) y -
      ∑ k ∈ Finset.Icc 1 (m + 2), Real.tanhCoeff k * schlafliFn (2 * (m + 2 - k)) y
    have hsplit : ∀ z : ℝ,
        ∑ k ∈ Finset.Icc 1 (m + 2), Real.tanhCoeff k * schlafliFn (2 * (m + 2 - k)) z =
        (∑ k ∈ Finset.Icc 1 (m + 1), Real.tanhCoeff k * schlafliFn (2 * (m + 2 - k)) z) +
          Real.tanhCoeff (m + 2) := fun _ ↦ by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2)]
      simp only [Nat.sub_self, mul_zero, schlafliFn_zero, mul_one]
    have hD_deriv : ∀ y : ℝ, (y < -1 ∨ (2 * (m + 1) : ℝ) < y) → HasDerivAt D 0 y := fun y hy ↦ by
      have hstep : ∀ {k : ℕ}, 2 ≤ k → (y < -1 ∨ (k : ℝ) - 1 < y) →
          HasDerivAt (schlafliFn k) (schlafliFn (k - 2) (y - 2) * deriv (schlafliFn 2) y) y :=
        fun hk hd ↦ hd.elim (hasDerivAt_schlafliFn_of_lt_neg_one hk)
          (hasDerivAt_schlafliFn_of_gt hk)
      have hS : HasDerivAt (fun z : ℝ ↦ ∑ k ∈ Finset.Icc 1 (m + 1),
            Real.tanhCoeff k * schlafliFn (2 * (m + 2 - k)) z)
          ((∑ k ∈ Finset.Icc 1 (m + 1),
            Real.tanhCoeff k * schlafliFn (2 * (m + 1 - k)) (y - 2)) *
              deriv (schlafliFn 2) y) y := by
        rw [Finset.sum_mul]
        refine HasDerivAt.fun_sum fun k hk ↦ ?_
        have ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        refine ((hstep (k := 2 * (m + 2 - k)) (by omega) (hy.imp id fun h ↦ by
          have : ((2 * (m + 2 - k) : ℕ) : ℝ) ≤ (2 * (m + 1) : ℝ) := by exact_mod_cast (by omega)
          linarith)).const_mul (Real.tanhCoeff k)).congr_deriv ?_
        rw [show 2 * (m + 2 - k) - 2 = 2 * (m + 1 - k) by omega]; ring
      have hR := (hS.add_const (Real.tanhCoeff (m + 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hsplit)
      refine ((hstep (k := 2 * (m + 1) + 1) (by omega)
        (hy.imp id fun h ↦ by push_cast; linarith)).sub hR).congr_deriv ?_
      rw [show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega,
        ih (x := y - 2) (hy.imp (fun h ↦ by linarith) (fun h ↦ by linarith)), sub_self]
    have hsum_lim : ∑ k ∈ Finset.Icc 1 (m + 2),
        Real.tanhCoeff k * (1 / ((2 * (m + 2 - k)).factorial : ℝ)) =
        1 / ((2 * (m + 1) + 1).factorial : ℝ) := by
      simpa only [mul_one_div] using Real.sum_Icc_tanhCoeff_div_even_factorial (m + 1)
    rcases hx with hle | hge
    · have hD_cont : ContinuousOn D (Iic (-1)) :=
        (continuousOn_schlafliFn_Iic _).sub (continuousOn_finsetSum _ fun _ _ ↦
          continuousOn_const.mul (continuousOn_schlafliFn_Iic _))
      have hD_lim : Tendsto D atBot (𝓝 0) := by
        have hsub := (tendsto_schlafliFn_atBot (2 * (m + 1) + 1)).sub
          (tendsto_finsetSum (Finset.Icc 1 (m + 2)) fun k _ ↦
            (tendsto_schlafliFn_atBot (2 * (m + 2 - k))).const_mul (Real.tanhCoeff k))
        rwa [hsum_lim, sub_self] at hsub
      exact sub_eq_zero.mp <| tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot x] with y hy
        exact (eq_of_continuousOn_Icc_of_hasDerivAt_zero hy
          (hD_cont.mono fun _ hz ↦ mem_Iic.mpr (hz.2.trans hle))
          (fun t ht ↦ hD_deriv t (Or.inl (lt_of_lt_of_le ht.2 hle)))).symm)) hD_lim
    · have hD_cont : ContinuousOn D (Ici (2 * (m + 1) : ℝ)) :=
        ((continuousOn_schlafliFn_Ici (n := 2 * (m + 1) + 1) (by omega)).mono
          fun _ hz ↦ mem_Ici.mpr (by push_cast; linarith [mem_Ici.mp hz])).sub
          (continuousOn_finsetSum _ fun k hk ↦ continuousOn_const.mul <| by
            have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
            rcases eq_or_lt_of_le hk2 with rfl | hklt
            · simp only [Nat.sub_self, mul_zero]; exact continuous_schlafliFn_zero.continuousOn
            · refine (continuousOn_schlafliFn_Ici (n := 2 * (m + 2 - k)) (by omega)).mono
                fun _ hz ↦ mem_Ici.mpr ?_
              have : ((2 * (m + 2 - k) : ℕ) : ℝ) ≤ (2 * (m + 1) : ℝ) :=
                by exact_mod_cast (by omega)
              linarith [mem_Ici.mp hz])
      have hD_lim : Tendsto D atTop (𝓝 0) := by
        have hsub := (tendsto_schlafliFn_atTop (2 * (m + 1) + 1)).sub
          (tendsto_finsetSum (Finset.Icc 1 (m + 2)) fun k _ ↦
            (tendsto_schlafliFn_atTop (2 * (m + 2 - k))).const_mul (Real.tanhCoeff k))
        rwa [hsum_lim, sub_self] at hsub
      exact sub_eq_zero.mp <| tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop x] with y hy
        exact eq_of_continuousOn_Icc_of_hasDerivAt_zero hy
          (hD_cont.mono fun _ hz ↦ mem_Ici.mpr (by push_cast at hge ⊢; linarith [hz.1]))
          (fun t ht ↦ hD_deriv t (Or.inr (by push_cast at hge ⊢; linarith [ht.1]))))) hD_lim

/-- Even-dimension diagonal reduction: for every $m \ge 1$,
$f_{2m}(2m) = \sum_{j = 1}^m (-\mathrm{tanhCoeff}(j + 1))\, f_{2(m - j)}(2m)$. -/
theorem schlafliFn_even_at_self_eq_sum_tanhCoeff {m : ℕ} (hm : 1 ≤ m) :
    schlafliFn (2 * m) (2 * m) =
      ∑ j ∈ Finset.Icc 1 m, (-Real.tanhCoeff (j + 1)) * schlafliFn (2 * (m - j)) (2 * m) := by
  have h17 := schlafliFn_odd_eq_sum_tanhCoeff m (x := (2 * m : ℝ)) (Or.inr le_rfl)
  rw [show (2 * m : ℝ) = ((2 * m + 1 : ℕ) : ℝ) - 1 by push_cast; ring,
    schlafliFn_self_sub_one (by omega),
    show ((2 * m + 1 : ℕ) : ℝ) - 1 = (2 * m : ℝ) by push_cast; ring,
    ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)] at h17
  simp only [Real.tanhCoeff_one, Nat.add_sub_cancel, one_mul] at h17
  have hbij : ∑ k ∈ (Finset.Icc 1 (m + 1)).erase 1,
      Real.tanhCoeff k * schlafliFn (2 * (m + 1 - k)) (2 * m) =
      ∑ j ∈ Finset.Icc 1 m, Real.tanhCoeff (j + 1) * schlafliFn (2 * (m - j)) (2 * m) :=
    Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_erase, Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by simp only [Finset.mem_erase, Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + 1, by simp only [Finset.mem_erase, Finset.mem_Icc] at hj ⊢; omega,
        Nat.add_sub_cancel j 1⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_erase, Finset.mem_Icc] at hk
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k), show m - (k - 1) = m + 1 - k by omega])
  rw [hbij] at h17
  rw [show ∑ j ∈ Finset.Icc 1 m, (-Real.tanhCoeff (j + 1)) * schlafliFn (2 * (m - j)) (2 * m) =
      -(∑ j ∈ Finset.Icc 1 m, Real.tanhCoeff (j + 1) * schlafliFn (2 * (m - j)) (2 * m)) by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  linarith

/-- Explicit evaluation $f_4(4) = \frac{1}{3 \pi} \mathrm{arcsec}(4) - \frac{2}{15}$. -/
theorem schlafliFn_four_at_four :
    schlafliFn 4 4 = (1 / (3 * Real.pi)) * Real.arcsec 4 - 2 / 15 := by
  have h := schlafliFn_even_at_self_eq_sum_tanhCoeff (m := 2) (by omega)
  norm_num [Finset.sum_Icc_succ_top] at h
  rw [h, schlafliFn_two_of_one_le (by norm_num)]; ring

/-- Explicit odd-order reduction $f_5(x) = f_4(x) - \frac{1}{3} f_2(x) + \frac{2}{15}$ for
$x \le -1$ or $x \ge 4$. -/
theorem schlafliFn_five_eq {x : ℝ} (hx : x ≤ -1 ∨ 4 ≤ x) :
    schlafliFn 5 x = schlafliFn 4 x - (1 / 3) * schlafliFn 2 x + 2 / 15 := by
  have h := schlafliFn_odd_eq_sum_tanhCoeff 2 (x := x) (hx.imp id fun h4 ↦ by norm_num; exact h4)
  norm_num [Finset.sum_Icc_succ_top, Real.tanhCoeff_one, Real.tanhCoeff_two,
    Real.tanhCoeff_three] at h
  linarith

/-- Explicit even-order diagonal reduction
$f_6(6) = \frac{1}{3} f_4(6) - \frac{2}{15} f_2(6) + \frac{17}{315}$. -/
theorem schlafliFn_six_at_six :
    schlafliFn 6 6 = (1 / 3) * schlafliFn 4 6 - (2 / 15) * schlafliFn 2 6 + 17 / 315 := by
  have h := schlafliFn_even_at_self_eq_sum_tanhCoeff (m := 3) (by omega)
  norm_num [Finset.sum_Icc_succ_top, Real.tanhCoeff_two, Real.tanhCoeff_three,
    Real.tanhCoeff_four] at h
  linarith

/-! ### Closed form and twelve-digit Table 1 enclosure for $q_4(4)$ -/

/-- Closed form $q_4(4) = 3 \pi \mathrm{arcsec}(4) - \frac{6}{5} \pi^2$ of the regularized
Schläfli function in dimension $n = 4$ at $x = 4$. -/
theorem schlafliRegFn_four_at_four :
    schlafliRegFn 4 4 = 3 * Real.pi * Real.arcsec 4 - (6 / 5) * Real.pi ^ 2 := by
  rw [schlafliRegFn_of_ne 4 (by norm_num : (4 : ℝ) ≠ (4 : ℕ) - 1), schlafliFn_four_at_four,
    schlafliRegFactor_of_even (by decide : Even 4)]
  simp only [Nat.cast_ofNat]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hf2 : (((4 / 2 : ℕ).factorial : ℕ) : ℝ) = 2 := by
    exact_mod_cast (by decide : (4 / 2).factorial = 2)
  have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by
    exact_mod_cast (by decide : Nat.factorial 4 = 24)
  rw [show (4 : ℝ) - 4 + 1 = 1 by ring, Real.one_rpow, mul_one,
    show (4 : ℝ) / 2 = (2 : ℝ) by ring, Real.rpow_two, hsqrt4, hf2, hf4]
  field_simp [Real.pi_ne_zero]; ring

private noncomputable def arcsinPoly (u : ℝ) : ℝ :=
  1 + (1 / 2) * u + (3 / 8) * u ^ 2 + (5 / 16) * u ^ 3 + (35 / 128) * u ^ 4 +
    (63 / 256) * u ^ 5 + (231 / 1024) * u ^ 6 + (429 / 2048) * u ^ 7 +
    (6435 / 32768) * u ^ 8 + (12155 / 65536) * u ^ 9

private noncomputable def arcsinRem (u : ℝ) : ℝ :=
  46189 / 131072 + (20995 / 131072) * u + (230945 / 2097152) * u ^ 2 +
    (88825 / 1048576) * u ^ 3 + (1154725 / 16777216) * u ^ 4 +
    (969969 / 16777216) * u ^ 5 + (53348295 / 1073741824) * u ^ 6 +
    (5827965 / 134217728) * u ^ 7 + (165125675 / 4294967296) * u ^ 8 +
    (147744025 / 4294967296) * u ^ 9

private noncomputable def arcsinPrim (t : ℝ) : ℝ :=
  t + (1 / 6) * t ^ 3 + (3 / 40) * t ^ 5 + (5 / 112) * t ^ 7 + (35 / 1152) * t ^ 9 +
    (63 / 2816) * t ^ 11 + (231 / 13312) * t ^ 13 + (429 / 30720) * t ^ 15 +
    (6435 / 557056) * t ^ 17 + (12155 / 1245184) * t ^ 19

private lemma arcsin_quarter_bounds :
    arcsinPrim (1 / 4) ≤ Real.arcsin (1 / 4) ∧
      Real.arcsin (1 / 4) ≤ arcsinPrim (1 / 4) + (1 / 4 : ℝ) ^ 21 / 21 := by
  have hint_arcsin :
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), 1 / Real.sqrt (1 - t ^ 2) = Real.arcsin (1 / 4) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      Real.continuous_arcsin.continuousOn
      (fun t ht ↦ Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))
      ((continuousOn_const.div (by fun_prop) fun t ht ↦
        (Real.sqrt_pos.mpr (by rw [uIcc_of_le (by norm_num)] at ht; nlinarith [ht.1, ht.2])).ne'
        ).intervalIntegrable),
      Real.arcsin_zero, sub_zero]
  have hderiv_prim : ∀ t : ℝ, HasDerivAt arcsinPrim (arcsinPoly (t ^ 2)) t := fun t ↦ by
    refine ((((((((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).const_mul (1 / 6))).add
      ((hasDerivAt_pow 5 t).const_mul (3 / 40))).add
      ((hasDerivAt_pow 7 t).const_mul (5 / 112))).add
      ((hasDerivAt_pow 9 t).const_mul (35 / 1152))).add
      ((hasDerivAt_pow 11 t).const_mul (63 / 2816))).add
      ((hasDerivAt_pow 13 t).const_mul (231 / 13312))).add
      ((hasDerivAt_pow 15 t).const_mul (429 / 30720))).add
      ((hasDerivAt_pow 17 t).const_mul (6435 / 557056))).add
      ((hasDerivAt_pow 19 t).const_mul (12155 / 1245184))).congr_deriv ?_
    dsimp [arcsinPoly]; ring
  have hint_low : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), arcsinPoly (t ^ 2) = arcsinPrim (1 / 4) := by
    have h0 : arcsinPrim 0 = 0 := by dsimp [arcsinPrim]; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (fun t _ ↦ (hderiv_prim t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hderiv_prim t)
      (by dsimp [arcsinPoly]; exact (by fun_prop : Continuous _).intervalIntegrable _ _),
      h0, sub_zero]
  have hint_high : ∫ t in (0 : ℝ)..(1 / 4 : ℝ), (arcsinPoly (t ^ 2) + t ^ 20) =
      arcsinPrim (1 / 4) + (1 / 4 : ℝ) ^ 21 / 21 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ arcsinPrim s + s ^ 21 / 21)
        (arcsinPoly (t ^ 2) + t ^ 20) t := fun t ↦
      ((hderiv_prim t).add (((hasDerivAt_pow 21 t).div_const 21).congr_deriv (by ring)))
    have h0 : arcsinPrim 0 + (0 : ℝ) ^ 21 / 21 = 0 := by dsimp [arcsinPrim]; norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ hd t)
      (by dsimp [arcsinPoly]; exact (by fun_prop : Continuous _).intervalIntegrable _ _),
      h0, sub_zero]
  have hpoly_alg : ∀ u : ℝ, (1 - u) * arcsinPoly u ^ 2 = 1 - u ^ 10 * arcsinRem u := fun _ ↦ by
    dsimp [arcsinPoly, arcsinRem]; ring
  have hpt : ∀ t ∈ Icc (0 : ℝ) (1 / 4 : ℝ),
      arcsinPoly (t ^ 2) ≤ 1 / Real.sqrt (1 - t ^ 2) ∧
        1 / Real.sqrt (1 - t ^ 2) ≤ arcsinPoly (t ^ 2) + t ^ 20 := fun t ht ↦ by
    set u : ℝ := t ^ 2
    have hu0 : 0 ≤ u := sq_nonneg t
    have hu1 : u ≤ 1 / 16 := by dsimp [u]; nlinarith [ht.1, ht.2]
    have h1u : 0 < 1 - u := by linarith
    have hs_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
    have hP_ge : 1 ≤ arcsinPoly u := by
      dsimp [arcsinPoly]
      have : 0 ≤ (1 / 2) * u + (3 / 8) * u ^ 2 + (5 / 16) * u ^ 3 + (35 / 128) * u ^ 4 +
          (63 / 256) * u ^ 5 + (231 / 1024) * u ^ 6 + (429 / 2048) * u ^ 7 +
          (6435 / 32768) * u ^ 8 + (12155 / 65536) * u ^ 9 := by positivity
      linarith
    have hR_nonneg : 0 ≤ arcsinRem u := by dsimp [arcsinRem]; positivity
    have hR_le_one : arcsinRem u ≤ 1 := by
      have hpow : ∀ k : ℕ, u ^ k ≤ 1 := fun k ↦ pow_le_one₀ hu0 (by linarith)
      dsimp [arcsinRem]
      linarith [hpow 1, hpow 2, hpow 3, hpow 4, hpow 5, hpow 6, hpow 7, hpow 8, hpow 9]
    constructor
    · rw [le_div_iff₀ hs_pos]
      refine le_of_sq_le_sq ?_ (by linarith)
      rw [mul_pow, Real.sq_sqrt h1u.le, mul_comm, hpoly_alg u, one_pow]
      nlinarith [pow_nonneg hu0 10]
    · rw [div_le_iff₀ hs_pos]
      refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) hs_pos.le)
      rw [mul_pow, Real.sq_sqrt h1u.le, one_pow,
        show (arcsinPoly u + t ^ 20) ^ 2 * (1 - u) =
          (1 - u) * arcsinPoly u ^ 2 + 2 * (1 - u) * arcsinPoly u * u ^ 10 +
            (1 - u) * u ^ 20 by dsimp [u]; ring,
        hpoly_alg u]
      have hmid : arcsinRem u ≤ 2 * (1 - u) * arcsinPoly u := by nlinarith
      nlinarith [pow_nonneg hu0 10, pow_nonneg hu0 20]
  have hint_ker : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sqrt (1 - t ^ 2)) volume 0 (1 / 4) :=
    (continuousOn_const.div (by fun_prop) fun t ht ↦
      (Real.sqrt_pos.mpr (by rw [uIcc_of_le (by norm_num)] at ht; nlinarith [ht.1, ht.2])).ne'
      ).intervalIntegrable
  rw [← hint_arcsin, ← hint_high, ← hint_low]
  exact ⟨intervalIntegral.integral_mono_on (by norm_num)
      (by dsimp [arcsinPoly]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      hint_ker (fun t ht ↦ (hpt t ht).1),
    intervalIntegral.integral_mono_on (by norm_num) hint_ker
      (by dsimp [arcsinPoly]; exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun t ht ↦ (hpt t ht).2)⟩

/-- Rigorous twelve-decimal-place enclosure $|q_4(4) - 0.579426020542| < 5 \times 10^{-13}$
verifying the $n = 4$ entry of Table 1. -/
theorem abs_schlafliRegFn_four_at_four_sub_table1_lt :
    |schlafliRegFn 4 4 - 0.579426020542| < 5 * 10 ^ (-13 : ℤ) := by
  have hform : schlafliRegFn 4 4 =
      (3 / 10) * Real.pi ^ 2 - 3 * Real.pi * Real.arcsin (1 / 4) := by
    rw [schlafliRegFn_four_at_four, Real.arcsec_def, Real.arccos_eq_pi_div_two_sub_arcsin]
    norm_num; ring
  obtain ⟨hs_low, hs_high⟩ := arcsin_quarter_bounds
  have hs_pos : 0 < arcsinPrim (1 / 4) := by dsimp [arcsinPrim]; norm_num
  have hpi_low : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hpi_high : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  let pL : ℝ := 3.14159265358979323846
  let pU : ℝ := 3.14159265358979323847
  let sL : ℝ := arcsinPrim (1 / 4)
  let sU : ℝ := arcsinPrim (1 / 4) + (1 / 4 : ℝ) ^ 21 / 21
  have hq_low : (3 / 10) * pL ^ 2 - 3 * pU * sU ≤ schlafliRegFn 4 4 := by
    rw [hform]; dsimp [pL, pU, sU] at *
    nlinarith [Real.arcsin_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hq_high : schlafliRegFn 4 4 ≤ (3 / 10) * pU ^ 2 - 3 * pL * sL := by
    rw [hform]; dsimp [pL, pU, sL] at *
    nlinarith
  have hnum_low :
      0.579426020542 - 5 * 10 ^ (-13 : ℤ) < (3 / 10) * pL ^ 2 - 3 * pU * sU := by
    dsimp [pL, pU, sU, arcsinPrim]; norm_num
  have hnum_high :
      (3 / 10) * pU ^ 2 - 3 * pL * sL < 0.579426020542 + 5 * 10 ^ (-13 : ℤ) := by
    dsimp [pL, pU, sL, arcsinPrim]; norm_num
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### Sphere-packing, kissing-number, and quantizer bounds -/

/-- Strict positivity of the Rogers sphere-packing bound quantity for $n \ge 1$. -/
theorem rogersSpherePackingBound_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < rogersSpherePackingBound n := by
  rw [rogersSpherePackingBound_apply]
  have := schlafliFn_self_pos n; have := Metric.unitBallVolume_pos n; positivity

/-- Rogers sphere-packing density equals $1$ in dimension $n = 1$. -/
theorem rogersSpherePackingBound_one : rogersSpherePackingBound 1 = 1 := by
  rw [rogersSpherePackingBound_apply, Metric.unitBallVolume_one]
  simp only [Nat.cast_one, Nat.factorial_one, one_pow, mul_one, schlafliFn_one]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ← Real.rpow_add two_pos,
    show -(3 / 2 : ℝ) + 1 / 2 = -1 by ring, Real.rpow_neg_one]; norm_num

/-- Rogers sphere-packing density equals $\pi / (2 \sqrt{3})$ in dimension $n = 2$. -/
theorem rogersSpherePackingBound_two :
    rogersSpherePackingBound 2 = Real.pi / (2 * Real.sqrt 3) := by
  rw [rogersSpherePackingBound_apply, Metric.unitBallVolume_two]
  simp only [Nat.cast_ofNat, Nat.factorial_two]
  rw [schlafliFn_two_of_one_le (by norm_num), Real.arcsec_two,
    show -(3 * (2 : ℝ) / 2) = (-3 : ℝ) by ring, show (2 : ℝ) + 1 = 3 by norm_num,
    ← Real.sqrt_eq_rpow, show (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 by
      rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

/-- Rogers sphere-packing bound equals $3 \sqrt{2} (\mathrm{arcsec}(3) - \pi / 3)$ in dimension
$n = 3$. -/
theorem rogersSpherePackingBound_three :
    rogersSpherePackingBound 3 = 3 * Real.sqrt 2 * (Real.arcsec 3 - Real.pi / 3) := by
  have hv3 : Metric.unitBallVolume 3 = 4 * Real.pi / 3 := by
    have h := Metric.unitSphereArea_def 3
    rw [unitSphereArea_three] at h; push_cast at h; linarith
  rw [rogersSpherePackingBound_apply, hv3]
  simp only [Nat.cast_ofNat]
  have hf3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by
    exact_mod_cast (by decide : Nat.factorial 3 = 6)
  rw [schlafliFn_three_of_one_le (by norm_num),
    show -(3 * (3 : ℝ) / 2) = (-5 : ℝ) + (1 / 2 : ℝ) by ring, Real.rpow_add two_pos,
    show (2 : ℝ) ^ (-5 : ℝ) = 1 / 32 by
      rw [show (-5 : ℝ) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, show (3 : ℝ) + 1 = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num), hf3]
  field_simp [Real.pi_ne_zero]; ring

/-- Nonnegativity of the Coxeter kissing-number bound quantity for every $n \in \mathbb{N}$. -/
theorem coxeterKissingBound_nonneg (n : ℕ) : 0 ≤ coxeterKissingBound n := by
  rw [coxeterKissingBound_apply, Int.floor_nonneg]
  have hnum : 0 < schlafliFn (n - 1) n := by
    rcases n with _ | _ | _ | m
    · simp
    · simp
    · simp
    · exact schlafliFn_pos_of_gt (by omega) (by push_cast; linarith)
  have hden := schlafliFn_self_pos n
  positivity

/-- Coxeter kissing-number bound equals $2$ in dimension $n = 1$. -/
theorem coxeterKissingBound_one : coxeterKissingBound 1 = 2 := by
  rw [coxeterKissingBound_apply]; norm_num

/-- Coxeter kissing-number bound equals $6$ in dimension $n = 2$. -/
theorem coxeterKissingBound_two : coxeterKissingBound 2 = 6 := by
  rw [coxeterKissingBound_apply]
  simp only [Nat.reduceSub, Nat.cast_ofNat, schlafliFn_one, mul_one]
  rw [schlafliFn_two_of_one_le (by norm_num), Real.arcsec_two,
    show (2 : ℝ) / ((1 / Real.pi) * (Real.pi / 3)) = 6 by field_simp [Real.pi_ne_zero]; ring]
  exact Int.floor_ofNat 6

/-- Coxeter kissing-number bound equals $13$ in dimension $n = 3$ (strictly exceeding the exact
three-dimensional kissing number $12$). -/
theorem coxeterKissingBound_three : coxeterKissingBound 3 = 13 := by
  rw [coxeterKissingBound_apply]; simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [schlafliFn_two_of_one_le (by norm_num), schlafliFn_three_of_one_le (by norm_num)]
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hcos_gt : (1 / 3 : ℝ) < Real.cos (7 * Real.pi / 18) := by
    rw [show 7 * Real.pi / 18 = Real.pi / 2 - Real.pi / 9 by ring, Real.cos_pi_div_two_sub]
    set t : ℝ := Real.pi / 9
    have ht1 : (0.349 : ℝ) < t := by dsimp [t]; linarith
    have ht2 : t < (0.35 : ℝ) := by dsimp [t]; linarith
    have hb := Real.sin_bound (x := t) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith : 0 < t)] at hb
    have hlow := (abs_le.mp hb).1
    have h2 : t ^ 2 < 0.1225 := by nlinarith
    have h3 : t ^ 3 < 0.0429 := by nlinarith
    have h5 : t ^ 5 < 0.0053 := by nlinarith
    linarith
  have hcos_lt : Real.cos (13 * Real.pi / 33) < (1 / 3 : ℝ) := by
    rw [show 13 * Real.pi / 33 = Real.pi / 2 - 7 * Real.pi / 66 by ring, Real.cos_pi_div_two_sub]
    set t : ℝ := 7 * Real.pi / 66
    have ht1 : (0.333 : ℝ) < t := by dsimp [t]; linarith
    have ht2 : t < (0.3333 : ℝ) := by dsimp [t]; linarith
    have hb := Real.sin_bound (x := t) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith : 0 < t)] at hb
    have hup := (abs_le.mp hb).2
    have h2l : (0.1108 : ℝ) < t ^ 2 := by nlinarith
    have h2u : t ^ 2 < 0.1112 := by nlinarith
    have h3l : (0.0368 : ℝ) < t ^ 3 := by nlinarith
    have h5u : t ^ 5 < 0.0042 := by nlinarith
    linarith
  have harc_gt : 7 * Real.pi / 18 < Real.arcsec 3 := by
    rw [Real.arcsec_def, ← Real.arccos_cos (by linarith : (0 : ℝ) ≤ 7 * Real.pi / 18)
      (by linarith : 7 * Real.pi / 18 ≤ Real.pi)]
    exact Real.arccos_lt_arccos (by linarith) (by norm_num; exact hcos_gt) (Real.cos_le_one _)
  have harc_lt : Real.arcsec 3 < 13 * Real.pi / 33 := by
    rw [Real.arcsec_def, ← Real.arccos_cos (by linarith : (0 : ℝ) ≤ 13 * Real.pi / 33)
      (by linarith : 13 * Real.pi / 33 ≤ Real.pi)]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) (by norm_num; exact hcos_lt) (by norm_num)
  have hden : 0 < 1 / Real.pi * Real.arcsec 3 - 1 / 3 := by
    rw [sub_pos, one_div_mul_eq_div, lt_div_iff₀ Real.pi_pos]; linarith
  rw [Int.floor_eq_iff]; push_cast
  exact ⟨by rw [le_div_iff₀ hden]; field_simp [Real.pi_ne_zero]; linarith,
    by rw [div_lt_iff₀ hden]; field_simp [Real.pi_ne_zero]; linarith⟩

/-- Real-cast identity $H_m = \sum_{i = 1}^m 1 / i$ for the $m$-th harmonic number. -/
theorem harmonic_cast_eq_sum_Icc (m : ℕ) :
    (harmonic m : ℝ) = ∑ i ∈ Finset.Icc 1 m, 1 / (i : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Rat.cast_add, ih]
    push_cast; ring

/-- Strict positivity of the Conway--Sloane dimensional quantizer bound quantity for $n \ge 1$. -/
theorem conwaySloaneQuantizerBound_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < conwaySloaneQuantizerBound n := by
  have hnum_ge : ∀ k : ℕ,
      1 / 3 ≤ ((k + 1 : ℕ) : ℝ) + 3 - 2 * (harmonic (k + 3) : ℝ) := fun k ↦ by
    induction k with
    | zero =>
      norm_num [harmonic, Finset.sum_range_succ]
    | succ j ih =>
      rw [show j + 1 + 3 = (j + 3) + 1 by omega, harmonic_succ, Rat.cast_add]
      push_cast at ih ⊢
      have hstep : 0 ≤ 1 - 2 * (((j : ℝ) + 3 + 1)⁻¹) := by
        rw [sub_nonneg, ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [conwaySloaneQuantizerBound_apply]
  have hnum : 0 < ((k + 1 : ℕ) : ℝ) + 3 - 2 * (harmonic (k + 1 + 2) : ℝ) := by
    have h := hnum_ge k
    rw [show k + 1 + 2 = k + 3 by omega]
    linarith
  have hf := schlafliFn_self_pos (k + 1)
  have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hfact_pos : (0 : ℝ) < (((k + 1).factorial : ℕ) : ℝ) := by positivity
  positivity

/-- Conway--Sloane quantizer bound equals $1 / 12$ in dimension $n = 1$. -/
theorem conwaySloaneQuantizerBound_one : conwaySloaneQuantizerBound 1 = 1 / 12 := by
  rw [conwaySloaneQuantizerBound_apply]
  simp only [Nat.cast_one, Nat.factorial_one, schlafliFn_one, Real.one_rpow, mul_one, div_one,
    Real.rpow_one]
  norm_num [harmonic, Finset.sum_range_succ]

end Papers.arxiv_2401_11517
