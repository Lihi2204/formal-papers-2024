module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr B. Plachenov, Aleksei. P. Kiselev,
   "Unidirectional pulses: relatively undistorted quasi-spherical waves, Fourier-Bessel
   integrals, and plane-waves decompositions", arXiv:2403.09694 (v3),
   https://arxiv.org/abs/2403.09694v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09694.PlaneWaveDecomp
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weyl Plane-Wave Identity and Monochromatic Superpositions (Sections 3.1–3.2)

This module completes the formalization of Sections 3.1 and 3.2 of Plachenov and Kiselev
(`arXiv:2403.09694v3`):

* **2D Weyl / Sommerfeld plane-wave identity (`quasiSphericalExponentialMode_eq_weyl2D`)**:
  Combining the complex Schwinger proper-time representation (`integral_Ioi_exp_sub_inv_sq`,
  `integral_Ioi_inv_sq_mul_exp_sub_inv_sq`) with the 2D Gaussian Fourier transform
  (`fourierIntegral_gaussian`) near the imaginary axis and analytic continuation across the upper
  half-plane `{w : ℂ | 0 < w.im}`, we prove for every $\kappa > 0$, $c > 0$, $\tau > 0$
  ($b = c\tau$), $t \in \mathbb{R}$, and $\mathbf{R} = (x, y, z) \in \mathbb{R}^3$:
  $$-\frac{i}{2\pi} \int_{-\infty}^{\infty} dk_x \int_{-\infty}^{\infty} dk_y\,
    \frac{e^{i[k(ct+ib) - \kappa(z+ib) - k_x x - k_y y]}}{k}
    = \frac{e^{i\kappa\theta(t,\mathbf{R})}}{S(t,\mathbf{R})},
    \quad k = \sqrt{k_x^2 + k_y^2 + \kappa^2}.$$
-/

@[expose] public section

namespace Papers.arxiv_2403_09694

open Complex MeasureTheory Set Filter Topology
open scoped Interval

/-! ### 1D/2D Gaussian Fourier and Exponential Decay Helpers -/

private lemma complex_sqrt_sq_aux (z : ℂ) : z.sqrt ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [Complex.sqrt, sq, ← cpow_add _ _ hz]
    norm_num

private lemma integrable_exp_neg_mul_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun u : ℝ ↦ Real.exp (-α * |u|)) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * |u|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hα 0).congr_fun (fun u hu ↦ ?_) measurableSet_Iic
    rw [abs_of_nonpos hu]
    ring_nf
  have h2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-α * |u|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hu]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

private lemma integrable_exp_neg_mul_sqrt_add_sq {r κ : ℝ} (hr : 0 < r) (_hκ : 0 < κ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (-r * Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2))) := by
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(r / 2) * |p.1|) * Real.exp (-(r / 2) * |p.2|)) :=
    (integrable_exp_neg_mul_abs (half_pos hr)).mul_prod (integrable_exp_neg_mul_abs (half_pos hr))
  refine hdom.mono' ?_ ?_
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Real.exp (-r * Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2))).aestronglyMeasurable
  · filter_upwards with p
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp]
    have hsq : ((|p.1| + |p.2|) / 2) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 + κ ^ 2 := by
      have h1 : (|p.1| + |p.2|) ^ 2 ≤ 2 * (p.1 ^ 2 + p.2 ^ 2) := by
        have hnonneg : 0 ≤ (|p.1| - |p.2|) ^ 2 := sq_nonneg _
        nlinarith [sq_abs p.1, sq_abs p.2]
      have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
      have hnonneg2 : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := by positivity
      linarith
    have hle : (|p.1| + |p.2|) / 2 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + κ ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    nlinarith [hr]

private lemma integrable_exp_neg_mul_sqrt_add_sq_1d {r κ : ℝ} (hr : 0 < r) (kx : ℝ) :
    Integrable (fun ky : ℝ ↦ Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2))) := by
  refine (integrable_exp_neg_mul_abs hr).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun ky : ℝ ↦
      Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2))).aestronglyMeasurable
  · filter_upwards with ky
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have hsq : |ky| ^ 2 ≤ kx ^ 2 + ky ^ 2 + κ ^ 2 := by
      rw [sq_abs]
      have h1 : 0 ≤ kx ^ 2 := sq_nonneg kx
      have h2 : 0 ≤ κ ^ 2 := sq_nonneg κ
      linarith
    have hle : |ky| ≤ Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2) := Real.le_sqrt_of_sq_le hsq
    nlinarith [hr]

private lemma integral_cexp_neg_I_mul_sub_sq {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ u : ℝ, Complex.exp (-I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2) =
      ((Real.sqrt Real.pi : ℂ) / (s : ℂ)) *
        Complex.exp (-(((x ^ 2 / (4 * s ^ 2) : ℝ) : ℂ))) := by
  have hb : (0 : ℝ) < ((s : ℂ) ^ 2).re := by
    have hs2 : ((s : ℂ) ^ 2) = (((s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hs2, ofReal_re]
    positivity
  have hg := fourierIntegral_gaussian hb (-(x : ℂ))
  have hcongr : (∫ u : ℝ, Complex.exp (-I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2)) =
      ∫ u : ℝ, Complex.exp (I * (-(x : ℂ)) * (u : ℂ)) *
        Complex.exp (-((s : ℂ) ^ 2) * (u : ℂ) ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hcongr, hg]
  have hsqrt : ((Real.pi : ℂ) / (s : ℂ) ^ 2) ^ ((1 / 2 : ℂ)) =
      (Real.sqrt Real.pi : ℂ) / (s : ℂ) := by
    have hq : ((Real.pi : ℂ) / (s : ℂ) ^ 2) = (((Real.pi / s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    have hhalf : ((1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hq, hhalf, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_sq (le_of_lt hs), ofReal_div]
  rw [hsqrt]
  congr 2
  push_cast
  have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hs)
  field_simp [hs_ne]

/-! ### 2D Weyl / Sommerfeld Plane-Wave Identity on the Upper Half-Plane -/

private noncomputable def weylRadicand (x y : ℝ) (w : ℂ) : ℂ :=
  ((x ^ 2 + y ^ 2 : ℝ) : ℂ) - w ^ 2

private lemma weylRadicand_mem_slitPlane (x y : ℝ) {w : ℂ} (hw : 0 < w.im) :
    weylRadicand x y w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases hre : w.re = 0
  · left
    simp only [weylRadicand, sub_re, ofReal_re, sq, mul_re, hre, zero_mul, zero_sub]
    have h1 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have h2 : 0 < w.im * w.im := mul_pos hw hw
    linarith
  · right
    have him : (weylRadicand x y w).im = -2 * w.re * w.im := by
      simp only [weylRadicand, sub_im, ofReal_im, sq, mul_im, zero_sub]
      ring
    rw [him]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hre) (ne_of_gt hw)

private lemma weyl_sqrt_re_pos (x y : ℝ) {w : ℂ} (hw : 0 < w.im) :
    0 < (Complex.sqrt (weylRadicand x y w)).re := by
  have hslit := weylRadicand_mem_slitPlane x y hw
  have hnorm_gt : -(weylRadicand x y w).re < ‖weylRadicand x y w‖ := by
    rw [mem_slitPlane_iff] at hslit
    rcases hslit with hre | him
    · have hnorm : 0 ≤ ‖weylRadicand x y w‖ := norm_nonneg _
      linarith
    · have habs : |(weylRadicand x y w).re| < ‖weylRadicand x y w‖ := by
        have hnorm_sq : ‖weylRadicand x y w‖ ^ 2 =
            (weylRadicand x y w).re ^ 2 + (weylRadicand x y w).im ^ 2 := by
          rw [Complex.sq_norm, normSq_apply]
          ring
        have him_sq : 0 < (weylRadicand x y w).im ^ 2 := sq_pos_of_ne_zero him
        have hsq : (weylRadicand x y w).re ^ 2 < ‖weylRadicand x y w‖ ^ 2 := by linarith
        nlinarith [abs_nonneg (weylRadicand x y w).re, norm_nonneg (weylRadicand x y w),
          sq_abs (weylRadicand x y w).re]
      linarith [neg_le_abs (weylRadicand x y w).re]
  have hpos : 0 < (‖weylRadicand x y w‖ + (weylRadicand x y w).re) / 2 := by linarith
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simp <;> linarith

private lemma weyl2D_on_ball {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) {w : ℂ}
    (hw : w ∈ Metric.ball I (1 / 2)) :
    (∫ kx : ℝ, ∫ ky : ℝ,
      let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
      Complex.exp (I * ((k : ℂ) * w - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))) / (k : ℂ)) =
      ((2 * (Real.pi : ℂ)) / Complex.sqrt (weylRadicand x y w)) *
        Complex.exp (-Complex.sqrt (weylRadicand x y w) * (κ : ℂ)) := by
  have hw_dist : ‖w - I‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
  have hw_re : |w.re| < 1 / 2 := by
    have h1 : |(w - I).re| ≤ ‖w - I‖ := abs_re_le_norm _
    simp only [sub_re, I_re, sub_zero] at h1
    linarith
  have hw_im : 1 / 2 < w.im := by
    have h1 : |(w - I).im| ≤ ‖w - I‖ := abs_im_le_norm _
    simp only [sub_im, I_im] at h1
    linarith [neg_abs_le (w.im - 1)]
  set A : ℂ := -I * w
  have hA : |A.im| < A.re := by
    have hAre : A.re = w.im := by simp [A]
    have hAim : A.im = -w.re := by simp [A]
    rw [hAre, hAim, abs_neg]
    linarith
  have hA_sq_re : 0 < (A ^ 2).re := by
    have hA_re : 0 < A.re := lt_of_le_of_lt (abs_nonneg _) hA
    have hsq_lt : A.im ^ 2 < A.re ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg A.im]
    have hre : (A ^ 2).re = A.re ^ 2 - A.im ^ 2 := by simp [sq, mul_re]
    linarith
  set D : ℂ := Complex.sqrt (weylRadicand x y w)
  have hD_sq : D ^ 2 = weylRadicand x y w := complex_sqrt_sq_aux _
  have hD_re : 0 < D.re := weyl_sqrt_re_pos x y (by linarith)
  have hD_sector : |D.im| < D.re := by
    have hre_sq : (D ^ 2).re = D.re ^ 2 - D.im ^ 2 := by simp [sq, mul_re]
    have hrad_re : (weylRadicand x y w).re = x ^ 2 + y ^ 2 + w.im ^ 2 - w.re ^ 2 := by
      simp only [weylRadicand, sub_re, ofReal_re, sq, mul_re]
      ring
    have hpos : 0 < (D ^ 2).re := by
      rw [hD_sq, hrad_re]
      have hxy : 0 ≤ x ^ 2 + y ^ 2 := by positivity
      have hw_sq : w.re ^ 2 < w.im ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg w.re]
      linarith
    have hlt : D.im ^ 2 < D.re ^ 2 := by linarith
    rw [← sq_abs] at hlt
    nlinarith [abs_nonneg D.im]
  let H : (ℝ × ℝ) → ℝ → ℂ := fun p s ↦
    Complex.exp (-I * (p.1 : ℂ) * (x : ℂ) - I * (p.2 : ℂ) * (y : ℂ)) *
      Complex.exp (-(((p.1 ^ 2 + p.2 ^ 2 + κ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
        A ^ 2 / (4 * (s : ℂ) ^ 2)))
  have hH_meas : AEStronglyMeasurable (Function.uncurry H)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1 : ℂ)) :=
      Complex.measurable_ofReal.comp (measurable_fst.comp measurable_fst)
    have hm2 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2 : ℂ)) :=
      Complex.measurable_ofReal.comp (measurable_snd.comp measurable_fst)
    have hms : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 : ℂ)) :=
      Complex.measurable_ofReal.comp measurable_snd
    have hm_pref : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp (-I * (q.1.1 : ℂ) * (x : ℂ) - I * (q.1.2 : ℂ) * (y : ℂ))) :=
      Complex.measurable_exp.comp
        (((measurable_const.mul hm1).mul measurable_const).sub
          ((measurable_const.mul hm2).mul measurable_const))
    have hm_rad : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        ((q.1.1 ^ 2 + q.1.2 ^ 2 + κ ^ 2 : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        ((((measurable_fst.comp measurable_fst).pow_const 2).add
          ((measurable_snd.comp measurable_fst).pow_const 2)).add measurable_const)
    have hm_exp : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
        Complex.exp (-(((q.1.1 ^ 2 + q.1.2 ^ 2 + κ ^ 2 : ℝ) : ℂ) * (q.2 : ℂ) ^ 2 +
          A ^ 2 / (4 * (q.2 : ℂ) ^ 2)))) :=
      Complex.measurable_exp.comp
        ((hm_rad.mul (hms.pow_const 2)).add
          (measurable_const.div (measurable_const.mul (hms.pow_const 2)))).neg
    exact (hm_pref.mul hm_exp).aestronglyMeasurable
  set r₀ : ℝ := (A ^ 2).re / 2
  have hr₀_pos : 0 < r₀ := half_pos hA_sq_re
  have hH_int : Integrable (Function.uncurry H)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs_pos : 0 < s := hs
      have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hs_pos)
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          Real.exp (-s ^ 2 * p.1 ^ 2) *
            (Real.exp (-s ^ 2 * p.2 ^ 2) *
              Real.exp (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2)))) :=
        ((integrable_exp_neg_mul_sq (sq_pos_of_pos hs_pos)).mul_prod
          ((integrable_exp_neg_mul_sq (sq_pos_of_pos hs_pos)).mul_const _))
      have hcont_s : Continuous (fun p : ℝ × ℝ ↦ Function.uncurry H (p, s)) := by
        dsimp only [Function.uncurry, H]
        fun_prop (disch := exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs_ne))
      refine hdom.mono' hcont_s.aestronglyMeasurable ?_
      filter_upwards with p
      dsimp only [Function.uncurry, H]
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-I * (p.1 : ℂ) * (x : ℂ) - I * (p.2 : ℂ) * (y : ℂ)).re = 0 := by
        simp [mul_re]
      have hre2 : (-(((p.1 ^ 2 + p.2 ^ 2 + κ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
          A ^ 2 / (4 * (s : ℂ) ^ 2))).re =
          -s ^ 2 * p.1 ^ 2 + (-s ^ 2 * p.2 ^ 2 +
            (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2))) := by
        have h4s : ((4 : ℂ) * (s : ℂ) ^ 2) = (((4 * s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [h4s, neg_re, add_re, div_ofReal_re]
        simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sq, mul_im]
        ring
      rw [hre1, Real.exp_zero, one_mul, hre2, Real.exp_add, Real.exp_add]
    · have hdom_s : IntegrableOn
          (fun s : ℝ ↦ (4 * Real.pi / r₀) * Real.exp (-κ ^ 2 * s ^ 2)) (Ioi 0) :=
        ((integrable_exp_neg_mul_sq (sq_pos_of_pos hκ)).const_mul (4 * Real.pi / r₀)).integrableOn
      have hnorm_eq : ∀ s ∈ Ioi (0 : ℝ), (∫ p : ℝ × ℝ, ‖Function.uncurry H (p, s)‖) =
          (Real.sqrt Real.pi / s) * ((Real.sqrt Real.pi / s) *
            Real.exp (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2))) := by
        intro s hs
        have hs_pos : 0 < s := hs
        have hpt : (∫ p : ℝ × ℝ, ‖Function.uncurry H (p, s)‖) =
            (∫ p : ℝ × ℝ, Real.exp (-s ^ 2 * p.1 ^ 2) *
              (Real.exp (-s ^ 2 * p.2 ^ 2) *
                Real.exp (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2)))) := by
          refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
          dsimp only [Function.uncurry, H]
          rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
          have hre1 : (-I * (p.1 : ℂ) * (x : ℂ) - I * (p.2 : ℂ) * (y : ℂ)).re = 0 := by
            simp [mul_re]
          have hre2 : (-(((p.1 ^ 2 + p.2 ^ 2 + κ ^ 2 : ℝ) : ℂ) * (s : ℂ) ^ 2 +
              A ^ 2 / (4 * (s : ℂ) ^ 2))).re =
              -s ^ 2 * p.1 ^ 2 + (-s ^ 2 * p.2 ^ 2 +
                (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2))) := by
            have h4s : ((4 : ℂ) * (s : ℂ) ^ 2) = (((4 * s ^ 2 : ℝ) : ℂ)) := by push_cast; ring
            rw [h4s, neg_re, add_re, div_ofReal_re]
            simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sq, mul_im]
            ring
          rw [hre1, Real.exp_zero, one_mul, hre2, Real.exp_add, Real.exp_add]
        rw [hpt, Measure.volume_eq_prod]
        rw [integral_prod_mul (fun kx : ℝ ↦ Real.exp (-s ^ 2 * kx ^ 2))
          (fun ky : ℝ ↦ Real.exp (-s ^ 2 * ky ^ 2) *
            Real.exp (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2))),
          integral_mul_const, integral_gaussian (s ^ 2)]
        rw [Real.sqrt_div (le_of_lt Real.pi_pos), Real.sqrt_sq (le_of_lt hs_pos)]
      have hmeas_expl : Measurable (fun s : ℝ ↦
          (Real.sqrt Real.pi / s) * ((Real.sqrt Real.pi / s) *
            Real.exp (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2)))) :=
        (measurable_const.div measurable_id).mul
          ((measurable_const.div measurable_id).mul
            (Real.measurable_exp.comp
              ((measurable_const.mul (measurable_id.pow_const 2)).sub
                (measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))))))
      refine hdom_s.mono' ?_ ?_
      · exact hmeas_expl.aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ (hnorm_eq s hs).symm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs_pos : 0 < s := hs
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq s hs]
        have hpi_sq : (Real.sqrt Real.pi / s) * (Real.sqrt Real.pi / s) = Real.pi / s ^ 2 := by
          rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt Real.pi_pos), ← sq]
        have hexp_split : Real.exp (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2)) =
            Real.exp (-κ ^ 2 * s ^ 2) * (Real.exp ((A ^ 2).re / (4 * s ^ 2)))⁻¹ := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
        have hu : r₀ / (4 * s ^ 2) ≤ Real.exp ((A ^ 2).re / (4 * s ^ 2)) := by
          have hre_ge : r₀ ≤ (A ^ 2).re := by dsimp [r₀]; linarith
          have hdiv_le : r₀ / (4 * s ^ 2) ≤ (A ^ 2).re / (4 * s ^ 2) := by gcongr
          linarith [Real.add_one_le_exp ((A ^ 2).re / (4 * s ^ 2))]
        have hbound_s : (Real.pi / s ^ 2) * (Real.exp ((A ^ 2).re / (4 * s ^ 2)))⁻¹ ≤
            4 * Real.pi / r₀ := by
          have hexp_pos : 0 < Real.exp ((A ^ 2).re / (4 * s ^ 2)) := Real.exp_pos _
          rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) hr₀_pos]
          calc Real.pi * r₀ = Real.pi * (4 * s ^ 2 * (r₀ / (4 * s ^ 2))) := by
                have h4 : (4 : ℝ) ≠ 0 := by norm_num
                field_simp [ne_of_gt hs_pos, h4]
            _ ≤ Real.pi * (4 * s ^ 2 * Real.exp ((A ^ 2).re / (4 * s ^ 2))) := by gcongr
            _ = 4 * Real.pi * (s ^ 2 * Real.exp ((A ^ 2).re / (4 * s ^ 2))) := by ring
        calc (Real.sqrt Real.pi / s) *
              ((Real.sqrt Real.pi / s) *
                Real.exp (-κ ^ 2 * s ^ 2 - (A ^ 2).re / (4 * s ^ 2)))
            = ((Real.pi / s ^ 2) * (Real.exp ((A ^ 2).re / (4 * s ^ 2)))⁻¹) *
                Real.exp (-κ ^ 2 * s ^ 2) := by
              rw [← mul_assoc, hpi_sq, hexp_split]
              ring
          _ ≤ (4 * Real.pi / r₀) * Real.exp (-κ ^ 2 * s ^ 2) := by gcongr
  have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
      (∫ p : ℝ × ℝ, H p s) =
        ((Real.pi : ℂ) * ((s : ℂ) ^ 2)⁻¹) *
          Complex.exp (-((κ : ℂ) ^ 2 * (s : ℂ) ^ 2 + D ^ 2 / (4 * (s : ℂ) ^ 2))) := by
    intro s hs
    have hs_pos : 0 < s := hs
    have hs_ne : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hs_pos)
    have hfactor : (∫ p : ℝ × ℝ, H p s) =
        Complex.exp (-((κ : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) *
          ∫ p : ℝ × ℝ,
            Complex.exp (-I * (p.1 : ℂ) * (x : ℂ) - (p.1 : ℂ) ^ 2 * (s : ℂ) ^ 2) *
              Complex.exp (-I * (p.2 : ℂ) * (y : ℂ) - (p.2 : ℂ) ^ 2 * (s : ℂ) ^ 2) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [H]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hint1 : Integrable
        (fun u : ℝ ↦ Complex.exp (-I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2)) := by
      refine (integrable_exp_neg_mul_sq (sq_pos_of_pos hs_pos)).mono'
        (by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (-I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2)).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (-I * (u : ℂ) * (x : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2).re = -s ^ 2 * u ^ 2 := by
        simp only [sub_re, neg_re, mul_re, I_re, zero_mul, ofReal_re, ofReal_im, mul_zero,
          sq, mul_im]
        ring
      rw [hre]
    have hint2 : Integrable
        (fun u : ℝ ↦ Complex.exp (-I * (u : ℂ) * (y : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2)) := by
      refine (integrable_exp_neg_mul_sq (sq_pos_of_pos hs_pos)).mono'
        (by fun_prop : Continuous fun u : ℝ ↦
          Complex.exp (-I * (u : ℂ) * (y : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2)).aestronglyMeasurable ?_
      filter_upwards with u
      rw [Complex.norm_exp, Real.exp_le_exp]
      have hre : (-I * (u : ℂ) * (y : ℂ) - (u : ℂ) ^ 2 * (s : ℂ) ^ 2).re = -s ^ 2 * u ^ 2 := by
        simp only [sub_re, neg_re, mul_re, I_re, zero_mul, ofReal_re, ofReal_im, mul_zero,
          sq, mul_im]
        ring
      rw [hre]
    have hprod_2d : (∫ p : ℝ × ℝ,
          Complex.exp (-I * (p.1 : ℂ) * (x : ℂ) - (p.1 : ℂ) ^ 2 * (s : ℂ) ^ 2) *
            Complex.exp (-I * (p.2 : ℂ) * (y : ℂ) - (p.2 : ℂ) ^ 2 * (s : ℂ) ^ 2)) =
        (∫ kx : ℝ, Complex.exp (-I * (kx : ℂ) * (x : ℂ) - (kx : ℂ) ^ 2 * (s : ℂ) ^ 2)) *
          (∫ ky : ℝ, Complex.exp (-I * (ky : ℂ) * (y : ℂ) - (ky : ℂ) ^ 2 * (s : ℂ) ^ 2)) := by
      rw [Measure.volume_eq_prod, integral_prod _ (hint1.mul_prod hint2)]
      simp_rw [integral_const_mul, integral_mul_const]
    rw [hfactor, hprod_2d, integral_cexp_neg_I_mul_sub_sq hs_pos x,
      integral_cexp_neg_I_mul_sub_sq hs_pos y]
    have hsqrt_pi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (le_of_lt Real.pi_pos)]
    have hpref : ((Real.sqrt Real.pi : ℂ) / (s : ℂ)) * ((Real.sqrt Real.pi : ℂ) / (s : ℂ)) =
        (Real.pi : ℂ) * ((s : ℂ) ^ 2)⁻¹ := by
      rw [div_mul_div_comm, hsqrt_pi, ← sq, div_eq_mul_inv]
    calc Complex.exp (-((κ : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) *
          (((Real.sqrt Real.pi : ℂ) / (s : ℂ)) *
            Complex.exp (-(((x ^ 2 / (4 * s ^ 2) : ℝ) : ℂ))) *
            (((Real.sqrt Real.pi : ℂ) / (s : ℂ)) *
              Complex.exp (-(((y ^ 2 / (4 * s ^ 2) : ℝ) : ℂ)))))
        = (((Real.sqrt Real.pi : ℂ) / (s : ℂ)) * ((Real.sqrt Real.pi : ℂ) / (s : ℂ))) *
            (Complex.exp (-((κ : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) *
              Complex.exp (-(((x ^ 2 / (4 * s ^ 2) : ℝ) : ℂ))) *
              Complex.exp (-(((y ^ 2 / (4 * s ^ 2) : ℝ) : ℂ)))) := by ring
      _ = ((Real.pi : ℂ) * ((s : ℂ) ^ 2)⁻¹) *
            Complex.exp (-((κ : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2)) +
              -(((x ^ 2 / (4 * s ^ 2) : ℝ) : ℂ)) +
              -(((y ^ 2 / (4 * s ^ 2) : ℝ) : ℂ))) := by
            rw [hpref, ← Complex.exp_add, ← Complex.exp_add]
      _ = ((Real.pi : ℂ) * ((s : ℂ) ^ 2)⁻¹) *
            Complex.exp (-((κ : ℂ) ^ 2 * (s : ℂ) ^ 2 + D ^ 2 / (4 * (s : ℂ) ^ 2))) := by
            congr 1
            rw [hD_sq]
            dsimp only [weylRadicand, A]
            push_cast
            field_simp [hs_ne]
            ring_nf
            rw [I_sq]
            ring_nf
  have hlhs_prod : (∫ kx : ℝ, ∫ ky : ℝ,
      let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
      Complex.exp (I * ((k : ℂ) * w - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))) / (k : ℂ)) =
      ((2 : ℂ) / (Real.sqrt Real.pi : ℂ)) * ∫ p : ℝ × ℝ, ∫ s in Ioi (0 : ℝ), H p s := by
    have h1 : (∫ kx : ℝ, ∫ ky : ℝ,
        let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
        Complex.exp (I * ((k : ℂ) * w - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))) / (k : ℂ)) =
        ∫ kx : ℝ, ∫ ky : ℝ,
          ((2 : ℂ) / (Real.sqrt Real.pi : ℂ)) * ∫ s in Ioi (0 : ℝ), H (kx, ky) s := by
      refine integral_congr_ae (Eventually.of_forall fun kx ↦ ?_)
      refine integral_congr_ae (Eventually.of_forall fun ky ↦ ?_)
      dsimp only
      set k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
      have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
      have hk_sq : (k : ℂ) ^ 2 = ((kx ^ 2 + ky ^ 2 + κ ^ 2 : ℝ) : ℂ) := by
        rw [← ofReal_pow, Real.sq_sqrt (by positivity)]
      have hschw := integral_Ioi_exp_sub_inv_sq hk_pos hA
      have hpull : (∫ s in Ioi (0 : ℝ), H (kx, ky) s) =
          Complex.exp (-I * (kx : ℂ) * (x : ℂ) - I * (ky : ℂ) * (y : ℂ)) *
            ∫ s in Ioi (0 : ℝ),
              Complex.exp (-((k : ℂ) ^ 2 * (s : ℂ) ^ 2 + A ^ 2 / (4 * (s : ℂ) ^ 2))) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        dsimp only [H]
        rw [hk_sq]
      rw [hpull, hschw]
      have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
      have hk_ne : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hk_pos)
      calc Complex.exp (I * ((k : ℂ) * w - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))) / (k : ℂ)
          = (Complex.exp (-I * (kx : ℂ) * (x : ℂ) - I * (ky : ℂ) * (y : ℂ)) *
              Complex.exp (-A * (k : ℂ))) / (k : ℂ) := by
            congr 1
            rw [← Complex.exp_add]
            congr 1
            dsimp only [A]
            ring
        _ = (2 : ℂ) / (Real.sqrt Real.pi : ℂ) *
              (Complex.exp (-I * (kx : ℂ) * (x : ℂ) - I * (ky : ℂ) * (y : ℂ)) *
                (((Real.sqrt Real.pi : ℂ) / (2 * (k : ℂ))) * Complex.exp (-A * (k : ℂ)))) := by
            field_simp [hsqrt_ne, hk_ne]
    rw [h1]
    have hint_p : Integrable (fun p : ℝ × ℝ ↦ ∫ s in Ioi (0 : ℝ), H p s) :=
      hH_int.integral_prod_left
    rw [Measure.volume_eq_prod, ← integral_prod _ (hint_p.const_mul _), integral_const_mul]
  rw [hlhs_prod, integral_integral_swap hH_int,
    setIntegral_congr_fun measurableSet_Ioi hinner_s]
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_Ioi_inv_sq_mul_exp_sub_inv_sq hκ hD_sector]
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hD_ne : D ≠ 0 := by
    intro h0
    rw [h0, zero_re] at hD_re
    exact lt_irrefl 0 hD_re
  field_simp [hsqrt_ne, hD_ne]

private lemma weyl2D_upperHalfPlane {κ : ℝ} (hκ : 0 < κ) (x y : ℝ) {w : ℂ} (hw : 0 < w.im) :
    (∫ kx : ℝ, ∫ ky : ℝ,
      let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
      Complex.exp (I * ((k : ℂ) * w - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))) / (k : ℂ)) =
      ((2 * (Real.pi : ℂ)) / Complex.sqrt (weylRadicand x y w)) *
        Complex.exp (-Complex.sqrt (weylRadicand x y w) * (κ : ℂ)) := by
  let U : Set ℂ := {Z : ℂ | 0 < Z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro A hA B hB a b ha hb hab
    have hA' : 0 < A.im := hA
    have hB' : 0 < B.im := hB
    change 0 < (a • A + b • B).im
    simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hpos : 0 < a ∨ 0 < b := by
      by_cases ha0 : a = 0
      · right; linarith
      · left; exact lt_of_le_of_ne ha (Ne.symm ha0)
    rcases hpos with ha_pos | hb_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hA') (mul_nonneg hb (le_of_lt hB'))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (le_of_lt hA')) (mul_pos hb_pos hB')
  let lhs : ℂ → ℂ := fun Z ↦ ∫ kx : ℝ, ∫ ky : ℝ,
    let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
    Complex.exp (I * ((k : ℂ) * Z - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))) / (k : ℂ)
  let rhs : ℂ → ℂ := fun Z ↦
    ((2 * (Real.pi : ℂ)) / Complex.sqrt (weylRadicand x y Z)) *
      Complex.exp (-Complex.sqrt (weylRadicand x y Z) * (κ : ℂ))
  have hlhs_diff : DifferentiableOn ℂ lhs U := by
    intro Z₀ hZ₀
    have hZ₀_im : 0 < Z₀.im := hZ₀
    set r : ℝ := Z₀.im / 2 with hr
    have hr_pos : 0 < r := half_pos hZ₀_im
    have hball : Metric.ball Z₀ r ⊆ {Z : ℂ | r < Z.im} := by
      intro Z hZ
      have h1 : |Z.im - Z₀.im| ≤ ‖Z - Z₀‖ := by simpa [sub_im] using abs_im_le_norm (Z - Z₀)
      have h2 : ‖Z - Z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hZ
      have h3 : -(Z.im - Z₀.im) ≤ |Z.im - Z₀.im| := neg_le_abs _
      change r < Z.im
      linarith
    let F_y : ℝ → ℂ → ℝ → ℂ := fun kx Z ky ↦
      let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
      Complex.exp (I * ((k : ℂ) * Z - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))) / (k : ℂ)
    let F'_y : ℝ → ℂ → ℝ → ℂ := fun kx Z ky ↦
      let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
      I * Complex.exp (I * ((k : ℂ) * Z - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ)))
    have hcont_Fy : ∀ kx : ℝ, ∀ W : ℂ, Continuous (F_y kx W) := by
      intro kx W
      dsimp only [F_y]
      refine Continuous.div ?_ ?_ (fun ky ↦ ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
      · fun_prop
      · fun_prop
    have hcont_F'y : ∀ kx : ℝ, ∀ W : ℂ, Continuous (F'_y kx W) := by
      intro kx W
      dsimp only [F'_y]
      fun_prop
    have h_inner : ∀ kx : ℝ, ∀ Z ∈ Metric.ball Z₀ r,
        HasDerivAt (fun W : ℂ ↦ ∫ ky : ℝ, F_y kx W ky) (∫ ky : ℝ, F'_y kx Z ky) Z := by
      intro kx Z hZ
      have hZ_im : r < Z.im := hball hZ
      set δ : ℝ := r - ‖Z - Z₀‖
      have hδ_pos : 0 < δ := by
        have : ‖Z - Z₀‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hZ
        linarith
      have hsub_ball : Metric.ball Z δ ⊆ Metric.ball Z₀ r := by
        intro W hW
        rw [Metric.mem_ball, dist_eq_norm] at hW ⊢
        calc ‖W - Z₀‖ ≤ ‖W - Z‖ + ‖Z - Z₀‖ := norm_sub_le_norm_sub_add_norm_sub W Z Z₀
          _ < δ + ‖Z - Z₀‖ := by gcongr
          _ = r := by dsimp [δ]; ring
      let bound_y : ℝ → ℝ := fun ky ↦ Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2))
      have hbound_y_int : Integrable bound_y := integrable_exp_neg_mul_sqrt_add_sq_1d hr_pos kx
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds Z hδ_pos)
        ?_ ?_ ?_ ?_ hbound_y_int ?_).2
      · filter_upwards with W
        exact (hcont_Fy kx W).aestronglyMeasurable
      · refine (hbound_y_int.const_mul κ⁻¹).mono' (hcont_Fy kx Z).aestronglyMeasurable ?_
        filter_upwards with ky
        dsimp only [F_y, bound_y]
        set k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
        have hk_ge : κ ≤ k := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg kx, sq_nonneg ky])
        have hk_pos : 0 < k := lt_of_lt_of_le hκ hk_ge
        rw [norm_div, Complex.norm_exp, Complex.norm_of_nonneg (le_of_lt hk_pos)]
        have hre : (I * ((k : ℂ) * Z - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))).re =
            -k * Z.im := by
          simp only [mul_re, I_re, zero_mul, I_im, sub_im, mul_im, ofReal_re, ofReal_im,
            zero_sub]
          ring
        rw [hre, div_eq_mul_inv, mul_comm]
        have h1 : k⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hk_ge
        have h2 : Real.exp (-k * Z.im) ≤ Real.exp (-r * k) := by
          rw [Real.exp_le_exp]
          nlinarith
        exact mul_le_mul h1 h2 (Real.exp_nonneg _) (inv_nonneg.mpr (le_of_lt hκ))
      · exact (hcont_F'y kx Z).aestronglyMeasurable
      · filter_upwards with ky W hW
        have hW_im : r < W.im := hball (hsub_ball hW)
        dsimp only [F'_y, bound_y]
        set k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
        have hk_pos : 0 < k := Real.sqrt_pos.mpr (by positivity)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, Real.exp_le_exp]
        have hre : (I * ((k : ℂ) * W - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))).re =
            -k * W.im := by
          simp only [mul_re, I_re, zero_mul, I_im, sub_im, mul_im, ofReal_re, ofReal_im,
            zero_sub]
          ring
        rw [hre]
        nlinarith
      · filter_upwards with ky W _
        dsimp only [F_y, F'_y]
        set k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
        have hk_ne : (k : ℂ) ≠ 0 :=
          ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
        have hlin : HasDerivAt
            (fun U : ℂ ↦ I * ((k : ℂ) * U - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ)))
            (I * (k : ℂ)) W := by
          have h1 : HasDerivAt (fun U : ℂ ↦ (k : ℂ) * U) (k : ℂ) W := by
            simpa using (hasDerivAt_id W).const_mul (k : ℂ)
          simpa using ((h1.sub_const _).sub_const _).const_mul I
        convert (hlin.cexp.div_const (k : ℂ)) using 1
        field_simp [hk_ne]
    let bound_x : ℝ → ℝ := fun kx ↦
      ∫ ky : ℝ, Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2))
    have hbound_x_int : Integrable bound_x :=
      (integrable_exp_neg_mul_sqrt_add_sq hr_pos hκ).integral_prod_left
    have hcont_Fy_2d : ∀ W : ℂ, Continuous (Function.uncurry (fun kx ky ↦ F_y kx W ky)) := by
      intro W
      dsimp only [Function.uncurry, F_y]
      refine Continuous.div ?_ ?_ (fun p ↦ ofReal_ne_zero.mpr
        (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
      · fun_prop
      · fun_prop
    have hcont_F'y_2d : ∀ W : ℂ, Continuous (Function.uncurry (fun kx ky ↦ F'_y kx W ky)) := by
      intro W
      dsimp only [Function.uncurry, F'_y]
      fun_prop
    have h_outer := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun Z kx ↦ ∫ ky : ℝ, F_y kx Z ky)
      (F' := fun Z kx ↦ ∫ ky : ℝ, F'_y kx Z ky)
      (Metric.ball_mem_nhds Z₀ hr_pos) ?_ ?_ ?_ ?_ hbound_x_int ?_).2
    · exact h_outer.differentiableAt.differentiableWithinAt
    · filter_upwards with W
      exact (hcont_Fy_2d W).aestronglyMeasurable.integral_prod_right'
    · refine (hbound_x_int.const_mul κ⁻¹).mono'
        (hcont_Fy_2d Z₀).aestronglyMeasurable.integral_prod_right' ?_
      filter_upwards with kx
      dsimp only [bound_x]
      rw [← integral_const_mul]
      have hbound_ky : Integrable
          (fun ky : ℝ ↦ κ⁻¹ * Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2))) :=
        (integrable_exp_neg_mul_sqrt_add_sq_1d hr_pos kx).const_mul κ⁻¹
      have hpt : ∀ ky : ℝ,
          ‖F_y kx Z₀ ky‖ ≤ κ⁻¹ * Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)) := by
        intro ky
        dsimp only [F_y]
        set k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
        have hk_ge : κ ≤ k := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg kx, sq_nonneg ky])
        have hk_pos : 0 < k := lt_of_lt_of_le hκ hk_ge
        rw [norm_div, Complex.norm_exp, Complex.norm_of_nonneg (le_of_lt hk_pos)]
        have hre : (I * ((k : ℂ) * Z₀ - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))).re =
            -k * Z₀.im := by
          simp only [mul_re, I_re, zero_mul, I_im, sub_im, mul_im, ofReal_re, ofReal_im,
            zero_sub]
          ring
        rw [hre, div_eq_mul_inv, mul_comm]
        have h1 : k⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hk_ge
        have h2 : Real.exp (-k * Z₀.im) ≤ Real.exp (-r * k) := by
          rw [Real.exp_le_exp]
          nlinarith [show r < Z₀.im by dsimp [r]; linarith]
        exact mul_le_mul h1 h2 (Real.exp_nonneg _) (inv_nonneg.mpr (le_of_lt hκ))
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hbound_ky.mono' (hcont_Fy kx Z₀).norm.aestronglyMeasurable
          (Eventually.of_forall fun ky ↦ by rw [norm_norm]; exact hpt ky))
          hbound_ky (Eventually.of_forall hpt))
    · exact (hcont_F'y_2d Z₀).aestronglyMeasurable.integral_prod_right'
    · filter_upwards with kx W hW
      have hW_im : r < W.im := hball hW
      dsimp only [bound_x]
      have hbound_ky : Integrable
          (fun ky : ℝ ↦ Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2))) :=
        integrable_exp_neg_mul_sqrt_add_sq_1d hr_pos kx
      have hpt : ∀ ky : ℝ,
          ‖F'_y kx W ky‖ ≤ Real.exp (-r * Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)) := by
        intro ky
        dsimp only [F'_y]
        set k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2)
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, Real.exp_le_exp]
        have hre : (I * ((k : ℂ) * W - (kx : ℂ) * (x : ℂ) - (ky : ℂ) * (y : ℂ))).re =
            -k * W.im := by
          simp only [mul_re, I_re, zero_mul, I_im, sub_im, mul_im, ofReal_re, ofReal_im,
            zero_sub]
          ring
        rw [hre]
        nlinarith [show 0 < k from Real.sqrt_pos.mpr (by positivity)]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono_ae (hbound_ky.mono' (hcont_F'y kx W).norm.aestronglyMeasurable
          (Eventually.of_forall fun ky ↦ by rw [norm_norm]; exact hpt ky))
          hbound_ky (Eventually.of_forall hpt))
    · filter_upwards with kx W hW
      exact h_inner kx W hW
  have hlhs_an : AnalyticOnNhd ℂ lhs U := hlhs_diff.analyticOnNhd hU_open
  have hrhs_diff : DifferentiableOn ℂ rhs U := by
    intro Z hZ
    have hslit := weylRadicand_mem_slitPlane x y hZ
    have hrad_diff : DifferentiableAt ℂ (weylRadicand x y) Z := by
      unfold weylRadicand
      fun_prop
    have hsqrt_diff : DifferentiableAt ℂ (fun W : ℂ ↦ Complex.sqrt (weylRadicand x y W)) Z :=
      ((Complex.hasDerivAt_sqrt hslit).differentiableAt).comp Z hrad_diff
    have hsqrt_ne : Complex.sqrt (weylRadicand x y Z) ≠ 0 := by
      intro h0
      have hre := weyl_sqrt_re_pos x y hZ
      rw [h0, zero_re] at hre
      exact lt_irrefl 0 hre
    have hdiv_diff : DifferentiableAt ℂ
        (fun W : ℂ ↦ (2 * (Real.pi : ℂ)) / Complex.sqrt (weylRadicand x y W)) Z :=
      (differentiableAt_const _).div hsqrt_diff hsqrt_ne
    have hexp_diff : DifferentiableAt ℂ
        (fun W : ℂ ↦ Complex.exp (-Complex.sqrt (weylRadicand x y W) * (κ : ℂ))) Z :=
      (hsqrt_diff.neg.mul_const _).cexp
    exact (hdiv_diff.mul hexp_diff).differentiableWithinAt
  have hrhs_an : AnalyticOnNhd ℂ rhs U := hrhs_diff.analyticOnNhd hU_open
  have hI_mem : I ∈ U := by simp [U]
  have hfreq : ∃ᶠ Z in 𝓝[≠] I, lhs Z = rhs Z := by
    have hev_nhds : lhs =ᶠ[𝓝 I] rhs := by
      filter_upwards [Metric.ball_mem_nhds I (one_half_pos : (0 : ℝ) < 1 / 2)] with Z hZ
      exact weyl2D_on_ball hκ x y hZ
    exact (hev_nhds.filter_mono nhdsWithin_le_nhds).frequently
  exact hlhs_an.eqOn_of_preconnected_of_frequently_eq hrhs_an
    hU_conv.isPreconnected hI_mem hfreq hw

/-- **2D Weyl / Sommerfeld plane-wave identity for exponential modes** (`main.tex` lines 304–310):
for every $\kappa > 0$, $c > 0$, $\tau > 0$ ($b = c\tau$), $t \in \mathbb{R}$, and
$\mathbf{R} = (x, y, z) \in \mathbb{R}^3$,
$$-\frac{i}{2\pi} \int_{-\infty}^{\infty} dk_x \int_{-\infty}^{\infty} dk_y\,
  \frac{e^{i[k(ct+ib) - \kappa(z+ib) - k_x x - k_y y]}}{k}
  = \frac{e^{i\kappa\theta(t,\mathbf{R})}}{S(t,\mathbf{R})},
  \quad k = \sqrt{k_x^2 + k_y^2 + \kappa^2}.$$ -/
theorem quasiSphericalExponentialMode_eq_weyl2D {κ c τ : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hτ : 0 < τ) (t : ℝ) (R : SpaceVec) :
    let b : ℝ := c * τ;
    -(I / (2 * (Real.pi : ℂ))) *
      (∫ kx : ℝ, ∫ ky : ℝ,
        let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
        Complex.exp (I * ((k : ℂ) * (((c * t : ℝ) : ℂ) + I * (b : ℂ)) -
          (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
          (kx : ℂ) * (R 0 : ℂ) - (ky : ℂ) * (R 1 : ℂ))) / (k : ℂ)) =
      Complex.exp (I * (κ : ℂ) * quasiSphericalPhase c τ t R) / quasiSphericalS c τ t R := by
  dsimp only
  set b : ℝ := c * τ
  set w : ℂ := ((c * t : ℝ) : ℂ) + I * (b : ℂ)
  have hw_im : 0 < w.im := by
    simp only [w, add_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add]
    exact mul_pos hc hτ
  have hweyl := weyl2D_upperHalfPlane hκ (R 0) (R 1) hw_im
  have hrad_eq : weylRadicand (R 0) (R 1) w = quasiSphericalRadicand c τ t R := by
    rw [quasiSphericalRadicand_def, complexTime_def]
    simp only [weylRadicand, w, b]
    push_cast
    ring
  have hD_eq : Complex.sqrt (weylRadicand (R 0) (R 1) w) =
      -I * quasiSphericalS c τ t R := by
    rw [hrad_eq, quasiSphericalS_def]
    ring_nf
    rw [I_sq]
    ring
  have hlhs_pull :
      -(I / (2 * (Real.pi : ℂ))) *
        (∫ kx : ℝ, (∫ ky : ℝ,
          let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
          Complex.exp (I * ((k : ℂ) * w -
            (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)) -
            (kx : ℂ) * (R 0 : ℂ) - (ky : ℂ) * (R 1 : ℂ))) / (k : ℂ))) =
      (-(I / (2 * (Real.pi : ℂ))) *
        Complex.exp (-I * (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))) *
        (∫ kx : ℝ, (∫ ky : ℝ,
          let k : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2 + κ ^ 2);
          Complex.exp (I * ((k : ℂ) * w - (kx : ℂ) * (R 0 : ℂ) - (ky : ℂ) * (R 1 : ℂ))) /
            (k : ℂ))) := by
    rw [mul_assoc]
    congr 1
    set C : ℂ := Complex.exp (-I * (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun kx ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ky ↦ ?_)
    dsimp only
    rw [← mul_div_assoc, ← Complex.exp_add]
    congr 2
    dsimp only [C]
    ring
  rw [hlhs_pull, hweyl, hD_eq]
  have hS_ne : quasiSphericalS c τ t R ≠ 0 := quasiSphericalS_ne_zero hc hτ t R
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hstep1 :
      (-(I / (2 * (Real.pi : ℂ))) *
        Complex.exp (-I * (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ)))) *
      (((2 * (Real.pi : ℂ)) / (-I * quasiSphericalS c τ t R)) *
        Complex.exp (-(-I * quasiSphericalS c τ t R) * (κ : ℂ))) =
      (Complex.exp (-I * (κ : ℂ) * (((R 2 : ℝ) : ℂ) + I * (b : ℂ))) *
        Complex.exp (-(-I * quasiSphericalS c τ t R) * (κ : ℂ))) /
        quasiSphericalS c τ t R := by
    field_simp [hS_ne, hpi_ne, I_ne_zero]
  rw [hstep1, ← Complex.exp_add, quasiSphericalPhase_def]
  congr 2
  dsimp only [b]
  push_cast
  ring_nf

end Papers.arxiv_2403_09694
