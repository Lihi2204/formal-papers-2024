module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr B. Plachenov, Aleksei. P. Kiselev,
   "Unidirectional pulses: relatively undistorted quasi-spherical waves, Fourier-Bessel
   integrals, and plane-waves decompositions", arXiv:2403.09694 (v1),
   https://arxiv.org/abs/2403.09694v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2403_09694.QuasiSphericalWave

/-!
# Far-Field Asymptotics and Radiation Pattern of Quasi-Spherical Waves (Section 2)

This module formalizes Section 2 of Plachenov and Kiselev (`arXiv:2403.09694v1`):

* Spherical direction unit vectors `unitDir χ φ` and co-moving positions `coMovingPos c t s n`
  with $s = R - ct$ (`\eqref{s}`).
* Large-time far-field asymptotics (`t → +∞` with $s = R - ct$ fixed) of the complex distance $S$,
  the quasi-spherical phase $\theta$, and the quasi-spherical wave `quasiSphericalWave`:
  - Obtuse angles ($\cos \chi < 0$, `\eqref{<0}`): $F(s, \mathbf{n}) = 0$, proving backward
    vanishing / unidirectionality.
  - Acute angles ($\cos \chi > 0$):
    $$F(s, \mathbf{n}) = \frac{1}{\cos\chi}
      f\!\left(\frac{-s + i b (1 - \cos\chi)}{\cos\chi}\right).$$
  - Equatorial directions ($\cos \chi = 0$, `main.tex` line 228):
    $$F(s, \mathbf{n}) = \frac{1}{2(i b - s)} \lim_{\theta \to \infty} \theta f(\theta).$$
* The Heaviside step function `heaviside`, the radiation pattern `quasiSphericalRadiationPattern`
  (`\eqref{FSo}`), and its $s$-derivative `deriv_quasiSphericalRadiationPattern` (`\eqref{'}`).
* Lekner's waveform `leknerWaveform` (`main.tex` line 252) and its upper half-plane analyticity,
  $O(|\theta|^{-1})$ decay, and Gaussian angular localization.
-/

@[expose] public section

namespace Papers.arxiv_2403_09694

open Complex Filter Topology

private lemma complex_sqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [Complex.sqrt, sq, ← cpow_add _ _ hz]
    norm_num

private lemma complex_sqrt_re_nonneg (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [Complex.sqrt_eq_real_add_ite]
  split_ifs <;> simp [Real.sqrt_nonneg, div_nonneg]

/-! ### Direction Vectors and Co-Moving Coordinates (`\eqref{s}`) -/

/-- Unit direction vector $\mathbf{n} = (\sin\chi\cos\varphi, \sin\chi\sin\varphi, \cos\chi)$
in spherical coordinates with polar axis $z$ (`main.tex` line 172). -/
noncomputable def unitDir (χ φ : ℝ) : SpaceVec :=
  mkSpaceVec (Real.sin χ * Real.cos φ) (Real.sin χ * Real.sin φ) (Real.cos χ)

@[simp]
lemma unitDir_zero (χ φ : ℝ) : unitDir χ φ 0 = Real.sin χ * Real.cos φ :=
  mkSpaceVec_zero _ _ _

@[simp]
lemma unitDir_one (χ φ : ℝ) : unitDir χ φ 1 = Real.sin χ * Real.sin φ :=
  mkSpaceVec_one _ _ _

@[simp]
lemma unitDir_two (χ φ : ℝ) : unitDir χ φ 2 = Real.cos χ :=
  mkSpaceVec_two _ _ _

/-- Every spherical direction vector `unitDir χ φ` has Euclidean norm `1`. -/
lemma norm_unitDir (χ φ : ℝ) : ‖unitDir χ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [unitDir_zero, unitDir_one, unitDir_two, Real.norm_eq_abs, sq_abs]
  have h1 : (Real.sin χ * Real.cos φ) ^ 2 + (Real.sin χ * Real.sin φ) ^ 2 = Real.sin χ ^ 2 := by
    calc (Real.sin χ * Real.cos φ) ^ 2 + (Real.sin χ * Real.sin φ) ^ 2
        = Real.sin χ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = Real.sin χ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.sin χ ^ 2 := mul_one _
  rw [h1, Real.sin_sq_add_cos_sq, Real.sqrt_one]

/-- `unitDir χ φ` as an element of the canonical unit sphere `Metric.sphere (0 : SpaceVec) 1`. -/
noncomputable def unitDirSphere (χ φ : ℝ) : Metric.sphere (0 : SpaceVec) 1 :=
  ⟨unitDir χ φ, by simpa [dist_zero_right] using norm_unitDir χ φ⟩

/-- Co-moving position vector $\mathbf{R} = (ct + s)\mathbf{n}$ with $s = R - ct$ fixed
(`\eqref{s}`, `main.tex` line 158). -/
noncomputable def coMovingPos (c t s : ℝ) (n : SpaceVec) : SpaceVec :=
  (c * t + s) • n

@[simp]
lemma coMovingPos_two (c t s : ℝ) (n : SpaceVec) :
    coMovingPos c t s n 2 = (c * t + s) * n 2 := rfl

/-- When $ct + s \ge 0$, the Euclidean distance $R = \|\mathbf{R}\|$ equals $ct + s$, so
$R - ct = s$ (`\eqref{s}`). -/
lemma norm_coMovingPos_sub {c t s : ℝ} (h : 0 ≤ c * t + s) (χ φ : ℝ) :
    ‖coMovingPos c t s (unitDir χ φ)‖ - c * t = s := by
  rw [coMovingPos, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg h]
  ring

/-- Transverse cylindrical radius $\rho$ of $(ct + s)\mathbf{n}(\chi, \varphi)$ satisfies
$\rho^2 = (ct + s)^2 \sin^2\chi$. -/
lemma cylRadius_coMovingPos_sq (c t s χ φ : ℝ) :
    cylRadius (coMovingPos c t s (unitDir χ φ)) ^ 2 = (c * t + s) ^ 2 * Real.sin χ ^ 2 := by
  rw [cylRadius_sq]
  simp only [coMovingPos, PiLp.smul_apply, smul_eq_mul, unitDir_zero, unitDir_one]
  calc ((c * t + s) * (Real.sin χ * Real.cos φ)) ^ 2 +
        ((c * t + s) * (Real.sin χ * Real.sin φ)) ^ 2
      = (c * t + s) ^ 2 * Real.sin χ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = (c * t + s) ^ 2 * Real.sin χ ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = (c * t + s) ^ 2 * Real.sin χ ^ 2 := mul_one _

/-! ### Large-Time Asymptotics of $S$ and $\theta$ (`main.tex` lines 200–229) -/

private lemma tendsto_ofReal_ct_inv {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ ((c * t : ℝ) : ℂ)⁻¹) atTop (nhds 0) := by
  have hreal : Tendsto (fun t : ℝ ↦ (c * t)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
  have hcomp : Tendsto (fun t : ℝ ↦ (((c * t)⁻¹ : ℝ) : ℂ)) atTop (nhds ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hreal
  simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using hcomp

private lemma re_quasiSphericalS_pos_of_pos {c τ t : ℝ} (hc : 0 < c) (hτ : 0 < τ) (ht : 0 < t)
    (R : SpaceVec) :
    0 < (quasiSphericalS c τ t R).re := by
  set w := quasiSphericalRadicand c τ t R
  have hct : 0 < c * t := mul_pos hc ht
  have hb : 0 < c * τ := mul_pos hc hτ
  have hw_im : w.im < 0 := by
    dsimp [w]
    rw [quasiSphericalRadicand_def, complexTime_def]
    simp only [sub_im, ofReal_im, sq, mul_im, add_re, ofReal_re, I_re, zero_mul, add_zero, I_im,
      one_mul, add_im, mul_re, mul_zero, sub_self, zero_add, zero_sub]
    nlinarith
  have hsqrt_sq_im : 2 * (Complex.sqrt w).re * (Complex.sqrt w).im = w.im := by
    have hsq := complex_sqrt_sq w
    have := congrArg Complex.im hsq
    simp only [sq, mul_im] at this
    linarith
  have hsqrt_re_nonneg : 0 ≤ (Complex.sqrt w).re := complex_sqrt_re_nonneg w
  have hsqrt_im_neg : (Complex.sqrt w).im < 0 := by
    by_contra h
    push Not at h
    have : 0 ≤ 2 * (Complex.sqrt w).re * (Complex.sqrt w).im := by positivity
    linarith
  have hS_re : (quasiSphericalS c τ t R).re = -(Complex.sqrt w).im := by
    rw [quasiSphericalS_def]
    simp [w]
  linarith

private lemma quasiSphericalS_coMoving_sq (c τ t s χ φ : ℝ) :
    quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) ^ 2 =
      ((c * t : ℝ) : ℂ) ^ 2 * ((Real.cos χ : ℝ) : ℂ) ^ 2 +
        2 * ((c * t : ℝ) : ℂ) * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2) -
        (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2) := by
  rw [quasiSphericalS_sq, complexTime_def, cylRadius_coMovingPos_sq]
  have hsc : ((Real.sin χ : ℝ) : ℂ) ^ 2 + ((Real.cos χ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq χ
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  linear_combination (I_sq) * (((c : ℂ) * (τ : ℂ)) ^ 2) -
    (((c : ℂ) * (t : ℂ)) ^ 2) * hsc

/-- For any non-equatorial direction ($\cos\chi \ne 0$), $S(t, (ct+s)\mathbf{n}) / (ct) \to
|\cos\chi|$ as $t \to +\infty$ (`main.tex` line 204). -/
theorem tendsto_quasiSphericalS_div_ct (c τ s χ φ : ℝ) (hc : 0 < c) (hτ : 0 < τ)
    (hcos : Real.cos χ ≠ 0) :
    Tendsto (fun t : ℝ ↦
        quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ))
      atTop (nhds ((|Real.cos χ| : ℝ) : ℂ)) := by
  have habs_pos : 0 < |Real.cos χ| := abs_pos.mpr hcos
  have hsq : Tendsto (fun t : ℝ ↦
      (quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ)) ^ 2)
      atTop (nhds (((|Real.cos χ| : ℝ) : ℂ) ^ 2)) := by
    have hev : ∀ᶠ t : ℝ in atTop,
        (quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ)) ^ 2 =
          ((|Real.cos χ| : ℝ) : ℂ) ^ 2 +
            (2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2)) *
              ((c * t : ℝ) : ℂ)⁻¹ -
            (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2) *
              (((c * t : ℝ) : ℂ)⁻¹) ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hct_ne : ((c * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (mul_pos hc ht))
      rw [div_pow, quasiSphericalS_coMoving_sq]
      have habs_sq : ((|Real.cos χ| : ℝ) : ℂ) ^ 2 = ((Real.cos χ : ℝ) : ℂ) ^ 2 := by
        exact_mod_cast sq_abs (Real.cos χ)
      rw [habs_sq]
      field_simp [hct_ne]
    have hinv := tendsto_ofReal_ct_inv hc
    have hlim : Tendsto (fun t : ℝ ↦
        ((|Real.cos χ| : ℝ) : ℂ) ^ 2 +
          (2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2)) *
            ((c * t : ℝ) : ℂ)⁻¹ -
          (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2) *
            (((c * t : ℝ) : ℂ)⁻¹) ^ 2) atTop (nhds (((|Real.cos χ| : ℝ) : ℂ) ^ 2)) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).sub
        (tendsto_const_nhds.mul (hinv.pow 2))
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim0 : Tendsto (fun t : ℝ ↦
      ‖(quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ)) ^ 2 -
        ((|Real.cos χ| : ℝ) : ℂ) ^ 2‖ / |Real.cos χ|) atTop (nhds 0) := by
    convert (hsq.sub_const (((|Real.cos χ| : ℝ) : ℂ) ^ 2)).norm.div_const |Real.cos χ| using 1
    simp
  refine squeeze_zero_norm' ?_ hlim0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  set z := quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ)
  set a := ((|Real.cos χ| : ℝ) : ℂ)
  have hz_re : 0 < z.re := by
    have hre_s := re_quasiSphericalS_pos_of_pos hc hτ ht (coMovingPos c t s (unitDir χ φ))
    have hct_pos : 0 < c * t := mul_pos hc ht
    simp only [z, div_ofReal_re]
    exact div_pos hre_s hct_pos
  have hden_ge : |Real.cos χ| ≤ ‖z + a‖ := by
    calc |Real.cos χ| ≤ z.re + |Real.cos χ| := by linarith
      _ = (z + a).re := by simp [a]
      _ ≤ ‖z + a‖ := Complex.re_le_norm (z + a)
  have hden_ne : z + a ≠ 0 := by
    intro h0
    have : ‖z + a‖ = 0 := by simp [h0]
    linarith
  have hdiff : z - a = (z ^ 2 - a ^ 2) / (z + a) := by
    have : z ^ 2 - a ^ 2 = (z - a) * (z + a) := by ring
    rw [this, mul_div_cancel_right₀ _ hden_ne]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hdiff, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) habs_pos hden_ge

/-- Next-order asymptotic expansion of $S(t, (ct+s)\mathbf{n}) - ct|\cos\chi|$ as $t \to +\infty$
for $\cos\chi \ne 0$ (`main.tex` line 203):
$$S(t, (ct+s)\mathbf{n}) - ct|\cos\chi| \longrightarrow \frac{i b - s\sin^2\chi}{|\cos\chi|}.$$ -/
theorem tendsto_quasiSphericalS_sub_ct_abs_cos (c τ s χ φ : ℝ) (hc : 0 < c) (hτ : 0 < τ)
    (hcos : Real.cos χ ≠ 0) :
    Tendsto (fun t : ℝ ↦
        quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) -
          ((c * t * |Real.cos χ| : ℝ) : ℂ))
      atTop (nhds ((I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2) /
        ((|Real.cos χ| : ℝ) : ℂ))) := by
  have habs_ne : ((|Real.cos χ| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (abs_ne_zero.mpr hcos)
  have hnum : Tendsto (fun t : ℝ ↦
      2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2) -
        (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2) *
          ((c * t : ℝ) : ℂ)⁻¹)
      atTop (nhds (2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_ofReal_ct_inv hc))
  have hden : Tendsto (fun t : ℝ ↦
      quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ) +
        ((|Real.cos χ| : ℝ) : ℂ))
      atTop (nhds (2 * ((|Real.cos χ| : ℝ) : ℂ))) := by
    have h := (tendsto_quasiSphericalS_div_ct c τ s χ φ hc hτ hcos).add_const
      ((|Real.cos χ| : ℝ) : ℂ)
    convert h using 2
    ring
  have hquot := hnum.div hden (mul_ne_zero two_ne_zero habs_ne)
  have hev : ∀ᶠ t : ℝ in atTop,
      quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) -
        ((c * t * |Real.cos χ| : ℝ) : ℂ) =
      (2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2) -
        (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2) *
          ((c * t : ℝ) : ℂ)⁻¹) /
      (quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ) +
        ((|Real.cos χ| : ℝ) : ℂ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    set S := quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ))
    set a := ((|Real.cos χ| : ℝ) : ℂ)
    have hct_ne : ((c * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (mul_pos hc ht))
    have hS_re : 0 < S.re :=
      re_quasiSphericalS_pos_of_pos hc hτ ht (coMovingPos c t s (unitDir χ φ))
    have habs_pos : 0 < |Real.cos χ| := abs_pos.mpr hcos
    have hden_ne : S / ((c * t : ℝ) : ℂ) + a ≠ 0 := by
      intro h0
      have hre0 : (S / ((c * t : ℝ) : ℂ) + a).re = 0 := by rw [h0]; simp
      simp only [add_re, div_ofReal_re, ofReal_re, a] at hre0
      have : 0 < S.re / (c * t) := div_pos hS_re (mul_pos hc ht)
      linarith
    have hS_add_ne : S + ((c * t : ℝ) : ℂ) * a ≠ 0 := by
      intro h0
      apply hden_ne
      have : S + ((c * t : ℝ) : ℂ) * a = ((c * t : ℝ) : ℂ) * (S / ((c * t : ℝ) : ℂ) + a) := by
        field_simp [hct_ne]
      rw [this, mul_eq_zero] at h0
      exact h0.resolve_left hct_ne
    have habs_sq : a ^ 2 = ((Real.cos χ : ℝ) : ℂ) ^ 2 := by
      dsimp [a]
      exact_mod_cast sq_abs (Real.cos χ)
    have hdiff_sq : S ^ 2 - (((c * t : ℝ) : ℂ) * a) ^ 2 =
        2 * ((c * t : ℝ) : ℂ) * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2) -
          (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2) := by
      rw [mul_pow, habs_sq, quasiSphericalS_coMoving_sq]
      ring
    rw [Complex.ofReal_mul]
    calc S - ((c * t : ℝ) : ℂ) * a
        = (S ^ 2 - (((c * t : ℝ) : ℂ) * a) ^ 2) / (S + ((c * t : ℝ) : ℂ) * a) := by
            have : S ^ 2 - (((c * t : ℝ) : ℂ) * a) ^ 2 =
                (S - ((c * t : ℝ) : ℂ) * a) * (S + ((c * t : ℝ) : ℂ) * a) := by ring
            rw [this, mul_div_cancel_right₀ _ hS_add_ne]
      _ = (2 * ((c * t : ℝ) : ℂ) *
              (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2) -
            (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2)) /
            (((c * t : ℝ) : ℂ) * (S / ((c * t : ℝ) : ℂ) + a)) := by
            rw [hdiff_sq]
            congr 1
            field_simp [hct_ne]
      _ = (2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ) * ((Real.sin χ : ℝ) : ℂ) ^ 2) -
            (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2 * ((Real.sin χ : ℝ) : ℂ) ^ 2) *
              ((c * t : ℝ) : ℂ)⁻¹) /
            (S / ((c * t : ℝ) : ℂ) + a) := by
            field_simp [hct_ne]
  refine hquot.congr' (hev.mono fun _ h ↦ h.symm) |>.trans_eq ?_
  field_simp [habs_ne]

/-- For an acute angle with the $z$-axis ($\cos\chi > 0$), the quasi-spherical phase converges to
$$(-s + i b (1 - \cos\chi)) / \cos\chi$$
as $t \to +\infty$ (`main.tex` line 221). -/
theorem tendsto_quasiSphericalPhase_of_cos_pos {c τ s χ φ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hcos : 0 < Real.cos χ) :
    Tendsto (fun t : ℝ ↦
        quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)))
      atTop (nhds ((- (s : ℂ) + I * ((c * τ : ℝ) : ℂ) * (1 - ((Real.cos χ : ℝ) : ℂ))) /
        ((Real.cos χ : ℝ) : ℂ))) := by
  have hcos_ne : Real.cos χ ≠ 0 := ne_of_gt hcos
  have hcos_c_ne : ((Real.cos χ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos_ne
  have habs : |Real.cos χ| = Real.cos χ := abs_of_pos hcos
  have h1 := ((tendsto_quasiSphericalS_sub_ct_abs_cos c τ s χ φ hc hτ hcos_ne).sub_const
    ((s : ℂ) * ((Real.cos χ : ℝ) : ℂ))).sub_const (I * ((c * τ : ℝ) : ℂ))
  refine h1.congr (fun t ↦ ?_) |>.trans_eq ?_
  · rw [quasiSphericalPhase_def]
    simp only [coMovingPos, PiLp.smul_apply, smul_eq_mul, unitDir_two, habs,
      Complex.ofReal_mul, Complex.ofReal_add]
    ring
  · apply congrArg nhds
    rw [habs]
    have hsc : ((Real.sin χ : ℝ) : ℂ) ^ 2 + ((Real.cos χ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq χ
    field_simp [hcos_c_ne]
    rw [eq_sub_of_add_eq hsc]
    ring

/-- For an obtuse angle with the $z$-axis ($\cos\chi < 0$),
$\|\theta(t, (ct+s)\mathbf{n})\| \to +\infty$ as $t \to +\infty$ (`main.tex` lines 213–217). -/
theorem tendsto_norm_quasiSphericalPhase_of_cos_neg {c τ s χ φ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (hcos : Real.cos χ < 0) :
    Tendsto (fun t : ℝ ↦
        ‖quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ))‖)
      atTop atTop := by
  have hcos_ne : Real.cos χ ≠ 0 := ne_of_lt hcos
  have habs : |Real.cos χ| = -Real.cos χ := abs_of_neg hcos
  have hdiv : Tendsto (fun t : ℝ ↦
      quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ))
      atTop (nhds ((2 * |Real.cos χ| : ℝ) : ℂ)) := by
    have hlim := (tendsto_quasiSphericalS_div_ct c τ s χ φ hc hτ hcos_ne).sub
      ((tendsto_const_nhds (x := (s : ℂ) * ((Real.cos χ : ℝ) : ℂ) + I * ((c * τ : ℝ) : ℂ))).mul
        (tendsto_ofReal_ct_inv hc))
    have hev : ∀ᶠ t : ℝ in atTop,
        quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ) =
          quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ) -
            ((s : ℂ) * ((Real.cos χ : ℝ) : ℂ) + I * ((c * τ : ℝ) : ℂ)) *
              ((c * t : ℝ) : ℂ)⁻¹ -
            ((Real.cos χ : ℝ) : ℂ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hc_ne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hc)
      have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht)
      have hct_ne : ((c * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (mul_pos hc ht))
      rw [quasiSphericalPhase_def]
      simp only [coMovingPos, PiLp.smul_apply, smul_eq_mul, unitDir_two,
        Complex.ofReal_mul, Complex.ofReal_add]
      field_simp [hct_ne, hc_ne, ht_ne]
      ring
    refine (hlim.sub_const ((Real.cos χ : ℝ) : ℂ)).congr'
      (hev.mono fun _ h ↦ h.symm) |>.trans_eq ?_
    apply congrArg nhds
    rw [habs]
    push_cast
    ring
  have hnorm_div : Tendsto (fun t : ℝ ↦
      ‖quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) / ((c * t : ℝ) : ℂ)‖)
      atTop (nhds (2 * |Real.cos χ|)) := by
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * |Real.cos χ|)] using hdiv.norm
  have hct_top : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have hprod := hnorm_div.pos_mul_atTop (by positivity : 0 < 2 * |Real.cos χ|) hct_top
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hct_pos : 0 < c * t := mul_pos hc ht
  rw [norm_div, Complex.norm_of_nonneg (le_of_lt hct_pos), div_mul_cancel₀ _ (ne_of_gt hct_pos)]

/-! ### Radiation Pattern `\eqref{FSo}`, Unidirectionality `\eqref{<0}`, and Derivative -/

/-- The Heaviside step function (`main.tex` line 237): $H(p) = 1$ for $p > 0$ and $0$ for
$p \le 0$. -/
noncomputable def heaviside (p : ℝ) : ℝ :=
  if 0 < p then 1 else 0

lemma heaviside_of_pos {p : ℝ} (hp : 0 < p) : heaviside p = 1 := by
  simp [heaviside, hp]

lemma heaviside_of_nonpos {p : ℝ} (hp : p ≤ 0) : heaviside p = 0 := by
  simp [heaviside, not_lt.mpr hp]

/-- Far-field radiation pattern $F(s, \mathbf{n})$ of a quasi-spherical wave (`\eqref{FSo}`,
`main.tex` line 233):
$$F(s, \mathbf{n}) = \frac{H(\cos\chi)}{\cos\chi}
  f\!\left(\frac{-s + i b (1 - \cos\chi)}{\cos\chi}\right).$$ -/
noncomputable def quasiSphericalRadiationPattern (f : ℂ → ℂ) (b s χ : ℝ) : ℂ :=
  ((heaviside (Real.cos χ) : ℂ) / (Real.cos χ : ℂ)) *
    f ((- (s : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ))

/-- In the backward hemisphere $\cos\chi < 0$ (i.e. $\pi/2 < \chi \le \pi$), the radiation pattern
vanishes identically: $F(s, \mathbf{n}) = 0$ (`\eqref{<0}`, `main.tex` line 176). -/
@[simp]
lemma quasiSphericalRadiationPattern_of_cos_neg (f : ℂ → ℂ) (b s : ℝ) {χ : ℝ}
    (hcos : Real.cos χ < 0) :
    quasiSphericalRadiationPattern f b s χ = 0 := by
  simp [quasiSphericalRadiationPattern, heaviside_of_nonpos (le_of_lt hcos)]

/-- On the equator $\cos\chi = 0$, the radiation pattern convention in `\eqref{FSo}` gives `0`
(`main.tex` line 231). -/
@[simp]
lemma quasiSphericalRadiationPattern_of_cos_zero (f : ℂ → ℂ) (b s : ℝ) {χ : ℝ}
    (hcos : Real.cos χ = 0) :
    quasiSphericalRadiationPattern f b s χ = 0 := by
  simp [quasiSphericalRadiationPattern, hcos]

/-- In the forward hemisphere $\cos\chi > 0$, the radiation pattern reduces to
$(\cos\chi)^{-1} f((-s + i b (1 - \cos\chi)) / \cos\chi)$ (`main.tex` line 223). -/
lemma quasiSphericalRadiationPattern_of_cos_pos (f : ℂ → ℂ) (b s : ℝ) {χ : ℝ}
    (hcos : 0 < Real.cos χ) :
    quasiSphericalRadiationPattern f b s χ =
      ((Real.cos χ : ℂ))⁻¹ *
        f ((- (s : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ)) := by
  simp [quasiSphericalRadiationPattern, heaviside_of_pos hcos]

/-- **Far-field limit in the backward hemisphere (`\eqref{<0}`, `main.tex` lines 213–218)**:
for $\cos\chi < 0$ and any waveform $f$ decaying at least as $O(|\theta|^{-1})$ in the closed
upper half-plane,
$$\lim_{t \to +\infty} c t \, u(t, (ct+s)\mathbf{n}) = 0 = F(s, \mathbf{n}).$$ -/
theorem tendsto_farField_obtuse {f : ℂ → ℂ} {C : ℝ}
    (hdecay : ∀ θ : ℂ, 0 ≤ θ.im → ‖θ‖ * ‖f θ‖ ≤ C)
    {c τ s χ φ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hcos : Real.cos χ < 0) :
    Tendsto (fun t : ℝ ↦
        ((c * t : ℝ) : ℂ) * quasiSphericalWave f c τ t (coMovingPos c t s (unitDir χ φ)))
      atTop (nhds (quasiSphericalRadiationPattern f (c * τ) s χ)) := by
  rw [quasiSphericalRadiationPattern_of_cos_neg f (c * τ) s hcos]
  have hcos_ne : Real.cos χ ≠ 0 := ne_of_lt hcos
  have habs_pos : 0 < |Real.cos χ| := abs_pos.mpr hcos_ne
  have hS_inv : Tendsto (fun t : ℝ ↦
      ((c * t : ℝ) : ℂ) / quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)))
      atTop (nhds (((|Real.cos χ| : ℝ) : ℂ)⁻¹)) := by
    have h := (tendsto_quasiSphericalS_div_ct c τ s χ φ hc hτ hcos_ne).inv₀
      (ofReal_ne_zero.mpr (ne_of_gt habs_pos))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hct_ne : ((c * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (mul_pos hc ht))
    have hS_ne : quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) ≠ 0 :=
      quasiSphericalS_ne_zero hc hτ t _
    field_simp [hct_ne, hS_ne]
  have hf_zero : Tendsto (fun t : ℝ ↦
      f (quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hC_nonneg : 0 ≤ C := by
      have := hdecay 0 le_rfl
      simpa using this
    have hbound : Tendsto (fun t : ℝ ↦
        C / ‖quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ))‖) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_norm_quasiSphericalPhase_of_cos_neg hc hτ hcos)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [(tendsto_norm_quasiSphericalPhase_of_cos_neg hc hτ hcos).eventually_gt_atTop 0]
      with t hθ_pos
    rw [Real.norm_of_nonneg (norm_nonneg _), le_div_iff₀' hθ_pos]
    exact hdecay _ (im_quasiSphericalPhase_nonneg hc hτ t _)
  have hprod := hS_inv.mul hf_zero
  convert hprod.congr (fun t ↦ ?_) using 1
  · simp
  · rw [quasiSphericalWave_def]
    ring

/-- **Far-field limit in the forward hemisphere (`main.tex` lines 219–223)**:
for $\cos\chi > 0$ and any waveform $f$ continuous on
$\{w \in \mathbb{C} \mid 0 \le \mathrm{Im}\, w\}$,
$$\lim_{t \to +\infty} c t \, u(t, (ct+s)\mathbf{n}) =
\frac{1}{\cos\chi} f\!\left(\frac{-s + i b (1 - \cos\chi)}{\cos\chi}\right) = F(s, \mathbf{n}).$$ -/
theorem tendsto_farField_acute {f : ℂ → ℂ}
    (hf : ContinuousOn f {w : ℂ | 0 ≤ w.im})
    {c τ s χ φ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hcos : 0 < Real.cos χ) :
    Tendsto (fun t : ℝ ↦
        ((c * t : ℝ) : ℂ) * quasiSphericalWave f c τ t (coMovingPos c t s (unitDir χ φ)))
      atTop (nhds (quasiSphericalRadiationPattern f (c * τ) s χ)) := by
  rw [quasiSphericalRadiationPattern_of_cos_pos f (c * τ) s hcos]
  have hcos_ne : Real.cos χ ≠ 0 := ne_of_gt hcos
  have habs : |Real.cos χ| = Real.cos χ := abs_of_pos hcos
  have hS_inv : Tendsto (fun t : ℝ ↦
      ((c * t : ℝ) : ℂ) / quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)))
      atTop (nhds (((Real.cos χ : ℝ) : ℂ)⁻¹)) := by
    have h := (tendsto_quasiSphericalS_div_ct c τ s χ φ hc hτ hcos_ne).inv₀
      (ofReal_ne_zero.mpr (abs_ne_zero.mpr hcos_ne))
    rw [habs] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hct_ne : ((c * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (mul_pos hc ht))
    have hS_ne : quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) ≠ 0 :=
      quasiSphericalS_ne_zero hc hτ t _
    field_simp [hct_ne, hS_ne]
  set θ₀ : ℂ := (- (s : ℂ) + I * ((c * τ : ℝ) : ℂ) * (1 - ((Real.cos χ : ℝ) : ℂ))) /
    ((Real.cos χ : ℝ) : ℂ)
  have hθ₀_mem : θ₀ ∈ {w : ℂ | 0 ≤ w.im} := by
    have h1 : Real.cos χ ≤ 1 := Real.cos_le_one χ
    have hb : 0 < c * τ := mul_pos hc hτ
    change 0 ≤ θ₀.im
    simp only [θ₀, div_ofReal_im, add_im, neg_im, ofReal_im, neg_zero, mul_im, I_re, I_im,
      one_mul, zero_add, sub_re, one_re, ofReal_re, sub_im, one_im, sub_self, mul_zero]
    exact div_nonneg (mul_nonneg (le_of_lt hb) (sub_nonneg.mpr h1)) (le_of_lt hcos)
  have hf_lim : Tendsto (fun t : ℝ ↦
      f (quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)))) atTop (nhds (f θ₀)) :=
    (hf.continuousWithinAt hθ₀_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_quasiSphericalPhase_of_cos_pos hc hτ hcos)
        (Eventually.of_forall fun t ↦ im_quasiSphericalPhase_nonneg hc hτ t _))
  exact (hS_inv.mul hf_lim).congr (fun t ↦ by rw [quasiSphericalWave_def]; ring)

/-- **Equatorial far-field limit (`main.tex` line 228)**:
when $\cos\chi = 0$ (i.e. $\chi = \pi/2$) and $\theta f(\theta) \to L$ as $\|\theta\| \to \infty$
in the closed upper half-plane,
$$\lim_{t \to +\infty} c t \, u(t, (ct+s)\mathbf{n}) = \frac{L}{2(i b - s)}.$$ -/
theorem tendsto_farField_equator {f : ℂ → ℂ} {L : ℂ}
    (hf : Tendsto (fun θ : ℂ ↦ θ * f θ)
      (comap norm atTop ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) (nhds L))
    {c τ s χ φ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hcos : Real.cos χ = 0) :
    Tendsto (fun t : ℝ ↦
        ((c * t : ℝ) : ℂ) * quasiSphericalWave f c τ t (coMovingPos c t s (unitDir χ φ)))
      atTop (nhds (L / (2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ))))) := by
  have hb : 0 < c * τ := mul_pos hc hτ
  have hsin_sq : Real.sin χ ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq χ
    rw [hcos] at this
    linarith
  set w₀ : ℂ := 2 * (I * ((c * τ : ℝ) : ℂ) - (s : ℂ))
  have hw₀_im : 0 < w₀.im := by
    simp only [w₀, mul_im, re_ofNat, im_ofNat, sub_im, I_re, zero_mul, I_im, one_mul, ofReal_im,
      ofReal_re, sub_zero, zero_add, zero_mul]
    linarith
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀_im
  have hsqrt_sq : Complex.sqrt w₀ ^ 2 = w₀ := complex_sqrt_sq w₀
  have hsqrt_re_pos : 0 < (Complex.sqrt w₀).re := by
    have hsq_im : 2 * (Complex.sqrt w₀).re * (Complex.sqrt w₀).im = w₀.im := by
      have := congrArg Complex.im hsqrt_sq
      simp only [sq, mul_im] at this
      linarith
    by_contra h
    push Not at h
    have hre0 : (Complex.sqrt w₀).re = 0 := le_antisymm h (complex_sqrt_re_nonneg w₀)
    rw [hre0] at hsq_im
    linarith
  have hS_sq_eq : ∀ t : ℝ,
      quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) ^ 2 =
        ((c * t : ℝ) : ℂ) * w₀ - (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2) := by
    intro t
    rw [quasiSphericalS_coMoving_sq, hcos]
    have hsin_c : ((Real.sin χ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsin_sq
    rw [hsin_c]
    simp only [w₀, ofReal_zero]
    ring
  have hS_div_sqrt : Tendsto (fun t : ℝ ↦
      quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) /
        ((Real.sqrt (c * t) : ℝ) : ℂ))
      atTop (nhds (Complex.sqrt w₀)) := by
    have hsq : Tendsto (fun t : ℝ ↦
        (quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) /
          ((Real.sqrt (c * t) : ℝ) : ℂ)) ^ 2)
        atTop (nhds w₀) := by
      have hinv := tendsto_ofReal_ct_inv hc
      have hev : ∀ᶠ t : ℝ in atTop,
          (quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) /
            ((Real.sqrt (c * t) : ℝ) : ℂ)) ^ 2 =
            w₀ - (((c * τ : ℝ) : ℂ) ^ 2 + (s : ℂ) ^ 2) * ((c * t : ℝ) : ℂ)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hct_pos : 0 < c * t := mul_pos hc ht
        have hct_ne : ((c * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hct_pos)
        have hsq_rt : ((Real.sqrt (c * t) : ℝ) : ℂ) ^ 2 = ((c * t : ℝ) : ℂ) := by
          exact_mod_cast Real.sq_sqrt (le_of_lt hct_pos)
        rw [div_pow, hsq_rt, hS_sq_eq]
        field_simp [hct_ne]
      simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).congr'
        (hev.mono fun _ h ↦ h.symm)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim0 : Tendsto (fun t : ℝ ↦
        ‖(quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) /
            ((Real.sqrt (c * t) : ℝ) : ℂ)) ^ 2 - w₀‖ / (Complex.sqrt w₀).re)
        atTop (nhds 0) := by
      convert (hsq.sub_const w₀).norm.div_const (Complex.sqrt w₀).re using 1
      simp
    refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    set z := quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) /
      ((Real.sqrt (c * t) : ℝ) : ℂ)
    set a := Complex.sqrt w₀
    have hz_re : 0 < z.re := by
      have hre_s := re_quasiSphericalS_pos_of_pos hc hτ ht (coMovingPos c t s (unitDir χ φ))
      have hrt_pos : 0 < Real.sqrt (c * t) := Real.sqrt_pos.mpr (mul_pos hc ht)
      simp only [z, div_ofReal_re]
      exact div_pos hre_s hrt_pos
    have hden_ge : a.re ≤ ‖z + a‖ := by
      calc a.re ≤ z.re + a.re := by linarith
        _ = (z + a).re := by simp
        _ ≤ ‖z + a‖ := Complex.re_le_norm (z + a)
    have hden_ne : z + a ≠ 0 := fun h0 ↦ by
      have : ‖z + a‖ = 0 := by simp [h0]
      linarith
    have hdiff : z - a = (z ^ 2 - a ^ 2) / (z + a) := by
      have : z ^ 2 - a ^ 2 = (z - a) * (z + a) := by ring
      rw [this, mul_div_cancel_right₀ _ hden_ne]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hdiff, norm_div, hsqrt_sq]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hsqrt_re_pos hden_ge
  have hθ_div_sqrt : Tendsto (fun t : ℝ ↦
      quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) /
        ((Real.sqrt (c * t) : ℝ) : ℂ))
      atTop (nhds (Complex.sqrt w₀)) := by
    have hinv : Tendsto (fun t : ℝ ↦ ((Real.sqrt (c * t) : ℝ) : ℂ)⁻¹) atTop (nhds 0) := by
      have hreal : Tendsto (fun t : ℝ ↦ (Real.sqrt (c * t))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hc))
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hev : ∀ᶠ t : ℝ in atTop,
        quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) /
          ((Real.sqrt (c * t) : ℝ) : ℂ) =
          quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) /
            ((Real.sqrt (c * t) : ℝ) : ℂ) -
          (I * ((c * τ : ℝ) : ℂ)) * ((Real.sqrt (c * t) : ℝ) : ℂ)⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [quasiSphericalPhase_def]
      simp only [coMovingPos, PiLp.smul_apply, smul_eq_mul, unitDir_two,
        hcos, mul_zero, ofReal_zero, sub_zero, div_eq_mul_inv, sub_mul]
    simpa using (hS_div_sqrt.sub (tendsto_const_nhds.mul hinv)).congr'
      (hev.mono fun _ h ↦ h.symm)
  have hθ_top : Tendsto (fun t : ℝ ↦
      quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)))
      atTop (comap norm atTop ⊓ 𝓟 {w : ℂ | 0 ≤ w.im}) := by
    rw [tendsto_inf, tendsto_comap_iff, tendsto_principal]
    refine ⟨?_, Eventually.of_forall fun t ↦ im_quasiSphericalPhase_nonneg hc hτ t _⟩
    have hsqrt_ne : Complex.sqrt w₀ ≠ 0 := fun h ↦ by simp [h] at hsqrt_re_pos
    have hnorm_div : Tendsto (fun t : ℝ ↦
        ‖quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) /
          ((Real.sqrt (c * t) : ℝ) : ℂ)‖)
        atTop (nhds ‖Complex.sqrt w₀‖) := hθ_div_sqrt.norm
    have hrt_top : Tendsto (fun t : ℝ ↦ Real.sqrt (c * t)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop hc)
    have hprod := hnorm_div.pos_mul_atTop (norm_pos_iff.mpr hsqrt_ne) hrt_top
    simpa only [Function.comp_def] using hprod.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hrt_pos : 0 < Real.sqrt (c * t) := Real.sqrt_pos.mpr (mul_pos hc ht)
      rw [norm_div, Complex.norm_of_nonneg (le_of_lt hrt_pos),
        div_mul_cancel₀ _ (ne_of_gt hrt_pos)])
  have hθf : Tendsto (fun t : ℝ ↦
      quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) *
        f (quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ))))
      atTop (nhds L) := hf.comp hθ_top
  have hsqrt_ne : Complex.sqrt w₀ ≠ 0 := fun h ↦ by simp [h] at hsqrt_re_pos
  have hpref : Tendsto (fun t : ℝ ↦
      ((c * t : ℝ) : ℂ) /
        (quasiSphericalS c τ t (coMovingPos c t s (unitDir χ φ)) *
          quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ))))
      atTop (nhds (w₀⁻¹)) := by
    have hinv := (hS_div_sqrt.mul hθ_div_sqrt).inv₀ (mul_ne_zero hsqrt_ne hsqrt_ne)
    refine hinv.congr' ?_ |>.trans_eq ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hct_pos : 0 < c * t := mul_pos hc ht
      have hrt_ne : ((Real.sqrt (c * t) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hct_pos))
      have hsq_rt : ((Real.sqrt (c * t) : ℝ) : ℂ) ^ 2 = ((c * t : ℝ) : ℂ) := by
        exact_mod_cast Real.sq_sqrt (le_of_lt hct_pos)
      field_simp [hrt_ne]
      rw [hsq_rt]
    · rw [← sq, hsqrt_sq]
  refine (hpref.mul hθf).congr' ?_ |>.trans_eq ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hθ_ne : quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ)) ≠ 0 := by
      intro h0
      have hre0 : (quasiSphericalPhase c τ t (coMovingPos c t s (unitDir χ φ))).re = 0 := by
        rw [h0]; simp
      have hS_re := re_quasiSphericalS_pos_of_pos hc hτ ht (coMovingPos c t s (unitDir χ φ))
      rw [quasiSphericalPhase_def] at hre0
      simp only [coMovingPos_two, unitDir_two,
        hcos, mul_zero, ofReal_zero, sub_zero, sub_re, mul_re, I_re, zero_mul, I_im,
        ofReal_re, ofReal_im, sub_self] at hre0
      linarith
    rw [quasiSphericalWave_def]
    field_simp [hθ_ne]
  · apply congrArg nhds
    ring

/-- **Differentiation of the radiation pattern with respect to $s$
(`\eqref{'}` , `main.tex` line 263)**:
for any non-equatorial angle ($\cos\chi \ne 0$) and any waveform $f$ complex-differentiable on
an open neighborhood of `{w : ℂ | 0 ≤ w.im}`,
$$F'(s, \mathbf{n}) = \frac{\partial F(s, \mathbf{n})}{\partial s} =
-\frac{H(\cos\chi)}{\cos^2\chi} f'\!\left(\frac{-s + i b (1 - \cos\chi)}{\cos\chi}\right).$$ -/
theorem deriv_quasiSphericalRadiationPattern {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hsub : {w : ℂ | 0 ≤ w.im} ⊆ U)
    {b : ℝ} (hb : 0 < b) (s : ℝ) {χ : ℝ} (hcos : Real.cos χ ≠ 0) :
    deriv (fun s' : ℝ ↦ quasiSphericalRadiationPattern f b s' χ) s =
      -((heaviside (Real.cos χ) : ℂ) / (Real.cos χ : ℂ) ^ 2) *
        deriv f ((- (s : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ)) := by
  by_cases hpos : 0 < Real.cos χ
  · have hcos_c_ne : (Real.cos χ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos
    set θ₀ : ℂ := (- (s : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ)
    have hθ₀_mem : θ₀ ∈ {w : ℂ | 0 ≤ w.im} := by
      change 0 ≤ θ₀.im
      simp only [θ₀, div_ofReal_im, add_im, neg_im, ofReal_im, neg_zero, mul_im, I_re, I_im,
        one_mul, zero_add, sub_re, one_re, ofReal_re, sub_im, one_im, sub_self, mul_zero]
      exact div_nonneg (mul_nonneg (le_of_lt hb) (sub_nonneg.mpr (Real.cos_le_one χ)))
        (le_of_lt hpos)
    have hdf : HasDerivAt f (deriv f θ₀) θ₀ :=
      (hf.differentiableAt (hU.mem_nhds (hsub hθ₀_mem))).hasDerivAt
    have harg : HasDerivAt
        (fun s' : ℝ ↦ (- (s' : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ))
        (-(Real.cos χ : ℂ)⁻¹) s := by
      have hs : HasDerivAt (fun s' : ℝ ↦ -(s' : ℂ)) (-1) s := by
        simpa only [Function.comp_def, Complex.ofReal_one, one_smul] using
          (hasDerivAt_neg (s : ℂ)).scomp s ((hasDerivAt_id s).ofReal_comp)
      convert (hs.add_const (I * (b : ℂ) * (1 - (Real.cos χ : ℂ)))).div_const (Real.cos χ : ℂ)
        using 1
      ring
    have hcomp : HasDerivAt
        (fun s' : ℝ ↦
          f ((- (s' : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ)))
        ((-(Real.cos χ : ℂ)⁻¹) • deriv f θ₀) s := by
      simpa only [Function.comp_def] using hdf.scomp s harg
    have htot := hcomp.const_mul ((heaviside (Real.cos χ) : ℂ) / (Real.cos χ : ℂ))
    have hfun : (fun s' : ℝ ↦ quasiSphericalRadiationPattern f b s' χ) =
        (fun y : ℝ ↦ ((heaviside (Real.cos χ) : ℂ) / (Real.cos χ : ℂ)) *
          f ((- (y : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ))) := rfl
    rw [hfun, htot.deriv, smul_eq_mul]
    dsimp only [θ₀]
    field_simp [hcos_c_ne]
  · push Not at hpos
    have hneg : Real.cos χ < 0 := lt_of_le_of_ne hpos hcos
    have hzero : (fun s' : ℝ ↦ quasiSphericalRadiationPattern f b s' χ) = fun _ ↦ 0 := by
      ext s'
      exact quasiSphericalRadiationPattern_of_cos_neg f b s' hneg
    rw [hzero, deriv_const, heaviside_of_nonpos hpos]
    simp

/-! ### Lekner's Waveform (`main.tex` line 252) -/

/-- Lekner's waveform $f(\theta) = \exp(i K \theta) / (\theta + i b)$ with $K \in \mathbb{R}$
and $b > 0$ (`main.tex` line 252). -/
noncomputable def leknerWaveform (K b : ℝ) (θ : ℂ) : ℂ :=
  Complex.exp (I * (K : ℂ) * θ) / (θ + I * (b : ℂ))

/-- Lekner's waveform is holomorphic on the open neighborhood `{θ : ℂ | -b < θ.im}` of the
closed upper half-plane `{θ : ℂ | 0 ≤ θ.im}`. -/
lemma differentiableOn_leknerWaveform (K b : ℝ) :
    DifferentiableOn ℂ (leknerWaveform K b) {θ : ℂ | -b < θ.im} := by
  intro θ hθ
  change -b < θ.im at hθ
  have hden : θ + I * (b : ℂ) ≠ 0 := by
    intro h0
    have him : (θ + I * (b : ℂ)).im = 0 := by rw [h0]; simp
    simp only [add_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_im, ofReal_re,
      zero_add] at him
    linarith
  have hid : DifferentiableAt ℂ (fun w : ℂ ↦ w) θ := differentiableAt_id
  have hconst : DifferentiableAt ℂ (fun _ : ℂ ↦ I * (b : ℂ)) θ := differentiableAt_const _
  exact (((hid.const_mul (I * (K : ℂ))).cexp).div (hid.add hconst) hden).differentiableWithinAt

/-- For $K \ge 0$ and $b > 0$, Lekner's waveform satisfies $\|\theta\| \cdot \|f(\theta)\| \le 1$
throughout the closed upper half-plane $\{0 \le \mathrm{Im}\,\theta\}$. -/
lemma norm_mul_leknerWaveform_le_one {K b : ℝ} (hK : 0 ≤ K) (hb : 0 < b)
    {θ : ℂ} (hθ : 0 ≤ θ.im) :
    ‖θ‖ * ‖leknerWaveform K b θ‖ ≤ 1 := by
  have hden_ge : ‖θ‖ ≤ ‖θ + I * (b : ℂ)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp only [normSq_apply, add_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im,
      sub_self, add_zero, add_im, mul_im, zero_add]
    nlinarith
  have hden_pos : 0 < ‖θ + I * (b : ℂ)‖ := by
    have : 0 < (θ + I * (b : ℂ)).im := by
      simp only [add_im, mul_im, I_re, zero_mul, I_im, one_mul, ofReal_im, ofReal_re, zero_add]
      linarith
    exact lt_of_lt_of_le this (Complex.im_le_norm _)
  have hexp_le : ‖Complex.exp (I * (K : ℂ) * θ)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, sub_self,
      mul_im, zero_add, zero_sub]
    nlinarith
  simp only [leknerWaveform, norm_div]
  calc ‖θ‖ * (‖Complex.exp (I * (K : ℂ) * θ)‖ / ‖θ + I * (b : ℂ)‖)
      ≤ ‖θ + I * (b : ℂ)‖ * (1 / ‖θ + I * (b : ℂ)‖) := by gcongr
    _ = 1 := mul_one_div_cancel (ne_of_gt hden_pos)

/-- Gaussian-type angular decay of Lekner's radiation pattern (`main.tex` lines 252–254):
for $K > 0$, $b > 0$, and forward directions $0 < \cos\chi$,
$$\|F(s, \mathbf{n})\| \le \frac{1}{b \cos\chi}
  \exp\!\left(-K b \frac{1 - \cos\chi}{\cos\chi}\right)
\le \frac{1}{b \cos\chi} \exp\!\left(-2 K b \sin^2(\chi / 2)\right).$$ -/
lemma norm_quasiSphericalRadiationPattern_lekner_le {K b : ℝ} (hK : 0 < K) (hb : 0 < b)
    (s : ℝ) {χ : ℝ} (hcos : 0 < Real.cos χ) :
    ‖quasiSphericalRadiationPattern (leknerWaveform K b) b s χ‖ ≤
      (b * Real.cos χ)⁻¹ * Real.exp (-2 * K * b * Real.sin (χ / 2) ^ 2) := by
  rw [quasiSphericalRadiationPattern_of_cos_pos _ _ _ hcos]
  set θ₀ : ℂ := (- (s : ℂ) + I * (b : ℂ) * (1 - (Real.cos χ : ℂ))) / (Real.cos χ : ℂ)
  have hθ₀_im : θ₀.im = b * (1 - Real.cos χ) / Real.cos χ := by
    simp only [θ₀, div_ofReal_im, add_im, neg_im, ofReal_im, neg_zero, mul_im, I_re, I_im,
      one_mul, zero_add, sub_re, one_re, ofReal_re, sub_im, one_im, sub_self, mul_zero]
  have hθ₀_im_nonneg : 0 ≤ θ₀.im := by
    rw [hθ₀_im]
    exact div_nonneg (mul_nonneg (le_of_lt hb) (sub_nonneg.mpr (Real.cos_le_one χ)))
      (le_of_lt hcos)
  have hden_ge : b ≤ ‖θ₀ + I * (b : ℂ)‖ := by
    calc b ≤ θ₀.im + b := by linarith
      _ = (θ₀ + I * (b : ℂ)).im := by
          simp [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      _ ≤ ‖θ₀ + I * (b : ℂ)‖ := Complex.im_le_norm _
  have hcos_norm : ‖((Real.cos χ : ℝ) : ℂ)⁻¹‖ = (Real.cos χ)⁻¹ := by
    rw [norm_inv, Complex.norm_of_nonneg (le_of_lt hcos)]
  have hexp_norm : ‖Complex.exp (I * (K : ℂ) * θ₀)‖ =
      Real.exp (-K * (b * (1 - Real.cos χ) / Real.cos χ)) := by
    rw [Complex.norm_exp]
    congr 1
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, sub_self,
      mul_im, zero_add, zero_sub, hθ₀_im]
    ring
  have hang : 2 * Real.sin (χ / 2) ^ 2 ≤ (1 - Real.cos χ) / Real.cos χ := by
    have hcos_half : Real.cos χ = 1 - 2 * Real.sin (χ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (χ / 2)
      have h2 : 2 * (χ / 2) = χ := by ring
      have hsc := Real.cos_sq_add_sin_sq (χ / 2)
      rw [h2] at h1
      linarith
    have h1 : 1 - Real.cos χ = 2 * Real.sin (χ / 2) ^ 2 := by linarith
    rw [h1, le_div_iff₀ hcos]
    nlinarith [Real.cos_le_one χ, sq_nonneg (Real.sin (χ / 2))]
  have hexp_le : Real.exp (-K * (b * (1 - Real.cos χ) / Real.cos χ)) ≤
      Real.exp (-2 * K * b * Real.sin (χ / 2) ^ 2) := by
    rw [Real.exp_le_exp]
    have hKb : 0 < K * b := mul_pos hK hb
    have hmul : K * b * (2 * Real.sin (χ / 2) ^ 2) ≤
        K * b * ((1 - Real.cos χ) / Real.cos χ) :=
      mul_le_mul_of_nonneg_left hang (le_of_lt hKb)
    have h1 : -K * (b * (1 - Real.cos χ) / Real.cos χ) =
        -(K * b * ((1 - Real.cos χ) / Real.cos χ)) := by ring
    have h2 : -2 * K * b * Real.sin (χ / 2) ^ 2 =
        -(K * b * (2 * Real.sin (χ / 2) ^ 2)) := by ring
    linarith
  simp only [leknerWaveform, norm_mul, norm_div, hcos_norm, hexp_norm]
  calc (Real.cos χ)⁻¹ * (Real.exp (-K * (b * (1 - Real.cos χ) / Real.cos χ)) /
          ‖θ₀ + I * (b : ℂ)‖)
      ≤ (Real.cos χ)⁻¹ * (Real.exp (-2 * K * b * Real.sin (χ / 2) ^ 2) / b) := by
          gcongr
    _ = (b * Real.cos χ)⁻¹ * Real.exp (-2 * K * b * Real.sin (χ / 2) ^ 2) := by
          field_simp [ne_of_gt hb, ne_of_gt hcos]

end Papers.arxiv_2403_09694
