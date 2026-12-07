module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, Takashi Bando, Hirokazu
   Yanagawa, Yoshihiro Yamazaki, "Deformation of power law in the double Pareto distribution
   using uniformly distributed observation time", arXiv:2403.12091 (v2),
   https://arxiv.org/abs/2403.12091, DOI: https://doi.org/10.1088/1742-5468/ad3a5c. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Analysis.SpecialFunctions.GaussianReciprocalIntegral
public import Papers.arxiv_2403_12091.Defs

/-!
# Probability Density, Tail Asymptotics, and Shape at $S_0$ (`arXiv:2403.12091` v1, Section 2)

Formalization of Section 2 and Subsection 2.1 of Yamamoto, Bando, Yanagawa, and Yamazaki
(`arXiv:2403.12091v2`):

- Dimensionless time-scaling reduction from `[0, T_{\max}]` to `[0, 1]` and closed-form evaluation
  of $f_{\mathrm{uni}}(x)$ for $\tilde{\mu}_\ast \ne 0$ and $\tilde{\mu}_\ast = 0$
  (`manuscript.tex`, Section 2, Eqs. (4), (7), and (8)).
- Continuity of $f_{\mathrm{uni}}$ in $\tilde{\mu}_\ast$ across $\tilde{\mu}_\ast = 0$ and in
  $x$ on $(0, \infty)$ across $x = S_0$, strict positivity on $(0, \infty)$, and boundary decay
  as $x \to 0^+$ and $x \to \infty$.
- Two-sided lognormal-logarithmic tail asymptotics
  $f_{\mathrm{uni}}(x) \sim \frac{2\sigma_\ast^2}{(\ln x)^2}
  f_{\mathrm{LN}}(x; \ln S_0 + \tilde{\mu}_\ast, \sigma_\ast^2)$ as $x \to \infty$ and $x \to 0^+$.
- Smoothness away from $S_0$, one-sided derivatives $f_{\mathrm{uni}}'(S_0^\pm)$
  (`manuscript.tex`, Subsection 2.1, Eq. (10)), non-differentiability at $S_0$, negativity of
  $f_{\mathrm{uni}}'(S_0^+)$, threshold $\sigma_\ast < \sqrt{\pi/2}$ at $\tilde{\mu}_\ast = 0$,
  and the asymptotic parabola $\tilde{\mu}_\ast / \sigma_\ast^2 \to 1/2$ as $\sigma_\ast \to \infty$
  along the contour $f_{\mathrm{uni}}'(S_0^-) = 0$.

## Main declarations

- `uniformTimeGBMUnscaledPDF_eq_scaledIntegralPDF`,
  `uniformTimeGBMScaledIntegralPDF_eq_rpow_mul_integral`,
  `uniformTimeGBMScaledIntegralPDF_eq_uniformTimeGBMPDF`: dimensionless scaling and exact
  closed-form evaluation of $f_{\mathrm{uni}}(x)$ (`manuscript.tex`, Eqs. (4), (7)–(8)).
- `tendsto_uniformTimeGBMPDF_mutildeStar_zero`, `continuousOn_uniformTimeGBMPDF_Ioi`,
  `uniformTimeGBMPDF_pos`: continuity and strict positivity on $(0, \infty)$.
- `tendsto_uniformTimeGBMPDF_div_asymp_atTop`, `tendsto_uniformTimeGBMPDF_div_asymp_nhdsGT_zero`,
  `tendsto_uniformTimeGBMPDF_atTop`, `tendsto_uniformTimeGBMPDF_nhdsGT_zero`: exact tail
  asymptotics and boundary limits.
- `differentiableAt_uniformTimeGBMPDF_of_ne`, `hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0`,
  `hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero`,
  `hasDerivWithinAt_uniformTimeGBMPDF_Iio_s0`,
  `uniformTimeGBMLeftDerivAtS0_sub_rightDerivAtS0`, `not_differentiableAt_uniformTimeGBMPDF_s0`,
  `uniformTimeGBMRightDerivAtS0_neg`, `uniformTimeGBMLeftDerivAtS0_mutildeStar_zero_pos_iff`,
  `tendsto_leftDerivAtS0_zero_curve_ratio`: differentiability off $S_0$ and shape analysis at
  $x = S_0$ (`manuscript.tex`, Subsection 2.1, Eq. (10)).

## Source correspondence

`manuscript.tex` (`arXiv:2403.12091v2`):
- Section 2, Eq. (4): `uniformTimeGBMUnscaledPDF_eq_scaledIntegralPDF`,
  `uniformTimeGBMScaledIntegralPDF_eq_rpow_mul_integral`.
- Section 2, Eqs. (7)–(8): `uniformTimeGBMScaledIntegralPDF_eq_uniformTimeGBMPDF`.
- Section 2 tail asymptotics (following Eq. (9)): `tendsto_uniformTimeGBMPDF_div_asymp_atTop`,
  `tendsto_uniformTimeGBMPDF_div_asymp_nhdsGT_zero`.
- Subsection 2.1, Eq. (10): `hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0`,
  `hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero`,
  `hasDerivWithinAt_uniformTimeGBMPDF_Iio_s0`,
  `uniformTimeGBMLeftDerivAtS0_sub_rightDerivAtS0`, `not_differentiableAt_uniformTimeGBMPDF_s0`,
  `uniformTimeGBMRightDerivAtS0_neg`, `uniformTimeGBMLeftDerivAtS0_mutildeStar_zero_pos_iff`,
  `tendsto_leftDerivAtS0_zero_curve_ratio`.

## Formalization Notes

In `manuscript.tex` (`arXiv:2403.12091v2`), Eq. (10) (line 303), the $\tilde{\mu}_\ast = 0$
branch of $f_{\mathrm{uni}}'(S_0^+)$ is printed as $-2 / (\sqrt{2\pi}\,\sigma_\ast S_0^2)$,
omitting the $-1 / (\sigma_\ast^2 S_0^2)$ contribution from differentiating
$-|\ln(x/S_0)| / (\sigma_\ast^2 x)$ on $x > S_0$ (whereas the corresponding $+1 / (\sigma_\ast^2
S_0^2)$ term is included in $f_{\mathrm{uni}}'(S_0^-)$ on line 312). The exact right derivative at
$\tilde{\mu}_\ast = 0$ is formalized in
`hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero`, and the discrepancy with the
$\tilde{\mu}_\ast = 0$ branch of `uniformTimeGBMRightDerivAtS0` is recorded in
`not_hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero_raw`.
-/

public section

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_2403_12091

/-! ### Dimensionless scaling and closed-form PDF (`Section 2`, Eqs. (4), (7), (8)) -/

/-- Time-scaling reduction of the uniform-observation-time GBM density from `[0, T_{\max}]` to
`[0, 1]` via the substitution $t = T_{\max} u^2$ (`manuscript.tex`, Section 2, Eq. (4)). -/
theorem uniformTimeGBMUnscaledPDF_eq_scaledIntegralPDF (s0 mutilde sigma : ℝ) {tmax x : ℝ}
    (htmax : 0 < tmax) (hx : 0 < x) :
    uniformTimeGBMUnscaledPDF s0 mutilde sigma tmax x =
      uniformTimeGBMScaledIntegralPDF s0 (mutilde * tmax) (sigma * Real.sqrt tmax) x := by
  rw [uniformTimeGBMUnscaledPDF_of_pos s0 mutilde sigma hx htmax,
    uniformTimeGBMScaledIntegralPDF_of_pos s0 _ _ hx,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let g : ℝ → ℝ := fun u ↦ tmax * u ^ 2
  have hg_img : g '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) tmax := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, g]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have hu2 : u ^ 2 < 1 := by nlinarith
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨ht0, htt⟩
      refine ⟨Real.sqrt (t / tmax), ⟨Real.sqrt_pos.mpr (div_pos ht0 htmax), ?_⟩, ?_⟩
      · exact (Real.sqrt_lt' one_pos).mpr (by simpa using (div_lt_one htmax).mpr htt)
      · rw [Real.sq_sqrt (div_nonneg ht0.le htmax.le), mul_div_cancel₀ _ htmax.ne']
  have hg_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt g (2 * tmax * u) (Set.Ioo 0 1) u := by
    intro u _
    exact (((hasDerivAt_pow 2 u).const_mul tmax).congr_deriv (by ring)).hasDerivWithinAt
  have hg_inj : Set.InjOn g (Set.Ioo 0 1) := by
    intro u₁ hu₁ u₂ hu₂ h
    exact (sq_eq_sq₀ hu₁.1.le hu₂.1.le).mp (mul_left_cancel₀ htmax.ne' h)
  have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  rw [← hg_img,
    MeasureTheory.integral_image_eq_integral_abs_deriv_smul hmeas hg_deriv hg_inj,
    ← MeasureTheory.integral_const_mul]
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ tmax⁻¹ * (|2 * tmax * u| • ProbabilityTheory.lognormalPDFReal
        (Real.log s0 + mutilde * g u) (sigma * Real.sqrt (g u)) x))
      (fun u : ℝ ↦ (2 / (Real.sqrt (2 * Real.pi) * (sigma * Real.sqrt tmax) * x)) *
        Real.exp (-((Real.log x - Real.log s0 - mutilde * tmax * u ^ 2) ^ 2 /
          (2 * (sigma * Real.sqrt tmax) ^ 2 * u ^ 2))))
      (Set.Ioo 0 1) := by
    intro u (hu : u ∈ Set.Ioo 0 1)
    dsimp only [smul_eq_mul, g]
    have hu0 : 0 < u := hu.1
    have hu_ne : (u : ℝ) ≠ 0 := hu0.ne'
    rw [abs_of_pos (by positivity : 0 < 2 * tmax * u),
      ProbabilityTheory.lognormalPDFReal_of_pos _ _ hx,
      Real.sqrt_mul htmax.le, Real.sqrt_sq hu0.le,
      show (sigma * (Real.sqrt tmax * u)) ^ 2 = (sigma * Real.sqrt tmax) ^ 2 * u ^ 2 by ring,
      show Real.log x - (Real.log s0 + mutilde * (tmax * u ^ 2)) =
        Real.log x - Real.log s0 - mutilde * tmax * u ^ 2 by ring]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    by_cases hσ0 : sigma = 0
    · simp [hσ0]
    · have hrt : Real.sqrt tmax ≠ 0 := (Real.sqrt_pos.mpr htmax).ne'
      field_simp [htmax.ne', hu_ne, hpi, hσ0, hrt, hx.ne']
  exact (MeasureTheory.setIntegral_congr_fun hmeas hcongr).trans
    (MeasureTheory.integral_const_mul _ _)

/-- Factoring `(x / S_0)^{\tilde{\mu}_\ast / \sigma_\ast^2}` out of the unit-interval integral
(`manuscript.tex`, Eq. (4), second equality). -/
theorem uniformTimeGBMScaledIntegralPDF_eq_rpow_mul_integral {s0 : ℝ} (hs0 : 0 < s0)
    (mutildeStar : ℝ) {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    uniformTimeGBMScaledIntegralPDF s0 mutildeStar sigmaStar x =
      (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        (x / s0) ^ (mutildeStar / sigmaStar ^ 2) *
        ∫ u in Set.Ioc 0 1,
          Real.exp (-(mutildeStar ^ 2 / (2 * sigmaStar ^ 2)) * u ^ 2 -
            (Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2 * u ^ 2)) := by
  rw [uniformTimeGBMScaledIntegralPDF_of_pos s0 mutildeStar sigmaStar hx,
    ← MeasureTheory.integral_const_mul]
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) 1) := measurableSet_Ioc
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        Real.exp (-((Real.log x - Real.log s0 - mutildeStar * u ^ 2) ^ 2 /
          (2 * sigmaStar ^ 2 * u ^ 2))))
      (fun u : ℝ ↦ ((2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        (x / s0) ^ (mutildeStar / sigmaStar ^ 2)) *
        Real.exp (-(mutildeStar ^ 2 / (2 * sigmaStar ^ 2)) * u ^ 2 -
          (Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2 * u ^ 2)))
      (Set.Ioc 0 1) := by
    intro u (hu : u ∈ Set.Ioc 0 1)
    dsimp only
    have hu_ne : (u : ℝ) ≠ 0 := hu.1.ne'
    rw [mul_assoc (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)),
      Real.rpow_def_of_pos (div_pos hx hs0), ← Real.exp_add]
    congr 2
    rw [← Real.log_div hx.ne' hs0.ne']
    field_simp [hσ.ne', hu_ne]
    ring
  exact (MeasureTheory.setIntegral_congr_fun hmeas hcongr).trans
    (MeasureTheory.integral_const_mul _ _)

private lemma abs_log_div_eq_sgnVal_mul {s0 x : ℝ} (hs0 : 0 < s0) (hx : 0 < x) :
    |Real.log (x / s0)| =
      (if s0 < x then 1 else if x < s0 then -1 else 0) * Real.log (x / s0) := by
  split_ifs with hgt hlt
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hs0).mpr hgt.le)), one_mul]
  · rw [abs_of_neg (Real.log_neg (div_pos hx hs0) ((div_lt_one hs0).mpr hlt))]; ring
  · have heq : x = s0 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
    subst heq; simp [div_self hs0.ne']

/-- Exact closed-form evaluation of `uniformTimeGBMScaledIntegralPDF` in terms of `erfc`
(`manuscript.tex`, Section 2, Eqs. (7)–(8)). -/
theorem uniformTimeGBMScaledIntegralPDF_eq_uniformTimeGBMPDF {s0 : ℝ} (hs0 : 0 < s0)
    (mutildeStar : ℝ) {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    uniformTimeGBMScaledIntegralPDF s0 mutildeStar sigmaStar x =
      uniformTimeGBMPDF s0 mutildeStar sigmaStar x := by
  rw [uniformTimeGBMScaledIntegralPDF_eq_rpow_mul_integral hs0 mutildeStar hσ hx]
  have hsqrt_prod : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) 1) := measurableSet_Ioc
  let b : ℝ := |Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb_sq : b ^ 2 = (Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2) := by
    dsimp [b]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
  by_cases hm : mutildeStar = 0
  · subst hm
    rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hx]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      zero_mul, zero_sub, Real.rpow_zero, mul_one]
    have hcongr : Set.EqOn (fun u : ℝ ↦ Real.exp (-((Real.log (x / s0)) ^ 2 /
        (2 * sigmaStar ^ 2 * u ^ 2)))) (fun u : ℝ ↦ Real.exp (-b ^ 2 / u ^ 2)) (Set.Ioc 0 1) := by
      intro u (hu : u ∈ Set.Ioc 0 1)
      have hu_ne : (u : ℝ) ≠ 0 := hu.1.ne'
      refine congrArg Real.exp ?_; rw [hb_sq]; field_simp [hσ.ne', hu_ne]
    rw [MeasureTheory.setIntegral_congr_fun hmeas hcongr,
      Real.integral_Ioc_zero_one_exp_neg_div_sq hb, hb_sq, hsqrt_prod]
    dsimp [b]
    field_simp [htwo, hpi, hσ.ne', hx.ne']
    have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    calc 2 * (Real.sqrt 2 * sigmaStar *
          Real.exp (-(Real.log (x / s0) ^ 2 / (2 * sigmaStar ^ 2))) -
          Real.sqrt Real.pi * |Real.log (x / s0)| *
            TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar)))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sqrt 2 * sigmaStar *
              Real.exp (-(Real.log (x / s0) ^ 2 / (2 * sigmaStar ^ 2))) -
              Real.sqrt Real.pi * |Real.log (x / s0)| *
                TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar))) := by
          rw [← h2]
      _ = Real.sqrt 2 * ((Real.sqrt 2 * Real.sqrt 2) * sigmaStar *
            Real.exp (-(Real.log (x / s0) ^ 2 / (2 * sigmaStar ^ 2))) -
          Real.sqrt 2 * Real.sqrt Real.pi * |Real.log (x / s0)| *
            TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar))) := by ring
      _ = _ := by rw [← h2]
  · let a : ℝ := |mutildeStar| / (Real.sqrt 2 * sigmaStar)
    have ha : 0 < a := by dsimp [a]; positivity
    have ha_sq : a ^ 2 = mutildeStar ^ 2 / (2 * sigmaStar ^ 2) := by
      dsimp [a]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
    have hcongr : Set.EqOn
        (fun u : ℝ ↦ Real.exp (-(mutildeStar ^ 2 / (2 * sigmaStar ^ 2)) * u ^ 2 -
          (Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2 * u ^ 2)))
        (fun u : ℝ ↦ Real.exp (-a ^ 2 * u ^ 2 - b ^ 2 / u ^ 2)) (Set.Ioc 0 1) := by
      intro u (hu : u ∈ Set.Ioc 0 1)
      have hu_ne : (u : ℝ) ≠ 0 := hu.1.ne'
      refine congrArg Real.exp ?_; rw [ha_sq, hb_sq]; field_simp [hσ.ne', hu_ne]
    rw [MeasureTheory.setIntegral_congr_fun hmeas hcongr,
      Real.integral_Ioc_zero_one_exp_neg_sq_sub_div_sq ha hb]
    let sgnVal : ℝ := if s0 < x then 1 else if x < s0 then -1 else 0
    have habs_log : |Real.log (x / s0)| = sgnVal * Real.log (x / s0) :=
      abs_log_div_eq_sgnVal_mul hs0 hx
    have hpref : (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) * (Real.sqrt Real.pi / (4 * a)) =
        1 / (2 * |mutildeStar| * x) := by
      dsimp [a]; rw [hsqrt_prod]
      field_simp [htwo, hpi, hσ.ne', hx.ne', abs_ne_zero.mpr hm]
      ring
    have hab : 2 * a * b = (|mutildeStar| / sigmaStar ^ 2) * (sgnVal * Real.log (x / s0)) := by
      dsimp [a, b]; rw [habs_log]; field_simp [htwo, hσ.ne']; rw [Real.sq_sqrt zero_le_two]
    rw [uniformTimeGBMPDF_def]
    simp only [hx, ↓reduceIte, hm]
    change _ = (1 / (2 * mutildeStar * x)) *
      ((x / s0) ^ ((1 - sgnVal) * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((|Real.log (x / s0)| - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        (x / s0) ^ ((1 + sgnVal) * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((|Real.log (x / s0)| + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
    have hrearr : (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        (x / s0) ^ (mutildeStar / sigmaStar ^ 2) *
        (Real.sqrt Real.pi / (4 * a) *
          (Real.exp (-2 * a * b) * TauCeti.Real.erfc (b - a) -
            Real.exp (2 * a * b) * TauCeti.Real.erfc (a + b))) =
        (1 / (2 * |mutildeStar| * x)) *
          ((x / s0) ^ (mutildeStar / sigmaStar ^ 2) * Real.exp (-2 * a * b) *
              TauCeti.Real.erfc (b - a) -
            (x / s0) ^ (mutildeStar / sigmaStar ^ 2) * Real.exp (2 * a * b) *
              TauCeti.Real.erfc (a + b)) := by
      rw [← hpref]; ring
    rw [hrearr]
    have hexp_mul (c : ℝ) :
        (x / s0) ^ (mutildeStar / sigmaStar ^ 2) * Real.exp (c * (2 * a * b)) =
          (x / s0) ^ ((mutildeStar + c * |mutildeStar| * sgnVal) / sigmaStar ^ 2) := by
      rw [Real.rpow_def_of_pos (div_pos hx hs0), Real.rpow_def_of_pos (div_pos hx hs0),
        ← Real.exp_add, hab]
      congr 1; ring
    have hexp_neg : (x / s0) ^ (mutildeStar / sigmaStar ^ 2) * Real.exp (-2 * a * b) =
        (x / s0) ^ ((mutildeStar - |mutildeStar| * sgnVal) / sigmaStar ^ 2) := by
      simpa [neg_mul, one_mul, sub_eq_add_neg] using hexp_mul (-1)
    have hexp_pos : (x / s0) ^ (mutildeStar / sigmaStar ^ 2) * Real.exp (2 * a * b) =
        (x / s0) ^ ((mutildeStar + |mutildeStar| * sgnVal) / sigmaStar ^ 2) := by
      simpa using hexp_mul 1
    rcases lt_trichotomy mutildeStar 0 with hneg | rfl | hpos
    · have habs_m : |mutildeStar| = -mutildeStar := abs_of_neg hneg
      rw [hexp_neg, hexp_pos, habs_m,
        show (mutildeStar - -mutildeStar * sgnVal) / sigmaStar ^ 2 =
          (1 + sgnVal) * mutildeStar / sigmaStar ^ 2 by ring,
        show (mutildeStar + -mutildeStar * sgnVal) / sigmaStar ^ 2 =
          (1 - sgnVal) * mutildeStar / sigmaStar ^ 2 by ring,
        show b - a = (|Real.log (x / s0)| + mutildeStar) / (Real.sqrt 2 * sigmaStar) by
          dsimp [a, b]; rw [habs_m]; ring,
        show a + b = (|Real.log (x / s0)| - mutildeStar) / (Real.sqrt 2 * sigmaStar) by
          dsimp [a, b]; rw [habs_m]; ring]
      field_simp [hm, hx.ne']; ring
    · exact absurd rfl hm
    · have habs_m : |mutildeStar| = mutildeStar := abs_of_pos hpos
      rw [hexp_neg, hexp_pos, habs_m,
        show (mutildeStar - mutildeStar * sgnVal) / sigmaStar ^ 2 =
          (1 - sgnVal) * mutildeStar / sigmaStar ^ 2 by ring,
        show (mutildeStar + mutildeStar * sgnVal) / sigmaStar ^ 2 =
          (1 + sgnVal) * mutildeStar / sigmaStar ^ 2 by ring,
        show b - a = (|Real.log (x / s0)| - mutildeStar) / (Real.sqrt 2 * sigmaStar) by
          dsimp [a, b]; rw [habs_m]; ring,
        show a + b = (|Real.log (x / s0)| + mutildeStar) / (Real.sqrt 2 * sigmaStar) by
          dsimp [a, b]; rw [habs_m]; ring]

/-! ### Continuity and strict positivity on `(0, ∞)` -/

/-- Continuity of `uniformTimeGBMPDF` as $\tilde{\mu}_\ast \to 0$ (`manuscript.tex`, Section 2). -/
theorem tendsto_uniformTimeGBMPDF_mutildeStar_zero {s0 sigmaStar x : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) (hx : 0 < x) :
    Tendsto (fun m : ℝ ↦ uniformTimeGBMPDF s0 m sigmaStar x) (𝓝[≠] 0)
      (𝓝 (uniformTimeGBMPDF s0 0 sigmaStar x)) := by
  let F : ℝ → ℝ → ℝ := fun m u ↦
    Real.exp (-((Real.log x - Real.log s0 - m * u ^ 2) ^ 2 / (2 * sigmaStar ^ 2 * u ^ 2)))
  have heq : (fun m : ℝ ↦ uniformTimeGBMPDF s0 m sigmaStar x) =
      fun m : ℝ ↦ (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        ∫ u in Set.Ioc 0 1, F m u := by
    ext m
    rw [← uniformTimeGBMScaledIntegralPDF_eq_uniformTimeGBMPDF hs0 m hσ hx,
      uniformTimeGBMScaledIntegralPDF_of_pos s0 m sigmaStar hx]
  rw [heq]
  have hdom : Tendsto (fun m : ℝ ↦ ∫ u in Set.Ioc 0 1, F m u) (𝓝 0)
      (𝓝 (∫ u in Set.Ioc 0 1, F 0 u)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun m ↦
        (by dsimp [F]; fun_prop : Measurable (F m)).aestronglyMeasurable)
      (Eventually.of_forall fun m ↦ ae_of_all _ fun u ↦ ?_)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_of_all _ fun u ↦ (by dsimp [F]; fun_prop : Continuous fun m ↦ F m u).tendsto 0)
    dsimp [F]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [congrFun heq 0]
  exact (hdom.const_mul (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x))).mono_left
    nhdsWithin_le_nhds

/-- Continuity of $f_{\mathrm{uni}}(x)$ on $(0, \infty)$, including across the kink point
$x = S_0$ (`manuscript.tex`, Subsection 2.1). -/
theorem continuousOn_uniformTimeGBMPDF_Ioi {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    ContinuousOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioi 0) := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  by_cases hm : mutildeStar = 0
  · subst hm
    have heq : Set.EqOn (uniformTimeGBMPDF s0 0 sigmaStar)
        (fun x : ℝ ↦ (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
            Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
          (|Real.log (x / s0)| / (sigmaStar ^ 2 * x)) *
            TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar)))
        (Set.Ioi 0) := fun x hx ↦ uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hx
    refine ContinuousOn.congr ?_ heq
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (x / s0)) (Set.Ioi 0) :=
      Real.continuousOn_log.comp (continuousOn_id.div_const s0) fun x hx ↦ (div_pos hx hs0).ne'
    have h1 : ContinuousOn (fun x : ℝ ↦ (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2)))) (Set.Ioi 0) :=
      (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x (hx : 0 < x) ↦
        mul_ne_zero (mul_ne_zero hpi2.ne' hσ.ne') hx.ne').mul
          (Real.continuous_exp.comp_continuousOn (((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).neg))
    have h2 : ContinuousOn (fun x : ℝ ↦ (|Real.log (x / s0)| / (sigmaStar ^ 2 * x)) *
        TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar))) (Set.Ioi 0) :=
      (hlog.abs.div (continuousOn_const.mul continuousOn_id) fun x (hx : 0 < x) ↦
        mul_ne_zero (pow_ne_zero 2 hσ.ne') hx.ne').mul
          (TauCeti.Real.continuous_erfc.comp_continuousOn (hlog.abs.div_const _))
    exact h1.sub h2
  · let fR : ℝ → ℝ := fun x ↦ (1 / (2 * mutildeStar * x)) *
      (TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
    let fL : ℝ → ℝ := fun x ↦ (1 / (2 * mutildeStar * x)) *
      ((x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
    have hfR_eq : Set.EqOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) fR (Set.Ici s0) := by
      intro x hx
      rcases eq_or_lt_of_le hx with rfl | hgt
      · rw [uniformTimeGBMPDF_at_s0 hs0 hm sigmaStar]; dsimp [fR]
        rw [div_self hs0.ne', Real.log_one, Real.one_rpow, one_mul, zero_sub, zero_add,
          show -mutildeStar / (Real.sqrt 2 * sigmaStar) =
            -(mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
        field_simp [hm, hs0.ne']; ring
      · exact uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar hgt
    have hfL_eq : Set.EqOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) fL (Set.Ioc 0 s0) := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hlt
      · rw [uniformTimeGBMPDF_at_s0 hs0 hm sigmaStar]; dsimp [fL]
        rw [div_self hs0.ne', Real.log_one, Real.one_rpow, one_mul, neg_zero, zero_sub, zero_add,
          show -mutildeStar / (Real.sqrt 2 * sigmaStar) =
            -(mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
        field_simp [hm, hs0.ne']; ring
      · exact uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar hx.1 hlt
    have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (x / s0)) (Set.Ioi 0) :=
      Real.continuousOn_log.comp (continuousOn_id.div_const s0) fun x hx ↦ (div_pos hx hs0).ne'
    have hrpow : ContinuousOn (fun x : ℝ ↦ (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2))
        (Set.Ioi 0) :=
      (continuousOn_id.div_const s0).rpow_const fun x hx ↦ Or.inl (div_pos hx hs0).ne'
    have hpref : ContinuousOn (fun x : ℝ ↦ 1 / (2 * mutildeStar * x)) (Set.Ioi 0) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun x hx ↦
        mul_ne_zero (mul_ne_zero two_ne_zero hm) hx.ne'
    have hfR_cont : ContinuousOn fR (Set.Ioi 0) :=
      hpref.mul ((TauCeti.Real.continuous_erfc.comp_continuousOn
        ((hlog.sub continuousOn_const).div_const _)).sub
          (hrpow.mul (TauCeti.Real.continuous_erfc.comp_continuousOn
            ((hlog.add continuousOn_const).div_const _))))
    have hfL_cont : ContinuousOn fL (Set.Ioi 0) :=
      hpref.mul ((hrpow.mul (TauCeti.Real.continuous_erfc.comp_continuousOn
        ((hlog.neg.sub continuousOn_const).div_const _))).sub
          (TauCeti.Real.continuous_erfc.comp_continuousOn
            ((hlog.neg.add continuousOn_const).div_const _)))
    intro x (hx : 0 < x)
    rcases lt_trichotomy x s0 with hlt | rfl | hgt
    · exact (((hfL_cont x hx).mono Set.Ioo_subset_Ioi_self).congr
        (hfL_eq.mono Set.Ioo_subset_Ioc_self) (hfL_eq ⟨hx, hlt.le⟩)).continuousAt
          (Ioo_mem_nhds hx hlt) |>.continuousWithinAt
    · have hcL := ((hfL_cont x hx).mono Set.Ioc_subset_Ioi_self).congr hfL_eq (hfL_eq ⟨hx, le_rfl⟩)
      have hcR := ((hfR_cont x hx).mono (Set.Ici_subset_Ioi.mpr hx)).congr hfR_eq (hfR_eq le_rfl)
      simpa only [Set.Ioc_union_Ici_eq_Ioi hx] using hcL.union hcR
    · exact (((hfR_cont x hx).mono (Set.Ioi_subset_Ioi hs0.le)).congr
        (hfR_eq.mono Set.Ioi_subset_Ici_self) (hfR_eq hgt.le)).continuousAt
          (Ioi_mem_nhds hgt) |>.continuousWithinAt

/-- Strict positivity $f_{\mathrm{uni}}(x) > 0$ for all $x > 0$ (`manuscript.tex`, Section 2). -/
theorem uniformTimeGBMPDF_pos {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ) {sigmaStar x : ℝ}
    (hσ : 0 < sigmaStar) (hx : 0 < x) :
    0 < uniformTimeGBMPDF s0 mutildeStar sigmaStar x := by
  rw [← uniformTimeGBMScaledIntegralPDF_eq_uniformTimeGBMPDF hs0 mutildeStar hσ hx,
    uniformTimeGBMScaledIntegralPDF_of_pos s0 mutildeStar sigmaStar hx]
  refine mul_pos (by positivity) ?_
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-((Real.log x - Real.log s0 - mutildeStar * u ^ 2) ^ 2 /
      (2 * sigmaStar ^ 2 * u ^ 2)))
  have hint : IntegrableOn g (Set.Ioc 0 1) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (by dsimp [g]; fun_prop : Measurable g).aestronglyMeasurable ?_
    refine ae_of_all _ fun u ↦ ?_
    dsimp [g]
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hnn : 0 ≤ (Real.log x - Real.log s0 - mutildeStar * u ^ 2) ^ 2 /
        (2 * sigmaStar ^ 2 * u ^ 2) := by positivity
    linarith
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun u ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support g = Set.univ :=
    Set.eq_univ_of_forall fun u ↦ Function.mem_support.mpr (Real.exp_pos _).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Ioc]
  simp

/-! ### Two-sided tail asymptotics and boundary decay (`Section 2`) -/

private lemma erfc_diff_asymp_expansion {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    ∃ r₁ r₂ : ℝ, |r₁| < (3 / 4) / w₁ ^ 4 ∧ |r₂| < (3 / 4) / w₂ ^ 4 ∧
      TauCeti.Real.erfc w₁ - Real.exp (w₂ ^ 2 - w₁ ^ 2) * TauCeti.Real.erfc w₂ =
        (Real.exp (-w₁ ^ 2) / Real.sqrt Real.pi) *
          ((w₂ - w₁) / (w₁ * w₂) +
            (w₁ - w₂) * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) / (2 * w₁ ^ 3 * w₂ ^ 3) +
            r₁ / w₁ - r₂ / w₂) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hcoeff2 : TauCeti.Real.erfcAsympCoeff 2 = 3 / 4 := by
    simp only [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
  have hsum2 : ∀ w : ℝ, TauCeti.Real.erfcAsympSum 2 w =
      Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) * (1 - 1 / (2 * w ^ 2)) := by
    intro w
    simp only [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, TauCeti.Real.erfcAsympCoeff_zero,
      TauCeti.Real.erfcAsympCoeff_succ]
    field_simp [hpi]; ring
  let P₁ : ℝ := Real.exp (-w₁ ^ 2) / (Real.sqrt Real.pi * w₁)
  let P₂ : ℝ := Real.exp (-w₂ ^ 2) / (Real.sqrt Real.pi * w₂)
  have hP₁ : 0 < P₁ := by positivity
  have hP₂ : 0 < P₂ := by positivity
  let r₁ : ℝ := (TauCeti.Real.erfc w₁ - TauCeti.Real.erfcAsympSum 2 w₁) / P₁
  let r₂ : ℝ := (TauCeti.Real.erfc w₂ - TauCeti.Real.erfcAsympSum 2 w₂) / P₂
  refine ⟨r₁, r₂, ?_, ?_, ?_⟩
  · have hb₁ := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 2 hw₁
    rw [hcoeff2] at hb₁
    dsimp [r₁, P₁]
    rw [abs_div, abs_of_pos hP₁, div_lt_iff₀ hP₁, mul_comm]
    simpa [P₁] using hb₁
  · have hb₂ := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 2 hw₂
    rw [hcoeff2] at hb₂
    dsimp [r₂, P₂]
    rw [abs_div, abs_of_pos hP₂, div_lt_iff₀ hP₂, mul_comm]
    simpa [P₂] using hb₂
  · have he₁ : TauCeti.Real.erfc w₁ = P₁ * (1 - 1 / (2 * w₁ ^ 2) + r₁) := by
      dsimp [r₁, P₁]; rw [hsum2 w₁]; field_simp [hpi, hw₁.ne']; ring
    have he₂ : TauCeti.Real.erfc w₂ = P₂ * (1 - 1 / (2 * w₂ ^ 2) + r₂) := by
      dsimp [r₂, P₂]; rw [hsum2 w₂]; field_simp [hpi, hw₂.ne']; ring
    have hexp_match : Real.exp (w₂ ^ 2 - w₁ ^ 2) * P₂ =
        Real.exp (-w₁ ^ 2) / (Real.sqrt Real.pi * w₂) := by
      dsimp [P₂]; rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
    rw [he₁, he₂, ← mul_assoc, hexp_match]
    dsimp [P₁]; field_simp [hpi, hw₁.ne', hw₂.ne']; ring

private lemma tendsto_erfc_zero_asymp_ratio {sigmaStar : ℝ} (hσ : 0 < sigmaStar) {L : ℝ → ℝ}
    {l : Filter ℝ} (hL_top : Tendsto L l atTop)
    (hratio_log : Tendsto (fun x : ℝ ↦ (Real.log x / L x) ^ 2) l (𝓝 1)) :
    Tendsto (fun x : ℝ ↦
      ((2 / (Real.sqrt (2 * Real.pi) * sigmaStar)) * Real.exp (-(L x ^ 2 / (2 * sigmaStar ^ 2))) -
        (L x / sigmaStar ^ 2) * TauCeti.Real.erfc (L x / (Real.sqrt 2 * sigmaStar))) /
      ((Real.sqrt 2 * sigmaStar / (Real.sqrt Real.pi * (Real.log x) ^ 2)) *
        Real.exp (-(L x ^ 2 / (2 * sigmaStar ^ 2))))) l (𝓝 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  let z : ℝ → ℝ := fun x ↦ L x / (Real.sqrt 2 * sigmaStar)
  have hz_top : Tendsto z l atTop := hL_top.atTop_div_const (by positivity)
  have herr_lim : Tendsto (fun x : ℝ ↦
      (2 * Real.sqrt Real.pi * z x / Real.exp (-z x ^ 2)) *
        (TauCeti.Real.erfc (z x) - TauCeti.Real.erfcAsympSum 2 (z x)) * z x ^ 2) l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ (3 / 2) / z x ^ 2) ?_
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) two_ne_zero).comp hz_top))
    filter_upwards [hz_top.eventually_gt_atTop 0] with x hzx
    have hb := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 2 hzx
    have hc2 : TauCeti.Real.erfcAsympCoeff 2 = 3 / 4 := by
      simp only [TauCeti.Real.erfcAsympCoeff_succ, TauCeti.Real.erfcAsympCoeff_zero]; norm_num
    rw [hc2] at hb
    have hfac_pos : 0 < (2 * Real.sqrt Real.pi * z x / Real.exp (-z x ^ 2)) * z x ^ 2 := by
      positivity
    rw [Real.norm_eq_abs, mul_right_comm, abs_mul, abs_of_pos hfac_pos]
    exact (mul_lt_mul_of_pos_left hb hfac_pos).le.trans_eq (by
      have hexp : Real.exp (-z x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hpi, hzx.ne', hexp]; ring)
  have hlim : Tendsto (fun x : ℝ ↦
      (Real.log x / L x) ^ 2 *
        (1 - (2 * Real.sqrt Real.pi * z x / Real.exp (-z x ^ 2)) *
          (TauCeti.Real.erfc (z x) - TauCeti.Real.erfcAsympSum 2 (z x)) * z x ^ 2))
      l (𝓝 (1 * (1 - 0))) :=
    hratio_log.mul (tendsto_const_nhds.sub herr_lim)
  rw [sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hL_top.eventually_gt_atTop 0, hz_top.eventually_gt_atTop 0] with x hLx hzx
  have hsum2 : TauCeti.Real.erfcAsympSum 2 (z x) =
      Real.exp (-z x ^ 2) / (Real.sqrt Real.pi * z x) * (1 - 1 / (2 * z x ^ 2)) := by
    simp only [TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, TauCeti.Real.erfcAsympCoeff_zero,
      TauCeti.Real.erfcAsympCoeff_succ]
    field_simp [hpi]; ring
  have hexp_eq : -(L x ^ 2 / (2 * sigmaStar ^ 2)) = -z x ^ 2 := by
    dsimp [z]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  rw [hexp_eq, show L x / (Real.sqrt 2 * sigmaStar) = z x from rfl,
    show TauCeti.Real.erfc (z x) = TauCeti.Real.erfcAsympSum 2 (z x) +
      (TauCeti.Real.erfc (z x) - TauCeti.Real.erfcAsympSum 2 (z x)) by ring, hsum2,
    Real.sqrt_mul zero_le_two Real.pi]
  have hexp_ne : Real.exp (-z x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  dsimp [z]; field_simp [hpi, htwo, hσ.ne', hLx.ne', hexp_ne]
  have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
  have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Real.sq_sqrt zero_le_two, mul_comm]
  calc Real.log x ^ 2 * 2 * _ = Real.log x ^ 2 * (Real.sqrt 2 * Real.sqrt 2) * _ := by rw [← h2]
    _ = _ := by ring_nf; rw [h3]; ring

private lemma tendsto_erfc_diff_asymp_ratio {mutildeStar sigmaStar : ℝ} (hm : mutildeStar ≠ 0)
    (hσ : 0 < sigmaStar) {L : ℝ → ℝ} {l : Filter ℝ} (hL_top : Tendsto L l atTop)
    (hratio_log : Tendsto (fun x : ℝ ↦ (Real.log x / L x) ^ 2) l (𝓝 1)) :
    Tendsto (fun x : ℝ ↦
      (1 / (2 * mutildeStar)) *
        (TauCeti.Real.erfc ((L x - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          Real.exp (((L x + mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2 -
            ((L x - mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2) *
            TauCeti.Real.erfc ((L x + mutildeStar) / (Real.sqrt 2 * sigmaStar))) /
      ((Real.sqrt 2 * sigmaStar / (Real.sqrt Real.pi * (Real.log x) ^ 2)) *
        Real.exp (-(((L x - mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2)))) l (𝓝 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  let z₁ : ℝ → ℝ := fun x ↦ (L x - mutildeStar) / (Real.sqrt 2 * sigmaStar)
  let z₂ : ℝ → ℝ := fun x ↦ (L x + mutildeStar) / (Real.sqrt 2 * sigmaStar)
  have hz₁_top : Tendsto z₁ l atTop :=
    (hL_top.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
  have hz₂_top : Tendsto z₂ l atTop :=
    (hL_top.atTop_add tendsto_const_nhds).atTop_div_const (by positivity)
  have hl1 : Tendsto (fun x : ℝ ↦ L x / z₁ x) l (𝓝 (Real.sqrt 2 * sigmaStar)) := by
    have hs : Tendsto (fun x : ℝ ↦ (Real.sqrt 2 * sigmaStar) / (1 - mutildeStar / L x)) l
        (𝓝 ((Real.sqrt 2 * sigmaStar) / (1 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hL_top))
        (by norm_num)
    rw [sub_zero, div_one] at hs
    refine hs.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop (max 0 mutildeStar)] with x hx
    have hlp : 0 < L x := lt_of_le_of_lt (le_max_left _ _) hx
    have hlm : mutildeStar < L x := lt_of_le_of_lt (le_max_right _ _) hx
    dsimp [z₁]; field_simp [htwo, hσ.ne', hlp.ne', (sub_pos.mpr hlm).ne']
  have hl2 : Tendsto (fun x : ℝ ↦ L x / z₂ x) l (𝓝 (Real.sqrt 2 * sigmaStar)) := by
    have hs : Tendsto (fun x : ℝ ↦ (Real.sqrt 2 * sigmaStar) / (1 + mutildeStar / L x)) l
        (𝓝 ((Real.sqrt 2 * sigmaStar) / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hL_top))
        (by norm_num)
    rw [add_zero, div_one] at hs
    refine hs.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop (max 0 (-mutildeStar))] with x hx
    have hlp : 0 < L x := lt_of_le_of_lt (le_max_left _ _) hx
    have hlm : -mutildeStar < L x := lt_of_le_of_lt (le_max_right _ _) hx
    dsimp [z₂]; field_simp [htwo, hσ.ne', hlp.ne', (by linarith : L x + mutildeStar ≠ 0)]
  let rem : ℝ → ℝ := fun x ↦
    (Real.log x) ^ 2 / (2 * sigmaStar ^ 2) *
      (TauCeti.Real.erfc (z₁ x) - Real.exp (z₂ x ^ 2 - z₁ x ^ 2) * TauCeti.Real.erfc (z₂ x) -
        (Real.exp (-z₁ x ^ 2) / Real.sqrt Real.pi) * ((z₂ x - z₁ x) / (z₁ x * z₂ x))) /
      (Real.exp (-z₁ x ^ 2) / Real.sqrt Real.pi)
  have hrem_lim : Tendsto rem l (𝓝 0) := by
    have hdiff : ∀ x : ℝ, z₁ x - z₂ x = -(Real.sqrt 2 * mutildeStar / sigmaStar) := by
      intro x; dsimp [z₁, z₂]; field_simp [htwo, hσ.ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have hterm1 : Tendsto (fun x : ℝ ↦
        (Real.log x / L x) ^ 2 * L x ^ 2 / (2 * sigmaStar ^ 2) *
          ((z₁ x - z₂ x) * (z₁ x ^ 2 + z₁ x * z₂ x + z₂ x ^ 2) /
            (2 * z₁ x ^ 3 * z₂ x ^ 3))) l (𝓝 0) := by
      have hprod : Tendsto (fun x : ℝ ↦
          (Real.log x / L x) ^ 2 / (2 * sigmaStar ^ 2) *
            (-(Real.sqrt 2 * mutildeStar / sigmaStar)) *
            ((L x / z₁ x) * (L x / z₂ x) *
              ((1 / z₂ x ^ 2 + 1 / (z₁ x * z₂ x) + 1 / z₁ x ^ 2) / 2)))
          l (𝓝 (1 / (2 * sigmaStar ^ 2) *
            (-(Real.sqrt 2 * mutildeStar / sigmaStar)) *
            ((Real.sqrt 2 * sigmaStar) * (Real.sqrt 2 * sigmaStar) *
              ((0 + 0 + 0) / 2)))) :=
        (((hratio_log.div_const _).mul tendsto_const_nhds).mul
          ((hl1.mul hl2).mul (((tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (n := 2) two_ne_zero).comp hz₂_top)).add
            (tendsto_const_nhds.div_atTop (hz₁_top.atTop_mul_atTop₀ hz₂_top))).add
            (tendsto_const_nhds.div_atTop
              ((tendsto_pow_atTop (n := 2) two_ne_zero).comp hz₁_top)) |>.div_const 2)))
      rw [add_zero, add_zero, zero_div, mul_zero, mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [hz₁_top.eventually_gt_atTop 0, hz₂_top.eventually_gt_atTop 0,
        hL_top.eventually_gt_atTop 0] with x hz1 hz2 hlp
      rw [hdiff x]; field_simp [hσ.ne', hz1.ne', hz2.ne', hlp.ne']
    have hterm2 : Tendsto (fun x : ℝ ↦
        (Real.log x) ^ 2 / (2 * sigmaStar ^ 2) * ((3 / 4) / z₁ x ^ 5 + (3 / 4) / z₂ x ^ 5))
        l (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.log x / L x) ^ 2 *
          (L x / z₁ x) ^ 2 * ((3 / 4) / (2 * sigmaStar ^ 2) / z₁ x ^ 3))
          l (𝓝 (1 * (Real.sqrt 2 * sigmaStar) ^ 2 * 0)) :=
        ((hratio_log.mul (hl1.pow 2)).mul
          (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 3) (by decide)).comp hz₁_top)))
      have h2 : Tendsto (fun x : ℝ ↦ (Real.log x / L x) ^ 2 *
          (L x / z₂ x) ^ 2 * ((3 / 4) / (2 * sigmaStar ^ 2) / z₂ x ^ 3))
          l (𝓝 (1 * (Real.sqrt 2 * sigmaStar) ^ 2 * 0)) :=
        ((hratio_log.mul (hl2.pow 2)).mul
          (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 3) (by decide)).comp hz₂_top)))
      rw [mul_zero] at h1 h2
      simpa [mul_add, mul_div_assoc] using (h1.add h2).congr' (by
        filter_upwards [hz₁_top.eventually_gt_atTop 0, hz₂_top.eventually_gt_atTop 0,
          hL_top.eventually_gt_atTop 0] with x hz1 hz2 hlp
        field_simp [hσ.ne', hz1.ne', hz2.ne', hlp.ne'])
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hterm1.abs.add hterm2))
    filter_upwards [hz₁_top.eventually_gt_atTop 0, hz₂_top.eventually_gt_atTop 0,
      hL_top.eventually_gt_atTop 0] with x hz1 hz2 hlp
    obtain ⟨r₁, r₂, hr₁, hr₂, hexp⟩ := erfc_diff_asymp_expansion hz1 hz2
    rw [Real.norm_eq_abs]
    have hexp_ne : Real.exp (-z₁ x ^ 2) / Real.sqrt Real.pi ≠ 0 := by positivity
    have hrem_eq : rem x =
        (Real.log x / L x) ^ 2 * L x ^ 2 / (2 * sigmaStar ^ 2) *
          ((z₁ x - z₂ x) * (z₁ x ^ 2 + z₁ x * z₂ x + z₂ x ^ 2) /
            (2 * z₁ x ^ 3 * z₂ x ^ 3)) +
        (Real.log x) ^ 2 / (2 * sigmaStar ^ 2) * (r₁ / z₁ x - r₂ / z₂ x) := by
      dsimp [rem]; rw [hexp]; field_simp [hexp_ne, hlp.ne', hσ.ne', hz1.ne', hz2.ne']; ring
    rw [hrem_eq]
    refine (abs_add_le _ _).trans ?_
    have hnonneg : 0 ≤ (Real.log x) ^ 2 / (2 * sigmaStar ^ 2) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hnonneg]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hnonneg)
    calc
      |r₁ / z₁ x - r₂ / z₂ x| ≤ |r₁ / z₁ x| + |r₂ / z₂ x| := abs_sub _ _
      _ = |r₁| / z₁ x + |r₂| / z₂ x := by
        rw [abs_div r₁ (z₁ x), abs_div r₂ (z₂ x), abs_of_pos hz1, abs_of_pos hz2]
      _ ≤ ((3 / 4) / z₁ x ^ 4) / z₁ x + ((3 / 4) / z₂ x ^ 4) / z₂ x :=
        add_le_add (div_le_div_of_nonneg_right hr₁.le hz1.le)
          (div_le_div_of_nonneg_right hr₂.le hz2.le)
      _ = (3 / 4) / z₁ x ^ 5 + (3 / 4) / z₂ x ^ 5 := by
        rw [div_div (3 / 4) (z₁ x ^ 4) (z₁ x), div_div (3 / 4) (z₂ x ^ 4) (z₂ x),
          ← pow_succ, ← pow_succ]
  have h1 : Tendsto (fun x : ℝ ↦ L x / (Real.sqrt 2 * sigmaStar * z₁ x)) l (𝓝 1) := by
    have hs : Tendsto (fun x : ℝ ↦ (1 - mutildeStar / L x)⁻¹) l (𝓝 (1 - 0)⁻¹) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hL_top)).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at hs
    refine hs.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop (max 0 mutildeStar)] with x hx
    have hlp : 0 < L x := lt_of_le_of_lt (le_max_left _ _) hx
    have hlm : mutildeStar < L x := lt_of_le_of_lt (le_max_right _ _) hx
    dsimp [z₁]; field_simp [htwo, hσ.ne', hlp.ne', (sub_pos.mpr hlm).ne']
  have h2 : Tendsto (fun x : ℝ ↦ L x / (Real.sqrt 2 * sigmaStar * z₂ x)) l (𝓝 1) := by
    have hs : Tendsto (fun x : ℝ ↦ (1 + mutildeStar / L x)⁻¹) l (𝓝 (1 + 0)⁻¹) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hL_top)).inv₀ (by norm_num)
    rw [add_zero, inv_one] at hs
    refine hs.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop (max 0 (-mutildeStar))] with x hx
    have hlp : 0 < L x := lt_of_le_of_lt (le_max_left _ _) hx
    have hlm : -mutildeStar < L x := lt_of_le_of_lt (le_max_right _ _) hx
    dsimp [z₂]; field_simp [htwo, hσ.ne', hlp.ne', (by linarith : L x + mutildeStar ≠ 0)]
  have hmain_lim : Tendsto (fun x : ℝ ↦
      (Real.log x / L x) ^ 2 *
        ((L x / (Real.sqrt 2 * sigmaStar * z₁ x)) * (L x / (Real.sqrt 2 * sigmaStar * z₂ x))) +
        (sigmaStar / (Real.sqrt 2 * mutildeStar)) * rem x)
      l (𝓝 (1 * (1 * 1) + (sigmaStar / (Real.sqrt 2 * mutildeStar)) * 0)) :=
    (hratio_log.mul (h1.mul h2)).add (hrem_lim.const_mul _)
  rw [mul_one, mul_one, mul_zero, add_zero] at hmain_lim
  refine hmain_lim.congr' ?_
  filter_upwards [hL_top.eventually_gt_atTop 0, hz₁_top.eventually_gt_atTop 0,
    hz₂_top.eventually_gt_atTop 0] with x hLx hz1 hz2
  have hexp_ne : Real.exp (-z₁ x ^ 2) ≠ 0 := (Real.exp_pos _).ne'
  dsimp [rem, z₁, z₂]
  field_simp [hm, hpi, htwo, hσ.ne', hLx.ne', hexp_ne, hz1.ne', hz2.ne']
  rw [Real.sq_sqrt zero_le_two]; ring

private lemma asymp_pos_form {s0 mutildeStar sigmaStar x : ℝ} (hs0 : 0 < s0) (hσ : 0 < sigmaStar)
    (hx : 0 < x) :
    (2 * sigmaStar ^ 2 / (Real.log x) ^ 2) *
        ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar x =
      (Real.sqrt 2 * sigmaStar / (Real.sqrt Real.pi * x * (Real.log x) ^ 2)) *
        Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) := by
  rw [ProbabilityTheory.lognormalPDFReal_of_pos _ _ hx, Real.sqrt_mul zero_le_two Real.pi]
  have hlog : Real.log x - (Real.log s0 + mutildeStar) = Real.log (x / s0) - mutildeStar := by
    rw [Real.log_div hx.ne' hs0.ne']; ring
  rw [hlog]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hpi, htwo, hσ.ne', hx.ne']
  rw [Real.sq_sqrt zero_le_two]

private lemma tendsto_log_div_log_div_atTop {s0 : ℝ} (hs0 : 0 < s0) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (x / s0)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ 1 - Real.log s0 / Real.log x) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  rw [sub_zero] at hdiv
  have hinv : Tendsto (fun x : ℝ ↦ (1 - Real.log s0 / Real.log x)⁻¹) atTop (𝓝 1) := by
    simpa using hdiv.inv₀ (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (max s0 1)] with x hx
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hxs : s0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
  have hlogs : Real.log (x / s0) ≠ 0 := (Real.log_pos ((one_lt_div hs0).mpr hxs)).ne'
  rw [Real.log_div hx0.ne' hs0.ne']; field_simp [hlogx, hlogs]

private lemma tendsto_log_div_log_div_nhdsGT_zero {s0 : ℝ} (hs0 : 0 < s0) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (x / s0)) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ 1 - Real.log s0 / Real.log x) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero)
  rw [sub_zero] at hdiv
  have hinv : Tendsto (fun x : ℝ ↦ (1 - Real.log s0 / Real.log x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using hdiv.inv₀ (by norm_num)
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hs0 zero_lt_one)] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := lt_of_lt_of_le hx.2 (min_le_right _ _)
  have hxs : x < s0 := lt_of_lt_of_le hx.2 (min_le_left _ _)
  have hlogx : Real.log x ≠ 0 := (Real.log_neg hx0 hx1).ne
  have hlogs : Real.log (x / s0) ≠ 0 :=
    (Real.log_neg (div_pos hx0 hs0) ((div_lt_one hs0).mpr hxs)).ne
  rw [Real.log_div hx0.ne' hs0.ne']; field_simp [hlogx, hlogs]

/-- Upper-tail asymptotic ratio $f_{\mathrm{uni}}(x) / \bigl(\frac{2\sigma_\ast^2}{(\ln x)^2}
f_{\mathrm{LN}}(x; \ln S_0 + \tilde{\mu}_\ast, \sigma_\ast^2)\bigr) \to 1$ as $x \to \infty$
(`manuscript.tex`, Section 2). -/
theorem tendsto_uniformTimeGBMPDF_div_asymp_atTop {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    Tendsto (fun x : ℝ ↦ uniformTimeGBMPDF s0 mutildeStar sigmaStar x /
        ((2 * sigmaStar ^ 2 / (Real.log x) ^ 2) *
          ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar x))
      atTop (𝓝 1) := by
  have hL_top : Tendsto (fun x : ℝ ↦ Real.log (x / s0)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hs0)
  have hratio : Tendsto (fun x : ℝ ↦ (Real.log x / Real.log (x / s0)) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_log_div_log_div_atTop hs0).pow 2
  by_cases hm : mutildeStar = 0
  · subst hm
    refine (tendsto_erfc_zero_asymp_ratio hσ hL_top hratio).congr' ?_
    filter_upwards [eventually_gt_atTop s0] with x hxs
    have hx0 : 0 < x := lt_trans hs0 hxs
    have hlogs : 0 ≤ Real.log (x / s0) := Real.log_nonneg ((one_le_div hs0).mpr hxs.le)
    rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hx0, asymp_pos_form hs0 hσ hx0,
      abs_of_nonneg hlogs, sub_zero]
    field_simp [hx0.ne']
  · refine (tendsto_erfc_diff_asymp_ratio hm hσ hL_top hratio).congr' ?_
    filter_upwards [eventually_gt_atTop s0] with x hxs
    have hx0 : 0 < x := lt_trans hs0 hxs
    rw [uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar hxs, asymp_pos_form hs0 hσ hx0]
    have hrpow : (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) =
        Real.exp (((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2 -
          ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2) := by
      rw [Real.rpow_def_of_pos (div_pos hx0 hs0)]
      congr 1
      have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [htwo, hσ.ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have hexp_eq : -((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)) =
        -(((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    rw [hrpow, hexp_eq]
    field_simp [hx0.ne']

/-- Lower-tail asymptotic ratio $f_{\mathrm{uni}}(x) / \bigl(\frac{2\sigma_\ast^2}{(\ln x)^2}
f_{\mathrm{LN}}(x; \ln S_0 + \tilde{\mu}_\ast, \sigma_\ast^2)\bigr) \to 1$ as $x \to 0^+$
(`manuscript.tex`, Section 2). -/
theorem tendsto_uniformTimeGBMPDF_div_asymp_nhdsGT_zero {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    Tendsto (fun x : ℝ ↦ uniformTimeGBMPDF s0 mutildeStar sigmaStar x /
        ((2 * sigmaStar ^ 2 / (Real.log x) ^ 2) *
          ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar x))
      (𝓝[>] 0) (𝓝 1) := by
  have hdiv0 : Tendsto (fun x : ℝ ↦ x / s0) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [zero_div] using ((continuous_id.div_const s0).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact div_pos hx hs0
  have hL_top : Tendsto (fun x : ℝ ↦ -Real.log (x / s0)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv0)
  have hratio : Tendsto (fun x : ℝ ↦ (Real.log x / (-Real.log (x / s0))) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun x : ℝ ↦ (Real.log x / (-Real.log (x / s0))) ^ 2) =
        fun x : ℝ ↦ (Real.log x / Real.log (x / s0)) ^ 2 := by
      ext x; rw [div_neg, neg_sq]
    rw [heq]
    simpa using (tendsto_log_div_log_div_nhdsGT_zero hs0).pow 2
  by_cases hm : mutildeStar = 0
  · subst hm
    refine (tendsto_erfc_zero_asymp_ratio hσ hL_top hratio).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs0] with x hx
    have hlogs : Real.log (x / s0) < 0 :=
      Real.log_neg (div_pos hx.1 hs0) ((div_lt_one hs0).mpr hx.2)
    rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hx.1, asymp_pos_form hs0 hσ hx.1,
      abs_of_neg hlogs, sub_zero, neg_sq]
    field_simp [hx.1.ne']
  · refine (tendsto_erfc_diff_asymp_ratio hm hσ hL_top hratio).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs0] with x hx
    rw [uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar hx.1 hx.2, asymp_pos_form hs0 hσ hx.1]
    set w₁ : ℝ := (-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)
    set w₂ : ℝ := (-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)
    have hrpow : (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) = Real.exp (w₁ ^ 2 - w₂ ^ 2) := by
      rw [Real.rpow_def_of_pos (div_pos hx.1 hs0)]
      congr 1
      have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      dsimp [w₁, w₂]; field_simp [htwo, hσ.ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have hexp_eq : -((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)) = -w₂ ^ 2 := by
      dsimp [w₂]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; congr 1; ring
    have hfact : Real.exp (w₁ ^ 2 - w₂ ^ 2) * TauCeti.Real.erfc w₁ - TauCeti.Real.erfc w₂ =
        Real.exp (w₁ ^ 2 - w₂ ^ 2) *
          (TauCeti.Real.erfc w₁ - Real.exp (w₂ ^ 2 - w₁ ^ 2) * TauCeti.Real.erfc w₂) := by
      rw [mul_sub, ← mul_assoc, ← Real.exp_add,
        show w₁ ^ 2 - w₂ ^ 2 + (w₂ ^ 2 - w₁ ^ 2) = 0 by ring, Real.exp_zero, one_mul]
    have hexp_ratio : Real.exp (w₁ ^ 2 - w₂ ^ 2) / Real.exp (-w₂ ^ 2) = Real.exp (w₁ ^ 2) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hexp_prod : Real.exp (w₁ ^ 2) * Real.exp (-w₁ ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hrpow, hexp_eq, hfact]
    calc
      (1 / (2 * mutildeStar)) *
          (TauCeti.Real.erfc w₁ - Real.exp (w₂ ^ 2 - w₁ ^ 2) * TauCeti.Real.erfc w₂) /
        ((Real.sqrt 2 * sigmaStar / (Real.sqrt Real.pi * (Real.log x) ^ 2)) *
          Real.exp (-w₁ ^ 2))
        = (Real.exp (w₁ ^ 2) * Real.exp (-w₁ ^ 2)) *
            ((1 / (2 * mutildeStar)) *
              (TauCeti.Real.erfc w₁ - Real.exp (w₂ ^ 2 - w₁ ^ 2) * TauCeti.Real.erfc w₂) /
              ((Real.sqrt 2 * sigmaStar / (Real.sqrt Real.pi * (Real.log x) ^ 2)) *
                Real.exp (-w₁ ^ 2))) := by rw [hexp_prod, one_mul]
      _ = (Real.exp (w₁ ^ 2 - w₂ ^ 2) / Real.exp (-w₂ ^ 2)) *
            ((1 / (2 * mutildeStar * x)) *
              (TauCeti.Real.erfc w₁ - Real.exp (w₂ ^ 2 - w₁ ^ 2) * TauCeti.Real.erfc w₂) /
              (Real.sqrt 2 * sigmaStar / (Real.sqrt Real.pi * x * (Real.log x) ^ 2))) := by
          rw [hexp_ratio]; field_simp [hx.1.ne']
      _ = _ := by ring

/-- Boundary decay $\lim_{x \to \infty} f_{\mathrm{uni}}(x) = 0$ (`manuscript.tex`, Section 2). -/
theorem tendsto_uniformTimeGBMPDF_atTop {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ) {sigmaStar : ℝ}
    (hσ : 0 < sigmaStar) :
    Tendsto (uniformTimeGBMPDF s0 mutildeStar sigmaStar) atTop (𝓝 0) := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let asymp : ℝ → ℝ := fun x ↦ (2 * sigmaStar ^ 2 / (Real.log x) ^ 2) *
    ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar x
  have hasymp : Tendsto asymp atTop (𝓝 0) := by
    have hlog2 : Tendsto (fun x : ℝ ↦ 2 * sigmaStar ^ 2 / (Real.log x) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (n := 2) two_ne_zero).comp
        Real.tendsto_log_atTop)
    have hln : Tendsto (fun x : ℝ ↦
        ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar x)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) * sigmaStar * x)⁻¹) atTop (𝓝 0) :=
        (Tendsto.const_mul_atTop (by positivity) tendsto_id).inv_tendsto_atTop
      have h2 : Tendsto (fun x : ℝ ↦
          Real.exp (-((Real.log x - (Real.log s0 + mutildeStar)) ^ 2 / (2 * sigmaStar ^ 2))))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (((tendsto_pow_atTop (n := 2) two_ne_zero).comp
            (Real.tendsto_log_atTop.atTop_add tendsto_const_nhds)).atTop_div_const
              (by positivity)))
      simpa [ProbabilityTheory.lognormalPDFReal_def] using
        ((h1.mul h2).congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [hx]))
    simpa [asymp] using hlog2.mul hln
  have hprod := (tendsto_uniformTimeGBMPDF_div_asymp_atTop hs0 mutildeStar hσ).mul hasymp
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hasymp_ne : asymp x ≠ 0 :=
    mul_ne_zero (by positivity) (ProbabilityTheory.lognormalPDFReal_pos _ hσ hx0).ne'
  exact div_mul_cancel₀ _ hasymp_ne

/-- Boundary decay $\lim_{x \to 0^+} f_{\mathrm{uni}}(x) = 0$ (`manuscript.tex`, Section 2). -/
theorem tendsto_uniformTimeGBMPDF_nhdsGT_zero {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    Tendsto (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (𝓝[>] 0) (𝓝 0) := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let asymp : ℝ → ℝ := fun x ↦ (2 * sigmaStar ^ 2 / (Real.log x) ^ 2) *
    ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar x
  have hasymp : Tendsto asymp (𝓝[>] 0) (𝓝 0) := by
    have hlog2 : Tendsto (fun x : ℝ ↦ 2 * sigmaStar ^ 2 / (Real.log x) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2) (𝓝[>] 0) atTop := by
        rw [show (fun x : ℝ ↦ (Real.log x) ^ 2) = fun x : ℝ ↦ (-Real.log x) ^ 2 by ext x; ring]
        exact (tendsto_pow_atTop (n := 2) two_ne_zero).comp
          (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      exact tendsto_const_nhds.div_atTop hsq
    have hln : Tendsto (fun x : ℝ ↦
        ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar x)
        (𝓝[>] 0) (𝓝 0) := by
      let μ : ℝ := Real.log s0 + mutildeStar
      have hquad : Tendsto (fun t : ℝ ↦ -t - (t - μ) ^ 2 / (2 * sigmaStar ^ 2)) atBot atBot := by
        have hcomp :=
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_atTop₀
            ((tendsto_id.atTop_div_const (by positivity : (0 : ℝ) < 2 * sigmaStar ^ 2)).atTop_add
              (tendsto_const_nhds (x := (μ / sigmaStar ^ 2 - 1 : ℝ)))))).atBot_add
              (tendsto_const_nhds (x := (-(μ ^ 2 / (2 * sigmaStar ^ 2)) : ℝ)))
        refine (hcomp.comp tendsto_neg_atBot_atTop).congr fun t ↦ ?_
        dsimp only [Function.comp_def, id_eq]; field_simp [hσ.ne']; ring
      have hexp := Real.tendsto_exp_atBot.comp (hquad.comp Real.tendsto_log_nhdsGT_zero)
      have hscaled : Tendsto (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi) * sigmaStar)⁻¹ *
          Real.exp (-Real.log x - (Real.log x - μ) ^ 2 / (2 * sigmaStar ^ 2))) (𝓝[>] 0) (𝓝 0) := by
        simpa using hexp.const_mul (Real.sqrt (2 * Real.pi) * sigmaStar)⁻¹
      refine hscaled.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [ProbabilityTheory.lognormalPDFReal_of_pos _ _ hx,
        show (Real.sqrt (2 * Real.pi) * sigmaStar * x)⁻¹ =
          (Real.sqrt (2 * Real.pi) * sigmaStar)⁻¹ * x⁻¹ by ring]
      have hxinv : x⁻¹ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx]
      dsimp [μ]
      rw [hxinv, mul_assoc, ← Real.exp_add, sub_eq_add_neg]
    simpa [asymp] using hlog2.mul hln
  have hprod := (tendsto_uniformTimeGBMPDF_div_asymp_nhdsGT_zero hs0 mutildeStar hσ).mul hasymp
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hx0 : 0 < x := hx.1
  have hlogx : Real.log x ≠ 0 := (Real.log_neg hx0 hx.2).ne
  have hasymp_ne : asymp x ≠ 0 :=
    mul_ne_zero (by positivity) (ProbabilityTheory.lognormalPDFReal_pos _ hσ hx0).ne'
  exact div_mul_cancel₀ _ hasymp_ne

/-! ### Differentiability off `S_0` and one-sided derivatives at `S_0` (`Subsection 2.1`) -/

/-- Differentiability of $f_{\mathrm{uni}}(x)$ at every $x \in (0, \infty) \setminus \{S_0\}$
(`manuscript.tex`, Subsection 2.1). -/
theorem differentiableAt_uniformTimeGBMPDF_of_ne {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) (hxs : x ≠ s0) :
    DifferentiableAt ℝ (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  by_cases hm : mutildeStar = 0
  · subst hm
    have hev : uniformTimeGBMPDF s0 0 sigmaStar =ᶠ[𝓝 x]
        fun t : ℝ ↦ (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * t)) *
            Real.exp (-((Real.log (t / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
          (|Real.log (t / s0)| / (sigmaStar ^ 2 * t)) *
            TauCeti.Real.erfc (|Real.log (t / s0)| / (Real.sqrt 2 * sigmaStar)) := by
      filter_upwards [Ioi_mem_nhds hx] with t (ht : 0 < t)
      exact uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar ht
    rw [EventuallyEq.differentiableAt_iff hev]
    have hlog : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log (t / s0)) x :=
      ((differentiableAt_id.div_const s0).log (div_pos hx hs0).ne')
    have hlog_ne : Real.log (x / s0) ≠ 0 := by
      intro h0
      have h1 : x / s0 = 1 := by
        have := congrArg Real.exp h0
        rwa [Real.exp_log (div_pos hx hs0), Real.exp_zero] at this
      exact hxs ((div_eq_one_iff_eq hs0.ne').mp h1)
    have habs : DifferentiableAt ℝ (fun t : ℝ ↦ |Real.log (t / s0)|) x := by
      rcases lt_or_gt_of_ne hlog_ne with hneg | hpos
      · have hev_neg : (fun t : ℝ ↦ |Real.log (t / s0)|) =ᶠ[𝓝 x] fun t : ℝ ↦ -Real.log (t / s0) :=
          (hlog.continuousAt.tendsto.eventually (gt_mem_nhds hneg)).mono fun t ht ↦ abs_of_neg ht
        exact (EventuallyEq.differentiableAt_iff hev_neg).mpr hlog.neg
      · have hev_pos : (fun t : ℝ ↦ |Real.log (t / s0)|) =ᶠ[𝓝 x] fun t : ℝ ↦ Real.log (t / s0) :=
          (hlog.continuousAt.tendsto.eventually (lt_mem_nhds hpos)).mono fun t ht ↦ abs_of_pos ht
        exact (EventuallyEq.differentiableAt_iff hev_pos).mpr hlog
    have h1 : DifferentiableAt ℝ (fun t : ℝ ↦
        (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * t)) *
          Real.exp (-((Real.log (t / s0)) ^ 2 / (2 * sigmaStar ^ 2)))) x :=
      ((differentiableAt_const _).div ((differentiableAt_const _).mul differentiableAt_id)
        (mul_ne_zero (mul_ne_zero hpi2.ne' hσ.ne') hx.ne')).mul (((hlog.pow 2).div_const _).neg.exp)
    have h2 : DifferentiableAt ℝ (fun t : ℝ ↦
        (|Real.log (t / s0)| / (sigmaStar ^ 2 * t)) *
          TauCeti.Real.erfc (|Real.log (t / s0)| / (Real.sqrt 2 * sigmaStar))) x :=
      (habs.div ((differentiableAt_const _).mul differentiableAt_id)
        (mul_ne_zero (pow_ne_zero 2 hσ.ne') hx.ne')).mul
          ((TauCeti.Real.hasDerivAt_erfc _).differentiableAt.comp x (habs.div_const _))
    exact h1.sub h2
  · have hlog : DifferentiableAt ℝ (fun t : ℝ ↦ Real.log (t / s0)) x :=
      ((differentiableAt_id.div_const s0).log (div_pos hx hs0).ne')
    have hrpow : DifferentiableAt ℝ (fun t : ℝ ↦ (t / s0) ^ (2 * mutildeStar / sigmaStar ^ 2)) x :=
      (differentiableAt_id.div_const s0).rpow_const (Or.inl (div_pos hx hs0).ne')
    have hpref : DifferentiableAt ℝ (fun t : ℝ ↦ 1 / (2 * mutildeStar * t)) x :=
      (differentiableAt_const _).div ((differentiableAt_const _).mul differentiableAt_id)
        (mul_ne_zero (mul_ne_zero two_ne_zero hm) hx.ne')
    rcases lt_or_gt_of_ne hxs with hlt | hgt
    · have hev : uniformTimeGBMPDF s0 mutildeStar sigmaStar =ᶠ[𝓝 x]
          fun t : ℝ ↦ (1 / (2 * mutildeStar * t)) *
            ((t / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
                TauCeti.Real.erfc
                  ((-Real.log (t / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
              TauCeti.Real.erfc
                ((-Real.log (t / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar))) := by
        filter_upwards [Ioo_mem_nhds hx hlt] with t ht
        exact uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar ht.1 ht.2
      rw [EventuallyEq.differentiableAt_iff hev]
      exact hpref.mul ((hrpow.mul ((TauCeti.Real.hasDerivAt_erfc _).differentiableAt.comp x
        ((hlog.neg.sub_const _).div_const _))).sub
          ((TauCeti.Real.hasDerivAt_erfc _).differentiableAt.comp x
            ((hlog.neg.add_const _).div_const _)))
    · have hev : uniformTimeGBMPDF s0 mutildeStar sigmaStar =ᶠ[𝓝 x]
          fun t : ℝ ↦ (1 / (2 * mutildeStar * t)) *
            (TauCeti.Real.erfc
                ((Real.log (t / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
              (t / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
                TauCeti.Real.erfc
                  ((Real.log (t / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar))) := by
        filter_upwards [Ioi_mem_nhds hgt] with t ht
        exact uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar ht
      rw [EventuallyEq.differentiableAt_iff hev]
      exact hpref.mul (((TauCeti.Real.hasDerivAt_erfc _).differentiableAt.comp x
        ((hlog.sub_const _).div_const _)).sub
          (hrpow.mul ((TauCeti.Real.hasDerivAt_erfc _).differentiableAt.comp x
            ((hlog.add_const _).div_const _))))

private lemma hasDerivAt_log_div_at_self {s0 : ℝ} (hs0 : 0 < s0) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x / s0)) s0⁻¹ s0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x / s0) s0⁻¹ s0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s0).mul_const s0⁻¹
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / s0)) ((s0 / s0)⁻¹ * s0⁻¹) s0 :=
    (Real.hasDerivAt_log (div_pos hs0 hs0).ne').comp (h := fun x : ℝ ↦ x / s0) s0 hd
  rwa [div_self hs0.ne', inv_one, one_mul] at hlog

private lemma hasDerivAt_rpow_div_at_self {s0 : ℝ} (hs0 : 0 < s0) (p : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x / s0) ^ p) (p / s0) s0 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x / s0) s0⁻¹ s0 := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s0).mul_const s0⁻¹
  have hr : HasDerivAt (fun x : ℝ ↦ (x / s0) ^ p) (p * (s0 / s0) ^ (p - 1) * s0⁻¹) s0 :=
    (Real.hasDerivAt_rpow_const (Or.inl (div_pos hs0 hs0).ne') (p := p)).comp
      (h := fun x : ℝ ↦ x / s0) s0 hd
  rw [div_self hs0.ne', Real.one_rpow, mul_one] at hr
  exact hr.congr_deriv (by ring)

private lemma hasDerivAt_const_div_mul_at_self {c s0 : ℝ} (hc : c ≠ 0) (hs0 : 0 < s0) (a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ a / (c * x)) (-(a / (c * s0 ^ 2))) s0 := by
  refine ((((hasDerivAt_id s0).const_mul c).inv
    (mul_ne_zero hc hs0.ne')).const_mul a).congr_deriv ?_
  dsimp; field_simp [hc, hs0.ne']

private lemma hasDerivAt_exp_neg_log_sq_at_self {s0 sigmaStar : ℝ} (hs0 : 0 < s0) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2)))) 0 s0 := by
  have hsq := (((hasDerivAt_log_div_at_self hs0).pow 2).div_const (2 * sigmaStar ^ 2)).neg
  simpa [Function.comp_def, div_self hs0.ne'] using (Real.hasDerivAt_exp _).comp s0 hsq

private lemma hasDerivAt_log_div_sq_mul_at_self {s0 sigmaStar : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x / s0) / (sigmaStar ^ 2 * x))
      (1 / (sigmaStar ^ 2 * s0 ^ 2)) s0 := by
  have hden : HasDerivAt (fun x : ℝ ↦ sigmaStar ^ 2 * x) (sigmaStar ^ 2) s0 := by
    simpa using (hasDerivAt_id s0).const_mul (sigmaStar ^ 2)
  refine ((hasDerivAt_log_div_at_self hs0).div hden
    (mul_ne_zero (pow_ne_zero 2 hσ.ne') hs0.ne')).congr_deriv ?_
  simp only [div_self hs0.ne', Real.log_one]; field_simp [hσ.ne', hs0.ne']; ring

/-- Right-hand derivative $f_{\mathrm{uni}}'(S_0^+)$ at $x = S_0$ for $\tilde{\mu}_\ast \ne 0$
(`manuscript.tex`, Subsection 2.1, Eq. (10)). -/
theorem hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0 {s0 mutildeStar sigmaStar : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) (hm : mutildeStar ≠ 0) :
    HasDerivWithinAt (uniformTimeGBMPDF s0 mutildeStar sigmaStar)
      (uniformTimeGBMRightDerivAtS0 s0 mutildeStar sigmaStar) (Set.Ioi s0) s0 := by
  let gR : ℝ → ℝ := fun x ↦ (1 / (2 * mutildeStar * x)) *
    (TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
      (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
        TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
  have hcongr : Set.EqOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) gR (Set.Ioi s0) :=
    fun x hx ↦ uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar hx
  have hval : uniformTimeGBMPDF s0 mutildeStar sigmaStar s0 = gR s0 := by
    rw [uniformTimeGBMPDF_at_s0 hs0 hm sigmaStar]; dsimp [gR]
    rw [div_self hs0.ne', Real.log_one, Real.one_rpow, one_mul, zero_sub, zero_add,
      show -mutildeStar / (Real.sqrt 2 * sigmaStar) =
        -(mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
    field_simp [hm, hs0.ne']; ring
  have hlog := hasDerivAt_log_div_at_self hs0
  have hrpow := hasDerivAt_rpow_div_at_self hs0 (2 * mutildeStar / sigmaStar ^ 2)
  have hpref := hasDerivAt_const_div_mul_at_self (mul_ne_zero two_ne_zero hm) hs0 1
  have he1 := (TauCeti.Real.hasDerivAt_erfc _).comp s0
    ((hlog.sub_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
  have he2 := (TauCeti.Real.hasDerivAt_erfc _).comp s0
    ((hlog.add_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
  have hfull := hpref.mul (he1.sub (hrpow.mul he2))
  refine (hfull.hasDerivWithinAt.congr hcongr hval).congr_deriv ?_
  rw [uniformTimeGBMRightDerivAtS0_def]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, hm, ↓reduceIte, div_self hs0.ne',
    Real.log_one, Real.one_rpow, one_mul, zero_sub, zero_add]
  rw [show -mutildeStar / (Real.sqrt 2 * sigmaStar) =
    -(mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hm, hs0.ne', hσ.ne', hpi, htwo]; ring

/-- Exact right-hand derivative $f_{\mathrm{uni}}'(S_0^+)$ at $x = S_0$ when $\tilde{\mu}_\ast = 0$
(`manuscript.tex`, Eq. (10), corrected $-1 / (\sigma_\ast^2 S_0^2)$ term). -/
theorem hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero {s0 sigmaStar : ℝ}
    (hs0 : 0 < s0) (hσ : 0 < sigmaStar) :
    HasDerivWithinAt (uniformTimeGBMPDF s0 0 sigmaStar)
      (-(1 / (sigmaStar ^ 2 * s0 ^ 2) + 2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2)))
      (Set.Ioi s0) s0 := by
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let gR : ℝ → ℝ := fun x ↦ (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
      Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
    (Real.log (x / s0) / (sigmaStar ^ 2 * x)) *
      TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
  have hcongr : Set.EqOn (uniformTimeGBMPDF s0 0 sigmaStar) gR (Set.Ioi s0) := by
    intro x (hx : s0 < x)
    rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar (lt_trans hs0 hx)]
    dsimp [gR]; rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hs0).mpr hx.le))]
  have hval : uniformTimeGBMPDF s0 0 sigmaStar s0 = gR s0 := by
    rw [uniformTimeGBMPDF_at_s0_mutildeStar_zero hs0 sigmaStar]; dsimp [gR]; simp [div_self hs0.ne']
  have hpref1 := hasDerivAt_const_div_mul_at_self (mul_ne_zero hpi2.ne' hσ.ne') hs0 2
  have hexp := hasDerivAt_exp_neg_log_sq_at_self (sigmaStar := sigmaStar) hs0
  have hquot2 := hasDerivAt_log_div_sq_mul_at_self hs0 hσ
  have herfc2 := (TauCeti.Real.hasDerivAt_erfc _).comp s0
    ((hasDerivAt_log_div_at_self hs0).div_const (Real.sqrt 2 * sigmaStar))
  have hfull := (hpref1.mul hexp).sub (hquot2.mul herfc2)
  refine (hfull.hasDerivWithinAt.congr hcongr hval).congr_deriv ?_
  simp only [Function.comp_apply, div_self hs0.ne', Real.log_one, zero_div, neg_zero, sq,
    zero_mul, Real.exp_zero, mul_one, add_zero, TauCeti.Real.erfc_zero]
  ring

/-- Counterexample witness showing that the $\tilde{\mu}_\ast = 0$ branch of Eq. (10) in
`manuscript.tex` (`uniformTimeGBMRightDerivAtS0 s0 0 sigmaStar`) omits the
$-1 / (\sigma_\ast^2 S_0^2)$ term of the true right derivative at $x = S_0$. -/
theorem not_hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero_raw {s0 sigmaStar : ℝ}
    (hs0 : 0 < s0) (hσ : 0 < sigmaStar) :
    ¬ HasDerivWithinAt (uniformTimeGBMPDF s0 0 sigmaStar)
        (uniformTimeGBMRightDerivAtS0 s0 0 sigmaStar) (Set.Ioi s0) s0 := by
  intro hraw
  have heq := UniqueDiffWithinAt.eq_deriv (Set.Ioi s0) (uniqueDiffWithinAt_Ioi s0)
    (hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero hs0 hσ) hraw
  rw [uniformTimeGBMRightDerivAtS0_def] at heq
  simp only [↓reduceIte] at heq
  have hpos : 0 < 1 / (sigmaStar ^ 2 * s0 ^ 2) := by positivity
  linarith

/-- Left-hand derivative $f_{\mathrm{uni}}'(S_0^-)$ at $x = S_0$ for all $\tilde{\mu}_\ast$
(`manuscript.tex`, Subsection 2.1, Eq. (10)). -/
theorem hasDerivWithinAt_uniformTimeGBMPDF_Iio_s0 {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    HasDerivWithinAt (uniformTimeGBMPDF s0 mutildeStar sigmaStar)
      (uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar) (Set.Iio s0) s0 := by
  have hlog := hasDerivAt_log_div_at_self hs0
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  by_cases hm : mutildeStar = 0
  · subst hm
    let gL : ℝ → ℝ := fun x ↦ (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
        Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) +
      (Real.log (x / s0) / (sigmaStar ^ 2 * x)) *
        TauCeti.Real.erfc (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
    have hev : uniformTimeGBMPDF s0 0 sigmaStar =ᶠ[𝓝[<] s0] gL := by
      filter_upwards [Ioo_mem_nhdsLT hs0] with x hx
      rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hx.1]
      dsimp [gL]
      rw [abs_of_neg (Real.log_neg (div_pos hx.1 hs0) ((div_lt_one hs0).mpr hx.2))]; ring
    have hval : uniformTimeGBMPDF s0 0 sigmaStar s0 = gL s0 := by
      rw [uniformTimeGBMPDF_at_s0_mutildeStar_zero hs0 sigmaStar]
      dsimp [gL]; simp [div_self hs0.ne']
    have hpref1 := hasDerivAt_const_div_mul_at_self (mul_ne_zero hpi2.ne' hσ.ne') hs0 2
    have hexp := hasDerivAt_exp_neg_log_sq_at_self (sigmaStar := sigmaStar) hs0
    have hquot2 := hasDerivAt_log_div_sq_mul_at_self hs0 hσ
    have herfc2 :=
      (TauCeti.Real.hasDerivAt_erfc _).comp s0 (hlog.neg.div_const (Real.sqrt 2 * sigmaStar))
    have hfull := (hpref1.mul hexp).add (hquot2.mul herfc2)
    refine (hfull.hasDerivWithinAt.congr_of_eventuallyEq hev hval).congr_deriv ?_
    rw [uniformTimeGBMLeftDerivAtS0_def]
    simp only [Function.comp_apply, Pi.neg_apply, ↓reduceIte, div_self hs0.ne', Real.log_one,
      neg_zero, zero_div, sq, zero_mul, Real.exp_zero, mul_one, TauCeti.Real.erfc_zero]
    ring
  · let gL : ℝ → ℝ := fun x ↦ (1 / (2 * mutildeStar * x)) *
      ((x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
    have hev : uniformTimeGBMPDF s0 mutildeStar sigmaStar =ᶠ[𝓝[<] s0] gL := by
      filter_upwards [Ioo_mem_nhdsLT hs0] with x hx
      exact uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar hx.1 hx.2
    have hval : uniformTimeGBMPDF s0 mutildeStar sigmaStar s0 = gL s0 := by
      rw [uniformTimeGBMPDF_at_s0 hs0 hm sigmaStar]; dsimp [gL]
      rw [div_self hs0.ne', Real.log_one, Real.one_rpow, one_mul, neg_zero, zero_sub, zero_add,
        show -mutildeStar / (Real.sqrt 2 * sigmaStar) =
          -(mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
      field_simp [hm, hs0.ne']; ring
    have hrpow := hasDerivAt_rpow_div_at_self hs0 (2 * mutildeStar / sigmaStar ^ 2)
    have hpref := hasDerivAt_const_div_mul_at_self (mul_ne_zero two_ne_zero hm) hs0 1
    have he1 := (TauCeti.Real.hasDerivAt_erfc _).comp s0
      ((hlog.neg.sub_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
    have he2 := (TauCeti.Real.hasDerivAt_erfc _).comp s0
      ((hlog.neg.add_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
    have hfull := hpref.mul ((hrpow.mul he1).sub he2)
    refine (hfull.hasDerivWithinAt.congr_of_eventuallyEq hev hval).congr_deriv ?_
    rw [uniformTimeGBMLeftDerivAtS0_def]
    simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, hm, ↓reduceIte,
      div_self hs0.ne', Real.log_one, Real.one_rpow, one_mul, neg_zero, zero_sub, zero_add]
    rw [show -mutildeStar / (Real.sqrt 2 * sigmaStar) =
      -(mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
    field_simp [hm, hs0.ne', hσ.ne', hpi, htwo]; ring

/-- Jump discontinuity $f_{\mathrm{uni}}'(S_0^-) - f_{\mathrm{uni}}'(S_0^+) =
2 / (\sigma_\ast^2 S_0^2)$ at the kink point $x = S_0$ for $\tilde{\mu}_\ast \ne 0$
(`manuscript.tex`, Subsection 2.1, Eq. (10)). -/
theorem uniformTimeGBMLeftDerivAtS0_sub_rightDerivAtS0 (s0 : ℝ) {mutildeStar : ℝ}
    (hm : mutildeStar ≠ 0) (sigmaStar : ℝ) :
    uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar -
        uniformTimeGBMRightDerivAtS0 s0 mutildeStar sigmaStar =
      2 / (sigmaStar ^ 2 * s0 ^ 2) := by
  rw [uniformTimeGBMLeftDerivAtS0_def, uniformTimeGBMRightDerivAtS0_def]; simp only [hm, ↓reduceIte]
  field_simp [hm]; ring

/-- Non-differentiability of $f_{\mathrm{uni}}(x)$ at the kink point $x = S_0$ for all
$\tilde{\mu}_\ast \in \mathbb{R}$ (`manuscript.tex`, Subsection 2.1). -/
theorem not_differentiableAt_uniformTimeGBMPDF_s0 {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    ¬ DifferentiableAt ℝ (uniformTimeGBMPDF s0 mutildeStar sigmaStar) s0 := by
  intro hd
  have hleft := UniqueDiffWithinAt.eq_deriv (Set.Iio s0) (uniqueDiffWithinAt_Iio s0)
    (hasDerivWithinAt_uniformTimeGBMPDF_Iio_s0 hs0 mutildeStar hσ) hd.hasDerivAt.hasDerivWithinAt
  have hjump : 0 < 2 / (sigmaStar ^ 2 * s0 ^ 2) := by positivity
  by_cases hm : mutildeStar = 0
  · subst hm
    have hright := UniqueDiffWithinAt.eq_deriv (Set.Ioi s0) (uniqueDiffWithinAt_Ioi s0)
      (hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0_mutildeStar_zero hs0 hσ)
      hd.hasDerivAt.hasDerivWithinAt
    rw [uniformTimeGBMLeftDerivAtS0_def] at hleft; simp only [↓reduceIte] at hleft
    linarith [show (1 / (sigmaStar ^ 2 * s0 ^ 2) -
        2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2)) -
      (-(1 / (sigmaStar ^ 2 * s0 ^ 2) + 2 / (Real.sqrt (2 * Real.pi) * sigmaStar * s0 ^ 2))) =
      2 / (sigmaStar ^ 2 * s0 ^ 2) by ring]
  · have hright := UniqueDiffWithinAt.eq_deriv (Set.Ioi s0) (uniqueDiffWithinAt_Ioi s0)
      (hasDerivWithinAt_uniformTimeGBMPDF_Ioi_s0 hs0 hσ hm) hd.hasDerivAt.hasDerivWithinAt
    linarith [uniformTimeGBMLeftDerivAtS0_sub_rightDerivAtS0 s0 hm sigmaStar]

/-- Strict negativity $f_{\mathrm{uni}}'(S_0^+) < 0$ for all parameter values
(`manuscript.tex`, Subsection 2.1). -/
theorem uniformTimeGBMRightDerivAtS0_neg {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    uniformTimeGBMRightDerivAtS0 s0 mutildeStar sigmaStar < 0 := by
  rw [uniformTimeGBMRightDerivAtS0_def]
  split_ifs with hm
  · rw [neg_lt_zero]; positivity
  · let z : ℝ := mutildeStar / (Real.sqrt 2 * sigmaStar)
    rw [show (1 / (mutildeStar * s0 ^ 2)) *
        ((1 - mutildeStar / sigmaStar ^ 2) * TauCeti.Real.erfc z - 1) =
        -(1 / (s0 ^ 2 * sigmaStar ^ 2)) * TauCeti.Real.erfc z -
          (1 / (mutildeStar * s0 ^ 2)) * (1 - TauCeti.Real.erfc z) by
      field_simp [hm, hs0.ne', hσ.ne']; ring]
    have hterm1 : 0 < (1 / (s0 ^ 2 * sigmaStar ^ 2)) * TauCeti.Real.erfc z :=
      mul_pos (by positivity) (TauCeti.Real.erfc_pos z)
    have hterm2 : 0 < (1 / (mutildeStar * s0 ^ 2)) * (1 - TauCeti.Real.erfc z) := by
      rcases lt_or_gt_of_ne hm with hmneg | hmpos
      · have herfc : 1 < TauCeti.Real.erfc z := by
          rw [← TauCeti.Real.erfc_zero]
          exact TauCeti.Real.strictAnti_erfc (div_neg_of_neg_of_pos hmneg (by positivity))
        exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg one_pos
          (mul_neg_of_neg_of_pos hmneg (sq_pos_of_pos hs0))) (sub_neg.mpr herfc)
      · have herfc : TauCeti.Real.erfc z < 1 := by
          rw [← TauCeti.Real.erfc_zero]
          exact TauCeti.Real.strictAnti_erfc (div_pos hmpos (by positivity))
        exact mul_pos (by positivity) (sub_pos.mpr herfc)
    linarith

/-- Exact peak condition at $\tilde{\mu}_\ast = 0$: $f_{\mathrm{uni}}'(S_0^-) > 0$ iff
$\sigma_\ast < \sqrt{\pi / 2}$ (`manuscript.tex`, Subsection 2.1). -/
theorem uniformTimeGBMLeftDerivAtS0_mutildeStar_zero_pos_iff {s0 sigmaStar : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) :
    0 < uniformTimeGBMLeftDerivAtS0 s0 0 sigmaStar ↔ sigmaStar < Real.sqrt (Real.pi / 2) := by
  rw [uniformTimeGBMLeftDerivAtS0_def]
  simp only [↓reduceIte, sub_pos]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have htwo : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_div Real.pi_pos.le 2,
    lt_div_iff₀ htwo, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hid1 : (sigmaStar * Real.sqrt 2) * (Real.sqrt 2 * sigmaStar * s0 ^ 2) =
      2 * (sigmaStar ^ 2 * s0 ^ 2) := by
    rw [show (sigmaStar * Real.sqrt 2) * (Real.sqrt 2 * sigmaStar * s0 ^ 2) =
      (Real.sqrt 2 * Real.sqrt 2) * (sigmaStar ^ 2 * s0 ^ 2) by ring, hsq2]
  have hid2 : Real.sqrt Real.pi * (Real.sqrt 2 * sigmaStar * s0 ^ 2) =
      1 * (Real.sqrt 2 * Real.sqrt Real.pi * sigmaStar * s0 ^ 2) := by ring
  rw [← hid1, ← hid2, mul_lt_mul_iff_left₀ (by positivity)]

private lemma erfc_lt_exp_neg_sq {t : ℝ} (ht : 0 < t) :
    TauCeti.Real.erfc t < Real.exp (-t ^ 2) := by
  let k : ℝ → ℝ := fun u ↦ Real.log (TauCeti.Real.erfc u) + u ^ 2
  have hk_anti : StrictAnti k := strictAnti_of_deriv_neg fun u ↦ by
    have h1 : HasDerivAt (fun v ↦ Real.log (TauCeti.Real.erfc v))
        (deriv (fun v ↦ Real.log (TauCeti.Real.erfc v)) u) u :=
      ((TauCeti.Real.hasDerivAt_erfc u).log
        (TauCeti.Real.erfc_pos u).ne').differentiableAt.hasDerivAt
    have hd : HasDerivAt k (deriv (fun v ↦ Real.log (TauCeti.Real.erfc v)) u + 2 * u) u :=
      h1.add ((hasDerivAt_pow 2 u).congr_deriv (by simp))
    rw [hd.deriv]
    have hbound := TauCeti.Real.two_mul_lt_neg_deriv_log_erfc_div_two u
    have heq : deriv (fun v ↦ Real.log (TauCeti.Real.erfc v / 2)) u =
        deriv (fun v ↦ Real.log (TauCeti.Real.erfc v)) u :=
      (TauCeti.Real.deriv_log_erfc_div_two u).trans (TauCeti.Real.deriv_log_erfc u).symm
    rw [heq] at hbound; linarith
  have hk_lt : k t < k 0 := hk_anti ht
  have hk0 : k 0 = 0 := by simp [k]
  rw [hk0] at hk_lt
  dsimp [k] at hk_lt
  rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log (TauCeti.Real.erfc_pos t),
    Real.exp_zero] at hk_lt
  rw [Real.exp_neg, lt_inv_comm₀ (TauCeti.Real.erfc_pos t) (Real.exp_pos _), ← one_div,
    lt_div_iff₀ (TauCeti.Real.erfc_pos t), mul_comm]
  exact hk_lt

/-- Asymptotic parabola $\tilde{\mu}_\ast / \sigma_\ast^2 \to 1 / 2$ as $\sigma_\ast \to \infty$
along any curve satisfying $f_{\mathrm{uni}}'(S_0^-) = 0$ (`manuscript.tex`, Subsection 2.1). -/
theorem tendsto_leftDerivAtS0_zero_curve_ratio {s0 : ℝ} (hs0 : 0 < s0) {mutilde : ℝ → ℝ}
    (hzero : ∀ᶠ σ in atTop, uniformTimeGBMLeftDerivAtS0 s0 (mutilde σ) σ = 0) :
    Tendsto (fun σ : ℝ ↦ mutilde σ / σ ^ 2) atTop (𝓝 (1 / 2)) := by
  have herfc1_lt : TauCeti.Real.erfc 1 < 1 := by
    simpa [TauCeti.Real.erfc_zero] using @TauCeti.Real.strictAnti_erfc 0 1 (zero_lt_one' ℝ)
  let c₀ : ℝ := (1 - TauCeti.Real.erfc 1) / 2
  have hc₀ : 0 < c₀ := by dsimp [c₀]; linarith
  let c₁ : ℝ := min c₀ ((1 / Real.sqrt Real.pi) * Real.exp (-1))
  have hc₁ : 0 < c₁ := lt_min hc₀ (by positivity)
  let σ₀ : ℝ := max (Real.sqrt (Real.pi / 2)) (Real.sqrt 2 / c₁)
  have hpos_m : ∀ᶠ σ in atTop, 0 < mutilde σ := by
    filter_upwards [hzero, eventually_gt_atTop σ₀] with σ hz hσ_gt
    have hσ_pi : Real.sqrt (Real.pi / 2) < σ := lt_of_le_of_lt (le_max_left _ _) hσ_gt
    have hσ_pos : 0 < σ := lt_trans (Real.sqrt_pos.mpr (by positivity)) hσ_pi
    have hm_ne : mutilde σ ≠ 0 := by
      intro hm0
      rw [hm0, uniformTimeGBMLeftDerivAtS0_def] at hz
      simp only [↓reduceIte] at hz
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have hdiv_pi : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
        Real.sqrt_div Real.pi_pos.le 2
      rw [hdiv_pi, div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)] at hσ_pi
      rw [Real.sqrt_mul zero_le_two Real.pi] at hz
      field_simp [hσ_pos.ne', hs0.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr zero_lt_two).ne'] at hz
      nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
    rw [uniformTimeGBMLeftDerivAtS0_def] at hz
    simp only [hm_ne, ↓reduceIte, mul_eq_zero, one_div, inv_eq_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, hs0.ne', or_false, false_or] at hz
    by_contra hle
    have hm_neg : mutilde σ < 0 := lt_of_le_of_ne (not_lt.mp hle) hm_ne
    let t : ℝ := -mutilde σ / (Real.sqrt 2 * σ)
    have ht_pos : 0 < t := div_pos (neg_pos.mpr hm_neg) (by positivity)
    have herfc_neg : TauCeti.Real.erfc (mutilde σ / (Real.sqrt 2 * σ)) =
        2 - TauCeti.Real.erfc t := by
      rw [show mutilde σ / (Real.sqrt 2 * σ) = -t by dsimp [t]; ring, TauCeti.Real.erfc_neg]
    have hrel : 1 - 1 / TauCeti.Real.erfc t + (Real.sqrt 2 / σ) * t = 0 := by
      have hm_val : mutilde σ = -(Real.sqrt 2 * σ * t) := by
        dsimp [t]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hσ_pos.ne']
      rw [herfc_neg, hm_val] at hz
      have herfc_ne : TauCeti.Real.erfc t ≠ 0 := (TauCeti.Real.erfc_pos t).ne'
      field_simp [hσ_pos.ne', herfc_ne] at hz ⊢
      linarith
    let g : ℝ → ℝ := fun u ↦ 1 - 1 / TauCeti.Real.erfc u + (Real.sqrt 2 / σ) * u
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      (continuousOn_const.sub (continuousOn_const.div TauCeti.Real.continuous_erfc.continuousOn
        fun u _ ↦ (TauCeti.Real.erfc_pos u).ne')).add (continuousOn_const.mul continuousOn_id)
    have hg_anti : StrictAntiOn g (Set.Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont fun u hu ↦ by
        have hupos : 0 < u := by rwa [interior_Ici] at hu
        have herfc_u : TauCeti.Real.erfc u ≠ 0 := (TauCeti.Real.erfc_pos u).ne'
        have hd : HasDerivAt g
            (-(2 / Real.sqrt Real.pi * Real.exp (-u ^ 2)) / TauCeti.Real.erfc u ^ 2 +
              Real.sqrt 2 / σ) u := by
          have hinv := (TauCeti.Real.hasDerivAt_erfc u).inv herfc_u
          have hlin := (hasDerivAt_id u).const_mul (Real.sqrt 2 / σ)
          have h1 : HasDerivAt (fun v : ℝ ↦ 1 - 1 / TauCeti.Real.erfc v + (Real.sqrt 2 / σ) * v)
              (0 - - -(2 / Real.sqrt Real.pi * Real.exp (-u ^ 2)) / TauCeti.Real.erfc u ^ 2 +
                (Real.sqrt 2 / σ) * 1) u :=
            (((hasDerivAt_const u (1 : ℝ)).sub hinv).add hlin).congr_of_eventuallyEq
              (Eventually.of_forall fun v ↦ by simp [one_div])
          exact h1.congr_deriv (by ring)
        rw [hd.deriv]
        have hsq_le : TauCeti.Real.erfc u ^ 2 ≤ Real.exp (-u ^ 2) := by
          have hlt := (erfc_lt_exp_neg_sq hupos).le
          have hle1 : Real.exp (-u ^ 2) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg u]
          nlinarith [TauCeti.Real.erfc_pos u]
        have hratio1 : 1 ≤ Real.exp (-u ^ 2) / TauCeti.Real.erfc u ^ 2 :=
          (one_le_div (sq_pos_of_pos (TauCeti.Real.erfc_pos u))).mpr hsq_le
        have hbound_pi : Real.sqrt 2 / σ < 2 / Real.sqrt Real.pi := by
          have hdiv_pi : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
            Real.sqrt_div Real.pi_pos.le 2
          rw [hdiv_pi, div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)] at hσ_pi
          rw [div_lt_div_iff₀ hσ_pos (Real.sqrt_pos.mpr Real.pi_pos)]
          nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_pos.mpr zero_lt_two]
        have hterm1 : 2 / Real.sqrt Real.pi ≤
            (2 / Real.sqrt Real.pi * Real.exp (-u ^ 2)) / TauCeti.Real.erfc u ^ 2 := by
          rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) hratio1
        rw [neg_div]; linarith
    have hgt0 : g t < g 0 := hg_anti le_rfl ht_pos.le ht_pos
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hgt0; dsimp [g] at hgt0; linarith
  have hformula : ∀ᶠ σ in atTop,
      mutilde σ / σ ^ 2 = (1 - TauCeti.Real.erfc (mutilde σ / (Real.sqrt 2 * σ))) /
        (2 - TauCeti.Real.erfc (mutilde σ / (Real.sqrt 2 * σ))) := by
    filter_upwards [hzero, hpos_m, eventually_gt_atTop (0 : ℝ)] with σ hz hmpos hσ_pos
    rw [uniformTimeGBMLeftDerivAtS0_def] at hz
    simp only [hmpos.ne', ↓reduceIte, mul_eq_zero, one_div, inv_eq_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, hs0.ne', or_false, false_or] at hz
    rw [mul_comm (Real.sqrt 2) σ] at hz ⊢
    have hden : 2 - TauCeti.Real.erfc (mutilde σ / (σ * Real.sqrt 2)) ≠ 0 := by
      linarith [TauCeti.Real.erfc_lt_two (mutilde σ / (σ * Real.sqrt 2))]
    field_simp [hσ_pos.ne'] at hz
    rw [div_eq_div_iff (pow_ne_zero 2 hσ_pos.ne') hden]
    linarith
  have hlow : ∀ᶠ σ in atTop, c₁ ≤ mutilde σ / σ ^ 2 := by
    filter_upwards [hpos_m, hformula, eventually_gt_atTop σ₀] with σ hmpos hf hσ_gt
    have hσ_c : Real.sqrt 2 / c₁ < σ := lt_of_le_of_lt (le_max_right _ _) hσ_gt
    have hσ_pos : 0 < σ := lt_trans (by positivity) hσ_c
    let z : ℝ := mutilde σ / (Real.sqrt 2 * σ)
    have hz_pos : 0 < z := div_pos hmpos (by positivity)
    by_cases hz1 : 1 ≤ z
    · have herfc_le : TauCeti.Real.erfc z ≤ TauCeti.Real.erfc 1 :=
        TauCeti.Real.strictAnti_erfc.antitone hz1
      have herfc_pos := TauCeti.Real.erfc_pos z
      refine (min_le_left _ _).trans ?_
      rw [hf]
      change c₀ ≤ (1 - TauCeti.Real.erfc z) / (2 - TauCeti.Real.erfc z)
      dsimp [c₀]
      rw [div_le_div_iff₀ two_pos (by linarith [TauCeti.Real.erfc_lt_two z])]
      have hsub1 : 0 < 1 - TauCeti.Real.erfc 1 := by linarith
      nlinarith
    · have hz1' : z < 1 := lt_of_not_ge hz1
      exfalso
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope TauCeti.Real.erfc
        (fun x ↦ -(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))) hz_pos
        TauCeti.Real.continuous_erfc.continuousOn
        (fun x _ ↦ TauCeti.Real.hasDerivAt_erfc x)
      rw [sub_zero, TauCeti.Real.erfc_zero, eq_div_iff hz_pos.ne'] at hslope
      have hξ_sq : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-ξ ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have herfc_diff : (2 / Real.sqrt Real.pi * Real.exp (-1)) * z ≤ 1 - TauCeti.Real.erfc z := by
        have h1 : 1 - TauCeti.Real.erfc z =
            (2 / Real.sqrt Real.pi * Real.exp (-ξ ^ 2)) * z := by linarith
        rw [h1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge (by positivity))
          hz_pos.le
      have hden_lt : 2 - TauCeti.Real.erfc z < 2 := by linarith [TauCeti.Real.erfc_pos z]
      have hden_pos : 0 < 2 - TauCeti.Real.erfc z := by linarith [TauCeti.Real.erfc_lt_two z]
      have hratio_ge : c₁ * z ≤ mutilde σ / σ ^ 2 := by
        rw [hf]
        change c₁ * z ≤ (1 - TauCeti.Real.erfc z) / (2 - TauCeti.Real.erfc z)
        rw [le_div_iff₀ hden_pos]
        have hc₁_le : c₁ ≤ (1 / Real.sqrt Real.pi) * Real.exp (-1) := min_le_right _ _
        have h2c₁ : 2 * c₁ ≤ 2 / Real.sqrt Real.pi * Real.exp (-1) := by
          have : 2 * c₁ ≤ 2 * ((1 / Real.sqrt Real.pi) * Real.exp (-1)) := by linarith
          linarith [show 2 * ((1 / Real.sqrt Real.pi) * Real.exp (-1)) =
            2 / Real.sqrt Real.pi * Real.exp (-1) by ring]
        have hmul1 : c₁ * z * (2 - TauCeti.Real.erfc z) ≤ c₁ * z * 2 :=
          mul_le_mul_of_nonneg_left hden_lt.le (mul_nonneg hc₁.le hz_pos.le)
        have hmul2 : (2 * c₁) * z ≤ (2 / Real.sqrt Real.pi * Real.exp (-1)) * z :=
          mul_le_mul_of_nonneg_right h2c₁ hz_pos.le
        linarith
      have hratio_lt : mutilde σ / σ ^ 2 < c₁ * z := by
        rw [show mutilde σ / σ ^ 2 = (Real.sqrt 2 / σ) * z by
          dsimp [z]; field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']]
        refine mul_lt_mul_of_pos_right ?_ hz_pos
        rw [div_lt_iff₀ hσ_pos]; rw [div_lt_iff₀ hc₁] at hσ_c; linarith
      linarith
  have hz_top : Tendsto (fun σ : ℝ ↦ mutilde σ / (Real.sqrt 2 * σ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_id.const_mul_atTop (r := c₁ / Real.sqrt 2) (by positivity))
    filter_upwards [hlow, eventually_gt_atTop (0 : ℝ)] with σ hle hσ_pos
    rw [show c₁ / Real.sqrt 2 * id σ = c₁ * (σ / Real.sqrt 2) by simp only [id_eq]; ring]
    exact (mul_le_mul_of_nonneg_right hle (div_nonneg hσ_pos.le (Real.sqrt_nonneg 2))).trans_eq
      (by field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne'])
  have herfc_lim := TauCeti.Real.tendsto_erfc_atTop.comp hz_top
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub herfc_lim).div
    ((tendsto_const_nhds (x := (2 : ℝ))).sub herfc_lim) (by norm_num : (2 : ℝ) - 0 ≠ 0)
  rw [sub_zero, sub_zero] at hlim
  exact hlim.congr' (hformula.mono fun _ h ↦ h.symm)
end Papers.arxiv_2403_12091
