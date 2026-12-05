module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Ilyoskhuja Sulaymonov,
   "Determining the order of time and spatial fractional derivatives", arXiv:2404.10403v1,
   https://arxiv.org/abs/2404.10403v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10403.Defs
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hankel Contour Decomposition and Monotonicity of $E_\rho(-\lambda^\sigma t^\rho)$

Formalization of Section 3 of Ravshan Ashurov and Ilyoskhuja Sulaymonov,
*Determining the order of time and spatial fractional derivatives* (`arXiv:2404.10403v1`):
the decay bound for $E_\rho(-t)$, the Hankel contour decomposition
$E_\rho(-\lambda^\sigma t^\rho) = p(\rho, \sigma, t) + q(\rho, \sigma, t)$, derivative
estimates with respect to $\rho$ along the Hankel rays and circular arc, strict monotonicity of
$\rho \mapsto E_\rho(-\lambda^\sigma t^\rho)$ on $[\rho_0, 1]$ for sufficiently large $t$, and
the derivative bound for $q(\rho, \sigma, t)$ with respect to $\sigma$.

## Main results

- `Papers.arxiv_2404_10403.mittagLefflerOne_neg_decay_bound`: global decay estimate
  $|E_\rho(-t)| \le C / (1 + t)$ for $t > 0$ (Eq. (3.1)).
- `Papers.arxiv_2404_10403.mittagLefflerOne_neg_eq_principal_add_remainder`: Hankel contour
  decomposition $E_\rho(-\lambda^\sigma t^\rho) = p(\rho, \sigma, t) + \mathrm{Re}\,
  q(\rho, \sigma, t)$ with $\mathrm{Im}\, q(\rho, \sigma, t) = 0$ (Eq. (3.5)).
- `Papers.arxiv_2404_10403.norm_deriv_hankelRayPlus_le`,
  `Papers.arxiv_2404_10403.norm_deriv_hankelRayMinus_le`: $\rho$-derivative bounds for the
  Hankel ray integrals $f_\pm(\rho)$ (Lemma 3.1).
- `Papers.arxiv_2404_10403.norm_deriv_hankelArc_le`,
  `Papers.arxiv_2404_10403.norm_deriv_hankelArc_le_of_two_le`: $\rho$-derivative bounds for
  the circular arc integral $g(\rho)$ (Lemma 3.2).
- `Papers.arxiv_2404_10403.deriv_mlPrincipalPart_le`,
  `Papers.arxiv_2404_10403.norm_deriv_mlRemainderPart_le`,
  `Papers.arxiv_2404_10403.deriv_mittagLefflerOne_rho_neg_of_threshold`,
  `Papers.arxiv_2404_10403.exists_threshold_strictAntiOn_mittagLefflerOne`: positivity and
  strict monotonicity of $\rho \mapsto E_\rho(-\lambda^\sigma t^\rho)$ on $[\rho_0, 1]$ for
  $t \ge T_0$ (Lemma 3.3).
- `Papers.arxiv_2404_10403.norm_deriv_sigma_mlRemainderPart_lt`: $\sigma$-derivative estimate
  for $q(\rho, \sigma, t)$ (Lemma 3.4).
-/

@[expose] public section

open scoped Real Topology Interval
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

section DecayAndDecomposition

/-- Hankel contour ray half-angle $\frac{3\pi}{4}$. -/
noncomputable def hankelAngle : ℝ := 3 * Real.pi / 4

/-- Unfolding lemma for `hankelAngle`. -/
lemma hankelAngle_def : hankelAngle = 3 * Real.pi / 4 := rfl

/-- Positivity of `hankelAngle`. -/
lemma hankelAngle_pos : 0 < hankelAngle := by
  dsimp only [hankelAngle]; linarith [Real.pi_pos]

private lemma pi_div_two_lt_hankelAngle : Real.pi / 2 < hankelAngle := by
  dsimp only [hankelAngle]; linarith [Real.pi_pos]

/-- Upper bound `hankelAngle < π`. -/
lemma hankelAngle_lt_pi : hankelAngle < Real.pi := by
  dsimp only [hankelAngle]; linarith [Real.pi_pos]

private lemma hankelAngle_mul_lt_pi {ρ : ℝ} (hρ1 : ρ < 1) :
    hankelAngle * ρ < Real.pi := by
  dsimp only [hankelAngle]; nlinarith [Real.pi_pos]

/-- Decay estimate $|E_\rho(-t)| \le C / (1 + t)$ for $t > 0$ and $\rho \in (0, 1)$
(Eq. (3.1), `main.tex:304`). -/
theorem mittagLefflerOne_neg_decay_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → |Real.mittagLefflerOne ρ (-t)| ≤ C / (1 + t) := by
  obtain ⟨C, hC, hbound⟩ :=
    Real.exists_abs_mittagLeffler_neg_le_div_one_add hρ0 (by linarith : ρ < 2) 1
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rw [Real.mittagLefflerOne_def]
  exact hbound t ht.le

private lemma cos_hankelAngle_eq : Real.cos hankelAngle = -(1 / Real.sqrt 2) := by
  dsimp only [hankelAngle]
  rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_four]
  congr 1
  field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
  exact Real.sq_sqrt zero_le_two

private lemma cos_hankelAngle_ge {θ : ℝ} (hθ : |θ| ≤ hankelAngle) :
    -(1 / Real.sqrt 2) ≤ Real.cos θ := by
  rw [← cos_hankelAngle_eq, ← Real.cos_abs θ]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hankelAngle_lt_pi.le hθ

private lemma normSq_polar_add_ofReal_ge {s X θ : ℝ} (hs : 0 ≤ s) (hX : 0 ≤ X)
    (hθ : |θ| ≤ hankelAngle) :
    s ^ 2 - Real.sqrt 2 * s * X + X ^ 2 ≤
      ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)‖ ^ 2 := by
  have hre : ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)).re =
      s * Real.cos θ + X := by
    rw [Complex.add_re, Complex.ofReal_re, mul_comm Complex.I, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have him : ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)).im =
      s * Real.sin θ := by
    rw [Complex.add_im, Complex.ofReal_im, mul_comm Complex.I, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hpyth : (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2 = s ^ 2 := by
    calc (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2
        = s ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = s ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hcos := cos_hankelAngle_ge hθ
  have hsq_id : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
    exact (Real.sq_sqrt zero_le_two).symm
  have hmul := mul_le_mul_of_nonneg_left hcos (mul_nonneg zero_le_two (mul_nonneg hs hX))
  have hcos_term : -(Real.sqrt 2 * (s * X)) ≤ 2 * (s * X) * Real.cos θ := by
    calc -(Real.sqrt 2 * (s * X)) = -(2 * (1 / Real.sqrt 2) * (s * X)) := by rw [hsq_id]
      _ = 2 * (s * X) * -(1 / Real.sqrt 2) := by ring
      _ ≤ 2 * (s * X) * Real.cos θ := hmul
  have hexp : (s * Real.cos θ + X) * (s * Real.cos θ + X) + s * Real.sin θ * (s * Real.sin θ) =
      ((s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2) + 2 * (s * X) * Real.cos θ + X ^ 2 := by
    ring
  rw [hexp, hpyth]
  linarith

/-- Sectorial lower bound $X / \sqrt{2} \le \|s e^{i\theta} + X\|$ for $|\theta| \le 3\pi/4$. -/
lemma div_sqrt_two_le_norm_polar_add_ofReal {s X θ : ℝ} (hs : 0 ≤ s) (hX : 0 < X)
    (hθ : |θ| ≤ hankelAngle) :
    X / Real.sqrt 2 ≤ ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)‖ := by
  have h1 := normSq_polar_add_ofReal_ge hs hX.le hθ
  have h2 : (X / Real.sqrt 2) ^ 2 ≤ s ^ 2 - Real.sqrt 2 * s * X + X ^ 2 := by
    have hdiff : s ^ 2 - Real.sqrt 2 * s * X + X ^ 2 - (X / Real.sqrt 2) ^ 2 =
        (s - X / Real.sqrt 2) ^ 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
      nlinarith [Real.sq_sqrt zero_le_two]
    linarith [sq_nonneg (s - X / Real.sqrt 2)]
  have hsq_le : (X / Real.sqrt 2) ^ 2 ≤
      ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)‖ ^ 2 := h2.trans h1
  nlinarith [norm_nonneg ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)),
    div_nonneg hX.le (Real.sqrt_nonneg 2)]

/-- Positivity of the geometric sector constant $\sqrt{1 - 1 / \sqrt{2}}$. -/
lemma ray_sector_c1_pos :
    0 < Real.sqrt (1 - 1 / Real.sqrt 2) := by
  refine Real.sqrt_pos.mpr (sub_pos.mpr ?_)
  rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt 2 := Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- Sectorial lower bound $\sqrt{1 - 1 / \sqrt{2}} s \le \|s e^{i\theta} + X\|$. -/
lemma c1_mul_le_norm_polar_add_ofReal {s X θ : ℝ} (hs : 0 ≤ s) (hX : 0 ≤ X)
    (hθ : |θ| ≤ hankelAngle) :
    Real.sqrt (1 - 1 / Real.sqrt 2) * s ≤
      ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)‖ := by
  have h1 := normSq_polar_add_ofReal_ge hs hX hθ
  have h2 : (Real.sqrt (1 - 1 / Real.sqrt 2) * s) ^ 2 ≤
      s ^ 2 - Real.sqrt 2 * s * X + X ^ 2 := by
    have hsub : 0 ≤ 1 - 1 / Real.sqrt 2 := le_of_lt (Real.sqrt_pos.mp ray_sector_c1_pos)
    have hdiff : s ^ 2 - Real.sqrt 2 * s * X + X ^ 2 - s ^ 2 / 2 =
        (X - s / Real.sqrt 2) ^ 2 := by
      field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
      nlinarith [Real.sq_sqrt zero_le_two]
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr zero_lt_two) hsqrt2_le2
    have hcoef_le : (1 - 1 / Real.sqrt 2) * s ^ 2 ≤ s ^ 2 / 2 := by nlinarith [sq_nonneg s]
    rw [mul_pow, Real.sq_sqrt hsub]
    linarith [sq_nonneg (X - s / Real.sqrt 2)]
  have hsq_le : (Real.sqrt (1 - 1 / Real.sqrt 2) * s) ^ 2 ≤
      ‖(s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)‖ ^ 2 := h2.trans h1
  nlinarith [norm_nonneg ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)),
    mul_nonneg (le_of_lt ray_sector_c1_pos) hs]

/-- Unit-circle sectorial lower bound $1 / \sqrt{2} \le \|e^{i\theta} + X\|$. -/
lemma inv_sqrt_two_le_norm_exp_add_ofReal {X θ : ℝ} (hX : 0 ≤ X)
    (hθ : |θ| ≤ hankelAngle) :
    1 / Real.sqrt 2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)‖ := by
  have h := normSq_polar_add_ofReal_ge zero_le_one hX hθ
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h
  have hdiff : 1 - Real.sqrt 2 * X + X ^ 2 - (1 / Real.sqrt 2) ^ 2 =
      (X - 1 / Real.sqrt 2) ^ 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
    nlinarith [Real.sq_sqrt zero_le_two]
  have hsq_le : (1 / Real.sqrt 2) ^ 2 ≤
      ‖Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)‖ ^ 2 := by
    linarith [sq_nonneg (X - 1 / Real.sqrt 2)]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ)),
    div_nonneg zero_le_one (Real.sqrt_nonneg 2)]

/-- Nonvanishing of $s e^{i\theta} + X$ in the sector $|\theta| \le 3\pi/4$ for $X > 0$. -/
lemma polar_add_ofReal_ne_zero {s X θ : ℝ} (hs : 0 ≤ s) (hX : 0 < X)
    (hθ : |θ| ≤ hankelAngle) :
    (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (X : ℂ) ≠ 0 := by
  intro hzero
  have hle := div_sqrt_two_le_norm_polar_add_ofReal hs hX hθ
  rw [hzero, norm_zero] at hle
  linarith [div_pos hX (Real.sqrt_pos.mpr zero_lt_two)]

private lemma cpow_inv_of_polar {s ρ θ : ℝ} (hs : 0 < s) (hρ : ρ ≠ 0)
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ ((1 / ρ : ℝ) : ℂ) =
      Complex.exp (((Real.log s / ρ : ℝ) : ℂ) + Complex.I * ((θ / ρ : ℝ) : ℂ)) := by
  have hpolar : (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp ((Real.log s : ℂ) + Complex.I * (θ : ℂ)) := by
    rw [Complex.exp_add, Complex.ofReal_log hs.le,
      Complex.exp_log (Complex.ofReal_ne_zero.mpr hs.ne')]
  have hne : (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hne, hpolar, Complex.log_exp]
  · congr 1
    push_cast
    field_simp [hρ]
  · simp [hθ1]
  · simp [hθ2]

private lemma cpow_inv_of_unit_polar {ρ θ : ℝ} (hρ : ρ ≠ 0)
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) :
    (Complex.exp (Complex.I * (θ : ℂ))) ^ ((1 / ρ : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((θ / ρ : ℝ) : ℂ)) := by
  simpa using cpow_inv_of_polar zero_lt_one hρ hθ1 hθ2

private lemma integrableOn_hankel_logPolar_exp (c : ℂ) {θ : ℝ} (hθ : |θ| = hankelAngle) :
    IntegrableOn
      (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
        c * ((u : ℂ) + (θ : ℂ) * Complex.I)))
      (Set.Ioi 0) := by
  have hcos : Real.cos θ = -(1 / Real.sqrt 2) := by
    rw [← Real.cos_abs θ, hθ, cos_hankelAngle_eq]
  have hdecay : Tendsto
      (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
        c * ((u : ℂ) + (θ : ℂ) * Complex.I)) * Real.exp u)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : ∀ u : ℝ,
        ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
          c * ((u : ℂ) + (θ : ℂ) * Complex.I)) * Real.exp u‖ =
        Real.exp (Real.exp u * (Real.cos θ + (c.re + 1) * (u / Real.exp u)) - c.im * θ) := by
      intro u
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg u),
        ← Real.exp_add]
      congr 1
      have hw_re : ((u : ℂ) + (θ : ℂ) * Complex.I).re = u := by simp
      have hw_im : ((u : ℂ) + (θ : ℂ) * Complex.I).im = θ := by simp
      rw [Complex.add_re, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.mul_re, hw_re, hw_im]
      have hexp_ne : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      field_simp [hexp_ne]
      ring
    simp_rw [hnorm_eq]
    have hlim_ratio : Tendsto (fun u : ℝ ↦ Real.cos θ + (c.re + 1) * (u / Real.exp u))
        atTop (𝓝 (Real.cos θ)) := by
      have h0 : Tendsto (fun u : ℝ ↦ (c.re + 1) * (u / Real.exp u)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := c.re + 1)).mul
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by
            simp [Real.exp_neg, div_eq_mul_inv])
      simpa using tendsto_const_nhds.add h0
    have hcos_neg : Real.cos θ < 0 := by
      rw [hcos]; exact neg_lt_zero.mpr (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two))
    have hprod : Tendsto
        (fun u : ℝ ↦ Real.exp u * (Real.cos θ + (c.re + 1) * (u / Real.exp u)))
        atTop atBot :=
      Tendsto.atTop_mul_neg hcos_neg Real.tendsto_exp_atTop hlim_ratio
    have hsub : Tendsto
        (fun u : ℝ ↦ Real.exp u * (Real.cos θ + (c.re + 1) * (u / Real.exp u)) - c.im * θ)
        atTop atBot :=
      Tendsto.atBot_add hprod (tendsto_const_nhds (x := -(c.im * θ)))
    exact Real.tendsto_exp_atBot.comp hsub
  obtain ⟨U, hU⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hdecay 1 zero_lt_one)
  let M : ℝ := max U 1
  rw [(Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ M)).symm]
  refine IntegrableOn.union
    ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  have hexp0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0) (by norm_num)
      zero_lt_one zero_lt_one).congr_fun (fun u _ ↦ by simp) measurableSet_Ioi
  refine (hexp0.mono_set (Set.Ioi_subset_Ioi (by positivity))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : M < u)
  have h1 := le_of_lt (by simpa [dist_zero_right] using hU u ((le_max_left U 1).trans hu.le))
  rw [Real.exp_neg, inv_eq_one_div]
  exact (le_div_iff₀ (Real.exp_pos u)).mpr h1

private lemma integrableOn_hankel_logPolar_ml (c : ℂ) {ρ X θ : ℝ}
    (hX : 0 < X) (hρθ : |ρ * θ| ≤ hankelAngle) (hθ : |θ| = hankelAngle) :
    IntegrableOn
      (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
        c * ((u : ℂ) + (θ : ℂ) * Complex.I)) /
        (Complex.exp ((ρ : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) + (X : ℂ)))
      (Set.Ioi 0) := by
  refine ((integrableOn_hankel_logPolar_exp c hθ).norm.const_mul (Real.sqrt 2 / X)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_div,
    (show Complex.exp ((ρ : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      ((Real.exp (ρ * u) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ρ * θ : ℝ) : ℂ)) by
      rw [show (ρ : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I) =
        ((ρ * u : ℝ) : ℂ) + Complex.I * ((ρ * θ : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp])]
  have hden := div_sqrt_two_le_norm_polar_add_ofReal (Real.exp_nonneg (ρ * u)) hX hρθ
  calc ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
          c * ((u : ℂ) + (θ : ℂ) * Complex.I))‖ /
        ‖((Real.exp (ρ * u) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ρ * θ : ℝ) : ℂ)) + (X : ℂ)‖
      ≤ ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
          c * ((u : ℂ) + (θ : ℂ) * Complex.I))‖ / (X / Real.sqrt 2) := by gcongr
    _ = Real.sqrt 2 / X * ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
          c * ((u : ℂ) + (θ : ℂ) * Complex.I))‖ := by
        field_simp [hX.ne', Real.sqrt_ne_zero'.mpr zero_lt_two]

/-- Hankel contour decomposition
$E_\rho(-\lambda^\sigma t^\rho) = p(\rho, \sigma, t) + \mathrm{Re}\, q(\rho, \sigma, t)$
with $\mathrm{Im}\, q(\rho, \sigma, t) = 0$ (Eq. (3.5), `main.tex:378-387`). -/
theorem mittagLefflerOne_neg_eq_principal_add_remainder {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.mittagLefflerOne ρ (-lam ^ σ * t ^ ρ) =
      mlPrincipalPart lam σ t ρ + (mlRemainderPart lam σ t ρ).re ∧
      (mlRemainderPart lam σ t ρ).im = 0 := by
  let φ : ℝ := hankelAngle
  let β : ℝ := hankelAngle * ρ
  let X : ℝ := lam ^ σ * t ^ ρ
  have hX : 0 < X := mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht ρ)
  have hφ1 : Real.pi / 2 < φ := pi_div_two_lt_hankelAngle
  have hφ2 : φ < Real.pi := hankelAngle_lt_pi
  have hρφ : ρ * φ < Real.pi := by have := hankelAngle_mul_lt_pi hρ1; dsimp only [φ]; linarith
  have hβ_pos : 0 < β := mul_pos hankelAngle_pos hρ0
  have hz_arg : ρ * φ < |((-X : ℝ) : ℂ).arg| := by
    rw [Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hX), abs_of_pos Real.pi_pos]; exact hρφ
  have hml := Complex.mittagLeffler_eq_hankelLogPolarIntegral hρ0 hφ1 hφ2 hρφ 1 (Or.inr hz_arg)
  have hgam := Complex.inv_Gamma_eq_hankelLogPolarIntegral 0 hφ1 hφ2 ((1 - ρ : ℝ) : ℂ)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hX_ne : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hΓ_ne : Real.Gamma (1 - ρ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hray_subst : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ),
          (Complex.exp (Complex.exp ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I) +
              (1 + (ρ : ℂ) - 1) * ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I)) /
            (Complex.exp ((ρ : ℂ) * ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)) -
          Complex.exp (Complex.exp ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I) +
              (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I)) / (X : ℂ)) =
      -(Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)) *
        ∫ s in Set.Ioi (1 : ℝ),
          hankelKernel lam σ t ((s : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ρ) := by
    intro ε hε
    have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
    have hεβ_abs : |ε * β| ≤ hankelAngle := by
      rw [abs_mul, hε_abs, one_mul, abs_of_pos hβ_pos]; dsimp only [β]; nlinarith [hankelAngle_pos]
    have hεβ_gt : -Real.pi < ε * β := by have := abs_le.mp hεβ_abs; linarith [hankelAngle_lt_pi]
    have hεβ_le : ε * β ≤ Real.pi := by have := abs_le.mp hεβ_abs; linarith [hankelAngle_lt_pi]
    have hstep : ∀ u : ℝ,
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (Complex.exp (Complex.exp ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I) +
              (1 + (ρ : ℂ) - 1) * ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I)) /
            (Complex.exp ((ρ : ℂ) * ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)) -
          Complex.exp (Complex.exp ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I) +
              (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I)) / (X : ℂ)) =
        (ρ * Real.exp (ρ * u)) •
          (-(Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)) *
            hankelKernel lam σ t
              (((Real.exp (ρ * u) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ρ)) := by
      intro u
      let s : ℝ := Real.exp (ρ * u)
      have hs : 0 < s := Real.exp_pos _
      have hw : (u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I =
          ((Real.log s / ρ : ℝ) : ℂ) + Complex.I * ((ε * β / ρ : ℝ) : ℂ) := by
        rw [Real.log_exp (ρ * u)]; dsimp only [β, φ]; push_cast; field_simp [hρ0.ne']
      have hρw : (ρ : ℂ) * ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I) =
          ((ρ * u : ℝ) : ℂ) + Complex.I * ((ε * β : ℝ) : ℂ) := by
        dsimp only [β, φ]; push_cast; ring
      have hcpow : (((Real.exp (ρ * u) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ^
          ((1 / ρ : ℝ) : ℂ) = Complex.exp ((u : ℂ) + (ε : ℂ) * (φ : ℂ) * Complex.I) := by
        change ((s : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ^ ((1 / ρ : ℝ) : ℂ) = _
        rw [cpow_inv_of_polar hs hρ0.ne' hεβ_gt hεβ_le, ← hw]
      have hden := polar_add_ofReal_ne_zero hs.le hX hεβ_abs
      rw [show (1 + (ρ : ℂ) - 1 : ℂ) = (ρ : ℂ) by ring,
        show (1 - ((1 - ρ : ℝ) : ℂ) : ℂ) = (ρ : ℂ) by push_cast; ring,
        Complex.ofReal_neg, sub_neg_eq_add, Complex.real_smul, hankelKernel_def, hcpow,
        Complex.exp_add, hρw, Complex.exp_add, ← Complex.ofReal_exp]
      have hlamt : ((lam ^ σ : ℝ) : ℂ) * ((t ^ ρ : ℝ) : ℂ) = (X : ℂ) := by
        dsimp only [X]; push_cast; ring
      dsimp only [s] at hden
      push_cast at hden ⊢
      have hcexp_u :
          Complex.exp ((ρ : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * ((ε : ℂ) * (β : ℂ))) =
          Complex.exp ((ρ : ℂ) * (u : ℂ) + Complex.I * ((ε : ℂ) * (β : ℂ))) :=
        (Complex.exp_add _ _).symm
      rw [hcexp_u] at hden ⊢
      have hden' : ((lam ^ σ : ℝ) : ℂ) * ((t ^ ρ : ℝ) : ℂ) +
          Complex.exp ((ρ : ℂ) * (u : ℂ) + Complex.I * ((ε : ℂ) * (β : ℂ))) ≠ 0 := by
        rw [add_comm]; simpa [hlamt] using hden
      have hden'' : (X : ℂ) +
          Complex.exp ((ρ : ℂ) * (u : ℂ) + Complex.I * ((ε : ℂ) * (β : ℂ))) ≠ 0 := by
        rwa [← hlamt]
      have hlam_ne' : ((lam ^ σ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam σ).ne'
      have ht_ne' : ((t ^ ρ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ρ).ne'
      rw [← hlamt]
      field_simp [h2pi, hlam_ne', ht_ne', hρ_ne]
      have hcexp_u' :
          Complex.exp ((ρ : ℂ) * (u : ℂ)) * Complex.exp (Complex.I * ((ε : ℂ) * (β : ℂ))) =
          Complex.exp ((ρ : ℂ) * (u : ℂ) + Complex.I * (ε : ℂ) * (β : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hden''' : Complex.exp ((ρ : ℂ) * (u : ℂ) + Complex.I * (ε : ℂ) * (β : ℂ)) +
          ((lam ^ σ : ℝ) : ℂ) * ((t ^ ρ : ℝ) : ℂ) ≠ 0 := by
        rw [mul_assoc (Complex.I : ℂ), hlamt]; exact hden
      rw [div_sub_one hden''', sub_add_cancel_right, neg_div, ← hcexp_u']
      simp only [mul_assoc]
    have hcomp := MeasureTheory.integral_comp_exp_Ioi
      (fun y : ℝ ↦ (ρ * y ^ (ρ - 1)) •
        (-(Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)) *
          hankelKernel lam σ t
            (((y ^ ρ : ℝ) : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ρ))) 0
    have hrpow := MeasureTheory.integral_comp_rpow_Ioi_of_pos'
      (g := fun s : ℝ ↦ -(Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)) *
        hankelKernel lam σ t ((s : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ρ))
      hρ0 zero_le_one
    simp only [Real.exp_zero, Real.one_rpow] at hcomp hrpow
    rw [← integral_const_mul]
    calc ∫ u in Set.Ioi (0 : ℝ), (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * _
        = ∫ u in Set.Ioi (0 : ℝ), (ρ * Real.exp (ρ * u)) •
            (-(Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)) *
              hankelKernel lam σ t
                (((Real.exp (ρ * u) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ρ)) :=
          setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hstep u
      _ = ∫ u in Set.Ioi (0 : ℝ), Real.exp u •
            ((ρ * (Real.exp u) ^ (ρ - 1)) •
              (-(Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)) *
                hankelKernel lam σ t
                  ((((Real.exp u) ^ ρ : ℝ) : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)))
                  ρ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          have hexp_rpow : (Real.exp u) ^ ρ = Real.exp (ρ * u) := by rw [← Real.exp_mul]; ring_nf
          have hexp_rpow' : (Real.exp u) ^ (ρ - 1) = Real.exp ((ρ - 1) * u) := by
            rw [← Real.exp_mul]; ring_nf
          rw [hexp_rpow, hexp_rpow', Complex.real_smul, Complex.real_smul, Complex.real_smul,
            ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul]
          congr 1; apply congrArg Complex.ofReal
          rw [← mul_left_comm, ← Real.exp_add]
          congr 2; ring
      _ = -(Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ)) *
            ∫ s in Set.Ioi (1 : ℝ),
              hankelKernel lam σ t ((s : ℂ) * Complex.exp (Complex.I * ((ε * β : ℝ) : ℂ))) ρ) := by
          rw [hcomp, hrpow, integral_neg, integral_const_mul]
  have harc_subst :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I * ∫ θ in -φ..φ,
        (Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
          (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)) -
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) / (X : ℂ))) =
      -hankelArc lam σ t ρ := by
    have hstep : ∀ s ∈ Set.uIcc (-1 : ℝ) (1 : ℝ),
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I * (φ *
          (Complex.exp (Complex.exp ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I) +
              (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I)) /
            (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)) -
          Complex.exp (Complex.exp ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I) +
              (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I)) / (X : ℂ)))) =
        -(Complex.I * (β : ℂ) *
          (hankelKernel lam σ t (Complex.exp (Complex.I * (β : ℂ) * (s : ℂ))) ρ *
            Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)))) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      have hβs_abs : |β * s| ≤ hankelAngle := by
        rw [abs_mul, abs_of_pos hβ_pos]; have := abs_le.mpr hs; dsimp only [β]
        nlinarith [hankelAngle_pos, abs_nonneg s]
      have hβs_gt : -Real.pi < β * s := by have := abs_le.mp hβs_abs; linarith [hankelAngle_lt_pi]
      have hβs_le : β * s ≤ Real.pi := by have := abs_le.mp hβs_abs; linarith [hankelAngle_lt_pi]
      have hρw : (ρ : ℂ) * ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I) =
          Complex.I * (β : ℂ) * (s : ℂ) := by dsimp only [β, φ]; push_cast; ring
      have hw : (0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I =
          Complex.I * ((β * s / ρ : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero, zero_add]; dsimp only [β, φ]; push_cast; field_simp [hρ0.ne']
      have hcpow : (Complex.exp (Complex.I * (β : ℂ) * (s : ℂ))) ^ ((1 / ρ : ℝ) : ℂ) =
          Complex.exp ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I) := by
        rw [show Complex.I * (β : ℂ) * (s : ℂ) = Complex.I * ((β * s : ℝ) : ℂ) by push_cast; ring,
          cpow_inv_of_unit_polar hρ0.ne' hβs_gt hβs_le, ← hw]
      have hden : Complex.exp (Complex.I * (β : ℂ) * (s : ℂ)) + (X : ℂ) ≠ 0 := by
        rw [show Complex.I * (β : ℂ) * (s : ℂ) = Complex.I * ((β * s : ℝ) : ℂ) by push_cast; ring]
        simpa using polar_add_ofReal_ne_zero zero_le_one hX hβs_abs
      rw [show (1 + (ρ : ℂ) - 1 : ℂ) = (ρ : ℂ) by ring,
        show (1 - ((1 - ρ : ℝ) : ℂ) : ℂ) = (ρ : ℂ) by push_cast; ring,
        Complex.ofReal_neg, sub_neg_eq_add, hρw, hankelKernel_def, hcpow, Complex.exp_add]
      dsimp only [X, β, φ] at hX_ne hden ⊢
      push_cast at hX_ne hden ⊢
      have hcexp_eq : Complex.exp (Complex.I * ((hankelAngle : ℂ) * (ρ : ℂ)) * (s : ℂ)) =
          Complex.exp ((hankelAngle : ℂ) * Complex.I * (s : ℂ) * (ρ : ℂ)) := by
        congr 1; ring
      rw [hcexp_eq] at hden ⊢
      have hD : Complex.exp (Complex.I * (hankelAngle : ℂ) * (s : ℂ) * (ρ : ℂ)) +
          ((lam ^ σ : ℝ) : ℂ) * ((t ^ ρ : ℝ) : ℂ) ≠ 0 := by
        rw [show Complex.I * (hankelAngle : ℂ) = (hankelAngle : ℂ) * Complex.I by ring]; exact hden
      have hlam_ne' : ((lam ^ σ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam σ).ne'
      have ht_ne' : ((t ^ ρ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ρ).ne'
      field_simp [h2pi, hlam_ne', ht_ne', hρ_ne]
      apply mul_right_cancel₀ hD
      ring
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
          (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)) -
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) / (X : ℂ))
      (show φ ≠ 0 by exact hankelAngle_pos.ne') (a := -1) (b := 1)
    simp only [mul_neg, mul_one, Complex.real_smul] at hcomp
    have hφ_ne : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hankelAngle_pos.ne'
    have hcomp' : ∫ θ in -φ..φ,
        (Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
          (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)) -
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) / (X : ℂ)) =
        (φ : ℂ) * ∫ s in (-1 : ℝ)..(1 : ℝ),
          (Complex.exp (Complex.exp ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I) +
              (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I)) /
            (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)) -
          Complex.exp (Complex.exp ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I) +
              (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + ((φ * s : ℝ) : ℂ) * Complex.I)) / (X : ℂ)) := by
      rw [hcomp, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hφ_ne, one_mul]
    rw [hcomp', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      hankelArc_def, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr hstep
  have hcomplex : ((Real.mittagLefflerOne ρ (-lam ^ σ * t ^ ρ) : ℝ) : ℂ) =
      ((mlPrincipalPart lam σ t ρ : ℝ) : ℂ) + mlRemainderPart lam σ t ρ := by
    rw [show -lam ^ σ * t ^ ρ = -X by dsimp only [X]; ring,
      Real.mittagLefflerOne_def, Complex.ofReal_mittagLeffler, Complex.ofReal_one,
      hml, Complex.ofReal_neg]
    have hp_eq : ((mlPrincipalPart lam σ t ρ : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          Complex.hankelLogPolarIntegral 0 φ
            (fun w ↦ Complex.exp (Complex.exp w + (1 - ((1 - ρ : ℝ) : ℂ)) * w) / (X : ℂ)) := by
      rw [mlPrincipalPart_def]
      have hdiv : ((1 / (Real.Gamma (1 - ρ) * lam ^ σ * t ^ ρ) : ℝ) : ℂ) =
          ((Complex.Gamma ((1 - ρ : ℝ) : ℂ))⁻¹) / (X : ℂ) := by
        rw [Complex.Gamma_ofReal (1 - ρ)]; dsimp only [X]; push_cast; field_simp [hΓ_ne, hX_ne]
      rw [hdiv, hgam, Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def]
      simp only [integral_div, intervalIntegral.integral_div]
      ring
    have hint_pos_ml : IntegrableOn
        (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
            (1 + (ρ : ℂ) - 1) * ((u : ℂ) + (φ : ℂ) * Complex.I)) /
          (Complex.exp ((ρ : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)))
        (Set.Ioi 0) := by
      simpa [Complex.ofReal_neg, sub_neg_eq_add] using
        integrableOn_hankel_logPolar_ml (1 + (ρ : ℂ) - 1) hX
          (by rw [abs_mul, abs_of_pos hρ0, abs_of_pos hankelAngle_pos]; nlinarith [hankelAngle_pos])
          (abs_of_pos hankelAngle_pos)
    have hint_neg_ml : IntegrableOn
        (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
            (1 + (ρ : ℂ) - 1) * ((u : ℂ) - (φ : ℂ) * Complex.I)) /
          (Complex.exp ((ρ : ℂ) * ((u : ℂ) - (φ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)))
        (Set.Ioi 0) := by
      have h := integrableOn_hankel_logPolar_ml (1 + (ρ : ℂ) - 1) hX (θ := -φ)
        (by
          rw [mul_neg, abs_neg, abs_mul, abs_of_pos hρ0, abs_of_pos hankelAngle_pos]
          nlinarith [hankelAngle_pos])
        (by rw [abs_neg, abs_of_pos hankelAngle_pos])
      simpa [Complex.ofReal_neg, sub_neg_eq_add, sub_eq_add_neg, neg_mul] using h
    have hint_pos_gam : IntegrableOn
        (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
            (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) + (φ : ℂ) * Complex.I)) / (X : ℂ))
        (Set.Ioi 0) :=
      (integrableOn_hankel_logPolar_exp (1 - ((1 - ρ : ℝ) : ℂ))
        (abs_of_pos hankelAngle_pos)).div_const (X : ℂ)
    have hint_neg_gam : IntegrableOn
        (fun u : ℝ ↦ Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
            (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) - (φ : ℂ) * Complex.I)) / (X : ℂ))
        (Set.Ioi 0) := by
      have h := (integrableOn_hankel_logPolar_exp (1 - ((1 - ρ : ℝ) : ℂ)) (θ := -φ)
        (by rw [abs_neg, abs_of_pos hankelAngle_pos])).div_const (X : ℂ)
      refine IntegrableOn.congr_fun h (fun u _ ↦ ?_) measurableSet_Ioi
      push_cast; ring_nf
    have hint_arc_ml : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
          (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)))
        volume (-φ) φ := by
      refine ContinuousOn.intervalIntegrable fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hankelAngle_pos])] at hθ
      have hden : Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ) ≠ 0 := by
        rw [show Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ) =
            (1 : ℂ) * Complex.exp (Complex.I * ((ρ * θ : ℝ) : ℂ)) + (X : ℂ) by
          rw [one_mul, Complex.ofReal_neg, sub_neg_eq_add]; congr 2; push_cast; ring]
        refine polar_add_ofReal_ne_zero zero_le_one hX ?_
        rw [abs_mul, abs_of_pos hρ0]; have := abs_le.mpr hθ; dsimp only [φ] at *
        nlinarith [hankelAngle_pos, abs_nonneg θ]
      exact ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
          (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I))).continuousAt.div
        (by fun_prop : Continuous fun θ : ℝ ↦
          Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - ((-X : ℝ) : ℂ)).continuousAt
        hden).continuousWithinAt
    have hint_arc_gam : IntervalIntegrable
        (fun θ : ℝ ↦ Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
            (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) / (X : ℂ))
        volume (-φ) φ :=
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
          (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) / (X : ℂ)).intervalIntegrable
        _ _
    have hplus := hray_subst 1 (Or.inl rfl)
    have hminus := hray_subst (-1) (Or.inr rfl)
    have hsub1 := integral_sub hint_pos_ml hint_pos_gam
    have hsub2 := integral_sub hint_neg_ml hint_neg_gam
    have hsub3 := intervalIntegral.integral_sub hint_arc_ml hint_arc_gam
    rw [hp_eq, Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def,
      mlRemainderPart_def, hankelRayPlus_def, hankelRayMinus_def]
    calc (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (((∫ u in Set.Ioi (0 : ℝ), Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
                (1 + (ρ : ℂ) - 1) * ((u : ℂ) + (φ : ℂ) * Complex.I)) /
              (Complex.exp ((ρ : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I)) - -(X : ℂ))) -
              ∫ u in Set.Ioi (0 : ℝ), Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
                (1 + (ρ : ℂ) - 1) * ((u : ℂ) - (φ : ℂ) * Complex.I)) /
              (Complex.exp ((ρ : ℂ) * ((u : ℂ) - (φ : ℂ) * Complex.I)) - -(X : ℂ))) +
              Complex.I * ∫ θ in -φ..φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
                (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
              (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - -(X : ℂ)))
        = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (((∫ u in Set.Ioi (0 : ℝ), Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
                (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) + (φ : ℂ) * Complex.I)) / (X : ℂ)) -
              ∫ u in Set.Ioi (0 : ℝ), Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
                (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) - (φ : ℂ) * Complex.I)) / (X : ℂ)) +
              Complex.I * ∫ θ in -φ..φ, Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
                (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) / (X : ℂ)) +
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ u in Set.Ioi (0 : ℝ),
                Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
                  (1 + (ρ : ℂ) - 1) * ((u : ℂ) + (φ : ℂ) * Complex.I)) /
                (Complex.exp ((ρ : ℂ) * ((u : ℂ) + (φ : ℂ) * Complex.I)) - -(X : ℂ)) -
                Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
                  (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) + (φ : ℂ) * Complex.I)) / (X : ℂ)) -
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
              (∫ u in Set.Ioi (0 : ℝ),
                Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
                  (1 + (ρ : ℂ) - 1) * ((u : ℂ) - (φ : ℂ) * Complex.I)) /
                (Complex.exp ((ρ : ℂ) * ((u : ℂ) - (φ : ℂ) * Complex.I)) - -(X : ℂ)) -
                Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
                  (1 - ((1 - ρ : ℝ) : ℂ)) * ((u : ℂ) - (φ : ℂ) * Complex.I)) / (X : ℂ)) +
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Complex.I *
              (∫ θ in -φ..φ,
                Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
                  (1 + (ρ : ℂ) - 1) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) /
                (Complex.exp ((ρ : ℂ) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) - -(X : ℂ)) -
                Complex.exp (Complex.exp ((0 : ℝ) + (θ : ℂ) * Complex.I) +
                  (1 - ((1 - ρ : ℝ) : ℂ)) * ((0 : ℝ) + (θ : ℂ) * Complex.I)) / (X : ℂ)))) := by
          simp only [Complex.ofReal_neg] at hsub1 hsub2 hsub3
          rw [hsub1, hsub2, hsub3]; ring
      _ = _ := by
          simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
            show -(1 : ℝ) * β = -β by ring,
            show Complex.I * -(β : ℂ) = -Complex.I * (β : ℂ) by ring,
            ← sub_eq_add_neg] at hplus hminus harc_subst
          rw [hplus, hminus, harc_subst]; dsimp only [β, φ, hankelAngle]; push_cast
          congr 1
          rw [show -Complex.I * (3 * (Real.pi : ℂ) / 4 * (ρ : ℂ)) =
              -(Complex.I * (3 * (Real.pi : ℂ) / 4 * (ρ : ℂ))) by ring]
          ring
  refine ⟨?_, ?_⟩
  · have hre := congrArg Complex.re hcomplex
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    exact hre
  · have him := congrArg Complex.im hcomplex
    simp only [Complex.ofReal_im, Complex.add_im, zero_add] at him
    exact him.symm

end DecayAndDecomposition

section HankelRayEstimates

/-- Sector angle bound $|(3\pi/4)\rho s| \le 3\pi/4$ for $\rho \in (0, 1]$ and $|s| \le 1$. -/
lemma abs_hankelAngle_mul_rho_mul_le {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : |s| ≤ 1) : |hankelAngle * ρ * s| ≤ hankelAngle := by
  have hρs : |ρ * s| ≤ 1 := by rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg s]
  calc |hankelAngle * ρ * s| = hankelAngle * |ρ * s| := by
        rw [mul_assoc, abs_mul, abs_of_pos hankelAngle_pos]
    _ ≤ hankelAngle * 1 := mul_le_mul_of_nonneg_left hρs hankelAngle_pos.le
    _ = hankelAngle := mul_one _

/-- Ray angle bound $|\varepsilon (3\pi/4) \rho| \le 3\pi/4$ for $\varepsilon \in \{\pm 1\}$. -/
lemma ray_sector_abs_le {ε ρ : ℝ} (hε : ε = 1 ∨ ε = -1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    |ε * hankelAngle * ρ| ≤ hankelAngle := by
  have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [show ε * hankelAngle * ρ = hankelAngle * ρ * ε by ring]
  exact abs_hankelAngle_mul_rho_mul_le hρ0 hρ1 (by rw [h1])

private lemma norm_cexp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Unit modulus of $e^{2 i\theta}$ for real $\theta$. -/
lemma norm_cexp_two_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Exponential decay modulus along the Hankel rays $\arg \xi = \pm 3\pi/4$. -/
lemma norm_cexp_rpow_polar {s ρ ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ‖Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ)))‖ =
    Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) := by
  rw [Complex.norm_exp, mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcos_ε : Real.cos (ε * hankelAngle) = -(1 / Real.sqrt 2) := by
    rcases hε with rfl | rfl <;> simp [cos_hankelAngle_eq]
  rw [hcos_ε]; congr 1; ring

/-- Complex-valued derivative of $r \mapsto c^r$ for $c > 0$. -/
lemma hasDerivAt_ofReal_rpow {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((c ^ r : ℝ) : ℂ)) ((c ^ x * Real.log c : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ c ^ r) (c ^ x * Real.log c) x := by
    simpa [mul_one, mul_comm] using (hasDerivAt_id x).const_rpow hc
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1

/-- Derivative of $r \mapsto e^{z (a r)}$ with respect to real $r$. -/
lemma hasDerivAt_cexp_mul_ofReal (z : ℂ) (a x : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (z * ((a * r : ℝ) : ℂ)))
      ((z * (a : ℂ)) * Complex.exp (z * ((a * x : ℝ) : ℂ))) x := by
  have h1 : HasDerivAt (fun r : ℝ ↦ a * r) a x := by simpa using (hasDerivAt_id x).const_mul a
  have h2 : HasDerivAt (fun r : ℝ ↦ z * ((a * r : ℝ) : ℂ)) (z * (a : ℂ)) x := by
    simpa [Function.comp_def] using
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).const_mul z
  exact ((Complex.hasDerivAt_exp _).comp x h2).congr_deriv (by ring)

/-- Unified signed Hankel ray integral $f_\varepsilon(\rho)$ ($\varepsilon \in \{\pm 1\}$). -/
noncomputable def hankelRay (ε lam σ t ρ : ℝ) : ℂ :=
  let β : ℂ := ((ε * hankelAngle * ρ : ℝ) : ℂ)
  Complex.exp (Complex.I * β) *
    ∫ s in Set.Ioi (1 : ℝ), hankelKernel lam σ t ((s : ℂ) * Complex.exp (Complex.I * β)) ρ

/-- Identification of `hankelRayPlus` with `hankelRay 1`. -/
lemma hankelRayPlus_eq (lam σ t : ℝ) : hankelRayPlus lam σ t = hankelRay 1 lam σ t := by
  ext ρ; simp [hankelRayPlus_def, hankelRay, hankelAngle]

/-- Identification of `hankelRayMinus` with `hankelRay (-1)`. -/
lemma hankelRayMinus_eq (lam σ t : ℝ) :
    hankelRayMinus lam σ t = hankelRay (-1) lam σ t := by
  ext ρ
  simp only [hankelRayMinus_def, hankelRay, hankelAngle, neg_mul, one_mul, Complex.ofReal_neg,
    mul_neg]

/-- Constant prefactor of the simplified Hankel ray integral. -/
noncomputable def rayPrefactor (_ε lam σ : ℝ) : ℂ :=
  1 / (2 * (Real.pi : ℂ) * Complex.I * ((lam ^ σ : ℝ) : ℂ))

/-- Unfolding lemma for `rayPrefactor`. -/
lemma rayPrefactor_def (ε lam σ : ℝ) :
    rayPrefactor ε lam σ = 1 / (2 * (Real.pi : ℂ) * Complex.I * ((lam ^ σ : ℝ) : ℂ)) := rfl

/-- Simplified Hankel ray integrand after branch-cut evaluation. -/
noncomputable def rayIntegrand (ε lam σ t ρ s : ℝ) : ℂ :=
  (s : ℂ) *
    Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
    Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) /
    ((ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) *
      ((s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
        ((lam ^ σ * t ^ ρ : ℝ) : ℂ)))

/-- Unfolding lemma for `rayIntegrand`. -/
lemma rayIntegrand_def (ε lam σ t ρ s : ℝ) :
    rayIntegrand ε lam σ t ρ s =
      (s : ℂ) *
        Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
        Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) /
        ((ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) *
          ((s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
            ((lam ^ σ * t ^ ρ : ℝ) : ℂ))) := rfl

private noncomputable def rayIntegrandDeriv (ε lam σ t ρ s : ℝ) : ℂ :=
  let a : ℝ := hankelAngle
  let E : ℂ := Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((ε * a : ℝ) : ℂ)))
  let P : ℂ := Complex.exp (2 * Complex.I * ((ε * a * ρ : ℝ) : ℂ))
  let B : ℂ := (s : ℂ) * Complex.exp (Complex.I * ((ε * a * ρ : ℝ) : ℂ)) +
    ((lam ^ σ * t ^ ρ : ℝ) : ℂ)
  let E' : ℂ := -(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((ε * a : ℝ) : ℂ))) * E
  let P' : ℂ := (2 * Complex.I * ((ε * a : ℝ) : ℂ)) * P
  let B' : ℂ := (s : ℂ) * (Complex.I * ((ε * a : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((ε * a * ρ : ℝ) : ℂ)) +
    ((lam ^ σ * t ^ ρ * Real.log t : ℝ) : ℂ)
  let D : ℂ := (ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) * B
  let D' : ℂ := (((t ^ ρ : ℝ) : ℂ) + (ρ : ℂ) * ((t ^ ρ * Real.log t : ℝ) : ℂ)) * B +
    (ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) * B'
  ((s : ℂ) * (E' * P + E * P') * D - (s : ℂ) * E * P * D') / D ^ 2

/-- Branch-cut simplification of `hankelRay ε lam σ t ρ`. -/
lemma hankelRay_eq_prefactor_mul_integral {ε lam σ t ρ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    hankelRay ε lam σ t ρ =
      rayPrefactor ε lam σ * ∫ s in Set.Ioi (1 : ℝ), rayIntegrand ε lam σ t ρ s := by
  have hθ_abs := ray_sector_abs_le hε hρ0 hρ1.le
  have hθ_gt : -Real.pi < ε * hankelAngle * ρ := by
    have := abs_le.mp hθ_abs; linarith [hankelAngle_lt_pi]
  have hθ_le : ε * hankelAngle * ρ ≤ Real.pi := by
    have := abs_le.mp hθ_abs; linarith [hankelAngle_lt_pi]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hlam_ne : ((lam ^ σ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hlam σ).ne'
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have ht_ne : ((t ^ ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ρ).ne'
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht ρ)
  rw [hankelRay, rayPrefactor, ← integral_const_mul]
  conv_rhs => rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun (s : ℝ) (hs : 1 < s) ↦ ?_
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hden := polar_add_ofReal_ne_zero hs_pos.le hX hθ_abs
  have hcpow : ((s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ))) ^
      ((1 / ρ : ℝ) : ℂ) =
      ((s ^ (1 / ρ) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ)) := by
    rw [cpow_inv_of_polar hs_pos hρ0.ne' hθ_gt hθ_le, Complex.exp_add, ← Complex.ofReal_exp,
      show Real.exp (Real.log s / ρ) = s ^ (1 / ρ) by
        rw [Real.rpow_def_of_pos hs_pos, div_eq_mul_inv, one_div],
      show ε * hankelAngle * ρ / ρ = ε * hankelAngle by field_simp [hρ0.ne'] ]
  rw [hankelKernel_def, hcpow, rayIntegrand,
    show Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; congr 1; ring]
  field_simp [h2pi, hlam_ne, hρ_ne, ht_ne, hden]

private lemma hasDerivAt_rayIntegrand {ε lam σ t ρ s : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hs : 1 < s) :
    HasDerivAt (fun r : ℝ ↦ rayIntegrand ε lam σ t r s) (rayIntegrandDeriv ε lam σ t ρ s) ρ := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hθ_abs := ray_sector_abs_le hε hρ0 hρ1.le
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos ht ρ)
  have hdenD : (ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) *
      ((s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
        ((lam ^ σ * t ^ ρ : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ0.ne')
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht ρ).ne'))
      (polar_add_ofReal_ne_zero hs_pos.le hX hθ_abs)
  have h_srpow : HasDerivAt (fun r : ℝ ↦ s ^ (1 / r))
      (-(s ^ (1 / ρ) * Real.log s / ρ ^ 2)) ρ :=
    ((((hasDerivAt_id ρ).inv hρ0.ne').const_rpow hs_pos).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [one_div])).congr_deriv (by simp [one_div]; ring)
  have hE : HasDerivAt
      (fun r : ℝ ↦ Complex.exp (((s ^ (1 / r) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))))
      (-(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
        Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ)))) ρ := by
    have h1 : HasDerivAt (fun r : ℝ ↦ ((s ^ (1 / r) : ℝ) : ℂ))
        ((-(s ^ (1 / ρ) * Real.log s / ρ ^ 2) : ℝ) : ℂ) ρ := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ h_srpow
    exact ((Complex.hasDerivAt_exp _).comp ρ
      (h1.mul_const (Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))))).congr_deriv
      (by simp; ring)
  have hP := hasDerivAt_cexp_mul_ofReal (2 * Complex.I) (ε * hankelAngle) ρ
  have htr := hasDerivAt_ofReal_rpow ht ρ
  have hB : HasDerivAt
      (fun r : ℝ ↦ (s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * r : ℝ) : ℂ)) +
        ((lam ^ σ * t ^ r : ℝ) : ℂ))
      ((s : ℂ) * (Complex.I * ((ε * hankelAngle : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
        ((lam ^ σ * t ^ ρ * Real.log t : ℝ) : ℂ)) ρ := by
    have hB1 := (hasDerivAt_cexp_mul_ofReal Complex.I (ε * hankelAngle) ρ).const_mul (s : ℂ)
    exact (hB1.add (htr.const_mul ((lam ^ σ : ℝ) : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp only [Pi.add_apply]; push_cast; ring)
      |>.congr_deriv (by push_cast; ring)
  have hr1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 ρ := (hasDerivAt_id ρ).ofReal_comp
  have hrt : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * ((t ^ r : ℝ) : ℂ))
      (((t ^ ρ : ℝ) : ℂ) + (ρ : ℂ) * ((t ^ ρ * Real.log t : ℝ) : ℂ)) ρ := by
    refine (hr1.mul htr).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    push_cast; ring
  have hN : HasDerivAt
      (fun r : ℝ ↦ (s : ℂ) *
        Complex.exp (((s ^ (1 / r) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
        Complex.exp (2 * Complex.I * ((ε * hankelAngle * r : ℝ) : ℂ)))
      ((s : ℂ) *
        ((-(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
          Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ)))) *
          Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
          Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) *
            ((2 * Complex.I * ((ε * hankelAngle : ℝ) : ℂ)) *
              Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ))))) ρ := by
    simpa [mul_assoc] using (hE.mul hP).const_mul (s : ℂ)
  exact hN.div (hrt.mul hB) hdenD

private lemma norm_rayIntegrandDeriv_le {ε lam σ t ρ s : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hs : 1 < s) :
    ‖rayIntegrandDeriv ε lam σ t ρ s‖ ≤
      (Real.sqrt 2 *
        (1 + 2 * hankelAngle + hankelAngle / Real.sqrt (1 - 1 / Real.sqrt 2) + Real.sqrt 2)) *
        (s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) / (ρ * lam ^ σ * (t ^ ρ) ^ 2) *
          (s ^ (1 / ρ) * Real.log s / ρ ^ 2 + 1 / ρ + Real.log t)) := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  have hθ_abs := ray_sector_abs_le hε hρ0 hρ1.le
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ)
  have hρ_ne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have ht_ne : ((t ^ ρ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne'
  have hdenB := polar_add_ofReal_ne_zero hs_pos.le hX hθ_abs
  let E : ℂ := Complex.exp (((s ^ (1 / ρ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ)))
  let P : ℂ := Complex.exp (2 * Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ))
  let B : ℂ := (s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
    ((lam ^ σ * t ^ ρ : ℝ) : ℂ)
  let B' : ℂ := (s : ℂ) * (Complex.I * ((ε * hankelAngle : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
    ((lam ^ σ * t ^ ρ * Real.log t : ℝ) : ℂ)
  let M : ℂ := -(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) +
    2 * Complex.I * ((ε * hankelAngle : ℝ) : ℂ) - 1 / (ρ : ℂ) -
    ((Real.log t : ℝ) : ℂ) - B' / B
  have hfac : rayIntegrandDeriv ε lam σ t ρ s =
      ((s : ℂ) * E * P / ((ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) * B)) * M := by
    dsimp only [rayIntegrandDeriv, M]
    dsimp only [E, P, B, B']
    generalize hB_eq : (s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
      ((lam ^ σ * t ^ ρ : ℝ) : ℂ) = b at hdenB ⊢
    field_simp [hρ_ne, ht_ne, hdenB]
    push_cast
    ring_nf
  have hB_low1 := div_sqrt_two_le_norm_polar_add_ofReal hs_pos.le hX hθ_abs
  have hB_low2 := c1_mul_le_norm_polar_add_ofReal hs_pos.le hX.le hθ_abs
  have hc1 : 0 < Real.sqrt (1 - 1 / Real.sqrt 2) := ray_sector_c1_pos
  have hB'_norm : ‖B'‖ ≤ hankelAngle * s + lam ^ σ * t ^ ρ * Real.log t := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε_abs, one_mul,
      abs_of_pos hankelAngle_pos, norm_cexp_I_mul_ofReal, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hX.le (Real.log_nonneg ht.le))]
    ring
  have hB'B_norm : ‖B' / B‖ ≤
      hankelAngle / Real.sqrt (1 - 1 / Real.sqrt 2) + Real.sqrt 2 * Real.log t := by
    rw [norm_div]
    calc ‖B'‖ / ‖B‖ ≤ (hankelAngle * s + lam ^ σ * t ^ ρ * Real.log t) / ‖B‖ :=
          div_le_div_of_nonneg_right hB'_norm (norm_nonneg B)
      _ = hankelAngle * s / ‖B‖ + lam ^ σ * t ^ ρ * Real.log t / ‖B‖ := add_div _ _ _
      _ ≤ hankelAngle * s / (Real.sqrt (1 - 1 / Real.sqrt 2) * s) +
            lam ^ σ * t ^ ρ * Real.log t / (lam ^ σ * t ^ ρ / Real.sqrt 2) :=
          add_le_add
            (div_le_div_of_nonneg_left (mul_nonneg hankelAngle_pos.le hs_pos.le)
              (mul_pos hc1 hs_pos) hB_low2)
            (div_le_div_of_nonneg_left (mul_nonneg hX.le (Real.log_nonneg ht.le))
              (div_pos hX (Real.sqrt_pos.mpr zero_lt_two)) hB_low1)
      _ = hankelAngle / Real.sqrt (1 - 1 / Real.sqrt 2) + Real.sqrt 2 * Real.log t := by
          field_simp [hc1.ne', hs_pos.ne', hX.ne', Real.sqrt_ne_zero'.mpr zero_lt_two]
  have hM_norm : ‖M‖ ≤
      (1 + 2 * hankelAngle + hankelAngle / Real.sqrt (1 - 1 / Real.sqrt 2) + Real.sqrt 2) *
        (s ^ (1 / ρ) * Real.log s / ρ ^ 2 + 1 / ρ + Real.log t) := by
    have h1_lt_inv : (1 : ℝ) ≤ 1 / ρ := (one_le_div hρ0).mpr hρ1.le
    have hlog_nn : 0 ≤ s ^ (1 / ρ) * Real.log s / ρ ^ 2 := by
      have : 0 ≤ Real.log s := Real.log_nonneg hs.le; positivity
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have htri : ‖M‖ ≤
        s ^ (1 / ρ) * Real.log s / ρ ^ 2 + 2 * hankelAngle + 1 / ρ + Real.log t + ‖B' / B‖ := by
      dsimp only [M]
      have h1 := norm_sub_le
        (-(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) +
          2 * Complex.I * ((ε * hankelAngle : ℝ) : ℂ) - 1 / (ρ : ℂ) - ((Real.log t : ℝ) : ℂ))
        (B' / B)
      have h2 := norm_sub_le
        (-(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) +
          2 * Complex.I * ((ε * hankelAngle : ℝ) : ℂ) - 1 / (ρ : ℂ)) ((Real.log t : ℝ) : ℂ)
      have h3 := norm_sub_le
        (-(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))) +
          2 * Complex.I * ((ε * hankelAngle : ℝ) : ℂ)) (1 / (ρ : ℂ))
      have h4 := norm_add_le
        (-(((s ^ (1 / ρ) * Real.log s / ρ ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((ε * hankelAngle : ℝ) : ℂ))))
        (2 * Complex.I * ((ε * hankelAngle : ℝ) : ℂ))
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        norm_cexp_I_mul_ofReal, mul_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε_abs, one_mul,
        abs_of_pos hankelAngle_pos] at h4
      have h5 : ‖1 / (ρ : ℂ)‖ = 1 / ρ := by
        rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      have h6 : ‖((Real.log t : ℝ) : ℂ)‖ = Real.log t := by
        rw [Complex.norm_real, Real.norm_of_nonneg hlogt_nn]
      linarith
    have ha_nn : 0 ≤ 2 * hankelAngle + hankelAngle / Real.sqrt (1 - 1 / Real.sqrt 2) :=
      add_nonneg (mul_nonneg zero_le_two hankelAngle_pos.le)
        (div_nonneg hankelAngle_pos.le hc1.le)
    nlinarith [Real.sqrt_nonneg 2]
  have hpre_norm : ‖(s : ℂ) * E * P / ((ρ : ℂ) * ((t ^ ρ : ℝ) : ℂ) * B)‖ ≤
      Real.sqrt 2 *
        (s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) / (ρ * lam ^ σ * (t ^ ρ) ^ 2)) := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, norm_cexp_rpow_polar hε, norm_cexp_two_I_mul_ofReal,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0.le, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le ρ)]
    calc s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) / (ρ * t ^ ρ * ‖B‖)
        ≤ s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) /
            (ρ * t ^ ρ * (lam ^ σ * t ^ ρ / Real.sqrt 2)) := by gcongr
      _ = Real.sqrt 2 *
            (s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) / (ρ * lam ^ σ * (t ^ ρ) ^ 2)) := by
          field_simp [hρ0.ne', (Real.rpow_pos_of_pos hlam σ).ne',
            (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne',
            Real.sqrt_ne_zero'.mpr zero_lt_two]
  rw [hfac, norm_mul]
  have hC_nn : 0 ≤ 1 + 2 * hankelAngle +
      hankelAngle / Real.sqrt (1 - 1 / Real.sqrt 2) + Real.sqrt 2 :=
    add_nonneg (add_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two hankelAngle_pos.le))
      (div_nonneg hankelAngle_pos.le hc1.le)) (Real.sqrt_nonneg 2)
  exact (mul_le_mul hpre_norm hM_norm (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 2) (by positivity))).trans_eq (by ring)

/-- Integrability of $r^a e^{-r/\sqrt{2}}$ on $(1, \infty)$ for $a > 0$. -/
lemma integrableOn_rpow_exp_neg_div_sqrt2 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r ^ a * Real.exp (-(r / Real.sqrt 2))) (Set.Ioi 1) := by
  have hbase := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a) (by linarith)
    zero_lt_one (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two))).mono_set
    (Set.Ioi_subset_Ioi zero_le_one)
  refine hbase.congr_fun (fun r _ ↦ ?_) measurableSet_Ioi
  simp only [Real.rpow_one]; congr 2; ring

/-- Integrability of $s^a e^{-s^p/\sqrt{2}}$ on $(1, \infty)$ for $p > 0, a > 0$. -/
lemma integrableOn_rpow_exp_neg_rpow_Ioi {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s ^ a * Real.exp (-(s ^ p / Real.sqrt 2))) (Set.Ioi 1) := by
  have hbase := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := p) (s := a) (by linarith) hp
    (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two))).mono_set
    (Set.Ioi_subset_Ioi zero_le_one)
  refine hbase.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  ring_nf

/-- Power substitution comparison
$\int_1^\infty g(s)\,\mathrm{d}s \le \int_1^\infty h(r)\,\mathrm{d}r$ via $s = r^p$ ($p > 0$). -/
lemma integral_rpow_subst_Ioi_le {p : ℝ} (hp : 0 < p) {g h : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 1)) (hh : IntegrableOn h (Set.Ioi 1))
    (hle : ∀ r : ℝ, 1 < r → (p * r ^ (p - 1)) * g (r ^ p) ≤ h r) :
    ∫ s in Set.Ioi (1 : ℝ), g s ≤ ∫ r in Set.Ioi (1 : ℝ), h r := by
  have hrpow := MeasureTheory.integral_comp_rpow_Ioi_of_pos' (g := g) hp zero_le_one
  rw [Real.one_rpow] at hrpow
  have hbij : Set.Ioi (1 : ℝ) = (fun r : ℝ ↦ r ^ p) '' Set.Ioi 1 := by
    ext s; simp only [Set.mem_Ioi, Set.mem_image]
    refine ⟨fun hs ↦ ⟨s ^ (1 / p), Real.one_lt_rpow hs (one_div_pos.mpr hp), ?_⟩,
      fun ⟨r, hr, h⟩ ↦ h ▸ Real.one_lt_rpow hr hp⟩
    rw [← Real.rpow_mul (zero_le_one.trans hs.le), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hlhs_int : IntegrableOn (fun r : ℝ ↦ (p * r ^ (p - 1)) • g (r ^ p)) (Set.Ioi 1) := by
    rw [hbij, MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi
      (fun r hr ↦ (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hr).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn hp.ne').mono (Set.Ioi_subset_Ici zero_le_one))] at hg
    refine hg.congr_fun (fun r (hr : 1 < r) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos (zero_lt_one.trans hr) _))]
  rw [← hrpow]
  refine setIntegral_mono_on hlhs_int hh measurableSet_Ioi fun r hr ↦ ?_
  rw [smul_eq_mul]; exact hle r hr

/-- Elementary power-logarithm bound $\ln s \le s^p / p$ for $s > 1, p > 0$. -/
lemma log_le_mul_rpow {s p : ℝ} (hs : 1 < s) (hp : 0 < p) :
    Real.log s ≤ (1 / p) * s ^ p := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have h1 : Real.log (s ^ p) ≤ s ^ p :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs_pos p)).trans (by linarith)
  rw [Real.log_rpow hs_pos] at h1
  calc Real.log s = (1 / p) * (p * Real.log s) := by field_simp [hp.ne']
    _ ≤ (1 / p) * s ^ p := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Integrability of `rayIntegrand` on $(1, \infty)$. -/
lemma integrableOn_rayIntegrand {ε lam σ t ρ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    IntegrableOn (rayIntegrand ε lam σ t ρ) (Set.Ioi 1) := by
  have hθ_abs := ray_sector_abs_le hε hρ0 hρ1.le
  have hX : 0 < lam ^ σ * t ^ ρ :=
    mul_pos (Real.rpow_pos_of_pos hlam σ) (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ)
  refine ((integrableOn_rpow_exp_neg_rpow_Ioi (one_div_pos.mpr hρ0) zero_lt_one).const_mul
    (Real.sqrt 2 / (ρ * lam ^ σ * (t ^ ρ) ^ 2))).mono'
    (Measurable.aestronglyMeasurable (by unfold rayIntegrand; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
  have hs_pos : 0 < s := zero_lt_one.trans hs
  dsimp only [rayIntegrand]
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
    norm_cexp_rpow_polar hε, norm_cexp_two_I_mul_ofReal, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hρ0.le,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le ρ)]
  have hden := div_sqrt_two_le_norm_polar_add_ofReal hs_pos.le hX hθ_abs
  calc s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) /
        (ρ * t ^ ρ *
          ‖(s : ℂ) * Complex.exp (Complex.I * ((ε * hankelAngle * ρ : ℝ) : ℂ)) +
            ((lam ^ σ * t ^ ρ : ℝ) : ℂ)‖)
      ≤ s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) /
          (ρ * t ^ ρ * (lam ^ σ * t ^ ρ / Real.sqrt 2)) := by gcongr
    _ = Real.sqrt 2 / (ρ * lam ^ σ * (t ^ ρ) ^ 2) *
          (s ^ (1 : ℝ) * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2))) := by
        rw [Real.rpow_one]
        field_simp [hρ0.ne', (Real.rpow_pos_of_pos hlam σ).ne',
          (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne',
          Real.sqrt_ne_zero'.mpr zero_lt_two]

private lemma differentiableAt_and_norm_deriv_hankelRay {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      DifferentiableAt ℝ (hankelRay ε lam σ t) ρ ∧
        ‖deriv (hankelRay ε lam σ t) ρ‖ ≤ C / (lam ^ σ * t ^ ρ) ^ 2 * (1 / ρ + Real.log t) := by
  have hc1 : 0 < Real.sqrt (1 - 1 / Real.sqrt 2) := ray_sector_c1_pos
  have hha : 0 < hankelAngle := hankelAngle_pos
  let C0 : ℝ := Real.sqrt 2 *
    (1 + 2 * hankelAngle + hankelAngle / Real.sqrt (1 - 1 / Real.sqrt 2) + Real.sqrt 2)
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  let I1 : ℝ := ∫ r in Set.Ioi (1 : ℝ), (r ^ (3 : ℝ) + r ^ (1 : ℝ)) * Real.exp (-(r / Real.sqrt 2))
  let I2 : ℝ := ∫ r in Set.Ioi (1 : ℝ), r ^ (1 : ℝ) * Real.exp (-(r / Real.sqrt 2))
  have hI1_int : IntegrableOn
      (fun r : ℝ ↦ (r ^ (3 : ℝ) + r ^ (1 : ℝ)) * Real.exp (-(r / Real.sqrt 2))) (Set.Ioi 1) :=
    ((integrableOn_rpow_exp_neg_div_sqrt2 (by norm_num : (0 : ℝ) < 3)).add
      (integrableOn_rpow_exp_neg_div_sqrt2 zero_lt_one)).congr_fun
      (fun r _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hI2_int := integrableOn_rpow_exp_neg_div_sqrt2 zero_lt_one
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
    have : 0 ≤ r := zero_le_one.trans hr.le; positivity
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
    have : 0 ≤ r := zero_le_one.trans hr.le; positivity
  refine ⟨C0 / (2 * Real.pi) * (max I1 I2 + 1), by positivity, fun {lam σ t ρ} hlam ht hρ0 hρ1 ↦ ?_⟩
  have hderiv_ray : HasDerivAt (hankelRay ε lam σ t)
      (rayPrefactor ε lam σ * ∫ s in Set.Ioi (1 : ℝ), rayIntegrandDeriv ε lam σ t ρ s) ρ := by
    let U : Set ℝ := Set.Ioo (ρ / 2) ((ρ + 1) / 2)
    have hU_nhds : U ∈ 𝓝 ρ := Ioo_mem_nhds (by linarith) (by linarith)
    have hU_sub : ∀ r ∈ U, 0 < r ∧ r < 1 := fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let rmin : ℝ := ρ / 2
    let rmax : ℝ := (ρ + 1) / 2
    have hrmin0 : 0 < rmin := by dsimp only [rmin]; linarith
    have hrmax0 : 0 < rmax := by dsimp only [rmax]; linarith
    have hC0 : 0 ≤ C0 := hC0_pos.le
    let M_const : ℝ := C0 / (rmin * lam ^ σ * (t ^ rmin) ^ 2)
    let bound : ℝ → ℝ := fun s : ℝ ↦
      M_const * ((1 / rmin) * (s ^ (1 + 2 / rmin) * Real.exp (-(s ^ (1 / rmax) / Real.sqrt 2))) +
        (1 / rmin + Real.log t) * (s ^ (1 : ℝ) * Real.exp (-(s ^ (1 / rmax) / Real.sqrt 2))))
    have hbound_int : IntegrableOn bound (Set.Ioi 1) :=
      (((integrableOn_rpow_exp_neg_rpow_Ioi (one_div_pos.mpr hrmax0)
        (by positivity : 0 < 1 + 2 / rmin)).const_mul (1 / rmin)).add
        ((integrableOn_rpow_exp_neg_rpow_Ioi (one_div_pos.mpr hrmax0) zero_lt_one).const_mul
          (1 / rmin + Real.log t))).const_mul M_const
    have hdom : ∀ᵐ s ∂(volume.restrict (Set.Ioi (1 : ℝ))), ∀ r ∈ U,
        ‖rayIntegrandDeriv ε lam σ t r s‖ ≤ bound s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s) r hr
      obtain ⟨hr0, hr1⟩ := hU_sub r hr
      have hs_pos : 0 < s := zero_lt_one.trans hs
      have hexp_mon : Real.exp (-(s ^ (1 / r) / Real.sqrt 2)) ≤
          Real.exp (-(s ^ (1 / rmax) / Real.sqrt 2)) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hs.le (one_div_le_one_div_of_le hr0 hr.2.le))
          (Real.sqrt_nonneg 2)))
      have hsr_hi : s ^ (1 / r) ≤ s ^ (1 / rmin) :=
        Real.rpow_le_rpow_of_exponent_le hs.le (one_div_le_one_div_of_le hrmin0 hr.1.le)
      have hlogs_le : Real.log s ≤ rmin * s ^ (1 / rmin) := by
        have := log_le_mul_rpow hs (one_div_pos.mpr hrmin0); rwa [one_div_one_div] at this
      have hterm_log : s ^ (1 / r) * Real.log s / r ^ 2 ≤ (1 / rmin) * s ^ (2 / rmin) := by
        have hsq_lo : rmin ^ 2 ≤ r ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hrmin0, abs_of_pos hr0]; exact hr.1.le)
        calc s ^ (1 / r) * Real.log s / r ^ 2
            ≤ s ^ (1 / rmin) * (rmin * s ^ (1 / rmin)) / rmin ^ 2 :=
              div_le_div₀ (by positivity)
                (mul_le_mul hsr_hi hlogs_le (Real.log_nonneg hs.le) (by positivity))
                (sq_pos_of_pos hrmin0) hsq_lo
          _ = (1 / rmin) * s ^ (2 / rmin) := by
              rw [show (2 / rmin : ℝ) = 1 / rmin + 1 / rmin by ring, Real.rpow_add hs_pos]
              field_simp [hrmin0.ne']
      have htr_lo : t ^ rmin ≤ t ^ r := Real.rpow_le_rpow_of_exponent_le ht.le hr.1.le
      have hden_lo : rmin * lam ^ σ * (t ^ rmin) ^ 2 ≤ r * lam ^ σ * (t ^ r) ^ 2 := by
        have hlam_pos := Real.rpow_pos_of_pos hlam σ
        have htrm_pos := Real.rpow_pos_of_pos (zero_lt_one.trans ht) rmin
        have hsq : (t ^ rmin) ^ 2 ≤ (t ^ r) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos htrm_pos, abs_of_pos (by linarith)]; exact htr_lo)
        have hle1 : rmin ≤ r := hr.1.le
        gcongr
      have hinv_hi : 1 / r ≤ 1 / rmin := one_div_le_one_div_of_le hrmin0 hr.1.le
      have hbrac_le : s ^ (1 / r) * Real.log s / r ^ 2 + 1 / r + Real.log t ≤
          (1 / rmin) * s ^ (2 / rmin) + (1 / rmin + Real.log t) := by linarith
      have hlog_pos : 0 ≤ s ^ (1 / r) * Real.log s / r ^ 2 + 1 / r + Real.log t := by
        have := Real.log_nonneg hs.le; have := Real.log_nonneg ht.le; positivity
      have hfrac_le : s * Real.exp (-(s ^ (1 / r) / Real.sqrt 2)) / (r * lam ^ σ * (t ^ r) ^ 2) ≤
          s * Real.exp (-(s ^ (1 / rmax) / Real.sqrt 2)) / (rmin * lam ^ σ * (t ^ rmin) ^ 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hexp_mon hs_pos.le) (by positivity) hden_lo
      refine (norm_rayIntegrandDeriv_le hε hlam ht hr0 hr1 hs).trans ?_
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul hfrac_le hbrac_le hlog_pos (by positivity)) hC0).trans_eq ?_
      simp only [bound, M_const, Real.rpow_one, Real.rpow_add hs_pos]; ring
    have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Set.Ioi (1 : ℝ))) hU_nhds
      (Eventually.of_forall fun _ ↦
        Measurable.aestronglyMeasurable (by unfold rayIntegrand; fun_prop))
      (integrableOn_rayIntegrand hε hlam ht hρ0 hρ1)
      (Measurable.aestronglyMeasurable (by unfold rayIntegrandDeriv; fun_prop))
      hdom hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s) r hr
        obtain ⟨hr0, hr1⟩ := hU_sub r hr
        exact hasDerivAt_rayIntegrand hε hlam (zero_lt_one.trans ht) hr0 hr1 hs)
    have hev_eq :
        (fun r ↦ rayPrefactor ε lam σ * ∫ s in Set.Ioi (1 : ℝ), rayIntegrand ε lam σ t r s)
        =ᶠ[𝓝 ρ] hankelRay ε lam σ t := by
      filter_upwards [hU_nhds] with r hr
      obtain ⟨hr0, hr1⟩ := hU_sub r hr
      exact (hankelRay_eq_prefactor_mul_integral hε hlam (zero_lt_one.trans ht) hr0 hr1).symm
    exact (hint_deriv.2.const_mul (rayPrefactor ε lam σ)).congr_of_eventuallyEq hev_eq.symm
  refine ⟨hderiv_ray.differentiableAt, ?_⟩
  rw [hderiv_ray.deriv, norm_mul]
  have hpref_norm : ‖rayPrefactor ε lam σ‖ = 1 / (2 * Real.pi * lam ^ σ) := by
    dsimp only [rayPrefactor]
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_one,
      Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le σ)]
  rw [hpref_norm]
  have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
  have hpos_log : 0 ≤ 1 / ρ + Real.log t := by positivity
  let g_dom : ℝ → ℝ := fun s : ℝ ↦
    C0 * (s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) / (ρ * lam ^ σ * (t ^ ρ) ^ 2) *
      (s ^ (1 / ρ) * Real.log s / ρ ^ 2 + 1 / ρ + Real.log t))
  have hg_int : IntegrableOn g_dom (Set.Ioi 1) := by
    have hdom2 : IntegrableOn (fun s : ℝ ↦
        C0 / (ρ * lam ^ σ * (t ^ ρ) ^ 2) *
          ((1 / ρ) * (s ^ (1 + 2 / ρ) * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2))) +
            (1 / ρ + Real.log t) * (s ^ (1 : ℝ) * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)))))
        (Set.Ioi 1) :=
      (((integrableOn_rpow_exp_neg_rpow_Ioi (one_div_pos.mpr hρ0)
        (by positivity : 0 < 1 + 2 / ρ)).const_mul (1 / ρ)).add
        ((integrableOn_rpow_exp_neg_rpow_Ioi (one_div_pos.mpr hρ0) zero_lt_one).const_mul
          (1 / ρ + Real.log t))).const_mul _
    refine hdom2.mono'
      (Measurable.aestronglyMeasurable (by dsimp only [g_dom]; measurability)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
    have hs_pos : 0 < s := zero_lt_one.trans hs
    have hlogs_le : Real.log s ≤ ρ * s ^ (1 / ρ) := by
      have := log_le_mul_rpow hs (one_div_pos.mpr hρ0); rwa [one_div_one_div] at this
    have hlog_div : s ^ (1 / ρ) * Real.log s / ρ ^ 2 ≤ (1 / ρ) * s ^ (2 / ρ) := by
      calc s ^ (1 / ρ) * Real.log s / ρ ^ 2
          ≤ s ^ (1 / ρ) * (ρ * s ^ (1 / ρ)) / ρ ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlogs_le (Real.rpow_nonneg hs_pos.le _)) (sq_nonneg ρ)
        _ = (1 / ρ) * s ^ (2 / ρ) := by
            rw [show (2 / ρ : ℝ) = 1 / ρ + 1 / ρ by ring, Real.rpow_add hs_pos]
            field_simp [hρ0.ne']
    have hbrac_nn : 0 ≤ s ^ (1 / ρ) * Real.log s / ρ ^ 2 + 1 / ρ + Real.log t := by
      have := Real.log_nonneg hs.le; positivity
    have hbrac_le : s ^ (1 / ρ) * Real.log s / ρ ^ 2 + 1 / ρ + Real.log t ≤
        (1 / ρ) * s ^ (2 / ρ) + (1 / ρ + Real.log t) := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [g_dom]; positivity)]
    dsimp only [g_dom]
    calc C0 * (s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) / (ρ * lam ^ σ * (t ^ ρ) ^ 2) *
          (s ^ (1 / ρ) * Real.log s / ρ ^ 2 + 1 / ρ + Real.log t))
        ≤ C0 * (s * Real.exp (-(s ^ (1 / ρ) / Real.sqrt 2)) / (ρ * lam ^ σ * (t ^ ρ) ^ 2) *
          ((1 / ρ) * s ^ (2 / ρ) + (1 / ρ + Real.log t))) := by gcongr
      _ = _ := by rw [Real.rpow_one, Real.rpow_add hs_pos, Real.rpow_one]; ring
  have hint_le : ‖∫ s in Set.Ioi (1 : ℝ), rayIntegrandDeriv ε lam σ t ρ s‖ ≤
      ∫ s in Set.Ioi (1 : ℝ), g_dom s := by
    have hderiv_int : IntegrableOn (fun s ↦ ‖rayIntegrandDeriv ε lam σ t ρ s‖) (Set.Ioi 1) := by
      refine hg_int.mono' (Measurable.aestronglyMeasurable
        (by dsimp only [rayIntegrandDeriv, hankelAngle]; measurability)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_norm]; exact norm_rayIntegrandDeriv_le hε hlam ht hρ0 hρ1 hs
    exact (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hderiv_int hg_int measurableSet_Ioi fun s hs ↦
        norm_rayIntegrandDeriv_le hε hlam ht hρ0 hρ1 hs)
  have hrhs_int : IntegrableOn (fun r : ℝ ↦
      C0 / (lam ^ σ * (t ^ ρ) ^ 2) *
        ((1 / ρ) * ((r ^ (3 : ℝ) + r ^ (1 : ℝ)) * Real.exp (-(r / Real.sqrt 2))) +
          Real.log t * (r ^ (1 : ℝ) * Real.exp (-(r / Real.sqrt 2))))) (Set.Ioi 1) :=
    ((hI1_int.const_mul (1 / ρ)).add (hI2_int.const_mul (Real.log t))).const_mul _
  have hrpow_bound : ∫ s in Set.Ioi (1 : ℝ), g_dom s ≤
      C0 / (lam ^ σ * (t ^ ρ) ^ 2) * ((1 / ρ) * I1 + Real.log t * I2) := by
    have hsub_le := integral_rpow_subst_Ioi_le hρ0 hg_int hrhs_int fun r (hr : 1 < r) ↦ ?_
    · refine hsub_le.trans_eq ?_
      rw [integral_const_mul, integral_add (hI1_int.const_mul _) (hI2_int.const_mul _),
        integral_const_mul, integral_const_mul]
    · have hr_pos : 0 < r := zero_lt_one.trans hr
      have hrp_inv : (r ^ ρ) ^ (1 / ρ) = r := by
        rw [← Real.rpow_mul hr_pos.le, mul_one_div_cancel hρ0.ne', Real.rpow_one]
      have hlog_rp : Real.log (r ^ ρ) ≤ ρ * r := by
        rw [Real.log_rpow hr_pos]
        exact mul_le_mul_of_nonneg_left
          ((Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)) hρ0.le
      have hcomb : r ^ (ρ - 1) * r ^ ρ = r ^ (2 * ρ - 1) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have hcomb2 : r ^ (2 * ρ - 1) * r ^ (2 : ℝ) = r ^ (2 * ρ + 1) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      dsimp only [g_dom]; rw [hrp_inv]
      have hsimp : ρ * r ^ (ρ - 1) *
          (C0 * (r ^ ρ * Real.exp (-(r / Real.sqrt 2)) / (ρ * lam ^ σ * (t ^ ρ) ^ 2) *
            (r * Real.log (r ^ ρ) / ρ ^ 2 + 1 / ρ + Real.log t))) =
          C0 / (lam ^ σ * (t ^ ρ) ^ 2) *
            (r ^ (2 * ρ - 1) * Real.exp (-(r / Real.sqrt 2)) *
              (r * Real.log (r ^ ρ) / ρ ^ 2 + 1 / ρ + Real.log t)) := by
        rw [← hcomb]; field_simp [hρ0.ne', (Real.rpow_pos_of_pos hlam σ).ne',
          (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne']
      rw [hsimp]
      have hbrac : r * Real.log (r ^ ρ) / ρ ^ 2 + 1 / ρ + Real.log t ≤
          (1 / ρ) * r ^ (2 : ℝ) + (1 / ρ + Real.log t) := by
        have h1 : r * Real.log (r ^ ρ) / ρ ^ 2 ≤ (1 / ρ) * r ^ (2 : ℝ) := by
          calc r * Real.log (r ^ ρ) / ρ ^ 2
              ≤ r * (ρ * r) / ρ ^ 2 :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_rp hr_pos.le)
                  (sq_nonneg ρ)
            _ = (1 / ρ) * r ^ (2 : ℝ) := by rw [Real.rpow_two]; field_simp [hρ0.ne']
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc r ^ (2 * ρ - 1) * Real.exp (-(r / Real.sqrt 2)) *
            (r * Real.log (r ^ ρ) / ρ ^ 2 + 1 / ρ + Real.log t)
          ≤ r ^ (2 * ρ - 1) * Real.exp (-(r / Real.sqrt 2)) *
              ((1 / ρ) * r ^ (2 : ℝ) + (1 / ρ + Real.log t)) :=
            mul_le_mul_of_nonneg_left hbrac (by positivity)
        _ ≤ (1 / ρ) * (r ^ (3 : ℝ) * Real.exp (-(r / Real.sqrt 2))) +
              (1 / ρ + Real.log t) * (r ^ (1 : ℝ) * Real.exp (-(r / Real.sqrt 2))) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le hr.le (by linarith : 2 * ρ + 1 ≤ 3)
            have h2 := Real.rpow_le_rpow_of_exponent_le hr.le (by linarith : 2 * ρ - 1 ≤ 1)
            rw [show r ^ (2 * ρ - 1) * Real.exp (-(r / Real.sqrt 2)) *
                  ((1 / ρ) * r ^ (2 : ℝ) + (1 / ρ + Real.log t)) =
                (1 / ρ) * (r ^ (2 * ρ + 1) * Real.exp (-(r / Real.sqrt 2))) +
                  (1 / ρ + Real.log t) * (r ^ (2 * ρ - 1) * Real.exp (-(r / Real.sqrt 2))) by
                rw [← hcomb2]; ring]
            gcongr
        _ = _ := by ring
  have hfinal_int : ∫ s in Set.Ioi (1 : ℝ), g_dom s ≤
      C0 / (lam ^ σ * (t ^ ρ) ^ 2) * (max I1 I2 + 1) * (1 / ρ + Real.log t) := by
    refine hrpow_bound.trans ?_
    calc C0 / (lam ^ σ * (t ^ ρ) ^ 2) * ((1 / ρ) * I1 + Real.log t * I2)
        ≤ C0 / (lam ^ σ * (t ^ ρ) ^ 2) *
            ((1 / ρ) * (max I1 I2 + 1) + Real.log t * (max I1 I2 + 1)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul_of_nonneg_left (by linarith [le_max_left I1 I2]) (by positivity))
              (mul_le_mul_of_nonneg_left (by linarith [le_max_right I1 I2]) hlogt_nn))
            (by positivity)
      _ = _ := by ring
  calc 1 / (2 * Real.pi * lam ^ σ) *
        ‖∫ s in Set.Ioi (1 : ℝ), rayIntegrandDeriv ε lam σ t ρ s‖
      ≤ 1 / (2 * Real.pi * lam ^ σ) *
          (C0 / (lam ^ σ * (t ^ ρ) ^ 2) * (max I1 I2 + 1) * (1 / ρ + Real.log t)) :=
        mul_le_mul_of_nonneg_left (hint_le.trans hfinal_int) (by positivity)
    _ = C0 / (2 * Real.pi) * (max I1 I2 + 1) / (lam ^ σ * t ^ ρ) ^ 2 *
          (1 / ρ + Real.log t) := by
        field_simp [Real.pi_ne_zero, (Real.rpow_pos_of_pos hlam σ).ne',
          (Real.rpow_pos_of_pos (zero_lt_one.trans ht) ρ).ne']

/-- Lemma 3.1 (`main.tex:323-356`), upper ray $f_+(\rho)$. -/
theorem norm_deriv_hankelRayPlus_le :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      ‖deriv (hankelRayPlus lam σ t) ρ‖ ≤ C / (lam ^ σ * t ^ ρ) ^ 2 * (1 / ρ + Real.log t) := by
  obtain ⟨C, hC, h⟩ := differentiableAt_and_norm_deriv_hankelRay (ε := 1) (Or.inl rfl)
  refine ⟨C, hC, fun hlam ht hρ0 hρ1 ↦ ?_⟩
  rw [hankelRayPlus_eq]; exact (h hlam ht hρ0 hρ1).2

/-- Lemma 3.1 (`main.tex:323-356`), lower ray $f_-(\rho)$. -/
theorem norm_deriv_hankelRayMinus_le :
    ∃ C > 0, ∀ {lam σ t ρ : ℝ}, 0 < lam → 1 < t → 0 < ρ → ρ < 1 →
      ‖deriv (hankelRayMinus lam σ t) ρ‖ ≤ C / (lam ^ σ * t ^ ρ) ^ 2 * (1 / ρ + Real.log t) := by
  obtain ⟨C, hC, h⟩ := differentiableAt_and_norm_deriv_hankelRay (ε := -1) (Or.inr rfl)
  refine ⟨C, hC, fun hlam ht hρ0 hρ1 ↦ ?_⟩
  rw [hankelRayMinus_eq]; exact (h hlam ht hρ0 hρ1).2

/-- Real differentiability of $\rho \mapsto f_+(\rho)$ on $(0, 1)$ for $t > 1$. -/
lemma differentiableAt_hankelRayPlus {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableAt ℝ (hankelRayPlus lam σ t) ρ := by
  obtain ⟨_, _, h⟩ := differentiableAt_and_norm_deriv_hankelRay (ε := 1) (Or.inl rfl)
  rw [hankelRayPlus_eq]; exact (h hlam ht hρ0 hρ1).1

/-- Real differentiability of $\rho \mapsto f_-(\rho)$ on $(0, 1)$ for $t > 1$. -/
lemma differentiableAt_hankelRayMinus {lam σ t ρ : ℝ}
    (hlam : 0 < lam) (ht : 1 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    DifferentiableAt ℝ (hankelRayMinus lam σ t) ρ := by
  obtain ⟨_, _, h⟩ := differentiableAt_and_norm_deriv_hankelRay (ε := -1) (Or.inr rfl)
  rw [hankelRayMinus_eq]; exact (h hlam ht hρ0 hρ1).1

end HankelRayEstimates

end Papers.arxiv_2404_10403
