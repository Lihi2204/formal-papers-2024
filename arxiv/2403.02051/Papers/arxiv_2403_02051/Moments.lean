/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umut Şimşekli, Mert Gürbüzbalaban, Sinan
   Yıldırım, Lingjiong Zhu, "Privacy of SGD under Gaussian or Heavy-Tailed Noise: Guarantees
   without Gradient Clipping", arXiv:2403.02051 (v1), https://arxiv.org/abs/2403.02051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02051.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Moments, Characteristic Functions, and Gamma Ratio Bounds for Stable and Gaussian Noise

Establishes negative and positive fractional moments of the one-sided $(\alpha / 2)$-stable
subordinator (`C_2`, `C_3`), radial moments of isotropic and standard Gaussians (`C(p)`), the
characteristic function and exact fractional moments of `isotropicStableLaw` and `scaledNoiseLaw`
(Eq. (10), Deng et al. (2019, Lemma 4.2)), and Gautschi's inequality with its
half-dimension Gamma ratio bound (Footnote 2 of `arXiv:2403.02051v1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_02051

/-! ### 1. Negative and Positive Moments of the Stable Subordinator -/

section SubordinatorMoments

private lemma integrableOn_exp_neg_mul_stableSubDensity {α t u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(u * s)) * stableSubDensity α t s) (Ioi 0) volume := by
  have hm : Measurable (fun s : ℝ ↦ Real.exp (-(u * s)) * stableSubDensity α t s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_stableSubDensity α t)
  refine (integrableOn_stableSubDensity α t).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α t s))]
  exact mul_le_of_le_one_left (stableSubDensity_nonneg α t s)
    (Real.exp_le_one_iff.mpr (by nlinarith [hu, hs.le]))

private lemma lintegral_ofReal_const_mul_integral_Ioi_stableSubDensity {α t C : ℝ}
    (hC : 0 ≤ C) (k : ℝ → ℝ → ℝ) (hm : Measurable (fun p : ℝ × ℝ ↦ k p.2 p.1))
    (hnn : ∀ u s, 0 < u → 0 < s → 0 ≤ k u s)
    (hint_u : ∀ s, 0 < s → IntegrableOn (fun u ↦ k u s) (Ioi 0) volume) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (C * (∫ u in Ioi 0, k u s) * stableSubDensity α t s) =
      ENNReal.ofReal C * ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (k u s * stableSubDensity α t s) := by
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (k p.2 p.1 * stableSubDensity α t p.1)) :=
    (hm.mul ((measurable_stableSubDensity α t).comp measurable_fst)).ennreal_ofReal
  rw [← lintegral_lintegral_swap hm2.aemeasurable,
    ← lintegral_const_mul _ hm2.lintegral_prod_right']
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [mul_assoc, ← integral_mul_const, ENNReal.ofReal_mul hC,
    ofReal_integral_eq_lintegral_ofReal ((hint_u s hs).mul_const (stableSubDensity α t s))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (hnn u s hu hs) (stableSubDensity_nonneg α t s))]

/-- Integrability of negative power moments $s^{-r}$ ($r > 0$) against `stableSubDensity`. -/
theorem integrableOn_rpow_neg_stableSubDensity {α t r : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-r) * stableSubDensity α t s) (Ioi 0) volume :=
  integrableOn_rpow_neg_mul_stableSubDensity hα0 hα2 ht hr

/-- Explicit formula for the negative power moments of the $(\alpha / 2)$-stable subordinator:
$\int_0^\infty s^{-r}\,\eta_\alpha(t, s)\,ds =
t^{-2r/\alpha} \Gamma(1 + 2r / \alpha) / \Gamma(1 + r)$. -/
theorem integral_rpow_neg_stableSubDensity {α t r : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hr : 0 < r) :
    ∫ s in Ioi (0 : ℝ), s ^ (-r) * stableSubDensity α t s =
      t ^ (-(2 * r / α)) * Real.Gamma (1 + 2 * r / α) / Real.Gamma (1 + r) := by
  have hΓpos : 0 < Real.Gamma r := Real.Gamma_pos_of_pos hr
  let k : ℝ → ℝ → ℝ := fun u s ↦ u ^ (r - 1) * Real.exp (-(u * s))
  have hΓ_u : ∀ s : ℝ, 0 < s → ∫ u in Ioi (0 : ℝ), k u s = (1 / s) ^ r * Real.Gamma r :=
    fun s hs ↦ by simpa only [k, mul_comm _ s] using Real.integral_rpow_mul_exp_neg_mul_Ioi hr hs
  have htonelli : ENNReal.ofReal (∫ s in Ioi (0 : ℝ), s ^ (-r) * stableSubDensity α t s) =
      ENNReal.ofReal (Real.Gamma r)⁻¹ * ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (k u s * stableSubDensity α t s) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_neg_stableSubDensity hα0 hα2 ht hr)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
          mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α t s)),
      ← lintegral_ofReal_const_mul_integral_Ioi_stableSubDensity (inv_nonneg.mpr hΓpos.le) k
        ((measurable_snd.pow_const (r - 1)).mul
          (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg))
        (fun u _ hu _ ↦ mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
        (fun s hs ↦ Integrable.of_integral_ne_zero (by rw [hΓ_u s hs]; positivity))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hΓ_u s hs, one_div, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    congr 1; field_simp [hΓpos.ne']
  have hinner : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (k u s * stableSubDensity α t s)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (r - 1) * Real.exp (-(t * u ^ (α / 2)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_s : Measurable (fun s : ℝ ↦ Real.exp (-(u * s)) * stableSubDensity α t s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity α t)
    have hmul : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (k u s * stableSubDensity α t s) =
        ENNReal.ofReal (u ^ (r - 1)) * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(u * s)) * stableSubDensity α t s) := by
      rw [← lintegral_const_mul _ hm_s.ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp only [k, mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_mul_stableSubDensity hu.le)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg α t s)),
      laplace_stableSubDensity hα0 hα2 ht hu.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  have houter_val : ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(t * u ^ (α / 2))) =
      t ^ (-(2 * r / α)) * (2 / α) * Real.Gamma (2 * r / α) := by
    have h0 := integral_rpow_mul_exp_neg_mul_rpow (p := α / 2) (q := r - 1) (b := t)
      (by positivity) (by linarith) ht
    rw [show r - 1 + 1 = r by ring, show -r / (α / 2) = -(2 * r / α) by ring,
      show 1 / (α / 2) = 2 / α by ring, show r / (α / 2) = 2 * r / α by ring] at h0
    simpa only [neg_mul] using h0
  rw [hinner, ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [houter_val]; positivity))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le),
    houter_val, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓpos.le)] at htonelli
  have hlhs_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), s ^ (-r) * stableSubDensity α t s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α t s)
  rw [(ENNReal.ofReal_eq_ofReal_iff hlhs_nn (by positivity)).mp htonelli,
    show 1 + 2 * r / α = 2 * r / α + 1 by ring, Real.Gamma_add_one (by positivity),
    show 1 + r = r + 1 by ring, Real.Gamma_add_one hr.ne']
  field_simp [hΓpos.ne', hα0.ne', hr.ne']

/-- Specialization at $t = 1, r = 1 / 2$ matching $C_2$ in Eq. (34). -/
theorem integral_neg_half_stableSubDensity {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2 : ℝ)) * stableSubDensity α 1 s =
      (2 / Real.sqrt Real.pi) * Real.Gamma (1 + 1 / α) := by
  have h := integral_rpow_neg_stableSubDensity hα0 hα2 one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.one_rpow, one_mul, show 1 + 2 * (1 / 2 : ℝ) / α = 1 + 1 / α by ring,
    show 1 + (1 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq] at h
  rw [h]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Specialization at $t = 1, r = (1 - p) / 2$ ($p \in (0, 1)$) matching $C_3$ in Eq. (35). -/
theorem integral_sub_half_stableSubDensity {α p : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ s in Ioi (0 : ℝ), s ^ ((p - 1) / 2) * stableSubDensity α 1 s =
      Real.Gamma ((1 + α - p) / α) / Real.Gamma ((3 - p) / 2) := by
  have h := integral_rpow_neg_stableSubDensity hα0 hα2 one_pos
    (by linarith [hp.2] : 0 < (1 - p) / 2)
  have harg1 : 1 + 2 * ((1 - p) / 2) / α = (1 + α - p) / α := by field_simp [hα0.ne']; ring
  rwa [show -((1 - p) / 2) = (p - 1) / 2 by ring, Real.one_rpow, one_mul, harg1,
    show 1 + (1 - p) / 2 = (3 - p) / 2 by ring] at h

private lemma lintegral_ofReal_rpow_pos_stableSubDensity {α t q : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hq0 : 0 < q) (hqα : q < α / 2) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ q * stableSubDensity α t s) =
      ENNReal.ofReal (t ^ (2 * q / α) * Real.Gamma (1 - 2 * q / α) / Real.Gamma (1 - q)) := by
  have hq1 : q < 1 := by linarith
  have hG1q_pos : 0 < Real.Gamma (1 - q) := Real.Gamma_pos_of_pos (by linarith)
  have hG2q_pos : 0 < Real.Gamma (1 - 2 * q / α) :=
    Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; linarith)
  let k : ℝ → ℝ → ℝ := fun u s ↦ u ^ (-(q + 1)) * (1 - Real.exp (-(u * s)))
  have hval_u : ∀ s : ℝ, 0 < s → ∫ u in Ioi (0 : ℝ), k u s = s ^ q * (Real.Gamma (1 - q) / q) :=
    fun s hs ↦ by simpa only [k, div_one, Real.rpow_one, mul_comm s] using
      TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (p := 1) hs hq0 hq1
  have hswap : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ q * stableSubDensity α t s) =
      ENNReal.ofReal (q / Real.Gamma (1 - q)) * ∫⁻ u in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (k u s * stableSubDensity α t s) := by
    rw [← lintegral_ofReal_const_mul_integral_Ioi_stableSubDensity (div_nonneg hq0.le hG1q_pos.le)
      k ((measurable_snd.pow_const (-(q + 1))).mul
        (measurable_const.sub (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)))
      (fun u s hu hs ↦ mul_nonneg (Real.rpow_nonneg hu.le _)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hs.le]))))
      (fun s hs ↦ Integrable.of_integral_ne_zero (by rw [hval_u s hs]; positivity))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [hval_u s hs]; congr 2; field_simp [hq0.ne', hG1q_pos.ne']
  have hinner_u : ∀ u ∈ Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (k u s * stableSubDensity α t s) =
        ENNReal.ofReal (u ^ (-(q + 1)) * (1 - Real.exp (-((t ^ (2 / α) * u) ^ (α / 2))))) := by
    intro u hu
    have heq : (fun s : ℝ ↦ (1 - Real.exp (-(u * s))) * stableSubDensity α t s) =
        fun s ↦ stableSubDensity α t s - Real.exp (-(u * s)) * stableSubDensity α t s := by
      ext s; ring
    have hm_s : Measurable (fun s : ℝ ↦ (1 - Real.exp (-(u * s))) * stableSubDensity α t s) :=
      (measurable_const.sub (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).measurable).mul (measurable_stableSubDensity α t)
    have hmul : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (k u s * stableSubDensity α t s) =
        ENNReal.ofReal (u ^ (-(q + 1))) * ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.exp (-(u * s))) * stableSubDensity α t s) := by
      rw [← lintegral_const_mul _ hm_s.ennreal_ofReal]
      exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp only [k, mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    have hval_s : ∫ s in Ioi (0 : ℝ), (1 - Real.exp (-(u * s))) * stableSubDensity α t s =
        1 - Real.exp (-((t ^ (2 / α) * u) ^ (α / 2))) := by
      rw [heq, integral_sub (integrableOn_stableSubDensity α t)
          (integrableOn_exp_neg_mul_stableSubDensity hu.le),
        setIntegral_stableSubDensity_Ioi hα0 hα2 ht, laplace_stableSubDensity hα0 hα2 ht hu.le]
      congr 2
      rw [Real.mul_rpow (Real.rpow_pos_of_pos ht _).le hu.le, ← Real.rpow_mul ht.le,
        show 2 / α * (α / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one]
    rw [hmul, ← ofReal_integral_eq_lintegral_ofReal
        (heq ▸ (integrableOn_stableSubDensity α t).sub
          (integrableOn_exp_neg_mul_stableSubDensity hu.le))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
          mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hs.le])))
            (stableSubDensity_nonneg α t s)),
      hval_s, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  have houter_val : ∫ u in Ioi (0 : ℝ),
        u ^ (-(q + 1)) * (1 - Real.exp (-((t ^ (2 / α) * u) ^ (α / 2)))) =
      t ^ (2 * q / α) * (Real.Gamma (1 - 2 * q / α) / q) := by
    have h0 := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (p := α / 2) (q := q)
      (s := t ^ (2 / α)) (Real.rpow_pos_of_pos ht _) hq0 hqα
    rwa [← Real.rpow_mul ht.le, show 2 / α * q = 2 * q / α by ring,
      show q / (α / 2) = 2 * q / α by ring] at h0
  rw [hswap, setLIntegral_congr_fun measurableSet_Ioi hinner_u,
    ← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [houter_val]; positivity))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg hu.le _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg
            (mul_nonneg (Real.rpow_pos_of_pos ht _).le hu.le) _))))),
    houter_val, ← ENNReal.ofReal_mul (div_nonneg hq0.le hG1q_pos.le)]
  congr 1; field_simp [hq0.ne', hG1q_pos.ne']

/-- Integrability of positive fractional moments $s^q$ ($0 < q < \alpha / 2$) against
`stableSubDensity` on $(0, \infty)$. -/
theorem integrableOn_rpow_pos_stableSubDensity {α t q : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hq0 : 0 < q) (hqα : q < α / 2) :
    IntegrableOn (fun s : ℝ ↦ s ^ q * stableSubDensity α t s) (Ioi 0) volume := by
  refine ⟨((measurable_id.pow_const q).mul (measurable_stableSubDensity α t)).aestronglyMeasurable,
    ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α t s)),
    lintegral_ofReal_rpow_pos_stableSubDensity hα0 hα2 ht hq0 hqα]
  exact ENNReal.ofReal_lt_top

/-- Explicit formula for the positive fractional moments ($0 < q < \alpha / 2$) of the
$(\alpha / 2)$-stable subordinator:
$\int_0^\infty s^q\,\eta_\alpha(t, s)\,ds =
t^{2q / \alpha} \Gamma(1 - 2q / \alpha) / \Gamma(1 - q)$. -/
theorem integral_rpow_pos_stableSubDensity {α t q : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hq0 : 0 < q) (hqα : q < α / 2) :
    ∫ s in Ioi (0 : ℝ), s ^ q * stableSubDensity α t s =
      t ^ (2 * q / α) * Real.Gamma (1 - 2 * q / α) / Real.Gamma (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have h2q : 0 < 1 - 2 * q / α := by rw [sub_pos, div_lt_one hα0]; linarith
  have hl := lintegral_ofReal_rpow_pos_stableSubDensity hα0 hα2 ht hq0 hqα
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_pos_stableSubDensity hα0 hα2 ht hq0 hqα)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α t s))] at hl
  have hlhs_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), s ^ q * stableSubDensity α t s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (stableSubDensity_nonneg α t s)
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn (by positivity)).mp hl

end SubordinatorMoments

/-! ### 2. Radial Moments of Multivariate and Standard Gaussians -/

section GaussianMoments

private lemma dotProduct_smul_one_mulVec {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (c • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec u.ofLp = c * ‖u‖ ^ 2 := by
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma map_norm_sq_stdGaussian (d : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure d := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘ WithLp.toLp 2 =
      fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 := by ext y; simp [EuclideanSpace.real_norm_sq_eq]
  rw [hcomp]
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) 1

private lemma norm_rpow_eq_norm_sq_rpow {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (q : ℝ) :
    ‖x‖ ^ q = (‖x‖ ^ 2) ^ (q / 2) := by
  by_cases hx : ‖x‖ = 0
  · by_cases hq : q = 0 <;> simp [hx, hq, div_eq_zero_iff]
  · rw [← Real.rpow_two ‖x‖, ← Real.rpow_mul (norm_nonneg x)]; congr 1; ring

private lemma norm_smul_rpow_eq_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖c • x‖ ^ p) = fun x ↦ c ^ p * ‖x‖ ^ p := by
  ext x; rw [norm_smul, Real.norm_of_nonneg hc, Real.mul_rpow hc (norm_nonneg x)]

private lemma multivariateGaussian_zero_smul_one_eq_map_stdGaussian {d : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (√v • ·) := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hS : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul hv
  rw [charFun_multivariateGaussian hS u, charFun_map_smul, charFun_stdGaussian,
    dotProduct_smul_one_mulVec, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1; rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt hv]; push_cast; ring

/-- Integrability of `‖x‖ ^ q` under `stdGaussian (EuclideanSpace ℝ (Fin d))` for $d \ge 1$ and
$q > -d$. -/
theorem integrable_rpow_norm_stdGaussian {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : -(d : ℝ) < q) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simp_rw [norm_rpow_eq_norm_sq_rpow]
  change Integrable ((fun r : ℝ ↦ r ^ (q / 2)) ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) _
  rw [← integrable_map_measure ((measurable_id'.pow_const (q / 2)).aestronglyMeasurable)
      (by fun_prop), map_norm_sq_stdGaussian]
  exact (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hdpos (q / 2)).mpr (by linarith)

/-- Radial moment of the standard Gaussian on $\mathbb{R}^d$ ($d \ge 1, q > -d$):
$\mathbb{E}[\|G\|^q] = 2^{q / 2} \Gamma((d + q) / 2) / \Gamma(d / 2)$. -/
theorem integral_rpow_norm_stdGaussian {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : -(d : ℝ) < q) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 ^ (q / 2) * Real.Gamma (((d : ℝ) + q) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  simp_rw [norm_rpow_eq_norm_sq_rpow]
  rw [← integral_map (φ := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (f := fun r : ℝ ↦ r ^ (q / 2)) (by fun_prop)
      ((measurable_id.pow_const (q / 2)).aestronglyMeasurable),
    map_norm_sq_stdGaussian,
    TauCeti.Probability.integral_rpow_chiSquaredMeasure hdpos (by linarith),
    show (d : ℝ) / 2 + q / 2 = ((d : ℝ) + q) / 2 by ring]

/-- Integrability of `‖x‖ ^ q` under $\mathcal{N}(0, v I_d)$ for $d \ge 1, v > 0, q > -d$. -/
theorem integrable_rpow_norm_multivariateGaussian_smul_one {d : ℕ} (hd : 1 ≤ d) {v q : ℝ}
    (hv : 0 < v) (hq : -(d : ℝ) < q) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (v • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  rw [multivariateGaussian_zero_smul_one_eq_map_stdGaussian hv.le,
    integrable_map_measure ((measurable_norm.pow_const q).aestronglyMeasurable) (by fun_prop)]
  change Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖√v • x‖ ^ q) _
  rw [norm_smul_rpow_eq_nonneg (Real.sqrt_nonneg v)]
  exact (integrable_rpow_norm_stdGaussian hd hq).const_mul _

/-- Exact $q$-th radial moment of $\mathcal{N}(0, v I_d)$ ($d \ge 1, v > 0, q > -d$):
$\mathbb{E}[\|X\|^q] = (2 v)^{q / 2} \Gamma((d + q) / 2) / \Gamma(d / 2)$. -/
theorem integral_rpow_norm_multivariateGaussian_smul_one {d : ℕ} (hd : 1 ≤ d) {v q : ℝ}
    (hv : 0 < v) (hq : -(d : ℝ) < q) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (v • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      (2 * v) ^ (q / 2) * Real.Gamma (((d : ℝ) + q) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [multivariateGaussian_zero_smul_one_eq_map_stdGaussian hv.le,
    integral_map (by fun_prop) ((measurable_norm.pow_const q).aestronglyMeasurable),
    norm_smul_rpow_eq_nonneg (Real.sqrt_nonneg v), integral_const_mul,
    integral_rpow_norm_stdGaussian hd hq, ← mul_div_assoc, ← mul_assoc, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hv.le, show (1 / 2 : ℝ) * q = q / 2 by ring,
    ← Real.mul_rpow hv.le two_pos.le, mul_comm v 2]

/-- Constant $C(p) = \mathbb{E}[\|G\|^{2p}] = 2^p \Gamma(p + d / 2) / \Gamma(d / 2)$ from
Eq. (32) for $d \ge 1$ and $p > -d / 2$. -/
theorem integral_two_mul_rpow_norm_stdGaussian {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
    (hp : -(d : ℝ) / 2 < p) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ (2 * p) ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      2 ^ p * Real.Gamma (p + (d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [integral_rpow_norm_stdGaussian hd (by linarith), show 2 * p / 2 = p by ring,
    show ((d : ℝ) + 2 * p) / 2 = p + (d : ℝ) / 2 by ring]

private lemma multivariateGaussian_eq_map_add {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) :
    multivariateGaussian m S = (multivariateGaussian 0 S).map (fun x ↦ m + x) := by
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_multivariateGaussian hS u, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hsplit : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (((⟪m + x, u⟫ : ℝ) : ℂ) * Complex.I)) =
      fun x ↦ Complex.exp (((⟪m, u⟫ : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((⟪x, u⟫ : ℝ) : ℂ) * Complex.I) := by
    ext x; rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hsplit, integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hS u]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1; rw [real_inner_comm m u]; ring

/-- Shifted radial moment $\mathbb{E}_{Y \sim \mathcal{N}(m, v I_d)}[\|Y - m\|^q]$ ($d \ge 1$,
$v > 0$, $q > -d$). -/
theorem integral_rpow_norm_sub_multivariateGaussian_smul_one {d : ℕ} (hd : 1 ≤ d)
    (m : EuclideanSpace ℝ (Fin d)) {v q : ℝ} (hv : 0 < v) (hq : -(d : ℝ) < q) :
    ∫ y : EuclideanSpace ℝ (Fin d), ‖y - m‖ ^ q ∂
        (multivariateGaussian m (v • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      (2 * v) ^ (q / 2) * Real.Gamma (((d : ℝ) + q) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hS : (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul hv.le
  rw [multivariateGaussian_eq_map_add m hS, integral_map (f := fun y ↦ ‖y - m‖ ^ q) (by fun_prop)
      ((measurable_id'.sub_const m).norm.pow_const q).aestronglyMeasurable]
  simpa only [add_sub_cancel_left] using integral_rpow_norm_multivariateGaussian_smul_one hd hv hq

end GaussianMoments

/-! ### 3. Characteristic Function and Moments of Isotropic α-Stable Noise -/

section IsotropicStableMoments

private def isotropicGaussKernel (d : ℕ) (s : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ))

private lemma measurable_isotropicGaussKernel (d : ℕ) : Measurable (isotropicGaussKernel d) :=
  measurable_multivariateGaussian.comp (measurable_const.prodMk (by fun_prop))

private lemma ae_nonneg_stableSubMeasure {α t : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    ∀ᵐ s ∂(stableSubMeasure α t), 0 ≤ s := by
  rw [ae_iff]
  convert stableSubMeasure_Iio_zero hα0 hα2 t using 2
  ext s; simp [not_le]

private lemma two_mul_two_mul_rpow {s p : ℝ} (hs : 0 ≤ s) :
    (2 * (2 * s)) ^ (p / 2) = 2 ^ p * s ^ (p / 2) := by
  rw [show (2 : ℝ) * (2 * s) = 2 ^ 2 * s by ring, Real.mul_rpow (by positivity) hs,
    ← Real.rpow_two 2, ← Real.rpow_mul two_pos.le, show (2 : ℝ) * (p / 2) = p by ring]

private lemma integrable_rpow_pos_stableSubMeasure {α t q : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht : 0 < t) (hq0 : 0 < q) (hqα : q < α / 2) :
    Integrable (fun s : ℝ ↦ s ^ q) (stableSubMeasure α t) := by
  rw [stableSubMeasure_eq_withDensity hα0 hα2 ht,
    integrable_withDensity_iff_integrable_smul'
      (measurable_stableSubDensity α t).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun s : ℝ ↦ (ENNReal.ofReal (stableSubDensity α t s)).toReal • s ^ q) =
      (Ioi (0 : ℝ)).indicator (fun s ↦ s ^ q * stableSubDensity α t s) := by
    ext s
    rw [ENNReal.toReal_ofReal (stableSubDensity_nonneg α t s), smul_eq_mul, mul_comm]
    by_cases hs : 0 < s
    · simp [hs]
    · simp [hs, stableSubDensity_of_nonpos_right hα0 hα2 t (not_lt.mp hs)]
  rw [heq, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_rpow_pos_stableSubDensity hα0 hα2 ht hq0 hqα

private lemma integral_rpow_norm_isotropicGaussKernel_ae {d : ℕ} (hd : 1 ≤ d) {α t p : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hp0 : 0 < p) :
    (fun s : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ p ∂(isotropicGaussKernel d s)) =ᵐ[
        stableSubMeasure α t]
      fun s ↦ (2 ^ p * Real.Gamma (((d : ℝ) + p) / 2) / Real.Gamma ((d : ℝ) / 2)) *
        s ^ (p / 2) := by
  have hdpos : -(d : ℝ) < p := by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
  filter_upwards [ae_nonneg_stableSubMeasure hα0 hα2] with s hs
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [isotropicGaussKernel, TauCeti.Probability.multivariateGaussian_zero_right,
      Real.zero_rpow (half_pos hp0).ne', Real.zero_rpow hp0.ne']
  · rw [isotropicGaussKernel, integral_rpow_norm_multivariateGaussian_smul_one hd
        (by positivity : 0 < 2 * s) hdpos, two_mul_two_mul_rpow hs_pos.le]
    ring

/-- Characteristic function of `isotropicStableLaw d α t` for $0 < \alpha \le 2$ and $t > 0$
(Eq. (10)): $\mathbb{E}[\exp(i \langle u, Y \rangle)] = \exp(-t \|u\|^\alpha)$. -/
theorem charFun_isotropicStableLaw (d : ℕ) {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) (ht : 0 < t)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (isotropicStableLaw d α t) u = Complex.exp (-((t * ‖u‖ ^ α : ℝ) : ℂ)) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · have hS : ((2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosDef.one.posSemidef.smul (by positivity)
    rw [isotropicStableLaw_two ht, charFun_multivariateGaussian hS u, dotProduct_smul_one_mulVec]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 1; rw [Real.rpow_two]; push_cast; ring
  · rw [isotropicStableLaw_eq_bind_subordinator hα0 hαlt ht, charFun_apply]
    have hbind_prob : IsProbabilityMeasure ((stableSubMeasure α t).bind (isotropicGaussKernel d)) :=
      by change IsProbabilityMeasure ((stableSubMeasure α t).bind
          (fun s ↦ multivariateGaussian 0 ((2 * s) • 1)))
         rw [← isotropicStableLaw_eq_bind_subordinator hα0 hαlt ht]; infer_instance
    have hf_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (((⟪y, u⟫ : ℝ) : ℂ) * Complex.I))
        ((stableSubMeasure α t).bind (isotropicGaussKernel d)) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by simp)
    change ∫ y, Complex.exp (((⟪y, u⟫ : ℝ) : ℂ) * Complex.I)
        ∂((stableSubMeasure α t).bind (isotropicGaussKernel d)) = _
    rw [Measure.integral_bind (measurable_isotropicGaussKernel d).aemeasurable hf_int]
    have hcongr : (fun s : ℝ ↦ ∫ y, Complex.exp (((⟪y, u⟫ : ℝ) : ℂ) * Complex.I)
          ∂(isotropicGaussKernel d s)) =ᵐ[stableSubMeasure α t]
        fun s ↦ ((Real.exp (-(‖u‖ ^ 2 * s)) : ℝ) : ℂ) := by
      filter_upwards [ae_nonneg_stableSubMeasure hα0 hαlt] with s hs
      have hS : ((2 * s) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
        Matrix.PosDef.one.posSemidef.smul (by positivity)
      rw [← charFun_apply, isotropicGaussKernel, charFun_multivariateGaussian hS u,
        dotProduct_smul_one_mulVec]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [integral_congr_ae hcongr, integral_complex_ofReal,
      integral_stableSubMeasure_eq_setIntegral hα0 hαlt ht,
      laplace_stableSubDensity hα0 hαlt ht (sq_nonneg ‖u‖), Complex.ofReal_exp]
    congr 2
    rw [← Real.rpow_two ‖u‖, ← Real.rpow_mul (norm_nonneg u),
      show (2 : ℝ) * (α / 2) = α by ring, Complex.ofReal_neg]

/-- Integrability of `‖y‖ ^ p` under `isotropicStableLaw d α t` ($d \ge 1, 0 < \alpha < 2, t > 0,
0 \le p < \alpha$). -/
theorem integrable_rpow_norm_isotropicStableLaw {d : ℕ} (hd : 1 ≤ d) {α t p : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) (hp0 : 0 ≤ p) (hpα : p < α) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ p) (isotropicStableLaw d α t) := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simpa only [Real.rpow_zero] using integrable_const (1 : ℝ)
  · have hdpos : -(d : ℝ) < p := by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
    rw [isotropicStableLaw_eq_bind_subordinator hα0 hα2 ht]
    change Integrable (fun y ↦ ‖y‖ ^ p) ((stableSubMeasure α t).bind (isotropicGaussKernel d))
    rw [Measure.integrable_bind_iff (measurable_isotropicGaussKernel d)
      (measurable_norm.pow_const p).aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_nonneg_stableSubMeasure hα0 hα2] with s hs
      rcases hs.eq_or_lt with rfl | hs_pos
      · simp [isotropicGaussKernel, TauCeti.Probability.multivariateGaussian_zero_right,
          integrable_dirac]
      · exact integrable_rpow_norm_multivariateGaussian_smul_one hd
          (by positivity : 0 < 2 * s) hdpos
    · have hcongr : (fun s : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d), ‖‖y‖ ^ p‖
            ∂(isotropicGaussKernel d s)) =ᵐ[stableSubMeasure α t]
          fun s ↦ (2 ^ p * Real.Gamma (((d : ℝ) + p) / 2) / Real.Gamma ((d : ℝ) / 2)) *
            s ^ (p / 2) := by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)] using
          integral_rpow_norm_isotropicGaussKernel_ae (t := t) hd hα0 hα2 hp_pos
      rw [integrable_congr hcongr]
      exact (integrable_rpow_pos_stableSubMeasure hα0 hα2 ht (half_pos hp_pos)
        (div_lt_div_of_pos_right hpα two_pos)).const_mul _

/-- Exact $p$-th absolute moment of `isotropicStableLaw` (Deng et al., 2019, Lemma 4.2). -/
theorem integral_rpow_norm_isotropicStableLaw {d : ℕ} (hd : 1 ≤ d) {α t p : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ht : 0 < t) (hp0 : 0 ≤ p) (hpα : p < α) :
    ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ p ∂(isotropicStableLaw d α t) =
      t ^ (p / α) * 2 ^ p * Real.Gamma (1 - p / α) * Real.Gamma (((d : ℝ) + p) / 2) /
        (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2)) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases hp0.eq_or_lt with rfl | hp_pos
  · simp [(Real.Gamma_pos_of_pos (half_pos hdpos)).ne']
  · have hint := integrable_rpow_norm_isotropicStableLaw hd hα0 hα2 ht hp0 hpα
    rw [isotropicStableLaw_eq_bind_subordinator hα0 hα2 ht] at hint ⊢
    change ∫ y, ‖y‖ ^ p ∂((stableSubMeasure α t).bind (isotropicGaussKernel d)) = _
    rw [Measure.integral_bind (measurable_isotropicGaussKernel d).aemeasurable hint,
      integral_congr_ae (integral_rpow_norm_isotropicGaussKernel_ae hd hα0 hα2 hp_pos),
      integral_const_mul, integral_stableSubMeasure_eq_setIntegral hα0 hα2 ht,
      integral_rpow_pos_stableSubDensity hα0 hα2 ht (half_pos hp_pos)
        (div_lt_div_of_pos_right hpα two_pos),
      show 2 * (p / 2) / α = p / α by ring]
    ring

/-- Integrability of `‖ξ‖ ^ p` under `scaledNoiseLaw d α σ` ($d \ge 1, 0 < \alpha \le 2,
0 \le p < \alpha$). -/
theorem integrable_rpow_norm_scaledNoiseLaw {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hp0 : 0 ≤ p) (hpα : p < α) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ p) (scaledNoiseLaw d α σ) := by
  rw [scaledNoiseLaw_def,
    integrable_map_measure ((measurable_norm.pow_const p).aestronglyMeasurable) (by fun_prop)]
  have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖σ • ξ‖ ^ p) = fun ξ ↦ |σ| ^ p * ‖ξ‖ ^ p := by
    ext ξ; rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg σ) (norm_nonneg ξ)]
  change Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖σ • ξ‖ ^ p) (isotropicStableLaw d α 1)
  rw [heq]
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [isotropicStableLaw_two one_pos]
    exact (integrable_rpow_norm_multivariateGaussian_smul_one hd (by norm_num : (0 : ℝ) < 2 * 1)
      (by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)])).const_mul _
  · exact (integrable_rpow_norm_isotropicStableLaw hd hα0 hαlt one_pos hp0 hpα).const_mul _

/-- Integrability of `‖ξ‖ ^ p` under `scaledNoiseLaw d 2 σ` for all $d \ge 1$ and $p \ge 0$. -/
theorem integrable_rpow_norm_scaledNoiseLaw_two {d : ℕ} (hd : 1 ≤ d) {σ p : ℝ} (hp0 : 0 ≤ p) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ p) (scaledNoiseLaw d 2 σ) := by
  rw [scaledNoiseLaw_two]
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp [TauCeti.Probability.multivariateGaussian_zero_right, integrable_dirac]
  · exact integrable_rpow_norm_multivariateGaussian_smul_one hd (by positivity)
      (by linarith [(Nat.cast_pos.mpr hd : (0 : ℝ) < d)])

/-- Exact $p$-th absolute moment of `scaledNoiseLaw d α σ` for $0 < \alpha < 2$. -/
theorem integral_rpow_norm_scaledNoiseLaw_of_lt_two {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hσ : 0 ≤ σ) (hp0 : 0 ≤ p) (hpα : p < α) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ p ∂(scaledNoiseLaw d α σ) =
      σ ^ p * 2 ^ p * Real.Gamma (1 - p / α) * Real.Gamma (((d : ℝ) + p) / 2) /
        (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2)) := by
  rw [integral_scaledNoiseLaw d α σ ((measurable_norm.pow_const p).aestronglyMeasurable),
    norm_smul_rpow_eq_nonneg hσ, integral_const_mul,
    integral_rpow_norm_isotropicStableLaw hd hα0 hα2 one_pos hp0 hpα, Real.one_rpow, one_mul]
  ring

/-- Exact $p$-th absolute moment of the Gaussian scaled noise law `scaledNoiseLaw d 2 σ`. -/
theorem integral_rpow_norm_scaledNoiseLaw_two {d : ℕ} (hd : 1 ≤ d) {σ p : ℝ}
    (hσ : 0 ≤ σ) (hp0 : 0 ≤ p) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ p ∂(scaledNoiseLaw d 2 σ) =
      σ ^ p * 2 ^ p * Real.Gamma (((d : ℝ) + p) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [scaledNoiseLaw_two]
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_smul,
      TauCeti.Probability.multivariateGaussian_zero_right, integral_dirac, norm_zero]
    rcases hp0.eq_or_lt with rfl | hp_pos
    · simp [(Real.Gamma_pos_of_pos (half_pos hdpos)).ne']
    · simp [Real.zero_rpow hp_pos.ne']
  · rw [integral_rpow_norm_multivariateGaussian_smul_one hd (by positivity) (by linarith [hdpos]),
      show 2 * (2 * σ ^ 2) = (2 * σ) ^ 2 by ring, ← Real.rpow_two (2 * σ),
      ← Real.rpow_mul (by positivity), show (2 : ℝ) * (p / 2) = p by ring,
      Real.mul_rpow two_pos.le hσ, mul_comm (2 ^ p) (σ ^ p)]

/-- Unified $p$-th absolute moment formula for `scaledNoiseLaw d α σ` ($0 < \alpha \le 2,
0 \le p < \alpha$). -/
theorem integral_rpow_norm_scaledNoiseLaw {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 ≤ σ) (hp0 : 0 ≤ p) (hpα : p < α) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ p ∂(scaledNoiseLaw d α σ) =
      σ ^ p * 2 ^ p * Real.Gamma (1 - p / α) * Real.Gamma (((d : ℝ) + p) / 2) /
        (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2)) := by
  rcases hα2.eq_or_lt with rfl | hαlt
  · rw [integral_rpow_norm_scaledNoiseLaw_two hd hσ hp0]
    field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < 1 - p / 2)).ne']
  · exact integral_rpow_norm_scaledNoiseLaw_of_lt_two hd hα0 hαlt hσ hp0 hpα

end IsotropicStableMoments

/-! ### 4. Gautschi's Inequality and Dimension-Dependent Gamma Ratio Bounds -/

section Gautschi

private lemma weighted_am_gm_rpow_lt {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hw0 : 0 < w) (hw1 : w < 1) :
    a ^ (1 - w) * b ^ w < (1 - w) * a + w * b := by
  have hlog : Real.log a ≠ Real.log b := fun h ↦ hab (Real.log_injOn_pos ha hb h)
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (Real.log b))
    hlog (by linarith : 0 < 1 - w) hw0 (by ring : (1 - w) + w = 1)
  have hlhs : a ^ (1 - w) * b ^ w = Real.exp ((1 - w) • Real.log a + w • Real.log b) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add]
    congr 1; simp only [smul_eq_mul]; ring
  have hrhs : (1 - w) • Real.exp (Real.log a) + w • Real.exp (Real.log b) =
      (1 - w) * a + w * b := by simp only [smul_eq_mul, Real.exp_log ha, Real.exp_log hb]
  simpa only [hlhs, hrhs] using hconv

private lemma weighted_am_gm_rpow {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw0 : 0 < w) (hw1 : w < 1) :
    a ^ (1 - w) * b ^ w ≤ (1 - w) * a + w * b := by
  rcases eq_or_ne a b with rfl | hab
  · rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]; linarith
  · exact (weighted_am_gm_rpow_lt ha hb hab hw0 hw1).le

/-- **Gautschi's inequality**: for $x > 0$ and $s \in (0, 1)$,
$x^{1 - s} < \Gamma(x + 1) / \Gamma(x + s) < (x + 1)^{1 - s}$. -/
theorem gautschi_inequality {x s : ℝ} (hx : 0 < x) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ (1 - s) < Real.Gamma (x + 1) / Real.Gamma (x + s) ∧
      Real.Gamma (x + 1) / Real.Gamma (x + s) < (x + 1) ^ (1 - s) := by
  have hs0 : 0 < s := hs.1
  have hs1 : s < 1 := hs.2
  have hxs : 0 < x + s := by linarith
  have hlower : x ^ (1 - s) < Real.Gamma (x + 1) / Real.Gamma (x + s) := by
    have _ : IsProbabilityMeasure (gammaMeasure x 1) :=
      isProbabilityMeasure_gammaMeasure hx one_pos
    have hint1 : Integrable (fun t : ℝ ↦ t) (gammaMeasure x 1) := by
      simpa only [Real.rpow_one] using
        (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hx one_pos 1).mpr (by linarith)
    have hints : Integrable (fun t : ℝ ↦ t ^ s) (gammaMeasure x 1) :=
      (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hx one_pos s).mpr (by linarith)
    let g : ℝ → ℝ := fun t ↦ (1 - s) * x + s * t - x ^ (1 - s) * t ^ s
    have hpos_int : 0 < ∫ t, g t ∂(gammaMeasure x 1) := by
      rw [integral_pos_iff_support_of_nonneg_ae
        ((TauCeti.Probability.ae_pos_gammaMeasure x 1).mono fun t ht ↦
          sub_nonneg.mpr (weighted_am_gm_rpow hx ht hs0 hs1))
        (((integrable_const ((1 - s) * x)).add (hint1.const_mul s)).sub (hints.const_mul _))]
      have hcompl : gammaMeasure x 1 (Ioi (0 : ℝ))ᶜ = 0 := by
        convert ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure x 1) using 2
        ext t; simp
      have hsum := measure_add_measure_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
        (μ := gammaMeasure x 1)
      rw [hcompl, add_zero, measure_univ] at hsum
      have hdiff : gammaMeasure x 1 (Ioi (0 : ℝ) \ {x}) = 1 := by
        rw [measure_sdiff_null (measure_singleton x), hsum]
      have hsupp : Ioi (0 : ℝ) \ {x} ⊆ Function.support g := fun t ht ↦
        (sub_pos.mpr (weighted_am_gm_rpow_lt hx ht.1 (Ne.symm ht.2) hs0 hs1)).ne'
      exact lt_of_lt_of_le (by rw [hdiff]; exact zero_lt_one) (measure_mono hsupp)
    have hval_int : ∫ t, g t ∂(gammaMeasure x 1) =
        x - x ^ (1 - s) * (Real.Gamma (x + s) / Real.Gamma x) := by
      have h1 : Integrable (fun t : ℝ ↦ (1 - s) * x + s * t) (gammaMeasure x 1) :=
        (integrable_const ((1 - s) * x)).add (hint1.const_mul s)
      change ∫ t, ((1 - s) * x + s * t) - (x ^ (1 - s) * t ^ s) ∂(gammaMeasure x 1) = _
      rw [integral_sub h1 (hints.const_mul _),
        integral_add (integrable_const _) (hint1.const_mul s),
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
        TauCeti.Probability.integral_id_gammaMeasure hx one_pos,
        TauCeti.Probability.integral_rpow_gammaMeasure hx one_pos (by linarith)]
      simp only [div_one, Real.one_rpow, one_mul]; ring
    rw [hval_int, sub_pos] at hpos_int
    conv_rhs at hpos_int => rw [show x = x ^ (1 - s) * x ^ s by
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]]
    have hinv : (x ^ s)⁻¹ < (Real.Gamma (x + s) / Real.Gamma x)⁻¹ :=
      inv_strictAnti₀ (by positivity) (lt_of_mul_lt_mul_left hpos_int (Real.rpow_nonneg hx.le _))
    have h1s : x * (x ^ s)⁻¹ = x ^ (1 - s) := by
      rw [← Real.rpow_neg hx.le]; nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx, ← sub_eq_add_neg]
    have hmul := mul_lt_mul_of_pos_left hinv hx
    rw [h1s, inv_div] at hmul
    rwa [Real.Gamma_add_one hx.ne', mul_div_assoc]
  have hupper : Real.Gamma (x + 1) / Real.Gamma (x + s) < (x + 1) ^ (1 - s) := by
    have _ : IsProbabilityMeasure (gammaMeasure (x + s) 1) :=
      isProbabilityMeasure_gammaMeasure hxs one_pos
    have hint1 : Integrable (fun t : ℝ ↦ t) (gammaMeasure (x + s) 1) := by
      simpa only [Real.rpow_one] using
        (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hxs one_pos 1).mpr (by linarith)
    have hint1s : Integrable (fun t : ℝ ↦ t ^ (1 - s)) (gammaMeasure (x + s) 1) :=
      (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hxs one_pos (1 - s)).mpr (by linarith)
    have hmono : ∫ t, (x + s) ^ s * t ^ (1 - s) ∂(gammaMeasure (x + s) 1) ≤
        ∫ t, (s * (x + s) + (1 - s) * t) ∂(gammaMeasure (x + s) 1) := by
      refine integral_mono_ae (hint1s.const_mul _) ((integrable_const _).add (hint1.const_mul _)) ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (x + s) 1] with t ht
      simpa only [sub_sub_cancel] using
        weighted_am_gm_rpow hxs ht (by linarith : 0 < 1 - s) (by linarith : 1 - s < 1)
    rw [integral_const_mul,
      TauCeti.Probability.integral_rpow_gammaMeasure hxs one_pos (by linarith),
      integral_add (integrable_const (s * (x + s))) (hint1.const_mul (1 - s)),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      TauCeti.Probability.integral_id_gammaMeasure hxs one_pos] at hmono
    simp only [div_one, Real.one_rpow, one_mul] at hmono
    have hrhs : s * (x + s) + (1 - s) * (x + s) = (x + s) ^ s * (x + s) ^ (1 - s) := by
      rw [← Real.rpow_add hxs, add_sub_cancel, Real.rpow_one]; ring
    rw [show x + s + (1 - s) = x + 1 by ring, hrhs] at hmono
    exact (le_of_mul_le_mul_left hmono (Real.rpow_pos_of_pos hxs _)).trans_lt
      (Real.rpow_lt_rpow hxs.le (by linarith) (by linarith))
  exact ⟨hlower, hupper⟩

/-- Strict half-dimension Gamma ratio bound: for $d \ge 1$ and $0 < q < 2$,
$\Gamma((d + q) / 2) / \Gamma(d / 2) < ((d + 2) / 2)^{q / 2}$. -/
theorem gamma_half_dim_ratio_lt {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    Real.Gamma (((d : ℝ) + q) / 2) / Real.Gamma ((d : ℝ) / 2) < (((d : ℝ) + 2) / 2) ^ (q / 2) := by
  have hx : 0 < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hd)
  have hg := (gautschi_inequality hx ⟨half_pos hq0, by linarith⟩).1
  have hGx : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hx
  have hGxs : 0 < Real.Gamma ((d : ℝ) / 2 + q / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [Real.Gamma_add_one hx.ne', mul_div_assoc] at hg
  have hmul : ((d : ℝ) / 2) ^ (1 - q / 2) * Real.Gamma ((d : ℝ) / 2 + q / 2) <
      (d : ℝ) / 2 * Real.Gamma ((d : ℝ) / 2) := by
    have h := mul_lt_mul_of_pos_right hg hGxs
    rwa [mul_assoc, div_mul_cancel₀ _ hGxs.ne'] at h
  have hdiv : (d : ℝ) / 2 / ((d : ℝ) / 2) ^ (1 - q / 2) = ((d : ℝ) / 2) ^ (q / 2) := by
    nth_rw 1 [← Real.rpow_one ((d : ℝ) / 2)]; rw [← Real.rpow_sub hx]; congr 1; ring
  have hratio : Real.Gamma ((d : ℝ) / 2 + q / 2) / Real.Gamma ((d : ℝ) / 2) <
      ((d : ℝ) / 2) ^ (q / 2) := by
    rw [← hdiv, div_lt_div_iff₀ hGx (Real.rpow_pos_of_pos hx _)]; linarith
  rw [show ((d : ℝ) + q) / 2 = (d : ℝ) / 2 + q / 2 by ring]
  exact hratio.trans (Real.rpow_lt_rpow hx.le (by linarith) (half_pos hq0))

/-- Half-dimension Gamma ratio bound: for $d \ge 1$ and $0 \le q \le 2$,
$\Gamma((d + q) / 2) / \Gamma(d / 2) \le ((d + 2) / 2)^{q / 2}$. -/
theorem gamma_half_dim_ratio_le {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 2) :
    Real.Gamma (((d : ℝ) + q) / 2) / Real.Gamma ((d : ℝ) / 2) ≤ (((d : ℝ) + 2) / 2) ^ (q / 2) := by
  have hx : 0 < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hd)
  rcases hq0.eq_or_lt with rfl | hq0'
  · simp [(Real.Gamma_pos_of_pos hx).ne']
  · rcases hq2.eq_or_lt with rfl | hq2'
    · rw [show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
        Real.Gamma_add_one hx.ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hx).ne']
      norm_num
    · exact (gamma_half_dim_ratio_lt hd hq0' hq2').le

/-- Dimension-explicit upper bound on the $p$-th absolute moment of `scaledNoiseLaw d α σ` via
Gautschi's inequality ($d \ge 1, 0 < \alpha \le 2, \sigma \ge 0, 0 \le p < \alpha$). -/
theorem integral_rpow_norm_scaledNoiseLaw_le {d : ℕ} (hd : 1 ≤ d) {α σ p : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hσ : 0 ≤ σ) (hp0 : 0 ≤ p) (hpα : p < α) :
    ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ p ∂(scaledNoiseLaw d α σ) ≤
      σ ^ p * 2 ^ p * (Real.Gamma (1 - p / α) / Real.Gamma (1 - p / 2)) *
        (((d : ℝ) + 2) / 2) ^ (p / 2) := by
  have hp2 : p ≤ 2 := (hpα.trans_le hα2).le
  have hG1a_nn : 0 ≤ Real.Gamma (1 - p / α) :=
    (Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; exact hpα)).le
  have hG12_nn : 0 ≤ Real.Gamma (1 - p / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  rw [integral_rpow_norm_scaledNoiseLaw hd hα0 hα2 hσ hp0 hpα,
    show σ ^ p * 2 ^ p * Real.Gamma (1 - p / α) * Real.Gamma (((d : ℝ) + p) / 2) /
          (Real.Gamma (1 - p / 2) * Real.Gamma ((d : ℝ) / 2)) =
        (σ ^ p * 2 ^ p * (Real.Gamma (1 - p / α) / Real.Gamma (1 - p / 2))) *
          (Real.Gamma (((d : ℝ) + p) / 2) / Real.Gamma ((d : ℝ) / 2)) by ring]
  exact mul_le_mul_of_nonneg_left (gamma_half_dim_ratio_le hd hp0 hp2) (by positivity)

end Gautschi

end Papers.arxiv_2403_02051

end
