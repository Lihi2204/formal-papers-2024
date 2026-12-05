module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Smooth Gaussian Mellin Cutoff for the Approximate Functional Equation

Smooth Gaussian Mellin weight `Φ(u)` and its vertical Mellin integral representation
`gaussWeight_eq_mellin` supporting the approximate functional equation for `‖ζ(1/2 + it)‖²` in
`Papers.arxiv_2411_05573.SecondMomentAFE`.

## Main declarations

- `Papers.arxiv_2411_05573.gaussWeight`, `Papers.arxiv_2411_05573.gaussWeight_def`,
  `Papers.arxiv_2411_05573.gaussWeight_one`, `Papers.arxiv_2411_05573.gaussWeight_add_inv`,
  `Papers.arxiv_2411_05573.hasDerivAt_gaussWeight`,
  `Papers.arxiv_2411_05573.continuousOn_gaussWeight`,
  `Papers.arxiv_2411_05573.antitoneOn_gaussWeight`,
  `Papers.arxiv_2411_05573.gaussWeight_eq_integral_Ioi`,
  `Papers.arxiv_2411_05573.gaussWeight_pos`, `Papers.arxiv_2411_05573.gaussWeight_lt_one`,
  `Papers.arxiv_2411_05573.gaussWeight_le_exp_neg_sq`,
  `Papers.arxiv_2411_05573.one_sub_gaussWeight_le_exp_neg_sq`,
  `Papers.arxiv_2411_05573.gaussWeight_le_exp_four_div_sq`,
  `Papers.arxiv_2411_05573.norm_mellin_integrand_le`,
  `Papers.arxiv_2411_05573.gaussWeight_eq_mellin`.

## Source correspondence

- `main.tex` (lines 251–254, proof of `\label{lem:TwistSecond}`).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open scoped ComplexConjugate
namespace Papers.arxiv_2411_05573

/-! ### Section 1: Smooth Gaussian Mellin Cutoff `gaussWeight` -/
/-- Smooth Gaussian Mellin cutoff `Φ(u) = 1 / 2 - (1 / √π) ∫_0^{(log u)/2} exp (-x²) dx = (1 / √π)
∫_{(log u)/2}^∞ exp (-x²) dx`. -/
noncomputable def gaussWeight (u : ℝ) : ℝ :=
  1 / 2 - (√π)⁻¹ * ∫ x in (0 : ℝ)..(Real.log u / 2), rexp (-(x ^ 2))
/-- Definitional unfolding of `Papers.arxiv_2411_05573.gaussWeight`. -/
theorem gaussWeight_def (u : ℝ) :
    gaussWeight u = 1 / 2 - (√π)⁻¹ * ∫ x in (0 : ℝ)..(Real.log u / 2), rexp (-(x ^ 2)) := rfl
/-- `gaussWeight 1 = 1 / 2`. -/
@[simp] theorem gaussWeight_one : gaussWeight 1 = 1 / 2 := by simp [gaussWeight]
/-- Functional symmetry `Φ(u) + Φ(u⁻¹) = 1` for all `u : ℝ`. -/
theorem gaussWeight_add_inv (u : ℝ) : gaussWeight u + gaussWeight u⁻¹ = 1 := by
  have hodd : ∫ x in (0 : ℝ)..(-(Real.log u / 2)), rexp (-(x ^ 2)) =
      -(∫ x in (0 : ℝ)..(Real.log u / 2), rexp (-(x ^ 2))) := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.log u / 2)
      (f := fun x : ℝ ↦ rexp (-(x ^ 2)))
    simp only [neg_zero, neg_sq] at h1
    rw [intervalIntegral.integral_symm (-(Real.log u / 2)) 0, ← h1]
  rw [gaussWeight_def, gaussWeight_def, Real.log_inv, neg_div, hodd]; ring
/-- Derivative of `gaussWeight` at `u > 0`: `Φ'(u) = -(2 √π u)⁻¹ * exp (-(log u)² / 4)`. -/
theorem hasDerivAt_gaussWeight {u : ℝ} (hu : 0 < u) : HasDerivAt gaussWeight (-((2 * √π * u)⁻¹ *
    rexp (-((Real.log u) ^ 2 / 4)))) u := by
  have hc : Continuous (fun x : ℝ ↦ rexp (-(x ^ 2))) := (by fun_prop)
  have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (Real.log u / 2))
    (hc.stronglyMeasurableAtFilter volume (𝓝 (Real.log u / 2))) hc.continuousAt
  refine (((hint.comp u ((Real.hasDerivAt_log hu.ne').div_const 2)).const_mul
    (√π)⁻¹).const_sub (1 / 2 : ℝ)).congr_deriv ?_
  rw [show (Real.log u / 2) ^ 2 = (Real.log u) ^ 2 / 4 by ring]
  field_simp [hu.ne', (sqrt_pos.mpr pi_pos).ne']
/-- `gaussWeight` is continuous on `(0, ∞)`. -/
theorem continuousOn_gaussWeight : ContinuousOn gaussWeight (Ioi 0) := fun _ hu ↦
  (hasDerivAt_gaussWeight hu).continuousAt.continuousWithinAt
/-- `gaussWeight` is antitone (monotone decreasing) on `(0, ∞)`. -/
theorem antitoneOn_gaussWeight : AntitoneOn gaussWeight (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) continuousOn_gaussWeight (fun _ hu ↦
    (hasDerivAt_gaussWeight (by rwa [interior_Ioi] at hu)).differentiableAt.differentiableWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ioi] at hu; rw [(hasDerivAt_gaussWeight hu).deriv]; have : 0 < u := hu
  linarith [show 0 ≤ (2 * √π * u)⁻¹ * rexp (-((Real.log u) ^ 2 / 4)) by positivity]
/-- Improper-integral representation `Φ(u) = (1 / √π) ∫_{(log u)/2}^∞ e^{-x²} dx`. -/
theorem gaussWeight_eq_integral_Ioi (u : ℝ) :
    gaussWeight u = (√π)⁻¹ * ∫ x in Ioi (Real.log u / 2), rexp (-(x ^ 2)) := by
  set a : ℝ := Real.log u / 2 with ha_def
  have hg_int : Integrable (fun x : ℝ ↦ rexp (-(x ^ 2))) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hg0 : ∫ x in Ioi (0 : ℝ), rexp (-(x ^ 2)) = √π / 2 := by
    simpa [neg_one_mul, div_one] using integral_gaussian_Ioi (1 : ℝ)
  have hsplit : ∫ x in Ioi a, rexp (-(x ^ 2)) = √π / 2 - ∫ x in (0 : ℝ)..a, rexp (-(x ^ 2)) := by
    rcases le_or_gt (0 : ℝ) a with ha | ha
    · have hunion : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := Set.ext fun x ↦
        ⟨fun hx ↦ (le_or_gt x a).imp (fun h ↦ ⟨hx, h⟩) id,
          fun h ↦ h.elim And.left fun h ↦ ha.trans_lt h⟩
      have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
      have hadd := setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn
      rw [← hunion, hg0, ← intervalIntegral.integral_of_le ha] at hadd; linarith
    · have hunion : Ioi a = Ioc a 0 ∪ Ioi 0 := Set.ext fun x ↦
        ⟨fun hx ↦ (le_or_gt x 0).imp (fun h ↦ ⟨hx, h⟩) id,
          fun h ↦ h.elim And.left fun h ↦ ha.trans h⟩
      have hdisj : Disjoint (Ioc a 0) (Ioi (0 : ℝ)) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
      have hadd := setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn
      rw [← hunion, hg0, ← intervalIntegral.integral_of_le ha.le,
        intervalIntegral.integral_symm] at hadd; linarith
  rw [gaussWeight_def, ← ha_def, hsplit]; field_simp [(sqrt_pos.mpr pi_pos).ne']
/-- Strict positivity `0 < gaussWeight u` for all `u : ℝ`. -/
theorem gaussWeight_pos (u : ℝ) : 0 < gaussWeight u := by
  rw [gaussWeight_eq_integral_Ioi]; set a : ℝ := Real.log u / 2
  have hg_int : Integrable (fun x : ℝ ↦ rexp (-(x ^ 2))) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hsub : ∫ x in Ioc a (a + 1), rexp (-(x ^ 2)) ≤ ∫ x in Ioi a, rexp (-(x ^ 2)) :=
    setIntegral_mono_set hg_int.integrableOn (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx ↦ hx.1)
  have hlo : rexp (-((|a| + 1) ^ 2)) ≤ ∫ x in Ioc a (a + 1), rexp (-(x ^ 2)) := by
    rw [← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1),
      show rexp (-((|a| + 1) ^ 2)) = ∫ _ in a..(a + 1), rexp (-((|a| + 1) ^ 2)) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) a (a + 1)) fun x hx ↦ Real.exp_le_exp.mpr ?_
    have habs : |x| ≤ |a| + 1 := abs_le.mpr
      ⟨by linarith [hx.1, neg_abs_le a], by linarith [hx.2, le_abs_self a]⟩
    linarith [show x ^ 2 ≤ (|a| + 1) ^ 2 by
      rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2]
  exact mul_pos (inv_pos.mpr (sqrt_pos.mpr pi_pos))
    (lt_of_lt_of_le (Real.exp_pos _) (hlo.trans hsub))
/-- Strict upper bound `gaussWeight u < 1` for all `u : ℝ`. -/
theorem gaussWeight_lt_one (u : ℝ) : gaussWeight u < 1 := by
  linarith [gaussWeight_add_inv u, gaussWeight_pos u⁻¹]
/-- Gaussian decay `Φ(u) ≤ exp (-(log u)² / 4)` for `u ≥ 1`. -/
theorem gaussWeight_le_exp_neg_sq {u : ℝ} (hu : 1 ≤ u) :
    gaussWeight u ≤ rexp (-((Real.log u) ^ 2 / 4)) := by
  rw [gaussWeight_eq_integral_Ioi]; set a : ℝ := Real.log u / 2
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg hu) (by norm_num)
  have hg_int : Integrable (fun x : ℝ ↦ rexp (-(x ^ 2))) volume := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
  have hshift : ∫ x in Ioi a, rexp (-(x ^ 2)) = ∫ y in Ioi (0 : ℝ), rexp (-((y + a) ^ 2)) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi, ←
        integral_add_right_eq_self (fun y : ℝ ↦ indicator (Ioi a) (fun x : ℝ ↦ rexp (-(x ^ 2))) y)
        a]
    congr 1; ext y; simp [indicator]
  have hle : ∫ y in Ioi (0 : ℝ), rexp (-((y + a) ^ 2)) ≤
      ∫ y in Ioi (0 : ℝ), rexp (-(a ^ 2)) * rexp (-(y ^ 2)) := by
    refine setIntegral_mono_on (hg_int.comp_add_right a).integrableOn
      (hg_int.integrableOn.const_mul _) measurableSet_Ioi fun y hy ↦ ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; have : 0 < y := hy; nlinarith
  rw [integral_const_mul, show ∫ y in Ioi (0 : ℝ), rexp (-(y ^ 2)) = √π / 2 by
    simpa [neg_one_mul, div_one] using integral_gaussian_Ioi (1 : ℝ)] at hle
  rw [hshift]
  calc _ ≤ (√π)⁻¹ * (rexp (-(a ^ 2)) * (√π / 2)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = rexp (-(a ^ 2)) / 2 := by field_simp [(sqrt_pos.mpr pi_pos).ne']
    _ ≤ rexp (-((Real.log u) ^ 2 / 4)) := by
        rw [show a ^ 2 = (Real.log u) ^ 2 / 4 by dsimp only [a]; ring]
        linarith [Real.exp_pos (-((Real.log u) ^ 2 / 4))]
/-- Gaussian decay `1 - Φ(u) ≤ exp (-(log u)² / 4)` for `0 < u ≤ 1`. -/
theorem one_sub_gaussWeight_le_exp_neg_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 - gaussWeight u ≤ rexp (-((Real.log u) ^ 2 / 4)) := by
  rw [show 1 - gaussWeight u = gaussWeight u⁻¹ by linarith [gaussWeight_add_inv u]]
  simpa [Real.log_inv] using gaussWeight_le_exp_neg_sq ((one_le_inv₀ hu0).mpr hu1)
/-- Polynomial-decay bound `Φ(u) ≤ exp 4 / u²` valid for all `u > 0`. -/
theorem gaussWeight_le_exp_four_div_sq {u : ℝ} (hu : 0 < u) : gaussWeight u ≤ rexp 4 / u ^ 2 := by
  rcases le_or_gt 1 u with h1 | h1
  · calc gaussWeight u ≤ rexp (-((Real.log u) ^ 2 / 4)) := gaussWeight_le_exp_neg_sq h1
      _ ≤ rexp (4 - 2 * Real.log u) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log u - 4)])
      _ = rexp 4 / u ^ 2 := by
          rw [Real.exp_sub, show 2 * Real.log u = (2 : ℕ) * Real.log u by norm_num,
            Real.exp_nat_mul, Real.exp_log hu]
  · calc gaussWeight u ≤ 1 := (gaussWeight_lt_one u).le
      _ ≤ rexp 4 / 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
      _ ≤ rexp 4 / u ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
/-- Uniform pointwise decay bound for the Mellin integrand of `gaussWeight`. -/
theorem norm_mellin_integrand_le {σ v y : ℝ} (hσ : 0 < σ) (hv : 0 < v) :
    ‖(v : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
      cexp (((σ : ℂ) + (y : ℂ) * I) ^ 2) / ((σ : ℂ) + (y : ℂ) * I)‖ ≤
      (v ^ (-σ) * rexp (σ ^ 2) / σ) * rexp (-(y ^ 2)) := by
  rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hv, Complex.norm_exp,
    show (-((σ : ℂ) + (y : ℂ) * I)).re = -σ by simp,
    show (((σ : ℂ) + (y : ℂ) * I) ^ 2).re = σ ^ 2 - y ^ 2 by
      rw [sq]; simp [Complex.mul_re]; ring, Real.exp_sub]
  have hge : σ ≤ ‖(σ : ℂ) + (y : ℂ) * I‖ := by
    simpa [abs_of_pos hσ] using abs_re_le_norm ((σ : ℂ) + (y : ℂ) * I)
  calc _ ≤ v ^ (-σ) * (rexp (σ ^ 2) / rexp (y ^ 2)) / σ :=
        div_le_div_of_nonneg_left (by positivity) hσ hge
    _ = _ := by rw [Real.exp_neg]; ring
private lemma hasDerivAt_mellin_gaussWeight {σ v : ℝ} (hσ : 0 < σ) (hv : 0 < v) :
    HasDerivAt (fun x : ℝ ↦ (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
        cexp (((σ : ℂ) + (y : ℂ) * I) ^ 2) / ((σ : ℂ) + (y : ℂ) * I))
      ((-((2 * √π * v)⁻¹ * rexp (-((Real.log v) ^ 2 / 4))) : ℝ) : ℂ) v := by
  set g : ℝ → ℝ → ℂ := fun x y ↦ (x : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * I)) *
    cexp (((σ : ℂ) + (y : ℂ) * I) ^ 2) / ((σ : ℂ) + (y : ℂ) * I)
  set g' : ℝ → ℝ → ℂ := fun x y ↦
    -((x : ℂ) ^ (-(((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I))) * cexp (((σ : ℂ) + (y : ℂ) * I) ^ 2)
  have hw_ne : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hre_exp : ∀ y : ℝ, (((σ : ℂ) + (y : ℂ) * I) ^ 2).re = σ ^ 2 - y ^ 2 := fun y ↦ by
    rw [sq]; simp [Complex.mul_re]; ring
  have hg_meas : ∀ x : ℝ, 0 < x → AEStronglyMeasurable (g x) volume := fun x hx ↦
    (Continuous.div (Continuous.mul (Continuous.const_cpow (by fun_prop) (Or.inl
        (ofReal_ne_zero.mpr hx.ne'))) (by fun_prop)) (by fun_prop) hw_ne).aestronglyMeasurable
  have hg_int : Integrable (g v) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (v ^ (-σ) * rexp (σ ^ 2) / σ)).mono' (hg_meas v hv)
      (Eventually.of_forall fun y ↦ by
        simpa only [neg_one_mul] using norm_mellin_integrand_le (y := y) hσ hv)
  have hg'_meas : AEStronglyMeasurable (g' v) volume := ((Continuous.const_cpow (by fun_prop)
      (Or.inl (ofReal_ne_zero.mpr hv.ne'))).neg.mul (by fun_prop)).aestronglyMeasurable
  have hbound : Integrable (fun y : ℝ ↦
      ((v / 2) ^ (-(σ + 1)) * rexp (σ ^ 2)) * rexp (-(y ^ 2))) volume := by
    simpa [neg_one_mul] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hball : Metric.ball v (v / 2) ∈ 𝓝 v := Metric.ball_mem_nhds v (by linarith)
  have hpos_ball : ∀ x ∈ Metric.ball v (v / 2), v / 2 < x := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; linarith
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) hball
    (eventually_of_mem hball fun x hx ↦ hg_meas x (by linarith [hpos_ball x hx]))
    hg_int hg'_meas
    (Eventually.of_forall fun y x hx ↦ by
      have hxgt := hpos_ball x hx; dsimp only [g']
      rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_exp,
        hre_exp, show (-(((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)).re = -(σ + 1) by simp, Real.exp_sub,
        Real.exp_neg, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) hxgt.le
        (by linarith)) (by positivity)).trans_eq (by ring))
    hbound
    (Eventually.of_forall fun y x hx ↦ by
      have hxpos : 0 < x := (by linarith [hpos_ball x hx])
      refine (((hasDerivAt_ofReal_cpow_const hxpos.ne'
        (neg_ne_zero.mpr (hw_ne y))).mul_const _).div_const _).congr_deriv ?_
      dsimp only [g']; rw [show -(↑σ + ↑y * I) - 1 = -(((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I) by
        push_cast; ring]; field_simp [hw_ne y])).2
  have hgauss : ∫ y : ℝ, g' v y =
      -((√π : ℂ) / (v : ℂ)) * cexp (-(((Real.log v) ^ 2 / 4 : ℝ) : ℂ)) := by
    have hrew : (fun y : ℝ ↦ g' v y) = fun y : ℝ ↦
        -(cexp ((-1 : ℂ) * (y : ℂ) ^ 2 + ((2 * σ - Real.log v : ℝ) : ℂ) * I * (y : ℂ) +
          ((σ ^ 2 - (σ + 1) * Real.log v : ℝ) : ℂ))) := funext fun y ↦ by
      dsimp only [g']; rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hv.ne'),
        ← ofReal_log hv.le, neg_mul, ← Complex.exp_add]
      congr 2; push_cast; ring_nf; simp [I_sq]; ring
    rw [hrew, integral_neg, integral_cexp_quadratic (b := (-1 : ℂ)) (by simp)
      (((2 * σ - Real.log v : ℝ) : ℂ) * I) ((σ ^ 2 - (σ + 1) * Real.log v : ℝ) : ℂ)]
    have hsq : ((π : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (√π : ℂ) := by
      rw [neg_neg, div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_cpow pi_pos.le, ← sqrt_eq_rpow]
    have hexp : cexp (((σ ^ 2 - (σ + 1) * Real.log v : ℝ) : ℂ) -
        (((2 * σ - Real.log v : ℝ) : ℂ) * I) ^ 2 / (4 * (-1 : ℂ))) =
        (v : ℂ)⁻¹ * cexp (-(((Real.log v) ^ 2 / 4 : ℝ) : ℂ)) := by
      rw [show (v : ℂ)⁻¹ = cexp (-((Real.log v : ℝ) : ℂ)) by
        rw [Complex.exp_neg, ← ofReal_exp, Real.exp_log hv], ← Complex.exp_add]
      congr 1; rw [mul_pow, I_sq]; push_cast; ring
    rw [hsq, hexp, div_eq_mul_inv]; ring
  refine (hdiff.const_mul (1 / (2 * (π : ℂ)))).congr_deriv ?_
  rw [hgauss]; have hsqpi : (√π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sqrt_pos.mpr pi_pos).ne'; push_cast
  rw [show (π : ℂ) = (√π : ℂ) ^ 2 by rw [← ofReal_pow, sq_sqrt pi_pos.le]]
  field_simp [hsqpi, ofReal_ne_zero.mpr hv.ne']
/-- Vertical Mellin representation of `gaussWeight` along any line `Re w = σ > 0`: for `u > 0`,
`Φ(u) = (1 / (2π)) ∫_ℝ u^{-(σ + iy)} exp ((σ + iy)²) / (σ + iy) dy`. -/
theorem gaussWeight_eq_mellin {σ u : ℝ} (hσ : 0 < σ) (hu : 0 < u) : (gaussWeight u : ℂ) = (1 / (2 *
    (π : ℂ))) * ∫ y : ℝ, (u : ℂ) ^ (-(↑σ + ↑y * I)) * cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I) :=
    by
  set F : ℝ → ℂ := fun v ↦ (1 / (2 * (π : ℂ))) * ∫ y : ℝ, (v : ℂ) ^ (-(↑σ + ↑y * I)) *
      cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I)
  have hdiff0 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ F t - (gaussWeight t : ℂ)) 0 x := fun x hx ↦
    ((hasDerivAt_mellin_gaussWeight hσ hx).sub
      (hasDerivAt_gaussWeight hx).ofReal_comp).congr_deriv (sub_self _)
  have hconst : ∀ v : ℝ, 0 < v → F v - (gaussWeight v : ℂ) = F u - (gaussWeight u : ℂ) :=
    fun v hv ↦ (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun x hx ↦ (hdiff0 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hdiff0 x hx).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ioi 0 x hx)]
        simp) hv hu
  have htend_F : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; set M₀ : ℝ := (1 / (2 * π)) * (rexp (σ ^ 2) * √π / σ)
    refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hσ).const_mul M₀)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [Real.norm_of_nonneg (norm_nonneg _)]; dsimp only [F]
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_real,
      Real.norm_of_nonneg pi_pos.le]
    have hdom : Integrable (fun y : ℝ ↦
        (v ^ (-σ) * rexp (σ ^ 2) / σ) * rexp (-(y ^ 2))) volume := by
      simpa [neg_one_mul] using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
    have hint_le := norm_integral_le_of_norm_le hdom
      (Eventually.of_forall fun y ↦ norm_mellin_integrand_le hσ hv)
    rw [integral_const_mul, show (∫ y : ℝ, rexp (-(y ^ 2))) = √π by
      simpa [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)] at hint_le
    exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by dsimp only [M₀]; ring)
  have htend_Phi : Tendsto (fun v : ℝ ↦ (gaussWeight v : ℂ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
      simpa [Real.norm_of_nonneg (gaussWeight_pos v).le] using gaussWeight_le_exp_four_div_sq hv) ?_
    simpa using (tendsto_const_nhds (x := rexp 4)).div_atTop (tendsto_pow_atTop two_ne_zero)
  have hct : Tendsto (fun v : ℝ ↦ F v - (gaussWeight v : ℂ)) atTop
      (𝓝 (F u - (gaussWeight u : ℂ))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv; exact (hconst v hv).symm)
  exact (sub_eq_zero.mp (tendsto_nhds_unique hct (by simpa using htend_F.sub htend_Phi))).symm


end Papers.arxiv_2411_05573
