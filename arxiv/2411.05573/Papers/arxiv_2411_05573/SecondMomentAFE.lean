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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2411_05573.GaussianMellin

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Gaussian-Smoothed Approximate Functional Equation for `‖ζ(1/2 + it)‖²`

Gaussian-smoothed approximate functional equation for `‖riemannZeta (1/2 + t * I)‖ ^ 2` on the
critical line (`t ≥ 625`), supporting Ingham's (1926) second moment asymptotic in
`Papers.arxiv_2411_05573.SecondMoment`. Shifting the vertical integral of
`ζ(s + w) ζ(1 - s + w) (t / (2π))^w e^{w²} / w` (`s = 1/2 + it`) from `Re w = σ = 1/2 + δ`
(`0 < δ ≤ 1/4`) to `Re w = -σ` and applying the functional equation and Stirling's formula on
`Re w = -σ` yields twice the same smoothed Dirichlet series with `O_δ(t^{-1/2 + δ})` error.

## Main declarations

- `Papers.arxiv_2411_05573.secondMomentDiag`,
  `Papers.arxiv_2411_05573.secondMomentOffDiagTerm`,
  `Papers.arxiv_2411_05573.secondMomentOffDiag`,
  `Papers.arxiv_2411_05573.summable_secondMomentDiagTerm`,
  `Papers.arxiv_2411_05573.norm_secondMomentOffDiagTerm_le`,
  `Papers.arxiv_2411_05573.summable_secondMomentOffDiagTerm`.
- `Papers.arxiv_2411_05573.exists_abs_zeta_sq_sub_smoothed_le`.

## Source correspondence

- `main.tex` (lines 251–254, proof of `\label{lem:TwistSecond}`).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open PaperLib
open scoped ComplexConjugate
namespace Papers.arxiv_2411_05573

/-! ### Section 2: Gaussian Integrability and Stirling Asymptotics -/
private lemma rpow_mul_exp_neg_sq_le (B : ℝ) {y : ℝ} (hy : 0 ≤ y) : (1 + y) ^ B * rexp (-(y ^ 2)) ≤
    ((⌈B⌉₊.factorial : ℝ) * rexp 2) * rexp (-(y ^ 2 / 2)) := by
  set k : ℕ := ⌈B⌉₊; have h1 : (1 + y) ^ B ≤ (1 + y) ^ k := by
    rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil B)
  have h2 := ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
    (pow_div_factorial_le_exp (1 + y) (by positivity) k)).trans_eq (mul_comm _ _)
  calc (1 + y) ^ B * rexp (-(y ^ 2))
      ≤ (k.factorial : ℝ) * rexp (1 + y) * rexp (-(y ^ 2)) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = (k.factorial : ℝ) * rexp (1 + y + -(y ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (k.factorial : ℝ) * rexp (2 + -(y ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 1)]))
          (by positivity)
    _ = _ := by rw [Real.exp_add, mul_assoc]
private lemma integrable_rpow_mul_exp_neg_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * rexp (-(y ^ 2))) volume := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((⌈B⌉₊.factorial : ℝ) * rexp 2)).mono'
    ((Continuous.mul (Continuous.rpow_const (by fun_prop)
      fun y ↦ Or.inl (by linarith [abs_nonneg y])) (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity),
    show -(1 / 2 : ℝ) * y ^ 2 = -(|y| ^ 2 / 2) by rw [sq_abs]; ring,
    show -(y ^ 2) = -(|y| ^ 2) by rw [sq_abs]]
  exact rpow_mul_exp_neg_sq_le B (abs_nonneg y)
private lemma integrable_rpow_mul_exp_neg_half_sq (B : ℝ) (hB : 0 ≤ B) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * rexp (-(y ^ 2 / 2))) volume := by
  have h := (integrable_rpow_mul_exp_neg_sq B).comp_mul_left' (show ((√2)⁻¹ : ℝ) ≠ 0 by positivity)
  refine (h.const_mul ((√2) ^ B)).mono' ((Continuous.mul (Continuous.rpow_const (by fun_prop)
      fun y ↦ Or.inl (by linarith [abs_nonneg y])) (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), show ((√2)⁻¹ * y) ^ 2 = y ^ 2 / 2 by
      rw [mul_pow, inv_pow, sq_sqrt (by norm_num)]; ring]
  have hbase : 1 + |y| ≤ √2 * (1 + |(√2)⁻¹ * y|) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (√2)⁻¹), mul_add, mul_one,
      ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    linarith [sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2), sqrt_one]
  have hpow : (1 + |y|) ^ B ≤ (√2) ^ B * (1 + |(√2)⁻¹ * y|) ^ B := by
    rw [← mul_rpow (by positivity) (by positivity)]; exact rpow_le_rpow (by positivity) hbase hB
  exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans_eq (by ring)
private lemma chiFactor_eq_formula {z : ℂ} (hz : z.re < 0) : RiemannZeta.chiFactor z = (2 : ℂ) * (2
    * (π : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) * Complex.cos ((π : ℂ) * (1 - z) / 2) := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz; simp at hz
  have hnot_neg : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe1 := RiemannZeta.riemannZeta_eq_chiFactor_mul (by linarith) hz0
  have hfe2 := riemannZeta_one_sub hnot_neg (fun h ↦ hz0 (by linear_combination -h))
  rw [show 1 - (1 - z) = z by ring] at hfe2; exact mul_right_cancel₀
    (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)) (hfe1.symm.trans hfe2)
private lemma chiFactor_prod_eq_exp {σ t y : ℝ} (hσ : 1 / 2 < σ) (ht : 0 < t) :
    let z : ℂ := (σ : ℂ) + (y : ℂ) * I; let a : ℂ := ((1 / 2 + σ : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I
    let b : ℂ := ((1 / 2 + σ : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I
    RiemannZeta.chiFactor ((1 / 2 + ↑t * I) - z) * RiemannZeta.chiFactor ((1 / 2 - ↑t * I) - z) *
      ((t / (2 * π) : ℝ) : ℂ) ^ (-(2 * z)) =
      cexp (TauCeti.logGamma a + TauCeti.logGamma b + ((π * t : ℝ) : ℂ) -
        ((Real.log (2 * π) : ℝ) : ℂ) - 2 * z * ((Real.log t : ℝ) : ℂ)) *
        ((1 + cexp (-I * ((π : ℂ) * a))) * (1 + cexp (I * ((π : ℂ) * b)))) := by
  intro z a b
  have ha_eq : 1 - ((1 / 2 + ↑t * I) - z) = a := (by apply Complex.ext <;> simp [a, z]; ring)
  have hb_eq : 1 - ((1 / 2 - ↑t * I) - z) = b := (by apply Complex.ext <;> simp [b, z]; ring)
  have ha_slit : a ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp [a]; linarith))
  have hb_slit : b ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp [b]; linarith))
  have h2pi_pos : (0 : ℝ) < 2 * π := (by positivity)
  have h2pi_ne : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)
  have hcos_a : 2 * Complex.cos ((π : ℂ) * a / 2) =
      cexp (I * ((π : ℂ) * a / 2)) * (1 + cexp (-I * ((π : ℂ) * a))) := by
    rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero]; symm
    rw [mul_add, mul_one, ← Complex.exp_add]; congr 1 <;> (congr 1; ring)
  have hcos_b : 2 * Complex.cos ((π : ℂ) * b / 2) =
      cexp (-I * ((π : ℂ) * b / 2)) * (1 + cexp (I * ((π : ℂ) * b))) := by
    rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero]; symm
    rw [mul_add, mul_one, ← Complex.exp_add, add_comm]; congr 1 <;> (congr 1; ring)
  have hX_cpow : ((t / (2 * π) : ℝ) : ℂ) ^ (-(2 * z)) =
      cexp (-(2 * z) * ((Real.log t : ℝ) : ℂ) + 2 * z * ((Real.log (2 * π) : ℝ) : ℂ)) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (by positivity)),
      ← ofReal_log (by positivity), Real.log_div ht.ne' h2pi_pos.ne']
    congr 1; push_cast; ring
  have h2pi_ab : (2 * (π : ℂ)) ^ (-a) * (2 * (π : ℂ)) ^ (-b) =
      cexp (-((Real.log (2 * π) : ℝ) : ℂ) - 2 * z * ((Real.log (2 * π) : ℝ) : ℂ)) := by
    rw [← cpow_add _ _ h2pi_ne, cpow_def_of_ne_zero h2pi_ne,
      show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_log h2pi_pos.le]
    congr 1; have hab : a + b = 1 + 2 * z := by
      apply Complex.ext
      · simp [a, b, z]; ring
      · simp [a, b, z]; ring
    linear_combination -hab * ((Real.log (2 * π) : ℝ) : ℂ)
  have hphase : cexp (I * ((π : ℂ) * a / 2)) * cexp (-I * ((π : ℂ) * b / 2)) =
      cexp ((π * t : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1
    have hab : a - b = -(2 * (t : ℂ) * I) := (by apply Complex.ext <;> simp [a, b]; ring)
    calc I * ((π : ℂ) * a / 2) + -I * ((π : ℂ) * b / 2) = (I * (π : ℂ) / 2) * (a - b) := by ring
      _ = (I * (π : ℂ) / 2) * (-(2 * (t : ℂ) * I)) := by rw [hab]
      _ = ((π * t : ℝ) : ℂ) := by push_cast; ring_nf; simp [I_sq]
  have hΓ : Complex.Gamma a * Complex.Gamma b = cexp (TauCeti.logGamma a + TauCeti.logGamma b) := by
    rw [Complex.exp_add, TauCeti.exp_logGamma ha_slit, TauCeti.exp_logGamma hb_slit]
  have hcos_ab : (2 * Complex.cos ((π : ℂ) * a / 2)) * (2 * Complex.cos ((π : ℂ) * b / 2)) =
      cexp ((π * t : ℝ) : ℂ) *
        ((1 + cexp (-I * ((π : ℂ) * a))) * (1 + cexp (I * ((π : ℂ) * b)))) := by
    rw [hcos_a, hcos_b, ← hphase]; ring
  rw [chiFactor_eq_formula (by simp [z]; linarith), chiFactor_eq_formula (by simp [z]; linarith),
    ha_eq, hb_eq]
  calc _ = ((2 * (π : ℂ)) ^ (-a) * (2 * (π : ℂ)) ^ (-b)) * (Complex.Gamma a * Complex.Gamma b) *
          ((2 * Complex.cos ((π : ℂ) * a / 2)) * (2 * Complex.cos ((π : ℂ) * b / 2))) *
          ((t / (2 * π) : ℝ) : ℂ) ^ (-(2 * z)) := by ring
    _ = (cexp (-((Real.log (2 * π) : ℝ) : ℂ) - 2 * z * ((Real.log (2 * π) : ℝ) : ℂ)) * cexp
        (TauCeti.logGamma a + TauCeti.logGamma b) * cexp ((π * t : ℝ) : ℂ) * cexp (-(2 * z) *
        ((Real.log t : ℝ) : ℂ) + 2 * z * ((Real.log (2 * π) : ℝ) : ℂ))) *
          ((1 + cexp (-I * ((π : ℂ) * a))) * (1 + cexp (I * ((π : ℂ) * b)))) := by
        rw [h2pi_ab, hΓ, hcos_ab, hX_cpow]; ring
    _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
private lemma norm_stirling_err_le_four_div {s : ℂ} {t : ℝ} (hsre : 0 < s.re) (ht : 0 < t) (hn : t
    / 2 ≤ ‖s‖) : ‖TauCeti.logGamma s - ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * π) / 2 :
    ℝ))‖ ≤ 4 / t := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hn; simp at hn; linarith
  have harg : |s.arg| ≤ π - π / 2 := by linarith [(abs_arg_lt_pi_div_two_iff.mpr (Or.inl hsre)).le]
  have hst := TauCeti.norm_logGamma_sub_stirling_le (by positivity : (0 : ℝ) < π / 2)
    (by linarith [pi_pos]) harg hs0
  rw [Real.cos_pi_div_two] at hst
  calc _ ≤ 2 / ((1 - 0) ^ 3 * ‖s‖) := hst
    _ = 2 / ‖s‖ := by norm_num
    _ ≤ 2 / (t / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hn
    _ = 4 / t := by ring
private lemma norm_log_one_add_sub_le_sq {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - w‖ ≤ ‖w‖ ^ 2 := by
  have h := norm_log_one_add_sub_self_le (z := w) (by linarith)
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  calc _ ≤ ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 := h
    _ ≤ ‖w‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖w‖ ^ 2 := by ring
private lemma norm_chiFactor_prod_sub_one_le {σ t y : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (ht :
    625 ≤ t) (hy : |y| ≤ t ^ (1 / 4 : ℝ)) : ‖RiemannZeta.chiFactor ((1 / 2 + ↑t * I) - (↑σ + ↑y *
    I)) * RiemannZeta.chiFactor ((1 / 2 - ↑t * I) - (↑σ + ↑y * I)) * ((t / (2 * π) : ℝ) : ℂ) ^ (-(2
    * (↑σ + ↑y * I))) - 1‖ ≤ 15 * (2 + |y|) ^ 2 / t := by
  have ht_pos : 0 < t := (by linarith); have ht14_ge : 5 ≤ t ^ (1 / 4 : ℝ) := by
    have h1 := rpow_le_rpow (by norm_num) ht (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : (625 : ℝ) ^ (1 / 4 : ℝ) = 5 := by
      rw [show (625 : ℝ) = (5 : ℝ) ^ (4 : ℝ) by norm_num,
        ← rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
    linarith
  have hsqt_ge : 25 ≤ √t := by
    have h1 := sqrt_le_sqrt ht
    rwa [show √625 = 25 by rw [show (625 : ℝ) = 25 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h1
  have ht14_sq : (t ^ (1 / 4 : ℝ)) ^ 2 = √t := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht_pos.le]; norm_num
  have ht14_le : t ^ (1 / 4 : ℝ) ≤ t / 25 := by
    nlinarith [sq_sqrt ht_pos.le, rpow_nonneg ht_pos.le (1 / 4 : ℝ)]
  set z : ℂ := (σ : ℂ) + (y : ℂ) * I; set c : ℂ := ((1 / 2 + σ : ℝ) : ℂ) + (y : ℂ) * I
  set a : ℂ := ((1 / 2 + σ : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I
  set b : ℂ := ((1 / 2 + σ : ℝ) : ℂ) + ((y + t : ℝ) : ℂ) * I
  have ha_im : a.im = y - t := (by simp [a]); have hb_im : b.im = y + t := (by simp [b])
  have hnorm_a_ge : t / 2 ≤ ‖a‖ := by
    have h1 := abs_im_le_norm a
    rw [ha_im, abs_of_neg (by linarith [le_abs_self y])] at h1; linarith [le_abs_self y]
  have hnorm_b_ge : t / 2 ≤ ‖b‖ := by
    have h1 := abs_im_le_norm b
    rw [hb_im, abs_of_pos (by linarith [neg_abs_le y])] at h1; linarith [neg_abs_le y]
  have hnorm_z : ‖z‖ ≤ 2 + |y| := by
    have h := norm_add_le (σ : ℂ) ((y : ℂ) * I)
    simp only [norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ σ), norm_mul,
      norm_I, mul_one, Real.norm_eq_abs] at h; linarith
  have hnorm_c : ‖c‖ ≤ 2 + |y| := by
    have h := norm_add_le (((1 / 2 + σ : ℝ) : ℂ)) ((y : ℂ) * I)
    simp only [norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 / 2 + σ), norm_mul,
      norm_I, mul_one, Real.norm_eq_abs] at h; linarith
  set u : ℂ := I * c / (t : ℂ); have hu_eq : ‖u‖ = ‖c‖ / t := by
    dsimp only [u]; rw [norm_div, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg ht_pos.le]
  have hnorm_u : ‖u‖ ≤ 1 / 4 := (by rw [hu_eq, div_le_iff₀ ht_pos]; linarith)
  have h1u_re : 0 < (1 + u).re := by
    have := abs_re_le_norm u; simp only [Complex.add_re, Complex.one_re]; linarith [neg_abs_le u.re]
  have h1mu_re : 0 < (1 - u).re := by
    have := abs_re_le_norm u; simp only [Complex.sub_re, Complex.one_re]
    linarith [le_abs_self u.re]
  have hu_im : u.im = (1 / 2 + σ) / t := by
    dsimp only [u, c]; rw [div_eq_mul_inv, ← ofReal_inv, Complex.mul_im]
    simp only [Complex.mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, Complex.mul_im,
        Complex.add_re, Complex.add_im, ofReal_re, ofReal_im, mul_zero, add_zero, zero_add]; ring
  have hlog_a : Complex.log a = ((Real.log t : ℝ) : ℂ) - ((π / 2 : ℝ) : ℂ) * I +
      Complex.log (1 + u) := by
    have hfac : a = (-(t : ℂ) * I) * (1 + u) := by
      dsimp only [a, u, c]; field_simp [ofReal_ne_zero.mpr ht_pos.ne']
      push_cast; ring_nf; simp [I_sq]; ring
    have hne1 : -(t : ℂ) * I ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr ht_pos.ne')) I_ne_zero
    have hne2 : 1 + u ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith
    have harg1 : (-(t : ℂ) * I).arg = -(π / 2) := by
      rw [show -(t : ℂ) * I = (t : ℂ) * (-I) by ring, arg_real_mul _ ht_pos, arg_neg_I]
    have harg2_nn : 0 ≤ (1 + u).arg := arg_nonneg_iff.mpr
      (by rw [Complex.add_im, Complex.one_im, zero_add, hu_im]; positivity)
    have harg2_lt : (1 + u).arg < π / 2 :=
      (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1u_re))).2
    rw [hfac, Complex.log_mul hne1 hne2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
      Complex.log, harg1, norm_mul, norm_neg, norm_real,
      Real.norm_of_nonneg ht_pos.le, norm_I, mul_one]; push_cast; ring
  have hlog_b : Complex.log b = ((Real.log t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I +
      Complex.log (1 - u) := by
    have hfac : b = ((t : ℂ) * I) * (1 - u) := by
      dsimp only [b, u, c]; field_simp [ofReal_ne_zero.mpr ht_pos.ne']
      push_cast; ring_nf; simp [I_sq]; ring
    have hne1 : (t : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht_pos.ne') I_ne_zero
    have hne2 : 1 - u ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith
    have harg1 : ((t : ℂ) * I).arg = π / 2 := (by rw [arg_real_mul _ ht_pos, arg_I])
    have harg2_neg : (1 - u).arg < 0 := arg_neg_iff.mpr (by
      rw [Complex.sub_im, Complex.one_im, zero_sub, hu_im]
      linarith [div_pos (by linarith : 0 < 1 / 2 + σ) ht_pos])
    have harg2_gt : -(π / 2) < (1 - u).arg :=
      (abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1mu_re))).1
    rw [hfac, Complex.log_mul hne1 hne2 ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, Complex.log,
        harg1, norm_mul, norm_real, Real.norm_of_nonneg ht_pos.le, norm_I, mul_one]
  set ρa : ℂ := TauCeti.logGamma a - ((a - 1 / 2) * Complex.log a - a + (Real.log (2 * π) / 2 : ℝ))
  set ρb : ℂ := TauCeti.logGamma b - ((b - 1 / 2) * Complex.log b - b + (Real.log (2 * π) / 2 : ℝ))
  have hρa : ‖ρa‖ ≤ 4 / t := norm_stirling_err_le_four_div (by simp [a]; linarith) ht_pos hnorm_a_ge
  have hρb : ‖ρb‖ ≤ 4 / t := norm_stirling_err_le_four_div (by simp [b]; linarith) ht_pos hnorm_b_ge
  set Δ : ℂ := TauCeti.logGamma a + TauCeti.logGamma b + ((π * t : ℝ) : ℂ) -
    ((Real.log (2 * π) : ℝ) : ℂ) - 2 * z * ((Real.log t : ℝ) : ℂ)
  have hΔ_eq : Δ = z * ((Complex.log (1 + u) - u) + (Complex.log (1 - u) - (-u))) +
      I * (t : ℂ) * ((Complex.log (1 - u) - (-u)) - (Complex.log (1 + u) - u)) + (ρa + ρb) := by
    have hlg_a : TauCeti.logGamma a = (a - 1 / 2) * Complex.log a - a +
        (Real.log (2 * π) / 2 : ℝ) + ρa := by dsimp only [ρa]; ring
    have hlg_b : TauCeti.logGamma b = (b - 1 / 2) * Complex.log b - b +
        (Real.log (2 * π) / 2 : ℝ) + ρb := by dsimp only [ρb]; ring
    have htu : I * (t : ℂ) * u = -c := by
      dsimp only [u]; field_simp [ofReal_ne_zero.mpr ht_pos.ne']; ring_nf; simp [I_sq]
    have hab1 : a - 1 / 2 = z - (t : ℂ) * I := (by apply Complex.ext <;> simp [a, z])
    have hab2 : b - 1 / 2 = z + (t : ℂ) * I := (by apply Complex.ext <;> simp [b, z])
    have hab3 : a + b = 2 * c := by
      apply Complex.ext
      · simp [a, b, c]; ring
      · simp [a, b, c]; ring
    dsimp only [Δ]; rw [hlg_a, hlg_b, hlog_a, hlog_b, hab1, hab2]; push_cast
    linear_combination -hab3 - 2 * htu + (t : ℂ) * (π : ℂ) * I_sq
  have hL1 : ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := norm_log_one_add_sub_le_sq (by linarith)
  have hL2 : ‖Complex.log (1 - u) - (-u)‖ ≤ ‖u‖ ^ 2 := by
    simpa [sub_eq_add_neg, norm_neg] using
      norm_log_one_add_sub_le_sq (w := -u) (by rw [norm_neg]; linarith)
  have h2y_ge : 2 ≤ 2 + |y| := (by linarith [abs_nonneg y])
  have hΔ_bd : ‖Δ‖ ≤ 6 * (2 + |y|) ^ 2 / t := by
    rw [hΔ_eq]; have h1 : ‖z * ((Complex.log (1 + u) - u) + (Complex.log (1 - u) - (-u)))‖ ≤
        2 * (2 + |y|) ^ 2 / t := by
      rw [norm_mul]
      have hadd := (norm_add_le _ _).trans (add_le_add hL1 hL2); rw [hu_eq, div_pow] at hadd
      calc _ ≤ (2 + |y|) * (‖c‖ ^ 2 / t ^ 2 + ‖c‖ ^ 2 / t ^ 2) :=
            mul_le_mul hnorm_z hadd (norm_nonneg _) (by positivity)
        _ ≤ t * (2 * (2 + |y|) ^ 2 / t ^ 2) := by
            have hc2 : ‖c‖ ^ 2 ≤ (2 + |y|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_c 2
            have : ‖c‖ ^ 2 / t ^ 2 + ‖c‖ ^ 2 / t ^ 2 ≤ 2 * (2 + |y|) ^ 2 / t ^ 2 := by
              rw [show ‖c‖ ^ 2 / t ^ 2 + ‖c‖ ^ 2 / t ^ 2 = 2 * ‖c‖ ^ 2 / t ^ 2 by ring]; gcongr
            exact mul_le_mul (by linarith) this (by positivity) ht_pos.le
        _ = 2 * (2 + |y|) ^ 2 / t := by field_simp [ht_pos.ne']
    have h2 : ‖I * (t : ℂ) * ((Complex.log (1 - u) - (-u)) - (Complex.log (1 + u) - u))‖ ≤
        2 * (2 + |y|) ^ 2 / t := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg ht_pos.le]
      have hsub := (norm_sub_le _ _).trans (add_le_add hL2 hL1); rw [hu_eq, div_pow] at hsub
      calc _ ≤ t * (‖c‖ ^ 2 / t ^ 2 + ‖c‖ ^ 2 / t ^ 2) := mul_le_mul_of_nonneg_left hsub ht_pos.le
        _ = 2 * ‖c‖ ^ 2 / t := by field_simp [ht_pos.ne']; ring
        _ ≤ 2 * (2 + |y|) ^ 2 / t := by gcongr
    have h3 : ‖ρa + ρb‖ ≤ 2 * (2 + |y|) ^ 2 / t := by
      refine (norm_add_le _ _).trans ((add_le_add hρa hρb).trans ?_)
      rw [show 4 / t + 4 / t = 8 / t by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) ht_pos.le
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have hsum : 2 * (2 + |y|) ^ 2 / t + 2 * (2 + |y|) ^ 2 / t + 2 * (2 + |y|) ^ 2 / t =
        6 * (2 + |y|) ^ 2 / t := by ring
    linarith only [h1, h2, h3, hsum]
  have hΔ_le_one : ‖Δ‖ ≤ 1 := by
    refine hΔ_bd.trans ?_; rw [div_le_one ht_pos]
    have hsq := pow_le_pow_left₀ (by positivity) (by linarith only [ht14_ge, hy] :
      2 + |y| ≤ (7 / 5) * t ^ (1 / 4 : ℝ)) 2
    rw [mul_pow, ht14_sq] at hsq; nlinarith only [hsq, hsqt_ge, sq_sqrt ht_pos.le]
  have hexp_sub : ‖cexp Δ - 1‖ ≤ 12 * (2 + |y|) ^ 2 / t := (norm_exp_sub_one_le hΔ_le_one).trans
      ((mul_le_mul_of_nonneg_left hΔ_bd (by norm_num)).trans_eq (by ring))
  have hexp_norm : ‖cexp Δ‖ ≤ 3 := by
    have h1 := norm_add_le (cexp Δ - 1) (1 : ℂ); rw [sub_add_cancel, norm_one] at h1
    have h2 : ‖cexp Δ - 1‖ ≤ 2 :=
      (norm_exp_sub_one_le hΔ_le_one).trans (by linarith only [hΔ_le_one])
    linarith only [h1, h2]
  have hexp_neg_2t : rexp (-(2 * t)) ≤ 1 / t := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ ht_pos (by linarith only [add_one_le_exp (2 * t), ht_pos])
  have hea : ‖cexp (-I * ((π : ℂ) * a))‖ ≤ 1 / t := by
    rw [Complex.norm_exp,
      show (-I * ((π : ℂ) * a)).re = π * (y - t) by simp [Complex.mul_re, ha_im]]
    exact (Real.exp_le_exp.mpr
      (by nlinarith only [pi_gt_three, le_abs_self y, ht14_le, hy, ht])).trans hexp_neg_2t
  have heb : ‖cexp (I * ((π : ℂ) * b))‖ ≤ 1 / t := by
    rw [Complex.norm_exp, show (I * ((π : ℂ) * b)).re = -(π * (y + t)) by
      simp [Complex.mul_re, hb_im]]
    exact (Real.exp_le_exp.mpr
      (by nlinarith only [pi_gt_three, neg_abs_le y, ht14_le, hy, ht])).trans hexp_neg_2t
  set Ecos : ℂ := (1 + cexp (-I * ((π : ℂ) * a))) * (1 + cexp (I * ((π : ℂ) * b)))
  have hEcos_sub : ‖Ecos - 1‖ ≤ 3 / t := by
    rw [show Ecos - 1 = cexp (-I * ((π : ℂ) * a)) + cexp (I * ((π : ℂ) * b)) +
      cexp (-I * ((π : ℂ) * a)) * cexp (I * ((π : ℂ) * b)) by dsimp only [Ecos]; ring]
    have hmul : ‖cexp (-I * ((π : ℂ) * a)) * cexp (I * ((π : ℂ) * b))‖ ≤ 1 / t := by
      rw [norm_mul]; have h1 : 1 / t ≤ 1 := (by rw [div_le_one ht_pos]; linarith only [ht])
      exact (mul_le_mul hea (heb.trans h1) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have hsum : 1 / t + 1 / t + 1 / t = 3 / t := (by ring); linarith only [hea, heb, hmul, hsum]
  rw [chiFactor_prod_eq_exp hσ0 ht_pos,
    show cexp Δ * Ecos - 1 = (cexp Δ - 1) + cexp Δ * (Ecos - 1) by ring]
  have htri := norm_add_le (cexp Δ - 1) (cexp Δ * (Ecos - 1)); rw [norm_mul] at htri
  have hterm2 : ‖cexp Δ‖ * ‖Ecos - 1‖ ≤ 9 / t :=
    (mul_le_mul hexp_norm hEcos_sub (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have h9le : 9 / t ≤ 3 * (2 + |y|) ^ 2 / t :=
    div_le_div_of_nonneg_right (by nlinarith only [h2y_ge]) ht_pos.le
  have hsum : 12 * (2 + |y|) ^ 2 / t + 3 * (2 + |y|) ^ 2 / t = 15 * (2 + |y|) ^ 2 / t := (by ring)
  linarith only [htri, hexp_sub, hterm2, h9le, hsum]
private lemma exists_norm_stirlingError_integral_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 625 ≤ t →
      let σ : ℝ := 1 / 2 + δ
      ‖(1 / (2 * (π : ℂ))) * ∫ y : ℝ,
          (RiemannZeta.chiFactor ((1 / 2 + ↑t * I) - (↑σ + ↑y * I)) * RiemannZeta.chiFactor ((1 / 2
              - ↑t * I) - (↑σ + ↑y * I)) * ((t / (2 * π) : ℝ) : ℂ) ^ (-(↑σ + ↑y * I)) - ((t / (2 *
              π) : ℝ) : ℂ) ^ (↑σ + ↑y * I)) *
          riemannZeta ((1 / 2 + ↑t * I) + (↑σ + ↑y * I)) *
          riemannZeta ((1 / 2 - ↑t * I) + (↑σ + ↑y * I)) *
          cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I)‖ ≤
        C * t ^ (-(1 / 2 : ℝ) + δ) := by
  set σ : ℝ := 1 / 2 + δ with hσ_def; have hσ_lo : 1 / 2 < σ := (by rw [hσ_def]; linarith)
  have hσ_hi : σ ≤ 3 / 4 := (by rw [hσ_def]; linarith)
  obtain ⟨Cχ, hCχ_pos, hCχ⟩ := RiemannZeta.exists_norm_chiFactor_le
  set I₂ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2))
  set I₈ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (8 : ℝ) * rexp (-(y ^ 2 / 2))
  have hI₂_int := integrable_rpow_mul_exp_neg_sq 2
  have hI₈_int := integrable_rpow_mul_exp_neg_half_sq 8 (by norm_num)
  set Mζ : ℝ := (1 + 1 / δ) ^ 2 / σ; set A₁ : ℝ := 60 * rexp (σ ^ 2)
  set A₂ : ℝ := 8 * (9 * Cχ ^ 2 + 1) * rexp (σ ^ 2); set C₀ : ℝ := Mζ * (A₁ * I₂ + A₂ * I₈) + 1
  refine ⟨C₀, by
    have : 0 ≤ I₂ := integral_nonneg fun _ ↦ by positivity
    have : 0 ≤ I₈ := integral_nonneg fun _ ↦ by positivity
    positivity, fun t ht ↦ ?_⟩
  dsimp only; have ht_pos : 0 < t := by linarith
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; set s' : ℂ := (1 / 2 : ℂ) - (t : ℂ) * I
  set X : ℝ := t / (2 * π); have hX_pos : 0 < X := (by dsimp only [X]; positivity)
  have hX_ge1 : 1 ≤ X := (by dsimp only [X]; rw [one_le_div (by positivity)]; linarith [pi_lt_four])
  have hX_le : X ≤ t := div_le_self ht_pos.le (by linarith [two_le_pi])
  have h2pi_inv : ‖(1 : ℂ) / (2 * (π : ℂ))‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg pi_pos.le]
    exact div_le_one_of_le₀ (by linarith [two_le_pi]) (by positivity)
  have hdom : Integrable (fun y : ℝ ↦
      Mζ * ((A₁ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2))) +
        (A₂ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (8 : ℝ) * rexp (-(y ^ 2 / 2))))) volume :=
    ((hI₂_int.const_mul _).add (hI₈_int.const_mul _)).const_mul Mζ
  have hpt : ∀ y : ℝ,
      ‖(RiemannZeta.chiFactor (s - (↑σ + ↑y * I)) * RiemannZeta.chiFactor (s' - (↑σ + ↑y * I)) * (X
          : ℂ) ^ (-(↑σ + ↑y * I)) - (X : ℂ) ^ (↑σ + ↑y * I)) *
        riemannZeta (s + (↑σ + ↑y * I)) * riemannZeta (s' + (↑σ + ↑y * I)) *
        cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I)‖ ≤
      Mζ * ((A₁ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2))) +
        (A₂ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (8 : ℝ) * rexp (-(y ^ 2 / 2)))) := by
    intro y; set z : ℂ := (σ : ℂ) + (y : ℂ) * I; have hζ1 : ‖riemannZeta (s + z)‖ ≤ 1 + 1 / δ := by
      have hre : (s + z).re = 1 + δ := (by simp [s, z, σ]; ring)
      simpa [hre] using RiemannZeta.norm_riemannZeta_le_one_add_inv (s := s + z) (by linarith)
    have hζ2 : ‖riemannZeta (s' + z)‖ ≤ 1 + 1 / δ := by
      have hre : (s' + z).re = 1 + δ := (by simp [s', z, σ]; ring)
      simpa [hre] using RiemannZeta.norm_riemannZeta_le_one_add_inv (s := s' + z) (by linarith)
    have hnorm_z : σ ≤ ‖z‖ := by simpa [z, abs_of_pos (by linarith : 0 < σ)] using abs_re_le_norm z
    have hexp_z : ‖cexp (z ^ 2)‖ = rexp (σ ^ 2) * rexp (-(y ^ 2)) := by
      rw [Complex.norm_exp, show (z ^ 2).re = σ ^ 2 + -(y ^ 2) by
        rw [sq]; simp [z, Complex.mul_re]; ring, Real.exp_add]
    have hXz : ‖(X : ℂ) ^ z‖ = X ^ σ := (by rw [norm_cpow_eq_rpow_re_of_pos hX_pos]; simp [z])
    have hfac_bd :
        ‖RiemannZeta.chiFactor (s - z) * RiemannZeta.chiFactor (s' - z) * (X : ℂ) ^ (-z) -
            (X : ℂ) ^ z‖ * rexp (σ ^ 2) * rexp (-(y ^ 2)) ≤
          (A₁ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2))) +
            (A₂ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (8 : ℝ) * rexp (-(y ^ 2 / 2))) := by
      by_cases hy : |y| ≤ t ^ (1 / 4 : ℝ)
      · have hXne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX_pos.ne'
        rw [show RiemannZeta.chiFactor (s - z) * RiemannZeta.chiFactor (s' - z) *
            (X : ℂ) ^ (-z) - (X : ℂ) ^ z = (X : ℂ) ^ z *
            (RiemannZeta.chiFactor (s - z) * RiemannZeta.chiFactor (s' - z) *
              (X : ℂ) ^ (-(2 * z)) - 1) by
          rw [mul_sub, mul_one, mul_left_comm ((X : ℂ) ^ z), ← cpow_add _ _ hXne,
            show z + -(2 * z) = -z by ring], norm_mul, hXz]
        have hst := norm_chiFactor_prod_sub_one_le hσ_lo hσ_hi ht hy
        have hXσ : X ^ σ ≤ t ^ σ := rpow_le_rpow hX_pos.le hX_le (by linarith)
        have h2y : (2 + |y|) ^ 2 ≤ 4 * (1 + |y|) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
          exact (pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg y] :
            2 + |y| ≤ 2 * (1 + |y|)) 2).trans_eq (by ring)
        have hpow_t : t ^ σ / t = t ^ (-(1 / 2 : ℝ) + δ) := by
          rw [div_eq_mul_inv, ← rpow_neg_one, ← rpow_add ht_pos]; congr 1; dsimp only [σ]; ring
        have hnn2 : 0 ≤ (A₂ * t ^ (-(1 / 2 : ℝ) + δ)) *
            ((1 + |y|) ^ (8 : ℝ) * rexp (-(y ^ 2 / 2))) := by positivity
        calc _ ≤ t ^ σ * (15 * (4 * (1 + |y|) ^ (2 : ℝ)) / t) * rexp (σ ^ 2) *
                rexp (-(y ^ 2)) := by gcongr; exact hst.trans (by gcongr)
          _ = (A₁ * (t ^ σ / t)) * ((1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2))) := by
              dsimp only [A₁]; ring
          _ = (A₁ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2))) := by
              rw [hpow_t]
          _ ≤ _ := le_add_of_nonneg_right hnn2
      · push Not at hy
        have hsqt_le_y2 : √t ≤ y ^ 2 := by
          have h1 := pow_le_pow_left₀ (rpow_nonneg ht_pos.le _) hy.le 2
          rwa [show (t ^ (1 / 4 : ℝ)) ^ 2 = √t by
            rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht_pos.le]; norm_num,
            sq_abs] at h1
        have ht_le_y4 : t ≤ y ^ 4 := by
          have h1 := pow_le_pow_left₀ (sqrt_nonneg t) hsqt_le_y2 2
          rwa [sq_sqrt ht_pos.le, ← pow_mul] at h1
        have hXinv : ‖(X : ℂ) ^ (-z)‖ ≤ 1 := by
          rw [norm_cpow_eq_rpow_re_of_pos hX_pos, show (-z).re = -σ by simp [z]]
          exact rpow_le_one_of_one_le_of_nonpos hX_ge1 (by linarith)
        have hχ_bd : ∀ w : ℂ, w.re = 1 / 2 - σ → |w.im| ≤ t + |y| →
            ‖RiemannZeta.chiFactor w‖ ≤ Cχ * (1 + t + |y|) := fun w hre him ↦ by
          have h := hCχ w (by linarith) (by linarith); rw [show 1 / 2 - w.re = σ by linarith] at h
          have h1 : (1 + |w.im|) ^ σ ≤ (1 + t + |y|) ^ (1 : ℝ) :=
            (rpow_le_rpow (by positivity) (by linarith) (by linarith)).trans
              (rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by linarith))
          rw [rpow_one] at h1; exact h.trans (mul_le_mul_of_nonneg_left h1 hCχ_pos.le)
        have hχ1 := hχ_bd (s - z) (by simp [s, z]) (by
          rw [show (s - z).im = t - y by simp [s, z]]
          have := abs_sub t y; rwa [abs_of_pos ht_pos] at this)
        have hχ2 := hχ_bd (s' - z) (by simp [s', z]) (by
          rw [show (s' - z).im = -(t + y) by simp [s', z]; ring, abs_neg]
          have := abs_add_le t y; rwa [abs_of_pos ht_pos] at this)
        have hy4_le : y ^ 4 ≤ (1 + |y|) ^ 4 := by
          rw [show y ^ 4 = |y| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]]
          exact pow_le_pow_left₀ (abs_nonneg y) (by linarith) 4
        have h1ty : 1 + t + |y| ≤ 3 * (1 + |y|) ^ 4 := by
          linarith [le_self_pow₀ (by linarith [abs_nonneg y] : 1 ≤ 1 + |y|) (by norm_num : 4 ≠ 0)]
        have h1ty_sq : (1 + t + |y|) ^ 2 ≤ 9 * (1 + |y|) ^ (8 : ℝ) := by
          rw [show (8 : ℝ) = (8 : ℕ) by norm_num, rpow_natCast]
          exact (pow_le_pow_left₀ (by positivity) h1ty 2).trans_eq (by ring)
        have hXσ_le : X ^ σ ≤ (1 + |y|) ^ (8 : ℝ) := by
          rw [show (8 : ℝ) = (8 : ℕ) by norm_num, rpow_natCast]
          have h1 : X ^ σ ≤ t := (rpow_le_rpow_of_exponent_le hX_ge1
            (by linarith : σ ≤ 1)).trans (by rw [rpow_one]; exact hX_le)
          linarith [pow_le_pow_right₀ (by linarith [abs_nonneg y] : 1 ≤ 1 + |y|)
            (by norm_num : 4 ≤ 8)]
        have hdiff_le : ‖RiemannZeta.chiFactor (s - z) * RiemannZeta.chiFactor (s' - z) *
              (X : ℂ) ^ (-z) - (X : ℂ) ^ z‖ ≤ (9 * Cχ ^ 2 + 1) * (1 + |y|) ^ (8 : ℝ) := by
          have htri := norm_sub_le
            (RiemannZeta.chiFactor (s - z) * RiemannZeta.chiFactor (s' - z) * (X : ℂ) ^ (-z))
            ((X : ℂ) ^ z)
          rw [norm_mul, norm_mul, hXz] at htri
          have hprod : ‖RiemannZeta.chiFactor (s - z)‖ * ‖RiemannZeta.chiFactor (s' - z)‖ *
              ‖(X : ℂ) ^ (-z)‖ ≤ 9 * Cχ ^ 2 * (1 + |y|) ^ (8 : ℝ) := by
            calc _ ≤ (Cχ * (1 + t + |y|)) * (Cχ * (1 + t + |y|)) * 1 :=
                  mul_le_mul (mul_le_mul hχ1 hχ2 (norm_nonneg _) (by positivity)) hXinv
                    (norm_nonneg _) (by positivity)
              _ = Cχ ^ 2 * (1 + t + |y|) ^ 2 := by ring
              _ ≤ Cχ ^ 2 * (9 * (1 + |y|) ^ (8 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1ty_sq (sq_nonneg _)
              _ = 9 * Cχ ^ 2 * (1 + |y|) ^ (8 : ℝ) := by ring
          linarith
        have hexp_split : rexp (-(y ^ 2)) ≤ (8 * t ^ (-(1 / 2 : ℝ) + δ)) * rexp (-(y ^ 2 / 2)) := by
          have hhalf : rexp (-(y ^ 2 / 2)) ≤ 8 / t := by
            have h1 := Real.exp_le_exp.mpr (by linarith : -(y ^ 2 / 2) ≤ -(√t / 2))
            have hsum := sum_le_exp_of_nonneg (by positivity : 0 ≤ √t / 2) 3
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
            have h2 : t / 8 ≤ rexp (√t / 2) := by
              have : (√t / 2) ^ 2 = t / 4 := (by rw [div_pow, sq_sqrt ht_pos.le]; norm_num)
              norm_num at hsum; nlinarith [sqrt_nonneg t]
            exact h1.trans (by
              rw [Real.exp_neg, show (8 : ℝ) / t = (t / 8)⁻¹ by rw [inv_div]]
              exact inv_anti₀ (by positivity) h2)
          have ht_inv_le : 1 / t ≤ t ^ (-(1 / 2 : ℝ) + δ) := by
            rw [one_div, ← rpow_neg_one]
            exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [show rexp (-(y ^ 2)) = rexp (-(y ^ 2 / 2)) * rexp (-(y ^ 2 / 2)) by
            rw [← Real.exp_add]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            (hhalf.trans (by rw [show 8 / t = 8 * (1 / t) by ring]; gcongr)) (Real.exp_pos _).le
        have hnn1 : 0 ≤ (A₁ * t ^ (-(1 / 2 : ℝ) + δ)) *
            ((1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2))) := by positivity
        calc _ ≤ ((9 * Cχ ^ 2 + 1) * (1 + |y|) ^ (8 : ℝ)) * rexp (σ ^ 2) *
                ((8 * t ^ (-(1 / 2 : ℝ) + δ)) * rexp (-(y ^ 2 / 2))) := by gcongr
          _ = (A₂ * t ^ (-(1 / 2 : ℝ) + δ)) * ((1 + |y|) ^ (8 : ℝ) * rexp (-(y ^ 2 / 2))) := by
                dsimp only [A₂]; ring
          _ ≤ _ := le_add_of_nonneg_left hnn1
    rw [norm_div, norm_mul, norm_mul, norm_mul, hexp_z]
    calc _ ≤ ‖RiemannZeta.chiFactor (s - z) * RiemannZeta.chiFactor (s' - z) * (X : ℂ) ^ (-z) -
              (X : ℂ) ^ z‖ * (1 + 1 / δ) * (1 + 1 / δ) *
              (rexp (σ ^ 2) * rexp (-(y ^ 2))) / σ := by gcongr
      _ = Mζ * (‖RiemannZeta.chiFactor (s - z) * RiemannZeta.chiFactor (s' - z) * (X : ℂ) ^ (-z) -
            (X : ℂ) ^ z‖ * rexp (σ ^ 2) * rexp (-(y ^ 2))) := by dsimp only [Mζ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac_bd (by positivity)
  have hint_bd := norm_integral_le_of_norm_le hdom (Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add (hI₂_int.const_mul _) (hI₈_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_bd
  rw [norm_mul]
  calc ‖(1 : ℂ) / (2 * (π : ℂ))‖ * ‖∫ y : ℝ, _‖
      ≤ 1 * (Mζ * (A₁ * t ^ (-(1 / 2 : ℝ) + δ) * I₂ + A₂ * t ^ (-(1 / 2 : ℝ) + δ) * I₈)) :=
        mul_le_mul h2pi_inv hint_bd (norm_nonneg _) (by norm_num)
    _ = Mζ * (A₁ * I₂ + A₂ * I₈) * t ^ (-(1 / 2 : ℝ) + δ) := by ring
    _ ≤ C₀ * t ^ (-(1 / 2 : ℝ) + δ) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith) (by positivity)

/-! ### Section 3: Contour Shift, Double Dirichlet Series, and Smoothed AFE -/
/-- The smoothed diagonal sum `2 ∑' n : ℕ, (n + 1)⁻¹ * gaussWeight (2π (n + 1)² / t)`. -/
noncomputable def secondMomentDiag (t : ℝ) : ℝ :=
  2 * ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t)
/-- Definitional unfolding of `Papers.arxiv_2411_05573.secondMomentDiag`. -/
theorem secondMomentDiag_def (t : ℝ) :
    secondMomentDiag t =
      2 * ∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t) := rfl
/-- The `(m, n)` off-diagonal summand at height `t` (guarded to `0` on the diagonal `m = n`). -/
noncomputable def secondMomentOffDiagTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 then 0 else
    ((((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
      cexp (((t * Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℝ) : ℂ) * I) *
      (gaussWeight (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t) : ℂ)
/-- Definitional unfolding of `Papers.arxiv_2411_05573.secondMomentOffDiagTerm`. -/
theorem secondMomentOffDiagTerm_def (t : ℝ) (p : ℕ × ℕ) :
    secondMomentOffDiagTerm t p = if p.1 = p.2 then 0 else
      ((((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        cexp (((t * Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℝ) : ℂ) * I) *
        (gaussWeight (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t) : ℂ) := rfl
/-- The smoothed off-diagonal sum `2 * Re (∑' p, secondMomentOffDiagTerm t p)`. -/
noncomputable def secondMomentOffDiag (t : ℝ) : ℝ :=
  2 * (∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p).re
/-- Definitional unfolding of `Papers.arxiv_2411_05573.secondMomentOffDiag`. -/
theorem secondMomentOffDiag_def (t : ℝ) :
    secondMomentOffDiag t = 2 * (∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p).re := rfl
private lemma summable_nat_add_one_rpow {α : ℝ} (hα : 1 < α) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) := by
  refine ((summable_nat_rpow_inv.mpr hα).comp_injective Nat.succ_injective).congr fun n ↦ ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := (by positivity)
  simp only [Function.comp_def, Nat.cast_succ, rpow_neg hn]
/-- Absolute summability of the diagonal summand in `secondMomentDiag` for `t > 0`. -/
theorem summable_secondMomentDiagTerm {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t)) := by
  refine ((summable_nat_add_one_rpow (by norm_num : (1 : ℝ) < 5)).mul_left
    (rexp 4 * t ^ 2 / (4 * π ^ 2))).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (by positivity) (gaussWeight_pos _).le) fun n ↦ ?_
  have hn : 0 < (n : ℝ) + 1 := (by positivity)
  calc ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t)
      ≤ ((n : ℝ) + 1)⁻¹ * (rexp 4 / (2 * π * ((n : ℝ) + 1) ^ 2 / t) ^ 2) :=
        mul_le_mul_of_nonneg_left (gaussWeight_le_exp_four_div_sq (by positivity)) (by positivity)
    _ = (rexp 4 * t ^ 2 / (4 * π ^ 2)) * ((n : ℝ) + 1) ^ (-(5 : ℝ)) := by
        rw [rpow_neg hn.le, show (5 : ℝ) = (5 : ℕ) by norm_num, rpow_natCast]
        field_simp [hn.ne', pi_pos.ne', ht.ne']; ring
/-- Norm bound for `secondMomentOffDiagTerm t p` uniform over `0 < t ≤ T`. -/
theorem norm_secondMomentOffDiagTerm_le {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) (p : ℕ × ℕ) :
    ‖secondMomentOffDiagTerm t p‖ ≤ (rexp 4 * T ^ 2 / (4 * π ^ 2)) * (((p.1 : ℝ) + 1) ^ (-(5 / 2 :
    ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  rw [secondMomentOffDiagTerm_def]; split_ifs
  · rw [norm_zero]; positivity
  · have ha : 0 < (p.1 : ℝ) + 1 := by positivity
    have hb : 0 < (p.2 : ℝ) + 1 := (by positivity)
    rw [norm_mul, norm_mul, norm_real, norm_real, norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (gaussWeight_pos _).le]
    have hpow : (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
        (((p.1 : ℝ) + 1) ^ 2 * ((p.2 : ℝ) + 1) ^ 2)⁻¹ =
        ((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) := by
      rw [mul_rpow ha.le hb.le, mul_inv,
        show (((p.1 : ℝ) + 1) ^ 2)⁻¹ = ((p.1 : ℝ) + 1) ^ (-(2 : ℝ)) by
          rw [rpow_neg ha.le, show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast],
        show (((p.2 : ℝ) + 1) ^ 2)⁻¹ = ((p.2 : ℝ) + 1) ^ (-(2 : ℝ)) by
          rw [rpow_neg hb.le, show (2 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]]
      calc _ = (((p.1 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((p.1 : ℝ) + 1) ^ (-(2 : ℝ))) *
              (((p.2 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(2 : ℝ))) := by ring
        _ = _ := by rw [← rpow_add ha, ← rpow_add hb]; norm_num
    have ht2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.le htT 2
    calc _ ≤ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            (rexp 4 / (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t) ^ 2) :=
          mul_le_mul_of_nonneg_left (gaussWeight_le_exp_four_div_sq (by positivity)) (by positivity)
      _ = (rexp 4 * t ^ 2 / (4 * π ^ 2)) *
            (((p.1 : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * ((p.2 : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
          rw [← hpow]; field_simp [ha.ne', hb.ne', pi_pos.ne', ht.ne']; ring
      _ ≤ _ := by gcongr
/-- Absolute summability of `secondMomentOffDiagTerm t` over `ℕ × ℕ` for `t > 0`. -/
theorem summable_secondMomentOffDiagTerm {t : ℝ} (ht : 0 < t) :
    Summable (secondMomentOffDiagTerm t) := by
  have h1 := summable_nat_add_one_rpow (by norm_num : (1 : ℝ) < 5 / 2)
  exact Summable.of_norm_bounded
    ((h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _)
    (norm_secondMomentOffDiagTerm_le ht le_rfl)
private lemma differentiableAt_dslope_zeta_pole {g : ℂ → ℂ} {p q₁ q₂ c₀ : ℂ} (hp1 : p ≠ q₁) (hp2 :
    p ≠ q₂) (hc : c₀ + p = 1) (hg : DifferentiableOn ℂ g ({z : ℂ | z ≠ q₁} ∩ {z : ℂ | z ≠ q₂})) :
    DifferentiableAt ℂ (fun z : ℂ ↦ if z = p then riemannZeta₀ 1 * g p + dslope g p p else
    riemannZeta (c₀ + z) * g z - g p * (z - p)⁻¹) p := by
  have hmem : ({z : ℂ | z ≠ q₁} ∩ {z : ℂ | z ≠ q₂}) ∈ 𝓝 p :=
    (isOpen_ne.inter isOpen_ne).mem_nhds ⟨hp1, hp2⟩
  have hd0 := (differentiable_riemannZeta₀.differentiableAt.comp p
    (differentiableAt_id.const_add c₀)).mul ((hg p ⟨hp1, hp2⟩).differentiableAt hmem)
  have hd1 := ((differentiableOn_dslope hmem).mpr hg).differentiableAt hmem
  refine (hd0.add hd1).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with z _
  change (if z = p then riemannZeta₀ 1 * g p + dslope g p p
      else riemannZeta (c₀ + z) * g z - g p * (z - p)⁻¹) =
    riemannZeta₀ (c₀ + z) * g z + dslope g p z
  by_cases hzp : z = p
  · subst hzp; simp [hc]
  · simp only [hzp, ↓reduceIte]
    have hcz : c₀ + z ≠ 1 := fun h ↦ hzp (by linear_combination h - hc)
    rw [dslope_of_ne g hzp, slope_def_field, riemannZeta_eq_inv_sub_add hcz,
      show c₀ + z - 1 = z - p by linear_combination hc]
    field_simp [sub_ne_zero.mpr hzp]; ring
private lemma rectInt_zeta_prod_eq {σ t U : ℝ} (hσ0 : 1 / 2 < σ) (ht : 10 ≤ t) (hU : t + 2 ≤ U) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; let X : ℝ := t / (2 * π)
    let F : ℂ → ℂ := fun w ↦
      riemannZeta (s + w) * riemannZeta (1 - s + w) * (X : ℂ) ^ w * cexp (w ^ 2) / w
    let R₁ : ℂ := riemannZeta (2 - 2 * s) * (X : ℂ) ^ (1 - s) * cexp ((1 - s) ^ 2) / (1 - s)
    let R₂ : ℂ := riemannZeta (2 * s) * (X : ℂ) ^ s * cexp (s ^ 2) / s
    RiemannZeta.rectInt F (-σ) σ (-U) U =
      2 * (π : ℂ) * I * (riemannZeta s * riemannZeta (1 - s) + R₁ + R₂) := by
  intro s X F R₁ R₂; have hX_ne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by dsimp only [X]; positivity)
  set p₀ : ℂ := 0; set p₁ : ℂ := 1 - s; set p₂ : ℂ := s; have hp₀_re : p₀.re = 0 := (by simp [p₀])
  have hp₀_im : p₀.im = 0 := (by simp [p₀])
  have hp₁_re : p₁.re = 1 / 2 := (by simp [p₁, s]; norm_num)
  have hp₁_im : p₁.im = -t := (by simp [p₁, s]); have hp₂_re : p₂.re = 1 / 2 := (by simp [p₂, s])
  have hp₂_im : p₂.im = t := (by simp [p₂, s])
  have hp01 : p₀ ≠ p₁ := fun h ↦ by have := congrArg Complex.im h; linarith
  have hp02 : p₀ ≠ p₂ := fun h ↦ by have := congrArg Complex.im h; linarith
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg Complex.im h; linarith
  set K : ℂ → ℂ := fun w ↦ (X : ℂ) ^ w * cexp (w ^ 2); have hK_diff : Differentiable ℂ K :=
    (differentiable_id.const_cpow (Or.inl hX_ne)).mul (differentiable_id.pow 2).cexp
  set H0 : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * riemannZeta (1 - s + w) * K w
  set g1 : ℂ → ℂ := fun w ↦ riemannZeta (1 - s + w) * K w / w
  set g2 : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * K w / w; have hR1_eq : R₁ = g1 p₁ := by
    dsimp only [R₁, g1, K, p₁]; rw [show 1 - s + (1 - s) = 2 - 2 * s by ring]; ring
  have hR2_eq : R₂ = g2 p₂ := (by dsimp only [R₂, g2, K, p₂]; rw [show s + s = 2 * s by ring]; ring)
  set R : ℂ → ℂ := fun w ↦ if w = p₀ then dslope H0 p₀ p₀ - R₁ * (p₀ - p₁)⁻¹ - R₂ * (p₀ - p₂)⁻¹
    else if w = p₁ then
      riemannZeta₀ 1 * g1 p₁ + dslope g1 p₁ p₁ - H0 p₀ * (p₁ - p₀)⁻¹ - R₂ * (p₁ - p₂)⁻¹
    else if w = p₂ then
      riemannZeta₀ 1 * g2 p₂ + dslope g2 p₂ p₂ - H0 p₀ * (p₂ - p₀)⁻¹ - R₁ * (p₂ - p₁)⁻¹
    else F w - H0 p₀ * (w - p₀)⁻¹ - R₁ * (w - p₁)⁻¹ - R₂ * (w - p₂)⁻¹
  have hd_pole : ∀ (c p w : ℂ), w ≠ p → DifferentiableAt ℂ (fun z : ℂ ↦ c * (z - p)⁻¹) w :=
    fun _ _ _ h ↦ (differentiableAt_const _).mul
      ((differentiableAt_id.sub_const _).inv (sub_ne_zero.mpr h))
  have hR_diff : Differentiable ℂ R := fun w ↦ by
    have hsub1 : ∀ z : ℂ, z ≠ p₁ → s + z ≠ 1 :=
      fun z hz h ↦ hz (by dsimp only [p₁]; linear_combination h)
    have hsub2 : ∀ z : ℂ, z ≠ p₂ → 1 - s + z ≠ 1 :=
      fun z hz h ↦ hz (by dsimp only [p₂]; linear_combination h)
    by_cases hw0 : w = p₀
    · subst hw0
      have hmem : ({z : ℂ | z ≠ p₁} ∩ {z : ℂ | z ≠ p₂}) ∈ 𝓝 p₀ :=
        (isOpen_ne.inter isOpen_ne).mem_nhds ⟨hp01, hp02⟩
      have hH0_on : DifferentiableOn ℂ H0 ({z : ℂ | z ≠ p₁} ∩ {z : ℂ | z ≠ p₂}) := fun z hz ↦
        ((((differentiableAt_riemannZeta (hsub1 z hz.1)).comp z (differentiableAt_id.const_add
            s)).mul ((differentiableAt_riemannZeta (hsub2 z hz.2)).comp z
            (differentiableAt_id.const_add (1 - s)))).mul (hK_diff z)).differentiableWithinAt
      have hd1 := ((differentiableOn_dslope hmem).mpr hH0_on).differentiableAt hmem
      refine ((hd1.sub (hd_pole R₁ p₁ p₀ hp01)).sub
        (hd_pole R₂ p₂ p₀ hp02)).congr_of_eventuallyEq ?_
      filter_upwards [hmem] with z hz
      have hz1 : z ≠ p₁ := hz.1; have hz2 : z ≠ p₂ := hz.2
      change R z = (dslope H0 p₀ z - R₁ * (z - p₁)⁻¹) - R₂ * (z - p₂)⁻¹; by_cases hzp : z = p₀
      · subst hzp; simp [R]
      · dsimp only [R]; simp only [hzp, hz1, hz2, ↓reduceIte]
        rw [dslope_of_ne H0 hzp, slope_def_field]
        dsimp only [F, H0, K, p₀]; simp only [sub_zero]; field_simp [hzp]
    · by_cases hw1 : w = p₁
      · subst hw1
        have hg1_on : DifferentiableOn ℂ g1 ({z : ℂ | z ≠ p₀} ∩ {z : ℂ | z ≠ p₂}) := fun z hz ↦
          ((((differentiableAt_riemannZeta (hsub2 z hz.2)).comp z (differentiableAt_id.const_add (1
              - s))).mul (hK_diff z)).div differentiableAt_id hz.1).differentiableWithinAt
        have hd_m := differentiableAt_dslope_zeta_pole (c₀ := s) hp01.symm hp12
          (by dsimp only [p₁]; ring) hg1_on
        refine ((hd_m.sub (hd_pole (H0 p₀) p₀ p₁ hp01.symm)).sub
          (hd_pole R₂ p₂ p₁ hp12)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨hp01.symm, hp12⟩] with z hz
        have hz0 : z ≠ p₀ := hz.1; have hz2 : z ≠ p₂ := hz.2
        change R z = ((if z = p₁ then riemannZeta₀ 1 * g1 p₁ + dslope g1 p₁ p₁ else riemannZeta (s
            + z) * g1 z - g1 p₁ * (z - p₁)⁻¹) - H0 p₀ * (z - p₀)⁻¹) - R₂ * (z - p₂)⁻¹
        by_cases hzp : z = p₁
        · subst hzp; simp [R, hp01.symm]
        · dsimp only [R]; simp only [hz0, hzp, hz2, ↓reduceIte]; rw [hR1_eq]; dsimp only [F, g1]
          ring
      · by_cases hw2 : w = p₂
        · subst hw2
          have hg2_on : DifferentiableOn ℂ g2 ({z : ℂ | z ≠ p₀} ∩ {z : ℂ | z ≠ p₁}) := fun z hz ↦
            ((((differentiableAt_riemannZeta (hsub1 z hz.2)).comp z (differentiableAt_id.const_add
                s)).mul (hK_diff z)).div differentiableAt_id hz.1).differentiableWithinAt
          have hd_m := differentiableAt_dslope_zeta_pole (c₀ := 1 - s) hp02.symm hp12.symm
            (by dsimp only [p₂]; ring) hg2_on
          refine ((hd_m.sub (hd_pole (H0 p₀) p₀ p₂ hp02.symm)).sub
            (hd_pole R₁ p₁ p₂ hp12.symm)).congr_of_eventuallyEq ?_
          filter_upwards [(isOpen_ne.inter isOpen_ne).mem_nhds ⟨hp02.symm, hp12.symm⟩] with z hz
          have hz0 : z ≠ p₀ := hz.1; have hz1 : z ≠ p₁ := hz.2
          change R z = ((if z = p₂ then riemannZeta₀ 1 * g2 p₂ + dslope g2 p₂ p₂ else riemannZeta
              (1 - s + z) * g2 z - g2 p₂ * (z - p₂)⁻¹) - H0 p₀ * (z - p₀)⁻¹) - R₁ * (z - p₁)⁻¹
          by_cases hzp : z = p₂
          · subst hzp; simp [R, hp02.symm, hp12.symm]
          · dsimp only [R]; simp only [hz0, hz1, hzp, ↓reduceIte]; rw [hR2_eq]; dsimp only [F, g2]
            ring
        · have hFd : DifferentiableAt ℂ F w :=
            ((((differentiableAt_riemannZeta (hsub1 w hw1)).comp w (differentiableAt_id.const_add
                s)).mul ((differentiableAt_riemannZeta (hsub2 w hw2)).comp w
                (differentiableAt_id.const_add (1 - s)))).mul (differentiableAt_id.const_cpow
                (Or.inl hX_ne)) |>.mul (differentiableAt_id.pow 2).cexp).div differentiableAt_id
                hw0
          refine (((hFd.sub (hd_pole (H0 p₀) p₀ w hw0)).sub (hd_pole R₁ p₁ w hw1)).sub
            (hd_pole R₂ p₂ w hw2)).congr_of_eventuallyEq ?_
          filter_upwards [((isOpen_ne.inter isOpen_ne).inter isOpen_ne).mem_nhds
            ⟨⟨hw0, hw1⟩, hw2⟩] with z hz
          have hz0 : z ≠ p₀ := hz.1.1; have hz1 : z ≠ p₁ := hz.1.2; have hz2 : z ≠ p₂ := hz.2
          change R z = ((F z - H0 p₀ * (z - p₀)⁻¹) - R₁ * (z - p₁)⁻¹) - R₂ * (z - p₂)⁻¹
          dsimp only [R]; simp only [hz0, hz1, hz2, ↓reduceIte]
  set E : Set ℂ := uIcc (-σ) σ ×ℂ {-U, U} ∪ {-σ, σ} ×ℂ uIcc (-U) U
  have hcongr : RiemannZeta.rectInt F (-σ) σ (-U) U =
      RiemannZeta.rectInt (fun z ↦ R z + H0 p₀ * (z - p₀)⁻¹ + R₁ * (z - p₁)⁻¹ +
        R₂ * (z - p₂)⁻¹) (-σ) σ (-U) U := by
    have heq_on : ∀ z ∈ E,
        F z = R z + H0 p₀ * (z - p₀)⁻¹ + R₁ * (z - p₁)⁻¹ + R₂ * (z - p₂)⁻¹ := fun z hz ↦ by
      simp only [E, mem_union, mem_reProdIm, mem_insert_iff, mem_singleton_iff] at hz
      have hne : z ≠ p₀ ∧ z ≠ p₁ ∧ z ≠ p₂ := by
        rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩ <;>
          exact ⟨fun heq ↦ by rw [heq] at h; linarith, fun heq ↦ by rw [heq] at h; linarith,
            fun heq ↦ by rw [heq] at h; linarith⟩
      dsimp only [R]; simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte]; ring
    refine RiemannZeta.rectInt_congr (fun x hx ↦ heq_on _ (Or.inl ⟨by simpa using hx, by simp⟩))
      (fun x hx ↦ heq_on _ (Or.inl ⟨by simpa using hx, by simp⟩))
      (fun y hy ↦ heq_on _ (Or.inr ⟨by simp, by simpa using hy⟩))
      (fun y hy ↦ heq_on _ (Or.inr ⟨by simp, by simpa using hy⟩))
  have hc_pole : ∀ (c p : ℂ), p.re ≠ -σ → p.re ≠ σ → p.im ≠ -U → p.im ≠ U →
      ContinuousOn (fun z : ℂ ↦ c * (z - p)⁻¹) E := fun _ _ h1 h2 h3 h4 ↦
    continuousOn_const.mul (RiemannZeta.continuousOn_rectEdges_inv_sub h1 h2 h3 h4)
  have hc0 := hc_pole (H0 p₀) p₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hc1 := hc_pole R₁ p₁ (by linarith) (by linarith) (by linarith) (by linarith)
  have hc2 := hc_pole R₂ p₂ (by linarith) (by linarith) (by linarith) (by linarith)
  have hcR0 : ContinuousOn (fun z : ℂ ↦ R z + H0 p₀ * (z - p₀)⁻¹) E :=
    hR_diff.continuous.continuousOn.add hc0
  have hcR01 : ContinuousOn (fun z : ℂ ↦ R z + H0 p₀ * (z - p₀)⁻¹ + R₁ * (z - p₁)⁻¹) E :=
    hcR0.add hc1
  rw [hcongr, RiemannZeta.rectInt_add_continuous hcR01 hc2, RiemannZeta.rectInt_add_continuous hcR0
      hc1, RiemannZeta.rectInt_add_continuous hR_diff.continuous.continuousOn hc0,
      RiemannZeta.rectInt_eq_zero_of_diff (by linarith) (by linarith) hR_diff.differentiableOn,
      zero_add, RiemannZeta.rectInt_const_mul, RiemannZeta.rectInt_const_mul,
      RiemannZeta.rectInt_const_mul, RiemannZeta.rectInt_inv_sub (by linarith) (by linarith) (by
      linarith) (by linarith), RiemannZeta.rectInt_inv_sub (by linarith) (by linarith) (by
      linarith) (by linarith), RiemannZeta.rectInt_inv_sub (by linarith) (by linarith) (by
      linarith) (by linarith)]
  have hH0_val : H0 p₀ = riemannZeta s * riemannZeta (1 - s) := (by simp [H0, K, p₀])
  rw [hH0_val]; ring
private lemma vertical_shift_zeta_prod {σ t : ℝ} (hσ0 : 1 / 2 < σ) (hσ1 : σ ≤ 1) (ht : 10 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; let X : ℝ := t / (2 * π)
    let F : ℂ → ℂ := fun w ↦
      riemannZeta (s + w) * riemannZeta (1 - s + w) * (X : ℂ) ^ w * cexp (w ^ 2) / w
    let R₁ : ℂ := riemannZeta (2 - 2 * s) * (X : ℂ) ^ (1 - s) * cexp ((1 - s) ^ 2) / (1 - s)
    let R₂ : ℂ := riemannZeta (2 * s) * (X : ℂ) ^ s * cexp (s ^ 2) / s
    Integrable (fun y : ℝ ↦ F (↑σ + ↑y * I)) volume ∧
    Integrable (fun y : ℝ ↦ F ((-σ : ℂ) + (y : ℂ) * I)) volume ∧
    (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F (↑σ + ↑y * I)) -
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-σ : ℂ) + (y : ℂ) * I)) =
      riemannZeta s * riemannZeta (1 - s) + R₁ + R₂ := by
  intro s X F R₁ R₂; have ht_pos : 0 < t := (by linarith)
  have hX_pos : 0 < X := (by dsimp only [X]; positivity)
  have hX_ne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX_pos.ne'
  obtain ⟨Cs, Bs, hCs_pos, hBs_nn, hζ_strip⟩ :=
    RiemannZeta.exists_norm_riemannZeta_le_on_strip (-(1 / 2)) (3 / 2)
  have hF_bd : ∀ x y : ℝ, -σ ≤ x → x ≤ σ → t + 2 ≤ |y| → ‖F (↑x + ↑y * I)‖ ≤
        (Cs ^ 2 * max X X⁻¹ * rexp 1 * (1 + t) ^ (2 * Bs)) *
          ((1 + |y|) ^ (2 * Bs) * rexp (-(y ^ 2))) := by
    intro x y hx1 hx2 hy; set w : ℂ := (x : ℂ) + (y : ℂ) * I; have hw_norm : 1 ≤ ‖w‖ := by
      have h := abs_im_le_norm w; simp only [w, Complex.add_im, ofReal_im, Complex.mul_im,
          ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at h; linarith
    have hζ_sub : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 2 → 1 ≤ |z.im| → |z.im| ≤ t + |y| →
        ‖riemannZeta z‖ ≤ Cs * (1 + t + |y|) ^ Bs := fun z h1 h2 h3 h4 ↦
      (hζ_strip z h1 h2 h3).trans
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) (by linarith) hBs_nn) hCs_pos.le)
    have hζ1 := hζ_sub (s + w) (by simp [s, w]; linarith) (by simp [s, w]; linarith)
      (by rw [show (s + w).im = t + y by simp [s, w]]
          have h := abs_sub_abs_le_abs_add y t; rw [add_comm y t, abs_of_pos ht_pos] at h; linarith)
      (by rw [show (s + w).im = t + y by simp [s, w]]
          linarith [(abs_add_le t y).trans (by rw [abs_of_pos ht_pos])])
    have hζ2 := hζ_sub (1 - s + w) (by simp [s, w]; linarith) (by simp [s, w]; linarith)
      (by rw [show (1 - s + w).im = y - t by simp [s, w]; ring]
          have h := abs_sub_abs_le_abs_sub y t; rw [abs_of_pos ht_pos] at h; linarith)
      (by rw [show (1 - s + w).im = y - t by simp [s, w]; ring]
          have h := abs_sub y t; rw [abs_of_pos ht_pos] at h; linarith)
    have hXw : ‖(X : ℂ) ^ w‖ ≤ max X X⁻¹ := by
      rw [norm_cpow_eq_rpow_re_of_pos hX_pos, show w.re = x by simp [w]]
      rcases le_or_gt 1 X with hX1 | hX1
      · exact (rpow_le_rpow_of_exponent_le hX1 (by linarith : x ≤ 1)).trans
          (by rw [rpow_one]; exact le_max_left _ _)
      · exact (rpow_le_rpow_of_exponent_ge hX_pos hX1.le (by linarith : -1 ≤ x)).trans
          (by rw [rpow_neg_one]; exact le_max_right _ _)
    have hexpw : ‖cexp (w ^ 2)‖ ≤ rexp 1 * rexp (-(y ^ 2)) := by
      rw [Complex.norm_exp, show (w ^ 2).re = x ^ 2 + -(y ^ 2) by
        rw [sq]; simp [w, Complex.mul_re]; ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
    have hpow : (1 + t + |y|) ^ Bs * (1 + t + |y|) ^ Bs ≤
        (1 + t) ^ (2 * Bs) * (1 + |y|) ^ (2 * Bs) := by
      rw [← rpow_add (by positivity), ← two_mul, ← mul_rpow (by positivity) (by positivity)]
      exact rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg y]) (by positivity)
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul, norm_mul]
    refine (div_le_self (by positivity) hw_norm).trans ?_
    calc _ ≤ (Cs * (1 + t + |y|) ^ Bs) * (Cs * (1 + t + |y|) ^ Bs) * max X X⁻¹ *
            (rexp 1 * rexp (-(y ^ 2))) := by gcongr
      _ = (Cs ^ 2 * max X X⁻¹ * rexp 1) * ((1 + t + |y|) ^ Bs * (1 + t + |y|) ^ Bs) *
            rexp (-(y ^ 2)) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ Cs ^ 2 * max X X⁻¹ * rexp 1))
            (Real.exp_pos (-(y ^ 2))).le
          linarith
  set C1 : ℝ := Cs ^ 2 * max X X⁻¹ * rexp 1 * (1 + t) ^ (2 * Bs)
  have hF_vert : ∀ x : ℝ, x = σ ∨ x = -σ →
      Integrable (fun y : ℝ ↦ F (↑x + ↑y * I)) volume := fun x hx ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F (↑x + ↑y * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hw0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; rcases hx with rfl | rfl <;> linarith
        have hsw1 : s + (↑x + ↑y * I) ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp [s] at this; rcases hx with rfl | rfl <;> linarith
        have hsw2 : 1 - s + (↑x + ↑y * I) ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp [s] at this; rcases hx with rfl | rfl <;> linarith
        have h1 : ContinuousAt (fun v : ℝ ↦ riemannZeta (s + (↑x + ↑v * I))) y :=
          ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hsw1).continuousAt
            (by fun_prop)
        have h2 : ContinuousAt (fun v : ℝ ↦ riemannZeta (1 - s + (↑x + ↑v * I))) y :=
          ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hsw2).continuousAt
            (by fun_prop)
        have h3 : ContinuousAt (fun v : ℝ ↦ (X : ℂ) ^ (↑x + ↑v * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hX_ne)).continuousAt
        have hc4 : Continuous (fun v : ℝ ↦ cexp ((↑x + ↑v * I) ^ 2)) := (by fun_prop)
        have hc5 : Continuous (fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I) := (by fun_prop)
        exact (((h1.mul h2).mul h3).mul hc4.continuousAt).div hc5.continuousAt hw0
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -(t + 2)) (b := t + 2)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max C1 (Mc * rexp ((t + 2) ^ 2))
    refine ((integrable_rpow_mul_exp_neg_sq (2 * Bs)).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : t + 2 ≤ |y|
    · exact (hF_bd x y (by rcases hx with rfl | rfl <;> linarith)
        (by rcases hx with rfl | rfl <;> linarith) hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hbd := hMc y (abs_le.mp hy.le); have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ (2 * Bs) :=
        one_le_rpow (by linarith [abs_nonneg y]) (by positivity)
      have hexp : rexp (-((t + 2) ^ 2)) ≤ rexp (-(y ^ 2)) := Real.exp_le_exp.mpr (by
          linarith [show y ^ 2 ≤ (t + 2) ^ 2 by
            rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hy.le 2])
      calc ‖F (↑x + ↑y * I)‖ ≤ Mc := hbd
        _ = Mc * rexp ((t + 2) ^ 2) * (1 * rexp (-((t + 2) ^ 2))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ (2 * Bs) * rexp (-(y ^ 2))) := mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexp (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_pos := hF_vert σ (Or.inl rfl)
  have hint_neg : Integrable (fun y : ℝ ↦ F ((-σ : ℂ) + (y : ℂ) * I)) volume := by
    simpa using hF_vert (-σ) (Or.inr rfl)
  have hhoriz : ∀ c : ℝ, |c| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-σ)..σ, F ((x : ℂ) + ((c * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun c hc ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set C2 : ℝ := 2 * σ * C1 * ((⌈2 * Bs⌉₊.factorial : ℝ) * rexp 2)
    have htail : Tendsto (fun U : ℝ ↦ C2 * rexp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))).const_mul C2
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (t + 2)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hcU : |c * U| = U := (by rw [abs_mul, hc, one_mul, abs_of_pos (by linarith)])
    have hsq : (c * U) ^ 2 = U ^ 2 := (by rw [← sq_abs (c * U), hcU])
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := -σ) (b := σ)
      (C := C1 * ((1 + U) ^ (2 * Bs) * rexp (-(U ^ 2)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : -σ ≤ σ)] at hx
        simpa only [hcU, hsq] using hF_bd x (c * U) hx.1.le hx.2 (by rw [hcU]; exact hU)
    refine hbd.trans ?_
    rw [show |σ - -σ| = 2 * σ by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]]
    calc C1 * ((1 + U) ^ (2 * Bs) * rexp (-(U ^ 2))) * (2 * σ)
        = (2 * σ * C1) * ((1 + U) ^ (2 * Bs) * rexp (-(U ^ 2))) := by ring
      _ ≤ (2 * σ * C1) * (((⌈2 * Bs⌉₊.factorial : ℝ) * rexp 2) * rexp (-(U ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_sq_le (2 * Bs) (by linarith)) (by positivity)
      _ = C2 * rexp (-(U ^ 2 / 2)) := by dsimp only [C2]; ring
  have hlim : Tendsto (fun U : ℝ ↦ RiemannZeta.rectInt F (-σ) σ (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F (↑σ + ↑y * I)) - I * (∫ y : ℝ, F ((-σ : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-σ)..σ, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-σ)..σ, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz 1 (by norm_num)
    have hright : Tendsto (fun U : ℝ ↦ ∫ y : ℝ in (-U)..U, F (↑σ + ↑y * I)) atTop
        (𝓝 (∫ y : ℝ, F (↑σ + ↑y * I))) := by
      simpa using intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id
    have hleft : Tendsto (fun U : ℝ ↦ ∫ y : ℝ in (-U)..U, F ((-σ : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 (∫ y : ℝ, F ((-σ : ℂ) + (y : ℂ) * I))) := by
      simpa using intervalIntegral_tendsto_integral hint_neg tendsto_neg_atTop_atBot tendsto_id
    have hcomb := ((hbot.sub htop).add (hright.const_mul I)).sub (hleft.const_mul I)
    simp only [sub_zero, zero_add] at hcomb
    exact hcomb.congr fun U ↦ by rw [RiemannZeta.rectInt_def]; push_cast; rfl
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (t + 2)] with U hU
    exact (rectInt_zeta_prod_eq hσ0 ht hU).symm))
  refine ⟨hint_pos, hint_neg, ?_⟩
  have h2pi : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)
  apply mul_left_cancel₀ (mul_ne_zero h2pi I_ne_zero)
  calc _ = I * (∫ y : ℝ, F (↑σ + ↑y * I)) -
          I * (∫ y : ℝ, F ((-σ : ℂ) + (y : ℂ) * I)) := by field_simp [h2pi]
    _ = 2 * (π : ℂ) * I * (riemannZeta s * riemannZeta (1 - s) + R₁ + R₂) := heq
private lemma exists_norm_pole_residues_le : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 625 ≤ t →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; let X : ℝ := t / (2 * π)
      ‖riemannZeta (2 - 2 * s) * (X : ℂ) ^ (1 - s) * cexp ((1 - s) ^ 2) / (1 - s) +
        riemannZeta (2 * s) * (X : ℂ) ^ s * cexp (s ^ 2) / s‖ ≤ C / t := by
  obtain ⟨Cs, Bs, hCs_pos, hBs_nn, hζ_strip⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip 0 2
  set C₀ : ℝ := 2 * Cs * 2 ^ Bs * ((⌈Bs⌉₊.factorial : ℝ) * rexp 2) * rexp (1 / 4)
  refine ⟨C₀, by positivity, fun t ht ↦ ?_⟩
  dsimp only; set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; set X : ℝ := t / (2 * π)
  have ht_pos : 0 < t := (by linarith); have hterm : ∀ w : ℂ, w.re = 1 / 2 → |w.im| = t →
      ‖riemannZeta (2 * w) * (X : ℂ) ^ w * cexp (w ^ 2) / w‖ ≤ (C₀ / 2) / t := by
    intro w hre him; have hζ : ‖riemannZeta (2 * w)‖ ≤ Cs * (1 + 2 * t) ^ Bs := by
      have h2re : (2 * w).re = 1 := (by simp [hre]); have h2im : |(2 * w).im| = 2 * t := by
        rw [show (2 * w).im = 2 * w.im by simp, abs_mul, abs_of_pos two_pos, him]
      have h := hζ_strip (2 * w) (by linarith) (by linarith) (by linarith); rwa [h2im] at h
    have hXw : ‖(X : ℂ) ^ w‖ ≤ √t := by
      rw [norm_cpow_eq_rpow_re_of_pos (by dsimp only [X]; positivity), hre, ← sqrt_eq_rpow]
      exact sqrt_le_sqrt (div_le_self ht_pos.le (by linarith [two_le_pi]))
    have hexp : ‖cexp (w ^ 2)‖ = rexp (1 / 4) * rexp (-(t ^ 2)) := by
      have him2 : w.im * w.im = t ^ 2 := (by rw [← sq, ← sq_abs w.im, him])
      rw [Complex.norm_exp, show (w ^ 2).re = 1 / 4 + -(t ^ 2) by
        rw [sq, Complex.mul_re, hre, him2]; ring, Real.exp_add]
    have hpow : (1 + 2 * t) ^ Bs * rexp (-(t ^ 2)) ≤
        2 ^ Bs * ((⌈Bs⌉₊.factorial : ℝ) * rexp 2) * rexp (-(t ^ 2 / 2)) := by
      have h1 : (1 + 2 * t) ^ Bs ≤ 2 ^ Bs * (1 + t) ^ Bs := by
        rw [← mul_rpow (by norm_num) (by linarith)]
        exact rpow_le_rpow (by positivity) (by linarith) hBs_nn
      calc _ ≤ (2 ^ Bs * (1 + t) ^ Bs) * rexp (-(t ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = 2 ^ Bs * ((1 + t) ^ Bs * rexp (-(t ^ 2))) := by ring
        _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_sq_le Bs ht_pos.le) (by positivity)
    have hsqt_exp : √t * rexp (-(t ^ 2 / 2)) ≤ 1 := by
      have h1 : √t ≤ t ^ 2 / 2 := by
        have hsq : √t ≤ t := (by nlinarith [sq_sqrt ht_pos.le, sqrt_nonneg t]); nlinarith
      have h2 : (t ^ 2 / 2) * rexp (-(t ^ 2 / 2)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [add_one_le_exp (t ^ 2 / 2)]
      exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h2
    rw [norm_div, norm_mul, norm_mul, hexp]
    have hw_ge : t ≤ ‖w‖ := (by linarith [abs_im_le_norm w])
    calc _ ≤ (Cs * (1 + 2 * t) ^ Bs) * √t * (rexp (1 / 4) * rexp (-(t ^ 2))) / t := by gcongr
      _ = Cs * rexp (1 / 4) * ((1 + 2 * t) ^ Bs * rexp (-(t ^ 2))) * √t / t := by ring
      _ ≤ Cs * rexp (1 / 4) * (2 ^ Bs * ((⌈Bs⌉₊.factorial : ℝ) * rexp 2) * rexp (-(t ^ 2 / 2))) *
            √t / t := by gcongr
      _ = (C₀ / 2) * (√t * rexp (-(t ^ 2 / 2))) / t := by dsimp only [C₀]; ring
      _ ≤ (C₀ / 2) * 1 / t := by gcongr
      _ = (C₀ / 2) / t := by ring
  have h1 := hterm (1 - s) (by simp [s]; norm_num) (by simp [s, abs_of_pos ht_pos])
  have h2 := hterm s (by simp [s]) (by simp [s, abs_of_pos ht_pos])
  rw [show 2 * (1 - s) = 2 - 2 * s by ring] at h1; have htri := norm_add_le
    (riemannZeta (2 - 2 * s) * (X : ℂ) ^ (1 - s) * cexp ((1 - s) ^ 2) / (1 - s))
    (riemannZeta (2 * s) * (X : ℂ) ^ s * cexp (s ^ 2) / s)
  have hsum : (C₀ / 2) / t + (C₀ / 2) / t = C₀ / t := (by ring); linarith
private lemma right_vertical_eq_tsum {σ t : ℝ} (hσ : 1 / 2 < σ) (ht : 10 ≤ t) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; let X : ℝ := t / (2 * π)
    (1 / (2 * (π : ℂ))) * ∫ y : ℝ, riemannZeta (s + (↑σ + ↑y * I)) *
          riemannZeta (1 - s + (↑σ + ↑y * I)) *
          (X : ℂ) ^ (↑σ + ↑y * I) *
          cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I) =
      ∑' p : ℕ × ℕ, ((((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          cexp (((t * Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℝ) : ℂ) * I) *
          (gaussWeight (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t) : ℂ) := by
  intro s X; have ht_pos : 0 < t := (by linarith)
  have hX_pos : 0 < X := (by dsimp only [X]; positivity); set α : ℝ := 1 / 2 + σ with hα_def
  have hα : 1 < α := (by rw [hα_def]; linarith)
  set g : ℕ × ℕ → ℝ → ℂ := fun p y ↦ ((1 : ℂ) / (((p.1 : ℂ) + 1) ^ (s + (↑σ + ↑y * I)))) *
      ((1 : ℂ) / (((p.2 : ℂ) + 1) ^ (1 - s + (↑σ + ↑y * I)))) *
      (X : ℂ) ^ (↑σ + ↑y * I) *
      cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I)
  have hzeta_prod : ∀ y : ℝ, riemannZeta (s + (↑σ + ↑y * I)) *
        riemannZeta (1 - s + (↑σ + ↑y * I)) * (X : ℂ) ^ (↑σ + ↑y * I) *
        cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I) =
      ∑' p : ℕ × ℕ, g p y := fun y ↦ by
    have hre1 : (s + (↑σ + ↑y * I)).re = α := (by simp [s, α])
    have hre2 : (1 - s + (↑σ + ↑y * I)).re = α := (by simp [s, α]; ring)
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith),
      zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
    have hsum_dir : ∀ z : ℂ, z.re = α → Summable (fun n : ℕ ↦ (1 : ℂ) / (((n : ℂ) + 1) ^ z)) :=
      fun z hz ↦ Summable.of_norm_bounded (summable_nat_add_one_rpow hα) fun n ↦ by
        rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, one_div, norm_inv,
          norm_cpow_eq_rpow_re_of_pos (by positivity), hz, rpow_neg (by positivity)]
    rw [tsum_mul_tsum_of_summable_norm (hsum_dir _ hre1).norm (hsum_dir _ hre2).norm,
      ← tsum_mul_right, ← tsum_mul_right, ← tsum_div_const]
  have hgp_rew : ∀ (p : ℕ × ℕ) (y : ℝ), g p y =
      (((((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((t * Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℝ) : ℂ) * I))) *
      (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X : ℝ) : ℂ) ^ (-(↑σ + ↑y * I)) *
        cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I)) := fun p y ↦ by
    set a : ℝ := (p.1 : ℝ) + 1; set b : ℝ := (p.2 : ℝ) + 1; have ha : 0 < a := (by positivity)
    have hb : 0 < b := (by positivity); have habX : 0 < a * b / X := (by positivity)
    dsimp only [g]; set w : ℂ := (σ : ℂ) + (y : ℂ) * I
    rw [show (p.1 : ℂ) + 1 = (a : ℂ) by dsimp only [a]; push_cast; rfl,
      show (p.2 : ℂ) + 1 = (b : ℂ) by dsimp only [b]; push_cast; rfl]
    have hcp : (1 : ℂ) / ((a : ℂ) ^ (s + w)) * ((1 : ℂ) / ((b : ℂ) ^ (1 - s + w))) * (X : ℂ) ^ w =
        ((((a * b) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          cexp (((t * Real.log (b / a) : ℝ) : ℂ) * I)) * ((a * b / X : ℝ) : ℂ) ^ (-w) := by
      rw [one_div, one_div, ← cpow_neg, ← cpow_neg, cpow_def_of_ne_zero (ofReal_ne_zero.mpr
          ha.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'), cpow_def_of_ne_zero
          (ofReal_ne_zero.mpr hX_pos.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.mpr habX.ne'),
          rpow_def_of_pos (mul_pos ha hb), ofReal_exp, ← ofReal_log ha.le, ← ofReal_log hb.le, ←
          ofReal_log hX_pos.le, ← ofReal_log habX.le, Real.log_mul ha.ne' hb.ne', Real.log_div
          hb.ne' ha.ne', Real.log_div (mul_pos ha hb).ne' hX_pos.ne', Real.log_mul ha.ne' hb.ne', ←
          Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [s]; push_cast; ring
    calc _ = ((1 : ℂ) / (a : ℂ) ^ (s + w) * ((1 : ℂ) / (b : ℂ) ^ (1 - s + w)) * (X : ℂ) ^ w) *
            cexp (w ^ 2) / w := by ring
      _ = _ := by rw [hcp]; ring
  have hg_norm : ∀ p : ℕ × ℕ, ∀ y : ℝ, ‖g p y‖ ≤ (((p.1 : ℝ) + 1) ^ (-α) * ((p.2 : ℝ) + 1) ^ (-α)) *
        (X ^ σ * rexp (σ ^ 2) / σ * rexp (-(y ^ 2))) := fun p y ↦ by
    have ha : 0 < (p.1 : ℝ) + 1 := (by positivity); have hb : 0 < (p.2 : ℝ) + 1 := (by positivity)
    have hm := norm_mellin_integrand_le (v := ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X) (y := y)
      (by linarith : 0 < σ) (by positivity)
    rw [hgp_rew p y, norm_mul, norm_mul, norm_real, norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg (by positivity)]
    have hpow : (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
        (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X) ^ (-σ) =
        (((p.1 : ℝ) + 1) ^ (-α) * ((p.2 : ℝ) + 1) ^ (-α)) * X ^ σ := by
      rw [div_rpow (by positivity) hX_pos.le, rpow_neg hX_pos.le, div_inv_eq_mul,
        ← mul_assoc, ← rpow_add (by positivity),
        show -(1 / 2 : ℝ) + -σ = -α by rw [hα_def]; ring, mul_rpow ha.le hb.le]
    refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
    calc _ = ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) *
            (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X) ^ (-σ)) *
            (rexp (σ ^ 2) / σ * rexp (-(y ^ 2))) := by ring
      _ = _ := by rw [hpow]; ring
  have hg_int : ∀ p : ℕ × ℕ, Integrable (g p) volume := fun p ↦ by
    have hv : 0 < ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X := (by positivity)
    have hcont : Continuous (g p) := by
      rw [funext (hgp_rew p)]
      refine continuous_const.mul (Continuous.div (Continuous.mul
        (Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hv.ne')))
        (by fun_prop)) (by fun_prop) fun y h0 ↦ ?_)
      have := congrArg Complex.re h0; simp at this; linarith
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      ((((p.1 : ℝ) + 1) ^ (-α) * ((p.2 : ℝ) + 1) ^ (-α)) *
        (X ^ σ * rexp (σ ^ 2) / σ))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa [neg_one_mul, mul_assoc] using hg_norm p y)
  have hsum_int : Summable (fun p : ℕ × ℕ ↦ ∫ y : ℝ, ‖g p y‖) := by
    have h1 := summable_nat_add_one_rpow hα
    refine ((h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_right
      (X ^ σ * rexp (σ ^ 2) / σ * √π)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    have hdom_y : Integrable (fun y : ℝ ↦ (((p.1 : ℝ) + 1) ^ (-α) * ((p.2 : ℝ) + 1) ^ (-α)) *
          (X ^ σ * rexp (σ ^ 2) / σ * rexp (-(y ^ 2)))) volume := by
      simpa [neg_one_mul, mul_assoc] using
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
          ((((p.1 : ℝ) + 1) ^ (-α) * ((p.2 : ℝ) + 1) ^ (-α)) * (X ^ σ * rexp (σ ^ 2) / σ))
    calc ∫ y : ℝ, ‖g p y‖ ≤ _ := integral_mono (hg_int p).norm hdom_y (hg_norm p)
      _ = _ := by
          rw [integral_const_mul, integral_const_mul]
          congr 2; simpa [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  simp_rw [hzeta_prod]
  rw [← integral_tsum_of_summable_integral_norm hg_int hsum_int, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  simp_rw [hgp_rew p]; rw [integral_const_mul]
  have habX : 0 < ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X := (by positivity)
  have hm := (gaussWeight_eq_mellin (by linarith : 0 < σ) habX).symm
  have hu_eq : ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X =
      2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t := by
    dsimp only [X]; field_simp [pi_pos.ne', ht_pos.ne']
  have hm' :
      1 / (2 * (π : ℂ)) * ∫ a : ℝ, ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X : ℝ) : ℂ) ^
        (-((σ : ℂ) + (a : ℂ) * I)) * cexp (((σ : ℂ) + (a : ℂ) * I) ^ 2) /
        ((σ : ℂ) + (a : ℂ) * I) =
      (gaussWeight (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t) : ℂ) := by
    rw [hm, hu_eq]
  calc _ = (((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((t * Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℝ) : ℂ) * I) *
        (1 / (2 * (π : ℂ)) * ∫ a : ℝ, ((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / X : ℝ) : ℂ) ^
          (-((σ : ℂ) + (a : ℂ) * I)) * cexp (((σ : ℂ) + (a : ℂ) * I) ^ 2) /
          ((σ : ℂ) + (a : ℂ) * I)) := by ring
    _ = _ := by rw [hm']
/-- **Pointwise Gaussian-smoothed approximate functional equation for `‖ζ(1/2 + it)‖²`**: for every
`0 < δ ≤ 1/4`, there exists `C > 0` such that for all `t ≥ 625`, `|‖ζ(1/2 + it)‖² -
(secondMomentDiag t + secondMomentOffDiag t)| ≤ C * t ^ (-1/2 + δ)`. -/
theorem exists_abs_zeta_sq_sub_smoothed_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) : ∃ C : ℝ, 0 < C
    ∧ ∀ t : ℝ, 625 ≤ t → |‖riemannZeta (1 / 2 + ↑t * I)‖ ^ 2 - (secondMomentDiag t +
    secondMomentOffDiag t)| ≤ C * t ^ (-(1 / 2 : ℝ) + δ) := by
  set σ : ℝ := 1 / 2 + δ with hσ_def; have hσ_lo : 1 / 2 < σ := (by rw [hσ_def]; linarith)
  have hσ_hi : σ ≤ 1 := (by rw [hσ_def]; linarith)
  obtain ⟨C₁, hC₁, hstirl⟩ := exists_norm_stirlingError_integral_le hδ0 hδ1
  obtain ⟨C₂, hC₂, hres⟩ := exists_norm_pole_residues_le
  refine ⟨C₁ + C₂, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := (by linarith)
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; set X : ℝ := t / (2 * π)
  have hzeta_sq : riemannZeta s * riemannZeta (1 - s) = (‖riemannZeta s‖ ^ 2 : ℂ) := by
    rw [show 1 - s = conj s by apply Complex.ext <;> simp [s]; norm_num,
      riemannZeta_conj, mul_conj', ← ofReal_pow]
  obtain ⟨hint_pos, hint_neg, hshift⟩ := vertical_shift_zeta_prod hσ_lo hσ_hi (by linarith)
  dsimp only at hint_pos hint_neg hshift; set F : ℂ → ℂ := fun w ↦
    riemannZeta (s + w) * riemannZeta (1 - s + w) * (X : ℂ) ^ w * cexp (w ^ 2) / w
  set I_pos : ℂ := (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F (↑σ + ↑y * I)
  set I_neg : ℂ := (1 / (2 * (π : ℂ))) * ∫ y : ℝ, F ((-σ : ℂ) + (y : ℂ) * I)
  set R_tot : ℂ := riemannZeta (2 - 2 * s) * (X : ℂ) ^ (1 - s) * cexp ((1 - s) ^ 2) / (1 - s) +
      riemannZeta (2 * s) * (X : ℂ) ^ s * cexp (s ^ 2) / s
  have hneg_pt : ∀ y : ℝ, -F ((-σ : ℂ) + ((-y : ℝ) : ℂ) * I) =
      RiemannZeta.chiFactor (s - (↑σ + ↑y * I)) * RiemannZeta.chiFactor (1 - s - (↑σ + ↑y * I)) *
        (X : ℂ) ^ (-(↑σ + ↑y * I)) * riemannZeta (s + (↑σ + ↑y * I)) *
        riemannZeta (1 - s + (↑σ + ↑y * I)) *
        cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I) := fun y ↦ by
    set z : ℂ := (σ : ℂ) + (y : ℂ) * I
    rw [show (-σ : ℂ) + ((-y : ℝ) : ℂ) * I = -z by dsimp only [z]; push_cast; ring]; dsimp only [F]
    have hfe1 := RiemannZeta.riemannZeta_eq_chiFactor_mul (z := s - z) (by simp [s, z]; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp [s, z] at this; linarith)
    have hfe2 := RiemannZeta.riemannZeta_eq_chiFactor_mul (z := 1 - s - z)
      (by simp [s, z]; linarith)
      (fun h ↦ by have := congrArg Complex.re h; simp [s, z] at this; linarith)
    rw [show s + -z = s - z by ring, show 1 - s + -z = 1 - s - z by ring,
      hfe1, hfe2, show 1 - (s - z) = 1 - s + z by ring, show 1 - (1 - s - z) = s + z by ring,
      neg_sq, div_neg, neg_neg]; ring
  have h1s_eq : 1 - s = (1 / 2 : ℂ) - (t : ℂ) * I := (by dsimp only [s]; ring)
  have hdiff_int : -I_neg - I_pos = (1 / (2 * (π : ℂ))) * ∫ y : ℝ,
          (RiemannZeta.chiFactor (s - (↑σ + ↑y * I)) * RiemannZeta.chiFactor ((1 / 2 - ↑t * I) -
              (↑σ + ↑y * I)) * (X : ℂ) ^ (-(↑σ + ↑y * I)) - (X : ℂ) ^ (↑σ + ↑y * I)) *
          riemannZeta (s + (↑σ + ↑y * I)) *
          riemannZeta ((1 / 2 - ↑t * I) + (↑σ + ↑y * I)) *
          cexp ((↑σ + ↑y * I) ^ 2) / (↑σ + ↑y * I) := by
    have hneg_eq : -I_neg = (1 / (2 * (π : ℂ))) * ∫ y : ℝ, -F ((-σ : ℂ) + ((-y : ℝ) : ℂ) * I) := by
      dsimp only [I_neg]
      rw [← mul_neg, ← integral_neg,
        ← integral_neg_eq_self (fun y : ℝ ↦ -F ((-σ : ℂ) + (y : ℂ) * I))]
    have hint_neg' : Integrable (fun y : ℝ ↦ -F ((-σ : ℂ) + ((-y : ℝ) : ℂ) * I)) volume :=
      (hint_neg.neg).comp_neg
    rw [hneg_eq]; dsimp only [I_pos]; rw [← mul_sub, ← integral_sub hint_neg' hint_pos]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hpt := hneg_pt y; dsimp only [F] at hpt ⊢; rw [hpt, h1s_eq]; ring
  have h2Ipos_re : (2 * I_pos).re = secondMomentDiag t + secondMomentOffDiag t := by
    set term : ℕ × ℕ → ℂ := fun p ↦
      ((((((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
        cexp (((t * Real.log (((p.2 : ℝ) + 1) / ((p.1 : ℝ) + 1)) : ℝ) : ℂ) * I) *
        (gaussWeight (2 * π * ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) / t) : ℂ)
    have hdiag_val : ∀ n : ℕ, term (n, n) =
        ((((n : ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t) : ℝ) : ℂ) := fun n ↦ by
      dsimp only [term]; have hn : 0 < (n : ℝ) + 1 := by positivity
      rw [div_self hn.ne', Real.log_one, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero,
          mul_one, ← sq, rpow_neg (sq_nonneg _), ← sqrt_eq_rpow, sqrt_sq hn.le, ← ofReal_mul]
      congr 3; ring
    have hdiag_inj : Function.Injective (fun n : ℕ ↦ (n, n)) :=
      fun _ _ h ↦ by simpa using congrArg Prod.fst h
    have hdiag_zero : ∀ p : ℕ × ℕ, p ∉ range (fun n : ℕ ↦ (n, n)) →
        (if p.1 = p.2 then term p else 0) = 0 := fun p hp ↦ by
      by_cases h : p.1 = p.2
      · exfalso; exact hp ⟨p.1, Prod.ext rfl h⟩
      · simp [h]
    have hsum_diag_prod : Summable (fun p : ℕ × ℕ ↦ if p.1 = p.2 then term p else 0) :=
      (hdiag_inj.summable_iff hdiag_zero).mp (by
        have h1 : Summable (fun n : ℕ ↦ term (n, n)) := by
          simp_rw [hdiag_val]; exact ofRealCLM.summable (summable_secondMomentDiagTerm ht_pos)
        exact h1.congr fun n ↦ by simp)
    have htsum_split : (∑' p : ℕ × ℕ, term p) = (∑' p : ℕ × ℕ, if p.1 = p.2 then term p else 0) +
          (∑' p : ℕ × ℕ, secondMomentOffDiagTerm t p) := by
      have hsplit : ∀ p : ℕ × ℕ, term p =
          (if p.1 = p.2 then term p else 0) + secondMomentOffDiagTerm t p := fun p ↦ by
        rw [secondMomentOffDiagTerm_def]; split_ifs <;> simp [term]
      calc _ = ∑' p : ℕ × ℕ, ((if p.1 = p.2 then term p else 0) + secondMomentOffDiagTerm t p) :=
            tsum_congr hsplit
        _ = _ := hsum_diag_prod.tsum_add (summable_secondMomentOffDiagTerm ht_pos)
    have hdiag_tsum : (∑' p : ℕ × ℕ, if p.1 = p.2 then term p else 0) =
        ((∑' n : ℕ, ((n : ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t) : ℝ) : ℂ) := by
      have hcomp := tsum_eq_tsum_of_ne_zero_bij
        (f := fun p : ℕ × ℕ ↦ if p.1 = p.2 then term p else 0)
        (g := fun n : ℕ ↦ term (n, n)) (i := fun x ↦ (x.1, x.1))
        (fun a b h ↦ Subtype.ext (by simpa using congrArg Prod.fst h))
        (fun ⟨m, n⟩ hp ↦ by
          have hmn : m = n := (by by_contra h; exact hp (by simp [h]))
          subst hmn; exact ⟨⟨m, by simpa using hp⟩, rfl⟩)
        (fun n ↦ by simp)
      rw [hcomp]; simp_rw [hdiag_val]; exact (ofReal_tsum _).symm
    have hIpos_eq : I_pos = ∑' p : ℕ × ℕ, term p := right_vertical_eq_tsum hσ_lo (by linarith)
    rw [hIpos_eq, htsum_split, hdiag_tsum, mul_add, Complex.add_re, show (2 : ℂ) * ((∑' n : ℕ, ((n
        : ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t) : ℝ) : ℂ) = ((2 * ∑' n : ℕ, ((n :
        ℝ) + 1)⁻¹ * gaussWeight (2 * π * ((n : ℝ) + 1) ^ 2 / t) : ℝ) : ℂ) by push_cast; rfl,
        ofReal_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul, secondMomentDiag_def,
        secondMomentOffDiag_def]
  have hmain : (‖riemannZeta s‖ ^ 2 : ℂ) - 2 * I_pos = (-I_neg - I_pos) - R_tot := by
    rw [← hzeta_sq]; have hs1 : I_pos - I_neg = riemannZeta s * riemannZeta (1 - s) + R_tot := by
      dsimp only [I_pos, I_neg, R_tot, F]; linear_combination hshift
    linear_combination -hs1
  have hre := congrArg Complex.re hmain
  rw [Complex.sub_re, show ((‖riemannZeta s‖ ^ 2 : ℂ)).re = ‖riemannZeta s‖ ^ 2 by
    rw [← ofReal_pow, ofReal_re], h2Ipos_re] at hre
  rw [hre]; have hres_le : C₂ / t ≤ C₂ * t ^ (-(1 / 2 : ℝ) + δ) := by
    rw [div_eq_mul_inv, ← rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hC₂.le
  calc |((-I_neg - I_pos) - R_tot).re|
      ≤ ‖(-I_neg - I_pos) - R_tot‖ := abs_re_le_norm _
    _ ≤ ‖-I_neg - I_pos‖ + ‖R_tot‖ := norm_sub_le _ _
    _ ≤ C₁ * t ^ (-(1 / 2 : ℝ) + δ) + C₂ / t := by
        rw [hdiff_int]; exact add_le_add (hstirl t ht) (hres t ht)
    _ ≤ (C₁ + C₂) * t ^ (-(1 / 2 : ℝ) + δ) := by linarith

end Papers.arxiv_2411_05573
