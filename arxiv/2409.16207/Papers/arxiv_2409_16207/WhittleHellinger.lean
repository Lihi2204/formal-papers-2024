module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Univariate Gaussian Hellinger Bounds and Semiparametric Whittle Hellinger Lower Bound

This module formalizes the exact univariate Gaussian Hellinger identity, two-sided variance/mean
bounds, the repaired semiparametric Whittle Hellinger lower bound, nuisance concentration
consequence, and source-errata counterexamples from Appendix A of Claudia Kirch, Alexander Meier,
Renate Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with
nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16207».densityHellingerSq_gaussianPDFReal_eq`,
  `Papers.«arxiv-2409.16207».densityHellingerSq_gaussianPDFReal_decomp`,
  `Papers.«arxiv-2409.16207».densityHellingerSq_gaussianPDFReal_le`,
  `Papers.«arxiv-2409.16207».densityHellingerSq_gaussianPDFReal_ge`,
  `Papers.«arxiv-2409.16207».densityHellingerSq_gaussianPDFReal_bounds`: exact closed-form
  univariate Gaussian squared Hellinger distance and two-sided variance/mean bounds.
- `Papers.«arxiv-2409.16207».hasBoundedSpecSlope_of_isSpecC1`,
  `Papers.«arxiv-2409.16207».abs_sub_le_of_mem_specTruncSet`,
  `Papers.«arxiv-2409.16207».le_tau_one_of_mem_specTruncSet`,
  `Papers.«arxiv-2409.16207».whittleSemiHellingerSq_ge_cube_sup`,
  `Papers.«arxiv-2409.16207».whittleSemiHellingerSq_ge_cube_sup_of_mem_specTruncSet`,
  `Papers.«arxiv-2409.16207».eventually_mem_nuisanceConcSet_of_whittleSemiHellingerDist_le`,
  `Papers.«arxiv-2409.16207».exists_continuous_f0_whittleSemiHellingerSq_zero_of_not_lipschitz`,
  `Papers.«arxiv-2409.16207».exists_specTruncSet_whittleSemiHellingerSq_zero_lt_cube`:
  repaired semiparametric Whittle Hellinger lower bound, nuisance concentration consequence, and
  explicit counterexamples for the missing Lipschitz hypothesis on `f₀` and negative `-C₃ / n`
  sign.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`, `\label{sec:technical}`):
  - `\label{lemma:hellingerBoundRealValuedSemiparametric}` & `\label{eq_decomp_Hellinger}`
    (L1309–1349): `densityHellingerSq_gaussianPDFReal_eq`,
    `densityHellingerSq_gaussianPDFReal_decomp`, `densityHellingerSq_gaussianPDFReal_le`,
    `densityHellingerSq_gaussianPDFReal_ge`, `densityHellingerSq_gaussianPDFReal_bounds`.
  - `\label{lemma:hellingerFromBelowBvm}` (L1354–1365): `whittleSemiHellingerSq_ge_cube_sup`,
    `whittleSemiHellingerSq_ge_cube_sup_of_mem_specTruncSet`,
    `eventually_mem_nuisanceConcSet_of_whittleSemiHellingerDist_le`, plus counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Univariate Gaussian Hellinger Identity and Two-Sided Semiparametric Bounds -/

section UnivariateGaussianHellinger

/-- Exact closed-form squared Hellinger distance between two positive-variance univariate Gaussian
Lebesgue densities `N(μ₁, v₁)` and `N(μ₂, v₂)`. -/
theorem densityHellingerSq_gaussianPDFReal_eq (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ProbabilityTheory.densityHellingerSq volume
        (gaussianPDFReal μ₁ v₁.toNNReal) (gaussianPDFReal μ₂ v₂.toNNReal) =
      1 - Real.sqrt (2 * Real.sqrt v₁ * Real.sqrt v₂ / (v₁ + v₂)) *
        Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂))) := by
  set p₁ := gaussianPDFReal μ₁ v₁.toNNReal
  set p₂ := gaussianPDFReal μ₂ v₂.toNNReal
  have hv₁_ne : v₁.toNNReal ≠ 0 := by simp [hv₁]
  have hv₂_ne : v₂.toNNReal ≠ 0 := by simp [hv₂]
  have hp₁_int := integrable_gaussianPDFReal μ₁ v₁.toNNReal
  have hp₂_int := integrable_gaussianPDFReal μ₂ v₂.toNNReal
  set b : ℝ := (v₁ + v₂) / (4 * v₁ * v₂)
  set m : ℝ := (v₂ * μ₁ + v₁ * μ₂) / (v₁ + v₂)
  set c_pref : ℝ := (Real.sqrt (2 * Real.pi * Real.sqrt v₁ * Real.sqrt v₂))⁻¹ *
    Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)))
  have hb_pos : 0 < b := by positivity
  have hsqrt_eq : ∀ x : ℝ, Real.sqrt (p₁ x) * Real.sqrt (p₂ x) =
      c_pref * Real.exp (-b * (x - m) ^ 2) := fun x ↦ by
    rw [← Real.sqrt_mul (gaussianPDFReal_nonneg μ₁ v₁.toNNReal x)]
    dsimp only [p₁, p₂]
    rw [gaussianPDFReal_def, gaussianPDFReal_def, Real.coe_toNNReal v₁ hv₁.le,
      Real.coe_toNNReal v₂ hv₂.le]
    have hprod_pref : (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ =
        (2 * Real.pi * Real.sqrt v₁ * Real.sqrt v₂)⁻¹ := by
      rw [Real.sqrt_mul (by positivity) v₁, Real.sqrt_mul (by positivity) v₂, ← mul_inv]
      congr 1
      calc (Real.sqrt (2 * Real.pi) * Real.sqrt v₁) *
              (Real.sqrt (2 * Real.pi) * Real.sqrt v₂)
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) *
              (Real.sqrt v₁ * Real.sqrt v₂) := by ring
        _ = 2 * Real.pi * Real.sqrt v₁ * Real.sqrt v₂ := by
            rw [Real.mul_self_sqrt (by positivity)]; ring
    have hexp_sq : -(x - μ₁) ^ 2 / (2 * v₁) + -(x - μ₂) ^ 2 / (2 * v₂) =
        ((2 : ℕ) : ℝ) * (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)) + -b * (x - m) ^ 2) := by
      dsimp only [b, m]; push_cast; have : v₁ + v₂ ≠ 0 := by positivity
      field_simp; ring
    have hrearr : (Real.sqrt (2 * Real.pi * v₁))⁻¹ * Real.exp (-(x - μ₁) ^ 2 / (2 * v₁)) *
          ((Real.sqrt (2 * Real.pi * v₂))⁻¹ * Real.exp (-(x - μ₂) ^ 2 / (2 * v₂))) =
        (2 * Real.pi * Real.sqrt v₁ * Real.sqrt v₂)⁻¹ *
          (Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)) + -b * (x - m) ^ 2)) ^ 2 := by
      calc (Real.sqrt (2 * Real.pi * v₁))⁻¹ * Real.exp (-(x - μ₁) ^ 2 / (2 * v₁)) *
              ((Real.sqrt (2 * Real.pi * v₂))⁻¹ * Real.exp (-(x - μ₂) ^ 2 / (2 * v₂)))
          = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹) *
              (Real.exp (-(x - μ₁) ^ 2 / (2 * v₁)) *
                Real.exp (-(x - μ₂) ^ 2 / (2 * v₂))) := by ring
        _ = (2 * Real.pi * Real.sqrt v₁ * Real.sqrt v₂)⁻¹ *
              (Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)) + -b * (x - m) ^ 2)) ^ 2 := by
            rw [hprod_pref, ← Real.exp_add, hexp_sq, Real.exp_nat_mul]
    rw [hrearr, Real.sqrt_mul (by positivity), Real.sqrt_inv,
      Real.sqrt_sq (Real.exp_pos _).le, Real.exp_add]
    dsimp only [c_pref]; ring
  have hgauss_int : Integrable (fun x : ℝ ↦ Real.exp (-b * (x - m) ^ 2)) volume := by
    simpa only [sub_eq_add_neg] using (integrable_exp_neg_mul_sq hb_pos).comp_add_right (-m)
  have hprod_int : Integrable (fun x : ℝ ↦ 2 * (Real.sqrt (p₁ x) * Real.sqrt (p₂ x))) volume := by
    simp_rw [hsqrt_eq]; exact (hgauss_int.const_mul c_pref).const_mul 2
  have hexpand : (fun x : ℝ ↦ (Real.sqrt (p₁ x) - Real.sqrt (p₂ x)) ^ 2) =
      fun x : ℝ ↦ (p₁ x + p₂ x) - 2 * (Real.sqrt (p₁ x) * Real.sqrt (p₂ x)) := by
    ext x; rw [sub_sq, Real.sq_sqrt (gaussianPDFReal_nonneg μ₁ v₁.toNNReal x),
      Real.sq_sqrt (gaussianPDFReal_nonneg μ₂ v₂.toNNReal x)]; ring
  have hint_gauss_val : ∫ x : ℝ, Real.exp (-b * (x - m) ^ 2) = Real.sqrt (Real.pi / b) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) (-m)).trans
        (integral_gaussian b)
  have hfactor : (Real.sqrt (2 * Real.pi * Real.sqrt v₁ * Real.sqrt v₂))⁻¹ *
      Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.sqrt v₁ * Real.sqrt v₂ / (v₁ + v₂)) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1
    have hb_eq : b = (v₁ + v₂) / (4 * (Real.sqrt v₁ * Real.sqrt v₁) *
        (Real.sqrt v₂ * Real.sqrt v₂)) := by
      dsimp only [b]; rw [Real.mul_self_sqrt hv₁.le, Real.mul_self_sqrt hv₂.le]
    rw [hb_eq]
    have : Real.pi ≠ 0 := Real.pi_pos.ne'
    have : Real.sqrt v₁ ≠ 0 := (Real.sqrt_pos.mpr hv₁).ne'
    have : Real.sqrt v₂ ≠ 0 := (Real.sqrt_pos.mpr hv₂).ne'
    have : v₁ + v₂ ≠ 0 := by positivity
    field_simp; ring
  rw [ProbabilityTheory.densityHellingerSq_def, hexpand,
    integral_sub (f := fun x ↦ p₁ x + p₂ x) (hp₁_int.add hp₂_int) hprod_int,
    integral_add hp₁_int hp₂_int, integral_gaussianPDFReal_eq_one μ₁ hv₁_ne,
    integral_gaussianPDFReal_eq_one μ₂ hv₂_ne]
  simp_rw [hsqrt_eq]
  rw [integral_const_mul, integral_const_mul, hint_gauss_val]
  dsimp only [c_pref]
  have hmul : (Real.sqrt (2 * Real.pi * Real.sqrt v₁ * Real.sqrt v₂))⁻¹ *
        Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂))) * Real.sqrt (Real.pi / b) =
      Real.sqrt (2 * Real.sqrt v₁ * Real.sqrt v₂ / (v₁ + v₂)) *
        Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂))) := by
    rw [mul_right_comm, hfactor]
  rw [hmul]; ring

/-- Additive variance-and-mean Hellinger decomposition corresponding to
`\label{eq_decomp_Hellinger}`. -/
theorem densityHellingerSq_gaussianPDFReal_decomp (μ₁ μ₂ : ℝ) {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ProbabilityTheory.densityHellingerSq volume
        (gaussianPDFReal μ₁ v₁.toNNReal) (gaussianPDFReal μ₂ v₂.toNNReal) =
      (1 - Real.sqrt (2 * Real.sqrt v₁ * Real.sqrt v₂ / (v₁ + v₂))) +
        Real.sqrt (2 * Real.sqrt v₁ * Real.sqrt v₂ / (v₁ + v₂)) *
          (1 - Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)))) := by
  rw [densityHellingerSq_gaussianPDFReal_eq μ₁ μ₂ hv₁ hv₂]; ring

/-- Upper bound on the univariate Gaussian squared Hellinger distance when `τ₀ ≤ v₁, v₂`
(`0 < τ₀`). -/
theorem densityHellingerSq_gaussianPDFReal_le (μ₁ μ₂ : ℝ) {v₁ v₂ τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hv₁ : τ₀ ≤ v₁) (hv₂ : τ₀ ≤ v₂) :
    ProbabilityTheory.densityHellingerSq volume
        (gaussianPDFReal μ₁ v₁.toNNReal) (gaussianPDFReal μ₂ v₂.toNNReal) ≤
      max (1 / (2 * Real.sqrt 2 * τ₀)) (1 / (2 * Real.sqrt (2 * τ₀))) *
        (|v₁ - v₂| + |μ₁ - μ₂|) := by
  have hv₁_pos : 0 < v₁ := hτ₀.trans_le hv₁
  have hv₂_pos : 0 < v₂ := hτ₀.trans_le hv₂
  set q : ℝ := 2 * Real.sqrt v₁ * Real.sqrt v₂ / (v₁ + v₂)
  have h1_sub_q : 1 - q = (Real.sqrt v₁ - Real.sqrt v₂) ^ 2 / (v₁ + v₂) := by
    dsimp only [q]; have : v₁ + v₂ ≠ 0 := by positivity
    field_simp; rw [sub_sq, Real.sq_sqrt hv₁_pos.le, Real.sq_sqrt hv₂_pos.le]; ring
  have hq_le_one : q ≤ 1 := by
    have hnn : 0 ≤ 1 - q := by rw [h1_sub_q]; positivity
    linarith
  have hterm1 : 1 - Real.sqrt q ≤ (1 / (2 * Real.sqrt 2 * τ₀)) * |v₁ - v₂| := by
    have hsqrt_le : 1 - Real.sqrt q ≤ Real.sqrt (1 - q) := by
      have hsq : 1 ≤ (Real.sqrt q + Real.sqrt (1 - q)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (sub_nonneg.mpr hq_le_one)]
        nlinarith [Real.sqrt_nonneg q, Real.sqrt_nonneg (1 - q)]
      have hsum := (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      rw [Real.sqrt_one] at hsum; linarith
    have hsqrt_diff : |Real.sqrt v₁ - Real.sqrt v₂| =
        |v₁ - v₂| / (Real.sqrt v₁ + Real.sqrt v₂) := by
      have hprod : (Real.sqrt v₁ - Real.sqrt v₂) * (Real.sqrt v₁ + Real.sqrt v₂) = v₁ - v₂ := by
        nlinarith [Real.sq_sqrt hv₁_pos.le, Real.sq_sqrt hv₂_pos.le]
      rw [← hprod, abs_mul,
        abs_of_pos (add_pos (Real.sqrt_pos.mpr hv₁_pos) (Real.sqrt_pos.mpr hv₂_pos)),
        mul_div_cancel_right₀ _ (by positivity)]
    have hdenom_ge : 2 * Real.sqrt 2 * τ₀ ≤
        (Real.sqrt v₁ + Real.sqrt v₂) * Real.sqrt (v₁ + v₂) := by
      calc 2 * Real.sqrt 2 * τ₀
          = (2 * Real.sqrt τ₀) * Real.sqrt (2 * τ₀) := by
            rw [Real.sqrt_mul zero_le_two τ₀]
            have hsq := Real.mul_self_sqrt hτ₀.le
            calc 2 * Real.sqrt 2 * τ₀
                = 2 * Real.sqrt 2 * (Real.sqrt τ₀ * Real.sqrt τ₀) := by rw [hsq]
              _ = 2 * Real.sqrt τ₀ * (Real.sqrt 2 * Real.sqrt τ₀) := by ring
        _ ≤ (Real.sqrt v₁ + Real.sqrt v₂) * Real.sqrt (v₁ + v₂) :=
            mul_le_mul (by linarith [Real.sqrt_le_sqrt hv₁, Real.sqrt_le_sqrt hv₂])
              (Real.sqrt_le_sqrt (by linarith)) (by positivity) (by positivity)
    calc 1 - Real.sqrt q ≤ Real.sqrt (1 - q) := hsqrt_le
      _ = |v₁ - v₂| / ((Real.sqrt v₁ + Real.sqrt v₂) * Real.sqrt (v₁ + v₂)) := by
          rw [h1_sub_q, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, hsqrt_diff, div_div]
      _ ≤ |v₁ - v₂| / (2 * Real.sqrt 2 * τ₀) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdenom_ge
      _ = (1 / (2 * Real.sqrt 2 * τ₀)) * |v₁ - v₂| := by ring
  have hterm2 : Real.sqrt q * (1 - Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)))) ≤
      (1 / (2 * Real.sqrt (2 * τ₀))) * |μ₁ - μ₂| := by
    set u : ℝ := |μ₁ - μ₂| / (2 * Real.sqrt (v₁ + v₂))
    have hu_sq : -(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)) = -u ^ 2 := by
      dsimp only [u]; rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hexp_le_u : 1 - Real.exp (-u ^ 2) ≤ u := by
      rcases le_or_gt 1 u with hu1 | hu1
      · linarith [Real.exp_pos (-u ^ 2)]
      · have h1 := Real.add_one_le_exp (-u ^ 2); nlinarith [show 0 ≤ u by positivity]
    have hexp_nn : 0 ≤ 1 - Real.exp (-u ^ 2) := by
      have : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    have hsqrt_q_le : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq_le_one
    rw [hu_sq]
    calc Real.sqrt q * (1 - Real.exp (-u ^ 2))
        ≤ 1 * (1 - Real.exp (-u ^ 2)) := mul_le_mul_of_nonneg_right hsqrt_q_le hexp_nn
      _ ≤ u := by linarith
      _ ≤ (1 / (2 * Real.sqrt (2 * τ₀))) * |μ₁ - μ₂| := by
          dsimp only [u]; rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two)
  rw [densityHellingerSq_gaussianPDFReal_decomp μ₁ μ₂ hv₁_pos hv₂_pos]
  calc (1 - Real.sqrt q) + Real.sqrt q * (1 - Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂))))
      ≤ (1 / (2 * Real.sqrt 2 * τ₀)) * |v₁ - v₂| +
          (1 / (2 * Real.sqrt (2 * τ₀))) * |μ₁ - μ₂| := add_le_add hterm1 hterm2
    _ ≤ max (1 / (2 * Real.sqrt 2 * τ₀)) (1 / (2 * Real.sqrt (2 * τ₀))) *
          (|v₁ - v₂| + |μ₁ - μ₂|) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

/-- Lower bound on the univariate Gaussian squared Hellinger distance when `0 < τ₀` and
`v₁, v₂ ∈ [τ₀, τ₁]`. -/
theorem densityHellingerSq_gaussianPDFReal_ge (μ₁ μ₂ : ℝ) {v₁ v₂ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hv₁_lo : τ₀ ≤ v₁) (hv₁_hi : v₁ ≤ τ₁)
    (hv₂_lo : τ₀ ≤ v₂) (hv₂_hi : v₂ ≤ τ₁) :
    min (1 / (16 * τ₁ ^ 2)) (Real.sqrt (τ₀ / τ₁)) *
        (|v₁ - v₂| ^ 2 + (1 - Real.exp (-(1 / (8 * τ₁)) * (μ₁ - μ₂) ^ 2))) ≤
      ProbabilityTheory.densityHellingerSq volume
        (gaussianPDFReal μ₁ v₁.toNNReal) (gaussianPDFReal μ₂ v₂.toNNReal) := by
  have hv₁_pos : 0 < v₁ := hτ₀.trans_le hv₁_lo
  have hv₂_pos : 0 < v₂ := hτ₀.trans_le hv₂_lo
  have hτ₁_pos : 0 < τ₁ := hv₁_pos.trans_le hv₁_hi
  set q : ℝ := 2 * Real.sqrt v₁ * Real.sqrt v₂ / (v₁ + v₂)
  have h1_sub_q : 1 - q = (Real.sqrt v₁ - Real.sqrt v₂) ^ 2 / (v₁ + v₂) := by
    dsimp only [q]; have : v₁ + v₂ ≠ 0 := by positivity
    field_simp; rw [sub_sq, Real.sq_sqrt hv₁_pos.le, Real.sq_sqrt hv₂_pos.le]; ring
  have hq_le_one : q ≤ 1 := by
    have hnn : 0 ≤ 1 - q := by rw [h1_sub_q]; positivity
    linarith
  have hterm1 : (1 / (16 * τ₁ ^ 2)) * |v₁ - v₂| ^ 2 ≤ 1 - Real.sqrt q := by
    have hsqrt_q_le : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq_le_one
    have hhalf : (1 - q) / 2 ≤ 1 - Real.sqrt q := by
      have hid : (1 - Real.sqrt q) * (1 + Real.sqrt q) = 1 - q := by
        nlinarith [Real.sq_sqrt (show 0 ≤ q by positivity)]
      nlinarith
    have hdiff_id : (Real.sqrt v₁ - Real.sqrt v₂) * (Real.sqrt v₁ + Real.sqrt v₂) = v₁ - v₂ := by
      nlinarith [Real.sq_sqrt hv₁_pos.le, Real.sq_sqrt hv₂_pos.le]
    have hsum_sqrt_le : (Real.sqrt v₁ + Real.sqrt v₂) ^ 2 ≤ 4 * τ₁ := by
      have hsum : Real.sqrt v₁ + Real.sqrt v₂ ≤ 2 * Real.sqrt τ₁ := by
        linarith [Real.sqrt_le_sqrt hv₁_hi, Real.sqrt_le_sqrt hv₂_hi]
      calc (Real.sqrt v₁ + Real.sqrt v₂) ^ 2 ≤ (2 * Real.sqrt τ₁) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum 2
        _ = 4 * τ₁ := by rw [mul_pow, Real.sq_sqrt hτ₁_pos.le]; ring
    have hdenom_le : 2 * (v₁ + v₂) * (Real.sqrt v₁ + Real.sqrt v₂) ^ 2 ≤ 16 * τ₁ ^ 2 := by
      nlinarith [mul_le_mul (show 2 * (v₁ + v₂) ≤ 4 * τ₁ by linarith) hsum_sqrt_le
        (by positivity) (by positivity)]
    calc (1 / (16 * τ₁ ^ 2)) * |v₁ - v₂| ^ 2
        = (v₁ - v₂) ^ 2 / (16 * τ₁ ^ 2) := by rw [sq_abs]; ring
      _ ≤ (v₁ - v₂) ^ 2 / (2 * (v₁ + v₂) * (Real.sqrt v₁ + Real.sqrt v₂) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _)
            (mul_pos (by positivity) (sq_pos_of_pos (by positivity))) hdenom_le
      _ = (Real.sqrt v₁ - Real.sqrt v₂) ^ 2 / (2 * (v₁ + v₂)) := by
          rw [← hdiff_id, mul_pow]
          have : (Real.sqrt v₁ + Real.sqrt v₂) ^ 2 ≠ 0 := by positivity
          field_simp
      _ = (1 - q) / 2 := by rw [h1_sub_q, div_div, mul_comm]
      _ ≤ 1 - Real.sqrt q := hhalf
  have hexp_nn : 0 ≤ 1 - Real.exp (-(1 / (8 * τ₁)) * (μ₁ - μ₂) ^ 2) := by
    have : Real.exp (-(1 / (8 * τ₁)) * (μ₁ - μ₂) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    linarith
  have hterm2 : Real.sqrt (τ₀ / τ₁) * (1 - Real.exp (-(1 / (8 * τ₁)) * (μ₁ - μ₂) ^ 2)) ≤
      Real.sqrt q * (1 - Real.exp (-(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)))) := by
    have hq_ge : τ₀ / τ₁ ≤ q := by
      dsimp only [q]
      have hnum : 2 * τ₀ ≤ 2 * Real.sqrt v₁ * Real.sqrt v₂ := by
        have h12 := mul_le_mul (Real.sqrt_le_sqrt hv₁_lo) (Real.sqrt_le_sqrt hv₂_lo)
          (by positivity) (by positivity)
        rw [Real.mul_self_sqrt hτ₀.le] at h12; linarith
      calc τ₀ / τ₁ = (2 * τ₀) / (2 * τ₁) := by field_simp
        _ ≤ (2 * Real.sqrt v₁ * Real.sqrt v₂) / (2 * τ₁) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (2 * Real.sqrt v₁ * Real.sqrt v₂) / (v₁ + v₂) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hexp_arg : -(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)) ≤ -(1 / (8 * τ₁)) * (μ₁ - μ₂) ^ 2 := by
      have hdiv : (μ₁ - μ₂) ^ 2 / (8 * τ₁) ≤ (μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
      linarith [show -(1 / (8 * τ₁)) * (μ₁ - μ₂) ^ 2 = -((μ₁ - μ₂) ^ 2 / (8 * τ₁)) by ring,
        show -(μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂)) = -((μ₁ - μ₂) ^ 2 / (4 * (v₁ + v₂))) by ring]
    exact mul_le_mul (Real.sqrt_le_sqrt hq_ge)
      (sub_le_sub_left (Real.exp_le_exp.mpr hexp_arg) 1) hexp_nn (Real.sqrt_nonneg _)
  rw [densityHellingerSq_gaussianPDFReal_decomp μ₁ μ₂ hv₁_pos hv₂_pos, mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hexp_nn)).trans (add_le_add hterm1 hterm2)

/-- Combined two-sided univariate Gaussian squared Hellinger sandwich for `v₁, v₂ ∈ [τ₀, τ₁]`
(`0 < τ₀`). -/
theorem densityHellingerSq_gaussianPDFReal_bounds (μ₁ μ₂ : ℝ) {v₁ v₂ τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hv₁_lo : τ₀ ≤ v₁) (hv₁_hi : v₁ ≤ τ₁)
    (hv₂_lo : τ₀ ≤ v₂) (hv₂_hi : v₂ ≤ τ₁) :
    let c_lo := min (1 / (16 * τ₁ ^ 2)) (Real.sqrt (τ₀ / τ₁))
    let c_exp := 1 / (8 * τ₁)
    let C_hi := max (1 / (2 * Real.sqrt 2 * τ₀)) (1 / (2 * Real.sqrt (2 * τ₀)))
    0 < c_lo ∧ 0 < c_exp ∧ 0 < C_hi ∧
      c_lo * (|v₁ - v₂| ^ 2 + (1 - Real.exp (-c_exp * (μ₁ - μ₂) ^ 2))) ≤
        ProbabilityTheory.densityHellingerSq volume
          (gaussianPDFReal μ₁ v₁.toNNReal) (gaussianPDFReal μ₂ v₂.toNNReal) ∧
      ProbabilityTheory.densityHellingerSq volume
          (gaussianPDFReal μ₁ v₁.toNNReal) (gaussianPDFReal μ₂ v₂.toNNReal) ≤
        C_hi * (|v₁ - v₂| + |μ₁ - μ₂|) := by
  have hτ₁ : 0 < τ₁ := (hτ₀.trans_le hv₁_lo).trans_le hv₁_hi
  exact ⟨lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hτ₀ hτ₁)), by positivity,
    lt_max_of_lt_left (by positivity),
    densityHellingerSq_gaussianPDFReal_ge μ₁ μ₂ hτ₀ hv₁_lo hv₁_hi hv₂_lo hv₂_hi,
    densityHellingerSq_gaussianPDFReal_le μ₁ μ₂ hτ₀ hv₁_lo hv₂_lo⟩

end UnivariateGaussianHellinger

/-! ### 2. Semiparametric Whittle Hellinger Lower Bound and Source-Errata Counterexamples -/

section WhittleHellingerLowerBound

/-- Every `f ∈ C^1([0, π])` (`IsSpecC1 f`) has bounded difference quotients on `[0, π]`. -/
theorem hasBoundedSpecSlope_of_isSpecC1 {f : SpecFun} (hf : IsSpecC1 f) :
    HasBoundedSpecSlope f := by
  rw [isSpecC1_iff] at hf
  obtain ⟨f', hf'⟩ := hf
  rw [hasBoundedSpecSlope_iff]
  refine ⟨‖f'‖, ?_⟩
  rintro q ⟨ω₁, ω₂, hne, rfl⟩
  rw [specDiffQuot_apply]
  have hmv : ‖Set.IccExtend Real.pi_pos.le f (ω₁ : ℝ) -
      Set.IccExtend Real.pi_pos.le f (ω₂ : ℝ)‖ ≤ ‖f'‖ * ‖(ω₁ : ℝ) - (ω₂ : ℝ)‖ := by
    have hf_d : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi,
        HasDerivWithinAt (Set.IccExtend Real.pi_pos.le f)
          (Set.IccExtend Real.pi_pos.le f' x) (Set.Icc (0 : ℝ) Real.pi) x := fun x hx ↦ by
      simpa only [Set.IccExtend_of_mem Real.pi_pos.le f' hx] using hf' ⟨x, hx⟩
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, ‖Set.IccExtend Real.pi_pos.le f' x‖ ≤ ‖f'‖ :=
      fun x hx ↦ by
        simpa only [Set.IccExtend_of_mem Real.pi_pos.le f' hx] using
          ContinuousMap.norm_coe_le_norm f' ⟨x, hx⟩
    exact (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
      hf_d hbd ω₂.2 ω₁.2
  rw [Set.IccExtend_of_mem Real.pi_pos.le f ω₁.2, Set.IccExtend_of_mem Real.pi_pos.le f ω₂.2,
    Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hpos : 0 < |(ω₁ : ℝ) - (ω₂ : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
  exact (div_le_iff₀ hpos).mpr hmv

/-- Every `f ∈ specTruncSet τ₀ τ₁` is `τ₁`-Lipschitz on `[0, π]`. -/
theorem abs_sub_le_of_mem_specTruncSet {τ₀ τ₁ : ℝ} {f : SpecFun}
    (hf : f ∈ specTruncSet τ₀ τ₁) (ω₁ ω₂ : SpecDom) :
    |f ω₁ - f ω₂| ≤ τ₁ * |(ω₁ : ℝ) - (ω₂ : ℝ)| := by
  rw [mem_specTruncSet_iff] at hf
  have hbdd : HasBoundedSpecSlope f := hasBoundedSpecSlope_of_isSpecC1 hf.1
  rw [hasBoundedSpecSlope_iff] at hbdd
  have hslope_le : specLipSlope f ≤ τ₁ := by
    have hnn : 0 ≤ ‖f‖ := norm_nonneg f
    have hnorm := hf.2.2
    rw [specLipNorm_apply] at hnorm; linarith
  by_cases heq : ω₁ = ω₂
  · subst heq; simp
  · have hmem : specDiffQuot f ω₁ ω₂ ∈
        {q : ℝ | ∃ u v : SpecDom, u ≠ v ∧ q = specDiffQuot f u v} := ⟨ω₁, ω₂, heq, rfl⟩
    have hq : specDiffQuot f ω₁ ω₂ ≤ τ₁ := by
      rw [specLipSlope_def] at hslope_le
      exact (le_csSup hbdd hmem).trans hslope_le
    rw [specDiffQuot_apply] at hq
    have hpos : 0 < |(ω₁ : ℝ) - (ω₂ : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr heq))
    exact (div_le_iff₀ hpos).mp hq

/-- Every `f ∈ specTruncSet τ₀ τ₁` satisfies `‖f‖ ≤ τ₁` and `f ω ≤ τ₁` for all `ω ∈ [0, π]`. -/
theorem le_tau_one_of_mem_specTruncSet {τ₀ τ₁ : ℝ} {f : SpecFun}
    (hf : f ∈ specTruncSet τ₀ τ₁) (ω : SpecDom) : f ω ≤ τ₁ := by
  rw [mem_specTruncSet_iff] at hf
  have hbdd : HasBoundedSpecSlope f := hasBoundedSpecSlope_of_isSpecC1 hf.1
  rw [hasBoundedSpecSlope_iff] at hbdd
  have h0ne : zeroSpecDom ≠ piSpecDom := by
    intro h; have := congrArg Subtype.val h; simp at this; exact Real.pi_pos.ne' this.symm
  have hslope_nn : 0 ≤ specLipSlope f := by
    rw [specLipSlope_def]
    refine le_trans (by rw [specDiffQuot_apply]; positivity)
      (le_csSup hbdd ⟨zeroSpecDom, piSpecDom, h0ne, rfl⟩)
  have hnorm_le : ‖f‖ ≤ τ₁ := by
    have := hf.2.2; rw [specLipNorm_apply] at this; linarith
  exact (le_abs_self (f ω)).trans ((ContinuousMap.norm_coe_le_norm f ω).trans hnorm_le)

private lemma exists_whittleFreqIdx_eq {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j ≤ n - 1) :
    ∃ k : Fin n, k.1 = 2 * j - 1 ∧ whittleFreqIdx n k = j := by
  have hk_lt : 2 * j - 1 < n := by omega
  refine ⟨⟨2 * j - 1, hk_lt⟩, rfl, ?_⟩
  rw [whittleFreqIdx_def]
  have h0 : 2 * j - 1 ≠ 0 := by omega
  have hnot : ¬ (Even n ∧ 2 * j - 1 = n - 1) := by
    rintro ⟨⟨m, rfl⟩, heq⟩; omega
  simp only [h0, ↓reduceIte, hnot]
  omega

private lemma sum_sq_whittleFreq_ge_cube_sub {n : ℕ} [NeZero n] {g : SpecFun} {L M : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hgnorm : ‖g‖ ≤ M)
    (hg_lip : ∀ ω₁ ω₂ : SpecDom, |g ω₁ - g ω₂| ≤ L * |(ω₁ : ℝ) - (ω₂ : ℝ)|) :
    let c₀ : ℝ := min (1 / (64 * Real.pi * L)) (1 / (64 * M))
    let C₀ : ℝ := max ((8 * Real.pi * L) ^ 2) (M ^ 2)
    c₀ * ‖g‖ ^ 3 - C₀ / (n : ℝ) ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |g (whittleFreq n k)| ^ 2 := by
  dsimp only
  set c₀ : ℝ := min (1 / (64 * Real.pi * L)) (1 / (64 * M))
  set C₀ : ℝ := max ((8 * Real.pi * L) ^ 2) (M ^ 2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set δ : ℝ := ‖g‖
  have hδ_nn : 0 ≤ δ := norm_nonneg g
  have hsum_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |g (whittleFreq n k)| ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  by_cases hn12 : n < 16
  · have hn_le : (n : ℝ) ≤ 16 := by exact_mod_cast hn12.le
    have hδ3 : δ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hδ_nn hgnorm 3
    have h1 : c₀ * δ ^ 3 ≤ M ^ 2 / 32 := calc
      c₀ * δ ^ 3 ≤ (1 / (64 * M)) * M ^ 3 :=
        mul_le_mul (min_le_right _ _) hδ3 (by positivity) (by positivity)
      _ ≤ M ^ 2 / 32 := by
        have : (1 / (64 * M)) * M ^ 3 = M ^ 2 / 64 := by field_simp
        rw [this]; linarith [sq_nonneg M]
    have h2 : M ^ 2 / 32 ≤ C₀ / (n : ℝ) := calc
      M ^ 2 / 32 ≤ M ^ 2 / (n : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg M) hn_pos (by linarith)
      _ ≤ C₀ / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le
    linarith
  · push Not at hn12
    by_cases hsmall : δ ≤ 16 * Real.pi * L / (n : ℝ)
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
      have hn3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
        calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
          _ ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hn_pos.le
          _ = (n : ℝ) ^ 3 := by ring
      have hcube : c₀ * δ ^ 3 ≤ C₀ / (n : ℝ) := calc
        c₀ * δ ^ 3 ≤ (1 / (64 * Real.pi * L)) * (16 * Real.pi * L / (n : ℝ)) ^ 3 :=
          mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ hδ_nn hsmall 3) (by positivity)
            (by positivity)
        _ = (8 * Real.pi * L) ^ 2 / (n : ℝ) ^ 3 := by
            have : Real.pi ≠ 0 := Real.pi_pos.ne'; have : L ≠ 0 := hL.ne'
            have : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring
        _ ≤ (8 * Real.pi * L) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_left (sq_nonneg _) hn_pos hn3
        _ ≤ C₀ / (n : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le
      linarith
    · push Not at hsmall
      have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) < 16 * Real.pi * L / (n : ℝ)).trans hsmall
      obtain ⟨ωs, hωs⟩ : ∃ ωs : SpecDom, |g ωs| = δ := by
        obtain ⟨ωs, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
          (continuous_abs.comp g.continuous).continuousOn
        refine ⟨ωs, le_antisymm (ContinuousMap.norm_coe_le_norm g ωs) ?_⟩
        exact (ContinuousMap.norm_le g (abs_nonneg (g ωs))).mpr fun ω ↦ hmax (Set.mem_univ ω)
      set r : ℝ := min (Real.pi / 2) (δ / (2 * L))
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      have hr_le_half : r ≤ Real.pi / 2 := min_le_left _ _
      have hr_le_lip : r ≤ δ / (2 * L) := min_le_right _ _
      have hr_ge : 8 * Real.pi / (n : ℝ) ≤ r := by
        refine le_min ?_ ?_
        · have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 16 ≤ n)
          rw [div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]
        · have hsmall' : 16 * Real.pi * L < δ * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hsmall
          have : 8 * Real.pi / (n : ℝ) < δ / (2 * L) := by
            rw [div_lt_div_iff₀ hn_pos (by positivity)]; linarith
          exact this.le
      set a : ℝ := if (ωs : ℝ) ≤ Real.pi / 2 then (ωs : ℝ) else (ωs : ℝ) - r
      set b : ℝ := a + r
      have ha_nn : 0 ≤ a := by
        dsimp only [a]; split_ifs with h
        · exact ωs.2.1
        · linarith
      have hb_le : b ≤ Real.pi := by
        dsimp only [b, a]; split_ifs with h
        · linarith
        · linarith [ωs.2.2]
      have hsub_dist : ∀ x : ℝ, a ≤ x → x ≤ b → |x - (ωs : ℝ)| ≤ r := by
        intro x hax hxb; dsimp only [b, a] at hax hxb
        split_ifs at hax hxb <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
      set j₁ : ℕ := max 1 ⌈(n : ℝ) * a / (2 * Real.pi)⌉₊
      set j₂ : ℕ := min ((n - 1) / 2) ⌊(n : ℝ) * b / (2 * Real.pi)⌋₊
      have hj_in_I : ∀ j : ℕ, j ∈ Finset.Icc j₁ j₂ →
          a ≤ 2 * Real.pi * (j : ℝ) / (n : ℝ) ∧ 2 * Real.pi * (j : ℝ) / (n : ℝ) ≤ b := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : ⌈(n : ℝ) * a / (2 * Real.pi)⌉₊ ≤ j := (le_max_right _ _).trans hj.1
        have h2 : j ≤ ⌊(n : ℝ) * b / (2 * Real.pi)⌋₊ := hj.2.trans (min_le_right _ _)
        have h1r : (n : ℝ) * a / (2 * Real.pi) ≤ (j : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
        have h2r : (j : ℝ) ≤ (n : ℝ) * b / (2 * Real.pi) :=
          (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hn_pos]; rw [div_le_iff₀ (by positivity)] at h1r; linarith
        · rw [div_le_iff₀ hn_pos]; rw [le_div_iff₀ (by positivity)] at h2r; linarith
      have hcard_ge : (n : ℝ) * r / (8 * Real.pi) ≤ ((Finset.Icc j₁ j₂).card : ℝ) := by
        have hnr : 8 * Real.pi ≤ (n : ℝ) * r := by
          have := (div_le_iff₀ hn_pos).mp hr_ge; linarith
        have hj1_le : (j₁ : ℝ) ≤ (n : ℝ) * a / (2 * Real.pi) + 1 := by
          dsimp only [j₁]; rw [Nat.cast_max, Nat.cast_one]
          refine max_le ?_ (Nat.ceil_lt_add_one (by positivity)).le
          linarith [show 0 ≤ (n : ℝ) * a / (2 * Real.pi) by positivity]
        have hj2_ge : (n : ℝ) * b / (2 * Real.pi) - 2 ≤ (j₂ : ℝ) := by
          dsimp only [j₂]; rw [Nat.cast_min]
          refine le_min ?_ ?_
          · have hnat : (n : ℝ) - 2 ≤ 2 * (((n - 1) / 2 : ℕ) : ℝ) := by
              have : n - 2 ≤ 2 * ((n - 1) / 2) := by omega
              have hcast : ((n - 2 : ℕ) : ℝ) ≤ (2 * ((n - 1) / 2) : ℕ) := by exact_mod_cast this
              rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_mul] at hcast; simpa using hcast
            have hnb : (n : ℝ) * b / (2 * Real.pi) ≤ (n : ℝ) / 2 := by
              rw [div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
            linarith
          · have := Nat.sub_one_lt_floor ((n : ℝ) * b / (2 * Real.pi)); linarith
        have hdiff_ge : (n : ℝ) * r / (8 * Real.pi) ≤ (j₂ : ℝ) + 1 - (j₁ : ℝ) := by
          have hb_sub : (n : ℝ) * b / (2 * Real.pi) - (n : ℝ) * a / (2 * Real.pi) =
              (n : ℝ) * r / (2 * Real.pi) := by dsimp only [b]; ring
          have hquarter : (4 : ℝ) ≤ (n : ℝ) * r / (2 * Real.pi) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          have h24 : (n : ℝ) * r / (8 * Real.pi) ≤ (n : ℝ) * r / (2 * Real.pi) - 2 := by
            have heq : (n : ℝ) * r / (8 * Real.pi) = ((n : ℝ) * r / (2 * Real.pi)) / 4 := by
              ring
            linarith
          linarith
        have hj_le : j₁ ≤ j₂ := by
          have hpos : (1 : ℝ) ≤ (n : ℝ) * r / (8 * Real.pi) := by
            rw [one_le_div (by positivity)]; linarith
          have h12 : (j₁ : ℝ) ≤ (j₂ : ℝ) := by linarith
          exact_mod_cast h12
        rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        exact hdiff_ge
      let φ : ℕ → Fin n := fun j ↦
        if h : 1 ≤ j ∧ 2 * j ≤ n - 1 then ⟨2 * j - 1, by omega⟩ else ⟨0, NeZero.pos n⟩
      have hφ_inj : Set.InjOn φ (Finset.Icc j₁ j₂ : Set ℕ) := by
        intro x hx y hy hxy
        have hx' : 1 ≤ x ∧ 2 * x ≤ n - 1 := by
          rw [Finset.mem_coe, Finset.mem_Icc] at hx
          exact ⟨(le_max_left _ _).trans hx.1, by have := hx.2.trans (min_le_left _ _); omega⟩
        have hy' : 1 ≤ y ∧ 2 * y ≤ n - 1 := by
          rw [Finset.mem_coe, Finset.mem_Icc] at hy
          exact ⟨(le_max_left _ _).trans hy.1, by have := hy.2.trans (min_le_left _ _); omega⟩
        have hval := congrArg Fin.val hxy
        dsimp only [φ] at hval
        split_ifs at hval
        dsimp only at hval; omega
      have hterm_ge : ∀ j ∈ Finset.Icc j₁ j₂, (δ / 2) ^ 2 ≤ |g (whittleFreq n (φ j))| ^ 2 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj' : 1 ≤ j ∧ 2 * j ≤ n - 1 :=
          ⟨(le_max_left _ _).trans hj.1, by have := hj.2.trans (min_le_left _ _); omega⟩
        obtain ⟨k, hk1, hk_idx⟩ := exists_whittleFreqIdx_eq hj'.1 hj'.2
        have hφj : φ j = k := by
          apply Fin.ext; dsimp only [φ]
          split_ifs
          exact hk1.symm
        rw [hφj]
        have hfreq : (whittleFreq n k : ℝ) = 2 * Real.pi * (j : ℝ) / (n : ℝ) := by
          rw [coe_whittleFreq, hk_idx]
        have hI := hj_in_I j (Finset.mem_Icc.mpr hj)
        have hdist : |(whittleFreq n k : ℝ) - (ωs : ℝ)| ≤ r := by
          rw [hfreq]; exact hsub_dist _ hI.1 hI.2
        have hdiff : |g (whittleFreq n k) - g ωs| ≤ δ / 2 := calc
          |g (whittleFreq n k) - g ωs| ≤ L * |(whittleFreq n k : ℝ) - (ωs : ℝ)| := hg_lip _ _
          _ ≤ L * (δ / (2 * L)) := mul_le_mul_of_nonneg_left (hdist.trans hr_le_lip) hL.le
          _ = δ / 2 := by field_simp
        have hlow : δ / 2 ≤ |g (whittleFreq n k)| := by
          have htri := abs_sub_abs_le_abs_sub (g ωs) (g (whittleFreq n k))
          rw [abs_sub_comm, hωs] at htri; linarith
        exact pow_le_pow_left₀ (by positivity) hlow 2
      have hsum_ge : ((Finset.Icc j₁ j₂).card : ℝ) * (δ / 2) ^ 2 ≤
          ∑ k : Fin n, |g (whittleFreq n k)| ^ 2 := by
        calc ((Finset.Icc j₁ j₂).card : ℝ) * (δ / 2) ^ 2
            = ∑ _j ∈ Finset.Icc j₁ j₂, (δ / 2) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.Icc j₁ j₂, |g (whittleFreq n (φ j))| ^ 2 :=
              Finset.sum_le_sum hterm_ge
          _ = ∑ k ∈ (Finset.Icc j₁ j₂).image φ, |g (whittleFreq n k)| ^ 2 := by
              rw [Finset.sum_image (by simpa [Set.InjOn] using hφ_inj)]
          _ ≤ ∑ k : Fin n, |g (whittleFreq n k)| ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hr_mul : c₀ * δ ^ 3 ≤ (r / (8 * Real.pi)) * (δ / 2) ^ 2 := by
        rcases le_total (Real.pi / 2) (δ / (2 * L)) with hmin | hmin
        · have hr_eq : r = Real.pi / 2 := min_eq_left hmin
          rw [hr_eq]
          have hpi_cancel : (Real.pi / 2) / (8 * Real.pi) = 1 / 16 := by
            have := Real.pi_pos.ne'; field_simp; ring
          rw [hpi_cancel]
          calc c₀ * δ ^ 3 ≤ (1 / (64 * M)) * (M * δ ^ 2) := by
                have h3 : δ ^ 3 ≤ M * δ ^ 2 := by nlinarith [sq_nonneg δ]
                exact mul_le_mul (min_le_right _ _) h3 (by positivity) (by positivity)
            _ = (1 / 64) * δ ^ 2 := by field_simp
            _ = (1 / 16) * (δ / 2) ^ 2 := by ring
        · have hr_eq : r = δ / (2 * L) := min_eq_right hmin
          rw [hr_eq]
          calc c₀ * δ ^ 3 ≤ (1 / (64 * Real.pi * L)) * δ ^ 3 :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = (δ / (2 * L) / (8 * Real.pi)) * (δ / 2) ^ 2 := by
                have := Real.pi_pos.ne'; have := hL.ne'; field_simp; ring
      have havg_ge : (r / (8 * Real.pi)) * (δ / 2) ^ 2 ≤
          (n : ℝ)⁻¹ * ∑ k : Fin n, |g (whittleFreq n k)| ^ 2 := by
        have hstep := mul_le_mul_of_nonneg_right hcard_ge (sq_nonneg (δ / 2))
        have hcomb := hstep.trans hsum_ge
        have := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hn_pos.le)
        calc (r / (8 * Real.pi)) * (δ / 2) ^ 2
            = (n : ℝ)⁻¹ * ((n : ℝ) * r / (8 * Real.pi) * (δ / 2) ^ 2) := by
              have := hn_pos.ne'; field_simp
          _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, |g (whittleFreq n k)| ^ 2 := this
      have hC_nn : 0 ≤ C₀ / (n : ℝ) := by positivity
      linarith

/-- Repaired semiparametric Whittle Hellinger lower bound (`\label{lemma:hellingerFromBelowBvm}`):
for `0 < τ₀`, `τ₀ ≤ τ₁`, `0 ≤ L₀`, `f ∈ specTruncSet τ₀ τ₁`, and `f₀` bounded in `[τ₀, τ₁]` and
`L₀`-Lipschitz on `[0, π]`, there exist explicit positive constants `c₁, c₂, C₃` depending only on
`(τ₀, τ₁, L₀)` such that for every `n ≥ 1`,
`c₁ * ‖f - f₀‖ ^ 3 + c₁ * (n⁻¹ ∑_j (1 - exp (-c₂ * ((\tilde X_n (θ - θ₀))_j)^2))) - C₃ / n ≤
d_{n,H}^2((θ₀, f₀), (θ, f))`. -/
theorem whittleSemiHellingerSq_ge_cube_sup {n r : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ θ : EuclideanSpace ℝ (Fin r))
    {f₀ f : SpecFun} {τ₀ τ₁ L₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hL₀ : 0 ≤ L₀)
    (hf₀_bd : ∀ ω : SpecDom, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁)
    (hf₀_lip : ∀ ω₁ ω₂ : SpecDom, |f₀ ω₁ - f₀ ω₂| ≤ L₀ * |(ω₁ : ℝ) - (ω₂ : ℝ)|)
    (hf : f ∈ specTruncSet τ₀ τ₁) :
    let τ₀' := 2 * Real.pi * τ₀
    let τ₁' := 2 * Real.pi * τ₁
    let cH := min (1 / (16 * τ₁' ^ 2)) (Real.sqrt (τ₀' / τ₁'))
    let L := τ₁ + L₀
    let c₀ := min (1 / (64 * Real.pi * L)) (1 / (64 * (2 * τ₁)))
    let C₀ := max ((8 * Real.pi * L) ^ 2) ((2 * τ₁) ^ 2)
    let c₁ := min (cH * (2 * Real.pi) ^ 2 * c₀) cH
    let c₂ := 1 / (8 * τ₁')
    let C₃ := cH * (2 * Real.pi) ^ 2 * C₀
    0 < c₁ ∧ 0 < c₂ ∧ 0 < C₃ ∧
      c₁ * ‖f - f₀‖ ^ 3 +
          c₁ * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (1 - Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2))) -
          C₃ / (n : ℝ) ≤
        whittleSemiHellingerSq X (θ₀, f₀) (θ, f) := by
  dsimp only
  set τ₀' := 2 * Real.pi * τ₀
  set τ₁' := 2 * Real.pi * τ₁
  set cH := min (1 / (16 * τ₁' ^ 2)) (Real.sqrt (τ₀' / τ₁'))
  set L := τ₁ + L₀
  set c₀ := min (1 / (64 * Real.pi * L)) (1 / (64 * (2 * τ₁)))
  set C₀ := max ((8 * Real.pi * L) ^ 2) ((2 * τ₁) ^ 2)
  set c₁ := min (cH * (2 * Real.pi) ^ 2 * c₀) cH
  set c₂ := 1 / (8 * τ₁')
  set C₃ := cH * (2 * Real.pi) ^ 2 * C₀
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le hτ₀₁
  have hτ₀' : 0 < τ₀' := by positivity
  have hτ₁' : 0 < τ₁' := by positivity
  have hL : 0 < L := by linarith
  have hcH : 0 < cH := lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hτ₀' hτ₁'))
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hC₀ : 0 < C₀ := lt_max_of_lt_left (by positivity)
  have hc₁ : 0 < c₁ := lt_min (by positivity) hcH
  have hc₂ : 0 < c₂ := by positivity
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨hc₁, hc₂, hC₃, ?_⟩
  have hf_lo : ∀ ω : SpecDom, τ₀ ≤ f ω := (mem_specTruncSet_iff.mp hf).2.1
  have hf_hi : ∀ ω : SpecDom, f ω ≤ τ₁ := le_tau_one_of_mem_specTruncSet hf
  have hgnorm : ‖f - f₀‖ ≤ 2 * τ₁ := by
    refine (ContinuousMap.norm_le (f - f₀) (by positivity)).mpr fun ω ↦ ?_
    rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    have h1 := hf_lo ω; have h2 := hf_hi ω; have h3 := (hf₀_bd ω).1; have h4 := (hf₀_bd ω).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hglip : ∀ ω₁ ω₂ : SpecDom, |(f - f₀) ω₁ - (f - f₀) ω₂| ≤ L * |(ω₁ : ℝ) - (ω₂ : ℝ)| := by
    intro ω₁ ω₂
    simp only [ContinuousMap.coe_sub, Pi.sub_apply]
    have h1 := abs_sub_le_of_mem_specTruncSet hf ω₁ ω₂
    have h2 := hf₀_lip ω₁ ω₂
    have hrew : f ω₁ - f₀ ω₁ - (f ω₂ - f₀ ω₂) = (f ω₁ - f ω₂) - (f₀ ω₁ - f₀ ω₂) := by ring
    rw [hrew]
    calc |(f ω₁ - f ω₂) - (f₀ ω₁ - f₀ ω₂)| ≤ |f ω₁ - f ω₂| + |f₀ ω₁ - f₀ ω₂| := abs_sub _ _
      _ ≤ L * |(ω₁ : ℝ) - (ω₂ : ℝ)| := by nlinarith
  have hcube :=
    sum_sq_whittleFreq_ge_cube_sub (n := n) hL (by positivity : 0 < 2 * τ₁) hgnorm hglip
  have hterm : ∀ j : Fin n,
      cH * ((2 * Real.pi) ^ 2 * |(f - f₀) (whittleFreq n j)| ^ 2 +
        (1 - Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2))) ≤
      ProbabilityTheory.densityHellingerSq volume
        (whittleCoordPDFReal X θ₀ f₀ j) (whittleCoordPDFReal X θ f j) := by
    intro j
    rw [whittleCoordPDFReal_def, whittleCoordPDFReal_def]
    have hlow := densityHellingerSq_gaussianPDFReal_ge
      (((freqDesign X).toEuclideanLin θ₀) j) (((freqDesign X).toEuclideanLin θ) j)
      hτ₀' (mul_le_mul_of_nonneg_left (hf₀_bd (whittleFreq n j)).1 (by positivity))
      (mul_le_mul_of_nonneg_left (hf₀_bd (whittleFreq n j)).2 (by positivity))
      (mul_le_mul_of_nonneg_left (hf_lo (whittleFreq n j)) (by positivity))
      (mul_le_mul_of_nonneg_left (hf_hi (whittleFreq n j)) (by positivity))
    have hvar_eq : |2 * Real.pi * f₀ (whittleFreq n j) - 2 * Real.pi * f (whittleFreq n j)| ^ 2 =
        (2 * Real.pi) ^ 2 * |(f - f₀) (whittleFreq n j)| ^ 2 := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity), mul_pow, abs_sub_comm]; rfl
    have hmean_eq : (((freqDesign X).toEuclideanLin θ₀) j -
        ((freqDesign X).toEuclideanLin θ) j) ^ 2 =
        (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2 := by
      have : ((freqDesign X).toEuclideanLin (θ - θ₀)) j =
          ((freqDesign X).toEuclideanLin θ) j - ((freqDesign X).toEuclideanLin θ₀) j := by
        rw [map_sub]; rfl
      rw [this]; ring
    simpa only [cH, c₂, τ₀', τ₁', hvar_eq, hmean_eq] using hlow
  have havg_sum :
      cH * (2 * Real.pi) ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, |(f - f₀) (whittleFreq n j)| ^ 2) +
        cH * ((n : ℝ)⁻¹ * ∑ j : Fin n,
          (1 - Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2))) ≤
      whittleSemiHellingerSq X (θ₀, f₀) (θ, f) := by
    rw [whittleSemiHellingerSq_def]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
    linarith
  have hmean_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
      (1 - Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2)) :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) <| Finset.sum_nonneg fun j _ ↦ by
      have : Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₂.le) (sq_nonneg _))
      linarith
  have hpart1 : c₁ * ‖f - f₀‖ ^ 3 - C₃ / (n : ℝ) ≤
      cH * (2 * Real.pi) ^ 2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, |(f - f₀) (whittleFreq n j)| ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hcube (show 0 ≤ cH * (2 * Real.pi) ^ 2 by positivity)
    have hle1 : c₁ * ‖f - f₀‖ ^ 3 ≤ (cH * (2 * Real.pi) ^ 2 * c₀) * ‖f - f₀‖ ^ 3 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith [show cH * (2 * Real.pi) ^ 2 * (c₀ * ‖f - f₀‖ ^ 3 - C₀ / (n : ℝ)) =
      cH * (2 * Real.pi) ^ 2 * c₀ * ‖f - f₀‖ ^ 3 - C₃ / (n : ℝ) by dsimp only [C₃]; ring]
  have hpart2 : c₁ * ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (1 - Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2))) ≤
      cH * ((n : ℝ)⁻¹ * ∑ j : Fin n,
        (1 - Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2))) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hmean_nn
  linarith

/-- Convenience specialization of `whittleSemiHellingerSq_ge_cube_sup` when
`f₀ ∈ specTruncSet τ₀ τ₁`. -/
theorem whittleSemiHellingerSq_ge_cube_sup_of_mem_specTruncSet {n r : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ θ : EuclideanSpace ℝ (Fin r))
    {f₀ f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁)
    (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) (hf : f ∈ specTruncSet τ₀ τ₁) :
    ∃ c₁ c₂ C₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C₃ ∧
      c₁ * ‖f - f₀‖ ^ 3 +
          c₁ * ((n : ℝ)⁻¹ * ∑ j : Fin n,
            (1 - Real.exp (-c₂ * (((freqDesign X).toEuclideanLin (θ - θ₀)) j) ^ 2))) -
          C₃ / (n : ℝ) ≤
        whittleSemiHellingerSq X (θ₀, f₀) (θ, f) := by
  have h := whittleSemiHellingerSq_ge_cube_sup X θ₀ θ hτ₀ hτ₀₁ (hτ₀.trans_le hτ₀₁).le
    (fun ω ↦ ⟨(mem_specTruncSet_iff.mp hf₀).2.1 ω, le_tau_one_of_mem_specTruncSet hf₀ ω⟩)
    (abs_sub_le_of_mem_specTruncSet hf₀) hf
  exact ⟨_, _, _, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Asymptotic nuisance concentration consequence used in `th:jointContr`: for any rate exponent
`s > 0`, eventually in `n`, every `(θ, f)` with `f ∈ specTruncSet τ₀ τ₁` and
`whittleSemiHellingerDist X (θ₀, f₀) (θ, f) ≤ n ^ (-s)` satisfies
`f ∈ nuisanceConcSet τ₀ τ₁ f₀ n`. -/
theorem eventually_mem_nuisanceConcSet_of_whittleSemiHellingerDist_le {r : ℕ}
    (X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    {f₀ : SpecFun} {τ₀ τ₁ L₀ s : ℝ} (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hL₀ : 0 ≤ L₀) (hs : 0 < s)
    (hf₀_bd : ∀ ω : SpecDom, τ₀ ≤ f₀ ω ∧ f₀ ω ≤ τ₁)
    (hf₀_lip : ∀ ω₁ ω₂ : SpecDom, |f₀ ω₁ - f₀ ω₂| ≤ L₀ * |(ω₁ : ℝ) - (ω₂ : ℝ)|) :
    ∀ᶠ n : ℕ in atTop, ∀ (θ : EuclideanSpace ℝ (Fin r)) (f : SpecFun),
      f ∈ specTruncSet τ₀ τ₁ →
      whittleSemiHellingerDist (X n) (θ₀, f₀) (θ, f) ≤ (n : ℝ) ^ (-s) →
      f ∈ nuisanceConcSet τ₀ τ₁ f₀ n := by
  set τ₀' := 2 * Real.pi * τ₀
  set τ₁' := 2 * Real.pi * τ₁
  set cH := min (1 / (16 * τ₁' ^ 2)) (Real.sqrt (τ₀' / τ₁'))
  set L := τ₁ + L₀
  set c₀ := min (1 / (64 * Real.pi * L)) (1 / (64 * (2 * τ₁)))
  set C₀ := max ((8 * Real.pi * L) ^ 2) ((2 * τ₁) ^ 2)
  set c₁ := min (cH * (2 * Real.pi) ^ 2 * c₀) cH
  set C₃ := cH * (2 * Real.pi) ^ 2 * C₀
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le hτ₀₁
  have hτ₀' : 0 < τ₀' := by positivity
  have hτ₁' : 0 < τ₁' := by positivity
  have hL : 0 < L := by linarith
  have hcH : 0 < cH := lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hτ₀' hτ₁'))
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hC₀ : 0 < C₀ := lt_max_of_lt_left (by positivity)
  have hc₁ : 0 < c₁ := lt_min (by positivity) hcH
  have hC₃ : 0 < C₃ := by positivity
  set α : ℝ := min (2 * s) 1
  have hα : 0 < α := lt_min (by positivity) zero_lt_one
  have hlo :
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (3 : ℝ) / (n : ℝ) ^ α) =o[atTop] fun _ ↦ (1 : ℝ) := by
    have h0 :=
      (isLittleO_log_rpow_rpow_atTop (3 : ℝ) hα).comp_tendsto tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff] at h0 ⊢
    intro c hc
    filter_upwards [h0 hc, eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ α :=
      Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) α
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    simpa [Function.comp_apply, Real.norm_eq_abs, abs_of_pos hn_pos] using hn
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ (3 : ℝ) / (n : ℝ) ^ α ≤ c₁ / (1 + C₃) := by
    have ht := hlo.tendsto_div_nhds_zero
    simp only [div_one] at ht
    exact ht.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hsmall, eventually_ge_atTop 3] with n hns hn3 θ f hf hdist
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlow := whittleSemiHellingerSq_ge_cube_sup (X n) θ₀ θ hτ₀ hτ₀₁ hL₀ hf₀_bd hf₀_lip hf
  have hmean_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
      (1 - Real.exp (-(1 / (8 * τ₁')) * (((freqDesign (X n)).toEuclideanLin (θ - θ₀)) j) ^ 2)) :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) <| Finset.sum_nonneg fun j _ ↦ by
      have harg : -(1 / (8 * τ₁')) * (((freqDesign (X n)).toEuclideanLin (θ - θ₀)) j) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
      linarith [Real.exp_le_one_iff.mpr harg]
  have hsq_le : whittleSemiHellingerSq (X n) (θ₀, f₀) (θ, f) ≤ (n : ℝ) ^ (-2 * s) := by
    rw [whittleSemiHellingerDist_def] at hdist
    have hnn : 0 ≤ whittleSemiHellingerSq (X n) (θ₀, f₀) (θ, f) := by
      rw [whittleSemiHellingerSq_def]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by
        rw [ProbabilityTheory.densityHellingerSq_def]
        exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
    calc whittleSemiHellingerSq (X n) (θ₀, f₀) (θ, f)
        = (Real.sqrt (whittleSemiHellingerSq (X n) (θ₀, f₀) (θ, f))) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ ((n : ℝ) ^ (-s)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
      _ = (n : ℝ) ^ (-2 * s) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
  have hpow1 : (n : ℝ) ^ (-2 * s) ≤ ((n : ℝ) ^ α)⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le]
    have hα_le : -2 * s ≤ -α := by
      have : α ≤ 2 * s := min_le_left _ _
      linarith
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hα_le
  have hpow2 : (n : ℝ)⁻¹ ≤ ((n : ℝ) ^ α)⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg hn_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      (neg_le_neg (min_le_right _ _))
  have hcube_le : c₁ * ‖f - f₀‖ ^ 3 ≤ (1 + C₃) / (n : ℝ) ^ α := by
    have h1 : c₁ * ‖f - f₀‖ ^ 3 - C₃ / (n : ℝ) ≤ (n : ℝ) ^ (-2 * s) := by
      have := hlow.2.2.2; nlinarith [mul_nonneg hc₁.le hmean_nn]
    calc c₁ * ‖f - f₀‖ ^ 3 ≤ (n : ℝ) ^ (-2 * s) + C₃ * (n : ℝ)⁻¹ := by
          rw [div_eq_mul_inv] at h1; linarith
      _ ≤ ((n : ℝ) ^ α)⁻¹ + C₃ * ((n : ℝ) ^ α)⁻¹ :=
          add_le_add hpow1 (mul_le_mul_of_nonneg_left hpow2 hC₃.le)
      _ = (1 + C₃) / (n : ℝ) ^ α := by ring
  have hcube_log : ‖f - f₀‖ ^ 3 ≤ (1 / Real.log (n : ℝ)) ^ 3 := by
    have hlog3 : (Real.log (n : ℝ)) ^ (3 : ℝ) = (Real.log (n : ℝ)) ^ (3 : ℕ) := by
      exact_mod_cast Real.rpow_natCast (Real.log (n : ℝ)) 3
    rw [hlog3] at hns
    have hprod : (1 + C₃) / (n : ℝ) ^ α ≤ c₁ / (Real.log (n : ℝ)) ^ 3 := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos α) (by positivity)]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn_pos α) (by positivity)] at hns
      linarith
    have hc1_le : c₁ * ‖f - f₀‖ ^ 3 ≤ c₁ * (1 / Real.log (n : ℝ)) ^ 3 := by
      calc c₁ * ‖f - f₀‖ ^ 3 ≤ (1 + C₃) / (n : ℝ) ^ α := hcube_le
        _ ≤ c₁ / (Real.log (n : ℝ)) ^ 3 := hprod
        _ = c₁ * (1 / Real.log (n : ℝ)) ^ 3 := by ring
    exact le_of_mul_le_mul_left hc1_le hc₁
  rw [mem_nuisanceConcSet_iff]
  refine ⟨hf, ?_⟩
  by_contra! hgt
  have h3 : (1 / Real.log (n : ℝ)) ^ 3 < ‖f - f₀‖ ^ 3 :=
    pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
  linarith

/-- Errata counterexample 1 for `\label{lemma:hellingerFromBelowBvm}`: without a Lipschitz
hypothesis on `f₀`, for every `n ≥ 1` and any design matrix `X` and `θ₀`, there exists a
continuous spectral density `f₀ ∈ [1 / 2, 2]` and constant `f ≡ 1 ∈ specTruncSet (1 / 2) 2` such
that `whittleSemiHellingerSq X (θ₀, f₀) (θ₀, f) = 0` while `‖f - f₀‖ = 1 / 2`. -/
theorem exists_continuous_f0_whittleSemiHellingerSq_zero_of_not_lipschitz {n r : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r)) :
    ∃ (f₀ f : SpecFun),
      (∀ ω : SpecDom, (1 / 2 : ℝ) ≤ f₀ ω ∧ f₀ ω ≤ 2) ∧
      f ∈ specTruncSet (1 / 2) 2 ∧
      whittleSemiHellingerSq X (θ₀, f₀) (θ₀, f) = 0 ∧
      ‖f - f₀‖ = 1 / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set c : ℝ := Real.pi / (2 * (n : ℝ))
  set w : ℝ := Real.pi / (4 * (n : ℝ))
  have hw_pos : 0 < w := by positivity
  let bump : ℝ → ℝ := fun x ↦ max 0 (1 - |x - c| / w)
  let f₀ : SpecFun := ⟨fun ω ↦ 1 + (1 / 2 : ℝ) * bump (ω : ℝ), by fun_prop⟩
  let f : SpecFun := ContinuousMap.const SpecDom (1 : ℝ)
  have hbump_bd : ∀ x : ℝ, 0 ≤ bump x ∧ bump x ≤ 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [show 0 ≤ |x - c| / w by positivity])⟩
  have hf_mem : f ∈ specTruncSet (1 / 2) 2 := by
    rw [mem_specTruncSet_iff]
    refine ⟨?_, fun _ ↦ by norm_num [f], ?_⟩
    · rw [isSpecC1_iff]
      refine ⟨0, fun ω ↦ ?_⟩
      have hconst : Set.IccExtend Real.pi_pos.le f = fun _ : ℝ ↦ (1 : ℝ) := by
        ext x; simp [Set.IccExtend, f]
      rw [hconst]; simpa using hasDerivWithinAt_const (ω : ℝ) (Set.Icc (0 : ℝ) Real.pi) (1 : ℝ)
    · rw [specLipNorm_apply]
      have hfnorm : ‖f‖ ≤ 1 := (ContinuousMap.norm_le f zero_le_one).mpr fun _ ↦ by norm_num [f]
      have hslope : specLipSlope f ≤ 0 := by
        rw [specLipSlope_def]
        refine csSup_le ⟨0, zeroSpecDom, piSpecDom, ?_, ?_⟩ ?_
        · intro h; have := congrArg Subtype.val h; simp at this; exact Real.pi_pos.ne' this.symm
        · simp [specDiffQuot_apply, f]
        · rintro q ⟨ω₁, ω₂, _, rfl⟩; simp [specDiffQuot_apply, f]
      linarith
  have hf₀_grid : ∀ k : Fin n, f₀ (whittleFreq n k) = 1 := by
    intro k
    have hdist : w ≤ |(whittleFreq n k : ℝ) - c| := by
      rw [coe_whittleFreq]
      rcases Nat.eq_zero_or_pos (whittleFreqIdx n k) with h0 | hpos
      · rw [h0, Nat.cast_zero, mul_zero, zero_div, zero_sub, abs_neg, abs_of_pos (by positivity)]
        dsimp only [c, w]
        have := hn_pos.ne'; field_simp; linarith [Real.pi_pos]
      · have hj1 : (1 : ℝ) ≤ (whittleFreqIdx n k : ℝ) := by exact_mod_cast hpos
        have hgt : 2 * Real.pi * (whittleFreqIdx n k : ℝ) / (n : ℝ) - c ≥ w := by
          dsimp only [c, w]
          have h1 : 2 * Real.pi / (n : ℝ) ≤ 2 * Real.pi * (whittleFreqIdx n k : ℝ) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hn_pos.le
          have h2 : Real.pi / (2 * (n : ℝ)) + Real.pi / (4 * (n : ℝ)) ≤ 2 * Real.pi / (n : ℝ) :=
            by have := hn_pos.ne'; field_simp; linarith [Real.pi_pos]
          linarith
        exact hgt.trans (le_abs_self _)
    have hdiv : 1 ≤ |(whittleFreq n k : ℝ) - c| / w := (one_le_div hw_pos).mpr hdist
    have hbz : bump (whittleFreq n k : ℝ) = 0 := max_eq_left (by linarith)
    change 1 + (1 / 2 : ℝ) * bump (whittleFreq n k : ℝ) = 1
    rw [hbz]; ring
  have hhell : whittleSemiHellingerSq X (θ₀, f₀) (θ₀, f) = 0 := by
    rw [whittleSemiHellingerSq_def]
    have hsum0 : ∀ j : Fin n, ProbabilityTheory.densityHellingerSq volume
        (whittleCoordPDFReal X θ₀ f₀ j) (whittleCoordPDFReal X θ₀ f j) = 0 := fun j ↦ by
      rw [whittleCoordPDFReal_def, whittleCoordPDFReal_def, hf₀_grid j]
      simp [f]
    simp [hsum0]
  have hnorm : ‖f - f₀‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le (f - f₀) (by norm_num)).mpr fun ω ↦ ?_
      rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      have hb := hbump_bd (ω : ℝ)
      simp only [f, f₀, ContinuousMap.const_apply, ContinuousMap.coe_mk]
      rw [show (1 : ℝ) - (1 + 1 / 2 * bump ↑ω) = -(1 / 2 * bump ↑ω) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
      linarith
    · have hc_mem : c ∈ Set.Icc (0 : ℝ) Real.pi := by
        refine ⟨by positivity, ?_⟩
        dsimp only [c]; rw [div_le_iff₀ (by positivity)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
        nlinarith [Real.pi_pos]
      have hval : ‖(f - f₀) ⟨c, hc_mem⟩‖ = 1 / 2 := by
        rw [Real.norm_eq_abs]; simp [f, f₀, bump]
      have hle := ContinuousMap.norm_coe_le_norm (f - f₀) ⟨c, hc_mem⟩
      linarith
  exact ⟨f₀, f, fun ω ↦ ⟨by have := (hbump_bd ω.1).1; dsimp [f₀]; linarith,
    by have := (hbump_bd ω.1).2; dsimp [f₀]; linarith⟩, hf_mem, hhell, hnorm⟩

/-- Errata counterexample 2 for `\label{lemma:hellingerFromBelowBvm}`: for every `n ≥ 1`, there
exist smooth `f₀, f ∈ specTruncSet (1 / 2) 4` with `f ≠ f₀` such that
`whittleSemiHellingerSq X (θ₀, f₀) (θ₀, f) = 0 < ‖f - f₀‖ ^ 3`, demonstrating that the `O(1 / n)`
discretization remainder on the lower-bound side must be subtracted (`- C₃ / n`), not added. -/
theorem exists_specTruncSet_whittleSemiHellingerSq_zero_lt_cube {n r : ℕ} [NeZero n]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r)) :
    ∃ (f₀ f : SpecFun),
      f₀ ∈ specTruncSet (1 / 2) 4 ∧
      f ∈ specTruncSet (1 / 2) 4 ∧
      whittleSemiHellingerSq X (θ₀, f₀) (θ₀, f) = 0 ∧
      0 < ‖f - f₀‖ ^ 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set a : ℝ := (2 * ((n : ℝ) + 2))⁻¹
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 1 / 4 := by
    dsimp only [a]; rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]; linarith
  let f₀ : SpecFun := ContinuousMap.const SpecDom (1 : ℝ)
  let g : ℝ → ℝ := fun x ↦ 1 + a * (1 - Real.cos ((n : ℝ) * x))
  let g' : ℝ → ℝ := fun x ↦ a * (n : ℝ) * Real.sin ((n : ℝ) * x)
  let f : SpecFun := ⟨fun ω ↦ g (ω : ℝ), by fun_prop⟩
  let f' : SpecFun := ⟨fun ω ↦ g' (ω : ℝ), by fun_prop⟩
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos ((n : ℝ) * t))
        (-Real.sin ((n : ℝ) * x) * (n : ℝ)) x :=
      (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x h1
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos ((n : ℝ) * t))
        (0 - (-Real.sin ((n : ℝ) * x) * (n : ℝ))) x := (hasDerivAt_const x (1 : ℝ)).sub h2
    have h4 := (hasDerivAt_const x (1 : ℝ)).add (h3.const_mul a)
    convert h4 using 1; dsimp only [g']; ring
  have hf_c1 : IsSpecC1 f := by
    rw [isSpecC1_iff]
    refine ⟨f', fun ω ↦ ?_⟩
    have hcongr : Set.EqOn (Set.IccExtend Real.pi_pos.le f) g (Set.Icc (0 : ℝ) Real.pi) :=
      fun x hx ↦ by rw [Set.IccExtend_of_mem Real.pi_pos.le f hx]; rfl
    exact (hg_deriv (ω : ℝ)).hasDerivWithinAt.congr hcongr (hcongr ω.2)
  have hf₀_mem : f₀ ∈ specTruncSet (1 / 2) 4 := by
    rw [mem_specTruncSet_iff]
    refine ⟨?_, fun _ ↦ by norm_num [f₀], ?_⟩
    · rw [isSpecC1_iff]; refine ⟨0, fun ω ↦ ?_⟩
      have hconst : Set.IccExtend Real.pi_pos.le f₀ = fun _ : ℝ ↦ (1 : ℝ) := by
        ext x; simp [Set.IccExtend, f₀]
      rw [hconst]; simpa using hasDerivWithinAt_const (ω : ℝ) (Set.Icc (0 : ℝ) Real.pi) (1 : ℝ)
    · rw [specLipNorm_apply]
      have hfnorm : ‖f₀‖ ≤ 1 :=
        (ContinuousMap.norm_le f₀ zero_le_one).mpr fun _ ↦ by norm_num [f₀]
      have hslope : specLipSlope f₀ ≤ 0 := by
        rw [specLipSlope_def]
        refine csSup_le ⟨0, zeroSpecDom, piSpecDom, ?_, ?_⟩ ?_
        · intro h; have := congrArg Subtype.val h; simp at this; exact Real.pi_pos.ne' this.symm
        · simp [specDiffQuot_apply, f₀]
        · rintro q ⟨ω₁, ω₂, _, rfl⟩; simp [specDiffQuot_apply, f₀]
      linarith
  have hf_mem : f ∈ specTruncSet (1 / 2) 4 := by
    rw [mem_specTruncSet_iff]
    refine ⟨hf_c1, fun ω ↦ ?_, ?_⟩
    · have hc := Real.cos_le_one ((n : ℝ) * (ω : ℝ))
      dsimp only [f, g, ContinuousMap.coe_mk]; nlinarith
    · rw [specLipNorm_apply]
      have hnorm_le : ‖f‖ ≤ 2 := (ContinuousMap.norm_le f zero_le_two).mpr fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp only [f, g, ContinuousMap.coe_mk]
        have h1 := Real.neg_one_le_cos ((n : ℝ) * (ω : ℝ))
        have h2 := Real.cos_le_one ((n : ℝ) * (ω : ℝ))
        exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have hslope_le : specLipSlope f ≤ 1 := by
        rw [specLipSlope_def]
        refine csSup_le ⟨specDiffQuot f zeroSpecDom piSpecDom, zeroSpecDom, piSpecDom, ?_, rfl⟩ ?_
        · intro h; have := congrArg Subtype.val h; simp at this; exact Real.pi_pos.ne' this.symm
        · rintro q ⟨ω₁, ω₂, hne, rfl⟩
          rw [specDiffQuot_apply]
          have hmv : ‖g (ω₁ : ℝ) - g (ω₂ : ℝ)‖ ≤ 1 * ‖(ω₁ : ℝ) - (ω₂ : ℝ)‖ := by
            refine (convex_Icc (0 : ℝ) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) (fun x _ ↦ ?_) ω₂.2 ω₁.2
            rw [Real.norm_eq_abs]; dsimp only [g']
            rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hn_pos]
            have hsin : |Real.sin ((n : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
            have han : a * (n : ℝ) ≤ 1 := by
              dsimp only [a]; rw [inv_mul_le_iff₀ (by positivity)]; linarith
            nlinarith [abs_nonneg (Real.sin ((n : ℝ) * x))]
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
          have hpos : 0 < |(ω₁ : ℝ) - (ω₂ : ℝ)| :=
            abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
          exact (div_le_iff₀ hpos).mpr hmv
      linarith
  have hf_grid : ∀ k : Fin n, f (whittleFreq n k) = 1 := by
    intro k
    dsimp only [f, g, ContinuousMap.coe_mk]
    rw [coe_whittleFreq]
    have hmul : (n : ℝ) * (2 * Real.pi * (whittleFreqIdx n k : ℝ) / (n : ℝ)) =
        (whittleFreqIdx n k : ℝ) * (2 * Real.pi) := by
      have := hn_pos.ne'; field_simp
    rw [hmul, Real.cos_nat_mul_two_pi]; ring
  have hhell : whittleSemiHellingerSq X (θ₀, f₀) (θ₀, f) = 0 := by
    rw [whittleSemiHellingerSq_def]
    have hsum0 : ∀ j : Fin n, ProbabilityTheory.densityHellingerSq volume
        (whittleCoordPDFReal X θ₀ f₀ j) (whittleCoordPDFReal X θ₀ f j) = 0 := fun j ↦ by
      rw [whittleCoordPDFReal_def, whittleCoordPDFReal_def, hf_grid j]
      simp [f₀]
    simp [hsum0]
  have hnorm_pos : 0 < ‖f - f₀‖ := by
    set x₀ : ℝ := Real.pi / (n : ℝ)
    have hx₀_mem : x₀ ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by positivity, ?_⟩
      dsimp only [x₀]; rw [div_le_iff₀ hn_pos]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
      nlinarith [Real.pi_pos]
    have hval : (f - f₀) ⟨x₀, hx₀_mem⟩ = 2 * a := by
      simp only [ContinuousMap.coe_sub, Pi.sub_apply, f, f₀, g, ContinuousMap.coe_mk,
        ContinuousMap.const_apply]
      have hmx : (n : ℝ) * x₀ = Real.pi := by
        dsimp only [x₀]; exact mul_div_cancel₀ Real.pi hn_pos.ne'
      rw [hmx, Real.cos_pi]; ring
    have hle := ContinuousMap.norm_coe_le_norm (f - f₀) ⟨x₀, hx₀_mem⟩
    rw [hval, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
    linarith
  exact ⟨f₀, f, hf₀_mem, hf_mem, hhell, pow_pos hnorm_pos 3⟩

end WhittleHellingerLowerBound

end Papers.arxiv_2409_16207
