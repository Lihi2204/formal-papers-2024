module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.PrawitzSmoothing
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Auxiliary Analytic, Cantelli, and Two-Sided Prawitz Smoothing Bounds

This auxiliary module provides the analytic inequalities, Cantelli tail bound, and two-sided
Prawitz characteristic-function smoothing inequality used in `Papers.«arxiv-2401.15677».BerryEsseen`
to establish the i.i.d. Berry–Esseen theorem with universal constant `1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2401.15677».BerryEsseenAux.one_sub_sq_div_two_le_cos`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.cos_le_one_sub_sq_div_two_add_abs_cube_div_ten`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.exp_neg_le_one_sub_add_sq_div_two`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.exp_neg_le_inv_taylor6`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.intervalIntegral_sq_mul_exp_neg_le`:
  elementary trigonometric, exponential, and Gaussian-moment bounds.
* `Papers.«arxiv-2401.15677».BerryEsseenAux.berryEsseen_large_L`:
  Cantelli-based Kolmogorov distance bound `11 / 20` for standardized distributions.
* `Papers.«arxiv-2401.15677».BerryEsseenAux.prawitzComplexKernel`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.prawitzImDiff`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.mul_norm_prawitzComplexKernel_le_one_third`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.prawitzImDiff_norm_le`,
  `Papers.«arxiv-2401.15677».BerryEsseenAux.prawitz_two_sided_smoothing`:
  complex Prawitz smoothing kernel, quantitative kernel bounds, and two-sided smoothing inequality
  for general finite-first-moment real probability measures.

## Source correspondence

Supporting analytic infrastructure for Section 6 (`Second-order_asymptotics.tex`, Eq. (19),
unnumbered Berry–Esseen theorem) of `arXiv:2401.15677v1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate NNReal Topology

namespace Papers.arxiv_2401_15677.BerryEsseenAux

/-! ### 1. Elementary Analytic and Trigonometric Bounds -/

private lemma nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ y : ℝ, HasDerivAt g (g' y) y) (hnn : ∀ y : ℝ, 0 ≤ y → 0 ≤ g' y)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp [hg0])
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hd y).hasDerivWithinAt) (fun y hy ↦ hnn y hy.1) ⟨hx, le_rfl⟩

/-- Elementary global quadratic lower bound `1 - u ^ 2 / 2 ≤ cos u`. -/
theorem one_sub_sq_div_two_le_cos (u : ℝ) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq] using this (-u) (by linarith)
  have hsin (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x - Real.sin x :=
    nonneg_of_deriv_nonneg (g := fun z ↦ z - Real.sin z) (g' := fun z ↦ 1 - Real.cos z)
      (by simp) (fun y ↦ (hasDerivAt_id y).sub (Real.hasDerivAt_sin y))
      (fun y _ ↦ by linarith [Real.cos_le_one y]) hx
  linarith [nonneg_of_deriv_nonneg (g := fun z ↦ Real.cos z - (1 - z ^ 2 / 2))
    (g' := fun z ↦ z - Real.sin z) (by simp)
    (fun y ↦ ((Real.hasDerivAt_cos y).sub
      ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2))).congr_deriv (by ring))
    hsin hu]

private lemma cos_le_one_sub_sq_div_two_add_pow_four_div_24 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq, (by decide : Even 4).neg_pow] using this (-u) (by linarith)
  have h1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.cos x - (1 - x ^ 2 / 2) := by
    linarith [one_sub_sq_div_two_le_cos x]
  have h2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sin x - x + x ^ 3 / 6 :=
    nonneg_of_deriv_nonneg (g := fun z ↦ Real.sin z - z + z ^ 3 / 6)
      (g' := fun z ↦ Real.cos z - (1 - z ^ 2 / 2)) (by simp)
      (fun y ↦ (((Real.hasDerivAt_sin y).sub (hasDerivAt_id y)).add
        ((hasDerivAt_pow 3 y).div_const 6)).congr_deriv (by ring))
      h1 hx
  linarith [nonneg_of_deriv_nonneg (g := fun z ↦ 1 - z ^ 2 / 2 + z ^ 4 / 24 - Real.cos z)
    (g' := fun z ↦ Real.sin z - z + z ^ 3 / 6) (by simp)
    (fun y ↦ ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (Real.hasDerivAt_cos y)).congr_deriv (by ring))
    h2 hu]

/-- Sharp global cubic cosine upper bound `cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 10`. -/
theorem cos_le_one_sub_sq_div_two_add_abs_cube_div_ten (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 10 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa only [Real.cos_neg, neg_sq, abs_neg] using this (-u) (by linarith)
  rw [abs_of_nonneg hu]
  rcases le_or_gt u (12 / 5 : ℝ) with hle | hgt
  · have h4 := cos_le_one_sub_sq_div_two_add_pow_four_div_24 u
    have hcmp : u ^ 4 / 24 ≤ u ^ 3 / 10 := by
      have h1 : 0 ≤ u ^ 3 := pow_nonneg hu 3
      have h2 : u / 24 ≤ 1 / 10 := by linarith
      nlinarith
    linarith
  · have hcos_neg : Real.cos u ≤ -1 + (u - Real.pi) ^ 2 / 2 := by
      have h1 := one_sub_sq_div_two_le_cos (u - Real.pi)
      rw [Real.cos_sub_pi] at h1
      linarith
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    set s : ℝ := u - 4
    have hs : -(8 / 5 : ℝ) ≤ s := by dsimp [s]; linarith
    have hpoly : 0 ≤ u ^ 3 / 10 - u ^ 2 + (3.1415 : ℝ) * u + (2 - (3.1416 : ℝ) ^ 2 / 2) := by
      have hu_eq : u = s + 4 := by dsimp [s]; ring
      rw [hu_eq]
      have hs3 : (1 / 25 : ℝ) * s ^ 2 ≤ s ^ 3 / 10 + s ^ 2 / 5 := by nlinarith [sq_nonneg s]
      have hquad : 0 ≤ (1 / 25 : ℝ) * s ^ 2 - (585 / 10000 : ℝ) * s + (31175 / 1000000 : ℝ) := by
        nlinarith [sq_nonneg (s - 585 / 800)]
      nlinarith
    have hpi_sq : Real.pi ^ 2 ≤ (3.1416 : ℝ) ^ 2 := by nlinarith [Real.pi_pos]
    nlinarith

/-- Quadratic upper bound `exp (-y) ≤ 1 - y + y ^ 2 / 2` for `y ≥ 0`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h := nonneg_of_deriv_nonneg (g := fun z ↦ 1 - z + z ^ 2 / 2 - Real.exp (-z))
    (g' := fun z ↦ -1 + z + Real.exp (-z)) (by simp)
    (fun z ↦ ((((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).add
      ((hasDerivAt_pow 2 z).div_const 2)).sub ((hasDerivAt_id z).neg.exp)).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring))
    (fun z _ ↦ by linarith [Real.add_one_le_exp (-z)]) hy
  linarith

/-- Six-term reciprocal Taylor upper bound for `exp (-x)` at `x ≥ 0`. -/
theorem exp_neg_le_inv_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120)⁻¹ := by
  have hsum := Real.sum_le_exp_of_nonneg hx 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial, Nat.cast_one, Nat.cast_mul, div_one] at hsum
  have hsum' : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
    norm_num at hsum; linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by positivity
  rw [Real.exp_neg]
  exact inv_anti₀ hpos hsum'

private lemma sin_sub_mul_cos_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi) :
    0 ≤ Real.sin y - y * Real.cos y := by
  have hd (t : ℝ) : HasDerivAt (fun z ↦ Real.sin z - z * Real.cos z) (t * Real.sin t) t :=
    ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
      (by simp only [id_eq]; ring)
  exact image_le_of_deriv_right_le_deriv_boundary
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg ht.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2.le))
    ⟨hy0, hy1⟩

private lemma sin_sub_mul_cos_le_cube_div_three {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi) :
    Real.sin y - y * Real.cos y ≤ y ^ 3 / 3 := by
  have hd (t : ℝ) : HasDerivAt (fun z ↦ z ^ 3 / 3 - (Real.sin z - z * Real.cos z))
      (t * (t - Real.sin t)) t :=
    (((hasDerivAt_pow 3 t).div_const 3).sub
      ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)))).congr_deriv
      (by simp only [id_eq]; ring)
  have h := image_le_of_deriv_right_le_deriv_boundary
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg ht.1 (by linarith [Real.sin_le ht.1]))
    ⟨hy0, hy1⟩
  linarith

private lemma mul_cos_le_one_sub_sq_div_three_mul_sin {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi) :
    y * Real.cos y ≤ (1 - y ^ 2 / 3) * Real.sin y := by
  have hd (t : ℝ) : HasDerivAt (fun z ↦ (1 - z ^ 2 / 3) * Real.sin z - z * Real.cos z)
      ((t / 3) * (Real.sin t - t * Real.cos t)) t := by
    have h1 : HasDerivAt (fun z ↦ 1 - z ^ 2 / 3) (-(2 * t / 3)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 3)).congr_deriv (by ring)
    exact ((h1.mul (Real.hasDerivAt_sin t)).sub
      ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv (by simp only [id_eq]; ring)
  have h := image_le_of_deriv_right_le_deriv_boundary
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_const _ (0 : ℝ)).hasDerivWithinAt) (by simp)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg (by linarith [ht.1]) (sin_sub_mul_cos_nonneg ht.1 ht.2.le))
    ⟨hy0, hy1⟩
  linarith

/-- Second-moment Gaussian integral bound on `[0, T]`:
`∫ t in 0..T, t ^ 2 * exp (-α * t ^ 2) ≤ √π / (4 * α * √α)`. -/
theorem intervalIntegral_sq_mul_exp_neg_le {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-α * t ^ 2)) ≤ √Real.pi / (4 * α * √α) := by
  let F : ℝ → ℝ := fun t ↦ -(t / (2 * α)) * Real.exp (-α * t ^ 2)
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) T) :
      HasDerivAt F ((t ^ 2 - 1 / (2 * α)) * Real.exp (-α * t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s / (2 * α))) (-(1 / (2 * α))) t :=
      ((hasDerivAt_id t).div_const (2 * α)).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s ^ 2))
        (Real.exp (-α * t ^ 2) * (-α * (2 * t))) t := by
      convert (((hasDerivAt_pow 2 t).const_mul (-α)).exp) using 2; ring
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hα.ne']; ring
  have hftc : (∫ t in (0 : ℝ)..T, (t ^ 2 - 1 / (2 * α)) * Real.exp (-α * t ^ 2)) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 T)
  have hsplit : (∫ t in (0 : ℝ)..T, t ^ 2 * Real.exp (-α * t ^ 2)) =
      (∫ t in (0 : ℝ)..T, (t ^ 2 - 1 / (2 * α)) * Real.exp (-α * t ^ 2)) +
        (1 / (2 * α)) * (∫ t in (0 : ℝ)..T, Real.exp (-α * t ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 T)
        ((by fun_prop : Continuous _).intervalIntegrable 0 T)]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have htail : (∫ t in (0 : ℝ)..T, Real.exp (-α * t ^ 2)) ≤ √(Real.pi / α) / 2 := by
    rw [intervalIntegral.integral_of_le hT, ← integral_gaussian_Ioi α]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq hα).integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall fun _ ht ↦ ht.1)
  have hFT : F T ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hF0 : F 0 = 0 := by simp [F]
  rw [hsplit, hftc, hF0, sub_zero]
  have hsqrt_div : √(Real.pi / α) = √Real.pi / √α := Real.sqrt_div Real.pi_pos.le α
  calc F T + (1 / (2 * α)) * (∫ t in (0 : ℝ)..T, Real.exp (-α * t ^ 2))
      ≤ 0 + (1 / (2 * α)) * (√(Real.pi / α) / 2) :=
        add_le_add hFT (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = √Real.pi / (4 * α * √α) := by rw [zero_add, hsqrt_div]; ring

/-! ### 2. Cantelli's Inequality for Large Lyapunov Ratios -/

private lemma cantelli_measureReal_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ) (hmean : ∫ y : ℝ, y ∂μ = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) {a : ℝ} (ha : 0 < a) :
    μ.real (Set.Ici a) ≤ (1 + a ^ 2)⁻¹ := by
  have h1 : Integrable (fun y : ℝ ↦ y) μ := by
    refine ((integrable_const (1 : ℝ)).add hsq).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  let g : ℝ → ℝ := fun y ↦ (y + a⁻¹) ^ 2
  have hg_int : Integrable g μ := by
    have heq : g = fun y ↦ (y ^ 2 + (2 * a⁻¹) * y) + (a⁻¹) ^ 2 := by ext y; dsimp [g]; ring
    rw [heq]
    exact (hsq.fun_add (h1.const_mul _)).fun_add (integrable_const _)
  have hg_val : ∫ y : ℝ, g y ∂μ = 1 + (a⁻¹) ^ 2 := by
    have heq : g = fun y ↦ (y ^ 2 + (2 * a⁻¹) * y) + (a⁻¹) ^ 2 := by ext y; dsimp [g]; ring
    rw [heq, integral_add (hsq.fun_add (h1.const_mul _)) (integrable_const _),
      integral_add hsq (h1.const_mul _), integral_const_mul, integral_const,
      probReal_univ, one_smul, hvar, hmean]; ring
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun y ↦ sq_nonneg (y + a⁻¹))
    hg_int ((a + a⁻¹) ^ 2)
  have hsub : Set.Ici a ⊆ {y : ℝ | (a + a⁻¹) ^ 2 ≤ g y} := fun y hy ↦ by
    have hy0 : 0 ≤ a + a⁻¹ := by positivity
    exact pow_le_pow_left₀ hy0 (by linarith [Set.mem_Ici.mp hy]) 2
  have hmul : (a + a⁻¹) ^ 2 * μ.real (Set.Ici a) ≤ 1 + (a⁻¹) ^ 2 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)).trans
      (hmarkov.trans_eq hg_val)
  have hpos : 0 < (a + a⁻¹) ^ 2 := by positivity
  have hrat : (1 + (a⁻¹) ^ 2) / (a + a⁻¹) ^ 2 = (1 + a ^ 2)⁻¹ := by
    have h1a : 1 + a ^ 2 ≠ 0 := by positivity
    have hsum : a + a⁻¹ ≠ 0 := by positivity
    field_simp [ha.ne', h1a, hsum]; ring
  rw [← hrat, le_div_iff₀' hpos]
  exact hmul

private lemma berryEsseen_large_L_aux {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ) (hmean : ∫ y : ℝ, y ∂μ = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) {x : ℝ} (hx : 0 ≤ x) :
    μ.real (Set.Iic x) - cdf (gaussianReal 0 1) x ≤ 11 / 20 ∧
      cdf (gaussianReal 0 1) x - μ.real (Set.Iio x) ≤ 11 / 20 := by
  have hΦ0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have h := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
    simp only [neg_zero] at h; linarith
  have hΦ_ge : 1 / 2 ≤ cdf (gaussianReal 0 1) x := hΦ0 ▸ (cdf (gaussianReal 0 1)).mono hx
  have hupper : μ.real (Set.Iic x) - cdf (gaussianReal 0 1) x ≤ 11 / 20 := by
    have hle1 : μ.real (Set.Iic x) ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    linarith
  refine ⟨hupper, ?_⟩
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · linarith [measureReal_nonneg (μ := μ) (s := Set.Iio (0 : ℝ))]
  · have hcompl : Set.Iio x = (Set.Ici x)ᶜ := by ext y; simp
    have hμ_ge : x ^ 2 / (1 + x ^ 2) ≤ μ.real (Set.Iio x) := by
      rw [hcompl, probReal_compl_eq_one_sub measurableSet_Ici]
      have hc := cantelli_measureReal_Ici hsq hmean hvar hx_pos
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have heq : 1 - (1 + x ^ 2)⁻¹ = x ^ 2 / (1 + x ^ 2) := by field_simp [hpos.ne']; ring
      linarith
    rcases le_or_gt 1 x with hx1 | hx1
    · have hΦ1 : cdf (gaussianReal 0 1) x ≤ 1 := cdf_le_one _ _
      have hhalf : (1 / 2 : ℝ) ≤ x ^ 2 / (1 + x ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      linarith
    · have hΦ_le : cdf (gaussianReal 0 1) x ≤ 1 / 2 + (2 / 5 : ℝ) * x := by
        have hd : ∀ t : ℝ, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
          fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
        have hbound : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤ 2 / 5 := fun t ↦ by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one t]
          have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
          have hsqrt : (5 / 2 : ℝ) ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by linarith)
          have hinv : (√(2 * Real.pi))⁻¹ ≤ 2 / 5 := by
            have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2) hsqrt; linarith
          have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
          nlinarith [Real.exp_pos (-(t ^ 2 / 2))]
        exact image_le_of_deriv_right_le_deriv_boundary
          (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hd t).hasDerivWithinAt) (by simp [hΦ0])
          (fun t _ ↦ (by fun_prop : Continuous fun s : ℝ ↦ 1 / 2 + (2 / 5 : ℝ) * s).continuousAt
            |>.continuousWithinAt)
          (fun t _ ↦ (((hasDerivAt_const t (1 / 2 : ℝ)).add
            ((hasDerivAt_id t).const_mul (2 / 5 : ℝ))).congr_deriv (by ring)).hasDerivWithinAt)
          (fun t _ ↦ hbound t) ⟨hx, le_rfl⟩
      have hpos : 0 < 1 + x ^ 2 := by positivity
      have hpoly : (1 / 2 + (2 / 5 : ℝ) * x) - x ^ 2 / (1 + x ^ 2) ≤ 11 / 20 := by
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
        rcases le_or_gt x (1 / 2 : ℝ) with hx_half | hx_half
        · have hcube : x ^ 3 ≤ (1 / 2 : ℝ) * x ^ 2 := by nlinarith [sq_nonneg x]
          nlinarith [sq_nonneg (x - 4 / 17)]
        · have hcube : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
          nlinarith [sq_nonneg (x - 1 / 2)]
      linarith

/-- For any mean-zero, unit-variance real probability measure `μ`, both the closed and open CDF
deviations from `gaussianReal 0 1` are uniformly bounded by `11 / 20`. -/
theorem berryEsseen_large_L {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) μ) (hmean : ∫ y : ℝ, y ∂μ = 0)
    (hvar : ∫ y : ℝ, y ^ 2 ∂μ = 1) (x : ℝ) :
    |μ.real (Set.Iic x) - cdf (gaussianReal 0 1) x| ≤ 11 / 20 ∧
      |μ.real (Set.Iio x) - cdf (gaussianReal 0 1) x| ≤ 11 / 20 := by
  have hfrom_pair : ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν],
      Integrable (fun y : ℝ ↦ y ^ 2) ν → (∫ y : ℝ, y ∂ν = 0) → (∫ y : ℝ, y ^ 2 ∂ν = 1) →
      ∀ {z : ℝ}, 0 ≤ z →
        |ν.real (Set.Iic z) - cdf (gaussianReal 0 1) z| ≤ 11 / 20 ∧
          |ν.real (Set.Iio z) - cdf (gaussianReal 0 1) z| ≤ 11 / 20 := by
    intro ν _ hsqν hmeanν hvarν z hz
    obtain ⟨h1, h2⟩ := berryEsseen_large_L_aux hsqν hmeanν hvarν hz
    have hmono : ν.real (Set.Iio z) ≤ ν.real (Set.Iic z) :=
      measureReal_mono Set.Iio_subset_Iic_self
    exact ⟨abs_le.mpr ⟨by linarith, h1⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rcases le_or_gt 0 x with hx | hx
  · exact hfrom_pair hsq hmean hvar hx
  · let ν : Measure ℝ := μ.map Neg.neg
    have : IsProbabilityMeasure ν := ⟨by
      dsimp only [ν]; rw [Measure.map_apply measurable_neg MeasurableSet.univ]; simp⟩
    have hsqν : Integrable (fun y : ℝ ↦ y ^ 2) ν := by
      dsimp only [ν]
      rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
      exact hsq.congr (ae_of_all _ fun y ↦ by simp)
    have hmeanν : ∫ y : ℝ, y ∂ν = 0 := by
      dsimp only [ν]
      rw [integral_map measurable_neg.aemeasurable
        (f := fun y : ℝ ↦ y) measurable_id.aestronglyMeasurable]
      rw [integral_neg, hmean, neg_zero]
    have hvarν : ∫ y : ℝ, y ^ 2 ∂ν = 1 := by
      dsimp only [ν]
      rw [integral_map measurable_neg.aemeasurable (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
      simpa using hvar
    obtain ⟨h1, h2⟩ := hfrom_pair hsqν hmeanν hvarν (by linarith : 0 ≤ -x)
    have hΦ : cdf (gaussianReal 0 1) x = 1 - cdf (gaussianReal 0 1) (-x) := by
      have h := TauCeti.Probability.cdf_gaussianReal_zero_one_neg (-x)
      rw [neg_neg] at h; exact h
    have hIic_eq : μ.real (Set.Iic x) = 1 - ν.real (Set.Iio (-x)) := by
      have hpre : Neg.neg ⁻¹' Set.Iio (-x) = (Set.Iic x)ᶜ := by ext y; simp
      dsimp only [ν]
      simp_rw [measureReal_def]
      rw [Measure.map_apply measurable_neg measurableSet_Iio, hpre,
        ← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iic]
      ring
    have hIio_eq : μ.real (Set.Iio x) = 1 - ν.real (Set.Iic (-x)) := by
      have hpre : Neg.neg ⁻¹' Set.Iic (-x) = (Set.Iio x)ᶜ := by ext y; simp
      dsimp only [ν]
      simp_rw [measureReal_def]
      rw [Measure.map_apply measurable_neg measurableSet_Iic, hpre,
        ← measureReal_def, ← measureReal_def, probReal_compl_eq_one_sub measurableSet_Iio]
      ring
    rw [hIic_eq, hIio_eq, hΦ]
    constructor
    · rw [show (1 - ν.real (Set.Iio (-x))) - (1 - cdf (gaussianReal 0 1) (-x)) =
          -(ν.real (Set.Iio (-x)) - cdf (gaussianReal 0 1) (-x)) by ring, abs_neg]
      exact h2
    · rw [show (1 - ν.real (Set.Iic (-x))) - (1 - cdf (gaussianReal 0 1) (-x)) =
          -(ν.real (Set.Iic (-x)) - cdf (gaussianReal 0 1) (-x)) by ring, abs_neg]
      exact h1

/-! ### 3. Prawitz Complex Kernel, Bounds, and Two-Sided Smoothing -/

/-- Imaginary part `(1 - u) * cot (π * u) + 1 / π` of the complex Prawitz kernel. -/
noncomputable def prawitzIm (u : ℝ) : ℝ :=
  (1 - u) * Real.cos (Real.pi * u) / Real.sin (Real.pi * u) + 1 / Real.pi

/-- Complex Prawitz kernel `(1 - u) + I * ((1 - u) * cot (π * u) + 1 / π)` on `(0, 1)`. -/
noncomputable def prawitzComplexKernel (u : ℝ) : ℂ :=
  ⟨1 - u, prawitzIm u⟩

/-- Regularized imaginary part `prawitzIm u - 1 / (π * u)` of the complex Prawitz kernel. -/
noncomputable def prawitzImDiff (u : ℝ) : ℝ :=
  prawitzIm u - 1 / (Real.pi * u)

/-- Measurability of the complex Prawitz kernel `prawitzComplexKernel`. -/
theorem measurable_prawitzComplexKernel : Measurable prawitzComplexKernel := by
  have hIm : Measurable prawitzIm := by unfold prawitzIm; fun_prop
  have h : prawitzComplexKernel = fun u : ℝ ↦
      ((1 - u : ℝ) : ℂ) + (prawitzIm u : ℂ) * Complex.I := by
    funext u; apply Complex.ext <;> simp [prawitzComplexKernel]
  rw [h]
  exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).add
    ((Complex.continuous_ofReal.measurable.comp hIm).mul measurable_const)

/-- Measurability of the regularized imaginary part `prawitzImDiff`. -/
theorem measurable_prawitzImDiff : Measurable prawitzImDiff := by
  unfold prawitzImDiff prawitzIm; fun_prop

private lemma beurlingKernelIntegrand_eq_re {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (z : ℝ) :
    ProbabilityTheory.beurlingKernelIntegrand u z =
      (prawitzComplexKernel u * Complex.exp (Complex.I * ((z * u : ℝ) : ℂ))).re := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])
  rw [ProbabilityTheory.beurlingKernelIntegrand_of_mem_Ioo hu, Real.sin_sub,
    show Complex.I * ((z * u : ℝ) : ℂ) = ((z * u : ℝ) : ℂ) * Complex.I by ring,
    Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  change (1 - u) * (Real.sin (Real.pi * u) * Real.cos (z * u) -
      Real.cos (Real.pi * u) * Real.sin (z * u)) / Real.sin (Real.pi * u) -
      Real.sin (z * u) / Real.pi =
    (1 - u) * Real.cos (z * u) - prawitzIm u * Real.sin (z * u)
  dsimp only [prawitzIm]
  rw [mul_sub, sub_div,
    show (1 - u) * (Real.sin (Real.pi * u) * Real.cos (z * u)) / Real.sin (Real.pi * u) =
      (1 - u) * Real.cos (z * u) by
      rw [mul_comm (Real.sin (Real.pi * u)), ← mul_assoc, mul_div_cancel_right₀ _ hsin_pos.ne']]
  ring

private lemma abs_beurlingKernelIntegrand_le (u z : ℝ) :
    |ProbabilityTheory.beurlingKernelIntegrand u z| ≤ 3 + |z| := by
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · have hsin_pos : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])
    rw [ProbabilityTheory.beurlingKernelIntegrand_of_mem_Ioo hu, Real.sin_sub, mul_sub, sub_div,
      show (1 - u) * (Real.sin (Real.pi * u) * Real.cos (z * u)) / Real.sin (Real.pi * u) =
        (1 - u) * Real.cos (z * u) by
        rw [mul_comm (Real.sin (Real.pi * u)), ← mul_assoc, mul_div_cancel_right₀ _ hsin_pos.ne']]
    have h1 : |(1 - u) * Real.cos (z * u)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith [hu.2])]
      exact (mul_le_of_le_one_right (by linarith [hu.2]) (Real.abs_cos_le_one _)).trans
        (by linarith [hu.1])
    have h3 : |Real.sin (z * u) / Real.pi| ≤ 1 := by
      rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact (Real.abs_sin_le_one _).trans (by linarith [Real.pi_gt_three])
    have h2 : |(1 - u) * (Real.cos (Real.pi * u) * Real.sin (z * u)) / Real.sin (Real.pi * u)| ≤
        1 + |z| := by
      rw [abs_div, abs_of_pos hsin_pos, abs_mul, abs_mul, abs_of_nonneg (by linarith [hu.2]),
        div_le_iff₀ hsin_pos]
      rcases le_or_gt u (1 / 2 : ℝ) with hu_half | hu_half
      · have hsin_ge : 2 * u ≤ Real.sin (Real.pi * u) := by
          have hm := Real.mul_le_sin (x := Real.pi * u) (mul_nonneg Real.pi_pos.le hu.1.le)
            (by nlinarith [Real.pi_pos, hu_half])
          rwa [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp [Real.pi_pos.ne']] at hm
        have hsin_zu : |Real.sin (z * u)| ≤ |z| * u :=
          Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos hu.1])
        have hprod : (1 - u) * (|Real.cos (Real.pi * u)| * |Real.sin (z * u)|) ≤ |z| * u := by
          have hcs : |Real.cos (Real.pi * u)| * |Real.sin (z * u)| ≤ |z| * u :=
            (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hsin_zu
          exact (mul_le_mul_of_nonneg_left hcs (by linarith [hu.2])).trans
            (mul_le_of_le_one_left (mul_nonneg (abs_nonneg z) hu.1.le) (by linarith [hu.1]))
        nlinarith [hu.1, abs_nonneg z]
      · have hsin_ge : 2 * (1 - u) ≤ Real.sin (Real.pi * u) := by
          have hsym : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
            rw [mul_sub, mul_one, Real.sin_pi_sub]
          rw [hsym]
          have hm := Real.mul_le_sin (x := Real.pi * (1 - u))
            (mul_nonneg Real.pi_pos.le (by linarith [hu.2]))
            (by nlinarith [Real.pi_pos, hu_half])
          rwa [show 2 / Real.pi * (Real.pi * (1 - u)) = 2 * (1 - u) by
            field_simp [Real.pi_pos.ne']] at hm
        have hprod : (1 - u) * (|Real.cos (Real.pi * u)| * |Real.sin (z * u)|) ≤ 1 - u := by
          have hcs : |Real.cos (Real.pi * u)| * |Real.sin (z * u)| ≤ 1 := by
            calc |Real.cos (Real.pi * u)| * |Real.sin (z * u)|
                ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
                  (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_of_le_one_right (by linarith [hu.2]) hcs
        nlinarith [hu.2, abs_nonneg z]
    have t1 := abs_sub ((1 - u) * Real.cos (z * u) -
      (1 - u) * (Real.cos (Real.pi * u) * Real.sin (z * u)) / Real.sin (Real.pi * u))
      (Real.sin (z * u) / Real.pi)
    have t2 := abs_sub ((1 - u) * Real.cos (z * u))
      ((1 - u) * (Real.cos (Real.pi * u) * Real.sin (z * u)) / Real.sin (Real.pi * u))
    linarith
  · rw [ProbabilityTheory.beurlingKernelIntegrand_of_notMem_Ioo hu, abs_zero]
    positivity

/-- Uniform kernel modulus bound `u * ‖prawitzComplexKernel u‖ ≤ 1 / 3` on `(0, 1)`. -/
theorem mul_norm_prawitzComplexKernel_le_one_third {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u * ‖prawitzComplexKernel u‖ ≤ 1 / 3 := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])
  have him_nn : 0 ≤ prawitzIm u := by
    dsimp only [prawitzIm]
    rcases le_or_gt u (1 / 2 : ℝ) with hu_half | hu_half
    · have hcos_nn : 0 ≤ Real.cos (Real.pi * u) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos]⟩
      have h1 : 0 ≤ (1 - u) * Real.cos (Real.pi * u) / Real.sin (Real.pi * u) :=
        div_nonneg (mul_nonneg (by linarith [hu.2]) hcos_nn) hsin_pos.le
      positivity
    · let w : ℝ := Real.pi * (1 - u)
      have hw0 : 0 ≤ w := mul_nonneg Real.pi_pos.le (by linarith [hu.2])
      have hw_pi : w ≤ Real.pi := by dsimp [w]; nlinarith [Real.pi_pos, hu.1]
      have hsin_w : Real.sin (Real.pi * u) = Real.sin w := by
        dsimp [w]; rw [mul_sub, mul_one, Real.sin_pi_sub]
      have hcos_w : Real.cos (Real.pi * u) = -Real.cos w := by
        dsimp [w]; rw [mul_sub, mul_one, Real.cos_pi_sub, neg_neg]
      have hsin_w_pos : 0 < Real.sin w := hsin_w ▸ hsin_pos
      have hsc : w * Real.cos w ≤ Real.sin w := by
        linarith [sin_sub_mul_cos_nonneg hw0 hw_pi]
      rw [hsin_w, hcos_w, show (1 - u) * -Real.cos w / Real.sin w + 1 / Real.pi =
          (Real.sin w - w * Real.cos w) / (Real.pi * Real.sin w) by
        field_simp [Real.pi_pos.ne', hsin_w_pos.ne']; dsimp [w]; ring]
      exact div_nonneg (by linarith) (mul_nonneg Real.pi_pos.le hsin_w_pos.le)
  have hu_im_le : u * prawitzIm u ≤ 1 / Real.pi - (Real.pi / 3) * u ^ 2 * (1 - u) := by
    dsimp only [prawitzIm]
    have htrig := mul_cos_le_one_sub_sq_div_three_mul_sin (mul_nonneg Real.pi_pos.le hu.1.le)
      (by nlinarith [Real.pi_pos, hu.2])
    have hdiv : Real.pi * u * Real.cos (Real.pi * u) / Real.sin (Real.pi * u) ≤
        1 - (Real.pi * u) ^ 2 / 3 := by rwa [div_le_iff₀ hsin_pos]
    have hrew : u * ((1 - u) * Real.cos (Real.pi * u) / Real.sin (Real.pi * u) + 1 / Real.pi) =
        (1 / Real.pi) * ((1 - u) * (Real.pi * u * Real.cos (Real.pi * u) / Real.sin (Real.pi * u))
          + u) := by field_simp [Real.pi_pos.ne', hsin_pos.ne']
    rw [hrew]
    have hmul : (1 - u) * (Real.pi * u * Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + u ≤
        (1 - u) * (1 - (Real.pi * u) ^ 2 / 3) + u := by
      linarith [mul_le_mul_of_nonneg_left hdiv (by linarith [hu.2] : 0 ≤ 1 - u)]
    refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq ?_
    field_simp [Real.pi_pos.ne']; ring
  refine le_of_sq_le_sq ?_ (by norm_num)
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change u ^ 2 * ((1 - u) * (1 - u) + prawitzIm u * prawitzIm u) ≤ (1 / 3 : ℝ) ^ 2
  have hsq_im : (u * prawitzIm u) ^ 2 ≤ (1 / Real.pi - (Real.pi / 3) * u ^ 2 * (1 - u)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu.1.le him_nn) hu_im_le 2
  have hexp : u ^ 2 * ((1 - u) * (1 - u) + prawitzIm u * prawitzIm u) ≤
      (u * (1 - u)) ^ 2 + (1 / Real.pi - (Real.pi / 3) * u ^ 2 * (1 - u)) ^ 2 := by
    have : u ^ 2 * ((1 - u) * (1 - u) + prawitzIm u * prawitzIm u) =
        (u * (1 - u)) ^ 2 + (u * prawitzIm u) ^ 2 := by ring
    linarith
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hinv_pi_sq : (1 / Real.pi) ^ 2 ≤ (1 / (3.1415 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hpi_lo.le) 2
  have hpi_sq_div : (Real.pi / 3) ^ 2 ≤ (3.1416 / 3 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hq : (1 - u) * (1 + (Real.pi / 3) ^ 2 * u ^ 2) - 2 / 3 ≤ 1 / 3 - (7 / 10 : ℝ) * u := by
    have h1 : (1 - u) * (1 + (Real.pi / 3) ^ 2 * u ^ 2) ≤
        (1 - u) * (1 + (3.1416 / 3 : ℝ) ^ 2 * u ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hpi_sq_div, sq_nonneg u]) (by linarith [hu.2])
    have h2 : 0 ≤ u * ((3.1416 / 3 : ℝ) ^ 2 * (u - 1 / 2) ^ 2 +
        (3 / 10 - (3.1416 / 3 : ℝ) ^ 2 / 4)) :=
      mul_nonneg hu.1.le (by nlinarith [sq_nonneg (u - 1 / 2)])
    nlinarith
  have hfactor : (u * (1 - u)) ^ 2 + (1 / Real.pi - (Real.pi / 3) * u ^ 2 * (1 - u)) ^ 2 =
      (1 / Real.pi) ^ 2 + u ^ 2 * (1 - u) *
        ((1 - u) * (1 + (Real.pi / 3) ^ 2 * u ^ 2) - 2 / 3) := by
    field_simp [Real.pi_pos.ne']; ring
  have hterm : u ^ 2 * (1 - u) * (1 / 3 - (7 / 10 : ℝ) * u) ≤
      (7 / 120 : ℝ) * (17 / 28 : ℝ) ^ 4 := by
    rcases le_or_gt (1 / 3 - (7 / 10 : ℝ) * u) 0 with hneg | hpos
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sq_nonneg u) (by linarith [hu.2])) hneg).trans (by positivity)
    · let x1 : ℝ := 2 * u
      let x2 : ℝ := 1 - u
      let x3 : ℝ := 10 / 7 - 3 * u
      have hx1 : 0 ≤ x1 := by dsimp [x1]; linarith [hu.1]
      have hx2 : 0 ≤ x2 := by dsimp [x2]; linarith [hu.2]
      have hx3 : 0 ≤ x3 := by dsimp [x3]; linarith
      have ham1 : x1 * x1 ≤ ((x1 + x1) / 2) ^ 2 := by nlinarith [sq_nonneg (x1 - x1)]
      have ham2 : x2 * x3 ≤ ((x2 + x3) / 2) ^ 2 := by nlinarith [sq_nonneg (x2 - x3)]
      have hstep1 : (x1 * x1) * (x2 * x3) ≤ ((x1 + x1) / 2) ^ 2 * ((x2 + x3) / 2) ^ 2 :=
        mul_le_mul ham1 ham2 (mul_nonneg hx2 hx3) (sq_nonneg _)
      have hstep2 : ((x1 + x1) / 2) * ((x2 + x3) / 2) ≤
          (((x1 + x1) / 2 + (x2 + x3) / 2) / 2) ^ 2 := by
        nlinarith [sq_nonneg ((x1 + x1) / 2 - (x2 + x3) / 2)]
      have hstep3 : ((x1 + x1) / 2) ^ 2 * ((x2 + x3) / 2) ^ 2 ≤
          (((x1 + x1) / 2 + (x2 + x3) / 2) / 2) ^ 4 := by
        rw [← mul_pow]
        have h := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hstep2 2
        simpa [← pow_mul] using h
      have hsum_eq : ((x1 + x1) / 2 + (x2 + x3) / 2) / 2 = 17 / 28 := by dsimp [x1, x2, x3]; ring
      have ham3 : (x1 * x1) * (x2 * x3) ≤ (17 / 28 : ℝ) ^ 4 :=
        hstep1.trans (hsum_eq ▸ hstep3)
      have hprod_eq : u ^ 2 * (1 - u) * (1 / 3 - (7 / 10 : ℝ) * u) =
          (7 / 120 : ℝ) * ((x1 * x1) * (x2 * x3)) := by dsimp [x1, x2, x3]; ring
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left ham3 (by norm_num)
  have hcomb : u ^ 2 * (1 - u) * ((1 - u) * (1 + (Real.pi / 3) ^ 2 * u ^ 2) - 2 / 3) ≤
      (7 / 120 : ℝ) * (17 / 28 : ℝ) ^ 4 :=
    (mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg u) (by linarith [hu.2]))).trans hterm
  calc u ^ 2 * ((1 - u) * (1 - u) + prawitzIm u * prawitzIm u)
      ≤ (1 / Real.pi) ^ 2 + u ^ 2 * (1 - u) *
          ((1 - u) * (1 + (Real.pi / 3) ^ 2 * u ^ 2) - 2 / 3) := hfactor ▸ hexp
    _ ≤ (1 / (3.1415 : ℝ)) ^ 2 + (7 / 120 : ℝ) * (17 / 28 : ℝ) ^ 4 :=
        add_le_add hinv_pi_sq hcomb
    _ ≤ (1 / 3 : ℝ) ^ 2 := by norm_num

/-- Linear envelope bound `√((1 - u) ^ 2 + prawitzImDiff u ^ 2) ≤ 1 - (3 / 5) * u` on `(0, 1)`. -/
theorem prawitzImDiff_norm_le {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    √((1 - u) ^ 2 + prawitzImDiff u ^ 2) ≤ 1 - (3 / 5 : ℝ) * u := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hu0 : 0 < u := hu.1
  have hneg_eq : -prawitzImDiff u =
      (1 - u) * (Real.sin (Real.pi * u) - Real.pi * u * Real.cos (Real.pi * u)) /
        (Real.pi * u * Real.sin (Real.pi * u)) := by
    rw [eq_div_iff (mul_pos (mul_pos Real.pi_pos hu0) hsin_pos).ne']
    dsimp only [prawitzImDiff, prawitzIm]
    have h1 : (1 - u) * Real.cos (Real.pi * u) / Real.sin (Real.pi * u) *
        (Real.pi * u * Real.sin (Real.pi * u)) =
        (1 - u) * Real.cos (Real.pi * u) * (Real.pi * u) := by
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hsin_pos.ne']
    have h2 : 1 / Real.pi * (Real.pi * u * Real.sin (Real.pi * u)) =
        u * Real.sin (Real.pi * u) := by
      rw [one_div, show Real.pi * u * Real.sin (Real.pi * u) =
          Real.pi * (u * Real.sin (Real.pi * u)) by ring, inv_mul_cancel_left₀ Real.pi_pos.ne']
    have h3 : 1 / (Real.pi * u) * (Real.pi * u * Real.sin (Real.pi * u)) =
        Real.sin (Real.pi * u) := by
      rw [one_div, inv_mul_cancel_left₀ (mul_pos Real.pi_pos hu0).ne']
    linarith [show -((1 - u) * Real.cos (Real.pi * u) / Real.sin (Real.pi * u) +
        1 / Real.pi - 1 / (Real.pi * u)) * (Real.pi * u * Real.sin (Real.pi * u)) =
      -((1 - u) * Real.cos (Real.pi * u) / Real.sin (Real.pi * u) *
          (Real.pi * u * Real.sin (Real.pi * u))) -
        1 / Real.pi * (Real.pi * u * Real.sin (Real.pi * u)) +
        1 / (Real.pi * u) * (Real.pi * u * Real.sin (Real.pi * u)) by ring]
  have hnonpos : prawitzImDiff u ≤ 0 := by
    have hnn := sin_sub_mul_cos_nonneg (mul_nonneg Real.pi_pos.le hu.1.le)
      (by nlinarith [Real.pi_pos, hu.2])
    have : 0 ≤ -prawitzImDiff u := by
      rw [hneg_eq]
      exact div_nonneg (mul_nonneg (by linarith [hu.2]) hnn)
        (mul_nonneg (mul_nonneg Real.pi_pos.le hu.1.le) hsin_pos.le)
    linarith
  refine Real.sqrt_le_iff.mpr ⟨by linarith [hu.2], ?_⟩
  have hgoal_sq : prawitzImDiff u ^ 2 ≤ (4 / 25 : ℝ) * u * (5 - 4 * u) := by
    rcases le_or_gt u (1 / 2 : ℝ) with hu_half | hu_half
    · have hnum_le := sin_sub_mul_cos_le_cube_div_three (mul_nonneg Real.pi_pos.le hu.1.le)
        (by nlinarith [Real.pi_pos, hu.2])
      have hsin_ge : 2 * u ≤ Real.sin (Real.pi * u) := by
        have hm := Real.mul_le_sin (x := Real.pi * u) (mul_nonneg Real.pi_pos.le hu.1.le)
          (by nlinarith [Real.pi_pos, hu_half])
        rwa [show 2 / Real.pi * (Real.pi * u) = 2 * u by field_simp [Real.pi_pos.ne']] at hm
      have hbound : -prawitzImDiff u ≤ (Real.pi ^ 2 / 6) * u * (1 - u) := by
        rw [hneg_eq, div_le_iff₀ (mul_pos (mul_pos Real.pi_pos hu.1) hsin_pos)]
        have h1 : (1 - u) * (Real.sin (Real.pi * u) - Real.pi * u * Real.cos (Real.pi * u)) ≤
            (1 - u) * ((Real.pi * u) ^ 3 / 3) :=
          mul_le_mul_of_nonneg_left hnum_le (by linarith [hu.2])
        have h2 : (1 - u) * ((Real.pi * u) ^ 3 / 3) =
            (Real.pi ^ 2 / 6) * u * (1 - u) * (Real.pi * u * (2 * u)) := by ring
        have h3 : (Real.pi ^ 2 / 6) * u * (1 - u) * (Real.pi * u * (2 * u)) ≤
            (Real.pi ^ 2 / 6) * u * (1 - u) * (Real.pi * u * Real.sin (Real.pi * u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin_ge (by positivity))
            (mul_nonneg (mul_nonneg (by positivity) hu.1.le) (by linarith [hu.2]))
        linarith
      have hsq1 : prawitzImDiff u ^ 2 ≤ ((Real.pi ^ 2 / 6) * u * (1 - u)) ^ 2 := by
        rw [← neg_sq (prawitzImDiff u)]
        exact pow_le_pow_left₀ (by linarith) hbound 2
      have hpi4 : (Real.pi ^ 2 / 6) ^ 2 ≤ (3.1416 ^ 2 / 6 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
      have hu12 : u * (1 - u) ^ 2 ≤ 4 / 27 := by
        have h0 : 0 ≤ (1 - 3 * u) ^ 2 * (4 / 27 + (1 / 3 : ℝ) * u) :=
          mul_nonneg (sq_nonneg _) (by linarith [hu.1])
        nlinarith [sq_nonneg (3 * u - 1), hu.1]
      have hrew : ((Real.pi ^ 2 / 6) * u * (1 - u)) ^ 2 =
          u * ((Real.pi ^ 2 / 6) ^ 2 * (u * (1 - u) ^ 2)) := by ring
      have hinner : (Real.pi ^ 2 / 6) ^ 2 * (u * (1 - u) ^ 2) ≤ (4 / 25 : ℝ) * (5 - 4 * u) := by
        calc (Real.pi ^ 2 / 6) ^ 2 * (u * (1 - u) ^ 2)
            ≤ (3.1416 ^ 2 / 6 : ℝ) ^ 2 * (4 / 27) :=
              mul_le_mul hpi4 hu12 (mul_nonneg hu.1.le (sq_nonneg _)) (by positivity)
          _ ≤ (4 / 25 : ℝ) * 3 := by norm_num
          _ ≤ (4 / 25 : ℝ) * (5 - 4 * u) := by linarith
      calc prawitzImDiff u ^ 2
          ≤ u * ((Real.pi ^ 2 / 6) ^ 2 * (u * (1 - u) ^ 2)) := hrew ▸ hsq1
        _ ≤ u * ((4 / 25 : ℝ) * (5 - 4 * u)) := mul_le_mul_of_nonneg_left hinner hu.1.le
        _ = (4 / 25 : ℝ) * u * (5 - 4 * u) := by ring
    · let w : ℝ := Real.pi * (1 - u)
      have hw0 : 0 ≤ w := mul_nonneg Real.pi_pos.le (by linarith [hu.2])
      have hw_pi : w ≤ Real.pi := by dsimp [w]; nlinarith [Real.pi_pos, hu.1]
      have hsin_w : Real.sin (Real.pi * u) = Real.sin w := by
        dsimp [w]; rw [mul_sub, mul_one, Real.sin_pi_sub]
      have hcos_w : Real.cos (Real.pi * u) = -Real.cos w := by
        dsimp [w]; rw [mul_sub, mul_one, Real.cos_pi_sub, neg_neg]
      have hsin_w_pos : 0 < Real.sin w := hsin_w ▸ hsin_pos
      have htrig := mul_cos_le_one_sub_sq_div_three_mul_sin hw0 hw_pi
      have hdiv : w * Real.cos w / Real.sin w ≤ 1 - w ^ 2 / 3 := by rwa [div_le_iff₀ hsin_w_pos]
      have hrew : -prawitzImDiff u =
          (1 / Real.pi) * (w * Real.cos w / Real.sin w + (1 - u) / u) := by
        dsimp only [prawitzImDiff, prawitzIm]
        rw [hsin_w, hcos_w]
        field_simp [Real.pi_pos.ne', hu0.ne', hsin_w_pos.ne']
        dsimp [w]; ring
      have hbound1 : -prawitzImDiff u ≤
          (1 / Real.pi) * (1 / u - (Real.pi ^ 2 / 3) * (1 - u) ^ 2) := by
        rw [hrew]
        have hadd : w * Real.cos w / Real.sin w + (1 - u) / u ≤ 1 - w ^ 2 / 3 + (1 - u) / u := by
          linarith
        refine (mul_le_mul_of_nonneg_left hadd (by positivity : 0 ≤ 1 / Real.pi)).trans_eq ?_
        dsimp [w]; field_simp [Real.pi_pos.ne', hu0.ne']; ring
      have hbound2 : (1 / Real.pi) * (1 / u - (Real.pi ^ 2 / 3) * (1 - u) ^ 2) ≤ 2 / 5 := by
        rw [one_div, inv_mul_le_iff₀ Real.pi_pos]
        have hpi2 : (3.28 : ℝ) ≤ Real.pi ^ 2 / 3 := by nlinarith [hpi_lo]
        have hpi5 : (1.256 : ℝ) ≤ Real.pi * (2 / 5) := by linarith
        have hle_u : 1 - (Real.pi ^ 2 / 3) * u * (1 - u) ^ 2 ≤ Real.pi * (2 / 5) * u := by
          set t : ℝ := 1 - u
          have ht0 : 0 ≤ t := by dsimp [t]; linarith [hu.2]
          have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
          have hu_eq : u = 1 - t := by dsimp [t]; ring
          have hstep1 : 1 - (Real.pi ^ 2 / 3) * u * (1 - u) ^ 2 ≤
              1 - (3.28 : ℝ) * u * t ^ 2 := by
            have : (3.28 : ℝ) * (u * t ^ 2) ≤ (Real.pi ^ 2 / 3) * (u * t ^ 2) :=
              mul_le_mul_of_nonneg_right hpi2 (mul_nonneg hu.1.le (sq_nonneg t))
            nlinarith
          have hstep2 : (1.256 : ℝ) * u ≤ Real.pi * (2 / 5) * u :=
            mul_le_mul_of_nonneg_right hpi5 hu.1.le
          have hcube : t ^ 3 ≤ (1 / 2 : ℝ) * t ^ 2 := by nlinarith [sq_nonneg t]
          have hquad : 1 - (3.28 : ℝ) * (1 - t) * t ^ 2 ≤ (1.256 : ℝ) * (1 - t) := by
            nlinarith [sq_nonneg (t - 1.256 / 3.28), hcube]
          rw [hu_eq] at hstep1 hstep2
          linarith
        have hfrac : 1 / u - Real.pi ^ 2 / 3 * (1 - u) ^ 2 =
            (1 - Real.pi ^ 2 / 3 * u * (1 - u) ^ 2) / u := by field_simp [hu0.ne']
        rw [hfrac, div_le_iff₀ hu.1]
        exact hle_u
      have hsq : prawitzImDiff u ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
        rw [← neg_sq (prawitzImDiff u)]
        exact pow_le_pow_left₀ (by linarith) (hbound1.trans hbound2) 2
      have hge1 : 1 ≤ u * (5 - 4 * u) := by
        nlinarith [mul_nonneg (by linarith [hu.2] : 0 ≤ 1 - u) (by linarith : 0 ≤ 4 * u - 1)]
      nlinarith
  nlinarith

private lemma integral_cos_mul_exp_neg_sq_div_two (x : ℝ) :
    (∫ t : ℝ, Real.cos (t * x) * Real.exp (-(t ^ 2 / 2))) =
      √(2 * Real.pi) * Real.exp (-(x ^ 2 / 2)) := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) x
  have hre : (charFun (gaussianReal 0 1) x).re = Real.exp (-(x ^ 2 / 2)) := by
    rw [hcf]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    rw [show -((x : ℂ) ^ 2 / 2) = ((-(x ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcf_cos : (charFun (gaussianReal 0 1) x).re =
      (√(2 * Real.pi))⁻¹ * ∫ t : ℝ, Real.cos (t * x) * Real.exp (-(t ^ 2 / 2)) := by
    rw [ProbabilityTheory.charFun_re_eq_integral_cos,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ ProbabilityTheory.gaussianPDF_lt_top)]
    have hpdf : ∀ t : ℝ, (gaussianPDF 0 1 t).toReal = gaussianPDFReal 0 1 t := fun t ↦
      ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)
    simp_rw [hpdf, TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); ring
  have hpos : 0 < √(2 * Real.pi) := by positivity
  rw [hre] at hcf_cos
  exact ((eq_inv_mul_iff_mul_eq₀ hpos.ne').mp hcf_cos).symm

private lemma cdf_gaussianReal_zero_one_eq_fourier (x : ℝ) :
    cdf (gaussianReal 0 1) x =
      1 / 2 + (1 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)) := by
  let F : ℝ → ℝ → ℝ := fun z t ↦ (Real.sin (t * z) / t) * Real.exp (-(t ^ 2 / 2))
  let F' : ℝ → ℝ → ℝ := fun z t ↦ Real.cos (t * z) * Real.exp (-(t ^ 2 / 2))
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2 / 2))
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : bound = fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
      ext t; dsimp [bound]; congr 1; ring
    rw [heq]; exact h.integrableOn
  have hderiv_I : ∀ z : ℝ, HasDerivAt (fun w ↦ ∫ t in Set.Ioi (0 : ℝ), F w t)
      (∫ t in Set.Ioi (0 : ℝ), F' z t) z := fun z ↦ by
    have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      Eventually.of_forall fun w ↦ by dsimp [F]; fun_prop
    have hF_int : Integrable (F z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine (hbound_int.const_mul |z|).mono' (by dsimp [F]; fun_prop) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht
      simp only [F, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht,
        abs_of_pos (Real.exp_pos _)]
      have hsin : |Real.sin (t * z)| / t ≤ |z| := by
        rw [div_le_iff₀ ht]
        exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos ht]; ring)
      exact mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le
    have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      dsimp [F']; fun_prop
    have hF'_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ w ∈ Metric.ball z 1, ‖F' w t‖ ≤ bound t := by
      filter_upwards with t w _
      simp only [F', bound, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hhas : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ w ∈ Metric.ball z 1, HasDerivAt (fun u ↦ F u t) (F' w t) w := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t ht w _
      dsimp [F, F']
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.sin (t * u)) (Real.cos (t * w) * t) w := by
        have hlin : HasDerivAt (fun u : ℝ ↦ t * u) t w := by
          simpa using (hasDerivAt_id w).const_mul t
        exact hlin.sin
      exact ((h1.div_const t).mul_const (Real.exp (-(t ^ 2 / 2)))).congr_deriv
        (by field_simp [ht.ne'])
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z zero_lt_one)
      hF_meas hF_int hF'_meas hF'_bound hbound_int hhas).2
  have hcos_half : ∀ z : ℝ, (∫ t in Set.Ioi (0 : ℝ), F' z t) =
      √(2 * Real.pi) / 2 * Real.exp (-(z ^ 2 / 2)) := fun z ↦ by
    have hint_all : Integrable (F' z) volume := by
      have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      refine h.mono' (by dsimp [F']; fun_prop) (ae_of_all _ fun t ↦ ?_)
      simp only [F', Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [show -(t ^ 2 / 2) = -(1 / 2 : ℝ) * t ^ 2 by ring]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
    have hsplit : (∫ t : ℝ, F' z t) =
        (∫ t in Set.Iic (0 : ℝ), F' z t) + ∫ t in Set.Ioi (0 : ℝ), F' z t := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn]
    have heven : (∫ t in Set.Iic (0 : ℝ), F' z t) = ∫ t in Set.Ioi (0 : ℝ), F' z t := by
      have hmap : (volume : Measure ℝ).map Neg.neg = volume := Measure.map_neg_eq_self volume
      have h1 :
          (∫ t : ℝ, (Set.Iio (0 : ℝ)).indicator (F' z) t ∂((volume : Measure ℝ).map Neg.neg)) =
          ∫ t : ℝ, (Set.Iio (0 : ℝ)).indicator (F' z) (-t) ∂volume :=
        integral_map measurable_neg.aemeasurable
          ((hint_all.indicator measurableSet_Iio).aestronglyMeasurable.mono_measure (by rw [hmap]))
      rw [hmap] at h1
      rw [← setIntegral_congr_set Iio_ae_eq_Iic, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi, h1]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : 0 < t
      · have hnt : -t < 0 := by linarith
        simp [Set.indicator, ht, hnt, F', neg_mul, Real.cos_neg]
      · have hnt : ¬ (-t < 0) := by linarith
        simp [Set.indicator, ht, hnt]
    have htot := integral_cos_mul_exp_neg_sq_div_two z
    linarith [hsplit, heven, htot]
  let g : ℝ → ℝ := fun z ↦ 1 / 2 + (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), F z t
  have hdiff : ∀ z : ℝ, HasDerivAt (fun w ↦ cdf (gaussianReal 0 1) w - g w) 0 z := fun z ↦ by
    have hdΦ := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z
    have hdg : HasDerivAt g ((1 / Real.pi) * (√(2 * Real.pi) / 2 * Real.exp (-(z ^ 2 / 2)))) z := by
      have h := (hasDerivAt_const z (1 / 2 : ℝ)).add ((hderiv_I z).const_mul (1 / Real.pi))
      rw [zero_add, hcos_half z] at h; exact h
    refine (hdΦ.sub hdg).congr_deriv ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one z]
    have hsq2pi : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hpos : 0 < √(2 * Real.pi) := by positivity
    field_simp [Real.pi_pos.ne', hpos.ne']
    rw [hsq2pi]; ring
  have hconst := is_const_of_deriv_eq_zero (fun z ↦ (hdiff z).differentiableAt)
    (fun z ↦ (hdiff z).deriv) x 0
  have hg0 : g 0 = 1 / 2 := by simp [g, F]
  have hΦ0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have h := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
    simp only [neg_zero] at h; linarith
  change cdf (gaussianReal 0 1) x = g x
  linarith [hconst, hg0, hΦ0]

private lemma prawitz_gauss_tail_bound {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |(1 / 2 + ∫ u in (0 : ℝ)..1,
        (1 / Real.pi) * (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) -
      cdf (gaussianReal 0 1) x| ≤
    (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) := by
  have hae_Ioo : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff]
    filter_upwards [hne] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  have hcov : (∫ u in (0 : ℝ)..1,
      (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) =
      ∫ t in (0 : ℝ)..T, (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)) := by
    have h := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := T) hT.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    have hmul : T * (∫ u in (0 : ℝ)..1,
        (Real.sin (T * u * x) / (T * u)) * Real.exp (-((T * u) ^ 2 / 2))) =
        ∫ t in (0 : ℝ)..T, (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
    rw [← hmul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_Ioo] with u hu hmem
    have hu0 : u ≠ 0 := (hu hmem).1.ne'
    field_simp [hT.ne', hu0]
  have hint_all : IntegrableOn (fun t : ℝ ↦
      (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))) (Set.Ioi 0) volume := by
    have h := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
      (s := Set.Ioi (0 : ℝ))
    refine (h.const_mul |x|).mono' (by fun_prop) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    rw [show -(t ^ 2 / 2) = -(1 / 2 : ℝ) * t ^ 2 by ring]
    have hsin : |Real.sin (t * x)| / t ≤ |x| := by
      rw [div_le_iff₀ ht]
      exact Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos ht]; ring)
    exact mul_le_mul_of_nonneg_right hsin (Real.exp_pos _).le
  have htail_eq :
      (1 / 2 + ∫ u in (0 : ℝ)..1,
          (1 / Real.pi) * (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) -
        cdf (gaussianReal 0 1) x =
      -((1 / Real.pi) * ∫ t in Set.Ioi T,
          (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))) := by
    have hsub : (∫ u in (0 : ℝ)..1,
        (1 / Real.pi) * (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) =
        (1 / Real.pi) * ∫ t in (0 : ℝ)..T, (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2)) := by
      rw [← hcov, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    have hsplit : (∫ t in Set.Ioi (0 : ℝ),
        (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))) =
        (∫ t in Set.Ioc (0 : ℝ) T, (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))) +
        (∫ t in Set.Ioi T, (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))) := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro ht; rcases le_or_gt t T with hle | hgt
          · exact Or.inl ⟨ht, hle⟩
          · exact Or.inr hgt
        · rintro (⟨ht, _⟩ | hgt)
          · exact ht
          · linarith
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_all.mono_set (fun _ ht ↦ ht.1)) (hint_all.mono_set (fun _ ht ↦ hT.trans ht))]
    rw [cdf_gaussianReal_zero_one_eq_fourier x, hsub, intervalIntegral.integral_of_le hT.le,
      hsplit]
    ring
  rw [htail_eq, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htend0 : Tendsto (fun b : ℝ ↦ -Real.exp (-(b ^ 2 / 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun b : ℝ ↦ b ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num : (0 : ℝ) < 2)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).neg
  have hd_texp : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s ^ 2 / 2)))
      (t * Real.exp (-(t ^ 2 / 2))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 / 2)) (-t) t :=
      (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by ring)
    exact h1.exp.neg.congr_deriv (by ring)
  have htexp_int : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(t ^ 2 / 2))) (Set.Ioi T) volume :=
    integrableOn_Ioi_deriv_of_nonneg (hd_texp T).continuousAt.continuousWithinAt
      (fun t _ ↦ hd_texp t)
      (fun t ht ↦ mul_nonneg (hT.trans ht).le (Real.exp_pos _).le) htend0
  have hdom_int : IntegrableOn (fun t : ℝ ↦ (t / T ^ 2) * Real.exp (-(t ^ 2 / 2)))
      (Set.Ioi T) volume := by
    have h : IntegrableOn (fun t : ℝ ↦ (T ^ 2)⁻¹ * (t * Real.exp (-(t ^ 2 / 2))))
        (Set.Ioi T) volume := htexp_int.const_mul (T ^ 2)⁻¹
    refine h.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi
  have hval_dom : (∫ t in Set.Ioi T, (t / T ^ 2) * Real.exp (-(t ^ 2 / 2))) =
      Real.exp (-(T ^ 2 / 2)) / T ^ 2 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun s : ℝ ↦ -Real.exp (-(s ^ 2 / 2)))
      (f' := fun t : ℝ ↦ t * Real.exp (-(t ^ 2 / 2)))
      (hd_texp T).continuousAt.continuousWithinAt (fun t _ ↦ hd_texp t) htexp_int htend0
    have hrew : (∫ t in Set.Ioi T, (t / T ^ 2) * Real.exp (-(t ^ 2 / 2))) =
        (T ^ 2)⁻¹ * ∫ t in Set.Ioi T, t * Real.exp (-(t ^ 2 / 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hrew, hftc]; ring
  calc |∫ t in Set.Ioi T, (Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))|
      ≤ ∫ t in Set.Ioi T, |(Real.sin (t * x) / t) * Real.exp (-(t ^ 2 / 2))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t in Set.Ioi T, (t / T ^ 2) * Real.exp (-(t ^ 2 / 2)) := by
        refine setIntegral_mono_on (hint_all.mono_set (fun _ ht ↦ hT.trans ht)).abs
          hdom_int measurableSet_Ioi fun t ht ↦ ?_
        rw [abs_mul, abs_div, abs_of_pos (hT.trans ht), abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : |Real.sin (t * x)| / t ≤ 1 / t :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (hT.trans ht).le
        have h2 : 1 / t ≤ t / T ^ 2 := by
          rw [div_le_div_iff₀ (hT.trans ht) (sq_pos_of_pos hT)]; nlinarith [ht.le]
        exact h1.trans h2
    _ = Real.exp (-(T ^ 2 / 2)) / T ^ 2 := hval_dom

/-- **Two-sided Prawitz smoothing inequality** for any real probability measure `μ` with finite
first absolute moment `∫ |y| ∂μ < ∞` and any bandwidth `T > 0`. -/
theorem prawitz_two_sided_smoothing {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable (fun y : ℝ ↦ |y|) μ) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    |μ.real (Set.Iic x) - cdf (gaussianReal 0 1) x| ≤
        (∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
          ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) +
        (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
          Real.exp (-((T * u) ^ 2 / 2))) +
        (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) ∧
    |μ.real (Set.Iio x) - cdf (gaussianReal 0 1) x| ≤
        (∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
          ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) +
        (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
          Real.exp (-((T * u) ^ 2 / 2))) +
        (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) := by
  let ν : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) 1)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  have hae_Ioo : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
    have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by simp [ae_iff]
    filter_upwards [hne] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  have hIm_meas : Measurable prawitzIm := by unfold prawitzIm; fun_prop
  have hK_meas : Measurable prawitzComplexKernel := by
    have : prawitzComplexKernel = fun u : ℝ ↦
        ((1 - u : ℝ) : ℂ) + (prawitzIm u : ℂ) * Complex.I := by
      funext u; apply Complex.ext <;> simp [prawitzComplexKernel]
    rw [this]; exact (Complex.continuous_ofReal.measurable.comp (by fun_prop)).add
      ((Complex.continuous_ofReal.measurable.comp hIm_meas).mul measurable_const)
  have hD_meas : Measurable prawitzImDiff := hIm_meas.sub (by fun_prop)
  have hbeurl_meas : Measurable (Function.uncurry ProbabilityTheory.beurlingKernelIntegrand) := by
    have h : Function.uncurry ProbabilityTheory.beurlingKernelIntegrand = fun p : ℝ × ℝ ↦
        if p.1 ∈ Set.Ioo (0 : ℝ) 1 then
          (1 - p.1) * Real.sin (Real.pi * p.1 - p.2 * p.1) / Real.sin (Real.pi * p.1) -
            Real.sin (p.2 * p.1) / Real.pi
        else 0 := by ext ⟨u, z⟩; exact ProbabilityTheory.beurlingKernelIntegrand_def u z
    rw [h]
    exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst) (by fun_prop) measurable_const
  have hfubini (s : ℝ) (hs : |s| = 1) :
      (∫ u in (0 : ℝ)..1, (∫ y : ℝ,
        ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x)) ∂μ)) =
      ∫ y : ℝ, (∫ u in (0 : ℝ)..1,
        ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x))) ∂μ := by
    let G : ℝ → ℝ → ℝ := fun u y ↦
      ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x))
    have hG_meas : Measurable (Function.uncurry G) :=
      hbeurl_meas.comp (measurable_fst.prodMk
        (measurable_const.mul (measurable_snd.sub measurable_const)))
    have hdom : Integrable (fun y : ℝ ↦ 3 + T * (|y| + |x|)) μ :=
      (integrable_const (3 : ℝ)).fun_add ((h1.fun_add (integrable_const |x|)).const_mul T)
    have hG_int : Integrable (Function.uncurry G) (ν.prod μ) := by
      refine (hdom.comp_snd ν).mono' hG_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      simp only [Function.uncurry, G, Real.norm_eq_abs]
      refine (abs_beurlingKernelIntegrand_le p.1 (s * T * (p.2 - x))).trans ?_
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hT]
      linarith [mul_le_mul_of_nonneg_left (abs_sub p.2 x) hT.le]
    exact MeasureTheory.intervalIntegral_integral_swap hG_int
  have hinner_eval (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (cK : ℂ) (s : ℝ)
      (hpt : ∀ y : ℝ, ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x)) =
        (cK * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          Complex.exp (((T * u : ℝ) : ℂ) * (y : ℂ) * Complex.I)).re) :
      (∫ y : ℝ, ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x)) ∂μ) =
        (cK * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u)).re := by
    have hcexp_int : Integrable (fun y : ℝ ↦
        Complex.exp (((T * u : ℝ) : ℂ) * (y : ℂ) * Complex.I)) μ :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have hint_mul := hcexp_int.const_mul
      (cK * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))))
    have hre := (Complex.reCLM.integral_comp_comm hint_mul).symm
    rw [Complex.reCLM_apply] at hre
    rw [charFun_apply_real, ← integral_const_mul, hre]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hint_beurl_y (s : ℝ) (hs : |s| = 1) : Integrable (fun y : ℝ ↦
      ∫ u in (0 : ℝ)..1, ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x))) μ := by
    have hcont : Continuous (fun y : ℝ ↦
        ∫ u in (0 : ℝ)..1, ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x))) :=
      ProbabilityTheory.continuous_integral_beurlingKernelIntegrand.comp
        (continuous_const.mul (continuous_id.sub continuous_const))
    refine ((integrable_const (3 : ℝ)).fun_add
        ((h1.fun_add (integrable_const |x|)).const_mul T)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := 3 + T * (|y| + |x|))
      (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun u ↦ ProbabilityTheory.beurlingKernelIntegrand u (s * T * (y - x))) fun u _ ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_beurlingKernelIntegrand_le u (s * T * (y - x))).trans ?_
        rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos hT]
        linarith [mul_le_mul_of_nonneg_left (abs_sub y x) hT.le]
    simpa [Real.norm_eq_abs, sub_zero] using hle
  -- Upper bound on `μ.real (Iic x)`
  have hIic_le : μ.real (Set.Iic x) ≤
      1 / 2 + ∫ u in (0 : ℝ)..1,
        (prawitzComplexKernel u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          charFun μ (T * u)).re := by
    have hint_rhs := hint_beurl_y 1 (by norm_num)
    simp only [one_mul] at hint_rhs
    have hpt : ∀ y : ℝ, (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) y ≤
        1 / 2 + ∫ u in (0 : ℝ)..1,
          ProbabilityTheory.beurlingKernelIntegrand u (T * (y - x)) := fun y ↦ by
      have hb := ProbabilityTheory.one_half_sub_integral_beurlingKernelIntegrand_le (T * (y - x))
      have hi : (if 0 < T * (y - x) then (1 : ℝ) else 0) =
          1 - (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) y := by
        by_cases hy : y ≤ x
        · have hnot : ¬ (0 < T * (y - x)) :=
            not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith))
          simp [hnot, hy]
        · have hpos : 0 < T * (y - x) := mul_pos hT (by linarith [not_le.mp hy])
          simp [hpos, hy]
      linarith
    have hmono := integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
      ((integrable_const (1 / 2 : ℝ)).fun_add hint_rhs) hpt
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      integral_add (integrable_const _) hint_rhs, integral_const, probReal_univ, one_smul] at hmono
    have hsw := hfubini 1 (by norm_num)
    simp only [one_mul] at hsw
    rw [← hsw] at hmono
    refine hmono.trans_eq (congrArg (1 / 2 + ·) (intervalIntegral.integral_congr_ae ?_))
    filter_upwards [hae_Ioo] with u hu hmem
    have h1eq := hinner_eval u (hu hmem) (prawitzComplexKernel u) 1 fun y ↦ by
      rw [one_mul, beurlingKernelIntegrand_eq_re (hu hmem) (T * (y - x))]
      congr 1; rw [mul_assoc (prawitzComplexKernel u), ← Complex.exp_add]; congr 2; push_cast; ring
    simpa only [one_mul] using h1eq
  -- Lower bound on `μ.real (Iio x)`
  have hle_Iio : 1 / 2 - (∫ u in (0 : ℝ)..1,
      (starRingEnd ℂ (prawitzComplexKernel u) *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
        charFun μ (T * u)).re) ≤ μ.real (Set.Iio x) := by
    have hint_lhs := hint_beurl_y (-1) (by norm_num)
    have hpt : ∀ y : ℝ, 1 / 2 - (∫ u in (0 : ℝ)..1,
        ProbabilityTheory.beurlingKernelIntegrand u (-1 * T * (y - x))) ≤
        (Set.Iio x).indicator (fun _ ↦ (1 : ℝ)) y := fun y ↦ by
      have hb :=
        ProbabilityTheory.one_half_sub_integral_beurlingKernelIntegrand_le (-1 * T * (y - x))
      have hi : (if 0 < -1 * T * (y - x) then (1 : ℝ) else 0) =
          (Set.Iio x).indicator (fun _ ↦ (1 : ℝ)) y := by
        by_cases hy : y < x
        · split_ifs with hcond
          · simp [hy]
          · exfalso; exact hcond (by nlinarith)
        · split_ifs with hcond
          · exfalso; exact hy (by nlinarith)
          · simp [hy]
      linarith
    have hsub_int : Integrable (fun y : ℝ ↦ 1 / 2 -
        ∫ u in (0 : ℝ)..1, ProbabilityTheory.beurlingKernelIntegrand u (-1 * T * (y - x))) μ :=
      (integrable_const (1 / 2 : ℝ)).sub hint_lhs
    have hmono := integral_mono hsub_int
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio) hpt
    rw [integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
      integral_sub (integrable_const _) hint_lhs, integral_const, probReal_univ, one_smul] at hmono
    rw [← hfubini (-1) (by norm_num)] at hmono
    refine le_trans (le_of_eq (congrArg (1 / 2 - ·) (intervalIntegral.integral_congr_ae ?_))) hmono
    filter_upwards [hae_Ioo] with u hu hmem
    exact (hinner_eval u (hu hmem) (starRingEnd ℂ (prawitzComplexKernel u)) (-1) fun y ↦ by
      rw [beurlingKernelIntegrand_eq_re (hu hmem) (-1 * T * (y - x)), ← Complex.conj_re]
      congr 1
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        mul_assoc (starRingEnd ℂ (prawitzComplexKernel u)), ← Complex.exp_add]
      congr 2; push_cast; ring).symm
  -- Integrability and pointwise bounds for the decomposed terms
  let M_cf : ℝ := (T * (∫ y : ℝ, |y| ∂μ) + T ^ 2 / 2) / 3
  have hnorm_prod_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖prawitzComplexKernel u‖ * ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖ ≤ M_cf := by
    intro u hu
    have hcf1 : ‖charFun μ (T * u) - 1‖ ≤ T * u * ∫ y : ℝ, |y| ∂μ := by
      have h := ProbabilityTheory.norm_charFun_sub_charFunTaylorPoly_le (n := 0) (μ := μ)
        (h1.congr (ae_of_all _ fun y ↦ by simp)) (T * u)
      simp only [ProbabilityTheory.charFunTaylorPoly_zero_left, probReal_univ, Complex.ofReal_one,
        zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        abs_of_pos (mul_pos hT hu.1)] at h
      exact h
    have hexp1 : ‖(1 : ℂ) - Complex.exp (-((T * u) ^ 2 / 2))‖ ≤ (T * u) ^ 2 / 2 := by
      have hreal : (1 : ℂ) - Complex.exp (-((T * u) ^ 2 / 2)) =
          ((1 - Real.exp (-((T * u) ^ 2 / 2)) : ℝ) : ℂ) := by push_cast; simp
      rw [hreal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))]
      linarith [Real.add_one_le_exp (-((T * u) ^ 2 / 2))]
    have htri := norm_add_le (charFun μ (T * u) - 1) ((1 : ℂ) - Complex.exp (-((T * u) ^ 2 / 2)))
    rw [sub_add_sub_cancel] at htri
    have hcf : ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖ ≤
        (T * (∫ y : ℝ, |y| ∂μ) + T ^ 2 / 2) * u := by
      have hu_sq : u ^ 2 ≤ u := by nlinarith [hu.1, hu.2]
      nlinarith [htri, hcf1, hexp1, hu_sq]
    have hu0 : 0 < u := hu.1
    have hK' : ‖prawitzComplexKernel u‖ ≤ (1 / 3) / u :=
      (le_div_iff₀ hu0).mpr (by linarith [mul_norm_prawitzComplexKernel_le_one_third hu])
    calc ‖prawitzComplexKernel u‖ * ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖
        ≤ ((1 / 3) / u) * ((T * (∫ y : ℝ, |y| ∂μ) + T ^ 2 / 2) * u) :=
          mul_le_mul hK' hcf (norm_nonneg _) (by positivity)
      _ = M_cf := by dsimp [M_cf]; field_simp [hu0.ne']
  have hint_err_norm : IntervalIntegrable (fun u ↦ ‖prawitzComplexKernel u‖ *
      ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound
      (hK_meas.norm.mul (((continuous_charFun (μ := μ)).comp
        (continuous_const.mul continuous_id)).sub
          (by fun_prop)).measurable.norm).aestronglyMeasurable
      M_cf ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_Ioo] with u hu hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hnorm_prod_le u (hu hmem)
  have hint_sinc : IntervalIntegrable (fun u : ℝ ↦
      (1 / Real.pi) * (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound (by fun_prop) (T * |x| / Real.pi) ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_Ioo] with u hu hmem
    have hu' := hu hmem
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi),
      abs_div, abs_of_pos hu'.1, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (T * u * x)| / u ≤ T * |x| := by
      rw [div_le_iff₀ hu'.1]
      exact Real.abs_sin_le_abs.trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos hT, abs_of_pos hu'.1]; ring)
    have hexp : Real.exp (-((T * u) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc 1 / Real.pi * (|Real.sin (T * u * x)| / u) * Real.exp (-((T * u) ^ 2 / 2))
        ≤ 1 / Real.pi * (T * |x|) * 1 := by gcongr
      _ = T * |x| / Real.pi := by ring
  have hint_rem_norm : IntervalIntegrable (fun u : ℝ ↦
      √((1 - u) ^ 2 + prawitzImDiff u ^ 2) * Real.exp (-((T * u) ^ 2 / 2))) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound
      ((((continuous_const.sub continuous_id).pow 2).measurable.add
        (hD_meas.pow_const 2)).sqrt.mul (by fun_prop)).aestronglyMeasurable 1 ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_Ioo] with u hu hmem
    have hu' := hu hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    have h1 := (prawitzImDiff_norm_le hu').trans (by linarith [hu'.1] : 1 - (3 / 5 : ℝ) * u ≤ 1)
    have h2 : Real.exp (-((T * u) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith [Real.sqrt_nonneg ((1 - u) ^ 2 + prawitzImDiff u ^ 2),
      Real.exp_pos (-((T * u) ^ 2 / 2))]
  have hcs_bound (s : ℝ) (hs : s ^ 2 = 1) (u : ℝ) :
      |(1 - u) * Real.cos (T * u * x) + s * prawitzImDiff u * Real.sin (T * u * x)| ≤
        √((1 - u) ^ 2 + prawitzImDiff u ^ 2) := by
    refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    have hsc := Real.sin_sq_add_cos_sq (T * u * x)
    have hid :
        ((1 - u) * Real.cos (T * u * x) + s * prawitzImDiff u * Real.sin (T * u * x)) ^ 2 +
          ((1 - u) * Real.sin (T * u * x) - s * prawitzImDiff u * Real.cos (T * u * x)) ^ 2 =
        (1 - u) ^ 2 + prawitzImDiff u ^ 2 := by
      calc ((1 - u) * Real.cos (T * u * x) + s * prawitzImDiff u * Real.sin (T * u * x)) ^ 2 +
              ((1 - u) * Real.sin (T * u * x) - s * prawitzImDiff u * Real.cos (T * u * x)) ^ 2
          = ((1 - u) ^ 2 + s ^ 2 * prawitzImDiff u ^ 2) *
              (Real.sin (T * u * x) ^ 2 + Real.cos (T * u * x) ^ 2) := by ring
        _ = (1 - u) ^ 2 + prawitzImDiff u ^ 2 := by rw [hsc, hs]; ring
    linarith [sq_nonneg ((1 - u) * Real.sin (T * u * x) -
      s * prawitzImDiff u * Real.cos (T * u * x))]
  have hint_err_side (K' : ℝ → ℂ) (hK'_meas : Measurable K')
      (hK'_norm : ∀ u, ‖K' u‖ = ‖prawitzComplexKernel u‖) :
      IntervalIntegrable (fun u ↦
        (K' u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          (charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2)))).re) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound
      (Complex.continuous_re.measurable.comp
        ((hK'_meas.mul (by fun_prop)).mul
          (((continuous_charFun (μ := μ)).comp (continuous_const.mul continuous_id)).sub
            (by fun_prop)).measurable)).aestronglyMeasurable M_cf ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_Ioo] with u hu hmem
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, hK'_norm u,
      show -(Complex.I * ((T * u * x : ℝ) : ℂ)) = (((-(T * u * x) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hnorm_prod_le u (hu hmem)
  have hint_rem_side (s : ℝ) (hs : s ^ 2 = 1) :
      IntervalIntegrable (fun u : ℝ ↦
        ((1 - u) * Real.cos (T * u * x) + s * prawitzImDiff u * Real.sin (T * u * x)) *
          Real.exp (-((T * u) ^ 2 / 2))) volume 0 1 := by
    rw [intervalIntegrable_iff]
    refine Integrable.of_bound
      (((((continuous_const.sub continuous_id).measurable.mul (by fun_prop)).add
        ((measurable_const.mul hD_meas).mul (by fun_prop))).mul (by fun_prop))).aestronglyMeasurable
      1 ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae_Ioo] with u hu hmem
    have hu' := hu hmem
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := ((hcs_bound s hs u).trans (prawitzImDiff_norm_le hu')).trans
      (by linarith [hu'.1] : 1 - (3 / 5 : ℝ) * u ≤ 1)
    have h2 : Real.exp (-((T * u) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    nlinarith [abs_nonneg ((1 - u) * Real.cos (T * u * x) +
      s * prawitzImDiff u * Real.sin (T * u * x)), Real.exp_pos (-((T * u) ^ 2 / 2))]
  have hgauss_part (K' : ℝ → ℂ) (s : ℝ) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
      (hreK : (K' u).re = 1 - u) (himK : (K' u).im = s * prawitzIm u) :
      (K' u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
        Complex.exp (-((T * u : ℂ) ^ 2 / 2))).re =
      s * ((1 / Real.pi) * (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) +
        ((1 - u) * Real.cos (T * u * x) + s * prawitzImDiff u * Real.sin (T * u * x)) *
          Real.exp (-((T * u) ^ 2 / 2)) := by
    have hexp_real : Complex.exp (-((T * u : ℂ) ^ 2 / 2)) =
        ((Real.exp (-((T * u) ^ 2 / 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_ang : Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) =
        Complex.exp (((-(T * u * x) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    rw [hexp_real, hexp_ang, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, hreK, himK]
    dsimp only [prawitzImDiff]
    field_simp [Real.pi_pos.ne', hu.1.ne']; ring
  have hgauss_tail := prawitz_gauss_tail_bound hT x
  have hupper_side : μ.real (Set.Iic x) - cdf (gaussianReal 0 1) x ≤
      (∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
        ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) +
      (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
        Real.exp (-((T * u) ^ 2 / 2))) +
      (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) := by
    have hint_e := hint_err_side prawitzComplexKernel hK_meas (fun _ ↦ rfl)
    have hint_r := hint_rem_side 1 (by norm_num)
    have hcongr : (∫ u in (0 : ℝ)..1,
        (prawitzComplexKernel u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          charFun μ (T * u)).re) =
        (∫ u in (0 : ℝ)..1, (prawitzComplexKernel u *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          (charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2)))).re) +
        (∫ u in (0 : ℝ)..1,
          (1 / Real.pi) * (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) +
        (∫ u in (0 : ℝ)..1,
          ((1 - u) * Real.cos (T * u * x) + 1 * prawitzImDiff u * Real.sin (T * u * x)) *
            Real.exp (-((T * u) ^ 2 / 2))) := by
      rw [← intervalIntegral.integral_add hint_e hint_sinc,
        ← intervalIntegral.integral_add (hint_e.add hint_sinc) hint_r]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_Ioo] with u hu hmem
      have hsplit : prawitzComplexKernel u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          charFun μ (T * u) =
        prawitzComplexKernel u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          (charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))) +
        prawitzComplexKernel u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          Complex.exp (-((T * u) ^ 2 / 2)) := by ring
      rw [hsplit, Complex.add_re,
        hgauss_part prawitzComplexKernel 1 u (hu hmem) rfl (by simp [prawitzComplexKernel])]
      ring
    have hb1 : (∫ u in (0 : ℝ)..1, (prawitzComplexKernel u *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
        (charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2)))).re) ≤
        ∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
          ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_e hint_err_norm fun u _ ↦ ?_
      refine (Complex.re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_mul,
        show -(Complex.I * ((T * u * x : ℝ) : ℂ)) = (((-(T * u * x) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hb2 : (∫ u in (0 : ℝ)..1,
        ((1 - u) * Real.cos (T * u * x) + 1 * prawitzImDiff u * Real.sin (T * u * x)) *
          Real.exp (-((T * u) ^ 2 / 2))) ≤
        ∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
          Real.exp (-((T * u) ^ 2 / 2)) :=
      intervalIntegral.integral_mono_on zero_le_one hint_r hint_rem_norm fun u _ ↦
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hcs_bound 1 (by norm_num) u))
          (Real.exp_pos _).le
    linarith [hIic_le, hcongr, hb1, hb2, (abs_le.mp hgauss_tail).2]
  have hlower_side : cdf (gaussianReal 0 1) x - μ.real (Set.Iio x) ≤
      (∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
        ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖) +
      (∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
        Real.exp (-((T * u) ^ 2 / 2))) +
      (1 / Real.pi) * (Real.exp (-(T ^ 2 / 2)) / T ^ 2) := by
    have hint_e := hint_err_side (fun u ↦ starRingEnd ℂ (prawitzComplexKernel u))
      (Complex.continuous_conj.measurable.comp hK_meas) (fun u ↦ RCLike.norm_conj _)
    have hint_r := hint_rem_side (-1) (by norm_num)
    have hcongr : (∫ u in (0 : ℝ)..1,
        (starRingEnd ℂ (prawitzComplexKernel u) *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          charFun μ (T * u)).re) =
        (∫ u in (0 : ℝ)..1, (starRingEnd ℂ (prawitzComplexKernel u) *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          (charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2)))).re) -
        (∫ u in (0 : ℝ)..1,
          (1 / Real.pi) * (Real.sin (T * u * x) / u) * Real.exp (-((T * u) ^ 2 / 2))) +
        (∫ u in (0 : ℝ)..1,
          ((1 - u) * Real.cos (T * u * x) + (-1) * prawitzImDiff u * Real.sin (T * u * x)) *
            Real.exp (-((T * u) ^ 2 / 2))) := by
      rw [← intervalIntegral.integral_sub hint_e hint_sinc,
        ← intervalIntegral.integral_add (hint_e.sub hint_sinc) hint_r]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_Ioo] with u hu hmem
      have hsplit : starRingEnd ℂ (prawitzComplexKernel u) *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) * charFun μ (T * u) =
        starRingEnd ℂ (prawitzComplexKernel u) *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          (charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))) +
        starRingEnd ℂ (prawitzComplexKernel u) *
          Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
          Complex.exp (-((T * u) ^ 2 / 2)) := by ring
      rw [hsplit, Complex.add_re,
        hgauss_part (fun u ↦ starRingEnd ℂ (prawitzComplexKernel u)) (-1) u (hu hmem)
          (by simp [prawitzComplexKernel]) (by simp [prawitzComplexKernel])]
      ring
    have hb1 : (∫ u in (0 : ℝ)..1, (starRingEnd ℂ (prawitzComplexKernel u) *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ))) *
        (charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2)))).re) ≤
        ∫ u in (0 : ℝ)..1, ‖prawitzComplexKernel u‖ *
          ‖charFun μ (T * u) - Complex.exp (-((T * u) ^ 2 / 2))‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_e hint_err_norm fun u _ ↦ ?_
      refine (Complex.re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj,
        show -(Complex.I * ((T * u * x : ℝ) : ℂ)) = (((-(T * u * x) : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hb2 : (∫ u in (0 : ℝ)..1,
        ((1 - u) * Real.cos (T * u * x) + (-1) * prawitzImDiff u * Real.sin (T * u * x)) *
          Real.exp (-((T * u) ^ 2 / 2))) ≤
        ∫ u in (0 : ℝ)..1, √((1 - u) ^ 2 + prawitzImDiff u ^ 2) *
          Real.exp (-((T * u) ^ 2 / 2)) :=
      intervalIntegral.integral_mono_on zero_le_one hint_r hint_rem_norm fun u _ ↦
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hcs_bound (-1) (by norm_num) u))
          (Real.exp_pos _).le
    linarith [hle_Iio, hcongr, hb1, hb2, (abs_le.mp hgauss_tail).1]
  have hmono : μ.real (Set.Iio x) ≤ μ.real (Set.Iic x) := measureReal_mono Set.Iio_subset_Iic_self
  exact ⟨abs_le.mpr ⟨by linarith, hupper_side⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Papers.arxiv_2401_15677.BerryEsseenAux
