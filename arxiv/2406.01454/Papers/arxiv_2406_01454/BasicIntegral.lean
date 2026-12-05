module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# One-Dimensional Quadratic-Quartic Integral and Series Expansions

This module formalizes Section 2 of Ariel Edery, *Two types of series expansions valid at strong
coupling* (`arXiv:2406.01454v1`), under standard Lean axioms:

1. One-dimensional real and complex Gaussian integrals and the `N`-dimensional real Gaussian
   integral with linear source term.
2. The basic quadratic-plus-quartic integral `I(a, λ) = ∫ exp(-a x² - λ x⁴) dx`, its
   integrability for all `a : ℝ` and `λ > 0`, and its closed-form representation via the modified
   Bessel function `Real.besselK (1 / 4) (a² / (8 λ))`.
3. The perturbative series `F₁(n)` obtained by expanding the quartic term in powers of `λ`,
   including its divergence (`|c_n| → ∞` and non-summability).
4. The strong-coupling series `F₂(n)` obtained by expanding the quadratic term, including the
   ratio-test limit `0`, absolute summability, and convergence to `I(a, λ)`.
5. The finite-cutoff integral and series `S(n, β)` in terms of the lower incomplete gamma
   function `TauCeti.lowerIncompleteGamma`, absolute convergence for all `λ : ℝ` (circumventing
   Dyson's argument, contrasted with non-integrability for `λ < 0`), the dual strong-coupling
   expansion, and the `β → ∞` weak-strong coupling duality.
-/

public section

namespace Papers.arxiv_2406_01454

open Filter MeasureTheory Set Topology
open scoped BigOperators Nat RealInnerProductSpace

/-! ### Auxiliary helpers -/

private lemma hasSum_pow_div_factorial_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  refine NormedSpace.expSeries_div_hasSum_exp_of_mem_ball (𝕂 := ℝ) x ?_
  simp [NormedSpace.expSeries_radius_eq_top]

private lemma tendsto_range_succ_exp_series (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), x ^ j / (j.factorial : ℝ))
      atTop (𝓝 (Real.exp x)) :=
  (hasSum_pow_div_factorial_real x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private lemma abs_sum_pow_div_factorial_le (y : ℝ) (N : ℕ) :
    |∑ j ∈ Finset.range N, y ^ j / (j.factorial : ℝ)| ≤ Real.exp |y| := by
  calc
    |∑ j ∈ Finset.range N, y ^ j / (j.factorial : ℝ)|
        ≤ ∑ j ∈ Finset.range N, |y ^ j / (j.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range N, |y| ^ j / (j.factorial : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < j.factorial)]
    _ ≤ Real.exp |y| := Real.sum_le_exp_of_nonneg (abs_nonneg y) N

private lemma integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (hg_even : ∀ x, g (-x) = g x)
    (hg_int : Integrable g) :
    ∫ x : ℝ, g x = 2 * ∫ x in Ioi (0 : ℝ), g x := by
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg_int
  rw [compl_Ioi] at hsplit
  have hneg : ∫ x in Iic (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g x := by
    simpa [hg_even] using (integral_comp_neg_Ioi (c := (0 : ℝ)) g).symm
  linarith

private lemma intervalIntegral_even_eq_two_mul {g : ℝ → ℝ} (hg_even : ∀ x, g (-x) = g x)
    (hg_cont : Continuous g) (β : ℝ) :
    ∫ x in (-β)..β, g x = 2 * ∫ x in (0 : ℝ)..β, g x := by
  have h1 : IntervalIntegrable g volume (-β) 0 := hg_cont.intervalIntegrable _ _
  have h2 : IntervalIntegrable g volume 0 β := hg_cont.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ x in (-β)..(0 : ℝ), g x = ∫ x in (0 : ℝ)..β, g x := by
    simpa [hg_even] using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := β) g).symm
  linarith

private lemma integrable_exp_neg_mul_even_pow_mul_even_pow {c : ℝ} (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    Integrable (fun x : ℝ ↦ Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k)) := by
  have hp : (0 : ℝ) < (2 * m : ℝ) := by positivity
  have hs : (-1 : ℝ) < (2 * k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hs hp hc).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    have h1 : x ^ (2 * (k : ℝ)) = x ^ (2 * k) := by rw [← Real.rpow_natCast]; simp [Nat.cast_mul]
    have h2 : x ^ (2 * (m : ℝ)) = x ^ (2 * m) := by rw [← Real.rpow_natCast]; simp [Nat.cast_mul]
    dsimp only
    rw [h1, h2, mul_comm]
  have hIio : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k)) (Iio 0) := by
    have h1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * (-x) ^ (2 * m)) * (-x) ^ (2 * k))
        (Iio 0) := by simpa [neg_Ioi] using hIoi.comp_neg
    refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp [pow_mul]
  have hcompl : IntegrableOn (fun x : ℝ ↦ Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k))
      ({(0 : ℝ)}ᶜ) := by
    rw [show ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 by
      ext x
      simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt]
    exact hIio.union hIoi
  rw [← integrableOn_univ]
  refine hcompl.congr_set_ae ?_
  rw [ae_eq_set]
  simp [measure_singleton]

private lemma integral_exp_neg_mul_even_pow_mul_even_pow {c : ℝ} (hc : 0 < c)
    {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∫ x : ℝ, Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k) =
      (1 / (m : ℝ)) * c ^ (-(((k : ℝ) + 1 / 2) / (m : ℝ))) *
        Real.Gamma (((k : ℝ) + 1 / 2) / (m : ℝ)) := by
  have hint := integrable_exp_neg_mul_even_pow_mul_even_pow hc hm k
  have heven : ∀ x : ℝ, Real.exp (-c * (-x) ^ (2 * m)) * (-x) ^ (2 * k) =
      Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k) := fun x ↦ by simp [pow_mul]
  rw [integral_even_eq_two_mul_Ioi heven hint]
  set p : ℝ := (2 * m : ℝ)
  set s : ℝ := ((k : ℝ) + 1 / 2) / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < p := by positivity
  have hs : 0 < s := by positivity
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ (1 / p) * (y ^ (s - 1) * Real.exp (-(c * y)))) hp
  have hcongr :
      ∫ x in Ioi (0 : ℝ), Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k) =
        ∫ x in Ioi (0 : ℝ),
          (p * x ^ (p - 1)) • ((1 / p) * ((x ^ p) ^ (s - 1) * Real.exp (-(c * x ^ p)))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    simp only [smul_eq_mul]
    have hexp : x ^ p = x ^ (2 * m) := by
      rw [show p = ((2 * m : ℕ) : ℝ) by simp [p], Real.rpow_natCast]
    have hpow : x ^ (p - 1) * (x ^ p) ^ (s - 1) = x ^ (2 * k) := by
      rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      have harg : p - 1 + p * (s - 1) = ((2 * k : ℕ) : ℝ) := by
        simp only [p, s, Nat.cast_mul, Nat.cast_ofNat]; field_simp; ring
      rw [harg, Real.rpow_natCast]
    calc
      Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k)
          = x ^ (2 * k) * Real.exp (-(c * x ^ p)) := by rw [hexp]; ring_nf
      _ = (x ^ (p - 1) * (x ^ p) ^ (s - 1)) * Real.exp (-(c * x ^ p)) := by rw [hpow]
      _ = p * x ^ (p - 1) * (1 / p * ((x ^ p) ^ (s - 1) * Real.exp (-(c * x ^ p)))) := by
            field_simp [hp.ne']
  rw [hcongr, hsub, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hc,
    show (1 / c) ^ s = c ^ (-s) by rw [one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le]]
  simp only [p]
  field_simp [hmR.ne']

private lemma intervalIntegral_exp_neg_mul_even_pow_mul_even_pow {c β : ℝ} (hc : 0 < c)
    (hβ : 0 ≤ β) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∫ x in (-β)..β, Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k) =
      (1 / (m : ℝ)) * c ^ (-(((k : ℝ) + 1 / 2) / (m : ℝ))) *
        TauCeti.lowerIncompleteGamma (((k : ℝ) + 1 / 2) / (m : ℝ)) (c * β ^ (2 * m)) := by
  have heven : ∀ x : ℝ, Real.exp (-c * (-x) ^ (2 * m)) * (-x) ^ (2 * k) =
      Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k) := fun x ↦ by simp [pow_mul]
  rw [intervalIntegral_even_eq_two_mul heven (by fun_prop) β]
  set s : ℝ := ((k : ℝ) + 1 / 2) / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := β) (f := fun x : ℝ ↦ c * x ^ (2 * m))
    (f' := fun x : ℝ ↦ (2 * m : ℝ) * c * x ^ (2 * m - 1))
    (g := fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) (by fun_prop)
    (fun x _ ↦ by
      simpa [mul_assoc, mul_left_comm, mul_comm, Nat.cast_mul] using
        (hasDerivAt_pow (2 * m) x).const_mul c)
    (fun x hx ↦ by
      rw [min_eq_left hβ, max_eq_right hβ] at hx
      have hx0 : 0 ≤ x := hx.1.le
      positivity)
  rw [show c * (0 : ℝ) ^ (2 * m) = 0 by rw [zero_pow (by omega), mul_zero],
    ← TauCeti.lowerIncompleteGamma_eq_integral (by positivity)] at hsub
  have hcongr :
      ∫ x in (0 : ℝ)..β,
          ((fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-t)) ∘ (fun x : ℝ ↦ c * x ^ (2 * m))) x *
            ((2 * m : ℝ) * c * x ^ (2 * m - 1)) =
        ((2 * m : ℝ) * c ^ s) * ∫ x in (0 : ℝ)..β, Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x _ hmem
    rw [Set.uIoc_of_le hβ] at hmem
    have hxpos : 0 < x := hmem.1
    simp only [Function.comp_apply]
    have hmul : (c * x ^ (2 * m)) ^ (s - 1) = c ^ (s - 1) * (x ^ (2 * m)) ^ (s - 1) :=
      Real.mul_rpow hc.le (by positivity)
    have hcpow : c ^ (s - 1) * c = c ^ s := by
      conv_rhs => rw [show s = (s - 1) + 1 by ring]
      rw [Real.rpow_add hc, Real.rpow_one]
    have hxpow : (x ^ (2 * m)) ^ (s - 1) * x ^ (2 * m - 1) = x ^ (2 * k) := by
      rw [← Real.rpow_natCast x (2 * m), ← Real.rpow_mul hxpos.le,
        ← Real.rpow_natCast x (2 * m - 1), ← Real.rpow_add hxpos]
      have harg : ((2 * m : ℕ) : ℝ) * (s - 1) + ((2 * m - 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        simp only [s, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        field_simp [hmR.ne']; ring
      rw [harg, Real.rpow_natCast]
    calc
      (c * x ^ (2 * m)) ^ (s - 1) * Real.exp (-(c * x ^ (2 * m))) *
          ((2 * m : ℝ) * c * x ^ (2 * m - 1))
          = (2 * m : ℝ) * (c ^ (s - 1) * c) * ((x ^ (2 * m)) ^ (s - 1) * x ^ (2 * m - 1)) *
              Real.exp (-c * x ^ (2 * m)) := by rw [hmul]; ring_nf
      _ = (2 * m : ℝ) * c ^ s * (Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k)) := by
            rw [hcpow, hxpow]; ring
  rw [hcongr] at hsub
  have hcpos : 0 < c ^ s := Real.rpow_pos_of_pos hc s
  rw [Real.rpow_neg hc.le s,
    show ∫ x in (0 : ℝ)..β, Real.exp (-c * x ^ (2 * m)) * x ^ (2 * k) =
      TauCeti.lowerIncompleteGamma s (c * β ^ (2 * m)) / ((2 * m : ℝ) * c ^ s) by
      rw [← hsub]; field_simp [hmR.ne', hcpos.ne']]
  field_simp [hmR.ne', hcpos.ne']

/-! ### Part 1: One-Dimensional and `N`-Dimensional Gaussian Integrals -/

/-- One-dimensional real Gaussian integral with a linear source term. -/
theorem integral_exp_neg_half_mul_sq_add {a : ℝ} (ha : 0 < a) (J : ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / 2) * a * x ^ 2 + J * x) =
      Real.sqrt (2 * Real.pi / a) * Real.exp (J ^ 2 / (2 * a)) := by
  have hsq : ∀ x : ℝ, Real.exp (-(1 / 2) * a * x ^ 2 + J * x) =
      Real.exp (-(a / 2) * (x - J / a) ^ 2) * Real.exp (J ^ 2 / (2 * a)) := fun x ↦ by
    rw [← Real.exp_add]; congr 1; field_simp [ha.ne']; ring
  simp_rw [hsq]
  rw [integral_mul_const, integral_sub_right_eq_self (fun x ↦ Real.exp (-(a / 2) * x ^ 2)) (J / a),
    integral_gaussian]
  congr 2; field_simp [ha.ne']

/-- One-dimensional complex Gaussian integral with a linear source term for `0 < a.re`. -/
theorem integral_cexp_neg_half_mul_sq_add {a : ℂ} (ha : 0 < a.re) (J : ℂ) :
    ∫ x : ℝ, Complex.exp (-(1 / 2) * a * (x : ℂ) ^ 2 + J * (x : ℂ)) =
      (2 * (Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) * Complex.exp (J ^ 2 / (2 * a)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb : (-(1 / 2 : ℂ) * a).re < 0 := by simp [ha]
  have h := integral_cexp_quadratic hb J 0
  have hcongr :
      (fun x : ℝ ↦ Complex.exp (-(1 / 2) * a * (x : ℂ) ^ 2 + J * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp ((-(1 / 2 : ℂ) * a) * (x : ℂ) ^ 2 + J * (x : ℂ) + 0) := by
    ext x; simp
  rw [hcongr, h]
  congr 1
  · congr 1; field_simp [ha0]
  · congr 1; field_simp [ha0]; ring

/-- Multi-dimensional real Gaussian integral with a symmetric positive-definite matrix `A`
and a linear source vector `J`. -/
theorem integral_exp_neg_half_quadForm_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (J : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2) * inner ℝ x (A.toEuclideanLin x) + inner ℝ J x) =
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) *
        Real.exp ((1 / 2) * inner ℝ J (A⁻¹.toEuclideanLin J)) := by
  set S : Matrix ι ι ℝ := A⁻¹
  set m : EuclideanSpace ℝ ι := S.toEuclideanLin J
  have hS : S.PosDef := hA.inv
  have hdetA : 0 < A.det := hA.det_pos
  have hunitA : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetA.ne'
  have hSinv : S⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A hunitA
  have hdetS : S.det = A.det⁻¹ := by simp [S, Matrix.det_nonsing_inv]
  have hAm : A.toEuclideanLin m = J := by
    simp only [m, S, Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply,
      ← Matrix.toLin_mul, Matrix.mul_nonsing_inv A hunitA, Matrix.toLin_one, LinearMap.id_apply]
  have hAsym : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hexp : ∀ x : EuclideanSpace ℝ ι,
      -(1 / 2) * inner ℝ x (A.toEuclideanLin x) + inner ℝ J x =
        -inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) / 2 +
          (1 / 2) * inner ℝ J (A⁻¹.toEuclideanLin J) := by
    intro x
    rw [hSinv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hAm,
      ← hAsym m x, hAm, real_inner_comm x J, real_inner_comm m J]
    ring
  have hpdf_int : ∫ x : EuclideanSpace ℝ ι,
      TauCeti.Probability.multivariateGaussianPDFReal m S x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable]
    have h1 : (ProbabilityTheory.multivariateGaussian m S) Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    simp only [TauCeti.Probability.multivariateGaussianPDF_def] at h1
    rw [h1]; simp
  have hconst :
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) = 1 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    rw [hdetS, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) hdetA.le,
      ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_mul h2pi.le,
      Real.inv_rpow hdetA.le, ← Real.rpow_neg hdetA.le,
      show A.det ^ (-(-(1 : ℝ) / 2)) = A.det ^ (1 / 2 : ℝ) by congr 1; ring]
    have h1 : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) * (1 / 2)) *
        (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2pi,
        show (Fintype.card ι : ℝ) * (1 / 2) + -(Fintype.card ι : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    have h3 : A.det ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hdetA _).ne'
    calc
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) * (1 / 2)) / A.det ^ (1 / 2 : ℝ) *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * A.det ^ (1 / 2 : ℝ))
          = (2 * Real.pi) ^ ((Fintype.card ι : ℝ) * (1 / 2)) *
              (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
              (A.det ^ (1 / 2 : ℝ) / A.det ^ (1 / 2 : ℝ)) := by ring
      _ = 1 := by rw [div_self h3, mul_one, h1]
  have hpoint : ∀ x : EuclideanSpace ℝ ι,
      Real.exp (-(1 / 2) * inner ℝ x (A.toEuclideanLin x) + inner ℝ J x) =
        (Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) *
          Real.exp ((1 / 2) * inner ℝ J (A⁻¹.toEuclideanLin J))) *
          TauCeti.Probability.multivariateGaussianPDFReal m S x := by
    intro x
    rw [hexp x, Real.exp_add, TauCeti.Probability.multivariateGaussianPDFReal_def]
    calc
      Real.exp (-inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) / 2) *
          Real.exp ((1 / 2) * inner ℝ J (A⁻¹.toEuclideanLin J))
          = 1 * Real.exp ((1 / 2) * inner ℝ J (A⁻¹.toEuclideanLin J)) *
              Real.exp (-inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) / 2) := by ring
      _ = (Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) *
            ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))) *
            Real.exp ((1 / 2) * inner ℝ J (A⁻¹.toEuclideanLin J)) *
            Real.exp (-inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) / 2) := by rw [hconst]
      _ = _ := by ring
  simp_rw [hpoint]
  rw [integral_const_mul, hpdf_int, mul_one]

/-! ### Part 2: Basic Quadratic-Quartic Integral and Modified Bessel Representation -/

/-- The one-dimensional quadratic-plus-quartic integral `∫ exp(-a x² - λ x⁴) dx`. -/
noncomputable def basicIntegral (a lam : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-a * x ^ 2 - lam * x ^ 4)

/-- Defining integral formula for `basicIntegral`. -/
theorem basicIntegral_def (a lam : ℝ) :
    basicIntegral a lam = ∫ x : ℝ, Real.exp (-a * x ^ 2 - lam * x ^ 4) := by rfl

/-- The quadratic-plus-quartic exponential integrand is Lebesgue integrable on `ℝ` for every
`a : ℝ` whenever `0 < lam`. -/
theorem integrable_exp_neg_quad_quartic {a lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 - lam * x ^ 4)) := by
  set C : ℝ := Real.exp ((1 - a) ^ 2 / (4 * lam))
  refine ((integrable_exp_neg_mul_sq one_pos).const_mul C).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ lam * (x ^ 2 - (1 - a) / (2 * lam)) ^ 2 := by positivity
  have hid : (1 - a) ^ 2 / (4 * lam) + -1 * x ^ 2 - (-a * x ^ 2 - lam * x ^ 4) =
      lam * (x ^ 2 - (1 - a) / (2 * lam)) ^ 2 := by field_simp [hlam.ne']; ring
  linarith

/-- Exact closed-form evaluation of `basicIntegral a lam` in terms of the modified Bessel
function of the second kind `Real.besselK`. -/
theorem basicIntegral_eq_besselK {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    basicIntegral a lam =
      (1 / 2) * Real.exp (a ^ 2 / (8 * lam)) * Real.sqrt (a / lam) *
        Real.besselK (1 / 4) (a ^ 2 / (8 * lam)) := by
  rw [basicIntegral_def]
  have hint := integrable_exp_neg_quad_quartic (a := a) hlam
  rw [integral_even_eq_two_mul_Ioi (fun x ↦ by ring_nf) hint]
  set c : ℝ := Real.sqrt (a / lam)
  set z : ℝ := a ^ 2 / (8 * lam)
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos ha hlam)
  have hc2 : c ^ 2 = a / lam := Real.sq_sqrt (div_pos ha hlam).le
  have hz : 0 < z := by positivity
  set f : ℝ → ℝ := fun t ↦ c * Real.sinh (t / 4)
  set f' : ℝ → ℝ := fun t ↦ (c / 4) * Real.cosh (t / 4)
  set g : ℝ → ℝ := fun x ↦ Real.exp (-a * x ^ 2 - lam * x ^ 4)
  have hcomp : ∀ t : ℝ, (g ∘ f) t * f' t =
      ((c / 4) * Real.exp z) * (Real.exp (-z * Real.cosh t) * Real.cosh ((1 / 4) * t)) := by
    intro t
    simp only [Function.comp_apply, g, f, f']
    have hexp : -a * (c * Real.sinh (t / 4)) ^ 2 - lam * (c * Real.sinh (t / 4)) ^ 4 =
        z + (-z * Real.cosh t) := by
      have hch : Real.cosh t = 1 + 8 * Real.sinh (t / 4) ^ 2 * (1 + Real.sinh (t / 4) ^ 2) := by
        have h1 : Real.cosh (t / 4) ^ 2 = 1 + Real.sinh (t / 4) ^ 2 := by
          linarith [Real.cosh_sq_sub_sinh_sq (t / 4)]
        have h2 := Real.sinh_two_mul (t / 4)
        have h3 : Real.cosh t = 1 + 2 * Real.sinh (2 * (t / 4)) ^ 2 := by
          conv_lhs => rw [show t = 2 * (2 * (t / 4)) by ring]
          rw [Real.cosh_two_mul, Real.cosh_sq']
          ring
        rw [h3, h2, show (2 * Real.sinh (t / 4) * Real.cosh (t / 4)) ^ 2 =
          4 * Real.sinh (t / 4) ^ 2 * Real.cosh (t / 4) ^ 2 by ring, h1]
        ring
      rw [show (c * Real.sinh (t / 4)) ^ 2 = c ^ 2 * Real.sinh (t / 4) ^ 2 by ring,
        show (c * Real.sinh (t / 4)) ^ 4 = (c ^ 2) ^ 2 * Real.sinh (t / 4) ^ 4 by ring, hc2, hch]
      simp only [z]; field_simp [hlam.ne']; ring
    rw [hexp, Real.exp_add, show t / 4 = (1 / 4) * t by ring]
    ring
  have hft : Tendsto f atTop atTop := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / 4) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num) tendsto_id
    have hsinh : Tendsto Real.sinh atTop atTop := by
      have hlb : ∀ᶠ u : ℝ in atTop, Real.exp u / 2 - 1 ≤ Real.sinh u := by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
        rw [Real.sinh_eq]
        linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
      exact tendsto_atTop_mono' atTop hlb
        ((Real.tendsto_exp_atTop.atTop_div_const (by norm_num)).atTop_add tendsto_const_nhds)
    exact (hsinh.comp hdiv).const_mul_atTop hc
  have hsub := MeasureTheory.integral_comp_mul_deriv_Ioi (a := (0 : ℝ)) (f := f) (f' := f') (g := g)
    (by fun_prop) hft
    (fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u / 4) (1 / 4 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (4 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.sinh (u / 4)) (Real.cosh (t / 4) * (1 / 4)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sinh (t / 4)).comp t h1
      exact (by simpa [f, f', mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
        h2.const_mul c : HasDerivAt f (f' t) t).hasDerivWithinAt)
    (by fun_prop) hint.integrableOn
    (by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact Integrable.congr
        ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh (1 / 4) hz).const_mul
          ((c / 4) * Real.exp z))
        (Filter.Eventually.of_forall fun t ↦ (hcomp t).symm))
  rw [show f 0 = 0 by simp [f]] at hsub
  rw [← hsub]
  simp_rw [hcomp]
  rw [integral_const_mul, ← Real.besselK_def]
  ring

/-! ### Part 3: Perturbative Series `F₁(n)` (Asymptotic / Divergent) -/

/-- The `j`-th term of the perturbative series in powers of `λ`. -/
noncomputable def quarticSeriesTerm (a lam : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j / (j.factorial : ℝ) * (lam / a ^ 2) ^ j * a ^ (-(1 / 2 : ℝ)) *
    Real.Gamma (1 / 2 + 2 * (j : ℝ))

/-- Defining formula for `quarticSeriesTerm`. -/
theorem quarticSeriesTerm_def (a lam : ℝ) (j : ℕ) :
    quarticSeriesTerm a lam j =
      (-1 : ℝ) ^ j / (j.factorial : ℝ) * (lam / a ^ 2) ^ j * a ^ (-(1 / 2 : ℝ)) *
        Real.Gamma (1 / 2 + 2 * (j : ℝ)) := by rfl

/-- Partial sum `F₁(n)` of the perturbative series up to order `n`. -/
noncomputable def quarticSeriesPartial (a lam : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), quarticSeriesTerm a lam j

/-- Defining formula for `quarticSeriesPartial`. -/
theorem quarticSeriesPartial_def (a lam : ℝ) (n : ℕ) :
    quarticSeriesPartial a lam n =
      ∑ j ∈ Finset.range (n + 1), quarticSeriesTerm a lam j := by rfl

private lemma integral_exp_neg_mul_sq_mul_pow_even {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ x : ℝ, Real.exp (-a * x ^ 2) * x ^ (2 * k) =
      a ^ (-((k : ℝ) + 1 / 2)) * Real.Gamma ((k : ℝ) + 1 / 2) := by
  simpa using integral_exp_neg_mul_even_pow_mul_even_pow ha Nat.one_pos k

/-- Integral representation of the perturbative partial sum `F₁(n)`. -/
theorem quarticSeriesPartial_eq_integral {a lam : ℝ} (ha : 0 < a) (n : ℕ) :
    quarticSeriesPartial a lam n =
      ∫ x : ℝ, Real.exp (-a * x ^ 2) *
        ∑ j ∈ Finset.range (n + 1), (-lam * x ^ 4) ^ j / (j.factorial : ℝ) := by
  rw [quarticSeriesPartial_def]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ x : ℝ, Real.exp (-a * x ^ 2) * ((-lam * x ^ 4) ^ j / (j.factorial : ℝ)) =
        ((-lam) ^ j / (j.factorial : ℝ)) * (Real.exp (-a * x ^ 2) * x ^ (2 * (2 * j))) := fun x ↦ by
      rw [mul_pow, ← pow_mul, show 4 * j = 2 * (2 * j) by ring]; ring
    simp_rw [hterm]
    rw [integral_const_mul, integral_exp_neg_mul_sq_mul_pow_even ha (2 * j), quarticSeriesTerm_def]
    have ha_pow : a ^ (-(((2 * j : ℕ) : ℝ) + 1 / 2)) = ((a ^ 2) ^ j)⁻¹ * a ^ (-(1 / 2 : ℝ)) := by
      rw [show -(((2 * j : ℕ) : ℝ) + 1 / 2) = -(((2 * j : ℕ) : ℝ)) + -(1 / 2 : ℝ) by ring,
        Real.rpow_add ha, Real.rpow_neg ha.le, Real.rpow_natCast, pow_mul]
    rw [ha_pow, neg_eq_neg_one_mul, mul_pow, div_pow,
      show ((2 * j : ℕ) : ℝ) + 1 / 2 = 1 / 2 + 2 * (j : ℝ) by push_cast; ring]
    ring
  · intro j _
    have hterm :
        (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * ((-lam * x ^ 4) ^ j / (j.factorial : ℝ))) =
          fun x : ℝ ↦ ((-lam) ^ j / (j.factorial : ℝ)) *
            (Real.exp (-a * x ^ 2) * x ^ (2 * (2 * j))) := by
      ext x; rw [mul_pow, ← pow_mul, show 4 * j = 2 * (2 * j) by ring]; ring
    rw [hterm]
    exact (integrable_exp_neg_mul_even_pow_mul_even_pow ha Nat.one_pos (2 * j)).const_mul _

/-- The magnitudes of the perturbative series terms diverge to `+∞`. -/
theorem tendsto_abs_quarticSeriesTerm_atTop {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Tendsto (fun n : ℕ ↦ |quarticSeriesTerm a lam n|) atTop atTop := by
  set c : ℕ → ℝ := fun n ↦ |quarticSeriesTerm a lam n|
  have hc_eq : ∀ n : ℕ, c n = (1 / (n.factorial : ℝ)) * (lam / a ^ 2) ^ n *
      a ^ (-(1 / 2 : ℝ)) * Real.Gamma (1 / 2 + 2 * (n : ℝ)) := fun n ↦ by
    simp only [c, quarticSeriesTerm_def, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow]
    rw [abs_of_pos (by positivity : (0 : ℝ) < n.factorial), abs_of_pos hlam, abs_of_pos ha,
      abs_of_pos (Real.rpow_pos_of_pos ha _), abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by
    rw [hc_eq]
    have := Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 / 2 + 2 * (n : ℝ))
    have := Real.rpow_pos_of_pos ha (-(1 / 2 : ℝ))
    positivity
  have hstep : ∀ n : ℕ, c (n + 1) =
      ((lam / a ^ 2) * (2 * (n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) * c n := by
    intro n
    rw [hc_eq (n + 1), hc_eq n]
    have hg1 : Real.Gamma (1 / 2 + 2 * ((n + 1 : ℕ) : ℝ)) =
        (2 * (n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1 / 2) * Real.Gamma (1 / 2 + 2 * (n : ℝ)) := by
      rw [show 1 / 2 + 2 * ((n + 1 : ℕ) : ℝ) = (2 * (n : ℝ) + 3 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity),
        show (2 * (n : ℝ) + 3 / 2) = (2 * (n : ℝ) + 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by positivity),
        show 2 * (n : ℝ) + 1 / 2 = 1 / 2 + 2 * (n : ℝ) by ring]
      ring
    rw [hg1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos n)).ne',
      (show (n : ℝ) + 1 ≠ 0 by positivity)]
  obtain ⟨N, hN⟩ := exists_nat_gt (a ^ 2 / lam)
  have hdoub : ∀ n : ℕ, N ≤ n → 2 * c n ≤ c (n + 1) := by
    intro n hn
    rw [hstep n]
    have hnN : a ^ 2 / lam < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
    have h1 : 1 < (lam / a ^ 2) * (n : ℝ) := by
      have := mul_lt_mul_of_pos_left hnN (div_pos hlam (sq_pos_of_pos ha))
      rwa [show (lam / a ^ 2) * (a ^ 2 / lam) = 1 by field_simp [ha.ne', hlam.ne']] at this
    have hratio : 2 ≤ (lam / a ^ 2) * (2 * (n : ℝ) + 3 / 2) * (2 * (n : ℝ) + 1 / 2) /
        ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [div_pos hlam (sq_pos_of_pos ha)]
    exact mul_le_mul_of_nonneg_right hratio (hc_pos n).le
  have hpow : ∀ k : ℕ, (2 : ℝ) ^ k * c N ≤ c (N + k) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      calc
        (2 : ℝ) ^ (k + 1) * c N = 2 * ((2 : ℝ) ^ k * c N) := by ring
        _ ≤ 2 * c (N + k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ c (N + k + 1) := hdoub (N + k) (Nat.le_add_right N k)
  have hlb : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (n - N) * c N ≤ c n := by
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simpa [Nat.add_sub_of_le hn] using hpow (n - N)
  have hsub : Tendsto (fun n : ℕ ↦ n - N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + N, fun n hn ↦ by omega⟩
  exact tendsto_atTop_mono' atTop hlb
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hsub).atTop_mul_const
      (hc_pos N))

/-- The perturbative series in powers of `λ` is not summable for any `a > 0` and `λ > 0`. -/
theorem not_summable_quarticSeriesTerm {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ¬ Summable (quarticSeriesTerm a lam) := by
  intro hsum
  have h0 : Tendsto (fun n : ℕ ↦ |quarticSeriesTerm a lam n|) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.abs
  have hlt := h0.eventually (Iio_mem_nhds one_pos)
  have hge := (tendsto_abs_quarticSeriesTerm_atTop ha hlam).eventually
    (Filter.eventually_ge_atTop 1)
  obtain ⟨n, h1, h2⟩ := (hlt.and hge).exists
  linarith

/-! ### Part 4: Strong-Coupling Series `F₂(n)` (Absolutely Convergent) -/

/-- The `j`-th term of the strong-coupling series obtained by expanding the quadratic term. -/
noncomputable def quadraticSeriesTerm (a lam : ℝ) (j : ℕ) : ℝ :=
  (-1 : ℝ) ^ j / (j.factorial : ℝ) * (a ^ 2 / lam) ^ ((j : ℝ) / 2) *
    (1 / (2 * lam ^ (1 / 4 : ℝ))) * Real.Gamma (1 / 4 + (j : ℝ) / 2)

/-- Defining formula for `quadraticSeriesTerm`. -/
theorem quadraticSeriesTerm_def (a lam : ℝ) (j : ℕ) :
    quadraticSeriesTerm a lam j =
      (-1 : ℝ) ^ j / (j.factorial : ℝ) * (a ^ 2 / lam) ^ ((j : ℝ) / 2) *
        (1 / (2 * lam ^ (1 / 4 : ℝ))) * Real.Gamma (1 / 4 + (j : ℝ) / 2) := by rfl

/-- Partial sum `F₂(n)` of the strong-coupling series up to order `n`. -/
noncomputable def quadraticSeriesPartial (a lam : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), quadraticSeriesTerm a lam j

/-- Defining formula for `quadraticSeriesPartial`. -/
theorem quadraticSeriesPartial_def (a lam : ℝ) (n : ℕ) :
    quadraticSeriesPartial a lam n =
      ∑ j ∈ Finset.range (n + 1), quadraticSeriesTerm a lam j := by rfl

/-- Even quartic-exponential moments `∫ exp(-λ x⁴) x^{2j} dx` in terms of `Real.Gamma`. -/
theorem integral_exp_neg_mul_pow_four_mul_pow_even {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    ∫ x : ℝ, Real.exp (-lam * x ^ 4) * x ^ (2 * j) =
      (1 / 2) * lam ^ (-((2 * (j : ℝ) + 1) / 4)) * Real.Gamma (1 / 4 + (j : ℝ) / 2) := by
  have h := integral_exp_neg_mul_even_pow_mul_even_pow hlam (by norm_num : 0 < 2) j
  have h1 : -(((j : ℝ) + 1 / 2) / (2 : ℕ)) = -((2 * (j : ℝ) + 1) / 4) := by push_cast; ring
  have h2 : (((j : ℝ) + 1 / 2) / (2 : ℕ)) = 1 / 4 + (j : ℝ) / 2 := by push_cast; ring
  rw [show (2 * 2 : ℕ) = 4 by norm_num, h1, h2] at h
  simpa using h

private lemma quadraticSeriesTerm_eq_neg_pow {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) (j : ℕ) :
    quadraticSeriesTerm a lam j =
      (-a) ^ j / (2 * (j.factorial : ℝ)) * lam ^ (-((j : ℝ) / 2) - 1 / 4) *
        Real.Gamma (1 / 4 + (j : ℝ) / 2) := by
  rw [quadraticSeriesTerm_def]
  have hrpow : (a ^ 2 / lam) ^ ((j : ℝ) / 2) = a ^ j * lam ^ (-((j : ℝ) / 2)) := by
    rw [Real.div_rpow (sq_nonneg a) hlam.le, div_eq_mul_inv, ← Real.rpow_neg hlam.le]
    congr 1
    rcases ha.eq_or_lt with rfl | hpos
    · rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [zero_pow (by norm_num), Real.zero_rpow (by positivity), zero_pow hj]
    · rw [← Real.rpow_natCast a 2, ← Real.rpow_mul hpos.le,
        show ((2 : ℕ) : ℝ) * ((j : ℝ) / 2) = (j : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hlam_comb : lam ^ (-((j : ℝ) / 2)) * (1 / (2 * lam ^ (1 / 4 : ℝ))) =
      (1 / 2) * lam ^ (-((j : ℝ) / 2) - 1 / 4) := by
    rw [show -((j : ℝ) / 2) - 1 / 4 = -((j : ℝ) / 2) + -(1 / 4 : ℝ) by ring,
      Real.rpow_add hlam, Real.rpow_neg hlam.le (1 / 4 : ℝ)]
    ring
  rw [hrpow, neg_eq_neg_one_mul a, mul_pow]
  calc
    (-1 : ℝ) ^ j / (j.factorial : ℝ) * (a ^ j * lam ^ (-((j : ℝ) / 2))) *
        (1 / (2 * lam ^ (1 / 4 : ℝ))) * Real.Gamma (1 / 4 + (j : ℝ) / 2)
        = (-1 : ℝ) ^ j * a ^ j / (j.factorial : ℝ) *
            (lam ^ (-((j : ℝ) / 2)) * (1 / (2 * lam ^ (1 / 4 : ℝ)))) *
            Real.Gamma (1 / 4 + (j : ℝ) / 2) := by ring
    _ = _ := by rw [hlam_comb]; ring

/-- Integral representation of the strong-coupling partial sum `F₂(n)` for `0 ≤ a` and `0 < lam`. -/
theorem quadraticSeriesPartial_eq_integral {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) (n : ℕ) :
    quadraticSeriesPartial a lam n =
      ∫ x : ℝ, Real.exp (-lam * x ^ 4) *
        ∑ j ∈ Finset.range (n + 1), (-a * x ^ 2) ^ j / (j.factorial : ℝ) := by
  rw [quadraticSeriesPartial_def]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ x : ℝ, Real.exp (-lam * x ^ 4) * ((-a * x ^ 2) ^ j / (j.factorial : ℝ)) =
        ((-a) ^ j / (j.factorial : ℝ)) * (Real.exp (-lam * x ^ 4) * x ^ (2 * j)) := fun x ↦ by
      rw [mul_pow, ← pow_mul]; ring
    simp_rw [hterm]
    rw [integral_const_mul, integral_exp_neg_mul_pow_four_mul_pow_even hlam j,
      quadraticSeriesTerm_eq_neg_pow ha hlam j,
      show -((2 * (j : ℝ) + 1) / 4) = -((j : ℝ) / 2) - 1 / 4 by ring]
    ring
  · intro j _
    have hterm :
        (fun x : ℝ ↦ Real.exp (-lam * x ^ 4) * ((-a * x ^ 2) ^ j / (j.factorial : ℝ))) =
          fun x : ℝ ↦ ((-a) ^ j / (j.factorial : ℝ)) *
            (Real.exp (-lam * x ^ 4) * x ^ (2 * j)) := by
      ext x; rw [mul_pow, ← pow_mul]; ring
    rw [hterm]
    exact (integrable_exp_neg_mul_even_pow_mul_even_pow hlam (by norm_num : 0 < 2) j).const_mul _

/-- The ratio of consecutive terms in the strong-coupling series tends to `0`. -/
theorem tendsto_abs_quadraticSeriesTerm_ratio {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Tendsto
      (fun n : ℕ ↦ |quadraticSeriesTerm a lam (n + 1) / quadraticSeriesTerm a lam n|)
      atTop (𝓝 0) := by
  have hbound : ∀ n : ℕ, |quadraticSeriesTerm a lam (n + 1) / quadraticSeriesTerm a lam n| ≤
      (a ^ 2 / lam) ^ (1 / 2 : ℝ) / Real.sqrt ((n : ℝ) + 1) := by
    intro n
    set x : ℝ := 1 / 4 + (n : ℝ) / 2
    have hx : 0 < x := by positivity
    have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
    have hGx' : 0 < Real.Gamma (x + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hratio : |quadraticSeriesTerm a lam (n + 1) / quadraticSeriesTerm a lam n| =
        (1 / ((n : ℝ) + 1)) * (a ^ 2 / lam) ^ (1 / 2 : ℝ) *
          (Real.Gamma (x + 1 / 2) / Real.Gamma x) := by
      rw [quadraticSeriesTerm_def, quadraticSeriesTerm_def,
        show 1 / 4 + ((n + 1 : ℕ) : ℝ) / 2 = x + 1 / 2 by simp [x]; ring]
      have hal : 0 < a ^ 2 / lam := by positivity
      have hlam4 : 0 < 2 * lam ^ (1 / 4 : ℝ) := by positivity
      rw [show (a ^ 2 / lam) ^ (((n + 1 : ℕ) : ℝ) / 2) =
            (a ^ 2 / lam) ^ ((n : ℝ) / 2) * (a ^ 2 / lam) ^ (1 / 2 : ℝ) by
          rw [← Real.rpow_add hal]; congr 1; push_cast; ring,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have halp : (a ^ 2 / lam) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hal _).ne'
      have hpm : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hsimp :
          (-1 : ℝ) ^ (n + 1) / (((n : ℝ) + 1) * (n.factorial : ℝ)) *
              ((a ^ 2 / lam) ^ ((n : ℝ) / 2) * (a ^ 2 / lam) ^ (1 / 2 : ℝ)) *
              (1 / (2 * lam ^ (1 / 4 : ℝ))) * Real.Gamma (x + 1 / 2) /
            ((-1 : ℝ) ^ n / (n.factorial : ℝ) * (a ^ 2 / lam) ^ ((n : ℝ) / 2) *
              (1 / (2 * lam ^ (1 / 4 : ℝ))) * Real.Gamma x) =
            -((1 / ((n : ℝ) + 1)) * (a ^ 2 / lam) ^ (1 / 2 : ℝ) *
              (Real.Gamma (x + 1 / 2) / Real.Gamma x)) := by
        rw [show (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) by ring]
        field_simp [hfac, hn1, halp, hlam4.ne', hGx.ne', hpm]
      rw [hsimp, abs_neg, abs_of_pos (by positivity)]
    have hlogconv : Real.Gamma (x + 1 / 2) ≤ Real.sqrt x * Real.Gamma x := by
      have hc := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
        hx (by positivity : 0 < x + 1) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      rw [show (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (x + 1) = x + 1 / 2 by ring,
        Real.Gamma_add_one hx.ne', Real.mul_rpow hx.le hGx.le,
        ← Real.sqrt_eq_rpow x, ← Real.sqrt_eq_rpow (Real.Gamma x)] at hc
      have hsqG : Real.sqrt (Real.Gamma x) * Real.sqrt (Real.Gamma x) = Real.Gamma x :=
        Real.mul_self_sqrt hGx.le
      nlinarith
    have hGdiv : Real.Gamma (x + 1 / 2) / Real.Gamma x ≤ Real.sqrt ((n : ℝ) + 1) :=
      ((div_le_iff₀ hGx).mpr hlogconv).trans (Real.sqrt_le_sqrt (by simp only [x]; linarith))
    rw [hratio]
    calc
      1 / ((n : ℝ) + 1) * (a ^ 2 / lam) ^ (1 / 2 : ℝ) * (Real.Gamma (x + 1 / 2) / Real.Gamma x)
          ≤ 1 / ((n : ℝ) + 1) * (a ^ 2 / lam) ^ (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) + 1) := by gcongr
      _ = (a ^ 2 / lam) ^ (1 / 2 : ℝ) / Real.sqrt ((n : ℝ) + 1) := by
            have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
              Real.mul_self_sqrt (by positivity)
            have hsn : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hsn]; linarith
  refine squeeze_zero (fun n ↦ abs_nonneg _) hbound ?_
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.div_atTop hsqrt

/-- The strong-coupling series is absolutely summable for every `a : ℝ` and `0 < lam`. -/
theorem summable_abs_quadraticSeriesTerm (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun j : ℕ ↦ |quadraticSeriesTerm a lam j|) := by
  by_cases ha0 : a = 0
  · subst ha0
    refine summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by simpa using hj
    rw [quadraticSeriesTerm_def, zero_pow (by norm_num), zero_div, Real.zero_rpow (by positivity)]
    simp
  · have ha : 0 < |a| := abs_pos.mpr ha0
    have heq : ∀ j : ℕ, |quadraticSeriesTerm a lam j| = |quadraticSeriesTerm |a| lam j| :=
      fun j ↦ by simp [quadraticSeriesTerm_def, sq_abs]
    simp_rw [heq]
    obtain ⟨N, hN⟩ := ((tendsto_abs_quadraticSeriesTerm_ratio ha hlam).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    have hstep : ∀ k : ℕ, |quadraticSeriesTerm |a| lam (N + k)| ≤
        (1 / 2 : ℝ) ^ k * |quadraticSeriesTerm |a| lam N| := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hlt := hN (N + k) (Nat.le_add_right N k)
        have hne : quadraticSeriesTerm |a| lam (N + k) ≠ 0 := by
          rw [quadraticSeriesTerm_def]
          refine mul_ne_zero (mul_ne_zero (mul_ne_zero
            (div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
            (Real.rpow_pos_of_pos (by positivity) _).ne') (by positivity))
            (Real.Gamma_pos_of_pos (by positivity)).ne'
        rw [abs_div, div_lt_iff₀ (abs_pos.mpr hne)] at hlt
        calc
          |quadraticSeriesTerm |a| lam (N + (k + 1))|
              = |quadraticSeriesTerm |a| lam (N + k + 1)| := by ring_nf
          _ ≤ (1 / 2 : ℝ) * |quadraticSeriesTerm |a| lam (N + k)| := hlt.le
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * |quadraticSeriesTerm |a| lam N|) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * |quadraticSeriesTerm |a| lam N| := by ring
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ by rw [add_comm]; exact hstep k)
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right _)

/-- The strong-coupling series converges unconditionally to `basicIntegral a lam`. -/
theorem hasSum_quadraticSeriesTerm {a lam : ℝ} (ha : 0 ≤ a) (hlam : 0 < lam) :
    HasSum (quadraticSeriesTerm a lam) (basicIntegral a lam) := by
  rw [(summable_abs_quadraticSeriesTerm a hlam).of_abs.hasSum_iff_tendsto_nat]
  have hshift :
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), quadraticSeriesTerm a lam j)
        atTop (𝓝 (basicIntegral a lam)) := by
    simp_rw [← quadraticSeriesPartial_def, quadraticSeriesPartial_eq_integral ha hlam,
      basicIntegral_def]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun x : ℝ ↦ Real.exp (-(-a) * x ^ 2 - lam * x ^ 4))
      (fun n ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (integrable_exp_neg_quad_quartic (a := -a) hlam)
      (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have habs := abs_sum_pow_div_factorial_le (-a * x ^ 2) (n + 1)
      rw [show |-a * x ^ 2| = a * x ^ 2 by rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]]
        at habs
      calc
        Real.exp (-lam * x ^ 4) *
            |∑ j ∈ Finset.range (n + 1), (-a * x ^ 2) ^ j / (j.factorial : ℝ)|
            ≤ Real.exp (-lam * x ^ 4) * Real.exp (a * x ^ 2) :=
              mul_le_mul_of_nonneg_left habs (Real.exp_nonneg _)
        _ = Real.exp (-(-a) * x ^ 2 - lam * x ^ 4) := by rw [← Real.exp_add]; congr 1; ring
    · have hlim := (tendsto_range_succ_exp_series (-a * x ^ 2)).const_mul (Real.exp (-lam * x ^ 4))
      rw [← Real.exp_add, show -lam * x ^ 4 + -a * x ^ 2 = -a * x ^ 2 - lam * x ^ 4 by ring] at hlim
      exact hlim
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-! ### Part 5: Cutoff Series, Weak-Strong Coupling Duality, and Dyson's Argument -/

/-- Power-series representation of the lower incomplete gamma function for `0 < z` and `0 ≤ α`. -/
theorem hasSum_lowerIncompleteGamma {z α : ℝ} (hz : 0 < z) (hα : 0 ≤ α) :
    HasSum
      (fun p : ℕ ↦ (-1 : ℝ) ^ p * α ^ (z + (p : ℝ)) / ((p.factorial : ℝ) * (z + (p : ℝ))))
      (TauCeti.lowerIncompleteGamma z α) := by
  rcases hα.eq_or_lt with rfl | hαpos
  · rw [TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right z le_rfl]
    have hzero : (fun p : ℕ ↦
        (-1 : ℝ) ^ p * (0 : ℝ) ^ (z + (p : ℝ)) / ((p.factorial : ℝ) * (z + (p : ℝ)))) = 0 := by
      ext p; rw [Real.zero_rpow (by positivity)]; simp
    rw [hzero]; exact hasSum_zero
  · set term : ℕ → ℝ :=
      fun p ↦ (-1 : ℝ) ^ p * α ^ (z + (p : ℝ)) / ((p.factorial : ℝ) * (z + (p : ℝ)))
    have hsum_abs : Summable (fun p : ℕ ↦ |term p|) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
        ((hasSum_pow_div_factorial_real α).summable.mul_left (α ^ z / z))
      simp only [term, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [abs_of_pos (Real.rpow_pos_of_pos hαpos _),
        abs_of_pos (by positivity : (0 : ℝ) < p.factorial),
        abs_of_pos (by positivity : (0 : ℝ) < z + (p : ℝ)),
        Real.rpow_add hαpos, Real.rpow_natCast]
      have hzp : z ≤ z + (p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
      calc
        α ^ z * α ^ p / ((p.factorial : ℝ) * (z + (p : ℝ)))
            ≤ α ^ z * α ^ p / ((p.factorial : ℝ) * z) := by gcongr
        _ = α ^ z / z * (α ^ p / (p.factorial : ℝ)) := by ring
    rw [hsum_abs.of_abs.hasSum_iff_tendsto_nat, TauCeti.lowerIncompleteGamma_eq_integral hα,
      intervalIntegral.integral_of_le hα]
    have hpart : ∀ N : ℕ, ∑ p ∈ Finset.range N, term p =
        ∫ t in Ioc (0 : ℝ) α,
          t ^ (z - 1) * ∑ p ∈ Finset.range N, (-t) ^ p / (p.factorial : ℝ) := by
      intro N
      rw [← intervalIntegral.integral_of_le hα]
      simp_rw [Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hcongr : ∫ t in (0 : ℝ)..α, t ^ (z - 1) * ((-t) ^ p / (p.factorial : ℝ)) =
            ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * ∫ t in (0 : ℝ)..α, t ^ (z + (p : ℝ) - 1) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with t _ ht
          rw [Set.uIoc_of_le hα] at ht
          rw [neg_eq_neg_one_mul t, mul_pow, ← Real.rpow_natCast t p,
            show z + (p : ℝ) - 1 = (z - 1) + (p : ℝ) by ring, Real.rpow_add ht.1]
          ring
        rw [hcongr, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < z + (p : ℝ) - 1)),
          show z + (p : ℝ) - 1 + 1 = z + (p : ℝ) by ring,
          Real.zero_rpow (by positivity), sub_zero]
        simp only [term]
        rw [div_mul_div_comm]
      · intro p _
        have hint : IntervalIntegrable
            (fun t : ℝ ↦ ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * t ^ (z + (p : ℝ) - 1)) volume 0 α :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα] at hint ⊢
        refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
        dsimp only
        rw [neg_eq_neg_one_mul t, mul_pow, ← Real.rpow_natCast t p,
          show z + (p : ℝ) - 1 = (z - 1) + (p : ℝ) by ring, Real.rpow_add ht.1]
        ring
    simp_rw [hpart]
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (z - 1) * Real.exp α) (Ioc 0 α) := by
      have hr := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := α)
        (by linarith : (-1 : ℝ) < z - 1)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hα] at hr
      exact hr.mul_const (Real.exp α)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun t : ℝ ↦ t ^ (z - 1) * Real.exp α)
      (fun N ↦ ContinuousOn.aestronglyMeasurable
        ((ContinuousOn.rpow_const (s := Ioc 0 α) continuousOn_id
          fun t ht ↦ Or.inl ht.1.ne').mul (by fun_prop : Continuous _).continuousOn)
        measurableSet_Ioc)
      hdom
      (fun N ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t _ ↦
        (hasSum_pow_div_factorial_real (-t)).tendsto_sum_nat.const_mul (t ^ (z - 1))))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 _)]
    have habs : |∑ p ∈ Finset.range N, (-t) ^ p / (p.factorial : ℝ)| ≤ Real.exp α := by
      have h1 := abs_sum_pow_div_factorial_le (-t) N
      rw [abs_neg, abs_of_pos ht.1] at h1
      exact h1.trans (Real.exp_le_exp.mpr ht.2)
    exact mul_le_mul_of_nonneg_left habs (Real.rpow_pos_of_pos ht.1 _).le

/-- The quadratic-plus-quartic integral restricted to the finite symmetric cutoff `[-β, β]`. -/
noncomputable def cutoffIntegral (a lam β : ℝ) : ℝ :=
  ∫ x in (-β)..β, Real.exp (-a * x ^ 2 - lam * x ^ 4)

/-- Defining formula for `cutoffIntegral`. -/
theorem cutoffIntegral_def (a lam β : ℝ) :
    cutoffIntegral a lam β = ∫ x in (-β)..β, Real.exp (-a * x ^ 2 - lam * x ^ 4) := by rfl

/-- The `j`-th term of the cutoff series in powers of `λ` involving the lower incomplete gamma
function. -/
noncomputable def cutoffSeriesTerm (a lam β : ℝ) (j : ℕ) : ℝ :=
  (-lam) ^ j / (j.factorial : ℝ) * a ^ (-(2 * (j : ℝ)) - 1 / 2) *
    TauCeti.lowerIncompleteGamma (2 * (j : ℝ) + 1 / 2) (a * β ^ 2)

/-- Defining formula for `cutoffSeriesTerm`. -/
theorem cutoffSeriesTerm_def (a lam β : ℝ) (j : ℕ) :
    cutoffSeriesTerm a lam β j =
      (-lam) ^ j / (j.factorial : ℝ) * a ^ (-(2 * (j : ℝ)) - 1 / 2) *
        TauCeti.lowerIncompleteGamma (2 * (j : ℝ) + 1 / 2) (a * β ^ 2) := by rfl

/-- Partial sum `S(n, β)` of the cutoff series up to order `n`. -/
noncomputable def cutoffSeriesPartial (a lam β : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), cutoffSeriesTerm a lam β j

/-- Defining formula for `cutoffSeriesPartial`. -/
theorem cutoffSeriesPartial_def (a lam β : ℝ) (n : ℕ) :
    cutoffSeriesPartial a lam β n =
      ∑ j ∈ Finset.range (n + 1), cutoffSeriesTerm a lam β j := by rfl

/-- Integral representation of the cutoff partial sum `S(n, β)`. -/
theorem cutoffSeriesPartial_eq_integral {a lam β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) (n : ℕ) :
    cutoffSeriesPartial a lam β n =
      ∫ x in (-β)..β, Real.exp (-a * x ^ 2) *
        ∑ j ∈ Finset.range (n + 1), (-lam * x ^ 4) ^ j / (j.factorial : ℝ) := by
  rw [cutoffSeriesPartial_def]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : ∀ x : ℝ, Real.exp (-a * x ^ 2) * ((-lam * x ^ 4) ^ j / (j.factorial : ℝ)) =
        ((-lam) ^ j / (j.factorial : ℝ)) * (Real.exp (-a * x ^ 2) * x ^ (2 * (2 * j))) := fun x ↦ by
      rw [mul_pow, ← pow_mul, show 4 * j = 2 * (2 * j) by ring]; ring
    simp_rw [hterm]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg_mul_even_pow_mul_even_pow ha hβ Nat.one_pos (2 * j),
      cutoffSeriesTerm_def,
      show -((((2 * j : ℕ) : ℝ) + 1 / 2) / (1 : ℕ)) = -(2 * (j : ℝ)) - 1 / 2 by push_cast; ring,
      show (((2 * j : ℕ) : ℝ) + 1 / 2) / (1 : ℕ) = 2 * (j : ℝ) + 1 / 2 by push_cast; ring]
    simp [mul_assoc]
  · intro j _; exact (by fun_prop : Continuous _).intervalIntegrable _ _

private lemma lowerIncompleteGamma_le_rpow_div {z α : ℝ} (hz : 0 < z) (hα : 0 ≤ α) :
    TauCeti.lowerIncompleteGamma z α ≤ α ^ z / z := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hα]
  have hle : ∫ t in (0 : ℝ)..α, t ^ (z - 1) * Real.exp (-t) ≤ ∫ t in (0 : ℝ)..α, t ^ (z - 1) := by
    refine intervalIntegral.integral_mono_on hα
      (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 α)
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) fun t ht ↦ ?_
    nlinarith [Real.exp_le_one_iff.mpr (by linarith [ht.1] : -t ≤ 0), Real.rpow_nonneg ht.1 (z - 1)]
  have hpow : ∫ t in (0 : ℝ)..α, t ^ (z - 1) = α ^ z / z := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < z - 1)),
      show z - 1 + 1 = z by ring, Real.zero_rpow hz.ne', sub_zero]
  linarith

/-- The cutoff series is absolutely summable for all `lam : ℝ` (including `lam < 0`),
whenever `0 < a` and `0 ≤ β`. -/
theorem summable_abs_cutoffSeriesTerm {a : ℝ} (ha : 0 < a) (lam : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Summable (fun j : ℕ ↦ |cutoffSeriesTerm a lam β j|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_)
    ((hasSum_pow_div_factorial_real (|lam| * β ^ 4)).summable.mul_left (2 * β))
  rw [cutoffSeriesTerm_def, abs_mul, abs_mul, abs_div, abs_pow, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < j.factorial),
    abs_of_pos (Real.rpow_pos_of_pos ha _),
    abs_of_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _)]
  have hz : (0 : ℝ) < 2 * (j : ℝ) + 1 / 2 := by positivity
  have hgam := lowerIncompleteGamma_le_rpow_div hz (by positivity : 0 ≤ a * β ^ 2)
  have hpow : a ^ (-(2 * (j : ℝ)) - 1 / 2) * (a * β ^ 2) ^ (2 * (j : ℝ) + 1 / 2) =
      β * (β ^ 4) ^ j := by
    rw [Real.mul_rpow ha.le (sq_nonneg β), ← mul_assoc, ← Real.rpow_add ha,
      show -(2 * (j : ℝ)) - 1 / 2 + (2 * (j : ℝ) + 1 / 2) = 0 by ring, Real.rpow_zero, one_mul]
    rcases hβ.eq_or_lt with rfl | hβpos
    · rw [zero_pow (by norm_num), Real.zero_rpow hz.ne', zero_mul]
    · rw [← Real.rpow_natCast β 2, ← Real.rpow_mul hβpos.le,
        show ((2 : ℕ) : ℝ) * (2 * (j : ℝ) + 1 / 2) = ((4 * j + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, pow_succ, pow_mul]; ring
  have hdiv : a ^ (-(2 * (j : ℝ)) - 1 / 2) *
      TauCeti.lowerIncompleteGamma (2 * (j : ℝ) + 1 / 2) (a * β ^ 2) ≤ 2 * β * (β ^ 4) ^ j := by
    calc
      a ^ (-(2 * (j : ℝ)) - 1 / 2) *
          TauCeti.lowerIncompleteGamma (2 * (j : ℝ) + 1 / 2) (a * β ^ 2)
          ≤ a ^ (-(2 * (j : ℝ)) - 1 / 2) * ((a * β ^ 2) ^ (2 * (j : ℝ) + 1 / 2) /
              (2 * (j : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_left hgam (Real.rpow_pos_of_pos ha _).le
      _ = β * (β ^ 4) ^ j / (2 * (j : ℝ) + 1 / 2) := by rw [← mul_div_assoc, hpow]
      _ ≤ β * (β ^ 4) ^ j / (1 / 2) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) j]
      _ = 2 * β * (β ^ 4) ^ j := by ring
  calc
    |lam| ^ j / (j.factorial : ℝ) * a ^ (-(2 * (j : ℝ)) - 1 / 2) *
        TauCeti.lowerIncompleteGamma (2 * (j : ℝ) + 1 / 2) (a * β ^ 2)
        = |lam| ^ j / (j.factorial : ℝ) * (a ^ (-(2 * (j : ℝ)) - 1 / 2) *
            TauCeti.lowerIncompleteGamma (2 * (j : ℝ) + 1 / 2) (a * β ^ 2)) := by ring
    _ ≤ |lam| ^ j / (j.factorial : ℝ) * (2 * β * (β ^ 4) ^ j) := by gcongr
    _ = 2 * β * ((|lam| * β ^ 4) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring

/-- The cutoff series converges unconditionally to `cutoffIntegral a lam β` for all `lam : ℝ`
(including negative `lam`), demonstrating how finite integration limits circumvent Dyson's
argument. -/
theorem hasSum_cutoffSeriesTerm {a : ℝ} (ha : 0 < a) (lam : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    HasSum (cutoffSeriesTerm a lam β) (cutoffIntegral a lam β) := by
  rw [(summable_abs_cutoffSeriesTerm ha lam hβ).of_abs.hasSum_iff_tendsto_nat]
  have hle : -β ≤ β := by linarith
  have hshift :
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), cutoffSeriesTerm a lam β j)
        atTop (𝓝 (cutoffIntegral a lam β)) := by
    simp_rw [← cutoffSeriesPartial_def, cutoffSeriesPartial_eq_integral ha hβ, cutoffIntegral_def,
      intervalIntegral.integral_of_le hle]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (bound := fun _ : ℝ ↦ Real.exp (|lam| * β ^ 4))
      (fun n ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
      (integrableOn_const (by simp))
      (fun n ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-a * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hx4 : x ^ 4 ≤ β ^ 4 := by
        have hsq : x ^ 2 ≤ β ^ 2 := by
          nlinarith [abs_le.mpr ⟨hx.1.le, hx.2⟩, sq_abs x, abs_nonneg x]
        nlinarith [sq_nonneg x, sq_nonneg β]
      have habs : |∑ j ∈ Finset.range (n + 1), (-lam * x ^ 4) ^ j / (j.factorial : ℝ)| ≤
          Real.exp (|lam| * β ^ 4) := by
        have h1 := abs_sum_pow_div_factorial_le (-lam * x ^ 4) (n + 1)
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)] at h1
        exact h1.trans (Real.exp_le_exp.mpr (by gcongr))
      nlinarith [Real.exp_nonneg (-a * x ^ 2), Real.exp_nonneg (|lam| * β ^ 4)]
    · have hlim := (tendsto_range_succ_exp_series (-lam * x ^ 4)).const_mul (Real.exp (-a * x ^ 2))
      rw [← Real.exp_add, show -a * x ^ 2 + -lam * x ^ 4 = -a * x ^ 2 - lam * x ^ 4 by ring] at hlim
      exact hlim
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Dyson's divergence phenomenon: on the full real line, `exp(-a x² - λ x⁴)` fails to be
integrable whenever `λ < 0`, regardless of how small `|λ|` is. -/
theorem not_integrable_exp_neg_quad_quartic_of_neg (a : ℝ) {lam : ℝ} (hlam : lam < 0) :
    ¬ Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 - lam * x ^ 4)) := by
  intro hint
  let R : ℝ := |a| / (-lam) + 1
  have hpos : 0 < -lam := neg_pos.mpr hlam
  have hR1 : 1 ≤ R := by
    have : 0 ≤ |a| / (-lam) := div_nonneg (abs_nonneg a) hpos.le
    dsimp [R]; linarith
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici R) := by
    refine hint.integrableOn.mono' aestronglyMeasurable_const
      ((ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_))
    have hxR : R ≤ x := hx
    have hx1 : 1 ≤ x := le_trans hR1 hxR
    have hx2 : R ≤ x ^ 2 := by nlinarith
    have hlamR : |a| ≤ (-lam) * R := by
      dsimp [R]; rw [mul_add, mul_div_cancel₀ _ hpos.ne']; linarith
    have h1 : |a| ≤ (-lam) * x ^ 2 := le_trans hlamR (mul_le_mul_of_nonneg_left hx2 hpos.le)
    have h2 : |a| * x ^ 2 ≤ (-lam) * x ^ 4 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
      linarith [show (-lam) * x ^ 2 * x ^ 2 = (-lam) * x ^ 4 by ring]
    have hax : a * x ^ 2 ≤ |a| * x ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg x)
    rw [Real.norm_of_nonneg zero_le_one]
    exact Real.one_le_exp (by linarith)
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · norm_num at h0
  · simp [Real.volume_Ici] at hfin

/-- Resummation of the inner `j`-series in the double expansion of the cutoff integral into a
lower incomplete gamma function at argument `β⁴ λ`. -/
theorem hasSum_inner_j_sum {lam β : ℝ} (hlam : 0 < lam) (hβ : 0 ≤ β) (p : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (-lam) ^ j / (j.factorial : ℝ) *
          (β ^ (4 * j + 1 + 2 * p) / (2 * (j : ℝ) + 1 / 2 + (p : ℝ))))
      ((1 / 2) * lam ^ (-((p : ℝ) / 2) - 1 / 4) *
        TauCeti.lowerIncompleteGamma ((p : ℝ) / 2 + 1 / 4) (β ^ 4 * lam)) := by
  set z : ℝ := (p : ℝ) / 2 + 1 / 4
  have hz : 0 < z := by positivity
  have h := (hasSum_lowerIncompleteGamma hz (by positivity : 0 ≤ β ^ 4 * lam)).mul_left
    ((1 / 2) * lam ^ (-((p : ℝ) / 2) - 1 / 4))
  refine h.congr_fun fun j ↦ ?_
  rcases hβ.eq_or_lt with rfl | hβpos
  · rw [zero_pow (by omega), zero_div, mul_zero, zero_pow (by norm_num), zero_mul,
      Real.zero_rpow (by positivity)]
    simp
  · have hden : 2 * (z + (j : ℝ)) = 2 * (j : ℝ) + 1 / 2 + (p : ℝ) := by simp [z]; ring
    have hpow : lam ^ (-((p : ℝ) / 2) - 1 / 4) * (β ^ 4 * lam) ^ (z + (j : ℝ)) =
        lam ^ j * β ^ (4 * j + 1 + 2 * p) := by
      rw [Real.mul_rpow (by positivity) hlam.le]
      have hlam_comb : lam ^ (-((p : ℝ) / 2) - 1 / 4) * lam ^ (z + (j : ℝ)) = lam ^ j := by
        rw [← Real.rpow_add hlam, show -((p : ℝ) / 2) - 1 / 4 + (z + (j : ℝ)) = (j : ℝ) by
          simp [z]; ring, Real.rpow_natCast]
      have hβ_comb : (β ^ 4) ^ (z + (j : ℝ)) = β ^ (4 * j + 1 + 2 * p) := by
        rw [← Real.rpow_natCast β 4, ← Real.rpow_mul hβpos.le,
          show ((4 : ℕ) : ℝ) * (z + (j : ℝ)) = ((4 * j + 1 + 2 * p : ℕ) : ℝ) by
            simp only [z]; push_cast; ring, Real.rpow_natCast]
      calc
        lam ^ (-((p : ℝ) / 2) - 1 / 4) * ((β ^ 4) ^ (z + (j : ℝ)) * lam ^ (z + (j : ℝ)))
            = (lam ^ (-((p : ℝ) / 2) - 1 / 4) * lam ^ (z + (j : ℝ))) *
                (β ^ 4) ^ (z + (j : ℝ)) := by ring
        _ = lam ^ j * β ^ (4 * j + 1 + 2 * p) := by rw [hlam_comb, hβ_comb]
    rw [neg_eq_neg_one_mul lam, mul_pow, ← hden]
    have h1 : (j.factorial : ℝ) ≠ 0 := by positivity
    have h2 : z + (j : ℝ) ≠ 0 := by positivity
    have hlhs : 1 / 2 * lam ^ (-((p : ℝ) / 2) - 1 / 4) *
        ((-1 : ℝ) ^ j * (β ^ 4 * lam) ^ (z + (j : ℝ)) / ((j.factorial : ℝ) * (z + (j : ℝ)))) =
        1 / 2 * ((-1 : ℝ) ^ j * (lam ^ j * β ^ (4 * j + 1 + 2 * p)) /
          ((j.factorial : ℝ) * (z + (j : ℝ)))) := by
      rw [← hpow]; ring
    rw [hlhs]
    field_simp [h1, h2]

/-- Dual expansion of `cutoffIntegral a lam β` in inverse powers of `λ` with lower incomplete
gamma coefficients at argument `β⁴ λ`. -/
theorem hasSum_cutoffIntegral_dual {a lam β : ℝ} (hlam : 0 < lam) (hβ : 0 ≤ β) :
    HasSum
      (fun p : ℕ ↦
        (-a) ^ p / (2 * (p.factorial : ℝ)) * lam ^ (-((p : ℝ) / 2) - 1 / 4) *
          TauCeti.lowerIncompleteGamma ((p : ℝ) / 2 + 1 / 4) (β ^ 4 * lam))
      (cutoffIntegral a lam β) := by
  set term : ℕ → ℝ := fun p ↦ (-a) ^ p / (2 * (p.factorial : ℝ)) *
    lam ^ (-((p : ℝ) / 2) - 1 / 4) *
    TauCeti.lowerIncompleteGamma ((p : ℝ) / 2 + 1 / 4) (β ^ 4 * lam)
  have hsum_abs : Summable (fun p : ℕ ↦ |term p|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun p ↦ ?_)
      ((hasSum_pow_div_factorial_real (|a| * β ^ 2)).summable.mul_left (2 * β))
    simp only [term, abs_mul, abs_div, abs_pow, abs_neg]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < p.factorial),
      abs_of_pos (Real.rpow_pos_of_pos hlam _),
      abs_of_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _)]
    have hz : (0 : ℝ) < (p : ℝ) / 2 + 1 / 4 := by positivity
    have hgam := lowerIncompleteGamma_le_rpow_div hz (by positivity : 0 ≤ β ^ 4 * lam)
    have hpow : lam ^ (-((p : ℝ) / 2) - 1 / 4) * (β ^ 4 * lam) ^ ((p : ℝ) / 2 + 1 / 4) =
        β * (β ^ 2) ^ p := by
      rw [Real.mul_rpow (by positivity) hlam.le]
      have hlam_comb : lam ^ (-((p : ℝ) / 2) - 1 / 4) * lam ^ ((p : ℝ) / 2 + 1 / 4) = 1 := by
        rw [← Real.rpow_add hlam, show -((p : ℝ) / 2) - 1 / 4 + ((p : ℝ) / 2 + 1 / 4) = 0 by ring,
          Real.rpow_zero]
      rcases hβ.eq_or_lt with rfl | hβpos
      · rw [zero_pow (by norm_num), Real.zero_rpow hz.ne', zero_mul, mul_zero, zero_mul]
      · have hβ_comb : (β ^ 4) ^ ((p : ℝ) / 2 + 1 / 4) = β * (β ^ 2) ^ p := by
          rw [← Real.rpow_natCast β 4, ← Real.rpow_mul hβpos.le,
            show ((4 : ℕ) : ℝ) * ((p : ℝ) / 2 + 1 / 4) = ((2 * p + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, pow_succ, pow_mul]; ring
        calc
          lam ^ (-((p : ℝ) / 2) - 1 / 4) *
              ((β ^ 4) ^ ((p : ℝ) / 2 + 1 / 4) * lam ^ ((p : ℝ) / 2 + 1 / 4))
              = (lam ^ (-((p : ℝ) / 2) - 1 / 4) * lam ^ ((p : ℝ) / 2 + 1 / 4)) *
                  (β ^ 4) ^ ((p : ℝ) / 2 + 1 / 4) := by ring
          _ = β * (β ^ 2) ^ p := by rw [hlam_comb, one_mul, hβ_comb]
    have hdiv : lam ^ (-((p : ℝ) / 2) - 1 / 4) *
        TauCeti.lowerIncompleteGamma ((p : ℝ) / 2 + 1 / 4) (β ^ 4 * lam) ≤ 4 * β * (β ^ 2) ^ p := by
      calc
        lam ^ (-((p : ℝ) / 2) - 1 / 4) *
            TauCeti.lowerIncompleteGamma ((p : ℝ) / 2 + 1 / 4) (β ^ 4 * lam)
            ≤ lam ^ (-((p : ℝ) / 2) - 1 / 4) *
                ((β ^ 4 * lam) ^ ((p : ℝ) / 2 + 1 / 4) / ((p : ℝ) / 2 + 1 / 4)) :=
              mul_le_mul_of_nonneg_left hgam (Real.rpow_pos_of_pos hlam _).le
        _ = β * (β ^ 2) ^ p / ((p : ℝ) / 2 + 1 / 4) := by rw [← mul_div_assoc, hpow]
        _ ≤ β * (β ^ 2) ^ p / (1 / 4) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) p]
        _ = 4 * β * (β ^ 2) ^ p := by ring
    calc
      |a| ^ p / (2 * (p.factorial : ℝ)) * lam ^ (-((p : ℝ) / 2) - 1 / 4) *
          TauCeti.lowerIncompleteGamma ((p : ℝ) / 2 + 1 / 4) (β ^ 4 * lam)
          = |a| ^ p / (2 * (p.factorial : ℝ)) * (lam ^ (-((p : ℝ) / 2) - 1 / 4) *
              TauCeti.lowerIncompleteGamma ((p : ℝ) / 2 + 1 / 4) (β ^ 4 * lam)) := by ring
      _ ≤ |a| ^ p / (2 * (p.factorial : ℝ)) * (4 * β * (β ^ 2) ^ p) := by gcongr
      _ = 2 * β * ((|a| * β ^ 2) ^ p / (p.factorial : ℝ)) := by rw [mul_pow]; ring
  rw [hsum_abs.of_abs.hasSum_iff_tendsto_nat]
  have hpart : ∀ N : ℕ, ∑ p ∈ Finset.range N, term p =
      ∫ x in (-β)..β, Real.exp (-lam * x ^ 4) *
        ∑ p ∈ Finset.range N, (-a * x ^ 2) ^ p / (p.factorial : ℝ) := by
    intro N
    simp_rw [Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hterm : ∀ x : ℝ, Real.exp (-lam * x ^ 4) * ((-a * x ^ 2) ^ p / (p.factorial : ℝ)) =
          ((-a) ^ p / (p.factorial : ℝ)) * (Real.exp (-lam * x ^ 4) * x ^ (2 * p)) := fun x ↦ by
        rw [mul_pow, ← pow_mul]; ring
      simp_rw [hterm]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_exp_neg_mul_even_pow_mul_even_pow hlam hβ (by norm_num : 0 < 2) p,
        show -(((p : ℝ) + 1 / 2) / (2 : ℕ)) = -((p : ℝ) / 2) - 1 / 4 by push_cast; ring,
        show (((p : ℝ) + 1 / 2) / (2 : ℕ)) = (p : ℝ) / 2 + 1 / 4 by push_cast; ring,
        mul_comm lam (β ^ 4)]
      simp only [term]; ring
    · intro p _; exact (by fun_prop : Continuous _).intervalIntegrable _ _
  have hle : -β ≤ β := by linarith
  simp_rw [hpart, cutoffIntegral_def, intervalIntegral.integral_of_le hle]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (bound := fun _ : ℝ ↦ Real.exp (|a| * β ^ 2))
    (fun N ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (integrableOn_const (by simp))
    (fun N ↦ (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-lam * x ^ 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x ^ 2)])
    have hx2 : x ^ 2 ≤ β ^ 2 := by
      nlinarith [abs_le.mpr ⟨hx.1.le, hx.2⟩, sq_abs x, abs_nonneg x]
    have habs : |∑ p ∈ Finset.range N, (-a * x ^ 2) ^ p / (p.factorial : ℝ)| ≤
        Real.exp (|a| * β ^ 2) := by
      have h1 := abs_sum_pow_div_factorial_le (-a * x ^ 2) N
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg x)] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by gcongr))
    nlinarith [Real.exp_nonneg (-lam * x ^ 4), Real.exp_nonneg (|a| * β ^ 2)]
  · have hlim := (hasSum_pow_div_factorial_real (-a * x ^ 2)).tendsto_sum_nat.const_mul
      (Real.exp (-lam * x ^ 4))
    rw [← Real.exp_add, show -lam * x ^ 4 + -a * x ^ 2 = -a * x ^ 2 - lam * x ^ 4 by ring] at hlim
    exact hlim

/-- As the cutoff `β → ∞`, the finite-interval integral `cutoffIntegral a lam β` converges to
`basicIntegral a lam`. -/
theorem tendsto_cutoffIntegral_atTop {a lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun β : ℝ ↦ cutoffIntegral a lam β) atTop (𝓝 (basicIntegral a lam)) := by
  rw [basicIntegral_def]
  exact MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_exp_neg_quad_quartic (a := a) hlam) tendsto_neg_atTop_atBot tendsto_id

/-- Weak-strong coupling duality: as `β → ∞`, the resummed weak-coupling cutoff series
`∑' j, cutoffSeriesTerm a lam β j` converges to the strong-coupling series
`∑' p, quadraticSeriesTerm a lam p`, which equals the exact modified Bessel representation. -/
theorem weak_strong_coupling_duality {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Tendsto (fun β : ℝ ↦ ∑' j : ℕ, cutoffSeriesTerm a lam β j) atTop
        (𝓝 (∑' p : ℕ, quadraticSeriesTerm a lam p)) ∧
      (∑' p : ℕ, quadraticSeriesTerm a lam p) =
        (1 / 2) * Real.exp (a ^ 2 / (8 * lam)) * Real.sqrt (a / lam) *
          Real.besselK (1 / 4) (a ^ 2 / (8 * lam)) := by
  have hF2 : (∑' p : ℕ, quadraticSeriesTerm a lam p) = basicIntegral a lam :=
    (hasSum_quadraticSeriesTerm ha.le hlam).tsum_eq
  refine ⟨?_, hF2.trans (basicIntegral_eq_besselK ha hlam)⟩
  rw [hF2]
  refine (tendsto_cutoffIntegral_atTop (a := a) hlam).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with β hβ
  exact (hasSum_cutoffSeriesTerm ha lam hβ).tsum_eq.symm

end Papers.arxiv_2406_01454

end
