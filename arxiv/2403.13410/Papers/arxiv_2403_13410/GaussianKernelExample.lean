module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Remark 2.1 Gaussian-Combination Kernel and Support Erratum

This module establishes the analytical properties of the higher-order Gaussian-combination kernel
$K_m(x) = \sum_{j=1}^{m+1} \binom{m+1}{j} (-1)^{j+1} \frac{1}{j} w(x/j)$ from Remark 2.1
(`eq:24`–`eq:25`):

1. `Papers.«arxiv-2403.13410».gaussianCombKernel_moments`: vanishing moments
   $\int_{-\infty}^{+\infty} x^k K_m(x)\,dx = 0$ for $1 \le k \le m$.
2. `Papers.«arxiv-2403.13410».kernelFourier_gaussianCombKernel`: exact Fourier transform
   $K_m^{ft}(p) = \sum_{j=1}^{m+1} \binom{m+1}{j} (-1)^{j+1} e^{-j^2 p^2 / 2}$ (`eq:25`).
3. `Papers.«arxiv-2403.13410».gaussianCombKernel_fourier_integrability`: integrability of $K_m$
   and weighted $L^1$/$L^2$ integrability of $K_m^{ft}$ and $(K_m^{ft})'$.
4. `Papers.«arxiv-2403.13410».not_assumptionA_gaussianCombKernel` and
   `Papers.«arxiv-2403.13410».not_assumptionALiteral_gaussianCombKernel`: refutation of compact
   $[-1, 1]$ support for `gaussianCombKernel m`.

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Remark 2.1 (`eq:24`–`eq:25`,
  lines 167–183).

## Formalization notes

- Remark 2.1 states that `gaussianCombKernel m` satisfies `Assumption A`, whereas `K_m` has full
  support on $\mathbb{R}$ and fails compact $[-1, 1]$ support for every $m \ge 0$; see
  `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter
open scoped Topology

section Remark21

private lemma integrable_finset_sum_local {E : Type*} [NormedAddCommGroup E]
    (s : Finset ℕ) (F : ℕ → ℝ → E) (hF : ∀ j ∈ s, Integrable (F j) volume) :
    Integrable (fun x : ℝ ↦ ∑ j ∈ s, F j x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hF' : ∀ j ∈ s, Integrable (F j) volume :=
      fun j hj ↦ hF j (Finset.mem_insert.mpr (Or.inr hj))
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih hF')

private lemma integral_finset_sum_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ℕ) (F : ℕ → ℝ → E) (hF : ∀ j ∈ s, Integrable (F j) volume) :
    (∫ x : ℝ, ∑ j ∈ s, F j x) = ∑ j ∈ s, ∫ x : ℝ, F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hF' : ∀ j ∈ s, Integrable (F j) volume :=
      fun j hj ↦ hF j (Finset.mem_insert.mpr (Or.inr hj))
    have hsum_int : Integrable (fun x : ℝ ↦ ∑ j ∈ s, F j x) volume :=
      integrable_finset_sum_local s F hF'
    simp only [Finset.sum_insert ha]
    rw [integral_add (hF a (Finset.mem_insert_self a s)) hsum_int, ih hF']

private lemma sum_choose_alt_pow_eq_zero (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∑ j ∈ Finset.Icc 1 (m + 1),
      (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ) ^ k) = 0 := by
  let P : ℕ → Polynomial ℝ := fun r ↦ ∑ j ∈ Finset.range (m + 2),
    Polynomial.C ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j * (j : ℝ) ^ r) * Polynomial.X ^ j
  have hP0 : P 0 = (1 - Polynomial.X) ^ (m + 1) := by
    rw [show (1 - Polynomial.X : Polynomial ℝ) = (-Polynomial.X) + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnegX : (-Polynomial.X : Polynomial ℝ) ^ j =
        Polynomial.C ((-1 : ℝ) ^ j) * Polynomial.X ^ j := by
      rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← map_pow]
    rw [hnegX, one_pow, mul_one, pow_zero, mul_one]
    simp only [map_mul, map_natCast]
    ring
  have hPsucc : ∀ r : ℕ, P (r + 1) = Polynomial.X * (P r).derivative := by
    intro r
    dsimp only [P]
    rw [Polynomial.derivative_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    rcases j with _ | j
    · simp
    · simp only [Nat.cast_succ, map_mul, map_natCast, map_pow, map_neg, map_one, pow_succ,
        Nat.add_sub_cancel]
      ring
  have hdvd : ∀ r ≤ m, (1 - Polynomial.X) ^ (m + 1 - r) ∣ P r := by
    intro r hr
    induction r with
    | zero => rw [hP0, Nat.sub_zero]
    | succ r ih =>
      obtain ⟨Q, hQ⟩ := ih (Nat.le_of_succ_le hr)
      have hsub : m + 1 - r = (m - r) + 1 := by omega
      have hsub' : m + 1 - (r + 1) = m - r := by omega
      rw [hPsucc, hQ, Polynomial.derivative_mul, Polynomial.derivative_pow,
        Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
        zero_sub, hsub]
      refine ⟨Polynomial.X * (-(((m - r + 1 : ℕ) : ℝ) • Q) +
        (1 - Polynomial.X) * Q.derivative), ?_⟩
      simp only [Nat.add_sub_cancel]
      rw [hsub', pow_succ]
      have hsmul : (((m - r + 1 : ℕ) : ℝ) • Q) =
          Polynomial.C ((m - r + 1 : ℕ) : ℝ) * Q := by
        rw [Polynomial.C_mul']
      rw [hsmul]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
      ring
  have hev : (P k).eval 1 = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd k hkm
    have hk_sub : m + 1 - k = (m - k) + 1 := by omega
    rw [hQ, hk_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow (Nat.succ_ne_zero _), zero_mul]
  have hev_sum : (P k).eval 1 = ∑ j ∈ Finset.range (m + 2),
      (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j * (j : ℝ) ^ k := by
    change Polynomial.evalRingHom (1 : ℝ) (P k) = _
    dsimp only [P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [hev_sum, Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ (m + 1))] at hev
  have h0 : (Nat.choose (m + 1) 0 : ℝ) * (-1 : ℝ) ^ 0 * ((0 : ℕ) : ℝ) ^ k = 0 := by
    simp [zero_pow (by omega : k ≠ 0)]
  have hico : Finset.Ico 1 (m + 1).succ = Finset.Icc 1 (m + 1) := rfl
  rw [h0, zero_add, hico] at hev
  calc (∑ j ∈ Finset.Icc 1 (m + 1),
        (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ) ^ k)
      = -∑ j ∈ Finset.Icc 1 (m + 1),
          (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ j * (j : ℝ) ^ k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]; ring
    _ = 0 := by rw [hev, neg_zero]

private lemma integrable_rpow_abs_mul_exp_neg_half_sq {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun p : ℝ ↦ |p| ^ s * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) volume := by
  have hi : IntegrableOn (fun p : ℝ ↦ p ^ s * Real.exp (-(1 / 2 : ℝ) * p ^ 2))
      (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)
  have hpos : IntegrableOn (fun p : ℝ ↦ |p| ^ s * Real.exp (-(1 / 2 : ℝ) * p ^ 2))
      (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hi.congr_fun (fun p hp ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos (Set.mem_Ioi.mp hp)]
  have hneg : IntegrableOn (fun p : ℝ ↦ |p| ^ s * Real.exp (-(1 / 2 : ℝ) * p ^ 2))
      (Set.Iio 0) volume := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding,
      show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) by ext p; simp]
    refine hi.congr_fun (fun p hp ↦ ?_) measurableSet_Ioi
    have hp0 : 0 < p := Set.mem_Ioi.mp hp
    simp [abs_of_pos hp0]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hneg, hpos⟩

private lemma integrable_pow_mul_stdGaussianDensity (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * stdGaussianDensity x) volume := by
  have hmeas : Measurable fun x : ℝ ↦ x ^ k * stdGaussianDensity x := by
    rw [show stdGaussianDensity = fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
      from funext stdGaussianDensity_def]
    fun_prop
  refine (integrable_rpow_abs_mul_exp_neg_half_sq (s := (k : ℝ)) (Nat.cast_nonneg k)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹ |>.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [stdGaussianDensity_def, Real.norm_eq_abs, abs_mul, abs_pow, abs_div,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have h_eq : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by congr 1; ring
  rw [h_eq, Real.rpow_natCast]
  linarith [le_refl ((Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2))),
    show (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
      |x| ^ k * (Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (2 * Real.pi)) by ring]

/-- Vanishing moments of order $1 \le k \le m$ for the Remark 2.1 Gaussian-combination kernel:
$\int_{-\infty}^{+\infty} x^k K_m(x)\,dx = 0$. -/
theorem gaussianCombKernel_moments (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (∫ x : ℝ, x ^ k * gaussianCombKernel m x) = 0 := by
  have hbase := integrable_pow_mul_stdGaussianDensity k
  have hterm_int : ∀ j ∈ Finset.Icc 1 (m + 1),
      Integrable (fun x : ℝ ↦
        ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
          (x ^ k * stdGaussianDensity (x / (j : ℝ)))) volume := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    have hcomp := (hbase.comp_div hjpos.ne').const_mul ((j : ℝ) ^ k)
    refine (hcomp.congr (.of_forall fun x ↦ ?_)).const_mul _
    dsimp only [Function.comp_apply]
    rw [div_pow]; field_simp [hjpos.ne']
  have hsum_fn : (fun x : ℝ ↦ x ^ k * gaussianCombKernel m x) =
      fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (m + 1),
        ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
          (x ^ k * stdGaussianDensity (x / (j : ℝ))) := by
    ext x; rw [gaussianCombKernel_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_fn, integral_finset_sum_local _ _ hterm_int]
  have heach : ∀ j ∈ Finset.Icc 1 (m + 1),
      (∫ x : ℝ, ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
        (x ^ k * stdGaussianDensity (x / (j : ℝ)))) =
      ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ) ^ k) *
        ∫ u : ℝ, u ^ k * stdGaussianDensity u := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    rw [integral_const_mul]
    have hsub : (∫ x : ℝ, x ^ k * stdGaussianDensity (x / (j : ℝ))) =
        ∫ x : ℝ, (j : ℝ) ^ k * (((j : ℝ)⁻¹ * x) ^ k * stdGaussianDensity ((j : ℝ)⁻¹ * x)) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [div_eq_inv_mul,
        show (j : ℝ) ^ k * (((j : ℝ)⁻¹ * x) ^ k * stdGaussianDensity ((j : ℝ)⁻¹ * x)) =
          ((j : ℝ) ^ k * ((j : ℝ)⁻¹ * x) ^ k) * stdGaussianDensity ((j : ℝ)⁻¹ * x) by ring,
        ← mul_pow, ← mul_assoc, mul_inv_cancel₀ hjpos.ne', one_mul]
    rw [hsub, integral_const_mul,
      Measure.integral_comp_mul_left (fun u ↦ u ^ k * stdGaussianDensity u) (j : ℝ)⁻¹,
      inv_inv, abs_of_pos hjpos, smul_eq_mul]
    field_simp [hjpos.ne']
  rw [Finset.sum_congr rfl heach, ← Finset.sum_mul, sum_choose_alt_pow_eq_zero m k hk1 hkm,
    zero_mul]

/-- Exact closed-form Fourier transform identity for Remark 2.1 (`eq:25`):
`kernelFourier (gaussianCombKernel m) p = gaussianCombKernelFourier m p`. -/
theorem kernelFourier_gaussianCombKernel (m : ℕ) (p : ℝ) :
    kernelFourier (gaussianCombKernel m) p = gaussianCombKernelFourier m p := by
  have hw_meas : Measurable stdGaussianDensity := by
    rw [show stdGaussianDensity = fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) / Real.sqrt (2 * Real.pi)
      from funext stdGaussianDensity_def]
    fun_prop
  have hg_term : ∀ j ∈ Finset.Icc 1 (m + 1),
      Integrable (fun x : ℝ ↦
        ((((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (I * (p : ℂ) * (x : ℂ)) *
            (stdGaussianDensity (x / (j : ℝ)) : ℂ)))) volume := by
    intro j hj
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    have hnorm : Integrable (fun x : ℝ ↦ stdGaussianDensity (x / (j : ℝ))) volume := by
      have h0 : Integrable stdGaussianDensity volume := by
        refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).div_const
          (Real.sqrt (2 * Real.pi))).congr (.of_forall fun x ↦ ?_)
        dsimp only
        rw [stdGaussianDensity_def, show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
      exact h0.comp_div hjpos.ne'
    have hmeas_j : Measurable (fun x : ℝ ↦
        Complex.exp (I * (p : ℂ) * (x : ℂ)) * (stdGaussianDensity (x / (j : ℝ)) : ℂ)) :=
      (Complex.continuous_exp.comp (by fun_prop)).measurable.mul
        (Complex.continuous_ofReal.measurable.comp (hw_meas.comp (measurable_id.div_const _)))
    refine (hnorm.mono' hmeas_j.aestronglyMeasurable (.of_forall fun x ↦ ?_)).const_mul _
    have hre : (I * (p : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by rw [stdGaussianDensity_def]; positivity)]
  rw [kernelFourier_apply]
  have h_integrand : (fun x : ℝ ↦
      Complex.exp (I * (p : ℂ) * (x : ℂ)) * (gaussianCombKernel m x : ℂ)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (m + 1),
        ((((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (I * (p : ℂ) * (x : ℂ)) *
            (stdGaussianDensity (x / (j : ℝ)) : ℂ))) := by
    ext x; rw [gaussianCombKernel_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [h_integrand, integral_finset_sum_local _ _ hg_term, gaussianCombKernelFourier_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
  rw [integral_const_mul]
  let b : ℂ := ((1 / (2 * (j : ℝ) ^ 2) : ℝ) : ℂ)
  have hb_re : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have hgauss := fourierIntegral_gaussian hb_re (p : ℂ)
  have h_recast : (∫ x : ℝ, Complex.exp (I * (p : ℂ) * (x : ℂ)) *
      (stdGaussianDensity (x / (j : ℝ)) : ℂ)) =
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
        ∫ x : ℝ, Complex.exp (I * (p : ℂ) * (x : ℂ)) * Complex.exp (-b * (x : ℂ) ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [b]
    rw [stdGaussianDensity_def, Complex.ofReal_div, Complex.ofReal_exp,
      show -(x / (j : ℝ)) ^ 2 / 2 = -(1 / (2 * (j : ℝ) ^ 2)) * x ^ 2 by ring,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
    ring
  have hpi_b : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = (j : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) := by
    have hval : (Real.pi : ℂ) / b = (((2 * Real.pi * (j : ℝ) ^ 2 : ℝ)) : ℂ) := by
      dsimp only [b]; push_cast; field_simp [hjpos.ne']
    rw [hval, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hjpos.le]
    push_cast; ring
  have hexp_b : -((p : ℂ) ^ 2) / (4 * b) = -((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2) := by
    dsimp only [b]; push_cast; field_simp [hjpos.ne']; ring
  rw [h_recast, hgauss, hpi_b, show -(p : ℂ) ^ 2 / (4 * b) = -((p : ℂ) ^ 2) / (4 * b) by ring,
    hexp_b]
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)
  push_cast
  field_simp [hsq, hjc]

/-- The Remark 2.1 Gaussian-combination kernel `gaussianCombKernel m` is integrable on `ℝ` and its
Fourier transform and derivative satisfy weighted $L^1$ and $L^2$ integrability for any
`κ ≥ 0`. -/
theorem gaussianCombKernel_fourier_integrability (m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (gaussianCombKernel m) volume ∧
    Integrable (fun p : ℝ ↦ |p| ^ κ * ‖kernelFourier (gaussianCombKernel m) p‖) volume ∧
    Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖kernelFourier (gaussianCombKernel m) p‖ ^ 2)
      volume ∧
    Integrable (fun p : ℝ ↦ |p| ^ κ * ‖deriv (kernelFourier (gaussianCombKernel m)) p‖)
      volume ∧
    Integrable (fun p : ℝ ↦ ‖deriv (kernelFourier (gaussianCombKernel m)) p‖) volume ∧
    Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier (gaussianCombKernel m)) p‖ ^ 2)
      volume := by
  let c : ℕ → ℝ := fun j ↦ (Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1)
  let C₀ : ℝ := ∑ j ∈ Finset.Icc 1 (m + 1), |c j|
  let C₁ : ℝ := ∑ j ∈ Finset.Icc 1 (m + 1), |c j| * (j : ℝ) ^ 2
  have hk_base := integrable_rpow_abs_mul_exp_neg_half_sq (s := 0) le_rfl
  have hk_int : Integrable (gaussianCombKernel m) volume := by
    have hsum : Integrable (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (m + 1),
        (c j * (j : ℝ)⁻¹) * stdGaussianDensity (x / (j : ℝ))) volume :=
      integrable_finset_sum_local _ _ fun j hj ↦ by
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
        have hw : Integrable stdGaussianDensity volume := by
          refine hk_base.const_mul (Real.sqrt (2 * Real.pi))⁻¹ |>.congr (.of_forall fun x ↦ ?_)
          simp only [Real.rpow_zero, one_mul, stdGaussianDensity_def]
          rw [show -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]; ring
        exact (hw.comp_div hjpos.ne').const_mul _
    exact hsum.congr (.of_forall fun x ↦ by simp [gaussianCombKernel_def, c])
  have hK_eq : kernelFourier (gaussianCombKernel m) = gaussianCombKernelFourier m :=
    funext (kernelFourier_gaussianCombKernel m)
  have hnorm_K : ∀ p : ℝ, ‖kernelFourier (gaussianCombKernel m) p‖ ≤
      C₀ * Real.exp (-(1 / 2 : ℝ) * p ^ 2) := fun p ↦ by
    rw [hK_eq, gaussianCombKernelFourier_def]
    calc ‖∑ j ∈ Finset.Icc 1 (m + 1), ((c j : ℝ) : ℂ) *
          Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2))‖
        ≤ ∑ j ∈ Finset.Icc 1 (m + 1), ‖((c j : ℝ) : ℂ) *
            Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2))‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.Icc 1 (m + 1), |c j| * Real.exp (-((j : ℝ) ^ 2 * p ^ 2 / 2)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          congr 2
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
            ← Complex.ofReal_neg, Complex.ofReal_re]
      _ ≤ ∑ j ∈ Finset.Icc 1 (m + 1), |c j| * Real.exp (-(1 / 2 : ℝ) * p ^ 2) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (abs_nonneg _)
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          nlinarith [sq_nonneg p, sq_nonneg ((j : ℝ) - 1)]
      _ = C₀ * Real.exp (-(1 / 2 : ℝ) * p ^ 2) := (Finset.sum_mul _ _ _).symm
  have hderiv_eq : ∀ p : ℝ, deriv (kernelFourier (gaussianCombKernel m)) p =
      ∑ j ∈ Finset.Icc 1 (m + 1), -((c j : ℝ) : ℂ) * (j : ℂ) ^ 2 * (p : ℂ) *
        Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2)) := fun p ↦ by
    rw [hK_eq, show gaussianCombKernelFourier m = fun y : ℝ ↦ ∑ j ∈ Finset.Icc 1 (m + 1),
        (((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) : ℝ) : ℂ) *
          Complex.exp (-((j : ℂ) ^ 2 * (y : ℂ) ^ 2 / 2)) from
      funext (gaussianCombKernelFourier_def m)]
    have hd_each : ∀ j ∈ Finset.Icc 1 (m + 1),
        HasDerivAt (fun t : ℝ ↦ ((c j : ℝ) : ℂ) *
          Complex.exp (-((j : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)))
          (-((c j : ℝ) : ℂ) * (j : ℂ) ^ 2 * (p : ℂ) *
            Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2))) p := fun j _ ↦ by
      have hp : HasDerivAt (fun t : ℂ ↦ -((j : ℂ) ^ 2 * t ^ 2 / 2))
          (-((j : ℂ) ^ 2 * (2 * (p : ℂ)) / 2)) (p : ℂ) := by
        simpa only [Pi.neg_def] using
          ((((hasDerivAt_pow 2 (p : ℂ)).const_mul ((j : ℂ) ^ 2)).div_const 2).neg).congr_deriv
            (by ring)
      have hc := (hp.cexp.comp_ofReal).const_mul ((c j : ℝ) : ℂ)
      refine hc.congr_deriv ?_; ring
    exact (HasDerivAt.fun_sum hd_each).deriv
  have hnorm_dK : ∀ p : ℝ, ‖deriv (kernelFourier (gaussianCombKernel m)) p‖ ≤
      C₁ * (|p| * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := fun p ↦ by
    rw [hderiv_eq p]
    calc ‖∑ j ∈ Finset.Icc 1 (m + 1), -((c j : ℝ) : ℂ) * (j : ℂ) ^ 2 * (p : ℂ) *
          Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2))‖
        ≤ ∑ j ∈ Finset.Icc 1 (m + 1), ‖-((c j : ℝ) : ℂ) * (j : ℂ) ^ 2 * (p : ℂ) *
            Complex.exp (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (m + 1),
            (|c j| * (j : ℝ) ^ 2) * (|p| * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          have hre : (-((j : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2)).re = -((j : ℝ) ^ 2 * p ^ 2 / 2) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
              ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
              ← Complex.ofReal_neg, Complex.ofReal_re]
          rw [hre]
          have hexp : Real.exp (-((j : ℝ) ^ 2 * p ^ 2 / 2)) ≤ Real.exp (-(1 / 2 : ℝ) * p ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p, sq_nonneg ((j : ℝ) - 1)])
          calc |c j| * (j : ℝ) ^ 2 * |p| * Real.exp (-((j : ℝ) ^ 2 * p ^ 2 / 2))
              ≤ |c j| * (j : ℝ) ^ 2 * |p| * Real.exp (-(1 / 2 : ℝ) * p ^ 2) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = (|c j| * (j : ℝ) ^ 2) * (|p| * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := by ring
      _ = C₁ * (|p| * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := (Finset.sum_mul _ _ _).symm
  have hK_meas : Measurable (kernelFourier (gaussianCombKernel m)) :=
    (continuous_kernelFourier hk_int).measurable
  have hdK_meas : Measurable (deriv (kernelFourier (gaussianCombKernel m))) := by
    rw [funext hderiv_eq]; fun_prop
  have hexp_sq : ∀ p : ℝ, Real.exp (-(1 / 2 : ℝ) * p ^ 2) ^ 2 ≤ Real.exp (-(1 / 2 : ℝ) * p ^ 2) :=
    fun p ↦ by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  have habs_meas : Measurable (fun p : ℝ ↦ |p|) := continuous_abs.measurable
  refine ⟨hk_int, ?_, ?_, ?_, ?_, ?_⟩
  · refine (integrable_rpow_abs_mul_exp_neg_half_sq hκ).const_mul C₀ |>.mono'
      ((habs_meas.pow_const κ).mul hK_meas.norm).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    calc |p| ^ κ * ‖kernelFourier (gaussianCombKernel m) p‖
        ≤ |p| ^ κ * (C₀ * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) :=
          mul_le_mul_of_nonneg_left (hnorm_K p) (by positivity)
      _ = C₀ * (|p| ^ κ * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := by ring
  · refine (integrable_rpow_abs_mul_exp_neg_half_sq (by positivity : 0 ≤ 2 * κ)).const_mul
      (C₀ ^ 2) |>.mono'
      ((habs_meas.pow_const (2 * κ)).mul (hK_meas.norm.pow_const 2)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_K p) 2
    rw [mul_pow] at h2
    calc |p| ^ (2 * κ) * ‖kernelFourier (gaussianCombKernel m) p‖ ^ 2
        ≤ |p| ^ (2 * κ) * (C₀ ^ 2 * Real.exp (-(1 / 2 : ℝ) * p ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ |p| ^ (2 * κ) * (C₀ ^ 2 * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexp_sq p) (sq_nonneg C₀))
            (by positivity)
      _ = C₀ ^ 2 * (|p| ^ (2 * κ) * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := by ring
  · refine (integrable_rpow_abs_mul_exp_neg_half_sq (by positivity : 0 ≤ κ + 1)).const_mul C₁
      |>.mono' ((habs_meas.pow_const κ).mul hdK_meas.norm).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_add' (abs_nonneg p) (by positivity),
      Real.rpow_one]
    calc |p| ^ κ * ‖deriv (kernelFourier (gaussianCombKernel m)) p‖
        ≤ |p| ^ κ * (C₁ * (|p| * Real.exp (-(1 / 2 : ℝ) * p ^ 2))) :=
          mul_le_mul_of_nonneg_left (hnorm_dK p) (by positivity)
      _ = C₁ * (|p| ^ κ * |p| * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := by ring
  · refine (integrable_rpow_abs_mul_exp_neg_half_sq (by norm_num : (0 : ℝ) ≤ 1)).const_mul C₁
      |>.mono' hdK_meas.norm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_one]
    exact hnorm_dK p
  · refine (integrable_rpow_abs_mul_exp_neg_half_sq (by positivity : 0 ≤ 2 * κ + 2)).const_mul
      (C₁ ^ 2) |>.mono'
      ((habs_meas.pow_const (2 * κ)).mul (hdK_meas.norm.pow_const 2)).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity),
      Real.rpow_add' (abs_nonneg p) (by positivity), Real.rpow_two]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_dK p) 2
    rw [mul_pow, mul_pow] at h2
    calc |p| ^ (2 * κ) * ‖deriv (kernelFourier (gaussianCombKernel m)) p‖ ^ 2
        ≤ |p| ^ (2 * κ) * (C₁ ^ 2 * (|p| ^ 2 * Real.exp (-(1 / 2 : ℝ) * p ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ |p| ^ (2 * κ) * (C₁ ^ 2 * (|p| ^ 2 * Real.exp (-(1 / 2 : ℝ) * p ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hexp_sq p) (sq_nonneg _)) (sq_nonneg C₁)) (by positivity)
      _ = C₁ ^ 2 * (|p| ^ (2 * κ) * |p| ^ 2 * Real.exp (-(1 / 2 : ℝ) * p ^ 2)) := by ring

private lemma tendsto_finset_sum_local {ι α : Type*} {s : Finset ι} {f : ι → α → ℝ}
    {l : Filter α} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert.mpr (Or.inr hi)))

private lemma exists_gt_one_gaussianCombKernel_ne_zero (m : ℕ) :
    ∃ x : ℝ, 1 < x ∧ gaussianCombKernel m x ≠ 0 := by
  let scale : ℝ → ℝ := fun x ↦ (m + 1 : ℝ) * Real.sqrt (2 * Real.pi) *
    Real.exp (x ^ 2 / (2 * (m + 1 : ℝ) ^ 2))
  have hlim : Tendsto (fun x : ℝ ↦ scale x * gaussianCombKernel m x) atTop
      (𝓝 ((-1 : ℝ) ^ (m + 2))) := by
    have hsplit : (fun x : ℝ ↦ scale x * gaussianCombKernel m x) =
        fun x : ℝ ↦ (∑ j ∈ Finset.Icc 1 m,
          ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (m + 1 : ℝ) / (j : ℝ)) *
            Real.exp (-(1 / (2 * (j : ℝ) ^ 2) - 1 / (2 * (m + 1 : ℝ) ^ 2)) * x ^ 2)) +
          (-1 : ℝ) ^ (m + 2) := by
      ext x
      rw [gaussianCombKernel_def, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add,
        Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
        have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        calc scale x * (((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (j : ℝ)⁻¹) *
                stdGaussianDensity (x / (j : ℝ)))
            = ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (m + 1 : ℝ) / (j : ℝ)) *
                ((Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
                  (Real.exp (x ^ 2 / (2 * (m + 1 : ℝ) ^ 2)) *
                    Real.exp (-(x / (j : ℝ)) ^ 2 / 2))) := by
              dsimp only [scale]; rw [stdGaussianDensity_def]; ring
          _ = ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (m + 1 : ℝ) / (j : ℝ)) *
                Real.exp (-(1 / (2 * (j : ℝ) ^ 2) - 1 / (2 * (m + 1 : ℝ) ^ 2)) * x ^ 2) := by
              rw [div_self hsqrt, one_mul, ← Real.exp_add]
              congr 2; ring
      · dsimp only [scale]
        rw [stdGaussianDensity_def, Nat.choose_self, Nat.cast_one, one_mul]
        push_cast
        have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        calc ((m : ℝ) + 1) * Real.sqrt (2 * Real.pi) *
              Real.exp (x ^ 2 / (2 * ((m : ℝ) + 1) ^ 2)) *
              ((-1 : ℝ) ^ (m + 1 + 1) * ((m : ℝ) + 1)⁻¹ *
                (Real.exp (-(x / ((m : ℝ) + 1)) ^ 2 / 2) / Real.sqrt (2 * Real.pi)))
            = (-1 : ℝ) ^ (m + 2) *
                (((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ *
                  (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
                  (Real.exp (x ^ 2 / (2 * ((m : ℝ) + 1) ^ 2)) *
                    Real.exp (-(x / ((m : ℝ) + 1)) ^ 2 / 2))) := by ring
          _ = (-1 : ℝ) ^ (m + 2) := by
              rw [mul_inv_cancel₀ hm1, div_self hsqrt, one_mul, one_mul, ← Real.exp_add,
                show x ^ 2 / (2 * ((m : ℝ) + 1) ^ 2) + -(x / ((m : ℝ) + 1)) ^ 2 / 2 = 0 by
                  field_simp [hm1]; ring,
                Real.exp_zero, mul_one]
    rw [hsplit]
    have h0 : Tendsto (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 m,
        ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (m + 1 : ℝ) / (j : ℝ)) *
          Real.exp (-(1 / (2 * (j : ℝ) ^ 2) - 1 / (2 * (m + 1 : ℝ) ^ 2)) * x ^ 2))
        atTop (𝓝 0) := by
      have hterm := tendsto_finset_sum_local (s := Finset.Icc 1 m)
        (b := fun _ ↦ (0 : ℝ)) fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
        have hlt : (j : ℝ) < (m + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hjm
        have hcoeff : 0 < 1 / (2 * (j : ℝ) ^ 2) - 1 / (2 * (m + 1 : ℝ) ^ 2) := by
          rw [sub_pos]
          exact one_div_lt_one_div_of_lt (by positivity)
            (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt hjpos.le two_ne_zero) two_pos)
        have hexp : Tendsto (fun x : ℝ ↦
            Real.exp (-(1 / (2 * (j : ℝ) ^ 2) - 1 / (2 * (m + 1 : ℝ) ^ 2)) * x ^ 2))
            atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
            (neg_lt_zero.mpr hcoeff))
        simpa using hexp.const_mul
          ((Nat.choose (m + 1) j : ℝ) * (-1 : ℝ) ^ (j + 1) * (m + 1 : ℝ) / (j : ℝ))
      simpa using hterm
    simpa using h0.add tendsto_const_nhds
  have hne : (-1 : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_ne hne)
  refine ⟨max N 2, by linarith [le_max_right N 2], fun h0 ↦ ?_⟩
  have := hN (max N 2) (le_max_left _ _)
  simp [h0] at this

/-- Refutation of compact support $[-1, 1]$ (`AssumptionA`) for the Remark 2.1 Gaussian-combination
kernel (`eq:24`). -/
theorem not_assumptionA_gaussianCombKernel (m : ℕ) (κ : ℝ) :
    ¬ AssumptionA (gaussianCombKernel m) m κ := fun hA ↦ by
  obtain ⟨x, hx1, hne⟩ := exists_gt_one_gaussianCombKernel_ne_zero m
  exact hne (hA.hK_supp x fun hx ↦ by linarith [hx.2])

/-- Refutation of literal `AssumptionALiteral` (`Assumption A` in `main.tex`) for the Remark 2.1
Gaussian-combination kernel (`eq:24`). -/
theorem not_assumptionALiteral_gaussianCombKernel (m : ℕ) (κ : ℝ) :
    ¬ AssumptionALiteral (gaussianCombKernel m) m κ := fun hA ↦ by
  obtain ⟨x, hx1, hne⟩ := exists_gt_one_gaussianCombKernel_ne_zero m
  exact hne (hA.hK_supp x fun hx ↦ by linarith [hx.2])

end Remark21

end Papers.arxiv_2403_13410
