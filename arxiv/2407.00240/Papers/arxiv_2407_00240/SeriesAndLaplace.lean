module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.IntegralFormulas

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2407_00240.FourierTransform
import Papers.arxiv_2407_00240.GaussianHermiteTransform
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Sections 4.2 & 4.3: Fourier Series and Laplace Transform Covariance Formulas

This module formalizes Sections 4.2 and 4.3 of *Exact mean and covariance formulas after diagonal
transformations of a multivariate normal*:

1. **Section 4.2 (Fourier series)**: complex character covariance
   `exp_character_cov_multivariateGaussian`, finite exponential series formula
   `transformedCovPair_fourierSeries`, and explicit evaluation for `f(x) = sin x + sin (2 x)`
   (`transformedCovPair_sin_add_sin_two_mul`).
2. **Section 4.3 (Laplace transform)**: moment bound `laplaceTransform_moment_bound` and
   covariance integral `transformedCovPair_laplaceTransform` for compactly supported Laplace
   transforms `f_i(x) = ∫_0^∞ g_i(t) e^{-x t} dt`.

## Formalization Notes

* Section 4.2 (lines 700 and 708): `paper.tex` writes `σ_{ii}^2, σ_{jj}^2` in the exponential
  factors where `σ_{ii}, σ_{jj}` are variances (`σ_{ii} = σ_i^2`, Section 2 line 251); the exact
  formulas use linear `σ_{ii}, σ_{jj}`.
* Section 4.3 (line 717): `paper.tex` writes
  `(e^{-t_1 t_2 σ_{ij}} - 1) e^{-(t_1 σ_{ii} + t_2 σ_{jj})/2}`; from
  `E[e^{-t_1 X_i - t_2 X_j}] = e^{(t_1^2 σ_{ii} + 2 t_1 t_2 σ_{ij} + t_2^2 σ_{jj})/2}`,
  the exact kernel is `(e^{t_1 t_2 σ_{ij}} - 1) e^{(t_1^2 σ_{ii} + t_2^2 σ_{jj})/2}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_00240

/-! ### 5. Section 4.2: Fourier Series Covariance Formula -/

/-- Complex covariance of two exponential characters `x ↦ exp (I * n * x i)` and
`x ↦ exp (I * m * x j)` under `multivariateGaussian 0 S`:
`E[e^{i n X_i + i m X_j}] - E[e^{i n X_i}] E[e^{i m X_j}] =`
`(e^{-n m σ_{ij}} - 1) e^{-(n^2 σ_{ii} + m^2 σ_{jj})/2}`. -/
theorem exp_character_cov_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (n m : ℝ) :
    (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)) ∂(multivariateGaussian 0 S)) -
      (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ))
        ∂(multivariateGaussian 0 S)) *
      (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))
        ∂(multivariateGaussian 0 S)) =
      (Complex.exp (-((n : ℂ) * (m : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((n : ℂ) ^ 2 * (S i i : ℂ) + (m : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
  have h1 := integral_cexp_neg_I_linear_multivariateGaussian hS i j (-n) (-m)
  have h2 := integral_cexp_neg_I_linear_multivariateGaussian hS i j (-n) 0
  have h3 := integral_cexp_neg_I_linear_multivariateGaussian hS i j 0 (-m)
  have hrew1 : (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)) ∂(multivariateGaussian 0 S)) =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (-Complex.I * (((-n : ℝ) : ℂ) * (x i : ℂ) + ((-m : ℝ) : ℂ) * (x j : ℂ)))
        ∂(multivariateGaussian 0 S) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrew2 : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ))
        ∂(multivariateGaussian 0 S)) =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (-Complex.I * (((-n : ℝ) : ℂ) * (x i : ℂ) + ((0 : ℝ) : ℂ) * (x j : ℂ)))
        ∂(multivariateGaussian 0 S) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    congr 1; push_cast; ring
  have hrew3 : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))
        ∂(multivariateGaussian 0 S)) =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (-Complex.I * (((0 : ℝ) : ℂ) * (x i : ℂ) + ((-m : ℝ) : ℂ) * (x j : ℂ)))
        ∂(multivariateGaussian 0 S) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    congr 1; push_cast; ring
  rw [hrew1, hrew2, hrew3, h1, h2, h3, ← Complex.exp_add]
  have hexp1 : Complex.exp (-((((-n : ℝ) : ℂ) ^ 2 * (S i i : ℂ) +
        2 * ((-n : ℝ) : ℂ) * ((-m : ℝ) : ℂ) * (S i j : ℂ) +
        ((-m : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
      Complex.exp (-((n : ℂ) * (m : ℂ) * (S i j : ℂ))) *
        Complex.exp (-(((n : ℂ) ^ 2 * (S i i : ℂ) + (m : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (-((((-n : ℝ) : ℂ) ^ 2 * (S i i : ℂ) +
        2 * ((-n : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (S i j : ℂ) +
        ((0 : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2) +
      -((((0 : ℝ) : ℂ) ^ 2 * (S i i : ℂ) +
        2 * ((0 : ℝ) : ℂ) * ((-m : ℝ) : ℂ) * (S i j : ℂ) +
        ((-m : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
      Complex.exp (-(((n : ℂ) ^ 2 * (S i i : ℂ) + (m : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    congr 1; push_cast; ring
  rw [hexp1, hexp2]
  ring

/-- **Section 4.2 Theorem (Fourier series covariance formula, line 698)**:
for real-valued finite Fourier series `f₁(x) = ∑ n ∈ s₁, a₁ n * exp (I * n * x)` and
`f₂(x) = ∑ m ∈ s₂, a₂ m * exp (I * m * x)`,
`τ_{ij} = ∑ n ∈ s₁, ∑ m ∈ s₂, a₁ n * a₂ m * (e^{-n m σ_{ij}} - 1) *`
`e^{-(n^2 σ_{ii} + m^2 σ_{jj})/2}`. -/
theorem transformedCovPair_fourierSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    (s₁ s₂ : Finset ℤ) (a₁ a₂ : ℤ → ℂ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ∀ x : ℝ, (∑ n ∈ s₁, a₁ n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) = (f₁ x : ℂ))
    (hf₂ : ∀ x : ℝ, (∑ m ∈ s₂, a₂ m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) = (f₂ x : ℂ)) :
    (transformedCovPair S i j f₁ f₂ : ℂ) =
      ∑ n ∈ s₁, ∑ m ∈ s₂, a₁ n * a₂ m *
        (Complex.exp (-((n : ℂ) * (m : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((n : ℂ) ^ 2 * (S i i : ℂ) + (m : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hf₁_cont : Continuous f₁ := by
    have hfeq : f₁ = fun x : ℝ ↦
        (∑ n ∈ s₁, a₁ n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))).re := funext fun x ↦ by
      rw [hf₁ x, Complex.ofReal_re]
    rw [hfeq]; fun_prop
  have hf₂_cont : Continuous f₂ := by
    have hfeq : f₂ = fun x : ℝ ↦
        (∑ m ∈ s₂, a₂ m * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))).re := funext fun x ↦ by
      rw [hf₂ x, Complex.ofReal_re]
    rw [hfeq]; fun_prop
  have hf₁_bd : ∀ x : ℝ, |f₁ x| ≤ ∑ n ∈ s₁, ‖a₁ n‖ := fun x ↦ by
    have h : ‖(f₁ x : ℂ)‖ ≤ ∑ n ∈ s₁, ‖a₁ n‖ := by
      rw [← hf₁ x]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      have hexp : ‖Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (n : ℂ) * (x : ℂ) = (((n : ℝ) * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one]
    simpa [Complex.norm_real, Real.norm_eq_abs] using h
  have hf₂_bd : ∀ x : ℝ, |f₂ x| ≤ ∑ m ∈ s₂, ‖a₂ m‖ := fun x ↦ by
    have h : ‖(f₂ x : ℂ)‖ ≤ ∑ m ∈ s₂, ‖a₂ m‖ := by
      rw [← hf₂ x]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      have hexp : ‖Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))‖ = 1 := by
        rw [show Complex.I * (m : ℂ) * (x : ℂ) = (((m : ℝ) * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one]
    simpa [Complex.norm_real, Real.norm_eq_abs] using h
  have hf₁_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i)) μ :=
    Integrable.of_bound (hf₁_cont.comp (EuclideanSpace.proj i).continuous).aestronglyMeasurable
      _ (.of_forall fun x ↦ hf₁_bd (x i))
  have hf₂_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₂ (x j)) μ :=
    Integrable.of_bound (hf₂_cont.comp (EuclideanSpace.proj j).continuous).aestronglyMeasurable
      _ (.of_forall fun x ↦ hf₂_bd (x j))
  have hmul_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i) * f₂ (x j)) μ :=
    Integrable.of_bound
      ((hf₁_cont.comp (EuclideanSpace.proj i).continuous).mul
        (hf₂_cont.comp (EuclideanSpace.proj j).continuous)).aestronglyMeasurable
      ((∑ n ∈ s₁, ‖a₁ n‖) * (∑ m ∈ s₂, ‖a₂ m‖)) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf₁_bd _) (hf₂_bd _) (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hchar_int : ∀ k : ι, ∀ n : ℤ,
      Integrable (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (Complex.I * (n : ℂ) * (x k : ℂ))) μ :=
    fun k n ↦ Integrable.of_bound (by fun_prop) 1 (.of_forall fun x ↦ by
      rw [show Complex.I * (n : ℂ) * (x k : ℂ) = (((n : ℝ) * x k : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have hchar_prod_int : ∀ (n m : ℤ),
      Integrable (fun x : EuclideanSpace ℝ ι ↦
        a₁ n * a₂ m * (Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)))) μ :=
    fun n m ↦ Integrable.of_bound (by fun_prop) (‖a₁ n * a₂ m‖) (.of_forall fun x ↦ by
      have h1 : ‖Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ))‖ = 1 := by
        rw [show Complex.I * (n : ℂ) * (x i : ℂ) = (((n : ℝ) * x i : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have h2 : ‖Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))‖ = 1 := by
        rw [show Complex.I * (m : ℂ) * (x j : ℂ) = (((m : ℝ) * x j : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul (Complex.exp _), h1, h2, mul_one, mul_one])
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hf₁_int hf₂_int hmul_int,
    Complex.ofReal_sub, Complex.ofReal_mul]
  simp only [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, ← hf₁, ← hf₂]
  have hrew_prod : (fun x : EuclideanSpace ℝ ι ↦
        (∑ n ∈ s₁, a₁ n * Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ))) *
          (∑ m ∈ s₂, a₂ m * Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)))) =
      fun x : EuclideanSpace ℝ ι ↦ ∑ n ∈ s₁, ∑ m ∈ s₂,
        a₁ n * a₂ m * (Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hint_sum : ∀ (s : Finset ℤ) (g : ℤ → EuclideanSpace ℝ ι → ℂ),
      (∀ k ∈ s, Integrable (g k) μ) →
      Integrable (fun x : EuclideanSpace ℝ ι ↦ ∑ k ∈ s, g k x) μ ∧
        ∫ x : EuclideanSpace ℝ ι, (∑ k ∈ s, g k x) ∂μ =
          ∑ k ∈ s, ∫ x : EuclideanSpace ℝ ι, g k x ∂μ := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have ha_int := hg a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
      refine ⟨?_, ?_⟩
      · convert ha_int.add hs_int using 1
        ext x
        simp [Finset.sum_insert ha]
      · simp only [Finset.sum_insert ha]
        rw [integral_add ha_int hs_int, hs_eq]
  have hsum_prod : ∫ x : EuclideanSpace ℝ ι, (∑ n ∈ s₁, ∑ m ∈ s₂,
      a₁ n * a₂ m * (Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)))) ∂μ =
      ∑ n ∈ s₁, ∑ m ∈ s₂, ∫ x : EuclideanSpace ℝ ι,
        a₁ n * a₂ m * (Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))) ∂μ := by
    rw [(hint_sum s₁ (fun (n : ℤ) (x : EuclideanSpace ℝ ι) ↦ ∑ m ∈ s₂,
      a₁ n * a₂ m * (Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))))
      fun n _ ↦ (hint_sum s₂ (fun (m : ℤ) (x : EuclideanSpace ℝ ι) ↦
        a₁ n * a₂ m * (Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))))
        fun m _ ↦ hchar_prod_int n m).1).2]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (hint_sum s₂ (fun (m : ℤ) (x : EuclideanSpace ℝ ι) ↦
      a₁ n * a₂ m * (Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))))
      fun m _ ↦ hchar_prod_int n m).2
  have hsum_f₁ : ∫ x : EuclideanSpace ℝ ι,
      (∑ n ∈ s₁, a₁ n * Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ))) ∂μ =
      ∑ n ∈ s₁, ∫ x : EuclideanSpace ℝ ι,
        a₁ n * Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) ∂μ :=
    (hint_sum s₁ (fun (n : ℤ) (x : EuclideanSpace ℝ ι) ↦
      a₁ n * Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)))
      fun n _ ↦ (hchar_int i n).const_mul (a₁ n)).2
  have hsum_f₂ : ∫ x : EuclideanSpace ℝ ι,
      (∑ m ∈ s₂, a₂ m * Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ))) ∂μ =
      ∑ m ∈ s₂, ∫ x : EuclideanSpace ℝ ι,
        a₂ m * Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)) ∂μ :=
    (hint_sum s₂ (fun (m : ℤ) (x : EuclideanSpace ℝ ι) ↦
      a₂ m * Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)))
      fun m _ ↦ (hchar_int j m).const_mul (a₂ m)).2
  rw [hrew_prod, hsum_prod, hsum_f₁, hsum_f₂]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := s₂) (t := s₁), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr (M := ℂ) rfl fun n _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr (M := ℂ) rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hc := exp_character_cov_multivariateGaussian hS i j (n : ℝ) (m : ℝ)
  push_cast at hc
  calc a₁ n * a₂ m * ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)) ∂μ -
        (a₁ n * ∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) ∂μ) *
          (a₂ m * ∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)) ∂μ)
      = a₁ n * a₂ m * ((∫ x : EuclideanSpace ℝ ι,
            Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) *
              Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)) ∂μ) -
          (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (n : ℂ) * (x i : ℂ)) ∂μ) *
            (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (m : ℂ) * (x j : ℂ)) ∂μ)) := by
        ring
    _ = _ := by rw [hc]; ring

/-- **Section 4.2 Example (line 706)**: for `f(x) = sin x + sin (2 x)`,
`τ_{ij} = sinh(4 σ_{ij}) exp(-2(σ_{ii} + σ_{jj})) + sinh(2 σ_{ij}) exp(-(2 σ_{ii} + σ_{jj}/2)) +`
`sinh(2 σ_{ij}) exp(-(σ_{ii}/2 + 2 σ_{jj})) + sinh(σ_{ij}) exp(-(σ_{ii} + σ_{jj})/2)`. -/
theorem transformedCovPair_sin_add_sin_two_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    transformedCovPair S i j (fun x : ℝ ↦ Real.sin x + Real.sin (2 * x))
        (fun x : ℝ ↦ Real.sin x + Real.sin (2 * x)) =
      Real.sinh (4 * S i j) * Real.exp (-2 * (S i i + S j j)) +
        Real.sinh (2 * S i j) * Real.exp (-(2 * S i i + S j j / 2)) +
        Real.sinh (2 * S i j) * Real.exp (-(S i i / 2 + 2 * S j j)) +
        Real.sinh (S i j) * Real.exp (-((S i i + S j j) / 2)) := by
  let s : Finset ℤ := {-2, -1, 1, 2}
  let a : ℤ → ℂ := fun n ↦
    if n = -2 then -1 / (2 * Complex.I)
    else if n = -1 then -1 / (2 * Complex.I)
    else if n = 1 then 1 / (2 * Complex.I)
    else if n = 2 then 1 / (2 * Complex.I)
    else 0
  have hs_sum : ∀ φ : ℤ → ℂ, (∑ n ∈ s, φ n) = φ (-2) + φ (-1) + φ 1 + φ 2 := by
    intro φ
    simp [s]; ring
  have hsin_euler : ∀ y : ℝ, (Real.sin y : ℂ) =
      (Complex.exp ((y : ℂ) * Complex.I) - Complex.exp (-(y : ℂ) * Complex.I)) /
        (2 * Complex.I) := by
    intro y
    rw [Complex.ofReal_sin, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]
    ring
  have hf : ∀ x : ℝ, (∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) =
      ((Real.sin x + Real.sin (2 * x) : ℝ) : ℂ) := by
    intro x
    rw [hs_sum]
    simp only [a]
    norm_num
    have hs1 : Complex.sin (x : ℂ) =
        (Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I)) /
          (2 * Complex.I) := by
      rw [← Complex.ofReal_sin, hsin_euler x]
    have hs2 : Complex.sin (2 * (x : ℂ)) =
        (Complex.exp ((2 * (x : ℂ)) * Complex.I) -
          Complex.exp (-(2 * (x : ℂ)) * Complex.I)) / (2 * Complex.I) := by
      have h2x : 2 * (x : ℂ) = ((2 * x : ℝ) : ℂ) := by push_cast; ring
      rw [h2x, ← Complex.ofReal_sin, hsin_euler (2 * x)]
    rw [hs1, hs2]
    have e1 : -(Complex.I * 2 * (x : ℂ)) = -(2 * (x : ℂ) * Complex.I) := by ring
    have e2 : -(Complex.I * (x : ℂ)) = -(x : ℂ) * Complex.I := by ring
    have e3 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := by ring
    have e4 : Complex.I * 2 * (x : ℂ) = 2 * (x : ℂ) * Complex.I := by ring
    rw [e1, e2, e3, e4]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  have hc := transformedCovPair_fourierSeries hS i j s s a a hf hf
  have ha_m2 : a (-2) = -1 / (2 * Complex.I) := by simp [a]
  have ha_m1 : a (-1) = -1 / (2 * Complex.I) := by simp [a]
  have ha_1 : a 1 = 1 / (2 * Complex.I) := by simp [a]
  have ha_2 : a 2 = 1 / (2 * Complex.I) := by simp [a]
  rw [hs_sum] at hc
  simp_rw [hs_sum] at hc
  rw [ha_m2, ha_m1, ha_1, ha_2] at hc
  push_cast at hc
  -- Simplify `(1 / (2 * I)) * (1 / (2 * I)) = -1 / 4` and combine `exp(u) - exp(-u) = 2 sinh(u)`
  have hsinh : ∀ u : ℝ,
      ((Complex.exp (u : ℂ) - Complex.exp (-(u : ℂ))) : ℂ) = ((2 * Real.sinh u : ℝ) : ℂ) := by
    intro u
    rw [Real.sinh_eq, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_ofNat]
    ring
  have hexp_c : ∀ u : ℝ, Complex.exp (u : ℂ) = ((Real.exp u : ℝ) : ℂ) := fun u ↦ by
    rw [Complex.ofReal_exp]
  -- Convert all complex terms to real `exp` and `sinh`
  have hterm_simpl :
      (((-1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(-2 * -2 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) +
          (-1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(-2 * -1 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) +
          (-1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(-2 * 1 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) +
          (-1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(-2 * 2 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2))) +
        ((-1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(-1 * -2 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) +
          (-1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(-1 * -1 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) +
          (-1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(-1 * 1 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) +
          (-1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(-1 * 2 * (S i j : ℂ))) - 1) *
            Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2))) +
        ((1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(1 * -2 * (S i j : ℂ))) - 1) *
            Complex.exp (-((1 ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) +
          (1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(1 * -1 * (S i j : ℂ))) - 1) *
            Complex.exp (-((1 ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) +
          (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(1 * 1 * (S i j : ℂ))) - 1) *
            Complex.exp (-((1 ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) +
          (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(1 * 2 * (S i j : ℂ))) - 1) *
            Complex.exp (-((1 ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2))) +
        ((1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(2 * -2 * (S i j : ℂ))) - 1) *
            Complex.exp (-((2 ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) +
          (1 / (2 * Complex.I)) * (-1 / (2 * Complex.I)) *
            (Complex.exp (-(2 * -1 * (S i j : ℂ))) - 1) *
            Complex.exp (-((2 ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) +
          (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(2 * 1 * (S i j : ℂ))) - 1) *
            Complex.exp (-((2 ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) +
          (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) *
            (Complex.exp (-(2 * 2 * (S i j : ℂ))) - 1) *
            Complex.exp (-((2 ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2)))) =
      ((Real.sinh (4 * S i j) * Real.exp (-2 * (S i i + S j j)) +
          Real.sinh (2 * S i j) * Real.exp (-(2 * S i i + S j j / 2)) +
          Real.sinh (2 * S i j) * Real.exp (-(S i i / 2 + 2 * S j j)) +
          Real.sinh (S i j) * Real.exp (-((S i i + S j j) / 2)) : ℝ) : ℂ) := by
    have h4 : Complex.exp (((4 * S i j : ℝ) : ℂ)) - Complex.exp (-((4 * S i j : ℝ) : ℂ)) =
        ((2 * Real.sinh (4 * S i j) : ℝ) : ℂ) := hsinh (4 * S i j)
    have h2 : Complex.exp (((2 * S i j : ℝ) : ℂ)) - Complex.exp (-((2 * S i j : ℝ) : ℂ)) =
        ((2 * Real.sinh (2 * S i j) : ℝ) : ℂ) := hsinh (2 * S i j)
    have h1 : Complex.exp (((S i j : ℝ) : ℂ)) - Complex.exp (-((S i j : ℝ) : ℂ)) =
        ((2 * Real.sinh (S i j) : ℝ) : ℂ) := hsinh (S i j)
    have he22 : Complex.exp (((-2 * (S i i + S j j) : ℝ) : ℂ)) =
        ((Real.exp (-2 * (S i i + S j j)) : ℝ) : ℂ) := hexp_c _
    have he21 : Complex.exp (((-(2 * S i i + S j j / 2) : ℝ) : ℂ)) =
        ((Real.exp (-(2 * S i i + S j j / 2)) : ℝ) : ℂ) := hexp_c _
    have he12 : Complex.exp (((-(S i i / 2 + 2 * S j j) : ℝ) : ℂ)) =
        ((Real.exp (-(S i i / 2 + 2 * S j j)) : ℝ) : ℂ) := hexp_c _
    have he11 : Complex.exp (((-((S i i + S j j) / 2) : ℝ) : ℂ)) =
        ((Real.exp (-((S i i + S j j) / 2)) : ℝ) : ℂ) := hexp_c _
    push_cast at h4 h2 h1 he22 he21 he12 he11 ⊢
    -- Normalize exponents in all 16 terms
    have normalize_exps :
        Complex.exp (-(-2 * -2 * (S i j : ℂ))) = Complex.exp (-(4 * (S i j : ℂ))) ∧
        Complex.exp (-(-2 * -1 * (S i j : ℂ))) = Complex.exp (-(2 * (S i j : ℂ))) ∧
        Complex.exp (-(-2 * 1 * (S i j : ℂ))) = Complex.exp (2 * (S i j : ℂ)) ∧
        Complex.exp (-(-2 * 2 * (S i j : ℂ))) = Complex.exp (4 * (S i j : ℂ)) ∧
        Complex.exp (-(-1 * -2 * (S i j : ℂ))) = Complex.exp (-(2 * (S i j : ℂ))) ∧
        Complex.exp (-(-1 * -1 * (S i j : ℂ))) = Complex.exp (-(S i j : ℂ)) ∧
        Complex.exp (-(-1 * 1 * (S i j : ℂ))) = Complex.exp (S i j : ℂ) ∧
        Complex.exp (-(-1 * 2 * (S i j : ℂ))) = Complex.exp (2 * (S i j : ℂ)) ∧
        Complex.exp (-(1 * -2 * (S i j : ℂ))) = Complex.exp (2 * (S i j : ℂ)) ∧
        Complex.exp (-(1 * -1 * (S i j : ℂ))) = Complex.exp (S i j : ℂ) ∧
        Complex.exp (-(1 * 1 * (S i j : ℂ))) = Complex.exp (-(S i j : ℂ)) ∧
        Complex.exp (-(1 * 2 * (S i j : ℂ))) = Complex.exp (-(2 * (S i j : ℂ))) ∧
        Complex.exp (-(2 * -2 * (S i j : ℂ))) = Complex.exp (4 * (S i j : ℂ)) ∧
        Complex.exp (-(2 * -1 * (S i j : ℂ))) = Complex.exp (2 * (S i j : ℂ)) ∧
        Complex.exp (-(2 * 1 * (S i j : ℂ))) = Complex.exp (-(2 * (S i j : ℂ))) ∧
        Complex.exp (-(2 * 2 * (S i j : ℂ))) = Complex.exp (-(4 * (S i j : ℂ))) := by
      refine ⟨by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring,
        by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring,
        by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring,
        by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring⟩
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := normalize_exps
    rw [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16]
    have diag_exps :
        Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-2 * ((S i i : ℂ) + (S j j : ℂ))) ∧
        Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-2 * ((S i i : ℂ) + (S j j : ℂ))) ∧
        Complex.exp (-((2 ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-2 * ((S i i : ℂ) + (S j j : ℂ))) ∧
        Complex.exp (-((2 ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-2 * ((S i i : ℂ) + (S j j : ℂ))) ∧
        Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(2 * (S i i : ℂ) + (S j j : ℂ) / 2)) ∧
        Complex.exp (-(((-2) ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(2 * (S i i : ℂ) + (S j j : ℂ) / 2)) ∧
        Complex.exp (-((2 ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(2 * (S i i : ℂ) + (S j j : ℂ) / 2)) ∧
        Complex.exp (-((2 ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(2 * (S i i : ℂ) + (S j j : ℂ) / 2)) ∧
        Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-((S i i : ℂ) / 2 + 2 * (S j j : ℂ))) ∧
        Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-((S i i : ℂ) / 2 + 2 * (S j j : ℂ))) ∧
        Complex.exp (-((1 ^ 2 * (S i i : ℂ) + (-2) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-((S i i : ℂ) / 2 + 2 * (S j j : ℂ))) ∧
        Complex.exp (-((1 ^ 2 * (S i i : ℂ) + 2 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-((S i i : ℂ) / 2 + 2 * (S j j : ℂ))) ∧
        Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(((S i i : ℂ) + (S j j : ℂ)) / 2)) ∧
        Complex.exp (-(((-1) ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(((S i i : ℂ) + (S j j : ℂ)) / 2)) ∧
        Complex.exp (-((1 ^ 2 * (S i i : ℂ) + (-1) ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(((S i i : ℂ) + (S j j : ℂ)) / 2)) ∧
        Complex.exp (-((1 ^ 2 * (S i i : ℂ) + 1 ^ 2 * (S j j : ℂ)) / 2)) =
          Complex.exp (-(((S i i : ℂ) + (S j j : ℂ)) / 2)) := by
      refine ⟨by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring,
        by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring,
        by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring,
        by congr 1; ring, by congr 1; ring, by congr 1; ring, by congr 1; ring⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16⟩ := diag_exps
    rw [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16]
    rw [← he22, ← he21, ← he12, ← he11]
    have hI2 : Complex.I⁻¹ ^ 2 = -(1 : ℂ) := by
      rw [inv_pow, Complex.I_sq, inv_neg, inv_one]
    linear_combination
      (1 / 2 : ℂ) * Complex.exp (-2 * ((S i i : ℂ) + (S j j : ℂ))) * h4 +
      (1 / 2 : ℂ) * Complex.exp (-(2 * (S i i : ℂ) + (S j j : ℂ) / 2)) * h2 +
      (1 / 2 : ℂ) * Complex.exp (-((S i i : ℂ) / 2 + 2 * (S j j : ℂ))) * h2 +
      (1 / 2 : ℂ) * Complex.exp (-(((S i i : ℂ) + (S j j : ℂ)) / 2)) * h1 -
      ((Complex.exp (4 * (S i j : ℂ)) - Complex.exp (-(4 * (S i j : ℂ)))) *
          Complex.exp (-2 * ((S i i : ℂ) + (S j j : ℂ))) +
        (Complex.exp (2 * (S i j : ℂ)) - Complex.exp (-(2 * (S i j : ℂ)))) *
          Complex.exp (-(2 * (S i i : ℂ) + (S j j : ℂ) / 2)) +
        (Complex.exp (2 * (S i j : ℂ)) - Complex.exp (-(2 * (S i j : ℂ)))) *
          Complex.exp (-((S i i : ℂ) / 2 + 2 * (S j j : ℂ))) +
        (Complex.exp (S i j : ℂ) - Complex.exp (-(S i j : ℂ))) *
          Complex.exp (-(((S i i : ℂ) + (S j j : ℂ)) / 2))) * ((1 / 2 : ℂ) * hI2)
  rw [hterm_simpl] at hc
  exact Complex.ofReal_inj.mp hc

/-! ### 6. Section 4.3: Laplace Transform Moment Bound and Covariance Formula -/

/-- **Section 4.3 Moment Bound (line 716)**: if `g` is integrable on `Ioi 0` and supported in
`[0, R]` (`R ≥ 0`), then
`∫ t in Ioi 0, |g t * t^k| * exp(-x * t) ≤ (∫ t in Ioi 0, |g t| * exp(|x| * R)) * R^k`. -/
theorem laplaceTransform_moment_bound {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : IntegrableOn g (Set.Ioi 0) volume) (hsupp : ∀ t : ℝ, R < t → g t = 0)
    (x : ℝ) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), |g t * t ^ k| * Real.exp (-x * t) ≤
      ((∫ t in Set.Ioi (0 : ℝ), |g t|) * Real.exp (|x| * R)) * R ^ k := by
  have hdom : IntegrableOn (fun t : ℝ ↦ |g t| * (R ^ k * Real.exp (|x| * R))) (Set.Ioi 0) volume :=
    hg.norm.mul_const _
  have hmono : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)),
      |g t * t ^ k| * Real.exp (-x * t) ≤ |g t| * (R ^ k * Real.exp (|x| * R)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    simp only [Set.mem_Ioi] at ht
    by_cases htR : t ≤ R
    · rw [abs_mul, abs_pow, abs_of_pos ht]
      have hexp : Real.exp (-x * t) ≤ Real.exp (|x| * R) := Real.exp_le_exp.mpr (by
        calc -x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (neg_le_abs x) ht.le
          _ ≤ |x| * R := mul_le_mul_of_nonneg_left htR (abs_nonneg x))
      calc |g t| * t ^ k * Real.exp (-x * t)
          ≤ |g t| * R ^ k * Real.exp (|x| * R) := by gcongr
        _ = |g t| * (R ^ k * Real.exp (|x| * R)) := by ring
    · simp [hsupp t (lt_of_not_ge htR)]
  have hlhs_int : IntegrableOn (fun t : ℝ ↦ |g t * t ^ k| * Real.exp (-x * t))
      (Set.Ioi 0) volume := by
    refine hdom.mono'
      ((hg.aestronglyMeasurable.mul (by fun_prop)).norm.mul (by fun_prop)) ?_
    filter_upwards [hmono] with t ht_le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact ht_le
  refine (integral_mono_ae hlhs_int hdom hmono).trans_eq ?_
  rw [integral_mul_const]
  ring

/-- **Section 4.3 Theorem (Laplace transform covariance formula, line 717)**:
for compactly supported `g₁, g₂ ∈ L¹(Ioi 0)` and `f_m(x) = ∫_{t > 0} g_m(t) exp(-x t) dt`,
`τ_{ij} = ∫_{t₁ > 0} ∫_{t₂ > 0} g₁(t₁) g₂(t₂) (e^{t₁ t₂ σ_{ij}} - 1) *`
`e^{(t₁^2 σ_{ii} + t₂^2 σ_{jj})/2} dt₁ dt₂`. -/
theorem transformedCovPair_laplaceTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {g₁ g₂ : ℝ → ℝ} {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hg₁ : IntegrableOn g₁ (Set.Ioi 0) volume) (hg₂ : IntegrableOn g₂ (Set.Ioi 0) volume)
    (hsupp₁ : ∀ t : ℝ, R₁ < t → g₁ t = 0) (hsupp₂ : ∀ t : ℝ, R₂ < t → g₂ t = 0) :
    transformedCovPair S i j
        (fun x : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), g₁ t * Real.exp (-x * t))
        (fun x : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), g₂ t * Real.exp (-x * t)) =
      ∫ p : ℝ × ℝ in (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)),
        g₁ p.1 * g₂ p.2 * (Real.exp (p.1 * p.2 * S i j) - 1) *
          Real.exp ((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2) := by
  let f₁ : ℝ → ℝ := fun x ↦ ∫ t in Set.Ioi (0 : ℝ), g₁ t * Real.exp (-x * t)
  let f₂ : ℝ → ℝ := fun x ↦ ∫ t in Set.Ioi (0 : ℝ), g₂ t * Real.exp (-x * t)
  let N₁ : ℝ := ∫ t in Set.Ioi (0 : ℝ), |g₁ t|
  let N₂ : ℝ := ∫ t in Set.Ioi (0 : ℝ), |g₂ t|
  have hf₁_bd : ∀ x : ℝ, |f₁ x| ≤ N₁ * Real.exp (R₁ * |x|) := fun x ↦ by
    have h0 := laplaceTransform_moment_bound hR₁ hg₁ hsupp₁ x 0
    simp only [pow_zero, mul_one] at h0
    dsimp only [f₁]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm
      (fun t : ℝ ↦ g₁ t * Real.exp (-x * t))).trans ?_
    have hnorm : (∫ t in Set.Ioi (0 : ℝ), ‖g₁ t * Real.exp (-x * t)‖) =
        ∫ t in Set.Ioi (0 : ℝ), |g₁ t| * Real.exp (-x * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    exact h0.trans_eq (by dsimp only [N₁]; congr 2; ring)
  have hf₂_bd : ∀ x : ℝ, |f₂ x| ≤ N₂ * Real.exp (R₂ * |x|) := fun x ↦ by
    have h0 := laplaceTransform_moment_bound hR₂ hg₂ hsupp₂ x 0
    simp only [pow_zero, mul_one] at h0
    dsimp only [f₂]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm
      (fun t : ℝ ↦ g₂ t * Real.exp (-x * t))).trans ?_
    have hnorm : (∫ t in Set.Ioi (0 : ℝ), ‖g₂ t * Real.exp (-x * t)‖) =
        ∫ t in Set.Ioi (0 : ℝ), |g₂ t| * Real.exp (-x * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    exact h0.trans_eq (by dsimp only [N₂]; congr 2; ring)
  have hf₁_meas : Measurable f₁ := by
    have hcont : Continuous f₁ := by
      rw [continuous_iff_continuousAt]
      intro x₀
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ |g₁ t| * Real.exp ((|x₀| + 1) * R₁))
        (Eventually.of_forall fun _ ↦ (hg₁.aestronglyMeasurable.mul (by fun_prop)))
        (by
          filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
          refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
          simp only [Set.mem_Ioi] at ht
          have hx_abs : |x| ≤ |x₀| + 1 := by
            have hd : |x - x₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
            have h1 := abs_sub_abs_le_abs_sub x x₀
            linarith
          by_cases htR : t ≤ R₁
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp : Real.exp (-x * t) ≤ Real.exp ((|x₀| + 1) * R₁) := Real.exp_le_exp.mpr (by
              calc -x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (neg_le_abs x) ht.le
                _ ≤ (|x₀| + 1) * R₁ := mul_le_mul hx_abs htR ht.le (by positivity))
            gcongr
          · simp [hsupp₁ t (lt_of_not_ge htR)])
        (hg₁.norm.mul_const _)
        (Eventually.of_forall fun t ↦
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_neg.mul continuous_const))).continuousAt)
    exact hcont.measurable
  have hf₂_meas : Measurable f₂ := by
    have hcont : Continuous f₂ := by
      rw [continuous_iff_continuousAt]
      intro x₀
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t : ℝ ↦ |g₂ t| * Real.exp ((|x₀| + 1) * R₂))
        (Eventually.of_forall fun _ ↦ (hg₂.aestronglyMeasurable.mul (by fun_prop)))
        (by
          filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
          refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
          simp only [Set.mem_Ioi] at ht
          have hx_abs : |x| ≤ |x₀| + 1 := by
            have hd : |x - x₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
            have h1 := abs_sub_abs_le_abs_sub x x₀
            linarith
          by_cases htR : t ≤ R₂
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp : Real.exp (-x * t) ≤ Real.exp ((|x₀| + 1) * R₂) := Real.exp_le_exp.mpr (by
              calc -x * t ≤ |x| * t := mul_le_mul_of_nonneg_right (neg_le_abs x) ht.le
                _ ≤ (|x₀| + 1) * R₂ := mul_le_mul hx_abs htR ht.le (by positivity))
            gcongr
          · simp [hsupp₂ t (lt_of_not_ge htR)])
        (hg₂.norm.mul_const _)
        (Eventually.of_forall fun t ↦
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_neg.mul continuous_const))).continuousAt)
    exact hcont.measurable
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hmgf_coord : ∀ (k : ι) (c : ℝ),
      Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (c * |x k|)) μ := by
    intro k c
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) hS (i := k)
    have h0 : (0 : EuclideanSpace ℝ ι) k = 0 := rfl
    rw [h0] at hmp
    have h1 := integrable_exp_mul_abs
      (integrable_exp_mul_gaussianReal (μ := 0) (v := (S k k).toNNReal) c)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := (S k k).toNNReal) (-c))
    exact hmp.integrable_comp_of_integrable h1
  have hf₁_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i)) μ :=
    ((hmgf_coord i R₁).const_mul N₁).mono'
      (hf₁_meas.comp (EuclideanSpace.proj i).continuous.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ hf₁_bd (x i))
  have hf₂_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₂ (x j)) μ :=
    ((hmgf_coord j R₂).const_mul N₂).mono'
      (hf₂_meas.comp (EuclideanSpace.proj j).continuous.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ hf₂_bd (x j))
  have hmul_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i) * f₂ (x j)) μ := by
    have hsq1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp ((2 * R₁) * |x i|)) μ :=
      hmgf_coord i (2 * R₁)
    have hsq2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp ((2 * R₂) * |x j|)) μ :=
      hmgf_coord j (2 * R₂)
    have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦
        (N₁ * N₂) * ((Real.exp ((2 * R₁) * |x i|) + Real.exp ((2 * R₂) * |x j|)) / 2)) μ :=
      ((hsq1.add hsq2).div_const 2).const_mul (N₁ * N₂)
    refine hdom.mono'
      ((hf₁_meas.comp (EuclideanSpace.proj i).continuous.measurable).mul
        (hf₂_meas.comp (EuclideanSpace.proj j).continuous.measurable)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hab : Real.exp (R₁ * |x i|) * Real.exp (R₂ * |x j|) ≤
        (Real.exp ((2 * R₁) * |x i|) + Real.exp ((2 * R₂) * |x j|)) / 2 := by
      have hsq_nonneg : 0 ≤ (Real.exp (R₁ * |x i|) - Real.exp (R₂ * |x j|)) ^ 2 := sq_nonneg _
      have he1 : Real.exp (R₁ * |x i|) ^ 2 = Real.exp ((2 * R₁) * |x i|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have he2 : Real.exp (R₂ * |x j|) ^ 2 = Real.exp ((2 * R₂) * |x j|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      linarith
    have hN1_nn : 0 ≤ N₁ := integral_nonneg fun _ ↦ abs_nonneg _
    have hN2_nn : 0 ≤ N₂ := integral_nonneg fun _ ↦ abs_nonneg _
    calc |f₁ (x i)| * |f₂ (x j)|
        ≤ (N₁ * Real.exp (R₁ * |x i|)) * (N₂ * Real.exp (R₂ * |x j|)) :=
          mul_le_mul (hf₁_bd _) (hf₂_bd _) (abs_nonneg _) (by positivity)
      _ = (N₁ * N₂) * (Real.exp (R₁ * |x i|) * Real.exp (R₂ * |x j|)) := by ring
      _ ≤ (N₁ * N₂) * ((Real.exp ((2 * R₁) * |x i|) + Real.exp ((2 * R₂) * |x j|)) / 2) := by
          gcongr
  have hmgf_lin : ∀ (t₁ t₂ : ℝ),
      ∫ x : EuclideanSpace ℝ ι, Real.exp (-t₁ * x i - t₂ * x j) ∂μ =
        Real.exp ((t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j) / 2) := by
    intro t₁ t₂
    let θ : EuclideanSpace ℝ ι :=
      (WithLp.equiv 2 (ι → ℝ)).symm
        (fun k : ι ↦ (if k = i then -t₁ else 0) + (if k = j then -t₂ else 0))
    have hθ_apply : ∀ k : ι,
        θ k = (if k = i then -t₁ else 0) + (if k = j then -t₂ else 0) :=
      fun _ ↦ rfl
    have hθ_inner : ∀ x : EuclideanSpace ℝ ι, inner ℝ θ x = -t₁ * x i - t₂ * x j := by
      intro x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hθ_apply,
        mul_add, mul_ite, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hsymm : S j i = S i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
    have hquad : inner ℝ θ (S.toEuclideanLin θ) =
        t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j := by
      have hvec : ∀ k : ι,
          (S.toEuclideanLin θ) k = -(t₁ * S k i + t₂ * S k j) := by
        intro k
        change (S.mulVec θ.ofLp) k = _
        have hθ_ofLp : ∀ l : ι,
            θ.ofLp l = (if l = i then -t₁ else 0) + (if l = j then -t₂ else 0) :=
          fun _ ↦ rfl
        simp only [Matrix.mulVec, dotProduct, hθ_ofLp,
          mul_add, mul_ite, mul_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hθ_inner, hvec i, hvec j, hsymm]; ring
    have hm := TauCeti.Probability.mgf_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) θ hS 1
    rw [mgf] at hm
    simp only [inner_zero_right, mul_zero, one_pow, one_div, zero_add, hquad] at hm
    have hmul2 : (2 : ℝ)⁻¹ * (t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j) =
        (t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j) / 2 := by ring
    rw [hmul2] at hm
    convert hm using 2
    ext x
    rw [one_mul, hθ_inner x]
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hf₁_int hf₂_int hmul_int]
  let μ₁ := volume.restrict (Set.Ioi (0 : ℝ))
  have hmean1 : ∫ x : EuclideanSpace ℝ ι, f₁ (x i) ∂μ =
      ∫ t₁ : ℝ, g₁ t₁ * Real.exp (t₁ ^ 2 * S i i / 2) ∂μ₁ := by
    let F : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦ g₁ p.1 * Real.exp (-p.1 * p.2 i)
    have hF_int : Integrable F (μ₁.prod μ) := by
      have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦
          |g₁ p.1| * Real.exp (R₁ * |p.2 i|)) (μ₁.prod μ) :=
        hg₁.norm.mul_prod (hmgf_coord i R₁)
      refine hdom.mono' ((hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul (by fun_prop)) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioi)] with p ht0
      simp only [Set.mem_Ioi] at ht0
      by_cases htR : p.1 ≤ R₁
      · dsimp only [F]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-p.1 * p.2 i) ≤ Real.exp (R₁ * |p.2 i|) := Real.exp_le_exp.mpr (by
          calc -p.1 * p.2 i ≤ p.1 * |p.2 i| := by
                nlinarith [neg_le_abs (p.2 i), abs_nonneg (p.2 i)]
            _ ≤ R₁ * |p.2 i| := mul_le_mul_of_nonneg_right htR (abs_nonneg _))
        gcongr
      · simp [F, hsupp₁ p.1 (lt_of_not_ge htR)]
    have h1_eq : (∫ x : EuclideanSpace ℝ ι, f₁ (x i) ∂μ) =
        ∫ x : EuclideanSpace ℝ ι, ∫ t₁ : ℝ, F (t₁, x) ∂μ₁ ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun t₁ _ ↦ ?_
      dsimp only [F]; ring_nf
    rw [h1_eq, ← integral_prod_symm F hF_int, integral_prod F hF_int]
    refine integral_congr_ae (.of_forall fun t₁ ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul]
    congr 1
    have h := hmgf_lin t₁ 0
    simpa [mul_zero, zero_mul, sub_zero, add_zero] using h
  have hmean2 : ∫ x : EuclideanSpace ℝ ι, f₂ (x j) ∂μ =
      ∫ t₂ : ℝ, g₂ t₂ * Real.exp (t₂ ^ 2 * S j j / 2) ∂μ₁ := by
    let F : ℝ × EuclideanSpace ℝ ι → ℝ := fun p ↦ g₂ p.1 * Real.exp (-p.1 * p.2 j)
    have hF_int : Integrable F (μ₁.prod μ) := by
      have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ ι ↦
          |g₂ p.1| * Real.exp (R₂ * |p.2 j|)) (μ₁.prod μ) :=
        hg₂.norm.mul_prod (hmgf_coord j R₂)
      refine hdom.mono' ((hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul (by fun_prop)) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioi)] with p ht0
      simp only [Set.mem_Ioi] at ht0
      by_cases htR : p.1 ≤ R₂
      · dsimp only [F]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-p.1 * p.2 j) ≤ Real.exp (R₂ * |p.2 j|) := Real.exp_le_exp.mpr (by
          calc -p.1 * p.2 j ≤ p.1 * |p.2 j| := by
                nlinarith [neg_le_abs (p.2 j), abs_nonneg (p.2 j)]
            _ ≤ R₂ * |p.2 j| := mul_le_mul_of_nonneg_right htR (abs_nonneg _))
        gcongr
      · simp [F, hsupp₂ p.1 (lt_of_not_ge htR)]
    have h2_eq : (∫ x : EuclideanSpace ℝ ι, f₂ (x j) ∂μ) =
        ∫ x : EuclideanSpace ℝ ι, ∫ t₂ : ℝ, F (t₂, x) ∂μ₁ ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      refine setIntegral_congr_fun measurableSet_Ioi fun t₂ _ ↦ ?_
      dsimp only [F]; ring_nf
    rw [h2_eq, ← integral_prod_symm F hF_int, integral_prod F hF_int]
    refine integral_congr_ae (.of_forall fun t₂ ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul]
    congr 1
    have h := hmgf_lin 0 t₂
    simpa [mul_zero, zero_mul, zero_sub, zero_add] using h
  have hjoint : ∫ x : EuclideanSpace ℝ ι, f₁ (x i) * f₂ (x j) ∂μ =
      ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
        Real.exp ((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2)
        ∂(μ₁.prod μ₁) := by
    let F : (ℝ × ℝ) × EuclideanSpace ℝ ι → ℝ := fun q ↦
      g₁ q.1.1 * g₂ q.1.2 * Real.exp (-q.1.1 * q.2 i - q.1.2 * q.2 j)
    have hdom_x : Integrable (fun x : EuclideanSpace ℝ ι ↦
        (Real.exp ((2 * R₁) * |x i|) + Real.exp ((2 * R₂) * |x j|)) / 2) μ :=
      ((hmgf_coord i (2 * R₁)).add (hmgf_coord j (2 * R₂))).div_const 2
    have hF_int : Integrable F ((μ₁.prod μ₁).prod μ) := by
      have hg₁_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₁ p.1) (μ₁.prod μ₁) :=
        hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst
      have hg₂_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₂ p.2) (μ₁.prod μ₁) :=
        hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd
      refine ((hg₁.norm.mul_prod hg₂.norm).mul_prod hdom_x).mono'
        (((hg₁_m.mul hg₂_m).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul (by fun_prop)) ?_
      have hpos : ∀ᵐ q : (ℝ × ℝ) × EuclideanSpace ℝ ι ∂((μ₁.prod μ₁).prod μ),
          0 < q.1.1 ∧ 0 < q.1.2 :=
        Measure.quasiMeasurePreserving_fst.ae
          ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
            (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)))
      filter_upwards [hpos] with q ⟨ht1_0, ht2_0⟩
      by_cases ht1 : q.1.1 ≤ R₁
      · by_cases ht2 : q.1.2 ≤ R₂
        · dsimp only [F]
          simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-q.1.1 * q.2 i - q.1.2 * q.2 j) ≤
              (Real.exp ((2 * R₁) * |q.2 i|) + Real.exp ((2 * R₂) * |q.2 j|)) / 2 := by
            have h1 : -q.1.1 * q.2 i ≤ R₁ * |q.2 i| := by
              calc -q.1.1 * q.2 i ≤ q.1.1 * |q.2 i| := by
                    nlinarith [neg_le_abs (q.2 i), abs_nonneg (q.2 i)]
                _ ≤ R₁ * |q.2 i| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
            have h2 : -q.1.2 * q.2 j ≤ R₂ * |q.2 j| := by
              calc -q.1.2 * q.2 j ≤ q.1.2 * |q.2 j| := by
                    nlinarith [neg_le_abs (q.2 j), abs_nonneg (q.2 j)]
                _ ≤ R₂ * |q.2 j| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
            have hmul : Real.exp (-q.1.1 * q.2 i - q.1.2 * q.2 j) ≤
                Real.exp (R₁ * |q.2 i|) * Real.exp (R₂ * |q.2 j|) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
            have hsq_nn : 0 ≤ (Real.exp (R₁ * |q.2 i|) - Real.exp (R₂ * |q.2 j|)) ^ 2 := sq_nonneg _
            have he1 : Real.exp (R₁ * |q.2 i|) ^ 2 = Real.exp ((2 * R₁) * |q.2 i|) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            have he2 : Real.exp (R₂ * |q.2 j|) ^ 2 = Real.exp ((2 * R₂) * |q.2 j|) := by
              rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
            linarith
          gcongr
        · simp [F, hsupp₂ q.1.2 (lt_of_not_ge ht2)]
      · simp [F, hsupp₁ q.1.1 (lt_of_not_ge ht1)]
    have h1 : ∫ x : EuclideanSpace ℝ ι, f₁ (x i) * f₂ (x j) ∂μ =
        ∫ x : EuclideanSpace ℝ ι, ∫ p : ℝ × ℝ, F (p, x) ∂(μ₁.prod μ₁) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have hint1 : Integrable (fun t₁ : ℝ ↦ g₁ t₁ * Real.exp (-t₁ * x i)) μ₁ := by
        refine (hg₁.norm.const_mul (Real.exp (R₁ * |x i|))).mono'
          (hg₁.aestronglyMeasurable.mul (by fun_prop)) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t₁ ht1_0 ↦ ?_
        simp only [Set.mem_Ioi] at ht1_0
        by_cases ht1 : t₁ ≤ R₁
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 : -t₁ * x i ≤ R₁ * |x i| := by
            calc -t₁ * x i ≤ t₁ * |x i| := by nlinarith [neg_le_abs (x i), abs_nonneg (x i)]
              _ ≤ R₁ * |x i| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg _)
          have hexp := Real.exp_le_exp.mpr h1
          calc |g₁ t₁| * Real.exp (-t₁ * x i) ≤ |g₁ t₁| * Real.exp (R₁ * |x i|) := by gcongr
            _ = Real.exp (R₁ * |x i|) * |g₁ t₁| := mul_comm _ _
        · simp [hsupp₁ t₁ (lt_of_not_ge ht1)]
      have hint2 : Integrable (fun t₂ : ℝ ↦ g₂ t₂ * Real.exp (-t₂ * x j)) μ₁ := by
        refine (hg₂.norm.const_mul (Real.exp (R₂ * |x j|))).mono'
          (hg₂.aestronglyMeasurable.mul (by fun_prop)) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t₂ ht2_0 ↦ ?_
        simp only [Set.mem_Ioi] at ht2_0
        by_cases ht2 : t₂ ≤ R₂
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h2 : -t₂ * x j ≤ R₂ * |x j| := by
            calc -t₂ * x j ≤ t₂ * |x j| := by nlinarith [neg_le_abs (x j), abs_nonneg (x j)]
              _ ≤ R₂ * |x j| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg _)
          have hexp := Real.exp_le_exp.mpr h2
          calc |g₂ t₂| * Real.exp (-t₂ * x j) ≤ |g₂ t₂| * Real.exp (R₂ * |x j|) := by gcongr
            _ = Real.exp (R₂ * |x j|) * |g₂ t₂| := mul_comm _ _
        · simp [hsupp₂ t₂ (lt_of_not_ge ht2)]
      dsimp only [f₁, f₂, F]
      have hprod_eq := integral_prod_mul (μ := μ₁) (ν := μ₁)
        (fun t₁ : ℝ ↦ g₁ t₁ * Real.exp (-t₁ * x i))
        (fun t₂ : ℝ ↦ g₂ t₂ * Real.exp (-t₂ * x j))
      have hre1 : (∫ t : ℝ in Set.Ioi 0, g₁ t * Real.exp (-x i * t)) =
          ∫ t₁ : ℝ, g₁ t₁ * Real.exp (-t₁ * x i) ∂μ₁ :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
      have hre2 : (∫ t : ℝ in Set.Ioi 0, g₂ t * Real.exp (-x j * t)) =
          ∫ t₂ : ℝ, g₂ t₂ * Real.exp (-t₂ * x j) ∂μ₁ :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
      rw [hre1, hre2, ← hprod_eq]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      have hexp : Real.exp (-p.1 * x i) * Real.exp (-p.2 * x j) =
          Real.exp (-p.1 * x i - p.2 * x j) := by rw [← Real.exp_add]; congr 1; ring
      calc g₁ p.1 * Real.exp (-p.1 * x i) * (g₂ p.2 * Real.exp (-p.2 * x j))
          = g₁ p.1 * g₂ p.2 * (Real.exp (-p.1 * x i) * Real.exp (-p.2 * x j)) := by ring
        _ = _ := by rw [hexp]
    rw [h1, ← integral_prod_symm F hF_int, integral_prod F hF_int]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul, hmgf_lin p.1 p.2]
  have h1_int : Integrable (fun t₁ : ℝ ↦ g₁ t₁ * Real.exp (t₁ ^ 2 * S i i / 2)) μ₁ := by
    refine (hg₁.norm.const_mul (Real.exp (R₁ ^ 2 * S i i / 2))).mono'
      (hg₁.aestronglyMeasurable.mul (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t₁ ht1_0 ↦ ?_
    simp only [Set.mem_Ioi] at ht1_0
    by_cases ht1 : t₁ ≤ R₁
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hii := hS.diag_nonneg (i := i)
      have hsq : t₁ ^ 2 ≤ R₁ ^ 2 := by nlinarith
      have hexp : Real.exp (t₁ ^ 2 * S i i / 2) ≤ Real.exp (R₁ ^ 2 * S i i / 2) :=
        Real.exp_le_exp.mpr (by gcongr)
      calc |g₁ t₁| * Real.exp (t₁ ^ 2 * S i i / 2) ≤ |g₁ t₁| * Real.exp (R₁ ^ 2 * S i i / 2) := by
            gcongr
        _ = Real.exp (R₁ ^ 2 * S i i / 2) * |g₁ t₁| := mul_comm _ _
    · simp [hsupp₁ t₁ (lt_of_not_ge ht1)]
  have h2_int : Integrable (fun t₂ : ℝ ↦ g₂ t₂ * Real.exp (t₂ ^ 2 * S j j / 2)) μ₁ := by
    refine (hg₂.norm.const_mul (Real.exp (R₂ ^ 2 * S j j / 2))).mono'
      (hg₂.aestronglyMeasurable.mul (by fun_prop)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t₂ ht2_0 ↦ ?_
    simp only [Set.mem_Ioi] at ht2_0
    by_cases ht2 : t₂ ≤ R₂
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hjj := hS.diag_nonneg (i := j)
      have hsq : t₂ ^ 2 ≤ R₂ ^ 2 := by nlinarith
      have hexp : Real.exp (t₂ ^ 2 * S j j / 2) ≤ Real.exp (R₂ ^ 2 * S j j / 2) :=
        Real.exp_le_exp.mpr (by gcongr)
      calc |g₂ t₂| * Real.exp (t₂ ^ 2 * S j j / 2) ≤ |g₂ t₂| * Real.exp (R₂ ^ 2 * S j j / 2) := by
            gcongr
        _ = Real.exp (R₂ ^ 2 * S j j / 2) * |g₂ t₂| := mul_comm _ _
    · simp [hsupp₂ t₂ (lt_of_not_ge ht2)]
  have hprod_means : (∫ t₁ : ℝ, g₁ t₁ * Real.exp (t₁ ^ 2 * S i i / 2) ∂μ₁) *
      (∫ t₂ : ℝ, g₂ t₂ * Real.exp (t₂ ^ 2 * S j j / 2) ∂μ₁) =
      ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
        Real.exp ((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2) ∂(μ₁.prod μ₁) := by
    have hprod_eq := integral_prod_mul (μ := μ₁) (ν := μ₁)
      (fun t₁ : ℝ ↦ g₁ t₁ * Real.exp (t₁ ^ 2 * S i i / 2))
      (fun t₂ : ℝ ↦ g₂ t₂ * Real.exp (t₂ ^ 2 * S j j / 2))
    rw [← hprod_eq]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    calc g₁ p.1 * Real.exp (p.1 ^ 2 * S i i / 2) * (g₂ p.2 * Real.exp (p.2 ^ 2 * S j j / 2))
        = g₁ p.1 * g₂ p.2 * (Real.exp (p.1 ^ 2 * S i i / 2) *
            Real.exp (p.2 ^ 2 * S j j / 2)) := by ring
      _ = g₁ p.1 * g₂ p.2 * Real.exp ((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hint_a : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
      Real.exp ((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2))
      (μ₁.prod μ₁) := by
    let B : ℝ := Real.exp ((R₁ ^ 2 * S i i + 2 * R₁ * R₂ * |S i j| + R₂ ^ 2 * S j j) / 2)
    have hg₁_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₁ p.1) (μ₁.prod μ₁) :=
      hg₁.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hg₂_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g₂ p.2) (μ₁.prod μ₁) :=
      hg₂.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd
    refine ((hg₁.norm.mul_prod hg₂.norm).const_mul B).mono'
      ((hg₁_m.mul hg₂_m).mul (by fun_prop)) ?_
    have hpos : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₁), 0 < p.1 ∧ 0 < p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
    filter_upwards [hpos] with p ⟨ht1_0, ht2_0⟩
    by_cases ht1 : p.1 ≤ R₁
    · by_cases ht2 : p.2 ≤ R₂
      · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hii := hS.diag_nonneg (i := i); have hjj := hS.diag_nonneg (i := j)
        have hs1 : p.1 ^ 2 ≤ R₁ ^ 2 := by nlinarith
        have hs2 : p.2 ^ 2 ≤ R₂ ^ 2 := by nlinarith
        have h12 : 2 * p.1 * p.2 * S i j ≤ 2 * R₁ * R₂ * |S i j| := by
          calc 2 * p.1 * p.2 * S i j ≤ 2 * p.1 * p.2 * |S i j| :=
                mul_le_mul_of_nonneg_left (le_abs_self (S i j)) (by positivity)
            _ ≤ 2 * R₁ * R₂ * |S i j| := by gcongr
        have hexp : Real.exp ((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2) ≤
            B := by dsimp only [B]; exact Real.exp_le_exp.mpr (by gcongr)
        calc |g₁ p.1| * |g₂ p.2| *
              Real.exp ((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2)
            ≤ |g₁ p.1| * |g₂ p.2| * B := by gcongr
          _ = B * (|g₁ p.1| * |g₂ p.2|) := by ring
      · simp [hsupp₂ p.2 (lt_of_not_ge ht2)]
    · simp [hsupp₁ p.1 (lt_of_not_ge ht1)]
  have hint_b : Integrable (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2 *
      Real.exp ((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2)) (μ₁.prod μ₁) := by
    have hprod := h1_int.mul_prod h2_int
    refine hprod.congr (.of_forall fun p ↦ ?_)
    dsimp only
    calc g₁ p.1 * Real.exp (p.1 ^ 2 * S i i / 2) * (g₂ p.2 * Real.exp (p.2 ^ 2 * S j j / 2))
        = g₁ p.1 * g₂ p.2 * (Real.exp (p.1 ^ 2 * S i i / 2) *
            Real.exp (p.2 ^ 2 * S j j / 2)) := by ring
      _ = g₁ p.1 * g₂ p.2 * Real.exp ((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2) := by
          rw [← Real.exp_add]; congr 2; ring
  have hprod_meas : μ₁.prod μ₁ =
      (volume.prod volume).restrict ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ))) :=
    Measure.prod_restrict (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ))
  rw [hmean1, hmean2, hjoint, hprod_means, ← integral_sub hint_a hint_b, hprod_meas]
  refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
  have hexp_split : Real.exp ((p.1 ^ 2 * S i i + 2 * p.1 * p.2 * S i j + p.2 ^ 2 * S j j) / 2) =
      Real.exp (p.1 * p.2 * S i j) * Real.exp ((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  ring

/-! ### 7. Source Discrepancy Counterexamples (`E3`, `E4`) -/

/-- **Erratum E3 example counterexample (`paper.tex`, line 708)**: at
`S = bivariateCovMatrix 2 2 1`, the true covariance of `f(x) = sin x + sin (2 x)` strictly
disagrees with the printed formula that squares the marginal variances `σ_{ii}^2, σ_{jj}^2` in the
exponents. -/
theorem transformedCovPair_sin_add_sin_two_mul_ne_printed_sq :
    let S := bivariateCovMatrix 2 2 1
    let f : ℝ → ℝ := fun x ↦ Real.sin x + Real.sin (2 * x)
    transformedCovPair S 0 1 f f ≠
      Real.sinh (4 * S 0 1) * Real.exp (-2 * (S 0 0 ^ 2 + S 1 1 ^ 2)) +
        Real.sinh (2 * S 0 1) * Real.exp (-(2 * S 0 0 ^ 2 + S 1 1 ^ 2 / 2)) +
        Real.sinh (2 * S 0 1) * Real.exp (-(S 0 0 ^ 2 / 2 + 2 * S 1 1 ^ 2)) +
        Real.sinh (S 0 1) * Real.exp (-((S 0 0 ^ 2 + S 1 1 ^ 2) / 2)) := by
  dsimp only
  have hS : (bivariateCovMatrix 2 2 1).PosSemidef :=
    (posDef_bivariateCovMatrix (by norm_num) (by norm_num) (by norm_num)).posSemidef
  rw [transformedCovPair_sin_add_sin_two_mul hS 0 1]
  simp only [bivariateCovMatrix_zero_zero, bivariateCovMatrix_one_one, bivariateCovMatrix_zero_one]
  have hsinh_pos : ∀ {u : ℝ}, 0 < u → 0 < Real.sinh u := fun {u} hu ↦ by
    rw [Real.sinh_eq]
    have hexp : Real.exp (-u) < Real.exp u := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hs4 : 0 < Real.sinh (4 * (1 : ℝ)) := hsinh_pos (by positivity)
  have hs2 : 0 < Real.sinh (2 * (1 : ℝ)) := hsinh_pos (by positivity)
  have hs1 : 0 < Real.sinh (1 : ℝ) := hsinh_pos zero_lt_one
  have he1 : Real.exp (-2 * ((2 : ℝ) ^ 2 + 2 ^ 2)) < Real.exp (-2 * ((2 : ℝ) + 2)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have he2 : Real.exp (-(2 * (2 : ℝ) ^ 2 + 2 ^ 2 / 2)) < Real.exp (-(2 * (2 : ℝ) + 2 / 2)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have he3 : Real.exp (-((2 : ℝ) ^ 2 / 2 + 2 * 2 ^ 2)) < Real.exp (-((2 : ℝ) / 2 + 2 * 2)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have he4 : Real.exp (-(((2 : ℝ) ^ 2 + 2 ^ 2) / 2)) < Real.exp (-(((2 : ℝ) + 2) / 2)) :=
    Real.exp_lt_exp.mpr (by norm_num)
  have ht1 := mul_lt_mul_of_pos_left he1 hs4
  have ht2 := mul_lt_mul_of_pos_left he2 hs2
  have ht3 := mul_lt_mul_of_pos_left he3 hs2
  have ht4 := mul_lt_mul_of_pos_left he4 hs1
  exact (add_lt_add (add_lt_add (add_lt_add ht1 ht2) ht3) ht4).ne'

/-- **Erratum E3 general theorem counterexample (`paper.tex`, line 700)**: for `f(x) = cos x`
written as `(1/2) e^{-i x} + (1/2) e^{i x}` on `S = bivariateCovMatrix 2 2 1`, the true covariance
strictly disagrees with the printed `σ_{ii}^2, σ_{jj}^2` finite Fourier series sum. -/
theorem transformedCovPair_fourierSeries_ne_printed_sq :
    let S := bivariateCovMatrix 2 2 1
    let s : Finset ℤ := {-1, 1}
    let a : ℤ → ℂ := fun _ ↦ (1 / 2 : ℂ)
    (transformedCovPair S 0 1 Real.cos Real.cos : ℂ) ≠
      ∑ n ∈ s, ∑ m ∈ s, a n * a m *
        (Complex.exp (-((n : ℂ) * (m : ℂ) * (S 0 1 : ℂ))) - 1) *
        Complex.exp (-(((n : ℂ) ^ 2 * (S 0 0 : ℂ) ^ 2 + (m : ℂ) ^ 2 * (S 1 1 : ℂ) ^ 2) / 2)) := by
  dsimp only
  let S := bivariateCovMatrix 2 2 1
  let s : Finset ℤ := {-1, 1}
  let a : ℤ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hS : S.PosSemidef :=
    (posDef_bivariateCovMatrix (by norm_num) (by norm_num) (by norm_num)).posSemidef
  have hs_sum : ∀ φ : ℤ → ℂ, (∑ n ∈ s, φ n) = φ (-1) + φ 1 := fun φ ↦ by simp [s]
  have hf : ∀ x : ℝ, (∑ n ∈ s, a n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) =
      (Real.cos x : ℂ) := fun x ↦ by
    rw [hs_sum]
    dsimp only [a]
    push_cast
    have he1 : Complex.exp ((x : ℂ) * Complex.I) = Complex.cos x + Complex.sin x * Complex.I :=
      Complex.exp_mul_I x
    have he2 : Complex.exp (-(x : ℂ) * Complex.I) = Complex.cos x - Complex.sin x * Complex.I := by
      rw [Complex.exp_mul_I (-(x : ℂ)), Complex.cos_neg, Complex.sin_neg]; ring
    rw [show Complex.I * -1 * (x : ℂ) = -(x : ℂ) * Complex.I by ring,
      show Complex.I * 1 * (x : ℂ) = (x : ℂ) * Complex.I by ring, he1, he2]
    ring
  have heval : ∀ v : ℝ,
      (∑ n ∈ s, ∑ m ∈ s, a n * a m *
        (Complex.exp (-((n : ℂ) * (m : ℂ) * (1 : ℂ))) - 1) *
        Complex.exp (-(((n : ℂ) ^ 2 * (v : ℂ) + (m : ℂ) ^ 2 * (v : ℂ)) / 2))) =
      (((1 / 2) * (Real.exp 1 + Real.exp (-1) - 2) * Real.exp (-v) : ℝ) : ℂ) := fun v ↦ by
    rw [hs_sum, hs_sum, hs_sum]
    dsimp only [a]
    have h1 : -((-1 : ℤ) * (-1 : ℤ) * (1 : ℂ)) = ((-1 : ℝ) : ℂ) := by push_cast; ring
    have h2 : -((-1 : ℤ) * (1 : ℤ) * (1 : ℂ)) = ((1 : ℝ) : ℂ) := by push_cast; ring
    have h3 : -((1 : ℤ) * (-1 : ℤ) * (1 : ℂ)) = ((1 : ℝ) : ℂ) := by push_cast; ring
    have h4 : -((1 : ℤ) * (1 : ℤ) * (1 : ℂ)) = ((-1 : ℝ) : ℂ) := by push_cast; ring
    have hv1 : -((((-1 : ℤ) : ℂ) ^ 2 * (v : ℂ) + ((-1 : ℤ) : ℂ) ^ 2 * (v : ℂ)) / 2) =
        ((-v : ℝ) : ℂ) := by push_cast; ring
    have hv2 : -((((-1 : ℤ) : ℂ) ^ 2 * (v : ℂ) + ((1 : ℤ) : ℂ) ^ 2 * (v : ℂ)) / 2) =
        ((-v : ℝ) : ℂ) := by push_cast; ring
    have hv3 : -((((1 : ℤ) : ℂ) ^ 2 * (v : ℂ) + ((-1 : ℤ) : ℂ) ^ 2 * (v : ℂ)) / 2) =
        ((-v : ℝ) : ℂ) := by push_cast; ring
    have hv4 : -((((1 : ℤ) : ℂ) ^ 2 * (v : ℂ) + ((1 : ℤ) : ℂ) ^ 2 * (v : ℂ)) / 2) =
        ((-v : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h4, hv1, hv2, hv3, hv4,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [transformedCovPair_fourierSeries hS 0 1 s s a a hf hf]
  change (∑ n ∈ s, ∑ m ∈ s, a n * a m *
        (Complex.exp (-((n : ℂ) * (m : ℂ) * (S 0 1 : ℂ))) - 1) *
        Complex.exp (-(((n : ℂ) ^ 2 * (S 0 0 : ℂ) + (m : ℂ) ^ 2 * (S 1 1 : ℂ)) / 2))) ≠
      ∑ n ∈ s, ∑ m ∈ s, a n * a m *
        (Complex.exp (-((n : ℂ) * (m : ℂ) * (S 0 1 : ℂ))) - 1) *
        Complex.exp (-(((n : ℂ) ^ 2 * (S 0 0 : ℂ) ^ 2 + (m : ℂ) ^ 2 * (S 1 1 : ℂ) ^ 2) / 2))
  have hS00 : (S 0 0 : ℂ) = ((2 : ℝ) : ℂ) := by simp [S]
  have hS11 : (S 1 1 : ℂ) = ((2 : ℝ) : ℂ) := by simp [S]
  have hS01 : (S 0 1 : ℂ) = 1 := by simp [S]
  have hS2 : (((2 : ℝ) : ℂ)) ^ 2 = ((4 : ℝ) : ℂ) := by norm_num
  rw [hS00, hS11, hS01, hS2, heval 2, heval 4, ne_eq, Complex.ofReal_inj]
  have hcosh_pos : 0 < Real.exp 1 + Real.exp (-1) - 2 := by
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hne : Real.exp 1 - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr one_pos).ne'
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_ne_zero hne
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hexp_lt : Real.exp (-4) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
  intro hre
  nlinarith

/-- **Erratum E4 counterexample (`paper.tex`, line 717)**: for the compactly supported indicator
`g = Set.indicator (Set.Ioc 0 1) 1` (which satisfies all hypotheses of
`transformedCovPair_laplaceTransform`) and `f(x) = ∫_{t > 0} g(t) e^{-x t} dt` on `section7Cov`,
the true covariance is strictly positive whereas the literally printed Section 4.3 integral with
`(e^{-t₁ t₂ σ_{ij}} - 1) e^{-(t₁ σ_{ii} + t₂ σ_{jj})/2}` is nonpositive. -/
theorem transformedCovPair_laplaceTransform_indicator_Ioc_ne_printed :
    let g : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) 1
    let f : ℝ → ℝ := fun x ↦ ∫ t in Set.Ioi (0 : ℝ), g t * Real.exp (-x * t)
    transformedCovPair section7Cov 0 1 f f ≠
      ∫ p : ℝ × ℝ in (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)),
        g p.1 * g p.2 * (Real.exp (-(p.1 * p.2 * section7Cov 0 1)) - 1) *
          Real.exp (-((p.1 * section7Cov 0 0 + p.2 * section7Cov 1 1) / 2)) := by
  dsimp only
  let g : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) 1
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc).integrableOn
  have hsupp : ∀ t : ℝ, 1 < t → g t = 0 := fun t ht ↦
    Set.indicator_of_notMem (fun h : t ∈ Set.Ioc (0 : ℝ) 1 ↦ not_le.mpr ht h.2) _
  rw [transformedCovPair_laplaceTransform section7Cov_posSemidef 0 1 zero_le_one zero_le_one
    hg_int hg_int hsupp hsupp]
  simp only [section7Cov_zero_zero, section7Cov_one_one, section7Cov_zero_one]
  -- 1) True Laplace covariance integral is strictly positive
  let K_true : ℝ × ℝ → ℝ := fun p ↦
    g p.1 * g p.2 * (Real.exp (p.1 * p.2 * (1 / 4)) - 1) *
      Real.exp ((p.1 ^ 2 * 1 + p.2 ^ 2 * 1) / 2)
  have hK_true_int : IntegrableOn K_true ((Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ))) volume := by
    let Q : Set (ℝ × ℝ) := (Set.Ioc (0 : ℝ) 1) ×ˢ (Set.Ioc (0 : ℝ) 1)
    have hQ_lt : volume Q < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    have hdom : Integrable (Set.indicator Q (fun _ ↦ Real.exp (1 / 4) * Real.exp 1)) volume :=
      (integrableOn_const (hs := hQ_lt.ne)).integrable_indicator
        (measurableSet_Ioc.prod measurableSet_Ioc)
    refine hdom.integrableOn.mono'
      ((((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd) |>.mul
        (by fun_prop) |>.mul (by fun_prop)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p _ ↦ ?_
    by_cases hp1 : p.1 ∈ Set.Ioc (0 : ℝ) 1
    · by_cases hp2 : p.2 ∈ Set.Ioc (0 : ℝ) 1
      · have hpQ : p ∈ Q := ⟨hp1, hp2⟩
        simp only [K_true, g, Q, hpQ, hp1, hp2, Set.indicator_of_mem, Pi.one_apply, one_mul,
          mul_one, Real.norm_eq_abs]
        have hp12_nn : 0 ≤ p.1 * p.2 * (1 / 4) := by
          have := hp1.1; have := hp2.1; positivity
        have hexp_ge1 : 1 ≤ Real.exp (p.1 * p.2 * (1 / 4)) := Real.one_le_exp hp12_nn
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hexp_ge1), abs_of_pos (Real.exp_pos _)]
        have he1 : Real.exp (p.1 * p.2 * (1 / 4)) - 1 ≤ Real.exp (1 / 4) := by
          have hle : p.1 * p.2 * (1 / 4) ≤ 1 / 4 := by
            nlinarith [hp1.1, hp1.2, hp2.1, hp2.2]
          linarith [Real.exp_le_exp.mpr hle]
        have he2 : Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 2) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by nlinarith [hp1.1, hp1.2, hp2.1, hp2.2])
        exact mul_le_mul he1 he2 (Real.exp_pos _).le (Real.exp_pos _).le
      · have hpQ : p ∉ Q := fun h ↦ hp2 h.2
        simp [K_true, g, Q, hpQ, hp2]
    · have hpQ : p ∉ Q := fun h ↦ hp1 h.1
      simp [K_true, g, Q, hpQ, hp1]
  have hK_true_nn : ∀ p ∈ (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)), 0 ≤ K_true p := by
    intro p ⟨hp1, hp2⟩
    simp only [Set.mem_Ioi] at hp1 hp2
    dsimp only [K_true, g]
    have hg1 : 0 ≤ Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℝ) p.1 :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hg2 : 0 ≤ Set.indicator (Set.Ioc (0 : ℝ) 1) (1 : ℝ → ℝ) p.2 :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hexp1 : 0 ≤ Real.exp (p.1 * p.2 * (1 / 4)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    exact mul_nonneg (mul_nonneg (mul_nonneg hg1 hg2) hexp1) (Real.exp_pos _).le
  let B : Set (ℝ × ℝ) := (Set.Ioc (1 / 2 : ℝ) 1) ×ˢ (Set.Ioc (1 / 2 : ℝ) 1)
  have hB_sub : B ⊆ (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)) :=
    fun p ⟨h1, h2⟩ ↦ ⟨lt_trans (by norm_num) h1.1, lt_trans (by norm_num) h2.1⟩
  have hB_lt : volume B < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have hB_pos : 0 < ∫ _ in B, (Real.exp (1 / 16) - 1) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    have h12 : (0 : ℝ) < (1 - 1 / 2) * (1 - 1 / 2) := by norm_num
    have hexp16 : 0 < Real.exp (1 / 16) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    exact mul_pos h12 hexp16
  have hB_le : (∫ _ in B, (Real.exp (1 / 16) - 1)) ≤ ∫ p in B, K_true p := by
    refine setIntegral_mono_on (integrableOn_const (hs := hB_lt.ne))
      (hK_true_int.mono_set hB_sub) (measurableSet_Ioc.prod measurableSet_Ioc) fun p ⟨h1, h2⟩ ↦ ?_
    have hp1_mem : p.1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [h1.1], h1.2⟩
    have hp2_mem : p.2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [h2.1], h2.2⟩
    simp only [K_true, g, hp1_mem, hp2_mem, Set.indicator_of_mem, Pi.one_apply, one_mul, mul_one]
    have he1 : Real.exp (1 / 16) - 1 ≤ Real.exp (p.1 * p.2 * (1 / 4)) - 1 := by
      gcongr; nlinarith [h1.1, h2.1]
    have he2 : 1 ≤ Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 2) := Real.one_le_exp (by positivity)
    calc Real.exp (1 / 16) - 1 = (Real.exp (1 / 16) - 1) * 1 := (mul_one _).symm
      _ ≤ (Real.exp (p.1 * p.2 * (1 / 4)) - 1) * Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 2) :=
          mul_le_mul he1 he2 zero_le_one
            (sub_nonneg.mpr (Real.one_le_exp (by nlinarith [h1.1, h2.1])))
  have hB_to_all : (∫ p in B, K_true p) ≤
      ∫ p in (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)), K_true p :=
    setIntegral_mono_set hK_true_int
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) hK_true_nn)
      (Eventually.of_forall hB_sub)
  have hlhs_pos : 0 < ∫ p in (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)), K_true p :=
    lt_of_lt_of_le hB_pos (hB_le.trans hB_to_all)
  -- 2) Literally printed integral is nonpositive everywhere on `Ioi 0 ×ˢ Ioi 0`
  have hrhs_nonpos : (∫ p : ℝ × ℝ in (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)),
      g p.1 * g p.2 * (Real.exp (-(p.1 * p.2 * (1 / 4))) - 1) *
        Real.exp (-((p.1 * 1 + p.2 * 1) / 2))) ≤ 0 := by
    refine integral_nonpos_of_ae
      (ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun p ⟨hp1, hp2⟩ ↦ ?_)
    simp only [Set.mem_Ioi] at hp1 hp2
    have hg1 : 0 ≤ g p.1 := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hg2 : 0 ≤ g p.2 := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hexp_le1 : Real.exp (-(p.1 * p.2 * (1 / 4))) - 1 ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg1 hg2) hexp_le1) (Real.exp_pos _).le
  change (∫ p in (Set.Ioi (0 : ℝ)) ×ˢ (Set.Ioi (0 : ℝ)), K_true p) ≠ _
  linarith

end Papers.arxiv_2407_00240
