module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jathin Korrapati, Tanish Baranwal, Rahul
   Shah, "Discrete vs. Continuous Trade-offs for Generative Models", arXiv:2412.19114 (v1),
   https://arxiv.org/abs/2412.19114v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2412_19114.Defs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Discrete Girsanov Theorem and KL Divergence Identities

This module formalizes Section 1.3 (`\label{girsanovproof}`, `main.tex:217-382`) of
*Discrete vs. Continuous Trade-offs for Generative Models* (`arXiv:2412.19114v1`):

1. **Pointwise quadratic difference and step likelihood ratios** (`main.tex:246-309`): algebraic
   expansion of `‖Δ_k - h b_k‖² - ‖Δ_k - h b'_k‖²`, substitution of the process (2) and (1)
   noise relations `Δ_k = h b'_k + √(2 h) g_k` and `Δ_k = h b_k + √(2 h) g̃_k`, and exact
   discrete Girsanov Radon–Nikodym ratio identities (`main.tex:293-309`).
2. **One-step conditional Gaussian KL identity**: for `0 < h`, the Kullback–Leibler divergence
   between the two Euler–Maruyama transition kernels at state `x` equals
   `ENNReal.ofReal ((h / 4) * ‖b x - b' x‖²)`.
3. **Discrete Girsanov theorem for path laws** (`main.tex:161-162`, `318-328`): the KL divergence
   between `N`-step Euler–Maruyama path laws `emPathLaw μ₀ b h N` and `emPathLaw μ₀ b' h N`
   sharing initial law `μ₀` equals the expected Riemann sum
   `(h / 4) * ∑ k : Fin N, ‖b_k(X_k) - b'_k(X_k)‖²`.
4. **Continuous-to-discrete Girsanov exponent correspondence** (`main.tex:343-382`): with
   `γ_s = (b_s - b'_s) / √2`, the discrete path-wise exponent matches the Riemann sum of the
   continuous Girsanov Radon–Nikodym formula `dP / dQ`.

## Main declarations

* `Papers.arxiv_2412_19114.stepQuadraticDiff_eq`: `main.tex:256-267` quadratic difference
  `‖Δ - h b‖² - ‖Δ - h b'‖² = h² (‖b‖² - ‖b'‖²) - 2 h ⟪Δ, b - b'⟫`.
* `Papers.arxiv_2412_19114.stepLikelihoodRatio_eq_processTwo`: `main.tex:293-295` discrete
  likelihood ratio under `Δ = h b' + √(2 h) g`.
* `Papers.arxiv_2412_19114.stepLikelihoodRatio_eq_processOne`: corrected `main.tex:307-309`
  discrete likelihood ratio under `Δ = h b + √(2 h) g` (exponent `+ (h / 4) ‖b - b'‖² + ...`;
  see `Errata.lean` for the sign typo in `main.tex:308`).
* `Papers.arxiv_2412_19114.klDiv_emStepKernel`: one-step Gaussian transition KL formula
  `klDiv (emStepKernel b h x) (emStepKernel b' h x) = ENNReal.ofReal ((h / 4) * ‖b x - b' x‖²)`.
* `Papers.arxiv_2412_19114.klDiv_emPathLaw`: discrete Girsanov KL identity for `emPathLaw`
  over `N` steps (`main.tex:161-162`, `326-328`).
* `Papers.arxiv_2412_19114.discreteGirsanov_continuous_exponent_eq`: continuous Girsanov
  exponent identification under `γ = (1 / √2) • (b - b')` (`main.tex:359-380`).
* `Papers.arxiv_2412_19114.discreteGirsanov_reciprocal_eq`: reciprocal relation between `dQ/dP`
  and `dP/dQ` (`main.tex:371, 377`).
* `Papers.arxiv_2412_19114.stepNoiseInner_integral_eq_zero`: zero expectation of the one-step
  noise inner product `⟪√h • g, v⟫` under `stdGaussian` (`main.tex:322`).

## Source correspondence

* `main.tex:159-165` (Section 1.2): KL divergence application of Discrete Girsanov.
* `main.tex:217-328` (Section 1.3): step-by-step discrete Girsanov
  calculation (`d₁ - d₂`, `P(X)/Q(X)`, expectation of `log (P/Q)`).
* `main.tex:343-382` (Section 1.3): continuous-time Girsanov Radon–Nikodym `dQ/dP` and `dP/dQ`.

## Formalization Notes

* `main.tex:308` writes `-1/4` instead of `+1/4` in the quadratic drift term of `P(X)/Q(X)`
  expressed in terms of process (1)'s noise `g_{kh}`. Formalized and repaired in
  `stepLikelihoodRatio_eq_processOne` and `Papers/arxiv_2412_19114/Errata.lean`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_19114

section AlgebraicStep

variable {d : ℕ}

/-- Pointwise quadratic difference expansion (`main.tex:256-267`):
`‖Δ - h • b‖² - ‖Δ - h • b'‖² = h² * (‖b‖² - ‖b'‖²) - 2 * h * ⟪Δ, b - b'⟫`. -/
theorem stepQuadraticDiff_eq (h : ℝ) (Δ b b' : EuclideanSpace ℝ (Fin d)) :
    ‖Δ - h • b‖ ^ 2 - ‖Δ - h • b'‖ ^ 2 =
      h ^ 2 * (‖b‖ ^ 2 - ‖b'‖ ^ 2) - 2 * h * ⟪Δ, b - b'⟫ := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, inner_smul_right, inner_smul_right, inner_sub_right]
  ring

/-- Simplification of the quadratic drift difference when `Δ = h • b' + √(2 * h) • g`
(`main.tex:274-295`): the drift-only residual `h² * (‖b‖² - ‖b'‖²) - 2 * h * ⟪h • b', b - b'⟫`
simplifies to `h² * ‖b - b'‖²`. -/
theorem stepDriftResidual_processTwo_eq (h : ℝ) (b b' : EuclideanSpace ℝ (Fin d)) :
    h ^ 2 * (‖b‖ ^ 2 - ‖b'‖ ^ 2) - 2 * h * ⟪h • b', b - b'⟫ = h ^ 2 * ‖b - b'‖ ^ 2 := by
  rw [inner_smul_left, starRingEnd_apply, star_trivial, norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm b b']
  ring

/-- Full one-step likelihood-ratio exponent under process (2) (`Δ = h • b' + √(2 * h) • g`,
`main.tex:293-295`). -/
theorem stepExponent_processTwo_eq {h : ℝ} (hh : 0 < h) (b b' g : EuclideanSpace ℝ (Fin d)) :
    -(1 / (4 * h)) * (‖(h • b' + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 -
        ‖(h • b' + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2) =
      -(h / 4) * ‖b - b'‖ ^ 2 + (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫ := by
  rw [stepQuadraticDiff_eq, inner_add_left, inner_smul_left, inner_smul_left,
    starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
  have hres : h ^ 2 * (‖b‖ ^ 2 - ‖b'‖ ^ 2) - 2 * h * (h * ⟪b', b - b'⟫) =
      h ^ 2 * ‖b - b'‖ ^ 2 := by
    have := stepDriftResidual_processTwo_eq h b b'
    simpa [inner_smul_left] using this
  have hsqrt : Real.sqrt (2 * h) = Real.sqrt 2 * Real.sqrt h :=
    Real.sqrt_mul (by norm_num) h
  have h2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [hsqrt]
  calc
    -(1 / (4 * h)) * (h ^ 2 * (‖b‖ ^ 2 - ‖b'‖ ^ 2) -
        2 * h * (h * ⟪b', b - b'⟫ + Real.sqrt 2 * Real.sqrt h * ⟪g, b - b'⟫))
        = -(1 / (4 * h)) * (h ^ 2 * (‖b‖ ^ 2 - ‖b'‖ ^ 2) - 2 * h * (h * ⟪b', b - b'⟫)) +
            (1 / (2 * Real.sqrt 2)) * (Real.sqrt 2 * Real.sqrt 2) *
              (Real.sqrt h * ⟪g, b - b'⟫) := by
          field_simp [hh.ne', h2ne]
          ring
    _ = -(h / 4) * ‖b - b'‖ ^ 2 + (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫ := by
          rw [hres, inner_smul_left, starRingEnd_apply, star_trivial, ← sq, h2]
          field_simp [hh.ne', h2ne]

/-- Multiplicative one-step likelihood ratio under process (2) (`main.tex:293-295`). -/
theorem stepLikelihoodRatio_eq_processTwo {h : ℝ} (hh : 0 < h)
    (b b' g : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-‖(h • b' + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 / (4 * h)) /
        Real.exp (-‖(h • b' + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2 / (4 * h)) =
      Real.exp (-(h / 4) * ‖b - b'‖ ^ 2 +
        (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫) := by
  rw [← Real.exp_sub]
  congr 1
  have hexp := stepExponent_processTwo_eq hh b b' g
  calc
    -‖(h • b' + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 / (4 * h) -
        (-‖(h • b' + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2 / (4 * h))
        = -(1 / (4 * h)) * (‖(h • b' + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 -
            ‖(h • b' + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2) := by ring
    _ = -(h / 4) * ‖b - b'‖ ^ 2 + (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫ := hexp

/-- Full one-step likelihood-ratio exponent under process (1) (`Δ = h • b + √(2 * h) • g`,
correcting the sign typo in `main.tex:308`). -/
theorem stepExponent_processOne_eq {h : ℝ} (hh : 0 < h) (b b' g : EuclideanSpace ℝ (Fin d)) :
    -(1 / (4 * h)) * (‖(h • b + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 -
        ‖(h • b + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2) =
      (h / 4) * ‖b - b'‖ ^ 2 + (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫ := by
  have hlin : (h • b + Real.sqrt (2 * h) • g) =
      h • b' + Real.sqrt (2 * h) • (g + (Real.sqrt h / Real.sqrt 2) • (b - b')) := by
    have hsqrt : Real.sqrt (2 * h) = Real.sqrt 2 * Real.sqrt h :=
      Real.sqrt_mul (by norm_num) h
    have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
    rw [hsqrt, smul_add, smul_smul]
    have hcoeff : Real.sqrt 2 * Real.sqrt h * (Real.sqrt h / Real.sqrt 2) = h := by
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      calc
        Real.sqrt 2 * Real.sqrt h * (Real.sqrt h / Real.sqrt 2)
            = (Real.sqrt 2 / Real.sqrt 2) * (Real.sqrt h * Real.sqrt h) := by ring
        _ = h := by rw [div_self h2ne, one_mul, hsh]
    rw [hcoeff, smul_sub]
    abel
  rw [hlin, stepExponent_processTwo_eq hh b b' (g + (Real.sqrt h / Real.sqrt 2) • (b - b'))]
  rw [smul_add, smul_smul, inner_add_left, inner_smul_left, inner_smul_left,
    starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq]
  have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  calc
    -(h / 4) * ‖b - b'‖ ^ 2 +
        (1 / Real.sqrt 2) *
          (Real.sqrt h * ⟪g, b - b'⟫ + Real.sqrt h * (Real.sqrt h / Real.sqrt 2) * ‖b - b'‖ ^ 2)
        = (-(h / 4) + (Real.sqrt h * Real.sqrt h) / (Real.sqrt 2 * Real.sqrt 2)) * ‖b - b'‖ ^ 2 +
            (1 / Real.sqrt 2) * (Real.sqrt h * ⟪g, b - b'⟫) := by
          field_simp [h2ne]
          ring
    _ = (h / 4) * ‖b - b'‖ ^ 2 + (1 / Real.sqrt 2) * (Real.sqrt h * ⟪g, b - b'⟫) := by
          rw [hsh, h2sq]
          ring

/-- Multiplicative one-step likelihood ratio under process (1)
(corrected form of `main.tex:308`). -/
theorem stepLikelihoodRatio_eq_processOne {h : ℝ} (hh : 0 < h)
    (b b' g : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-‖(h • b + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 / (4 * h)) /
        Real.exp (-‖(h • b + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2 / (4 * h)) =
      Real.exp ((h / 4) * ‖b - b'‖ ^ 2 +
        (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫) := by
  rw [← Real.exp_sub]
  congr 1
  have hexp := stepExponent_processOne_eq hh b b' g
  calc
    -‖(h • b + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 / (4 * h) -
        (-‖(h • b + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2 / (4 * h))
        = -(1 / (4 * h)) * (‖(h • b + Real.sqrt (2 * h) • g) - h • b‖ ^ 2 -
            ‖(h • b + Real.sqrt (2 * h) • g) - h • b'‖ ^ 2) := by ring
    _ = (h / 4) * ‖b - b'‖ ^ 2 + (1 / Real.sqrt 2) * ⟪Real.sqrt h • g, b - b'⟫ := hexp

/-- Product of `N` one-step likelihood ratios under process (1) (`main.tex:307-309`, corrected). -/
theorem prod_stepLikelihoodRatio_eq_processOne {N : ℕ} {h : ℝ} (hh : 0 < h)
    (b b' g : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∏ k : Fin N,
        Real.exp (-‖(h • b k + Real.sqrt (2 * h) • g k) - h • b k‖ ^ 2 / (4 * h)) /
          Real.exp (-‖(h • b k + Real.sqrt (2 * h) • g k) - h • b' k‖ ^ 2 / (4 * h))) =
      Real.exp ((h / 4) * ∑ k : Fin N, ‖b k - b' k‖ ^ 2 +
        (1 / Real.sqrt 2) * ∑ k : Fin N, ⟪Real.sqrt h • g k, b k - b' k⟫) := by
  have hstep : ∀ k : Fin N,
      Real.exp (-‖(h • b k + Real.sqrt (2 * h) • g k) - h • b k‖ ^ 2 / (4 * h)) /
          Real.exp (-‖(h • b k + Real.sqrt (2 * h) • g k) - h • b' k‖ ^ 2 / (4 * h)) =
        Real.exp ((h / 4) * ‖b k - b' k‖ ^ 2 +
          (1 / Real.sqrt 2) * ⟪Real.sqrt h • g k, b k - b' k⟫) :=
    fun k ↦ stepLikelihoodRatio_eq_processOne hh (b k) (b' k) (g k)
  simp_rw [hstep, ← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Continuous-to-discrete Girsanov exponent correspondence (`main.tex:359-380`): under
`γ k = (1 / Real.sqrt 2) • (b k - b' k)`, the discrete Radon–Nikodym exponent equals the
continuous Girsanov exponent discretized on `N` steps of size `h`. -/
theorem discreteGirsanov_continuous_exponent_eq {N : ℕ} (h : ℝ)
    (b b' g : Fin N → EuclideanSpace ℝ (Fin d)) :
    let γ : Fin N → EuclideanSpace ℝ (Fin d) := fun k ↦ (1 / Real.sqrt 2) • (b k - b' k)
    (h / 4) * ∑ k : Fin N, ‖b k - b' k‖ ^ 2 +
        (1 / Real.sqrt 2) * ∑ k : Fin N, ⟪Real.sqrt h • g k, b k - b' k⟫ =
      (1 / 2) * ∑ k : Fin N, h * ‖γ k‖ ^ 2 +
        ∑ k : Fin N, ⟪Real.sqrt h • g k, γ k⟫ := by
  intro γ
  have hnorm : ∀ k : Fin N, ‖γ k‖ ^ 2 = (1 / 2) * ‖b k - b' k‖ ^ 2 := fun k ↦ by
    simp only [γ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hinner : ∀ k : Fin N, ⟪Real.sqrt h • g k, γ k⟫ =
      (1 / Real.sqrt 2) * ⟪Real.sqrt h • g k, b k - b' k⟫ := fun k ↦ by
    simp only [γ, inner_smul_right]
  simp_rw [hnorm, hinner]
  rw [Finset.mul_sum]
  simp_rw [← Finset.mul_sum]
  ring

/-- Reciprocal relation between the continuous-time Girsanov Radon–Nikodym factors `dQ/dP`
(`main.tex:371`) and `dP/dQ` (`main.tex:377`) discretized on `N` steps of size `h`. -/
theorem discreteGirsanov_reciprocal_eq {N : ℕ} (h : ℝ)
    (γ dB : Fin N → EuclideanSpace ℝ (Fin d)) :
    (Real.exp (-∑ k : Fin N, ⟪γ k, dB k⟫ - (1 / 2) * ∑ k : Fin N, h * ‖γ k‖ ^ 2))⁻¹ =
      Real.exp (∑ k : Fin N, ⟪dB k, γ k⟫ + (1 / 2) * ∑ k : Fin N, h * ‖γ k‖ ^ 2) := by
  rw [← Real.exp_neg]
  congr 1
  have hcomm : ∑ k : Fin N, ⟪γ k, dB k⟫ = ∑ k : Fin N, ⟪dB k, γ k⟫ :=
    Finset.sum_congr rfl fun k _ ↦ real_inner_comm (dB k) (γ k)
  rw [hcomm]
  ring

/-- Vanishing expectation of the one-step martingale noise inner product (`main.tex:322`): for any
fixed vector `v` and centered isotropic Gaussian increment `g ~ stdGaussian`,
`∫ g, ⟪Real.sqrt h • g, v⟫ ∂(stdGaussian _) = 0`. -/
theorem stepNoiseInner_integral_eq_zero (h : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ g, ⟪Real.sqrt h • g, v⟫ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hint : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ g)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := IsGaussian.integrable_id
  have heq : (fun g : EuclideanSpace ℝ (Fin d) ↦ ⟪Real.sqrt h • g, v⟫) =
      fun g ↦ Real.sqrt h * ⟪v, g⟫ := by
    ext g
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm g v]
  rw [heq, integral_const_mul, integral_inner hint v, integral_id_stdGaussian, inner_zero_right,
    mul_zero]

end AlgebraicStep

section PathKL

variable {d : ℕ}

private lemma klDiv_emStepKernel_aux
    {b b' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : Measurable b) (hb' : Measurable b') {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) :
    klDiv (emStepKernel b h x) (emStepKernel b' h x) =
      ENNReal.ofReal ((h / 4) * ‖b x - b' x‖ ^ 2) := by
  rw [emStepKernel_apply_eq_multivariateGaussian hb hh.le x,
    emStepKernel_apply_eq_multivariateGaussian hb' hh.le x]
  have h2h : 0 < 2 * h := by positivity
  have hcov : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul h2h
  rw [klDiv_multivariateGaussian_same_cov _ _ hcov]
  have hinv : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      (2 * h)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    have hsm : ((2 * h) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        ((2 * h)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2h.ne', one_smul,
        mul_one]
    have hinv_eq := Matrix.inv_eq_right_inv hsm
    exact congrFun (congrFun hinv_eq i) j
  rw [hinv]
  have hdiff : (x + h • b' x) - (x + h • b x) = -(h • (b x - b' x)) := by
    rw [smul_sub]
    abel
  have hlin : ∀ v : EuclideanSpace ℝ (Fin d),
      Matrix.toEuclideanLin ((2 * h)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) v = (2 * h)⁻¹ • v := by
    intro v
    ext i
    simp
  rw [hdiff, map_neg, inner_neg_left, inner_neg_right, neg_neg, hlin, inner_smul_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    real_inner_self_eq_norm_sq]
  congr 1
  field_simp [hh.ne']
  ring

/-- One-step KL divergence between two Euler–Maruyama kernels (`emStepKernel b h x` and
`emStepKernel b' h x`) for `0 < h`:
`klDiv (emStepKernel b h x) (emStepKernel b' h x) = ENNReal.ofReal ((h / 4) * ‖b x - b' x‖²)`. -/
theorem klDiv_emStepKernel
    {b b' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : Measurable b) (hb' : Measurable b') {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) :
    klDiv (emStepKernel b h x) (emStepKernel b' h x) =
      ENNReal.ofReal ((h / 4) * ‖b x - b' x‖ ^ 2) :=
  klDiv_emStepKernel_aux hb hb' hh x

/-- Real-valued one-step KL divergence between two Euler–Maruyama kernels for `0 < h`. -/
theorem toReal_klDiv_emStepKernel
    {b b' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : Measurable b) (hb' : Measurable b') {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) :
    (klDiv (emStepKernel b h x) (emStepKernel b' h x)).toReal =
      (h / 4) * ‖b x - b' x‖ ^ 2 := by
  rw [klDiv_emStepKernel hb hb' hh x, ENNReal.toReal_ofReal (by positivity)]

/-- **Discrete Girsanov Theorem (Exact `ℝ≥0∞` Path-Law KL Identity)** (`main.tex:161-162`,
`326-328`): for any initial distribution `μ₀`, measurable drift sequences `b, b'`, step size
`h > 0`, and horizon `N`, the KL divergence between the `N`-step Euler–Maruyama path measures
equals the expected sum of one-step quadratic drift discrepancies:
`klDiv (emPathLaw μ₀ b h N) (emPathLaw μ₀ b' h N) =`
`∑ k : Fin N, ∫⁻ ω, ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖²)`
`  ∂(emPathLaw μ₀ b h N)`. -/
theorem klDiv_emPathLaw
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b b' : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (hb' : ∀ k, Measurable (b' k))
    {h : ℝ} (hh : 0 < h) (N : ℕ) :
    klDiv (emPathLaw μ₀ b h N) (emPathLaw μ₀ b' h N) =
      ∑ k : Fin N,
        ∫⁻ ω, ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
          ∂(emPathLaw μ₀ b h N) := by
  induction N with
  | zero =>
    rw [emPathLaw_zero, emPathLaw_zero, klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | succ N ih =>
    let proj : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun ω ↦ ω (Fin.last N)
    have hproj : Measurable proj := measurable_pi_apply (Fin.last N)
    let snocEquiv : ((Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
        (Fin (N + 2) → EuclideanSpace ℝ (Fin d)) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun ω ↦ (Fin.init ω, ω (Fin.last (N + 1)))
        left_inv := fun p ↦ Prod.ext (by ext i j; simp [Fin.init_snoc]) (by simp)
        right_inv := fun ω ↦ Fin.snoc_init_self ω
        measurable_toFun := by
          refine Measurable.of_eval fun i ↦ ?_
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa using measurable_snd
          · change Measurable (fun p : (Fin (N + 1) → EuclideanSpace ℝ (Fin d)) ×
                EuclideanSpace ℝ (Fin d) ↦
                Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) p.1 p.2 j.castSucc)
            simp_rw [Fin.snoc_castSucc]
            exact (measurable_pi_apply j).comp measurable_fst
        measurable_invFun := by
          refine Measurable.prodMk ?_ (measurable_pi_apply (Fin.last (N + 1)))
          exact Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i) }
    have := isProbabilityMeasure_emPathLaw (μ₀ := μ₀) hb h N
    have := isProbabilityMeasure_emPathLaw (μ₀ := μ₀) hb' h N
    have := isMarkovKernel_emStepKernel (hb N) h
    have := isMarkovKernel_emStepKernel (hb' N) h
    let P_N := emPathLaw μ₀ b h N
    let Q_N := emPathLaw μ₀ b' h N
    let κ := (emStepKernel (b N) h).comap proj hproj
    let η := (emStepKernel (b' N) h).comap proj hproj
    have hP_succ : emPathLaw μ₀ b h (N + 1) = (P_N ⊗ₘ κ).map snocEquiv :=
      emPathLaw_succ μ₀ b h N
    have hQ_succ : emPathLaw μ₀ b' h (N + 1) = (Q_N ⊗ₘ η).map snocEquiv :=
      emPathLaw_succ μ₀ b' h N
    have hkl_eq : klDiv ((P_N ⊗ₘ κ).map snocEquiv) ((Q_N ⊗ₘ η).map snocEquiv) =
        klDiv (P_N ⊗ₘ κ) (Q_N ⊗ₘ η) := by
      refine le_antisymm
        (klDiv_map_le (μ := P_N ⊗ₘ κ) (ν := Q_N ⊗ₘ η) snocEquiv.measurable) ?_
      have h1 := klDiv_map_le (μ := (P_N ⊗ₘ κ).map snocEquiv) (ν := (Q_N ⊗ₘ η).map snocEquiv)
        snocEquiv.symm.measurable
      rwa [Measure.map_map snocEquiv.symm.measurable snocEquiv.measurable,
        Measure.map_map snocEquiv.symm.measurable snocEquiv.measurable,
        show (snocEquiv.symm ∘ snocEquiv) = id from funext snocEquiv.left_inv,
        Measure.map_id, Measure.map_id] at h1
    have hinit_meas : Measurable (Fin.init : (Fin (N + 2) → EuclideanSpace ℝ (Fin d)) →
        (Fin (N + 1) → EuclideanSpace ℝ (Fin d))) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)
    have hfst : (emPathLaw μ₀ b h (N + 1)).map Fin.init = P_N := by
      rw [hP_succ, Measure.map_map hinit_meas snocEquiv.measurable]
      have hcomp : (Fin.init ∘ (snocEquiv :
          ((Fin (N + 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
            (Fin (N + 2) → EuclideanSpace ℝ (Fin d)))) = Prod.fst := by
        ext p
        simp [snocEquiv, Fin.init_snoc]
      rw [hcomp]
      change (P_N ⊗ₘ κ).fst = P_N
      exact Measure.fst_compProd P_N κ
    have hstep_int :
        ∫⁻ ω, klDiv (κ ω) (η ω) ∂P_N =
          ∫⁻ ω, ENNReal.ofReal ((h / 4) *
            ‖b N (ω (Fin.last N).castSucc) - b' N (ω (Fin.last N).castSucc)‖ ^ 2)
            ∂(emPathLaw μ₀ b h (N + 1)) := by
      have hκ_eq : ∀ ω, klDiv (κ ω) (η ω) =
          ENNReal.ofReal ((h / 4) * ‖b N (ω (Fin.last N)) - b' N (ω (Fin.last N))‖ ^ 2) :=
        fun ω ↦ by
          simp only [κ, η, Kernel.comap_apply]
          exact klDiv_emStepKernel (hb N) (hb' N) hh (ω (Fin.last N))
      simp_rw [hκ_eq]
      have hm_step : Measurable (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal ((h / 4) * ‖b N (ω (Fin.last N)) - b' N (ω (Fin.last N))‖ ^ 2)) := by
        refine Measurable.ennreal_ofReal (Measurable.const_mul ?_ (h / 4))
        exact Measurable.pow_const
          (Measurable.norm (Measurable.sub ((hb N).comp (measurable_pi_apply (Fin.last N)))
            ((hb' N).comp (measurable_pi_apply (Fin.last N))))) 2
      rw [← hfst, lintegral_map hm_step hinit_meas]
      rfl
    have hprev_int : ∀ k : Fin N,
        ∫⁻ ω, ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2) ∂P_N =
          ∫⁻ ω, ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc.castSucc) -
            b' k (ω k.castSucc.castSucc)‖ ^ 2) ∂(emPathLaw μ₀ b h (N + 1)) := by
      intro k
      have hm_k : Measurable (fun ω : Fin (N + 1) → EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)) := by
        refine Measurable.ennreal_ofReal (Measurable.const_mul ?_ (h / 4))
        exact Measurable.pow_const
          (Measurable.norm (Measurable.sub ((hb k).comp (measurable_pi_apply k.castSucc))
            ((hb' k).comp (measurable_pi_apply k.castSucc)))) 2
      rw [← hfst, lintegral_map hm_k hinit_meas]
      rfl
    calc
      klDiv (emPathLaw μ₀ b h (N + 1)) (emPathLaw μ₀ b' h (N + 1))
          = klDiv ((P_N ⊗ₘ κ).map snocEquiv) ((Q_N ⊗ₘ η).map snocEquiv) := by
            rw [hP_succ, hQ_succ]
      _ = klDiv (P_N ⊗ₘ κ) (Q_N ⊗ₘ η) := hkl_eq
      _ = klDiv P_N Q_N + ∫⁻ ω, klDiv (κ ω) (η ω) ∂P_N :=
            TauCeti.klDiv_compProd_eq_add_lintegral
      _ = (∑ k : Fin N,
            ∫⁻ ω, ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
              ∂P_N) +
            ∫⁻ ω, ENNReal.ofReal ((h / 4) *
              ‖b N (ω (Fin.last N).castSucc) - b' N (ω (Fin.last N).castSucc)‖ ^ 2)
              ∂(emPathLaw μ₀ b h (N + 1)) := by
            rw [ih, hstep_int]
      _ = (∑ k : Fin N,
            ∫⁻ ω, ENNReal.ofReal ((h / 4) *
              ‖b k (ω k.castSucc.castSucc) - b' k (ω k.castSucc.castSucc)‖ ^ 2)
              ∂(emPathLaw μ₀ b h (N + 1))) +
            ∫⁻ ω, ENNReal.ofReal ((h / 4) *
              ‖b (Fin.last N) (ω (Fin.last N).castSucc) -
                b' (Fin.last N) (ω (Fin.last N).castSucc)‖ ^ 2)
              ∂(emPathLaw μ₀ b h (N + 1)) := by
            rw [Fin.val_last]
            congr 1
            exact Finset.sum_congr rfl fun k _ ↦ hprev_int k
      _ = ∑ k : Fin (N + 1),
            ∫⁻ ω, ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
              ∂(emPathLaw μ₀ b h (N + 1)) := by
            symm
            rw [Fin.sum_univ_castSucc]
            rfl

private lemma integral_finset_sum_step {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      clear ih ha ha_int hf
      induction s using Finset.induction with
      | empty => simp
      | insert b t hb ih' =>
        simp_rw [Finset.sum_insert hb]
        exact (hs_int b (Finset.mem_insert_self b t)).add
          (ih' fun j hj ↦ hs_int j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- **Discrete Girsanov Theorem (Real-Valued Path-Law KL Formula)** (`main.tex:161-162`,
`326-328`): when the squared drift discrepancies at every step are integrable under
`emPathLaw μ₀ b h N`, the KL divergence is finite and equals
`∫ ω, (h / 4) * ∑ k : Fin N, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖² ∂(emPathLaw μ₀ b h N)`.
-/
theorem klDiv_emPathLaw_eq_ofReal_integral
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b b' : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (hb' : ∀ k, Measurable (b' k))
    {h : ℝ} (hh : 0 < h) (N : ℕ)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
      (emPathLaw μ₀ b h N)) :
    klDiv (emPathLaw μ₀ b h N) (emPathLaw μ₀ b' h N) =
      ENNReal.ofReal (∫ ω, (h / 4) * ∑ k : Fin N, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2
        ∂(emPathLaw μ₀ b h N)) := by
  rw [klDiv_emPathLaw hb hb' hh N]
  have hstep : ∀ k : Fin N,
      ∫⁻ ω, ENNReal.ofReal ((h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
          ∂(emPathLaw μ₀ b h N) =
        ENNReal.ofReal (∫ ω, (h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2
          ∂(emPathLaw μ₀ b h N)) := by
    intro k
    have hi : Integrable (fun ω ↦ (h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
        (emPathLaw μ₀ b h N) := (hint k).const_mul (h / 4)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity)]
  simp_rw [hstep]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ integral_nonneg fun _ ↦ by positivity)]
  congr 1
  have hi' : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ (h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
        (emPathLaw μ₀ b h N) := fun k _ ↦ (hint k).const_mul (h / 4)
  rw [← integral_finset_sum_step Finset.univ hi']
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]

/-- **Discrete Girsanov Path-Law KL Bound under Stepwise `L²` Drift Error** (`main.tex:161-165`,
`326-328`): if `∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖² ∂(emPathLaw μ₀ b h N) ≤ ε²`
at each step `k`, then
`klDiv (emPathLaw μ₀ b h N) (emPathLaw μ₀ b' h N) ≤ ENNReal.ofReal ((N * h / 4) * ε²)`. -/
theorem klDiv_emPathLaw_le_of_step_mse
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b b' : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (hb' : ∀ k, Measurable (b' k))
    {h ε : ℝ} (hh : 0 < h) (N : ℕ)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
      (emPathLaw μ₀ b h N))
    (hmse : ∀ k : Fin N,
      ∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2 ∂(emPathLaw μ₀ b h N) ≤ ε ^ 2) :
    klDiv (emPathLaw μ₀ b h N) (emPathLaw μ₀ b' h N) ≤
      ENNReal.ofReal (((N : ℝ) * h / 4) * ε ^ 2) := by
  rw [klDiv_emPathLaw_eq_ofReal_integral hb hb' hh N hint]
  apply ENNReal.ofReal_le_ofReal
  have hi' : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ (h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
        (emPathLaw μ₀ b h N) := fun k _ ↦ (hint k).const_mul (h / 4)
  have hrew : ∫ ω, (h / 4) * ∑ k : Fin N, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2
        ∂(emPathLaw μ₀ b h N) =
      ∑ k : Fin N, (h / 4) *
        ∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2 ∂(emPathLaw μ₀ b h N) := by
    calc
      ∫ ω, (h / 4) * ∑ k : Fin N, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2
          ∂(emPathLaw μ₀ b h N)
          = ∫ ω, ∑ k : Fin N, (h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2
              ∂(emPathLaw μ₀ b h N) := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only
            rw [Finset.mul_sum]
      _ = ∑ k : Fin N, ∫ ω, (h / 4) * ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2
            ∂(emPathLaw μ₀ b h N) := integral_finset_sum_step Finset.univ hi'
      _ = ∑ k : Fin N, (h / 4) *
            ∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2 ∂(emPathLaw μ₀ b h N) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact integral_const_mul (h / 4) _
  rw [hrew]
  calc
    ∑ k : Fin N, (h / 4) *
        ∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2 ∂(emPathLaw μ₀ b h N)
        ≤ ∑ _k : Fin N, (h / 4) * ε ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hmse k) (by positivity)
    _ = ((N : ℝ) * h / 4) * ε ^ 2 := by
          simp [Finset.sum_const]
          ring

/-- **Discrete Girsanov Terminal-Distribution KL Bound** (`main.tex:161-165`, `176`): by the Data
Processing Inequality applied to the terminal coordinate projection `ω ↦ ω (Fin.last N)`, the KL
divergence between the `N`-step terminal distributions `emIterKernel b h N ∘ₘ μ₀` and
`emIterKernel b' h N ∘ₘ μ₀` is bounded by `ENNReal.ofReal ((N * h / 4) * ε²)`. -/
theorem klDiv_emIterKernel_le_of_step_mse
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    {b b' : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ k, Measurable (b k)) (hb' : ∀ k, Measurable (b' k))
    {h ε : ℝ} (hh : 0 < h) (N : ℕ)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2)
      (emPathLaw μ₀ b h N))
    (hmse : ∀ k : Fin N,
      ∫ ω, ‖b k (ω k.castSucc) - b' k (ω k.castSucc)‖ ^ 2 ∂(emPathLaw μ₀ b h N) ≤ ε ^ 2) :
    klDiv (emIterKernel b h N ∘ₘ μ₀) (emIterKernel b' h N ∘ₘ μ₀) ≤
      ENNReal.ofReal (((N : ℝ) * h / 4) * ε ^ 2) := by
  have := isProbabilityMeasure_emPathLaw (μ₀ := μ₀) hb h N
  have := isProbabilityMeasure_emPathLaw (μ₀ := μ₀) hb' h N
  rw [← emPathLaw_map_last hb h N, ← emPathLaw_map_last hb' h N]
  have hdpi : klDiv ((emPathLaw μ₀ b h N).map (fun ω ↦ ω (Fin.last N)))
      ((emPathLaw μ₀ b' h N).map (fun ω ↦ ω (Fin.last N))) ≤
      klDiv (emPathLaw μ₀ b h N) (emPathLaw μ₀ b' h N) :=
    klDiv_map_le (μ := emPathLaw μ₀ b h N) (ν := emPathLaw μ₀ b' h N)
      (measurable_pi_apply (Fin.last N))
  exact hdpi.trans (klDiv_emPathLaw_le_of_step_mse hb hb' hh N hint hmse)

end PathKL

end Papers.arxiv_2412_19114
