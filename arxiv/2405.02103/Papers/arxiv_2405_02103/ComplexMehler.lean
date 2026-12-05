module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Crumpton, Tim R. Würfel, "Spectral
   density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of
   elliptic Ginibre ensembles", arXiv:2405.02103 (v1), https://arxiv.org/abs/2405.02103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2405_02103.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Complex Mehler Formula and Discrete Elliptic Ginibre Probability Law

This module proves the Gaussian integral representation of the scaled probabilists' Hermite
polynomials `scaledHermite`, the complex and real Mehler generating functions for
`‖scaledHermite k z τ‖² / k!`, and the resulting discrete probability mass function
`snhProbMass τ z` on `ℕ`, together with its exact moment generating function, characteristic
function, and Chernoff lower-tail bound. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_02103

open Complex Real MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate

/-! ### Auxiliary Gaussian Decay, Integrability, and Integration-by-Parts Lemmas -/

/-- Elementary pointwise bound `|x| ^ n ≤ (1 + n! / b ^ n) * exp (b * x ^ 2)` for `b > 0`. -/
private theorem abs_pow_le_const_mul_exp_sq (n : ℕ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    |x| ^ n ≤ (1 + (n.factorial : ℝ) / b ^ n) * Real.exp (b * x ^ 2) := by
  have hbx : 0 ≤ b * x ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ Real.exp (b * x ^ 2) := Real.one_le_exp hbx
  have h2 : (b * x ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp (b * x ^ 2) :=
    Real.pow_div_factorial_le_exp (b * x ^ 2) hbx n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hbn : (0 : ℝ) < b ^ n := pow_pos hb n
  have hpow : (x ^ 2) ^ n ≤ ((n.factorial : ℝ) / b ^ n) * Real.exp (b * x ^ 2) := by
    rw [mul_pow] at h2
    have hmul : b ^ n * (x ^ 2) ^ n ≤ (n.factorial : ℝ) * Real.exp (b * x ^ 2) := by
      linarith [(div_le_iff₀ hfac).mp h2]
    calc
      (x ^ 2) ^ n = (b ^ n * (x ^ 2) ^ n) / b ^ n := by field_simp [hbn.ne']
      _ ≤ ((n.factorial : ℝ) * Real.exp (b * x ^ 2)) / b ^ n :=
        div_le_div_of_nonneg_right hmul hbn.le
      _ = ((n.factorial : ℝ) / b ^ n) * Real.exp (b * x ^ 2) := by ring
  have hle : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
    by_cases hx : |x| ≤ 1
    · have hxn : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      have hx2 : 0 ≤ (x ^ 2) ^ n := by positivity
      linarith
    · push Not at hx
      have hsq : |x| ^ n ≤ (|x| ^ 2) ^ n := by
        refine pow_le_pow_left₀ (abs_nonneg x) ?_ n
        nlinarith
      rw [sq_abs] at hsq
      linarith
  calc
    |x| ^ n ≤ 1 + (x ^ 2) ^ n := hle
    _ ≤ Real.exp (b * x ^ 2) + ((n.factorial : ℝ) / b ^ n) * Real.exp (b * x ^ 2) :=
      add_le_add h1 hpow
    _ = (1 + (n.factorial : ℝ) / b ^ n) * Real.exp (b * x ^ 2) := by ring

/-- Pointwise domination of `|x| ^ n * exp (-a * x ^ 2)` by a constant multiple of
`exp (-(a / 2) * x ^ 2)`. -/
private theorem abs_pow_mul_exp_neg_sq_le (n : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |x| ^ n * Real.exp (-a * x ^ 2) ≤
      (1 + (n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * x ^ 2) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have h := abs_pow_le_const_mul_exp_sq n ha2 x
  have hexp : Real.exp ((a / 2) * x ^ 2) * Real.exp (-a * x ^ 2) =
      Real.exp (-(a / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    |x| ^ n * Real.exp (-a * x ^ 2)
        ≤ (1 + (n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * x ^ 2) *
            Real.exp (-a * x ^ 2) := by gcongr
    _ = (1 + (n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * x ^ 2) := by
          rw [mul_assoc, hexp]

/-- Norm of `Complex.exp (-((x : ℂ) ^ 2 / 2))`. -/
private theorem norm_cexp_neg_sq_div_two (x : ℝ) :
    ‖Complex.exp (-((x : ℂ) ^ 2 / 2))‖ = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.neg_re, Complex.div_ofNat_re, sq, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Polynomial upper bound for `‖z + c * x‖ ^ k`. -/
private theorem norm_linear_pow_le (z c : ℂ) (k : ℕ) (x : ℝ) :
    ‖z + c * (x : ℂ)‖ ^ k ≤ (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k * (1 + |x| ^ k) := by
  have hlin : ‖z + c * (x : ℂ)‖ ≤ (‖z‖ + ‖c‖) * (1 + |x|) := by
    calc
      ‖z + c * (x : ℂ)‖ ≤ ‖z‖ + ‖c * (x : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + ‖c‖ * |x| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (‖z‖ + ‖c‖) * (1 + |x|) := by nlinarith [norm_nonneg z, norm_nonneg c, abs_nonneg x]
  have h1x : (1 + |x|) ^ k ≤ (2 : ℝ) ^ k * (1 + |x| ^ k) := by
    by_cases hx : |x| ≤ 1
    · calc
        (1 + |x|) ^ k ≤ (2 : ℝ) ^ k := by gcongr; linarith
        _ ≤ (2 : ℝ) ^ k * (1 + |x| ^ k) := by
          have : (0 : ℝ) ≤ |x| ^ k := by positivity
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
    · push Not at hx
      calc
        (1 + |x|) ^ k ≤ (2 * |x|) ^ k := by gcongr; linarith
        _ = (2 : ℝ) ^ k * |x| ^ k := mul_pow 2 |x| k
        _ ≤ (2 : ℝ) ^ k * (1 + |x| ^ k) := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
  calc
    ‖z + c * (x : ℂ)‖ ^ k ≤ ((‖z‖ + ‖c‖) * (1 + |x|)) ^ k :=
      pow_le_pow_left₀ (norm_nonneg _) hlin k
    _ = (‖z‖ + ‖c‖) ^ k * (1 + |x|) ^ k := mul_pow _ _ k
    _ ≤ (‖z‖ + ‖c‖) ^ k * ((2 : ℝ) ^ k * (1 + |x| ^ k)) := by gcongr
    _ = (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k * (1 + |x| ^ k) := by ring

/-- Pointwise Gaussian domination of `(z + c * x) ^ k * exp (-x² / 2)`. -/
private theorem norm_linear_pow_mul_cexp_le (z c : ℂ) (k : ℕ) (x : ℝ) :
    ‖(z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))‖ ≤
      ((‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k *
        (1 + (1 + (k.factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ k))) *
        Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2) := by
  rw [norm_mul, norm_pow, norm_cexp_neg_sq_div_two]
  have hpow := norm_linear_pow_le z c k x
  have hexp1 : Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤ Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg x]
  have hexp2 := abs_pow_mul_exp_neg_sq_le k (by norm_num : (0 : ℝ) < 1 / 2) x
  have hsum : (1 + |x| ^ k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤
      (1 + (1 + (k.factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ k)) *
        Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2) := by linarith
  calc
    ‖z + c * (x : ℂ)‖ ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
        ≤ (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k * (1 + |x| ^ k) *
            Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by gcongr
    _ = (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k *
          ((1 + |x| ^ k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
    _ ≤ (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k *
          ((1 + (1 + (k.factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ k)) *
            Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2)) := by gcongr
    _ = _ := by ring

/-- Integrability of `(z + c * x) ^ k * exp (-x² / 2)` on `ℝ`. -/
private theorem integrable_linear_pow_mul_cexp_neg_sq_div_two (z c : ℂ) (k : ℕ) :
    Integrable (fun x : ℝ => (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
  have hcont : Continuous
      (fun x : ℝ => (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by fun_prop
  have hdom := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / 2)).const_mul
    ((‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k * (1 + (1 + (k.factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ k)))
  exact hdom.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_linear_pow_mul_cexp_le z c k))

/-- Integrability of `x * (z + c * x) ^ k * exp (-x² / 2)` on `ℝ`. -/
private theorem integrable_x_mul_linear_pow_mul_cexp (z c : ℂ) (k : ℕ) :
    Integrable
      (fun x : ℝ => (x : ℂ) * (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
  have hcont : Continuous
      (fun x : ℝ => (x : ℂ) * (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
    fun_prop
  let M : ℝ := (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k *
    ((1 + ((1 : ℕ).factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ 1) +
      (1 + ((k + 1).factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ (k + 1)))
  have hdom : Integrable (fun x : ℝ => M * Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / 2)).const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_cexp_neg_sq_div_two]
  have hpow := norm_linear_pow_le z c k x
  have hb1 := abs_pow_mul_exp_neg_sq_le 1 (by norm_num : (0 : ℝ) < 1 / 2) x
  have hbk1 := abs_pow_mul_exp_neg_sq_le (k + 1) (by norm_num : (0 : ℝ) < 1 / 2) x
  rw [pow_one] at hb1
  rw [pow_succ'] at hbk1
  have hsum : |x| * (1 + |x| ^ k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) ≤
      ((1 + ((1 : ℕ).factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ 1) +
        (1 + ((k + 1).factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ (k + 1))) *
        Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2) := by linarith
  calc
    |x| * ‖z + c * (x : ℂ)‖ ^ k * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
        ≤ |x| * ((‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k * (1 + |x| ^ k)) *
            Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by gcongr
    _ = (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k *
          (|x| * (1 + |x| ^ k) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by ring
    _ ≤ (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k *
          (((1 + ((1 : ℕ).factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ 1) +
            (1 + ((k + 1).factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ (k + 1))) *
            Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2)) := by gcongr
    _ = M * Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2) := by dsimp [M]; ring

/-- Decay to `0` at `+∞` and `-∞` for `(z + c * x) ^ k * exp (-x² / 2)`. -/
private theorem tendsto_linear_pow_mul_cexp_zero (z c : ℂ) (k : ℕ) :
    Tendsto (fun x : ℝ => (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2)))
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2)))
      atBot (𝓝 0) := by
  let M : ℝ := (‖z‖ + ‖c‖) ^ k * (2 : ℝ) ^ k *
    (1 + (1 + (k.factorial : ℝ) / ((1 / 2 : ℝ) / 2) ^ k))
  have hsq_top : Tendsto (fun x : ℝ => -((1 / 2 : ℝ) / 2) * x ^ 2) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have hsq_bot : Tendsto (fun x : ℝ => -((1 / 2 : ℝ) / 2) * x ^ 2) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ => (-x) ^ 2) atBot atTop :=
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_neg_atBot_atTop
    have h2 : (fun x : ℝ => (-x) ^ 2) = (fun x : ℝ => x ^ 2) := by ext x; ring
    rw [h2] at h1
    exact Tendsto.const_mul_atTop_of_neg (by norm_num) h1
  have hexp_top : Tendsto (fun x : ℝ => M * Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hsq_top).const_mul M
  have hexp_bot : Tendsto (fun x : ℝ => M * Real.exp (-((1 / 2 : ℝ) / 2) * x ^ 2))
      atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hsq_bot).const_mul M
  exact ⟨squeeze_zero_norm (norm_linear_pow_mul_cexp_le z c k) hexp_top,
    squeeze_zero_norm (norm_linear_pow_mul_cexp_le z c k) hexp_bot⟩

/-- Standard Gaussian integral `∫ x : ℝ, exp (-x² / 2) = √(2π)` in `ℂ`. -/
private theorem integral_cexp_neg_sq_div_two :
    ∫ x : ℝ, Complex.exp (-((x : ℂ) ^ 2 / 2)) = (Real.sqrt (2 * Real.pi) : ℂ) := by
  have hb : (-(1 / 2 : ℂ)).re < 0 := by norm_num
  have h := integral_cexp_quadratic hb 0 0
  have heq : (fun x : ℝ => Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2 + 0 * (x : ℂ) + 0)) =
      (fun x : ℝ => Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
    ext x; congr 1; ring
  rw [heq] at h
  rw [h]
  simp only [neg_neg, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, sub_zero, Complex.exp_zero,
    mul_one]
  have hdiv : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hdiv, hhalf, Real.sqrt_eq_rpow, ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- Odd Gaussian integral `∫ x : ℝ, x * exp (-x² / 2) = 0` in `ℂ`. -/
private theorem integral_x_mul_cexp_neg_sq_div_two :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2)) = 0 := by
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => -Complex.exp (-((t : ℂ) ^ 2 / 2)))
      ((x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => -((t : ℂ) ^ 2 / 2)) (-(x : ℂ)) x := by
      have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ) ^ 1 * 1) x := h1.pow 2
      convert (hsq.div_const (2 : ℂ)).neg using 1; ring
    convert (h2.cexp).neg using 1; ring
  have hint : Integrable (fun x : ℝ => (x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
    simpa using integrable_x_mul_linear_pow_mul_cexp 1 0 0
  have ht := tendsto_linear_pow_mul_cexp_zero 1 0 0
  have htop : Tendsto (fun t : ℝ => -Complex.exp (-((t : ℂ) ^ 2 / 2))) atTop (𝓝 0) := by
    simpa using ht.1.neg
  have hbot : Tendsto (fun t : ℝ => -Complex.exp (-((t : ℂ) ^ 2 / 2))) atBot (𝓝 0) := by
    simpa using ht.2.neg
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop

/-- Gaussian integration by parts:
`∫ x * (z + c * x) ^ (k + 1) * exp (-x² / 2) = (k + 1) * c * ∫ (z + c * x) ^ k * exp (-x² / 2)`. -/
private theorem integral_x_mul_linear_pow_succ_cexp (z c : ℂ) (k : ℕ) :
    ∫ x : ℝ, (x : ℂ) * (z + c * (x : ℂ)) ^ (k + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)) =
      ((k + 1 : ℕ) : ℂ) * c *
        ∫ x : ℝ, (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => (z + c * (t : ℂ)) ^ (k + 1) * Complex.exp (-((t : ℂ) ^ 2 / 2)))
      (((k + 1 : ℕ) : ℂ) * c * ((z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) -
        (x : ℂ) * (z + c * (x : ℂ)) ^ (k + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2))) x := by
    intro x
    have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ => z + c * (t : ℂ)) c x := by
      simpa using (hof.const_mul c).const_add z
    have hpow : HasDerivAt (fun t : ℝ => (z + c * (t : ℂ)) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (z + c * (x : ℂ)) ^ k * c) x := hlin.pow (k + 1)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2 / 2)))
        (Complex.exp (-((x : ℂ) ^ 2 / 2)) * (-(x : ℂ))) x := by
      have hsq : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ) ^ 1 * 1) x := hof.pow 2
      have harg : HasDerivAt (fun t : ℝ => -((t : ℂ) ^ 2 / 2)) (-(x : ℂ)) x := by
        convert (hsq.div_const (2 : ℂ)).neg using 1; ring
      exact harg.cexp
    convert hpow.mul hexp using 1; ring
  have hint1 : Integrable (fun x : ℝ => ((k + 1 : ℕ) : ℂ) * c *
      ((z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2)))) :=
    (integrable_linear_pow_mul_cexp_neg_sq_div_two z c k).const_mul _
  have hint2 : Integrable (fun x : ℝ =>
      (x : ℂ) * (z + c * (x : ℂ)) ^ (k + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2))) :=
    integrable_x_mul_linear_pow_mul_cexp z c (k + 1)
  have ht := tendsto_linear_pow_mul_cexp_zero z c (k + 1)
  have hzero := integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2) ht.2 ht.1
  rw [sub_self, integral_sub hint1 hint2, integral_const_mul] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-! ### Step 1: Gaussian Integral Representation of `scaledHermite` -/

/-- Gaussian expectation representation of `scaledHermite` (unified for `0 ≤ τ`):
`h_k(z, τ) = (2π)^{-1/2} ∫_{-∞}^∞ (z + i √τ x)^k exp(-x² / 2) dx`. -/
theorem scaledHermite_eq_gaussian_integral (k : ℕ) (z : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    scaledHermite k z τ =
      ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
        ∫ x : ℝ, (z + Complex.I * (Real.sqrt τ : ℂ) * (x : ℂ)) ^ k *
          Complex.exp (-((x : ℂ) ^ 2 / 2)) := by
  have hsq2pi_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  set c : ℂ := Complex.I * (Real.sqrt τ : ℂ)
  have hc_sq : c ^ 2 = -(τ : ℂ) := by
    dsimp [c]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hτ]
    ring
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [scaledHermite_zero, pow_zero, one_mul, integral_cexp_neg_sq_div_two]
      exact (inv_mul_cancel₀ hsq2pi_ne).symm
    | 1 =>
      simp only [scaledHermite_one, pow_one]
      have hsplit : (fun x : ℝ => (z + c * (x : ℂ)) * Complex.exp (-((x : ℂ) ^ 2 / 2))) =
          (fun x : ℝ => z * Complex.exp (-((x : ℂ) ^ 2 / 2)) +
            c * ((x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2)))) := by
        ext x; ring
      have hint1 : Integrable (fun x : ℝ => z * Complex.exp (-((x : ℂ) ^ 2 / 2))) := by
        simpa using (integrable_linear_pow_mul_cexp_neg_sq_div_two 1 0 0).const_mul z
      have hint2 : Integrable (fun x : ℝ => c * ((x : ℂ) * Complex.exp (-((x : ℂ) ^ 2 / 2)))) := by
        simpa using (integrable_x_mul_linear_pow_mul_cexp 1 0 0).const_mul c
      rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
        integral_cexp_neg_sq_div_two, integral_x_mul_cexp_neg_sq_div_two, mul_zero, add_zero]
      field_simp [hsq2pi_ne]
    | m + 2 =>
      rw [scaledHermite_add_two, ih (m + 1) (by omega), ih m (by omega)]
      have hsplit : (fun x : ℝ => (z + c * (x : ℂ)) ^ (m + 2) *
            Complex.exp (-((x : ℂ) ^ 2 / 2))) =
          (fun x : ℝ => z * ((z + c * (x : ℂ)) ^ (m + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2))) +
            c * ((x : ℂ) * (z + c * (x : ℂ)) ^ (m + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)))) := by
        ext x; rw [pow_succ']; ring
      have hint1 : Integrable (fun x : ℝ =>
          z * ((z + c * (x : ℂ)) ^ (m + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)))) :=
        (integrable_linear_pow_mul_cexp_neg_sq_div_two z c (m + 1)).const_mul z
      have hint2 : Integrable (fun x : ℝ =>
          c * ((x : ℂ) * (z + c * (x : ℂ)) ^ (m + 1) * Complex.exp (-((x : ℂ) ^ 2 / 2)))) :=
        (integrable_x_mul_linear_pow_mul_cexp z c (m + 1)).const_mul c
      rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
        integral_x_mul_linear_pow_succ_cexp z c m]
      linear_combination
        -((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
          ((m + 1 : ℕ) : ℂ) *
          (∫ x : ℝ, (z + c * (x : ℂ)) ^ m * Complex.exp (-((x : ℂ) ^ 2 / 2)))) * hc_sq

/-! ### Step 2: Complex Mehler Formula -/

/-- For positive real `a` and `ζ : ℂ` with `0 < ζ.re`,
`((a : ℂ) / ζ) ^ (1 / 2 : ℂ) = (a : ℂ) ^ (1 / 2 : ℂ) * ζ ^ (-(1 / 2 : ℂ))`. -/
private theorem ofReal_div_cpow_half {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : 0 < ζ.re) :
    ((a : ℂ) / ζ) ^ (1 / 2 : ℂ) = (a : ℂ) ^ (1 / 2 : ℂ) * ζ ^ (-(1 / 2 : ℂ)) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hζ_ne : ζ ≠ 0 := fun h => by simp [h] at hζ
  have hdiv_ne : (a : ℂ) / ζ ≠ 0 := div_ne_zero ha_ne hζ_ne
  rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero ha_ne,
    Complex.cpow_def_of_ne_zero hζ_ne, ← Complex.exp_add]
  congr 1
  have harg_a : Complex.arg (a : ℂ) = 0 := Complex.arg_ofReal_of_nonneg ha.le
  have hlog_mul : Complex.log ((a : ℂ) * ζ⁻¹) = Complex.log (a : ℂ) + Complex.log ζ⁻¹ := by
    apply Complex.log_mul ha_ne (inv_ne_zero hζ_ne)
    rw [harg_a, zero_add]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have harg_ne_pi : Complex.arg ζ ≠ Real.pi := by
    intro hpi
    have hcos := Complex.cos_arg hζ_ne
    rw [hpi, Real.cos_pi] at hcos
    have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ_ne
    have hre : ζ.re = -‖ζ‖ := by
      have := (div_eq_iff hnorm.ne').mp hcos.symm
      linarith
    linarith
  have hlog_inv : Complex.log ζ⁻¹ = -Complex.log ζ := Complex.log_inv ζ harg_ne_pi
  rw [div_eq_mul_inv, hlog_mul, hlog_inv]
  ring

/-- Quadratic domination bound for the 2D Mehler integrand when `‖w‖ * τ < 1`. -/
private theorem mehler_exponent_dom_bound {τ : ℝ} (hτ0 : 0 ≤ τ) (z w : ℂ)
    (hw : ‖w‖ * τ < 1) (x y : ℝ) :
    ‖w‖ * ‖z + Complex.I * (Real.sqrt τ : ℂ) * (x : ℂ)‖ *
        ‖starRingEnd ℂ z + Complex.I * (Real.sqrt τ : ℂ) * (y : ℂ)‖ - (x ^ 2 + y ^ 2) / 2 ≤
      (‖w‖ * ‖z‖ ^ 2 +
          (‖w‖ * ‖z‖ * Real.sqrt τ) ^ 2 / (2 * ((1 - ‖w‖ * τ) / 4))) -
        ((1 - ‖w‖ * τ) / 4) * x ^ 2 - ((1 - ‖w‖ * τ) / 4) * y ^ 2 := by
  set α : ℝ := ‖w‖ * τ
  set δ : ℝ := (1 - α) / 4
  set C : ℝ := ‖w‖ * ‖z‖ * Real.sqrt τ
  have hδ : 0 < δ := by dsimp [δ, α]; linarith
  have h1 : ‖z + Complex.I * (Real.sqrt τ : ℂ) * (x : ℂ)‖ ≤ ‖z‖ + Real.sqrt τ * |x| := by
    calc
      ‖z + Complex.I * (Real.sqrt τ : ℂ) * (x : ℂ)‖
          ≤ ‖z‖ + ‖Complex.I * (Real.sqrt τ : ℂ) * (x : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + Real.sqrt τ * |x| := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg τ)]
  have h2 : ‖starRingEnd ℂ z + Complex.I * (Real.sqrt τ : ℂ) * (y : ℂ)‖ ≤
      ‖z‖ + Real.sqrt τ * |y| := by
    calc
      ‖starRingEnd ℂ z + Complex.I * (Real.sqrt τ : ℂ) * (y : ℂ)‖
          ≤ ‖starRingEnd ℂ z‖ + ‖Complex.I * (Real.sqrt τ : ℂ) * (y : ℂ)‖ := norm_add_le _ _
      _ = ‖z‖ + Real.sqrt τ * |y| := by
        rw [Complex.norm_conj, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg τ)]
  have hprod : ‖w‖ * ‖z + Complex.I * (Real.sqrt τ : ℂ) * (x : ℂ)‖ *
        ‖starRingEnd ℂ z + Complex.I * (Real.sqrt τ : ℂ) * (y : ℂ)‖ ≤
      ‖w‖ * ((‖z‖ + Real.sqrt τ * |x|) * (‖z‖ + Real.sqrt τ * |y|)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (norm_nonneg w)
  have hsqτ : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ0
  have hexpand : ‖w‖ * ((‖z‖ + Real.sqrt τ * |x|) * (‖z‖ + Real.sqrt τ * |y|)) =
      ‖w‖ * ‖z‖ ^ 2 + C * |x| + C * |y| + α * (|x| * |y|) := by
    dsimp [C, α]
    have hcalc : (‖z‖ + Real.sqrt τ * |x|) * (‖z‖ + Real.sqrt τ * |y|) =
        ‖z‖ ^ 2 + ‖z‖ * Real.sqrt τ * |x| + ‖z‖ * Real.sqrt τ * |y| +
          (Real.sqrt τ * Real.sqrt τ) * (|x| * |y|) := by ring
    rw [hcalc, hsqτ]; ring
  have hxy : |x| * |y| ≤ (x ^ 2 + y ^ 2) / 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have hα_nonneg : 0 ≤ α := by dsimp [α]; positivity
  have hyoung : ∀ t : ℝ, C * |t| ≤ δ * t ^ 2 + C ^ 2 / (4 * δ) := by
    intro t
    have h4δ : 0 < 4 * δ := by positivity
    have hmul : 0 ≤ 4 * δ * (δ * t ^ 2 + C ^ 2 / (4 * δ) - C * |t|) := by
      have heq : 4 * δ * (δ * t ^ 2 + C ^ 2 / (4 * δ) - C * |t|) = (2 * δ * |t| - C) ^ 2 := by
        rw [← sq_abs t]
        field_simp [h4δ.ne']
        ring
      rw [heq]
      exact sq_nonneg _
    nlinarith
  have hC2 : C ^ 2 / (4 * δ) + C ^ 2 / (4 * δ) = C ^ 2 / (2 * δ) := by ring
  have hαxy : α * (|x| * |y|) ≤ α * ((x ^ 2 + y ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left hxy hα_nonneg
  have hcoef : δ + α / 2 - 1 / 2 = -δ := by dsimp [δ]; ring
  nlinarith [hprod, hexpand, hαxy, hyoung x, hyoung y, hC2, hcoef]

/-- Algebraic identity for the exponent produced by the iterated 2D Gaussian integral. -/
private theorem mehler_exponent_algebra {τ : ℝ} (hτ0 : 0 ≤ τ) (z w : ℂ) (hw : ‖w‖ * τ < 1) :
    (w * starRingEnd ℂ z * z - (1 / 2 : ℂ) * w ^ 2 * (τ : ℂ) * z ^ 2) -
      (Complex.I * w * (Real.sqrt τ : ℂ) * (starRingEnd ℂ z - w * (τ : ℂ) * z)) ^ 2 /
        (4 * (-(1 - w ^ 2 * (τ : ℂ) ^ 2) / 2)) =
      (w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
        (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ) := by
  have hnorm_wt : ‖w * (τ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ0]
    exact hw
  have h1p : 1 + w * (τ : ℂ) ≠ 0 := by
    intro h0
    have heq : w * (τ : ℂ) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hnorm_wt
    exact lt_irrefl 1 hnorm_wt
  have h1m : 1 - w * (τ : ℂ) ≠ 0 := by
    intro h0
    have heq : w * (τ : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hnorm_wt
    exact lt_irrefl 1 hnorm_wt
  have h1sq : 1 - w ^ 2 * (τ : ℂ) ^ 2 ≠ 0 := by
    have hfac : 1 - w ^ 2 * (τ : ℂ) ^ 2 = (1 + w * (τ : ℂ)) * (1 - w * (τ : ℂ)) := by ring
    rw [hfac]
    exact mul_ne_zero h1p h1m
  have hsqτ : (Real.sqrt τ : ℂ) ^ 2 = (τ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hτ0]
  have hcsq : (Complex.I * w * (Real.sqrt τ : ℂ) * (starRingEnd ℂ z - w * (τ : ℂ) * z)) ^ 2 =
      -w ^ 2 * (τ : ℂ) * (starRingEnd ℂ z - w * (τ : ℂ) * z) ^ 2 := by
    calc
      (Complex.I * w * (Real.sqrt τ : ℂ) * (starRingEnd ℂ z - w * (τ : ℂ) * z)) ^ 2
          = Complex.I ^ 2 * w ^ 2 * (Real.sqrt τ : ℂ) ^ 2 *
              (starRingEnd ℂ z - w * (τ : ℂ) * z) ^ 2 := by ring
      _ = -w ^ 2 * (τ : ℂ) * (starRingEnd ℂ z - w * (τ : ℂ) * z) ^ 2 := by
        rw [Complex.I_sq, hsqτ]; ring
  rw [hcsq]
  have hden : 4 * (-(1 - w ^ 2 * (τ : ℂ) ^ 2) / 2) = -2 * (1 - w ^ 2 * (τ : ℂ) ^ 2) := by ring
  rw [hden]
  have hden_ne : -2 * (1 - w ^ 2 * (τ : ℂ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) h1sq
  have hsimp : (w * starRingEnd ℂ z * z - (1 / 2 : ℂ) * w ^ 2 * (τ : ℂ) * z ^ 2) -
        (-w ^ 2 * (τ : ℂ) * (starRingEnd ℂ z - w * (τ : ℂ) * z) ^ 2) /
          (-2 * (1 - w ^ 2 * (τ : ℂ) ^ 2)) =
      (2 * w * z * starRingEnd ℂ z - w ^ 2 * (τ : ℂ) * (z ^ 2 + (starRingEnd ℂ z) ^ 2)) /
        (2 * (1 - w ^ 2 * (τ : ℂ) ^ 2)) := by
    field_simp [h1sq, hden_ne]
    ring
  rw [hsimp]
  have hzzc : z * starRingEnd ℂ z = ((z.re ^ 2 : ℝ) : ℂ) + ((z.im ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_apply]
    push_cast
    ring
  have hzsq : z ^ 2 + (starRingEnd ℂ z) ^ 2 =
      2 * (((z.re ^ 2 : ℝ) : ℂ) - ((z.im ^ 2 : ℝ) : ℂ)) := by
    apply Complex.ext
    · simp [sq, Complex.mul_re]; ring
    · simp [sq, Complex.mul_im]; ring
  have hfac : 1 - w ^ 2 * (τ : ℂ) ^ 2 = (1 + w * (τ : ℂ)) * (1 - w * (τ : ℂ)) := by ring
  rw [mul_assoc (2 * w), hzzc, hzsq, hfac]
  field_simp [h1p, h1m]
  ring

/-- Complex Mehler generating function for `‖h_k(z, τ)‖² / k!`, valid for `0 ≤ τ < 1` and
`‖w‖ * τ < 1` (in particular for all `‖w‖ ≤ 1`, including `w = 1` and `w = exp(i t)`). -/
theorem hasSum_scaledHermite_norm_sq {τ : ℝ} (hτ0 : 0 ≤ τ) (_hτ1 : τ < 1) (z : ℂ)
    {w : ℂ} (hw : ‖w‖ * τ < 1) :
    HasSum
      (fun k : ℕ => w ^ k * (((‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)) : ℝ) : ℂ))
      ((1 - w ^ 2 * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
        Complex.exp ((w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
          (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ))) := by
  set c : ℂ := Complex.I * (Real.sqrt τ : ℂ)
  let F : ℕ → ℝ × ℝ → ℂ := fun k p =>
    (w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ))) ^ k / (k.factorial : ℂ) *
      Complex.exp (-(((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2))
  let G : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ)) -
      ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2)
  let bound : ℕ → ℝ × ℝ → ℝ := fun k p => ‖F k p‖
  have hterm : ∀ k : ℕ,
      w ^ k * (((‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)) : ℝ) : ℂ) =
        ((2 * Real.pi : ℂ)⁻¹) * ∫ p : ℝ × ℝ, F k p ∂(volume.prod volume) := by
    intro k
    rw [Complex.ofReal_div, Complex.ofReal_natCast, ← scaledHermite_mul_conj]
    rw [scaledHermite_eq_gaussian_integral k z hτ0,
      scaledHermite_eq_gaussian_integral k (starRingEnd ℂ z) hτ0]
    have h2pi : ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) * ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) =
        ((2 * Real.pi : ℂ)⁻¹) := by
      rw [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      push_cast; rfl
    have hprod_int :
        (∫ x : ℝ, (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) *
          (∫ y : ℝ, (starRingEnd ℂ z + c * (y : ℂ)) ^ k * Complex.exp (-((y : ℂ) ^ 2 / 2))) =
        ∫ p : ℝ × ℝ, ((z + c * (p.1 : ℂ)) ^ k * Complex.exp (-((p.1 : ℂ) ^ 2 / 2))) *
          ((starRingEnd ℂ z + c * (p.2 : ℂ)) ^ k * Complex.exp (-((p.2 : ℂ) ^ 2 / 2)))
          ∂(volume.prod volume) :=
      (MeasureTheory.integral_prod_mul _ _).symm
    calc
      w ^ k * ((((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
            ∫ x : ℝ, (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) *
          (((Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
            ∫ y : ℝ, (starRingEnd ℂ z + c * (y : ℂ)) ^ k * Complex.exp (-((y : ℂ) ^ 2 / 2))) /
          (k.factorial : ℂ))
          = ((2 * Real.pi : ℂ)⁻¹) * ((w ^ k / (k.factorial : ℂ)) *
              ((∫ x : ℝ, (z + c * (x : ℂ)) ^ k * Complex.exp (-((x : ℂ) ^ 2 / 2))) *
                (∫ y : ℝ, (starRingEnd ℂ z + c * (y : ℂ)) ^ k *
                  Complex.exp (-((y : ℂ) ^ 2 / 2))))) := by rw [← h2pi]; ring
      _ = ((2 * Real.pi : ℂ)⁻¹) *
            ∫ p : ℝ × ℝ, (w ^ k / (k.factorial : ℂ)) *
              (((z + c * (p.1 : ℂ)) ^ k * Complex.exp (-((p.1 : ℂ) ^ 2 / 2))) *
                ((starRingEnd ℂ z + c * (p.2 : ℂ)) ^ k * Complex.exp (-((p.2 : ℂ) ^ 2 / 2))))
              ∂(volume.prod volume) := by rw [hprod_int, ← integral_const_mul]
      _ = ((2 * Real.pi : ℂ)⁻¹) * ∫ p : ℝ × ℝ, F k p ∂(volume.prod volume) := by
            congr 1
            refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
            dsimp [F]
            have hexp : Complex.exp (-((p.1 : ℂ) ^ 2 / 2)) * Complex.exp (-((p.2 : ℂ) ^ 2 / 2)) =
                Complex.exp (-(((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2)) := by
              rw [← Complex.exp_add]; congr 1; ring
            rw [mul_pow, mul_pow]
            calc
              w ^ k / (k.factorial : ℂ) *
                  ((z + c * (p.1 : ℂ)) ^ k * Complex.exp (-((p.1 : ℂ) ^ 2 / 2)) *
                    ((starRingEnd ℂ z + c * (p.2 : ℂ)) ^ k *
                      Complex.exp (-((p.2 : ℂ) ^ 2 / 2))))
                  = w ^ k * (z + c * (p.1 : ℂ)) ^ k * (starRingEnd ℂ z + c * (p.2 : ℂ)) ^ k /
                      (k.factorial : ℂ) *
                    (Complex.exp (-((p.1 : ℂ) ^ 2 / 2)) * Complex.exp (-((p.2 : ℂ) ^ 2 / 2))) := by
                  ring
              _ = _ := by rw [hexp]
  have hpt : ∀ p : ℝ × ℝ, HasSum (fun k => F k p) (G p) := by
    intro p
    have hexp_sum : HasSum
        (fun k : ℕ => (w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ))) ^ k /
          (k.factorial : ℂ))
        (Complex.exp (w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ)))) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have h1 := hexp_sum.mul_right (Complex.exp (-(((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2)))
    simpa [F, G, ← Complex.exp_add, sub_eq_add_neg] using h1
  have hbound_eq : ∀ k (p : ℝ × ℝ),
      bound k p =
        (‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖) ^ k / (k.factorial : ℝ) *
          Real.exp (-((p.1 ^ 2 + p.2 ^ 2) / 2)) := by
    intro k p
    dsimp [bound, F]
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp]
    congr 2
    simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.add_re, sq, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsum_bound : ∀ p : ℝ × ℝ,
      HasSum (fun k => bound k p)
        (Real.exp (‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖ -
          (p.1 ^ 2 + p.2 ^ 2) / 2)) := by
    intro p
    simp_rw [hbound_eq]
    have hexp_sum : HasSum
        (fun k : ℕ => (‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖) ^ k /
          (k.factorial : ℝ))
        (Real.exp (‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    have h1 := hexp_sum.mul_right (Real.exp (-((p.1 ^ 2 + p.2 ^ 2) / 2)))
    simpa [← Real.exp_add, sub_eq_add_neg] using h1
  set δ : ℝ := (1 - ‖w‖ * τ) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set K : ℝ := ‖w‖ * ‖z‖ ^ 2 + (‖w‖ * ‖z‖ * Real.sqrt τ) ^ 2 / (2 * δ)
  have hdom_prod : Integrable
      (fun p : ℝ × ℝ => Real.exp K * (Real.exp (-δ * p.1 ^ 2) * Real.exp (-δ * p.2 ^ 2)))
      (volume.prod volume) :=
    ((integrable_exp_neg_mul_sq hδ).mul_prod (integrable_exp_neg_mul_sq hδ)).const_mul _
  have htsum_eq : (fun p : ℝ × ℝ => ∑' k, bound k p) =
      fun p : ℝ × ℝ => Real.exp (‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖ -
        (p.1 ^ 2 + p.2 ^ 2) / 2) := by
    ext p; exact (hsum_bound p).tsum_eq
  have hint_tsum : Integrable (fun p : ℝ × ℝ => ∑' k, bound k p) (volume.prod volume) := by
    rw [htsum_eq]
    have hcont : Continuous (fun p : ℝ × ℝ =>
        Real.exp (‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖ -
          (p.1 ^ 2 + p.2 ^ 2) / 2)) := by fun_prop
    refine hdom_prod.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle := mehler_exponent_dom_bound hτ0 z w hw p.1 p.2
    calc
      Real.exp (‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖ -
          (p.1 ^ 2 + p.2 ^ 2) / 2)
          ≤ Real.exp (K - δ * p.1 ^ 2 - δ * p.2 ^ 2) := Real.exp_le_exp.mpr hle
      _ = Real.exp K * (Real.exp (-δ * p.1 ^ 2) * Real.exp (-δ * p.2 ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hint_G : Integrable G (volume.prod volume) := by
    have hcont : Continuous G := by dsimp [G]; fun_prop
    refine hdom_prod.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    dsimp [G]
    rw [Complex.norm_exp]
    have hre_le : (w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ)) -
          ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2).re ≤
        ‖w‖ * ‖z + c * (p.1 : ℂ)‖ * ‖starRingEnd ℂ z + c * (p.2 : ℂ)‖ -
          (p.1 ^ 2 + p.2 ^ 2) / 2 := by
      have h1 : (w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ))).re ≤
          ‖w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ))‖ :=
        Complex.re_le_norm _
      rw [norm_mul, norm_mul] at h1
      have h2 : (((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2).re = (p.1 ^ 2 + p.2 ^ 2) / 2 := by
        simp only [Complex.div_ofNat_re, Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      rw [Complex.sub_re, h2]
      linarith
    have hle := le_trans hre_le (mehler_exponent_dom_bound hτ0 z w hw p.1 p.2)
    calc
      Real.exp (w * (z + c * (p.1 : ℂ)) * (starRingEnd ℂ z + c * (p.2 : ℂ)) -
          ((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2) / 2).re
          ≤ Real.exp (K - δ * p.1 ^ 2 - δ * p.2 ^ 2) := Real.exp_le_exp.mpr hle
      _ = Real.exp K * (Real.exp (-δ * p.1 ^ 2) * Real.exp (-δ * p.2 ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hswap : HasSum (fun k => ∫ p : ℝ × ℝ, F k p ∂(volume.prod volume))
      (∫ p : ℝ × ℝ, G p ∂(volume.prod volume)) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ hint_tsum ?_
    · intro k; exact (by dsimp [F]; fun_prop : Continuous (F k)).aestronglyMeasurable
    · intro k; exact Filter.Eventually.of_forall fun p => le_rfl
    · exact Filter.Eventually.of_forall fun p => (hsum_bound p).summable
    · exact Filter.Eventually.of_forall hpt
  have heval : ((2 * Real.pi : ℂ)⁻¹) * ∫ p : ℝ × ℝ, G p ∂(volume.prod volume) =
      (1 - w ^ 2 * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
        Complex.exp ((w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
          (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ)) := by
    rw [MeasureTheory.integral_prod G hint_G]
    have hinner : ∀ x : ℝ, ∫ y : ℝ, G (x, y) =
        ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp ((-(1 - w ^ 2 * (τ : ℂ) ^ 2) / 2) * (x : ℂ) ^ 2 +
            (Complex.I * w * (Real.sqrt τ : ℂ) * (starRingEnd ℂ z - w * (τ : ℂ) * z)) * (x : ℂ) +
            (w * starRingEnd ℂ z * z - (1 / 2 : ℂ) * w ^ 2 * (τ : ℂ) * z ^ 2)) := by
      intro x
      have hb1 : (-(1 / 2 : ℂ)).re < 0 := by norm_num
      have hq1 := integral_cexp_quadratic hb1
        (w * c * (z + c * (x : ℂ))) (w * starRingEnd ℂ z * (z + c * (x : ℂ)) - (x : ℂ) ^ 2 / 2)
      have hfun : (fun y : ℝ => G (x, y)) =
          fun y : ℝ => Complex.exp (-(1 / 2 : ℂ) * (y : ℂ) ^ 2 +
            (w * c * (z + c * (x : ℂ))) * (y : ℂ) +
            (w * starRingEnd ℂ z * (z + c * (x : ℂ)) - (x : ℂ) ^ 2 / 2)) := by
        ext y; dsimp [G]; congr 1; ring
      rw [hfun, hq1]
      have hpi1 : (Real.pi : ℂ) / -(-(1 / 2 : ℂ)) = (2 * Real.pi : ℂ) := by ring
      rw [hpi1]
      congr 1
      congr 1
      have hc2 : c ^ 2 = -(τ : ℂ) := by
        dsimp [c]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hτ0]; ring
      have hc3 : c ^ 3 = -(τ : ℂ) * c := by rw [pow_succ, hc2]
      have hcalc : (w * starRingEnd ℂ z * (z + c * (x : ℂ)) - (x : ℂ) ^ 2 / 2) -
            (w * c * (z + c * (x : ℂ))) ^ 2 / (4 * -(1 / 2 : ℂ)) =
          w * starRingEnd ℂ z * z + w * starRingEnd ℂ z * c * (x : ℂ) - (x : ℂ) ^ 2 / 2 +
            (1 / 2 : ℂ) * w ^ 2 * (c ^ 2 * z ^ 2 + 2 * c ^ 3 * z * (x : ℂ) +
              (c ^ 2) ^ 2 * (x : ℂ) ^ 2) := by ring
      rw [hcalc, hc2, hc3]
      dsimp [c]
      ring
    simp_rw [hinner]
    rw [integral_const_mul]
    have hζ_re : 0 < (1 - w ^ 2 * (τ : ℂ) ^ 2).re := by
      have hre_le : (w ^ 2).re ≤ ‖w‖ ^ 2 := by
        calc
          (w ^ 2).re ≤ ‖w ^ 2‖ := Complex.re_le_norm _
          _ = ‖w‖ ^ 2 := norm_pow w 2
      have hwt2 : ‖w‖ ^ 2 * τ ^ 2 < 1 := by
        have hnonneg : 0 ≤ ‖w‖ * τ := by positivity
        nlinarith [mul_pow ‖w‖ τ 2]
      have hrew : (1 - w ^ 2 * (τ : ℂ) ^ 2).re = 1 - (w ^ 2).re * τ ^ 2 := by
        rw [Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hrew]
      nlinarith [sq_nonneg τ]
    have hb2 : (-(1 - w ^ 2 * (τ : ℂ) ^ 2) / 2).re < 0 := by
      rw [Complex.div_ofNat_re, Complex.neg_re]
      linarith
    rw [integral_cexp_quadratic hb2]
    rw [mehler_exponent_algebra hτ0 z w hw]
    have hpi2 : (Real.pi : ℂ) / -(-(1 - w ^ 2 * (τ : ℂ) ^ 2) / 2) =
        ((2 * Real.pi : ℝ) : ℂ) / (1 - w ^ 2 * (τ : ℂ) ^ 2) := by
      push_cast
      have hζ_ne : 1 - w ^ 2 * (τ : ℂ) ^ 2 ≠ 0 := fun h => by simp [h] at hζ_re
      field_simp [hζ_ne]
    rw [hpi2, ofReal_div_cpow_half (by positivity : (0 : ℝ) < 2 * Real.pi) hζ_re]
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 2 * Real.pi := by positivity
      exact_mod_cast this.ne'
    have h2pi_cpow : ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
        (((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (2 * Real.pi : ℂ) := by
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
      rw [hcast, ← Complex.cpow_add _ _ h2pi_ne]
      norm_num
    calc
      (2 * Real.pi : ℂ)⁻¹ *
          ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
              (1 - w ^ 2 * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
              Complex.exp ((w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
                (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ))))
          = ((2 * Real.pi : ℂ)⁻¹ *
              ((2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * (((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ)))) *
            ((1 - w ^ 2 * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
              Complex.exp ((w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
                (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ))) := by ring
      _ = _ := by rw [h2pi_cpow, inv_mul_cancel₀ h2pi_ne, one_mul]
  simpa only [hterm, heval] using hswap.mul_left ((2 * Real.pi : ℂ)⁻¹)

/-! ### Step 3: Real Mehler Formula and Discrete Probability Mass `snhProbMass` -/

/-- Real Mehler generating function for `r : ℝ` with `|r| * τ < 1`. -/
theorem hasSum_scaledHermite_norm_sq_real {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (z : ℂ)
    {r : ℝ} (hr : |r| * τ < 1) :
    HasSum
      (fun k : ℕ => r ^ k * (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)))
      ((Real.sqrt (1 - r ^ 2 * τ ^ 2))⁻¹ *
        Real.exp ((r / (1 + r * τ)) * z.re ^ 2 + (r / (1 - r * τ)) * z.im ^ 2)) := by
  rw [← Complex.hasSum_ofReal]
  have hw : ‖(r : ℂ)‖ * τ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hr
  have h := hasSum_scaledHermite_norm_sq hτ0 hτ1 z hw
  have hpos : 0 < 1 - r ^ 2 * τ ^ 2 := by
    have habs : |r| ^ 2 * τ ^ 2 < 1 := by
      have h0 : 0 ≤ |r| * τ := by positivity
      nlinarith [mul_pow |r| τ 2]
    rw [sq_abs] at habs
    linarith
  have hcpow : (1 - (r : ℂ) ^ 2 * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) =
      (((Real.sqrt (1 - r ^ 2 * τ ^ 2))⁻¹ : ℝ) : ℂ) := by
    have h1 : (1 - (r : ℂ) ^ 2 * (τ : ℂ) ^ 2) = ((1 - r ^ 2 * τ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    have h2 : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, ← Complex.ofReal_cpow hpos.le, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (((r : ℂ) / (1 + (r : ℂ) * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
        ((r : ℂ) / (1 - (r : ℂ) * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ)) =
      ((Real.exp ((r / (1 + r * τ)) * z.re ^ 2 + (r / (1 - r * τ)) * z.im ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hcpow, hexp, ← Complex.ofReal_mul] at h
  refine h.congr_fun fun k => ?_
  push_cast
  rfl

/-- Discrete probability mass function on `ℕ` whose partial sums equal
`π (1 - τ²) ρ_N^{(eGinUE,c)}(z)`. -/
def snhProbMass (τ : ℝ) (z : ℂ) (k : ℕ) : ℝ :=
  Real.pi * (1 - τ ^ 2) * prefactorUE τ z * (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ))

/-- Definitional expansion of `snhProbMass`. -/
theorem snhProbMass_def (τ : ℝ) (z : ℂ) (k : ℕ) :
    snhProbMass τ z k =
      Real.pi * (1 - τ ^ 2) * prefactorUE τ z *
        (‖scaledHermite k z τ‖ ^ 2 / (k.factorial : ℝ)) := by rfl

/-- Nonnegativity of `snhProbMass` for `τ ∈ [0, 1)`. -/
theorem snhProbMass_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (z : ℂ) (k : ℕ) :
    0 ≤ snhProbMass τ z k := by
  rw [snhProbMass_def]
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith
  have hp : 0 < prefactorUE τ z := prefactorUE_pos hτ z
  positivity

/-- Finite partial sums of `snhProbMass` equal `π (1 - τ²) ρ_N^{(eGinUE,c)}(z)`. -/
theorem sum_range_snhProbMass (N : ℕ) (τ : ℝ) (z : ℂ) :
    ∑ k ∈ Finset.range N, snhProbMass τ z k = Real.pi * (1 - τ ^ 2) * rhoEGinUE N τ z := by
  simp_rw [snhProbMass_def]
  rw [← Finset.mul_sum, rhoEGinUE_def, sumUE_def]
  ring

/-- Simplified form of the normalizing prefactor `π (1 - τ²) prefactorUE τ z`. -/
private theorem pi_mul_one_sub_sq_mul_prefactorUE {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (z : ℂ) :
    Real.pi * (1 - τ ^ 2) * prefactorUE τ z =
      Real.sqrt (1 - τ ^ 2) * Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr h1
  rw [prefactorUE_def, ue_exponent_eq hτ z, mul_inv]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmul : (1 - τ ^ 2) * (Real.sqrt (1 - τ ^ 2))⁻¹ = Real.sqrt (1 - τ ^ 2) := by
    calc
      (1 - τ ^ 2) * (Real.sqrt (1 - τ ^ 2))⁻¹
          = Real.sqrt (1 - τ ^ 2) * Real.sqrt (1 - τ ^ 2) * (Real.sqrt (1 - τ ^ 2))⁻¹ := by
            rw [Real.mul_self_sqrt h1.le]
      _ = Real.sqrt (1 - τ ^ 2) := by field_simp [hsq.ne']
  calc
    Real.pi * (1 - τ ^ 2) * (Real.pi⁻¹ * (Real.sqrt (1 - τ ^ 2))⁻¹ *
          Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))))
        = (Real.pi * Real.pi⁻¹) * ((1 - τ ^ 2) * (Real.sqrt (1 - τ ^ 2))⁻¹) *
          Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) := by ring
    _ = Real.sqrt (1 - τ ^ 2) * Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) := by
      rw [mul_inv_cancel₀ hpi, one_mul, hmul]

/-- Total probability mass of `snhProbMass τ z` equals `1`. -/
theorem hasSum_snhProbMass_one {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (z : ℂ) :
    HasSum (snhProbMass τ z) 1 := by
  have hr : |(1 : ℝ)| * τ < 1 := by simpa using hτ1
  have h := (hasSum_scaledHermite_norm_sq_real hτ0 hτ1 z hr).mul_left
    (Real.pi * (1 - τ ^ 2) * prefactorUE τ z)
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith
  have hsq_ne : Real.sqrt (1 - τ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hval : Real.pi * (1 - τ ^ 2) * prefactorUE τ z *
      ((Real.sqrt (1 - 1 ^ 2 * τ ^ 2))⁻¹ *
        Real.exp ((1 / (1 + 1 * τ)) * z.re ^ 2 + (1 / (1 - 1 * τ)) * z.im ^ 2)) = 1 := by
    rw [pi_mul_one_sub_sq_mul_prefactorUE hτ0 hτ1 z]
    simp only [one_pow, one_mul]
    calc
      Real.sqrt (1 - τ ^ 2) * Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) *
          ((Real.sqrt (1 - τ ^ 2))⁻¹ *
            Real.exp (1 / (1 + τ) * z.re ^ 2 + 1 / (1 - τ) * z.im ^ 2))
          = (Real.sqrt (1 - τ ^ 2) * (Real.sqrt (1 - τ ^ 2))⁻¹) *
            (Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) *
              Real.exp (1 / (1 + τ) * z.re ^ 2 + 1 / (1 - τ) * z.im ^ 2)) := by ring
      _ = 1 := by
        rw [mul_inv_cancel₀ hsq_ne, one_mul, ← Real.exp_add]
        have hzero : -(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ)) +
            (1 / (1 + τ) * z.re ^ 2 + 1 / (1 - τ) * z.im ^ 2) = 0 := by ring
        rw [hzero, Real.exp_zero]
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  rw [snhProbMass_def]
  simp

/-- Real MGF of `snhProbMass τ z` for `r : ℝ` with `Real.exp r * τ < 1`. -/
theorem hasSum_snhProbMass_mgf {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (z : ℂ)
    {r : ℝ} (hr : Real.exp r * τ < 1) :
    HasSum (fun k : ℕ => Real.exp (r * (k : ℝ)) * snhProbMass τ z k)
      (Real.sqrt ((1 - τ ^ 2) / (1 - Real.exp (2 * r) * τ ^ 2)) *
        Real.exp (((Real.exp r / (1 + Real.exp r * τ)) - (1 + τ)⁻¹) * z.re ^ 2 +
          ((Real.exp r / (1 - Real.exp r * τ)) - (1 - τ)⁻¹) * z.im ^ 2)) := by
  have hr' : |Real.exp r| * τ < 1 := by rwa [abs_of_pos (Real.exp_pos r)]
  have h := (hasSum_scaledHermite_norm_sq_real hτ0 hτ1 z hr').mul_left
    (Real.pi * (1 - τ ^ 2) * prefactorUE τ z)
  have h1 : 0 ≤ 1 - τ ^ 2 := by nlinarith
  have hexp2 : Real.exp r ^ 2 = Real.exp (2 * r) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hval : Real.pi * (1 - τ ^ 2) * prefactorUE τ z *
      ((Real.sqrt (1 - Real.exp r ^ 2 * τ ^ 2))⁻¹ *
        Real.exp ((Real.exp r / (1 + Real.exp r * τ)) * z.re ^ 2 +
          (Real.exp r / (1 - Real.exp r * τ)) * z.im ^ 2)) =
      Real.sqrt ((1 - τ ^ 2) / (1 - Real.exp (2 * r) * τ ^ 2)) *
        Real.exp (((Real.exp r / (1 + Real.exp r * τ)) - (1 + τ)⁻¹) * z.re ^ 2 +
          ((Real.exp r / (1 - Real.exp r * τ)) - (1 - τ)⁻¹) * z.im ^ 2) := by
    rw [pi_mul_one_sub_sq_mul_prefactorUE hτ0 hτ1 z, hexp2, Real.sqrt_div h1, div_eq_mul_inv]
    calc
      Real.sqrt (1 - τ ^ 2) * Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) *
          ((Real.sqrt (1 - Real.exp (2 * r) * τ ^ 2))⁻¹ *
            Real.exp (Real.exp r / (1 + Real.exp r * τ) * z.re ^ 2 +
              Real.exp r / (1 - Real.exp r * τ) * z.im ^ 2))
          = (Real.sqrt (1 - τ ^ 2) * (Real.sqrt (1 - Real.exp (2 * r) * τ ^ 2))⁻¹) *
            (Real.exp (-(z.re ^ 2 / (1 + τ) + z.im ^ 2 / (1 - τ))) *
              Real.exp (Real.exp r / (1 + Real.exp r * τ) * z.re ^ 2 +
                Real.exp r / (1 - Real.exp r * τ) * z.im ^ 2)) := by ring
      _ = _ := by
        rw [← Real.exp_add]
        congr 2
        ring
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  rw [snhProbMass_def, mul_comm r (k : ℝ), Real.exp_nat_mul]
  ring

/-- Characteristic function of `snhProbMass τ z` for all `t : ℝ`. -/
theorem hasSum_snhProbMass_charFun {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (z : ℂ) (t : ℝ) :
    HasSum (fun k : ℕ => Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) * (snhProbMass τ z k : ℂ))
      ((((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        ((1 - Complex.exp (2 * Complex.I * (t : ℂ)) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) *
        Complex.exp
          ((Complex.exp (Complex.I * (t : ℂ)) /
              (1 + Complex.exp (Complex.I * (t : ℂ)) * (τ : ℂ)) -
            ((1 + τ : ℝ) : ℂ)⁻¹) * ((z.re ^ 2 : ℝ) : ℂ) +
           (Complex.exp (Complex.I * (t : ℂ)) /
              (1 - Complex.exp (Complex.I * (t : ℂ)) * (τ : ℂ)) -
            ((1 - τ : ℝ) : ℂ)⁻¹) * ((z.im ^ 2 : ℝ) : ℂ))) := by
  set w : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hwnorm : ‖w‖ = 1 := by
    dsimp [w]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hw : ‖w‖ * τ < 1 := by rw [hwnorm, one_mul]; exact hτ1
  have h := (hasSum_scaledHermite_norm_sq hτ0 hτ1 z hw).mul_left
    ((Real.pi * (1 - τ ^ 2) * prefactorUE τ z : ℝ) : ℂ)
  have h1 : 0 ≤ 1 - τ ^ 2 := by nlinarith
  have hw2 : w ^ 2 = Complex.exp (2 * Complex.I * (t : ℂ)) := by
    dsimp [w]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hpref : ((Real.pi * (1 - τ ^ 2) * prefactorUE τ z : ℝ) : ℂ) =
      (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (-(((1 + τ : ℝ) : ℂ)⁻¹ * ((z.re ^ 2 : ℝ) : ℂ) +
          ((1 - τ : ℝ) : ℂ)⁻¹ * ((z.im ^ 2 : ℝ) : ℂ))) := by
    rw [pi_mul_one_sub_sq_mul_prefactorUE hτ0 hτ1 z, Complex.ofReal_mul, Real.sqrt_eq_rpow]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [Complex.ofReal_cpow h1, hhalf, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hval : ((Real.pi * (1 - τ ^ 2) * prefactorUE τ z : ℝ) : ℂ) *
      ((1 - w ^ 2 * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
        Complex.exp ((w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
          (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ))) =
      (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        ((1 - Complex.exp (2 * Complex.I * (t : ℂ)) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) *
        Complex.exp
          ((w / (1 + w * (τ : ℂ)) - ((1 + τ : ℝ) : ℂ)⁻¹) * ((z.re ^ 2 : ℝ) : ℂ) +
           (w / (1 - w * (τ : ℂ)) - ((1 - τ : ℝ) : ℂ)⁻¹) * ((z.im ^ 2 : ℝ) : ℂ)) := by
    rw [hpref, hw2]
    calc
      (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (-(((1 + τ : ℝ) : ℂ)⁻¹ * ((z.re ^ 2 : ℝ) : ℂ) +
            ((1 - τ : ℝ) : ℂ)⁻¹ * ((z.im ^ 2 : ℝ) : ℂ))) *
          ((1 - Complex.exp (2 * Complex.I * (t : ℂ)) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) *
            Complex.exp ((w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
              (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ)))
          = (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
              ((1 - Complex.exp (2 * Complex.I * (t : ℂ)) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) *
              (Complex.exp (-(((1 + τ : ℝ) : ℂ)⁻¹ * ((z.re ^ 2 : ℝ) : ℂ) +
                  ((1 - τ : ℝ) : ℂ)⁻¹ * ((z.im ^ 2 : ℝ) : ℂ))) *
                Complex.exp ((w / (1 + w * (τ : ℂ))) * ((z.re ^ 2 : ℝ) : ℂ) +
                  (w / (1 - w * (τ : ℂ))) * ((z.im ^ 2 : ℝ) : ℂ))) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        ring
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  have hwk : w ^ k = Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) := by
    dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [snhProbMass_def, Complex.ofReal_mul, ← hwk]
  ring

/-- Chernoff lower-tail bound for `snhProbMass`: for `r > 0` and any `M : ℕ`,
`∑_{k < M} p_k ≤ exp(r * M) * MGF(-r)`. -/
theorem sum_range_snhProbMass_le_chernoff {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (z : ℂ)
    {r : ℝ} (hr : 0 < r) (M : ℕ) :
    ∑ k ∈ Finset.range M, snhProbMass τ z k ≤
      Real.exp (r * (M : ℝ)) *
        Real.sqrt ((1 - τ ^ 2) / (1 - Real.exp (-(2 * r)) * τ ^ 2)) *
        Real.exp (((Real.exp (-r) / (1 + Real.exp (-r) * τ)) - (1 + τ)⁻¹) * z.re ^ 2 +
          ((Real.exp (-r) / (1 - Real.exp (-r) * τ)) - (1 - τ)⁻¹) * z.im ^ 2) := by
  have hexp_lt : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrt : Real.exp (-r) * τ < 1 := by nlinarith [Real.exp_pos (-r)]
  have hmgf := hasSum_snhProbMass_mgf hτ0 hτ1 z hrt
  have h2r : 2 * (-r) = -(2 * r) := by ring
  rw [h2r] at hmgf
  have hterm_le : ∀ k ∈ Finset.range M,
      snhProbMass τ z k ≤
        Real.exp (r * (M : ℝ)) * (Real.exp (-r * (k : ℝ)) * snhProbMass τ z k) := by
    intro k hk
    have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
    have hexp_ge : 1 ≤ Real.exp (r * (M : ℝ)) * Real.exp (-r * (k : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hp : 0 ≤ snhProbMass τ z k := snhProbMass_nonneg hτ0 hτ1 z k
    calc
      snhProbMass τ z k = 1 * snhProbMass τ z k := (one_mul _).symm
      _ ≤ (Real.exp (r * (M : ℝ)) * Real.exp (-r * (k : ℝ))) * snhProbMass τ z k :=
        mul_le_mul_of_nonneg_right hexp_ge hp
      _ = Real.exp (r * (M : ℝ)) * (Real.exp (-r * (k : ℝ)) * snhProbMass τ z k) := by ring
  have hsum_le : ∑ k ∈ Finset.range M, Real.exp (-r * (k : ℝ)) * snhProbMass τ z k ≤
      Real.sqrt ((1 - τ ^ 2) / (1 - Real.exp (-(2 * r)) * τ ^ 2)) *
        Real.exp (((Real.exp (-r) / (1 + Real.exp (-r) * τ)) - (1 + τ)⁻¹) * z.re ^ 2 +
          ((Real.exp (-r) / (1 - Real.exp (-r) * τ)) - (1 - τ)⁻¹) * z.im ^ 2) :=
    sum_le_hasSum (Finset.range M)
      (fun k _ => mul_nonneg (Real.exp_pos _).le (snhProbMass_nonneg hτ0 hτ1 z k)) hmgf
  calc
    ∑ k ∈ Finset.range M, snhProbMass τ z k
        ≤ ∑ k ∈ Finset.range M,
            Real.exp (r * (M : ℝ)) * (Real.exp (-r * (k : ℝ)) * snhProbMass τ z k) :=
          Finset.sum_le_sum hterm_le
    _ = Real.exp (r * (M : ℝ)) *
          ∑ k ∈ Finset.range M, Real.exp (-r * (k : ℝ)) * snhProbMass τ z k := by
          rw [Finset.mul_sum]
    _ ≤ Real.exp (r * (M : ℝ)) *
          (Real.sqrt ((1 - τ ^ 2) / (1 - Real.exp (-(2 * r)) * τ ^ 2)) *
            Real.exp (((Real.exp (-r) / (1 + Real.exp (-r) * τ)) - (1 + τ)⁻¹) * z.re ^ 2 +
              ((Real.exp (-r) / (1 - Real.exp (-r) * τ)) - (1 - τ)⁻¹) * z.im ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ = _ := by ring

end Papers.arxiv_2405_02103
