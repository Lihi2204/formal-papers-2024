module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import PaperLib.Probability.Distributions.HermiteCovariance
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Gaussian Hermite–Fourier Moments, `L²` Parseval Duality, and Sheppard's Formula

This module supplies three analytic bridges consumed across the formalization:

1. **Gaussian Hermite–Fourier moments**: via Gaussian integration by parts
   (`TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal`), we establish
   `∫ x, (x : ℂ)^n * exp(i t x) ∂(gaussianReal 0 1) = i^n He_n(t) exp(-t^2/2)`, together with
   Lebesgue `exp(-x^2/2)` specializations, `sin`/`cos` Hermite moments, physicists' Hermite
   evaluations at `1/√2`, and `∫ (sin x / x) exp(-x^2/2) dx = π * erf(1/√2)`.
2. **`L²(ℝ)` Parseval duality**: for any `L²(ℝ)` pair `f = angularFourierL2 g` and any real
   `L¹(ℝ) ∩ L²(ℝ)` test function `h`,
   `∫ x, f x * h x = ∫ y, g y * angularFourierScaled h y`, avoiding any `g ∈ L¹` hypothesis.
3. **Sheppard's bivariate Gaussian CDF covariance identity**: via `GaussianSign`,
   `Cov(Φ(X₀), Φ(X₁)) = (2π)⁻¹ arcsin(ρ / 2)` for `(X₀, X₁) ~ bivariateStdGaussian ρ` and
   `ρ ∈ [-1, 1]`.

## Main declarations

* `integral_pow_mul_exp_I_gaussianReal`, `integral_pow_mul_exp_I_mul_gaussian`: complex Hermite
  Gaussian Fourier moment identities.
* `integral_cos_mul_pow_two_mul_gaussian`, `integral_sin_mul_pow_two_mul_add_one_gaussian`:
  real `cos`/`sin` Hermite moments against `exp (-x^2 / 2)`.
* `integral_sin_mul_pow_physicistsHermite`, `integral_cos_mul_pow_physicistsHermite`,
  `integral_sin_div_id_mul_gaussian`: closed forms for Examples 4.1 (`ex:char`, `ex:char-x`).
* `integral_mul_eq_integral_mul_angularFourierScaled`: `L²(ℝ)` Parseval duality.
* `covariance_cdf_bivariateStdGaussian`: Sheppard's arcsine covariance formula for `Φ`.

## Source correspondence (`paper.tex`)

* Section 4.1 (`\ref{tau.fint}`, Examples `\ref{ex:char}`, `\ref{ex:char-x}`, `\ref{ex:uni}`):
  all three analytic bridges above.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Real
open scoped BigOperators InnerProductSpace

namespace Polynomial

/-- The `n`-th physicists' Hermite polynomial $H_n(X) \in \mathbb{Z}[X]$, defined by $H_0 = 1$,
$H_1 = 2 X$, and $H_{n+2} = 2 X H_{n+1} - 2 (n + 1) H_n$. -/
noncomputable def physicistsHermite : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * physicistsHermite (n + 1) - 2 * ((n + 1 : ℕ) : ℤ[X]) * physicistsHermite n

/-- Base case `H₀(X) = 1`. -/
@[simp]
theorem physicistsHermite_zero : physicistsHermite 0 = 1 := rfl

/-- Linear physicists' Hermite polynomial `H₁(X) = 2 X`. -/
@[simp]
theorem physicistsHermite_one : physicistsHermite 1 = 2 * X := rfl

/-- Quadratic physicists' Hermite polynomial `H₂(X) = 4 X^2 - 2`. -/
theorem physicistsHermite_two : physicistsHermite 2 = 4 * X ^ 2 - 2 := by
  simp only [physicistsHermite]
  ring

/-- Three-term recurrence for physicists' Hermite polynomials:
`H_{n+2}(X) = 2 X H_{n+1}(X) - 2 (n + 1) H_n(X)`. -/
theorem physicistsHermite_succ (n : ℕ) :
    physicistsHermite (n + 2) =
      2 * X * physicistsHermite (n + 1) - 2 * ((n + 1 : ℕ) : ℤ[X]) * physicistsHermite n := rfl

/-- Real scaling relation between probabilists' and physicists' Hermite polynomials:
`He_n(x) = (√2)⁻¹ ^ n * H_n(x / √2)`. -/
theorem aeval_hermite_eq_physicistsHermite_real (n : ℕ) (x : ℝ) :
    aeval x (hermite n) =
      (Real.sqrt 2)⁻¹ ^ n * aeval (x / Real.sqrt 2) (physicistsHermite n) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [hermite_one, physicistsHermite_one, aeval_X, map_mul, map_ofNat, pow_one]
    field_simp [hsne]
    rw [hs2]
  | more k ih1 ih2 =>
    rw [Polynomial.hermite_add_two, physicistsHermite_succ]
    simp only [map_sub, map_mul, map_natCast, map_ofNat, aeval_X, nsmul_eq_mul]
    rw [ih1, ih2]
    have hpow1 : (Real.sqrt 2)⁻¹ ^ (k + 1) = (Real.sqrt 2)⁻¹ ^ k * (Real.sqrt 2)⁻¹ :=
      pow_succ _ k
    have hpow2 : (Real.sqrt 2)⁻¹ ^ (k + 2) = (Real.sqrt 2)⁻¹ ^ k * (2 : ℝ)⁻¹ := by
      rw [pow_succ, pow_succ, mul_assoc, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    rw [hpow1, hpow2]
    field_simp [hsne]

end Polynomial

namespace Papers.arxiv_2407_00240

/-! ### 1. Gaussian Hermite–Fourier Moment Identities -/

private lemma integrable_pow_mul_exp_I_gaussianReal (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
      (gaussianReal 0 1) := by
  have hreal : Integrable (fun x : ℝ ↦ |x| ^ n) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, norm_pow] using (TauCeti.integrable_pow_gaussianReal 0 1 n).norm
  refine hreal.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
    rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one, le_refl]

/-- Complex Gaussian Hermite–Fourier moment identity:
`∫ x, (x : ℂ)^n * exp(i t x) ∂(gaussianReal 0 1) = i^n He_n(t) exp(-t^2 / 2)`. -/
theorem integral_pow_mul_exp_I_gaussianReal (n : ℕ) (t : ℝ) :
    ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) ∂(gaussianReal 0 1) =
      Complex.I ^ n * aeval (t : ℂ) (Polynomial.hermite n) *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  let f : ℕ → ℝ → ℂ := fun k x ↦
    (x : ℂ) ^ k * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  have hderiv : ∀ k : ℕ, ∀ x : ℝ, HasDerivAt (f k)
      ((k : ℂ) * (x : ℂ) ^ (k - 1) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) +
        Complex.I * (t : ℂ) * f k x) x := fun k x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ k)
        ((k : ℂ) * (x : ℂ) ^ (k - 1) * (1 : ℂ)) x := by
      convert (hasDerivAt_pow k x).ofReal_comp using 1
      · ext y; push_cast; rfl
      · push_cast; ring
    have he : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)))
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (Complex.I * (t : ℂ) * 1)) x := by
      simpa only [id_eq, Complex.ofReal_one] using
        (((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (t : ℂ))).cexp
    convert hp.mul he using 1
    dsimp only [f]
    ring
  have hrec : ∀ k : ℕ, ∫ x : ℝ, f (k + 1) x ∂(gaussianReal 0 1) =
      (k : ℂ) * (if k = 0 then 0 else ∫ x : ℝ, f (k - 1) x ∂(gaussianReal 0 1)) +
        Complex.I * (t : ℂ) * ∫ x : ℝ, f k x ∂(gaussianReal 0 1) := fun k ↦ by
    have hd_eq : deriv (f k) = fun x : ℝ ↦
        (k : ℂ) * (x : ℂ) ^ (k - 1) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) +
          Complex.I * (t : ℂ) * f k x := funext fun x ↦ (hderiv k x).deriv
    have hxf : Integrable (fun x : ℝ ↦ (x - 0) • f k x) (gaussianReal 0 1) := by
      have h : (fun x : ℝ ↦ (x - 0) • f k x) = f (k + 1) := by
        ext x
        simp only [sub_zero, Complex.real_smul, f, pow_succ']
        ring
      rw [h]
      exact integrable_pow_mul_exp_I_gaussianReal (k + 1) t
    have h1 : Integrable (fun x : ℝ ↦
        (k : ℂ) * (x : ℂ) ^ (k - 1) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
        (gaussianReal 0 1) :=
      ((integrable_pow_mul_exp_I_gaussianReal (k - 1) t).const_mul (k : ℂ)).congr
        (.of_forall fun x ↦ (mul_assoc (k : ℂ) _ _).symm)
    have h2 : Integrable (fun x : ℝ ↦ Complex.I * (t : ℂ) * f k x) (gaussianReal 0 1) :=
      (integrable_pow_mul_exp_I_gaussianReal k t).const_mul (Complex.I * (t : ℂ))
    have hdf : Integrable (deriv (f k)) (gaussianReal 0 1) := by
      rw [hd_eq]
      exact h1.add h2
    have hibp := TauCeti.Probability.integral_sub_smul_eq_smul_integral_deriv_gaussianReal
      (E := ℂ) 0 1 (f k) (fun x ↦ (hderiv k x).differentiableAt) hxf hdf
    simp only [sub_zero, NNReal.coe_one, one_smul] at hibp
    have hlhs : (fun x : ℝ ↦ x • f k x) = f (k + 1) := by
      ext x; simp only [Complex.real_smul, f, pow_succ']; ring
    rw [hlhs, hd_eq] at hibp
    rw [hibp, integral_add h1 h2, integral_const_mul]
    congr 1
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hm := integral_const_mul ((m + 1 : ℕ) : ℂ) (f m) (μ := gaussianReal 0 1)
      rw [← hm]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [f]
      rw [mul_assoc]
  have h0 : ∫ x : ℝ, f 0 x ∂(gaussianReal 0 1) = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    have hcf : (fun x : ℝ ↦ f 0 x) = fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) := by
      ext x; simp only [f, pow_zero, one_mul]; congr 1; ring
    rw [hcf, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
  induction n using Nat.twoStepInduction with
  | zero =>
    simpa [f] using h0
  | one =>
    have h1 := hrec 0
    simp only [Nat.cast_zero, ↓reduceIte, mul_zero, zero_add] at h1
    change ∫ x : ℝ, f 1 x ∂(gaussianReal 0 1) = _
    rw [h1, h0]
    simp [pow_one]
  | more k ih1 ih2 =>
    have hk := hrec (k + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hk
    change ∫ x : ℝ, f (k + 2) x ∂(gaussianReal 0 1) = _
    rw [hk]
    have h1 : ∫ x : ℝ, f k x ∂(gaussianReal 0 1) =
        Complex.I ^ k * aeval (t : ℂ) (Polynomial.hermite k) *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) := ih1
    have h2 : ∫ x : ℝ, f (k + 1) x ∂(gaussianReal 0 1) =
        Complex.I ^ (k + 1) * aeval (t : ℂ) (Polynomial.hermite (k + 1)) *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) := ih2
    rw [h1, h2, Polynomial.hermite_add_two]
    simp only [map_sub, map_mul, map_nsmul, aeval_X]
    rw [nsmul_eq_mul]
    have hi : Complex.I ^ (k + 2) = -Complex.I ^ k := by
      rw [pow_succ, pow_succ, mul_assoc, Complex.I_mul_I]; ring
    rw [hi, pow_succ (Complex.I) k]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Lebesgue Gaussian-weight version of `integral_pow_mul_exp_I_gaussianReal`. -/
theorem integral_pow_mul_exp_I_mul_gaussian (n : ℕ) (t : ℝ) :
    ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        (Real.exp (-(x ^ 2 / 2)) : ℂ) =
      (Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ n *
        aeval (t : ℂ) (Polynomial.hermite n) * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have hg := integral_pow_mul_exp_I_gaussianReal n t
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hg
  have hscaled := congrArg ((Real.sqrt (2 * Real.pi) : ℂ) * ·) hg
  have hpi : (Real.sqrt (2 * Real.pi) : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hpull : (Real.sqrt (2 * Real.pi) : ℂ) *
      ∫ x : ℝ, gaussianPDFReal 0 1 x •
        ((x : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
      ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        (Real.exp (-(x ^ 2 / 2)) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul, TauCeti.Probability.gaussianPDFReal_zero_one, Complex.ofReal_mul,
      Complex.ofReal_inv]
    have hpic : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
    field_simp [hpic]
  rw [hpull] at hscaled
  simpa only [mul_assoc] using hscaled

private lemma integrable_pow_mul_gaussian_lebesgue (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n * (Real.exp (-(x ^ 2 / 2)) : ℂ)) volume := by
  have h := TauCeti.integrable_aeval_mul_gaussian (Polynomial.X ^ n)
  have h' : Integrable (fun x : ℝ ↦ (x ^ n : ℝ) * Real.exp (-(x ^ 2 / 2))) volume := by
    simpa only [map_pow, aeval_X] using h
  refine (Complex.ofRealCLM.integrable_comp h').congr (.of_forall fun x ↦ ?_)
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma integrable_pow_mul_exp_I_mul_gaussian (n : ℕ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
        (Real.exp (-(x ^ 2 / 2)) : ℂ)) volume := by
  refine (integrable_pow_mul_gaussian_lebesgue n).norm.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
    rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, mul_one, norm_mul]

private lemma aeval_hermite_ofReal (n : ℕ) (t : ℝ) :
    aeval (t : ℂ) (Polynomial.hermite n) = ((aeval t (Polynomial.hermite n) : ℝ) : ℂ) := by
  have hom : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  rw [aeval_def, aeval_def, ← hom]
  exact (Polynomial.hom_eval₂ (Polynomial.hermite n) (algebraMap ℤ ℝ) Complex.ofRealHom t).symm

/-- Real cosine Hermite moment identity against `exp (-x^2 / 2)` for even powers `x^(2*k)`. -/
theorem integral_cos_mul_pow_two_mul_gaussian (k : ℕ) (t : ℝ) :
    ∫ x : ℝ, Real.cos (t * x) * x ^ (2 * k) * Real.exp (-(x ^ 2 / 2)) =
      (-1 : ℝ) ^ k * Real.sqrt (2 * Real.pi) *
        aeval t (Polynomial.hermite (2 * k)) * Real.exp (-(t ^ 2 / 2)) := by
  have hc := congrArg Complex.reCLM (integral_pow_mul_exp_I_mul_gaussian (2 * k) t)
  rw [← Complex.reCLM.integral_comp_comm (integrable_pow_mul_exp_I_mul_gaussian (2 * k) t)] at hc
  simp only [Complex.reCLM_apply] at hc
  have hlhs : (fun x : ℝ ↦ ((x : ℂ) ^ (2 * k) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (Real.exp (-(x ^ 2 / 2)) : ℂ)).re) =
      fun x : ℝ ↦ Real.cos (t * x) * x ^ (2 * k) * Real.exp (-(x ^ 2 / 2)) := by
    ext x
    have heul : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) =
        (Real.cos (t * x) : ℂ) + (Real.sin (t * x) : ℂ) * Complex.I := by
      rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hpow : (x : ℂ) ^ (2 * k) = ((x ^ (2 * k) : ℝ) : ℂ) := by push_cast; rfl
    rw [heul, hpow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    ring
  rw [hlhs] at hc
  have hi : Complex.I ^ (2 * k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
    rw [pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow]
  have hae := aeval_hermite_ofReal (2 * k) t
  have hexp : Complex.exp (-((t : ℂ) ^ 2 / 2)) = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hi, hae, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hc
  rw [hc]
  ring

/-- Real sine Hermite moment identity against `exp (-x^2 / 2)` for odd powers `x^(2*k + 1)`. -/
theorem integral_sin_mul_pow_two_mul_add_one_gaussian (k : ℕ) (t : ℝ) :
    ∫ x : ℝ, Real.sin (t * x) * x ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 2)) =
      (-1 : ℝ) ^ k * Real.sqrt (2 * Real.pi) *
        aeval t (Polynomial.hermite (2 * k + 1)) * Real.exp (-(t ^ 2 / 2)) := by
  have hc := congrArg Complex.imCLM (integral_pow_mul_exp_I_mul_gaussian (2 * k + 1) t)
  rw [← Complex.imCLM.integral_comp_comm
    (integrable_pow_mul_exp_I_mul_gaussian (2 * k + 1) t)] at hc
  simp only [Complex.imCLM_apply] at hc
  have hlhs : (fun x : ℝ ↦ ((x : ℂ) ^ (2 * k + 1) *
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (Real.exp (-(x ^ 2 / 2)) : ℂ)).im) =
      fun x : ℝ ↦ Real.sin (t * x) * x ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 2)) := by
    ext x
    have heul : Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) =
        (Real.cos (t * x) : ℂ) + (Real.sin (t * x) : ℂ) * Complex.I := by
      rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hpow : (x : ℂ) ^ (2 * k + 1) = ((x ^ (2 * k + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [heul, hpow]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, sub_zero]
    ring
  rw [hlhs] at hc
  have hi : Complex.I ^ (2 * k + 1) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_pow]
  have hae := aeval_hermite_ofReal (2 * k + 1) t
  have hexp : Complex.exp (-((t : ℂ) ^ 2 / 2)) = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; rfl
  rw [hi, hae, hexp] at hc
  have hrhs : (Real.sqrt (2 * Real.pi) : ℂ) * ((((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I) *
        ((aeval t (Polynomial.hermite (2 * k + 1)) : ℝ) : ℂ) *
        ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ k * Real.sqrt (2 * Real.pi) *
        aeval t (Polynomial.hermite (2 * k + 1)) * Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [hrhs, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at hc
  exact hc

/-- Physicists' Hermite specialization for `∫ sin x * x^(2k + 1) * exp (-x^2 / 2) dx`. -/
theorem integral_sin_mul_pow_physicistsHermite (k : ℕ) :
    ∫ x : ℝ, Real.sin x * x ^ (2 * k + 1) * Real.exp (-(x ^ 2 / 2)) =
      (-1 : ℝ) ^ k * Real.sqrt Real.pi / (Real.sqrt (Real.exp 1) * (2 : ℝ) ^ k) *
        aeval (1 / Real.sqrt 2) (Polynomial.physicistsHermite (2 * k + 1)) := by
  have h := integral_sin_mul_pow_two_mul_add_one_gaussian k 1
  simp only [one_mul, one_pow] at h
  have hsq2 : (Real.sqrt 2)⁻¹ ^ (2 * k + 1) = (2 : ℝ)⁻¹ ^ k * (Real.sqrt 2)⁻¹ := by
    rw [pow_succ, inv_pow, pow_mul, Real.sq_sqrt zero_le_two, ← inv_pow]
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hexp : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Real.exp_pos 1).le,
      Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]; congr 1; ring
  rw [h, Polynomial.aeval_hermite_eq_physicistsHermite_real, hsq2, h2pi, hexp]
  field_simp [h2ne, (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne']
  simp only [one_div]
  rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

/-- Physicists' Hermite specialization for `∫ cos x * x^(2k) * exp (-x^2 / 2) dx`. -/
theorem integral_cos_mul_pow_physicistsHermite (k : ℕ) :
    ∫ x : ℝ, Real.cos x * x ^ (2 * k) * Real.exp (-(x ^ 2 / 2)) =
      (-1 : ℝ) ^ k * Real.sqrt (2 * Real.pi / Real.exp 1) / (2 : ℝ) ^ k *
        aeval (1 / Real.sqrt 2) (Polynomial.physicistsHermite (2 * k)) := by
  have h := integral_cos_mul_pow_two_mul_gaussian k 1
  simp only [one_mul, one_pow] at h
  have hsq2 : (Real.sqrt 2)⁻¹ ^ (2 * k) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [inv_pow, pow_mul, Real.sq_sqrt zero_le_two]
  have hexp : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Real.exp_pos 1).le,
      Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]; congr 1; ring
  rw [h, Polynomial.aeval_hermite_eq_physicistsHermite_real, hsq2, hexp,
    Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
  simp only [one_div]
  ring

/-- Closed form for `∫ (sin x / x) exp (-x^2 / 2) dx = π * erf(1/√2)` via Fubini on
`[0, 1] × ℝ`. -/
theorem integral_sin_div_id_mul_gaussian :
    ∫ x : ℝ, (Real.sin x / x) * Real.exp (-(x ^ 2 / 2)) =
      Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) := by
  have hae_sinc : (fun x : ℝ ↦ (Real.sin x / x) * Real.exp (-(x ^ 2 / 2))) =ᵐ[volume]
      fun x : ℝ ↦ (∫ t in (0 : ℝ)..1, Real.cos (t * x)) * Real.exp (-(x ^ 2 / 2)) := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
    filter_upwards [h0] with x hx
    have hx0 : x ≠ 0 := hx
    have hftc : ∫ t in (0 : ℝ)..1, Real.cos (t * x) = Real.sin x / x := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ Real.sin (s * x) / x) (Real.cos (t * x)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
          simpa using (hasDerivAt_id t).mul_const x
        have hsin := hlin.sin.div_const x
        convert hsin using 1
        field_simp [hx0]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos (s * x)).intervalIntegrable 0 1)]
      simp
    rw [hftc]
  rw [integral_congr_ae hae_sinc]
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.cos (p.1 * p.2) * Real.exp (-(p.2 ^ 2 / 2))
  have hF_int : Integrable F ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
    have hg : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) volume := by
      simpa using TauCeti.integrable_aeval_mul_gaussian 1
    have hprod : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (-(p.2 ^ 2 / 2)))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) :=
      (integrable_const (1 : ℝ)).mul_prod hg
    refine hprod.mono' (by fun_prop) (.of_forall fun p ↦ ?_)
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hswap := integral_prod_symm F hF_int
  have hlhs_eq : (∫ x : ℝ, (∫ t in (0 : ℝ)..1, Real.cos (t * x)) * Real.exp (-(x ^ 2 / 2))) =
      ∫ x : ℝ, ∫ t : ℝ, F (t, x) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_mul_const]
  rw [hlhs_eq, ← hswap, integral_prod F hF_int]
  have hinner : (fun t : ℝ ↦ ∫ x : ℝ, F (t, x)) =
      fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * Real.exp (-(t ^ 2 / 2)) := by
    ext t
    simpa [F] using integral_cos_mul_pow_two_mul_gaussian 0 t
  rw [integral_congr_ae (.of_forall fun t ↦ congrFun hinner t), integral_const_mul,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ Real.exp (-s ^ 2))
    (show (1 / Real.sqrt 2 : ℝ) ≠ 0 by positivity) (a := 0) (b := 1)
  have hcomp_eq : (fun t : ℝ ↦ Real.exp (-(1 / Real.sqrt 2 * t) ^ 2)) =
      fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)) := by
    ext t; congr 1; rw [mul_pow, one_div, inv_pow, Real.sq_sqrt zero_le_two]; ring
  rw [hcomp_eq, mul_zero, mul_one, smul_eq_mul, one_div, inv_inv] at hsub
  rw [hsub, TauCeti.Real.erf_def, one_div]
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [h2pi]
  field_simp [hpi_ne]
  ring_nf
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
  ring

/-! ### 2. `L²(ℝ)` Parseval Duality for `angularFourierL2` -/

/-- For any `L²(ℝ)` pair `f = angularFourierL2 g` and any test function `h ∈ L¹(ℝ) ∩ L²(ℝ)`,
`∫ x, f x * h x = ∫ y, g y * angularFourierScaled h y` (no `L¹` hypothesis on `g` or `f`). -/
theorem integral_mul_eq_integral_mul_angularFourierScaled
    {f g h : ℝ → ℂ} (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hfg : angularFourierL2 (hg₂.toLp g) = hf₂.toLp f)
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume) :
    ∫ x : ℝ, f x * h x = ∫ y : ℝ, g y * angularFourierScaled h y := by
  let hBar : ℝ → ℂ := fun x ↦ star (h x)
  have hhBar₁ : Integrable hBar volume :=
    hh₁.norm.mono' (continuous_star.comp_aestronglyMeasurable hh₁.aestronglyMeasurable)
      (.of_forall fun x ↦ by simp [hBar])
  have hhBar₂ : MemLp hBar 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_star.comp_aestronglyMeasurable hh₂.aestronglyMeasurable)).mpr ?_
    simpa [hBar] using (memLp_two_iff_integrable_sq_norm hh₂.aestronglyMeasurable).mp hh₂
  let hBarLp : Lp ℂ 2 (volume : Measure ℝ) := hhBar₂.toLp hBar
  let gLp : Lp ℂ 2 (volume : Measure ℝ) := hg₂.toLp g
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf₂.toLp f
  have hL : inner ℂ hBarLp fLp = ∫ x : ℝ, f x * h x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hhBar₂.coeFn_toLp, hf₂.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply]
    simp only [hBar, starRingEnd_apply, star_star]
  have hR_inner : inner ℂ hBarLp (angularFourierL2 gLp) =
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        inner ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm hBarLp) gLp := by
    rw [angularFourierL2_apply, inner_smul_right]
    congr 1
    calc inner ℂ hBarLp (Lp.bochnerPlancherelEquiv ℝ ℂ gLp)
        = inner ℂ (Lp.bochnerPlancherelEquiv ℝ ℂ
            ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm hBarLp))
            (Lp.bochnerPlancherelEquiv ℝ ℂ gLp) := by
          rw [(Lp.bochnerPlancherelEquiv ℝ ℂ).apply_symm_apply]
      _ = inner ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm hBarLp) gLp :=
          (Lp.bochnerPlancherelEquiv ℝ ℂ).inner_map_map _ _
  have hR : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      inner ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm hBarLp) gLp =
      ∫ y : ℝ, g y * angularFourierScaled h y := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hhBar₁.coeFn_bochnerPlancherelEquiv_symm_toLp hhBar₂, hg₂.coeFn_toLp]
      with y hy1 hy2
    have hrpow :
        (2 * Real.pi) ^ (-(Module.finrank ℝ ℝ : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
      have hexp : -(1 : ℝ) / 2 = -(1 / 2 : ℝ) := by norm_num
      rw [Module.finrank_self, Nat.cast_one, hexp, Real.rpow_neg hpi.le, Real.sqrt_eq_rpow]
    rw [hy1, hy2, RCLike.inner_apply, bochnerFourierInv_apply, hrpow, Complex.real_smul]
    simp only [map_mul, Complex.conj_ofReal]
    rw [← integral_conj]
    have hconj_integrand : (fun x : ℝ ↦
        (starRingEnd ℂ) (Complex.exp ((⟪x, y⟫_ℝ : ℂ) * Complex.I) • hBar x)) =
        fun x : ℝ ↦ h x * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) := by
      ext x
      rw [smul_eq_mul, map_mul, ← Complex.exp_conj]
      simp only [hBar, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply,
        RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1
      push_cast
      ring
    rw [hconj_integrand, angularFourierScaled_apply, Complex.ofReal_inv]
    have hsq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ = (2 * (Real.pi : ℂ))⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]
      push_cast; rfl
    calc ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          (g y * (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
            ∫ x : ℝ, h x * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))))
        = (((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)) *
            (∫ x : ℝ, h x * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) * g y := by ring
      _ = (2 * (Real.pi : ℂ))⁻¹ *
            (∫ x : ℝ, h x * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) * g y := by rw [hsq]
      _ = g y * ((2 * (Real.pi : ℂ))⁻¹ *
            ∫ x : ℝ, h x * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) := by ring
  calc ∫ x : ℝ, f x * h x = inner ℂ hBarLp fLp := hL.symm
    _ = inner ℂ hBarLp (angularFourierL2 gLp) := by rw [hfg]
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
          inner ℂ ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm hBarLp) gLp := hR_inner
    _ = ∫ y : ℝ, g y * angularFourierScaled h y := hR

/-! ### 3. Sheppard's Bivariate Gaussian CDF Covariance Formula -/

private lemma integral_cdf_gaussianReal_zero_one :
    ∫ x : ℝ, cdf (gaussianReal 0 1) x ∂(gaussianReal 0 1) = 1 / 2 := by
  have hint : Integrable (fun x : ℝ ↦ cdf (gaussianReal 0 1) x) (gaussianReal 0 1) :=
    Integrable.of_bound (monotone_cdf _).measurable.aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  have hneg : (gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsym : ∫ x : ℝ, cdf (gaussianReal 0 1) x ∂(gaussianReal 0 1) =
      ∫ x : ℝ, (1 - cdf (gaussianReal 0 1) x) ∂(gaussianReal 0 1) := by
    calc ∫ x : ℝ, cdf (gaussianReal 0 1) x ∂(gaussianReal 0 1)
        = ∫ x : ℝ, cdf (gaussianReal 0 1) x ∂((gaussianReal 0 1).map fun x : ℝ ↦ -x) := by
          rw [hneg]
      _ = ∫ x : ℝ, cdf (gaussianReal 0 1) (-x) ∂(gaussianReal 0 1) :=
          integral_map measurable_neg.aemeasurable (monotone_cdf _).measurable.aestronglyMeasurable
      _ = ∫ x : ℝ, (1 - cdf (gaussianReal 0 1) x) ∂(gaussianReal 0 1) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          exact TauCeti.Probability.cdf_gaussianReal_zero_one_neg x
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hsym
  linarith

private lemma integral_sign_sub_gaussianReal (x : ℝ) :
    ∫ z : ℝ, Real.sign (x - z) ∂(gaussianReal 0 1) = 2 * cdf (gaussianReal 0 1) x - 1 := by
  have hsing : gaussianReal (0 : ℝ) 1 {x} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  have hae : ∀ᵐ z ∂(gaussianReal 0 1), z ≠ x := ae_iff.mpr (by simpa using hsing)
  have hfun : (fun z : ℝ ↦ Real.sign (x - z)) =ᵐ[gaussianReal 0 1]
      fun z : ℝ ↦ 2 * Set.indicator (Set.Iic x) (fun _ ↦ (1 : ℝ)) z - 1 := by
    filter_upwards [hae] with z hz
    rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hpos : 0 < x - z := sub_pos.mpr hlt
      simp [Real.sign_of_pos hpos, Set.mem_Iic.mpr hlt.le]; norm_num
    · have hneg : x - z < 0 := sub_neg.mpr hgt
      simp [Real.sign_of_neg hneg, Set.notMem_Iic.mpr hgt]
  rw [integral_congr_ae hfun,
    integral_sub (((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul 2)
      (integrable_const 1),
    integral_const_mul, integral_indicator measurableSet_Iic, setIntegral_const,
    smul_eq_mul, mul_one, ← cdf_eq_real, integral_const, probReal_univ,
    smul_eq_mul, mul_one]

private lemma measurable_prod_fin4_lin (ρ σ : ℝ) :
    Measurable fun w : EuclideanSpace ℝ (Fin 4) ↦
      ((w 0, ρ * w 0 + σ * w 1), (w 2, w 3)) := by
  have hw (i : Fin 4) : Measurable (fun w : EuclideanSpace ℝ (Fin 4) ↦ w i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) i).measurable
  exact ((hw 0).prodMk (((hw 0).const_mul ρ).add ((hw 1).const_mul σ))).prodMk
    ((hw 2).prodMk (hw 3))

private lemma map_stdGaussian_fin4_eq_prod {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    let E := EuclideanSpace ℝ (Fin 4)
    let T : E → (ℝ × ℝ) × (ℝ × ℝ) :=
      fun w ↦ ((w 0, ρ * w 0 + Real.sqrt (1 - ρ ^ 2) * w 1), (w 2, w 3))
    (stdGaussian E).map T =
      (bivariateStdGaussian ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  intro E T
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩)
    rwa [sq_abs] at hpow
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : ρ ^ 2 + σ ^ 2 = 1 := by
    dsimp only [σ]; linarith [Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  apply Measure.ext_of_charFunDual
  ext L
  let a : ℝ := L ((1, 0), (0, 0))
  let b : ℝ := L ((0, 1), (0, 0))
  let c : ℝ := L ((0, 0), (1, 0))
  let d : ℝ := L ((0, 0), (0, 1))
  have hL : ∀ x₀ x₁ z₀ z₁ : ℝ,
      L ((x₀, x₁), (z₀, z₁)) = a * x₀ + b * x₁ + c * z₀ + d * z₁ := fun x₀ x₁ z₀ z₁ ↦ by
    have hdec : ((x₀, x₁), (z₀, z₁)) =
        x₀ • ((1, 0), (0, 0)) + x₁ • ((0, 1), (0, 0)) +
          z₀ • ((0, 0), (1, 0)) + z₁ • ((0, 0), (0, 1)) := by
      ext <;> simp
    rw [hdec, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul, a, b, c, d]; ring
  let v : E := WithLp.toLp 2 ![a + b * ρ, b * σ, c, d]
  have hT_meas : Measurable T := measurable_prod_fin4_lin ρ σ
  rw [charFunDual_apply, integral_map hT_meas.aemeasurable (by fun_prop)]
  have hlhs_fn : (fun w : E ↦ Complex.exp (↑(L (T w)) * Complex.I)) =
      fun w : E ↦ Complex.exp (↑(inner ℝ w v) * Complex.I) := by
    ext w
    rw [show T w = ((w 0, ρ * w 0 + σ * w 1), (w 2, w 3)) from rfl, hL]
    congr 2
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, v, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_inj]
    change a * w 0 + b * (ρ * w 0 + σ * w 1) + c * w 2 + d * w 3 =
      (a + b * ρ) * w 0 + (b * σ) * w 1 + c * w 2 + d * w 3
    ring
  rw [hlhs_fn, ← charFun_apply, charFun_stdGaussian]
  have hrhs_fn : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ Complex.exp (↑(L q) * Complex.I)) =
      fun q ↦ (Complex.exp (↑(a * q.1.1 + b * q.1.2) * Complex.I)) *
        (Complex.exp (↑(c * q.2.1) * Complex.I) * Complex.exp (↑(d * q.2.2) * Complex.I)) := by
    ext ⟨⟨x₀, x₁⟩, ⟨z₀, z₁⟩⟩
    rw [hL, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [charFunDual_apply, hrhs_fn,
    integral_prod_mul (μ := bivariateStdGaussian ρ)
      (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))
      (fun p : ℝ × ℝ ↦ Complex.exp (↑(a * p.1 + b * p.2) * Complex.I))
      (fun z : ℝ × ℝ ↦ Complex.exp (↑(c * z.1) * Complex.I) *
        Complex.exp (↑(d * z.2) * Complex.I)),
    integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun z₀ : ℝ ↦ Complex.exp (↑(c * z₀) * Complex.I))
      (fun z₁ : ℝ ↦ Complex.exp (↑(d * z₁) * Complex.I))]
  have h1 : ∫ p : ℝ × ℝ, Complex.exp (↑(a * p.1 + b * p.2) * Complex.I)
        ∂(bivariateStdGaussian ρ) =
      Complex.exp (-(((a : ℂ) ^ 2 + 2 * (ρ : ℂ) * (a : ℂ) * (b : ℂ) + (b : ℂ) ^ 2) / 2)) := by
    let L₁ : StrongDual ℝ (ℝ × ℝ) := a • ContinuousLinearMap.fst ℝ ℝ ℝ +
      b • ContinuousLinearMap.snd ℝ ℝ ℝ
    have hL₁ : ∀ p : ℝ × ℝ, L₁ p = a * p.1 + b * p.2 := fun p ↦ by
      simp [L₁, smul_eq_mul]
    have hc1 := charFunDual_bivariateStdGaussian hρ L₁
    rw [charFunDual_apply] at hc1
    simpa [hL₁, L₁] using hc1
  have h2 : ∫ z₀ : ℝ, Complex.exp (↑(c * z₀) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-((c : ℂ) ^ 2 / 2)) := by
    have hcf : (fun z₀ : ℝ ↦ Complex.exp (↑(c * z₀) * Complex.I)) =
        fun z₀ : ℝ ↦ Complex.exp ((c : ℂ) * (z₀ : ℂ) * Complex.I) := by
      ext z₀; push_cast; rfl
    rw [hcf, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
  have h3 : ∫ z₁ : ℝ, Complex.exp (↑(d * z₁) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp (-((d : ℂ) ^ 2 / 2)) := by
    have hcf : (fun z₁ : ℝ ↦ Complex.exp (↑(d * z₁) * Complex.I)) =
        fun z₁ : ℝ ↦ Complex.exp ((d : ℂ) * (z₁ : ℂ) * Complex.I) := by
      ext z₁; push_cast; rfl
    rw [hcf, ← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
  rw [h1, h2, h3, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hnorm : ‖v‖ ^ 2 = (a + b * ρ) ^ 2 + (b * σ) ^ 2 + c ^ 2 + d ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
  have hpoly : ‖v‖ ^ 2 = (a ^ 2 + 2 * ρ * a * b + b ^ 2) + c ^ 2 + d ^ 2 := by
    rw [hnorm]; linear_combination b ^ 2 * hσ2
  have hpolyC := congrArg Complex.ofReal hpoly
  push_cast at hpolyC ⊢
  linear_combination -hpolyC / 2

/-- **Sheppard's bivariate Gaussian CDF covariance formula**: for
`(X₀, X₁) ~ bivariateStdGaussian ρ` with `ρ ∈ [-1, 1]` and `Φ = cdf (gaussianReal 0 1)`,
`Cov(Φ(X₀), Φ(X₁)) = (2π)⁻¹ arcsin(ρ / 2)`. -/
theorem covariance_cdf_bivariateStdGaussian {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    cov[fun p : ℝ × ℝ ↦ cdf (gaussianReal 0 1) p.1,
        fun p : ℝ × ℝ ↦ cdf (gaussianReal 0 1) p.2; bivariateStdGaussian ρ] =
      (2 * Real.pi)⁻¹ * Real.arcsin (ρ / 2) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by
    have hpow : |ρ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg ρ) (abs_le.mpr ⟨hρ.1, hρ.2⟩)
    rwa [sq_abs] at hpow
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hσ2 : ρ ^ 2 + σ ^ 2 = 1 := by
    dsimp only [σ]; linarith [Real.sq_sqrt (sub_nonneg.mpr hρ2)]
  let E := EuclideanSpace ℝ (Fin 4)
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := by positivity
  have hs_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  let u₀ : E := WithLp.toLp 2 ![s, 0, -s, 0]
  let u₁ : E := WithLp.toLp 2 ![ρ * s, σ * s, 0, -s]
  have hu₀ : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      dsimp only [s]; linear_combination 2 * hs_sq
    nlinarith [norm_nonneg u₀]
  have hu₁ : ‖u₁‖ = 1 := by
    have hsq : ‖u₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      rw [mul_pow, mul_pow, zero_pow two_ne_zero, neg_sq]
      dsimp only [s]; rw [hs_sq]; linear_combination (1 / 2 : ℝ) * hσ2
    nlinarith [norm_nonneg u₁]
  have hinner_u : inner ℝ u₀ u₁ = ρ / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, u₀, u₁, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    dsimp only [s]; linear_combination ρ * hs_sq
  have hsign := integral_sign_inner_mul_sign_inner_stdGaussian_of_norm_eq_one hu₀ hu₁
  rw [hinner_u] at hsign
  let T : E → (ℝ × ℝ) × (ℝ × ℝ) := fun w ↦ ((w 0, ρ * w 0 + σ * w 1), (w 2, w 3))
  have hT_map : (stdGaussian E).map T =
      (bivariateStdGaussian ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    map_stdGaussian_fin4_eq_prod hρ
  have hsign_scale : ∀ c r : ℝ, 0 < c → Real.sign (c * r) = Real.sign r := fun c r hc ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hr), Real.sign_of_neg hr]
    · simp
    · rw [Real.sign_of_pos (mul_pos hc hr), Real.sign_of_pos hr]
  have hT_eq : (fun w : E ↦ Real.sign (inner ℝ u₀ w) * Real.sign (inner ℝ u₁ w)) =
      fun w : E ↦ Real.sign ((T w).1.1 - (T w).2.1) * Real.sign ((T w).1.2 - (T w).2.2) := by
    ext w
    have hi0 : inner ℝ u₀ w = s * ((T w).1.1 - (T w).2.1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, u₀, T, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    have hi1 : inner ℝ u₁ w = s * ((T w).1.2 - (T w).2.2) := by
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp only [RCLike.inner_apply, conj_trivial, u₁, T, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    rw [hi0, hi1, hsign_scale _ _ hs_pos, hsign_scale _ _ hs_pos]
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q ↦ Real.sign (q.1.1 - q.2.1) * Real.sign (q.1.2 - q.2.2)
  have hg_meas : Measurable g := by
    have hm1 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.1 - q.2.1) := by fun_prop
    have hm2 : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ q.1.2 - q.2.2) := by fun_prop
    exact (TauCeti.measurable_real_sign.comp hm1).mul (TauCeti.measurable_real_sign.comp hm2)
  have hg_int : Integrable g
      ((bivariateStdGaussian ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
    have hb : ∀ r : ℝ, |Real.sign r| ≤ 1 := fun r ↦ by
      rcases Real.sign_apply_eq r with h | h | h <;> simp [h]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [hb (q.1.1 - q.2.1), hb (q.1.2 - q.2.2),
      abs_nonneg (Real.sign (q.1.1 - q.2.1)), abs_nonneg (Real.sign (q.1.2 - q.2.2))]
  have hbridge : ∫ w : E, Real.sign (inner ℝ u₀ w) * Real.sign (inner ℝ u₁ w) ∂(stdGaussian E) =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ), g q
        ∂((bivariateStdGaussian ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
    rw [hT_eq, ← hT_map,
      integral_map (measurable_prod_fin4_lin ρ σ).aemeasurable hg_meas.aestronglyMeasurable]
  rw [hbridge, integral_prod _ hg_int] at hsign
  have hinner_fubini : ∀ p : ℝ × ℝ,
      ∫ z : ℝ × ℝ, g (p, z) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        (2 * cdf (gaussianReal 0 1) p.1 - 1) * (2 * cdf (gaussianReal 0 1) p.2 - 1) := fun p ↦ by
    dsimp only [g]
    rw [integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun z₀ ↦ Real.sign (p.1 - z₀)) (fun z₁ ↦ Real.sign (p.2 - z₁)),
      integral_sign_sub_gaussianReal p.1, integral_sign_sub_gaussianReal p.2]
  simp_rw [hinner_fubini] at hsign
  have hmean1 : ∫ p : ℝ × ℝ, cdf (gaussianReal 0 1) p.1 ∂(bivariateStdGaussian ρ) = 1 / 2 := by
    have hm := integral_map (μ := bivariateStdGaussian ρ) measurable_fst.aemeasurable
      (monotone_cdf (gaussianReal 0 1)).measurable.aestronglyMeasurable
    rw [(measurePreserving_fst_bivariateStdGaussian ρ).map_eq] at hm
    exact hm.symm.trans integral_cdf_gaussianReal_zero_one
  have hmean2 : ∫ p : ℝ × ℝ, cdf (gaussianReal 0 1) p.2 ∂(bivariateStdGaussian ρ) = 1 / 2 := by
    have hm := integral_map (μ := bivariateStdGaussian ρ) measurable_snd.aemeasurable
      (monotone_cdf (gaussianReal 0 1)).measurable.aestronglyMeasurable
    rw [(measurePreserving_snd_bivariateStdGaussian hρ).map_eq] at hm
    exact hm.symm.trans integral_cdf_gaussianReal_zero_one
  change ∫ p : ℝ × ℝ,
      (cdf (gaussianReal 0 1) p.1 -
        ∫ q : ℝ × ℝ, cdf (gaussianReal 0 1) q.1 ∂(bivariateStdGaussian ρ)) *
      (cdf (gaussianReal 0 1) p.2 -
        ∫ q : ℝ × ℝ, cdf (gaussianReal 0 1) q.2 ∂(bivariateStdGaussian ρ))
      ∂(bivariateStdGaussian ρ) = _
  rw [hmean1, hmean2]
  have hfactor : (fun p : ℝ × ℝ ↦
      (2 * cdf (gaussianReal 0 1) p.1 - 1) * (2 * cdf (gaussianReal 0 1) p.2 - 1)) =
      fun p : ℝ × ℝ ↦
        4 * ((cdf (gaussianReal 0 1) p.1 - 1 / 2) * (cdf (gaussianReal 0 1) p.2 - 1 / 2)) := by
    ext p; ring
  rw [hfactor, integral_const_mul] at hsign
  have hdiv : (2 * Real.pi)⁻¹ * Real.arcsin (ρ / 2) =
      (2 / Real.pi * Real.arcsin (ρ / 2)) / 4 := by ring
  rw [hdiv, ← hsign]
  ring

end Papers.arxiv_2407_00240
