module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_01563.Defs

import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Papers.arxiv_2402_01563.AppendixIntegration
import Papers.arxiv_2402_01563.AppendixProbability

/-!
# Diagonal AR(1) Planar Random Field for the Tjøstheim Counterexample

This module formalizes the first half of Section 6.2 ("Counterexample to Tjøstheim") of Sergiy
Shklyar, *First-order planar autoregressive model* (`arXiv:2402.01563v1`), constructing for
$|\theta| < 1$ the wide-sense stationary centered Gaussian planar random field
$$X_{i, j} = \sum_{k=0}^\infty \theta^k \epsilon_{i + k + 1, j - k}$$
driven by unit-variance planar white noise $\epsilon$, establishing the diagonal autoregressive
relation $X_{i-1, j} = \theta X_{i, j-1} + \epsilon_{i, j}$, its continuous strictly positive
spectral density
$f_X(\nu_1, \nu_2) = |e^{2\pi \mathrm{i} \nu_1} - \theta e^{2\pi \mathrm{i} \nu_2}|^{-2}$,
Gaussianity under standard normal white noise, and mutual independence of anti-diagonal slices
$\{X_{i, j} : i + j = n\}$ under standard Lean axioms.

## Main declarations

- `tjostheimSpectralDensity`, `norm_sq_exp_sub_mul_exp_eq_trig`,
  `norm_sq_exp_sub_mul_exp_pos`, `continuous_norm_sq_exp_sub_mul_exp`,
  `tjostheimSpectralDensity_pos`, `continuous_tjostheimSpectralDensity`: spectral density
  $|e^{2\pi \mathrm{i} \nu_1} - \theta e^{2\pi \mathrm{i} \nu_2}|^{-2}$ and its continuity and
  positivity for $|\theta| < 1$.
- `IsPlanarWhiteNoise.iIndepFun_of_isGaussianProcess`,
  `IsPlanarWhiteNoise.map_eq_gaussianReal_of_isGaussianProcess`,
  `exists_gaussian_planarWhiteNoise`: mutual independence, $\mathcal{N}(0, 1)$ marginals, and
  canonical probability-space realization of Gaussian planar white noise.
- `tjostheimField`, `ae_summable_tjostheimField`, `memLp_tjostheimField`,
  `toLp_tjostheimField`, `hasSum_toLp_tjostheimField`, `tjostheimField_ar_eq`: the diagonal
  moving-average field $X$, its $L^2(\Omega, P)$ series expansion, and its almost-everywhere
  autoregressive equation.
- `integral_tjostheimField`, `inner_toLp_tjostheimField`, `covariance_tjostheimField`,
  `isPlanarStationary_tjostheimField`, `planarAutocov_tjostheimField`,
  `variance_tjostheimField`, `hasPlanarSpectralDensity_tjostheimField`: moments, autocovariance,
  wide-sense stationarity, and spectral density of `tjostheimField`.
- `isGaussianProcess_tjostheimField`, `iIndepFun_antidiagonal_tjostheimField`,
  `isGaussianProcess_antidiagonal_tjostheimField`, `antidiagonal_tjostheimField_ar_eq`,
  `covariance_antidiagonal_tjostheimField`: Gaussianity of `tjostheimField`, mutual independence
  of anti-diagonals, and the centered Gaussian 1D AR(1) structure along each anti-diagonal.

## Source correspondence

- Section 6.2 (`L2156–2185`, `L2194–2196` first equality, `arXiv:2402.01563v1`):
  - `L2169–2178`: `tjostheimSpectralDensity`, `norm_sq_exp_sub_mul_exp_eq_trig`,
    `norm_sq_exp_sub_mul_exp_pos`, `continuous_norm_sq_exp_sub_mul_exp`,
    `tjostheimSpectralDensity_pos`, `continuous_tjostheimSpectralDensity`,
    `hasPlanarSpectralDensity_tjostheimField`.
  - `L2162–2167`: `IsPlanarWhiteNoise.iIndepFun_of_isGaussianProcess`,
    `IsPlanarWhiteNoise.map_eq_gaussianReal_of_isGaussianProcess`,
    `exists_gaussian_planarWhiteNoise`, `tjostheimField`, `tjostheimField_ar_eq`,
    `isPlanarStationary_tjostheimField`.
  - `L2181–2185`: `isGaussianProcess_tjostheimField`, `iIndepFun_antidiagonal_tjostheimField`,
    `isGaussianProcess_antidiagonal_tjostheimField`, `antidiagonal_tjostheimField_ar_eq`,
    `covariance_antidiagonal_tjostheimField`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal NNReal ProbabilityTheory Real RealInnerProductSpace Topology

/-! ### Spectral density of the diagonal AR(1) field -/

/-- Spectral density
$f_X(\nu_1, \nu_2) = |e^{2\pi \mathrm{i} \nu_1} - \theta e^{2\pi \mathrm{i} \nu_2}|^{-2}$
of the diagonal first-order planar autoregressive field. -/
noncomputable def tjostheimSpectralDensity (θ : ℝ) (ν : ℝ × ℝ) : ℝ :=
  (‖Complex.exp (2 * Real.pi * Complex.I * ν.1) -
    (θ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2)‖ ^ 2)⁻¹

lemma tjostheimSpectralDensity_def (θ : ℝ) :
    tjostheimSpectralDensity θ = fun ν ↦
      (‖Complex.exp (2 * Real.pi * Complex.I * ν.1) -
        (θ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2)‖ ^ 2)⁻¹ := by rfl

@[simp, grind =]
lemma tjostheimSpectralDensity_apply (θ : ℝ) (ν : ℝ × ℝ) :
    tjostheimSpectralDensity θ ν =
      (‖Complex.exp (2 * Real.pi * Complex.I * ν.1) -
        (θ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2)‖ ^ 2)⁻¹ := by rfl

/-- Trigonometric expansion $|e^{2\pi \mathrm{i} \nu_1} - \theta e^{2\pi \mathrm{i} \nu_2}|^2 =
1 + \theta^2 - 2\theta \cos(2\pi(\nu_1 - \nu_2))$. -/
theorem norm_sq_exp_sub_mul_exp_eq_trig (θ : ℝ) (ν : ℝ × ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ν.1) -
      (θ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2)‖ ^ 2 =
      1 + θ ^ 2 - 2 * θ * Real.cos (2 * Real.pi * (ν.1 - ν.2)) := by
  have hexp (t : ℝ) :
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
        (Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply, hexp ν.1, hexp ν.2,
    show 2 * Real.pi * (ν.1 - ν.2) = 2 * Real.pi * ν.1 - 2 * Real.pi * ν.2 by ring,
    Real.cos_sub]
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im]
  linear_combination Real.sin_sq_add_cos_sq (2 * Real.pi * ν.1) +
    θ ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * ν.2)

/-- For $|\theta| < 1$, the denominator
$|e^{2\pi \mathrm{i} \nu_1} - \theta e^{2\pi \mathrm{i} \nu_2}|^2$ attains only strictly positive
values. -/
theorem norm_sq_exp_sub_mul_exp_pos {θ : ℝ} (hθ : |θ| < 1) (ν : ℝ × ℝ) :
    0 < ‖Complex.exp (2 * Real.pi * Complex.I * ν.1) -
      (θ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2)‖ ^ 2 := by
  rw [norm_sq_exp_sub_mul_exp_eq_trig]
  have hcos : |θ * Real.cos (2 * Real.pi * (ν.1 - ν.2))| ≤ |θ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg θ) (Real.abs_cos_le_one _)
  have h1 : -|θ| ≤ θ * Real.cos (2 * Real.pi * (ν.1 - ν.2)) := (abs_le.mp hcos).1
  have h2 : θ * Real.cos (2 * Real.pi * (ν.1 - ν.2)) ≤ |θ| := (abs_le.mp hcos).2
  have hsq : |θ| ^ 2 = θ ^ 2 := sq_abs θ
  nlinarith [sq_pos_of_pos (sub_pos.mpr hθ)]

/-- Continuity of the denominator
$|e^{2\pi \mathrm{i} \nu_1} - \theta e^{2\pi \mathrm{i} \nu_2}|^2$ on $\mathbb{R}^2$. -/
theorem continuous_norm_sq_exp_sub_mul_exp (θ : ℝ) :
    Continuous (fun ν : ℝ × ℝ ↦
      ‖Complex.exp (2 * Real.pi * Complex.I * ν.1) -
        (θ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ν.2)‖ ^ 2) := by
  fun_prop

/-- Explicit inverse-trigonometric formula for `tjostheimSpectralDensity`. -/
theorem tjostheimSpectralDensity_eq_inv_trig (θ : ℝ) (ν : ℝ × ℝ) :
    tjostheimSpectralDensity θ ν =
      (1 + θ ^ 2 - 2 * θ * Real.cos (2 * Real.pi * (ν.1 - ν.2)))⁻¹ := by
  rw [tjostheimSpectralDensity_apply, norm_sq_exp_sub_mul_exp_eq_trig]

/-- Evenness of `tjostheimSpectralDensity` under frequency negation. -/
theorem tjostheimSpectralDensity_neg (θ : ℝ) (ν : ℝ × ℝ) :
    tjostheimSpectralDensity θ (-ν) = tjostheimSpectralDensity θ ν := by
  simp only [tjostheimSpectralDensity_eq_inv_trig, Prod.fst_neg, Prod.snd_neg]
  rw [show 2 * Real.pi * (-ν.1 - -ν.2) = -(2 * Real.pi * (ν.1 - ν.2)) by ring, Real.cos_neg]

/-- Strict positivity $f_X(\nu) > 0$ of `tjostheimSpectralDensity` when $|\theta| < 1$. -/
theorem tjostheimSpectralDensity_pos {θ : ℝ} (hθ : |θ| < 1) (ν : ℝ × ℝ) :
    0 < tjostheimSpectralDensity θ ν :=
  inv_pos.mpr (norm_sq_exp_sub_mul_exp_pos hθ ν)

/-- Continuity of `tjostheimSpectralDensity` on $\mathbb{R}^2$ when $|\theta| < 1$. -/
@[continuity, fun_prop]
theorem continuous_tjostheimSpectralDensity {θ : ℝ} (hθ : |θ| < 1) :
    Continuous (tjostheimSpectralDensity θ) := by
  rw [tjostheimSpectralDensity_def]
  exact (continuous_norm_sq_exp_sub_mul_exp θ).inv₀ fun ν ↦
    (norm_sq_exp_sub_mul_exp_pos hθ ν).ne'

/-! ### Gaussian planar white noise and mutual independence -/

/-- Any Gaussian planar white noise consists of mutually independent random variables. -/
theorem IsPlanarWhiteNoise.iIndepFun_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hgp : IsGaussianProcess η P) (hη : IsPlanarWhiteNoise η σSq P) :
    iIndepFun η P := by
  have hind : iIndepFun (fun p ω (_ : Unit) ↦ η p ω) P :=
    (hgp.comp_right Sigma.fst).iIndepFun_of_covariance_eq_zero
      (fun p _ ↦ hgp.aemeasurable p) (fun p q hpq _ _ ↦ hη.cov_eq_zero hpq)
  exact hind.comp (fun _ (f : Unit → ℝ) ↦ f ()) fun _ ↦ measurable_pi_apply ()

/-- Every site of a unit-variance Gaussian planar white noise has standard normal law
$\mathcal{N}(0, 1)$. -/
theorem IsPlanarWhiteNoise.map_eq_gaussianReal_of_isGaussianProcess {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {η : ℤ × ℤ → Ω → ℝ}
    (hgp : IsGaussianProcess η P) (hη : IsPlanarWhiteNoise η 1 P) (p : ℤ × ℤ) :
    P.map (η p) = gaussianReal 0 1 := by
  rw [(hgp.hasGaussianLaw_eval p).map_eq_gaussianReal, hη.integral_eq_zero p, hη.variance_eq p,
    Real.toNNReal_one]

private lemma cexp_two_pi_I_int_integral (n : ℤ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2), Complex.exp (2 * Real.pi * Complex.I * n * t) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn; simp; norm_num
  · have hper :
        Function.Periodic (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t)) 1 :=
      fun t ↦ by
        dsimp only
        rw [show 2 * (Real.pi : ℂ) * Complex.I * n * ((t + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * n * t + n * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hc : (2 * Real.pi * Complex.I * n : ℂ) ≠ 0 := by
      simp [hn, Real.pi_ne_zero]
    have hderiv : ∀ t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun u : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * u) /
            (2 * Real.pi * Complex.I * n))
          (Complex.exp (2 * Real.pi * Complex.I * n * t)) t := fun t _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ (2 * Real.pi * Complex.I * n : ℂ) * u)
          (2 * Real.pi * Complex.I * n) t := by
        simpa [mul_one] using ((hasDerivAt_id t).ofReal_comp).const_mul _
      exact (hl.cexp.div_const _).congr_deriv (mul_div_cancel_right₀ _ hc)
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * n * t))
        volume (-1 / 2) (1 / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hend : Complex.exp (2 * Real.pi * Complex.I * n * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * n * ((-1 / 2 : ℝ) : ℂ)) := by
      simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hper (-1 / 2)
    rw [hend, sub_self]
    simp [hn]

/-- Existence of a probability space carrying a measurable i.i.d. $\mathcal{N}(0, 1)$ Gaussian
planar white noise $\epsilon$ with constant unit spectral density. -/
theorem exists_gaussian_planarWhiteNoise :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : ℤ × ℤ → Ω → ℝ),
      (∀ p, Measurable (ε p)) ∧ IsGaussianProcess ε P ∧ iIndepFun ε P ∧
        (∀ p, P.map (ε p) = gaussianReal 0 1) ∧ IsPlanarWhiteNoise ε 1 P ∧
        HasPlanarSpectralDensity ε (fun _ ↦ 1) P := by
  have hint : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨Ω, mΩ, P, hP, ε, hmeas, hgp, hmean, hstat, hsd⟩ :=
    exists_gaussian_isPlanarStationary_hasPlanarSpectralDensity_of_even_nonneg
      (fun _ ↦ rfl) (fun _ ↦ zero_le_one) hint
  have hcov (h₁ h₂ : ℤ) : planarAutocov ε P (h₁, h₂) = if h₁ = 0 ∧ h₂ = 0 then 1 else 0 := by
    have heq := hsd.planarAutocov_eq_intervalIntegral h₁ h₂
    have hsplit :
        (∫ ν₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
          Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) * ((1 : ℝ) : ℂ)) =
          (if h₁ = 0 then (1 : ℂ) else 0) * (if h₂ = 0 then (1 : ℂ) else 0) := by
      have hinner (ν₁ : ℝ) :
          (∫ ν₂ in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) * ((1 : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * h₁ * ν₁) *
              (if h₂ = 0 then (1 : ℂ) else 0) := by
        have hc : (fun ν₂ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) *
            ((1 : ℝ) : ℂ)) = fun ν₂ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * h₁ * ν₁) *
              Complex.exp (2 * Real.pi * Complex.I * h₂ * ν₂) := by
          ext ν₂; rw [Complex.ofReal_one, mul_one, ← Complex.exp_add]; congr 1; ring
        rw [hc, intervalIntegral.integral_const_mul, cexp_two_pi_I_int_integral]
      simp_rw [hinner, intervalIntegral.integral_mul_const, cexp_two_pi_I_int_integral]
    rw [hsplit] at heq
    by_cases hh : h₁ = 0 ∧ h₂ = 0
    · rcases hh with ⟨rfl, rfl⟩; exact Complex.ofReal_injective (by simpa using heq)
    · have hzero : (if h₁ = 0 then (1 : ℂ) else 0) * (if h₂ = 0 then (1 : ℂ) else 0) = 0 := by
        by_cases h1 : h₁ = 0 <;> by_cases h2 : h₂ = 0 <;> simp_all
      rw [hzero] at heq
      simpa [hh] using Complex.ofReal_injective heq
  have hwn : IsPlanarWhiteNoise ε 1 P := by
    refine ⟨hstat.memLp, hmean, fun p ↦ ?_, fun p q hpq ↦ ?_⟩
    · rw [← hstat.planarAutocov_zero_eq_variance p, hcov 0 0]; simp
    · rw [hstat.cov_eq_planarAutocov p q, show p - q = (p.1 - q.1, p.2 - q.2) from rfl, hcov]
      have hne : ¬ (p.1 - q.1 = 0 ∧ p.2 - q.2 = 0) := fun ⟨h1, h2⟩ ↦
        hpq (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
      simp [hne]
  exact ⟨Ω, mΩ, P, hP, ε, hmeas, hgp, hwn.iIndepFun_of_isGaussianProcess hgp,
    hwn.map_eq_gaussianReal_of_isGaussianProcess hgp, hwn, hsd⟩

/-! ### Diagonal AR(1) field `tjostheimField` and its second-order properties -/

section TjostheimField

variable {Ω : Type*}

/-- The diagonal moving-average planar random field
$X_{i, j}(\omega) = \sum_{k=0}^\infty \theta^k \epsilon_{i + k + 1, j - k}(\omega)$. -/
noncomputable def tjostheimField (θ : ℝ) (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) : ℝ :=
  ∑' k : ℕ, θ ^ k * ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)) ω

lemma tjostheimField_def (θ : ℝ) (ε : ℤ × ℤ → Ω → ℝ) :
    tjostheimField θ ε = fun p ω ↦
      ∑' k : ℕ, θ ^ k * ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)) ω := by rfl

@[simp, grind =]
lemma tjostheimField_apply (θ : ℝ) (ε : ℤ × ℤ → Ω → ℝ) (p : ℤ × ℤ) (ω : Ω) :
    tjostheimField θ ε p ω =
      ∑' k : ℕ, θ ^ k * ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)) ω := by rfl

variable [MeasurableSpace Ω]

/-- Measurability of `tjostheimField` when every noise variable $\epsilon_p$ is measurable. -/
theorem measurable_tjostheimField {θ : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hε : ∀ p, Measurable (ε p)) (p : ℤ × ℤ) :
    Measurable (tjostheimField θ ε p) := by
  rw [tjostheimField_def]
  exact Measurable.tsum fun k ↦ (hε _).const_mul (θ ^ k)

variable {P : Measure Ω}

private lemma ae_summable_geom_mul_of_memLp_bdd {ξ : ℕ → Ω → ℝ}
    (hξ : ∀ k, MemLp (ξ k) 2 P) {M : ℝ} (hM : ∀ k, ‖(hξ k).toLp (ξ k)‖ ≤ M)
    {θ : ℝ} (hθ : |θ| < 1) :
    (∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ |θ ^ k * ξ k ω|)) ∧
      Summable (fun k : ℕ ↦ θ ^ k • (hξ k).toLp (ξ k)) ∧
      ∃ hS : MemLp (fun ω ↦ ∑' k : ℕ, θ ^ k * ξ k ω) 2 P,
        hS.toLp (fun ω ↦ ∑' k : ℕ, θ ^ k * ξ k ω) =
          ∑' k : ℕ, θ ^ k • (hξ k).toLp (ξ k) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hgeom : Summable (fun k : ℕ ↦ |θ| ^ k * M) :=
    (summable_geometric_of_lt_one (abs_nonneg θ) hθ).mul_right M
  let u : ℕ → Lp ℝ 2 P := fun k ↦ θ ^ k • (hξ k).toLp (ξ k)
  have hu_norm (k : ℕ) : ‖u k‖ ≤ |θ| ^ k * M := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (hM k) (pow_nonneg (abs_nonneg θ) k)
  have hu_sum_norm : Summable (fun k : ℕ ↦ ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm hgeom
  have hu_enorm : (∑' k : ℕ, ‖u k‖ₑ) ≠ ⊤ :=
    tsum_eNorm_ne_top_iff_summable_norm.mpr hu_sum_norm
  have helip : (∑' k : ℕ, eLpNorm (fun ω ↦ θ ^ k * ξ k ω) 2 P) ≠ ⊤ := by
    have heq (k : ℕ) : eLpNorm (fun ω ↦ θ ^ k * ξ k ω) 2 P = ‖u k‖ₑ := by
      have hae : ⇑(u k) =ᵐ[P] fun ω ↦ θ ^ k * ξ k ω := by
        filter_upwards [Lp.coeFn_smul (θ ^ k) ((hξ k).toLp (ξ k)),
          (hξ k).coeFn_toLp] with ω h1 h2
        simp [u, h1, h2]
      rw [Lp.eNorm_def, eLpNorm_congr_ae hae]
    simpa [heq] using hu_enorm
  have hae_abs : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ |θ ^ k * ξ k ω|) := by
    simpa [Real.norm_eq_abs] using
      summable_norm_of_tsum_eLpNorm_ne_top (p := 2) one_le_two helip
  have hae_coe : ⇑(∑' k : ℕ, u k) =ᵐ[P] fun ω ↦ ∑' k : ℕ, θ ^ k * ξ k ω := by
    have hae_term : ∀ᵐ ω ∂P, ∀ k : ℕ, u k ω = θ ^ k * ξ k ω := by
      rw [ae_all_iff]; intro k
      filter_upwards [Lp.coeFn_smul (θ ^ k) ((hξ k).toLp (ξ k)),
        (hξ k).coeFn_toLp] with ω h1 h2
      simp [u, h1, h2]
    filter_upwards [Lp.coeFn_tsum hu_enorm, hae_term] with ω h1 h2
    exact h1.trans (tsum_congr h2)
  have hS : MemLp (fun ω ↦ ∑' k : ℕ, θ ^ k * ξ k ω) 2 P :=
    (Lp.memLp (∑' k : ℕ, u k)).ae_eq hae_coe
  exact ⟨hae_abs, hu_sum_norm.of_norm, hS, Lp.ext (hS.coeFn_toLp.trans hae_coe.symm)⟩

private lemma norm_toLp_whiteNoise_one {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) (p : ℤ × ℤ) :
    ‖(hε.memLp p).toLp (ε p)‖ = 1 := by
  have hsq := hε.norm_toLp_sq p
  nlinarith [norm_nonneg ((hε.memLp p).toLp (ε p))]

/-- Almost-everywhere absolute summability of the series defining `tjostheimField`. -/
theorem ae_summable_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p : ℤ × ℤ) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ |θ ^ k * ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)) ω|) :=
  (ae_summable_geom_mul_of_memLp_bdd
    (fun k ↦ hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)))
    (fun _ ↦ (norm_toLp_whiteNoise_one hε _).le) hθ).1

/-- Square-integrability `MemLp (tjostheimField θ ε p) 2 P` for $|\theta| < 1$. -/
theorem memLp_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p : ℤ × ℤ) :
    MemLp (tjostheimField θ ε p) 2 P :=
  (ae_summable_geom_mul_of_memLp_bdd
    (fun k ↦ hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)))
    (fun _ ↦ (norm_toLp_whiteNoise_one hε _).le) hθ).2.2.1

/-- $L^2(\Omega, P)$ series representation of `tjostheimField θ ε p`. -/
theorem toLp_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p : ℤ × ℤ) :
    (memLp_tjostheimField hε hθ p).toLp (tjostheimField θ ε p) =
      ∑' k : ℕ, θ ^ k •
        (hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))).toLp
          (ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))) :=
  (ae_summable_geom_mul_of_memLp_bdd
    (fun k ↦ hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)))
    (fun _ ↦ (norm_toLp_whiteNoise_one hε _).le) hθ).2.2.2

/-- Unconditional `HasSum` in `Lp ℝ 2 P` for `tjostheimField θ ε p`. -/
theorem hasSum_toLp_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p : ℤ × ℤ) :
    HasSum
      (fun k : ℕ ↦ θ ^ k •
        (hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))).toLp
          (ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))))
      ((memLp_tjostheimField hε hθ p).toLp (tjostheimField θ ε p)) := by
  rw [toLp_tjostheimField hε hθ p]
  exact (ae_summable_geom_mul_of_memLp_bdd
    (fun k ↦ hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)))
    (fun _ ↦ (norm_toLp_whiteNoise_one hε _).le) hθ).2.1.hasSum

/-- The diagonal first-order autoregressive equation
$X_{i-1, j} = \theta X_{i, j-1} + \epsilon_{i, j}$ holds almost everywhere. -/
theorem tjostheimField_ar_eq {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (i j : ℤ) :
    ∀ᵐ ω ∂P, tjostheimField θ ε (i - 1, j) ω =
      θ * tjostheimField θ ε (i, j - 1) ω + ε (i, j) ω := by
  filter_upwards [ae_summable_tjostheimField hε hθ (i - 1, j)] with ω hω
  have hs : Summable (fun k : ℕ ↦ θ ^ k * ε (i - 1 + (k : ℤ) + 1, j - (k : ℤ)) ω) :=
    Summable.of_abs hω
  rw [tjostheimField_apply, hs.tsum_eq_zero_add]
  have h0 : θ ^ 0 * ε (i - 1 + ((0 : ℕ) : ℤ) + 1, j - ((0 : ℕ) : ℤ)) ω = ε (i, j) ω := by
    simp
  have htail : (∑' k : ℕ, θ ^ (k + 1) * ε (i - 1 + ((k + 1 : ℕ) : ℤ) + 1,
        j - ((k + 1 : ℕ) : ℤ)) ω) = θ * tjostheimField θ ε (i, j - 1) ω := by
    rw [tjostheimField_apply, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hi : i - 1 + ((k + 1 : ℕ) : ℤ) + 1 = i + (k : ℤ) + 1 := by push_cast; ring
    have hj : j - ((k + 1 : ℕ) : ℤ) = j - 1 - (k : ℤ) := by push_cast; ring
    rw [pow_succ', mul_assoc, hi, hj]
  rw [h0, htail, add_comm]

variable [IsProbabilityMeasure P]

private lemma inner_oneLp_eq_integral (f : Lp ℝ 2 P) :
    ⟪(memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)), f⟫ = ∫ ω, f ω ∂P := by
  have h1_mem : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
  change ⟪h1_mem.toLp (fun _ ↦ (1 : ℝ)), f⟫ = ∫ ω, f ω ∂P
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1_mem.coeFn_toLp] with ω hω
  rw [hω]
  simp

/-- Every site of `tjostheimField θ ε` has mean zero. -/
theorem integral_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p : ℤ × ℤ) :
    ∫ ω, tjostheimField θ ε p ω ∂P = 0 := by
  have hL := (innerSL ℝ ((memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)))).hasSum
    (hasSum_toLp_tjostheimField hε hθ p)
  simp only [innerSL_apply_apply, inner_oneLp_eq_integral] at hL
  have hterm (k : ℕ) :
      ∫ ω, (θ ^ k • (hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))).toLp
        (ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)))) ω ∂P = 0 := by
    let vk : Lp ℝ 2 P := (hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))).toLp
      (ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)))
    have hae : ⇑(θ ^ k • vk) =ᵐ[P]
        fun ω ↦ θ ^ k * ε (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ)) ω := by
      filter_upwards [Lp.coeFn_smul (θ ^ k) vk,
        (hε.memLp (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))).coeFn_toLp] with ω h1 h2
      simp [vk, h1, h2]
    rw [integral_congr_ae hae, integral_const_mul, hε.integral_eq_zero _, mul_zero]
  have hlim : ∫ ω, ((memLp_tjostheimField hε hθ p).toLp (tjostheimField θ ε p)) ω ∂P =
      ∫ ω, tjostheimField θ ε p ω ∂P :=
    integral_congr_ae (memLp_tjostheimField hε hθ p).coeFn_toLp
  simpa [hterm, hlim] using hL.tsum_eq.symm

/-- Inner product in $L^2(\Omega, P)$ between `tjostheimField` at sites $p$ and $q$. -/
theorem inner_toLp_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p q : ℤ × ℤ) :
    ⟪(memLp_tjostheimField hε hθ p).toLp (tjostheimField θ ε p),
        (memLp_tjostheimField hε hθ q).toLp (tjostheimField θ ε q)⟫ =
      if (p.1 - q.1) + (p.2 - q.2) = 0 then θ ^ (p.1 - q.1).natAbs / (1 - θ ^ 2) else 0 := by
  have hnonneg_case (r s : ℤ × ℤ) (hrs : 0 ≤ r.1 - s.1) :
      ⟪(memLp_tjostheimField hε hθ r).toLp (tjostheimField θ ε r),
          (memLp_tjostheimField hε hθ s).toLp (tjostheimField θ ε s)⟫ =
        if (r.1 - s.1) + (r.2 - s.2) = 0 then θ ^ (r.1 - s.1).natAbs / (1 - θ ^ 2) else 0 := by
    let Sr := (memLp_tjostheimField hε hθ r).toLp (tjostheimField θ ε r)
    let Ss := (memLp_tjostheimField hε hθ s).toLp (tjostheimField θ ε s)
    have houter : HasSum (fun k : ℕ ↦
        ⟪θ ^ k • (hε.memLp (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))).toLp
          (ε (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))), Ss⟫) ⟪Sr, Ss⟫ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm Ss] using
        (innerSL ℝ Ss).hasSum (hasSum_toLp_tjostheimField hε hθ r)
    rw [← houter.tsum_eq]
    by_cases hdiag : (r.1 - s.1) + (r.2 - s.2) = 0
    · simp only [hdiag, ↓reduceIte]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, r.1 - s.1 = (m : ℤ) := ⟨(r.1 - s.1).toNat, by omega⟩
      have hm_abs : (r.1 - s.1).natAbs = m := by omega
      have hterm (k : ℕ) :
          ⟪θ ^ k • (hε.memLp (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))).toLp
            (ε (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))), Ss⟫ = θ ^ m * (θ ^ 2) ^ k := by
        have hinner := (innerSL ℝ (θ ^ k • (hε.memLp (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))).toLp
          (ε (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))))).hasSum (hasSum_toLp_tjostheimField hε hθ s)
        simp only [innerSL_apply_apply] at hinner
        rw [← hinner.tsum_eq, tsum_eq_single (k + m)]
        · have hp_eq : (s.1 + ((k + m : ℕ) : ℤ) + 1, s.2 - ((k + m : ℕ) : ℤ)) =
              (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ)) := by
            ext <;> dsimp <;> omega
          rw [real_inner_smul_left, real_inner_smul_right]
          have h1 : ⟪(hε.memLp (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))).toLp
              (ε (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))),
              (hε.memLp (s.1 + ((k + m : ℕ) : ℤ) + 1, s.2 - ((k + m : ℕ) : ℤ))).toLp
                (ε (s.1 + ((k + m : ℕ) : ℤ) + 1, s.2 - ((k + m : ℕ) : ℤ)))⟫ = 1 := by
            rw [hp_eq, real_inner_self_eq_norm_sq, hε.norm_toLp_sq]
          rw [h1]; ring
        · intro l hlk
          have hne : (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ)) ≠
              (s.1 + (l : ℤ) + 1, s.2 - (l : ℤ)) := by
            intro heq
            have h1 := (Prod.mk.inj heq).1
            omega
          rw [real_inner_smul_left, real_inner_smul_right, hε.inner_toLp_eq_zero hne]
          ring
      simp_rw [hterm, hm_abs, tsum_mul_left]
      have hθ2 : θ ^ 2 < 1 := by
        have : |θ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hθ)
        linarith [sq_abs θ]
      rw [tsum_geometric_of_lt_one (sq_nonneg θ) hθ2, div_eq_mul_inv]
    · simp only [hdiag, ↓reduceIte]
      have hterm0 (k : ℕ) :
          ⟪θ ^ k • (hε.memLp (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))).toLp
            (ε (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))), Ss⟫ = 0 := by
        have hinner := (innerSL ℝ (θ ^ k • (hε.memLp (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))).toLp
          (ε (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))))).hasSum (hasSum_toLp_tjostheimField hε hθ s)
        simp only [innerSL_apply_apply] at hinner
        rw [← hinner.tsum_eq]
        have hl (l : ℕ) :
            ⟪θ ^ k • (hε.memLp (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))).toLp
              (ε (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ))),
              θ ^ l • (hε.memLp (s.1 + (l : ℤ) + 1, s.2 - (l : ℤ))).toLp
                (ε (s.1 + (l : ℤ) + 1, s.2 - (l : ℤ)))⟫ = 0 := by
          have hne : (r.1 + (k : ℤ) + 1, r.2 - (k : ℤ)) ≠
              (s.1 + (l : ℤ) + 1, s.2 - (l : ℤ)) := by
            intro heq
            rcases Prod.mk.inj heq with ⟨h1, h2⟩
            omega
          rw [real_inner_smul_left, real_inner_smul_right, hε.inner_toLp_eq_zero hne]
          ring
        simp [hl]
      simp [hterm0]
  by_cases hpq : 0 ≤ p.1 - q.1
  · exact hnonneg_case p q hpq
  · rw [real_inner_comm, hnonneg_case q p (by omega)]
    have hiff : ((q.1 - p.1) + (q.2 - p.2) = 0) ↔ ((p.1 - q.1) + (p.2 - q.2) = 0) := by omega
    have habs : (q.1 - p.1).natAbs = (p.1 - q.1).natAbs := by
      rw [show q.1 - p.1 = -(p.1 - q.1) by ring, Int.natAbs_neg]
    simp [hiff, habs]

private lemma cov_eq_inner_toLp_of_integral_zero {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    cov[X, Y; P] = ⟪hX.toLp X, hY.toLp Y⟫ := by
  rw [covariance_eq_sub hX hY, hX0, hY0, mul_zero, sub_zero, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω h1 h2
  simp [h1, h2, mul_comm]

/-- Exact covariance formula for `tjostheimField`: nonzero only along the anti-diagonals
$(p_1 - q_1) + (p_2 - q_2) = 0$, where it equals $\theta^{|p_1 - q_1|} / (1 - \theta^2)$. -/
theorem covariance_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p q : ℤ × ℤ) :
    cov[tjostheimField θ ε p, tjostheimField θ ε q; P] =
      if (p.1 - q.1) + (p.2 - q.2) = 0 then θ ^ (p.1 - q.1).natAbs / (1 - θ ^ 2) else 0 := by
  rw [cov_eq_inner_toLp_of_integral_zero (memLp_tjostheimField hε hθ p)
    (memLp_tjostheimField hε hθ q) (integral_tjostheimField hε hθ p)
    (integral_tjostheimField hε hθ q), inner_toLp_tjostheimField hε hθ p q]

/-- Wide-sense stationarity of `tjostheimField θ ε` for $|\theta| < 1$. -/
theorem isPlanarStationary_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) :
    IsPlanarStationary (tjostheimField θ ε) P := by
  refine ⟨memLp_tjostheimField hε hθ, fun p ↦ ?_, fun p h ↦ ?_⟩
  · rw [integral_tjostheimField hε hθ p, integral_tjostheimField hε hθ (0, 0)]
  · simp only [covariance_tjostheimField hε hθ]
    have h1 : p.1 - (p - h).1 = h.1 - (0, 0).1 := by dsimp; ring
    have h2 : p.2 - (p - h).2 = h.2 - (0, 0).2 := by dsimp; ring
    rw [h1, h2]

/-- Autocovariance function of `tjostheimField θ ε`. -/
theorem planarAutocov_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (h : ℤ × ℤ) :
    planarAutocov (tjostheimField θ ε) P h =
      if h.1 + h.2 = 0 then θ ^ h.1.natAbs / (1 - θ ^ 2) else 0 := by
  simpa [planarAutocov_apply] using covariance_tjostheimField hε hθ h (0, 0)

/-- Variance of `tjostheimField θ ε` at any lattice site equals $(1 - \theta^2)^{-1}$. -/
theorem variance_tjostheimField {ε : ℤ × ℤ → Ω → ℝ} (hε : IsPlanarWhiteNoise ε 1 P)
    {θ : ℝ} (hθ : |θ| < 1) (p : ℤ × ℤ) :
    Var[tjostheimField θ ε p; P] = (1 - θ ^ 2)⁻¹ := by
  rw [← (isPlanarStationary_tjostheimField hε hθ).planarAutocov_zero_eq_variance p,
    planarAutocov_tjostheimField hε hθ (0, 0)]
  simp [one_div]

/-- `tjostheimField θ ε` has spectral density `tjostheimSpectralDensity θ` for $|\theta| < 1$. -/
theorem hasPlanarSpectralDensity_tjostheimField {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) :
    HasPlanarSpectralDensity (tjostheimField θ ε) (tjostheimSpectralDensity θ) P := by
  have hf_cont := continuous_tjostheimSpectralDensity hθ
  have hf_int : IntegrableOn (tjostheimSpectralDensity θ)
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    hf_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine ⟨hf_int, fun h₁ h₂ ↦ ?_⟩
  have hint_prod : IntegrableOn
      (fun ν : ℝ × ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν.1 + h₂ * ν.2)) *
        (tjostheimSpectralDensity θ ν : ℂ))
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    (Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp hf_cont))
      |>.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod ℝ ℝ]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  let F : ℝ → ℂ := fun u ↦
    Complex.exp (2 * Real.pi * Complex.I * h₂ * u) /
      ((1 + θ ^ 2 + (-2 * θ) * Real.cos (2 * Real.pi * u) : ℝ) : ℂ)
  have hF_per : Function.Periodic F 1 := fun u ↦ by
    dsimp only [F]
    have he : Complex.exp (2 * Real.pi * Complex.I * h₂ * ((u + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * h₂ * u) := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * h₂ * ((u + 1 : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * h₂ * u + h₂ * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hc : Real.cos (2 * Real.pi * (u + 1)) = Real.cos (2 * Real.pi * u) := by
      rw [show 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    rw [he, hc]
  have hAB : |-2 * θ| < 1 + θ ^ 2 := by
    rw [abs_mul, abs_neg, abs_two]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hθ), sq_abs θ]
  have h1mθ2 : 0 < 1 - θ ^ 2 := by
    have : |θ| ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using hθ)
    linarith [sq_abs θ]
  have hsqrt : Real.sqrt ((1 + θ ^ 2) ^ 2 - (-2 * θ) ^ 2) = 1 - θ ^ 2 := by
    rw [show (1 + θ ^ 2) ^ 2 - (-2 * θ) ^ 2 = (1 - θ ^ 2) ^ 2 by ring,
      Real.sqrt_sq h1mθ2.le]
  have hF_int : ∫ u in (-1 / 2 : ℝ)..(1 / 2), F u =
      ((θ ^ h₂.natAbs / (1 - θ ^ 2) : ℝ) : ℂ) := by
    have heval := integral_exp_div_add_cos hAB h₂
    rw [hsqrt, show -(-2 * θ) / (1 + θ ^ 2 + (1 - θ ^ 2)) = θ by ring] at heval
    exact heval
  have hinner (ν₁ : ℝ) :
      (∫ ν₂ in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) *
          (tjostheimSpectralDensity θ (ν₁, ν₂) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (h₁ + h₂ : ℤ) * ν₁) *
          ((θ ^ h₂.natAbs / (1 - θ ^ 2) : ℝ) : ℂ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hpt (ν₂ : ℝ) :
        Complex.exp (2 * Real.pi * Complex.I * (h₁ * ν₁ + h₂ * ν₂)) *
          (tjostheimSpectralDensity θ (ν₁, ν₂) : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (h₁ + h₂ : ℤ) * ν₁) * F (ν₂ - ν₁) := by
      dsimp only [F]
      rw [tjostheimSpectralDensity_eq_inv_trig,
        show 2 * Real.pi * (ν₁ - ν₂) = -(2 * Real.pi * (ν₂ - ν₁)) by ring, Real.cos_neg,
        Complex.ofReal_inv, div_eq_mul_inv, ← mul_assoc, ← Complex.exp_add]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_sub_right F ν₁]
    have hshift := hF_per.intervalIntegral_add_eq (-1 / 2 - ν₁) (-1 / 2)
    rw [show (-1 / 2 - ν₁) + 1 = 1 / 2 - ν₁ by ring,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
    rw [hshift, hF_int]
  simp_rw [hinner, intervalIntegral.integral_mul_const, cexp_two_pi_I_int_integral,
    planarAutocov_tjostheimField hε hθ]
  by_cases hh : h₁ + h₂ = 0
  · have hh2 : h₂.natAbs = h₁.natAbs := by
      rw [show h₂ = -h₁ by omega, Int.natAbs_neg]
    simp [hh, hh2]
  · simp [hh]

/-! ### Gaussianity and anti-diagonal independence -/

omit [IsProbabilityMeasure P] in
private lemma variance_eq_norm_toLp_sq_of_ae_eq {w : Lp ℝ 2 P} {g : Ω → ℝ}
    (hw : ⇑w =ᵐ[P] g) (hg0 : ∫ ω, g ω ∂P = 0) :
    Var[g; P] = ‖w‖ ^ 2 := by
  have hg_mem : MemLp g 2 P := (Lp.memLp w).ae_eq hw
  rw [variance_of_integral_eq_zero hg_mem.aemeasurable hg0, ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hw] with ω hω
  simp [hω, sq]

omit [IsProbabilityMeasure P] in
private lemma coeFn_finset_sum_smul_ae {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → Lp ℝ 2 P) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, ⇑(v i) =ᵐ[P] f i) :
    ⇑(∑ i ∈ s, c i • v i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, c i * f i ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ i ∈ s, (c i • v i) ω = c i * f i ω :=
    (ae_ball_iff s.countable_toSet).mpr fun i hi ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (v i), hf i hi] with ω ha hb
      simp [ha, hb]
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦ c i • v i), h1] with ω hsum hterm
  rw [hsum]
  exact Finset.sum_congr rfl fun i hi ↦ hterm i hi

/-- When $\epsilon$ is a Gaussian unit-variance planar white noise and $|\theta| < 1$,
`tjostheimField θ ε` is a Gaussian stochastic process. -/
theorem isGaussianProcess_tjostheimField {ε : ℤ × ℤ → Ω → ℝ}
    (hgp : IsGaussianProcess ε P) (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) :
    IsGaussianProcess (tjostheimField θ ε) P where
  hasGaussianLaw I := by
    classical
    let Z : Ω → I → ℝ := fun ω p ↦ tjostheimField θ ε p.1 ω
    let ZN : ℕ → Ω → I → ℝ := fun N ω p ↦
      ∑ k ∈ Finset.range N, θ ^ k * ε (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ)) ω
    have hZ_aem : AEMeasurable Z P :=
      AEMeasurable.of_eval fun p ↦ (memLp_tjostheimField hε hθ p.1).aemeasurable
    have hZN_aem (N : ℕ) : AEMeasurable (ZN N) P :=
      AEMeasurable.of_eval fun p ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦
        (hε.memLp (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ))).aemeasurable.const_mul (θ ^ k)
    have hZN_gauss (N : ℕ) : HasGaussianLaw (ZN N) P := by
      let J : Finset (ℤ × ℤ) := I.biUnion fun p ↦
        (Finset.range N).image fun k : ℕ ↦ (p.1 + (k : ℤ) + 1, p.2 - (k : ℤ))
      let LN : (J → ℝ) →L[ℝ] (I → ℝ) :=
        ContinuousLinearMap.pi fun p : I ↦
          ∑ k ∈ (Finset.range N).attach, (θ ^ k.1) • ContinuousLinearMap.proj (R := ℝ)
            ⟨(p.1.1 + (k.1 : ℤ) + 1, p.1.2 - (k.1 : ℤ)),
              Finset.mem_biUnion.mpr ⟨p.1, p.2, Finset.mem_image_of_mem _ k.2⟩⟩
      have hcomp : ZN N = LN ∘ (fun ω ↦ J.restrict (ε · ω)) := by
        ext ω p
        simp only [ZN, LN, Function.comp_apply, ContinuousLinearMap.pi_apply,
          sum_apply, smul_apply,
          ContinuousLinearMap.proj_apply, Finset.restrict_def, smul_eq_mul]
        exact (Finset.sum_attach (Finset.range N)
          (fun k ↦ θ ^ k * ε (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ)) ω)).symm
      rw [hcomp]
      exact (hgp.hasGaussianLaw J).map LN
    change HasGaussianLaw Z P
    rw [hasGaussianLaw_iff_charFunDual_map_eq hZ_aem]
    intro L
    let c : I → ℝ := fun p ↦ L (Pi.single p 1)
    have hL_eq (v : I → ℝ) : L v = ∑ p : I, c p * v p := by
      have hv : v = ∑ p : I, v p • Pi.single p 1 := by
        ext q; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let uN (N : ℕ) : Lp ℝ 2 P := ∑ p : I, c p • ∑ k ∈ Finset.range N,
      θ ^ k • (hε.memLp (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ))).toLp
        (ε (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ)))
    let u : Lp ℝ 2 P :=
      ∑ p : I, c p • (memLp_tjostheimField hε hθ p.1).toLp (tjostheimField θ ε p.1)
    have hu_tendsto : Tendsto uN atTop (𝓝 u) :=
      tendsto_finsetSum Finset.univ fun p _ ↦
        (hasSum_toLp_tjostheimField hε hθ p.1).tendsto_sum_nat.const_smul (c p)
    have hu_ae : ⇑u =ᵐ[P] L ∘ Z := by
      refine (coeFn_finset_sum_smul_ae Finset.univ c
        (fun p ↦ (memLp_tjostheimField hε hθ p.1).toLp (tjostheimField θ ε p.1))
        (fun p ω ↦ tjostheimField θ ε p.1 ω)
        (fun p _ ↦ (memLp_tjostheimField hε hθ p.1).coeFn_toLp)).trans ?_
      exact Filter.Eventually.of_forall fun ω ↦ (hL_eq (Z ω)).symm
    have huN_ae (N : ℕ) : ⇑(uN N) =ᵐ[P] L ∘ ZN N := by
      have hinner (p : I) : ⇑(∑ k ∈ Finset.range N,
          θ ^ k • (hε.memLp (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ))).toLp
            (ε (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ)))) =ᵐ[P] fun ω ↦ ZN N ω p :=
        coeFn_finset_sum_smul_ae (Finset.range N) (fun k ↦ θ ^ k)
          (fun k ↦ (hε.memLp (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ))).toLp _)
          (fun k ω ↦ ε (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ)) ω)
          (fun k _ ↦ (hε.memLp _).coeFn_toLp)
      refine (coeFn_finset_sum_smul_ae Finset.univ c _ (fun p ω ↦ ZN N ω p)
        (fun p _ ↦ hinner p)).trans ?_
      exact Filter.Eventually.of_forall fun ω ↦ (hL_eq (ZN N ω)).symm
    have hLZ_int : ∫ ω, (L ∘ Z) ω ∂P = 0 := by
      simp only [Function.comp_apply, hL_eq]
      rw [integral_finsetSum Finset.univ fun p _ ↦
        ((memLp_tjostheimField hε hθ p.1).integrable one_le_two).const_mul (c p)]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [integral_const_mul, integral_tjostheimField hε hθ p.1, mul_zero]
    have hLZN_int (N : ℕ) : ∫ ω, (L ∘ ZN N) ω ∂P = 0 := by
      simp only [Function.comp_apply, hL_eq]
      have hp_int (p : I) : Integrable (fun ω ↦ ZN N ω p) P :=
        integrable_finsetSum (Finset.range N) fun k _ ↦
          ((hε.memLp _).integrable one_le_two).const_mul (θ ^ k)
      rw [integral_finsetSum Finset.univ fun p _ ↦ (hp_int p).const_mul (c p)]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum (Finset.range N) fun k _ ↦
        ((hε.memLp _).integrable one_le_two).const_mul (θ ^ k)]
      have h0 : ∑ k ∈ Finset.range N,
          ∫ ω, θ ^ k * ε (p.1.1 + (k : ℤ) + 1, p.1.2 - (k : ℤ)) ω ∂P = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hε.integral_eq_zero _, mul_zero]
      rw [h0, mul_zero]
    have hvar_tendsto : Tendsto (fun N ↦ Var[L ∘ ZN N; P]) atTop (𝓝 (Var[L ∘ Z; P])) := by
      simp_rw [fun N ↦ variance_eq_norm_toLp_sq_of_ae_eq (huN_ae N) (hLZN_int N),
        variance_eq_norm_toLp_sq_of_ae_eq hu_ae hLZ_int]
      exact (continuous_norm.tendsto u).comp hu_tendsto |>.pow 2
    have hcf_eq (Y : Ω → I → ℝ) (hY : AEMeasurable Y P) :
        charFunDual (P.map Y) L = ∫ ω, Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply, integral_map hY (by fun_prop)]
    have hcf_tendsto :
        Tendsto (fun N ↦ charFunDual (P.map (ZN N)) L) atTop (𝓝 (charFunDual (P.map Z) L)) := by
      simp_rw [fun N ↦ hcf_eq (ZN N) (hZN_aem N), hcf_eq Z hZ_aem]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ ((by fun_prop : Continuous fun v : I → ℝ ↦
          Complex.exp ((L v : ℂ) * Complex.I)).measurable.comp_aemeasurable
            (hZN_aem N)).aestronglyMeasurable)
        (integrable_const 1)
        (fun N ↦ Filter.Eventually.of_forall fun ω ↦
          (Complex.norm_exp_ofReal_mul_I (L (ZN N ω))).le) ?_
      filter_upwards [ae_all_iff.mpr fun p : I ↦
        ae_summable_tjostheimField hε hθ p.1] with ω hω
      have hZ_lim : Tendsto (fun N ↦ ZN N ω) atTop (𝓝 (Z ω)) :=
        tendsto_pi_nhds.mpr fun p ↦ (Summable.of_abs (hω p)).hasSum.tendsto_sum_nat
      exact ((by fun_prop : Continuous fun v : I → ℝ ↦
        Complex.exp ((L v : ℂ) * Complex.I)).tendsto (Z ω)).comp hZ_lim
    have hrhs_tendsto :
        Tendsto (fun N ↦ Complex.exp ((P[L ∘ ZN N] : ℝ) * Complex.I - Var[L ∘ ZN N; P] / 2))
          atTop (𝓝 (Complex.exp ((P[L ∘ Z] : ℝ) * Complex.I - Var[L ∘ Z; P] / 2))) := by
      simp_rw [hLZN_int, hLZ_int]
      have hsub : Tendsto (fun N : ℕ ↦ ((0 : ℝ) : ℂ) * Complex.I - (Var[L ∘ ZN N; P] : ℂ) / 2)
          atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I - (Var[L ∘ Z; P] : ℂ) / 2)) :=
        tendsto_const_nhds.sub
          ((Complex.continuous_ofReal.tendsto _).comp hvar_tendsto |>.div_const 2)
      exact (Complex.continuous_exp.tendsto _).comp hsub
    have hcfN (N : ℕ) :
        charFunDual (P.map (ZN N)) L =
          Complex.exp ((P[L ∘ ZN N] : ℝ) * Complex.I - Var[L ∘ ZN N; P] / 2) :=
      (hZN_gauss N).charFunDual_map_eq L
    exact tendsto_nhds_unique hcf_tendsto (by simpa only [hcfN] using hrhs_tendsto)

/-- When $\epsilon$ is a Gaussian unit-variance planar white noise and $|\theta| < 1$, the
anti-diagonal processes $Y_n(i) = X_{i, n - i}$ indexed by $n \in \mathbb{Z}$ are mutually
independent. -/
theorem iIndepFun_antidiagonal_tjostheimField {ε : ℤ × ℤ → Ω → ℝ}
    (hgp : IsGaussianProcess ε P) (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) :
    iIndepFun (fun (n : ℤ) ω (i : ℤ) ↦ tjostheimField θ ε (i, n - i) ω) P := by
  have hjoint : IsGaussianProcess
      (fun (p : (_ : ℤ) × ℤ) ω ↦ tjostheimField θ ε (p.2, p.1 - p.2) ω) P :=
    (isGaussianProcess_tjostheimField hgp hε hθ).comp_right fun p : (_ : ℤ) × ℤ ↦ (p.2, p.1 - p.2)
  refine hjoint.iIndepFun_of_covariance_eq_zero
    (fun n i ↦ (memLp_tjostheimField hε hθ (i, n - i)).aemeasurable)
    fun n n' hnn' i i' ↦ ?_
  rw [covariance_tjostheimField hε hθ (i, n - i) (i', n' - i')]
  have hne : (i - i') + (n - i - (n' - i')) ≠ 0 := by omega
  simp [hne]

/-- Along each fixed anti-diagonal $i + j = n$, the one-dimensional slice
$i \mapsto X_{i, n - i}$ is a Gaussian stochastic process. -/
theorem isGaussianProcess_antidiagonal_tjostheimField {ε : ℤ × ℤ → Ω → ℝ}
    (hgp : IsGaussianProcess ε P) (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1)
    (n : ℤ) :
    IsGaussianProcess (fun (i : ℤ) ω ↦ tjostheimField θ ε (i, n - i) ω) P :=
  (isGaussianProcess_tjostheimField hgp hε hθ).comp_right fun i ↦ (i, n - i)

omit [IsProbabilityMeasure P] in
/-- Along each anti-diagonal $i + j = n$, the slice $Y_n(i) = X_{i, n - i}$ satisfies the
one-dimensional AR(1) relation $Y_n(i - 1) = \theta Y_n(i) + \epsilon_{i, n - i + 1}$ almost
everywhere. -/
theorem antidiagonal_tjostheimField_ar_eq {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (n i : ℤ) :
    ∀ᵐ ω ∂P, tjostheimField θ ε (i - 1, n - (i - 1)) ω =
      θ * tjostheimField θ ε (i, n - i) ω + ε (i, n - i + 1) ω := by
  have h1 : n - (i - 1) = n - i + 1 := by ring
  have h2 : n - i + 1 - 1 = n - i := by ring
  simpa only [h1, h2] using tjostheimField_ar_eq hε hθ i (n - i + 1)

/-- Along each anti-diagonal $i + j = n$, the slice $Y_n(i) = X_{i, n - i}$ has the stationary
one-dimensional AR(1) covariance $\theta^{|i - j|} / (1 - \theta^2)$. -/
theorem covariance_antidiagonal_tjostheimField {ε : ℤ × ℤ → Ω → ℝ}
    (hε : IsPlanarWhiteNoise ε 1 P) {θ : ℝ} (hθ : |θ| < 1) (n i j : ℤ) :
    cov[tjostheimField θ ε (i, n - i), tjostheimField θ ε (j, n - j); P] =
      θ ^ (i - j).natAbs / (1 - θ ^ 2) := by
  rw [covariance_tjostheimField hε hθ (i, n - i) (j, n - j)]
  dsimp only
  have h0 : (i - j) + (n - i - (n - j)) = 0 := by ring
  rw [h0]
  simp

end TjostheimField

end Papers.arxiv_2402_01563
