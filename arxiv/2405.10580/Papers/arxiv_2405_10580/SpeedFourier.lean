module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10580.SpeedUnlimited

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Fourier Symbols, Differentiation, and `O(N)` Density Bound

This module develops the Fourier-analytic symbol identities, derivative formulas, symmetric
`L¹` majorants, and uniform `O(N)` density bound for `speedUnlimitedDensity` used to prove the
pointwise almost-everywhere limits in Theorem `\label{thm:time}` (`SpeedDensity.lean`,
`main.tex` Section 7.2 and Appendix B) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Fourier symbols `speedDenom`, `speedPhi`, `speedPhiDerivNum` for `speedUnlimitedDensity` and
   `phiXiDeriv` for the unscaled exponential limit `expLimitUnscaled`.
2. Differentiation under the Fourier integral (`fourier_mul_speedUnlimitedDensity` and
   `fourier_mul_expLimitUnscaled`).
3. Critical-parameter asymptotics (`tendsto_tau_critical`,
   `tendsto_nat_pow_div_of_log_div_tendsto`), symbol bounds, and the uniform bound
   `speedUnlimitedDensity (τ N) N (M N) t ≤ C * N` (`speedUnlimitedDensity_le_linear_eventually`).
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology FourierTransform RealInnerProductSpace

/-! ### Section 1: Fourier symbols and differentiation under the Fourier integral -/

/-- Rescaled Fourier denominator `1 + i u q⁻¹ (1 + i u / ((1 + τ) M))^N`. -/
noncomputable def speedDenom (q τ : ℝ) (N M : ℕ) (u : ℝ) : ℂ :=
  1 + Complex.I * (u : ℂ) * ((q : ℂ))⁻¹ *
    (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ N

/-- Definitional unfolding of `speedDenom`. -/
theorem speedDenom_def (q τ : ℝ) (N M : ℕ) (u : ℝ) :
    speedDenom q τ N M u = 1 + Complex.I * (u : ℂ) * ((q : ℂ))⁻¹ *
      (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ N := rfl

/-- Fourier symbol `Φ_N(u) = (1 + i u / M) / speedDenom q τ N M u` of `speedUnlimitedDensity`. -/
noncomputable def speedPhi (q τ : ℝ) (N M : ℕ) (u : ℝ) : ℂ :=
  (1 + Complex.I * (u : ℂ) / (M : ℂ)) / speedDenom q τ N M u

/-- Definitional unfolding of `speedPhi`. -/
theorem speedPhi_def (q τ : ℝ) (N M : ℕ) (u : ℝ) :
    speedPhi q τ N M u = (1 + Complex.I * (u : ℂ) / (M : ℂ)) / speedDenom q τ N M u := rfl

/-- Rescaled derivative numerator `i * (A'_N B_N - A_N B'_N)` for `𝓕(t * speedUnlimitedDensity)`. -/
noncomputable def speedPhiDerivNum (q τ : ℝ) (N M : ℕ) (u : ℝ) : ℂ :=
  -((M : ℂ))⁻¹ + ((q : ℂ))⁻¹ *
    (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ N +
    Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
      ((N : ℂ) * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ) / (q : ℂ)) *
      (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ (N - 1)

/-- Definitional unfolding of `speedPhiDerivNum`. -/
theorem speedPhiDerivNum_def (q τ : ℝ) (N M : ℕ) (u : ℝ) :
    speedPhiDerivNum q τ N M u = -((M : ℂ))⁻¹ + ((q : ℂ))⁻¹ *
      (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ N +
      Complex.I * (1 + Complex.I * (u : ℂ) / (M : ℂ)) *
        ((N : ℂ) * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ) / (q : ℂ)) *
        (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ (N - 1) := rfl

/-- Unscaled exponential limit density `U_ξ(t) = exp ξ * exp (-exp ξ * t)` on `(0, ∞)`. -/
noncomputable def expLimitUnscaled (ξ t : ℝ) : ℝ :=
  if 0 < t then Real.exp ξ * Real.exp (-(Real.exp ξ * t)) else 0

/-- Definitional unfolding of `expLimitUnscaled`. -/
theorem expLimitUnscaled_def (ξ t : ℝ) :
    expLimitUnscaled ξ t = if 0 < t then Real.exp ξ * Real.exp (-(Real.exp ξ * t)) else 0 := rfl

/-- Exact Fourier transform `exp ξ / (exp ξ + i u)^2` of `t ↦ t * expLimitUnscaled ξ t`. -/
noncomputable def phiXiDeriv (ξ u : ℝ) : ℂ :=
  (Real.exp ξ : ℂ) / ((Real.exp ξ : ℂ) + Complex.I * (u : ℂ)) ^ 2

/-- Definitional unfolding of `phiXiDeriv`. -/
theorem phiXiDeriv_def (ξ u : ℝ) :
    phiXiDeriv ξ u = (Real.exp ξ : ℂ) / ((Real.exp ξ : ℂ) + Complex.I * (u : ℂ)) ^ 2 := rfl

/-- Identity and nonvanishing of `speedDenom` on `ℝ` for `q = M * singleTrialProb τ N`. -/
theorem speedDenom_eq_and_ne_zero {τ : ℝ} (hτ : 0 < τ) (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (u : ℝ) :
    let q := (M : ℝ) * singleTrialProb τ N
    speedDenom q τ N M u = 1 + (Complex.I * (u : ℂ) / (M : ℂ)) *
      (1 + ((τ⁻¹ : ℝ) : ℂ) + Complex.I * (u : ℂ) / ((τ : ℂ) * (M : ℂ))) ^ N ∧
      speedDenom q τ N M u ≠ 0 := by
  intro q
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have h1τ0 : (1 : ℂ) + (τ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < 1 + τ).ne'
  have hfac : (1 + ((τ⁻¹ : ℝ) : ℂ) + Complex.I * (u : ℂ) / ((τ : ℂ) * (M : ℂ))) ^ N =
      ((1 + (τ : ℂ)) / (τ : ℂ)) ^ N *
        (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ N := by
    rw [← mul_pow]
    congr 1
    push_cast
    field_simp [hτ0, h1τ0, hM0]
    ring
  have hq_pow : (q : ℂ) = (M : ℂ) * ((τ : ℂ) / (1 + (τ : ℂ))) ^ N := by
    dsimp only [q]; rw [singleTrialProb_def]; push_cast; rfl
  have heq : speedDenom q τ N M u = 1 + (Complex.I * (u : ℂ) / (M : ℂ)) *
      (1 + ((τ⁻¹ : ℝ) : ℂ) + Complex.I * (u : ℂ) / ((τ : ℂ) * (M : ℂ))) ^ N := by
    rw [speedDenom, hfac, hq_pow, div_pow, div_pow, mul_inv, inv_div]
    field_simp [hM0, hτ0, h1τ0]
  refine ⟨heq, ?_⟩
  rw [heq]
  let z : ℂ := ((u / (τ * (M : ℝ)) : ℝ) : ℂ) * Complex.I
  have hz_re : z.re = 0 := by
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_self]
  have hz_half : -(1 + τ⁻¹) < z.re := by rw [hz_re]; linarith [inv_pos.mpr hτ]
  have hz_ne : z ≠ -((τ⁻¹ : ℝ) : ℂ) := fun h0 ↦ by
    have hre := congr_arg Complex.re h0
    rw [hz_re, Complex.neg_re, Complex.ofReal_re] at hre
    linarith [inv_pos.mpr hτ]
  have hnorm_s : ‖detachmentLaplace τ N z‖ < 1 :=
    (norm_detachmentLaplace_le hτ N hz_re.ge).1.trans_lt (norm_detachmentLaplace_le hτ N hz_re.ge).2
  have h1s_ne : 1 - detachmentLaplace τ N z ≠ 0 :=
    sub_ne_zero.mpr (by intro h1; rw [← h1, norm_one] at hnorm_s; exact lt_irrefl 1 hnorm_s)
  rw [detachmentLaplace_eq hτ N hz_half hz_ne] at h1s_ne
  set W : ℂ := 1 + z + ((τ⁻¹ : ℝ) : ℂ)
  have h1τz_ne : 1 + (τ : ℂ) * z ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hz_re, mul_zero, add_zero, Complex.zero_re] at hre
    norm_num at hre
  have hW_ne : W ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [W, Complex.add_re, Complex.one_re, hz_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [inv_pos.mpr hτ]
  have h1s_eq : 1 - (1 + (τ : ℂ) * z)⁻¹ * (1 - W⁻¹ ^ N) =
      (1 + (τ : ℂ) * z)⁻¹ * W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N) := by
    have hpow : W ^ N * W⁻¹ ^ N = 1 := by rw [← mul_pow, mul_inv_cancel₀ hW_ne, one_pow]
    apply mul_left_cancel₀ h1τz_ne
    calc (1 + (τ : ℂ) * z) * (1 - (1 + (τ : ℂ) * z)⁻¹ * (1 - W⁻¹ ^ N))
        = (1 + (τ : ℂ) * z) - (1 - W⁻¹ ^ N) := by
            rw [mul_sub, mul_one, mul_inv_cancel_left₀ h1τz_ne]
      _ = (W ^ N * W⁻¹ ^ N) * ((τ : ℂ) * z) + W⁻¹ ^ N := by rw [hpow, one_mul]; ring
      _ = W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N) := by ring
      _ = (1 + (τ : ℂ) * z) *
            ((1 + (τ : ℂ) * z)⁻¹ * W⁻¹ ^ N * (1 + (τ : ℂ) * z * W ^ N)) := by
            rw [mul_assoc ((1 + (τ : ℂ) * z)⁻¹), mul_inv_cancel_left₀ h1τz_ne]
  have hB0 : 1 + (τ : ℂ) * z * W ^ N ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h1s_eq; exact h1s_ne h1s_eq
  have hW_eq : W = 1 + ((τ⁻¹ : ℝ) : ℂ) + Complex.I * (u : ℂ) / ((τ : ℂ) * (M : ℂ)) := by
    dsimp only [W, z]; push_cast; field_simp [hτ0, hM0]; ring
  have hτz_eq : (τ : ℂ) * z = Complex.I * (u : ℂ) / (M : ℂ) := by
    dsimp only [z]; push_cast; field_simp [hτ0, hM0]
  rwa [← hW_eq, ← hτz_eq]

/-- Representation `𝓕 (speedUnlimitedDensity τ N M) w = speedPhi q τ N M (2 π w)`. -/
theorem fourier_speedUnlimitedDensity_eq_speedPhi {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (w : ℝ) :
    𝓕 (fun t : ℝ ↦ (speedUnlimitedDensity τ N M t : ℂ)) w =
      speedPhi ((M : ℝ) * singleTrialProb τ N) τ N M (2 * Real.pi * w) := by
  rw [fourier_speedUnlimitedDensity hτ hN hM w, speedPhi,
    (speedDenom_eq_and_ne_zero hτ N hM (2 * Real.pi * w)).1]

private lemma hasDerivAt_ofReal_complex (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) u :=
  Complex.ofRealCLM.hasDerivAt (x := u)

private lemma hasDerivAt_speedPhi {q τ : ℝ} {N M : ℕ} {u : ℝ} (hu : speedDenom q τ N M u ≠ 0) :
    HasDerivAt (speedPhi q τ N M)
      (-Complex.I * (speedPhiDerivNum q τ N M u / speedDenom q τ N M u ^ 2)) u := by
  let c : ℂ := ((1 + (τ : ℂ)) * (M : ℂ))⁻¹
  have hA : HasDerivAt (fun x : ℝ ↦ 1 + Complex.I * (x : ℂ) / (M : ℂ))
      (Complex.I / (M : ℂ)) u := by
    simpa [div_eq_mul_inv, mul_assoc] using
      (((hasDerivAt_ofReal_complex u).const_mul Complex.I).div_const (M : ℂ)).const_add 1
  have hW_fn : (fun x : ℝ ↦ 1 + Complex.I * ((x / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) =
      fun x : ℝ ↦ 1 + Complex.I * (c * (x : ℂ)) := by
    ext x; simp only [c]; push_cast; ring
  have hW : HasDerivAt (fun x : ℝ ↦ 1 + Complex.I * ((x / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ))
      (Complex.I * c) u := by
    rw [hW_fn]
    simpa using (((hasDerivAt_ofReal_complex u).const_mul c).const_mul Complex.I).const_add 1
  have hWN := hW.pow N
  have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (q : ℂ)⁻¹)
      (Complex.I * (q : ℂ)⁻¹) u := by
    simpa using (((hasDerivAt_ofReal_complex u).const_mul Complex.I).mul_const (q : ℂ)⁻¹)
  have hB : HasDerivAt (speedDenom q τ N M)
      (Complex.I * (q : ℂ)⁻¹ *
          (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ N -
        (N : ℂ) * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ) * (q : ℂ)⁻¹ *
          (1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)) ^ (N - 1)) u := by
    have hprod := (hlin.mul hWN).const_add 1
    refine hprod.congr_deriv ?_
    have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    dsimp only [c, Pi.pow_apply]
    push_cast
    ring_nf
    simp only [hI2]
    ring
  have hdiv := hA.div hB hu
  refine hdiv.congr_deriv ?_
  have hI2 : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [← mul_div_assoc']
  dsimp only [speedPhiDerivNum, speedDenom]
  push_cast
  ring_nf
  simp only [hI2, hI3]
  ring

private lemma hasDerivAt_fourier_of_mul_integrable {g : ℝ → ℝ}
    (hg : Integrable g volume) (hmg : Integrable (fun t : ℝ ↦ t * g t) volume) (w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 𝓕 (fun t : ℝ ↦ (g t : ℂ)) y)
      (-((2 * Real.pi : ℝ) : ℂ) * Complex.I *
        𝓕 (fun t : ℝ ↦ ((t * g t : ℝ) : ℂ)) w) w := by
  let F : ℝ → ℝ → ℂ := fun y t ↦ Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) • (g t : ℂ)
  let F' : ℝ → ℝ → ℂ := fun y t ↦
    -((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) • ((t * g t : ℝ) : ℂ))
  have hF_meas : ∀ y : ℝ, AEStronglyMeasurable (F y) volume := fun y ↦
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I)).aestronglyMeasurable).smul
      (Complex.ofRealCLM.integrable_comp hg).aestronglyMeasurable
  have hF_int : Integrable (F w) volume := by
    refine (hg.norm).mono' (hF_meas w) (ae_of_all _ fun t ↦ ?_)
    dsimp only [F]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hre : (↑(-2 * Real.pi * t * w) * Complex.I : ℂ).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]
  have hF'_meas : AEStronglyMeasurable (F' w) volume :=
    aestronglyMeasurable_const.mul
      (((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * t * w) * Complex.I)).aestronglyMeasurable).smul
        (Complex.ofRealCLM.integrable_comp hmg).aestronglyMeasurable)
  have hbd_int : Integrable (fun t : ℝ ↦ (2 * Real.pi) * ‖t * g t‖) volume :=
    hmg.norm.const_mul (2 * Real.pi)
  have h_bound : ∀ᵐ t ∂volume, ∀ y ∈ Set.univ, ‖F' y t‖ ≤ (2 * Real.pi) * ‖t * g t‖ :=
    ae_of_all _ fun t y _ ↦ by
      dsimp only [F']
      have hre : ((↑(-2 * Real.pi * t * y) * Complex.I : ℂ)).re = 0 := by simp
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * Real.pi), Complex.norm_I, mul_one,
        norm_smul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real]
  have h_diff : ∀ᵐ t ∂volume, ∀ y ∈ Set.univ, HasDerivAt (fun x ↦ F x t) (F' y t) y :=
    ae_of_all _ fun t y _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ (-(2 * Real.pi * t) * x : ℂ) * Complex.I)
          ((-(2 * Real.pi * t) : ℂ) * Complex.I) y := by
        simpa using (((hasDerivAt_ofReal_complex y).const_mul (-(2 * Real.pi * t) : ℂ)).mul_const
          Complex.I)
      have hexp : HasDerivAt (fun x : ℝ ↦ F x t)
          ((Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) *
            ((-(2 * Real.pi * t) : ℂ) * Complex.I)) * (g t : ℂ)) y := by
        have hc := hlin.cexp.mul_const (g t : ℂ)
        refine hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
        · dsimp only [F]; rw [smul_eq_mul]; congr 2; push_cast; ring
        · congr 4; push_cast; ring
      refine hexp.congr_deriv ?_
      dsimp only [F']; rw [smul_eq_mul]; push_cast; ring
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbd_int h_diff).2
  have h_eq1 : (fun y : ℝ ↦ ∫ t : ℝ, F y t) = fun y : ℝ ↦ 𝓕 (fun t : ℝ ↦ (g t : ℂ)) y := by
    ext y; rw [Real.fourier_real_eq_integral_exp_smul]
  have h_eq2 : ∫ t : ℝ, F' w t = -((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      𝓕 (fun t : ℝ ↦ ((t * g t : ℝ) : ℂ)) w := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  rwa [h_eq1, h_eq2] at key

/-- Exact Fourier transform `𝓕 (t ↦ t * speedUnlimitedDensity τ N M t) w`. -/
theorem fourier_mul_speedUnlimitedDensity {τ : ℝ} (hτ : 0 < τ) {N M : ℕ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (w : ℝ) :
    𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity τ N M t : ℝ) : ℂ)) w =
      speedPhiDerivNum ((M : ℝ) * singleTrialProb τ N) τ N M (2 * Real.pi * w) /
        speedDenom ((M : ℝ) * singleTrialProb τ N) τ N M (2 * Real.pi * w) ^ 2 := by
  let q := (M : ℝ) * singleTrialProb τ N
  have h_lhs := hasDerivAt_fourier_of_mul_integrable
    (integrable_speedUnlimitedDensity hτ hN M) (integrable_mul_speedUnlimitedDensity hτ hN M) w
  have h_arg : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) w := by
    simpa using (hasDerivAt_id w).const_mul (2 * Real.pi)
  have h_phi := (hasDerivAt_speedPhi
    (speedDenom_eq_and_ne_zero hτ N hM (2 * Real.pi * w)).2).scomp w h_arg
  have h_eq : (fun y : ℝ ↦ 𝓕 (fun t : ℝ ↦ (speedUnlimitedDensity τ N M t : ℂ)) y) =
      fun y : ℝ ↦ speedPhi q τ N M (2 * Real.pi * y) :=
    funext fun y ↦ fourier_speedUnlimitedDensity_eq_speedPhi hτ hN hM y
  rw [h_eq] at h_lhs
  have h_uniq := h_lhs.unique h_phi
  have h_fac : -((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 := by
    apply mul_ne_zero
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity))
    · exact Complex.I_ne_zero
  apply mul_left_cancel₀ h_fac
  calc -((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      𝓕 (fun t : ℝ ↦ ((t * speedUnlimitedDensity τ N M t : ℝ) : ℂ)) w
      = (2 * Real.pi) • (-Complex.I * (speedPhiDerivNum q τ N M (2 * Real.pi * w) /
          speedDenom q τ N M (2 * Real.pi * w) ^ 2)) := h_uniq
    _ = -((2 * Real.pi : ℝ) : ℂ) * Complex.I *
          (speedPhiDerivNum q τ N M (2 * Real.pi * w) /
            speedDenom q τ N M (2 * Real.pi * w) ^ 2) := by
          rw [Complex.real_smul]; ring

private lemma integrable_expLimitUnscaled (ξ : ℝ) :
    Integrable (expLimitUnscaled ξ) volume := by
  have hr : 0 < Real.exp ξ := Real.exp_pos ξ
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun _ : ℝ ↦ (1 : ℝ))).mp (by simpa using TauCeti.Probability.integrable_pow_expMeasure hr 0)
  have hind : expLimitUnscaled ξ = (Set.Ioi (0 : ℝ)).indicator
      (fun t : ℝ ↦ (Real.exp ξ * Real.exp (-(Real.exp ξ * t))) • (1 : ℝ)) := by
    ext t
    by_cases ht : 0 < t <;> simp [expLimitUnscaled, ht]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact h1

/-- Integrability of `t ↦ t * expLimitUnscaled ξ t` on `ℝ`. -/
theorem integrable_mul_expLimitUnscaled (ξ : ℝ) :
    Integrable (fun t : ℝ ↦ t * expLimitUnscaled ξ t) volume := by
  have hr : 0 < Real.exp ξ := Real.exp_pos ξ
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun t : ℝ ↦ t)).mp (by simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1)
  have hind : (fun t : ℝ ↦ t * expLimitUnscaled ξ t) = (Set.Ioi (0 : ℝ)).indicator
      (fun t : ℝ ↦ (Real.exp ξ * Real.exp (-(Real.exp ξ * t))) • t) := by
    ext t
    by_cases ht : 0 < t
    · simp [expLimitUnscaled, ht, smul_eq_mul, mul_comm]
    · simp [expLimitUnscaled, ht]
  rw [hind, integrable_indicator_iff measurableSet_Ioi]
  exact h1

/-- Continuity of `t ↦ t * expLimitUnscaled ξ t` on all of `ℝ`. -/
theorem continuous_mul_expLimitUnscaled (ξ : ℝ) :
    Continuous (fun t : ℝ ↦ t * expLimitUnscaled ξ t) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht | rfl | ht
  · have h_ev : (fun t : ℝ ↦ t * expLimitUnscaled ξ t) =ᶠ[𝓝 t₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with t ht'
      simp [expLimitUnscaled, ht'.not_gt]
    exact continuousAt_const.congr h_ev.symm
  · rw [ContinuousAt, show (0 : ℝ) * expLimitUnscaled ξ 0 = 0 by ring,
      tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ t : ℝ, ‖t * expLimitUnscaled ξ t - 0‖ ≤ Real.exp ξ * |t| := fun t ↦ by
      rw [sub_zero, Real.norm_eq_abs, abs_mul]
      by_cases ht : 0 < t
      · simp only [expLimitUnscaled, ht, ↓reduceIte]
        rw [abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
        have h1 : Real.exp (-(Real.exp ξ * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.exp_pos ξ).le ht.le))
        calc |t| * (Real.exp ξ * Real.exp (-(Real.exp ξ * t)))
            ≤ |t| * (Real.exp ξ * 1) := by gcongr
          _ = Real.exp ξ * |t| := by ring
      · simp only [expLimitUnscaled, ht, ↓reduceIte, mul_zero, abs_zero]; positivity
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp ξ * |t|) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.const_mul (Real.exp ξ)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim
  · have h_ev : (fun t : ℝ ↦ t * expLimitUnscaled ξ t) =ᶠ[𝓝 t₀]
        fun t ↦ t * (Real.exp ξ * Real.exp (-(Real.exp ξ * t))) := by
      filter_upwards [Ioi_mem_nhds ht] with t ht'
      simp [expLimitUnscaled, Set.mem_Ioi.mp ht']
    exact ((by fun_prop : Continuous fun t : ℝ ↦
      t * (Real.exp ξ * Real.exp (-(Real.exp ξ * t)))).continuousAt.congr h_ev.symm)

/-- Exact Fourier transform `𝓕 (t ↦ t * expLimitUnscaled ξ t) w = phiXiDeriv ξ (2 π w)`. -/
theorem fourier_mul_expLimitUnscaled (ξ w : ℝ) :
    𝓕 (fun t : ℝ ↦ ((t * expLimitUnscaled ξ t : ℝ) : ℂ)) w =
      phiXiDeriv ξ (2 * Real.pi * w) := by
  have hr : 0 < Real.exp ξ := Real.exp_pos ξ
  have hcf_eq : ∀ y : ℝ, 𝓕 (fun t : ℝ ↦ (expLimitUnscaled ξ t : ℂ)) y =
      (Real.exp ξ : ℂ) / ((Real.exp ξ : ℂ) + Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
    intro y
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hind : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) •
        (expLimitUnscaled ξ t : ℂ)) =
        (Set.Ioi (0 : ℝ)).indicator (fun t : ℝ ↦
          (Real.exp ξ * Real.exp (-(Real.exp ξ * t))) •
            Complex.exp (((-2 * Real.pi * y : ℝ) : ℂ) * (t : ℂ) * Complex.I)) := by
      ext t
      by_cases ht : 0 < t
      · simp only [expLimitUnscaled, ht, ↓reduceIte, Set.mem_Ioi, Set.indicator_of_mem,
          smul_eq_mul, Complex.real_smul]
        rw [mul_comm (Complex.exp _), show Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) =
          Complex.exp (((-2 * Real.pi * y : ℝ) : ℂ) * (t : ℂ) * Complex.I) by
            congr 1; push_cast; ring]
      · simp [expLimitUnscaled, ht]
    rw [hind, integral_indicator measurableSet_Ioi,
      ← TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr,
      ← charFun_apply_real, TauCeti.Probability.charFun_expMeasure hr]
    push_cast; ring
  have h_lhs := hasDerivAt_fourier_of_mul_integrable
    (integrable_expLimitUnscaled ξ) (integrable_mul_expLimitUnscaled ξ) w
  have h_den : HasDerivAt (fun y : ℝ ↦ (Real.exp ξ : ℂ) + Complex.I * ((2 * Real.pi * y : ℝ) : ℂ))
      (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) w := by
    have h1 := ((hasDerivAt_ofReal_complex w).const_mul (2 * Real.pi : ℂ)).const_mul Complex.I
    refine (h1.const_add (Real.exp ξ : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      |>.congr_deriv (by push_cast; ring)
    push_cast; ring
  have hne : (Real.exp ξ : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re] at hre
    linarith [Real.exp_pos ξ]
  have h_rhs : HasDerivAt (fun y : ℝ ↦
      (Real.exp ξ : ℂ) / ((Real.exp ξ : ℂ) + Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)))
      (-((2 * Real.pi : ℝ) : ℂ) * Complex.I * phiXiDeriv ξ (2 * Real.pi * w)) w := by
    have hd := (hasDerivAt_const w (Real.exp ξ : ℂ)).div h_den hne
    refine hd.congr_deriv ?_
    dsimp only [phiXiDeriv]
    push_cast; ring
  rw [funext hcf_eq] at h_lhs
  have h_uniq := h_lhs.unique h_rhs
  have h_fac : -((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity))) Complex.I_ne_zero
  exact mul_left_cancel₀ h_fac h_uniq

/-! ### Section 2: Critical-parameter limits, symbol bounds, and `O(N)` density bound -/

/-- Identity `‖1 + i a‖^2 = 1 + a^2` for real `a`. -/
theorem norm_one_add_mul_I_sq (a : ℝ) :
    ‖(1 : ℂ) + Complex.I * (a : ℂ)‖ ^ 2 = 1 + a ^ 2 := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]
  simp; ring

/-- Lower bound `1 ≤ ‖1 + i a‖` for real `a`. -/
theorem one_le_norm_one_add_mul_I (a : ℝ) :
    1 ≤ ‖(1 : ℂ) + Complex.I * (a : ℂ)‖ := by
  have hre : ((1 : ℂ) + Complex.I * (a : ℂ)).re = 1 := by simp
  calc (1 : ℝ) = |((1 : ℂ) + Complex.I * (a : ℂ)).re| := by rw [hre, abs_one]
    _ ≤ ‖(1 : ℂ) + Complex.I * (a : ℂ)‖ := Complex.abs_re_le_norm _

/-- Exponential remainder bound `‖(1 + z)^N - 1‖ ≤ exp (N * ‖z‖) - 1`. -/
theorem norm_one_add_pow_sub_one_le (z : ℂ) (N : ℕ) :
    ‖(1 + z) ^ N - 1‖ ≤ Real.exp ((N : ℝ) * ‖z‖) - 1 := by
  have hpow : ‖(1 + z) ^ N - 1‖ ≤ (1 + ‖z‖) ^ N - 1 := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hdecomp : (1 + z) ^ (n + 1) - 1 = (1 + z) * ((1 + z) ^ n - 1) + z := by ring
      rw [hdecomp]
      calc ‖(1 + z) * ((1 + z) ^ n - 1) + z‖
          ≤ ‖1 + z‖ * ‖(1 + z) ^ n - 1‖ + ‖z‖ := (norm_add_le _ _).trans
            (by rw [norm_mul])
        _ ≤ (1 + ‖z‖) * ((1 + ‖z‖) ^ n - 1) + ‖z‖ := by
            gcongr; exact (norm_add_le 1 z).trans (by rw [norm_one])
        _ = (1 + ‖z‖) ^ (n + 1) - 1 := by rw [pow_succ']; ring
  have hexp : (1 + ‖z‖) ^ N ≤ Real.exp ((N : ℝ) * ‖z‖) := by
    have h1 : 1 + ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
    calc (1 + ‖z‖) ^ N ≤ (Real.exp ‖z‖) ^ N := pow_le_pow_left₀ (by positivity) h1 N
      _ = Real.exp ((N : ℝ) * ‖z‖) := (Real.exp_nat_mul ‖z‖ N).symm
  linarith

/-- Large-frequency lower bound on `‖speedDenom q τ N M u‖`. -/
theorem speedDenom_norm_ge_of_large {q τ ξ u : ℝ} {N M : ℕ}
    (hq : 0 < q) (hq_le : q ≤ 2 * Real.exp ξ) (hu : 4 * Real.exp ξ ≤ |u|) :
    (4 * Real.exp ξ)⁻¹ * |u| *
        ‖(1 : ℂ) + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)‖ ^ N ≤
      ‖speedDenom q τ N M u‖ := by
  let W : ℂ := 1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)
  let Z : ℂ := Complex.I * (u : ℂ) * (q : ℂ)⁻¹ * W ^ N
  have hW_ge : 1 ≤ ‖W‖ := one_le_norm_one_add_mul_I _
  have hWN_ge : 1 ≤ ‖W‖ ^ N := one_le_pow₀ hW_ge
  have hZ_norm : ‖Z‖ = |u| / q * ‖W‖ ^ N := by
    dsimp only [Z]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq, norm_pow, div_eq_mul_inv]
  have hhalf_ge1 : 1 ≤ |u| / (2 * q) * ‖W‖ ^ N := by
    have h2q : 2 * q ≤ 4 * Real.exp ξ := by linarith
    have hfrac : 1 ≤ |u| / (2 * q) := (one_le_div (by positivity)).mpr (h2q.trans hu)
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ |u| / (2 * q) * ‖W‖ ^ N := mul_le_mul hfrac hWN_ge zero_le_one (by positivity)
  have hrev : ‖Z‖ - 1 ≤ ‖speedDenom q τ N M u‖ := by
    have heq : speedDenom q τ N M u = Z + 1 := by dsimp only [speedDenom, Z]; ring
    rw [heq]
    have hnorm1 : ‖Z - (Z + 1)‖ = 1 := by
      rw [show Z - (Z + 1) = (-1 : ℂ) by ring, norm_neg, norm_one]
    linarith [norm_sub_norm_le Z (Z + 1), hnorm1]
  have hq4 : (4 * Real.exp ξ)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have heq2 : |u| / q * ‖W‖ ^ N = 2 * (|u| / (2 * q) * ‖W‖ ^ N) := by ring
  calc (4 * Real.exp ξ)⁻¹ * |u| * ‖W‖ ^ N
      ≤ (2 * q)⁻¹ * |u| * ‖W‖ ^ N := by gcongr
    _ = |u| / (2 * q) * ‖W‖ ^ N := by ring
    _ ≤ |u| / q * ‖W‖ ^ N - 1 := by linarith [heq2, hhalf_ge1]
    _ = ‖Z‖ - 1 := by rw [hZ_norm]
    _ ≤ ‖speedDenom q τ N M u‖ := hrev

/-- Deviation of `speedDenom q τ N M u` from `1 + i u / q`. -/
theorem speedDenom_norm_sub_limit_le {q τ : ℝ} (hq : 0 < q) (h1τ : 0 < 1 + τ)
    {N M : ℕ} (hM : 1 ≤ M) (u : ℝ) :
    ‖speedDenom q τ N M u - (1 + Complex.I * (u : ℂ) / (q : ℂ))‖ ≤
      (|u| / q) * (Real.exp ((N : ℝ) * |u| / ((1 + τ) * (M : ℝ))) - 1) := by
  let W : ℂ := 1 + Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)
  have hdiff : speedDenom q τ N M u - (1 + Complex.I * (u : ℂ) / (q : ℂ)) =
      (Complex.I * (u : ℂ) * (q : ℂ)⁻¹) * (W ^ N - 1) := by
    dsimp only [speedDenom, W]; ring
  rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
    ← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_norm : ‖Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)‖ =
      |u| / ((1 + τ) * (M : ℝ)) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos h1τ (Nat.cast_pos.mpr hM))]
  calc ‖W ^ N - 1‖
      ≤ Real.exp ((N : ℝ) * ‖Complex.I * ((u / ((1 + τ) * (M : ℝ)) : ℝ) : ℂ)‖) - 1 :=
          norm_one_add_pow_sub_one_le _ N
    _ = Real.exp ((N : ℝ) * |u| / ((1 + τ) * (M : ℝ))) - 1 := by rw [h_norm, mul_div_assoc']

/-- Small-frequency lower bound `1 / 2 ≤ ‖speedDenom q τ N M u‖`. -/
theorem speedDenom_norm_ge_of_small {q τ : ℝ} {N M : ℕ} (u : ℝ)
    (hrem : ‖speedDenom q τ N M u - (1 + Complex.I * (u : ℂ) / (q : ℂ))‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖speedDenom q τ N M u‖ := by
  have hL : 1 ≤ ‖(1 : ℂ) + Complex.I * (u : ℂ) / (q : ℂ)‖ := by
    have heq : (1 : ℂ) + Complex.I * (u : ℂ) / (q : ℂ) = 1 + Complex.I * ((u / q : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]; exact one_le_norm_one_add_mul_I (u / q)
  have htri := norm_sub_norm_le (1 + Complex.I * (u : ℂ) / (q : ℂ)) (speedDenom q τ N M u)
  rw [norm_sub_rev] at htri
  linarith

/-- Integrability and value of a constant cutoff on `[-K, K]`. -/
theorem integrable_if_abs_le_const (K C : ℝ) :
    Integrable (fun u : ℝ ↦ if |u| ≤ K then C else 0) volume ∧
      ∫ u : ℝ, (if |u| ≤ K then C else 0) = 2 * max K 0 * C := by
  have hset : (fun u : ℝ ↦ if |u| ≤ K then C else 0) =
      (Set.Icc (-K) K).indicator (fun _ ↦ C) := by
    ext u
    simp only [Set.indicator_apply, Set.mem_Icc, abs_le]
  have hint : Integrable (fun u : ℝ ↦ if |u| ≤ K then C else 0) volume := by
    rw [hset, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine ⟨hint, ?_⟩
  rw [hset, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc]
  by_cases hK : 0 ≤ K
  · rw [max_eq_left hK, max_eq_left (by linarith : 0 ≤ K - (-K))]; ring
  · have hK' : K < 0 := not_le.mp hK
    rw [max_eq_right hK'.le, max_eq_right (by linarith : K - (-K) ≤ 0)]; ring

private lemma integrable_comp_abs_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0) volume) :
    Integrable (fun u : ℝ ↦ g |u|) volume := by
  have hpos : Integrable ((Set.Ioi (0 : ℝ)).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg
  have hneg : Integrable (fun u : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g (-u)) volume :=
    hpos.comp_neg
  refine (hpos.add hneg).congr ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have h1 : u ∉ Set.Ioi (0 : ℝ) := not_lt.mpr hlt.le
    have h2 : -u ∈ Set.Ioi (0 : ℝ) := neg_pos.mpr hlt
    simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, abs_of_neg hlt]
  · have h1 : u ∈ Set.Ioi (0 : ℝ) := hgt
    have h2 : -u ∉ Set.Ioi (0 : ℝ) := not_lt.mpr (neg_nonpos.mpr hgt.le)
    simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, abs_of_pos hgt]

/-- Integrability and exact integral `2 * K⁻¹` of `|u|⁻¹^2` on `{K < |u|}`. -/
theorem integrable_if_abs_gt_rpow {K : ℝ} (hK : 0 < K) :
    Integrable (fun u : ℝ ↦ if K < |u| then |u| ^ (-2 : ℝ) else 0) volume ∧
      ∫ u : ℝ, (if K < |u| then |u| ^ (-2 : ℝ) else 0) = 2 * K⁻¹ := by
  let g : ℝ → ℝ := fun x ↦ if K < x then x ^ (-2 : ℝ) else 0
  have h_ind : ∀ x ∈ Set.Ioi (0 : ℝ),
      g x = (Set.Ioi K).indicator (fun x : ℝ ↦ x ^ (-2 : ℝ)) x := fun x _ ↦ by
    simp only [g, Set.indicator_apply, Set.mem_Ioi]
  have hg_ioi : IntegrableOn g (Set.Ioi 0) volume :=
    (((integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hK)).integrableOn).congr_fun
      (fun x hx ↦ (h_ind x hx).symm) measurableSet_Ioi
  have heval : ∫ x in Set.Ioi (0 : ℝ), g x = K⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_ind,
      setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hK.le,
      integral_Ioi_rpow_of_lt (by norm_num) hK]
    norm_num [Real.rpow_neg_one]
  refine ⟨integrable_comp_abs_of_integrableOn hg_ioi, ?_⟩
  change ∫ u : ℝ, g |u| = 2 * K⁻¹
  rw [integral_comp_abs, heval]

/-- Integrability and exact integral `2 * log (M / K)` of `|u|⁻¹` on `{K < |u| ≤ M}`. -/
theorem integrable_if_abs_Ioc_inv {K M : ℝ} (hK : 0 < K) (hKM : K ≤ M) :
    Integrable (fun u : ℝ ↦ if K < |u| ∧ |u| ≤ M then |u|⁻¹ else 0) volume ∧
      ∫ u : ℝ, (if K < |u| ∧ |u| ≤ M then |u|⁻¹ else 0) = 2 * Real.log (M / K) := by
  let g : ℝ → ℝ := fun x ↦ if K < x ∧ x ≤ M then x⁻¹ else 0
  have h_ind : ∀ x ∈ Set.Ioi (0 : ℝ),
      g x = (Set.Ioc K M).indicator (fun x : ℝ ↦ x⁻¹) x := fun x _ ↦ by
    simp only [g, Set.indicator_apply, Set.mem_Ioc]
  have hg_ioi : IntegrableOn g (Set.Ioi 0) volume := by
    have h_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume K M :=
      intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ ↦ x) (fun x hx ↦ by
        rw [Set.uIcc_of_le hKM] at hx; linarith [hx.1]) continuousOn_id
    exact (((integrable_indicator_iff measurableSet_Ioc).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hKM).mp h_inv)).integrableOn).congr_fun
      (fun x hx ↦ (h_ind x hx).symm) measurableSet_Ioi
  have heval : ∫ x in Set.Ioi (0 : ℝ), g x = Real.log (M / K) := by
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc K M = Set.Ioc K M :=
      Set.inter_eq_right.mpr fun x hx ↦ hK.trans hx.1
    rw [setIntegral_congr_fun measurableSet_Ioi h_ind,
      setIntegral_indicator measurableSet_Ioc, hinter,
      ← intervalIntegral.integral_of_le hKM, integral_inv_of_pos hK (hK.trans_le hKM)]
  refine ⟨integrable_comp_abs_of_integrableOn hg_ioi, ?_⟩
  change ∫ u : ℝ, g |u| = 2 * Real.log (M / K)
  rw [integral_comp_abs, heval]

/-- Integrability and exact integral `a * π` of the scaled Lorentzian `(1 + (u / a)^2)⁻¹`. -/
theorem integrable_lorentzian_scaled {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ (1 + (u / a) ^ 2)⁻¹) volume ∧
      ∫ u : ℝ, (1 + (u / a) ^ 2)⁻¹ = a * Real.pi := by
  refine ⟨integrable_inv_one_add_sq.comp_div ha.ne', ?_⟩
  rw [MeasureTheory.Measure.integral_comp_div (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos ha]

/-- Exponential growth `log M / N → b > 0` forces `N ^ k / M → 0` for every `k : ℕ`. -/
theorem tendsto_nat_pow_div_of_log_div_tendsto {M : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ k / (M N : ℝ)) atTop (𝓝 0) := by
  let c : ℝ := b / (2 * ((k + 1 : ℕ) : ℝ))
  have hc_pos : 0 < c := by positivity
  have hbd : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ k / (M N : ℝ) ≤ (c ^ (k + 1))⁻¹ / (N : ℝ) := by
    filter_upwards [hlog.eventually (Ioi_mem_nhds (half_lt_self hb)), eventually_gt_atTop 0]
      with N hlogN hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmul : (b / 2) * (N : ℝ) < Real.log (M N : ℝ) := (lt_div_iff₀ hNpos).mp hlogN
    have hMpos : (0 : ℝ) < (M N : ℝ) := by
      by_contra! hle
      have h0 : M N = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      simp [h0] at hmul; linarith [mul_pos (half_pos hb) hNpos]
    have hexp_lt : Real.exp ((b / 2) * (N : ℝ)) < (M N : ℝ) := by
      calc Real.exp ((b / 2) * (N : ℝ)) < Real.exp (Real.log (M N : ℝ)) := Real.exp_lt_exp.mpr hmul
        _ = (M N : ℝ) := Real.exp_log hMpos
    have hpow : (c * (N : ℝ)) ^ (k + 1) ≤ Real.exp ((b / 2) * (N : ℝ)) := by
      have h1 : c * (N : ℝ) ≤ Real.exp (c * (N : ℝ)) := by
        linarith [Real.add_one_le_exp (c * (N : ℝ))]
      calc (c * (N : ℝ)) ^ (k + 1) ≤ (Real.exp (c * (N : ℝ))) ^ (k + 1) :=
            pow_le_pow_left₀ (by positivity) h1 (k + 1)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (c * (N : ℝ))) := (Real.exp_nat_mul _ (k + 1)).symm
        _ = Real.exp ((b / 2) * (N : ℝ)) := by congr 1; dsimp only [c]; field_simp
    have hdiv : (N : ℝ) ^ k / (M N : ℝ) ≤ (N : ℝ) ^ k / (c * (N : ℝ)) ^ (k + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (lt_of_le_of_lt hpow hexp_lt).le
    refine hdiv.trans_eq ?_
    rw [mul_pow, pow_succ (N : ℝ) k]
    field_simp [hc_pos.ne', hNpos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ ?_ hbd
  · have hlim := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (c ^ (k + 1))⁻¹
    rw [mul_zero] at hlim
    simpa [div_eq_mul_inv] using hlim
  · filter_upwards with N; positivity

/-- Limits of `τ_N`, `(1 - p(τ_N))^{M_N}`, and `M_N * p(τ_N)` in the critical exponential
regime. -/
theorem tendsto_tau_critical {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    Tendsto τ atTop (𝓝 (Real.exp b - 1)⁻¹) ∧
      Tendsto (fun N ↦ (1 - singleTrialProb (τ N) N) ^ M N) atTop (𝓝 (Real.exp (-Real.exp ξ))) ∧
      Tendsto (fun N ↦ (M N : ℝ) * singleTrialProb (τ N) N) atTop (𝓝 (Real.exp ξ)) := by
  intro τ
  have hτc := tendsto_criticalTime_exp hM hb hlog
  have hτc_inf_pos : 0 < (Real.exp b - 1)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  have hτ_lim : Tendsto τ atTop (𝓝 (Real.exp b - 1)⁻¹) := by
    have hinvN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hfac : Tendsto (fun N : ℕ ↦ 1 + ξ * (1 + criticalTime (M N) N) / N) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ ↦ ξ * (1 + criticalTime (M N) N) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds.add hτc).const_mul ξ).mul hinvN
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add h0
    simpa [τ] using hτc.mul hfac
  have hpM_lim : Tendsto (fun N ↦ multiTrialProb (τ N) N (M N)) atTop
      (𝓝 (1 - Real.exp (-Real.exp ξ))) := by
    refine (tendsto_multiTrialProb_critical hM ξ).congr fun N ↦ ?_
    dsimp only [τ]; congr 1; ring
  have hpow_lim : Tendsto (fun N ↦ (1 - singleTrialProb (τ N) N) ^ M N) atTop
      (𝓝 (Real.exp (-Real.exp ξ))) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hpM_lim
    rw [sub_sub_cancel] at h
    refine h.congr fun N ↦ ?_
    rw [multiTrialProb_def]; ring
  have hq_lim : Tendsto (fun N ↦ (M N : ℝ) * singleTrialProb (τ N) N) atTop (𝓝 (Real.exp ξ)) := by
    have hτ_pos : ∀ᶠ N in atTop, 0 < τ N := hτ_lim.eventually (Ioi_mem_nhds hτc_inf_pos)
    have hlog_pow : Tendsto (fun N ↦ Real.log ((1 - singleTrialProb (τ N) N) ^ M N)) atTop
        (𝓝 (-Real.exp ξ)) := by
      have hc := (Real.continuousAt_log (Real.exp_pos (-Real.exp ξ)).ne').tendsto.comp hpow_lim
      simpa only [Function.comp_def, Real.log_exp] using hc
    have hp_0 : Tendsto (fun N ↦ singleTrialProb (τ N) N) atTop (𝓝 0) := by
      have hratio : Tendsto (fun N ↦ τ N / (1 + τ N)) atTop
          (𝓝 ((Real.exp b - 1)⁻¹ / (1 + (Real.exp b - 1)⁻¹))) :=
        hτ_lim.div (tendsto_const_nhds.add hτ_lim) (by linarith)
      have hlt : (Real.exp b - 1)⁻¹ / (1 + (Real.exp b - 1)⁻¹) < 1 := by
        have h1 : 0 < 1 + (Real.exp b - 1)⁻¹ := by linarith
        rw [div_lt_one h1]; linarith
      set r := (1 + (Real.exp b - 1)⁻¹ / (1 + (Real.exp b - 1)⁻¹)) / 2
      have hlt' : (Real.exp b - 1)⁻¹ / (1 + (Real.exp b - 1)⁻¹) < r := by dsimp only [r]; linarith
      have hr_lt : r < 1 := by dsimp only [r]; linarith
      have hr_nn : 0 ≤ r := by
        have : 0 ≤ (Real.exp b - 1)⁻¹ / (1 + (Real.exp b - 1)⁻¹) :=
          div_nonneg hτc_inf_pos.le (by linarith)
        dsimp only [r]; linarith
      have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
      refine squeeze_zero' ?_ ?_ hpow0
      · filter_upwards [hτ_pos] with N hτN
        exact (singleTrialProb_pos hτN N).le
      · filter_upwards [hτ_pos, hratio.eventually (Iio_mem_nhds hlt')] with N hτN hltN
        rw [singleTrialProb_def]
        exact pow_le_pow_left₀ (div_nonneg hτN.le (by linarith)) hltN.le N
    have hlog_deriv : Tendsto (fun x : ℝ ↦ Real.log (1 - x) / (-x)) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub 1
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (x := 1 - 0) (by norm_num)).comp 0 h1
      have hslope : Tendsto (fun x : ℝ ↦ -(x⁻¹ • (Real.log (1 - (0 + x)) - Real.log (1 - 0))))
          (𝓝[≠] 0) (𝓝 1) := by
        simpa using hd.tendsto_slope_zero.neg
      refine hslope.congr fun x ↦ ?_
      simp only [sub_zero, Real.log_one, zero_add, smul_eq_mul]; ring
    have hratio : Tendsto (fun N ↦ Real.log (1 - singleTrialProb (τ N) N) /
        (-singleTrialProb (τ N) N)) atTop (𝓝 1) := by
      refine hlog_deriv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hp_0 ?_)
      filter_upwards [hτ_pos] with N hτN
      exact (singleTrialProb_pos hτN N).ne'
    have hdiv := hlog_pow.neg.div hratio one_ne_zero
    rw [neg_neg, div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hτ_pos] with N hN hτN
    have hp_pos : 0 < singleTrialProb (τ N) N := singleTrialProb_pos hτN N
    have hp_lt1 : singleTrialProb (τ N) N < 1 := by
      rw [singleTrialProb_def]
      exact pow_lt_one₀ (div_nonneg hτN.le (by linarith))
        (by rw [div_lt_one (by linarith)]; linarith) hN.ne'
    have h1p_pos : 0 < 1 - singleTrialProb (τ N) N := sub_pos.mpr hp_lt1
    have hlog_ne : Real.log (1 - singleTrialProb (τ N) N) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one h1p_pos (by linarith)
    dsimp only [Pi.div_apply]
    rw [Real.log_pow]
    field_simp [hlog_ne, hp_pos.ne']
  exact ⟨hτ_lim, hpow_lim, hq_lim⟩

private lemma integrable_fourier_exp_smul {f : ℝ → ℂ} (hf : Integrable f volume) (t : ℝ) :
    Integrable (fun w : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪w, t⟫) * Complex.I) • f w) volume := by
  refine hf.norm.mono' (((by fun_prop : Continuous fun w : ℝ ↦
    Complex.exp (↑(2 * Real.pi * ⟪w, t⟫) * Complex.I)).aestronglyMeasurable).smul
    hf.aestronglyMeasurable) (ae_of_all _ fun w ↦ ?_)
  rw [norm_smul]
  have hre : (↑(2 * Real.pi * ⟪w, t⟫) * Complex.I : ℂ).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]

/-- Uniform pointwise bound on `‖𝓕⁻ f t - 𝓕⁻ g t‖` by the `L¹` norm `∫ w, ‖f w - g w‖`. -/
theorem norm_fourierInv_sub_le {f g : ℝ → ℂ} (hf : Integrable f volume)
    (hg : Integrable g volume) (t : ℝ) :
    ‖𝓕⁻ f t - 𝓕⁻ g t‖ ≤ ∫ w : ℝ, ‖f w - g w‖ := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq',
    ← integral_sub (integrable_fourier_exp_smul hf t) (integrable_fourier_exp_smul hg t)]
  have hsub : (fun w : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪w, t⟫) * Complex.I) • f w -
      Complex.exp (↑(2 * Real.pi * ⟪w, t⟫) * Complex.I) • g w) =
      fun w : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪w, t⟫) * Complex.I) • (f w - g w) :=
    funext fun w ↦ (smul_sub _ _ _).symm
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [norm_smul]
  have hre : (↑(2 * Real.pi * ⟪w, t⟫) * Complex.I : ℂ).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero, one_mul]

private lemma norm_fourierInv_le {f : ℝ → ℂ} (hf : Integrable f volume) (t : ℝ) :
    ‖𝓕⁻ f t‖ ≤ ∫ w : ℝ, ‖f w‖ := by
  have h0 : 𝓕⁻ (0 : ℝ → ℂ) t = 0 := by rw [Real.fourierInv_eq']; simp
  simpa [h0] using norm_fourierInv_sub_le hf (integrable_zero ℝ ℂ volume) t

/-- Uniform `O(N)` upper bound `speedUnlimitedDensity (τ N) N (M N) t ≤ C * N` for all `t`. -/
theorem speedUnlimitedDensity_le_linear_eventually {M : ℕ → ℕ} {b : ℝ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) (ξ : ℝ) :
    let τ := fun N ↦ criticalTime (M N) N * (1 + ξ * (1 + criticalTime (M N) N) / N)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      speedUnlimitedDensity (τ N) N (M N) t ≤ C * (N : ℝ) := by
  intro τ
  obtain ⟨hτ_lim, _, hq_lim⟩ := tendsto_tau_critical hM hb hlog ξ
  let τ_inf := (Real.exp b - 1)⁻¹
  let C₀ := 4 * Real.exp ξ
  have hC₀ : 0 < C₀ := by positivity
  have hτ_inf : 0 < τ_inf := inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr hb))
  let C : ℝ := (8 * C₀ + 8 * Real.pi * Real.exp ξ * (τ_inf + 2) + 32 * b * Real.exp ξ) /
      (2 * Real.pi) + 1
  refine ⟨C, by positivity, ?_⟩
  have hN_div_M := tendsto_nat_pow_div_of_log_div_tendsto hb hlog 1
  have hrem_lim : Tendsto (fun N : ℕ ↦
      (C₀ / ((M N : ℝ) * singleTrialProb (τ N) N)) *
        (Real.exp ((N : ℝ) * C₀ / ((1 + τ N) * (M N : ℝ))) - 1)) atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := C₀)).div hq_lim (Real.exp_pos ξ).ne')
    have harg : Tendsto (fun N : ℕ ↦ (N : ℝ) * C₀ / ((1 + τ N) * (M N : ℝ))) atTop (𝓝 0) := by
      have hp : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 1 / (M N : ℝ)) * (C₀ / (1 + τ N))) atTop
          (𝓝 (0 * (C₀ / (1 + τ_inf)))) :=
        hN_div_M.mul ((tendsto_const_nhds (x := C₀)).div
          (tendsto_const_nhds.add hτ_lim) (by linarith))
      rw [zero_mul] at hp
      refine hp.congr fun N ↦ ?_
      rw [pow_one, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hexp0 : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * C₀ / ((1 + τ N) * (M N : ℝ))) - 1)
        atTop (𝓝 0) := by
      simpa using (Real.continuous_exp.continuousAt.tendsto.comp harg).sub_const 1
    simpa using h1.mul hexp0
  have hlog_bd : ∀ᶠ N : ℕ in atTop, Real.log ((M N : ℝ) / C₀) ≤ 2 * b * (N : ℝ) := by
    have hinvN : Tendsto (fun N : ℕ ↦ Real.log C₀ / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log C₀)
    have hdiv_lim : Tendsto (fun N : ℕ ↦ Real.log ((M N : ℝ) / C₀) / (N : ℝ)) atTop (𝓝 b) := by
      have hsub := hlog.sub hinvN
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop 0, hM.eventually_gt_atTop 0] with N hN hMN
      rw [Real.log_div hMN.ne' hC₀.ne', sub_div]
    filter_upwards [hdiv_lim.eventually (Iio_mem_nhds (by linarith : b < 2 * b)),
      eventually_gt_atTop 0] with N hlt hN
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hN)).mp hlt).le
  filter_upwards [eventually_ge_atTop 2, hM.eventually_ge_atTop C₀, hM.eventually_ge_atTop 1,
    hτ_lim.eventually (Ioi_mem_nhds hτ_inf),
    hτ_lim.eventually (Iio_mem_nhds (by linarith : τ_inf < τ_inf + 1)),
    hq_lim.eventually (Ioo_mem_nhds (half_lt_self (Real.exp_pos ξ))
      (lt_two_mul_self (Real.exp_pos ξ))),
    hrem_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hlog_bd] with
      N hN2 hMC₀ hM1 hτN_pos hτN_ub hqN hremN hlogN
  have hN1 : 1 ≤ N := by omega
  have hMN1 : 1 ≤ M N := by exact_mod_cast hM1
  have hMN_pos : (0 : ℝ) < (M N : ℝ) := by positivity
  have hτN : 0 < τ N := hτN_pos
  have h1τ : 0 < 1 + τ N := by linarith
  let q := (M N : ℝ) * singleTrialProb (τ N) N
  have hq_pos : 0 < q := mul_pos hMN_pos (singleTrialProb_pos hτN N)
  let m1 : ℝ → ℝ := fun u ↦ if |u| ≤ C₀ then 4 else 0
  let m2 : ℝ → ℝ := fun u ↦ if C₀ < |u| ∧ |u| ≤ (M N : ℝ) then (8 * Real.exp ξ) * |u|⁻¹ else 0
  let m3 : ℝ → ℝ := fun u ↦
    (8 * Real.exp ξ / (M N : ℝ)) * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2)⁻¹
  have hm_bd : ∀ u : ℝ, ‖speedPhi q (τ N) N (M N) u‖ ≤ m1 u + m2 u + m3 u := fun u ↦ by
    have hm1_nn : 0 ≤ m1 u := by dsimp only [m1]; split_ifs <;> norm_num
    have hm2_nn : 0 ≤ m2 u := by dsimp only [m2]; split_ifs <;> positivity
    have hm3_nn : 0 ≤ m3 u := by dsimp only [m3]; positivity
    by_cases huC : |u| ≤ C₀
    · have hrem_u : ‖speedDenom q (τ N) N (M N) u -
          (1 + Complex.I * (u : ℂ) / (q : ℂ))‖ ≤ 1 / 2 := by
        refine (speedDenom_norm_sub_limit_le hq_pos h1τ hMN1 u).trans ?_
        have hexp_le : Real.exp ((N : ℝ) * |u| / ((1 + τ N) * (M N : ℝ))) - 1 ≤
            Real.exp ((N : ℝ) * C₀ / ((1 + τ N) * (M N : ℝ))) - 1 := by gcongr
        have hq_div : |u| / q ≤ C₀ / q := by gcongr
        calc (|u| / q) * (Real.exp ((N : ℝ) * |u| / ((1 + τ N) * (M N : ℝ))) - 1)
            ≤ (C₀ / q) * (Real.exp ((N : ℝ) * C₀ / ((1 + τ N) * (M N : ℝ))) - 1) := by
              gcongr; exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
          _ ≤ 1 / 2 := hremN
      have hden_ge := speedDenom_norm_ge_of_small u hrem_u
      have hnum_le : ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖ ≤ 2 := by
        calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (u : ℂ) / (M N : ℂ)‖ := norm_add_le _ _
          _ = 1 + |u| / (M N : ℝ) := by
              rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_natCast]
          _ ≤ 1 + C₀ / C₀ := by gcongr
          _ = 2 := by rw [div_self hC₀.ne']; norm_num
      have hphi_le : ‖speedPhi q (τ N) N (M N) u‖ ≤ 4 := by
        rw [speedPhi, norm_div]
        exact (div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge).trans_eq (by norm_num)
      have hm1_eq : m1 u = 4 := by simp [m1, huC]
      linarith [hm2_nn, hm3_nn]
    · have hu_gt : C₀ < |u| := lt_of_not_ge huC
      have hden_ge := speedDenom_norm_ge_of_large (τ := τ N) (N := N) (M := M N)
        hq_pos hqN.2.le hu_gt.le
      let W : ℂ := 1 + Complex.I * ((u / ((1 + τ N) * (M N : ℝ)) : ℝ) : ℂ)
      have hW_ge : 1 ≤ ‖W‖ := one_le_norm_one_add_mul_I _
      by_cases huM : |u| ≤ (M N : ℝ)
      · have hWN : 1 ≤ ‖W‖ ^ N := one_le_pow₀ hW_ge
        have hden_gt : (4 * Real.exp ξ)⁻¹ * |u| ≤ ‖speedDenom q (τ N) N (M N) u‖ := by
          calc (4 * Real.exp ξ)⁻¹ * |u|
              = (4 * Real.exp ξ)⁻¹ * |u| * 1 := (mul_one _).symm
            _ ≤ (4 * Real.exp ξ)⁻¹ * |u| * ‖W‖ ^ N := by gcongr
            _ ≤ ‖speedDenom q (τ N) N (M N) u‖ := hden_ge
        have hnum_le : ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖ ≤ 2 := by
          calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖
              ≤ 1 + |u| / (M N : ℝ) := by
                refine (norm_add_le _ _).trans_eq ?_
                rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_natCast]
            _ ≤ 1 + (M N : ℝ) / (M N : ℝ) := by gcongr
            _ = 2 := by rw [div_self hMN_pos.ne']; norm_num
        have hphi_le : ‖speedPhi q (τ N) N (M N) u‖ ≤ m2 u := by
          rw [speedPhi, norm_div]
          have hu_pos : 0 < |u| := hC₀.trans hu_gt
          have hpos_den : 0 < (4 * Real.exp ξ)⁻¹ * |u| := by positivity
          calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖ / ‖speedDenom q (τ N) N (M N) u‖
              ≤ 2 / ((4 * Real.exp ξ)⁻¹ * |u|) :=
                div_le_div₀ (by positivity) hnum_le hpos_den hden_gt
            _ = 8 * Real.exp ξ * |u|⁻¹ := by rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
            _ = m2 u := by simp [m2, hu_gt, huM]
        linarith [hm1_nn, hm3_nn]
      · have huM_gt : (M N : ℝ) < |u| := lt_of_not_ge huM
        have hWN2 : ‖W‖ ^ 2 ≤ ‖W‖ ^ N := pow_le_pow_right₀ hW_ge hN2
        have hW2_eq : ‖W‖ ^ 2 = 1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2 :=
          norm_one_add_mul_I_sq _
        have hden_ge2 : (4 * Real.exp ξ)⁻¹ * |u| * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2) ≤
            ‖speedDenom q (τ N) N (M N) u‖ := by
          calc (4 * Real.exp ξ)⁻¹ * |u| * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2)
              = (4 * Real.exp ξ)⁻¹ * |u| * ‖W‖ ^ 2 := by rw [hW2_eq]
            _ ≤ (4 * Real.exp ξ)⁻¹ * |u| * ‖W‖ ^ N := by gcongr
            _ ≤ ‖speedDenom q (τ N) N (M N) u‖ := hden_ge
        have hnum_le : ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖ ≤ 2 * |u| / (M N : ℝ) := by
          have h1_lt : 1 ≤ |u| / (M N : ℝ) := (one_le_div hMN_pos).mpr huM_gt.le
          calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖
              ≤ 1 + |u| / (M N : ℝ) := by
                refine (norm_add_le _ _).trans_eq ?_
                rw [norm_one, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_natCast]
            _ ≤ |u| / (M N : ℝ) + |u| / (M N : ℝ) := by gcongr
            _ = 2 * |u| / (M N : ℝ) := by ring
        have hu_pos : 0 < |u| := hMN_pos.trans huM_gt
        have hpos_den : 0 < (4 * Real.exp ξ)⁻¹ * |u| * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2) := by
          positivity
        have hphi_le : ‖speedPhi q (τ N) N (M N) u‖ ≤ m3 u := by
          rw [speedPhi, norm_div]
          calc ‖(1 : ℂ) + Complex.I * (u : ℂ) / (M N : ℂ)‖ / ‖speedDenom q (τ N) N (M N) u‖
              ≤ (2 * |u| / (M N : ℝ)) /
                  ((4 * Real.exp ξ)⁻¹ * |u| * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2)) :=
                div_le_div₀ (by positivity) hnum_le hpos_den hden_ge2
            _ = (8 * Real.exp ξ / (M N : ℝ)) * (1 + (u / ((1 + τ N) * (M N : ℝ))) ^ 2)⁻¹ := by
                field_simp [hu_pos.ne', hMN_pos.ne']; ring
        linarith [hm1_nn, hm2_nn]
  have hm1_int := integrable_if_abs_le_const C₀ 4
  have hm2_int := integrable_if_abs_Ioc_inv hC₀ hMC₀
  have hm3_int := integrable_lorentzian_scaled (mul_pos h1τ hMN_pos)
  have hm2_int' : Integrable m2 volume := by
    refine (hm2_int.1.const_mul (8 * Real.exp ξ)).congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [m2]; split_ifs <;> ring
  have hm3_int' : Integrable m3 volume :=
    (hm3_int.1.const_mul (8 * Real.exp ξ / (M N : ℝ))).congr (ae_of_all _ fun _ ↦ rfl)
  have hm_tot : Integrable (fun u : ℝ ↦ m1 u + m2 u + m3 u) volume :=
    ((hm1_int.1.add hm2_int').add hm3_int').congr (ae_of_all _ fun _ ↦ rfl)
  have hpi2 : 2 * Real.pi ≠ 0 := by positivity
  have hm_tot_w : Integrable (fun w : ℝ ↦
      m1 (2 * Real.pi * w) + m2 (2 * Real.pi * w) + m3 (2 * Real.pi * w)) volume :=
    (integrable_comp_mul_left_iff (fun u : ℝ ↦ m1 u + m2 u + m3 u) hpi2).mpr hm_tot
  have hphi_cont : Continuous (fun w : ℝ ↦ speedPhi q (τ N) N (M N) (2 * Real.pi * w)) := by
    refine Continuous.div (by fun_prop) ?_ fun w ↦
      (speedDenom_eq_and_ne_zero hτN N hMN1 (2 * Real.pi * w)).2
    unfold speedDenom; fun_prop
  have hf_eq : (𝓕 (fun t : ℝ ↦ (speedUnlimitedDensity (τ N) N (M N) t : ℂ))) =
      fun w : ℝ ↦ speedPhi q (τ N) N (M N) (2 * Real.pi * w) :=
    funext fun w ↦ fourier_speedUnlimitedDensity_eq_speedPhi hτN hN1 hMN1 w
  have hf_int : Integrable (𝓕 (fun t : ℝ ↦ (speedUnlimitedDensity (τ N) N (M N) t : ℂ)))
      volume := by
    rw [hf_eq]
    exact hm_tot_w.mono' hphi_cont.aestronglyMeasurable
      (ae_of_all _ fun w ↦ hm_bd (2 * Real.pi * w))
  have hinv := Continuous.fourierInv_fourier_eq
    (Complex.continuous_ofReal.comp (continuous_speedUnlimitedDensity hτN hN2 (M N)))
    (Complex.ofRealCLM.integrable_comp (integrable_speedUnlimitedDensity hτN hN1 (M N))) hf_int
  intro t
  have hval : speedUnlimitedDensity (τ N) N (M N) t ≤
      ∫ w : ℝ, ‖speedPhi q (τ N) N (M N) (2 * Real.pi * w)‖ := by
    calc speedUnlimitedDensity (τ N) N (M N) t
        ≤ |speedUnlimitedDensity (τ N) N (M N) t| := le_abs_self _
      _ = ‖((speedUnlimitedDensity (τ N) N (M N) t : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
      _ = ‖𝓕⁻ (𝓕 (fun s : ℝ ↦ (speedUnlimitedDensity (τ N) N (M N) s : ℂ))) t‖ := by
          have hinv_t : (speedUnlimitedDensity (τ N) N (M N) t : ℂ) =
              𝓕⁻ (𝓕 (fun s : ℝ ↦ (speedUnlimitedDensity (τ N) N (M N) s : ℂ))) t :=
            (congr_fun hinv t).symm
          rw [hinv_t]
      _ ≤ ∫ w : ℝ, ‖𝓕 (fun s : ℝ ↦ (speedUnlimitedDensity (τ N) N (M N) s : ℂ)) w‖ :=
          norm_fourierInv_le hf_int t
      _ = ∫ w : ℝ, ‖speedPhi q (τ N) N (M N) (2 * Real.pi * w)‖ := by rw [hf_eq]
  have hint_w : ∫ w : ℝ, ‖speedPhi q (τ N) N (M N) (2 * Real.pi * w)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ u : ℝ, (m1 u + m2 u + m3 u) := by
    have hf_norm_eq : (fun w : ℝ ↦ ‖speedPhi q (τ N) N (M N) (2 * Real.pi * w)‖) =
        fun w : ℝ ↦ ‖𝓕 (fun s : ℝ ↦ (speedUnlimitedDensity (τ N) N (M N) s : ℂ)) w‖ := by
      ext w; rw [hf_eq]
    have hle_w : ∫ w : ℝ, ‖speedPhi q (τ N) N (M N) (2 * Real.pi * w)‖ ≤
        ∫ w : ℝ, (m1 (2 * Real.pi * w) + m2 (2 * Real.pi * w) + m3 (2 * Real.pi * w)) :=
      integral_mono (by rw [hf_norm_eq]; exact hf_int.norm) hm_tot_w
        fun w ↦ hm_bd (2 * Real.pi * w)
    rw [MeasureTheory.Measure.integral_comp_mul_left (fun u ↦ m1 u + m2 u + m3 u)
      (2 * Real.pi), abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)),
      smul_eq_mul] at hle_w
    exact hle_w
  have hm_eval : ∫ u : ℝ, (m1 u + m2 u + m3 u) =
      8 * C₀ + 16 * Real.exp ξ * Real.log ((M N : ℝ) / C₀) +
        8 * Real.pi * Real.exp ξ * (1 + τ N) := by
    have hm12_int : Integrable (fun u : ℝ ↦ m1 u + m2 u) volume :=
      (hm1_int.1.add hm2_int').congr (ae_of_all _ fun _ ↦ rfl)
    rw [integral_add (f := fun u ↦ m1 u + m2 u) (g := m3) hm12_int hm3_int',
      integral_add (f := m1) (g := m2) hm1_int.1 hm2_int']
    have hi1 : ∫ u : ℝ, m1 u = 8 * C₀ := by
      dsimp only [m1]; rw [hm1_int.2, max_eq_left hC₀.le]; ring
    have hi2 : ∫ u : ℝ, m2 u = 16 * Real.exp ξ * Real.log ((M N : ℝ) / C₀) := by
      have hm2_eq : m2 = fun u : ℝ ↦ (8 * Real.exp ξ) *
          (if C₀ < |u| ∧ |u| ≤ (M N : ℝ) then |u|⁻¹ else 0) := by
        ext u; dsimp only [m2]; split_ifs <;> ring
      rw [hm2_eq, integral_const_mul, hm2_int.2]; ring
    have hi3 : ∫ u : ℝ, m3 u = 8 * Real.pi * Real.exp ξ * (1 + τ N) := by
      dsimp only [m3]
      rw [integral_const_mul, hm3_int.2]
      field_simp [hMN_pos.ne']
    rw [hi1, hi2, hi3]
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_nn : 0 ≤ Real.log ((M N : ℝ) / C₀) := Real.log_nonneg ((one_le_div hC₀).mpr hMC₀)
  have hb1 : 8 * C₀ ≤ 8 * C₀ * (N : ℝ) := le_mul_of_one_le_right (by positivity) hNpos
  have hb2 : 16 * Real.exp ξ * Real.log ((M N : ℝ) / C₀) ≤
      16 * Real.exp ξ * (2 * b * (N : ℝ)) := by gcongr
  have hb3 : 8 * Real.pi * Real.exp ξ * (1 + τ N) ≤
      8 * Real.pi * Real.exp ξ * (τ_inf + 2) * (N : ℝ) := by
    have hτ_le : 1 + τ N ≤ τ_inf + 2 := by linarith [show τ N < τ_inf + 1 from hτN_ub]
    calc 8 * Real.pi * Real.exp ξ * (1 + τ N)
        ≤ 8 * Real.pi * Real.exp ξ * (τ_inf + 2) :=
          mul_le_mul_of_nonneg_left hτ_le (by positivity)
      _ ≤ 8 * Real.pi * Real.exp ξ * (τ_inf + 2) * (N : ℝ) :=
          le_mul_of_one_le_right (by positivity) hNpos
  calc speedUnlimitedDensity (τ N) N (M N) t
      ≤ ∫ w : ℝ, ‖speedPhi q (τ N) N (M N) (2 * Real.pi * w)‖ := hval
    _ ≤ (2 * Real.pi)⁻¹ * ∫ u : ℝ, (m1 u + m2 u + m3 u) := hint_w
    _ = (2 * Real.pi)⁻¹ * (8 * C₀ + 16 * Real.exp ξ * Real.log ((M N : ℝ) / C₀) +
          8 * Real.pi * Real.exp ξ * (1 + τ N)) := by rw [hm_eval]
    _ ≤ (2 * Real.pi)⁻¹ * (8 * C₀ * (N : ℝ) +
          16 * Real.exp ξ * (2 * b * (N : ℝ)) +
          8 * Real.pi * Real.exp ξ * (τ_inf + 2) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb1 hb2) hb3) (by positivity)
    _ = ((8 * C₀ + 8 * Real.pi * Real.exp ξ * (τ_inf + 2) + 32 * b * Real.exp ξ) /
          (2 * Real.pi)) * (N : ℝ) := by ring
    _ ≤ C * (N : ℝ) := by dsimp only [C]; nlinarith

end Papers.arxiv_2405_10580
