module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.SymmODE.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Ion and Electron Symmetrized ODE Propagator and Duhamel Bounds

This module specializes the symmetrized $2 \times 2$ linear ODE energy framework from
`Papers.«arxiv-2401.17102».SymmODE.Core` to the linearized ion and electron Euler–Poisson
systems near Couette flow, and establishes uniform Duhamel forcing integral bounds and
small-time nonvanishing witnesses for the backward-propagated forcing integrals.

## Main declarations

* `Papers.«arxiv-2401.17102».ionEnergy_bounds`,
  `Papers.«arxiv-2401.17102».ionPropagator_normSq_bounds`,
  `Papers.«arxiv-2401.17102».electronEnergy_bounds`,
  `Papers.«arxiv-2401.17102».electronPropagator_normSq_bounds`:
  uniform-in-$(k, \xi, t, s)$ energy and propagator norm bounds for the ion and electron dynamics.
* `Papers.«arxiv-2401.17102».integral_abs_two_mul_sq_div_alpha_rpow_le`,
  `Papers.«arxiv-2401.17102».ion_duhamel_forcing_normSq_le`,
  `Papers.«arxiv-2401.17102».electron_duhamel_forcing_normSq_le`,
  `Papers.«arxiv-2401.17102».exists_small_time_ion_forcing_integral_bound`,
  `Papers.«arxiv-2401.17102».exists_small_time_ion_forcing_integral_pos`,
  `Papers.«arxiv-2401.17102».exists_small_time_electron_forcing_integral_bound`,
  `Papers.«arxiv-2401.17102».exists_small_time_electron_forcing_integral_pos`:
  Duhamel forcing integral bounds and small-time nonvanishing forcing-integral witnesses.

## Source correspondence

* Section 3 (`\label{se:3}`), Lemma `\ref{le:aet}` ↔ `ionEnergy_bounds`,
  `ionPropagator_normSq_bounds`, and `ion_duhamel_forcing_normSq_le`.
* Section 4 (`\label{se:4}`), Lemma `\ref{eeple:aet}` ↔ `electronEnergy_bounds`,
  `electronPropagator_normSq_bounds`, and `electron_duhamel_forcing_normSq_le`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology

/-! ### Ion and Electron Linearized Couette–Poisson Bounds -/

section IonAndElectron

/-- Symmetrization off-diagonal drift coefficient `h₁(t) = (1 / 4) α⁻¹ ∂_t α`. -/
def ionH (k : ℤ) (ξ t : ℝ) : ℝ :=
  (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ)

/-- Definitional unfolding of `ionH`. -/
theorem ionH_def (k : ℤ) (ξ t : ℝ) :
    ionH k ξ t = (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ) := by rfl

/-- Pointwise evaluation of `ionH`. -/
@[simp, grind =]
theorem ionH_apply (k : ℤ) (ξ t : ℝ) :
    ionH k ξ t = (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ) := by rfl

/-- Ion symmetrized mass-like coupling `m₁(t) = √(T_+ / m_+) α^{1/2}`. -/
def ionM (p : IonParams) (k : ℤ) (ξ t : ℝ) : ℝ :=
  Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ)

/-- Definitional unfolding of `ionM`. -/
theorem ionM_def (p : IonParams) (k : ℤ) (ξ t : ℝ) :
    ionM p k ξ t = Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Pointwise evaluation of `ionM`. -/
@[simp, grind =]
theorem ionM_apply (p : IonParams) (k : ℤ) (ξ t : ℝ) :
    ionM p k ξ t = Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Ion symmetrized restoring coefficient `p₁(t)`. -/
def ionP (p : IonParams) (k : ℤ) (ξ t : ℝ) : ℝ :=
  (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
      (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
    Real.sqrt (p.m_pos / p.T_pos) *
      (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) +
    Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ)

/-- Definitional unfolding of `ionP`. -/
theorem ionP_def (p : IonParams) (k : ℤ) (ξ t : ℝ) :
    ionP p k ξ t =
      (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        Real.sqrt (p.m_pos / p.T_pos) *
          (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) +
        Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Pointwise evaluation of `ionP`. -/
@[simp, grind =]
theorem ionP_apply (p : IonParams) (k : ℤ) (ξ t : ℝ) :
    ionP p k ξ t =
      (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        Real.sqrt (p.m_pos / p.T_pos) *
          (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) +
        Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Ion `2 × 2` linear generator matrix `L_+(t)`. -/
def ionLMat (p : IonParams) (k : ℤ) (ξ t : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  symmGeneratorCLM (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t

/-- Definitional unfolding of `ionLMat`. -/
theorem ionLMat_def (p : IonParams) (k : ℤ) (ξ t : ℝ) :
    ionLMat p k ξ t = symmGeneratorCLM (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t := by rfl

/-- Pointwise application formula for `ionLMat`. -/
@[simp, grind =]
theorem ionLMat_apply (p : IonParams) (k : ℤ) (ξ t : ℝ) (v : ℂ × ℂ) :
    ionLMat p k ξ t v =
      (-(ionH k ξ t : ℂ) * v.1 - (ionM p k ξ t : ℂ) * v.2,
        (ionP p k ξ t : ℂ) * v.1 + (ionH k ξ t : ℂ) * v.2) := by
  exact symmGeneratorCLM_apply (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t v

/-- Ion Duhamel forcing vector `M_+(t) = (0, -2 k² / α^{7/4})`. -/
def ionForcingVec (k : ℤ) (ξ t : ℝ) : ℂ × ℂ :=
  (0, -(((2 * (k : ℝ) ^ 2) / (stripAlpha t k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ))

/-- Definitional unfolding of `ionForcingVec`. -/
theorem ionForcingVec_def (k : ℤ) (ξ t : ℝ) :
    ionForcingVec k ξ t =
      (0, -(((2 * (k : ℝ) ^ 2) / (stripAlpha t k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `ionForcingVec`. -/
@[simp, grind =]
theorem ionForcingVec_apply (k : ℤ) (ξ t : ℝ) :
    ionForcingVec k ξ t =
      (0, -(((2 * (k : ℝ) ^ 2) / (stripAlpha t k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) := by rfl

/-- Ion two-parameter linear propagator `S_L^+(t, s)`. -/
def ionPropagator (p : IonParams) (k : ℤ) (ξ t s : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  symmPropagator (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t s

/-- Definitional unfolding of `ionPropagator`. -/
theorem ionPropagator_def (p : IonParams) (k : ℤ) (ξ t s : ℝ) :
    ionPropagator p k ξ t s = symmPropagator (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t s := by rfl

/-- Ion symmetrized energy `ℰ_+(t, v)`. -/
def ionEnergy (p : IonParams) (k : ℤ) (ξ t : ℝ) (v : ℂ × ℂ) : ℝ :=
  symmEnergy (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t v

/-- Definitional unfolding of `ionEnergy`. -/
theorem ionEnergy_def (p : IonParams) (k : ℤ) (ξ t : ℝ) (v : ℂ × ℂ) :
    ionEnergy p k ξ t v = symmEnergy (ionH k ξ) (ionM p k ξ) (ionP p k ξ) t v := by rfl

/-- Uniform upper bound `Λ_+ = 1 + 4π e² / T_+ + 2 m_+ / T_+` on `(λ_+)^2`. -/
def ionLambdaUpperC (p : IonParams) : ℝ :=
  1 + 4 * Real.pi * p.e ^ 2 / p.T_pos + 2 * p.m_pos / p.T_pos

/-- Definitional unfolding of `ionLambdaUpperC`. -/
theorem ionLambdaUpperC_def (p : IonParams) :
    ionLambdaUpperC p = 1 + 4 * Real.pi * p.e ^ 2 / p.T_pos + 2 * p.m_pos / p.T_pos := by rfl

/-- Explicit exponent `(1 - √2 / 4)⁻¹ * ((11 / 2) √2 + log Λ_+)` for ion energy bounds. -/
def ionExponentC (p : IonParams) : ℝ :=
  (1 - Real.sqrt 2 / 4)⁻¹ * ((11 / 2 : ℝ) * Real.sqrt 2 + Real.log (ionLambdaUpperC p))

/-- Definitional unfolding of `ionExponentC`. -/
theorem ionExponentC_def (p : IonParams) :
    ionExponentC p =
      (1 - Real.sqrt 2 / 4)⁻¹ *
        ((11 / 2 : ℝ) * Real.sqrt 2 + Real.log (ionLambdaUpperC p)) := by rfl

/-- Uniform lower constant `C_{1,+}` for `ionEnergy_bounds`. -/
def ionEnergyLowerC (p : IonParams) : ℝ := Real.exp (-ionExponentC p)

/-- Definitional unfolding of `ionEnergyLowerC`. -/
theorem ionEnergyLowerC_def (p : IonParams) :
    ionEnergyLowerC p = Real.exp (-ionExponentC p) := by rfl

/-- Uniform upper constant `C_{1,+}^δ` for `ionEnergy_bounds`. -/
def ionEnergyUpperC (p : IonParams) : ℝ := Real.exp (ionExponentC p)

/-- Definitional unfolding of `ionEnergyUpperC`. -/
theorem ionEnergyUpperC_def (p : IonParams) :
    ionEnergyUpperC p = Real.exp (ionExponentC p) := by rfl

/-- Uniform lower constant `C_{2,+}` for `ionPropagator_normSq_bounds`. -/
def ionNormLowerC (p : IonParams) : ℝ :=
  (ionLambdaUpperC p)⁻¹ * ((1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4)) *
    Real.exp (-ionExponentC p)

/-- Definitional unfolding of `ionNormLowerC`. -/
theorem ionNormLowerC_def (p : IonParams) :
    ionNormLowerC p =
      (ionLambdaUpperC p)⁻¹ * ((1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4)) *
        Real.exp (-ionExponentC p) := by rfl

/-- Uniform upper constant `C_{2,+}^δ` for `ionPropagator_normSq_bounds`. -/
def ionNormUpperC (p : IonParams) : ℝ :=
  ionLambdaUpperC p * ((1 + Real.sqrt 2 / 4) / (1 - Real.sqrt 2 / 4)) *
    Real.exp (ionExponentC p)

/-- Definitional unfolding of `ionNormUpperC`. -/
theorem ionNormUpperC_def (p : IonParams) :
    ionNormUpperC p =
      ionLambdaUpperC p * ((1 + Real.sqrt 2 / 4) / (1 - Real.sqrt 2 / 4)) *
        Real.exp (ionExponentC p) := by rfl

private lemma sqrt_two_div_four_lt_one : Real.sqrt 2 / 4 < 1 := by
  have h : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith

theorem ionLambdaUpperC_ge_one (p : IonParams) : 1 ≤ ionLambdaUpperC p := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hT := p.hT_pos.le
  have hm := p.hm_pos.le
  unfold ionLambdaUpperC
  have h1 : 0 ≤ 4 * Real.pi * p.e ^ 2 / p.T_pos := by positivity
  have h2 : 0 ≤ 2 * p.m_pos / p.T_pos := by positivity
  linarith

theorem ionEnergyLowerC_pos (p : IonParams) : 0 < ionEnergyLowerC p := Real.exp_pos _
theorem ionEnergyUpperC_pos (p : IonParams) : 0 < ionEnergyUpperC p := Real.exp_pos _

theorem ionNormLowerC_pos (p : IonParams) : 0 < ionNormLowerC p := by
  have h1 : 0 < ionLambdaUpperC p := zero_lt_one.trans_le (ionLambdaUpperC_ge_one p)
  have h2 : 0 < 1 - Real.sqrt 2 / 4 := sub_pos.2 sqrt_two_div_four_lt_one
  have h3 : 0 < 1 + Real.sqrt 2 / 4 := by positivity
  unfold ionNormLowerC; positivity

theorem ionNormUpperC_pos (p : IonParams) : 0 < ionNormUpperC p := by
  have h1 : 0 < ionLambdaUpperC p := zero_lt_one.trans_le (ionLambdaUpperC_ge_one p)
  have h2 : 0 < 1 - Real.sqrt 2 / 4 := sub_pos.2 sqrt_two_div_four_lt_one
  have h3 : 0 < 1 + Real.sqrt 2 / 4 := by positivity
  unfold ionNormUpperC; positivity

private lemma abs_ionH_div_gamma_le {m p : ℝ → ℝ} {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ)
    (hm_pos : 0 < m t) (hp_pos : 0 < p t)
    (hgam_lb : 2 * (k : ℝ) ^ 2 / stripAlpha t k ξ ≤ (symmGamma m p t) ^ 2) :
    |ionH k ξ t| / symmGamma m p t ≤ Real.sqrt 2 / 4 := by
  have hα := stripAlpha_pos t hk ξ
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hgam_pos := symmGamma_pos hm_pos hp_pos
  have h1 : (ionH k ξ t) ^ 2 ≤ (k : ℝ) ^ 2 / (4 * stripAlpha t k ξ) := by
    have hd : (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * stripAlpha t k ξ := by
      calc (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) ^ 2
          = |-2 * (k : ℝ) * (ξ - (k : ℝ) * t)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * |(k : ℝ)| * Real.sqrt (stripAlpha t k ξ)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_stripAlpha_le t k ξ) 2
        _ = 4 * (k : ℝ) ^ 2 * stripAlpha t k ξ := by
            rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hα.le]; ring
    rw [ionH_apply, div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsq_le : (ionH k ξ t / symmGamma m p t) ^ 2 ≤ (Real.sqrt 2 / 4) ^ 2 := by
    calc (ionH k ξ t / symmGamma m p t) ^ 2
        = (ionH k ξ t) ^ 2 / (symmGamma m p t) ^ 2 := div_pow _ _ 2
      _ ≤ ((k : ℝ) ^ 2 / (4 * stripAlpha t k ξ)) / (2 * (k : ℝ) ^ 2 / stripAlpha t k ξ) :=
          div_le_div₀ (by positivity) h1 (by positivity) hgam_lb
      _ = 1 / 8 := by field_simp [hk_ne, hα.ne']; ring
      _ = (Real.sqrt 2 / 4) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have habs_sq : |ionH k ξ t / symmGamma m p t| ≤ Real.sqrt 2 / 4 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 / 4)]
    exact Real.sqrt_le_sqrt hsq_le
  simpa only [abs_div, abs_of_pos hgam_pos] using habs_sq

private lemma ionM_pos (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) : 0 < ionM p k ξ t := by
  rw [ionM_apply]
  exact mul_pos (Real.sqrt_pos.2 (div_pos p.hT_pos p.hm_pos))
    (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ))

private lemma ionP_pos (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) : 0 < ionP p k ξ t := by
  have hpi := Real.pi_pos.le
  have hα := stripAlpha_pos t hk ξ
  have hden : 0 ≤ stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg :=
    (add_pos_of_pos_of_nonneg hα (div_nonneg (by positivity) p.hT_neg.le)).le
  rw [ionP_apply]
  have h1 : 0 ≤ (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
      (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) :=
    mul_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) hden)
  have h2 : 0 ≤ Real.sqrt (p.m_pos / p.T_pos) *
      (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) := by positivity
  have h3 : 0 < Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) :=
    mul_pos (Real.sqrt_pos.2 (div_pos p.hT_pos p.hm_pos)) (Real.sqrt_pos.2 hα)
  linarith

private lemma ionH_contDiff (k : ℤ) (ξ : ℝ) (hk : k ≠ 0) : ContDiff ℝ 1 (ionH k ξ) := by
  have hnum : ContDiff ℝ 1 (fun t ↦ -2 * (k : ℝ) * (ξ - (k : ℝ) * t)) := by fun_prop
  exact hnum.div (contDiff_const.mul (contDiff_stripAlpha k ξ))
    (fun t ↦ mul_ne_zero (by norm_num) (stripAlpha_pos t hk ξ).ne')

private lemma ionM_contDiff (p : IonParams) (k : ℤ) (ξ : ℝ) (hk : k ≠ 0) :
    ContDiff ℝ 1 (ionM p k ξ) :=
  contDiff_const.mul ((contDiff_stripAlpha k ξ).sqrt (fun t ↦ (stripAlpha_pos t hk ξ).ne'))

private lemma ionP_contDiff (p : IonParams) (k : ℤ) (ξ : ℝ) (hk : k ≠ 0) :
    ContDiff ℝ 1 (ionP p k ξ) := by
  have hpi := Real.pi_pos.le
  have hα := contDiff_stripAlpha k ξ
  have hsq := hα.sqrt (fun t ↦ (stripAlpha_pos t hk ξ).ne')
  have h1 : ContDiff ℝ 1 (fun t ↦ (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
      (Real.sqrt (stripAlpha t k ξ) / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg))) :=
    contDiff_const.mul (hsq.div (hα.add contDiff_const) (fun t ↦
      (add_pos_of_pos_of_nonneg (stripAlpha_pos t hk ξ)
        (div_nonneg (by positivity) p.hT_neg.le)).ne'))
  have h2 : ContDiff ℝ 1 (fun t ↦ Real.sqrt (p.m_pos / p.T_pos) *
      (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)))) :=
    contDiff_const.mul (contDiff_const.div (hα.mul hsq) (fun t ↦
      mul_ne_zero (stripAlpha_pos t hk ξ).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne'))
  exact (h1.add h2).add (contDiff_const.mul hsq)

private lemma ion_mul_eq (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    ionM p k ξ t * ionP p k ξ t =
      (4 * Real.pi * p.e ^ 2 / p.m_pos) *
          (stripAlpha t k ξ / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + (p.T_pos / p.m_pos) * stripAlpha t k ξ := by
  have hpi := Real.pi_pos.le
  have hα := stripAlpha_pos t hk ξ
  have hsq_mp : Real.sqrt (p.T_pos / p.m_pos) / Real.sqrt (p.m_pos * p.T_pos) = 1 / p.m_pos := by
    rw [← Real.sqrt_div (div_pos p.hT_pos p.hm_pos).le]
    have : (p.T_pos / p.m_pos) / (p.m_pos * p.T_pos) = (1 / p.m_pos) ^ 2 := by
      field_simp [p.hm_pos.ne', p.hT_pos.ne']
    rw [this, Real.sqrt_sq (one_div_nonneg.2 p.hm_pos.le)]
  have hsq_inv : Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.m_pos / p.T_pos) = 1 := by
    rw [← Real.sqrt_mul (div_pos p.hT_pos p.hm_pos).le]
    have : (p.T_pos / p.m_pos) * (p.m_pos / p.T_pos) = 1 := by
      field_simp [p.hm_pos.ne', p.hT_pos.ne']
    rw [this, Real.sqrt_one]
  have hr_ne : Real.sqrt (stripAlpha t k ξ) ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  rw [ionM_apply, ionP_apply]
  calc Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ) *
        ((4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) /
            (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
          Real.sqrt (p.m_pos / p.T_pos) *
            (2 * (k : ℝ) ^ 2 / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) +
          Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha t k ξ))
      = 4 * Real.pi * p.e ^ 2 *
          (Real.sqrt (p.T_pos / p.m_pos) / Real.sqrt (p.m_pos * p.T_pos)) *
          (Real.sqrt (stripAlpha t k ξ) ^ 2 /
            (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        (Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (p.m_pos / p.T_pos)) *
          (2 * (k : ℝ) ^ 2 / stripAlpha t k ξ) *
          (Real.sqrt (stripAlpha t k ξ) / Real.sqrt (stripAlpha t k ξ)) +
        Real.sqrt (p.T_pos / p.m_pos) ^ 2 * Real.sqrt (stripAlpha t k ξ) ^ 2 := by ring
    _ = (4 * Real.pi * p.e ^ 2 / p.m_pos) *
          (stripAlpha t k ξ / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) +
        2 * (k : ℝ) ^ 2 / stripAlpha t k ξ + (p.T_pos / p.m_pos) * stripAlpha t k ξ := by
        rw [hsq_mp, hsq_inv, Real.sq_sqrt hα.le, Real.sq_sqrt (div_pos p.hT_pos p.hm_pos).le,
          div_self hr_ne]; ring

private lemma ion_div_eq (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    ionP p k ξ t / ionM p k ξ t =
      1 + (2 * p.m_pos * (k : ℝ) ^ 2 / p.T_pos) / (stripAlpha t k ξ) ^ 2 +
        (4 * Real.pi * p.e ^ 2 / p.T_pos) /
          (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg) := by
  have hpi := Real.pi_pos.le
  have hM := ionM_pos p hk ξ t
  have hα := stripAlpha_pos t hk ξ
  have heq : ionP p k ξ t / ionM p k ξ t =
      (ionM p k ξ t * ionP p k ξ t) / (ionM p k ξ t) ^ 2 := by field_simp [hM.ne']
  rw [heq, ion_mul_eq p hk ξ t, ionM_apply, mul_pow,
    Real.sq_sqrt (div_pos p.hT_pos p.hm_pos).le, Real.sq_sqrt hα.le]
  have hden_ne : stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg ≠ 0 :=
    (add_pos_of_pos_of_nonneg hα (div_nonneg (by positivity) p.hT_neg.le)).ne'
  field_simp [p.hm_pos.ne', p.hT_pos.ne', hα.ne', hden_ne]
  ring

private lemma ion_h_div_gamma_le (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    |ionH k ξ t| / symmGamma (ionM p k ξ) (ionP p k ξ) t ≤ Real.sqrt 2 / 4 := by
  refine abs_ionH_div_gamma_le hk ξ t (ionM_pos p hk ξ t) (ionP_pos p hk ξ t) ?_
  have hpi := Real.pi_pos.le
  have hα := stripAlpha_pos t hk ξ
  rw [symmGamma_apply, Real.sq_sqrt (mul_pos (ionM_pos p hk ξ t) (ionP_pos p hk ξ t)).le,
    ion_mul_eq p hk ξ t]
  have ha : 0 ≤ (4 * Real.pi * p.e ^ 2 / p.m_pos) *
      (stripAlpha t k ξ / (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)) :=
    mul_nonneg (div_nonneg (by positivity) p.hm_pos.le)
      (div_nonneg hα.le (add_pos_of_pos_of_nonneg hα (div_nonneg (by positivity) p.hT_neg.le)).le)
  have hb : 0 ≤ (p.T_pos / p.m_pos) * stripAlpha t k ξ :=
    mul_nonneg (div_pos p.hT_pos p.hm_pos).le hα.le
  linarith

private lemma ion_lambda_sq_bounds (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    1 ≤ (symmLambda (ionM p k ξ) (ionP p k ξ) t) ^ 2 ∧
      (symmLambda (ionM p k ξ) (ionP p k ξ) t) ^ 2 ≤ ionLambdaUpperC p := by
  have hpi := Real.pi_pos.le
  have hm := p.hm_pos.le
  have hT := p.hT_pos.le
  have hα1 : 1 ≤ stripAlpha t k ξ := stripAlpha_ge_one t hk ξ
  have hα_pos : 0 < stripAlpha t k ξ := zero_lt_one.trans_le hα1
  rw [symmLambda_apply, Real.sq_sqrt (div_pos (ionP_pos p hk ξ t) (ionM_pos p hk ξ t)).le,
    ion_div_eq p hk ξ t]
  have h1 : 0 ≤ (2 * p.m_pos * (k : ℝ) ^ 2 / p.T_pos) / (stripAlpha t k ξ) ^ 2 := by positivity
  have h2 : 0 ≤ (4 * Real.pi * p.e ^ 2 / p.T_pos) /
      (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg) :=
    div_nonneg (by positivity)
      (add_pos_of_pos_of_nonneg hα_pos (div_nonneg (by positivity) p.hT_neg.le)).le
  constructor
  · linarith
  · have hk_le : (k : ℝ) ^ 2 ≤ stripAlpha t k ξ := sq_le_stripAlpha t k ξ
    have ha : (2 * p.m_pos * (k : ℝ) ^ 2 / p.T_pos) / (stripAlpha t k ξ) ^ 2 ≤
        2 * p.m_pos / p.T_pos := by
      calc (2 * p.m_pos * (k : ℝ) ^ 2 / p.T_pos) / (stripAlpha t k ξ) ^ 2
          ≤ (2 * p.m_pos * stripAlpha t k ξ / p.T_pos) / (stripAlpha t k ξ) ^ 2 := by gcongr
        _ = (2 * p.m_pos / p.T_pos) / stripAlpha t k ξ := by field_simp [hα_pos.ne']
        _ ≤ (2 * p.m_pos / p.T_pos) / 1 := by gcongr
        _ = 2 * p.m_pos / p.T_pos := div_one _
    have hb : (4 * Real.pi * p.e ^ 2 / p.T_pos) /
          (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg) ≤
        4 * Real.pi * p.e ^ 2 / p.T_pos := by
      have hden1 : 1 ≤ stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg := by
        linarith [div_nonneg (by positivity : 0 ≤ 4 * Real.pi * p.e ^ 2) p.hT_neg.le]
      calc (4 * Real.pi * p.e ^ 2 / p.T_pos) /
            (stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg)
          ≤ (4 * Real.pi * p.e ^ 2 / p.T_pos) / 1 := by gcongr
        _ = 4 * Real.pi * p.e ^ 2 / p.T_pos := div_one _
    unfold ionLambdaUpperC; linarith

private lemma ion_var_h_div_gamma_le (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ a b : ℝ)
    (hab : a ≤ b) :
    ∫ t in a..b, |deriv (fun τ ↦ ionH k ξ τ / symmGamma (ionM p k ξ) (ionP p k ξ) τ) t| ≤
      (11 / 2 : ℝ) * Real.sqrt 2 := by
  have hpi := Real.pi_pos.le
  have hm := p.hm_pos.le
  have hT := p.hT_pos.le
  set cT : ℝ := 4 * Real.pi * p.e ^ 2 / p.T_neg
  have hcT : 0 ≤ cT := div_nonneg (by positivity) p.hT_neg.le
  set A := stripAlphaPoly k ξ
  set R : Polynomial ℝ := A + Polynomial.C cT
  set S : Polynomial ℝ := A * (Polynomial.C (4 * Real.pi * p.e ^ 2 / p.m_pos) * A ^ 2 +
    Polynomial.C (2 * (k : ℝ) ^ 2) * (A + Polynomial.C cT) +
    Polynomial.C (p.T_pos / p.m_pos) * A ^ 2 * (A + Polynomial.C cT))
  have hA_deg : A.natDegree ≤ 2 := stripAlphaPoly_natDegree_le k ξ
  have hR_deg : R.natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le hA_deg (by simp))
  have hS_deg : S.natDegree ≤ 8 := by
    have hmul : S.natDegree ≤ A.natDegree +
        (Polynomial.C (4 * Real.pi * p.e ^ 2 / p.m_pos) * A ^ 2 +
          Polynomial.C (2 * (k : ℝ) ^ 2) * (A + Polynomial.C cT) +
          Polynomial.C (p.T_pos / p.m_pos) * A ^ 2 * (A + Polynomial.C cT)).natDegree :=
      Polynomial.natDegree_mul_le
    have hA2 : (A ^ 2).natDegree ≤ 4 := le_trans Polynomial.natDegree_pow_le (by omega)
    have hAc : (A + Polynomial.C cT).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le hA_deg (by simp))
    have hq_deg : (Polynomial.C (4 * Real.pi * p.e ^ 2 / p.m_pos) * A ^ 2 +
          Polynomial.C (2 * (k : ℝ) ^ 2) * (A + Polynomial.C cT) +
          Polynomial.C (p.T_pos / p.m_pos) * A ^ 2 * (A + Polynomial.C cT)).natDegree ≤ 6 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans Polynomial.natDegree_mul_le ?_; rw [Polynomial.natDegree_C]; omega
        · refine le_trans Polynomial.natDegree_mul_le ?_; rw [Polynomial.natDegree_C]; omega
      · refine le_trans Polynomial.natDegree_mul_le ?_
        have : (Polynomial.C (p.T_pos / p.m_pos) * A ^ 2).natDegree ≤ 4 :=
          le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C]; omega)
        omega
    omega
  have hA_eval : ∀ t, A.eval t = stripAlpha t k ξ := stripAlphaPoly_eval k ξ
  have hR_pos : ∀ t, 0 < R.eval t := fun t ↦ by
    dsimp [R]; simp only [Polynomial.eval_add, Polynomial.eval_C, hA_eval t]
    exact add_pos_of_pos_of_nonneg (stripAlpha_pos t hk ξ) hcT
  have hS_pos : ∀ t, 0 < S.eval t := fun t ↦ by
    dsimp [S]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, hA_eval t]
    have hα := stripAlpha_pos t hk ξ
    have hk2 : 0 < (k : ℝ) ^ 2 := sq_pos_iff.2 (Int.cast_ne_zero.2 hk)
    have h1 : 0 ≤ 4 * Real.pi * p.e ^ 2 / p.m_pos * stripAlpha t k ξ ^ 2 := by positivity
    have h2 : 0 < 2 * (k : ℝ) ^ 2 * (stripAlpha t k ξ + cT) :=
      mul_pos (by positivity) (add_pos_of_pos_of_nonneg hα hcT)
    have h3 : 0 ≤ p.T_pos / p.m_pos * stripAlpha t k ξ ^ 2 * (stripAlpha t k ξ + cT) := by
      positivity
    exact mul_pos hα (by linarith)
  have hfun_eq : ∀ t,
      ionH k ξ t / symmGamma (ionM p k ξ) (ionP p k ξ) t =
        ((Polynomial.derivative A).eval t / 4) * Real.sqrt (R.eval t) / Real.sqrt (S.eval t) := by
    intro t
    have hα := stripAlpha_pos t hk ξ
    have hR := hR_pos t
    have hS := hS_pos t
    have hgam_eq : symmGamma (ionM p k ξ) (ionP p k ξ) t =
        Real.sqrt (S.eval t) / (stripAlpha t k ξ * Real.sqrt (R.eval t)) := by
      have hsq : (symmGamma (ionM p k ξ) (ionP p k ξ) t) ^ 2 =
          S.eval t / (stripAlpha t k ξ ^ 2 * R.eval t) := by
        rw [symmGamma_apply, Real.sq_sqrt (mul_pos (ionM_pos p hk ξ t) (ionP_pos p hk ξ t)).le,
          ion_mul_eq p hk ξ t]
        dsimp [S, R, cT]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, hA_eval t]
        have hRn : stripAlpha t k ξ + 4 * Real.pi * p.e ^ 2 / p.T_neg ≠ 0 :=
          (add_pos_of_pos_of_nonneg hα (div_nonneg (by positivity) p.hT_neg.le)).ne'
        field_simp [hα.ne', hRn]
      have hdiv_sq : (Real.sqrt (S.eval t) / (stripAlpha t k ξ * Real.sqrt (R.eval t))) ^ 2 =
          S.eval t / (stripAlpha t k ξ ^ 2 * R.eval t) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hS.le, Real.sq_sqrt hR.le]
      have hgam_pos := symmGamma_pos (ionM_pos p hk ξ t) (ionP_pos p hk ξ t)
      have hpos2 : 0 < Real.sqrt (S.eval t) / (stripAlpha t k ξ * Real.sqrt (R.eval t)) :=
        div_pos (Real.sqrt_pos.2 hS) (mul_pos hα (Real.sqrt_pos.2 hR))
      rw [← Real.sqrt_sq hgam_pos.le, hsq, ← hdiv_sq, Real.sqrt_sq hpos2.le]
    rw [ionH_apply, stripAlphaPoly_deriv_eval, hgam_eq]
    field_simp [hα.ne', (Real.sqrt_pos.2 hR).ne', (Real.sqrt_pos.2 hS).ne']
  have hf_bd : ∀ t, |((Polynomial.derivative A).eval t / 4) * Real.sqrt (R.eval t) /
      Real.sqrt (S.eval t)| ≤ Real.sqrt 2 / 4 := fun t ↦ by
    rw [← hfun_eq t]
    have hgam_pos := symmGamma_pos (ionM_pos p hk ξ t) (ionP_pos p hk ξ t)
    simpa only [abs_div, abs_of_pos hgam_pos] using ion_h_div_gamma_le p hk ξ t
  have hmain := intervalIntegral_abs_deriv_alpha_mul_sqrt_div_sqrt_le (dR := 2) (dS := 8)
    hA_deg hR_deg hS_deg hR_pos hS_pos (by positivity) hab hf_bd
  rw [show (fun τ ↦ ionH k ξ τ / symmGamma (ionM p k ξ) (ionP p k ξ) τ) =
      (fun τ ↦ ((Polynomial.derivative A).eval τ / 4) * Real.sqrt (R.eval τ) /
        Real.sqrt (S.eval τ)) from funext hfun_eq]
  refine hmain.trans_eq ?_
  push_cast; ring

private lemma ion_var_log_lambda_le (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ a b : ℝ)
    (hab : a ≤ b) :
    ∫ t in a..b, |deriv (Real.log ∘ symmLambda (ionM p k ξ) (ionP p k ξ)) t| ≤
      Real.log (ionLambdaUpperC p) := by
  have hpi := Real.pi_pos.le
  have hm := p.hm_pos.le
  have hT := p.hT_pos.le
  set a₁ : ℝ := 2 * p.m_pos * (k : ℝ) ^ 2 / p.T_pos
  set a₂ : ℝ := 4 * Real.pi * p.e ^ 2 / p.T_pos
  set a₃ : ℝ := 4 * Real.pi * p.e ^ 2 / p.T_neg
  have hfun : (Real.log ∘ symmLambda (ionM p k ξ) (ionP p k ξ)) =
      (fun τ ↦ Real.log (Real.sqrt
        (1 + a₁ / (stripAlpha τ k ξ) ^ 2 + a₂ / (stripAlpha τ k ξ + a₃)))) := by
    ext τ; rw [Function.comp_apply, symmLambda_apply, ion_div_eq p hk ξ τ]
  have hΛ : ∀ t, 1 + a₁ / (stripAlpha t k ξ) ^ 2 + a₂ / (stripAlpha t k ξ + a₃) ≤
      ionLambdaUpperC p := fun t ↦ by
    have hb := (ion_lambda_sq_bounds p hk ξ t).2
    rw [symmLambda_apply, Real.sq_sqrt (div_pos (ionP_pos p hk ξ t) (ionM_pos p hk ξ t)).le,
      ion_div_eq p hk ξ t] at hb
    exact hb
  rw [hfun]
  exact intervalIntegral_abs_deriv_log_sqrt_inv_alpha_le hk ξ a₁ a₂ a₃ (ionLambdaUpperC p)
    a b (by positivity) (by positivity) (div_nonneg (by positivity) p.hT_neg.le) hΛ hab

/-- Uniform-in-`(k, ξ, t, s)` energy bounds for the linearized ion Euler–Poisson propagator. -/
theorem ionEnergy_bounds (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t s : ℝ) (v₀ : ℂ × ℂ) :
    ionEnergyLowerC p * ionEnergy p k ξ s v₀ ≤ ionEnergy p k ξ t (ionPropagator p k ξ t s v₀) ∧
      ionEnergy p k ξ t (ionPropagator p k ξ t s v₀) ≤
        ionEnergyUpperC p * ionEnergy p k ξ s v₀ :=
  symmEnergy_propagator_bounds (ionH_contDiff k ξ hk) (ionM_contDiff p k ξ hk)
    (ionP_contDiff p k ξ hk) (ionM_pos p hk ξ) (ionP_pos p hk ξ) sqrt_two_div_four_lt_one
    (ion_h_div_gamma_le p hk ξ) (ion_var_h_div_gamma_le p hk ξ)
    (ion_var_log_lambda_le p hk ξ) t s v₀

/-- Uniform-in-`(k, ξ, t, s)` Euclidean norm-squared bounds for the linearized ion propagator. -/
theorem ionPropagator_normSq_bounds (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t s : ℝ)
    (v₀ : ℂ × ℂ) :
    ionNormLowerC p * symmNormSq v₀ ≤ symmNormSq (ionPropagator p k ξ t s v₀) ∧
      symmNormSq (ionPropagator p k ξ t s v₀) ≤ ionNormUpperC p * symmNormSq v₀ :=
  symmPropagator_normSq_bounds (ionH_contDiff k ξ hk) (ionM_contDiff p k ξ hk)
    (ionP_contDiff p k ξ hk) (ionM_pos p hk ξ) (ionP_pos p hk ξ) (by positivity)
    sqrt_two_div_four_lt_one (ion_h_div_gamma_le p hk ξ)
    (fun τ ↦ (ion_lambda_sq_bounds p hk ξ τ).1) (fun τ ↦ (ion_lambda_sq_bounds p hk ξ τ).2)
    (ion_var_h_div_gamma_le p hk ξ) (ion_var_log_lambda_le p hk ξ) t s v₀

/-- Electron symmetrization drift coefficient `h₂(t) = (1 / 4) α⁻¹ ∂_t α`. -/
def electronH (k : ℤ) (ξ t : ℝ) : ℝ := ionH k ξ t

/-- Definitional unfolding of `electronH`. -/
theorem electronH_def (k : ℤ) (ξ t : ℝ) : electronH k ξ t = ionH k ξ t := by rfl

/-- Pointwise evaluation of `electronH`. -/
@[simp, grind =]
theorem electronH_apply (k : ℤ) (ξ t : ℝ) :
    electronH k ξ t = (-2 * (k : ℝ) * (ξ - (k : ℝ) * t)) / (4 * stripAlpha t k ξ) := by rfl

/-- Electron symmetrized mass-like coupling `m₂(t) = √(1 / m_-) α^{1/2}`. -/
def electronM (p : ElectronParams) (k : ℤ) (ξ t : ℝ) : ℝ :=
  Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ)

/-- Definitional unfolding of `electronM`. -/
theorem electronM_def (p : ElectronParams) (k : ℤ) (ξ t : ℝ) :
    electronM p k ξ t = Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Pointwise evaluation of `electronM`. -/
@[simp, grind =]
theorem electronM_apply (p : ElectronParams) (k : ℤ) (ξ t : ℝ) :
    electronM p k ξ t = Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Electron symmetrized restoring coefficient `p₂(t)`. -/
def electronP (p : ElectronParams) (k : ℤ) (ξ t : ℝ) : ℝ :=
  (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) +
    (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) +
    Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ)

/-- Definitional unfolding of `electronP`. -/
theorem electronP_def (p : ElectronParams) (k : ℤ) (ξ t : ℝ) :
    electronP p k ξ t =
      (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) +
        (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) +
        Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Pointwise evaluation of `electronP`. -/
@[simp, grind =]
theorem electronP_apply (p : ElectronParams) (k : ℤ) (ξ t : ℝ) :
    electronP p k ξ t =
      (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) +
        (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) +
        Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) := by rfl

/-- Electron `2 × 2` linear generator matrix `L_-(t)`. -/
def electronLMat (p : ElectronParams) (k : ℤ) (ξ t : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  symmGeneratorCLM (electronH k ξ) (electronM p k ξ) (electronP p k ξ) t

/-- Definitional unfolding of `electronLMat`. -/
theorem electronLMat_def (p : ElectronParams) (k : ℤ) (ξ t : ℝ) :
    electronLMat p k ξ t =
      symmGeneratorCLM (electronH k ξ) (electronM p k ξ) (electronP p k ξ) t := by rfl

/-- Pointwise application formula for `electronLMat`. -/
@[simp, grind =]
theorem electronLMat_apply (p : ElectronParams) (k : ℤ) (ξ t : ℝ) (v : ℂ × ℂ) :
    electronLMat p k ξ t v =
      (-(electronH k ξ t : ℂ) * v.1 - (electronM p k ξ t : ℂ) * v.2,
        (electronP p k ξ t : ℂ) * v.1 + (electronH k ξ t : ℂ) * v.2) := by
  exact symmGeneratorCLM_apply (electronH k ξ) (electronM p k ξ) (electronP p k ξ) t v

/-- Electron Duhamel forcing vector `M_-(t) = (0, -2 k² / α^{7/4})`. -/
def electronForcingVec (k : ℤ) (ξ t : ℝ) : ℂ × ℂ := ionForcingVec k ξ t

/-- Definitional unfolding of `electronForcingVec`. -/
theorem electronForcingVec_def (k : ℤ) (ξ t : ℝ) :
    electronForcingVec k ξ t = ionForcingVec k ξ t := by rfl

/-- Pointwise evaluation of `electronForcingVec`. -/
@[simp, grind =]
theorem electronForcingVec_apply (k : ℤ) (ξ t : ℝ) :
    electronForcingVec k ξ t =
      (0, -(((2 * (k : ℝ) ^ 2) / (stripAlpha t k ξ) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) := by rfl

/-- Electron two-parameter linear propagator `S_L^-(t, s)`. -/
def electronPropagator (p : ElectronParams) (k : ℤ) (ξ t s : ℝ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
  symmPropagator (electronH k ξ) (electronM p k ξ) (electronP p k ξ) t s

/-- Definitional unfolding of `electronPropagator`. -/
theorem electronPropagator_def (p : ElectronParams) (k : ℤ) (ξ t s : ℝ) :
    electronPropagator p k ξ t s =
      symmPropagator (electronH k ξ) (electronM p k ξ) (electronP p k ξ) t s := by rfl

/-- Electron symmetrized energy `ℰ_-(t, v)`. -/
def electronEnergy (p : ElectronParams) (k : ℤ) (ξ t : ℝ) (v : ℂ × ℂ) : ℝ :=
  symmEnergy (electronH k ξ) (electronM p k ξ) (electronP p k ξ) t v

/-- Definitional unfolding of `electronEnergy`. -/
theorem electronEnergy_def (p : ElectronParams) (k : ℤ) (ξ t : ℝ) (v : ℂ × ℂ) :
    electronEnergy p k ξ t v =
      symmEnergy (electronH k ξ) (electronM p k ξ) (electronP p k ξ) t v := by rfl

/-- Uniform upper bound `Λ_- = 1 + 4π e² + 2 m_-` on `(λ_-)^2`. -/
def electronLambdaUpperC (p : ElectronParams) : ℝ :=
  1 + 4 * Real.pi * p.e ^ 2 + 2 * p.m_neg

/-- Definitional unfolding of `electronLambdaUpperC`. -/
theorem electronLambdaUpperC_def (p : ElectronParams) :
    electronLambdaUpperC p = 1 + 4 * Real.pi * p.e ^ 2 + 2 * p.m_neg := by rfl

/-- Explicit exponent `(1 - √2 / 4)⁻¹ * ((7 / 2) √2 + log Λ_-)` for electron energy bounds. -/
def electronExponentC (p : ElectronParams) : ℝ :=
  (1 - Real.sqrt 2 / 4)⁻¹ * ((7 / 2 : ℝ) * Real.sqrt 2 + Real.log (electronLambdaUpperC p))

/-- Definitional unfolding of `electronExponentC`. -/
theorem electronExponentC_def (p : ElectronParams) :
    electronExponentC p =
      (1 - Real.sqrt 2 / 4)⁻¹ *
        ((7 / 2 : ℝ) * Real.sqrt 2 + Real.log (electronLambdaUpperC p)) := by rfl

/-- Uniform lower constant `C_{1,-}` for `electronEnergy_bounds`. -/
def electronEnergyLowerC (p : ElectronParams) : ℝ := Real.exp (-electronExponentC p)

/-- Definitional unfolding of `electronEnergyLowerC`. -/
theorem electronEnergyLowerC_def (p : ElectronParams) :
    electronEnergyLowerC p = Real.exp (-electronExponentC p) := by rfl

/-- Uniform upper constant `C_{1,-}^δ` for `electronEnergy_bounds`. -/
def electronEnergyUpperC (p : ElectronParams) : ℝ := Real.exp (electronExponentC p)

/-- Definitional unfolding of `electronEnergyUpperC`. -/
theorem electronEnergyUpperC_def (p : ElectronParams) :
    electronEnergyUpperC p = Real.exp (electronExponentC p) := by rfl

/-- Uniform lower constant `C_{2,-}` for `electronPropagator_normSq_bounds`. -/
def electronNormLowerC (p : ElectronParams) : ℝ :=
  (electronLambdaUpperC p)⁻¹ * ((1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4)) *
    Real.exp (-electronExponentC p)

/-- Definitional unfolding of `electronNormLowerC`. -/
theorem electronNormLowerC_def (p : ElectronParams) :
    electronNormLowerC p =
      (electronLambdaUpperC p)⁻¹ * ((1 - Real.sqrt 2 / 4) / (1 + Real.sqrt 2 / 4)) *
        Real.exp (-electronExponentC p) := by rfl

/-- Uniform upper constant `C_{2,-}^δ` for `electronPropagator_normSq_bounds`. -/
def electronNormUpperC (p : ElectronParams) : ℝ :=
  electronLambdaUpperC p * ((1 + Real.sqrt 2 / 4) / (1 - Real.sqrt 2 / 4)) *
    Real.exp (electronExponentC p)

/-- Definitional unfolding of `electronNormUpperC`. -/
theorem electronNormUpperC_def (p : ElectronParams) :
    electronNormUpperC p =
      electronLambdaUpperC p * ((1 + Real.sqrt 2 / 4) / (1 - Real.sqrt 2 / 4)) *
        Real.exp (electronExponentC p) := by rfl

theorem electronLambdaUpperC_ge_one (p : ElectronParams) : 1 ≤ electronLambdaUpperC p := by
  have hpi := Real.pi_pos.le
  unfold electronLambdaUpperC
  have h1 : 0 ≤ 4 * Real.pi * p.e ^ 2 := by positivity
  have h2 : 0 ≤ 2 * p.m_neg := by linarith [p.hm_neg]
  linarith

theorem electronEnergyLowerC_pos (p : ElectronParams) : 0 < electronEnergyLowerC p :=
  Real.exp_pos _
theorem electronEnergyUpperC_pos (p : ElectronParams) : 0 < electronEnergyUpperC p :=
  Real.exp_pos _

theorem electronNormLowerC_pos (p : ElectronParams) : 0 < electronNormLowerC p := by
  have h1 : 0 < electronLambdaUpperC p := zero_lt_one.trans_le (electronLambdaUpperC_ge_one p)
  have h2 : 0 < 1 - Real.sqrt 2 / 4 := sub_pos.2 sqrt_two_div_four_lt_one
  have h3 : 0 < 1 + Real.sqrt 2 / 4 := by positivity
  unfold electronNormLowerC; positivity

theorem electronNormUpperC_pos (p : ElectronParams) : 0 < electronNormUpperC p := by
  have h1 : 0 < electronLambdaUpperC p := zero_lt_one.trans_le (electronLambdaUpperC_ge_one p)
  have h2 : 0 < 1 - Real.sqrt 2 / 4 := sub_pos.2 sqrt_two_div_four_lt_one
  have h3 : 0 < 1 + Real.sqrt 2 / 4 := by positivity
  unfold electronNormUpperC; positivity

private lemma electronM_pos (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    0 < electronM p k ξ t := by
  rw [electronM_apply]
  exact mul_pos (Real.sqrt_pos.2 (one_div_pos.2 p.hm_neg)) (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ))

private lemma electronP_pos (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    0 < electronP p k ξ t := by
  have hpi := Real.pi_pos.le
  have hα := stripAlpha_pos t hk ξ
  rw [electronP_apply]
  have h1 : 0 ≤ (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) := by
    positivity
  have h2 : 0 ≤ (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
      (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) := by positivity
  have h3 : 0 < Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) :=
    mul_pos (Real.sqrt_pos.2 (one_div_pos.2 p.hm_neg)) (Real.sqrt_pos.2 hα)
  linarith

private lemma electronM_contDiff (p : ElectronParams) (k : ℤ) (ξ : ℝ) (hk : k ≠ 0) :
    ContDiff ℝ 1 (electronM p k ξ) :=
  contDiff_const.mul ((contDiff_stripAlpha k ξ).sqrt (fun t ↦ (stripAlpha_pos t hk ξ).ne'))

private lemma electronP_contDiff (p : ElectronParams) (k : ℤ) (ξ : ℝ) (hk : k ≠ 0) :
    ContDiff ℝ 1 (electronP p k ξ) := by
  have hpi := Real.pi_pos.le
  have hα := contDiff_stripAlpha k ξ
  have hsq := hα.sqrt (fun t ↦ (stripAlpha_pos t hk ξ).ne')
  have h1 : ContDiff ℝ 1 (fun t ↦
      (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ))) :=
    contDiff_const.div (contDiff_const.mul hsq) (fun t ↦
      mul_ne_zero (Real.sqrt_pos.2 p.hm_neg).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne')
  have h2 : ContDiff ℝ 1 (fun t ↦
      (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) / (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ))) :=
    contDiff_const.div (hα.mul hsq) (fun t ↦
      mul_ne_zero (stripAlpha_pos t hk ξ).ne' (Real.sqrt_pos.2 (stripAlpha_pos t hk ξ)).ne')
  exact (h1.add h2).add (contDiff_const.mul hsq)

private lemma electron_mul_eq (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    electronM p k ξ t * electronP p k ξ t =
      4 * Real.pi * p.e ^ 2 / p.m_neg + 2 * (k : ℝ) ^ 2 / stripAlpha t k ξ +
        stripAlpha t k ξ / p.m_neg := by
  have hα := stripAlpha_pos t hk ξ
  have hm := p.hm_neg
  have hsq_inv : Real.sqrt (1 / p.m_neg) / Real.sqrt p.m_neg = 1 / p.m_neg := by
    rw [← Real.sqrt_div (one_div_nonneg.2 hm.le)]
    have : (1 / p.m_neg) / p.m_neg = (1 / p.m_neg) ^ 2 := by field_simp [hm.ne']
    rw [this, Real.sqrt_sq (one_div_nonneg.2 hm.le)]
  have hsq_one : Real.sqrt (1 / p.m_neg) * Real.sqrt p.m_neg = 1 := by
    rw [← Real.sqrt_mul (one_div_nonneg.2 hm.le), one_div_mul_cancel hm.ne', Real.sqrt_one]
  have hr_ne : Real.sqrt (stripAlpha t k ξ) ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  rw [electronM_apply, electronP_apply]
  calc Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ) *
        ((4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha t k ξ)) +
          (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
            (stripAlpha t k ξ * Real.sqrt (stripAlpha t k ξ)) +
          Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha t k ξ))
      = 4 * Real.pi * p.e ^ 2 * (Real.sqrt (1 / p.m_neg) / Real.sqrt p.m_neg) *
          (Real.sqrt (stripAlpha t k ξ) / Real.sqrt (stripAlpha t k ξ)) +
        (Real.sqrt (1 / p.m_neg) * Real.sqrt p.m_neg) * (2 * (k : ℝ) ^ 2 / stripAlpha t k ξ) *
          (Real.sqrt (stripAlpha t k ξ) / Real.sqrt (stripAlpha t k ξ)) +
        Real.sqrt (1 / p.m_neg) ^ 2 * Real.sqrt (stripAlpha t k ξ) ^ 2 := by ring
    _ = 4 * Real.pi * p.e ^ 2 / p.m_neg + 2 * (k : ℝ) ^ 2 / stripAlpha t k ξ +
          stripAlpha t k ξ / p.m_neg := by
        rw [hsq_inv, hsq_one, Real.sq_sqrt (one_div_nonneg.2 hm.le), Real.sq_sqrt hα.le,
          div_self hr_ne]; ring

private lemma electron_div_eq (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    electronP p k ξ t / electronM p k ξ t =
      1 + 2 * p.m_neg * (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2 +
        4 * Real.pi * p.e ^ 2 / stripAlpha t k ξ := by
  have hM := electronM_pos p hk ξ t
  have hα := stripAlpha_pos t hk ξ
  have heq : electronP p k ξ t / electronM p k ξ t =
      (electronM p k ξ t * electronP p k ξ t) / (electronM p k ξ t) ^ 2 := by field_simp [hM.ne']
  rw [heq, electron_mul_eq p hk ξ t, electronM_apply, mul_pow,
    Real.sq_sqrt (one_div_nonneg.2 p.hm_neg.le), Real.sq_sqrt hα.le]
  field_simp [p.hm_neg.ne', hα.ne']; ring

private lemma electron_h_div_gamma_le (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    |electronH k ξ t| / symmGamma (electronM p k ξ) (electronP p k ξ) t ≤ Real.sqrt 2 / 4 := by
  refine abs_ionH_div_gamma_le hk ξ t (electronM_pos p hk ξ t) (electronP_pos p hk ξ t) ?_
  have hpi := Real.pi_pos.le
  have hm := p.hm_neg.le
  have hα := stripAlpha_pos t hk ξ
  rw [symmGamma_apply, Real.sq_sqrt (mul_pos (electronM_pos p hk ξ t)
    (electronP_pos p hk ξ t)).le, electron_mul_eq p hk ξ t]
  have ha : 0 ≤ 4 * Real.pi * p.e ^ 2 / p.m_neg := by positivity
  have hb : 0 ≤ stripAlpha t k ξ / p.m_neg := div_nonneg hα.le hm
  linarith

private lemma electron_lambda_sq_bounds (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    1 ≤ (symmLambda (electronM p k ξ) (electronP p k ξ) t) ^ 2 ∧
      (symmLambda (electronM p k ξ) (electronP p k ξ) t) ^ 2 ≤ electronLambdaUpperC p := by
  have hpi := Real.pi_pos.le
  have hm := p.hm_neg.le
  have hα1 : 1 ≤ stripAlpha t k ξ := stripAlpha_ge_one t hk ξ
  have hα_pos : 0 < stripAlpha t k ξ := zero_lt_one.trans_le hα1
  rw [symmLambda_apply, Real.sq_sqrt (div_pos (electronP_pos p hk ξ t)
    (electronM_pos p hk ξ t)).le, electron_div_eq p hk ξ t]
  have h1 : 0 ≤ 2 * p.m_neg * (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2 := by positivity
  have h2 : 0 ≤ 4 * Real.pi * p.e ^ 2 / stripAlpha t k ξ := by positivity
  constructor
  · linarith
  · have hk_le : (k : ℝ) ^ 2 ≤ stripAlpha t k ξ := sq_le_stripAlpha t k ξ
    have ha : 2 * p.m_neg * (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2 ≤ 2 * p.m_neg := by
      calc 2 * p.m_neg * (k : ℝ) ^ 2 / (stripAlpha t k ξ) ^ 2
          ≤ 2 * p.m_neg * stripAlpha t k ξ / (stripAlpha t k ξ) ^ 2 := by gcongr
        _ = (2 * p.m_neg) / stripAlpha t k ξ := by field_simp [hα_pos.ne']
        _ ≤ (2 * p.m_neg) / 1 := by gcongr
        _ = 2 * p.m_neg := div_one _
    have hb : 4 * Real.pi * p.e ^ 2 / stripAlpha t k ξ ≤ 4 * Real.pi * p.e ^ 2 := by
      calc 4 * Real.pi * p.e ^ 2 / stripAlpha t k ξ
          ≤ (4 * Real.pi * p.e ^ 2) / 1 := by gcongr
        _ = 4 * Real.pi * p.e ^ 2 := div_one _
    unfold electronLambdaUpperC; linarith

private lemma electron_var_h_div_gamma_le (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ a b : ℝ)
    (hab : a ≤ b) :
    ∫ t in a..b,
        |deriv (fun τ ↦ electronH k ξ τ / symmGamma (electronM p k ξ) (electronP p k ξ) τ) t| ≤
      (7 / 2 : ℝ) * Real.sqrt 2 := by
  have hpi := Real.pi_pos.le
  have hm := p.hm_neg.le
  set A := stripAlphaPoly k ξ
  set R : Polynomial ℝ := 1
  set S : Polynomial ℝ := A * (Polynomial.C (2 * (k : ℝ) ^ 2) +
    Polynomial.C (4 * Real.pi * p.e ^ 2 / p.m_neg) * A + Polynomial.C (1 / p.m_neg) * A ^ 2)
  have hA_deg : A.natDegree ≤ 2 := stripAlphaPoly_natDegree_le k ξ
  have hR_deg : R.natDegree ≤ 0 := by dsimp [R]; simp
  have hS_deg : S.natDegree ≤ 6 := by
    have hmul : S.natDegree ≤ A.natDegree + (Polynomial.C (2 * (k : ℝ) ^ 2) +
        Polynomial.C (4 * Real.pi * p.e ^ 2 / p.m_neg) * A +
        Polynomial.C (1 / p.m_neg) * A ^ 2).natDegree :=
      Polynomial.natDegree_mul_le
    have hA2 : (A ^ 2).natDegree ≤ 4 := le_trans Polynomial.natDegree_pow_le (by omega)
    have hq_deg : (Polynomial.C (2 * (k : ℝ) ^ 2) +
        Polynomial.C (4 * Real.pi * p.e ^ 2 / p.m_neg) * A +
        Polynomial.C (1 / p.m_neg) * A ^ 2).natDegree ≤ 4 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · refine le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (by rw [Polynomial.natDegree_C]; omega) ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_; rw [Polynomial.natDegree_C]; omega
      · refine le_trans Polynomial.natDegree_mul_le ?_; rw [Polynomial.natDegree_C]; omega
    omega
  have hA_eval : ∀ t, A.eval t = stripAlpha t k ξ := stripAlphaPoly_eval k ξ
  have hR_pos : ∀ t, 0 < R.eval t := fun _ ↦ by dsimp [R]; simp
  have hS_pos : ∀ t, 0 < S.eval t := fun t ↦ by
    dsimp [S]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, hA_eval t]
    have hα := stripAlpha_pos t hk ξ
    have hk2 : 0 < (k : ℝ) ^ 2 := sq_pos_iff.2 (Int.cast_ne_zero.2 hk)
    have h1 : 0 ≤ 4 * Real.pi * p.e ^ 2 / p.m_neg * stripAlpha t k ξ := by positivity
    have h2 : 0 ≤ 1 / p.m_neg * stripAlpha t k ξ ^ 2 := by positivity
    exact mul_pos hα (by linarith)
  have hfun_eq : ∀ t,
      electronH k ξ t / symmGamma (electronM p k ξ) (electronP p k ξ) t =
        ((Polynomial.derivative A).eval t / 4) * Real.sqrt (R.eval t) / Real.sqrt (S.eval t) := by
    intro t
    have hα := stripAlpha_pos t hk ξ
    have hS := hS_pos t
    have hgam_eq : symmGamma (electronM p k ξ) (electronP p k ξ) t =
        Real.sqrt (S.eval t) / stripAlpha t k ξ := by
      have hsq : (symmGamma (electronM p k ξ) (electronP p k ξ) t) ^ 2 =
          S.eval t / stripAlpha t k ξ ^ 2 := by
        rw [symmGamma_apply, Real.sq_sqrt (mul_pos (electronM_pos p hk ξ t)
          (electronP_pos p hk ξ t)).le, electron_mul_eq p hk ξ t]
        dsimp [S]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, hA_eval t]
        field_simp [hα.ne', p.hm_neg.ne']; ring
      have hdiv_sq : (Real.sqrt (S.eval t) / stripAlpha t k ξ) ^ 2 =
          S.eval t / stripAlpha t k ξ ^ 2 := by rw [div_pow, Real.sq_sqrt hS.le]
      have hgam_pos := symmGamma_pos (electronM_pos p hk ξ t) (electronP_pos p hk ξ t)
      rw [← Real.sqrt_sq hgam_pos.le, hsq, ← hdiv_sq,
        Real.sqrt_sq (div_pos (Real.sqrt_pos.2 hS) hα).le]
    rw [electronH, ionH_apply, stripAlphaPoly_deriv_eval, hgam_eq]
    have hR1 : R.eval t = 1 := by dsimp [R]; simp
    rw [hR1, Real.sqrt_one, mul_one]
    field_simp [hα.ne', (Real.sqrt_pos.2 hS).ne']
  have hf_bd : ∀ t, |((Polynomial.derivative A).eval t / 4) * Real.sqrt (R.eval t) /
      Real.sqrt (S.eval t)| ≤ Real.sqrt 2 / 4 := fun t ↦ by
    rw [← hfun_eq t]
    have hgam_pos := symmGamma_pos (electronM_pos p hk ξ t) (electronP_pos p hk ξ t)
    simpa only [abs_div, abs_of_pos hgam_pos] using electron_h_div_gamma_le p hk ξ t
  have hmain := intervalIntegral_abs_deriv_alpha_mul_sqrt_div_sqrt_le (dR := 0) (dS := 6)
    hA_deg hR_deg hS_deg hR_pos hS_pos (by positivity) hab hf_bd
  rw [show (fun τ ↦ electronH k ξ τ / symmGamma (electronM p k ξ) (electronP p k ξ) τ) =
      (fun τ ↦ ((Polynomial.derivative A).eval τ / 4) * Real.sqrt (R.eval τ) /
        Real.sqrt (S.eval τ)) from funext hfun_eq]
  refine hmain.trans_eq ?_
  push_cast; ring

private lemma electron_var_log_lambda_le (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ a b : ℝ)
    (hab : a ≤ b) :
    ∫ t in a..b, |deriv (Real.log ∘ symmLambda (electronM p k ξ) (electronP p k ξ)) t| ≤
      Real.log (electronLambdaUpperC p) := by
  have hpi := Real.pi_pos.le
  have hm := p.hm_neg.le
  set a₁ : ℝ := 2 * p.m_neg * (k : ℝ) ^ 2
  set a₂ : ℝ := 4 * Real.pi * p.e ^ 2
  have hfun : (Real.log ∘ symmLambda (electronM p k ξ) (electronP p k ξ)) =
      (fun τ ↦ Real.log (Real.sqrt
        (1 + a₁ / (stripAlpha τ k ξ) ^ 2 + a₂ / (stripAlpha τ k ξ + 0)))) := by
    ext τ; rw [Function.comp_apply, symmLambda_apply, electron_div_eq p hk ξ τ, add_zero]
  have hΛ : ∀ t, 1 + a₁ / (stripAlpha t k ξ) ^ 2 + a₂ / (stripAlpha t k ξ + 0) ≤
      electronLambdaUpperC p := fun t ↦ by
    have hb := (electron_lambda_sq_bounds p hk ξ t).2
    rw [symmLambda_apply, Real.sq_sqrt (div_pos (electronP_pos p hk ξ t)
      (electronM_pos p hk ξ t)).le, electron_div_eq p hk ξ t] at hb
    simpa only [add_zero] using hb
  rw [hfun]
  exact intervalIntegral_abs_deriv_log_sqrt_inv_alpha_le hk ξ a₁ a₂ 0 (electronLambdaUpperC p)
    a b (by positivity) (by positivity) le_rfl hΛ hab

/-- Uniform-in-`(k, ξ, t, s)` energy bounds for the linearized electron Euler–Poisson
propagator. -/
theorem electronEnergy_bounds (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t s : ℝ) (v₀ : ℂ × ℂ) :
    electronEnergyLowerC p * electronEnergy p k ξ s v₀ ≤
        electronEnergy p k ξ t (electronPropagator p k ξ t s v₀) ∧
      electronEnergy p k ξ t (electronPropagator p k ξ t s v₀) ≤
        electronEnergyUpperC p * electronEnergy p k ξ s v₀ :=
  symmEnergy_propagator_bounds (ionH_contDiff k ξ hk) (electronM_contDiff p k ξ hk)
    (electronP_contDiff p k ξ hk) (electronM_pos p hk ξ) (electronP_pos p hk ξ)
    sqrt_two_div_four_lt_one (electron_h_div_gamma_le p hk ξ)
    (electron_var_h_div_gamma_le p hk ξ) (electron_var_log_lambda_le p hk ξ) t s v₀

/-- Uniform-in-`(k, ξ, t, s)` Euclidean norm-squared bounds for the linearized electron
propagator. -/
theorem electronPropagator_normSq_bounds (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t s : ℝ)
    (v₀ : ℂ × ℂ) :
    electronNormLowerC p * symmNormSq v₀ ≤ symmNormSq (electronPropagator p k ξ t s v₀) ∧
      symmNormSq (electronPropagator p k ξ t s v₀) ≤ electronNormUpperC p * symmNormSq v₀ :=
  symmPropagator_normSq_bounds (ionH_contDiff k ξ hk) (electronM_contDiff p k ξ hk)
    (electronP_contDiff p k ξ hk) (electronM_pos p hk ξ) (electronP_pos p hk ξ) (by positivity)
    sqrt_two_div_four_lt_one (electron_h_div_gamma_le p hk ξ)
    (fun τ ↦ (electron_lambda_sq_bounds p hk ξ τ).1)
    (fun τ ↦ (electron_lambda_sq_bounds p hk ξ τ).2)
    (electron_var_h_div_gamma_le p hk ξ) (electron_var_log_lambda_le p hk ξ) t s v₀

end IonAndElectron

/-! ### Duhamel Forcing Integral Bounds and Small-Time Nonvanishing -/

section DuhamelAndSmallTime

/-- Uniform `L¹(a..b)` bound on `2 k² / α(s, k, ξ)^{7/4}` via `arctan` comparison. -/
theorem integral_abs_two_mul_sq_div_alpha_rpow_le {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ s in a..b, (2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ) ≤
      2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ) := by
  set c : ℝ := |(k : ℝ)|
  set x₀ : ℝ := ξ / (k : ℝ)
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hc : 0 < c := abs_pos.2 hk_ne
  have hpt : ∀ s, (2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ) ≤
      (2 / c ^ (3 / 2 : ℝ)) * (1 / (1 + (s - x₀) ^ 2)) := by
    intro s
    have hα_eq : stripAlpha s k ξ = c ^ 2 * (1 + (s - x₀) ^ 2) := by
      rw [stripAlpha_apply, sq_abs]
      dsimp [x₀]
      field_simp [hk_ne]
      ring
    have hu1 : 1 ≤ 1 + (s - x₀) ^ 2 := by linarith [sq_nonneg (s - x₀)]
    have hrpow1 : (1 + (s - x₀) ^ 2) ^ (1 : ℝ) ≤ (1 + (s - x₀) ^ 2) ^ (7 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    rw [Real.rpow_one] at hrpow1
    have hmul : (stripAlpha s k ξ) ^ (7 / 4 : ℝ) =
        c ^ (7 / 2 : ℝ) * (1 + (s - x₀) ^ 2) ^ (7 / 4 : ℝ) := by
      rw [hα_eq, Real.mul_rpow (sq_nonneg c) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
      norm_num
    have hc_pow : c ^ (7 / 2 : ℝ) = c ^ (2 : ℝ) * c ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add hc]; norm_num
    rw [hmul, hc_pow, Real.rpow_two]
    have hsub : (2 * (k : ℝ) ^ 2) / (c ^ 2 * c ^ (3 / 2 : ℝ) * (1 + (s - x₀) ^ 2) ^ (7 / 4 : ℝ)) =
        (2 / c ^ (3 / 2 : ℝ)) * (1 / (1 + (s - x₀) ^ 2) ^ (7 / 4 : ℝ)) := by
      rw [← sq_abs (k : ℝ)]
      change (2 * c ^ 2) / (c ^ 2 * c ^ (3 / 2 : ℝ) * (1 + (s - x₀) ^ 2) ^ (7 / 4 : ℝ)) = _
      field_simp [hc.ne']
    rw [hsub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact one_div_le_one_div_of_le (by positivity) hrpow1
  have hf_c : Continuous (fun s ↦ (2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)) :=
    continuous_const.div
      ((continuous_stripAlpha k ξ).rpow continuous_const
        (fun s ↦ Or.inl (stripAlpha_pos s hk ξ).ne'))
      (fun s ↦ (Real.rpow_pos_of_pos (stripAlpha_pos s hk ξ) _).ne')
  have hg_c : Continuous (fun s ↦ (2 / c ^ (3 / 2 : ℝ)) * (1 / (1 + (s - x₀) ^ 2))) :=
    continuous_const.mul (continuous_const.div
      (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun s ↦ (by positivity : 1 + (s - x₀) ^ 2 ≠ 0)))
  have hmono : ∫ s in a..b, (2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ) ≤
      ∫ s in a..b, (2 / c ^ (3 / 2 : ℝ)) * (1 / (1 + (s - x₀) ^ 2)) :=
    intervalIntegral.integral_mono_on hab (hf_c.intervalIntegrable a b)
      (hg_c.intervalIntegrable a b) (fun s _ ↦ hpt s)
  have hatan_d : ∀ s, HasDerivAt (fun τ ↦ Real.arctan (τ - x₀)) (1 / (1 + (s - x₀) ^ 2)) s := by
    intro s
    have hsub : HasDerivAt (fun τ ↦ τ - x₀) 1 s := (hasDerivAt_id' s).sub_const x₀
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (s - x₀)).comp s hsub
  have hatan_int : IntervalIntegrable (fun s ↦ 1 / (1 + (s - x₀) ^ 2)) volume a b :=
    (continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun s ↦ (by positivity : 1 + (s - x₀) ^ 2 ≠ 0))).intervalIntegrable a b
  have hint_atan : ∫ s in a..b, (1 / (1 + (s - x₀) ^ 2)) =
      Real.arctan (b - x₀) - Real.arctan (a - x₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hatan_d s) hatan_int
  have hpi_bd : Real.arctan (b - x₀) - Real.arctan (a - x₀) ≤ Real.pi := by
    linarith [(Real.arctan_lt_pi_div_two (b - x₀)).le, (Real.neg_pi_div_two_lt_arctan (a - x₀)).le]
  calc ∫ s in a..b, (2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)
      ≤ ∫ s in a..b, (2 / c ^ (3 / 2 : ℝ)) * (1 / (1 + (s - x₀) ^ 2)) := hmono
    _ = (2 / c ^ (3 / 2 : ℝ)) * ∫ s in a..b, (1 / (1 + (s - x₀) ^ 2)) :=
        intervalIntegral.integral_const_mul _ _
    _ = (2 / c ^ (3 / 2 : ℝ)) * (Real.arctan (b - x₀) - Real.arctan (a - x₀)) := by rw [hint_atan]
    _ ≤ (2 / c ^ (3 / 2 : ℝ)) * Real.pi := mul_le_mul_of_nonneg_left hpi_bd (by positivity)
    _ = 2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ) := by ring

private lemma symmPropagator_duhamel_forcing_normSq_le {h m p : ℝ → ℝ} {C_hi : ℝ}
    (hh_c : Continuous h) (hm_c : Continuous m) (hp_c : Continuous p)
    (hC_nn : 0 ≤ C_hi)
    (hnorm_bd : ∀ t s v₀, symmNormSq (symmPropagator h m p t s v₀) ≤ C_hi * symmNormSq v₀)
    {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    symmNormSq (∫ s in (0 : ℝ)..t, symmPropagator h m p t s (ionForcingVec k ξ s)) ≤
      2 * C_hi * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) ^ 2 := by
  set F : ℝ → ℂ × ℂ := fun s ↦ symmPropagator h m p t s (ionForcingVec k ξ s)
  have hf_c : Continuous (ionForcingVec k ξ) := by
    refine continuous_const.prodMk (Complex.continuous_ofReal.comp ?_).neg
    exact continuous_const.div ((continuous_stripAlpha k ξ).rpow continuous_const
      (fun s ↦ Or.inl (stripAlpha_pos s hk ξ).ne'))
      (fun s ↦ (Real.rpow_pos_of_pos (stripAlpha_pos s hk ξ) _).ne')
  have hF_c : Continuous F :=
    ((continuous_symmPropagator hh_c hm_c hp_c).comp
      (continuous_const.prodMk continuous_id)).clm_apply hf_c
  have hnorm_le_sq : ∀ v : ℂ × ℂ, ‖v‖ ≤ Real.sqrt (symmNormSq v) := fun v ↦ by
    rw [Prod.norm_def, symmNormSq_apply]
    refine max_le ?_ ?_
    · calc ‖v.1‖ = Real.sqrt (‖v.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v.1)).symm
        _ ≤ Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v.2‖])
    · calc ‖v.2‖ = Real.sqrt (‖v.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v.2)).symm
        _ ≤ Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v.1‖])
  have hsq_le_norm : ∀ v : ℂ × ℂ, symmNormSq v ≤ 2 * ‖v‖ ^ 2 := fun v ↦ by
    rw [symmNormSq_apply, Prod.norm_def]
    have h1 : ‖v.1‖ ^ 2 ≤ max ‖v.1‖ ‖v.2‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
    have h2 : ‖v.2‖ ^ 2 ≤ max ‖v.1‖ ‖v.2‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
    linarith
  have hpt : ∀ s, ‖F s‖ ≤
      Real.sqrt C_hi * ((2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)) := by
    intro s
    have hα_pos := stripAlpha_pos s hk ξ
    have hfv : symmNormSq (ionForcingVec k ξ s) =
        ((2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)) ^ 2 := by
      rw [symmNormSq_apply, ionForcingVec_apply]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hα_pos _)]
      rw [abs_of_nonneg (by positivity)]
    have hF_bd : symmNormSq (F s) ≤
        C_hi * ((2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)) ^ 2 := by
      simpa only [hfv] using hnorm_bd t s (ionForcingVec k ξ s)
    calc ‖F s‖ ≤ Real.sqrt (symmNormSq (F s)) := hnorm_le_sq (F s)
      _ ≤ Real.sqrt (C_hi * ((2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hF_bd
      _ = Real.sqrt C_hi * ((2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)) := by
          rw [Real.sqrt_mul hC_nn, Real.sqrt_sq (by positivity)]
  have hg_c : Continuous (fun s ↦
      Real.sqrt C_hi * ((2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ))) :=
    continuous_const.mul (continuous_const.div ((continuous_stripAlpha k ξ).rpow continuous_const
      (fun s ↦ Or.inl (stripAlpha_pos s hk ξ).ne'))
      (fun s ↦ (Real.rpow_pos_of_pos (stripAlpha_pos s hk ξ) _).ne'))
  have hint_le : ‖∫ s in (0 : ℝ)..t, F s‖ ≤
      Real.sqrt C_hi * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) := by
    have hbound_ab : ∀ a b, a ≤ b → ‖∫ s in a..b, F s‖ ≤
        Real.sqrt C_hi * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) := by
      intro a b hab
      calc ‖∫ s in a..b, F s‖
          ≤ ∫ s in a..b, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ s in a..b, Real.sqrt C_hi * ((2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)) :=
            intervalIntegral.integral_mono_on hab (hF_c.norm.intervalIntegrable a b)
              (hg_c.intervalIntegrable a b) (fun s _ ↦ hpt s)
        _ = Real.sqrt C_hi * ∫ s in a..b, (2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Real.sqrt C_hi * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (integral_abs_two_mul_sq_div_alpha_rpow_le hk ξ hab)
              (Real.sqrt_nonneg _)
    rcases le_total 0 t with ht | ht
    · exact hbound_ab 0 t ht
    · rw [intervalIntegral.integral_symm, norm_neg]
      exact hbound_ab t 0 ht
  calc symmNormSq (∫ s in (0 : ℝ)..t, F s)
      ≤ 2 * ‖∫ s in (0 : ℝ)..t, F s‖ ^ 2 := hsq_le_norm _
    _ ≤ 2 * (Real.sqrt C_hi * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ))) ^ 2 := by
        gcongr
    _ = 2 * C_hi * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC_nn]; ring

/-- Uniform Duhamel forcing integral bound for the linearized ion propagator. -/
theorem ion_duhamel_forcing_normSq_le (p : IonParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    symmNormSq (∫ s in (0 : ℝ)..t, ionPropagator p k ξ t s (ionForcingVec k ξ s)) ≤
      2 * ionNormUpperC p * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) ^ 2 :=
  symmPropagator_duhamel_forcing_normSq_le (ionH_contDiff k ξ hk).continuous
    (ionM_contDiff p k ξ hk).continuous (ionP_contDiff p k ξ hk).continuous
    (ionNormUpperC_pos p).le (fun t' s' v₀ ↦ (ionPropagator_normSq_bounds p hk ξ t' s' v₀).2)
    hk ξ t

/-- Uniform Duhamel forcing integral bound for the linearized electron propagator. -/
theorem electron_duhamel_forcing_normSq_le (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (ξ t : ℝ) :
    symmNormSq (∫ s in (0 : ℝ)..t, electronPropagator p k ξ t s (electronForcingVec k ξ s)) ≤
      2 * electronNormUpperC p * (2 * Real.pi / |(k : ℝ)| ^ (3 / 2 : ℝ)) ^ 2 :=
  symmPropagator_duhamel_forcing_normSq_le (ionH_contDiff k ξ hk).continuous
    (electronM_contDiff p k ξ hk).continuous (electronP_contDiff p k ξ hk).continuous
    (electronNormUpperC_pos p).le
    (fun t' s' v₀ ↦ (electronPropagator_normSq_bounds p hk ξ t' s' v₀).2) hk ξ t

private lemma exists_small_time_symm_forcing_integral_pos {h m p : ℝ → ℝ}
    (hh_c : Continuous h) (hm_c : Continuous m) (hp_c : Continuous p)
    (hm0 : 0 < m 0) {k : ℤ} (hk : k ≠ 0) (ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0,
      let I := ∫ s in (0 : ℝ)..t₀, symmPropagator h m p 0 s (ionForcingVec k ξ s)
      0 < -I.1.re ∧ |I.1.re| < ε ∧ I.2.re < 0 := by
  set φ : ℝ → ℝ := fun s ↦ -(2 * (k : ℝ) ^ 2) / (stripAlpha s k ξ) ^ (7 / 4 : ℝ)
  set P : ℝ → ℂ × ℂ := fun s ↦ symmPropagator h m p 0 s (ionForcingVec k ξ s)
  have hφ_c : Continuous φ :=
    continuous_const.div ((continuous_stripAlpha k ξ).rpow continuous_const
      (fun s ↦ Or.inl (stripAlpha_pos s hk ξ).ne'))
      (fun s ↦ (Real.rpow_pos_of_pos (stripAlpha_pos s hk ξ) _).ne')
  have hφ_d : DifferentiableAt ℝ φ 0 :=
    (differentiableAt_const _).div
      (((hasDerivAt_stripAlpha 0 k ξ).differentiableAt).rpow_const
        (Or.inl (stripAlpha_pos 0 hk ξ).ne'))
      (Real.rpow_pos_of_pos (stripAlpha_pos 0 hk ξ) _).ne'
  set L_in : ℝ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.inr ℝ ℂ ℂ).comp Complex.ofRealCLM
  have hf_eq : ionForcingVec k ξ = fun s ↦ L_in (φ s) := by
    ext s
    · simp [L_in, ionForcingVec_apply]
    · simp only [L_in, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        Complex.ofRealCLM_apply, ionForcingVec_apply, φ]
      rw [neg_div, Complex.ofReal_neg]
  have hf_d : HasDerivAt (ionForcingVec k ξ) (L_in (deriv φ 0)) 0 := by
    rw [hf_eq]
    simpa using (hasDerivAt_const 0 L_in).clm_apply hφ_d.hasDerivAt
  have hS_d := hasDerivAt_symmPropagator_right hh_c hm_c hp_c 0 0
  have hP_d : HasDerivAt P
      ((-(symmPropagator h m p 0 0 * symmGeneratorCLM h m p 0)) (ionForcingVec k ξ 0) +
        symmPropagator h m p 0 0 (L_in (deriv φ 0))) 0 := hS_d.clm_apply hf_d
  have hS00 : symmPropagator h m p 0 0 = 1 := symmPropagator_self hh_c hm_c hp_c 0
  have hf_c : Continuous (ionForcingVec k ξ) := by
    rw [hf_eq]; exact L_in.continuous.comp hφ_c
  have hP_c : Continuous P :=
    ((continuous_symmPropagator hh_c hm_c hp_c).comp
      (continuous_const.prodMk continuous_id)).clm_apply hf_c
  set L₁ : (ℂ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  set L₂ : (ℂ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  set g₁ : ℝ → ℝ := fun s ↦ (P s).1.re
  set g₂ : ℝ → ℝ := fun s ↦ (P s).2.re
  have hg₁_c : Continuous g₁ := L₁.continuous.comp hP_c
  have hg₂_c : Continuous g₂ := L₂.continuous.comp hP_c
  have hg₁_0 : g₁ 0 = 0 := by
    change L₁ (P 0) = 0
    simp [P, hS00, _root_.one_apply_eq_self, L₁, ionForcingVec_apply]
  have hg₂_0 : g₂ 0 = φ 0 := by
    change L₂ (P 0) = φ 0
    simp only [P, hS00, _root_.one_apply_eq_self, L₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', Complex.reCLM_apply, ionForcingVec_apply, Complex.neg_re,
      Complex.ofReal_re, φ, neg_div]
  have hφ0_neg : φ 0 < 0 := by
    have hk2 : 0 < (k : ℝ) ^ 2 := sq_pos_iff.2 (Int.cast_ne_zero.2 hk)
    have hα0 := Real.rpow_pos_of_pos (stripAlpha_pos 0 hk ξ) (7 / 4 : ℝ)
    dsimp [φ]; exact div_neg_of_neg_of_pos (by linarith) hα0
  set d₁ : ℝ := m 0 * φ 0
  have hd₁_neg : d₁ < 0 := mul_neg_of_pos_of_neg hm0 hφ0_neg
  have hg₁_d : HasDerivAt g₁ d₁ 0 := by
    have hcomp : HasDerivAt (fun s ↦ L₁ (P s)) _ 0 := (hasDerivAt_const 0 L₁).clm_apply hP_d
    refine hcomp.congr_deriv ?_
    simp only [hS00, zero_apply, zero_add, neg_apply, mul_apply_eq_comp,
      _root_.one_apply_eq_self, L₁, L_in, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.inr_apply, Complex.reCLM_apply,
      Complex.ofRealCLM_apply, symmGeneratorCLM_apply, ionForcingVec_apply, mul_zero, zero_sub,
      neg_neg, Prod.fst_add, Prod.fst_neg, φ, d₁, neg_div]
    rw [Complex.add_re, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.zero_re, add_zero]
  have hslope := hg₁_d.tendsto_slope_zero_right
  have hδ₁ : ∃ δ₁ > 0, ∀ s ∈ Set.Ioo 0 δ₁, s⁻¹ * g₁ s < d₁ / 2 := by
    have hlt : d₁ < d₁ / 2 := by linarith
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (g₁ (0 + s) - g₁ 0) ∈ Set.Iio (d₁ / 2) :=
      hslope (Iio_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ₁, hδ₁_pos, hδ₁_mem⟩
    refine ⟨δ₁, hδ₁_pos, fun s hs ↦ ?_⟩
    have hdist : dist s 0 < δ₁ := by simpa [Real.dist_eq, abs_of_pos hs.1] using hs.2
    have hm_s := hδ₁_mem hdist hs.1
    simpa [hg₁_0, zero_add, smul_eq_mul] using hm_s
  have hδ₂ : ∃ δ₂ > 0, ∀ s, |s| < δ₂ → |g₁ s| < 1 := by
    have hc := Metric.continuousAt_iff.1 (hg₁_c.continuousAt (x := 0)) 1 zero_lt_one
    rcases hc with ⟨δ₂, hδ₂_pos, hδ₂_mem⟩
    refine ⟨δ₂, hδ₂_pos, fun s hs ↦ ?_⟩
    simpa [Real.dist_eq, hg₁_0] using hδ₂_mem (by simpa [Real.dist_eq] using hs)
  have hδ₃ : ∃ δ₃ > 0, ∀ s, |s| < δ₃ → g₂ s < φ 0 / 2 := by
    have hc := Metric.continuousAt_iff.1 (hg₂_c.continuousAt (x := 0)) (-(φ 0) / 2) (by linarith)
    rcases hc with ⟨δ₃, hδ₃_pos, hδ₃_mem⟩
    refine ⟨δ₃, hδ₃_pos, fun s hs ↦ ?_⟩
    have hd := hδ₃_mem (by simpa [Real.dist_eq] using hs)
    rw [Real.dist_eq, hg₂_0, abs_lt] at hd
    linarith [hd.2]
  rcases hδ₁ with ⟨δ₁, hδ₁_pos, h_slope⟩
  rcases hδ₂ with ⟨δ₂, hδ₂_pos, h_g1⟩
  rcases hδ₃ with ⟨δ₃, hδ₃_pos, h_g2⟩
  set t₀ : ℝ := min (min δ₁ δ₂) (min δ₃ ε) / 2
  have hmin_pos : 0 < min (min δ₁ δ₂) (min δ₃ ε) :=
    lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos hε)
  have ht₀_pos : 0 < t₀ := half_pos hmin_pos
  have ht₀_lt_min : t₀ < min (min δ₁ δ₂) (min δ₃ ε) := by dsimp [t₀]; linarith
  have ht₀_lt_1 : t₀ < δ₁ :=
    ht₀_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht₀_lt_2 : t₀ < δ₂ :=
    ht₀_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht₀_lt_3 : t₀ < δ₃ :=
    ht₀_lt_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht₀_lt_eps : t₀ < ε :=
    ht₀_lt_min.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨t₀, ht₀_pos, ?_⟩
  have hI1 : (∫ s in (0 : ℝ)..t₀, P s).1.re = ∫ s in (0 : ℝ)..t₀, g₁ s := by
    change L₁ (∫ s in (0 : ℝ)..t₀, P s) = ∫ s in (0 : ℝ)..t₀, L₁ (P s)
    exact (L₁.intervalIntegral_comp_comm (hP_c.intervalIntegrable 0 t₀)).symm
  have hI2 : (∫ s in (0 : ℝ)..t₀, P s).2.re = ∫ s in (0 : ℝ)..t₀, g₂ s := by
    change L₂ (∫ s in (0 : ℝ)..t₀, P s) = ∫ s in (0 : ℝ)..t₀, L₂ (P s)
    exact (L₂.intervalIntegral_comp_comm (hP_c.intervalIntegrable 0 t₀)).symm
  have hg1_neg : ∫ s in (0 : ℝ)..t₀, g₁ s < 0 := by
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t₀, g₁ s ≤ (d₁ / 2) * s := by
      intro s hs
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · simp [hg₁_0]
      · have hs_lt : s < δ₁ := hs.2.trans_lt ht₀_lt_1
        have hsp := h_slope s ⟨hs_pos, hs_lt⟩
        have hmul := mul_lt_mul_of_pos_left hsp hs_pos
        rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
        linarith
    have hmono : ∫ s in (0 : ℝ)..t₀, g₁ s ≤ ∫ s in (0 : ℝ)..t₀, (d₁ / 2) * s :=
      intervalIntegral.integral_mono_on (μ := volume) ht₀_pos.le
        (hg₁_c.intervalIntegrable 0 t₀)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 t₀) hpt
    have hint : ∫ s in (0 : ℝ)..t₀, (d₁ / 2) * s = (d₁ / 4) * t₀ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    rw [hint] at hmono
    have hrhs : (d₁ / 4) * t₀ ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos ht₀_pos)
    linarith
  have hg1_abs : |∫ s in (0 : ℝ)..t₀, g₁ s| < ε := by
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t₀, |g₁ s| ≤ (1 : ℝ) := fun s hs ↦
      (h_g1 s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt ht₀_lt_2)).le
    have hnorm : |∫ s in (0 : ℝ)..t₀, g₁ s| ≤ ∫ s in (0 : ℝ)..t₀, |g₁ s| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := g₁) ht₀_pos.le
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht₀_pos.le
      (hg₁_c.abs.intervalIntegrable 0 t₀) (continuous_const.intervalIntegrable 0 t₀) hpt
    have hint : ∫ _ in (0 : ℝ)..t₀, (1 : ℝ) = t₀ := by simp
    rw [hint] at hmono
    linarith
  have hg2_neg : ∫ s in (0 : ℝ)..t₀, g₂ s < 0 := by
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t₀, g₂ s ≤ φ 0 / 2 := fun s hs ↦
      (h_g2 s (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt ht₀_lt_3)).le
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht₀_pos.le
      (hg₂_c.intervalIntegrable 0 t₀) (continuous_const.intervalIntegrable 0 t₀) hpt
    have hint : ∫ _ in (0 : ℝ)..t₀, (φ 0 / 2) = (φ 0 / 2) * t₀ := by
      simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hint] at hmono
    have hrhs : (φ 0 / 2) * t₀ < 0 := mul_neg_of_neg_of_pos (by linarith) ht₀_pos
    linarith
  dsimp only
  rw [hI1, hI2]
  exact ⟨neg_pos.2 hg1_neg, hg1_abs, hg2_neg⟩

/-- Small-time nonvanishing witness with arbitrary positive bound `ε` on `|I.1.re|` for the ion
backward-propagated forcing integral. -/
theorem exists_small_time_ion_forcing_integral_bound (p : IonParams) {k : ℤ} (hk : k ≠ 0)
    (ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0,
      let I := ∫ s in (0 : ℝ)..t₀, ionPropagator p k ξ 0 s (ionForcingVec k ξ s)
      0 < -I.1.re ∧ |I.1.re| < ε ∧ I.2.re < 0 :=
  exists_small_time_symm_forcing_integral_pos (ionH_contDiff k ξ hk).continuous
    (ionM_contDiff p k ξ hk).continuous (ionP_contDiff p k ξ hk).continuous
    (ionM_pos p hk ξ 0) hk ξ hε

/-- Small-time nonvanishing witness for the ion backward-propagated forcing integral. -/
theorem exists_small_time_ion_forcing_integral_pos (p : IonParams) {k : ℤ} (hk : k ≠ 0)
    (ξ : ℝ) :
    ∃ t₀ > 0,
      let I := ∫ s in (0 : ℝ)..t₀, ionPropagator p k ξ 0 s (ionForcingVec k ξ s)
      0 < -I.1.re ∧ |I.1.re| < 1 / 2 ∧ I.2.re < 0 :=
  exists_small_time_ion_forcing_integral_bound p hk ξ (by norm_num)

/-- Small-time nonvanishing witness with arbitrary positive bound `ε` on `|I.1.re|` for the
electron backward-propagated forcing integral. -/
theorem exists_small_time_electron_forcing_integral_bound (p : ElectronParams) {k : ℤ}
    (hk : k ≠ 0) (ξ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0,
      let I := ∫ s in (0 : ℝ)..t₀, electronPropagator p k ξ 0 s (electronForcingVec k ξ s)
      0 < -I.1.re ∧ |I.1.re| < ε ∧ I.2.re < 0 :=
  exists_small_time_symm_forcing_integral_pos (ionH_contDiff k ξ hk).continuous
    (electronM_contDiff p k ξ hk).continuous (electronP_contDiff p k ξ hk).continuous
    (electronM_pos p hk ξ 0) hk ξ hε

/-- Small-time nonvanishing witness for the electron backward-propagated forcing integral. -/
theorem exists_small_time_electron_forcing_integral_pos (p : ElectronParams) {k : ℤ}
    (hk : k ≠ 0) (ξ : ℝ) :
    ∃ t₀ > 0,
      let I := ∫ s in (0 : ℝ)..t₀, electronPropagator p k ξ 0 s (electronForcingVec k ξ s)
      0 < -I.1.re ∧ |I.1.re| < 1 / 2 ∧ I.2.re < 0 :=
  exists_small_time_electron_forcing_integral_bound p hk ξ (by norm_num)

end DuhamelAndSmallTime

end Papers.arxiv_2401_17102

end
