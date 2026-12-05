module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_08642.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Hilbert Space Projection Method of Prediction for Periodically Correlated Increment Processes

Formalizes the infinite-horizon Hilbert space projection theory (Section 3, Part B) of Maksym Luz
and Mikhail Moklyachuk, *Prediction problem for continuous time stochastic processes with
periodically correlated increments observed with noise*, `arXiv:2401.08642v1`
(`main.tex`, L665–855, Appendix L2292–2428), on `HVec ι` and
`Lp ℂ 2 μ`.

## Main declarations

- **Spectral MSE, admissibility & Fourier block operators**: `combinedDensity`, `mseIntegrand`,
  `predictionMSE`, `IsOrthogonalToPast`, `IsPastAdmissible`, `pBlock`, `tBlock`, `qBlock`,
  `seqPairing`, `trigSeries`, `trigPoly` (with exported `_def` and `_iff` rewrite lemmas).
- **Stochastic-to-spectral Hilbert isometry**: `isPastAdmissible_of_neg_finset`,
  `remark_3_1_stochastic_mse_eq_spectral`.
- **Optimal spectral characteristic & infinite-horizon MSE**: `optimalSpectralChar`, `cFRes`,
  `cGRes`, `predictionMSE_integrand_optimal_eq`, `theorem_3_1_isOrthogonalToPast`,
  `theorem_3_1_isPastAdmissible`, `theorem_3_1_mse_integral_eq`, `theorem_3_1_mse_operator_eq`,
  `theorem_3_1_pythagorean_optimality`.

Signal/noise component separation (Corollary 3.1) and the `HVec (Fin 2)` counterexample for the
printed `4n` vs `4d` exponent in Theorem 3.1 live in `ComponentProjection.lean`.

## Source correspondence

Cites `main.tex` (`arXiv:2401.08642v1`):
`\label{classical_extrapolation_e_n_c}`, `\label{umova11_e_n_c}`, `\label{otsinka_A_e_n_c}`
(L672–716); `\label{coeff a_mu_e_n_c}`, `\label{thm1_e_n_c}`, `\label{spectr_A_e_n_c}`,
`\label{pohybkaA_e_n_c}` (L717–828, Appendix L2292–2428).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open MeasureTheory Complex Filter InnerProductSpace
open scoped ComplexConjugate

/-! ### 1. Spectral MSE Functional, Admissibility, and Fourier Block Operators -/

/-- Combined observation spectral density `f(ω) + ω^{2d} g(ω)`. -/
def combinedDensity {ι : Type*} (d : ℕ) (f g : ℝ → HOp ι) (ω : ℝ) : HOp ι :=
  f ω + ((ω : ℂ) ^ (2 * d)) • g ω

theorem combinedDensity_def {ι : Type*} (d : ℕ) (f g : ℝ → HOp ι) (ω : ℝ) :
    combinedDensity d f g ω = f ω + ((ω : ℂ) ^ (2 * d)) • g ω := by rfl

/-- Pointwise spectral mean-square error integrand at frequency `ω`. -/
def mseIntegrand {ι : Type*} (d τ : ℕ) (f g : ℝ → HOp ι) (B A h : ℝ → HVec ι) (ω : ℝ) : ℝ :=
  (spectralPairing (f ω) (incFactor d τ ω • B ω - h ω) (incFactor d τ ω • B ω - h ω) +
    spectralPairing (g ω) ((I * ω) ^ d • (incFactor d τ ω • B ω - h ω) - A ω)
      ((I * ω) ^ d • (incFactor d τ ω • B ω - h ω) - A ω)).re

theorem mseIntegrand_def {ι : Type*} (d τ : ℕ) (f g : ℝ → HOp ι) (B A h : ℝ → HVec ι) (ω : ℝ) :
    mseIntegrand d τ f g B A h ω =
      (spectralPairing (f ω) (incFactor d τ ω • B ω - h ω) (incFactor d τ ω • B ω - h ω) +
        spectralPairing (g ω) ((I * ω) ^ d • (incFactor d τ ω • B ω - h ω) - A ω)
          ((I * ω) ^ d • (incFactor d τ ω • B ω - h ω) - A ω)).re := by rfl

/-- Spectral mean-square prediction error functional `Δ(f, g; h)` on `[-π, π]`. -/
def predictionMSE {ι : Type*} (d τ : ℕ) (f g : ℝ → HOp ι) (B A h : ℝ → HVec ι) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, mseIntegrand d τ f g B A h ω

theorem predictionMSE_def {ι : Type*} (d τ : ℕ) (f g : ℝ → HOp ι) (B A h : ℝ → HVec ι) :
    predictionMSE d τ f g B A h =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, mseIntegrand d τ f g B A h ω := by rfl

/-- Orthogonality of the estimation error residual to the past observation subspace (`j < 0`). -/
def IsOrthogonalToPast {ι : Type*} (d τ : ℕ) (f g : ℝ → HOp ι) (B A h : ℝ → HVec ι) : Prop :=
  ∀ j : ℤ, j < 0 →
    IntervalIntegrable (fun ω ↦ (cexp (-I * ω * j) * star (incFactor d τ ω)) •
      (transposeOp (combinedDensity d f g ω) (incFactor d τ ω • B ω - h ω) -
        (-I * ω) ^ d • transposeOp (g ω) (A ω))) volume (-Real.pi) Real.pi ∧
    ∫ ω in (-Real.pi)..Real.pi, (cexp (-I * ω * j) * star (incFactor d τ ω)) •
      (transposeOp (combinedDensity d f g ω) (incFactor d τ ω • B ω - h ω) -
        (-I * ω) ^ d • transposeOp (g ω) (A ω)) = 0

theorem isOrthogonalToPast_iff {ι : Type*} (d τ : ℕ) (f g : ℝ → HOp ι) (B A h : ℝ → HVec ι) :
    IsOrthogonalToPast d τ f g B A h ↔
      ∀ j : ℤ, j < 0 →
        IntervalIntegrable (fun ω ↦ (cexp (-I * ω * j) * star (incFactor d τ ω)) •
          (transposeOp (combinedDensity d f g ω) (incFactor d τ ω • B ω - h ω) -
            (-I * ω) ^ d • transposeOp (g ω) (A ω))) volume (-Real.pi) Real.pi ∧
        ∫ ω in (-Real.pi)..Real.pi, (cexp (-I * ω * j) * star (incFactor d τ ω)) •
          (transposeOp (combinedDensity d f g ω) (incFactor d τ ω • B ω - h ω) -
            (-I * ω) ^ d • transposeOp (g ω) (A ω)) = 0 := by rfl

/-- Past-admissibility of `h` in the past observation subspace `L₂^{0-}`. -/
def IsPastAdmissible {ι : Type*} (d τ : ℕ) (h : ℝ → HVec ι) : Prop :=
  IntervalIntegrable (fun ω ↦ (incFactor d τ ω)⁻¹ • h ω) volume (-Real.pi) Real.pi ∧
  ∀ l : ℕ, ∫ ω in (-Real.pi)..Real.pi, (cexp (-I * ω * l) * (incFactor d τ ω)⁻¹) • h ω = 0

theorem isPastAdmissible_iff {ι : Type*} (d τ : ℕ) (h : ℝ → HVec ι) :
    IsPastAdmissible d τ h ↔
      IntervalIntegrable (fun ω ↦ (incFactor d τ ω)⁻¹ • h ω) volume (-Real.pi) Real.pi ∧
      ∀ l : ℕ, ∫ ω in (-Real.pi)..Real.pi, (cexp (-I * ω * l) * (incFactor d τ ω)⁻¹) • h ω = 0 := by
  rfl

/-- Block `(l, j)` of the Fourier operator `P_τ`. -/
def pBlock {ι : Type*} (d τ : ℕ) (pInv : ℝ → HOp ι) (l j : ℕ) : HOp ι :=
  ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
    (cexp (I * ω * ((j : ℤ) - (l : ℤ))) * ((incWeight d τ ω)⁻¹ : ℂ)) • transposeOp (pInv ω)

theorem pBlock_def {ι : Type*} (d τ : ℕ) (pInv : ℝ → HOp ι) (l j : ℕ) :
    pBlock d τ pInv l j = ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
      (cexp (I * ω * ((j : ℤ) - (l : ℤ))) * ((incWeight d τ ω)⁻¹ : ℂ)) •
        transposeOp (pInv ω) := by rfl

/-- Block `(l, j)` of the Fourier operator `T_τ`. -/
def tBlock {ι : Type*} (d τ : ℕ) (g pInv : ℝ → HOp ι) (l j : ℕ) : HOp ι :=
  ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
    (cexp (I * ω * ((j : ℤ) - (l : ℤ))) * ((incWeight d τ ω)⁻¹ : ℂ)) •
      transposeOp (g ω ∘L pInv ω)

theorem tBlock_def {ι : Type*} (d τ : ℕ) (g pInv : ℝ → HOp ι) (l j : ℕ) :
    tBlock d τ g pInv l j = ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
      (cexp (I * ω * ((j : ℤ) - (l : ℤ))) * ((incWeight d τ ω)⁻¹ : ℂ)) •
        transposeOp (g ω ∘L pInv ω) := by rfl

/-- Block `(l, j)` of the Fourier operator `Q`. -/
def qBlock {ι : Type*} (_d : ℕ) (f g pInv : ℝ → HOp ι) (l j : ℕ) : HOp ι :=
  ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
    cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (f ω ∘L pInv ω ∘L g ω)

theorem qBlock_def {ι : Type*} (d : ℕ) (f g pInv : ℝ → HOp ι) (l j : ℕ) :
    qBlock d f g pInv l j = ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
      cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (f ω ∘L pInv ω ∘L g ω) := by rfl

/-- Sequence pairing `⟨x, y⟩ = ∑' j, (x j)ᵀ \overline{y j}` on `ℕ → HVec ι`. -/
def seqPairing {ι : Type*} (x y : ℕ → HVec ι) : ℂ := ∑' j : ℕ, spectralPairing 1 (x j) (y j)

theorem seqPairing_def {ι : Type*} (x y : ℕ → HVec ι) :
    seqPairing x y = ∑' j : ℕ, spectralPairing 1 (x j) (y j) := by rfl

/-- Sequence pairing expressed as the `tsum` of swapped `HVec ι` inner products. -/
theorem seqPairing_eq_tsum_inner {ι : Type*} (x y : ℕ → HVec ι) :
    seqPairing x y = ∑' j : ℕ, inner ℂ (y j) (x j) := by
  simp only [seqPairing, spectralPairing_one]

/-- One-sided trigonometric series `∑' j : ℕ, e^{i ω j} • x j`. -/
def trigSeries {ι : Type*} (x : ℕ → HVec ι) (ω : ℝ) : HVec ι :=
  ∑' j : ℕ, cexp (I * ω * j) • x j

theorem trigSeries_def {ι : Type*} (x : ℕ → HVec ι) (ω : ℝ) :
    trigSeries x ω = ∑' j : ℕ, cexp (I * ω * j) • x j := by rfl

/-- Finite trigonometric polynomial `∑ j ∈ Finset.range (N + 1), e^{i ω j} • x j`. -/
def trigPoly {ι : Type*} (N : ℕ) (x : ℕ → HVec ι) (ω : ℝ) : HVec ι :=
  ∑ j ∈ Finset.range (N + 1), cexp (I * ω * j) • x j

theorem trigPoly_def {ι : Type*} (N : ℕ) (x : ℕ → HVec ι) (ω : ℝ) :
    trigPoly N x ω = ∑ j ∈ Finset.range (N + 1), cexp (I * ω * j) • x j := by rfl

/-! ### 2. Scalar Increment Identities and Fourier Analysis Helpers -/

section ScalarAndFourierLemmas

private abbrev Iocπ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private abbrev uIocπ : Measure ℝ := volume.restrict (Set.uIoc (-Real.pi) Real.pi)
private abbrev IIπ {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E) : Prop :=
  IntervalIntegrable φ volume (-Real.pi) Real.pi

private lemma pi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private lemma two_pi_ne : (2 * Real.pi : ℂ)⁻¹ ≠ 0 := by simp [Real.pi_ne_zero]
private lemma clm_comp_one {ι : Type*} (M : HOp ι) : M ∘L 1 = M := by ext1 v; simp
private lemma clm_one_comp {ι : Type*} (M : HOp ι) : 1 ∘L M = M := by ext1 v; simp
private lemma norm_cexp_I_mul_real (r : ℝ) : ‖cexp (I * r)‖ = 1 := by
  rw [mul_comm]; exact norm_exp_ofReal_mul_I r
private lemma norm_cexp_I_mul_int (ω : ℝ) (k : ℤ) : ‖cexp (I * ω * k)‖ = 1 := by
  rw [show I * (ω : ℂ) * k = I * ((ω * k : ℝ) : ℂ) by push_cast; ring]; exact norm_cexp_I_mul_real _
private lemma norm_cexp_neg_nat (ω : ℝ) (l : ℕ) : ‖cexp (-I * ω * l)‖ = 1 := by
  simpa [neg_mul] using norm_cexp_I_mul_int ω (-(l : ℤ))
private lemma sub_cexp_ne_zero {τ : ℕ} {ω : ℝ} (h : cexp (I * ω * τ) ≠ 1) :
    (1 : ℂ) - cexp (I * ω * τ) ≠ 0 := sub_ne_zero.mpr h.symm
private lemma sub_cexp_neg_ne_zero {τ : ℕ} {ω : ℝ} (h : cexp (I * ω * τ) ≠ 1) :
    (1 : ℂ) - cexp (-I * ω * τ) ≠ 0 := by
  rw [show (1 : ℂ) - cexp (-I * ω * τ) = starRingEnd ℂ ((1 : ℂ) - cexp (I * ω * τ)) by
    simp [← exp_conj]]
  exact star_ne_zero.mpr (sub_cexp_ne_zero h)

/-- Conjugate product `(1 - e^{iωτ})(1 - e^{-iωτ}) = ‖1 - e^{iωτ}‖²`. -/
theorem mul_sub_cexp_conj (τ : ℕ) (ω : ℝ) :
    ((1 : ℂ) - cexp (I * ω * τ)) * (1 - cexp (-I * ω * τ)) =
      (‖(1 : ℂ) - cexp (I * ω * τ)‖ ^ 2 : ℂ) := by
  rw [show (1 : ℂ) - cexp (-I * ω * τ) = starRingEnd ℂ ((1 : ℂ) - cexp (I * ω * τ)) by
    simp [← exp_conj], mul_conj, normSq_eq_norm_sq, ofReal_pow]

private lemma mul_I_neg_I_pow (d : ℕ) (ω : ℝ) : (I * ω) ^ d * (-I * ω) ^ d = (ω : ℂ) ^ (2 * d) := by
  rw [← mul_pow, show (I * (ω : ℂ)) * (-I * (ω : ℂ)) = (ω : ℂ) ^ 2 by
    calc (I * (ω : ℂ)) * (-I * (ω : ℂ)) = -(I * I) * ((ω : ℂ) * ω) := by ring
      _ = (ω : ℂ) ^ 2 := by simp [sq], ← pow_mul]

private lemma incWeight_inv_coe (d τ : ℕ) (ω : ℝ) :
    ((incWeight d τ ω)⁻¹ : ℂ) = ((I * ω) ^ d * (-I * ω) ^ d) /
      (((1 : ℂ) - cexp (I * ω * τ)) ^ d * (1 - cexp (-I * ω * τ)) ^ d) := by
  rw [incWeight_def, ofReal_div, inv_div, ofReal_pow, ofReal_pow, mul_I_neg_I_pow, ← mul_pow,
    mul_sub_cexp_conj, ← pow_mul]

/-- `incWeight d τ ω` is non-zero whenever `ω ≠ 0` and `e^{iωτ} ≠ 1`. -/
theorem incWeight_ne_zero {d τ : ℕ} {ω : ℝ} (hω : ω ≠ 0) (hexp : cexp (I * ω * τ) ≠ 1) :
    incWeight d τ ω ≠ 0 := by
  rw [incWeight_def]
  exact div_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_cexp_ne_zero hexp)))
    (pow_ne_zero _ hω)

private lemma star_incFactor_mul_invIncFactor {d τ : ℕ} {ω : ℝ} (hω : ω ≠ 0)
    (hexp : cexp (I * ω * τ) ≠ 1) : star (incFactor d τ ω) * invIncFactor d τ ω = 1 := by
  rw [incFactor_def, invIncFactor_def]
  simp only [star_def, map_div₀, map_pow, map_sub, map_one, map_mul,
    conj_I, conj_ofReal, ← exp_conj, map_neg, map_natCast, neg_neg, neg_mul]
  field_simp [pow_ne_zero d (by simp [hω] : -(I * (ω : ℂ)) ≠ 0),
    pow_ne_zero d (sub_cexp_ne_zero hexp)]

private lemma incFactor_inv_mul_incFactor {d τ : ℕ} {ω : ℝ} (hω : ω ≠ 0)
    (hexp : cexp (I * ω * τ) ≠ 1) : (incFactor d τ ω)⁻¹ * incFactor d τ ω = 1 := by
  rw [incFactor_def]
  exact inv_mul_cancel₀ (div_ne_zero (pow_ne_zero _ (sub_cexp_neg_ne_zero hexp))
    (pow_ne_zero _ (by simp [hω])))

private lemma norm_invIncFactor_sq {d τ : ℕ} {ω : ℝ} (hω : ω ≠ 0) (hexp : cexp (I * ω * τ) ≠ 1) :
    ‖invIncFactor d τ ω‖ ^ 2 = (incWeight d τ ω)⁻¹ := by
  apply ofReal_injective
  rw [← normSq_eq_norm_sq, ← mul_conj, ofReal_inv, incWeight_inv_coe, invIncFactor_def]
  simp only [map_div₀, map_pow, map_mul, map_neg, conj_I, conj_ofReal, neg_neg,
    map_sub, map_one, ← exp_conj, map_natCast, neg_mul]
  have h4 : ((1 : ℂ) - cexp (-(I * ω * τ))) ^ d ≠ 0 := by
    simpa [neg_mul] using pow_ne_zero d (sub_cexp_neg_ne_zero hexp)
  field_simp [pow_ne_zero d (by simp [hω] : -(I * (ω : ℂ)) ≠ 0),
    pow_ne_zero d (by simp [hω] : I * (ω : ℂ) ≠ 0), pow_ne_zero d (sub_cexp_ne_zero hexp), h4]

private lemma inv_incFactor_mul_invIncFactor {d τ : ℕ} {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1) :
    (incFactor d τ ω)⁻¹ * invIncFactor d τ ω = ((incWeight d τ ω)⁻¹ : ℂ) := by
  rw [incFactor_def, invIncFactor_def, inv_div, incWeight_inv_coe]
  field_simp [pow_ne_zero d (sub_cexp_ne_zero hexp), pow_ne_zero d (sub_cexp_neg_ne_zero hexp)]

private lemma invIncFactor_mul_sub {d τ : ℕ} {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1) :
    invIncFactor d τ ω * (1 - cexp (I * ω * τ)) ^ d = (-I * ω) ^ d := by
  rw [invIncFactor_def]; exact div_mul_cancel₀ _ (pow_ne_zero _ (sub_cexp_ne_zero hexp))

private lemma pow_I_mul_invIncFactor {d τ : ℕ} {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1) :
    (I * ω) ^ d * invIncFactor d τ ω = ((incWeight d τ ω)⁻¹ : ℂ) * (1 - cexp (-I * ω * τ)) ^ d := by
  rw [invIncFactor_def, incWeight_inv_coe, mul_div_assoc', div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ (sub_cexp_ne_zero hexp)) (mul_ne_zero
      (pow_ne_zero _ (sub_cexp_ne_zero hexp)) (pow_ne_zero _ (sub_cexp_neg_ne_zero hexp)))]; ring

private lemma neg_pow_I_mul_star_invIncFactor {d τ : ℕ} {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1) :
    (-I * ω) ^ d * star (invIncFactor d τ ω) =
      ((incWeight d τ ω)⁻¹ : ℂ) * (1 - cexp (I * ω * τ)) ^ d := by
  simpa [star_def, ← exp_conj, neg_mul] using
    congrArg (starRingEnd ℂ) (pow_I_mul_invIncFactor (d := d) hexp)

private lemma incWeight_inv_mul_sub_conj_pow {d τ : ℕ} {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1) :
    ((incWeight d τ ω)⁻¹ : ℂ) *
      ((1 - cexp (I * ω * τ)) ^ d * star ((1 - cexp (I * ω * τ)) ^ d)) = (ω : ℂ) ^ (2 * d) := by
  rw [incWeight_inv_coe, mul_I_neg_I_pow, show star ((1 - cexp (I * ω * τ)) ^ d) =
    (1 - cexp (-I * ω * τ)) ^ d by simp [← exp_conj]]
  exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (sub_cexp_ne_zero hexp))
    (pow_ne_zero _ (sub_cexp_neg_ne_zero hexp)))

/-- Almost everywhere on `(-π, π]`, `ω ≠ 0` and `e^{iωτ} ≠ 1` when `0 < τ`. -/
theorem ae_ne_zero_and_cexp_ne_one {τ : ℕ} (hτ : 0 < τ) :
    ∀ᵐ ω : ℝ ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      ω ≠ 0 ∧ cexp (I * ω * τ) ≠ 1 := by
  refine ae_restrict_of_ae (ae_iff.mpr (measure_mono_null
    (t := {0} ∪ Set.range fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi) / τ) (fun ω hω ↦ ?_)
    (((Set.countable_singleton 0).union (Set.countable_range _)).measure_zero volume)))
  simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hω
  rcases hω with rfl | hexp
  · exact Or.inl rfl
  · right; rw [exp_eq_one_iff] at hexp; rcases hexp with ⟨k, hk⟩; refine ⟨k, ?_⟩
    have h1 : (ω : ℂ) * (τ : ℂ) = (k : ℂ) * (2 * Real.pi) :=
      mul_right_cancel₀ I_ne_zero (by linear_combination hk)
    have hτc : (τ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
    exact (ofReal_injective <| calc (ω : ℂ)
      _ = (ω : ℂ) * (τ : ℂ) / (τ : ℂ) := (mul_div_cancel_right₀ _ hτc).symm
      _ = (k : ℂ) * (2 * Real.pi) / (τ : ℂ) := by rw [h1]
      _ = (((k : ℝ) * (2 * Real.pi) / τ : ℝ) : ℂ) := by push_cast; ring).symm

/-- Orthogonality integral `∫_{-π}^π e^{iωk} dω = 2π δ_{k, 0}` for integer frequencies `k : ℤ`. -/
theorem integral_cexp_int_mul (k : ℤ) :
    ∫ ω in (-Real.pi)..Real.pi, cexp (I * ω * k) = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, mul_zero, exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add, two_mul, real_smul, mul_one]; push_cast; ring
  · have hc : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [show (fun ω : ℝ ↦ cexp (I * ω * k)) = fun ω : ℝ ↦ cexp ((I * k) * ω) by ext ω; ring_nf,
      integral_exp_mul_complex hc, show (I * k) * ((Real.pi : ℝ) : ℂ) =
        (I * k) * ((-Real.pi : ℝ) : ℂ) + k * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma ii_sum {α E : Type*} [NormedAddCommGroup E] (s : Finset α) {f : α → ℝ → E}
    (hf : ∀ a ∈ s, IIπ (f a)) : IIπ (fun ω ↦ ∑ a ∈ s, f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_pi {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset α) {f : α → ℝ → E} (hf : ∀ a ∈ s, IIπ (f a)) :
    ∫ ω in (-Real.pi)..Real.pi, ∑ a ∈ s, f a ω =
      ∑ a ∈ s, ∫ ω in (-Real.pi)..Real.pi, f a ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_i : ∀ b ∈ s, IIπ (f b) := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s)) (ii_sum s hs_i), ih hs_i]

private lemma ii_mono_norm {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {b : ℝ → ℝ}
    (hb : IIπ b) (hm : AEStronglyMeasurable φ Iocπ) (hle : ∀ ω, ‖φ ω‖ ≤ b ω) : IIπ φ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr
    (hb.1.mono' hm (Eventually.of_forall hle))

private lemma intervalIntegral_tsum_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ → E} {b : ℝ → ℝ} {c : ℕ → ℝ} (hF : ∀ k, IIπ (F k)) (hb : IIπ b)
    (hc : Summable c) (hle : ∀ k ω, ‖F k ω‖ ≤ b ω * c k) :
    ∫ ω in (-Real.pi)..Real.pi, (∑' k, F k ω) = ∑' k, ∫ ω in (-Real.pi)..Real.pi, F k ω := by
  simp_rw [intervalIntegral.integral_of_le pi_le]
  exact (integral_tsum_of_summable_integral_norm (fun k ↦ (hF k).1) (Summable.of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ (integral_mono (hF k).1.norm
      (hb.1.mul_const _) (hle k)).trans_eq (integral_mul_const _ _)) (hc.mul_left _))).symm

private lemma intervalIntegrable_cexp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) {φ : ℝ → E} (hφ : IIπ φ) : IIπ (fun ω ↦ cexp (I * ω * m) • φ ω) :=
  ii_mono_norm hφ.norm (((by fun_prop : Continuous fun ω : ℝ ↦
    cexp (I * ω * m)).aestronglyMeasurable).smul hφ.1.aestronglyMeasurable) fun ω ↦ by
    rw [norm_smul, norm_cexp_I_mul_int, one_mul]

private lemma intervalIntegrable_cexp_neg_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (l : ℕ) {φ : ℝ → E} (hφ : IIπ φ) : IIπ (fun ω ↦ cexp (-I * ω * l) • φ ω) := by
  simpa [show ∀ ω : ℝ, I * (ω : ℂ) * (-(l : ℤ)) = -I * ω * l by intro ω; push_cast; ring]
    using intervalIntegrable_cexp_smul (-(l : ℤ)) hφ

private lemma continuous_trigSeries {ι : Type*} {u : ℕ → HVec ι} (hu : Summable fun j ↦ ‖u j‖) :
    Continuous (trigSeries u) := continuous_tsum (fun _ ↦ by fun_prop) hu fun j ω ↦ by
  simpa [norm_smul] using (norm_cexp_I_mul_int ω j ▸ (one_mul ‖u j‖).le)

private lemma summable_cexp_smul {ι : Type*} {u : ℕ → HVec ι} (hu : Summable fun j ↦ ‖u j‖)
    (ω : ℝ) : Summable fun j : ℕ ↦ cexp (I * ω * j) • u j := Summable.of_norm <| by
  simpa [norm_smul, show ∀ j : ℕ, ‖cexp (I * ω * j)‖ = 1 from fun j ↦ norm_cexp_I_mul_int ω j]
    using hu

private lemma norm_trigSeries_le {ι : Type*} {u : ℕ → HVec ι} (hu : Summable fun j ↦ ‖u j‖)
    (ω : ℝ) : ‖trigSeries u ω‖ ≤ ∑' j : ℕ, ‖u j‖ := by
  have h1 : ∀ j : ℕ, ‖cexp (I * ω * j) • u j‖ = ‖u j‖ := fun j ↦ by
    rw [norm_smul, show ‖cexp (I * ω * j)‖ = 1 from norm_cexp_I_mul_int ω j, one_mul]
  exact (norm_tsum_le_tsum_norm (by simpa [h1] using hu)).trans_eq (tsum_congr h1)

private lemma intervalIntegrable_transposeOp_of {ι : Type*} {K : ℝ → HOp ι} (hK : IIπ K) :
    IIπ (fun ω ↦ transposeOp (K ω)) :=
  ii_mono_norm hK.norm (continuous_transposeOp.comp_aestronglyMeasurable
    hK.1.aestronglyMeasurable) fun ω ↦ (norm_transposeOp (K ω)).le

private lemma intervalIntegrable_clm_trigSeries {ι : Type*} {K : ℝ → HOp ι} (hK : IIπ K)
    {u : ℕ → HVec ι} (hu : Summable fun j ↦ ‖u j‖) :
    IIπ (fun ω ↦ transposeOp (K ω) (trigSeries u ω)) :=
  ii_mono_norm (hK.norm.const_mul (∑' j, ‖u j‖)) ((continuous_fst.clm_apply
    continuous_snd).comp_aestronglyMeasurable ((intervalIntegrable_transposeOp_of
      hK).1.aestronglyMeasurable.prodMk (continuous_trigSeries hu).aestronglyMeasurable)) fun ω ↦ by
    rw [mul_comm]; exact ((transposeOp (K ω)).le_opNorm _).trans (by
      rw [norm_transposeOp]
      exact mul_le_mul_of_nonneg_left (norm_trigSeries_le hu ω) (norm_nonneg _))

private lemma intervalIntegrable_inner_trigSeries {ι : Type*} {u : ℝ → HVec ι} (hu : IIπ u)
    {c : ℕ → HVec ι} (hc : Summable fun j ↦ ‖c j‖) :
    IIπ (fun ω ↦ inner ℂ (u ω) (trigSeries c ω)) :=
  ii_mono_norm (hu.norm.mul_const (∑' j, ‖c j‖)) (continuous_inner.comp_aestronglyMeasurable
    (hu.1.aestronglyMeasurable.prodMk (continuous_trigSeries hc).aestronglyMeasurable)) fun ω ↦
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_trigSeries_le hc ω)
      (norm_nonneg _))

private lemma intervalIntegrable_spectralPairing_trigSeries {ι : Type*} {K : ℝ → HOp ι}
    (hK : IIπ K) {u v : ℕ → HVec ι} (hu : Summable fun j ↦ ‖u j‖) (hv : Summable fun l ↦ ‖v l‖) :
    IIπ (fun ω ↦ spectralPairing (K ω) (trigSeries u ω) (trigSeries v ω)) := by
  have h1 := intervalIntegrable_inner_trigSeries (intervalIntegrable_clm_trigSeries hK hu) hv
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr
    ((conjCLE.toContinuousLinearMap.integrable_comp h1.1).congr (Eventually.of_forall fun ω ↦ ?_))
  change starRingEnd ℂ (inner ℂ (transposeOp (K ω) (trigSeries u ω)) (trigSeries v ω)) = _
  rw [inner_conj_symm, inner_transposeOp_right]

private lemma integral_cexp_neg_clm_trigSeries_eq {ι : Type*} (K : ℝ → HOp ι) (hK : IIπ K)
    (u : ℕ → HVec ι) (hu : Summable fun j ↦ ‖u j‖) (l : ℕ) :
    ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
      cexp (-I * ω * l) • transposeOp (K ω) (trigSeries u ω) =
      ∑' j : ℕ, (((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
        cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (K ω)) (u j) := by
  have hK' := intervalIntegrable_transposeOp_of hK
  have hterm : ∀ ω : ℝ, cexp (-I * ω * l) • transposeOp (K ω) (trigSeries u ω) =
      ∑' j : ℕ, cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (K ω) (u j) := fun ω ↦ by
    rw [trigSeries, (transposeOp (K ω)).map_tsum (summable_cexp_smul hu ω), ← tsum_const_smul'']
    exact tsum_congr fun j ↦ by rw [map_smul, smul_smul, ← exp_add]; congr 2; push_cast; ring
  have hFi : ∀ j : ℕ, IIπ (fun ω : ℝ ↦
      cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (K ω) (u j)) := fun j ↦ by
    simpa [Int.cast_sub] using intervalIntegrable_cexp_smul ((j : ℤ) - l)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr
        ((ContinuousLinearMap.apply ℂ (HVec ι) (u j)).integrable_comp hK'.1))
  simp_rw [hterm]
  rw [intervalIntegral_tsum_of_bound hFi hK.norm hu (fun j ω ↦ by
        rw [norm_smul, show ‖cexp (I * ω * ((j : ℤ) - (l : ℤ)))‖ = 1 by
          rw [← Int.cast_sub]; exact norm_cexp_I_mul_int ω _, one_mul, ← norm_transposeOp (K ω)]
        exact (transposeOp (K ω)).le_opNorm (u j)), ← tsum_const_smul'']
  refine tsum_congr fun j ↦ ?_
  have hKexp : IIπ (fun ω : ℝ ↦ cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (K ω)) := by
    simpa [Int.cast_sub] using intervalIntegrable_cexp_smul ((j : ℤ) - l) hK'
  rw [smul_apply, ContinuousLinearMap.intervalIntegral_apply hKexp (u j)]; rfl

private lemma fourierCoeff_trigSeries {ι : Type*} {b : ℕ → HVec ι} (hb : Summable fun j ↦ ‖b j‖)
    (l : ℕ) : ((2 * Real.pi : ℂ)⁻¹) •
      ∫ ω in (-Real.pi)..Real.pi, cexp (-I * ω * l) • trigSeries b ω = b l := by
  have h1 := integral_cexp_neg_clm_trigSeries_eq (fun _ ↦ (1 : HOp ι))
    intervalIntegrable_const b hb l
  simp only [transposeOp_one, one_apply_eq_self] at h1; rw [h1]
  have hs : ∀ j : ℕ, (((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
      cexp (I * ω * ((j : ℤ) - (l : ℤ))) • (1 : HOp ι)) (b j) =
      if j = l then b j else 0 := fun j ↦ by
    rw [intervalIntegral.integral_smul_const, ← Int.cast_sub, integral_cexp_int_mul]
    by_cases hjl : j = l
    · subst hjl; simp only [sub_self, ↓reduceIte, smul_apply, one_apply_eq_self, smul_smul]
      rw [inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]
    · simp [show ¬ ((j : ℤ) - (l : ℤ) = 0) by omega, hjl]
  simp_rw [hs]; exact tsum_ite_eq l b

private lemma integral_spectralPairing_trigSeries_eq {ι : Type*} (K : ℝ → HOp ι) (hK : IIπ K)
    (u v : ℕ → HVec ι) (hu : Summable fun j ↦ ‖u j‖) (hv : Summable fun l ↦ ‖v l‖) :
    ((2 * Real.pi : ℂ)⁻¹) * ∫ ω in (-Real.pi)..Real.pi,
      spectralPairing (K ω) (trigSeries u ω) (trigSeries v ω) =
      ∑' l : ℕ, spectralPairing 1 (∑' j : ℕ, (((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
        cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (K ω)) (u j)) (v l) := by
  have hUt := intervalIntegrable_clm_trigSeries hK hu
  have hinner : ∀ ω : ℝ, spectralPairing (K ω) (trigSeries u ω) (trigSeries v ω) =
      ∑' l : ℕ, cexp (-I * ω * l) * inner ℂ (v l) (transposeOp (K ω) (trigSeries u ω)) := fun ω ↦ by
    rw [← inner_transposeOp_right, ← inner_conj_symm]
    change starRingEnd ℂ ((innerSL ℂ (transposeOp (K ω) (trigSeries u ω)))
      (∑' l : ℕ, cexp (I * ω * l) • v l)) = _
    rw [(innerSL ℂ _).map_tsum (summable_cexp_smul hv ω), conj_tsum]
    refine tsum_congr fun l ↦ ?_
    change starRingEnd ℂ (inner ℂ _ (cexp (I * ω * l) • v l)) = _
    rw [inner_smul_right, map_mul, ← exp_conj, inner_conj_symm]; simp [neg_mul]
  have hFl : ∀ l : ℕ, IIπ (fun ω : ℝ ↦
      cexp (-I * ω * l) * inner ℂ (v l) (transposeOp (K ω) (trigSeries u ω))) := fun l ↦ by
    simpa [smul_eq_mul] using intervalIntegrable_cexp_neg_smul l
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr
        ((innerSL ℂ (v l)).integrable_comp hUt.1))
  simp_rw [hinner]
  rw [intervalIntegral_tsum_of_bound hFl (hK.norm.const_mul _) hv (fun l ω ↦ by
        rw [norm_mul, norm_cexp_neg_nat, one_mul]
        exact (norm_inner_le_norm _ _).trans (by
          rw [mul_comm ((∑' j, ‖u j‖) * ‖K ω‖)]
          refine mul_le_mul_of_nonneg_left (((transposeOp (K ω)).le_opNorm _).trans ?_)
            (norm_nonneg _)
          rw [norm_transposeOp, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_trigSeries_le hu ω) (norm_nonneg _))),
    ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  rw [show (fun ω : ℝ ↦ cexp (-I * ω * l) * inner ℂ (v l) (transposeOp (K ω) (trigSeries u ω))) =
      fun ω : ℝ ↦ (innerSL ℂ (v l)) (cexp (-I * ω * l) • transposeOp (K ω) (trigSeries u ω)) by
        ext ω; simp,
    (innerSL ℂ (v l)).intervalIntegral_comp_comm (intervalIntegrable_cexp_neg_smul l hUt)]
  change ((2 * Real.pi : ℂ)⁻¹) * inner ℂ (v l) _ = _
  rw [← inner_smul_right, integral_cexp_neg_clm_trigSeries_eq K hK u hu l, spectralPairing_one]

private lemma integral_inner_trigSeries_eq_zero {ι : Type*} (u : ℝ → HVec ι) (hu_int : IIπ u)
    (hu_zero : ∀ l : ℕ, ∫ ω in (-Real.pi)..Real.pi, cexp (-I * ω * l) • u ω = 0)
    (c_seq : ℕ → HVec ι) (hc_sum : Summable fun l ↦ ‖c_seq l‖) :
    ∫ ω in (-Real.pi)..Real.pi, (inner ℂ (u ω) (trigSeries c_seq ω)).re = 0 := by
  have heq : ∀ ω : ℝ, inner ℂ (u ω) (trigSeries c_seq ω) =
      ∑' l : ℕ, inner ℂ (cexp (-I * ω * l) • u ω) (c_seq l) := fun ω ↦ by
    change (innerSL ℂ (u ω)) (∑' l : ℕ, cexp (I * ω * l) • c_seq l) = _
    rw [(innerSL ℂ (u ω)).map_tsum (summable_cexp_smul hc_sum ω)]
    refine tsum_congr fun l ↦ ?_
    change inner ℂ (u ω) (cexp (I * ω * l) • c_seq l) = _
    rw [inner_smul_right, inner_smul_left, ← exp_conj]; simp [neg_mul]
  rw [show (∫ ω in (-Real.pi)..Real.pi, (inner ℂ (u ω) (trigSeries c_seq ω)).re) =
      (∫ ω in (-Real.pi)..Real.pi, inner ℂ (u ω) (trigSeries c_seq ω)).re from
    reCLM.intervalIntegral_comp_comm (intervalIntegrable_inner_trigSeries hu_int hc_sum)]
  simp_rw [heq]
  have hFl : ∀ l : ℕ, IIπ (fun ω : ℝ ↦ inner ℂ (cexp (-I * ω * l) • u ω) (c_seq l)) :=
    fun l ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr
      ((conjCLE.toContinuousLinearMap.integrable_comp ((innerSL ℂ (c_seq l)).integrable_comp
        (intervalIntegrable_cexp_neg_smul l hu_int).1)).congr (Eventually.of_forall fun ω ↦
          inner_conj_symm (cexp (-I * ω * l) • u ω) (c_seq l)))
  rw [intervalIntegral_tsum_of_bound hFl hu_int.norm hc_sum (fun l ω ↦
        (norm_inner_le_norm _ _).trans_eq <| by rw [norm_smul, norm_cexp_neg_nat, one_mul])]
  have hterm : ∀ l : ℕ,
      ∫ ω in (-Real.pi)..Real.pi, inner ℂ (cexp (-I * ω * l) • u ω) (c_seq l) = 0 := fun l ↦ by
    rw [show (fun ω : ℝ ↦ inner ℂ (cexp (-I * ω * l) • u ω) (c_seq l)) =
        fun ω : ℝ ↦ starRingEnd ℂ ((innerSL ℂ (c_seq l)) (cexp (-I * ω * l) • u ω)) by
      ext ω; exact (inner_conj_symm _ _).symm, intervalIntegral.intervalIntegral_conj,
      (innerSL ℂ (c_seq l)).intervalIntegral_comp_comm (intervalIntegrable_cexp_neg_smul l hu_int),
      hu_zero l, map_zero, map_zero]
  simp_rw [hterm]; simp

end ScalarAndFourierLemmas

/-! ### 3. Stochastic-to-Spectral Hilbert-Space Isometry on `Lp ℂ 2 μ` -/

section StochasticSpectralBridge

private lemma hvec_finset_sum_apply {α ι : Type*} (s : Finset α) (f : α → HVec ι) (k : ι) :
    (∑ a ∈ s, f a) k = ∑ a ∈ s, f a k := by
  rw [← inner_stdBasis_left k (∑ a ∈ s, f a), inner_sum]
  exact Finset.sum_congr rfl fun a _ ↦ inner_stdBasis_left k (f a)

private lemma hvec_smul_apply {ι : Type*} (c : ℂ) (x : HVec ι) (k : ι) :
    (c • x) k = c * x k := by
  rw [← inner_stdBasis_left k (c • x), inner_smul_right, inner_stdBasis_left]

private lemma hvec_sum_stdBasis {ι : Type*} [Fintype ι] (x : HVec ι) :
    ∑ k : ι, x k • stdBasis k = x := by
  classical
  refine lp.ext (funext fun i ↦ ?_)
  rw [hvec_finset_sum_apply]
  have hterm : ∀ k : ι, (x k • stdBasis k) i = if i = k then x k else 0 := fun k ↦ by
    rw [hvec_smul_apply]
    by_cases hik : i = k
    · subst hik; simp [stdBasis_self]
    · simp [hik, stdBasis_ne hik]
  simp [hterm]

private lemma spectralPairing_eq_sum_opEntry {ι : Type*} [Fintype ι] (M : HOp ι) (u v : HVec ι) :
    spectralPairing M u v = ∑ k : ι, ∑ n : ι, u k * star (v n) * opEntry M k n := by
  rw [spectralPairing_def, ← hvec_sum_stdBasis (conjVec u), ← hvec_sum_stdBasis (conjVec v),
    map_sum, sum_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [conjVec_apply, conjVec_apply, map_smul, inner_smul_left, inner_smul_right, ← star_def,
    star_star, opEntry_def, mul_assoc]

private lemma weighted_stochastic_trigPoly_inner
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    (Z : ι → ℤ → Lp ℂ 2 μ) (w : ℝ → ℝ) (K : ℝ → HOp ι)
    (hcov : ∀ (n k : ι) (m j : ℤ), inner ℂ (Z n m) (Z k j) = (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, cexp (I * ω * ((j : ℤ) - m)) * (w ω : ℂ) * opEntry (K ω) k n)
    (hint : ∀ k n : ι, IIπ (fun ω ↦ (w ω : ℂ) * opEntry (K ω) k n))
    (S : Finset ℤ) (u : ℤ → HVec ι) :
    let r : ℝ → HVec ι := fun ω ↦ ∑ j ∈ S, cexp (I * ω * j) • u j
    IIπ (fun ω ↦ w ω * (spectralPairing (K ω) (r ω) (r ω)).re) ∧
      ‖∑ j ∈ S, ∑ k : ι, u j k • Z k j‖ ^ 2 = (2 * Real.pi)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, w ω * (spectralPairing (K ω) (r ω) (r ω)).re := by
  intro r
  let gTerm : ℤ → ℤ → ι → ι → ℝ → ℂ := fun m j n k ω ↦
    (star (u m n) * u j k) * (cexp (I * ω * ((j : ℤ) - m)) * (w ω : ℂ) * opEntry (K ω) k n)
  have hg_int : ∀ m j n k, IIπ (gTerm m j n k) := fun m j n k ↦ by
    have h1 : IIπ (fun ω ↦ cexp (I * ω * ((j : ℤ) - m)) * ((w ω : ℂ) * opEntry (K ω) k n)) := by
      simpa [Int.cast_sub, smul_eq_mul] using intervalIntegrable_cexp_smul (j - m) (hint k n)
    simpa [gTerm, mul_assoc] using h1.const_mul (star (u m n) * u j k)
  have hr_apply : ∀ (ω : ℝ) (k : ι), r ω k = ∑ j ∈ S, cexp (I * ω * j) * u j k := fun ω k ↦ by
    change (∑ j ∈ S, cexp (I * ω * j) • u j) k = _
    rw [hvec_finset_sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hvec_smul_apply _ _ _
  have hpt : ∀ ω : ℝ, (w ω : ℂ) * spectralPairing (K ω) (r ω) (r ω) =
      ∑ m ∈ S, ∑ j ∈ S, ∑ n : ι, ∑ k : ι, gTerm m j n k ω := fun ω ↦ by
    rw [spectralPairing_eq_sum_opEntry, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have hkn : ∀ k n : ι, (w ω : ℂ) * (r ω k * star (r ω n) * opEntry (K ω) k n) =
        ∑ m ∈ S, ∑ j ∈ S, gTerm m j n k ω := fun k n ↦ by
      have hrn : star (r ω n) = ∑ m ∈ S, cexp (-I * ω * m) * star (u m n) := by
        rw [hr_apply ω n, star_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [star_mul, show star (cexp (I * ω * m)) = cexp (-I * ω * m) by
          rw [star_def, ← exp_conj]; simp [neg_mul], mul_comm]
      rw [hr_apply ω k, hrn, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : cexp (I * ω * j) * cexp (-I * ω * m) = cexp (I * ω * ((j : ℤ) - m)) := by
        rw [← exp_add]; congr 1; ring
      calc (w ω : ℂ) * (cexp (I * ω * j) * u j k * (cexp (-I * ω * m) * star (u m n)) *
              opEntry (K ω) k n)
          = (star (u m n) * u j k) * ((cexp (I * ω * j) * cexp (-I * ω * m)) *
              (w ω : ℂ) * opEntry (K ω) k n) := by ring
        _ = gTerm m j n k ω := by rw [hexp]
    simp_rw [hkn]; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext n; rw [Finset.sum_comm]
      arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  have h3_int : ∀ m j n, IIπ (fun ω ↦ ∑ k : ι, gTerm m j n k ω) :=
    fun m j n ↦ ii_sum Finset.univ fun k _ ↦ hg_int m j n k
  have h2_int : ∀ m j, IIπ (fun ω ↦ ∑ n : ι, ∑ k : ι, gTerm m j n k ω) :=
    fun m j ↦ ii_sum Finset.univ fun n _ ↦ h3_int m j n
  have h1_int : ∀ m, IIπ (fun ω ↦ ∑ j ∈ S, ∑ n : ι, ∑ k : ι, gTerm m j n k ω) :=
    fun m ↦ ii_sum S fun j _ ↦ h2_int m j
  have hC_int : IIπ (fun ω ↦ (w ω : ℂ) * spectralPairing (K ω) (r ω) (r ω)) := by
    simp_rw [hpt]; exact ii_sum S fun m _ ↦ h1_int m
  have hR_int : IIπ (fun ω ↦ w ω * (spectralPairing (K ω) (r ω) (r ω)).re) := by
    rw [show (fun ω ↦ w ω * (spectralPairing (K ω) (r ω) (r ω)).re) =
      fun ω ↦ ((w ω : ℂ) * spectralPairing (K ω) (r ω) (r ω)).re by
      ext ω; exact (re_ofReal_mul (w ω) _).symm]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr
      (reCLM.integrable_comp hC_int.1)
  refine ⟨hR_int, ?_⟩
  let W : Lp ℂ 2 μ := ∑ j ∈ S, ∑ k : ι, u j k • Z k j
  have hinner : inner ℂ W W = (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, (w ω : ℂ) * spectralPairing (K ω) (r ω) (r ω) := by
    dsimp [W]; simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hpt]
    rw [integral_sum_pi S fun m _ ↦ h1_int m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_sum_pi S fun j _ ↦ h2_int m j, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sum_pi Finset.univ fun n _ ↦ h3_int m j n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_sum_pi Finset.univ fun k _ ↦ hg_int m j n k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [gTerm]; rw [intervalIntegral.integral_const_mul, hcov n k m j, ← star_def]; ring
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) W, RCLike.re_to_complex, hinner,
    show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    re_ofReal_mul]
  congr 1
  have hcomm := reCLM.intervalIntegral_comp_comm hC_int
  rw [reCLM_apply] at hcomm
  refine hcomm.symm.trans (intervalIntegral.integral_congr fun ω _ ↦ ?_)
  rw [reCLM_apply, re_ofReal_mul]

/-- Any finite linear combination of past spectral basis elements `e^{iωm} incFactor d τ ω • c m`
with `m < 0` satisfies `IsPastAdmissible d τ` when `0 < τ`. -/
theorem isPastAdmissible_of_neg_finset {ι : Type*} {d τ : ℕ} (hτ : 0 < τ)
    (S_past : Finset ℤ) (hneg : ∀ m ∈ S_past, m < 0) (c : ℤ → HVec ι) :
    IsPastAdmissible d τ (fun ω ↦ ∑ m ∈ S_past, (cexp (I * ω * m) * incFactor d τ ω) • c m) := by
  let P : ℝ → HVec ι := fun ω ↦ ∑ m ∈ S_past, cexp (I * ω * m) • c m
  have hP_int : IIπ P := (by fun_prop : Continuous P).intervalIntegrable _ _
  have hae : (fun ω : ℝ ↦ (incFactor d τ ω)⁻¹ •
      ∑ m ∈ S_past, (cexp (I * ω * m) * incFactor d τ ω) • c m) =ᵐ[uIocπ] P := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ] with ω ⟨hω, hexp⟩
    change _ = ∑ m ∈ S_past, cexp (I * ω * m) • c m
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, show (incFactor d τ ω)⁻¹ * (cexp (I * ω * m) * incFactor d τ ω) =
      cexp (I * ω * m) * ((incFactor d τ ω)⁻¹ * incFactor d τ ω) by ring,
      incFactor_inv_mul_incFactor hω hexp, mul_one]
  refine ⟨hP_int.congr_ae hae.symm, fun l ↦ ?_⟩
  have hae_l : (fun ω : ℝ ↦ (cexp (-I * ω * l) * (incFactor d τ ω)⁻¹) •
      ∑ m ∈ S_past, (cexp (I * ω * m) * incFactor d τ ω) • c m) =ᵐ[uIocπ]
      fun ω : ℝ ↦ cexp (-I * ω * l) • P ω := hae.mono fun ω hωeq ↦ by
    dsimp only; rw [← smul_smul]; exact congrArg (cexp (-I * ω * l) • ·) hωeq
  rw [intervalIntegral.integral_congr_ae_restrict hae_l]
  have hsum : (fun ω : ℝ ↦ cexp (-I * ω * l) • P ω) =
      fun ω : ℝ ↦ ∑ m ∈ S_past, cexp (I * ω * (m - (l : ℤ))) • c m := by
    funext ω; change cexp (-I * ω * l) • ∑ m ∈ S_past, cexp (I * ω * m) • c m = _
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_smul, ← exp_add]; congr 2; push_cast; ring
  rw [hsum, integral_sum_pi S_past fun m _ ↦
    (by fun_prop : Continuous fun ω : ℝ ↦
      cexp (I * ω * (m - (l : ℤ))) • c m).intervalIntegrable _ _]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm0 := hneg m hm
  rw [intervalIntegral.integral_smul_const, ← Int.cast_sub, integral_cexp_int_mul]
  simp [show m - (l : ℤ) ≠ 0 by omega]

/-- Finite-mode stochastic-to-spectral Hilbert-space isometry on `Lp ℂ 2 μ`: for uncorrelated
processes `X_inc` (with increment spectral density `incWeight d τ ω • f ω`) and `Y` (with spectral
density `g ω`), the squared `L²(μ)` norm of any finite linear combination equals the normalized
spectral integral of the weighted `spectralPairing` quadratic forms of its trigonometric
polynomials. -/
theorem remark_3_1_stochastic_mse_eq_spectral
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    {d τ : ℕ} {X_inc Y : ι → ℤ → Lp ℂ 2 μ} {f g : ℝ → HOp ι}
    (huncorr : ∀ (n k : ι) (m j : ℤ), inner ℂ (X_inc n m) (Y k j) = 0)
    (hX_cov : ∀ (n k : ι) (m j : ℤ),
      inner ℂ (X_inc n m) (X_inc k j) = (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi,
          cexp (I * ω * ((j : ℤ) - m)) * (incWeight d τ ω : ℂ) * opEntry (f ω) k n)
    (hY_cov : ∀ (n k : ι) (m j : ℤ),
      inner ℂ (Y n m) (Y k j) = (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, cexp (I * ω * ((j : ℤ) - m)) * opEntry (g ω) k n)
    (hf_int : ∀ k n : ι,
      IntervalIntegrable (fun ω ↦ (incWeight d τ ω : ℂ) * opEntry (f ω) k n)
        volume (-Real.pi) Real.pi)
    (hg_int : ∀ k n : ι,
      IntervalIntegrable (fun ω ↦ opEntry (g ω) k n) volume (-Real.pi) Real.pi)
    (S : Finset ℤ) (u v : ℤ → HVec ι) :
    let r_f : ℝ → HVec ι := fun ω ↦ ∑ j ∈ S, cexp (I * ω * j) • u j
    let r_g : ℝ → HVec ι := fun ω ↦ ∑ j ∈ S, cexp (I * ω * j) • v j
    ‖(∑ j ∈ S, ∑ k : ι, u j k • X_inc k j) + ∑ j ∈ S, ∑ k : ι, v j k • Y k j‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        (incWeight d τ ω * (spectralPairing (f ω) (r_f ω) (r_f ω)).re +
          (spectralPairing (g ω) (r_g ω) (r_g ω)).re) := by
  intro r_f r_g
  let WX : Lp ℂ 2 μ := ∑ j ∈ S, ∑ k : ι, u j k • X_inc k j
  let WY : Lp ℂ 2 μ := ∑ j ∈ S, ∑ k : ι, v j k • Y k j
  have horth : inner ℂ WX WY = 0 := by
    dsimp [WX, WY]
    simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, huncorr, mul_zero,
      Finset.sum_const_zero]
  have hpyth : ‖WX + WY‖ ^ 2 = ‖WX‖ ^ 2 + ‖WY‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (WX + WY), norm_sq_eq_re_inner (𝕜 := ℂ) WX,
      norm_sq_eq_re_inner (𝕜 := ℂ) WY, RCLike.re_to_complex, RCLike.re_to_complex,
      RCLike.re_to_complex, inner_add_left, inner_add_right, inner_add_right, horth,
      ← inner_conj_symm WY WX, horth, map_zero, add_zero, zero_add, add_re]
  have hX := weighted_stochastic_trigPoly_inner X_inc (incWeight d τ) f hX_cov hf_int S u
  have hY := weighted_stochastic_trigPoly_inner Y (fun _ ↦ 1) g
    (fun n k m j ↦ by simpa using hY_cov n k m j)
    (fun k n ↦ by simpa using hg_int k n) S v
  have hY_int : IIπ (fun ω ↦ (spectralPairing (g ω) (r_g ω) (r_g ω)).re) := by
    simpa [r_g] using hY.1
  have hY_eq : ‖WY‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (spectralPairing (g ω) (r_g ω) (r_g ω)).re := by
    simpa [WY, r_g] using hY.2
  rw [hpyth, hX.2, hY_eq, ← mul_add, ← intervalIntegral.integral_add hX.1 hY_int]

end StochasticSpectralBridge

/-! ### 4. Optimal Spectral Characteristic and Infinite-Horizon MSE -/

/-- Optimal spectral characteristic `h_τ` of the infinite-horizon prediction estimate. -/
def optimalSpectralChar {ι : Type*} (d τ : ℕ) (g pInv : ℝ → HOp ι)
    (B A_tau C_tau : ℝ → HVec ι) (ω : ℝ) : HVec ι :=
  incFactor d τ ω • B ω -
    invIncFactor d τ ω • transposeOp (pInv ω) (transposeOp (g ω) (A_tau ω) + C_tau ω)

theorem optimalSpectralChar_def {ι : Type*} (d τ : ℕ) (g pInv : ℝ → HOp ι)
    (B A_tau C_tau : ℝ → HVec ι) (ω : ℝ) :
    optimalSpectralChar d τ g pInv B A_tau C_tau ω =
      incFactor d τ ω • B ω -
        invIncFactor d τ ω • transposeOp (pInv ω) (transposeOp (g ω) (A_tau ω) + C_tau ω) := by
  rfl

/-- Signal-weighted residual `C^f_τ(e^{iω}) = g(ω)ᵀ A_τ(e^{iω}) + C_τ(e^{iω})`. -/
def cFRes {ι : Type*} (g : ℝ → HOp ι) (A_tau C_tau : ℝ → HVec ι) (ω : ℝ) : HVec ι :=
  transposeOp (g ω) (A_tau ω) + C_tau ω

theorem cFRes_def {ι : Type*} (g : ℝ → HOp ι) (A_tau C_tau : ℝ → HVec ι) (ω : ℝ) :
    cFRes g A_tau C_tau ω = transposeOp (g ω) (A_tau ω) + C_tau ω := by rfl

/-- Noise-weighted residual `C^g_τ(e^{iω}) = w(ω) f(ω)ᵀ A(e^{iω}) - (1 - e^{-iωτ})^d C_τ`. -/
def cGRes {ι : Type*} (d τ : ℕ) (f : ℝ → HOp ι) (A C_tau : ℝ → HVec ι) (ω : ℝ) : HVec ι :=
  (incWeight d τ ω : ℂ) • transposeOp (f ω) (A ω) - (1 - cexp (-I * ω * τ)) ^ d • C_tau ω

theorem cGRes_def {ι : Type*} (d τ : ℕ) (f : ℝ → HOp ι) (A C_tau : ℝ → HVec ι) (ω : ℝ) :
    cGRes d τ f A C_tau ω = (incWeight d τ ω : ℂ) • transposeOp (f ω) (A ω) -
      (1 - cexp (-I * ω * τ)) ^ d • C_tau ω := by rfl

section InfiniteHorizonOptimality

variable {ι : Type*} {d τ : ℕ} {f g f' g' pInv : ℝ → HOp ι}
  {B A A_tau C_tau : ℝ → HVec ι} {a_seq b_seq a_tau c_seq : ℕ → HVec ι}

private lemma optimalResidual_pt {ω : ℝ} (hexp : cexp (I * ω * τ) ≠ 1)
    (hpL : pInv ω ∘L combinedDensity d f g ω = 1)
    (hAω : A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω) :
    transposeOp (combinedDensity d f g ω)
        (incFactor d τ ω • B ω - optimalSpectralChar d τ g pInv B A_tau C_tau ω) -
      (-I * ω) ^ d • transposeOp (g ω) (A ω) = invIncFactor d τ ω • C_tau ω := by
  simp only [optimalSpectralChar, sub_sub_cancel, map_smul,
    ← ContinuousLinearMap.comp_apply (transposeOp _), ← transposeOp_comp, hpL, transposeOp_one,
    one_apply_eq_self, hAω, smul_add, smul_smul, invIncFactor_mul_sub hexp, add_sub_cancel_left]

/-- Pointwise MSE integrand decomposition at `optimalSpectralChar` for arbitrary `(f', g')`,
with exact `4d` exponent `(incWeight d τ ω)⁻¹ ^ 2` in the noise term. -/
theorem predictionMSE_integrand_optimal_eq {ω : ℝ} (hω : ω ≠ 0) (hexp : cexp (I * ω * τ) ≠ 1)
    (hpInv_sa : IsSelfAdjoint (pInv ω)) (hpInvR : combinedDensity d f g ω ∘L pInv ω = 1)
    (hA : A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω) :
    mseIntegrand d τ f' g' B A (optimalSpectralChar d τ g pInv B A_tau C_tau) ω =
      (incWeight d τ ω)⁻¹ * (spectralPairing (pInv ω ∘L f' ω ∘L pInv ω)
        (cFRes g A_tau C_tau ω) (cFRes g A_tau C_tau ω)).re +
      (incWeight d τ ω)⁻¹ ^ 2 * (spectralPairing (pInv ω ∘L g' ω ∘L pInv ω)
        (cGRes d τ f A C_tau ω) (cGRes d τ f A C_tau ω)).re := by
  have hv1 : incFactor d τ ω • B ω - optimalSpectralChar d τ g pInv B A_tau C_tau ω =
      invIncFactor d τ ω • transposeOp (pInv ω) (cFRes g A_tau C_tau ω) := by
    simp only [optimalSpectralChar, cFRes, sub_sub_cancel]
  have hv2 : (I * ω) ^ d • (incFactor d τ ω • B ω -
        optimalSpectralChar d τ g pInv B A_tau C_tau ω) - A ω =
      (-((incWeight d τ ω)⁻¹ : ℂ)) • transposeOp (pInv ω) (cGRes d τ f A C_tau ω) := by
    have hA_eq : A ω = transposeOp (pInv ω) (transposeOp (combinedDensity d f g ω) (A ω)) := by
      rw [← ContinuousLinearMap.comp_apply (transposeOp (pInv ω)), ← transposeOp_comp, hpInvR,
        transposeOp_one, one_apply_eq_self]
    have hw : (incWeight d τ ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr (incWeight_ne_zero hω hexp)
    rw [hv1, hA_eq, smul_smul, ← map_smul, ← map_sub, ← map_smul]; congr 1
    simp only [combinedDensity, transposeOp_add, transposeOp_smul, add_apply, smul_apply, cFRes,
      cGRes, smul_add, smul_sub, smul_smul, hA, map_smul]
    rw [mul_assoc, invIncFactor_mul_sub hexp, mul_I_neg_I_pow, pow_I_mul_invIncFactor hexp,
      show (-((incWeight d τ ω)⁻¹ : ℂ)) * (incWeight d τ ω : ℂ) = -1 by field_simp [hw]]; module
  rw [mseIntegrand, hv2, hv1, add_re, spectralPairing_smul_left, spectralPairing_smul_right,
    spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc, ← mul_assoc,
    spectralPairing_transposeOp_left, spectralPairing_transposeOp_left,
    spectralPairing_transposeOp_right_of_isSelfAdjoint hpInv_sa,
    spectralPairing_transposeOp_right_of_isSelfAdjoint hpInv_sa,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    show invIncFactor d τ ω * star (invIncFactor d τ ω) = ((incWeight d τ ω)⁻¹ : ℂ) by
      rw [star_def, mul_conj, normSq_eq_norm_sq, norm_invIncFactor_sq hω hexp, ofReal_inv],
    show (-((incWeight d τ ω)⁻¹ : ℂ)) * star (-((incWeight d τ ω)⁻¹ : ℂ)) =
      (((incWeight d τ ω)⁻¹ ^ 2 : ℝ) : ℂ) by simp [sq],
    ← ofReal_inv, re_ofReal_mul, re_ofReal_mul]

/-- `optimalSpectralChar` satisfies past-error orthogonality (`IsOrthogonalToPast`). -/
theorem theorem_3_1_isOrthogonalToPast (hτ : 0 < τ)
    (hc_sum : Summable fun k ↦ ‖c_seq k‖) (hC : C_tau = trigSeries c_seq)
    (hpInvL : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      pInv ω ∘L combinedDensity d f g ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - Complex.exp (Complex.I * ω * τ)) ^ d • A ω) :
    IsOrthogonalToPast d τ f g B A (optimalSpectralChar d τ g pInv B A_tau C_tau) := by
  intro j hj
  let G : ℝ → HVec ι := fun ω ↦ cexp (-I * ω * j) • C_tau ω
  have hG_int : IIπ G := (Continuous.smul (by fun_prop : Continuous fun ω : ℝ ↦
    cexp (-I * ω * j)) (hC ▸ continuous_trigSeries hc_sum)).intervalIntegrable _ _
  have hae : (fun ω : ℝ ↦ (cexp (-I * ω * j) * star (incFactor d τ ω)) •
      (transposeOp (combinedDensity d f g ω)
          (incFactor d τ ω • B ω - optimalSpectralChar d τ g pInv B A_tau C_tau ω) -
        (-I * ω) ^ d • transposeOp (g ω) (A ω))) =ᵐ[uIocπ] G := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hpInvL, hA] with ω ⟨hω, hexp⟩ hpL hAω
    rw [optimalResidual_pt hexp hpL hAω, smul_smul, mul_assoc,
      star_incFactor_mul_invIncFactor hω hexp, mul_one]
  refine ⟨hG_int.congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict hae]
  have hG_eq : ∀ ω : ℝ, G ω = ∑' k : ℕ, cexp (I * ω * ((k : ℤ) - j)) • c_seq k := fun ω ↦ by
    dsimp [G]; rw [hC, trigSeries, ← tsum_const_smul'']
    exact tsum_congr fun k ↦ by rw [smul_smul, ← exp_add]; congr 2; push_cast; ring
  have hFi : ∀ k : ℕ, IIπ (fun ω : ℝ ↦ cexp (I * ω * ((k : ℤ) - j)) • c_seq k) := fun k ↦
    (by fun_prop : Continuous fun ω : ℝ ↦
      cexp (I * ω * ((k : ℤ) - j)) • c_seq k).intervalIntegrable _ _
  simp_rw [hG_eq]
  rw [intervalIntegral_tsum_of_bound hFi intervalIntegrable_const hc_sum (fun k ω ↦ by
    rw [norm_smul, ← Int.cast_sub, norm_cexp_I_mul_int])]
  have hzero : ∀ k : ℕ,
      (∫ ω in (-Real.pi)..Real.pi, cexp (I * ω * ((k : ℤ) - j)) • c_seq k) = 0 := fun k ↦ by
    rw [intervalIntegral.integral_smul_const, ← Int.cast_sub, integral_cexp_int_mul]
    simp [show (k : ℤ) - j ≠ 0 by omega]
  simp_rw [hzero]; simp

/-- `optimalSpectralChar` satisfies past-admissibility (`IsPastAdmissible`) whenever `c_seq` solves
the Wiener-Hopf block equation `b_seq l - ∑' j, tBlock l j (a_tau j) = ∑' j, pBlock l j (c_seq j)`.
-/
theorem theorem_3_1_isPastAdmissible (hτ : 0 < τ)
    (hb_sum : Summable fun j ↦ ‖b_seq j‖) (ha_sum : Summable fun j ↦ ‖a_tau j‖)
    (hc_sum : Summable fun j ↦ ‖c_seq j‖)
    (hB : B = trigSeries b_seq) (hAtau : A_tau = trigSeries a_tau) (hC : C_tau = trigSeries c_seq)
    (hP_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      volume (-Real.pi) Real.pi)
    (hT_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (g ω ∘L pInv ω))
      volume (-Real.pi) Real.pi)
    (hsolve : ∀ l : ℕ, b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c_seq j)) :
    IsPastAdmissible d τ (optimalSpectralChar d τ g pInv B A_tau C_tau) := by
  subst hB hAtau hC
  let Kp := fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω
  let Kt := fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (g ω ∘L pInv ω)
  let U : ℝ → HVec ι := fun ω ↦ trigSeries b_seq ω -
    transposeOp (Kt ω) (trigSeries a_tau ω) - transposeOp (Kp ω) (trigSeries c_seq ω)
  have hB_int : IIπ (trigSeries b_seq) := (continuous_trigSeries hb_sum).intervalIntegrable _ _
  have hA_int := intervalIntegrable_clm_trigSeries hT_int ha_sum
  have hC_int := intervalIntegrable_clm_trigSeries hP_int hc_sum
  have hae : (fun ω : ℝ ↦ (incFactor d τ ω)⁻¹ •
      optimalSpectralChar d τ g pInv (trigSeries b_seq) (trigSeries a_tau) (trigSeries c_seq) ω)
      =ᵐ[uIocπ] U := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ] with ω ⟨hω, hexp⟩
    dsimp [U, optimalSpectralChar, Kp, Kt]
    rw [smul_sub, smul_smul, incFactor_inv_mul_incFactor hω hexp, one_smul, smul_smul,
      inv_incFactor_mul_invIncFactor hexp, map_add, smul_add, transposeOp_smul, transposeOp_smul,
      transposeOp_comp, smul_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_add_eq_sub_sub]
  refine ⟨((hB_int.sub hA_int).sub hC_int).congr_ae hae.symm, fun l ↦ ?_⟩
  have hae_l : (fun ω : ℝ ↦ (cexp (-I * ω * l) * (incFactor d τ ω)⁻¹) •
      optimalSpectralChar d τ g pInv (trigSeries b_seq) (trigSeries a_tau) (trigSeries c_seq) ω)
      =ᵐ[uIocπ] fun ω : ℝ ↦ cexp (-I * ω * l) • U ω := hae.mono fun ω hωeq ↦ by
    dsimp only; rw [← smul_smul]; exact congrArg (cexp (-I * ω * l) • ·) hωeq
  rw [intervalIntegral.integral_congr_ae_restrict hae_l,
    show (fun ω : ℝ ↦ cexp (-I * ω * l) • U ω) = fun ω : ℝ ↦
      cexp (-I * ω * l) • trigSeries b_seq ω -
      cexp (-I * ω * l) • transposeOp (Kt ω) (trigSeries a_tau ω) -
      cexp (-I * ω * l) • transposeOp (Kp ω) (trigSeries c_seq ω) by
      funext ω; dsimp [U]; rw [smul_sub, smul_sub],
    intervalIntegral.integral_sub ((intervalIntegrable_cexp_neg_smul l hB_int).sub
      (intervalIntegrable_cexp_neg_smul l hA_int)) (intervalIntegrable_cexp_neg_smul l hC_int),
    intervalIntegral.integral_sub (intervalIntegrable_cexp_neg_smul l hB_int)
      (intervalIntegrable_cexp_neg_smul l hA_int)]
  apply smul_right_injective (HVec ι) two_pi_ne; dsimp only
  rw [smul_zero, smul_sub, smul_sub, fourierCoeff_trigSeries hb_sum l,
    integral_cexp_neg_clm_trigSeries_eq Kt hT_int a_tau ha_sum l,
    integral_cexp_neg_clm_trigSeries_eq Kp hP_int c_seq hc_sum l,
    show ∑' j : ℕ, (((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
      cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (Kt ω)) (a_tau j) =
      ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) from
      tsum_congr fun j ↦ by simp [Kt, tBlock, transposeOp_smul, smul_smul],
    show ∑' j : ℕ, (((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi,
      cexp (I * ω * ((j : ℤ) - (l : ℤ))) • transposeOp (Kp ω)) (c_seq j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c_seq j) from
      tsum_congr fun j ↦ by simp [Kp, pBlock, transposeOp_smul, smul_smul], hsolve l, sub_self]

private lemma pInv_isSelfAdjoint_of_inv {ω : ℝ} (hf : (f ω).IsPositive) (hg : (g ω).IsPositive)
    (hpL : pInv ω ∘L combinedDensity d f g ω = 1) : IsSelfAdjoint (pInv ω) := by
  have hp_sa : (combinedDensity d f g ω).adjoint = combinedDensity d f g ω := by
    rw [combinedDensity, map_add, map_smulₛₗ,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hf.isSelfAdjoint,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hg.isSelfAdjoint,
      show (starRingEnd ℂ) ((ω : ℂ) ^ (2 * d)) = (ω : ℂ) ^ (2 * d) by
        rw [← ofReal_pow, conj_ofReal]]
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  calc (pInv ω).adjoint = 1 ∘L (pInv ω).adjoint := (clm_one_comp _).symm
    _ = (pInv ω ∘L combinedDensity d f g ω) ∘L (pInv ω).adjoint := by rw [hpL]
    _ = pInv ω ∘L (pInv ω ∘L combinedDensity d f g ω).adjoint := by
        rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.adjoint_comp, hp_sa]
    _ = pInv ω := by rw [hpL, ContinuousLinearMap.adjoint_one, clm_comp_one]

/-- Integral MSE formula for `optimalSpectralChar` evaluated at arbitrary `(f', g')`, with exact
`4d` exponent `(incWeight d τ ω)⁻¹ ^ 2` in the second integral. -/
theorem theorem_3_1_mse_integral_eq (hτ : 0 < τ)
    (hpInv_sa : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi), IsSelfAdjoint (pInv ω))
    (hpInvR : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      combinedDensity d f g ω ∘L pInv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - Complex.exp (Complex.I * ω * τ)) ^ d • A ω) :
    predictionMSE d τ f' g' B A (optimalSpectralChar d τ g pInv B A_tau C_tau) =
      (2 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        ((incWeight d τ ω)⁻¹ * (spectralPairing (pInv ω ∘L f' ω ∘L pInv ω)
          (cFRes g A_tau C_tau ω) (cFRes g A_tau C_tau ω)).re +
        (incWeight d τ ω)⁻¹ ^ 2 * (spectralPairing (pInv ω ∘L g' ω ∘L pInv ω)
          (cGRes d τ f A C_tau ω) (cGRes d τ f A C_tau ω)).re) := by
  rw [predictionMSE]; congr 1
  refine intervalIntegral.integral_congr_ae_restrict ?_
  rw [Set.uIoc_of_le pi_le]
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hpInv_sa, hpInvR, hA] with
    ω ⟨hω, hexp⟩ hsa hR hAω
  exact predictionMSE_integrand_optimal_eq hω hexp hsa hR hAω

private lemma mse_integrand_optimal_operator_ae (hτ : 0 < τ)
    (hspec : ∀ᵐ ω ∂Iocπ, (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInv ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInv ω = 1)
    (hA : ∀ᵐ ω ∂Iocπ, A_tau ω = (1 - cexp (I * ω * τ)) ^ d • A ω) :
    mseIntegrand d τ f g B A (optimalSpectralChar d τ g pInv B A_tau C_tau) =ᵐ[uIocπ] fun ω ↦
      (((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) (C_tau ω) (C_tau ω) +
        spectralPairing (f ω ∘L pInv ω ∘L g ω) (A ω) (A ω)).re := by
  dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
  filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hspec, hA]
    with ω ⟨hω, hexp⟩ ⟨hfω, hgω, hpL, hpR⟩ hAω
  have hquad : ∀ r : HVec ι, spectralPairing (f ω) r r +
      spectralPairing (g ω) ((I * ω) ^ d • r - A ω) ((I * ω) ^ d • r - A ω) =
      spectralPairing (combinedDensity d f g ω) r r - (I * ω) ^ d * spectralPairing (g ω) r (A ω) -
        (-I * ω) ^ d * spectralPairing (g ω) (A ω) r + spectralPairing (g ω) (A ω) (A ω) :=
    fun r ↦ by
      rw [spectralPairing_sub_left, spectralPairing_sub_right, spectralPairing_sub_right,
        spectralPairing_smul_left, spectralPairing_smul_right, spectralPairing_smul_left,
        spectralPairing_smul_right, show star ((I * (ω : ℂ)) ^ d) = (-I * ω) ^ d by simp,
        ← mul_assoc, mul_I_neg_I_pow, combinedDensity, spectralPairing_op_add,
        spectralPairing_op_smul]; ring
  set GA := transposeOp (g ω) (A_tau ω); set W := GA + C_tau ω
  have hp_sa := pInv_isSelfAdjoint_of_inv hfω hgω hpL
  have ht1 : spectralPairing (combinedDensity d f g ω)
      (invIncFactor d τ ω • transposeOp (pInv ω) W) (invIncFactor d τ ω • transposeOp (pInv ω) W) =
      ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) W W := by
    rw [spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc, star_def, mul_conj,
      normSq_eq_norm_sq, norm_invIncFactor_sq hω hexp, ofReal_inv,
      spectralPairing_transposeOp_left, spectralPairing_transposeOp_right_of_isSelfAdjoint hp_sa,
      ContinuousLinearMap.comp_assoc, hpR, clm_comp_one]
  have ht2 : (I * ω) ^ d * spectralPairing (g ω) (invIncFactor d τ ω • transposeOp (pInv ω) W)
      (A ω) = ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) W GA := by
    rw [spectralPairing_smul_left, ← mul_assoc, pow_I_mul_invIncFactor hexp, mul_assoc,
      spectralPairing_transposeOp_left, show ((1 : ℂ) - cexp (-I * ω * τ)) ^ d =
        star ((1 - cexp (I * ω * τ)) ^ d) by simp [← exp_conj],
      ← spectralPairing_smul_right, ← hAω,
      spectralPairing_transposeOp_right_of_isSelfAdjoint hgω.isSelfAdjoint]
  have ht3 : (-I * ω) ^ d * spectralPairing (g ω) (A ω)
      (invIncFactor d τ ω • transposeOp (pInv ω) W) =
      ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) GA W := by
    rw [spectralPairing_smul_right, ← mul_assoc, neg_pow_I_mul_star_invIncFactor hexp, mul_assoc,
      ← spectralPairing_smul_left, ← hAω,
      spectralPairing_transposeOp_right_of_isSelfAdjoint hp_sa,
      ← spectralPairing_transposeOp_left (g ω) (pInv ω)]
  have hQ : spectralPairing (g ω) (A ω) (A ω) - ((incWeight d τ ω)⁻¹ : ℂ) *
      spectralPairing (pInv ω) GA GA = spectralPairing (f ω ∘L pInv ω ∘L g ω) (A ω) (A ω) := by
    have hcomb_eq : f ω ∘L pInv ω ∘L g ω =
        g ω - ((ω : ℂ) ^ (2 * d)) • (g ω ∘L pInv ω ∘L g ω) := by
      rw [show f ω = combinedDensity d f g ω - ((ω : ℂ) ^ (2 * d)) • g ω by simp [combinedDensity],
        ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
        ← ContinuousLinearMap.comp_assoc, hpR, clm_one_comp]
    rw [show GA = (1 - cexp (I * ω * τ)) ^ d • transposeOp (g ω) (A ω) by
        dsimp [GA]; rw [hAω, map_smul],
      spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc, ← mul_assoc,
      mul_assoc ((incWeight d τ ω)⁻¹ : ℂ), incWeight_inv_mul_sub_conj_pow hexp,
      spectralPairing_transposeOp_left,
      spectralPairing_transposeOp_right_of_isSelfAdjoint hgω.isSelfAdjoint]
    rw [hcomb_eq, spectralPairing_op_sub, spectralPairing_op_smul,
      ← ContinuousLinearMap.comp_assoc]
  rw [mseIntegrand, show incFactor d τ ω • B ω - optimalSpectralChar d τ g pInv B A_tau C_tau ω =
      invIncFactor d τ ω • transposeOp (pInv ω) W by simp [W, GA, optimalSpectralChar],
    hquad, ht1, ht2, ht3]; congr 1
  calc ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) W W -
        ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) W GA -
        ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) GA W +
        spectralPairing (g ω) (A ω) (A ω)
      = ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) (C_tau ω) (C_tau ω) +
          (spectralPairing (g ω) (A ω) (A ω) -
            ((incWeight d τ ω)⁻¹ : ℂ) * spectralPairing (pInv ω) GA GA) := by
        dsimp [W]; simp only [spectralPairing_add_left, spectralPairing_add_right]; ring
    _ = _ := by rw [hQ]

/-- Operator sequence-pairing MSE formula
`⟨b - T_τ a^τ, c⟩ + ⟨Q a, a⟩` for `optimalSpectralChar`. -/
theorem theorem_3_1_mse_operator_eq (hτ : 0 < τ)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hc_sum : Summable fun j ↦ ‖c_seq j‖)
    (hA_ser : A = trigSeries a_seq) (hC_ser : C_tau = trigSeries c_seq)
    (hspec : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInv ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - Complex.exp (Complex.I * ω * τ)) ^ d • A ω)
    (hP_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      volume (-Real.pi) Real.pi)
    (hQ_int : IntervalIntegrable (fun ω ↦ f ω ∘L pInv ω ∘L g ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ l : ℕ, b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c_seq j)) :
    predictionMSE d τ f g B A (optimalSpectralChar d τ g pInv B A_tau C_tau) =
      (seqPairing (fun l ↦ b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j)) c_seq +
        seqPairing (fun l ↦ ∑' j : ℕ, qBlock d f g pInv l j (a_seq j)) a_seq).re := by
  subst hA_ser hC_ser
  have h1 : IIπ (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) *
      spectralPairing (pInv ω) (trigSeries c_seq ω) (trigSeries c_seq ω)) := by
    simpa only [spectralPairing_op_smul] using
      intervalIntegrable_spectralPairing_trigSeries hP_int hc_sum hc_sum
  have h2 := intervalIntegrable_spectralPairing_trigSeries hQ_int ha_sum ha_sum
  rw [predictionMSE, intervalIntegral.integral_congr_ae_restrict
      (mse_integrand_optimal_operator_ae hτ hspec hA),
    show (∫ ω in (-Real.pi)..Real.pi, (((incWeight d τ ω)⁻¹ : ℂ) *
          spectralPairing (pInv ω) (trigSeries c_seq ω) (trigSeries c_seq ω) +
        spectralPairing (f ω ∘L pInv ω ∘L g ω) (trigSeries a_seq ω) (trigSeries a_seq ω)).re) =
      (∫ ω in (-Real.pi)..Real.pi, (((incWeight d τ ω)⁻¹ : ℂ) *
          spectralPairing (pInv ω) (trigSeries c_seq ω) (trigSeries c_seq ω) +
        spectralPairing (f ω ∘L pInv ω ∘L g ω) (trigSeries a_seq ω) (trigSeries a_seq ω))).re from
      reCLM.intervalIntegral_comp_comm (h1.add h2), intervalIntegral.integral_add h1 h2]
  have hcoe : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
  have hleft : (2 * Real.pi)⁻¹ * ((∫ ω in (-Real.pi)..Real.pi, ((incWeight d τ ω)⁻¹ : ℂ) *
        spectralPairing (pInv ω) (trigSeries c_seq ω) (trigSeries c_seq ω)) +
      (∫ ω in (-Real.pi)..Real.pi,
        spectralPairing (f ω ∘L pInv ω ∘L g ω) (trigSeries a_seq ω) (trigSeries a_seq ω))).re =
      (((2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, ((incWeight d τ ω)⁻¹ : ℂ) *
        spectralPairing (pInv ω) (trigSeries c_seq ω) (trigSeries c_seq ω)) +
      ((2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
        spectralPairing (f ω ∘L pInv ω ∘L g ω) (trigSeries a_seq ω) (trigSeries a_seq ω))).re := by
    rw [← hcoe, add_re, add_re, re_ofReal_mul, re_ofReal_mul, mul_add]
  rw [hleft]; congr 1
  have hp_t : (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, ((incWeight d τ ω)⁻¹ : ℂ) *
      spectralPairing (pInv ω) (trigSeries c_seq ω) (trigSeries c_seq ω) =
      seqPairing (fun l ↦ b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j)) c_seq := by
    simp_rw [← spectralPairing_op_smul]
    rw [integral_spectralPairing_trigSeries_eq (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      hP_int c_seq c_seq hc_sum hc_sum]
    refine tsum_congr fun l ↦ ?_
    congr 1; dsimp only; rw [hsolve l]
    exact tsum_congr fun j ↦ by simp [pBlock, transposeOp_smul, smul_smul]
  rw [hp_t, integral_spectralPairing_trigSeries_eq (fun ω ↦ f ω ∘L pInv ω ∘L g ω)
    hQ_int a_seq a_seq ha_sum ha_sum]; rfl

/-- Hilbert-space Pythagorean optimality: `optimalSpectralChar` minimizes `predictionMSE` over all
past-admissible spectral characteristics `h` with integrable MSE integrand. -/
theorem theorem_3_1_pythagorean_optimality (hτ : 0 < τ)
    (ha_sum : Summable fun j ↦ ‖a_seq j‖) (hb_sum : Summable fun j ↦ ‖b_seq j‖)
    (hat_sum : Summable fun j ↦ ‖a_tau j‖) (hc_sum : Summable fun j ↦ ‖c_seq j‖)
    (hA_ser : A = trigSeries a_seq) (hB_ser : B = trigSeries b_seq)
    (hAtau_ser : A_tau = trigSeries a_tau) (hC_ser : C_tau = trigSeries c_seq)
    (hspec : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      (f ω).IsPositive ∧ (g ω).IsPositive ∧
      pInv ω ∘L combinedDensity d f g ω = 1 ∧ combinedDensity d f g ω ∘L pInv ω = 1)
    (hA : ∀ᵐ ω ∂volume.restrict (Set.Ioc (-Real.pi) Real.pi),
      A_tau ω = (1 - Complex.exp (Complex.I * ω * τ)) ^ d • A ω)
    (hP_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • pInv ω)
      volume (-Real.pi) Real.pi)
    (hT_int : IntervalIntegrable (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) • (g ω ∘L pInv ω))
      volume (-Real.pi) Real.pi)
    (hQ_int : IntervalIntegrable (fun ω ↦ f ω ∘L pInv ω ∘L g ω) volume (-Real.pi) Real.pi)
    (hsolve : ∀ l : ℕ, b_seq l - ∑' j : ℕ, tBlock d τ g pInv l j (a_tau j) =
      ∑' j : ℕ, pBlock d τ pInv l j (c_seq j))
    {h : ℝ → HVec ι} (hh_adm : IsPastAdmissible d τ h)
    (hh_int : IntervalIntegrable (mseIntegrand d τ f g B A h) volume (-Real.pi) Real.pi) :
    predictionMSE d τ f g B A (optimalSpectralChar d τ g pInv B A_tau C_tau) ≤
      predictionMSE d τ f g B A h := by
  subst hA_ser hB_ser hAtau_ser hC_ser
  let hStar :=
    optimalSpectralChar d τ g pInv (trigSeries b_seq) (trigSeries a_tau) (trigSeries c_seq)
  have hStar_adm := theorem_3_1_isPastAdmissible hτ hb_sum hat_sum hc_sum rfl rfl rfl
    hP_int hT_int hsolve
  have hStar_int : IIπ (mseIntegrand d τ f g (trigSeries b_seq) (trigSeries a_seq) hStar) := by
    have h1 : IIπ (fun ω ↦ ((incWeight d τ ω)⁻¹ : ℂ) *
        spectralPairing (pInv ω) (trigSeries c_seq ω) (trigSeries c_seq ω)) := by
      simpa only [spectralPairing_op_smul] using
        intervalIntegrable_spectralPairing_trigSeries hP_int hc_sum hc_sum
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr (reCLM.integrable_comp
      (h1.add (intervalIntegrable_spectralPairing_trigSeries hQ_int ha_sum ha_sum)).1)).congr_ae
      (mse_integrand_optimal_operator_ae hτ hspec hA).symm
  let δ : ℝ → HVec ι := fun ω ↦ h ω - hStar ω
  let uδ : ℝ → HVec ι := fun ω ↦ (incFactor d τ ω)⁻¹ • δ ω
  have huδ_int : IIπ uδ := by simpa [uδ, δ, smul_sub] using hh_adm.1.sub hStar_adm.1
  have huδ_zero : ∀ l : ℕ,
      ∫ ω in (-Real.pi)..Real.pi, cexp (-I * ω * l) • uδ ω = 0 := fun l ↦ by
    rw [show (fun ω : ℝ ↦ cexp (-I * ω * l) • uδ ω) =
        fun ω : ℝ ↦ (cexp (-I * ω * l) * (incFactor d τ ω)⁻¹) • h ω -
          (cexp (-I * ω * l) * (incFactor d τ ω)⁻¹) • hStar ω by
        funext ω; dsimp [uδ, δ]; rw [smul_sub, smul_sub, ← smul_smul, ← smul_smul],
      intervalIntegral.integral_sub
        (by simpa [smul_smul] using intervalIntegrable_cexp_neg_smul l hh_adm.1)
        (by simpa [smul_smul] using intervalIntegrable_cexp_neg_smul l hStar_adm.1),
      hh_adm.2 l, hStar_adm.2 l, sub_zero]
  let cross : ℝ → ℝ := fun ω ↦ 2 * (inner ℂ (uδ ω) (trigSeries c_seq ω)).re
  have hcross_zero : ∫ ω in (-Real.pi)..Real.pi, cross ω = 0 := by
    rw [show cross = fun ω ↦ 2 * (inner ℂ (uδ ω) (trigSeries c_seq ω)).re from rfl,
      intervalIntegral.integral_const_mul,
      integral_inner_trigSeries_eq_zero uδ huδ_int huδ_zero c_seq hc_sum, mul_zero]
  have hcross_int : IIπ cross :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le pi_le).mpr (reCLM.integrable_comp
      (intervalIntegrable_inner_trigSeries huδ_int hc_sum).1)).const_mul 2
  let quad : ℝ → ℝ := fun ω ↦
    (spectralPairing (f ω) (δ ω) (δ ω) + ((ω ^ (2 * d) : ℝ) : ℂ) * spectralPairing (g ω) (δ ω)
      (δ ω)).re
  have hae_eq : mseIntegrand d τ f g (trigSeries b_seq) (trigSeries a_seq) h =ᵐ[uIocπ]
      fun ω ↦ mseIntegrand d τ f g (trigSeries b_seq) (trigSeries a_seq) hStar ω -
        cross ω + quad ω := by
    dsimp only [uIocπ]; rw [Set.uIoc_of_le pi_le]
    filter_upwards [ae_ne_zero_and_cexp_ne_one hτ, hspec, hA] with
      ω ⟨hω, hexp⟩ ⟨hfω, hgω, hpL, _⟩ hAω
    have hbh : incFactor d τ ω • trigSeries b_seq ω - h ω =
        (incFactor d τ ω • trigSeries b_seq ω - hStar ω) - δ ω := by simp [δ]
    have hsg : (I * ω) ^ d • (incFactor d τ ω • trigSeries b_seq ω - h ω) - trigSeries a_seq ω =
        ((I * ω) ^ d • (incFactor d τ ω • trigSeries b_seq ω - hStar ω) - trigSeries a_seq ω) -
        (I * ω) ^ d • δ ω := by rw [hbh, smul_sub]; abel
    have hstarI : star ((I * (ω : ℂ)) ^ d) = (-I * ω) ^ d := by simp
    have hgg : spectralPairing (g ω) ((I * ω) ^ d • δ ω) ((I * ω) ^ d • δ ω) =
        ((ω ^ (2 * d) : ℝ) : ℂ) * spectralPairing (g ω) (δ ω) (δ ω) := by
      rw [spectralPairing_smul_left, spectralPairing_smul_right, ← mul_assoc, hstarI,
        mul_I_neg_I_pow, ofReal_pow]
    have hsg1 : spectralPairing (g ω) ((I * ω) ^ d •
          (incFactor d τ ω • trigSeries b_seq ω - hStar ω) - trigSeries a_seq ω)
          ((I * ω) ^ d • δ ω) = ((ω : ℂ) ^ (2 * d)) * spectralPairing (g ω)
          (incFactor d τ ω • trigSeries b_seq ω - hStar ω) (δ ω) -
        (-I * ω) ^ d * spectralPairing (g ω) (trigSeries a_seq ω) (δ ω) := by
      rw [spectralPairing_sub_left, spectralPairing_smul_left, spectralPairing_smul_right,
        spectralPairing_smul_right, ← mul_assoc, hstarI, mul_I_neg_I_pow]
    have hcross_pt : spectralPairing (f ω) (incFactor d τ ω • trigSeries b_seq ω - hStar ω) (δ ω) +
        spectralPairing (g ω) ((I * ω) ^ d •
          (incFactor d τ ω • trigSeries b_seq ω - hStar ω) - trigSeries a_seq ω)
          ((I * ω) ^ d • δ ω) = inner ℂ (uδ ω) (trigSeries c_seq ω) := by
      rw [hsg1, ← add_sub_assoc, ← spectralPairing_op_smul, ← spectralPairing_op_add,
        ← combinedDensity, ← inner_transposeOp_right, ← inner_transposeOp_right,
        ← inner_smul_right, ← inner_sub_right, optimalResidual_pt hexp hpL hAω,
        show δ ω = incFactor d τ ω • uδ ω by
          dsimp [uδ]; rw [smul_smul, mul_comm (incFactor d τ ω) _,
            incFactor_inv_mul_incFactor hω hexp, one_smul],
        inner_smul_left, inner_smul_right, ← mul_assoc, ← star_def,
        star_incFactor_mul_invIncFactor hω hexp, one_mul]
    rw [mseIntegrand, mseIntegrand, hsg, hbh, add_re, add_re,
      spectralPairing_sub_self_re hfω.isSymmetric, spectralPairing_sub_self_re hgω.isSymmetric, hgg]
    have hre := congrArg re hcross_pt; rw [add_re] at hre; dsimp [cross, quad]; linarith
  have hquad_int : IIπ quad :=
    (hh_int.sub (hStar_int.sub hcross_int)).congr_ae (hae_eq.mono fun _ hωeq ↦ by linarith)
  have hquad_nonneg : 0 ≤ ∫ ω in (-Real.pi)..Real.pi, quad ω := by
    rw [intervalIntegral.integral_of_le pi_le]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    filter_upwards [ae_imp_of_ae_restrict hspec] with ω hωmem hmem
    obtain ⟨hfω, hgω, _, _⟩ := hωmem hmem
    dsimp [quad]; rw [re_ofReal_mul]
    exact add_nonneg (spectralPairing_nonneg_of_isPositive hfω (δ ω))
      (mul_nonneg (Even.pow_nonneg ⟨d, two_mul d⟩ ω)
        (spectralPairing_nonneg_of_isPositive hgω (δ ω)))
  rw [predictionMSE, predictionMSE]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [intervalIntegral.integral_congr_ae_restrict hae_eq,
    intervalIntegral.integral_add (hStar_int.sub hcross_int) hquad_int,
    intervalIntegral.integral_sub hStar_int hcross_int, hcross_zero, sub_zero]; linarith

end InfiniteHorizonOptimality

end Papers.arxiv_2401_08642
