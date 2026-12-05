module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.SobolevPair
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Analysis for Dimer FPUT Periodic Traveling Waves

This module formalizes the dimer dispersion relations, critical frequency analysis,
linearization operators, and explicit kernel/cokernel eigenbasis vectors for general
heterogeneous dimer Fermi–Pasta–Ulam–Tsingou lattices (`arXiv:2412.17733v1`), building on
`Papers.arxiv-2412.17733.SobolevPair`.

## Main declarations

* `Papers.arxiv_2412_17733.dimerMassMatrix`, `mulMassMatrix`, `symbolD`, `symbolDPrime`,
  `symbolL`, `symbolLPrime`, `rhoTilde`, `eigvalPlus`, `eigvalMinus`, `speedOfSound`,
  `criticalFreq`: material matrices, Fourier symbols, optical/acoustic dispersion eigenvalues,
  speed of sound, and critical frequency.
* `Papers.arxiv_2412_17733.c_sq_mul_sq_eq_eigvalMinus_iff`, `existsUnique_criticalFreq`,
  `criticalFreq_ge`, `criticalFreq_le`, `exists_pos_le_two_mul_c_sq_mul_criticalFreq_sub_deriv`:
  dispersion curve intersections and uniform transversality above the speed of sound.
* `Papers.arxiv_2412_17733.linD`, `linL`, `linLPrime`, `muVec`, `Nu_c`, `nub0`, `nub1`, `nub2`,
  `nub0_orthonormal_nub1_nub2`: linear differential-difference operators, parameter regularity,
  and orthonormal kernel basis vectors.

## Source correspondence

* `arXiv:2412.17733v1`, Section 2 (`thm: eigenvalues`, `eqn: speed of sound`, `eqn: omegac-ineq`,
  `eqn: omegac transversality`, `eqn: nub0`, `eqn: nub1`, `eqn: nub2`, `eqn: Nu-c`,
  `eqn: nub derivatives`, `eqn: nub shifts`, `eqn: nub ortho equiv`) and Appendix A.4.

## Formalization Notes

* `criticalFreq_ge` and `criticalFreq_le` replace `c` by `|c|` in the denominator of
  `eqn: omegac-ineq` so the two-sided critical-frequency estimate holds for negative supersonic
  wave speeds `c < -c_⋆`.
* `Nu_c` uses the true `L²` normalization `√2 * ‖μ_c‖` (`4 κ cos²(ω_c)` rather than the printed
  `((1 - κ)² + 4 κ cos(ω_c))²`), which remains strictly positive for all `|c| > c_⋆` and makes
  `nub1` and `nub2` unit-norm.
-/

@[expose] public section

noncomputable section

open Complex Filter Real Sobolev Topology TauCeti
open scoped InnerProductSpace Matrix Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Dimer material data and spectral functions -/

section SpectralData

/-- The `2 × 2` dimer mass matrix `M = diag(1, m)`. -/
def dimerMassMatrix (m : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => m | _, _ => 0

@[simp] theorem dimerMassMatrix_zero_zero (m : ℝ) : dimerMassMatrix m 0 0 = 1 := rfl
@[simp] theorem dimerMassMatrix_zero_one (m : ℝ) : dimerMassMatrix m 0 1 = 0 := rfl
@[simp] theorem dimerMassMatrix_one_zero (m : ℝ) : dimerMassMatrix m 1 0 = 0 := rfl
@[simp] theorem dimerMassMatrix_one_one (m : ℝ) : dimerMassMatrix m 1 1 = m := rfl

/-- Linear action `(φ₁, φ₂) ↦ (φ₁, m φ₂)` of the dimer mass matrix on `SobolevPair s`. -/
def mulMassMatrix {s : ℝ} (m : ℝ) : SobolevPair s →L[ℝ] SobolevPair s :=
  pairDiagCLM (ContinuousLinearMap.id ℝ _) (m • ContinuousLinearMap.id ℝ _)

theorem mulMassMatrix_apply {s : ℝ} (m : ℝ) (φ : SobolevPair s) :
    mulMassMatrix m φ = WithLp.toLp 2 (φ.fst, m • φ.snd) :=
  rfl

@[simp]
theorem mulMassMatrix_fst {s : ℝ} (m : ℝ) (φ : SobolevPair s) :
    (mulMassMatrix m φ).fst = φ.fst :=
  rfl

@[simp]
theorem mulMassMatrix_snd {s : ℝ} (m : ℝ) (φ : SobolevPair s) :
    (mulMassMatrix m φ).snd = m • φ.snd :=
  rfl

@[simp]
theorem coeffPair_mulMassMatrix {s : ℝ} (m : ℝ) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (mulMassMatrix m φ) n =
      ((dimerMassMatrix m).map Complex.ofReal).toEuclideanLin (coeffPair φ n) := by
  ext i
  fin_cases i <;> simp [mulMassMatrix, dimerMassMatrix, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Complex.real_smul]

/-- Fourier symbol matrix `D̃(K)` of the linearized spring difference operator `D[ω]`. -/
def symbolD (κ K : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 + κ : ℝ)
    | 0, 1 => -(Complex.exp (I * K) + (κ : ℂ) * Complex.exp (-I * K))
    | 1, 0 => -((κ : ℂ) * Complex.exp (I * K) + Complex.exp (-I * K))
    | 1, 1 => (1 + κ : ℝ)

@[simp] theorem symbolD_zero_zero (κ K : ℝ) : symbolD κ K 0 0 = (1 + κ : ℝ) := rfl
@[simp]
theorem symbolD_zero_one (κ K : ℝ) :
    symbolD κ K 0 1 = -(Complex.exp (I * K) + (κ : ℂ) * Complex.exp (-I * K)) := rfl
@[simp]
theorem symbolD_one_zero (κ K : ℝ) :
    symbolD κ K 1 0 = -((κ : ℂ) * Complex.exp (I * K) + Complex.exp (-I * K)) := rfl
@[simp] theorem symbolD_one_one (κ K : ℝ) : symbolD κ K 1 1 = (1 + κ : ℝ) := rfl

/-- Derivative `D̃'(K)` of the Fourier symbol matrix `D̃(K)` with respect to `K`. -/
def symbolDPrime (κ K : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 1 => -I * (Complex.exp (I * K) - (κ : ℂ) * Complex.exp (-I * K))
    | 1, 0 => -I * ((κ : ℂ) * Complex.exp (I * K) - Complex.exp (-I * K))
    | _, _ => 0

@[simp] theorem symbolDPrime_zero_zero (κ K : ℝ) : symbolDPrime κ K 0 0 = 0 := rfl
@[simp]
theorem symbolDPrime_zero_one (κ K : ℝ) :
    symbolDPrime κ K 0 1 = -I * (Complex.exp (I * K) - (κ : ℂ) * Complex.exp (-I * K)) := rfl
@[simp]
theorem symbolDPrime_one_zero (κ K : ℝ) :
    symbolDPrime κ K 1 0 = -I * ((κ : ℂ) * Complex.exp (I * K) - Complex.exp (-I * K)) := rfl
@[simp] theorem symbolDPrime_one_one (κ K : ℝ) : symbolDPrime κ K 1 1 = 0 := rfl

/-- Fourier symbol matrix `L̃_c(K) = -c² K² M + D̃(K)`. -/
def symbolL (κ m c K : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(((c ^ 2 * K ^ 2 : ℝ) : ℂ)) • (dimerMassMatrix m).map Complex.ofReal + symbolD κ K

theorem symbolL_def (κ m c K : ℝ) :
    symbolL κ m c K =
      -(((c ^ 2 * K ^ 2 : ℝ) : ℂ)) • (dimerMassMatrix m).map Complex.ofReal + symbolD κ K :=
  rfl

@[simp]
theorem symbolL_zero_zero (κ m c K : ℝ) :
    symbolL κ m c K 0 0 = -((c ^ 2 * K ^ 2 : ℝ) : ℂ) + (1 + κ : ℝ) := by
  simp [symbolL]

@[simp]
theorem symbolL_zero_one (κ m c K : ℝ) :
    symbolL κ m c K 0 1 = -(Complex.exp (I * K) + (κ : ℂ) * Complex.exp (-I * K)) := by
  simp [symbolL]

@[simp]
theorem symbolL_one_zero (κ m c K : ℝ) :
    symbolL κ m c K 1 0 = -((κ : ℂ) * Complex.exp (I * K) + Complex.exp (-I * K)) := by
  simp [symbolL]

@[simp]
theorem symbolL_one_one (κ m c K : ℝ) :
    symbolL κ m c K 1 1 = -((c ^ 2 * K ^ 2 : ℝ) : ℂ) * m + (1 + κ : ℝ) := by
  simp [symbolL]

/-- Derivative `L̃_c'(K) = -2 c² K M + D̃'(K)` of `L̃_c(K)` with respect to `K`. -/
def symbolLPrime (κ m c K : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(((2 * c ^ 2 * K : ℝ) : ℂ)) • (dimerMassMatrix m).map Complex.ofReal + symbolDPrime κ K

theorem symbolLPrime_def (κ m c K : ℝ) :
    symbolLPrime κ m c K =
      -(((2 * c ^ 2 * K : ℝ) : ℂ)) • (dimerMassMatrix m).map Complex.ofReal + symbolDPrime κ K :=
  rfl

@[simp]
theorem symbolLPrime_zero_zero (κ m c K : ℝ) :
    symbolLPrime κ m c K 0 0 = -((2 * c ^ 2 * K : ℝ) : ℂ) := by
  simp [symbolLPrime]

@[simp]
theorem symbolLPrime_zero_one (κ m c K : ℝ) :
    symbolLPrime κ m c K 0 1 = -I * (Complex.exp (I * K) - (κ : ℂ) * Complex.exp (-I * K)) := by
  simp [symbolLPrime]

@[simp]
theorem symbolLPrime_one_zero (κ m c K : ℝ) :
    symbolLPrime κ m c K 1 0 = -I * ((κ : ℂ) * Complex.exp (I * K) - Complex.exp (-I * K)) := by
  simp [symbolLPrime]

@[simp]
theorem symbolLPrime_one_one (κ m c K : ℝ) :
    symbolLPrime κ m c K 1 1 = -((2 * c ^ 2 * K : ℝ) : ℂ) * m := by
  simp [symbolLPrime]

theorem symbolD_neg (κ K : ℝ) : symbolD κ (-K) = (symbolD κ K).map star := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symbolD, ← Complex.exp_conj, Complex.conj_ofReal]

theorem symbolD_conjTranspose (κ K : ℝ) : (symbolD κ K)ᴴ = symbolD κ K := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symbolD, Matrix.conjTranspose_apply, ← Complex.exp_conj, Complex.conj_ofReal] <;> ring

theorem symbolL_neg (κ m c K : ℝ) : symbolL κ m c (-K) = (symbolL κ m c K).map star := by
  ext i j
  have hD := congrFun (congrFun (symbolD_neg κ K) i) j
  fin_cases i <;> fin_cases j
  · simp [symbolL, dimerMassMatrix, Complex.conj_ofReal]
  · simpa [symbolL, dimerMassMatrix] using hD
  · simpa [symbolL, dimerMassMatrix] using hD
  · simp [symbolL, dimerMassMatrix, Complex.conj_ofReal]

theorem symbolL_conjTranspose (κ m c K : ℝ) : (symbolL κ m c K)ᴴ = symbolL κ m c K := by
  ext i j
  have hD := congrFun (congrFun (symbolD_conjTranspose κ K) i) j
  fin_cases i <;> fin_cases j
  · simp [symbolL, dimerMassMatrix, Matrix.conjTranspose_apply]
  · simpa [symbolL, dimerMassMatrix, Matrix.conjTranspose_apply] using hD
  · simpa [symbolL, dimerMassMatrix, Matrix.conjTranspose_apply] using hD
  · simp [symbolL, dimerMassMatrix, Matrix.conjTranspose_apply]

/-- Discriminant radical `ρ̃(K)` in the eigenvalues of `M⁻¹ D̃(K)` (`w = 1 / m`). -/
def rhoTilde (κ w K : ℝ) : ℝ :=
  √((1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2))

theorem rhoTilde_def (κ w K : ℝ) :
    rhoTilde κ w K =
      √((1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2)) :=
  rfl

/-- Larger (optical) dispersion eigenvalue `λ̃_+(K)` of `M⁻¹ D̃(K)`. -/
def eigvalPlus (κ w K : ℝ) : ℝ :=
  ((1 + κ) * (1 + w) + rhoTilde κ w K) / 2

theorem eigvalPlus_def (κ w K : ℝ) :
    eigvalPlus κ w K = ((1 + κ) * (1 + w) + rhoTilde κ w K) / 2 :=
  rfl

/-- Smaller (acoustic) dispersion eigenvalue `λ̃_-(K)` of `M⁻¹ D̃(K)`. -/
def eigvalMinus (κ w K : ℝ) : ℝ :=
  ((1 + κ) * (1 + w) - rhoTilde κ w K) / 2

theorem eigvalMinus_def (κ w K : ℝ) :
    eigvalMinus κ w K = ((1 + κ) * (1 + w) - rhoTilde κ w K) / 2 :=
  rfl

/-- Long-wave speed of sound `c_⋆ = √(4 κ w / ((1 + κ)(1 + w)))` (`w = 1 / m`). -/
def speedOfSound (κ w : ℝ) : ℝ :=
  √(4 * κ * w / ((1 + κ) * (1 + w)))

theorem speedOfSound_def (κ w : ℝ) :
    speedOfSound κ w = √(4 * κ * w / ((1 + κ) * (1 + w))) :=
  rfl

private theorem rad_eq_sin (κ w K : ℝ) :
    (1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2) =
      ((1 + κ) * (1 + w)) ^ 2 - 16 * κ * w * Real.sin K ^ 2 := by
  linear_combination 16 * κ * w * Real.sin_sq_add_cos_sq K

private theorem rad_eq_diff (κ w K : ℝ) :
    (1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2) =
      ((1 + κ) * (1 - w)) ^ 2 + 4 * w * (1 - κ) ^ 2 + 16 * κ * w * Real.cos K ^ 2 := by
  ring

private theorem rad_pos {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hhet : 1 < w ∨ 1 < κ) (K : ℝ) :
    0 < (1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2) := by
  rw [rad_eq_diff]
  rcases hhet with hw1 | hκ1
  · have : 0 < ((1 + κ) * (1 - w)) ^ 2 := sq_pos_iff.mpr (by nlinarith)
    linarith [show 0 ≤ 4 * w * (1 - κ) ^ 2 by positivity,
      show 0 ≤ 16 * κ * w * Real.cos K ^ 2 by positivity]
  · have : 0 < 4 * w * (1 - κ) ^ 2 := mul_pos (by positivity) (sq_pos_iff.mpr (by linarith))
    linarith [sq_nonneg ((1 + κ) * (1 - w)), show 0 ≤ 16 * κ * w * Real.cos K ^ 2 by positivity]

theorem rhoTilde_pos {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hhet : 1 < w ∨ 1 < κ) (K : ℝ) :
    0 < rhoTilde κ w K :=
  Real.sqrt_pos.2 (rad_pos hκ hw hhet K)

theorem rhoTilde_sq {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) :
    rhoTilde κ w K ^ 2 = ((1 + κ) * (1 + w)) ^ 2 - 16 * κ * w * Real.sin K ^ 2 := by
  rw [rhoTilde, Real.sq_sqrt (by positivity), rad_eq_sin]

theorem rhoTilde_sq_diff {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) :
    rhoTilde κ w K ^ 2 =
      ((1 + κ) * (1 - w)) ^ 2 + 4 * w * (1 - κ) ^ 2 + 16 * κ * w * Real.cos K ^ 2 := by
  rw [rhoTilde, Real.sq_sqrt (by positivity), rad_eq_diff]

theorem rhoTilde_neg (κ w K : ℝ) : rhoTilde κ w (-K) = rhoTilde κ w K := by simp [rhoTilde]
theorem eigvalPlus_neg (κ w K : ℝ) : eigvalPlus κ w (-K) = eigvalPlus κ w K := by
  simp [eigvalPlus, rhoTilde_neg]
theorem eigvalMinus_neg (κ w K : ℝ) : eigvalMinus κ w (-K) = eigvalMinus κ w K := by
  simp [eigvalMinus, rhoTilde_neg]

theorem rhoTilde_le {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) :
    rhoTilde κ w K ≤ (1 + κ) * (1 + w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [rad_eq_sin]
  nlinarith [sq_nonneg (Real.sin K), mul_pos hκ hw]

theorem eigvalPlus_add_eigvalMinus (κ w K : ℝ) :
    eigvalPlus κ w K + eigvalMinus κ w K = (1 + κ) * (1 + w) := by
  simp only [eigvalPlus, eigvalMinus]; ring

theorem eigvalPlus_mul_eigvalMinus {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) :
    eigvalPlus κ w K * eigvalMinus κ w K = 4 * κ * w * Real.sin K ^ 2 := by
  simp only [eigvalPlus, eigvalMinus]
  linarith [rhoTilde_sq hκ hw K]

theorem eigvalPlus_pos {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) : 0 < eigvalPlus κ w K := by
  have ha : 0 < (1 + κ) * (1 + w) := by positivity
  have hr : 0 ≤ rhoTilde κ w K := Real.sqrt_nonneg _
  rw [eigvalPlus]; linarith

theorem eigvalMinus_nonneg {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) :
    0 ≤ eigvalMinus κ w K := by
  rw [eigvalMinus]; linarith [rhoTilde_le hκ hw K]

theorem eigvalPlus_pi_div_two_le {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) :
    eigvalPlus κ w (π / 2) ≤ eigvalPlus κ w K := by
  simp only [eigvalPlus, rhoTilde]
  have hle :
      (1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos (π / 2) ^ 2) ≤
        (1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos K ^ 2) := by
    rw [Real.cos_pi_div_two]
    nlinarith [sq_nonneg (Real.cos K), mul_pos hκ hw]
  linarith [Real.sqrt_le_sqrt hle]

theorem eigvalPlus_le {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (K : ℝ) :
    eigvalPlus κ w K ≤ (1 + κ) * (1 + w) := by
  rw [eigvalPlus]; linarith [rhoTilde_le hκ hw K]

theorem eigvalPlus_pi_div_two_ge_one_add {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) :
    1 + κ ≤ eigvalPlus κ w (π / 2) ∧ (1 + κ) * w ≤ eigvalPlus κ w (π / 2) := by
  have hsq : ((1 + κ) * (1 - w)) ^ 2 ≤ rhoTilde κ w (π / 2) ^ 2 := by
    rw [rhoTilde_sq_diff hκ hw, Real.cos_pi_div_two]; nlinarith [sq_nonneg (1 - κ)]
  have hr : 0 ≤ rhoTilde κ w (π / 2) := Real.sqrt_nonneg _
  have h1 : (1 + κ) * (1 - w) ≤ rhoTilde κ w (π / 2) := by nlinarith
  have h2 : -((1 + κ) * (1 - w)) ≤ rhoTilde κ w (π / 2) := by nlinarith
  constructor <;> rw [eigvalPlus] <;> linarith

theorem eigvalPlus_ge_half_sum_cos {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hhet : 1 < w ∨ 1 < κ)
    (K : ℝ) :
    (1 + κ) * (1 + w) * (1 + Real.cos K) / 2 ≤ eigvalPlus κ w K := by
  have ha : 0 < (1 + κ) * (1 + w) := by positivity
  have hsq : ((1 + κ) * (1 + w) * Real.cos K) ^ 2 ≤ rhoTilde κ w K ^ 2 := by
    rw [rhoTilde_sq hκ hw]
    have hdiff : ((1 + κ) * (1 + w)) ^ 2 - 16 * κ * w > 0 := by
      have := rad_pos hκ hw hhet (π / 2); rw [rad_eq_sin, Real.sin_pi_div_two] at this; linarith
    have h1 := Real.sin_sq_add_cos_sq K
    have hcos_le : Real.cos K ^ 2 ≤ 1 := Real.cos_sq_le_one K
    nlinarith
  have hr : 0 ≤ rhoTilde κ w K := Real.sqrt_nonneg _
  have hle : (1 + κ) * (1 + w) * Real.cos K ≤ rhoTilde κ w K := by nlinarith
  rw [eigvalPlus]; linarith

theorem det_symbolL_eq {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (c K : ℝ) :
    (symbolL κ m c K).det =
      (m : ℂ) * ((c ^ 2 * K ^ 2 - eigvalPlus κ (1 / m) K : ℝ) : ℂ) *
        ((c ^ 2 * K ^ 2 - eigvalMinus κ (1 / m) K : ℝ) : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hprod :
      (Complex.exp (I * K) + (κ : ℂ) * Complex.exp (-I * K)) *
          ((κ : ℂ) * Complex.exp (I * K) + Complex.exp (-I * K)) =
        (((1 + κ) ^ 2 - 4 * κ * Real.sin K ^ 2 : ℝ) : ℂ) := by
    have hexp1 : Complex.exp (I * K) = (Real.cos K : ℂ) + (Real.sin K : ℂ) * I := by
      rw [mul_comm I (K : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hexp2 : Complex.exp (-I * K) = (Real.cos K : ℂ) - (Real.sin K : ℂ) * I := by
      rw [show (-I * K : ℂ) = ((-K : ℝ) : ℂ) * I by simp only [Complex.ofReal_neg]; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have hs : (Real.sin K : ℂ) ^ 2 + (Real.cos K : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq K
    rw [hexp1, hexp2]
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    linear_combination (1 + (κ : ℂ)) ^ 2 * hs -
      (1 - (κ : ℂ)) ^ 2 * ((Real.sin K : ℂ) ^ 2) * Complex.I_sq
  rw [Matrix.det_fin_two]
  simp only [symbolL, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
    dimerMassMatrix, symbolD, smul_eq_mul]
  have hmulC : ((eigvalPlus κ (1 / m) K * eigvalMinus κ (1 / m) K : ℝ) : ℂ) =
      ((4 * κ * (1 / m) * Real.sin K ^ 2 : ℝ) : ℂ) :=
    congrArg Complex.ofReal (eigvalPlus_mul_eigvalMinus hκ (one_div_pos.2 hm) K)
  have haddC : ((eigvalPlus κ (1 / m) K + eigvalMinus κ (1 / m) K : ℝ) : ℂ) =
      (((1 + κ) * (1 + 1 / m) : ℝ) : ℂ) :=
    congrArg Complex.ofReal (eigvalPlus_add_eigvalMinus κ (1 / m) K)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_zero, Complex.ofReal_ofNat]
    at hmulC haddC hprod ⊢
  field_simp [hm0] at hmulC haddC
  linear_combination (c : ℂ) ^ 2 * (K : ℂ) ^ 2 * haddC - hmulC - hprod

end SpectralData

/-! ### Dispersion intersections and critical frequency (Theorem 2.1) -/

section Eigenvalues

/-- Acoustic branch intersection (`thm: eigenvalues` (i)): for `|c| > c_⋆`, `c² K² = λ̃_-(K)`
if and only if `K = 0`. -/
theorem c_sq_mul_sq_eq_eigvalMinus_iff {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (K : ℝ) :
    c ^ 2 * K ^ 2 = eigvalMinus κ (1 / m) K ↔ K = 0 := by
  have hw : 0 < 1 / m := one_div_pos.2 hm
  constructor
  · intro hK
    by_contra hK0
    wlog hKpos : 0 < K generalizing K
    · exact this (-K) (by simpa [eigvalMinus_neg] using hK) (neg_ne_zero.2 hK0)
        (lt_of_le_of_ne (neg_nonneg.2 (not_lt.1 hKpos)) (neg_ne_zero.2 hK0).symm)
    set w := 1 / m; set a := (1 + κ) * (1 + w); set b := 4 * κ * w
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hc2 : b / a < c ^ 2 := by
      have hsq : speedOfSound κ w ^ 2 < |c| ^ 2 :=
        (sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg c)).2 hc
      rwa [speedOfSound, Real.sq_sqrt (by positivity), sq_abs] at hsq
    have hlt1 : (b / a) * K ^ 2 < eigvalMinus κ w K := by
      rw [← hK]; exact mul_lt_mul_of_pos_right hc2 (sq_pos_iff.2 hKpos.ne')
    have hep : 0 < eigvalPlus κ w K := eigvalPlus_pos hκ hw K
    have hlt2 : (b / a) * K ^ 2 * eigvalPlus κ w K < b * Real.sin K ^ 2 := by
      calc (b / a) * K ^ 2 * eigvalPlus κ w K < eigvalMinus κ w K * eigvalPlus κ w K :=
          mul_lt_mul_of_pos_right hlt1 hep
        _ = b * Real.sin K ^ 2 := by rw [mul_comm, eigvalPlus_mul_eigvalMinus hκ hw K]
    have hlt3 : K ^ 2 * eigvalPlus κ w K < a * Real.sin K ^ 2 := by
      have h4 := mul_lt_mul_of_pos_left hlt2 ha
      have ha0 : a ≠ 0 := ha.ne'
      have h5 : a * ((b / a) * K ^ 2 * eigvalPlus κ w K) = b * (K ^ 2 * eigvalPlus κ w K) := by
        field_simp [ha0]
      rw [h5] at h4; nlinarith
    rcases le_or_gt K (π / 2) with hKpi | hKpi
    · have hep_ge := eigvalPlus_ge_half_sum_cos hκ hw hhet K
      have h1m : 1 - Real.cos K = 2 * Real.sin (K / 2) ^ 2 := by
        have := Real.cos_two_mul (K / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this
        linarith [Real.sin_sq_add_cos_sq (K / 2)]
      have hss : Real.sin K ^ 2 = (1 - Real.cos K) * (1 + Real.cos K) := by
        linarith [Real.sin_sq_add_cos_sq K]
      have hsin_le : Real.sin K ^ 2 ≤ K ^ 2 * (1 + Real.cos K) / 2 := by
        rw [hss, h1m]; nlinarith [Real.sin_sq_le_sq (x := K / 2)]
      have hcos_nn : 0 ≤ Real.cos K := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hKpi⟩
      nlinarith [sq_pos_iff.2 hKpos.ne']
    · have hep_gt : a / 2 < eigvalPlus κ w K := by
        rw [eigvalPlus]; linarith [rhoTilde_pos hκ hw hhet K]
      have hK2 : 2 < K ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [Real.sin_sq_le_one K]
  · rintro rfl
    have hr0 : rhoTilde κ (1 / m) 0 = (1 + κ) * (1 + 1 / m) := by
      have hsq : rhoTilde κ (1 / m) 0 ^ 2 = ((1 + κ) * (1 + 1 / m)) ^ 2 := by
        rw [rhoTilde_sq hκ hw 0]; simp
      exact (pow_left_inj₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq
    rw [eigvalMinus, hr0]; ring

/-- Derivative of `eigvalPlus κ w` at `K`. -/
theorem hasDerivAt_eigvalPlus {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hhet : 1 < w ∨ 1 < κ)
    (K : ℝ) :
    HasDerivAt (eigvalPlus κ w)
      (-8 * κ * w * Real.sin K * Real.cos K / rhoTilde κ w K) K := by
  let f : ℝ → ℝ := fun x ↦
    (1 + w) ^ 2 * (1 - κ) ^ 2 + 4 * κ * ((1 - w) ^ 2 + 4 * w * Real.cos x ^ 2)
  have hf : HasDerivAt f (-32 * κ * w * Real.sin K * Real.cos K) K := by
    refine (((((Real.hasDerivAt_cos K).pow 2).const_mul (4 * w)).const_add
      ((1 - w) ^ 2)).const_mul (4 * κ)).const_add ((1 + w) ^ 2 * (1 - κ) ^ 2) |>.congr_deriv ?_
    ring
  have hdiv := ((hf.sqrt (rad_pos hκ hw hhet K).ne').const_add ((1 + κ) * (1 + w))).div_const 2
  refine hdiv.congr_deriv ?_
  have hr : rhoTilde κ w K = √(f K) := rfl
  rw [hr]; ring

theorem deriv_eigvalPlus {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hhet : 1 < w ∨ 1 < κ) (K : ℝ) :
    deriv (eigvalPlus κ w) K = -8 * κ * w * Real.sin K * Real.cos K / rhoTilde κ w K :=
  (hasDerivAt_eigvalPlus hκ hw hhet K).deriv

/-- Uniform transversality lower bound at every positive root `K > 0` of `c² K² = λ̃_+(K)`. -/
theorem two_mul_c_sq_mul_sub_deriv_eigvalPlus_gt {κ m c K : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    (hK : 0 < K) (hroot : c ^ 2 * K ^ 2 = eigvalPlus κ (1 / m) K) :
    (√2 - 1) * √(4 * κ * (1 / m)) < 2 * c ^ 2 * K - deriv (eigvalPlus κ (1 / m)) K := by
  set w := 1 / m; set a := (1 + κ) * (1 + w); set b := 4 * κ * w; set ρ := rhoTilde κ w K
  have hw : 0 < w := one_div_pos.2 hm
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hρ : 0 < ρ := rhoTilde_pos hκ hw hhet K
  have hc2_pos : 0 < c ^ 2 := sq_pos_iff.2 (abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hc))
  have hc2 : b / a < c ^ 2 := by
    have hsq : speedOfSound κ w ^ 2 < |c| ^ 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (abs_nonneg c)).2 hc
    rwa [speedOfSound, Real.sq_sqrt (by positivity), sq_abs] at hsq
  have hK2 : K ^ 2 < a * (a + ρ) / (2 * b) := by
    have heq : K ^ 2 = (a + ρ) / (2 * c ^ 2) := by
      have h' : c ^ 2 * K ^ 2 = (a + ρ) / 2 := hroot
      rw [eq_div_iff (by positivity)]
      linarith
    rw [heq]
    calc (a + ρ) / (2 * c ^ 2) < (a + ρ) / (2 * (b / a)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
      _ = a * (a + ρ) / (2 * b) := by field_simp [ha.ne', hb.ne']
  have h2cK_sq : 2 * b < (2 * c ^ 2 * K) ^ 2 := by
    have heq : 2 * c ^ 2 * K = (a + ρ) / K := by
      have h' : c ^ 2 * K ^ 2 = (a + ρ) / 2 := hroot
      rw [eq_div_iff hK.ne']
      linarith
    rw [heq, div_pow]
    have hdiv : (a + ρ) ^ 2 / (a * (a + ρ) / (2 * b)) < (a + ρ) ^ 2 / K ^ 2 :=
      div_lt_div_of_pos_left (sq_pos_iff.2 (by positivity)) (sq_pos_iff.2 hK.ne') hK2
    have hsimp : (a + ρ) ^ 2 / (a * (a + ρ) / (2 * b)) = 2 * b * (a + ρ) / a := by
      have hap : a + ρ ≠ 0 := by positivity
      field_simp [ha.ne', hb.ne', hap]
    rw [hsimp] at hdiv
    have h2b : 2 * b < 2 * b * (a + ρ) / a := (lt_div_iff₀ ha).2 (by nlinarith)
    exact h2b.trans hdiv
  have h2cK_gt : √(2 * b) < 2 * c ^ 2 * K := (Real.sqrt_lt' (by positivity)).2 h2cK_sq
  have hderiv : deriv (eigvalPlus κ w) K = -2 * b * Real.sin K * Real.cos K / ρ := by
    rw [deriv_eigvalPlus hκ hw hhet K]; change _ = -2 * (4 * κ * w) * Real.sin K * Real.cos K / ρ
    ring
  have hderiv_sq : deriv (eigvalPlus κ w) K ^ 2 < b := by
    rw [hderiv, div_pow, div_lt_iff₀ (sq_pos_iff.2 hρ.ne')]
    have hdiff : 0 < a ^ 2 - 4 * b := by
      have := rad_pos hκ hw hhet (π / 2); rw [rad_eq_sin, Real.sin_pi_div_two] at this; linarith
    have hρsq : ρ ^ 2 = (a ^ 2 - 4 * b) + 4 * b * Real.cos K ^ 2 := by
      have h1 := rhoTilde_sq hκ hw K
      have h2 := Real.sin_sq_add_cos_sq K
      dsimp only [ρ, a, b, w] at h1 ⊢
      rw [h1]
      linear_combination -16 * κ * (1 / m) * h2
    have hsin : Real.sin K ^ 2 ≤ 1 := Real.sin_sq_le_one K
    have hnonneg : 0 ≤ b * Real.cos K ^ 2 * (1 - Real.sin K ^ 2) :=
      mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) (by linarith)
    nlinarith [mul_pos hb hdiff]
  have hderiv_lt : deriv (eigvalPlus κ w) K < √b :=
    lt_of_le_of_lt (le_abs_self _) ((abs_lt_of_sq_lt_sq'
      (by simpa only [sq_abs, Real.sq_sqrt hb.le] using hderiv_sq) (Real.sqrt_nonneg b)).2)
  rw [Real.sqrt_mul zero_le_two b] at h2cK_gt; linarith

/-- Existence and uniqueness of the critical frequency (`thm: eigenvalues` (ii)). -/
theorem existsUnique_criticalFreq {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ∃! ω : ℝ, 0 < ω ∧ c ^ 2 * ω ^ 2 = eigvalPlus κ (1 / m) ω := by
  set w := 1 / m; set a := (1 + κ) * (1 + w)
  have hw : 0 < w := one_div_pos.2 hm
  have hc_ne : c ≠ 0 := abs_pos.1 ((Real.sqrt_nonneg _).trans_lt hc)
  let f : ℝ → ℝ := fun K ↦ c ^ 2 * K ^ 2 - eigvalPlus κ w K
  have hf_cont : Continuous f := by
    refine (continuous_const.mul (continuous_pow 2)).sub ?_
    unfold eigvalPlus rhoTilde
    fun_prop
  have hf0 : f 0 < 0 := by
    simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub]
    linarith [eigvalPlus_pos hκ hw 0]
  let K₁ : ℝ := √(a + 1) / |c|
  have hK₁_pos : 0 < K₁ := div_pos (Real.sqrt_pos.2 (by positivity)) (abs_pos.2 hc_ne)
  have hfK₁ : 0 < f K₁ := by
    have hc2K1 : c ^ 2 * K₁ ^ 2 = a + 1 := by
      rw [show K₁ ^ 2 = (a + 1) / c ^ 2 by rw [div_pow, Real.sq_sqrt (by positivity), sq_abs],
        mul_div_cancel₀ _ (sq_pos_iff.2 hc_ne).ne']
    simp only [f]; linarith [eigvalPlus_le hκ hw K₁]
  obtain ⟨ω₀, hω₀Icc, hω₀eq⟩ :=
    intermediate_value_Icc hK₁_pos.le hf_cont.continuousOn ⟨hf0.le, hfK₁.le⟩
  have hω₀pos : 0 < ω₀ := lt_of_le_of_ne hω₀Icc.1 (fun h ↦ by subst h; linarith [hf0, hω₀eq])
  have hω₀root : c ^ 2 * ω₀ ^ 2 = eigvalPlus κ w ω₀ := sub_eq_zero.1 hω₀eq
  refine ⟨ω₀, ⟨hω₀pos, hω₀root⟩, ?_⟩
  intro ω' ⟨hω'pos, hω'root⟩
  clear hω₀Icc hω₀eq
  by_contra hne
  wlog hlt : ω₀ < ω' generalizing ω₀ ω'
  · exact this ω' hω'pos hω'root ω₀ hω₀pos hω₀root (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) hne)
  have hfderiv (K : ℝ) : HasDerivAt f (2 * c ^ 2 * K - deriv (eigvalPlus κ w) K) K := by
    refine (((hasDerivAt_pow 2 K).const_mul (c ^ 2)).sub
      (hasDerivAt_eigvalPlus hκ hw hhet K)).congr_deriv ?_
    rw [deriv_eigvalPlus hκ hw hhet K]; ring
  have hderiv_pos {K : ℝ} (hKp : 0 < K) (hKr : c ^ 2 * K ^ 2 = eigvalPlus κ w K) :
      0 < 2 * c ^ 2 * K - deriv (eigvalPlus κ w) K := by
    have h1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have := two_mul_c_sq_mul_sub_deriv_eigvalPlus_gt hκ hm hhet hc hKp hKr
    linarith [mul_nonneg (show 0 ≤ √2 - 1 by linarith) (Real.sqrt_nonneg (4 * κ * w))]
  obtain ⟨δ, hδ, hδ_pos⟩ : ∃ δ > 0, ∀ K ∈ Set.Ioo ω₀ (ω₀ + δ), 0 < f K := by
    have ht := (hfderiv ω₀).tendsto_slope_zero_right.eventually
      (lt_mem_nhds (hderiv_pos hω₀pos hω₀root))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht
    obtain ⟨δ, hδ, hP⟩ := ht
    refine ⟨δ, hδ, fun K hK ↦ ?_⟩
    have hsl := hP (y := K - ω₀) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.2 hK.1)]; linarith [hK.2]) (sub_pos.2 hK.1)
    have hfω₀ : f ω₀ = 0 := sub_eq_zero.2 hω₀root
    rw [add_sub_cancel, hfω₀, sub_zero, smul_eq_mul] at hsl
    exact (mul_pos_iff_of_pos_left (inv_pos.2 (sub_pos.2 hK.1))).1 hsl
  have hω'_ge : ω₀ + δ ≤ ω' := by
    by_contra hlt'
    linarith [hδ_pos ω' ⟨hlt, not_le.1 hlt'⟩, sub_eq_zero.2 hω'root]
  let δ' := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hf_mid : 0 < f (ω₀ + δ') := hδ_pos (ω₀ + δ') ⟨by linarith, by dsimp [δ']; linarith⟩
  let T : Set ℝ := {K | ω₀ + δ' ≤ K ∧ f K = 0}
  have hT_ne : T.Nonempty := ⟨ω', by dsimp [δ']; linarith, sub_eq_zero.2 hω'root⟩
  have hT_bdd : BddBelow T := ⟨ω₀ + δ', fun _ h ↦ h.1⟩
  let s := sInf T
  have hs_ge : ω₀ + δ' ≤ s := le_csInf hT_ne fun _ h ↦ h.1
  have hs_mem : s ∈ T := (isClosed_Ici.inter (isClosed_eq hf_cont continuous_const)).csInf_mem
    hT_ne hT_bdd
  have hf_on : ∀ K ∈ Set.Ico (ω₀ + δ') s, 0 < f K := by
    intro K ⟨hK1, hK2⟩
    by_contra hfle
    obtain ⟨K₀, hK₀Icc, hK₀eq⟩ := intermediate_value_Icc' hK1 hf_cont.continuousOn
      ⟨not_lt.1 hfle, hf_mid.le⟩
    linarith [csInf_le hT_bdd ⟨hK₀Icc.1, hK₀eq⟩, hK₀Icc.2]
  have ht_left := (hfderiv s).tendsto_slope_zero_left.eventually
    (lt_mem_nhds (hderiv_pos (by linarith) (sub_eq_zero.1 hs_mem.2)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht_left
  obtain ⟨η, hη, hη_prop⟩ := ht_left
  have hs_gt : ω₀ + δ' < s := lt_of_le_of_ne hs_ge (fun h ↦ by
    have hs_eq : ω₀ + δ' = s := h
    rw [← hs_eq] at hs_mem
    linarith [hf_mid, hs_mem.2])
  let ε := min (η / 2) ((s - (ω₀ + δ')) / 2)
  have hε : 0 < ε := lt_min (half_pos hη) (by linarith)
  have hsl := hη_prop (y := -ε) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε]
    linarith [min_le_left (η / 2) ((s - (ω₀ + δ')) / 2)]) (neg_lt_zero.2 hε)
  rw [← sub_eq_add_neg, hs_mem.2, sub_zero, smul_eq_mul] at hsl
  have hpos := hf_on (s - ε) ⟨by linarith [min_le_right (η / 2) ((s - (ω₀ + δ')) / 2)], by linarith⟩
  have hneg : (-ε)⁻¹ * f (s - ε) < 0 :=
    mul_neg_of_neg_of_pos (inv_lt_zero.2 (neg_lt_zero.2 hε)) hpos
  linarith

/-- The critical frequency `ω_c > 0`, uniquely satisfying `c² ω_c² = λ̃_+(ω_c)` for
`|c| > c_⋆`. -/
def criticalFreq (κ m c : ℝ) : ℝ :=
  if h : 0 < κ ∧ 0 < m ∧ (1 < 1 / m ∨ 1 < κ) ∧ speedOfSound κ (1 / m) < |c| then
    (existsUnique_criticalFreq h.1 h.2.1 h.2.2.1 h.2.2.2).choose
  else 0

theorem criticalFreq_pos {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    0 < criticalFreq κ m c := by
  have h : 0 < κ ∧ 0 < m ∧ (1 < 1 / m ∨ 1 < κ) ∧ speedOfSound κ (1 / m) < |c| :=
    ⟨hκ, hm, hhet, hc⟩
  rw [criticalFreq, dite_eq_left h]
  exact (existsUnique_criticalFreq hκ hm hhet hc).choose_spec.1.1

theorem c_sq_mul_criticalFreq_sq_eq {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    c ^ 2 * criticalFreq κ m c ^ 2 = eigvalPlus κ (1 / m) (criticalFreq κ m c) := by
  have h : 0 < κ ∧ 0 < m ∧ (1 < 1 / m ∨ 1 < κ) ∧ speedOfSound κ (1 / m) < |c| :=
    ⟨hκ, hm, hhet, hc⟩
  rw [criticalFreq, dite_eq_left h]
  exact (existsUnique_criticalFreq hκ hm hhet hc).choose_spec.1.2

/-- Characterization of all real solutions to `c² K² = λ̃_+(K)` (`thm: eigenvalues` (ii)). -/
theorem criticalFreq_unique {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (K : ℝ) :
    c ^ 2 * K ^ 2 = eigvalPlus κ (1 / m) K ↔
      K = criticalFreq κ m c ∨ K = -criticalFreq κ m c := by
  have hspec := (existsUnique_criticalFreq hκ hm hhet hc).choose_spec
  have h : 0 < κ ∧ 0 < m ∧ (1 < 1 / m ∨ 1 < κ) ∧ speedOfSound κ (1 / m) < |c| :=
    ⟨hκ, hm, hhet, hc⟩
  rw [show criticalFreq κ m c = (existsUnique_criticalFreq hκ hm hhet hc).choose by
    rw [criticalFreq, dite_eq_left h]]
  constructor
  · intro hK
    rcases lt_trichotomy K 0 with hlt | rfl | hgt
    · right; linarith [hspec.2 (-K) ⟨neg_pos.2 hlt, by simpa [eigvalPlus_neg] using hK⟩]
    · exfalso; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hK
      linarith [eigvalPlus_pos hκ (one_div_pos.2 hm) 0]
    · left; exact hspec.2 K ⟨hgt, hK⟩
  · rintro (rfl | rfl)
    · exact hspec.1.2
    · simpa [eigvalPlus_neg] using hspec.1.2

theorem criticalFreq_neg (κ m c : ℝ) : criticalFreq κ m (-c) = criticalFreq κ m c := by
  by_cases h : 0 < κ ∧ 0 < m ∧ (1 < 1 / m ∨ 1 < κ) ∧ speedOfSound κ (1 / m) < |c|
  · have h' : speedOfSound κ (1 / m) < |-c| := by simpa [abs_neg] using h.2.2.2
    rcases (criticalFreq_unique h.1 h.2.1 h.2.2.1 h' (criticalFreq κ m c)).1
        (by simpa using c_sq_mul_criticalFreq_sq_eq h.1 h.2.1 h.2.2.1 h.2.2.2) with h1 | h1
    · exact h1.symm
    · linarith [criticalFreq_pos h.1 h.2.1 h.2.2.1 h.2.2.2,
        criticalFreq_pos h.1 h.2.1 h.2.2.1 h']
  · have h' : ¬(0 < κ ∧ 0 < m ∧ (1 < 1 / m ∨ 1 < κ) ∧ speedOfSound κ (1 / m) < |-c|) := by
      simpa [abs_neg] using h
    rw [criticalFreq, dite_eq_right h', criticalFreq, dite_eq_right h]

/-- Lower estimate on `ω_c`: `√(λ̃_+(π / 2)) / |c| ≤ ω_c`. -/
theorem criticalFreq_ge {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    √(eigvalPlus κ (1 / m) (π / 2)) / |c| ≤ criticalFreq κ m c := by
  have hc_pos : 0 < |c| := (Real.sqrt_nonneg _).trans_lt hc
  rw [div_le_iff₀ hc_pos]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (criticalFreq_pos hκ hm hhet hc).le hc_pos.le, ?_⟩
  rw [mul_pow, sq_abs, mul_comm, c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc]
  exact eigvalPlus_pi_div_two_le hκ (one_div_pos.2 hm) _

/-- Upper estimate on `ω_c`: `ω_c ≤ √((1 + κ)(1 + 1 / m)) / |c|`. -/
theorem criticalFreq_le {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    criticalFreq κ m c ≤ √((1 + κ) * (1 + 1 / m)) / |c| := by
  have hc_pos : 0 < |c| := (Real.sqrt_nonneg _).trans_lt hc
  rw [le_div_iff₀ hc_pos]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs, mul_comm, c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc]
  exact eigvalPlus_le hκ (one_div_pos.2 hm) _

/-- Uniform positivity of `2 c² ω_c - λ̃_+'(ω_c)`. -/
theorem exists_pos_le_two_mul_c_sq_mul_criticalFreq_sub_deriv {κ m : ℝ}
    (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ δ > 0, ∀ c : ℝ, speedOfSound κ (1 / m) < |c| →
      δ ≤ 2 * c ^ 2 * criticalFreq κ m c -
        deriv (eigvalPlus κ (1 / m)) (criticalFreq κ m c) := by
  have h1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨(√2 - 1) * √(4 * κ * (1 / m)),
    mul_pos (by linarith) (Real.sqrt_pos.2 (by positivity)), fun c hc ↦ ?_⟩
  exact (two_mul_c_sq_mul_sub_deriv_eigvalPlus_gt hκ hm hhet hc
    (criticalFreq_pos hκ hm hhet hc) (c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc)).le

end Eigenvalues

/-! ### Linearized operators, differentiability, and kernel eigenbasis -/

section LinearOperators

variable {r s : ℝ}

/-- Linearized dimer difference operator `D[ω] : SobolevPair s →L[ℝ] SobolevPair r`. -/
def linD (r s : ℝ) (h : r ≤ s) (κ ω : ℝ) : SobolevPair s →L[ℝ] SobolevPair r :=
  (1 + κ) • pairInclusion h -
    pairOffDiagCLM
      (CircleRealSobolev.shiftInclusionCLM h ω + κ • CircleRealSobolev.shiftInclusionCLM h (-ω))
      (κ • CircleRealSobolev.shiftInclusionCLM h ω + CircleRealSobolev.shiftInclusionCLM h (-ω))

theorem linD_apply (r s : ℝ) (h : r ≤ s) (κ ω : ℝ) (φ : SobolevPair s) :
    linD r s h κ ω φ =
      (1 + κ) • pairInclusion h φ -
        pairOffDiagCLM
          (CircleRealSobolev.shiftInclusionCLM h ω +
            κ • CircleRealSobolev.shiftInclusionCLM h (-ω))
          (κ • CircleRealSobolev.shiftInclusionCLM h ω +
            CircleRealSobolev.shiftInclusionCLM h (-ω)) φ :=
  rfl

/-- Full linearized traveling-wave operator `L_c[ω] = c² ω² M ∂² + D[ω]`. -/
def linL (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) : SobolevPair s →L[ℝ] SobolevPair r :=
  (c ^ 2 * ω ^ 2) • (mulMassMatrix m).comp (pairSecondDeriv h) + linD r s (by linarith) κ ω

theorem linL_apply (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) (φ : SobolevPair s) :
    linL r s h κ m c ω φ =
      (c ^ 2 * ω ^ 2) • mulMassMatrix m (pairSecondDeriv h φ) + linD r s (by linarith) κ ω φ :=
  rfl

/-- Frequency derivative `L_c'[ω] = 2 c² ω M ∂² + D'[ω]` of `ω ↦ L_c[ω]`. -/
def linLPrime (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) : SobolevPair s →L[ℝ] SobolevPair r :=
  (2 * c ^ 2 * ω) • (mulMassMatrix m).comp (pairSecondDeriv h) -
    pairOffDiagCLM
      (CircleRealSobolev.shiftDerivCLM (by linarith) ω -
        κ • CircleRealSobolev.shiftDerivCLM (by linarith) (-ω))
      (κ • CircleRealSobolev.shiftDerivCLM (by linarith) ω -
        CircleRealSobolev.shiftDerivCLM (by linarith) (-ω))

theorem linLPrime_apply (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) (φ : SobolevPair s) :
    linLPrime r s h κ m c ω φ =
      (2 * c ^ 2 * ω) • mulMassMatrix m (pairSecondDeriv h φ) -
        pairOffDiagCLM
          (CircleRealSobolev.shiftDerivCLM (by linarith) ω -
            κ • CircleRealSobolev.shiftDerivCLM (by linarith) (-ω))
          (κ • CircleRealSobolev.shiftDerivCLM (by linarith) ω -
            CircleRealSobolev.shiftDerivCLM (by linarith) (-ω)) φ :=
  rfl

@[simp]
theorem coeffPair_linD (r s : ℝ) (h : r ≤ s) (κ ω : ℝ) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (linD r s h κ ω φ) n = (symbolD κ (ω * n)).toEuclideanLin (coeffPair φ n) := by
  have h1 : Complex.exp (I * n * ω) = Complex.exp (I * (ω : ℂ) * n) := by
    congr 1; ring
  have h2 : Complex.exp (I * n * -ω) = Complex.exp (-I * (ω : ℂ) * n) := by
    congr 1; ring
  ext i
  fin_cases i
  · simp only [linD, sub_apply, smul_apply, coeffPair_sub, coeffPair_smul,
      coeffPair_pairInclusion, coeffPair_pairOffDiagCLM, add_apply, CircleRealSobolev.coeff_add,
      CircleRealSobolev.coeff_smul, CircleRealSobolev.coeff_shiftInclusionCLM, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.toLp_apply, Complex.real_smul,
      coeffPair_zero_coord, coeffPair_one_coord, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, symbolD_zero_zero,
      symbolD_zero_one, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_one, Complex.ofReal_neg]
    rw [h1, h2, show -I * ((ω : ℂ) * n) = -I * (ω : ℂ) * n by ring,
      show I * ((ω : ℂ) * n) = I * (ω : ℂ) * n by ring]
    ring
  · simp only [linD, sub_apply, smul_apply, coeffPair_sub, coeffPair_smul,
      coeffPair_pairInclusion, coeffPair_pairOffDiagCLM, add_apply, CircleRealSobolev.coeff_add,
      CircleRealSobolev.coeff_smul, CircleRealSobolev.coeff_shiftInclusionCLM, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.toLp_apply, Complex.real_smul,
      coeffPair_zero_coord, coeffPair_one_coord, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      symbolD_one_zero, symbolD_one_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_one, Complex.ofReal_neg]
    rw [h1, h2, show -I * ((ω : ℂ) * n) = -I * (ω : ℂ) * n by ring,
      show I * ((ω : ℂ) * n) = I * (ω : ℂ) * n by ring]
    ring

@[simp]
theorem coeffPair_linL (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) (φ : SobolevPair s) (n : ℤ) :
    coeffPair (linL r s h κ m c ω φ) n =
      (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair φ n) := by
  ext i
  simp only [linL, add_apply, smul_apply, ContinuousLinearMap.comp_apply, coeffPair_add,
    coeffPair_smul, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv, coeffPair_linD,
    PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, map_smul, symbolL, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, dimerMassMatrix, Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_pow]
  fin_cases i <;> dsimp <;> ring

@[simp]
theorem coeffPair_linLPrime (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) (φ : SobolevPair s)
    (n : ℤ) :
    coeffPair (linLPrime r s h κ m c ω φ) n =
      (n : ℂ) • (symbolLPrime κ m c (ω * n)).toEuclideanLin (coeffPair φ n) := by
  have h1 : Complex.exp (I * n * ω) = Complex.exp (I * ((ω : ℂ) * n)) := by
    congr 1; ring
  have h2 : Complex.exp (I * n * -ω) = Complex.exp (-(I * ((ω : ℂ) * n))) := by
    congr 1; ring
  ext i
  fin_cases i
  · simp only [linLPrime, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, coeffPair_sub,
      coeffPair_smul, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv, coeffPair_pairOffDiagCLM,
      CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_smul,
      CircleRealSobolev.coeff_shiftDerivCLM, PiLp.sub_apply, PiLp.smul_apply,
      Complex.real_smul, map_smul, symbolLPrime, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, dimerMassMatrix, symbolDPrime, Matrix.of_apply, smul_eq_mul,
      coeffPair_zero_coord, coeffPair_one_coord, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero,
      Complex.ofReal_neg, Fin.isValue]
    dsimp
    simp only [neg_mul]
    rw [h1, h2]
    ring
  · simp only [linLPrime, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, coeffPair_sub,
      coeffPair_smul, coeffPair_mulMassMatrix, coeffPair_pairSecondDeriv, coeffPair_pairOffDiagCLM,
      CircleRealSobolev.coeff_sub, CircleRealSobolev.coeff_smul,
      CircleRealSobolev.coeff_shiftDerivCLM, PiLp.sub_apply, PiLp.smul_apply,
      Complex.real_smul, map_smul, symbolLPrime, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, dimerMassMatrix, symbolDPrime, Matrix.of_apply, smul_eq_mul,
      coeffPair_zero_coord, coeffPair_one_coord, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero,
      Complex.ofReal_neg, Fin.isValue]
    dsimp
    simp only [neg_mul]
    rw [h1, h2]
    ring

private def offDiagLiftCLM {r s : ℝ} :
    (CircleRealSobolev s →L[ℝ] CircleRealSobolev r) ×
        (CircleRealSobolev s →L[ℝ] CircleRealSobolev r) →L[ℝ]
      (SobolevPair s →L[ℝ] SobolevPair r) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ pairOffDiagCLM p.1 p.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [pairOffDiagCLM_apply, ← WithLp.toLp_add]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [pairOffDiagCLM_apply, ← WithLp.toLp_smul] }
    1 fun p ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ by
      rw [one_mul]
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg p) (norm_nonneg φ))
        two_ne_zero).1 ?_
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, pairOffDiagCLM_apply, WithLp.toLp_fst,
        WithLp.toLp_snd]
      have hp1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
      have hp2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
      have h1 : ‖p.1 φ.snd‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖φ.snd‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((p.1.le_opNorm φ.snd).trans (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _))) 2
      have h2 : ‖p.2 φ.fst‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖φ.fst‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((p.2.le_opNorm φ.fst).trans (mul_le_mul_of_nonneg_right hp2 (norm_nonneg _))) 2
      linarith

private theorem offDiagLiftCLM_apply {r s : ℝ}
    (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev r) (φ : SobolevPair s) :
    offDiagLiftCLM (T₁, T₂) φ = pairOffDiagCLM T₁ T₂ φ :=
  rfl

private theorem opNorm_pairOffDiagCLM_le {r s : ℝ}
    (T₁ T₂ : CircleRealSobolev s →L[ℝ] CircleRealSobolev r) :
    ‖pairOffDiagCLM T₁ T₂‖ ≤ max ‖T₁‖ ‖T₂‖ := by
  have h1 : ‖(offDiagLiftCLM : _ →L[ℝ] (SobolevPair s →L[ℝ] SobolevPair r))‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (offDiagLiftCLM.le_opNorm (T₁, T₂)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h1).trans_eq (Prod.norm_def (T₁, T₂)))

theorem hasDerivAt_linL (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω₀ : ℝ) :
    HasDerivAt (fun ω ↦ linL r s h κ m c ω) (linLPrime r s h κ m c ω₀) ω₀ := by
  have h1 : HasDerivAt (fun ω : ℝ ↦ (c ^ 2 * ω ^ 2) • (mulMassMatrix m).comp (pairSecondDeriv h))
      ((2 * c ^ 2 * ω₀) • (mulMassMatrix m).comp (pairSecondDeriv h)) ω₀ := by
    refine (((hasDerivAt_pow 2 ω₀).const_mul (c ^ 2)).smul_const _).congr_deriv ?_
    congr 1; ring
  have hp : HasDerivAt (CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s))
      (CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) ω₀) ω₀ :=
    CircleRealSobolev.hasDerivAt_shiftInclusionCLM h ω₀
  have hm0 : HasDerivAt (CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s))
      (CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) (-ω₀)) (-ω₀) :=
    CircleRealSobolev.hasDerivAt_shiftInclusionCLM h (-ω₀)
  have hm : HasDerivAt (fun ω : ℝ ↦ CircleRealSobolev.shiftInclusionCLM (by linarith : r ≤ s) (-ω))
      (-CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) (-ω₀)) ω₀ := by
    have hcomp := HasDerivAt.scomp ω₀ hm0 (hasDerivAt_neg ω₀)
    exact (show HasDerivAt (fun ω ↦ CircleRealSobolev.shiftInclusionCLM (by linarith) (-ω)) _ ω₀
      from hcomp).congr_deriv (neg_one_smul _ _)
  have hpair := (hp.add (hm.const_smul κ)).prodMk ((hp.const_smul κ).add hm)
  have hoff := offDiagLiftCLM.hasFDerivAt.comp_hasDerivAt ω₀ hpair
  have hD : HasDerivAt (fun ω : ℝ ↦ linD r s (by linarith) κ ω)
      (-offDiagLiftCLM
        (CircleRealSobolev.shiftDerivCLM (by linarith) ω₀ -
          κ • CircleRealSobolev.shiftDerivCLM (by linarith) (-ω₀),
         κ • CircleRealSobolev.shiftDerivCLM (by linarith) ω₀ -
          CircleRealSobolev.shiftDerivCLM (by linarith) (-ω₀))) ω₀ := by
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 + κ) • pairInclusion (by linarith : r ≤ s)) 0 ω₀ :=
      hasDerivAt_const ω₀ _
    refine (hconst.sub hoff).congr_deriv ?_
    ext φ : 1
    apply ext_coeffPair
    intro n
    simp only [sub_apply, neg_apply, add_apply, smul_apply, zero_apply,
      offDiagLiftCLM_apply, coeffPair_sub, coeffPair_neg_apply, coeffPair_zero,
      coeffPair_pairOffDiagCLM, CircleRealSobolev.coeff_add, CircleRealSobolev.coeff_sub,
      CircleRealSobolev.coeff_neg_apply, CircleRealSobolev.coeff_smul]
    ext i; fin_cases i <;> simp <;> ring
  refine (h1.add hD).congr_deriv ?_
  ext φ : 1
  simp only [linLPrime, add_apply, sub_apply, neg_apply, offDiagLiftCLM_apply]
  abel

theorem norm_linLPrime_sub_le (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω₁ ω₂ : ℝ) :
    ‖linLPrime r s h κ m c ω₁ - linLPrime r s h κ m c ω₂‖ ≤
      (2 * c ^ 2 * max 1 |m| + (1 + |κ|)) * |ω₁ - ω₂| := by
  have hid : ‖ContinuousLinearMap.id ℝ (CircleRealSobolev r)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp
  have hM : ‖(mulMassMatrix (s := r) m).comp (pairSecondDeriv h)‖ ≤ max 1 |m| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    have h1 := norm_pairDiagCLM_apply_le (ContinuousLinearMap.id ℝ (CircleRealSobolev r))
      (m • ContinuousLinearMap.id ℝ _) (pairSecondDeriv h φ)
    have h2 : max ‖ContinuousLinearMap.id ℝ (CircleRealSobolev r)‖
        ‖m • ContinuousLinearMap.id ℝ (CircleRealSobolev r)‖ ≤ max 1 |m| := by
      refine max_le (le_trans hid (le_max_left _ _)) ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact le_trans (mul_le_of_le_one_right (abs_nonneg m) hid) (le_max_right _ _)
    have h3 : ‖pairSecondDeriv h φ‖ ≤ ‖φ‖ :=
      (norm_pairDeriv_le _ _).trans (norm_pairDeriv_le _ _)
    exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
  have hp := CircleRealSobolev.norm_shiftDerivCLM_sub_le h ω₁ ω₂
  have hm : ‖CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) (-ω₁) -
      CircleRealSobolev.shiftDerivCLM (by linarith) (-ω₂)‖ ≤ |ω₁ - ω₂| := by
    have hneg := CircleRealSobolev.norm_shiftDerivCLM_sub_le h (-ω₁) (-ω₂)
    rwa [show -ω₁ - -ω₂ = -(ω₁ - ω₂) by ring, abs_neg] at hneg
  set d₁ := (CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) ω₁ -
      CircleRealSobolev.shiftDerivCLM (by linarith) ω₂) -
    κ • (CircleRealSobolev.shiftDerivCLM (by linarith) (-ω₁) -
      CircleRealSobolev.shiftDerivCLM (by linarith) (-ω₂))
  set d₂ := κ • (CircleRealSobolev.shiftDerivCLM (by linarith : r + 1 ≤ s) ω₁ -
      CircleRealSobolev.shiftDerivCLM (by linarith) ω₂) -
    (CircleRealSobolev.shiftDerivCLM (by linarith) (-ω₁) -
      CircleRealSobolev.shiftDerivCLM (by linarith) (-ω₂))
  have hsplit : linLPrime r s h κ m c ω₁ - linLPrime r s h κ m c ω₂ =
      (2 * c ^ 2 * (ω₁ - ω₂)) • (mulMassMatrix m).comp (pairSecondDeriv h) -
        pairOffDiagCLM d₁ d₂ := by
    ext φ : 1
    apply ext_coeffPair
    intro n
    simp only [sub_apply, smul_apply, linLPrime, coeffPair_sub, coeffPair_smul,
      coeffPair_pairOffDiagCLM, d₁, d₂, CircleRealSobolev.coeff_sub,
      CircleRealSobolev.coeff_smul]
    ext i; fin_cases i <;> dsimp <;> simp <;> ring
  have hd₁ : ‖d₁‖ ≤ (1 + |κ|) * |ω₁ - ω₂| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hm (abs_nonneg κ)]
  have hd₂ : ‖d₂‖ ≤ (1 + |κ|) * |ω₁ - ω₂| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg κ)]
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have hterm1 : ‖(2 * c ^ 2 * (ω₁ - ω₂)) • (mulMassMatrix m).comp (pairSecondDeriv h)‖ ≤
      2 * c ^ 2 * max 1 |m| * |ω₁ - ω₂| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)),
      abs_of_nonneg (sq_nonneg c)]
    calc 2 * c ^ 2 * |ω₁ - ω₂| * ‖(mulMassMatrix (s := r) m).comp (pairSecondDeriv h)‖
        ≤ 2 * c ^ 2 * |ω₁ - ω₂| * max 1 |m| :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2 * c ^ 2 * max 1 |m| * |ω₁ - ω₂| := by ring
  have hterm2 : ‖pairOffDiagCLM d₁ d₂‖ ≤ (1 + |κ|) * |ω₁ - ω₂| :=
    (opNorm_pairOffDiagCLM_le d₁ d₂).trans (max_le hd₁ hd₂)
  linarith

theorem contDiff_linL (r s : ℝ) (h : r + 2 ≤ s) (κ m c : ℝ) :
    ContDiff ℝ 1 (fun ω ↦ linL r s h κ m c ω) := by
  refine contDiff_one_iff_deriv.2 ⟨fun ω ↦ (hasDerivAt_linL r s h κ m c ω).differentiableAt, ?_⟩
  refine Metric.continuous_iff.2 fun ω₀ ε hε ↦ ?_
  let K := 2 * c ^ 2 * max 1 |m| + (1 + |κ|)
  have hKpos : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hKpos, fun ω hω ↦ ?_⟩
  rw [(hasDerivAt_linL r s h κ m c ω).deriv, (hasDerivAt_linL r s h κ m c ω₀).deriv,
    dist_eq_norm]
  rw [Real.dist_eq, lt_div_iff₀ hKpos] at hω
  exact (norm_linLPrime_sub_le r s h κ m c ω ω₀).trans_lt (by simpa [K, mul_comm] using hω)

theorem linL_pairShift (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω θ : ℝ) (φ : SobolevPair s) :
    linL r s h κ m c ω (pairShift θ φ) = pairShift θ (linL r s h κ m c ω φ) :=
  ext_coeffPair fun n ↦ by
    simp [coeffPair_linL, coeffPair_pairShift, map_smul]

theorem linL_pairReflect (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) (φ : SobolevPair s) :
    linL r s h κ m c ω (pairReflect φ) = pairReflect (linL r s h κ m c (-ω) φ) :=
  ext_coeffPair fun n ↦ by
    simp only [coeffPair_linL, coeffPair_pairReflect]
    have heq : ω * (n : ℝ) = (-ω) * ((-n : ℤ) : ℝ) := by simp
    rw [heq]

private theorem inner_hermitian_mulVec_eq {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ = A)
    (x y : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (A.toEuclideanLin x) y = inner ℂ x (A.toEuclideanLin y) := by
  have h00 : star (A 0 0) = A 0 0 := congrFun (congrFun hA 0) 0
  have h01 : star (A 1 0) = A 0 1 := congrFun (congrFun hA 0) 1
  have h10 : star (A 0 1) = A 1 0 := congrFun (congrFun hA 1) 0
  have h11 : star (A 1 1) = A 1 1 := congrFun (congrFun hA 1) 1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, map_add, map_mul]
  simp only [← star_def, h00, h01, h10, h11]
  ring

theorem inner_linL_eq (s : ℝ) (h : 2 ≤ s) (κ m c ω : ℝ) (φ ψ : SobolevPair s) :
    inner ℝ (linL 0 s (by linarith) κ m c ω φ) (pairInclusion (by linarith) ψ) =
      inner ℝ (pairInclusion (by linarith) φ) (linL 0 s (by linarith) κ m c ω ψ) := by
  refine (hasSum_inner (linL 0 s (by linarith) κ m c ω φ)
    (pairInclusion (by linarith) ψ)).unique ?_
  refine (hasSum_inner (pairInclusion (by linarith) φ)
    (linL 0 s (by linarith) κ m c ω ψ)).congr_fun fun n ↦ ?_
  simp only [coeffPair_linL, coeffPair_pairInclusion,
    inner_hermitian_mulVec_eq (symbolL_conjTranspose κ m c (ω * n))]

theorem inner_linL_pairDeriv_eq_zero (s : ℝ) (h : 3 ≤ s) (κ m c ω : ℝ) (φ : SobolevPair s) :
    inner ℝ (linL 0 s (by linarith) κ m c ω φ) (pairDeriv (by linarith) φ) = 0 := by
  refine (hasSum_inner (linL 0 s (by linarith) κ m c ω φ)
    (pairDeriv (by linarith) φ)).unique ?_
  refine hasSum_zero.congr_fun fun n ↦ ?_
  simp only [coeffPair_linL, coeffPair_pairDeriv, mul_zero, CircleSobolev.weight_zero_left, one_mul]
  have hz : starRingEnd ℂ (inner ℂ ((symbolL κ m c (ω * n)).toEuclideanLin (coeffPair φ n))
      (coeffPair φ n)) =
      inner ℂ ((symbolL κ m c (ω * n)).toEuclideanLin (coeffPair φ n)) (coeffPair φ n) := by
    rw [inner_conj_symm]
    exact (inner_hermitian_mulVec_eq (symbolL_conjTranspose κ m c (ω * n)) _ _).symm
  have him : (inner ℂ ((symbolL κ m c (ω * n)).toEuclideanLin (coeffPair φ n))
      (coeffPair φ n)).im = 0 := Complex.conj_eq_iff_im.1 hz
  rw [inner_smul_right, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, him]
  simp

theorem symbolLPrime_conjTranspose (κ m c K : ℝ) :
    (symbolLPrime κ m c K)ᴴ = symbolLPrime κ m c K := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symbolLPrime, symbolDPrime, dimerMassMatrix, Matrix.conjTranspose_apply,
      ← Complex.exp_conj, Complex.conj_ofReal] <;> ring

theorem inner_linLPrime_pairDeriv_eq_zero (s : ℝ) (h : 3 ≤ s) (κ m c ω : ℝ) (φ : SobolevPair s) :
    inner ℝ (linLPrime 0 s (by linarith) κ m c ω φ) (pairDeriv (by linarith) φ) = 0 := by
  refine (hasSum_inner (linLPrime 0 s (by linarith) κ m c ω φ)
    (pairDeriv (by linarith) φ)).unique ?_
  refine hasSum_zero.congr_fun fun n ↦ ?_
  simp only [coeffPair_linLPrime, coeffPair_pairDeriv, mul_zero, CircleSobolev.weight_zero_left,
    one_mul]
  rw [inner_smul_left, inner_smul_right]
  have hz : starRingEnd ℂ (inner ℂ ((symbolLPrime κ m c (ω * n)).toEuclideanLin (coeffPair φ n))
      (coeffPair φ n)) =
      inner ℂ ((symbolLPrime κ m c (ω * n)).toEuclideanLin (coeffPair φ n)) (coeffPair φ n) := by
    rw [inner_conj_symm]
    exact (inner_hermitian_mulVec_eq (symbolLPrime_conjTranspose κ m c (ω * n)) _ _).symm
  have him : (inner ℂ ((symbolLPrime κ m c (ω * n)).toEuclideanLin (coeffPair φ n))
      (coeffPair φ n)).im = 0 := Complex.conj_eq_iff_im.1 hz
  simp only [map_intCast, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, him]
  ring

/-- The complex `ℂ²` null vector `μ_c = (e^{i ω} + κ e^{-i ω}, 1 + κ - c² ω²)` at `K = ω`. -/
def muVec (κ c ω : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![Complex.exp (I * ω) + (κ : ℂ) * Complex.exp (-I * ω),
    ((1 + κ - c ^ 2 * ω ^ 2 : ℝ) : ℂ)]

theorem muVec_def (κ c ω : ℝ) :
    muVec κ c ω =
      WithLp.toLp 2 ![Complex.exp (I * ω) + (κ : ℂ) * Complex.exp (-I * ω),
        ((1 + κ - c ^ 2 * ω ^ 2 : ℝ) : ℂ)] :=
  rfl

theorem muVec_zero (κ c ω : ℝ) :
    muVec κ c ω 0 = Complex.exp (I * ω) + (κ : ℂ) * Complex.exp (-I * ω) :=
  rfl

theorem muVec_one (κ c ω : ℝ) :
    muVec κ c ω 1 = ((1 + κ - c ^ 2 * ω ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Repaired normalization factor `Nu_c = √2 * |μ_c|_2` for the `k = ±1` kernel basis. -/
def Nu_c (κ c ω : ℝ) : ℝ :=
  √2 * √((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + (1 + κ - c ^ 2 * ω ^ 2) ^ 2)

theorem Nu_c_def (κ c ω : ℝ) :
    Nu_c κ c ω =
      √2 * √((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + (1 + κ - c ^ 2 * ω ^ 2) ^ 2) :=
  rfl

/-- The constant kernel eigenfunction `ν₀ = (1/√2, 1/√2)`. -/
def nub0 {s : ℝ} : SobolevPair s :=
  pairConstMode (1 / √2) (1 / √2)

theorem nub0_def {s : ℝ} : nub0 (s := s) = pairConstMode (1 / √2) (1 / √2) :=
  rfl

@[simp]
theorem nub0_fst {s : ℝ} : (nub0 (s := s)).fst = CircleRealSobolev.constMode (1 / √2) := by
  simp [nub0_def]

@[simp]
theorem nub0_snd {s : ℝ} : (nub0 (s := s)).snd = CircleRealSobolev.constMode (1 / √2) := by
  simp [nub0_def]

/-- The first oscillatory kernel eigenfunction `ν₁^c(x) = (2 / Nu_c) Re(e^{i x} μ_c)`. -/
def nub1 {s : ℝ} (κ m c : ℝ) : SobolevPair s :=
  let ω := criticalFreq κ m c
  let N := Nu_c κ c ω
  pairRealMode 1 (muVec κ c ω 0 / N) (muVec κ c ω 1 / N)

theorem nub1_def {s : ℝ} (κ m c : ℝ) :
    nub1 (s := s) κ m c =
      pairRealMode 1 (muVec κ c (criticalFreq κ m c) 0 / Nu_c κ c (criticalFreq κ m c))
        (muVec κ c (criticalFreq κ m c) 1 / Nu_c κ c (criticalFreq κ m c)) :=
  rfl

/-- The second oscillatory kernel eigenfunction `ν₂^c(x) = (2 / Nu_c) Re(-i e^{i x} μ_c)`. -/
def nub2 {s : ℝ} (κ m c : ℝ) : SobolevPair s :=
  let ω := criticalFreq κ m c
  let N := Nu_c κ c ω
  pairRealMode 1 (-I * muVec κ c ω 0 / N) (-I * muVec κ c ω 1 / N)

theorem nub2_def {s : ℝ} (κ m c : ℝ) :
    nub2 (s := s) κ m c =
      pairRealMode 1 (-I * muVec κ c (criticalFreq κ m c) 0 / Nu_c κ c (criticalFreq κ m c))
        (-I * muVec κ c (criticalFreq κ m c) 1 / Nu_c κ c (criticalFreq κ m c)) :=
  rfl

theorem norm_sq_muVec_zero (κ ω : ℝ) :
    ‖Complex.exp (I * ω) + (κ : ℂ) * Complex.exp (-I * ω)‖ ^ 2 =
      (1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 := by
  have he1 : Complex.exp (I * ω) = (Real.cos ω : ℂ) + (Real.sin ω : ℂ) * I := by
    rw [mul_comm I (ω : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : Complex.exp (-I * ω) = (Real.cos ω : ℂ) - (Real.sin ω : ℂ) * I := by
    rw [show (-I * ω : ℂ) = ((-ω : ℝ) : ℂ) * I by simp only [Complex.ofReal_neg]; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    ring
  rw [he1, he2, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination ((1 - κ) ^ 2) * Real.sin_sq_add_cos_sq ω

theorem norm_sq_muVec (κ c ω : ℝ) :
    ‖muVec κ c ω‖ ^ 2 = (1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + (1 + κ - c ^ 2 * ω ^ 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [muVec, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [norm_sq_muVec_zero]

theorem Nu_c_eq_sqrt_two_mul_norm_muVec (κ c ω : ℝ) :
    Nu_c κ c ω = √2 * ‖muVec κ c ω‖ := by
  rw [Nu_c, ← norm_sq_muVec, Real.sqrt_sq (norm_nonneg _)]

theorem pairDeriv_nub1 (h : r + 1 ≤ s) (κ m c : ℝ) :
    pairDeriv h (nub1 (s := s) κ m c) = -nub2 (s := r) κ m c :=
  ext_coeffPair fun n ↦ by
    rcases eq_or_ne n 1 with rfl | h1
    · ext i; fin_cases i
      · simp [nub1, nub2]; ring
      · simp [nub1, nub2]; ring
    · rcases eq_or_ne n (-1) with rfl | h2
      · ext i; fin_cases i
        · simp [nub1, nub2]; ring
        · simp [nub1, nub2]; ring
      · simp [nub1, nub2, coeffPair_pairRealMode_of_ne h1 h2]

theorem pairDeriv_nub2 (h : r + 1 ≤ s) (κ m c : ℝ) :
    pairDeriv h (nub2 (s := s) κ m c) = nub1 (s := r) κ m c :=
  ext_coeffPair fun n ↦ by
    have hI : (I : ℂ) * (-I) = 1 := by linear_combination -Complex.I_sq
    rcases eq_or_ne n 1 with rfl | h1
    · ext i; fin_cases i
      · simp only [nub1, nub2, coeffPair_pairDeriv, coeffPair_pairRealMode_self one_ne_zero,
          PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, Int.cast_one, mul_one]
        dsimp
        rw [← mul_div_assoc, ← mul_assoc, hI, one_mul]
      · simp only [nub1, nub2, coeffPair_pairDeriv, coeffPair_pairRealMode_self one_ne_zero,
          PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, Int.cast_one, mul_one]
        dsimp
        rw [← mul_div_assoc, ← mul_assoc, hI, one_mul]
    · rcases eq_or_ne n (-1) with rfl | h2
      · ext i; fin_cases i
        · simp only [nub1, nub2, coeffPair_pairDeriv, coeffPair_pairRealMode_neg one_ne_zero,
            PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, Int.cast_neg, Int.cast_one, mul_neg,
            mul_one, star_div₀, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
            Complex.conj_ofReal]
          dsimp
          rw [← mul_div_assoc, show (-I : ℂ) * ((starRingEnd ℂ)
            (muVec κ c (criticalFreq κ m c) 0) * I) = (I * -I) *
              (starRingEnd ℂ) (muVec κ c (criticalFreq κ m c) 0) by ring, hI, one_mul]
        · simp only [nub1, nub2, coeffPair_pairDeriv, coeffPair_pairRealMode_neg one_ne_zero,
            PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, Int.cast_neg, Int.cast_one, mul_neg,
            mul_one, star_div₀, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
            Complex.conj_ofReal]
          dsimp
          rw [← mul_div_assoc, show (-I : ℂ) * ((starRingEnd ℂ)
            (muVec κ c (criticalFreq κ m c) 1) * I) = (I * -I) *
              (starRingEnd ℂ) (muVec κ c (criticalFreq κ m c) 1) by ring, hI, one_mul]
      · simp [nub1, nub2, coeffPair_pairRealMode_of_ne h1 h2]

theorem pairShift_neg_pi_div_two_nub1 (κ m c : ℝ) :
    pairShift (-(π / 2)) (nub1 (s := s) κ m c) = nub2 (s := s) κ m c :=
  ext_coeffPair fun n ↦ by
    have hexp : Complex.exp (I * ((1 : ℤ) : ℂ) * ((-(π / 2) : ℝ) : ℂ)) = -I := by
      rw [show I * ((1 : ℤ) : ℂ) * ((-(π / 2) : ℝ) : ℂ) = ((-(π / 2) : ℝ) : ℂ) * I by ring,
        Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hexp' : Complex.exp (I * ((-1 : ℤ) : ℂ) * ((-(π / 2) : ℝ) : ℂ)) = I := by
      rw [show I * ((-1 : ℤ) : ℂ) * ((-(π / 2) : ℝ) : ℂ) = (((π / 2) : ℝ) : ℂ) * I by
        simp only [Complex.ofReal_neg]; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rcases eq_or_ne n 1 with rfl | h1
    · ext i; fin_cases i
      · simp only [nub1, nub2, coeffPair_pairShift, coeffPair_pairRealMode_self one_ne_zero,
          PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, hexp]; dsimp; ring
      · simp only [nub1, nub2, coeffPair_pairShift, coeffPair_pairRealMode_self one_ne_zero,
          PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, hexp]; dsimp; ring
    · rcases eq_or_ne n (-1) with rfl | h2
      · ext i; fin_cases i
        · simp only [nub1, nub2, coeffPair_pairShift, coeffPair_pairRealMode_neg one_ne_zero,
            PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, hexp', star_div₀, star_mul,
            Complex.star_def, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
          dsimp; ring
        · simp only [nub1, nub2, coeffPair_pairShift, coeffPair_pairRealMode_neg one_ne_zero,
            PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul, hexp', star_div₀, star_mul,
            Complex.star_def, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
          dsimp; ring
      · simp [nub1, nub2, coeffPair_pairRealMode_of_ne h1 h2]

@[simp]
theorem pairInclusion_nub0 (h : r ≤ s) : pairInclusion h (nub0 (s := s)) = nub0 (s := r) :=
  pairInclusion_pairConstMode h _ _

@[simp]
theorem pairInclusion_nub1 (h : r ≤ s) (κ m c : ℝ) :
    pairInclusion h (nub1 (s := s) κ m c) = nub1 (s := r) κ m c :=
  pairInclusion_pairRealMode h _ _ _

@[simp]
theorem pairInclusion_nub2 (h : r ≤ s) (κ m c : ℝ) :
    pairInclusion h (nub2 (s := s) κ m c) = nub2 (s := r) κ m c :=
  pairInclusion_pairRealMode h _ _ _

theorem inner_nub1_nub2_iff (φ : SobolevPair 0) {κ m c : ℝ}
    (hNu : Nu_c κ c (criticalFreq κ m c) ≠ 0) :
    (inner ℝ φ (nub1 κ m c) = 0 ∧ inner ℝ φ (nub2 κ m c) = 0) ↔
      coeffPair φ 1 0 * star (muVec κ c (criticalFreq κ m c) 0) +
        coeffPair φ 1 1 * star (muVec κ c (criticalFreq κ m c) 1) = 0 := by
  set ω := criticalFreq κ m c
  set N := Nu_c κ c ω
  set z := coeffPair φ 1 0 * star (muVec κ c ω 0) + coeffPair φ 1 1 * star (muVec κ c ω 1)
  have hre : inner ℝ φ (nub1 κ m c) = 2 / N * z.re := by
    rw [nub1, inner_pairRealMode_right φ one_ne_zero]
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [show coeffPair φ 1 0 * ((starRingEnd ℂ) (muVec κ c ω 0) / N) +
          coeffPair φ 1 1 * ((starRingEnd ℂ) (muVec κ c ω 1) / N) = z / N by
        simp only [z, Complex.star_def]; ring,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : inner ℝ φ (nub2 κ m c) = -(2 / N) * z.im := by
    rw [nub2, inner_pairRealMode_right φ one_ne_zero]
    simp only [star_div₀, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
    rw [show coeffPair φ 1 0 * ((starRingEnd ℂ) (muVec κ c ω 0) * I / N) +
          coeffPair φ 1 1 * ((starRingEnd ℂ) (muVec κ c ω 1) * I / N) = (I * z) / N by
        simp only [z, Complex.star_def]; ring,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.I_mul_re]
    ring
  rw [hre, him]
  have h2N : (2 / N : ℝ) ≠ 0 := div_ne_zero two_ne_zero hNu
  have hm2N : -(2 / N : ℝ) ≠ 0 := neg_ne_zero.2 h2N
  simp only [mul_eq_zero, h2N, hm2N, false_or]
  exact ⟨fun ⟨hr, hi⟩ ↦ Complex.ext hr hi,
    fun hz ↦ ⟨congrArg Complex.re hz, congrArg Complex.im hz⟩⟩

theorem nub0_orthonormal_nub1_nub2 {κ m c : ℝ} (hNu : Nu_c κ c (criticalFreq κ m c) ≠ 0) :
    inner ℝ (nub0 (s := 0)) nub0 = 1 ∧
      inner ℝ (nub1 (s := 0) κ m c) (nub1 κ m c) = 1 ∧
      inner ℝ (nub2 (s := 0) κ m c) (nub2 κ m c) = 1 ∧
      inner ℝ (nub0 (s := 0)) (nub1 κ m c) = 0 ∧
      inner ℝ (nub0 (s := 0)) (nub2 κ m c) = 0 ∧
      inner ℝ (nub1 (s := 0) κ m c) (nub2 κ m c) = 0 := by
  set ω := criticalFreq κ m c
  set N := Nu_c κ c ω
  have hmu_ne : ‖muVec κ c ω‖ ≠ 0 := fun h ↦
    hNu (by rw [show N = √2 * ‖muVec κ c ω‖ from Nu_c_eq_sqrt_two_mul_norm_muVec κ c ω, h,
      mul_zero])
  have hN2 : N ^ 2 = 2 * ‖muVec κ c ω‖ ^ 2 := by
    rw [show N = √2 * ‖muVec κ c ω‖ from Nu_c_eq_sqrt_two_mul_norm_muVec κ c ω, mul_pow,
      Real.sq_sqrt zero_le_two]
  have hnorm_mu : (muVec κ c ω 0 * star (muVec κ c ω 0) +
      muVec κ c ω 1 * star (muVec κ c ω 1)).re = ‖muVec κ c ω‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Complex.star_def, Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nub0, inner_pairConstMode_pairConstMode, one_div, ← sq, inv_pow, Real.sq_sqrt zero_le_two]
    norm_num
  · rw [nub1, inner_pairRealMode_pairRealMode one_ne_zero]
    simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [show (muVec κ c ω 0 / N) * ((starRingEnd ℂ) (muVec κ c ω 0) / N) +
          (muVec κ c ω 1 / N) * ((starRingEnd ℂ) (muVec κ c ω 1) / N) =
        (muVec κ c ω 0 * star (muVec κ c ω 0) +
          muVec κ c ω 1 * star (muVec κ c ω 1)) / ((N ^ 2 : ℝ) : ℂ) by
        simp only [Complex.star_def, Complex.ofReal_pow]; ring,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, hnorm_mu, hN2]
    field_simp [hmu_ne]
  · rw [nub2, inner_pairRealMode_pairRealMode one_ne_zero]
    simp only [star_div₀, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
    have hI2 : (-I : ℂ) * I = 1 := by linear_combination -Complex.I_sq
    rw [show (-I * muVec κ c ω 0 / N) * ((starRingEnd ℂ) (muVec κ c ω 0) * I / N) +
          (-I * muVec κ c ω 1 / N) * ((starRingEnd ℂ) (muVec κ c ω 1) * I / N) =
        ((-I : ℂ) * I) * (muVec κ c ω 0 * star (muVec κ c ω 0) +
          muVec κ c ω 1 * star (muVec κ c ω 1)) / ((N ^ 2 : ℝ) : ℂ) by
        simp only [Complex.star_def, Complex.ofReal_pow]; ring,
      hI2, one_mul, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hnorm_mu, hN2]
    field_simp [hmu_ne]
  · exact inner_pairConstMode_pairRealMode _ _ one_ne_zero _ _
  · exact inner_pairConstMode_pairRealMode _ _ one_ne_zero _ _
  · rw [nub1, nub2, inner_pairRealMode_pairRealMode one_ne_zero]
    simp only [star_div₀, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
    set s_mu : ℂ := muVec κ c ω 0 * star (muVec κ c ω 0) + muVec κ c ω 1 * star (muVec κ c ω 1)
    have hre0 : (s_mu * I / ((N ^ 2 : ℝ) : ℂ)).re = 0 := by
      have hz : s_mu.im = 0 := by
        simp [s_mu, Complex.mul_conj]
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_re, Complex.I_re, Complex.I_im, hz]
      ring
    rw [show (muVec κ c ω 0 / N) * ((starRingEnd ℂ) (muVec κ c ω 0) * I / N) +
          (muVec κ c ω 1 / N) * ((starRingEnd ℂ) (muVec κ c ω 1) * I / N) =
        s_mu * I / ((N ^ 2 : ℝ) : ℂ) by
        simp only [s_mu, Complex.star_def, Complex.ofReal_pow]; ring,
      hre0, mul_zero]

end LinearOperators

end Papers.arxiv_2412_17733
