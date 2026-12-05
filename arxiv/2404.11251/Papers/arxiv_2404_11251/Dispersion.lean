module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Ruth E.
   Baker, "Travelling waves in a minimal go-or-grow model of cell invasion", arXiv:2404.11251,
   https://arxiv.org/abs/2404.11251. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact

/-!
# Dispersion Relation and Minimum Travelling Wave Speed (`arXiv:2404.11251`)

This module formalizes the linearized travelling-wave dispersion analysis of Carles Falcó,
Rebecca M. Crossley, and Ruth E. Baker, *Travelling waves in a minimal go-or-grow model of cell
invasion* (`arXiv:2404.11251`, Sections 3.1–3.2), in Lean with standard axioms.

Specifically, we formalize:

* The linearized travelling wave ODE `IsLinearTW` around the zero steady state, the exponential
  ansatz matrix `dispMatrix`, and the exact equivalence between exponential solutions and null
  vectors of `dispMatrix`.
* The quadratic dispersion equation, the discriminant `dispDisc`, its explicit sum-of-squares
  identity establishing nonnegativity for all switching rates `γ₁, γ₂ ≥ 0` and nonzero spatial
  decay rates `σ ≠ 0`, and the dispersion branch `dispSpeed`.
* Normalization `dispSpeed γ₁ γ₂ 1 = 1`, the exact derivative at `σ = 1` when `γ₁ + γ₂ > 0`,
  global positivity `dispSpeed γ₁ γ₂ σ > 0`, and the sharp comparison of the minimum speed
  `dispMinSpeed γ₁ γ₂` with the Fisher–KPP threshold `1` together with the location of
  minimizers `σ* > 1` (for `γ₁ > γ₂`), `σ* = 1` (for `γ₁ = γ₂`), and `σ* < 1` (for `γ₁ < γ₂`).
* Explicit formulas for `dispSpeed` and `dispMinSpeed` when `γ₂ = 0` or `γ₁ = 0`.
* The fast-switching limit `γᵢ / ε` as `ε → 0⁺`, recovering the single-population dispersion
  profile `θ * σ + (1 - θ) / σ` and its Fisher–KPP minimum speed `2 * √(θ * (1 - θ))`.

## Main declarations

* `Papers.arxiv_2404_11251.IsLinearTW`
* `Papers.arxiv_2404_11251.dispMatrix`
* `Papers.arxiv_2404_11251.exp_ansatz_isLinearTW_iff`
* `Papers.arxiv_2404_11251.det_dispMatrix_eq_zero_iff`
* `Papers.arxiv_2404_11251.dispSpeed`
* `Papers.arxiv_2404_11251.hasDerivAt_dispSpeed_at_one`
* `Papers.arxiv_2404_11251.dispMinSpeed`
* `Papers.arxiv_2404_11251.dispMinSpeed_lt_one_iff`
* `Papers.arxiv_2404_11251.exists_dispSpeed_minimizer`
* `Papers.arxiv_2404_11251.dispMinSpeed_gamma2_zero`
* `Papers.arxiv_2404_11251.dispMinSpeed_gamma1_zero_of_le_one`
* `Papers.arxiv_2404_11251.dispMinSpeed_gamma1_zero_of_ge_one`
* `Papers.arxiv_2404_11251.tendsto_dispSpeed_fast_limit`

## Source correspondence

* `main.tex`, Section 3.1 (,
  lines 170–209): linearized system , ansatz matrix, determinant,
  dispersion relation , `c(1) = 1`, derivative at `σ = 1`, and `c_min ≤ 1`.
* `main.tex`, Section 3.2 (lines 218–236): explicit formulas for
   (`γ₂ = 0`) and `γ₁ = 0`.
* `main.tex`, Section 2.1 (lines 104–135): fast-switching regime
  connecting the dispersion relation to the Fisher–KPP threshold `2 √(θ (1 - θ))`.

## Formalization Notes

* Section 3.1 (line 208): `exists_dispSpeed_minimizer` and `exists_dispSpeed_minimizer_lt_one_of_lt`
  require `0 < γ₁ ∨ γ₂ < 1` because on the boundary `γ₁ = 0, γ₂ ≥ 1` (`not_attained_gamma1_zero`),
  `dispMinSpeed 0 γ₂ = 0 < 1` is only approached as `σ → 0⁺`.
* Section 3.1 (line 209): comparing `dispMinSpeed γ₁ γ₂` to the Eq. (5) FKPP speed holds against
  the universal bound `1` (`dispMinSpeed_le_one`), whereas against the matched
  `θ = γ₂ / (γ₁ + γ₂)` threshold `2 √(θ (1 - θ))` it can strictly exceed `2 √(θ (1 - θ))` at
  finite switching rates (`fkppMinSpeed_lt_dispMinSpeed_half_one`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2404_11251

section LinearSystem

/-- The linearized travelling wave ODE system around `(0, 0)` for switching rates `γ₁, γ₂` at
the zero state and wave speed `c`. -/
def IsLinearTW (γ₁ γ₂ c : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 1 U₂ ∧
    (∀ z, deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z + γ₂ * U₂ z = 0) ∧
    (∀ z, c * deriv U₂ z + γ₁ * U₁ z + (1 - γ₂) * U₂ z = 0)

/-- Definitional unfolding of `IsLinearTW`. -/
theorem isLinearTW_def (γ₁ γ₂ c : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsLinearTW γ₁ γ₂ c U₁ U₂ ↔
      ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 1 U₂ ∧
        (∀ z, deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z + γ₂ * U₂ z = 0) ∧
        (∀ z, c * deriv U₂ z + γ₁ * U₁ z + (1 - γ₂) * U₂ z = 0) :=
  Iff.rfl

/-- Simp characterization of `IsLinearTW`. -/
@[simp, grind =]
theorem isLinearTW_iff (γ₁ γ₂ c : ℝ) (U₁ U₂ : ℝ → ℝ) :
    IsLinearTW γ₁ γ₂ c U₁ U₂ ↔
      ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 1 U₂ ∧
        (∀ z, deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z + γ₂ * U₂ z = 0) ∧
        (∀ z, c * deriv U₂ z + γ₁ * U₁ z + (1 - γ₂) * U₂ z = 0) :=
  Iff.rfl

/-- First-component `C²` regularity of a solution to `IsLinearTW`. -/
theorem IsLinearTW.contDiff_fst {γ₁ γ₂ c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsLinearTW γ₁ γ₂ c U₁ U₂) : ContDiff ℝ 2 U₁ :=
  h.1

/-- Second-component `C¹` regularity of a solution to `IsLinearTW`. -/
theorem IsLinearTW.contDiff_snd {γ₁ γ₂ c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsLinearTW γ₁ γ₂ c U₁ U₂) : ContDiff ℝ 1 U₂ :=
  h.2.1

/-- First differential equation of `IsLinearTW`. -/
theorem IsLinearTW.eq_fst {γ₁ γ₂ c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsLinearTW γ₁ γ₂ c U₁ U₂) (z : ℝ) :
    deriv (deriv U₁) z + c * deriv U₁ z - γ₁ * U₁ z + γ₂ * U₂ z = 0 :=
  h.2.2.1 z

/-- Second differential equation of `IsLinearTW`. -/
theorem IsLinearTW.eq_snd {γ₁ γ₂ c : ℝ} {U₁ U₂ : ℝ → ℝ}
    (h : IsLinearTW γ₁ γ₂ c U₁ U₂) (z : ℝ) :
    c * deriv U₂ z + γ₁ * U₁ z + (1 - γ₂) * U₂ z = 0 :=
  h.2.2.2 z

/-- The `2 × 2` exponential ansatz matrix `M(c, σ)` for the linearized travelling wave system. -/
def dispMatrix (γ₁ γ₂ c σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -c * σ + σ ^ 2 - γ₁
    | 0, 1 => γ₂
    | 1, 0 => γ₁
    | 1, 1 => -c * σ + 1 - γ₂

/-- Top-left entry `(0, 0)` of `dispMatrix`. -/
@[simp]
theorem dispMatrix_zero_zero (γ₁ γ₂ c σ : ℝ) :
    dispMatrix γ₁ γ₂ c σ 0 0 = -c * σ + σ ^ 2 - γ₁ :=
  rfl

/-- Top-right entry `(0, 1)` of `dispMatrix`. -/
@[simp]
theorem dispMatrix_zero_one (γ₁ γ₂ c σ : ℝ) :
    dispMatrix γ₁ γ₂ c σ 0 1 = γ₂ :=
  rfl

/-- Bottom-left entry `(1, 0)` of `dispMatrix`. -/
@[simp]
theorem dispMatrix_one_zero (γ₁ γ₂ c σ : ℝ) :
    dispMatrix γ₁ γ₂ c σ 1 0 = γ₁ :=
  rfl

/-- Bottom-right entry `(1, 1)` of `dispMatrix`. -/
@[simp]
theorem dispMatrix_one_one (γ₁ γ₂ c σ : ℝ) :
    dispMatrix γ₁ γ₂ c σ 1 1 = -c * σ + 1 - γ₂ :=
  rfl

/-- Explicit action of `dispMatrix γ₁ γ₂ c σ` on a column vector `![A, B]`. -/
theorem dispMatrix_mulVec (γ₁ γ₂ c σ A B : ℝ) :
    (dispMatrix γ₁ γ₂ c σ).mulVec ![A, B] =
      ![(-c * σ + σ ^ 2 - γ₁) * A + γ₂ * B, γ₁ * A + (-c * σ + 1 - γ₂) * B] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem deriv_const_mul_exp_neg (A σ : ℝ) :
    deriv (fun z : ℝ ↦ A * Real.exp (-σ * z)) = fun z ↦ (-σ * A) * Real.exp (-σ * z) := by
  ext z
  have h1 : HasDerivAt (fun x : ℝ ↦ -σ * x) (-σ) z := by
    simpa using (hasDerivAt_id z).const_mul (-σ)
  have h2 : HasDerivAt (fun x : ℝ ↦ A * Real.exp (-σ * x))
      (A * (Real.exp (-σ * z) * (-σ))) z :=
    (Real.hasDerivAt_exp (-σ * z) |>.comp z h1).const_mul A
  simpa [mul_comm, mul_left_comm, mul_assoc] using h2.deriv

private theorem contDiff_const_mul_exp_neg (n : WithTop ℕ∞) (A σ : ℝ) :
    ContDiff ℝ n (fun z : ℝ ↦ A * Real.exp (-σ * z)) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- An exponential ansatz `(A e^{-σ z}, B e^{-σ z})` solves `IsLinearTW` if and only if
`dispMatrix γ₁ γ₂ c σ` annihilates `![A, B]`. -/
theorem exp_ansatz_isLinearTW_iff (γ₁ γ₂ c σ A B : ℝ) :
    IsLinearTW γ₁ γ₂ c (fun z ↦ A * Real.exp (-σ * z)) (fun z ↦ B * Real.exp (-σ * z)) ↔
      (dispMatrix γ₁ γ₂ c σ).mulVec ![A, B] = 0 := by
  have hc1 : ContDiff ℝ 2 (fun z ↦ A * Real.exp (-σ * z)) :=
    contDiff_const_mul_exp_neg 2 A σ
  have hc2 : ContDiff ℝ 1 (fun z ↦ B * Real.exp (-σ * z)) :=
    contDiff_const_mul_exp_neg 1 B σ
  have hd1 : ∀ z, deriv (fun x ↦ A * Real.exp (-σ * x)) z = (-σ * A) * Real.exp (-σ * z) :=
    congrFun (deriv_const_mul_exp_neg A σ)
  have hd11 : ∀ z,
      deriv (deriv (fun x ↦ A * Real.exp (-σ * x))) z = (σ ^ 2 * A) * Real.exp (-σ * z) := by
    intro z
    rw [deriv_const_mul_exp_neg A σ]
    have := congrFun (deriv_const_mul_exp_neg (-σ * A) σ) z
    simpa [pow_two, mul_assoc] using this
  have hd2 : ∀ z, deriv (fun x ↦ B * Real.exp (-σ * x)) z = (-σ * B) * Real.exp (-σ * z) :=
    congrFun (deriv_const_mul_exp_neg B σ)
  rw [isLinearTW_iff, dispMatrix_mulVec]
  constructor
  · rintro ⟨_, _, heq1, heq2⟩
    have h01 := heq1 0
    have h02 := heq2 0
    rw [hd11 0, hd1 0] at h01
    rw [hd2 0] at h02
    simp only [mul_zero, Real.exp_zero, mul_one] at h01 h02
    ext i
    fin_cases i
    · simpa using (by linarith : (-c * σ + σ ^ 2 - γ₁) * A + γ₂ * B = 0)
    · simpa using (by linarith : γ₁ * A + (-c * σ + 1 - γ₂) * B = 0)
  · intro hm
    have hr0 : (-c * σ + σ ^ 2 - γ₁) * A + γ₂ * B = 0 := by
      have := congrFun hm 0
      simpa using this
    have hr1 : γ₁ * A + (-c * σ + 1 - γ₂) * B = 0 := by
      have := congrFun hm 1
      simpa using this
    refine ⟨hc1, hc2, ?_, ?_⟩
    · intro z
      rw [hd11 z, hd1 z]
      have hz :
          (σ ^ 2 * A) * Real.exp (-σ * z) + c * ((-σ * A) * Real.exp (-σ * z)) -
            γ₁ * (A * Real.exp (-σ * z)) + γ₂ * (B * Real.exp (-σ * z)) =
            ((-c * σ + σ ^ 2 - γ₁) * A + γ₂ * B) * Real.exp (-σ * z) := by ring
      rw [hz, hr0, zero_mul]
    · intro z
      rw [hd2 z]
      have hz :
          c * ((-σ * B) * Real.exp (-σ * z)) + γ₁ * (A * Real.exp (-σ * z)) +
            (1 - γ₂) * (B * Real.exp (-σ * z)) =
            (γ₁ * A + (-c * σ + 1 - γ₂) * B) * Real.exp (-σ * z) := by ring
      rw [hz, hr1, zero_mul]

/-- A nontrivial exponential ansatz solves `IsLinearTW` if and only if `det (dispMatrix) = 0`. -/
theorem exists_nontrivial_exp_ansatz_isLinearTW_iff (γ₁ γ₂ c σ : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      IsLinearTW γ₁ γ₂ c (fun z ↦ A * Real.exp (-σ * z)) (fun z ↦ B * Real.exp (-σ * z))) ↔
      (dispMatrix γ₁ γ₂ c σ).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨A, B, hne, htw⟩
    refine ⟨![A, B], ?_, (exp_ansatz_isLinearTW_iff γ₁ γ₂ c σ A B).mp htw⟩
    intro h0
    rcases hne with hA | hB
    · exact hA (by simpa using congrFun h0 0)
    · exact hB (by simpa using congrFun h0 1)
  · rintro ⟨v, hv, hmul⟩
    refine ⟨v 0, v 1, ?_, (exp_ansatz_isLinearTW_iff γ₁ γ₂ c σ (v 0) (v 1)).mpr ?_⟩
    · by_contra hzero
      rw [not_or, not_ne_iff, not_ne_iff] at hzero
      apply hv
      ext i
      fin_cases i <;> simp [hzero.1, hzero.2]
    · have hv_eq : ![v 0, v 1] = v := by
        ext i
        fin_cases i <;> rfl
      simpa [hv_eq] using hmul

/-- Explicit determinant of `dispMatrix`. -/
theorem det_dispMatrix (γ₁ γ₂ c σ : ℝ) :
    (dispMatrix γ₁ γ₂ c σ).det = (-c * σ + σ ^ 2 - γ₁) * (-c * σ + 1 - γ₂) - γ₁ * γ₂ := by
  simp [Matrix.det_fin_two]
  ring

end LinearSystem

section DispersionRelation

/-- The auxiliary trace-like function `f(σ) = σ + (1 - γ₁ - γ₂) / σ` in the quadratic
dispersion equation. -/
noncomputable def dispAuxF (γ₁ γ₂ σ : ℝ) : ℝ := σ + (1 - γ₁ - γ₂) / σ

/-- Definitional unfolding of `dispAuxF`. -/
theorem dispAuxF_def (γ₁ γ₂ σ : ℝ) : dispAuxF γ₁ γ₂ σ = σ + (1 - γ₁ - γ₂) / σ :=
  rfl

/-- Factorization of `det (dispMatrix)` in terms of `dispAuxF` for `σ ≠ 0`. -/
theorem det_dispMatrix_eq (γ₁ γ₂ c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (dispMatrix γ₁ γ₂ c σ).det =
      σ ^ 2 * (c ^ 2 - c * dispAuxF γ₁ γ₂ σ + (1 - γ₂) - γ₁ / σ ^ 2) := by
  rw [det_dispMatrix, dispAuxF]
  field_simp
  ring

/-- Explicit quadratic dispersion polynomial identity for `σ ≠ 0`. -/
theorem det_dispMatrix_quadratic_eq (γ₁ γ₂ c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (-c * σ + σ ^ 2 - γ₁) * (-c * σ + 1 - γ₂) - γ₁ * γ₂ =
      σ ^ 2 * (c ^ 2 - c * (σ + (1 - γ₁ - γ₂) / σ) + (1 - γ₂) - γ₁ / σ ^ 2) := by
  simpa [det_dispMatrix, dispAuxF] using det_dispMatrix_eq γ₁ γ₂ c hσ

/-- Equivalence between `det (dispMatrix) = 0` and the quadratic dispersion equation for
`σ ≠ 0`. -/
theorem det_dispMatrix_eq_zero_iff (γ₁ γ₂ c : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (dispMatrix γ₁ γ₂ c σ).det = 0 ↔
      c ^ 2 - c * dispAuxF γ₁ γ₂ σ + (1 - γ₂) - γ₁ / σ ^ 2 = 0 := by
  rw [det_dispMatrix_eq γ₁ γ₂ c hσ, mul_eq_zero]
  simp [pow_ne_zero 2 hσ]

/-- The discriminant `f(σ)^2 - 4(1 - γ₂) + 4 γ₁ / σ^2` of the quadratic dispersion equation. -/
noncomputable def dispDisc (γ₁ γ₂ σ : ℝ) : ℝ :=
  (dispAuxF γ₁ γ₂ σ) ^ 2 - 4 * (1 - γ₂) + 4 * γ₁ / σ ^ 2

/-- Definitional unfolding of `dispDisc`. -/
theorem dispDisc_def (γ₁ γ₂ σ : ℝ) :
    dispDisc γ₁ γ₂ σ = (dispAuxF γ₁ γ₂ σ) ^ 2 - 4 * (1 - γ₂) + 4 * γ₁ / σ ^ 2 :=
  rfl

/-- Sum-of-squares representation of the dispersion discriminant for `σ ≠ 0`. -/
theorem dispDisc_eq (γ₁ γ₂ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    dispDisc γ₁ γ₂ σ = (σ - (1 + γ₁ - γ₂) / σ) ^ 2 + 4 * γ₁ * γ₂ / σ ^ 2 := by
  rw [dispDisc, dispAuxF]
  field_simp
  ring

/-- Nonnegativity of the dispersion discriminant for `γ₁, γ₂ ≥ 0` and `σ ≠ 0`. -/
theorem dispDisc_nonneg {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hσ : σ ≠ 0) :
    0 ≤ dispDisc γ₁ γ₂ σ := by
  rw [dispDisc_eq γ₁ γ₂ hσ]
  positivity

/-- Strict positivity of the dispersion discriminant when `γ₁ * γ₂ > 0` or `σ^2 ≠ 1 + γ₁ - γ₂`. -/
theorem dispDisc_pos {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hσ : σ ≠ 0)
    (h : 0 < γ₁ * γ₂ ∨ σ ^ 2 ≠ 1 + γ₁ - γ₂) : 0 < dispDisc γ₁ γ₂ σ := by
  rw [dispDisc_eq γ₁ γ₂ hσ]
  rcases h with hmul | hne
  · have h1 : 0 ≤ (σ - (1 + γ₁ - γ₂) / σ) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * γ₁ * γ₂ / σ ^ 2 := div_pos (by linarith) (sq_pos_of_ne_zero hσ)
    linarith
  · have hsub : σ - (1 + γ₁ - γ₂) / σ ≠ 0 := by
      intro heq
      apply hne
      have : σ * (σ - (1 + γ₁ - γ₂) / σ) = 0 := by rw [heq, mul_zero]
      field_simp at this
      linarith
    have h1 : 0 < (σ - (1 + γ₁ - γ₂) / σ) ^ 2 := sq_pos_of_ne_zero hsub
    have h2 : 0 ≤ 4 * γ₁ * γ₂ / σ ^ 2 := by positivity
    linarith

/-- Evaluation of `dispDisc` at `σ = 1`. -/
@[simp]
theorem dispDisc_at_one (γ₁ γ₂ : ℝ) : dispDisc γ₁ γ₂ 1 = (γ₁ + γ₂) ^ 2 := by
  rw [dispDisc_eq γ₁ γ₂ one_ne_zero]
  ring

/-- The dispersion relation `c(σ)` giving the wave speed as a function of spatial decay rate
`σ`. -/
noncomputable def dispSpeed (γ₁ γ₂ σ : ℝ) : ℝ :=
  (dispAuxF γ₁ γ₂ σ + Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2

/-- Definitional unfolding of `dispSpeed`. -/
theorem dispSpeed_def (γ₁ γ₂ σ : ℝ) :
    dispSpeed γ₁ γ₂ σ = (dispAuxF γ₁ γ₂ σ + Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2 :=
  rfl

/-- The lower root branch `(f(σ) - √(dispDisc)) / 2` of the quadratic dispersion equation. -/
noncomputable def dispSpeedMinus (γ₁ γ₂ σ : ℝ) : ℝ :=
  (dispAuxF γ₁ γ₂ σ - Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2

/-- Definitional unfolding of `dispSpeedMinus`. -/
theorem dispSpeedMinus_def (γ₁ γ₂ σ : ℝ) :
    dispSpeedMinus γ₁ γ₂ σ = (dispAuxF γ₁ γ₂ σ - Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2 :=
  rfl

/-- The lower root branch never exceeds `dispSpeed`. -/
theorem dispSpeedMinus_le_dispSpeed (γ₁ γ₂ σ : ℝ) :
    dispSpeedMinus γ₁ γ₂ σ ≤ dispSpeed γ₁ γ₂ σ := by
  rw [dispSpeedMinus, dispSpeed]
  have hs : 0 ≤ Real.sqrt (dispDisc γ₁ γ₂ σ) := Real.sqrt_nonneg _
  linarith

/-- Sum of the two branches of the dispersion quadratic equals `dispAuxF`. -/
theorem dispSpeed_add_dispSpeedMinus (γ₁ γ₂ σ : ℝ) :
    dispSpeed γ₁ γ₂ σ + dispSpeedMinus γ₁ γ₂ σ = dispAuxF γ₁ γ₂ σ := by
  rw [dispSpeed, dispSpeedMinus]
  ring

/-- Product of the two branches of the dispersion quadratic equals `(1 - γ₂) - γ₁ / σ^2`
whenever `0 ≤ dispDisc γ₁ γ₂ σ`. -/
theorem dispSpeed_mul_dispSpeedMinus {γ₁ γ₂ σ : ℝ} (hD : 0 ≤ dispDisc γ₁ γ₂ σ) :
    dispSpeed γ₁ γ₂ σ * dispSpeedMinus γ₁ γ₂ σ = (1 - γ₂) - γ₁ / σ ^ 2 := by
  rw [dispSpeed, dispSpeedMinus]
  have hsq : Real.sqrt (dispDisc γ₁ γ₂ σ) ^ 2 = dispDisc γ₁ γ₂ σ := Real.sq_sqrt hD
  calc
    (dispAuxF γ₁ γ₂ σ + Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2 *
        ((dispAuxF γ₁ γ₂ σ - Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2)
      = (dispAuxF γ₁ γ₂ σ ^ 2 - Real.sqrt (dispDisc γ₁ γ₂ σ) ^ 2) / 4 := by ring
    _ = (dispAuxF γ₁ γ₂ σ ^ 2 - dispDisc γ₁ γ₂ σ) / 4 := by rw [hsq]
    _ = (1 - γ₂) - γ₁ / σ ^ 2 := by rw [dispDisc]; ring

/-- Factorization of the quadratic dispersion polynomial over the two root branches. -/
theorem quadratic_factor_dispSpeed {γ₁ γ₂ σ : ℝ} (c : ℝ) (hD : 0 ≤ dispDisc γ₁ γ₂ σ) :
    c ^ 2 - c * dispAuxF γ₁ γ₂ σ + (1 - γ₂) - γ₁ / σ ^ 2 =
      (c - dispSpeed γ₁ γ₂ σ) * (c - dispSpeedMinus γ₁ γ₂ σ) := by
  have hsum := dispSpeed_add_dispSpeedMinus γ₁ γ₂ σ
  have hmul := dispSpeed_mul_dispSpeedMinus hD
  rw [← hsum, add_sub_assoc, ← hmul]
  ring

/-- `dispSpeed γ₁ γ₂ σ` satisfies the quadratic dispersion equation for `γ₁, γ₂ ≥ 0` and
`σ ≠ 0`. -/
theorem dispSpeed_sq_eq {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hσ : σ ≠ 0) :
    dispSpeed γ₁ γ₂ σ ^ 2 - dispSpeed γ₁ γ₂ σ * dispAuxF γ₁ γ₂ σ + (1 - γ₂) - γ₁ / σ ^ 2 = 0 := by
  rw [quadratic_factor_dispSpeed (dispSpeed γ₁ γ₂ σ) (dispDisc_nonneg hγ₁ hγ₂ hσ)]
  ring

/-- The ansatz matrix is singular at `c = dispSpeed γ₁ γ₂ σ`. -/
theorem det_dispMatrix_dispSpeed {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hσ : σ ≠ 0) :
    (dispMatrix γ₁ γ₂ (dispSpeed γ₁ γ₂ σ) σ).det = 0 := by
  rw [det_dispMatrix_eq_zero_iff γ₁ γ₂ (dispSpeed γ₁ γ₂ σ) hσ]
  exact dispSpeed_sq_eq hγ₁ hγ₂ hσ

/-- `dispSpeed γ₁ γ₂ σ` is the largest real speed solving `det (dispMatrix γ₁ γ₂ c σ) = 0`. -/
theorem le_dispSpeed_of_det_eq_zero {γ₁ γ₂ c σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hσ : σ ≠ 0) (hdet : (dispMatrix γ₁ γ₂ c σ).det = 0) : c ≤ dispSpeed γ₁ γ₂ σ := by
  rw [det_dispMatrix_eq_zero_iff γ₁ γ₂ c hσ,
    quadratic_factor_dispSpeed c (dispDisc_nonneg hγ₁ hγ₂ hσ), mul_eq_zero] at hdet
  rcases hdet with hc | hc
  · linarith
  · have hle := dispSpeedMinus_le_dispSpeed γ₁ γ₂ σ
    linarith

private theorem le_dispSpeed_of_poly_nonpos {γ₁ γ₂ x σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hσ : σ ≠ 0) (hle : x ^ 2 - x * dispAuxF γ₁ γ₂ σ + (1 - γ₂) - γ₁ / σ ^ 2 ≤ 0) :
    x ≤ dispSpeed γ₁ γ₂ σ := by
  rw [quadratic_factor_dispSpeed x (dispDisc_nonneg hγ₁ hγ₂ hσ)] at hle
  by_contra hgt
  rw [not_le] at hgt
  have h1 : 0 < x - dispSpeed γ₁ γ₂ σ := sub_pos.mpr hgt
  have h2 : 0 < x - dispSpeedMinus γ₁ γ₂ σ :=
    lt_of_lt_of_le h1 (sub_le_sub_left (dispSpeedMinus_le_dispSpeed γ₁ γ₂ σ) _)
  linarith [mul_pos h1 h2]

/-- At `c = dispSpeed γ₁ γ₂ σ` with `γ₁, γ₂ ≥ 0` and `σ > 0`, the linearized system admits a
nontrivial nonnegative exponential ansatz `(A e^{-σ z}, B e^{-σ z})` with `A, B ≥ 0`. -/
theorem exists_nonneg_exp_ansatz_isLinearTW_dispSpeed {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hγ₂ : 0 ≤ γ₂) (hσ : 0 < σ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (A ≠ 0 ∨ B ≠ 0) ∧
      IsLinearTW γ₁ γ₂ (dispSpeed γ₁ γ₂ σ)
        (fun z ↦ A * Real.exp (-σ * z)) (fun z ↦ B * Real.exp (-σ * z)) := by
  set c := dispSpeed γ₁ γ₂ σ
  have hdet : (dispMatrix γ₁ γ₂ c σ).det = 0 := det_dispMatrix_dispSpeed hγ₁ hγ₂ hσ.ne'
  have hcs_ge1 : 1 - γ₂ ≤ c * σ := by
    refine (div_le_iff₀ hσ).mp (le_dispSpeed_of_poly_nonpos hγ₁ hγ₂ hσ.ne' ?_)
    have hval :
        ((1 - γ₂) / σ) ^ 2 - ((1 - γ₂) / σ) * dispAuxF γ₁ γ₂ σ + (1 - γ₂) - γ₁ / σ ^ 2 =
          -(γ₁ * γ₂) / σ ^ 2 := by
      rw [dispAuxF]; field_simp; ring
    rw [hval]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hγ₁ hγ₂)) (sq_nonneg σ)
  have hcs_ge2 : σ ^ 2 - γ₁ ≤ c * σ := by
    refine (div_le_iff₀ hσ).mp (le_dispSpeed_of_poly_nonpos hγ₁ hγ₂ hσ.ne' ?_)
    have hval :
        ((σ ^ 2 - γ₁) / σ) ^ 2 - ((σ ^ 2 - γ₁) / σ) * dispAuxF γ₁ γ₂ σ +
            (1 - γ₂) - γ₁ / σ ^ 2 = -(γ₁ * γ₂) / σ ^ 2 := by
      rw [dispAuxF]; field_simp; ring
    rw [hval]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hγ₁ hγ₂)) (sq_nonneg σ)
  by_cases h1 : c * σ - (1 - γ₂) ≠ 0 ∨ γ₁ ≠ 0
  · refine ⟨c * σ - (1 - γ₂), γ₁, sub_nonneg.mpr hcs_ge1, hγ₁, h1, ?_⟩
    rw [exp_ansatz_isLinearTW_iff, dispMatrix_mulVec, det_dispMatrix] at *
    ext i
    fin_cases i
    · simpa using (by linear_combination -hdet :
        (-c * σ + σ ^ 2 - γ₁) * (c * σ - (1 - γ₂)) + γ₂ * γ₁ = 0)
    · simp; ring
  · rw [not_or, not_ne_iff, not_ne_iff] at h1
    by_cases h2 : γ₂ ≠ 0 ∨ c * σ - σ ^ 2 + γ₁ ≠ 0
    · refine ⟨γ₂, c * σ - σ ^ 2 + γ₁, hγ₂, by linarith, h2, ?_⟩
      rw [exp_ansatz_isLinearTW_iff, dispMatrix_mulVec, det_dispMatrix] at *
      ext i
      fin_cases i
      · simp; ring
      · simpa using (by linear_combination -hdet :
          γ₁ * γ₂ + (-c * σ + 1 - γ₂) * (c * σ - σ ^ 2 + γ₁) = 0)
    · rw [not_or, not_ne_iff, not_ne_iff] at h2
      refine ⟨1, 1, zero_le_one, zero_le_one, Or.inl one_ne_zero, ?_⟩
      rw [exp_ansatz_isLinearTW_iff, dispMatrix_mulVec]
      ext i
      fin_cases i <;> simp <;> linarith [h1.1, h1.2, h2.1, h2.2]

end DispersionRelation

section SpeedProperties

/-- For `γ₁, γ₂ ≥ 0` and `σ > 0`, the dispersion speed `dispSpeed γ₁ γ₂ σ` is strictly positive. -/
theorem dispSpeed_pos {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hσ : 0 < σ) :
    0 < dispSpeed γ₁ γ₂ σ := by
  rw [dispSpeed]
  apply half_pos
  by_cases hpos : 0 < dispAuxF γ₁ γ₂ σ
  · exact add_pos_of_pos_of_nonneg hpos (Real.sqrt_nonneg _)
  · rw [not_lt] at hpos
    have hlt : (dispAuxF γ₁ γ₂ σ) ^ 2 < dispDisc γ₁ γ₂ σ := by
      by_contra hle
      rw [not_lt] at hle
      have hdiff : dispAuxF γ₁ γ₂ σ ^ 2 - dispDisc γ₁ γ₂ σ = 4 * (1 - γ₂ - γ₁ / σ ^ 2) := by
        rw [dispDisc]; ring
      have h12 : γ₁ / σ ^ 2 ≤ 1 - γ₂ := by linarith
      have hγ₁_le : γ₁ ≤ (1 - γ₂) * σ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hσ)).mp h12
      have hγ₂_le : γ₂ ≤ 1 := by
        have h0 : 0 ≤ γ₁ / σ ^ 2 := div_nonneg hγ₁ (sq_nonneg σ)
        linarith
      have hmul : 0 < σ * dispAuxF γ₁ γ₂ σ := by
        have heq : σ * dispAuxF γ₁ γ₂ σ = σ ^ 2 + 1 - γ₁ - γ₂ := by
          rw [dispAuxF]; field_simp; ring
        have hlb : (1 - γ₂) + γ₂ * σ ^ 2 ≤ σ * dispAuxF γ₁ γ₂ σ := by
          rw [heq]; nlinarith
        have hstrict : 0 < (1 - γ₂) + γ₂ * σ ^ 2 := by
          by_cases hγ₂_lt : γ₂ < 1
          · exact add_pos_of_pos_of_nonneg (sub_pos.mpr hγ₂_lt) (mul_nonneg hγ₂ (sq_nonneg σ))
          · have hγ₂_eq : γ₂ = 1 := le_antisymm hγ₂_le (not_lt.mp hγ₂_lt)
            rw [hγ₂_eq, sub_self, zero_add, one_mul]
            exact sq_pos_of_pos hσ
        exact lt_of_lt_of_le hstrict hlb
      have hfpos : 0 < dispAuxF γ₁ γ₂ σ := pos_of_mul_pos_right hmul hσ.le
      linarith
    have habs : -dispAuxF γ₁ γ₂ σ < Real.sqrt (dispDisc γ₁ γ₂ σ) := by
      rw [← Real.sqrt_sq (neg_nonneg.mpr hpos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by simpa [neg_sq] using hlt)
    linarith

/-- Normalization `dispSpeed γ₁ γ₂ 1 = 1` for all `γ₁, γ₂ ≥ 0`. -/
@[simp]
theorem dispSpeed_at_one {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    dispSpeed γ₁ γ₂ 1 = 1 := by
  rw [dispSpeed, dispAuxF, dispDisc_at_one, Real.sqrt_sq (add_nonneg hγ₁ hγ₂)]
  ring

/-- Derivative of `σ ↦ dispSpeed γ₁ γ₂ σ` at `σ = 1` when `γ₁ + γ₂ > 0`. -/
theorem hasDerivAt_dispSpeed_at_one {γ₁ γ₂ : ℝ} (hsum : 0 < γ₁ + γ₂) :
    HasDerivAt (dispSpeed γ₁ γ₂) ((γ₂ - γ₁) / (γ₁ + γ₂)) 1 := by
  have hf : HasDerivAt (dispAuxF γ₁ γ₂) (γ₁ + γ₂) 1 := by
    have hinv : HasDerivAt (fun σ : ℝ ↦ (1 - γ₁ - γ₂) * σ⁻¹) ((1 - γ₁ - γ₂) * (-1)) 1 := by
      simpa using (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul (1 - γ₁ - γ₂)
    have hsum_d := (hasDerivAt_id (1 : ℝ)).add hinv
    convert hsum_d using 1
    · ext σ; simp [dispAuxF, div_eq_mul_inv]
    · ring
  have hsq : HasDerivAt (fun σ : ℝ ↦ σ ^ 2) 2 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ))
  have hinv2 : HasDerivAt (fun σ : ℝ ↦ 4 * γ₁ * (σ ^ 2)⁻¹) (-(8 * γ₁)) 1 := by
    have h0 := (hsq.inv (by norm_num : (1 : ℝ) ^ 2 ≠ 0)).const_mul (4 * γ₁)
    convert h0 using 1
    norm_num; ring
  have hdisc : HasDerivAt (dispDisc γ₁ γ₂) (4 * (γ₂ - γ₁) - 2 * (γ₁ + γ₂) ^ 2) 1 := by
    have hpow := (hf.pow 2).sub_const (4 * (1 - γ₂))
    have hcomb := hpow.add hinv2
    convert hcomb using 1
    · ext σ; simp [dispDisc, div_eq_mul_inv]
    · simp only [dispAuxF, div_one]
      ring
  have hne : dispDisc γ₁ γ₂ 1 ≠ 0 := by
    rw [dispDisc_at_one]
    exact pow_ne_zero 2 hsum.ne'
  have hsqrt := hdisc.sqrt hne
  have hfull := (hf.add hsqrt).div_const 2
  change HasDerivAt (fun σ ↦ (dispAuxF γ₁ γ₂ σ + Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2) _ 1
  convert hfull using 1
  rw [dispDisc_at_one, Real.sqrt_sq hsum.le]
  field_simp
  ring

/-- `deriv (dispSpeed γ₁ γ₂) 1 = (γ₂ - γ₁) / (γ₁ + γ₂)` when `γ₁ + γ₂ > 0`. -/
theorem deriv_dispSpeed_at_one {γ₁ γ₂ : ℝ} (hsum : 0 < γ₁ + γ₂) :
    deriv (dispSpeed γ₁ γ₂) 1 = (γ₂ - γ₁) / (γ₁ + γ₂) :=
  (hasDerivAt_dispSpeed_at_one hsum).deriv

private theorem one_sub_dispSpeed_mul {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hσ : σ ≠ 0) :
    (1 - dispSpeed γ₁ γ₂ σ) * (1 - dispSpeedMinus γ₁ γ₂ σ) =
      -((σ - 1) * (σ ^ 2 - (1 - γ₂) * σ - γ₁)) / σ ^ 2 := by
  rw [← quadratic_factor_dispSpeed 1 (dispDisc_nonneg hγ₁ hγ₂ hσ), dispAuxF]
  field_simp
  ring

private theorem le_dispSpeed_of_one_sub_mul_nonpos {γ₁ γ₂ σ : ℝ}
    (hprod : (1 - dispSpeed γ₁ γ₂ σ) * (1 - dispSpeedMinus γ₁ γ₂ σ) ≤ 0) :
    1 ≤ dispSpeed γ₁ γ₂ σ := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 : 0 < 1 - dispSpeed γ₁ γ₂ σ := sub_pos.mpr hlt
  have h2 : 0 < 1 - dispSpeedMinus γ₁ γ₂ σ :=
    lt_of_lt_of_le h1 (sub_le_sub_left (dispSpeedMinus_le_dispSpeed γ₁ γ₂ σ) 1)
  linarith [mul_pos h1 h2]

private theorem lt_dispSpeed_of_one_sub_mul_neg {γ₁ γ₂ σ : ℝ}
    (hprod : (1 - dispSpeed γ₁ γ₂ σ) * (1 - dispSpeedMinus γ₁ γ₂ σ) < 0) :
    1 < dispSpeed γ₁ γ₂ σ := by
  by_contra hle
  rw [not_lt] at hle
  have h1 : 0 ≤ 1 - dispSpeed γ₁ γ₂ σ := sub_nonneg.mpr hle
  have h2 : 0 ≤ 1 - dispSpeedMinus γ₁ γ₂ σ :=
    le_trans h1 (sub_le_sub_left (dispSpeedMinus_le_dispSpeed γ₁ γ₂ σ) 1)
  linarith [mul_nonneg h1 h2]

/-- When `γ₁ = γ₂ ≥ 0`, `dispSpeed γ γ σ ≥ 1` for all `σ > 0`. -/
theorem one_le_dispSpeed_of_eq {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 < σ) :
    1 ≤ dispSpeed γ γ σ := by
  apply le_dispSpeed_of_one_sub_mul_nonpos
  rw [one_sub_dispSpeed_mul hγ hγ hσ.ne']
  have hnum : -((σ - 1) * (σ ^ 2 - (1 - γ) * σ - γ)) = -((σ - 1) ^ 2 * (σ + γ)) := by ring
  rw [hnum]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (by linarith)))
    (sq_nonneg σ)

/-- When `γ₁ = γ₂ ≥ 0`, `dispSpeed γ γ σ > 1` strictly for all `σ > 0` with `σ ≠ 1`. -/
theorem one_lt_dispSpeed_of_eq_ne {γ σ : ℝ} (hγ : 0 ≤ γ) (hσ : 0 < σ) (hne : σ ≠ 1) :
    1 < dispSpeed γ γ σ := by
  apply lt_dispSpeed_of_one_sub_mul_neg
  rw [one_sub_dispSpeed_mul hγ hγ hσ.ne']
  have hnum : -((σ - 1) * (σ ^ 2 - (1 - γ) * σ - γ)) = -((σ - 1) ^ 2 * (σ + γ)) := by ring
  rw [hnum]
  have hsq : 0 < (σ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsum : 0 < σ + γ := by linarith
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hsq hsum)) (sq_pos_of_pos hσ)

/-- When `γ₁ > γ₂ ≥ 0`, `dispSpeed γ₁ γ₂ σ > 1` strictly for all `σ ∈ (0, 1)`. -/
theorem one_lt_dispSpeed_of_gt_of_lt_one {γ₁ γ₂ σ : ℝ} (hγ₂ : 0 ≤ γ₂) (hgt : γ₂ < γ₁)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) : 1 < dispSpeed γ₁ γ₂ σ := by
  have hγ₁ : 0 ≤ γ₁ := le_trans hγ₂ hgt.le
  apply lt_dispSpeed_of_one_sub_mul_neg
  rw [one_sub_dispSpeed_mul hγ₁ hγ₂ hσ0.ne']
  have hfac1 : σ - 1 < 0 := sub_neg.mpr hσ1
  have hfac2 : σ ^ 2 - (1 - γ₂) * σ - γ₁ < 0 := by
    have heq : σ ^ 2 - (1 - γ₂) * σ - γ₁ = σ * (σ - 1) + γ₂ * σ - γ₁ := by ring
    have h1 : σ * (σ - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ0.le hfac1.le
    have h2 : γ₂ * σ ≤ γ₂ := mul_le_of_le_one_right hγ₂ hσ1.le
    linarith
  have hnum : -((σ - 1) * (σ ^ 2 - (1 - γ₂) * σ - γ₁)) < 0 := by
    linarith [mul_pos_of_neg_of_neg hfac1 hfac2]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hσ0)

/-- When `γ₁ > γ₂ ≥ 0`, `dispSpeed γ₁ γ₂ σ ≥ 1` for all `σ ∈ (0, 1]`. -/
theorem one_le_dispSpeed_of_gt_of_le_one {γ₁ γ₂ σ : ℝ} (hγ₂ : 0 ≤ γ₂) (hgt : γ₂ < γ₁)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) : 1 ≤ dispSpeed γ₁ γ₂ σ := by
  rcases lt_or_eq_of_le hσ1 with hlt | rfl
  · exact (one_lt_dispSpeed_of_gt_of_lt_one hγ₂ hgt hσ0 hlt).le
  · rw [dispSpeed_at_one (le_trans hγ₂ hgt.le) hγ₂]

/-- When `0 ≤ γ₁ < γ₂`, `dispSpeed γ₁ γ₂ σ > 1` strictly for all `σ > 1`. -/
theorem one_lt_dispSpeed_of_lt_of_one_lt {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hlt : γ₁ < γ₂)
    (hσ1 : 1 < σ) : 1 < dispSpeed γ₁ γ₂ σ := by
  have hγ₂ : 0 ≤ γ₂ := le_trans hγ₁ hlt.le
  have hσ0 : 0 < σ := lt_trans zero_lt_one hσ1
  apply lt_dispSpeed_of_one_sub_mul_neg
  rw [one_sub_dispSpeed_mul hγ₁ hγ₂ hσ0.ne']
  have hfac1 : 0 < σ - 1 := sub_pos.mpr hσ1
  have hfac2 : 0 < σ ^ 2 - (1 - γ₂) * σ - γ₁ := by
    have heq : σ ^ 2 - (1 - γ₂) * σ - γ₁ = σ * (σ - 1) + γ₂ * σ - γ₁ := by ring
    have h1 : 0 ≤ σ * (σ - 1) := mul_nonneg hσ0.le hfac1.le
    have h2 : γ₂ ≤ γ₂ * σ := le_mul_of_one_le_right hγ₂ hσ1.le
    linarith
  have hnum : -((σ - 1) * (σ ^ 2 - (1 - γ₂) * σ - γ₁)) < 0 := by
    linarith [mul_pos hfac1 hfac2]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hσ0)

/-- When `0 ≤ γ₁ < γ₂`, `dispSpeed γ₁ γ₂ σ ≥ 1` for all `σ ≥ 1`. -/
theorem one_le_dispSpeed_of_lt_of_one_le {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hlt : γ₁ < γ₂)
    (hσ1 : 1 ≤ σ) : 1 ≤ dispSpeed γ₁ γ₂ σ := by
  rcases lt_or_eq_of_le hσ1 with hlt1 | rfl
  · exact (one_lt_dispSpeed_of_lt_of_one_lt hγ₁ hlt hlt1).le
  · rw [dispSpeed_at_one hγ₁ (le_trans hγ₁ hlt.le)]

/-- When `γ₁ > γ₂ ≥ 0`, there exists `σ > 1` with `dispSpeed γ₁ γ₂ σ < 1`. -/
theorem exists_dispSpeed_lt_one_of_gt {γ₁ γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (hgt : γ₂ < γ₁) :
    ∃ σ > 1, dispSpeed γ₁ γ₂ σ < 1 := by
  have hγ₁ : 0 ≤ γ₁ := le_trans hγ₂ hgt.le
  have hsum : 0 < γ₁ + γ₂ := by linarith
  have hd := hasDerivAt_dispSpeed_at_one hsum
  have hd_neg : (γ₂ - γ₁) / (γ₁ + γ₂) < 0 := div_neg_of_neg_of_pos (by linarith) hsum
  have hslope : Tendsto (slope (dispSpeed γ₁ γ₂) 1) (𝓝[≠] 1) (𝓝 ((γ₂ - γ₁) / (γ₁ + γ₂))) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ σ in 𝓝[≠] (1 : ℝ), slope (dispSpeed γ₁ γ₂) 1 σ < 0 :=
    hslope.eventually (isOpen_Iio.mem_nhds hd_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  refine ⟨1 + δ / 2, by linarith, ?_⟩
  have hdist : dist (1 + δ / 2) 1 < δ := by
    rw [Real.dist_eq]
    simpa [abs_of_pos (half_pos hδ)] using half_lt_self hδ
  have hne : 1 + δ / 2 ≠ (1 : ℝ) := by linarith
  have hsl := hmem hdist hne
  rw [slope_def_field, dispSpeed_at_one hγ₁ hγ₂] at hsl
  have hpos : 0 < 1 + δ / 2 - 1 := by linarith
  have := (div_neg_iff.mp hsl).resolve_left (fun h ↦ by linarith)
  linarith [this.1]

/-- When `0 ≤ γ₁ < γ₂`, there exists `σ ∈ (0, 1)` with `dispSpeed γ₁ γ₂ σ < 1`. -/
theorem exists_dispSpeed_lt_one_of_lt {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hlt : γ₁ < γ₂) :
    ∃ σ ∈ Set.Ioo 0 1, dispSpeed γ₁ γ₂ σ < 1 := by
  have hγ₂ : 0 ≤ γ₂ := le_trans hγ₁ hlt.le
  have hsum : 0 < γ₁ + γ₂ := by linarith
  have hd := hasDerivAt_dispSpeed_at_one hsum
  have hd_pos : 0 < (γ₂ - γ₁) / (γ₁ + γ₂) := div_pos (by linarith) hsum
  have hslope : Tendsto (slope (dispSpeed γ₁ γ₂) 1) (𝓝[≠] 1) (𝓝 ((γ₂ - γ₁) / (γ₁ + γ₂))) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have hev : ∀ᶠ σ in 𝓝[≠] (1 : ℝ), 0 < slope (dispSpeed γ₁ γ₂) 1 σ :=
    hslope.eventually (isOpen_Ioi.mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  set r := min (1 / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  refine ⟨1 - r, ⟨by linarith, by linarith⟩, ?_⟩
  have hdist : dist (1 - r) 1 < δ := by
    rw [Real.dist_eq]
    simpa [abs_of_neg (neg_lt_zero.mpr hr_pos)] using hr_lt_δ
  have hne : 1 - r ≠ (1 : ℝ) := by linarith
  have hsl := hmem hdist hne
  rw [slope_def_field, dispSpeed_at_one hγ₁ hγ₂] at hsl
  have hneg : 1 - r - 1 < 0 := by linarith
  have hnum : dispSpeed γ₁ γ₂ (1 - r) - 1 < 0 := by
    rcases div_pos_iff.mp hsl with ⟨_, hden⟩ | ⟨hnum, _⟩
    · linarith
    · exact hnum
  linarith

/-- Whenever `γ₁ ≠ γ₂` with `γ₁, γ₂ ≥ 0`, there exists `σ > 0` with `dispSpeed γ₁ γ₂ σ < 1`. -/
theorem exists_dispSpeed_lt_one_of_ne {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hne : γ₁ ≠ γ₂) : ∃ σ > 0, dispSpeed γ₁ γ₂ σ < 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨σ, hσ, hlt1⟩ := exists_dispSpeed_lt_one_of_lt hγ₁ hlt
    exact ⟨σ, hσ.1, hlt1⟩
  · obtain ⟨σ, hσ1, hlt1⟩ := exists_dispSpeed_lt_one_of_gt hγ₂ hgt
    exact ⟨σ, lt_trans zero_lt_one hσ1, hlt1⟩

end SpeedProperties

section MinSpeedAndMinimizer

/-- The minimum travelling wave speed `c_min = inf_{σ > 0} c(σ)` predicted by the dispersion
relation. -/
noncomputable def dispMinSpeed (γ₁ γ₂ : ℝ) : ℝ :=
  sInf (dispSpeed γ₁ γ₂ '' Set.Ioi 0)

/-- Definitional unfolding of `dispMinSpeed`. -/
theorem dispMinSpeed_def (γ₁ γ₂ : ℝ) :
    dispMinSpeed γ₁ γ₂ = sInf (dispSpeed γ₁ γ₂ '' Set.Ioi 0) :=
  rfl

private theorem dispSpeed_bddBelow {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    BddBelow (dispSpeed γ₁ γ₂ '' Set.Ioi 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact (dispSpeed_pos hγ₁ hγ₂ hσ).le

private theorem dispSpeed_image_nonempty (γ₁ γ₂ : ℝ) :
    (dispSpeed γ₁ γ₂ '' Set.Ioi 0).Nonempty :=
  ⟨dispSpeed γ₁ γ₂ 1, 1, zero_lt_one, rfl⟩

/-- Nonnegativity of `dispMinSpeed γ₁ γ₂` for `γ₁, γ₂ ≥ 0`. -/
theorem dispMinSpeed_nonneg {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    0 ≤ dispMinSpeed γ₁ γ₂ := by
  apply le_csInf (dispSpeed_image_nonempty γ₁ γ₂)
  rintro _ ⟨σ, hσ, rfl⟩
  exact (dispSpeed_pos hγ₁ hγ₂ hσ).le

/-- Every value `dispSpeed γ₁ γ₂ σ` (`σ > 0`) bounds `dispMinSpeed γ₁ γ₂` from above. -/
theorem dispMinSpeed_le {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hσ : 0 < σ) :
    dispMinSpeed γ₁ γ₂ ≤ dispSpeed γ₁ γ₂ σ :=
  csInf_le (dispSpeed_bddBelow hγ₁ hγ₂) ⟨σ, hσ, rfl⟩

/-- The minimum speed never exceeds the Fisher–KPP bound `1`. -/
theorem dispMinSpeed_le_one {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    dispMinSpeed γ₁ γ₂ ≤ 1 := by
  simpa [dispSpeed_at_one hγ₁ hγ₂] using dispMinSpeed_le hγ₁ hγ₂ zero_lt_one

/-- When `γ₁ = γ₂ ≥ 0`, the minimum speed equals `1`. -/
theorem dispMinSpeed_eq_one_of_eq {γ : ℝ} (hγ : 0 ≤ γ) :
    dispMinSpeed γ γ = 1 := by
  refine le_antisymm (dispMinSpeed_le_one hγ hγ) ?_
  apply le_csInf (dispSpeed_image_nonempty γ γ)
  rintro _ ⟨σ, hσ, rfl⟩
  exact one_le_dispSpeed_of_eq hγ hσ

/-- When `γ₁ ≠ γ₂` with `γ₁, γ₂ ≥ 0`, the minimum speed is strictly less than `1`. -/
theorem dispMinSpeed_lt_one_of_ne {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hne : γ₁ ≠ γ₂) :
    dispMinSpeed γ₁ γ₂ < 1 := by
  obtain ⟨σ, hσ, hlt⟩ := exists_dispSpeed_lt_one_of_ne hγ₁ hγ₂ hne
  exact lt_of_le_of_lt (dispMinSpeed_le hγ₁ hγ₂ hσ) hlt

/-- Exact characterization of when `dispMinSpeed γ₁ γ₂ < 1` for `γ₁, γ₂ ≥ 0`. -/
theorem dispMinSpeed_lt_one_iff {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    dispMinSpeed γ₁ γ₂ < 1 ↔ γ₁ ≠ γ₂ := by
  constructor
  · intro hlt heq
    subst heq
    linarith [dispMinSpeed_eq_one_of_eq hγ₁]
  · exact dispMinSpeed_lt_one_of_ne hγ₁ hγ₂

/-- Continuity of `σ ↦ dispSpeed γ₁ γ₂ σ` on `(0, ∞)`. -/
theorem continuousOn_dispSpeed (γ₁ γ₂ : ℝ) :
    ContinuousOn (dispSpeed γ₁ γ₂) (Set.Ioi 0) := by
  have hne : ∀ σ ∈ Set.Ioi (0 : ℝ), σ ≠ 0 := fun σ hσ ↦ ne_of_gt hσ
  have hf : ContinuousOn (dispAuxF γ₁ γ₂) (Set.Ioi 0) := by
    unfold dispAuxF
    exact continuousOn_id.add (continuousOn_const.div continuousOn_id hne)
  have hd : ContinuousOn (dispDisc γ₁ γ₂) (Set.Ioi 0) := by
    unfold dispDisc
    refine ((hf.pow 2).sub continuousOn_const).add ?_
    exact continuousOn_const.div (continuousOn_id.pow 2) (fun σ hσ ↦ pow_ne_zero 2 (hne σ hσ))
  unfold dispSpeed
  exact (hf.add (Real.continuous_sqrt.comp_continuousOn hd)).div_const 2

/-- `dispSpeed γ₁ γ₂ σ → +∞` as `σ → +∞` for all `γ₁, γ₂ ≥ 0`. -/
theorem tendsto_dispSpeed_atTop {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) :
    Tendsto (dispSpeed γ₁ γ₂) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max 1 (b + γ₁), fun σ hσ ↦ ?_⟩
  have hσ1 : 1 ≤ σ := le_trans (le_max_left _ _) hσ
  have hσ0 : 0 < σ := lt_of_lt_of_le zero_lt_one hσ1
  have hsq : (σ - (1 + γ₁ - γ₂) / σ) ^ 2 ≤ dispDisc γ₁ γ₂ σ := by
    rw [dispDisc_eq γ₁ γ₂ hσ0.ne']
    have hpos : 0 ≤ 4 * γ₁ * γ₂ / σ ^ 2 := by positivity
    linarith
  have hsqrt : σ - (1 + γ₁ - γ₂) / σ ≤ Real.sqrt (dispDisc γ₁ γ₂ σ) :=
    Real.le_sqrt_of_sq_le hsq
  have hfrac : (1 - γ₁ - γ₂) / σ - (1 + γ₁ - γ₂) / σ = -2 * (γ₁ / σ) := by ring
  have h1 : σ - γ₁ / σ ≤ dispSpeed γ₁ γ₂ σ := by
    rw [dispSpeed, dispAuxF]
    linarith [hfrac]
  have h2 : γ₁ / σ ≤ γ₁ := div_le_self hγ₁ hσ1
  linarith [le_max_right (1 : ℝ) (b + γ₁)]

/-- When `γ₁ > 0`, `dispSpeed γ₁ γ₂ σ → +∞` as `σ → 0⁺`. -/
theorem tendsto_dispSpeed_nhdsGT_zero {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) :
    Tendsto (dispSpeed γ₁ γ₂) (𝓝[>] 0) atTop := by
  let p : ℝ → ℝ := fun σ ↦ (σ ^ 2 + (1 - γ₁ - γ₂)) ^ 2 - 4 * (1 - γ₂) * σ ^ 2 + 4 * γ₁
  let num : ℝ → ℝ := fun σ ↦ σ ^ 2 + (1 - γ₁ - γ₂) + Real.sqrt (p σ)
  let L : ℝ := (1 - γ₁ - γ₂) + Real.sqrt ((1 - γ₁ - γ₂) ^ 2 + 4 * γ₁)
  have hL_pos : 0 < L := by
    have hsq_lt : (1 - γ₁ - γ₂) ^ 2 < (1 - γ₁ - γ₂) ^ 2 + 4 * γ₁ := by linarith
    have h1 : -(1 - γ₁ - γ₂) ≤ |1 - γ₁ - γ₂| := neg_le_abs _
    have h2 : |1 - γ₁ - γ₂| < Real.sqrt ((1 - γ₁ - γ₂) ^ 2 + 4 * γ₁) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    dsimp [L]
    linarith
  have hcont_p : Continuous p := by
    dsimp [p]
    fun_prop
  have hcont_num : Continuous num := by
    dsimp [num]
    fun_prop
  have hnum_at0 : num 0 = L := by
    simp [num, p, L]
  have ht_num : Tendsto num (𝓝[>] 0) (𝓝 L) := by
    rw [← hnum_at0]
    exact (hcont_num.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht_inv : Tendsto (fun σ : ℝ ↦ (2 * σ)⁻¹) (𝓝[>] 0) atTop := by
    have h2s : Tendsto (fun σ : ℝ ↦ 2 * σ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun σ : ℝ ↦ 2 * σ) := continuous_const.mul continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact mul_pos two_pos hσ
    exact tendsto_inv_nhdsGT_zero.comp h2s
  have ht_prod : Tendsto (fun σ : ℝ ↦ num σ * (2 * σ)⁻¹) (𝓝[>] 0) atTop :=
    ht_num.pos_mul_atTop hL_pos ht_inv
  refine ht_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  have hσ0 : 0 < σ := hσ
  have hp_eq : σ ^ 2 * dispDisc γ₁ γ₂ σ = p σ := by
    rw [dispDisc, dispAuxF]
    dsimp [p]
    field_simp
  have hsqrt_eq : σ * Real.sqrt (dispDisc γ₁ γ₂ σ) = Real.sqrt (p σ) := by
    calc
      σ * Real.sqrt (dispDisc γ₁ γ₂ σ)
        = Real.sqrt (σ ^ 2) * Real.sqrt (dispDisc γ₁ γ₂ σ) := by rw [Real.sqrt_sq hσ0.le]
      _ = Real.sqrt (σ ^ 2 * dispDisc γ₁ γ₂ σ) := (Real.sqrt_mul (sq_nonneg σ) _).symm
      _ = Real.sqrt (p σ) := by rw [hp_eq]
  have hmul_eq : 2 * σ * dispSpeed γ₁ γ₂ σ = num σ := by
    rw [dispSpeed, dispAuxF]
    dsimp [num]
    calc
      2 * σ * ((σ + (1 - γ₁ - γ₂) / σ + Real.sqrt (dispDisc γ₁ γ₂ σ)) / 2)
        = σ ^ 2 + σ * ((1 - γ₁ - γ₂) / σ) + σ * Real.sqrt (dispDisc γ₁ γ₂ σ) := by ring
      _ = σ ^ 2 + (1 - γ₁ - γ₂) + Real.sqrt (p σ) := by
        rw [mul_div_cancel₀ _ hσ0.ne', hsqrt_eq]
  have h2σ : 2 * σ ≠ 0 := mul_ne_zero two_ne_zero hσ0.ne'
  field_simp [h2σ]
  linarith [hmul_eq]

private theorem dispSpeed_gamma1_zero_aux {γ₂ σ : ℝ} (hσ : 0 < σ) :
    dispSpeed 0 γ₂ σ = max σ ((1 - γ₂) / σ) := by
  rw [dispSpeed, dispAuxF, dispDisc_eq 0 γ₂ hσ.ne']
  have hzero : 4 * 0 * γ₂ / σ ^ 2 = 0 := by ring
  rw [hzero, add_zero, Real.sqrt_sq_eq_abs]
  have heq : (1 - 0 - γ₂) / σ = (1 - γ₂) / σ := by ring
  have heq2 : (1 + 0 - γ₂) / σ = (1 - γ₂) / σ := by ring
  rw [heq, heq2]
  rcases le_total σ ((1 - γ₂) / σ) with hle | hge
  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · rw [max_eq_left hge, abs_of_nonneg (sub_nonneg.mpr hge)]
    ring

/-- Explicit formula `dispMinSpeed 0 γ₂ = √(1 - γ₂)` when `0 ≤ γ₂ ≤ 1`, attained at
`σ* = √(1 - γ₂)` when `γ₂ < 1`. -/
theorem dispMinSpeed_gamma1_zero_of_le_one {γ₂ : ℝ} (hγ₂₀ : 0 ≤ γ₂) (hγ₂₁ : γ₂ ≤ 1) :
    dispMinSpeed 0 γ₂ = Real.sqrt (1 - γ₂) := by
  have hlb : ∀ σ > 0, Real.sqrt (1 - γ₂) ≤ dispSpeed 0 γ₂ σ := by
    intro σ hσ
    rw [dispSpeed_gamma1_zero_aux hσ]
    have hmul : σ * ((1 - γ₂) / σ) = 1 - γ₂ := mul_div_cancel₀ _ hσ.ne'
    have hprod : Real.sqrt (1 - γ₂) ^ 2 ≤ max σ ((1 - γ₂) / σ) ^ 2 := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hγ₂₁), pow_two]
      calc
        1 - γ₂ = σ * ((1 - γ₂) / σ) := hmul.symm
        _ ≤ max σ ((1 - γ₂) / σ) * max σ ((1 - γ₂) / σ) :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _)
            (div_nonneg (sub_nonneg.mpr hγ₂₁) hσ.le) (le_max_of_le_left hσ.le)
    exact le_of_sq_le_sq hprod (le_max_of_le_left hσ.le)
  rcases eq_or_lt_of_le hγ₂₁ with rfl | hlt
  · refine le_antisymm ?_ ?_
    · rw [sub_self, Real.sqrt_zero]
      by_contra hgt
      rw [not_le] at hgt
      have h1 : dispMinSpeed 0 1 ≤ dispSpeed 0 1 (dispMinSpeed 0 1 / 2) :=
        dispMinSpeed_le le_rfl zero_le_one (half_pos hgt)
      rw [dispSpeed_gamma1_zero_aux (half_pos hgt)] at h1
      have h0 : (1 - (1 : ℝ)) / (dispMinSpeed 0 1 / 2) = 0 := by ring
      rw [h0, max_eq_left (half_pos hgt).le] at h1
      linarith
    · apply le_csInf (dispSpeed_image_nonempty 0 1)
      rintro _ ⟨σ, hσ, rfl⟩
      simpa using hlb σ hσ
  · have hs_pos : 0 < Real.sqrt (1 - γ₂) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hat : dispSpeed 0 γ₂ (Real.sqrt (1 - γ₂)) = Real.sqrt (1 - γ₂) := by
      rw [dispSpeed_gamma1_zero_aux hs_pos]
      have hdiv : (1 - γ₂) / Real.sqrt (1 - γ₂) = Real.sqrt (1 - γ₂) :=
        (div_eq_iff hs_pos.ne').mpr (Real.mul_self_sqrt (sub_nonneg.mpr hγ₂₁)).symm
      rw [hdiv, max_self]
    refine le_antisymm ?_ ?_
    · simpa [hat] using dispMinSpeed_le le_rfl hγ₂₀ hs_pos
    · apply le_csInf (dispSpeed_image_nonempty 0 γ₂)
      rintro _ ⟨σ, hσ, rfl⟩
      exact hlb σ hσ

private theorem exists_dispSpeed_minimizer_of_pos {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂) :
    ∃ σ_star ∈ Set.Ioi 0, dispSpeed γ₁ γ₂ σ_star = dispMinSpeed γ₁ γ₂ ∧
      ∀ σ ∈ Set.Ioi 0, dispSpeed γ₁ γ₂ σ_star ≤ dispSpeed γ₁ γ₂ σ := by
  have ht0 : Tendsto (dispSpeed γ₁ γ₂) (𝓝[>] 0) atTop :=
    tendsto_dispSpeed_nhdsGT_zero hγ₁
  have htInf := tendsto_dispSpeed_atTop hγ₁.le hγ₂
  have hev0 : ∀ᶠ σ in 𝓝[>] 0, 2 ≤ dispSpeed γ₁ γ₂ σ := tendsto_atTop.mp ht0 2
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev0
  obtain ⟨δ, hδ, hmem0⟩ := hev0
  have hevInf : ∀ᶠ σ in atTop, 2 ≤ dispSpeed γ₁ γ₂ σ := tendsto_atTop.mp htInf 2
  rw [eventually_atTop] at hevInf
  obtain ⟨b₀, hb₀⟩ := hevInf
  set a := min (1 / 2) (δ / 2)
  set b := max 2 b₀
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hδ)
  have ha_lt_one : a < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ha_lt_δ : a < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hb_gt_one : 1 < b := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun σ hσ ↦ lt_of_lt_of_le ha_pos hσ.1
  have h1_mem : (1 : ℝ) ∈ Set.Icc a b := ⟨ha_lt_one.le, hb_gt_one.le⟩
  obtain ⟨σ_star, hσ_mem, hσ_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, h1_mem⟩ ((continuousOn_dispSpeed γ₁ γ₂).mono hsub)
  have hσ_le_one : dispSpeed γ₁ γ₂ σ_star ≤ 1 := by
    simpa [dispSpeed_at_one hγ₁.le hγ₂] using hσ_min h1_mem
  have hmin_all : ∀ σ ∈ Set.Ioi 0, dispSpeed γ₁ γ₂ σ_star ≤ dispSpeed γ₁ γ₂ σ := by
    intro σ hσ
    by_cases hlt_a : σ < a
    · have hdist : dist σ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hσ]
        exact lt_trans hlt_a ha_lt_δ
      have h2 : 2 ≤ dispSpeed γ₁ γ₂ σ := hmem0 hdist hσ
      linarith
    · by_cases hgt_b : b < σ
      · have h2 : 2 ≤ dispSpeed γ₁ γ₂ σ := hb₀ σ (le_trans (le_max_right _ _) hgt_b.le)
        linarith
      · exact hσ_min ⟨not_lt.mp hlt_a, not_lt.mp hgt_b⟩
  have hσ_pos : σ_star ∈ Set.Ioi 0 := hsub hσ_mem
  have heq_min : dispSpeed γ₁ γ₂ σ_star = dispMinSpeed γ₁ γ₂ := by
    refine le_antisymm ?_ (dispMinSpeed_le hγ₁.le hγ₂ hσ_pos)
    apply le_csInf (dispSpeed_image_nonempty γ₁ γ₂)
    rintro _ ⟨σ, hσ, rfl⟩
    exact hmin_all σ hσ
  exact ⟨σ_star, hσ_pos, heq_min, hmin_all⟩

/-- Existence of a global minimizer `σ* > 0` of `dispSpeed γ₁ γ₂` whenever `γ₁ > 0` or
`γ₂ < 1` (covering all parameter pairs except the degenerate boundary `γ₁ = 0, γ₂ ≥ 1` where
the infimum `0` is approached as `σ → 0⁺`). -/
theorem exists_dispSpeed_minimizer {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hcase : 0 < γ₁ ∨ γ₂ < 1) :
    ∃ σ_star ∈ Set.Ioi 0, dispSpeed γ₁ γ₂ σ_star = dispMinSpeed γ₁ γ₂ ∧
      ∀ σ ∈ Set.Ioi 0, dispSpeed γ₁ γ₂ σ_star ≤ dispSpeed γ₁ γ₂ σ := by
  rcases hcase with hγ₁_pos | hγ₂_lt
  · exact exists_dispSpeed_minimizer_of_pos hγ₁_pos hγ₂
  · by_cases hγ₁_zero : γ₁ = 0
    · subst hγ₁_zero
      have hs_pos : 0 < Real.sqrt (1 - γ₂) := Real.sqrt_pos.mpr (sub_pos.mpr hγ₂_lt)
      have hmin_eq : dispMinSpeed 0 γ₂ = Real.sqrt (1 - γ₂) :=
        dispMinSpeed_gamma1_zero_of_le_one hγ₂ hγ₂_lt.le
      have hat : dispSpeed 0 γ₂ (Real.sqrt (1 - γ₂)) = Real.sqrt (1 - γ₂) := by
        rw [dispSpeed_gamma1_zero_aux hs_pos]
        have hdiv : (1 - γ₂) / Real.sqrt (1 - γ₂) = Real.sqrt (1 - γ₂) :=
          (div_eq_iff hs_pos.ne').mpr (Real.mul_self_sqrt (sub_nonneg.mpr hγ₂_lt.le)).symm
        rw [hdiv, max_self]
      refine ⟨Real.sqrt (1 - γ₂), hs_pos, by rw [hat, hmin_eq], ?_⟩
      intro σ hσ
      rw [hat, ← hmin_eq]
      exact dispMinSpeed_le le_rfl hγ₂ hσ
    · exact exists_dispSpeed_minimizer_of_pos (lt_of_le_of_ne hγ₁ (Ne.symm hγ₁_zero)) hγ₂

/-- When `γ₁ = γ₂ ≥ 0`, `σ* = 1` is the unique minimizer of `dispSpeed γ γ` on `(0, ∞)`. -/
theorem eq_one_of_isMin_dispSpeed_eq {γ σ_star : ℝ} (hγ : 0 ≤ γ) (hσ : 0 < σ_star)
    (hmin : ∀ σ ∈ Set.Ioi 0, dispSpeed γ γ σ_star ≤ dispSpeed γ γ σ) : σ_star = 1 := by
  by_contra hne
  have hgt : 1 < dispSpeed γ γ σ_star := one_lt_dispSpeed_of_eq_ne hγ hσ hne
  have hle : dispSpeed γ γ σ_star ≤ 1 := by
    simpa [dispSpeed_at_one hγ hγ] using hmin 1 zero_lt_one
  linarith

/-- When `γ₁ > γ₂ ≥ 0`, every minimizer `σ* > 0` of `dispSpeed γ₁ γ₂` satisfies `σ* > 1`. -/
theorem one_lt_of_isMin_dispSpeed_gt {γ₁ γ₂ σ_star : ℝ} (hγ₂ : 0 ≤ γ₂) (hgt : γ₂ < γ₁)
    (hσ : 0 < σ_star) (hmin : ∀ σ ∈ Set.Ioi 0, dispSpeed γ₁ γ₂ σ_star ≤ dispSpeed γ₁ γ₂ σ) :
    1 < σ_star := by
  obtain ⟨σ₁, hσ₁, hlt1⟩ := exists_dispSpeed_lt_one_of_gt hγ₂ hgt
  have hlt_star : dispSpeed γ₁ γ₂ σ_star < 1 :=
    lt_of_le_of_lt (hmin σ₁ (lt_trans zero_lt_one hσ₁)) hlt1
  by_contra hle
  rw [not_lt] at hle
  have hge1 : 1 ≤ dispSpeed γ₁ γ₂ σ_star := one_le_dispSpeed_of_gt_of_le_one hγ₂ hgt hσ hle
  linarith

/-- When `0 ≤ γ₁ < γ₂`, every minimizer `σ* > 0` of `dispSpeed γ₁ γ₂` satisfies `σ* < 1`. -/
theorem lt_one_of_isMin_dispSpeed_lt {γ₁ γ₂ σ_star : ℝ} (hγ₁ : 0 ≤ γ₁) (hlt : γ₁ < γ₂)
    (hmin : ∀ σ ∈ Set.Ioi 0, dispSpeed γ₁ γ₂ σ_star ≤ dispSpeed γ₁ γ₂ σ) :
    σ_star < 1 := by
  obtain ⟨σ₁, hσ₁, hlt1⟩ := exists_dispSpeed_lt_one_of_lt hγ₁ hlt
  have hlt_star : dispSpeed γ₁ γ₂ σ_star < 1 :=
    lt_of_le_of_lt (hmin σ₁ hσ₁.1) hlt1
  by_contra hge
  rw [not_lt] at hge
  have hge1 : 1 ≤ dispSpeed γ₁ γ₂ σ_star := one_le_dispSpeed_of_lt_of_one_le hγ₁ hlt hge
  linarith

/-- When `γ₁ > γ₂ ≥ 0`, there exists a minimizer `σ* > 1` attaining `dispMinSpeed γ₁ γ₂ < 1`. -/
theorem exists_dispSpeed_minimizer_gt_one_of_gt {γ₁ γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (hgt : γ₂ < γ₁) :
    ∃ σ_star > 1, dispSpeed γ₁ γ₂ σ_star = dispMinSpeed γ₁ γ₂ ∧
      dispMinSpeed γ₁ γ₂ < 1 := by
  have hγ₁ : 0 ≤ γ₁ := le_trans hγ₂ hgt.le
  have hγ₁_pos : 0 < γ₁ := lt_of_le_of_lt hγ₂ hgt
  obtain ⟨σ_star, hσ_pos, heq, hmin⟩ := exists_dispSpeed_minimizer hγ₁ hγ₂ (Or.inl hγ₁_pos)
  exact ⟨σ_star, one_lt_of_isMin_dispSpeed_gt hγ₂ hgt hσ_pos hmin, heq,
    dispMinSpeed_lt_one_of_ne hγ₁ hγ₂ hgt.ne'⟩

/-- When `0 ≤ γ₁ < γ₂` and `γ₁ > 0 ∨ γ₂ < 1`, there exists a minimizer `σ* ∈ (0, 1)` attaining
`dispMinSpeed γ₁ γ₂ < 1`. -/
theorem exists_dispSpeed_minimizer_lt_one_of_lt {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hlt : γ₁ < γ₂)
    (hcase : 0 < γ₁ ∨ γ₂ < 1) :
    ∃ σ_star ∈ Set.Ioo 0 1, dispSpeed γ₁ γ₂ σ_star = dispMinSpeed γ₁ γ₂ ∧
      dispMinSpeed γ₁ γ₂ < 1 := by
  have hγ₂ : 0 ≤ γ₂ := le_trans hγ₁ hlt.le
  obtain ⟨σ_star, hσ_pos, heq, hmin⟩ := exists_dispSpeed_minimizer hγ₁ hγ₂ hcase
  exact ⟨σ_star, ⟨hσ_pos, lt_one_of_isMin_dispSpeed_lt hγ₁ hlt hmin⟩, heq,
    dispMinSpeed_lt_one_of_ne hγ₁ hγ₂ hlt.ne⟩

end MinSpeedAndMinimizer

section ExplicitCases

/-- Explicit dispersion relation when `γ₂ = 0` (`0 ≤ γ₁`, `σ > 0`). -/
theorem dispSpeed_gamma2_zero {γ₁ σ : ℝ} (hσ : 0 < σ) :
    dispSpeed γ₁ 0 σ = (σ + (1 - γ₁) / σ + |σ ^ 2 - 1 - γ₁| / σ) / 2 := by
  rw [dispSpeed, dispAuxF, dispDisc_eq γ₁ 0 hσ.ne']
  have hzero : 4 * γ₁ * 0 / σ ^ 2 = 0 := by ring
  have hsq : (σ - (1 + γ₁ - 0) / σ) ^ 2 = ((σ ^ 2 - 1 - γ₁) / σ) ^ 2 := by
    field_simp
    ring
  rw [hzero, add_zero, hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hσ]
  ring_nf

/-- On `(0, √(1 + γ₁)]`, `dispSpeed γ₁ 0 σ = 1 / σ`. -/
theorem dispSpeed_gamma2_zero_of_le {γ₁ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hσ : 0 < σ)
    (hle : σ ≤ Real.sqrt (1 + γ₁)) : dispSpeed γ₁ 0 σ = 1 / σ := by
  rw [dispSpeed_gamma2_zero hσ]
  have hsq : σ ^ 2 ≤ 1 + γ₁ := by
    have := mul_self_le_mul_self hσ.le hle
    rwa [← pow_two, Real.mul_self_sqrt (by linarith)] at this
  rw [abs_of_nonpos (by linarith)]
  field_simp
  ring

/-- On `[√(1 + γ₁), ∞)`, `dispSpeed γ₁ 0 σ = σ - γ₁ / σ`. -/
theorem dispSpeed_gamma2_zero_of_ge {γ₁ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hge : Real.sqrt (1 + γ₁) ≤ σ) :
    dispSpeed γ₁ 0 σ = σ - γ₁ / σ := by
  have hs_pos : 0 < Real.sqrt (1 + γ₁) := Real.sqrt_pos.mpr (by linarith)
  have hσ : 0 < σ := lt_of_lt_of_le hs_pos hge
  rw [dispSpeed_gamma2_zero hσ]
  have hsq : 1 + γ₁ ≤ σ ^ 2 := by
    have := pow_le_pow_left₀ hs_pos.le hge 2
    rwa [Real.sq_sqrt (by linarith)] at this
  rw [abs_of_nonneg (by linarith)]
  field_simp
  ring

/-- When `γ₂ = 0` (`γ₁ ≥ 0`), `σ ↦ dispSpeed γ₁ 0 σ` is strictly decreasing on
`(0, √(1 + γ₁)]`. -/
theorem strictAntiOn_dispSpeed_gamma2_zero {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) :
    StrictAntiOn (dispSpeed γ₁ 0) (Set.Ioc 0 (Real.sqrt (1 + γ₁))) := by
  intro σ₁ h₁ σ₂ h₂ hlt
  rw [dispSpeed_gamma2_zero_of_le hγ₁ h₁.1 h₁.2, dispSpeed_gamma2_zero_of_le hγ₁ h₂.1 h₂.2]
  exact one_div_lt_one_div_of_lt h₁.1 hlt

/-- When `γ₂ = 0` (`γ₁ ≥ 0`), `σ ↦ dispSpeed γ₁ 0 σ` is strictly increasing on
`[√(1 + γ₁), ∞)`. -/
theorem strictMonoOn_dispSpeed_gamma2_zero {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) :
    StrictMonoOn (dispSpeed γ₁ 0) (Set.Ici (Real.sqrt (1 + γ₁))) := by
  intro σ₁ h₁ σ₂ h₂ hlt
  have hs_pos : 0 < Real.sqrt (1 + γ₁) := Real.sqrt_pos.mpr (by linarith)
  have hσ₁ : 0 < σ₁ := lt_of_lt_of_le hs_pos h₁
  rw [dispSpeed_gamma2_zero_of_ge hγ₁ h₁, dispSpeed_gamma2_zero_of_ge hγ₁ h₂]
  have hdiv : γ₁ / σ₂ ≤ γ₁ / σ₁ := by
    rcases eq_or_lt_of_le hγ₁ with rfl | hpos
    · simp
    · exact (div_lt_div_of_pos_left hpos hσ₁ hlt).le
  linarith

/-- Value of `dispSpeed γ₁ 0` at `σ* = √(1 + γ₁)`. -/
theorem dispSpeed_gamma2_zero_at_sqrt {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) :
    dispSpeed γ₁ 0 (Real.sqrt (1 + γ₁)) = 1 / Real.sqrt (1 + γ₁) :=
  dispSpeed_gamma2_zero_of_le hγ₁ (Real.sqrt_pos.mpr (by linarith)) le_rfl

/-- Minimum wave speed `c_min = 1 / √(1 + γ₁)` when `γ₂ = 0` and `γ₁ ≥ 0`. -/
theorem dispMinSpeed_gamma2_zero {γ₁ : ℝ} (hγ₁ : 0 ≤ γ₁) :
    dispMinSpeed γ₁ 0 = 1 / Real.sqrt (1 + γ₁) := by
  set s := Real.sqrt (1 + γ₁)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hat : dispSpeed γ₁ 0 s = 1 / s := dispSpeed_gamma2_zero_at_sqrt hγ₁
  refine le_antisymm ?_ ?_
  · simpa [hat] using dispMinSpeed_le hγ₁ le_rfl hs_pos
  · apply le_csInf (dispSpeed_image_nonempty γ₁ 0)
    rintro _ ⟨σ, hσ, rfl⟩
    rw [← hat]
    rcases le_total σ s with hle | hge
    · rcases lt_or_eq_of_le hle with hlt | rfl
      · exact (strictAntiOn_dispSpeed_gamma2_zero hγ₁ ⟨hσ, hle⟩ ⟨hs_pos, le_rfl⟩ hlt).le
      · exact le_rfl
    · rcases lt_or_eq_of_le hge with hlt | rfl
      · exact (strictMonoOn_dispSpeed_gamma2_zero hγ₁ le_rfl hge hlt).le
      · exact le_rfl

/-- Explicit dispersion relation `dispSpeed 0 γ₂ σ = max σ ((1 - γ₂) / σ)` when `γ₁ = 0`. -/
theorem dispSpeed_gamma1_zero {γ₂ σ : ℝ} (hσ : 0 < σ) :
    dispSpeed 0 γ₂ σ = max σ ((1 - γ₂) / σ) :=
  dispSpeed_gamma1_zero_aux hσ

/-- When `γ₁ = 0` and `γ₂ ≥ 1`, `dispSpeed 0 γ₂ σ = σ` for all `σ > 0`. -/
theorem dispSpeed_gamma1_zero_of_ge_one {γ₂ σ : ℝ} (hγ₂ : 1 ≤ γ₂) (hσ : 0 < σ) :
    dispSpeed 0 γ₂ σ = σ := by
  rw [dispSpeed_gamma1_zero hσ, max_eq_left]
  have h1 : (1 - γ₂) / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hσ.le
  linarith

/-- When `γ₁ = 0` and `γ₂ ≥ 1`, the minimum wave speed is `0`. -/
theorem dispMinSpeed_gamma1_zero_of_ge_one {γ₂ : ℝ} (hγ₂ : 1 ≤ γ₂) :
    dispMinSpeed 0 γ₂ = 0 := by
  have hγ₂₀ : 0 ≤ γ₂ := le_trans zero_le_one hγ₂
  refine le_antisymm ?_ (dispMinSpeed_nonneg le_rfl hγ₂₀)
  by_contra hgt
  rw [not_le] at hgt
  have h1 := dispMinSpeed_le le_rfl hγ₂₀ (half_pos hgt)
  rw [dispSpeed_gamma1_zero_of_ge_one hγ₂ (half_pos hgt)] at h1
  linarith

/-- On `(0, √(1 - γ₂)]` when `0 ≤ γ₂ ≤ 1`, `dispSpeed 0 γ₂ σ = (1 - γ₂) / σ`. -/
theorem dispSpeed_gamma1_zero_of_le {γ₂ σ : ℝ} (hγ₂ : γ₂ ≤ 1) (hσ : 0 < σ)
    (hle : σ ≤ Real.sqrt (1 - γ₂)) : dispSpeed 0 γ₂ σ = (1 - γ₂) / σ := by
  rw [dispSpeed_gamma1_zero hσ, max_eq_right]
  have hsq : σ ^ 2 ≤ 1 - γ₂ := by
    have := mul_self_le_mul_self hσ.le hle
    rwa [← pow_two, Real.mul_self_sqrt (sub_nonneg.mpr hγ₂)] at this
  exact (le_div_iff₀ hσ).mpr (by linarith [sq σ])

/-- On `[√(1 - γ₂), ∞)` when `γ₂ ≤ 1`, `dispSpeed 0 γ₂ σ = σ`. -/
theorem dispSpeed_gamma1_zero_of_ge {γ₂ σ : ℝ} (hγ₂ : γ₂ ≤ 1) (hσ : 0 < σ)
    (hge : Real.sqrt (1 - γ₂) ≤ σ) : dispSpeed 0 γ₂ σ = σ := by
  rw [dispSpeed_gamma1_zero hσ, max_eq_left]
  have hsq : 1 - γ₂ ≤ σ ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    rwa [Real.sq_sqrt (sub_nonneg.mpr hγ₂)] at this
  exact (div_le_iff₀ hσ).mpr (by linarith [sq σ])

end ExplicitCases

section FastSwitchingLimit

/-- Single-population linear dispersion profile `θ * σ + (1 - θ) / σ` obtained in the fast
phenotypic switching limit `γᵢ / ε` as `ε → 0⁺`, with `θ = γ₂ / (γ₁ + γ₂)`. -/
noncomputable def fastLimitSpeed (θ σ : ℝ) : ℝ := θ * σ + (1 - θ) / σ

/-- Definitional unfolding of `fastLimitSpeed`. -/
theorem fastLimitSpeed_def (θ σ : ℝ) :
    fastLimitSpeed θ σ = θ * σ + (1 - θ) / σ :=
  rfl

/-- Fast-switching limit of the dispersion relation: for `γ₁, γ₂ ≥ 0` with `γ₁ + γ₂ > 0` and
`σ > 0`, `dispSpeed (γ₁ / ε) (γ₂ / ε) σ → (γ₂ * σ + γ₁ / σ) / (γ₁ + γ₂)` as `ε → 0⁺`. -/
theorem tendsto_dispSpeed_fast_limit {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hsum : 0 < γ₁ + γ₂) (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ ↦ dispSpeed (γ₁ / ε) (γ₂ / ε) σ) (𝓝[>] 0)
      (𝓝 ((γ₂ * σ + γ₁ / σ) / (γ₁ + γ₂))) := by
  let p : ℝ → ℝ := fun ε ↦ (γ₂ - γ₁) + ε * (σ ^ 2 - 1)
  let R : ℝ → ℝ := fun ε ↦ Real.sqrt (p ε ^ 2 + 4 * γ₁ * γ₂)
  let g : ℝ → ℝ := fun ε ↦
    ((σ + 1 / σ) + (2 * (γ₂ - γ₁) * (σ ^ 2 - 1) + ε * (σ ^ 2 - 1) ^ 2) /
      (σ * (R ε + (γ₁ + γ₂)))) / 2
  have hR0 : R 0 = γ₁ + γ₂ := by
    dsimp [R, p]
    have hid : (γ₂ - γ₁ + 0 * (σ ^ 2 - 1)) ^ 2 + 4 * γ₁ * γ₂ = (γ₁ + γ₂) ^ 2 := by ring
    rw [hid, Real.sqrt_sq hsum.le]
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]
    have hp_cont : ContinuousAt p 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    have hR_cont : ContinuousAt R 0 := by
      dsimp [R]
      exact Real.continuous_sqrt.continuousAt.comp ((hp_cont.pow 2).add continuousAt_const)
    have hden_ne : σ * (R 0 + (γ₁ + γ₂)) ≠ 0 := by
      rw [hR0]
      exact mul_ne_zero hσ.ne' (by linarith)
    exact ((continuousAt_const.add (((continuousAt_const.add
      (continuousAt_id.mul continuousAt_const)).div
        (continuousAt_const.mul (hR_cont.add continuousAt_const)) hden_ne))).div_const 2)
  have hg0 : g 0 = (γ₂ * σ + γ₁ / σ) / (γ₁ + γ₂) := by
    dsimp [g]
    rw [hR0]
    field_simp
    ring
  have ht_g : Tendsto g (𝓝[>] 0) (𝓝 ((γ₂ * σ + γ₁ / σ) / (γ₁ + γ₂))) := by
    rw [← hg0]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine ht_g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  have hσε : 0 < σ * ε := mul_pos hσ hε0
  have hdisc_mul : (σ * ε) ^ 2 * dispDisc (γ₁ / ε) (γ₂ / ε) σ = p ε ^ 2 + 4 * γ₁ * γ₂ := by
    rw [dispDisc_eq (γ₁ / ε) (γ₂ / ε) hσ.ne']
    dsimp [p]
    field_simp
    ring
  have hsqrt_mul : σ * ε * Real.sqrt (dispDisc (γ₁ / ε) (γ₂ / ε) σ) = R ε := by
    dsimp [R]
    calc
      σ * ε * Real.sqrt (dispDisc (γ₁ / ε) (γ₂ / ε) σ)
        = Real.sqrt ((σ * ε) ^ 2) * Real.sqrt (dispDisc (γ₁ / ε) (γ₂ / ε) σ) := by
          rw [Real.sqrt_sq hσε.le]
      _ = Real.sqrt ((σ * ε) ^ 2 * dispDisc (γ₁ / ε) (γ₂ / ε) σ) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (p ε ^ 2 + 4 * γ₁ * γ₂) := by rw [hdisc_mul]
  have hR_nonneg : 0 ≤ R ε := Real.sqrt_nonneg _
  have hR_sq : R ε ^ 2 = p ε ^ 2 + 4 * γ₁ * γ₂ := by
    dsimp [R]
    exact Real.sq_sqrt (by positivity)
  have hconj :
      (R ε - (γ₁ + γ₂)) * (R ε + (γ₁ + γ₂)) =
        ε * (2 * (γ₂ - γ₁) * (σ ^ 2 - 1) + ε * (σ ^ 2 - 1) ^ 2) := by
    calc
      (R ε - (γ₁ + γ₂)) * (R ε + (γ₁ + γ₂)) = R ε ^ 2 - (γ₁ + γ₂) ^ 2 := by ring
      _ = p ε ^ 2 + 4 * γ₁ * γ₂ - (γ₁ + γ₂) ^ 2 := by rw [hR_sq]
      _ = ε * (2 * (γ₂ - γ₁) * (σ ^ 2 - 1) + ε * (σ ^ 2 - 1) ^ 2) := by
        dsimp [p]; ring
  have hden_pos : 0 < R ε + (γ₁ + γ₂) := add_pos_of_nonneg_of_pos hR_nonneg hsum
  have hsub_eq :
      (R ε - (γ₁ + γ₂)) / (σ * ε) =
        (2 * (γ₂ - γ₁) * (σ ^ 2 - 1) + ε * (σ ^ 2 - 1) ^ 2) / (σ * (R ε + (γ₁ + γ₂))) := by
    rw [div_eq_div_iff hσε.ne' (mul_ne_zero hσ.ne' hden_pos.ne')]
    calc
      (R ε - (γ₁ + γ₂)) * (σ * (R ε + (γ₁ + γ₂)))
        = σ * ((R ε - (γ₁ + γ₂)) * (R ε + (γ₁ + γ₂))) := by ring
      _ = σ * (ε * (2 * (γ₂ - γ₁) * (σ ^ 2 - 1) + ε * (σ ^ 2 - 1) ^ 2)) := by rw [hconj]
      _ = (2 * (γ₂ - γ₁) * (σ ^ 2 - 1) + ε * (σ ^ 2 - 1) ^ 2) * (σ * ε) := by ring
  have hf_eq : dispAuxF (γ₁ / ε) (γ₂ / ε) σ = σ + 1 / σ - (γ₁ + γ₂) / (σ * ε) := by
    rw [dispAuxF]
    field_simp
    ring
  have hsqrt_div : Real.sqrt (dispDisc (γ₁ / ε) (γ₂ / ε) σ) = R ε / (σ * ε) :=
    (eq_div_iff hσε.ne').mpr (by linarith [hsqrt_mul])
  dsimp [g]
  rw [← hsub_eq, dispSpeed, hf_eq, hsqrt_div]
  ring

/-- Fast-switching limit expressed in terms of `fastLimitSpeed θ σ` with `θ = γ₂ / (γ₁ + γ₂)`. -/
theorem tendsto_dispSpeed_fast_limit_theta {γ₁ γ₂ σ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hsum : 0 < γ₁ + γ₂) (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ ↦ dispSpeed (γ₁ / ε) (γ₂ / ε) σ) (𝓝[>] 0)
      (𝓝 (fastLimitSpeed (γ₂ / (γ₁ + γ₂)) σ)) := by
  have heq : fastLimitSpeed (γ₂ / (γ₁ + γ₂)) σ = (γ₂ * σ + γ₁ / σ) / (γ₁ + γ₂) := by
    rw [fastLimitSpeed]
    field_simp [hsum.ne']
    ring
  rw [heq]
  exact tendsto_dispSpeed_fast_limit hγ₁ hγ₂ hsum hσ

/-- AM–GM lower bound `2 √(θ (1 - θ)) ≤ θ σ + (1 - θ) / σ` for `θ ∈ [0, 1]` and `σ > 0`. -/
theorem fastLimitSpeed_ge_fkpp {θ σ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hσ : 0 < σ) :
    2 * Real.sqrt (θ * (1 - θ)) ≤ fastLimitSpeed θ σ := by
  rw [fastLimitSpeed]
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  have hsq : 0 ≤ (Real.sqrt (θ * σ) - Real.sqrt ((1 - θ) / σ)) ^ 2 := sq_nonneg _
  have hprod : Real.sqrt (θ * σ) * Real.sqrt ((1 - θ) / σ) = Real.sqrt (θ * (1 - θ)) := by
    rw [← Real.sqrt_mul (mul_nonneg hθ0 hσ.le)]
    have heq : θ * σ * ((1 - θ) / σ) = θ * (1 - θ) := by
      field_simp [hσ.ne']
    rw [heq]
  have hexp :
      (Real.sqrt (θ * σ) - Real.sqrt ((1 - θ) / σ)) ^ 2 =
        θ * σ + (1 - θ) / σ - 2 * Real.sqrt (θ * (1 - θ)) := by
    calc
      (Real.sqrt (θ * σ) - Real.sqrt ((1 - θ) / σ)) ^ 2
        = Real.sqrt (θ * σ) ^ 2 - 2 * (Real.sqrt (θ * σ) * Real.sqrt ((1 - θ) / σ)) +
            Real.sqrt ((1 - θ) / σ) ^ 2 := by ring
      _ = θ * σ - 2 * Real.sqrt (θ * (1 - θ)) + (1 - θ) / σ := by
        rw [Real.sq_sqrt (mul_nonneg hθ0 hσ.le), Real.sq_sqrt (div_nonneg h1θ hσ.le), hprod]
      _ = θ * σ + (1 - θ) / σ - 2 * Real.sqrt (θ * (1 - θ)) := by ring
  linarith

/-- Attainment of the Fisher–KPP minimum speed `2 √(θ (1 - θ))` at `σ = √((1 - θ) / θ)` for
`θ ∈ (0, 1)`. -/
theorem fastLimitSpeed_at_opt {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    fastLimitSpeed θ (Real.sqrt ((1 - θ) / θ)) = 2 * Real.sqrt (θ * (1 - θ)) := by
  set σ := Real.sqrt ((1 - θ) / θ)
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos h1θ hθ0)
  have hσ_sq : σ ^ 2 = (1 - θ) / θ := Real.sq_sqrt (div_pos h1θ hθ0).le
  rw [fastLimitSpeed]
  have h1 : θ * σ = Real.sqrt (θ * (1 - θ)) := by
    have heq : θ ^ 2 * ((1 - θ) / θ) = θ * (1 - θ) := by field_simp [hθ0.ne']
    calc
      θ * σ = Real.sqrt (θ ^ 2) * Real.sqrt ((1 - θ) / θ) := by rw [Real.sqrt_sq hθ0.le]
      _ = Real.sqrt (θ ^ 2 * ((1 - θ) / θ)) := (Real.sqrt_mul (sq_nonneg θ) _).symm
      _ = Real.sqrt (θ * (1 - θ)) := by rw [heq]
  have h2 : (1 - θ) / σ = θ * σ := by
    rw [div_eq_iff hσ_pos.ne']
    calc
      1 - θ = θ * ((1 - θ) / θ) := by field_simp [hθ0.ne']
      _ = θ * σ ^ 2 := by rw [hσ_sq]
      _ = θ * σ * σ := by ring
  rw [h2, h1]
  ring

/-- Minimum of the fast-switching dispersion profile over `σ > 0` equals the Fisher–KPP
minimum wave speed `2 √(θ (1 - θ))`. -/
theorem sInf_fastLimitSpeed {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    sInf (fastLimitSpeed θ '' Set.Ioi 0) = 2 * Real.sqrt (θ * (1 - θ)) := by
  have hσ_pos : 0 < Real.sqrt ((1 - θ) / θ) :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hθ1) hθ0)
  have hne : (fastLimitSpeed θ '' Set.Ioi 0).Nonempty :=
    ⟨fastLimitSpeed θ 1, 1, zero_lt_one, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [← fastLimitSpeed_at_opt hθ0 hθ1]
    have hbdd : BddBelow (fastLimitSpeed θ '' Set.Ioi 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨σ, hσ, rfl⟩
      exact le_trans (by positivity) (fastLimitSpeed_ge_fkpp hθ0.le hθ1.le hσ)
    exact csInf_le hbdd ⟨_, hσ_pos, rfl⟩
  · apply le_csInf hne
    rintro _ ⟨σ, hσ, rfl⟩
    exact fastLimitSpeed_ge_fkpp hθ0.le hθ1.le hσ

/-- The Fisher–KPP threshold `2 √(θ (1 - θ))` never exceeds `1` on `[0, 1]`. -/
theorem fkppMinSpeed_le_one {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    2 * Real.sqrt (θ * (1 - θ)) ≤ 1 := by
  simpa [fastLimitSpeed] using fastLimitSpeed_ge_fkpp hθ0 hθ1 zero_lt_one

/-- For `γ₁, γ₂ > 0` and `ε > 0`, evaluating `dispSpeed (γ₁ / ε) (γ₂ / ε)` at the fast-limit
optimal decay rate `σ* = √(γ₁ / γ₂)` yields an upper bound on `dispMinSpeed (γ₁ / ε) (γ₂ / ε)`
that converges to `2 √(θ (1 - θ))` as `ε → 0⁺`, where `θ = γ₂ / (γ₁ + γ₂)`. -/
theorem dispMinSpeed_fast_limit_bound {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) :
    (∀ {ε : ℝ}, 0 < ε →
      dispMinSpeed (γ₁ / ε) (γ₂ / ε) ≤
        dispSpeed (γ₁ / ε) (γ₂ / ε) (Real.sqrt (γ₁ / γ₂))) ∧
      Tendsto (fun ε : ℝ ↦ dispSpeed (γ₁ / ε) (γ₂ / ε) (Real.sqrt (γ₁ / γ₂))) (𝓝[>] 0)
        (𝓝 (2 * Real.sqrt ((γ₂ / (γ₁ + γ₂)) * (1 - γ₂ / (γ₁ + γ₂))))) := by
  have hσ_pos : 0 < Real.sqrt (γ₁ / γ₂) := Real.sqrt_pos.mpr (div_pos hγ₁ hγ₂)
  refine ⟨?_, ?_⟩
  · intro ε hε
    exact dispMinSpeed_le (div_pos hγ₁ hε).le (div_pos hγ₂ hε).le hσ_pos
  · have hsum : 0 < γ₁ + γ₂ := add_pos hγ₁ hγ₂
    have hθ0 : 0 < γ₂ / (γ₁ + γ₂) := div_pos hγ₂ hsum
    have hθ1 : γ₂ / (γ₁ + γ₂) < 1 := (div_lt_one hsum).mpr (by linarith)
    have hratio : (1 - γ₂ / (γ₁ + γ₂)) / (γ₂ / (γ₁ + γ₂)) = γ₁ / γ₂ := by
      field_simp [hsum.ne', hγ₂.ne']
      ring
    have hlim := tendsto_dispSpeed_fast_limit_theta hγ₁.le hγ₂.le hsum hσ_pos
    have hopt := fastLimitSpeed_at_opt hθ0 hθ1
    rw [hratio] at hopt
    simpa [hopt] using hlim

end FastSwitchingLimit

section SourceErrataCounterexamples

/-- Counterexample showing why `exists_dispSpeed_minimizer` and
`exists_dispSpeed_minimizer_lt_one_of_lt` require `0 < γ₁ ∨ γ₂ < 1`: for `γ₁ = 0` and `γ₂ ≥ 1`,
`0 ≤ γ₁ < γ₂` and `dispMinSpeed 0 γ₂ = 0 < 1`, yet `dispSpeed 0 γ₂ σ = σ > 0` for every
`σ > 0`, so no positive minimizer `σ*` attains `dispMinSpeed 0 γ₂`. -/
theorem not_attained_gamma1_zero {γ₂ : ℝ} (hγ₂ : 1 ≤ γ₂) :
    (0 : ℝ) < γ₂ ∧ dispMinSpeed 0 γ₂ = 0 ∧ dispMinSpeed 0 γ₂ < 1 ∧
      ∀ σ > 0, dispMinSpeed 0 γ₂ < dispSpeed 0 γ₂ σ := by
  have hmin := dispMinSpeed_gamma1_zero_of_ge_one hγ₂
  refine ⟨lt_of_lt_of_le zero_lt_one hγ₂, hmin, by linarith, fun σ hσ ↦ ?_⟩
  rw [hmin, dispSpeed_gamma1_zero_of_ge_one hγ₂ hσ]
  exact hσ

/-- Counterexample showing that at finite switching rates `(γ₁, γ₂) = (1 / 2, 1)` (`θ = 2 / 3`),
`dispMinSpeed (1 / 2) 1` strictly exceeds the matched Eq. (5) Fisher–KPP minimal speed
`2 √(θ (1 - θ)) = 2 √2 / 3 < 19 / 20 ≤ dispMinSpeed (1 / 2) 1`. -/
theorem fkppMinSpeed_lt_dispMinSpeed_half_one :
    let θ : ℝ := (1 : ℝ) / ((1 / 2 : ℝ) + 1)
    2 * Real.sqrt (θ * (1 - θ)) < 19 / 20 ∧ 19 / 20 ≤ dispMinSpeed (1 / 2) 1 ∧
      2 * Real.sqrt (θ * (1 - θ)) < dispMinSpeed (1 / 2) 1 := by
  intro θ
  have hθ : θ = 2 / 3 := by
    dsimp only [θ]
    norm_num
  have hfkpp_sq : (2 * Real.sqrt (θ * (1 - θ))) ^ 2 < (19 / 20 : ℝ) ^ 2 := by
    rw [hθ, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hfkpp_lt : 2 * Real.sqrt (θ * (1 - θ)) < 19 / 20 := by
    nlinarith [Real.sqrt_nonneg (θ * (1 - θ))]
  have hlb : (19 / 20 : ℝ) ≤ dispMinSpeed (1 / 2) 1 := by
    apply le_csInf (dispSpeed_image_nonempty (1 / 2) 1)
    rintro _ ⟨σ, hσ, rfl⟩
    rw [dispSpeed_def, dispAuxF_def]
    have hdisc : dispDisc (1 / 2) 1 σ = (σ - 1 / (2 * σ)) ^ 2 + 2 / σ ^ 2 := by
      rw [dispDisc_eq (1 / 2) 1 hσ.ne']
      ring
    have hgoal : (19 / 10 : ℝ) - (σ - 1 / (2 * σ)) ≤ Real.sqrt (dispDisc (1 / 2) 1 σ) := by
      rcases le_total ((19 / 10 : ℝ) - (σ - 1 / (2 * σ))) 0 with hneg | hpos
      · exact le_trans hneg (Real.sqrt_nonneg _)
      · apply Real.le_sqrt_of_sq_le
        rw [hdisc]
        have hpoly : 0 ≤ 380 * σ ^ 3 - 361 * σ ^ 2 - 190 * σ + 200 := by
          have ham : 0 ≤ (1140 * σ + 817) * (6 * σ - 5) ^ 2 + 1175 := by
            have hlin : 0 < 1140 * σ + 817 := by linarith [hσ.out]
            positivity
          have heq : 108 * (380 * σ ^ 3 - 361 * σ ^ 2 - 190 * σ + 200) =
              (1140 * σ + 817) * (6 * σ - 5) ^ 2 + 1175 := by ring
          linarith [ham, heq]
        have hid : σ ^ 2 * (((σ - 1 / (2 * σ)) ^ 2 + 2 / σ ^ 2) -
            (19 / 10 - (σ - 1 / (2 * σ))) ^ 2) =
            (380 * σ ^ 3 - 361 * σ ^ 2 - 190 * σ + 200) / 100 := by
          field_simp [hσ.ne']
          ring
        nlinarith [sq_pos_iff.mpr hσ.ne', hpoly]
    have hsum_eq : σ + (1 - 1 / 2 - 1) / σ = σ - 1 / (2 * σ) := by ring
    rw [hsum_eq]
    linarith
  exact ⟨hfkpp_lt, hlb, lt_of_lt_of_le hfkpp_lt hlb⟩

end SourceErrataCounterexamples

end Papers.arxiv_2404_11251
