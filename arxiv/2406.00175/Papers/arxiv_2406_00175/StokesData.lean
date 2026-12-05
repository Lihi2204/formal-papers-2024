module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# WKB Stokes Data for Second-Order $q$-Difference Equations

This module formalizes the linear Stokes data for exact WKB analysis of second-order
$q$-difference equations in involutive form under standard Lean axioms:

1. Fundamental $2 \times 2$ Pauli, branch-cut, unipotent, Stokes, and logarithmic-cut jump
   matrices over $\mathbb{C}$ and over $\mathbb{C}[T, T^{-1}]$.
2. Airy-type square-root branch-point uniqueness ($S^3 = I$), cyclic sector transitions, and
   single-cut vs. triple-cut monodromy sign checks.
3. Logarithmic-cut monodromy constraints around branch points ($S_3 S_1 S_2 = \xi^{-\ell\sigma_3}$)
   together with the infinite-dimensional $\mathbb{Z}$-indexed shift representation.
4. Logarithmic branch-point Stokes spirals, their real/imaginary $\hbar$ degenerations, diagonal
   Stokes matrices satisfying the flatness relation $L_- \xi^{k\sigma_3} L_+ = I$, and formal
   Laurent-series uniqueness of the flatness solution.
5. Stokes line labels, the piecewise analytic WKB asymptotics predicate, and Stokes line
   intersection-generation rules.
-/

public section

namespace Papers.arxiv_2406_00175

open Complex Matrix
open scoped BigOperators

/-! ### 1. Fundamental $2 \times 2$ Pauli, Branch-Cut, Stokes, and Log-Cut Matrices -/

/-- The first Pauli matrix $\sigma_1 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliSigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

theorem pauliSigma1_def :
    pauliSigma1 = Matrix.of fun i j ↦ if i = j then 0 else 1 := by rfl

@[simp]
theorem pauliSigma1_apply (i j : Fin 2) :
    pauliSigma1 i j = if i = j then 0 else 1 := by rfl

/-- `pauliSigma1` coincides with `TauCeti.pauli ![1, 0, 0]`. -/
theorem pauliSigma1_eq_pauli : pauliSigma1 = TauCeti.pauli ![1, 0, 0] := by
  rw [TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem pauliSigma1_sq : pauliSigma1 ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem det_pauliSigma1 : pauliSigma1.det = -1 := by
  simp [Matrix.det_fin_two]

/-- The third Pauli matrix $\sigma_3 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliSigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0

theorem pauliSigma3_def :
    pauliSigma3 = Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

@[simp]
theorem pauliSigma3_apply (i j : Fin 2) :
    pauliSigma3 i j = if i = j then (if i = 0 then 1 else -1) else 0 := by rfl

/-- `pauliSigma3` coincides with `TauCeti.pauli ![0, 0, 1]`. -/
theorem pauliSigma3_eq_pauli : pauliSigma3 = TauCeti.pauli ![0, 0, 1] := by
  rw [TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem pauliSigma3_sq : pauliSigma3 ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem det_pauliSigma3 : pauliSigma3.det = -1 := by
  simp [Matrix.det_fin_two]

/-- The square-root branch-cut transition matrix
$\beta = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}$. -/
def branchCutMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else I

theorem branchCutMatrix_def :
    branchCutMatrix = Matrix.of fun i j ↦ if i = j then 0 else I := by rfl

@[simp]
theorem branchCutMatrix_apply (i j : Fin 2) :
    branchCutMatrix i j = if i = j then 0 else I := by rfl

theorem branchCutMatrix_eq_I_smul_pauliSigma1 :
    branchCutMatrix = I • pauliSigma1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem branchCutMatrix_sq : branchCutMatrix ^ 2 = -1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem det_branchCutMatrix : branchCutMatrix.det = 1 := by
  simp [Matrix.det_fin_two]

/-- Lower-triangular unipotent Stokes matrix $\begin{pmatrix} 1 & 0 \\ \alpha & 1 \end{pmatrix}$. -/
def unipotentStokesLower (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then α else 0

theorem unipotentStokesLower_def (α : ℂ) :
    unipotentStokesLower α =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then α else 0 := by rfl

@[simp]
theorem unipotentStokesLower_apply (α : ℂ) (i j : Fin 2) :
    unipotentStokesLower α i j = if i = j then 1 else if i = 1 then α else 0 := by rfl

theorem det_unipotentStokesLower (α : ℂ) : (unipotentStokesLower α).det = 1 := by
  simp [Matrix.det_fin_two]

theorem unipotentStokesLower_zero : unipotentStokesLower 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem unipotentStokesLower_mul (α β : ℂ) :
    unipotentStokesLower α * unipotentStokesLower β = unipotentStokesLower (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Upper-triangular unipotent Stokes matrix $\begin{pmatrix} 1 & \alpha \\ 0 & 1 \end{pmatrix}$. -/
def unipotentStokesUpper (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then α else 0

theorem unipotentStokesUpper_def (α : ℂ) :
    unipotentStokesUpper α =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then α else 0 := by rfl

@[simp]
theorem unipotentStokesUpper_apply (α : ℂ) (i j : Fin 2) :
    unipotentStokesUpper α i j = if i = j then 1 else if i = 0 then α else 0 := by rfl

theorem det_unipotentStokesUpper (α : ℂ) : (unipotentStokesUpper α).det = 1 := by
  simp [Matrix.det_fin_two]

theorem unipotentStokesUpper_zero : unipotentStokesUpper 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem unipotentStokesUpper_mul (α β : ℂ) :
    unipotentStokesUpper α * unipotentStokesUpper β = unipotentStokesUpper (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- General combined branch-cut and Stokes matrix
$\begin{pmatrix} i\alpha & i \\ i & 0 \end{pmatrix}$. -/
def generalStokesMatrix (α : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then I * α else I) else (if j = 0 then I else 0)

theorem generalStokesMatrix_def (α : ℂ) :
    generalStokesMatrix α = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then I * α else I) else (if j = 0 then I else 0) := by rfl

@[simp]
theorem generalStokesMatrix_apply (α : ℂ) (i j : Fin 2) :
    generalStokesMatrix α i j =
      if i = 0 then (if j = 0 then I * α else I) else (if j = 0 then I else 0) := by rfl

theorem generalStokesMatrix_eq_mul (α : ℂ) :
    generalStokesMatrix α = branchCutMatrix * unipotentStokesLower α := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem det_generalStokesMatrix (α : ℂ) : (generalStokesMatrix α).det = 1 := by
  simp [Matrix.det_fin_two]

/-- The logarithmic-index Stokes matrix
$S^{(\ell)}(\xi) = \begin{pmatrix} -\xi^\ell & i \\ i & 0 \end{pmatrix}$. -/
noncomputable def stokesMatrix (ξ : ℂ) (ℓ : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -(ξ ^ ℓ) else I) else (if j = 0 then I else 0)

theorem stokesMatrix_def (ξ : ℂ) (ℓ : ℤ) :
    stokesMatrix ξ ℓ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then -(ξ ^ ℓ) else I) else (if j = 0 then I else 0) := by rfl

@[simp]
theorem stokesMatrix_apply (ξ : ℂ) (ℓ : ℤ) (i j : Fin 2) :
    stokesMatrix ξ ℓ i j =
      if i = 0 then (if j = 0 then -(ξ ^ ℓ) else I) else (if j = 0 then I else 0) := by rfl

theorem stokesMatrix_eq_generalStokesMatrix (ξ : ℂ) (ℓ : ℤ) :
    stokesMatrix ξ ℓ = generalStokesMatrix (I * ξ ^ ℓ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← mul_assoc]

theorem stokesMatrix_zero_eq_mul (ξ : ℂ) :
    stokesMatrix ξ 0 = branchCutMatrix * unipotentStokesLower I := by
  rw [stokesMatrix_eq_generalStokesMatrix, zpow_zero, mul_one, generalStokesMatrix_eq_mul]

theorem stokesMatrix_zero_eq (ξ : ℂ) : stokesMatrix ξ 0 = stokesMatrix 1 0 := by
  rw [stokesMatrix_zero_eq_mul, stokesMatrix_zero_eq_mul]

theorem stokesMatrix_transpose (ξ : ℂ) (ℓ : ℤ) :
    (stokesMatrix ξ ℓ)ᵀ = stokesMatrix ξ ℓ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_stokesMatrix (ξ : ℂ) (ℓ : ℤ) : (stokesMatrix ξ ℓ).det = 1 := by
  simp [Matrix.det_fin_two]

/-- Explicit inverse of `stokesMatrix ξ ℓ`, given by
$\begin{pmatrix} 0 & -i \\ -i & -\xi^\ell \end{pmatrix}$. -/
noncomputable def stokesMatrixInv (ξ : ℂ) (ℓ : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -I) else (if j = 0 then -I else -(ξ ^ ℓ))

theorem stokesMatrixInv_def (ξ : ℂ) (ℓ : ℤ) :
    stokesMatrixInv ξ ℓ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -I) else (if j = 0 then -I else -(ξ ^ ℓ)) := by rfl

@[simp]
theorem stokesMatrixInv_apply (ξ : ℂ) (ℓ : ℤ) (i j : Fin 2) :
    stokesMatrixInv ξ ℓ i j =
      if i = 0 then (if j = 0 then 0 else -I) else (if j = 0 then -I else -(ξ ^ ℓ)) := by rfl

theorem det_stokesMatrixInv (ξ : ℂ) (ℓ : ℤ) : (stokesMatrixInv ξ ℓ).det = 1 := by
  simp [Matrix.det_fin_two]

theorem stokesMatrix_mul_inv (ξ : ℂ) (ℓ : ℤ) :
    stokesMatrix ξ ℓ * stokesMatrixInv ξ ℓ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem stokesMatrixInv_mul (ξ : ℂ) (ℓ : ℤ) :
    stokesMatrixInv ξ ℓ * stokesMatrix ξ ℓ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem stokesMatrix_inv_eq (ξ : ℂ) (ℓ : ℤ) :
    (stokesMatrix ξ ℓ)⁻¹ = stokesMatrixInv ξ ℓ :=
  Matrix.inv_eq_right_inv (stokesMatrix_mul_inv ξ ℓ)

/-- Diagonal logarithmic-cut jump matrix
$\xi^{\ell\sigma_3} = \begin{pmatrix} \xi^\ell & 0 \\ 0 & \xi^{-\ell} \end{pmatrix}$. -/
noncomputable def logCutJump (ξ : ℂ) (ℓ : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then ξ ^ ℓ else ξ ^ (-ℓ)) else 0

theorem logCutJump_def (ξ : ℂ) (ℓ : ℤ) :
    logCutJump ξ ℓ = Matrix.of fun i j ↦
      if i = j then (if i = 0 then ξ ^ ℓ else ξ ^ (-ℓ)) else 0 := by rfl

@[simp]
theorem logCutJump_apply (ξ : ℂ) (ℓ : ℤ) (i j : Fin 2) :
    logCutJump ξ ℓ i j =
      if i = j then (if i = 0 then ξ ^ ℓ else ξ ^ (-ℓ)) else 0 := by rfl

theorem logCutJump_zero (ξ : ℂ) : logCutJump ξ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem det_logCutJump {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ : ℤ) : (logCutJump ξ ℓ).det = 1 := by
  simp [Matrix.det_fin_two, mul_inv_cancel₀ (zpow_ne_zero ℓ hξ)]

theorem logCutJump_mul {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ₁ ℓ₂ : ℤ) :
    logCutJump ξ ℓ₁ * logCutJump ξ ℓ₂ = logCutJump ξ (ℓ₁ + ℓ₂) := by
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, logCutJump_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, mul_zero, add_zero]
    rw [← zpow_add₀ hξ]
  | 0, 1 => simp [Matrix.mul_apply]
  | 1, 0 => simp [Matrix.mul_apply]
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, logCutJump_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, mul_zero, zero_add]
    rw [← zpow_add₀ hξ, ← neg_add]

theorem logCutJump_mul_neg {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ : ℤ) :
    logCutJump ξ ℓ * logCutJump ξ (-ℓ) = 1 := by
  rw [logCutJump_mul hξ, add_neg_cancel, logCutJump_zero]

theorem logCutJump_inv {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ : ℤ) :
    (logCutJump ξ ℓ)⁻¹ = logCutJump ξ (-ℓ) :=
  Matrix.inv_eq_right_inv (logCutJump_mul_neg hξ ℓ)

/-- Stokes matrix over `LaurentPolynomial ℂ`, representing $\xi = c \cdot T$ so that
$\xi^\ell = c^\ell T^\ell$. -/
noncomputable def stokesMatrixLaurent (c : ℂ) (ℓ : ℤ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then -(LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ)
        else LaurentPolynomial.C I)
    else
      (if j = 0 then LaurentPolynomial.C I else 0)

theorem stokesMatrixLaurent_def (c : ℂ) (ℓ : ℤ) :
    stokesMatrixLaurent c ℓ = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then -(LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ)
          else LaurentPolynomial.C I)
      else
        (if j = 0 then LaurentPolynomial.C I else 0) := by rfl

@[simp]
theorem stokesMatrixLaurent_apply (c : ℂ) (ℓ : ℤ) (i j : Fin 2) :
    stokesMatrixLaurent c ℓ i j =
      if i = 0 then
        (if j = 0 then -(LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ)
          else LaurentPolynomial.C I)
      else
        (if j = 0 then LaurentPolynomial.C I else 0) := by rfl

theorem det_stokesMatrixLaurent (c : ℂ) (ℓ : ℤ) :
    (stokesMatrixLaurent c ℓ).det = 1 := by
  simp [Matrix.det_fin_two, ← map_mul, ← map_neg]

/-- Explicit inverse of `stokesMatrixLaurent c ℓ` over `LaurentPolynomial ℂ`. -/
noncomputable def stokesMatrixLaurentInv (c : ℂ) (ℓ : ℤ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 0 else LaurentPolynomial.C (-I))
    else
      (if j = 0 then LaurentPolynomial.C (-I)
        else -(LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ))

theorem stokesMatrixLaurentInv_def (c : ℂ) (ℓ : ℤ) :
    stokesMatrixLaurentInv c ℓ = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 0 else LaurentPolynomial.C (-I))
      else
        (if j = 0 then LaurentPolynomial.C (-I)
          else -(LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ)) := by rfl

@[simp]
theorem stokesMatrixLaurentInv_apply (c : ℂ) (ℓ : ℤ) (i j : Fin 2) :
    stokesMatrixLaurentInv c ℓ i j =
      if i = 0 then
        (if j = 0 then 0 else LaurentPolynomial.C (-I))
      else
        (if j = 0 then LaurentPolynomial.C (-I)
          else -(LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ)) := by rfl

theorem det_stokesMatrixLaurentInv (c : ℂ) (ℓ : ℤ) :
    (stokesMatrixLaurentInv c ℓ).det = 1 := by
  simp [Matrix.det_fin_two, ← map_mul, ← map_neg]

theorem stokesMatrixLaurent_mul_inv (c : ℂ) (ℓ : ℤ) :
    stokesMatrixLaurent c ℓ * stokesMatrixLaurentInv c ℓ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul]
  ring

theorem stokesMatrixLaurentInv_mul (c : ℂ) (ℓ : ℤ) :
    stokesMatrixLaurentInv c ℓ * stokesMatrixLaurent c ℓ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← map_mul]
  ring

theorem stokesMatrixLaurent_inv_eq (c : ℂ) (ℓ : ℤ) :
    (stokesMatrixLaurent c ℓ)⁻¹ = stokesMatrixLaurentInv c ℓ :=
  Matrix.inv_eq_right_inv (stokesMatrixLaurent_mul_inv c ℓ)

/-- Diagonal logarithmic-cut jump matrix over `LaurentPolynomial ℂ`. -/
noncomputable def logCutJumpLaurent (c : ℂ) (ℓ : ℤ) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
  Matrix.of fun i j ↦
    if i = j then
      (if i = 0 then LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ
        else LaurentPolynomial.C (c ^ (-ℓ)) * LaurentPolynomial.T (-ℓ))
    else 0

theorem logCutJumpLaurent_def (c : ℂ) (ℓ : ℤ) :
    logCutJumpLaurent c ℓ = Matrix.of fun i j ↦
      if i = j then
        (if i = 0 then LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ
          else LaurentPolynomial.C (c ^ (-ℓ)) * LaurentPolynomial.T (-ℓ))
      else 0 := by rfl

@[simp]
theorem logCutJumpLaurent_apply (c : ℂ) (ℓ : ℤ) (i j : Fin 2) :
    logCutJumpLaurent c ℓ i j =
      if i = j then
        (if i = 0 then LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ
          else LaurentPolynomial.C (c ^ (-ℓ)) * LaurentPolynomial.T (-ℓ))
      else 0 := by rfl

theorem det_logCutJumpLaurent {c : ℂ} (hc : c ≠ 0) (ℓ : ℤ) :
    (logCutJumpLaurent c ℓ).det = 1 := by
  simp only [Matrix.det_fin_two, logCutJumpLaurent_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, mul_zero, sub_zero]
  calc
    LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ *
        (LaurentPolynomial.C (c ^ (-ℓ)) * LaurentPolynomial.T (-ℓ))
      = (LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.C (c ^ (-ℓ))) *
          (LaurentPolynomial.T ℓ * LaurentPolynomial.T (-ℓ)) := by ring
    _ = LaurentPolynomial.C (c ^ ℓ * c ^ (-ℓ)) * LaurentPolynomial.T (ℓ + -ℓ) := by
          rw [← map_mul, ← LaurentPolynomial.T_add]
    _ = 1 := by rw [← zpow_add₀ hc, add_neg_cancel, zpow_zero, map_one,
          LaurentPolynomial.T_zero, mul_one]

/-! ### 2. Airy-Type Branch-Point Uniqueness, Linear Relation, and Sign Checks -/

/-- Requiring trivial monodromy $(S(\alpha))^3 = I$ around an Airy-type square-root branch
point uniquely fixes the Stokes constant $\alpha = i$. -/
theorem generalStokesMatrix_cube_eq_one_iff (α : ℂ) :
    (generalStokesMatrix α) ^ 3 = 1 ↔ α = I := by
  constructor
  · intro h
    have h11 : I * (I * α) * I = 1 := by
      have := congrFun (congrFun h 1) 1
      simpa [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] using this
    calc α = I * (-(I * α)) := by ring_nf; simp [I_sq]
      _ = I * 1 := by
            congr 1
            linear_combination h11 - α * I * I_sq
      _ = I := mul_one I
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The universal branch-point Stokes matrix $S = S^{(0)}$ has order dividing $3$. -/
theorem stokesMatrix_zero_cube (ξ : ℂ) : (stokesMatrix ξ 0) ^ 3 = 1 := by
  rw [stokesMatrix_eq_generalStokesMatrix, zpow_zero, mul_one]
  exact (generalStokesMatrix_cube_eq_one_iff I).2 rfl

/-- Sector fundamental matrix $(\mathfrak{u} \mid i\mathfrak{v})$ formed from two
two-component solution vectors. -/
def airySectorMatrix (u v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then u i else I * v i

theorem airySectorMatrix_def (u v : Fin 2 → ℂ) :
    airySectorMatrix u v = Matrix.of fun i j ↦ if j = 0 then u i else I * v i := by rfl

@[simp]
theorem airySectorMatrix_apply (u v : Fin 2 → ℂ) (i j : Fin 2) :
    airySectorMatrix u v i j = if j = 0 then u i else I * v i := by rfl

/-- Cyclic Stokes transitions across the three sectors around an Airy-type branch point hold if
and only if the three decaying solutions satisfy $s_1 + s_2 + s_3 = 0$. -/
theorem airy_sector_transition_iff_sum_zero (s₁ s₂ s₃ : Fin 2 → ℂ) :
    (airySectorMatrix s₁ s₃ * stokesMatrix 1 0 = airySectorMatrix s₂ s₁ ∧
      airySectorMatrix s₂ s₁ * stokesMatrix 1 0 = airySectorMatrix s₃ s₂ ∧
      airySectorMatrix s₃ s₂ * stokesMatrix 1 0 = airySectorMatrix s₁ s₃) ↔
      s₁ + s₂ + s₃ = 0 := by
  constructor
  · rintro ⟨h12, _, _⟩
    ext i
    have hi : -s₁ i + I * s₃ i * I = s₂ i := by
      have := congrFun (congrFun h12 i) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    simp only [Pi.add_apply, Pi.zero_apply]
    linear_combination -hi + s₃ i * I_sq
  · intro hsum
    have hpt : ∀ i, s₁ i + s₂ i + s₃ i = 0 := fun i ↦ by simpa using congrFun hsum i
    refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j
      have hi := hpt i
      fin_cases j
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        ring_nf
        rw [I_sq]
        linear_combination -hi
      · simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Braid relation $S_+ S_- S_+ = \beta$ for the unipotent branch-point Stokes matrices. -/
theorem unipotentStokes_braid_lower :
    unipotentStokesLower I * unipotentStokesUpper I * unipotentStokesLower I =
      branchCutMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Braid relation $S_- S_+ S_- = \beta$ for the unipotent branch-point Stokes matrices. -/
theorem unipotentStokes_braid_upper :
    unipotentStokesUpper I * unipotentStokesLower I * unipotentStokesUpper I =
      branchCutMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Single-cut branch-point monodromy sign check: $\beta S_+ S_- S_+ = -I$. -/
theorem branchCut_monodromy_lower :
    branchCutMatrix * unipotentStokesLower I * unipotentStokesUpper I *
      unipotentStokesLower I = -1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (unipotentStokesLower I), unipotentStokes_braid_lower, ← sq,
    branchCutMatrix_sq]

/-- Single-cut branch-point monodromy sign check: $\beta S_- S_+ S_- = -I$. -/
theorem branchCut_monodromy_upper :
    branchCutMatrix * unipotentStokesUpper I * unipotentStokesLower I *
      unipotentStokesUpper I = -1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (unipotentStokesUpper I), unipotentStokes_braid_upper, ← sq,
    branchCutMatrix_sq]

/-! ### 3. Logarithmic-Cut Monodromy Constraint and Infinite-Dimensional Shift Representation -/

/-- The logarithmic-cut Stokes matrices satisfy
$S^{(-\ell)}(\xi) S^{(\ell)}(\xi) S^{(-\ell)}(\xi) = \xi^{-\ell\sigma_3}$. -/
theorem stokesMatrix_logCut_triple {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ : ℤ) :
    stokesMatrix ξ (-ℓ) * stokesMatrix ξ ℓ * stokesMatrix ξ (-ℓ) = logCutJump ξ (-ℓ) := by
  have hmul : ξ ^ (-ℓ) * ξ ^ ℓ = 1 := by rw [← zpow_add₀ hξ, neg_add_cancel, zpow_zero]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrix_apply, logCutJump_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
    linear_combination -(ξ ^ (-ℓ)) * hmul - 2 * ξ ^ (-ℓ) * I_sq
  | 0, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrix_apply, logCutJump_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero]
    linear_combination I * hmul + I * I_sq
  | 1, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrix_apply, logCutJump_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, add_zero]
    linear_combination I * hmul + I * I_sq
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrix_apply, logCutJump_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, zero_mul, add_zero, neg_neg]
    linear_combination -(ξ ^ ℓ) * I_sq

/-- Monodromy around a square-root branch point encircled by a logarithmic cut uniquely determines
all three Stokes constants: $S(\alpha_3) S(\alpha_1) S(\alpha_2) = \xi^{-\ell\sigma_3}$ if and
only if $\alpha_1 = i\xi^\ell$ and $\alpha_2 = \alpha_3 = i\xi^{-\ell}$. -/
theorem logCut_monodromy_constraint_iff {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ : ℤ) (α₁ α₂ α₃ : ℂ) :
    generalStokesMatrix α₃ * generalStokesMatrix α₁ * generalStokesMatrix α₂ =
      logCutJump ξ (-ℓ) ↔
      α₁ = I * ξ ^ ℓ ∧ α₂ = I * ξ ^ (-ℓ) ∧ α₃ = I * ξ ^ (-ℓ) := by
  have hmul : ξ ^ (-ℓ) * ξ ^ ℓ = 1 := by rw [← zpow_add₀ hξ, neg_add_cancel, zpow_zero]
  constructor
  · intro h
    have h11 : I * (I * α₁) * I = ξ ^ ℓ := by
      have := congrFun (congrFun h 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : I * α₃ * (I * α₁) + -1 = 0 := by
      have := congrFun (congrFun h 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h10 : I * (I * α₁) * (I * α₂) + -I = 0 := by
      have := congrFun (congrFun h 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have hα₁ : α₁ = I * ξ ^ ℓ := by
      have h11' : -(I * α₁) = ξ ^ ℓ := by linear_combination h11 - α₁ * I * I_sq
      calc α₁ = I * (-(I * α₁)) := by ring_nf; simp [I_sq]
        _ = I * ξ ^ ℓ := by rw [h11']
    have hα₃ : α₃ = I * ξ ^ (-ℓ) := by
      have hprod : α₃ * α₁ = -1 := by linear_combination -h01 + α₃ * α₁ * I_sq
      rw [hα₁] at hprod
      have hstep : α₃ * ξ ^ ℓ = I := by linear_combination -I * hprod + α₃ * ξ ^ ℓ * I_sq
      calc α₃ = α₃ * (ξ ^ (-ℓ) * ξ ^ ℓ) := by rw [hmul, mul_one]
        _ = ξ ^ (-ℓ) * (α₃ * ξ ^ ℓ) := by ring
        _ = I * ξ ^ (-ℓ) := by rw [hstep, mul_comm]
    have hα₂ : α₂ = I * ξ ^ (-ℓ) := by
      have h10' : I * (α₁ * α₂ + 1) = 0 := by linear_combination -h10 + I * α₁ * α₂ * I_sq
      have hprod : α₁ * α₂ = -1 := by
        linear_combination (mul_eq_zero.mp h10').resolve_left I_ne_zero
      rw [hα₁] at hprod
      have hstep : ξ ^ ℓ * α₂ = I := by linear_combination -I * hprod + ξ ^ ℓ * α₂ * I_sq
      calc α₂ = (ξ ^ (-ℓ) * ξ ^ ℓ) * α₂ := by rw [hmul, one_mul]
        _ = ξ ^ (-ℓ) * (ξ ^ ℓ * α₂) := by ring
        _ = I * ξ ^ (-ℓ) := by rw [hstep, mul_comm]
    exact ⟨hα₁, hα₂, hα₃⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp only [← stokesMatrix_eq_generalStokesMatrix]
    exact stokesMatrix_logCut_triple hξ ℓ

/-- Laurent-polynomial version of the logarithmic-cut triple monodromy identity. -/
theorem stokesMatrixLaurent_logCut_triple {c : ℂ} (hc : c ≠ 0) (ℓ : ℤ) :
    stokesMatrixLaurent c (-ℓ) * stokesMatrixLaurent c ℓ * stokesMatrixLaurent c (-ℓ) =
      logCutJumpLaurent c (-ℓ) := by
  set x : LaurentPolynomial ℂ := LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ
  set y : LaurentPolynomial ℂ := LaurentPolynomial.C (c ^ (-ℓ)) * LaurentPolynomial.T (-ℓ)
  have hxy : y * x = 1 := by
    dsimp [x, y]
    calc LaurentPolynomial.C (c ^ (-ℓ)) * LaurentPolynomial.T (-ℓ) *
            (LaurentPolynomial.C (c ^ ℓ) * LaurentPolynomial.T ℓ)
        = (LaurentPolynomial.C (c ^ (-ℓ)) * LaurentPolynomial.C (c ^ ℓ)) *
            (LaurentPolynomial.T (-ℓ) * LaurentPolynomial.T ℓ) := by ring
      _ = LaurentPolynomial.C (c ^ (-ℓ) * c ^ ℓ) * LaurentPolynomial.T (-ℓ + ℓ) := by
            rw [← map_mul, ← LaurentPolynomial.T_add]
      _ = 1 := by rw [← zpow_add₀ hc, neg_add_cancel, zpow_zero, map_one,
            LaurentPolynomial.T_zero, mul_one]
  have hI2 : LaurentPolynomial.C I * LaurentPolynomial.C I = -1 := by
    rw [← map_mul, I_mul_I, map_neg, map_one]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixLaurent_apply,
      logCutJumpLaurent_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, add_zero]
    linear_combination -y * hxy - 2 * y * hI2
  | 0, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixLaurent_apply,
      logCutJumpLaurent_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
      add_zero]
    linear_combination LaurentPolynomial.C I * hxy + LaurentPolynomial.C I * hI2
  | 1, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixLaurent_apply,
      logCutJumpLaurent_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_mul, add_zero]
    linear_combination LaurentPolynomial.C I * hxy + LaurentPolynomial.C I * hI2
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixLaurent_apply,
      logCutJumpLaurent_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_zero, zero_mul,
      add_zero, neg_neg]
    linear_combination -x * hI2

/-- Infinite-dimensional $\mathbb{Z}$-indexed shift representation of the Stokes matrix
$S^{(\ell)}$, acting on $v : \mathbb{Z} \to \mathbb{C}^2$ by
$(S^{(\ell)} v)_n = i\sigma_1 v_n - \frac{1}{2}(I + \sigma_3) v_{n + \ell}$. -/
def infStokesOp (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then I * v n 1 - v (n + ℓ) 0 else I * v n 0

theorem infStokesOp_def (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) :
    infStokesOp ℓ v n = fun i ↦ if i = 0 then I * v n 1 - v (n + ℓ) 0 else I * v n 0 := by rfl

@[simp]
theorem infStokesOp_apply (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) (i : Fin 2) :
    infStokesOp ℓ v n i = if i = 0 then I * v n 1 - v (n + ℓ) 0 else I * v n 0 := by rfl

/-- Explicit inverse of `infStokesOp ℓ` on $\mathbb{Z}$-indexed $\mathbb{C}^2$-valued sequences. -/
def infStokesOpInv (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then -I * v n 1 else -I * v n 0 - v (n + ℓ) 1

theorem infStokesOpInv_def (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) :
    infStokesOpInv ℓ v n =
      fun i ↦ if i = 0 then -I * v n 1 else -I * v n 0 - v (n + ℓ) 1 := by rfl

@[simp]
theorem infStokesOpInv_apply (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) (i : Fin 2) :
    infStokesOpInv ℓ v n i =
      if i = 0 then -I * v n 1 else -I * v n 0 - v (n + ℓ) 1 := by rfl

/-- Infinite-dimensional $\mathbb{Z}$-indexed shift representation of the logarithmic-cut jump
$\xi^{\ell\sigma_3}$, shifting the first component by $+\ell$ and the second by $-\ell$. -/
def infLogCutShift (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) : Fin 2 → ℂ :=
  fun i ↦ if i = 0 then v (n + ℓ) 0 else v (n - ℓ) 1

theorem infLogCutShift_def (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) :
    infLogCutShift ℓ v n = fun i ↦ if i = 0 then v (n + ℓ) 0 else v (n - ℓ) 1 := by rfl

@[simp]
theorem infLogCutShift_apply (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) (i : Fin 2) :
    infLogCutShift ℓ v n i = if i = 0 then v (n + ℓ) 0 else v (n - ℓ) 1 := by rfl

/-- Pauli-matrix form of `infStokesOp`:
$(\mathsf{S}^{(\ell)} v)_n = (i\sigma_1) v_n - \frac{1}{2}(I + \sigma_3) v_{n+\ell}$. -/
theorem infStokesOp_eq_pauli (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) (n : ℤ) :
    infStokesOp ℓ v n =
      (I • pauliSigma1).mulVec (v n) -
        (((2 : ℂ)⁻¹) • (1 + pauliSigma3)).mulVec (v (n + ℓ)) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem infStokesOp_mul_inv (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) :
    infStokesOp ℓ (infStokesOpInv ℓ v) = v := by
  ext n i
  fin_cases i <;> simp <;> ring_nf <;> simp [I_sq]

theorem infStokesOpInv_mul (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) :
    infStokesOpInv ℓ (infStokesOp ℓ v) = v := by
  ext n i
  fin_cases i <;> simp <;> ring_nf <;> simp [I_sq]

/-- Infinite-dimensional logarithmic-cut monodromy relation:
$\mathsf{S}^{(-\ell)} \circ \mathsf{S}^{(\ell)} \circ \mathsf{S}^{(-\ell)} =
\mathsf{J}^{(-\ell)}$. -/
theorem infStokesOp_logCut_triple (ℓ : ℤ) (v : ℤ → Fin 2 → ℂ) :
    infStokesOp (-ℓ) (infStokesOp ℓ (infStokesOp (-ℓ) v)) = infLogCutShift (-ℓ) v := by
  ext n i
  fin_cases i
  · change I * (I * (I * v n 1 - v (n + -ℓ) 0)) -
        (I * (I * v (n + -ℓ) 0) - (I * v (n + -ℓ + ℓ) 1 - v (n + -ℓ + ℓ + -ℓ) 0)) =
        v (n + -ℓ) 0
    rw [neg_add_cancel_right]
    linear_combination (I * v n 1 - 2 * v (n + -ℓ) 0) * I_sq
  · change I * (I * (I * v n 0) - (I * v (n + ℓ) 1 - v (n + ℓ + -ℓ) 0)) = v (n - -ℓ) 1
    rw [add_neg_cancel_right, sub_neg_eq_add]
    linear_combination (I * v n 0 - v (n + ℓ) 1) * I_sq

/-- On geometric sequences $n \mapsto \xi^n w$, `infStokesOp ℓ` reproduces the finite-dimensional
matrix action of `stokesMatrix ξ ℓ`. -/
theorem infStokesOp_eigenvec {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ : ℤ) (w : Fin 2 → ℂ) (n : ℤ) :
    infStokesOp ℓ (fun m ↦ (ξ ^ m) • w) n = (ξ ^ n) • (stokesMatrix ξ ℓ).mulVec w := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, zpow_add₀ hξ] <;> ring

/-- On geometric sequences $n \mapsto \xi^n w$, `infLogCutShift ℓ` reproduces the finite-dimensional
matrix action of `logCutJump ξ ℓ`. -/
theorem infLogCutShift_eigenvec {ξ : ℂ} (hξ : ξ ≠ 0) (ℓ : ℤ) (w : Fin 2 → ℂ) (n : ℤ) :
    infLogCutShift ℓ (fun m ↦ (ξ ^ m) • w) n = (ξ ^ n) • (logCutJump ξ ℓ).mulVec w := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, zpow_add₀ hξ, zpow_sub₀ hξ] <;> ring

/-! ### 4. Logarithmic Branch Points: Spirals, Diagonal Stokes Matrices, and Flatness Uniqueness -/

/-- Logarithmic Stokes spiral $x(t) = x_0 \exp\!\left(\frac{t\hbar}{2\pi i n}\right)$ emanating
from a logarithmic branch point $x_0$. -/
noncomputable def logStokesSpiral (x₀ ħ : ℂ) (n : ℤ) (t : ℝ) : ℂ :=
  x₀ * Complex.exp ((t : ℂ) * ħ / (2 * Real.pi * I * n))

theorem logStokesSpiral_def (x₀ ħ : ℂ) (n : ℤ) (t : ℝ) :
    logStokesSpiral x₀ ħ n t =
      x₀ * Complex.exp ((t : ℂ) * ħ / (2 * Real.pi * I * n)) := by rfl

/-- Exact modulus along a logarithmic Stokes spiral:
$\|x(t)\| = \|x_0\| \exp\!\left(\frac{t\,\mathrm{Im}\,\hbar}{2\pi n}\right)$. -/
theorem norm_logStokesSpiral (x₀ ħ : ℂ) {n : ℤ} (hn : n ≠ 0) (t : ℝ) :
    ‖logStokesSpiral x₀ ħ n t‖ = ‖x₀‖ * Real.exp (t * ħ.im / (2 * Real.pi * n)) := by
  rw [logStokesSpiral_def, norm_mul, Complex.norm_exp]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have harg : (t : ℂ) * ħ / (2 * Real.pi * I * n) =
      ((t * ħ.im / (2 * Real.pi * n) : ℝ) : ℂ) -
        ((t * ħ.re / (2 * Real.pi * n) : ℝ) : ℂ) * I := by
    have hħ : ħ = (ħ.re : ℂ) + (ħ.im : ℂ) * I := (Complex.re_add_im ħ).symm
    conv_lhs => rw [hħ]
    push_cast
    field_simp [hpi, hnC, I_ne_zero]
    ring_nf
    simp [I_sq]
  rw [harg, Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, sub_zero]

/-- When $\hbar \in \mathbb{R}$ ($\mathrm{Im}\,\hbar = 0$), the logarithmic Stokes spiral
degenerates to a circle of radius $\|x_0\|$. -/
theorem norm_logStokesSpiral_of_im_eq_zero (x₀ : ℂ) {ħ : ℂ} (hħ : ħ.im = 0)
    {n : ℤ} (hn : n ≠ 0) (t : ℝ) :
    ‖logStokesSpiral x₀ ħ n t‖ = ‖x₀‖ := by
  rw [norm_logStokesSpiral x₀ ħ hn t, hħ, mul_zero, zero_div, Real.exp_zero, mul_one]

/-- When $\hbar \in i\mathbb{R}$ ($\mathrm{Re}\,\hbar = 0$), the logarithmic Stokes spiral
degenerates to a radial ray through $x_0$. -/
theorem logStokesSpiral_of_re_eq_zero (x₀ : ℂ) {ħ : ℂ} (hħ : ħ.re = 0)
    {n : ℤ} (hn : n ≠ 0) (t : ℝ) :
    logStokesSpiral x₀ ħ n t = (Real.exp (t * ħ.im / (2 * Real.pi * n)) : ℂ) * x₀ := by
  rw [logStokesSpiral_def, mul_comm]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hħ' : ħ = (ħ.im : ℂ) * I := by
    have := (Complex.re_add_im ħ).symm
    simpa [hħ] using this
  conv_lhs => rw [hħ']
  push_cast
  field_simp [hpi, hnC, I_ne_zero]

/-- Diagonal logarithmic-branch-point Stokes matrix
$L_- = \mathrm{diag}(1 + \xi^{-k}, (1 + \xi^{-k})^{-1})$. -/
noncomputable def logBranchStokesMinus (ξ : ℂ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 + ξ ^ (-k) else (1 + ξ ^ (-k))⁻¹) else 0

theorem logBranchStokesMinus_def (ξ : ℂ) (k : ℤ) :
    logBranchStokesMinus ξ k = Matrix.of fun i j ↦
      if i = j then (if i = 0 then 1 + ξ ^ (-k) else (1 + ξ ^ (-k))⁻¹) else 0 := by rfl

@[simp]
theorem logBranchStokesMinus_apply (ξ : ℂ) (k : ℤ) (i j : Fin 2) :
    logBranchStokesMinus ξ k i j =
      if i = j then (if i = 0 then 1 + ξ ^ (-k) else (1 + ξ ^ (-k))⁻¹) else 0 := by rfl

theorem det_logBranchStokesMinus {ξ : ℂ} {k : ℤ} (h : 1 + ξ ^ (-k) ≠ 0) :
    (logBranchStokesMinus ξ k).det = 1 := by
  have h' : 1 + (ξ ^ k)⁻¹ ≠ 0 := by simpa [_root_.zpow_neg] using h
  simp [Matrix.det_fin_two, mul_inv_cancel₀ h']

/-- Diagonal logarithmic-branch-point Stokes matrix
$L_+ = \mathrm{diag}((1 + \xi^k)^{-1}, 1 + \xi^k)$. -/
noncomputable def logBranchStokesPlus (ξ : ℂ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then (1 + ξ ^ k)⁻¹ else 1 + ξ ^ k) else 0

theorem logBranchStokesPlus_def (ξ : ℂ) (k : ℤ) :
    logBranchStokesPlus ξ k = Matrix.of fun i j ↦
      if i = j then (if i = 0 then (1 + ξ ^ k)⁻¹ else 1 + ξ ^ k) else 0 := by rfl

@[simp]
theorem logBranchStokesPlus_apply (ξ : ℂ) (k : ℤ) (i j : Fin 2) :
    logBranchStokesPlus ξ k i j =
      if i = j then (if i = 0 then (1 + ξ ^ k)⁻¹ else 1 + ξ ^ k) else 0 := by rfl

theorem det_logBranchStokesPlus {ξ : ℂ} {k : ℤ} (h : 1 + ξ ^ k ≠ 0) :
    (logBranchStokesPlus ξ k).det = 1 := by
  simp [Matrix.det_fin_two, inv_mul_cancel₀ h]

/-- Flatness relation around a logarithmic branch point:
$L_- \cdot \xi^{k\sigma_3} \cdot L_+ = I$. -/
theorem logBranchStokes_flatness {ξ : ℂ} (hξ : ξ ≠ 0) (k : ℤ) (h1 : 1 + ξ ^ k ≠ 0) :
    logBranchStokesMinus ξ k * logCutJump ξ k * logBranchStokesPlus ξ k = 1 := by
  have hmul : (ξ ^ k)⁻¹ * ξ ^ k = 1 := inv_mul_cancel₀ (zpow_ne_zero k hξ)
  have h1' : 1 + (ξ ^ k)⁻¹ ≠ 0 := by
    intro h0
    apply h1
    have := congrArg (· * ξ ^ k) h0
    simp only [add_mul, one_mul, hmul, zero_mul] at this
    simpa [add_comm] using this
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, logBranchStokesMinus_apply, logCutJump_apply,
      logBranchStokesPlus_apply, Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, mul_zero, zero_mul, add_zero, _root_.zpow_neg]
    calc (1 + (ξ ^ k)⁻¹) * ξ ^ k * (1 + ξ ^ k)⁻¹
        = (1 + ξ ^ k) * (1 + ξ ^ k)⁻¹ := by rw [add_mul, one_mul, hmul, add_comm]
      _ = 1 := mul_inv_cancel₀ h1
  | 0, 1 => simp [Matrix.mul_apply]
  | 1, 0 => simp [Matrix.mul_apply]
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, logBranchStokesMinus_apply, logCutJump_apply,
      logBranchStokesPlus_apply, Matrix.one_apply_eq, Fin.isValue, ↓reduceIte, zero_ne_one,
      one_ne_zero, mul_zero, zero_mul, zero_add, _root_.zpow_neg]
    calc (1 + (ξ ^ k)⁻¹)⁻¹ * (ξ ^ k)⁻¹ * (1 + ξ ^ k)
        = (1 + (ξ ^ k)⁻¹)⁻¹ * (1 + (ξ ^ k)⁻¹) := by
            rw [mul_assoc, mul_add, mul_one, hmul, add_comm]
      _ = 1 := inv_mul_cancel₀ h1'

/-- Equivalent inverse form of the logarithmic branch-point flatness relation:
$L_- \cdot \xi^{k\sigma_3} = L_+^{-1}$. -/
theorem logBranchStokes_flatness_inv {ξ : ℂ} (hξ : ξ ≠ 0) (k : ℤ) (h1 : 1 + ξ ^ k ≠ 0) :
    logBranchStokesMinus ξ k * logCutJump ξ k = (logBranchStokesPlus ξ k)⁻¹ :=
  (Matrix.inv_eq_left_inv (logBranchStokes_flatness hξ k h1)).symm

/-- Formal Laurent-series uniqueness of the logarithmic branch-point flatness equation:
a Laurent polynomial $f_-(t) = 1 + \sum_{j=1}^N \alpha_j^{(-)} t^{-j}$ and a formal power
series $f_+(t) = 1 + \sum_{j \ge 1} \alpha_j^{(+)} t^j$ satisfy $f_-(t) \cdot t \cdot f_+(t) = 1$
in $\mathbb{C}\llparenthesis t \rrparenthesis$ if and only if $f_-(t) = 1 + t^{-1}$ and
$f_+(t) = \sum_{j \ge 0} (-1)^j t^j$. -/
theorem logBranchStokes_laurentSeries_unique
    (fMinus : LaurentPolynomial ℂ) (fPlus : PowerSeries ℂ)
    (hpos : ∀ n : ℤ, 0 < n → fMinus.coeff n = 0)
    (h0 : fMinus.coeff 0 = 1)
    (hconst : PowerSeries.constantCoeff fPlus = 1) :
    LaurentPolynomial.toLaurentSeries fMinus * HahnSeries.single 1 1 *
        (fPlus : LaurentSeries ℂ) = 1 ↔
      fMinus = 1 + LaurentPolynomial.T (-1) ∧
        fPlus = PowerSeries.mk fun j ↦ (-1 : ℂ) ^ j := by
  have hgeom : (1 + PowerSeries.X : PowerSeries ℂ) *
      (PowerSeries.mk fun j ↦ (-1 : ℂ) ^ j) = 1 := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp [add_mul, PowerSeries.coeff_succ_X_mul, pow_succ]
  constructor
  · intro heq
    set g : LaurentSeries ℂ := LaurentPolynomial.toLaurentSeries fMinus
    set h : LaurentSeries ℂ := (fPlus : LaurentSeries ℂ)
    have hg_ne : g ≠ 0 := by
      intro hg0
      have hc : g.coeff 0 = 0 := by rw [hg0]; rfl
      rw [LaurentPolynomial.coeff_toLaurentSeries, h0] at hc
      exact one_ne_zero hc
    have hs_ne : (HahnSeries.single (1 : ℤ) (1 : ℂ) : LaurentSeries ℂ) ≠ 0 :=
      HahnSeries.single_ne_zero one_ne_zero
    have hh_ne : h ≠ 0 := by
      intro hh0
      have hc : h.coeff 0 = 0 := by rw [hh0]; rfl
      have hc' : h.coeff 0 = 1 := by
        simpa [h, PowerSeries.coeff_coe] using hconst
      exact one_ne_zero (hc'.symm.trans hc)
    have hh_ord : h.order = 0 := by
      apply le_antisymm
      · apply HahnSeries.order_le_of_coeff_ne_zero
        have hc' : h.coeff 0 = 1 := by simpa [h, PowerSeries.coeff_coe] using hconst
        rw [hc']
        exact one_ne_zero
      · by_contra hlt
        push Not at hlt
        have hzero : h.coeff h.order = 0 := by
          simp [h, PowerSeries.coeff_coe, hlt]
        have hlead : h.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hh_ne
        rw [HahnSeries.leadingCoeff_eq] at hlead
        exact hlead hzero
    have hg_ord : g.order = -1 := by
      have hord := congrArg HahnSeries.order heq
      rw [HahnSeries.order_mul (mul_ne_zero hg_ne hs_ne) hh_ne,
        HahnSeries.order_mul hg_ne hs_ne, HahnSeries.order_single one_ne_zero, hh_ord,
        HahnSeries.order_one] at hord
      omega
    set a : ℂ := fMinus.coeff (-1)
    have hfMinus_eq : fMinus = 1 + LaurentPolynomial.C a * LaurentPolynomial.T (-1) := by
      apply LaurentPolynomial.toLaurentSeries_injective
      ext n
      rw [LaurentPolynomial.coeff_toLaurentSeries, ← LaurentPolynomial.single_eq_C_mul_T,
        ← LaurentPolynomial.single_zero_one_eq_one, map_add,
        LaurentPolynomial.toLaurentSeries_single, LaurentPolynomial.toLaurentSeries_single]
      simp only [HahnSeries.coeff_add, HahnSeries.coeff_single]
      by_cases hn0 : n = 0
      · subst hn0; simp [h0]
      · by_cases hn1 : n = -1
        · subst hn1; simp [a]
        · by_cases hnpos : 0 < n
          · simp [hn0, hn1, hpos n hnpos]
          · have hnlt : n < g.order := by omega
            have hgn : g.coeff n = 0 := HahnSeries.coeff_eq_zero_of_lt_order hnlt
            rw [LaurentPolynomial.coeff_toLaurentSeries] at hgn
            simp [hn0, hn1, hgn]
    have hprod_ps : (PowerSeries.X + PowerSeries.C a : PowerSeries ℂ) * fPlus = 1 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
      rw [PowerSeries.coe_mul, PowerSeries.coe_add, PowerSeries.coe_X, PowerSeries.coe_C,
        PowerSeries.coe_one]
      have hleft : g * HahnSeries.single 1 1 = HahnSeries.single 1 1 + HahnSeries.C a := by
        dsimp [g]
        rw [hfMinus_eq, map_add, map_one, map_mul, LaurentPolynomial.toLaurentSeries_C,
          LaurentPolynomial.toLaurentSeries_T, add_mul, one_mul, mul_assoc,
          HahnSeries.single_mul_single]
        simp
      rw [← hleft]
      exact heq
    have ha : a = 1 := by
      have hc := congrArg (PowerSeries.constantCoeff (R := ℂ)) hprod_ps
      simpa [hconst] using hc
    have hfMinus_fin : fMinus = 1 + LaurentPolynomial.T (-1) := by
      rw [hfMinus_eq, ha, map_one, one_mul]
    have hfPlus_fin : fPlus = PowerSeries.mk fun j ↦ (-1 : ℂ) ^ j := by
      rw [ha, map_one, add_comm] at hprod_ps
      calc fPlus = 1 * fPlus := (one_mul fPlus).symm
        _ = ((PowerSeries.mk fun j ↦ (-1 : ℂ) ^ j) * (1 + PowerSeries.X)) * fPlus := by
              rw [mul_comm (PowerSeries.mk _), hgeom]
        _ = (PowerSeries.mk fun j ↦ (-1 : ℂ) ^ j) * ((1 + PowerSeries.X) * fPlus) := by
              rw [mul_assoc]
        _ = PowerSeries.mk fun j ↦ (-1 : ℂ) ^ j := by rw [hprod_ps, mul_one]
    exact ⟨hfMinus_fin, hfPlus_fin⟩
  · rintro ⟨rfl, rfl⟩
    have hleft : LaurentPolynomial.toLaurentSeries (1 + LaurentPolynomial.T (-1) :
        LaurentPolynomial ℂ) * HahnSeries.single 1 1 =
        ((1 + PowerSeries.X : PowerSeries ℂ) : LaurentSeries ℂ) := by
      rw [map_add, map_one, LaurentPolynomial.toLaurentSeries_T, add_mul, one_mul,
        HahnSeries.single_mul_single]
      simp [add_comm, PowerSeries.coe_add, PowerSeries.coe_one]
    rw [hleft, ← PowerSeries.coe_mul, hgeom, PowerSeries.coe_one]

/-! ### 5. Stokes Line Types, Piecewise WKB Asymptotics, and Intersection Rules -/

/-- Sheet label ($\pm$) on the two-sheeted WKB spectral curve $y + y^{-1} = 2T_0(x)$. -/
inductive SheetSign
  | plus
  | minus
  deriving DecidableEq, Repr

/-- Involution exchanging the $+$ and $-$ sheets of the WKB spectral curve. -/
def SheetSign.flip : SheetSign → SheetSign
  | .plus => .minus
  | .minus => .plus

theorem SheetSign.flip_def (s : SheetSign) :
    s.flip = match s with | .plus => .minus | .minus => .plus := by rfl

@[simp]
theorem SheetSign.flip_plus : SheetSign.plus.flip = .minus := by rfl

@[simp]
theorem SheetSign.flip_minus : SheetSign.minus.flip = .plus := by rfl

@[simp]
theorem SheetSign.flip_flip (s : SheetSign) : s.flip.flip = s := by
  cases s <;> rfl

theorem SheetSign.flip_ne_self (s : SheetSign) : s.flip ≠ s := by
  cases s <;> decide

/-- Combinatorial label $(ij, n)$ of a WKB Stokes line, indicating that $\psi_{j, k+n}$ is
maximally subdominant with respect to $\psi_{i, k}$. -/
@[ext]
structure StokesLineLabel where
  /-- Dominant sheet sign $i \in \{+, -\}$. -/
  fromSheet : SheetSign
  /-- Subdominant sheet sign $j \in \{+, -\}$. -/
  toSheet : SheetSign
  /-- Logarithmic index shift $n \in \mathbb{Z}$. -/
  shift : ℤ
  deriving DecidableEq, Repr

/-- A Stokes line label $(ij, n)$ is off-diagonal (type $(+-, n)$ or $(-+, n)$) when $i \neq j$. -/
def StokesLineLabel.isOffDiagonal (L : StokesLineLabel) : Prop :=
  L.fromSheet ≠ L.toSheet

theorem StokesLineLabel.isOffDiagonal_def (L : StokesLineLabel) :
    L.isOffDiagonal ↔ L.fromSheet ≠ L.toSheet := Iff.rfl

/-- A Stokes line label $(ij, n)$ is diagonal (type $(++, n)$ or $(--, n)$) when $i = j$. -/
def StokesLineLabel.isDiagonal (L : StokesLineLabel) : Prop :=
  L.fromSheet = L.toSheet

theorem StokesLineLabel.isDiagonal_def (L : StokesLineLabel) :
    L.isDiagonal ↔ L.fromSheet = L.toSheet := Iff.rfl

/-- Opposite Stokes line label $(ji, -n)$ associated to $(ij, n)$. -/
def StokesLineLabel.opposite (L : StokesLineLabel) : StokesLineLabel :=
  ⟨L.toSheet, L.fromSheet, -L.shift⟩

theorem StokesLineLabel.opposite_def (L : StokesLineLabel) :
    L.opposite = ⟨L.toSheet, L.fromSheet, -L.shift⟩ := by rfl

@[simp]
theorem StokesLineLabel.opposite_fromSheet (L : StokesLineLabel) :
    L.opposite.fromSheet = L.toSheet := by rfl

@[simp]
theorem StokesLineLabel.opposite_toSheet (L : StokesLineLabel) :
    L.opposite.toSheet = L.fromSheet := by rfl

@[simp]
theorem StokesLineLabel.opposite_shift (L : StokesLineLabel) :
    L.opposite.shift = -L.shift := by rfl

@[simp]
theorem StokesLineLabel.opposite_opposite (L : StokesLineLabel) :
    L.opposite.opposite = L := by
  cases L
  simp [StokesLineLabel.opposite_def]

/-- Two Stokes lines can intersect whenever their types are neither equal nor opposite. -/
def StokesLineLabel.canIntersect (L₁ L₂ : StokesLineLabel) : Prop :=
  L₁ ≠ L₂ ∧ L₁ ≠ L₂.opposite

theorem StokesLineLabel.canIntersect_def (L₁ L₂ : StokesLineLabel) :
    L₁.canIntersect L₂ ↔ L₁ ≠ L₂ ∧ L₁ ≠ L₂.opposite := Iff.rfl

theorem StokesLineLabel.canIntersect_symm {L₁ L₂ : StokesLineLabel}
    (h : L₁.canIntersect L₂) : L₂.canIntersect L₁ := by
  refine ⟨h.1.symm, fun heq ↦ h.2 ?_⟩
  rw [heq, StokesLineLabel.opposite_opposite]

theorem StokesLineLabel.canIntersect_opposite_offDiag_iff (n m : ℤ) :
    (StokesLineLabel.mk .plus .minus n).canIntersect ⟨.minus, .plus, m⟩ ↔ m + n ≠ 0 := by
  rw [StokesLineLabel.canIntersect_def]
  constructor
  · rintro ⟨_, hne⟩ hsum
    apply hne
    ext <;> simp
    omega
  · intro hsum
    refine ⟨fun h ↦ (by cases h), fun heq ↦ hsum ?_⟩
    have := congrArg StokesLineLabel.shift heq
    simp at this
    omega

/-- Existence of a piecewise analytic solution on a Stokes patch $R \subseteq \mathbb{C}$ to the
involutive second-order $q$-difference equation
$\varphi(e^\hbar x, \hbar) + \varphi(e^{-\hbar} x, \hbar) = 2 T(x, \hbar) \varphi(x, \hbar)$
with Poincaré WKB asymptotic expansion $e^{w(x)/\hbar} \sum_{k \ge 0} f_k(x) \hbar^k$ along a
filter $l$ (typically $\hbar \to 0$ within a sector). -/
def HasPiecewiseWKBAsymptotics
    (T : ℂ → ℂ → ℂ) (R : Set ℂ) (l : Filter ℂ)
    (w : ℂ → ℂ) (f : ℕ → ℂ → ℂ) : Prop :=
  ∃ φ : ℂ → ℂ → ℂ,
    (∀ᶠ ħ in l, AnalyticOnNhd ℂ (fun x ↦ φ x ħ) R) ∧
    (∀ x ∈ R, ∀ᶠ ħ in l,
      φ (Complex.exp ħ * x) ħ + φ (Complex.exp (-ħ) * x) ħ =
        2 * T x ħ * φ x ħ) ∧
    (∀ x ∈ R, ∀ N : ℕ,
      (fun ħ ↦ Complex.exp (-(w x / ħ)) * φ x ħ -
        ∑ k ∈ Finset.range N, f k x * ħ ^ k) =O[l]
        (fun ħ ↦ ħ ^ N))

theorem HasPiecewiseWKBAsymptotics_def
    (T : ℂ → ℂ → ℂ) (R : Set ℂ) (l : Filter ℂ)
    (w : ℂ → ℂ) (f : ℕ → ℂ → ℂ) :
    HasPiecewiseWKBAsymptotics T R l w f ↔
      ∃ φ : ℂ → ℂ → ℂ,
        (∀ᶠ ħ in l, AnalyticOnNhd ℂ (fun x ↦ φ x ħ) R) ∧
        (∀ x ∈ R, ∀ᶠ ħ in l,
          φ (Complex.exp ħ * x) ħ + φ (Complex.exp (-ħ) * x) ħ =
            2 * T x ħ * φ x ħ) ∧
        (∀ x ∈ R, ∀ N : ℕ,
          (fun ħ ↦ Complex.exp (-(w x / ħ)) * φ x ħ -
            ∑ k ∈ Finset.range N, f k x * ħ ^ k) =O[l]
            (fun ħ ↦ ħ ^ N)) := Iff.rfl

/-- Scaling closure for `HasPiecewiseWKBAsymptotics`: multiplying a WKB expansion by a complex
constant preserves piecewise analytic WKB solutions. -/
theorem HasPiecewiseWKBAsymptotics.const_mul
    {T : ℂ → ℂ → ℂ} {R : Set ℂ} {l : Filter ℂ} {w : ℂ → ℂ} {f : ℕ → ℂ → ℂ}
    (h : HasPiecewiseWKBAsymptotics T R l w f) (c : ℂ) :
    HasPiecewiseWKBAsymptotics T R l w (fun k x ↦ c * f k x) := by
  rcases h with ⟨φ, hana, heq, hasymp⟩
  refine ⟨fun x ħ ↦ c * φ x ħ, ?_, ?_, ?_⟩
  · filter_upwards [hana] with ħ hħ
    have hsmul : (fun x ↦ c * φ x ħ) = c • (fun x ↦ φ x ħ) := by ext x; simp
    rw [hsmul]
    exact hħ.const_smul
  · intro x hx
    filter_upwards [heq x hx] with ħ hħ
    linear_combination c * hħ
  · intro x hx N
    have hrewrite :
        (fun ħ ↦ Complex.exp (-(w x / ħ)) * (c * φ x ħ) -
          ∑ k ∈ Finset.range N, c * f k x * ħ ^ k) =
        (fun ħ ↦ c * (Complex.exp (-(w x / ħ)) * φ x ħ -
          ∑ k ∈ Finset.range N, f k x * ħ ^ k)) := by
      ext ħ
      have hsum : ∑ k ∈ Finset.range N, c * f k x * ħ ^ k =
          c * ∑ k ∈ Finset.range N, f k x * ħ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum]
      ring
    rw [hrewrite]
    exact (hasymp x hx N).const_mul_left c

/-- Non-vacuity witness for `HasPiecewiseWKBAsymptotics`: for $T(x, \hbar) = \frac{1}{2}(e^\hbar +
e^{-\hbar})$, the analytic function $\varphi(x, \hbar) = x$ solves the involutive $q$-difference
equation with exact WKB expansion $w = 0$, $f_0(x) = x$, $f_{k+1}(x) = 0$. -/
theorem hasPiecewiseWKBAsymptotics_linear_model (R : Set ℂ) (l : Filter ℂ) :
    HasPiecewiseWKBAsymptotics
      (fun _ ħ ↦ (Complex.exp ħ + Complex.exp (-ħ)) / 2) R l
      (fun _ ↦ 0) (fun k x ↦ if k = 0 then x else 0) := by
  refine ⟨fun x _ ↦ x, Filter.Eventually.of_forall fun _ ↦ analyticOnNhd_id, ?_, ?_⟩
  · intro x _
    refine Filter.Eventually.of_forall fun ħ ↦ ?_
    ring
  · intro x _ N
    cases N with
    | zero =>
      simp only [zero_div, neg_zero, Complex.exp_zero, one_mul, Finset.range_zero,
        Finset.sum_empty, sub_zero, pow_zero]
      exact Asymptotics.isBigO_const_one ℂ x l
    | succ n =>
      have hzero : (fun ħ : ℂ ↦ Complex.exp (-(0 / ħ)) * x -
          ∑ k ∈ Finset.range (n + 1), (if k = 0 then x else 0) * ħ ^ k) = 0 := by
        ext ħ
        simp
      rw [hzero]
      exact Asymptotics.isBigO_zero _ l

/-- Infinite family of Stokes line types generated at an intersection of $(+-, n)$ and $(-+, m)$:
$(+-, n + k(m+n))$, $(-+, m + k(m+n))$, and $(\pm\pm, (k+1)(m+n))$ for
$k \in \mathbb{Z}_{\ge 0}$. -/
def oppositeIntersectionFamily (n m : ℤ) : Set StokesLineLabel :=
  {L | ∃ k : ℕ,
    L = ⟨.plus, .minus, n + (k : ℤ) * (m + n)⟩ ∨
    L = ⟨.minus, .plus, m + (k : ℤ) * (m + n)⟩ ∨
    L = ⟨.plus, .plus, ((k : ℤ) + 1) * (m + n)⟩ ∨
    L = ⟨.minus, .minus, ((k : ℤ) + 1) * (m + n)⟩}

theorem oppositeIntersectionFamily_def (n m : ℤ) :
    oppositeIntersectionFamily n m =
      {L | ∃ k : ℕ,
        L = ⟨.plus, .minus, n + (k : ℤ) * (m + n)⟩ ∨
        L = ⟨.minus, .plus, m + (k : ℤ) * (m + n)⟩ ∨
        L = ⟨.plus, .plus, ((k : ℤ) + 1) * (m + n)⟩ ∨
        L = ⟨.minus, .minus, ((k : ℤ) + 1) * (m + n)⟩} := by rfl

theorem mem_oppositeIntersectionFamily_left (n m : ℤ) :
    StokesLineLabel.mk .plus .minus n ∈ oppositeIntersectionFamily n m :=
  ⟨0, Or.inl (by simp)⟩

theorem mem_oppositeIntersectionFamily_right (n m : ℤ) :
    StokesLineLabel.mk .minus .plus m ∈ oppositeIntersectionFamily n m :=
  ⟨0, Or.inr (Or.inl (by simp))⟩

/-- Whenever $(+-, n)$ and $(-+, m)$ are not opposite (i.e. $m + n \neq 0$), their intersection
generates infinitely many distinct Stokes line types. -/
theorem infinite_oppositeIntersectionFamily {n m : ℤ} (hmn : m + n ≠ 0) :
    (oppositeIntersectionFamily n m).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ StokesLineLabel.mk .plus .minus (n + (k : ℤ) * (m + n))) ?_ ?_
  · intro k₁ k₂ h
    have hshift := congrArg StokesLineLabel.shift h
    simp only at hshift
    have hmul : (k₁ : ℤ) * (m + n) = (k₂ : ℤ) * (m + n) := by linarith
    exact Int.ofNat.inj (mul_right_cancel₀ hmn hmul)
  · intro k
    exact ⟨k, Or.inl rfl⟩

/-- Set of Stokes line types generated at a mutual intersection of two Stokes lines of labels
`L₁` and `L₂`. -/
def generatedStokesLines (L₁ L₂ : StokesLineLabel) : Set StokesLineLabel :=
  match L₁.fromSheet, L₁.toSheet, L₂.fromSheet, L₂.toSheet with
  | .plus, .minus, .minus, .plus => oppositeIntersectionFamily L₁.shift L₂.shift
  | .minus, .plus, .plus, .minus => oppositeIntersectionFamily L₂.shift L₁.shift
  | .plus, .minus, .plus, .plus | .plus, .minus, .minus, .minus =>
      {L | ∃ k : ℕ, 1 ≤ k ∧ L = ⟨.plus, .minus, (k : ℤ) * (L₁.shift + L₂.shift)⟩}
  | .minus, .plus, .plus, .plus | .minus, .plus, .minus, .minus =>
      {L | ∃ k : ℕ, 1 ≤ k ∧ L = ⟨.minus, .plus, (k : ℤ) * (L₁.shift + L₂.shift)⟩}
  | .plus, .plus, .plus, .minus | .minus, .minus, .plus, .minus =>
      {L | ∃ k : ℕ, 1 ≤ k ∧ L = ⟨.plus, .minus, (k : ℤ) * (L₁.shift + L₂.shift)⟩}
  | .plus, .plus, .minus, .plus | .minus, .minus, .minus, .plus =>
      {L | ∃ k : ℕ, 1 ≤ k ∧ L = ⟨.minus, .plus, (k : ℤ) * (L₁.shift + L₂.shift)⟩}
  | _, _, _, _ => ∅

theorem generatedStokesLines_comm (L₁ L₂ : StokesLineLabel) :
    generatedStokesLines L₁ L₂ = generatedStokesLines L₂ L₁ := by
  rcases L₁ with ⟨a₁, b₁, n₁⟩
  rcases L₂ with ⟨a₂, b₂, n₂⟩
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [generatedStokesLines, add_comm]

theorem generatedStokesLines_opposite_sheets (n m : ℤ) :
    generatedStokesLines ⟨.plus, .minus, n⟩ ⟨.minus, .plus, m⟩ =
      oppositeIntersectionFamily n m := by rfl

theorem generatedStokesLines_same_offDiagonal (s : SheetSign) (n m : ℤ) :
    generatedStokesLines ⟨s, s.flip, n⟩ ⟨s, s.flip, m⟩ = ∅ := by
  cases s <;> rfl

theorem generatedStokesLines_offDiagonal_diagonal (s t : SheetSign) (n m : ℤ) :
    generatedStokesLines ⟨s, s.flip, n⟩ ⟨t, t, m⟩ =
      {L | ∃ k : ℕ, 1 ≤ k ∧ L = ⟨s, s.flip, (k : ℤ) * (n + m)⟩} := by
  cases s <;> cases t <;> rfl

/-- An allowed intersection of $(+-, n)$ and $(-+, m)$ generates infinitely many Stokes lines. -/
theorem infinite_generatedStokesLines_of_opposite_sheets {n m : ℤ}
    (h : (StokesLineLabel.mk .plus .minus n).canIntersect ⟨.minus, .plus, m⟩) :
    (generatedStokesLines ⟨.plus, .minus, n⟩ ⟨.minus, .plus, m⟩).Infinite := by
  rw [generatedStokesLines_opposite_sheets]
  exact infinite_oppositeIntersectionFamily
    ((StokesLineLabel.canIntersect_opposite_offDiag_iff n m).1 h)

end Papers.arxiv_2406_00175

end
