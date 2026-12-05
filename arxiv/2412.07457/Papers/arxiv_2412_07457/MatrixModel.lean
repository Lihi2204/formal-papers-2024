module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian L Burrows, "Solutions of
   time-dependent Schrodinger equations for model non-Hermitian quantum mechanical systems",
   arXiv:2412.07457 (v1), https://arxiv.org/abs/2412.07457. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.MetricAmended
public import PaperLib.LinearAlgebra.Matrix.ConjugateSymmetric
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Two-Dimensional Non-Hermitian Matrix Model and Dyson Transformation

Formalizes Section 2 (equations (1)--(10)) of Burrows (`arXiv:2412.07457v1`) for
`modelHamiltonian μ = [[1 - I, μ], [μ, 1 + I]]` under standard Lean axioms, reusing
`Matrix.IsConjPermInvariant` and `InnerProductSpace.MetricAmended`.
-/

public section

namespace Papers.arxiv_2412_07457

noncomputable section

open scoped Matrix InnerProductSpace

/-! ### 1. Model Non-Hermitian Hamiltonian -/

/-- The `2 × 2` non-Hermitian model Hamiltonian `[[1 - I, μ], [μ, 1 + I]]` for `μ : ℝ`. -/
def modelHamiltonian (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 - Complex.I else 1 + Complex.I) else (μ : ℂ)

theorem modelHamiltonian_def (μ : ℝ) : modelHamiltonian μ = Matrix.of fun i j ↦
    if i = j then (if i = 0 then 1 - Complex.I else 1 + Complex.I) else (μ : ℂ) := by
  rw [modelHamiltonian]
theorem modelHamiltonian_apply (μ : ℝ) (i j : Fin 2) : modelHamiltonian μ i j =
    if i = j then (if i = 0 then 1 - Complex.I else 1 + Complex.I) else (μ : ℂ) := by
  rw [modelHamiltonian]; rfl
@[simp] theorem modelHamiltonian_apply_zero_zero (μ : ℝ) :
    modelHamiltonian μ 0 0 = 1 - Complex.I := by simp [modelHamiltonian_apply]
@[simp] theorem modelHamiltonian_apply_zero_one (μ : ℝ) :
    modelHamiltonian μ 0 1 = (μ : ℂ) := by simp [modelHamiltonian_apply]
@[simp] theorem modelHamiltonian_apply_one_zero (μ : ℝ) :
    modelHamiltonian μ 1 0 = (μ : ℂ) := by simp [modelHamiltonian_apply]
@[simp] theorem modelHamiltonian_apply_one_one (μ : ℝ) :
    modelHamiltonian μ 1 1 = 1 + Complex.I := by simp [modelHamiltonian_apply]

theorem modelHamiltonian_isSymm (μ : ℝ) : (modelHamiltonian μ).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem modelHamiltonian_not_isHermitian (μ : ℝ) : ¬ (modelHamiltonian μ).IsHermitian := by
  intro h; have him := congrArg Complex.im (h.apply 0 0); simp at him; norm_num at him

theorem modelHamiltonian_isConjPermInvariant (μ : ℝ) :
    Matrix.IsConjPermInvariant (Equiv.swap (0 : Fin 2) 1) (modelHamiltonian μ) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

theorem modelHamiltonian_charpoly (μ : ℝ) :
    (modelHamiltonian μ).charpoly =
      (Polynomial.X - 1) ^ 2 - Polynomial.C (((μ ^ 2 - 1 : ℝ) : ℂ)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
    modelHamiltonian_apply_zero_zero, modelHamiltonian_apply_zero_one,
    modelHamiltonian_apply_one_zero, modelHamiltonian_apply_one_one, neg_mul_neg]
  have hprod : (1 - Complex.I) * (1 + Complex.I) = 2 := by linear_combination -Complex.I_sq
  have hsum : (1 - Complex.I) + (1 + Complex.I) = 2 := by ring
  have hsq : ((μ ^ 2 - 1 : ℝ) : ℂ) = (μ : ℂ) * (μ : ℂ) - 1 := by push_cast; ring
  calc (Polynomial.X - Polynomial.C (1 - Complex.I)) *
          (Polynomial.X - Polynomial.C (1 + Complex.I)) -
        Polynomial.C (μ : ℂ) * Polynomial.C (μ : ℂ)
      = Polynomial.X ^ 2 - Polynomial.C ((1 - Complex.I) + (1 + Complex.I)) * Polynomial.X +
          Polynomial.C ((1 - Complex.I) * (1 + Complex.I)) -
          Polynomial.C ((μ : ℂ) * (μ : ℂ)) := by simp only [map_add, map_mul]; ring
    _ = (Polynomial.X - 1) ^ 2 - Polynomial.C (((μ ^ 2 - 1 : ℝ) : ℂ)) := by
          rw [hsum, hprod, hsq, map_sub, map_mul, map_one]; simp only [map_ofNat]; ring

/-! ### 2. Eigenvalues, Eigenvectors, and Diagonalization -/

/-- Branch choice for `√(μ^2 - 1)` across `1 ≤ μ^2` (real) and `μ^2 < 1` (purely imaginary). -/
def eigenvalueGap (μ : ℝ) : ℂ :=
  if 1 ≤ μ ^ 2 then (Real.sqrt (μ ^ 2 - 1) : ℂ)
  else Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ)

theorem eigenvalueGap_def (μ : ℝ) : eigenvalueGap μ = if 1 ≤ μ ^ 2 then
    (Real.sqrt (μ ^ 2 - 1) : ℂ) else Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) := by
  rw [eigenvalueGap]
theorem eigenvalueGap_of_one_le_sq {μ : ℝ} (hμ : 1 ≤ μ ^ 2) :
    eigenvalueGap μ = (Real.sqrt (μ ^ 2 - 1) : ℂ) := by
  rw [eigenvalueGap, ite_eq_left_iff]; exact fun h ↦ absurd hμ h
theorem eigenvalueGap_of_sq_lt_one {μ : ℝ} (hμ : μ ^ 2 < 1) :
    eigenvalueGap μ = Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) := by
  rw [eigenvalueGap, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.mpr hμ)
@[simp] theorem eigenvalueGap_sq (μ : ℝ) : eigenvalueGap μ ^ 2 = ((μ ^ 2 - 1 : ℝ) : ℂ) := by
  by_cases hμ : 1 ≤ μ ^ 2
  · rw [eigenvalueGap_of_one_le_sq hμ]; norm_cast; exact Real.sq_sqrt (sub_nonneg.mpr hμ)
  · have hlt : μ ^ 2 < 1 := not_le.mp hμ
    rw [eigenvalueGap_of_sq_lt_one hlt, mul_pow, Complex.I_sq, neg_one_mul]
    norm_cast; rw [Real.sq_sqrt (sub_nonneg.mpr hlt.le), neg_sub]
@[simp] theorem eigenvalueGap_one : eigenvalueGap 1 = 0 := by
  rw [eigenvalueGap_of_one_le_sq (by norm_num)]; norm_num
@[simp] theorem eigenvalueGap_neg_one : eigenvalueGap (-1) = 0 := by
  rw [eigenvalueGap_of_one_le_sq (by norm_num)]; norm_num
theorem eigenvalueGap_eq_zero_iff {μ : ℝ} : eigenvalueGap μ = 0 ↔ μ ^ 2 = 1 :=
  ⟨fun h ↦ sub_eq_zero.mp (Complex.ofReal_eq_zero.mp (by rw [← eigenvalueGap_sq μ, h]; ring)),
   fun h ↦ sq_eq_zero_iff.mp (by rw [eigenvalueGap_sq, h]; norm_num)⟩
theorem eigenvalueGap_ne_zero {μ : ℝ} (hμ : μ ^ 2 ≠ 1) : eigenvalueGap μ ≠ 0 :=
  mt eigenvalueGap_eq_zero_iff.mp hμ

/-- First eigenvalue `λ₁ = 1 + √(μ^2 - 1)` of `modelHamiltonian μ`. -/
def eigenvaluePos (μ : ℝ) : ℂ := 1 + eigenvalueGap μ
/-- Second eigenvalue `λ₂ = 1 - √(μ^2 - 1)` of `modelHamiltonian μ`. -/
def eigenvalueNeg (μ : ℝ) : ℂ := 1 - eigenvalueGap μ

theorem eigenvaluePos_def (μ : ℝ) : eigenvaluePos μ = 1 + eigenvalueGap μ := by rw [eigenvaluePos]
theorem eigenvalueNeg_def (μ : ℝ) : eigenvalueNeg μ = 1 - eigenvalueGap μ := by rw [eigenvalueNeg]
@[simp] theorem eigenvaluePos_one : eigenvaluePos 1 = 1 := by simp [eigenvaluePos_def]
@[simp] theorem eigenvalueNeg_one : eigenvalueNeg 1 = 1 := by simp [eigenvalueNeg_def]
@[simp] theorem eigenvaluePos_neg_one : eigenvaluePos (-1) = 1 := by simp [eigenvaluePos_def]
@[simp] theorem eigenvalueNeg_neg_one : eigenvalueNeg (-1) = 1 := by simp [eigenvalueNeg_def]
theorem eigenvaluePos_of_one_le_sq {μ : ℝ} (hμ : 1 ≤ μ ^ 2) :
    eigenvaluePos μ = ((1 + Real.sqrt (μ ^ 2 - 1) : ℝ) : ℂ) := by
  rw [eigenvaluePos_def, eigenvalueGap_of_one_le_sq hμ]; push_cast; rfl
theorem eigenvalueNeg_of_one_le_sq {μ : ℝ} (hμ : 1 ≤ μ ^ 2) :
    eigenvalueNeg μ = ((1 - Real.sqrt (μ ^ 2 - 1) : ℝ) : ℂ) := by
  rw [eigenvalueNeg_def, eigenvalueGap_of_one_le_sq hμ]; push_cast; rfl
theorem eigenvaluePos_im_of_one_le_sq {μ : ℝ} (hμ : 1 ≤ μ ^ 2) : (eigenvaluePos μ).im = 0 := by
  rw [eigenvaluePos_of_one_le_sq hμ, Complex.ofReal_im]
theorem eigenvalueNeg_im_of_one_le_sq {μ : ℝ} (hμ : 1 ≤ μ ^ 2) : (eigenvalueNeg μ).im = 0 := by
  rw [eigenvalueNeg_of_one_le_sq hμ, Complex.ofReal_im]
theorem eigenvaluePos_of_sq_lt_one {μ : ℝ} (hμ : μ ^ 2 < 1) :
    eigenvaluePos μ = 1 + Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) := by
  rw [eigenvaluePos_def, eigenvalueGap_of_sq_lt_one hμ]
theorem eigenvalueNeg_of_sq_lt_one {μ : ℝ} (hμ : μ ^ 2 < 1) :
    eigenvalueNeg μ = 1 - Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ) := by
  rw [eigenvalueNeg_def, eigenvalueGap_of_sq_lt_one hμ]
theorem eigenvaluePos_re_of_sq_lt_one {μ : ℝ} (hμ : μ ^ 2 < 1) : (eigenvaluePos μ).re = 1 := by
  rw [eigenvaluePos_of_sq_lt_one hμ]; simp
theorem eigenvalueNeg_re_of_sq_lt_one {μ : ℝ} (hμ : μ ^ 2 < 1) : (eigenvalueNeg μ).re = 1 := by
  rw [eigenvalueNeg_of_sq_lt_one hμ]; simp
theorem eigenvaluePos_im_of_sq_lt_one {μ : ℝ} (hμ : μ ^ 2 < 1) :
    (eigenvaluePos μ).im = Real.sqrt (1 - μ ^ 2) := by rw [eigenvaluePos_of_sq_lt_one hμ]; simp
theorem eigenvalueNeg_im_of_sq_lt_one {μ : ℝ} (hμ : μ ^ 2 < 1) :
    (eigenvalueNeg μ).im = -Real.sqrt (1 - μ ^ 2) := by rw [eigenvalueNeg_of_sq_lt_one hμ]; simp
theorem eigenvaluePos_isRoot (μ : ℝ) :
    (modelHamiltonian μ).charpoly.IsRoot (eigenvaluePos μ) := by
  rw [Polynomial.IsRoot, modelHamiltonian_charpoly]; simp [eigenvaluePos_def]
theorem eigenvalueNeg_isRoot (μ : ℝ) :
    (modelHamiltonian μ).charpoly.IsRoot (eigenvalueNeg μ) := by
  rw [Polynomial.IsRoot, modelHamiltonian_charpoly]; simp [eigenvalueNeg_def]

/-- Eigenvector `u₁ = [μ, λ₁ - 1 + I]ᵀ` corresponding to `eigenvaluePos μ`. -/
def eigenvecPos (μ : ℝ) : Fin 2 → ℂ := ![(μ : ℂ), eigenvaluePos μ - 1 + Complex.I]
/-- Eigenvector `u₂ = [μ, λ₂ - 1 + I]ᵀ` corresponding to `eigenvalueNeg μ`. -/
def eigenvecNeg (μ : ℝ) : Fin 2 → ℂ := ![(μ : ℂ), eigenvalueNeg μ - 1 + Complex.I]

theorem eigenvecPos_def (μ : ℝ) :
    eigenvecPos μ = ![(μ : ℂ), eigenvaluePos μ - 1 + Complex.I] := by rw [eigenvecPos]
theorem eigenvecNeg_def (μ : ℝ) :
    eigenvecNeg μ = ![(μ : ℂ), eigenvalueNeg μ - 1 + Complex.I] := by rw [eigenvecNeg]
@[simp] theorem eigenvecPos_zero (μ : ℝ) : eigenvecPos μ 0 = (μ : ℂ) := by rw [eigenvecPos]; rfl
@[simp] theorem eigenvecPos_one (μ : ℝ) :
    eigenvecPos μ 1 = eigenvaluePos μ - 1 + Complex.I := by rw [eigenvecPos]; rfl
@[simp] theorem eigenvecNeg_zero (μ : ℝ) : eigenvecNeg μ 0 = (μ : ℂ) := by rw [eigenvecNeg]; rfl
@[simp] theorem eigenvecNeg_one (μ : ℝ) :
    eigenvecNeg μ 1 = eigenvalueNeg μ - 1 + Complex.I := by rw [eigenvecNeg]; rfl

private lemma mulVec_eigenvec_aux {μ : ℝ} {lam : ℂ}
    (hlam : (lam - 1) ^ 2 = ((μ ^ 2 - 1 : ℝ) : ℂ)) :
    modelHamiltonian μ *ᵥ ![(μ : ℂ), lam - 1 + Complex.I] =
      lam • ![(μ : ℂ), lam - 1 + Complex.I] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, modelHamiltonian_apply_one_zero,
      modelHamiltonian_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
      smul_eq_mul]
    push_cast at hlam; linear_combination Complex.I_sq - hlam

theorem modelHamiltonian_mulVec_eigenvecPos (μ : ℝ) :
    modelHamiltonian μ *ᵥ eigenvecPos μ = eigenvaluePos μ • eigenvecPos μ := by
  rw [eigenvecPos_def]
  exact mulVec_eigenvec_aux (by simp [eigenvaluePos_def])

theorem modelHamiltonian_mulVec_eigenvecNeg (μ : ℝ) :
    modelHamiltonian μ *ᵥ eigenvecNeg μ = eigenvalueNeg μ • eigenvecNeg μ := by
  rw [eigenvecNeg_def]
  exact mulVec_eigenvec_aux (by simp [eigenvalueNeg_def])

/-- Column matrix `U` with columns `eigenvecPos μ` and `eigenvecNeg μ`. -/
def eigenvecMatrix (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if j = 0 then eigenvecPos μ i else eigenvecNeg μ i

theorem eigenvecMatrix_def (μ : ℝ) : eigenvecMatrix μ =
    Matrix.of fun i j ↦ if j = 0 then eigenvecPos μ i else eigenvecNeg μ i := by
  rw [eigenvecMatrix]
theorem eigenvecMatrix_apply (μ : ℝ) (i j : Fin 2) :
    eigenvecMatrix μ i j = if j = 0 then eigenvecPos μ i else eigenvecNeg μ i := by
  rw [eigenvecMatrix]; rfl
@[simp] theorem eigenvecMatrix_apply_zero (μ : ℝ) (i : Fin 2) :
    eigenvecMatrix μ i 0 = eigenvecPos μ i := by simp [eigenvecMatrix_apply]
@[simp] theorem eigenvecMatrix_apply_one (μ : ℝ) (i : Fin 2) :
    eigenvecMatrix μ i 1 = eigenvecNeg μ i := by simp [eigenvecMatrix_apply]

theorem eigenvecMatrix_det (μ : ℝ) : (eigenvecMatrix μ).det = -2 * (μ : ℂ) * eigenvalueGap μ := by
  rw [Matrix.det_fin_two]; simp [eigenvaluePos_def, eigenvalueNeg_def]; ring

theorem eigenvecMatrix_det_ne_zero {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ^ 2 ≠ 1) :
    (eigenvecMatrix μ).det ≠ 0 := by
  rw [eigenvecMatrix_det]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hμ0))
    (eigenvalueGap_ne_zero hμ1)

theorem eigenvecMatrix_isUnit {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ^ 2 ≠ 1) :
    IsUnit (eigenvecMatrix μ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (eigenvecMatrix_det_ne_zero hμ0 hμ1))

theorem modelHamiltonian_mul_eigenvecMatrix (μ : ℝ) :
    modelHamiltonian μ * eigenvecMatrix μ =
      eigenvecMatrix μ * Matrix.diagonal ![eigenvaluePos μ, eigenvalueNeg μ] := by
  ext i j; fin_cases j
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_diagonal,
      mul_comm] using congrFun (modelHamiltonian_mulVec_eigenvecPos μ) i
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_diagonal,
      mul_comm] using congrFun (modelHamiltonian_mulVec_eigenvecNeg μ) i

theorem eigenvecMatrix_diagonalization {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ^ 2 ≠ 1) :
    (eigenvecMatrix μ)⁻¹ * modelHamiltonian μ * eigenvecMatrix μ =
      Matrix.diagonal ![eigenvaluePos μ, eigenvalueNeg μ] := by
  have hdet : IsUnit (eigenvecMatrix μ).det := Ne.isUnit (eigenvecMatrix_det_ne_zero hμ0 hμ1)
  rw [Matrix.mul_assoc, modelHamiltonian_mul_eigenvecMatrix,
    Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

/-! ### 3. Time-Dependent Schrödinger ODE, General Solution, and Stationary States -/

/-- A function `ψ : ℝ → Fin 2 → ℂ` solves `i ψ'(t) = H ψ(t)` with initial value `ψ 0 = ψ₀`. -/
def IsSchrodingerSol (H : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℝ → Fin 2 → ℂ)
    (ψ₀ : Fin 2 → ℂ) : Prop :=
  ψ 0 = ψ₀ ∧ ∀ t : ℝ, HasDerivAt ψ (-Complex.I • (H *ᵥ ψ t)) t

theorem IsSchrodingerSol_def (H : Matrix (Fin 2) (Fin 2) ℂ) (ψ : ℝ → Fin 2 → ℂ)
    (ψ₀ : Fin 2 → ℂ) : IsSchrodingerSol H ψ ψ₀ ↔
      ψ 0 = ψ₀ ∧ ∀ t : ℝ, HasDerivAt ψ (-Complex.I • (H *ᵥ ψ t)) t := by rw [IsSchrodingerSol]
@[simp] theorem isSchrodingerSol_iff {H : Matrix (Fin 2) (Fin 2) ℂ} {ψ : ℝ → Fin 2 → ℂ}
    {ψ₀ : Fin 2 → ℂ} : IsSchrodingerSol H ψ ψ₀ ↔
      ψ 0 = ψ₀ ∧ ∀ t : ℝ, HasDerivAt ψ (-Complex.I • (H *ᵥ ψ t)) t := by rw [IsSchrodingerSol]
theorem IsSchrodingerSol.init {H : Matrix (Fin 2) (Fin 2) ℂ} {ψ : ℝ → Fin 2 → ℂ}
    {ψ₀ : Fin 2 → ℂ} (h : IsSchrodingerSol H ψ ψ₀) : ψ 0 = ψ₀ := (isSchrodingerSol_iff.mp h).1
theorem IsSchrodingerSol.hasDerivAt {H : Matrix (Fin 2) (Fin 2) ℂ} {ψ : ℝ → Fin 2 → ℂ}
    {ψ₀ : Fin 2 → ℂ} (h : IsSchrodingerSol H ψ ψ₀) (t : ℝ) :
    HasDerivAt ψ (-Complex.I • (H *ᵥ ψ t)) t := (isSchrodingerSol_iff.mp h).2 t
theorem IsSchrodingerSol.differentiable {H : Matrix (Fin 2) (Fin 2) ℂ} {ψ : ℝ → Fin 2 → ℂ}
    {ψ₀ : Fin 2 → ℂ} (h : IsSchrodingerSol H ψ ψ₀) : Differentiable ℝ ψ :=
  fun t ↦ (h.hasDerivAt t).differentiableAt

private lemma I_smul_eq_iff (v w : Fin 2 → ℂ) : Complex.I • v = w ↔ v = (-Complex.I) • w :=
  ⟨fun h ↦ by calc v = (-(Complex.I * Complex.I)) • v := by simp
    _ = (-Complex.I) • (Complex.I • v) := by rw [smul_smul]; ring_nf
    _ = (-Complex.I) • w := by rw [h],
   fun h ↦ by calc Complex.I • v = Complex.I • ((-Complex.I) • w) := by rw [h]
    _ = (-(Complex.I * Complex.I)) • w := by rw [smul_smul]; ring_nf
    _ = w := by simp⟩

theorem IsSchrodingerSol.I_smul_deriv {H : Matrix (Fin 2) (Fin 2) ℂ} {ψ : ℝ → Fin 2 → ℂ}
    {ψ₀ : Fin 2 → ℂ} (h : IsSchrodingerSol H ψ ψ₀) (t : ℝ) :
    Complex.I • deriv ψ t = H *ᵥ ψ t := by
  rw [(h.hasDerivAt t).deriv]; exact (I_smul_eq_iff _ _).mpr rfl

theorem isSchrodingerSol_iff_differentiable_and_I_smul_deriv (H : Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ℝ → Fin 2 → ℂ) (ψ₀ : Fin 2 → ℂ) : IsSchrodingerSol H ψ ψ₀ ↔
      ψ 0 = ψ₀ ∧ Differentiable ℝ ψ ∧ ∀ t : ℝ, Complex.I • deriv ψ t = H *ᵥ ψ t := by
  refine ⟨fun h ↦ ⟨h.init, h.differentiable, h.I_smul_deriv⟩, fun ⟨h0, hdiff, hode⟩ ↦ ?_⟩
  refine isSchrodingerSol_iff.mpr ⟨h0, fun t ↦ ?_⟩
  rw [← (I_smul_eq_iff (deriv ψ t) (H *ᵥ ψ t)).mp (hode t)]; exact (hdiff t).hasDerivAt

/-- General eigenvector-basis solution `A e^{-i λ₁ t} u₁ + B e^{-i λ₂ t} u₂` (equation (2)). -/
def generalBasisSol (μ : ℝ) (A B : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  (A * Complex.exp (-Complex.I * eigenvaluePos μ * (t : ℂ))) • eigenvecPos μ +
    (B * Complex.exp (-Complex.I * eigenvalueNeg μ * (t : ℂ))) • eigenvecNeg μ

theorem generalBasisSol_def (μ : ℝ) (A B : ℂ) : generalBasisSol μ A B = fun t : ℝ ↦
    (A * Complex.exp (-Complex.I * eigenvaluePos μ * (t : ℂ))) • eigenvecPos μ +
      (B * Complex.exp (-Complex.I * eigenvalueNeg μ * (t : ℂ))) • eigenvecNeg μ := by
  ext t i; rw [generalBasisSol]
@[simp] theorem generalBasisSol_apply (μ : ℝ) (A B : ℂ) (t : ℝ) : generalBasisSol μ A B t =
    (A * Complex.exp (-Complex.I * eigenvaluePos μ * (t : ℂ))) • eigenvecPos μ +
      (B * Complex.exp (-Complex.I * eigenvalueNeg μ * (t : ℂ))) • eigenvecNeg μ := by
  rw [generalBasisSol]
theorem generalBasisSol_zero (μ : ℝ) (A B : ℂ) :
    generalBasisSol μ A B 0 = A • eigenvecPos μ + B • eigenvecNeg μ := by simp

private lemma hasDerivAt_exp_neg_I_mul (lam : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * lam * (s : ℂ)))
      (Complex.exp (-Complex.I * lam * (t : ℂ)) * (-Complex.I * lam)) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  exact (by simpa using ht.const_mul (-Complex.I * lam) :
    HasDerivAt (fun s : ℝ ↦ -Complex.I * lam * (s : ℂ)) (-Complex.I * lam) t).cexp

theorem isSchrodingerSol_generalBasisSol (μ : ℝ) (A B : ℂ) :
    IsSchrodingerSol (modelHamiltonian μ) (generalBasisSol μ A B)
      (A • eigenvecPos μ + B • eigenvecNeg μ) := by
  rw [isSchrodingerSol_iff]; refine ⟨generalBasisSol_zero μ A B, fun t ↦ ?_⟩
  have h1 := ((hasDerivAt_exp_neg_I_mul (eigenvaluePos μ) t).const_mul A).smul_const
    (eigenvecPos μ)
  have h2 := ((hasDerivAt_exp_neg_I_mul (eigenvalueNeg μ) t).const_mul B).smul_const
    (eigenvecNeg μ)
  rw [generalBasisSol_def]; convert h1.add h2 using 1
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, modelHamiltonian_mulVec_eigenvecPos,
    modelHamiltonian_mulVec_eigenvecNeg, smul_add, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Counterexample showing the literal equation `(2)` typo (`u₁` in the second term) fails to
solve the Schrödinger ODE (`μ = 2, A = 0, B = 1`). -/
theorem generalBasisSol_literal_not_isSchrodingerSol :
    let ψ_lit : ℝ → Fin 2 → ℂ :=
      fun t ↦ Complex.exp (-Complex.I * eigenvalueNeg 2 * (t : ℂ)) • eigenvecPos 2
    ¬ IsSchrodingerSol (modelHamiltonian 2) ψ_lit (eigenvecPos 2) := by
  intro ψ_lit hsol; have h0 := hsol.I_smul_deriv 0
  have hd : HasDerivAt ψ_lit ((-Complex.I * eigenvalueNeg 2) • eigenvecPos 2) 0 := by
    simpa [ψ_lit] using (hasDerivAt_exp_neg_I_mul (eigenvalueNeg 2) 0).smul_const (eigenvecPos 2)
  rw [hd.deriv, show modelHamiltonian 2 *ᵥ ψ_lit 0 = eigenvaluePos 2 • eigenvecPos 2 by
    simpa [ψ_lit] using modelHamiltonian_mulVec_eigenvecPos 2, I_smul_eq_iff] at h0
  have hcoord := congrFun h0 0
  simp only [Pi.smul_apply, smul_eq_mul, eigenvecPos_zero] at hcoord
  have heig : eigenvalueNeg 2 = eigenvaluePos 2 :=
    mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
      (mul_right_cancel₀ (by norm_num : ((2 : ℝ) : ℂ) ≠ 0) (by linear_combination hcoord))
  have hgap : eigenvalueGap 2 = 0 := by
    have : 1 - eigenvalueGap 2 = 1 + eigenvalueGap 2 := heig; linear_combination -this / 2
  exact eigenvalueGap_ne_zero (by norm_num) hgap

theorem existsUnique_basis_coeff {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ^ 2 ≠ 1) (ψ₀ : Fin 2 → ℂ) :
    ∃! p : ℂ × ℂ, p.1 • eigenvecPos μ + p.2 • eigenvecNeg μ = ψ₀ := by
  have hdet : IsUnit (eigenvecMatrix μ).det := Ne.isUnit (eigenvecMatrix_det_ne_zero hμ0 hμ1)
  let c : Fin 2 → ℂ := (eigenvecMatrix μ)⁻¹ *ᵥ ψ₀
  have hmul_eq : ∀ a b : ℂ,
      eigenvecMatrix μ *ᵥ ![a, b] = a • eigenvecPos μ + b • eigenvecNeg μ := fun a b ↦ by
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  refine ⟨(c 0, c 1), ?_, fun ⟨a, b⟩ hab ↦ ?_⟩
  · dsimp only; have hc : ![c 0, c 1] = c := by ext i; fin_cases i <;> rfl
    rw [← hmul_eq (c 0) (c 1), hc]
    change eigenvecMatrix μ *ᵥ ((eigenvecMatrix μ)⁻¹ *ᵥ ψ₀) = ψ₀
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · have hvec : ![a, b] = c := by
      calc ![a, b] = (eigenvecMatrix μ)⁻¹ *ᵥ (eigenvecMatrix μ *ᵥ ![a, b]) := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        _ = (eigenvecMatrix μ)⁻¹ *ᵥ ψ₀ := by rw [hmul_eq, hab]
    exact Prod.ext (congrFun hvec 0) (congrFun hvec 1)

private lemma sol_coord_exp {f : ℝ → ℂ} {lam : ℂ}
    (hf : ∀ t, HasDerivAt f (-Complex.I * lam * f t) t) (t : ℝ) :
    f t = Complex.exp (-Complex.I * lam * (t : ℂ)) * f 0 := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * lam * (s : ℂ)) * f s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * lam * (u : ℂ)))
        (Complex.exp (Complex.I * lam * (s : ℂ)) * (Complex.I * lam)) s := by
      simpa [neg_neg] using hasDerivAt_exp_neg_I_mul (-lam) s
    convert hexp.mul (hf s) using 1; ring
  have h0 : g t = f 0 := by
    simpa [g] using is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
      (fun s ↦ (hg s).deriv) t 0
  calc f t = Complex.exp (-Complex.I * lam * (t : ℂ)) * g t := by
        simp only [g, ← mul_assoc, ← Complex.exp_add]
        have : -Complex.I * lam * (t : ℂ) + Complex.I * lam * (t : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    _ = Complex.exp (-Complex.I * lam * (t : ℂ)) * f 0 := by rw [h0]

theorem eq_generalBasisSol_of_isSchrodingerSol {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ^ 2 ≠ 1)
    {ψ : ℝ → Fin 2 → ℂ} {ψ₀ : Fin 2 → ℂ} (hψ : IsSchrodingerSol (modelHamiltonian μ) ψ ψ₀) :
    ψ = generalBasisSol μ
      (((eigenvecMatrix μ)⁻¹ *ᵥ ψ₀) 0) (((eigenvecMatrix μ)⁻¹ *ᵥ ψ₀) 1) := by
  have hdet : IsUnit (eigenvecMatrix μ).det := Ne.isUnit (eigenvecMatrix_det_ne_zero hμ0 hμ1)
  let Uinv := (eigenvecMatrix μ)⁻¹; let φ : ℝ → Fin 2 → ℂ := fun t ↦ Uinv *ᵥ ψ t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (-Complex.I • (Matrix.diagonal ![eigenvaluePos μ, eigenvalueNeg μ] *ᵥ φ t)) t := by
    intro t
    have hcomp : HasDerivAt (fun s ↦ Uinv *ᵥ ψ s)
        (Uinv *ᵥ (-Complex.I • (modelHamiltonian μ *ᵥ ψ t))) t := by
      rw [hasDerivAt_pi]; intro i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((hasDerivAt_pi.mp (hψ.hasDerivAt t) 0).const_mul (Uinv i 0)).add
        ((hasDerivAt_pi.mp (hψ.hasDerivAt t) 1).const_mul (Uinv i 1))
    have hdiag : Uinv * modelHamiltonian μ =
        Matrix.diagonal ![eigenvaluePos μ, eigenvalueNeg μ] * Uinv := by
      rw [← eigenvecMatrix_diagonalization hμ0 hμ1, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    convert hcomp using 1
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← hdiag, ← Matrix.mulVec_mulVec]
  have hφ_k : ∀ k : Fin 2, ∀ t, φ t k =
      Complex.exp (-Complex.I * ![eigenvaluePos μ, eigenvalueNeg μ] k * (t : ℂ)) *
        (Uinv *ᵥ ψ₀) k := fun k t ↦ by
    have h := sol_coord_exp (fun s ↦ by
      simpa [Matrix.mulVec_diagonal, mul_assoc] using hasDerivAt_pi.mp (hφ_deriv s) k) t
    simpa [φ, hψ.init] using h
  funext t
  have hrec : ψ t = eigenvecMatrix μ *ᵥ φ t := by
    simp only [φ, Uinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [hrec]; ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, generalBasisSol_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, eigenvecMatrix_apply_zero, eigenvecMatrix_apply_one,
    hφ_k 0 t, hφ_k 1 t, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem isSchrodingerSol_unique_of_eq {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ^ 2 ≠ 1)
    {ψ φ : ℝ → Fin 2 → ℂ} {ψ₀ : Fin 2 → ℂ}
    (hψ : IsSchrodingerSol (modelHamiltonian μ) ψ ψ₀)
    (hφ : IsSchrodingerSol (modelHamiltonian μ) φ ψ₀) : ψ = φ :=
  (eq_generalBasisSol_of_isSchrodingerSol hμ0 hμ1 hψ).trans
    (eq_generalBasisSol_of_isSchrodingerSol hμ0 hμ1 hφ).symm

theorem existsUnique_isSchrodingerSol {μ : ℝ} (hμ0 : μ ≠ 0) (hμ1 : μ ^ 2 ≠ 1) (ψ₀ : Fin 2 → ℂ) :
    ∃! ψ : ℝ → Fin 2 → ℂ, IsSchrodingerSol (modelHamiltonian μ) ψ ψ₀ := by
  obtain ⟨⟨A, B⟩, hAB, _⟩ := existsUnique_basis_coeff hμ0 hμ1 ψ₀
  refine ⟨generalBasisSol μ A B, by simpa [hAB] using isSchrodingerSol_generalBasisSol μ A B,
    fun φ hφ ↦ isSchrodingerSol_unique_of_eq hμ0 hμ1 hφ
      (by simpa [hAB] using isSchrodingerSol_generalBasisSol μ A B)⟩

private lemma norm_cexp_neg_I_mul_of_im_zero {lam : ℂ} (hlam : lam.im = 0) (t : ℝ) :
    ‖Complex.exp (-Complex.I * lam * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (-Complex.I * lam * (t : ℂ)).re = 0 by simp [hlam], Real.exp_zero]

theorem norm_sq_generalBasisSol_const_of_one_le_sq {μ : ℝ} (hμ : 1 ≤ μ ^ 2) {A B : ℂ}
    (hAB : A = 0 ∨ B = 0) (t : ℝ) :
    ‖WithLp.toLp 2 (generalBasisSol μ A B t)‖ ^ 2 =
      ‖WithLp.toLp 2 (generalBasisSol μ A B 0)‖ ^ 2 := by
  rcases hAB with rfl | rfl
  · simp only [generalBasisSol_apply, zero_mul, zero_smul, zero_add, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, WithLp.toLp_smul, norm_smul, norm_mul,
      norm_cexp_neg_I_mul_of_im_zero (eigenvalueNeg_im_of_one_le_sq hμ) t]
  · simp only [generalBasisSol_apply, zero_mul, zero_smul, add_zero, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one, WithLp.toLp_smul, norm_smul, norm_mul,
      norm_cexp_neg_I_mul_of_im_zero (eigenvaluePos_im_of_one_le_sq hμ) t]

/-- Counterexample to line 45: for `μ = 1 / 2`, `A = 1`, `B = 0`, `‖ψ(1)‖ ≠ ‖ψ(0)‖`. -/
theorem norm_generalBasisSol_ne_counterexample :
    ‖WithLp.toLp 2 (generalBasisSol (1 / 2) 1 0 1)‖ ≠
      ‖WithLp.toLp 2 (generalBasisSol (1 / 2) 1 0 0)‖ := by
  have hlt : ((1 / 2 : ℝ) ^ 2) < 1 := by norm_num
  have hexp_gt : 1 < ‖Complex.exp (-Complex.I * eigenvaluePos (1 / 2) * (1 : ℝ))‖ := by
    rw [Complex.norm_exp, eigenvaluePos_of_sq_lt_one hlt,
      show (-Complex.I * (1 + Complex.I * (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℂ)) *
        ((1 : ℝ) : ℂ)).re = Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) by simp, Real.one_lt_exp_iff]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < ‖WithLp.toLp 2 (eigenvecPos (1 / 2))‖ := norm_pos_iff.mpr fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp at h0
  simp only [generalBasisSol_apply, one_mul, zero_mul, zero_smul, add_zero, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_smul, WithLp.toLp_smul, norm_smul]
  exact ne_of_gt (lt_mul_of_one_lt_left hu_pos hexp_gt)

/-! ### 4. Time-Dependent Dyson Transformation and Metric-Amended Hilbert Space -/

/-- Time-dependent diagonal transformation matrix `η(t) = diag(r(t), s(t))`. -/
def dysonMatrix (r s : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![r t, s t]

theorem dysonMatrix_def (r s : ℝ → ℂ) (t : ℝ) :
    dysonMatrix r s t = Matrix.diagonal ![r t, s t] := by rw [dysonMatrix]
theorem dysonMatrix_apply (r s : ℝ → ℂ) (t : ℝ) (i j : Fin 2) :
    dysonMatrix r s t i j = Matrix.diagonal ![r t, s t] i j := by rw [dysonMatrix]
@[simp] theorem dysonMatrix_apply_zero_zero (r s : ℝ → ℂ) (t : ℝ) :
    dysonMatrix r s t 0 0 = r t := by simp [dysonMatrix_apply]
@[simp] theorem dysonMatrix_apply_one_one (r s : ℝ → ℂ) (t : ℝ) :
    dysonMatrix r s t 1 1 = s t := by simp [dysonMatrix_apply]

/-- Exact ODE equivalence under `ψ = η(t) φ` (equations (4)--(6)). -/
theorem dysonMatrix_ode_iff {r s r' s' : ℝ → ℂ} (hr : ∀ t, HasDerivAt r (r' t) t)
    (hs : ∀ t, HasDerivAt s (s' t) t) (hr0 : ∀ t, r t ≠ 0) (hs0 : ∀ t, s t ≠ 0)
    (lam₁ lam₂ : ℂ) {φ : ℝ → Fin 2 → ℂ} {t : ℝ} (hφ : DifferentiableAt ℝ φ t) :
    Complex.I • deriv (fun u ↦ dysonMatrix r s u *ᵥ φ u) t =
        Matrix.diagonal ![lam₁, lam₂] *ᵥ (dysonMatrix r s t *ᵥ φ t) ↔
      Complex.I • deriv φ t =
        Matrix.diagonal ![lam₁ - Complex.I * r' t / r t, lam₂ - Complex.I * s' t / s t] *ᵥ
          φ t := by
  have hprod : HasDerivAt (fun u ↦ dysonMatrix r s u *ᵥ φ u)
      ![r t * deriv φ t 0 + r' t * φ t 0, s t * deriv φ t 1 + s' t * φ t 1] t := by
    rw [hasDerivAt_pi, Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · simp only [dysonMatrix_def, Matrix.mulVec_diagonal, Matrix.cons_val_zero]
      convert (hr t).mul (hasDerivAt_pi.mp hφ.hasDerivAt 0) using 1; ring
    · simp only [dysonMatrix_def, Matrix.mulVec_diagonal, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      convert (hs t).mul (hasDerivAt_pi.mp hφ.hasDerivAt 1) using 1; ring
  rw [hprod.deriv]; simp only [funext_iff, Fin.forall_fin_two, Pi.smul_apply, smul_eq_mul,
    dysonMatrix_def, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hstep : ∀ {w w' z lam φ_i : ℂ}, w ≠ 0 →
      (Complex.I * (w * z + w' * φ_i) = lam * (w * φ_i) ↔
        Complex.I * z = (lam - Complex.I * w' / w) * φ_i) := fun {w w' z lam φ_i} hw ↦
    ⟨fun h ↦ mul_left_cancel₀ hw (by
      calc w * (Complex.I * z)
          = Complex.I * (w * z + w' * φ_i) - Complex.I * w' * φ_i := by ring
        _ = lam * (w * φ_i) - Complex.I * w' * φ_i := by rw [h]
        _ = w * ((lam - Complex.I * w' / w) * φ_i) := by field_simp [hw]),
     fun h ↦ by
      calc Complex.I * (w * z + w' * φ_i)
          = w * (Complex.I * z) + Complex.I * w' * φ_i := by ring
        _ = w * ((lam - Complex.I * w' / w) * φ_i) + Complex.I * w' * φ_i := by rw [h]
        _ = lam * (w * φ_i) := by field_simp [hw]; ring⟩
  exact and_congr (hstep (hr0 t)) (hstep (hs0 t))

theorem dysonMatrix_one_preserves_hamiltonian (lam₁ lam₂ : ℂ) (t : ℝ) :
    dysonMatrix (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) t = 1 ∧
      Matrix.diagonal ![lam₁ - Complex.I * 0 / 1, lam₂ - Complex.I * 0 / 1] =
        Matrix.diagonal ![lam₁, lam₂] :=
  ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [dysonMatrix_apply], by simp⟩

/-- Literal scaling `exp((t - τ) √(μ^2 - 1))` written at equation (8) of the source. -/
def dysonScaleLit (μ τ t : ℝ) : ℂ := Complex.exp (((t - τ : ℝ) : ℂ) * eigenvalueGap μ)

theorem dysonScaleLit_def (μ τ : ℝ) :
    dysonScaleLit μ τ = fun t ↦ Complex.exp (((t - τ : ℝ) : ℂ) * eigenvalueGap μ) := by
  ext t; rw [dysonScaleLit]
@[simp] theorem dysonScaleLit_apply (μ τ t : ℝ) :
    dysonScaleLit μ τ t = Complex.exp (((t - τ : ℝ) : ℂ) * eigenvalueGap μ) := by
  rw [dysonScaleLit]

theorem hasDerivAt_dysonScaleLit (μ τ t : ℝ) :
    HasDerivAt (dysonScaleLit μ τ) (dysonScaleLit μ τ t * eigenvalueGap μ) t := by
  rw [dysonScaleLit_def]
  have hsub : HasDerivAt (fun s : ℝ ↦ ((s - τ : ℝ) : ℂ)) (1 : ℂ) t := by
    simpa using ((hasDerivAt_id t).sub_const τ).ofReal_comp
  simpa using (hsub.mul_const (eigenvalueGap μ)).cexp

/-- Counterexample to lines 144--145 when `μ^2 < 1`: literal `dysonScaleLit` takes value `-I`
at `t₀ = τ - π / (2 √(1 - μ^2))` and fails to cancel the imaginary part of `eigenvaluePos μ`. -/
theorem dysonScaleLit_counterexample {μ : ℝ} (hμ : μ ^ 2 < 1) (τ : ℝ) :
    let t₀ := τ - Real.pi / (2 * Real.sqrt (1 - μ ^ 2))
    dysonScaleLit μ τ t₀ = -Complex.I ∧
      ¬ (0 < (dysonScaleLit μ τ t₀).re ∧ (dysonScaleLit μ τ t₀).im = 0) ∧
      ∀ t : ℝ,
        (eigenvaluePos μ -
          Complex.I * (dysonScaleLit μ τ t * eigenvalueGap μ) / dysonScaleLit μ τ t).im =
            Real.sqrt (1 - μ ^ 2) ∧
        (eigenvaluePos μ -
          Complex.I * (dysonScaleLit μ τ t * eigenvalueGap μ) / dysonScaleLit μ τ t).im ≠ 0 := by
  have hs_ne : Real.sqrt (1 - μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hμ)).ne'
  intro t₀
  have hval : dysonScaleLit μ τ t₀ = -Complex.I := by
    rw [dysonScaleLit_apply, eigenvalueGap_of_sq_lt_one hμ, show (((t₀ - τ : ℝ) : ℂ) *
      (Complex.I * (Real.sqrt (1 - μ ^ 2) : ℂ))) = (-Real.pi / 2 : ℂ) * Complex.I by
      dsimp only [t₀]; push_cast; field_simp [hs_ne]; ring]
    exact Complex.exp_neg_pi_div_two_mul_I
  refine ⟨hval, by rw [hval]; simp, fun t ↦ ?_⟩
  have hsimp : Complex.I * (dysonScaleLit μ τ t * eigenvalueGap μ) / dysonScaleLit μ τ t =
      Complex.I * eigenvalueGap μ := by field_simp [Complex.exp_ne_zero _]
  rw [hsimp, eigenvaluePos_of_sq_lt_one hμ, eigenvalueGap_of_sq_lt_one hμ, ← mul_assoc,
    Complex.I_mul_I, neg_one_mul]
  exact ⟨by simp, by simpa using hs_ne⟩

/-- Repaired real positive scaling `r(t) = exp((t - τ) √(1 - μ^2))` for `μ^2 < 1`. -/
def dysonScalePos (μ τ t : ℝ) : ℝ := Real.exp ((t - τ) * Real.sqrt (1 - μ ^ 2))
/-- Repaired real positive scaling `s(t) = exp(-(t - τ) √(1 - μ^2))` for `μ^2 < 1`. -/
def dysonScaleNeg (μ τ t : ℝ) : ℝ := Real.exp (-(t - τ) * Real.sqrt (1 - μ ^ 2))

theorem dysonScalePos_def (μ τ : ℝ) : dysonScalePos μ τ =
    fun t ↦ Real.exp ((t - τ) * Real.sqrt (1 - μ ^ 2)) := by ext t; rw [dysonScalePos]
theorem dysonScaleNeg_def (μ τ : ℝ) : dysonScaleNeg μ τ =
    fun t ↦ Real.exp (-(t - τ) * Real.sqrt (1 - μ ^ 2)) := by ext t; rw [dysonScaleNeg]
@[simp] theorem dysonScalePos_apply (μ τ t : ℝ) :
    dysonScalePos μ τ t = Real.exp ((t - τ) * Real.sqrt (1 - μ ^ 2)) := by rw [dysonScalePos]
@[simp] theorem dysonScaleNeg_apply (μ τ t : ℝ) :
    dysonScaleNeg μ τ t = Real.exp (-(t - τ) * Real.sqrt (1 - μ ^ 2)) := by rw [dysonScaleNeg]
theorem dysonScalePos_pos (μ τ t : ℝ) : 0 < dysonScalePos μ τ t := Real.exp_pos _
theorem dysonScaleNeg_pos (μ τ t : ℝ) : 0 < dysonScaleNeg μ τ t := Real.exp_pos _

theorem dysonScalePos_mul_dysonScaleNeg (μ τ t : ℝ) :
    dysonScalePos μ τ t * dysonScaleNeg μ τ t = 1 := by
  rw [dysonScalePos_apply, dysonScaleNeg_apply, ← Real.exp_add]
  have : (t - τ) * Real.sqrt (1 - μ ^ 2) + -(t - τ) * Real.sqrt (1 - μ ^ 2) = 0 := by ring
  rw [this, Real.exp_zero]

/-- On `t < τ` (including `0 ≤ t < τ`), `r(t) < 1 < s(t)`, refuting line 149 (`r > 1, s > 1`). -/
theorem dysonScalePos_lt_one_lt_dysonScaleNeg {μ : ℝ} (hμ : μ ^ 2 < 1) {τ t : ℝ} (ht : t < τ) :
    dysonScalePos μ τ t < 1 ∧ 1 < dysonScaleNeg μ τ t := by
  have hs : 0 < Real.sqrt (1 - μ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hμ)
  have hneg : (t - τ) * Real.sqrt (1 - μ ^ 2) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr ht) hs
  exact ⟨Real.exp_lt_one_iff.mpr hneg, Real.one_lt_exp_iff.mpr (by linarith)⟩

theorem hasDerivAt_dysonScalePos (μ τ t : ℝ) :
    HasDerivAt (dysonScalePos μ τ) (dysonScalePos μ τ t * Real.sqrt (1 - μ ^ 2)) t := by
  rw [dysonScalePos_def]
  simpa using (((hasDerivAt_id t).sub_const τ).mul_const (Real.sqrt (1 - μ ^ 2))).exp

theorem hasDerivAt_dysonScaleNeg (μ τ t : ℝ) :
    HasDerivAt (dysonScaleNeg μ τ) (-(dysonScaleNeg μ τ t * Real.sqrt (1 - μ ^ 2))) t := by
  rw [dysonScaleNeg_def]
  have hlin : HasDerivAt (fun s ↦ -(s - τ) * Real.sqrt (1 - μ ^ 2))
      (-Real.sqrt (1 - μ ^ 2)) t := by
    simpa using ((((hasDerivAt_id t).sub_const τ).neg).mul_const (Real.sqrt (1 - μ ^ 2)))
  convert hlin.exp using 1; ring

theorem dysonScalePos_effective_hamiltonian {μ : ℝ} (hμ : μ ^ 2 < 1) (τ t : ℝ) :
    Matrix.diagonal
      ![eigenvaluePos μ -
          Complex.I * ((dysonScalePos μ τ t * Real.sqrt (1 - μ ^ 2) : ℝ) : ℂ) /
            (dysonScalePos μ τ t : ℂ),
        eigenvalueNeg μ -
          Complex.I * ((-(dysonScaleNeg μ τ t * Real.sqrt (1 - μ ^ 2)) : ℝ) : ℂ) /
            (dysonScaleNeg μ τ t : ℂ)] =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hr : (dysonScalePos μ τ t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dysonScalePos_pos μ τ t).ne'
  have hs : (dysonScaleNeg μ τ t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dysonScaleNeg_pos μ τ t).ne'
  rw [show eigenvaluePos μ - Complex.I *
        ((dysonScalePos μ τ t * Real.sqrt (1 - μ ^ 2) : ℝ) : ℂ) /
          (dysonScalePos μ τ t : ℂ) = 1 by
      rw [eigenvaluePos_of_sq_lt_one hμ]; push_cast; field_simp [hr]; ring,
    show eigenvalueNeg μ - Complex.I *
        ((-(dysonScaleNeg μ τ t * Real.sqrt (1 - μ ^ 2)) : ℝ) : ℂ) /
          (dysonScaleNeg μ τ t : ℂ) = 1 by
      rw [eigenvalueNeg_of_sq_lt_one hμ]; push_cast; field_simp [hs]; ring]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem dysonEffective_eigenvalues_eq_re {μ : ℝ} (hμ : μ ^ 2 < 1) :
    (1 : ℂ) = (eigenvaluePos μ).re ∧ (1 : ℂ) = (eigenvalueNeg μ).re := by
  rw [eigenvaluePos_re_of_sq_lt_one hμ, eigenvalueNeg_re_of_sq_lt_one hμ]; simp

/-- Full ODE cancellation for `μ^2 < 1`: the repaired Dyson transform turns `diag(λ₁, λ₂)` into
`1 : Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem dysonMatrix_repaired_ode_iff {μ : ℝ} (hμ : μ ^ 2 < 1) (τ : ℝ)
    {φ : ℝ → Fin 2 → ℂ} {t : ℝ} (hφ : DifferentiableAt ℝ φ t) :
    let r := fun s ↦ (dysonScalePos μ τ s : ℂ)
    let s := fun u ↦ (dysonScaleNeg μ τ u : ℂ)
    Complex.I • deriv (fun u ↦ dysonMatrix r s u *ᵥ φ u) t =
        Matrix.diagonal ![eigenvaluePos μ, eigenvalueNeg μ] *ᵥ (dysonMatrix r s t *ᵥ φ t) ↔
      Complex.I • deriv φ t = (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ φ t := by
  dsimp only
  rw [dysonMatrix_ode_iff
    (fun s ↦ (hasDerivAt_dysonScalePos μ τ s).ofReal_comp)
    (fun s ↦ (hasDerivAt_dysonScaleNeg μ τ s).ofReal_comp)
    (fun s ↦ Complex.ofReal_ne_zero.mpr (dysonScalePos_pos μ τ s).ne')
    (fun s ↦ Complex.ofReal_ne_zero.mpr (dysonScaleNeg_pos μ τ s).ne')
    (eigenvaluePos μ) (eigenvalueNeg μ) hφ,
    dysonScalePos_effective_hamiltonian hμ τ t]

private lemma continuous_diagToLp (a b : ℂ) :
    Continuous (fun u : EuclideanSpace ℂ (Fin 2) ↦ WithLp.toLp 2 ![a * u 0, b * u 1]) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℂ)).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> dsimp
    · exact continuous_const.mul (EuclideanSpace.proj (0 : Fin 2) (𝕜 := ℂ)).continuous
    · exact continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) (𝕜 := ℂ)).continuous

private lemma diagToLp_inv {a b a' b' : ℂ} (h0 : a' * a = 1) (h1 : b' * b = 1)
    (u : EuclideanSpace ℂ (Fin 2)) :
    WithLp.toLp 2 ![a' * (WithLp.toLp 2 ![a * u 0, b * u 1]) 0,
      b' * (WithLp.toLp 2 ![a * u 0, b * u 1]) 1] = u := by
  refine PiLp.ext fun i ↦ ?_; revert i; rw [Fin.forall_fin_two]; constructor
  · simp only [Matrix.cons_val_zero, ← mul_assoc, h0, one_mul]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_assoc, h1, one_mul]

/-- Continuous linear automorphism `η(t)` on `EuclideanSpace ℂ (Fin 2)` implementing
`diag(dysonScalePos μ τ t, dysonScaleNeg μ τ t)`. -/
def dysonMap (μ τ t : ℝ) : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun u := WithLp.toLp 2
    ![(dysonScalePos μ τ t : ℂ) * u 0, (dysonScaleNeg μ τ t : ℂ) * u 1]
  invFun u := WithLp.toLp 2
    ![(dysonScaleNeg μ τ t : ℂ) * u 0, (dysonScalePos μ τ t : ℂ) * u 1]
  left_inv u := diagToLp_inv
    (by exact_mod_cast (mul_comm _ _).trans (dysonScalePos_mul_dysonScaleNeg μ τ t))
    (by exact_mod_cast dysonScalePos_mul_dysonScaleNeg μ τ t) u
  right_inv u := diagToLp_inv
    (by exact_mod_cast dysonScalePos_mul_dysonScaleNeg μ τ t)
    (by exact_mod_cast (mul_comm _ _).trans (dysonScalePos_mul_dysonScaleNeg μ τ t)) u
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' c u := by ext i; fin_cases i <;> simp [mul_left_comm]
  continuous_toFun := continuous_diagToLp _ _
  continuous_invFun := continuous_diagToLp _ _

theorem dysonMap_def (μ τ t : ℝ) :
    (dysonMap μ τ t : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)) = fun u ↦
      WithLp.toLp 2 ![(dysonScalePos μ τ t : ℂ) * u 0, (dysonScaleNeg μ τ t : ℂ) * u 1] := by
  ext u i; rw [dysonMap]; rfl
@[simp] theorem dysonMap_apply_zero (μ τ t : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    dysonMap μ τ t u 0 = (dysonScalePos μ τ t : ℂ) * u 0 := by rw [dysonMap]; rfl
@[simp] theorem dysonMap_apply_one (μ τ t : ℝ) (u : EuclideanSpace ℂ (Fin 2)) :
    dysonMap μ τ t u 1 = (dysonScaleNeg μ τ t : ℂ) * u 1 := by rw [dysonMap]; rfl

theorem isSelfAdjoint_conjIota_dysonMetric_id (μ τ t : ℝ) :
    IsSelfAdjoint (InnerProductSpace.MetricAmended.conjIota
      (InnerProductSpace.dysonMetric (dysonMap μ τ t))
      (InnerProductSpace.isStrictlyPositive_dysonMetric (dysonMap μ τ t))
      (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))) := by
  rw [InnerProductSpace.MetricAmended.isSelfAdjoint_conjIota_iff,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

theorem metricAmended_dysonMetric_inner (μ τ t : ℝ)
    (u v : InnerProductSpace.MetricAmended
      (InnerProductSpace.dysonMetric (dysonMap μ τ t))
      (InnerProductSpace.isStrictlyPositive_dysonMetric (dysonMap μ τ t))) :
    ⟪u, v⟫_ℂ = ⟪u.val, InnerProductSpace.dysonMetric (dysonMap μ τ t) v.val⟫_ℂ :=
  InnerProductSpace.MetricAmended.inner_def u v

theorem metricAmended_dysonMetric_inner_formula (μ τ t : ℝ)
    (u v : InnerProductSpace.MetricAmended
      (InnerProductSpace.dysonMetric (dysonMap μ τ t))
      (InnerProductSpace.isStrictlyPositive_dysonMetric (dysonMap μ τ t))) :
    ⟪u, v⟫_ℂ =
      (dysonScalePos μ τ t : ℂ) ^ 2 * starRingEnd ℂ (u.val 0) * v.val 0 +
        (dysonScaleNeg μ τ t : ℂ) ^ 2 * starRingEnd ℂ (u.val 1) * v.val 1 := by
  rw [metricAmended_dysonMetric_inner, InnerProductSpace.inner_dysonMetric_apply,
    PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, dysonMap_apply_zero, dysonMap_apply_one, map_mul,
    Complex.conj_ofReal]
  ring

end

end Papers.arxiv_2412_07457
