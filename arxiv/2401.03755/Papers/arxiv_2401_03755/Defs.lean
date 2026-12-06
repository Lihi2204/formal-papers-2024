module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Eda Oktay, "Mixed Precision
   FGMRES-Based Iterative Refinement for Weighted Least Squares", arXiv:2401.03755v1,
   https://arxiv.org/abs/2401.03755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Order.Star.Real

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared Definitions and Matrix Norm Bridges for FGMRES-WLSIR

Defines the augmented weighted least squares matrix, left QR and block-diagonal split
preconditioners, weighted pseudoinverse, matrix Frobenius norm, condition numbers `condInfty`
and `condTwo`, and proves reusable matrix-norm comparison inequalities, the block `∞`-norm to
Frobenius-norm bound (eq. (10)), the Neumann-series `∞`-norm inverse bound, and the Kato-Szyld
oblique projection spectral norm bound `‖I - P‖₂ ≤ ‖P‖₂`.

## Main declarations

- `Papers.arxiv_2401_03755.frobeniusNorm`: matrix Frobenius norm `‖A‖_F`.
- `Papers.arxiv_2401_03755.condInfty`, `Papers.arxiv_2401_03755.condTwo`: `∞`-norm and
  2-norm condition numbers `‖A‖ · ‖A†‖`.
- `Papers.arxiv_2401_03755.augmentedMatrix`: augmented WLS matrix `Ã` (eq. (2)).
- `Papers.arxiv_2401_03755.leftQRPrecond`, `Papers.arxiv_2401_03755.leftQRPrecondInv`:
  left QR preconditioner `M_l` and its explicit inverse (Section 3, eq. (6)).
- `Papers.arxiv_2401_03755.errorBlockMatrix`, `Papers.arxiv_2401_03755.weightedPinv`,
  `Papers.arxiv_2401_03755.weightScaleBound`: perturbation matrix `Ẽ`, weighted pseudoinverse
  `(Qᵀ D Q)⁻¹ Qᵀ D`, and weight scale factor `θ = max(1, ‖D‖₂, ‖D⁻¹‖₂)`.
- `Papers.arxiv_2401_03755.blockDiagPrecond`, `Papers.arxiv_2401_03755.splitPrecondSystem`:
  block-diagonal preconditioner `M_b` (eq. (14)) and symmetrized split system `[[I, Â], [Âᵀ, 0]]`.
- `Papers.arxiv_2401_03755.linftyOpNorm_fromBlocks_le`: eq. (10) block norm bound.
- `Papers.arxiv_2401_03755.spectralNorm_one_sub_le_of_mul_self`: oblique projection norm bound.
- `Papers.arxiv_2401_03755.linftyOpNorm_inv_one_add_le`: Neumann-series inverse bound.
-/

namespace Papers.arxiv_2401_03755

open Matrix
open scoped BigOperators

public section

variable {l m n p : Type*}

/-! ### Frobenius Norm Wrapper and Condition Numbers -/

/-- The Frobenius norm `‖A‖_F = (∑_{i,j} (A i j)^2)^{1/2}` of a real matrix. -/
@[nolint defsWithUnderscore]
noncomputable def frobeniusNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  ‖A‖

theorem frobeniusNorm_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = (∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  exact Matrix.frobenius_norm_def A

theorem frobeniusNorm_eq_sqrt_sum_sq [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := by
  rw [frobeniusNorm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

@[simp]
theorem frobeniusNorm_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobeniusNorm A := by
  rw [frobeniusNorm_eq_sqrt_sum_sq]
  exact Real.sqrt_nonneg _

@[simp]
theorem frobeniusNorm_zero [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  rw [frobeniusNorm_eq_sqrt_sum_sq]
  simp

@[simp]
theorem frobeniusNorm_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  rw [frobeniusNorm_eq_sqrt_sum_sq, frobeniusNorm_eq_sqrt_sum_sq]
  simp

@[simp]
theorem frobeniusNorm_transpose [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm Aᵀ = frobeniusNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := n) (n := m) (α := ℝ)
  exact Matrix.frobenius_norm_transpose A

@[simp]
theorem frobeniusNorm_smul [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frobeniusNorm (c • A) = |c| * frobeniusNorm A := by
  rw [frobeniusNorm_eq_sqrt_sum_sq, frobeniusNorm_eq_sqrt_sum_sq, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg c)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_pow]

theorem frobeniusNorm_mul_le_spectralNorm_mul [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    frobeniusNorm (A * B) ≤ Matrix.spectralNorm A * frobeniusNorm B :=
  Matrix.frobenius_norm_mul_le_spectralNorm_mul A B

theorem frobeniusNorm_mul_le_mul_spectralNorm [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * Matrix.spectralNorm B :=
  Matrix.frobenius_norm_mul_le_mul_spectralNorm A B

theorem spectralNorm_le_frobeniusNorm [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    Matrix.spectralNorm A ≤ frobeniusNorm A :=
  Matrix.spectralNorm_le_frobenius_norm A

/-- The `∞`-norm condition number `κ_∞(A) = ‖A‖_∞ ‖A†‖_∞` of a real matrix. -/
@[nolint defsWithUnderscore]
noncomputable def condInfty [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Matrix.linftyOpNorm A * Matrix.linftyOpNorm A.pinv

theorem condInfty_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    condInfty A = Matrix.linftyOpNorm A * Matrix.linftyOpNorm A.pinv := by rfl

@[simp]
theorem condInfty_nonneg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ condInfty A :=
  mul_nonneg (Matrix.linftyOpNorm_nonneg A) (Matrix.linftyOpNorm_nonneg A.pinv)

theorem condInfty_of_isUnit [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    condInfty A = Matrix.linftyOpNorm A * Matrix.linftyOpNorm A⁻¹ := by
  rw [condInfty_def, hA.pinv_eq_inv]

/-- The 2-norm condition number `κ_2(A) = ‖A‖_2 ‖A†‖_2` of a real matrix. -/
@[nolint defsWithUnderscore]
noncomputable def condTwo [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  Matrix.spectralNorm A * Matrix.spectralNorm A.pinv

theorem condTwo_def [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) :
    condTwo A = Matrix.spectralNorm A * Matrix.spectralNorm A.pinv := by rfl

@[simp]
theorem condTwo_nonneg [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) :
    0 ≤ condTwo A :=
  mul_nonneg (Matrix.spectralNorm_nonneg A) (Matrix.spectralNorm_nonneg A.pinv)

theorem condTwo_of_isUnit [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : IsUnit A) :
    condTwo A = Matrix.spectralNorm A * Matrix.spectralNorm A⁻¹ := by
  rw [condTwo_def, hA.pinv_eq_inv]

/-! ### Core Paper Matrix Constructions -/

/-- The `(m + n) × (m + n)` augmented weighted least squares matrix
`Ã = [[α D⁻¹, A], [Aᵀ, 0]]` (Section 1, eq. (2)). -/
@[nolint defsWithUnderscore]
noncomputable def augmentedMatrix [Fintype m] [DecidableEq m]
    (α : ℝ) (D : Matrix m m ℝ) (A : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks (α • D⁻¹) A Aᵀ 0

theorem augmentedMatrix_def [Fintype m] [DecidableEq m]
    (α : ℝ) (D : Matrix m m ℝ) (A : Matrix m n ℝ) :
    augmentedMatrix α D A = Matrix.fromBlocks (α • D⁻¹) A Aᵀ 0 := by rfl

/-- The left QR preconditioner `M_l = [[α D⁻¹, Q R̂], [R̂ᵀ Qᵀ, 0]]` (Section 3, eq. (6)). -/
@[nolint defsWithUnderscore]
noncomputable def leftQRPrecond [Fintype m] [Fintype n] [DecidableEq m]
    (α : ℝ) (D : Matrix m m ℝ) (Q : Matrix m n ℝ) (Rhat : Matrix n n ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks (α • D⁻¹) (Q * Rhat) (Rhatᵀ * Qᵀ) 0

theorem leftQRPrecond_def [Fintype m] [Fintype n] [DecidableEq m]
    (α : ℝ) (D : Matrix m m ℝ) (Q : Matrix m n ℝ) (Rhat : Matrix n n ℝ) :
    leftQRPrecond α D Q Rhat = Matrix.fromBlocks (α • D⁻¹) (Q * Rhat) (Rhatᵀ * Qᵀ) 0 := by rfl

/-- The weighted (scaled) pseudoinverse `(Qᵀ D Q)⁻¹ Qᵀ D` (Section 3, lines 233–243). -/
@[nolint defsWithUnderscore]
noncomputable def weightedPinv [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m m ℝ) (Q : Matrix m n ℝ) : Matrix n m ℝ :=
  (Qᵀ * D * Q)⁻¹ * Qᵀ * D

theorem weightedPinv_def [Fintype m] [Fintype n] [DecidableEq n]
    (D : Matrix m m ℝ) (Q : Matrix m n ℝ) :
    weightedPinv D Q = (Qᵀ * D * Q)⁻¹ * Qᵀ * D := by rfl

/-- Explicit formula for `M_l⁻¹` (Section 3, lines 195–198). -/
@[nolint defsWithUnderscore]
noncomputable def leftQRPrecondInv [Fintype m] [Fintype n] [DecidableEq n]
    (α : ℝ) (D : Matrix m m ℝ) (Q : Matrix m n ℝ) (Rhat : Matrix n n ℝ) :
    Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks
    (α⁻¹ • (D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D))
    (D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹)
    (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D)
    ((-α) • (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹))

theorem leftQRPrecondInv_def [Fintype m] [Fintype n] [DecidableEq n]
    (α : ℝ) (D : Matrix m m ℝ) (Q : Matrix m n ℝ) (Rhat : Matrix n n ℝ) :
    leftQRPrecondInv α D Q Rhat =
      Matrix.fromBlocks
        (α⁻¹ • (D - D * Q * (Qᵀ * D * Q)⁻¹ * Qᵀ * D))
        (D * Q * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹)
        (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Qᵀ * D)
        ((-α) • (Rhat⁻¹ * (Qᵀ * D * Q)⁻¹ * Rhatᵀ⁻¹)) := by rfl

/-- The perturbation block matrix `Ẽ = [[0, -E], [-Eᵀ, 0]]` (Section 3, lines 201–205). -/
@[nolint defsWithUnderscore]
def errorBlockMatrix (E : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks 0 (-E) (-Eᵀ) 0

theorem errorBlockMatrix_def (E : Matrix m n ℝ) :
    errorBlockMatrix E = Matrix.fromBlocks 0 (-E) (-Eᵀ) 0 := by rfl

/-- The weight scale factor `θ = max(1, ‖D‖₂, ‖D⁻¹‖₂)` (Section 3, line 269). -/
@[nolint defsWithUnderscore]
noncomputable def weightScaleBound [Fintype m] [DecidableEq m] (D : Matrix m m ℝ) : ℝ :=
  max 1 (max (Matrix.spectralNorm D) (Matrix.spectralNorm D⁻¹))

theorem weightScaleBound_def [Fintype m] [DecidableEq m] (D : Matrix m m ℝ) :
    weightScaleBound D = max 1 (max (Matrix.spectralNorm D) (Matrix.spectralNorm D⁻¹)) := by rfl

theorem one_le_weightScaleBound [Fintype m] [DecidableEq m] (D : Matrix m m ℝ) :
    1 ≤ weightScaleBound D := le_max_left _ _

theorem spectralNorm_le_weightScaleBound [Fintype m] [DecidableEq m] (D : Matrix m m ℝ) :
    Matrix.spectralNorm D ≤ weightScaleBound D :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem spectralNorm_inv_le_weightScaleBound [Fintype m] [DecidableEq m] (D : Matrix m m ℝ) :
    Matrix.spectralNorm D⁻¹ ≤ weightScaleBound D :=
  le_trans (le_max_right _ _) (le_max_right _ _)

/-- The block-diagonal preconditioner `M_b = [[α D⁻¹, 0], [0, Ĉ]]` (Section 4, eq. (14)). -/
@[nolint defsWithUnderscore]
noncomputable def blockDiagPrecond [Fintype m] [DecidableEq m]
    (α : ℝ) (D : Matrix m m ℝ) (Chat : Matrix n n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks (α • D⁻¹) 0 0 Chat

theorem blockDiagPrecond_def [Fintype m] [DecidableEq m]
    (α : ℝ) (D : Matrix m m ℝ) (Chat : Matrix n n ℝ) :
    blockDiagPrecond α D Chat = Matrix.fromBlocks (α • D⁻¹) 0 0 Chat := by rfl

/-- The split-preconditioned symmetric saddle-point matrix `[[I, Â], [Âᵀ, 0]]`
(Section 4, lines 312–315). -/
@[nolint defsWithUnderscore]
def splitPrecondSystem [DecidableEq m] (Ahat : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks 1 Ahat Ahatᵀ 0

theorem splitPrecondSystem_def [DecidableEq m] (Ahat : Matrix m n ℝ) :
    splitPrecondSystem Ahat = Matrix.fromBlocks 1 Ahat Ahatᵀ 0 := by rfl

/-! ### `∞`-Norm Matrix Inequalities -/

theorem linftyOpNorm_le_iff [Fintype m] [Fintype n] {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    Matrix.linftyOpNorm A ≤ c ↔ ∀ i : m, ∑ j : n, |A i j| ≤ c := by
  rw [Matrix.linftyOpNorm_def]
  constructor
  · intro h i
    have hi : (∑ j : n, ‖A i j‖₊) ≤ Finset.univ.sup (fun i' : m ↦ ∑ j : n, ‖A i' j‖₊) :=
      Finset.le_sup (f := fun i' : m ↦ ∑ j : n, ‖A i' j‖₊) (Finset.mem_univ i)
    have hi' : ((∑ j : n, ‖A i j‖₊ : NNReal) : ℝ) ≤ c :=
      le_trans (NNReal.coe_le_coe.mpr hi) h
    simpa [Real.norm_eq_abs] using hi'
  · intro h
    have hsup : Finset.univ.sup (fun i : m ↦ ∑ j : n, ‖A i j‖₊) ≤ (⟨c, hc⟩ : NNReal) := by
      refine Finset.sup_le fun i _ => ?_
      change ((∑ j : n, ‖A i j‖₊ : NNReal) : ℝ) ≤ c
      simpa [Real.norm_eq_abs] using h i
    exact NNReal.coe_le_coe.mpr hsup

theorem rowSum_abs_le_linftyOpNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) (i : m) :
    ∑ j : n, |A i j| ≤ Matrix.linftyOpNorm A :=
  (linftyOpNorm_le_iff (Matrix.linftyOpNorm_nonneg A)).1 le_rfl i

theorem linftyOpNorm_zero [Fintype m] [Fintype n] :
    Matrix.linftyOpNorm (0 : Matrix m n ℝ) = 0 := by
  apply le_antisymm _ (Matrix.linftyOpNorm_nonneg _)
  rw [linftyOpNorm_le_iff le_rfl]
  intro i
  simp

theorem linftyOpNorm_one [Fintype n] [DecidableEq n] [Nonempty n] :
    Matrix.linftyOpNorm (1 : Matrix n n ℝ) = 1 := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℝ)
  have h := Matrix.linftyOpNorm_eq_norm (1 : Matrix n n ℝ)
  rw [h, norm_one]

theorem linftyOpNorm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    Matrix.linftyOpNorm (A + B) ≤ Matrix.linftyOpNorm A + Matrix.linftyOpNorm B := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  rw [Matrix.linftyOpNorm_eq_norm, Matrix.linftyOpNorm_eq_norm, Matrix.linftyOpNorm_eq_norm]
  exact norm_add_le A B

theorem linftyOpNorm_mul_le [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    Matrix.linftyOpNorm (A * B) ≤ Matrix.linftyOpNorm A * Matrix.linftyOpNorm B := by
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := l) (n := m) (α := ℝ)
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.linftyOpSeminormedAddCommGroup (m := l) (n := n) (α := ℝ)
  rw [Matrix.linftyOpNorm_eq_norm, Matrix.linftyOpNorm_eq_norm, Matrix.linftyOpNorm_eq_norm]
  exact Matrix.linfty_opNorm_mul A B

theorem linftyOpNorm_le_sqrt_mul_frobeniusNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix.linftyOpNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * frobeniusNorm A := by
  rw [linftyOpNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) (frobeniusNorm_nonneg A))]
  intro i
  have hcs : (∑ j : n, |A i j|) ^ 2 ≤ (Fintype.card n : ℝ) * ∑ j : n, (A i j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun _ => (1 : ℝ)) (fun j => |A i j|)
    simpa [Finset.sum_const, nsmul_eq_mul, sq_abs] using h
  have hrow : ∑ j : n, (A i j) ^ 2 ≤ ∑ i' : m, ∑ j : n, (A i' j) ^ 2 :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i' j))
      (Finset.mem_univ i)
  have hsum_nn : 0 ≤ ∑ i' : m, ∑ j : n, (A i' j) ^ 2 :=
    Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i' j)
  have hsq : (∑ j : n, |A i j|) ^ 2 ≤
      (Real.sqrt (Fintype.card n : ℝ) * frobeniusNorm A) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobeniusNorm_eq_sqrt_sum_sq,
      Real.sq_sqrt hsum_nn]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg _))
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset n)) (f := fun j => |A i j|)
    (fun j _ => abs_nonneg _), mul_nonneg (Real.sqrt_nonneg (Fintype.card n : ℝ))
    (frobeniusNorm_nonneg A)]

theorem frobeniusNorm_le_sqrt_mul_linftyOpNorm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card m : ℝ) * Matrix.linftyOpNorm A := by
  have hsum_nn : 0 ≤ ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)
  have hsq : (frobeniusNorm A) ^ 2 ≤
      (Real.sqrt (Fintype.card m : ℝ) * Matrix.linftyOpNorm A) ^ 2 := by
    rw [frobeniusNorm_eq_sqrt_sum_sq, Real.sq_sqrt hsum_nn,
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      ∑ i : m, ∑ j : n, (A i j) ^ 2
          ≤ ∑ i : m, (∑ j : n, |A i j|) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset n))
              (f := fun j => |A i j|) (fun j _ => abs_nonneg _)
            simpa [sq_abs] using h
      _ ≤ ∑ _i : m, (Matrix.linftyOpNorm A) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact pow_le_pow_left₀
              (Finset.sum_nonneg fun j _ => abs_nonneg _) (rowSum_abs_le_linftyOpNorm A i) 2
      _ = (Fintype.card m : ℝ) * (Matrix.linftyOpNorm A) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [frobeniusNorm_nonneg A,
    mul_nonneg (Real.sqrt_nonneg (Fintype.card m : ℝ)) (Matrix.linftyOpNorm_nonneg A)]

private theorem toEuclideanLin_apply_coord [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x) i = ∑ j : n, A i j * x j := by
  change (A *ᵥ x.ofLp) i = ∑ j : n, A i j * x j
  simp [Matrix.mulVec, dotProduct]

private theorem toEuclideanLin_mul_apply [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

theorem spectralNorm_le_sqrt_mul_linftyOpNorm [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    Matrix.spectralNorm A ≤ Real.sqrt (Fintype.card m : ℝ) * Matrix.linftyOpNorm A := by
  rw [Matrix.spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) (Matrix.linftyOpNorm_nonneg A))]
  intro x
  have hnorm_sq : ‖A.toEuclideanLin x‖ ^ 2 ≤
      (Real.sqrt (Fintype.card m : ℝ) * Matrix.linftyOpNorm A * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcomp : ∀ i : m, ‖(A.toEuclideanLin x) i‖ ≤ Matrix.linftyOpNorm A * ‖x‖ := fun i => by
      rw [toEuclideanLin_apply_coord, Real.norm_eq_abs]
      calc
        |∑ j : n, A i j * x j| ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, |A i j| * |x j| := by simp [abs_mul]
        _ ≤ ∑ j : n, |A i j| * ‖x‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
        _ = (∑ j : n, |A i j|) * ‖x‖ := by rw [← Finset.sum_mul]
        _ ≤ Matrix.linftyOpNorm A * ‖x‖ :=
          mul_le_mul_of_nonneg_right (rowSum_abs_le_linftyOpNorm A i) (norm_nonneg x)
    calc
      ∑ i : m, ‖(A.toEuclideanLin x) i‖ ^ 2
          ≤ ∑ _i : m, (Matrix.linftyOpNorm A * ‖x‖) ^ 2 := by
            refine Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
      _ = (Fintype.card m : ℝ) * (Matrix.linftyOpNorm A * ‖x‖) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.sqrt (Fintype.card m : ℝ) * Matrix.linftyOpNorm A * ‖x‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
  nlinarith [norm_nonneg (A.toEuclideanLin x),
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg (Fintype.card m : ℝ))
      (Matrix.linftyOpNorm_nonneg A)) (norm_nonneg x)]

theorem linftyOpNorm_le_sqrt_mul_spectralNorm [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    Matrix.linftyOpNorm A ≤ Real.sqrt (Fintype.card n : ℝ) * Matrix.spectralNorm A := by
  rw [linftyOpNorm_le_iff (mul_nonneg (Real.sqrt_nonneg _) (Matrix.spectralNorm_nonneg A))]
  intro i
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j : n => if 0 ≤ A i j then (1 : ℝ) else -1)
  have hv_norm : ‖v‖ = Real.sqrt (Fintype.card n : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    calc
      ∑ j : n, ‖v j‖ ^ 2 = ∑ _j : n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        change ‖if 0 ≤ A i j then (1 : ℝ) else -1‖ ^ 2 = 1
        split_ifs <;> norm_num
      _ = (Fintype.card n : ℝ) := by simp
  have hsum : ∑ j : n, |A i j| = (A.toEuclideanLin v) i := by
    rw [toEuclideanLin_apply_coord]
    refine Finset.sum_congr rfl fun j _ => ?_
    change |A i j| = A i j * (if 0 ≤ A i j then (1 : ℝ) else -1)
    split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]
  calc
    ∑ j : n, |A i j| = (A.toEuclideanLin v) i := hsum
    _ ≤ |(A.toEuclideanLin v) i| := le_abs_self _
    _ = ‖(A.toEuclideanLin v) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖A.toEuclideanLin v‖ := PiLp.norm_apply_le _ i
    _ ≤ Matrix.spectralNorm A * ‖v‖ := Matrix.norm_toEuclideanLin_le_spectralNorm A v
    _ = Real.sqrt (Fintype.card n : ℝ) * Matrix.spectralNorm A := by rw [hv_norm, mul_comm]

/-- Section 3, eq. (10): block `∞`-norm bounded by Frobenius norms of the four blocks. -/
theorem linftyOpNorm_fromBlocks_le [Fintype m] [Fintype n]
    (B₁₁ : Matrix m m ℝ) (B₁₂ : Matrix m n ℝ) (B₂₁ : Matrix n m ℝ) (B₂₂ : Matrix n n ℝ) :
    Matrix.linftyOpNorm (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) ≤
      Real.sqrt (Fintype.card m : ℝ) * max (frobeniusNorm B₁₁) (frobeniusNorm B₂₁) +
      Real.sqrt (Fintype.card n : ℝ) * max (frobeniusNorm B₁₂) (frobeniusNorm B₂₂) := by
  have h1 : Matrix.linftyOpNorm (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) ≤
      max (Matrix.linftyOpNorm B₁₁ + Matrix.linftyOpNorm B₁₂)
          (Matrix.linftyOpNorm B₂₁ + Matrix.linftyOpNorm B₂₂) := by
    rw [linftyOpNorm_le_iff (le_trans (add_nonneg (Matrix.linftyOpNorm_nonneg B₁₁)
      (Matrix.linftyOpNorm_nonneg B₁₂)) (le_max_left _ _))]
    intro i
    rw [Fintype.sum_sum_type]
    cases i with
    | inl i₁ =>
      refine le_trans ?_ (le_max_left _ _)
      exact add_le_add (rowSum_abs_le_linftyOpNorm B₁₁ i₁) (rowSum_abs_le_linftyOpNorm B₁₂ i₁)
    | inr i₂ =>
      refine le_trans ?_ (le_max_right _ _)
      exact add_le_add (rowSum_abs_le_linftyOpNorm B₂₁ i₂) (rowSum_abs_le_linftyOpNorm B₂₂ i₂)
  refine le_trans h1 ?_
  have h11 := linftyOpNorm_le_sqrt_mul_frobeniusNorm B₁₁
  have h12 := linftyOpNorm_le_sqrt_mul_frobeniusNorm B₁₂
  have h21 := linftyOpNorm_le_sqrt_mul_frobeniusNorm B₂₁
  have h22 := linftyOpNorm_le_sqrt_mul_frobeniusNorm B₂₂
  apply max_le
  · exact add_le_add
      (le_trans h11 (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)))
      (le_trans h12 (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)))
  · exact add_le_add
      (le_trans h21 (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)))
      (le_trans h22 (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)))

/-! ### Neumann-Series `∞`-Norm Inverse Bound -/

/-- If `‖X‖_∞ < 1`, then `1 + X` is invertible. -/
theorem isUnit_one_add_of_linftyOpNorm_lt_one [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : Matrix.linftyOpNorm X < 1) :
    IsUnit (1 + X) := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℝ)
  have hnorm : ‖-X‖ < 1 := by
    rw [norm_neg, ← Matrix.linftyOpNorm_eq_norm]
    exact hX
  have hu : IsUnit (1 - (-X)) := isUnit_one_sub_of_norm_lt_one hnorm
  simpa [sub_neg_eq_add] using hu

/-- If `‖X‖_∞ < 1`, then `‖(1 + X)⁻¹‖_∞ ≤ (1 - ‖X‖_∞)⁻¹`. -/
theorem linftyOpNorm_inv_one_add_le [Fintype n] [DecidableEq n] [Nonempty n]
    {X : Matrix n n ℝ} (hX : Matrix.linftyOpNorm X < 1) :
    Matrix.linftyOpNorm (1 + X)⁻¹ ≤ (1 - Matrix.linftyOpNorm X)⁻¹ := by
  have hunit : IsUnit (1 + X) := isUnit_one_add_of_linftyOpNorm_lt_one hX
  have hmul : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + X)
    ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have hpos : 0 < 1 - Matrix.linftyOpNorm X := sub_pos.mpr hX
  have hid : (1 + X)⁻¹ = (1 : Matrix n n ℝ) + (-X) * (1 + X)⁻¹ := by
    have h' : (1 + X)⁻¹ + X * (1 + X)⁻¹ = 1 := by
      simpa [add_mul, one_mul] using hmul
    calc
      (1 + X)⁻¹ = (1 + X)⁻¹ + X * (1 + X)⁻¹ + (-X) * (1 + X)⁻¹ := by
        simp [add_assoc, neg_mul]
      _ = 1 + (-X) * (1 + X)⁻¹ := by rw [h']
  have hneg : Matrix.linftyOpNorm (-X) = Matrix.linftyOpNorm X := by
    let _ := Matrix.linftyOpSeminormedAddCommGroup (m := n) (n := n) (α := ℝ)
    rw [Matrix.linftyOpNorm_eq_norm, Matrix.linftyOpNorm_eq_norm, norm_neg]
  have hbound : Matrix.linftyOpNorm (1 + X)⁻¹ ≤
      1 + Matrix.linftyOpNorm X * Matrix.linftyOpNorm (1 + X)⁻¹ := by
    calc
      Matrix.linftyOpNorm (1 + X)⁻¹
          = Matrix.linftyOpNorm ((1 : Matrix n n ℝ) + (-X) * (1 + X)⁻¹) := by
            conv_lhs => rw [hid]
      _ ≤ Matrix.linftyOpNorm (1 : Matrix n n ℝ) +
          Matrix.linftyOpNorm ((-X) * (1 + X)⁻¹) := linftyOpNorm_add_le _ _
      _ ≤ 1 + Matrix.linftyOpNorm (-X) * Matrix.linftyOpNorm (1 + X)⁻¹ := by
        rw [linftyOpNorm_one]
        gcongr
        exact linftyOpNorm_mul_le _ _
      _ = 1 + Matrix.linftyOpNorm X * Matrix.linftyOpNorm (1 + X)⁻¹ := by rw [hneg]
  rw [inv_eq_one_div (1 - Matrix.linftyOpNorm X), le_div_iff₀ hpos]
  nlinarith

/-! ### Kato–Szyld Oblique Projection Spectral Norm Bound -/

/-- For any nonzero idempotent matrix `P` (`P * P = P`), `‖I - P‖₂ ≤ ‖P‖₂`.
In particular, if `P ≠ 0` and `P ≠ 1`, then `‖I - P‖₂ = ‖P‖₂`. -/
theorem spectralNorm_one_sub_le_of_mul_self [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : P * P = P) (hP0 : P ≠ 0) :
    Matrix.spectralNorm (1 - P) ≤ Matrix.spectralNorm P := by
  have hP_ge_one : 1 ≤ Matrix.spectralNorm P := by
    have hPnorm_ne : Matrix.spectralNorm P ≠ 0 := by
      rwa [ne_eq, Matrix.spectralNorm_eq_zero_iff]
    have hPex : ∃ z : EuclideanSpace ℝ m, P.toEuclideanLin z ≠ 0 := by
      by_contra h
      push Not at h
      have hle : Matrix.spectralNorm P ≤ 0 := by
        rw [Matrix.spectralNorm_le_iff le_rfl]
        intro z
        simp [h z]
      exact hPnorm_ne (le_antisymm hle (Matrix.spectralNorm_nonneg P))
    rcases hPex with ⟨z, hz⟩
    set w := P.toEuclideanLin z
    have hPw : P.toEuclideanLin w = w := by
      change P.toEuclideanLin (P.toEuclideanLin z) = P.toEuclideanLin z
      rw [← toEuclideanLin_mul_apply, hP]
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm P w
    rw [hPw] at hle
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hz
    nlinarith
  rw [Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg P)]
  intro x
  set u := P.toEuclideanLin x
  set v := (1 - P).toEuclideanLin x
  have hPu : P.toEuclideanLin u = u := by
    change P.toEuclideanLin (P.toEuclideanLin x) = P.toEuclideanLin x
    rw [← toEuclideanLin_mul_apply, hP]
  have hPv : P.toEuclideanLin v = 0 := by
    change P.toEuclideanLin ((1 - P).toEuclideanLin x) = 0
    rw [← toEuclideanLin_mul_apply]
    simp [mul_sub, hP]
  have hadd : u + v = x := by
    change P.toEuclideanLin x + (1 - P).toEuclideanLin x = x
    ext i
    rw [PiLp.add_apply, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
    simp [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg (Matrix.spectralNorm_nonneg P) (norm_nonneg x)
  · by_cases hu : u = 0
    · have hvx : v = x := by rw [← hadd, hu, zero_add]
      rw [hvx]
      nlinarith [norm_nonneg x]
    · have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set c := inner ℝ u v / (‖u‖ * ‖v‖)
      set y : EuclideanSpace ℝ m := (‖u‖⁻¹) • u - (c / ‖v‖) • v
      have hPy : P.toEuclideanLin y = (‖u‖⁻¹) • u := by
        simp [y, map_sub, map_smul, hPu, hPv]
      have hPy_norm : ‖P.toEuclideanLin y‖ = 1 := by
        rw [hPy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
      have hy_sq : ‖y‖ ^ 2 = 1 - c ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr ha.le), Real.norm_eq_abs,
          inv_mul_cancel₀ ha.ne', abs_div, abs_of_pos hb, div_mul_cancel₀ _ hb.ne']
        have hinner : inner ℝ ((‖u‖⁻¹) • u) ((c / ‖v‖) • v) = c ^ 2 := by
          rw [real_inner_smul_left, real_inner_smul_right]
          have hcv : inner ℝ u v = c * (‖u‖ * ‖v‖) := by
            dsimp [c]
            field_simp [ha.ne', hb.ne']
          rw [hcv]
          field_simp [ha.ne', hb.ne']
        rw [hinner, sq_abs]
        ring
      have hP_y_le := Matrix.norm_toEuclideanLin_le_spectralNorm P y
      rw [hPy_norm] at hP_y_le
      have h1_le : 1 ≤ Matrix.spectralNorm P ^ 2 * (1 - c ^ 2) := by
        have hsq : (1 : ℝ) ^ 2 ≤ (Matrix.spectralNorm P * ‖y‖) ^ 2 :=
          pow_le_pow_left₀ zero_le_one hP_y_le 2
        rw [one_pow, mul_pow, hy_sq] at hsq
        exact hsq
      have hx_sq : ‖x‖ ^ 2 = (‖u‖ + c * ‖v‖) ^ 2 + (1 - c ^ 2) * ‖v‖ ^ 2 := by
        rw [← hadd, norm_add_sq_real]
        have hcv : inner ℝ u v = c * (‖u‖ * ‖v‖) := by
          dsimp [c]
          field_simp [ha.ne', hb.ne']
        rw [hcv]
        ring
      have hv_le_sq : ‖v‖ ^ 2 ≤ (Matrix.spectralNorm P * ‖x‖) ^ 2 := by
        rw [mul_pow]
        have h1 : (1 - c ^ 2) * ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖u‖ + c * ‖v‖)]
        calc
          ‖v‖ ^ 2 = 1 * ‖v‖ ^ 2 := (one_mul _).symm
          _ ≤ (Matrix.spectralNorm P ^ 2 * (1 - c ^ 2)) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1_le (sq_nonneg _)
          _ = Matrix.spectralNorm P ^ 2 * ((1 - c ^ 2) * ‖v‖ ^ 2) := by ring
          _ ≤ Matrix.spectralNorm P ^ 2 * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      nlinarith [norm_nonneg v, mul_nonneg (Matrix.spectralNorm_nonneg P) (norm_nonneg x)]

/-- Kato–Szyld equality: for any idempotent matrix `P` with `P ≠ 0` and `P ≠ 1`,
`‖I - P‖₂ = ‖P‖₂`. -/
theorem spectralNorm_one_sub_eq_of_mul_self [Fintype m] [DecidableEq m]
    {P : Matrix m m ℝ} (hP : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    Matrix.spectralNorm (1 - P) = Matrix.spectralNorm P := by
  apply le_antisymm (spectralNorm_one_sub_le_of_mul_self hP hP0)
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    simp [sub_mul, mul_sub, hP]
  have hQ0 : 1 - P ≠ 0 := sub_ne_zero.mpr hP1.symm
  have h := spectralNorm_one_sub_le_of_mul_self hQ hQ0
  simpa using h

end

end Papers.arxiv_2401_03755
