module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.Congruence4
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Low-Dimensional Complex Matrix Congruence Normal Forms ($n \le 3$)

This module establishes the complete classification of $1 \times 1$, $2 \times 2$, and $3 \times 3$
complex matrices under congruence $M \mapsto P M P^T$ ($P \in \mathrm{GL}_n(\mathbb{C})$), together
with block-diagonal congruence constructors and bilinear splitting lemmas, supporting the
$4 \times 4$ congruence classification in `Papers.arxiv_2406_07557.MatrixNormalForm4`.

## Main declarations

* `Papers.arxiv_2406_07557.mat2_G2`, `Papers.arxiv_2406_07557.mat2_H2`,
  `Papers.arxiv_2406_07557.mat3_J3`, `Papers.arxiv_2406_07557.mat3_G3`: elementary
  indecomposable congruence blocks of sizes $2$ and $3$.
* `Papers.arxiv_2406_07557.blockDiag1_2`, `Papers.arxiv_2406_07557.blockDiag1_3`,
  `Papers.arxiv_2406_07557.blockDiag2_2`: block-diagonal matrix constructors and congruence
  compatibility lemmas.
* `Papers.arxiv_2406_07557.exists_canon2_congruent`,
  `Papers.arxiv_2406_07557.exists_canon3_congruent`: canonical congruence normal forms for all
  $2 \times 2$ and $3 \times 3$ complex matrices.

## Source correspondence

* `main.tex`, lines 263–391 (inductive block decomposition of
  complex matrices under congruence).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Elementary Congruence Blocks and Block-Diagonal Sums -/

section Blocks

/-- Explicit $2 \times 2$ complex matrix from row-major entries. -/
def rowMat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

@[simp] lemma rowMat2_apply (a b c d : ℂ) (i j : Fin 2) :
    rowMat2 a b c d i j =
      match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := rfl

/-- Explicit $3 \times 3$ complex matrix from row-major entries. -/
def rowMat3 (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02
    | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12
    | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22

@[simp] lemma rowMat3_apply
    (r00 r01 r02 r10 r11 r12 r20 r21 r22 : ℂ) (i j : Fin 3) :
    rowMat3 r00 r01 r02 r10 r11 r12 r20 r21 r22 i j =
      match i, j with
      | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02
      | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12
      | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22 := rfl

/-- Indecomposable $2 \times 2$ congruence block $\begin{pmatrix} 0 & -1 \\ 1 & 1 \end{pmatrix}$
with cosquare Jordan block $J_2(-1)$. -/
def mat2_G2 : Matrix (Fin 2) (Fin 2) ℂ := rowMat2 0 (-1) 1 1

lemma mat2_G2_def : mat2_G2 = rowMat2 0 (-1) 1 1 := rfl
@[simp] lemma mat2_G2_apply (i j : Fin 2) :
    mat2_G2 i j = rowMat2 0 (-1) 1 1 i j := rfl

/-- Parameterized $2 \times 2$ congruence block
$\begin{pmatrix} 0 & 1 \\ \lambda & 0 \end{pmatrix}$. -/
def mat2_H2 (lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := rowMat2 0 1 lam 0

lemma mat2_H2_def (lam : ℂ) : mat2_H2 lam = rowMat2 0 1 lam 0 := rfl
@[simp] lemma mat2_H2_apply (lam : ℂ) (i j : Fin 2) :
    mat2_H2 lam i j = rowMat2 0 1 lam 0 i j := rfl

/-- Nilpotent $3 \times 3$ congruence block
$\begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}$. -/
def mat3_J3 : Matrix (Fin 3) (Fin 3) ℂ := rowMat3 0 1 0 0 0 1 0 0 0

lemma mat3_J3_def : mat3_J3 = rowMat3 0 1 0 0 0 1 0 0 0 := rfl
@[simp] lemma mat3_J3_apply (i j : Fin 3) :
    mat3_J3 i j = rowMat3 0 1 0 0 0 1 0 0 0 i j := rfl

/-- Indecomposable $3 \times 3$ congruence block
$\begin{pmatrix} 0 & 0 & 1 \\ 0 & -1 & -1 \\ 1 & 1 & 0 \end{pmatrix}$ with cosquare Jordan
block $J_3(1)$. -/
def mat3_G3 : Matrix (Fin 3) (Fin 3) ℂ := rowMat3 0 0 1 0 (-1) (-1) 1 1 0

lemma mat3_G3_def : mat3_G3 = rowMat3 0 0 1 0 (-1) (-1) 1 1 0 := rfl
@[simp] lemma mat3_G3_apply (i j : Fin 3) :
    mat3_G3 i j = rowMat3 0 0 1 0 (-1) (-1) 1 1 0 i j := rfl

/-- Block-diagonal sum $(a) \oplus B \in M_3(R)$ of a scalar and a $2 \times 2$ matrix. -/
def blockDiag1_2 {R : Type*} [Zero R] (a : R) (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a
    else if h1 : 1 ≤ i.1 then
      if h2 : 1 ≤ j.1 then B ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
    else 0

@[simp] lemma blockDiag1_2_apply {R : Type*} [Zero R] (a : R) (B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 3) :
    blockDiag1_2 a B i j =
      if i = 0 ∧ j = 0 then a
      else if h1 : 1 ≤ i.1 then
        if h2 : 1 ≤ j.1 then B ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
      else 0 := rfl

/-- Block-diagonal sum $(a) \oplus B \in M_4(R)$ of a scalar and a $3 \times 3$ matrix. -/
def blockDiag1_3 {R : Type*} [Zero R] (a : R) (B : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a
    else if h1 : 1 ≤ i.1 then
      if h2 : 1 ≤ j.1 then B ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
    else 0

@[simp] lemma blockDiag1_3_apply {R : Type*} [Zero R] (a : R) (B : Matrix (Fin 3) (Fin 3) R)
    (i j : Fin 4) :
    blockDiag1_3 a B i j =
      if i = 0 ∧ j = 0 then a
      else if h1 : 1 ≤ i.1 then
        if h2 : 1 ≤ j.1 then B ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ else 0
      else 0 := rfl

/-- Block-diagonal sum $A \oplus B \in M_4(R)$ of two $2 \times 2$ matrices. -/
def blockDiag2_2 {R : Type*} [Zero R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦
    if h1 : i.1 < 2 then
      if h2 : j.1 < 2 then A ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
    else if h2 : 2 ≤ j.1 then B ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
    else 0

@[simp] lemma blockDiag2_2_apply {R : Type*} [Zero R] (A B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 4) :
    blockDiag2_2 A B i j =
      if h1 : i.1 < 2 then
        if h2 : j.1 < 2 then A ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
      else if h2 : 2 ≤ j.1 then B ⟨i.1 - 2, by omega⟩ ⟨j.1 - 2, by omega⟩
      else 0 := rfl

/-- Canonical $2 \times 2$ congruence normal forms. -/
inductive Canon2 : Type
  | zero : Canon2
  | oneZero : Canon2
  | g2 : Canon2
  | h2 (lam : ℂ) : Canon2

/-- Matrix realization of a canonical $2 \times 2$ congruence normal form. -/
def Canon2.toMatrix : Canon2 → Matrix (Fin 2) (Fin 2) ℂ
  | .zero => 0
  | .oneZero => rowMat2 1 0 0 0
  | .g2 => mat2_G2
  | .h2 lam => mat2_H2 lam

@[simp] lemma Canon2.toMatrix_zero : Canon2.zero.toMatrix = 0 := rfl
@[simp] lemma Canon2.toMatrix_oneZero : Canon2.oneZero.toMatrix = rowMat2 1 0 0 0 := rfl
@[simp] lemma Canon2.toMatrix_g2 : Canon2.g2.toMatrix = mat2_G2 := rfl
@[simp] lemma Canon2.toMatrix_h2 (lam : ℂ) : (Canon2.h2 lam).toMatrix = mat2_H2 lam := rfl

/-- Canonical $3 \times 3$ congruence normal forms. -/
inductive Canon3 : Type
  | zero : Canon3
  | oneZeroZero : Canon3
  | g2Zero : Canon3
  | h2Zero (lam : ℂ) : Canon3
  | oneG2 : Canon3
  | oneH2 (lam : ℂ) : Canon3
  | j3 : Canon3
  | g3 : Canon3

/-- Matrix realization of a canonical $3 \times 3$ congruence normal form. -/
def Canon3.toMatrix : Canon3 → Matrix (Fin 3) (Fin 3) ℂ
  | .zero => 0
  | .oneZeroZero => blockDiag1_2 1 0
  | .g2Zero => rowMat3 0 (-1) 0 1 1 0 0 0 0
  | .h2Zero lam => rowMat3 0 1 0 lam 0 0 0 0 0
  | .oneG2 => blockDiag1_2 1 mat2_G2
  | .oneH2 lam => blockDiag1_2 1 (mat2_H2 lam)
  | .j3 => mat3_J3
  | .g3 => mat3_G3

@[simp] lemma Canon3.toMatrix_zero : Canon3.zero.toMatrix = 0 := rfl
@[simp] lemma Canon3.toMatrix_oneZeroZero : Canon3.oneZeroZero.toMatrix = blockDiag1_2 1 0 := rfl
@[simp] lemma Canon3.toMatrix_g2Zero :
    Canon3.g2Zero.toMatrix = rowMat3 0 (-1) 0 1 1 0 0 0 0 := rfl
@[simp] lemma Canon3.toMatrix_h2Zero (lam : ℂ) :
    (Canon3.h2Zero lam).toMatrix = rowMat3 0 1 0 lam 0 0 0 0 0 := rfl
@[simp] lemma Canon3.toMatrix_oneG2 : Canon3.oneG2.toMatrix = blockDiag1_2 1 mat2_G2 := rfl
@[simp] lemma Canon3.toMatrix_oneH2 (lam : ℂ) :
    (Canon3.oneH2 lam).toMatrix = blockDiag1_2 1 (mat2_H2 lam) := rfl
@[simp] lemma Canon3.toMatrix_j3 : Canon3.j3.toMatrix = mat3_J3 := rfl
@[simp] lemma Canon3.toMatrix_g3 : Canon3.g3.toMatrix = mat3_G3 := rfl

private lemma blockDiag1_2_mul {R : Type*} [Semiring R] (a b : R)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    blockDiag1_2 a A * blockDiag1_2 b B = blockDiag1_2 (a * b) (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag1_2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma blockDiag1_2_transpose {R : Type*} [Zero R] (a : R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (blockDiag1_2 a A)ᵀ = blockDiag1_2 a Aᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag1_2]

private lemma blockDiag1_3_mul {R : Type*} [Semiring R] (a b : R)
    (A B : Matrix (Fin 3) (Fin 3) R) :
    blockDiag1_3 a A * blockDiag1_3 b B = blockDiag1_3 (a * b) (A * B) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag1_3, Matrix.mul_apply, Fin.sum_univ_three]

private lemma blockDiag1_3_transpose {R : Type*} [Zero R] (a : R)
    (A : Matrix (Fin 3) (Fin 3) R) :
    (blockDiag1_3 a A)ᵀ = blockDiag1_3 a Aᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag1_3]

private lemma blockDiag2_2_mul {R : Type*} [Semiring R]
    (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    blockDiag2_2 A₁ B₁ * blockDiag2_2 A₂ B₂ = blockDiag2_2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2_2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma blockDiag2_2_transpose {R : Type*} [Zero R] (A B : Matrix (Fin 2) (Fin 2) R) :
    (blockDiag2_2 A B)ᵀ = blockDiag2_2 Aᵀ Bᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2_2]

theorem isCongruent_blockDiag1_2 {a b : ℂ} {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : Matrix.IsCongruent !![a] !![b]) (hA : Matrix.IsCongruent A B) :
    Matrix.IsCongruent (blockDiag1_2 a A) (blockDiag1_2 b B) := by
  rcases ha with ⟨P1, hP1⟩
  rcases hA with ⟨P2, hP2⟩
  have h1 : P1.val 0 0 * (P1⁻¹).val 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun P1.val_inv 0) 0
  have h1' : (P1⁻¹).val 0 0 * P1.val 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun P1.inv_val 0) 0
  have hone : blockDiag1_2 (1 : ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag1_2, Matrix.one_apply]
  let P : GL (Fin 3) ℂ :=
    { val := blockDiag1_2 (P1.val 0 0) P2.val
      inv := blockDiag1_2 ((P1⁻¹).val 0 0) (P2⁻¹).val
      val_inv := by rw [blockDiag1_2_mul, h1, show P2.val * (P2⁻¹).val = 1 from P2.val_inv, hone]
      inv_val := by rw [blockDiag1_2_mul, h1', show (P2⁻¹).val * P2.val = 1 from P2.inv_val, hone] }
  refine ⟨P, ?_⟩
  have hb : P1.val 0 0 * a * P1.val 0 0 = b := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hP1 0) 0
  change blockDiag1_2 (P1.val 0 0) P2.val * blockDiag1_2 a A *
      (blockDiag1_2 (P1.val 0 0) P2.val)ᵀ = blockDiag1_2 b B
  rw [blockDiag1_2_transpose, blockDiag1_2_mul, blockDiag1_2_mul, hb, hP2]

theorem isCongruent_blockDiag1_3 {a b : ℂ} {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (ha : Matrix.IsCongruent !![a] !![b]) (hA : Matrix.IsCongruent A B) :
    Matrix.IsCongruent (blockDiag1_3 a A) (blockDiag1_3 b B) := by
  rcases ha with ⟨P1, hP1⟩
  rcases hA with ⟨P2, hP2⟩
  have h1 : P1.val 0 0 * (P1⁻¹).val 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun P1.val_inv 0) 0
  have h1' : (P1⁻¹).val 0 0 * P1.val 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun P1.inv_val 0) 0
  have hone : blockDiag1_3 (1 : ℂ) (1 : Matrix (Fin 3) (Fin 3) ℂ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag1_3, Matrix.one_apply]
  let P : GL (Fin 4) ℂ :=
    { val := blockDiag1_3 (P1.val 0 0) P2.val
      inv := blockDiag1_3 ((P1⁻¹).val 0 0) (P2⁻¹).val
      val_inv := by rw [blockDiag1_3_mul, h1, show P2.val * (P2⁻¹).val = 1 from P2.val_inv, hone]
      inv_val := by rw [blockDiag1_3_mul, h1', show (P2⁻¹).val * P2.val = 1 from P2.inv_val, hone] }
  refine ⟨P, ?_⟩
  have hb : P1.val 0 0 * a * P1.val 0 0 = b := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hP1 0) 0
  change blockDiag1_3 (P1.val 0 0) P2.val * blockDiag1_3 a A *
      (blockDiag1_3 (P1.val 0 0) P2.val)ᵀ = blockDiag1_3 b B
  rw [blockDiag1_3_transpose, blockDiag1_3_mul, blockDiag1_3_mul, hb, hP2]

theorem isCongruent_blockDiag2_2 {A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Matrix.IsCongruent A₁ A₂) (hB : Matrix.IsCongruent B₁ B₂) :
    Matrix.IsCongruent (blockDiag2_2 A₁ B₁) (blockDiag2_2 A₂ B₂) := by
  rcases hA with ⟨P1, hP1⟩
  rcases hB with ⟨P2, hP2⟩
  have hone : blockDiag2_2 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2_2, Matrix.one_apply]
  let P : GL (Fin 4) ℂ :=
    { val := blockDiag2_2 P1.val P2.val
      inv := blockDiag2_2 (P1⁻¹).val (P2⁻¹).val
      val_inv := by
        rw [blockDiag2_2_mul, show P1.val * (P1⁻¹).val = 1 from P1.val_inv,
          show P2.val * (P2⁻¹).val = 1 from P2.val_inv, hone]
      inv_val := by
        rw [blockDiag2_2_mul, show (P1⁻¹).val * P1.val = 1 from P1.inv_val,
          show (P2⁻¹).val * P2.val = 1 from P2.inv_val, hone] }
  refine ⟨P, ?_⟩
  change blockDiag2_2 P1.val P2.val * blockDiag2_2 A₁ B₁ * (blockDiag2_2 P1.val P2.val)ᵀ =
      blockDiag2_2 A₂ B₂
  rw [blockDiag2_2_transpose, blockDiag2_2_mul, blockDiag2_2_mul, hP1, hP2]

end Blocks

/-! ### $1 \times 1$ and $2 \times 2$ Congruence Normal Forms -/

section DimOneTwo

private lemma isCongruent_symm {K : Type*} [CommRing K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (h : Matrix.IsCongruent M N) :
    Matrix.IsCongruent N M :=
  Matrix.IsCongruent.symm h

private lemma isCongruent_trans {K : Type*} [CommRing K] {n : ℕ}
    {M N L : Matrix (Fin n) (Fin n) K}
    (h1 : Matrix.IsCongruent M N) (h2 : Matrix.IsCongruent N L) :
    Matrix.IsCongruent M L :=
  Matrix.IsCongruent.trans h1 h2

private noncomputable def glOfDetNeZero {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (hdet : P.det ≠ 0) : GL (Fin n) K :=
  Matrix.nonsingInvUnit P (isUnit_iff_ne_zero.mpr hdet)

private lemma isCongruent_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (P : Matrix (Fin n) (Fin n) K)
    (hdet : P.det ≠ 0) (heq : P * M * Pᵀ = N) :
    Matrix.IsCongruent M N :=
  ⟨glOfDetNeZero P hdet, heq⟩

private lemma congruence2_of_fun {M N : Matrix (Fin 2) (Fin 2) ℂ}
    (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0)
    (heq : ∀ i j : Fin 2,
      (P i 0 * M 0 0 + P i 1 * M 1 0) * P j 0 +
      (P i 0 * M 0 1 + P i 1 * M 1 1) * P j 1 = N i j) :
    Matrix.IsCongruent M N := by
  refine isCongruent_of_det_ne_zero P ?_ ?_
  · rw [Matrix.det_fin_two]; exact hdet
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    exact heq i j

private lemma congruence3_of_fun {M N : Matrix (Fin 3) (Fin 3) ℂ}
    (P : Matrix (Fin 3) (Fin 3) ℂ)
    (hdet :
      P 0 0 * P 1 1 * P 2 2 - P 0 0 * P 1 2 * P 2 1 - P 0 1 * P 1 0 * P 2 2 +
      P 0 1 * P 1 2 * P 2 0 + P 0 2 * P 1 0 * P 2 1 - P 0 2 * P 1 1 * P 2 0 ≠ 0)
    (heq : ∀ i j : Fin 3,
      (P i 0 * M 0 0 + P i 1 * M 1 0 + P i 2 * M 2 0) * P j 0 +
      (P i 0 * M 0 1 + P i 1 * M 1 1 + P i 2 * M 2 1) * P j 1 +
      (P i 0 * M 0 2 + P i 1 * M 1 2 + P i 2 * M 2 2) * P j 2 = N i j) :
    Matrix.IsCongruent M N := by
  refine isCongruent_of_det_ne_zero P ?_ ?_
  · rw [Matrix.det_fin_three]; exact hdet
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply]
    exact heq i j

private lemma exists_sqrt_complex (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C z)
    (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  exact ⟨s, by simpa [sub_eq_zero] using hs⟩

/-- Every nonzero $1 \times 1$ complex matrix is congruent to `!![1]`. -/
theorem exists_congr_one_of_ne_zero {a : ℂ} (ha : a ≠ 0) :
    Matrix.IsCongruent !![a] !![1] := by
  obtain ⟨s, hs⟩ := exists_sqrt_complex a
  have hs0 : s ≠ 0 := fun h ↦ ha (by rw [← hs, h]; norm_num)
  refine isCongruent_of_det_ne_zero (Matrix.of fun _ _ ↦ s⁻¹) ?_ ?_
  · simp [hs0]
  · ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.cons_val_zero]
    calc
      s⁻¹ * a * s⁻¹ = (s ^ 2)⁻¹ * a := by rw [sq, mul_inv_rev]; ring
      _ = a⁻¹ * a := by rw [hs]
      _ = 1 := inv_mul_cancel₀ ha

private lemma exists_canon2_of_topLeft_one (u w : ℂ) :
    ∃ c : Canon2, Matrix.IsCongruent (rowMat2 1 u 0 w) c.toMatrix := by
  by_cases hu : u = 0
  · subst hu
    by_cases hw : w = 0
    · subst hw; exact ⟨.oneZero, Matrix.IsCongruent.refl _⟩
    · obtain ⟨t, ht⟩ := exists_sqrt_complex w
      have ht0 : t ≠ 0 := fun h ↦ hw (by rw [← ht, h]; norm_num)
      refine ⟨.h2 1, congruence2_of_fun
        (rowMat2 1 (Complex.I * t⁻¹) (1 / 2) (-Complex.I * t⁻¹ / 2)) ?_ ?_⟩
      · simp only [rowMat2_apply]
        intro hdet
        have hEq : -Complex.I * t⁻¹ = 0 := by linear_combination hdet
        exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (inv_ne_zero ht0) hEq
      · intro i j
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        have hwt : w * t⁻¹ ^ 2 = 1 := by rw [← ht]; field_simp [ht0]
        fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [Canon2.toMatrix, mat2_H2, rowMat2_apply])
        · calc
            (1 * 1 + Complex.I * t⁻¹ * 0) * 1 + (1 * 0 + Complex.I * t⁻¹ * w) * (Complex.I * t⁻¹)
                = 1 + Complex.I ^ 2 * (w * t⁻¹ ^ 2) := by ring
            _ = 0 := by rw [hI, hwt]; norm_num
        · calc
            (1 * 1 + Complex.I * t⁻¹ * 0) * (1 / 2) +
                (1 * 0 + Complex.I * t⁻¹ * w) * (-Complex.I * t⁻¹ / 2)
                = 1 / 2 - Complex.I ^ 2 * (w * t⁻¹ ^ 2) / 2 := by ring
            _ = 1 := by rw [hI, hwt]; norm_num
        · calc
            (1 / 2 * 1 + -Complex.I * t⁻¹ / 2 * 0) * 1 +
                (1 / 2 * 0 + -Complex.I * t⁻¹ / 2 * w) * (Complex.I * t⁻¹)
                = 1 / 2 - Complex.I ^ 2 * (w * t⁻¹ ^ 2) / 2 := by ring
            _ = 1 := by rw [hI, hwt]; norm_num
        · calc
            (1 / 2 * 1 + -Complex.I * t⁻¹ / 2 * 0) * (1 / 2) +
                (1 / 2 * 0 + -Complex.I * t⁻¹ / 2 * w) * (-Complex.I * t⁻¹ / 2)
                = 1 / 4 + Complex.I ^ 2 * (w * t⁻¹ ^ 2) / 4 := by ring
            _ = 0 := by rw [hI, hwt]; norm_num
  · have hscale : Matrix.IsCongruent (rowMat2 1 u 0 w) (rowMat2 1 1 0 (w * u⁻¹ ^ 2)) := by
      refine congruence2_of_fun (rowMat2 1 0 0 u⁻¹) ?_ ?_
      · simp only [rowMat2_apply, mul_zero, sub_zero, one_mul]
        exact inv_ne_zero hu
      · intro i j; fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [rowMat2_apply]; field_simp [hu]; ring)
    set w' : ℂ := w * u⁻¹ ^ 2
    suffices h' : ∃ c : Canon2, Matrix.IsCongruent (rowMat2 1 1 0 w') c.toMatrix by
      rcases h' with ⟨c, hc⟩; exact ⟨c, isCongruent_trans hscale hc⟩
    by_cases hw0 : w' = 0
    · refine ⟨.h2 0, congruence2_of_fun (rowMat2 1 (-1) 0 1) (by simp) ?_⟩
      intro i j; fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [Canon2.toMatrix, mat2_H2, rowMat2_apply, hw0]; ring)
    · by_cases hw4 : w' = 1 / 4
      · refine ⟨.g2, congruence2_of_fun (rowMat2 (-1) 2 1 0) (by simp) ?_⟩
        intro i j; fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [Canon2.toMatrix, mat2_G2, rowMat2_apply, hw4]; norm_num)
      · obtain ⟨d, hd⟩ := exists_sqrt_complex (1 - 4 * w')
        have hd0 : d ≠ 0 := fun h ↦ hw4 (by
          have h0 : 1 - 4 * w' = 0 := by rw [← hd, h]; norm_num
          linear_combination -h0 / 4)
        let t1 : ℂ := (1 + d) / (2 * w')
        let t2 : ℂ := (1 - d) / (2 * w')
        have ht1_eq : 1 - t1 + w' * t1 ^ 2 = 0 := by
          have h1 : (1 - t1 + w' * t1 ^ 2) * (4 * w') = -(1 - 4 * w' - d ^ 2) := by
            dsimp [t1]; field_simp [hw0]; ring
          rw [hd, sub_self, neg_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero (by norm_num) hw0)
        have ht2_eq : 1 - t2 + w' * t2 ^ 2 = 0 := by
          have h2 : (1 - t2 + w' * t2 ^ 2) * (4 * w') = -(1 - 4 * w' - d ^ 2) := by
            dsimp [t2]; field_simp [hw0]; ring
          rw [hd, sub_self, neg_zero] at h2
          exact (mul_eq_zero.mp h2).resolve_right (mul_ne_zero (by norm_num) hw0)
        have hdiff : t2 - t1 ≠ 0 := by
          intro h0
          have h1 : (t2 - t1) * w' = -d := by dsimp [t1, t2]; field_simp [hw0]; ring
          rw [h0, zero_mul] at h1
          exact hd0 (neg_eq_zero.mp h1.symm)
        let c12 : ℂ := 1 - t2 + w' * t1 * t2
        have hc12_ne : c12 ≠ 0 := by
          intro h0
          have hc12_expr : c12 * (2 * w') = 2 * w' - (1 - d) + (1 - d ^ 2) / 2 := by
            dsimp [c12, t1, t2]; field_simp [hw0]; ring
          have hc21_expr :
              (1 - t1 + w' * t1 * t2) * (2 * w') = 2 * w' - (1 + d) + (1 - d ^ 2) / 2 := by
            dsimp [t1, t2]; field_simp [hw0]; ring
          have hc12_simp : c12 * (2 * w') = 4 * w' - 1 + d := by
            rw [hc12_expr, hd]; ring
          have hc21_simp : (1 - t1 + w' * t1 * t2) * (2 * w') = 4 * w' - 1 - d := by
            rw [hc21_expr, hd]; ring
          have hprod : (c12 * (2 * w')) * ((1 - t1 + w' * t1 * t2) * (2 * w')) =
              4 * w' * (4 * w' - 1) := by
            rw [hc12_simp, hc21_simp]
            calc
              (4 * w' - 1 + d) * (4 * w' - 1 - d) = (4 * w' - 1) ^ 2 - d ^ 2 := by ring
              _ = (4 * w' - 1) ^ 2 - (1 - 4 * w') := by rw [hd]
              _ = 4 * w' * (4 * w' - 1) := by ring
          rw [h0, zero_mul, zero_mul] at hprod
          have h4w : (4 * w' : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hw0
          have hw1 : 4 * w' - 1 = 0 := (mul_eq_zero.mp hprod.symm).resolve_left h4w
          exact hw4 (by linear_combination hw1 / 4)
        refine ⟨.h2 ((1 - t1 + w' * t1 * t2) * c12⁻¹), congruence2_of_fun
          (rowMat2 c12⁻¹ (-t1 * c12⁻¹) 1 (-t2)) ?_ ?_⟩
        · simp only [rowMat2_apply]
          intro hdet
          have heq : (t1 - t2) * c12⁻¹ = 0 := by linear_combination hdet
          rcases mul_eq_zero.mp heq with hsub | hinv
          · exact hdiff (by linear_combination -hsub)
          · exact inv_ne_zero hc12_ne hinv
        · intro i j; fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [Canon2.toMatrix, mat2_H2, rowMat2_apply])
          · calc
              (c12⁻¹ * 1 + -t1 * c12⁻¹ * 0) * c12⁻¹ +
                  (c12⁻¹ * 1 + -t1 * c12⁻¹ * w') * (-t1 * c12⁻¹)
                  = c12⁻¹ ^ 2 * (1 - t1 + w' * t1 ^ 2) := by ring
              _ = 0 := by rw [ht1_eq, mul_zero]
          · calc
              (c12⁻¹ * 1 + -t1 * c12⁻¹ * 0) * 1 +
                  (c12⁻¹ * 1 + -t1 * c12⁻¹ * w') * (-t2)
                  = c12⁻¹ * c12 := by dsimp [c12]; ring
              _ = 1 := inv_mul_cancel₀ hc12_ne
          · ring
          · calc
              (1 * 1 + -t2 * 0) * 1 + (1 * 1 + -t2 * w') * -t2
                  = 1 - t2 + w' * t2 ^ 2 := by ring
              _ = 0 := ht2_eq

/-- Every $2 \times 2$ complex matrix is congruent to `c.toMatrix` for some `c : Canon2`. -/
theorem exists_canon2_congruent (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ c : Canon2, Matrix.IsCongruent M c.toMatrix := by
  by_cases ha : M 0 0 ≠ 0
  · obtain ⟨s, hs⟩ := exists_sqrt_complex (M 0 0)
    have hs0 : s ≠ 0 := fun h ↦ ha (by rw [← hs, h]; norm_num)
    let c1 : ℂ := M 1 0 * s⁻¹ ^ 2
    let u : ℂ := (M 0 1 - M 1 0) * s⁻¹ ^ 2
    let w : ℂ := (M 1 1 - M 1 0 * M 0 1 * s⁻¹ ^ 2) * s⁻¹ ^ 2
    have hstep : Matrix.IsCongruent M (rowMat2 1 u 0 w) := by
      refine congruence2_of_fun (rowMat2 s⁻¹ 0 (-c1 * s⁻¹) s⁻¹) ?_ ?_
      · simp only [rowMat2_apply, zero_mul, sub_zero]
        exact mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero hs0)
      · intro i j
        have h00 : M 0 0 * s⁻¹ ^ 2 = 1 := by rw [← hs]; field_simp [hs0]
        fin_cases i <;> fin_cases j <;> (dsimp only; simp only [rowMat2_apply])
        · calc
            (s⁻¹ * M 0 0 + 0 * M 1 0) * s⁻¹ + (s⁻¹ * M 0 1 + 0 * M 1 1) * 0
                = M 0 0 * s⁻¹ ^ 2 := by ring
            _ = 1 := h00
        · calc
            (s⁻¹ * M 0 0 + 0 * M 1 0) * (-c1 * s⁻¹) + (s⁻¹ * M 0 1 + 0 * M 1 1) * s⁻¹
                = (M 0 1 - M 1 0 * (M 0 0 * s⁻¹ ^ 2)) * s⁻¹ ^ 2 := by dsimp [c1]; ring
            _ = u := by rw [h00, mul_one]
        · calc
            (-c1 * s⁻¹ * M 0 0 + s⁻¹ * M 1 0) * s⁻¹ +
                (-c1 * s⁻¹ * M 0 1 + s⁻¹ * M 1 1) * 0
                = M 1 0 * s⁻¹ ^ 2 * (1 - M 0 0 * s⁻¹ ^ 2) := by dsimp [c1]; ring
            _ = 0 := by rw [h00]; ring
        · calc
            (-c1 * s⁻¹ * M 0 0 + s⁻¹ * M 1 0) * (-c1 * s⁻¹) +
                (-c1 * s⁻¹ * M 0 1 + s⁻¹ * M 1 1) * s⁻¹
                = (M 1 1 - M 1 0 * M 0 1 * s⁻¹ ^ 2 +
                    M 1 0 ^ 2 * s⁻¹ ^ 2 * (M 0 0 * s⁻¹ ^ 2 - 1)) * s⁻¹ ^ 2 := by
                  dsimp [c1]; ring
            _ = w := by rw [h00]; ring
    obtain ⟨c, hc⟩ := exists_canon2_of_topLeft_one u w
    exact ⟨c, isCongruent_trans hstep hc⟩
  · push Not at ha
    by_cases hd : M 1 1 ≠ 0
    · let M' : Matrix (Fin 2) (Fin 2) ℂ := rowMat2 (M 1 1) (M 1 0) (M 0 1) (M 0 0)
      have hswap : Matrix.IsCongruent M M' := by
        refine congruence2_of_fun (rowMat2 0 1 1 0) (by simp) ?_
        intro i j; fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [M', rowMat2_apply]; ring)
      have hM'00 : M' 0 0 ≠ 0 := by simpa [M'] using hd
      obtain ⟨s, hs⟩ := exists_sqrt_complex (M' 0 0)
      have hs0 : s ≠ 0 := fun h ↦ hM'00 (by rw [← hs, h]; norm_num)
      let c1 : ℂ := M' 1 0 * s⁻¹ ^ 2
      let u : ℂ := (M' 0 1 - M' 1 0) * s⁻¹ ^ 2
      let w : ℂ := (M' 1 1 - M' 1 0 * M' 0 1 * s⁻¹ ^ 2) * s⁻¹ ^ 2
      have hstep : Matrix.IsCongruent M' (rowMat2 1 u 0 w) := by
        refine congruence2_of_fun (rowMat2 s⁻¹ 0 (-c1 * s⁻¹) s⁻¹) ?_ ?_
        · simp only [rowMat2_apply, zero_mul, sub_zero]
          exact mul_ne_zero (inv_ne_zero hs0) (inv_ne_zero hs0)
        · intro i j
          have h00 : M' 0 0 * s⁻¹ ^ 2 = 1 := by rw [← hs]; field_simp [hs0]
          fin_cases i <;> fin_cases j <;> (dsimp only; simp only [rowMat2_apply])
          · calc
              (s⁻¹ * M' 0 0 + 0 * M' 1 0) * s⁻¹ + (s⁻¹ * M' 0 1 + 0 * M' 1 1) * 0
                  = M' 0 0 * s⁻¹ ^ 2 := by ring
              _ = 1 := h00
          · calc
              (s⁻¹ * M' 0 0 + 0 * M' 1 0) * (-c1 * s⁻¹) + (s⁻¹ * M' 0 1 + 0 * M' 1 1) * s⁻¹
                  = (M' 0 1 - M' 1 0 * (M' 0 0 * s⁻¹ ^ 2)) * s⁻¹ ^ 2 := by dsimp [c1]; ring
              _ = u := by rw [h00, mul_one]
          · calc
              (-c1 * s⁻¹ * M' 0 0 + s⁻¹ * M' 1 0) * s⁻¹ +
                  (-c1 * s⁻¹ * M' 0 1 + s⁻¹ * M' 1 1) * 0
                  = M' 1 0 * s⁻¹ ^ 2 * (1 - M' 0 0 * s⁻¹ ^ 2) := by dsimp [c1]; ring
              _ = 0 := by rw [h00]; ring
          · calc
              (-c1 * s⁻¹ * M' 0 0 + s⁻¹ * M' 1 0) * (-c1 * s⁻¹) +
                  (-c1 * s⁻¹ * M' 0 1 + s⁻¹ * M' 1 1) * s⁻¹
                  = (M' 1 1 - M' 1 0 * M' 0 1 * s⁻¹ ^ 2 +
                      M' 1 0 ^ 2 * s⁻¹ ^ 2 * (M' 0 0 * s⁻¹ ^ 2 - 1)) * s⁻¹ ^ 2 := by
                    dsimp [c1]; ring
              _ = w := by rw [h00]; ring
      obtain ⟨c, hc⟩ := exists_canon2_of_topLeft_one u w
      exact ⟨c, isCongruent_trans hswap (isCongruent_trans hstep hc)⟩
    · push Not at hd
      by_cases hb : M 0 1 ≠ 0
      · refine ⟨.h2 (M 1 0 * (M 0 1)⁻¹), congruence2_of_fun
          (rowMat2 (M 0 1)⁻¹ 0 0 1) (by simp [inv_ne_zero hb]) ?_⟩
        intro i j; fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [Canon2.toMatrix, mat2_H2, rowMat2_apply, ha, hd];
           simp [inv_mul_cancel₀ hb, mul_comm])
      · push Not at hb
        by_cases hc : M 1 0 ≠ 0
        · refine ⟨.h2 0, congruence2_of_fun
            (rowMat2 0 (M 1 0)⁻¹ 1 0) (by simp [inv_ne_zero hc]) ?_⟩
          intro i j; fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [Canon2.toMatrix, mat2_H2, rowMat2_apply, ha, hb, hd];
             simp [inv_mul_cancel₀ hc])
        · push Not at hc
          refine ⟨.zero, ?_⟩
          have hM0 : M = Canon2.zero.toMatrix := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [Canon2.toMatrix, ha, hb, hc, hd]
          rw [hM0]
          exact Matrix.IsCongruent.refl _

end DimOneTwo

/-! ### $3 \times 3$ Congruence Normal Forms -/

section DimThree

private lemma exists_canon3_of_blockDiag1_2 (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ c : Canon3, Matrix.IsCongruent (blockDiag1_2 1 B) c.toMatrix := by
  obtain ⟨c2, hc2⟩ := exists_canon2_congruent B
  have hblk : Matrix.IsCongruent (blockDiag1_2 1 B) (blockDiag1_2 1 c2.toMatrix) :=
    isCongruent_blockDiag1_2 (Matrix.IsCongruent.refl _) hc2
  cases c2 with
  | zero =>
    refine ⟨.oneZeroZero, ?_⟩
    simpa [Canon2.toMatrix, Canon3.toMatrix] using hblk
  | oneZero =>
    refine ⟨.h2Zero 1, isCongruent_trans hblk ?_⟩
    refine congruence3_of_fun
      (rowMat3 (1 / 2) (Complex.I / 2) 0 1 (-Complex.I) 0 0 0 1) ?_ ?_
    · simp only [rowMat3_apply]
      intro hdet
      have hEq : -Complex.I = 0 := by linear_combination hdet
      exact Complex.I_ne_zero (neg_eq_zero.mp hEq)
    · intro i j
      fin_cases i <;> fin_cases j <;>
        (dsimp only; simp only [Canon3.toMatrix, Canon2.toMatrix, blockDiag1_2, Matrix.of_apply,
          rowMat2_apply, rowMat3_apply]; ring_nf; simp [Complex.I_sq]) <;> norm_num
  | g2 =>
    refine ⟨.oneG2, ?_⟩
    simpa [Canon2.toMatrix, Canon3.toMatrix] using hblk
  | h2 lam =>
    refine ⟨.oneH2 lam, ?_⟩
    simpa [Canon2.toMatrix, Canon3.toMatrix] using hblk

private lemma exists_canon3_of_symm (M : Matrix (Fin 3) (Fin 3) ℂ) (hsymm : Mᵀ = M) :
    ∃ c : Canon3, Matrix.IsCongruent M c.toMatrix := by
  have h10 : M 1 0 = M 0 1 := congrFun (congrFun hsymm 0) 1
  have h20 : M 2 0 = M 0 2 := congrFun (congrFun hsymm 0) 2
  have h21 : M 2 1 = M 1 2 := congrFun (congrFun hsymm 1) 2
  have hpivot : ∀ N : Matrix (Fin 3) (Fin 3) ℂ,
      N 1 0 = N 0 1 → N 2 0 = N 0 2 → N 2 1 = N 1 2 → N 0 0 ≠ 0 →
      ∃ c : Canon3, Matrix.IsCongruent N c.toMatrix := by
    intro N hN10 hN20 hN21 hN00
    obtain ⟨s, hs⟩ := exists_sqrt_complex (N 0 0)
    have hs0 : s ≠ 0 := fun h ↦ hN00 (by rw [← hs, h]; norm_num)
    let c1 : ℂ := N 0 1 * s⁻¹ ^ 2
    let c2 : ℂ := N 0 2 * s⁻¹ ^ 2
    let B : Matrix (Fin 2) (Fin 2) ℂ := rowMat2
      ((N 1 1 - c1 * N 0 1) * s⁻¹ ^ 2) ((N 1 2 - c1 * N 0 2) * s⁻¹ ^ 2)
      ((N 1 2 - c2 * N 0 1) * s⁻¹ ^ 2) ((N 2 2 - c2 * N 0 2) * s⁻¹ ^ 2)
    have hstep : Matrix.IsCongruent N (blockDiag1_2 1 B) := by
      refine congruence3_of_fun
        (rowMat3 s⁻¹ 0 0 (-c1 * s⁻¹) s⁻¹ 0 (-c2 * s⁻¹) 0 s⁻¹) ?_ ?_
      · simp only [rowMat3_apply]
        intro hdet
        have hEq : s⁻¹ ^ 3 = 0 := by linear_combination hdet
        exact pow_ne_zero 3 (inv_ne_zero hs0) hEq
      · intro i j
        have h00 : N 0 0 * s⁻¹ ^ 2 = 1 := by rw [← hs]; field_simp [hs0]
        fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [blockDiag1_2, Matrix.of_apply, rowMat3_apply, rowMat2_apply,
            B, hN10, hN20, hN21])
        · calc _ = N 0 0 * s⁻¹ ^ 2 := by ring
            _ = 1 := h00
        · calc _ = N 0 1 * s⁻¹ ^ 2 * (1 - N 0 0 * s⁻¹ ^ 2) := by dsimp [c1]; ring
            _ = 0 := by rw [h00]; ring
        · calc _ = N 0 2 * s⁻¹ ^ 2 * (1 - N 0 0 * s⁻¹ ^ 2) := by dsimp [c2]; ring
            _ = 0 := by rw [h00]; ring
        · calc _ = N 0 1 * s⁻¹ ^ 2 * (1 - N 0 0 * s⁻¹ ^ 2) := by dsimp [c1]; ring
            _ = 0 := by rw [h00]; ring
        · calc _ = (N 1 1 - c1 * N 0 1 + c1 * N 0 1 * (N 0 0 * s⁻¹ ^ 2 - 1)) * s⁻¹ ^ 2 := by
                  dsimp [c1]; ring
            _ = (N 1 1 - c1 * N 0 1) * s⁻¹ ^ 2 := by rw [h00]; ring
        · calc _ = (N 1 2 - c1 * N 0 2 + c2 * N 0 1 * (N 0 0 * s⁻¹ ^ 2 - 1)) * s⁻¹ ^ 2 := by
                  dsimp [c1, c2]; ring
            _ = (N 1 2 - c1 * N 0 2) * s⁻¹ ^ 2 := by rw [h00]; ring
        · calc _ = N 0 2 * s⁻¹ ^ 2 * (1 - N 0 0 * s⁻¹ ^ 2) := by dsimp [c2]; ring
            _ = 0 := by rw [h00]; ring
        · calc _ = (N 1 2 - c2 * N 0 1 + c1 * N 0 2 * (N 0 0 * s⁻¹ ^ 2 - 1)) * s⁻¹ ^ 2 := by
                  dsimp [c1, c2]; ring
            _ = (N 1 2 - c2 * N 0 1) * s⁻¹ ^ 2 := by rw [h00]; ring
        · calc _ = (N 2 2 - c2 * N 0 2 + c2 * N 0 2 * (N 0 0 * s⁻¹ ^ 2 - 1)) * s⁻¹ ^ 2 := by
                  dsimp [c2]; ring
            _ = (N 2 2 - c2 * N 0 2) * s⁻¹ ^ 2 := by rw [h00]; ring
    obtain ⟨c, hc⟩ := exists_canon3_of_blockDiag1_2 B
    exact ⟨c, isCongruent_trans hstep hc⟩
  by_cases h00 : M 0 0 ≠ 0
  · exact hpivot M h10 h20 h21 h00
  · push Not at h00
    by_cases h11 : M 1 1 ≠ 0
    · let N := rowMat3 (M 1 1) (M 0 1) (M 1 2) (M 0 1) 0 (M 0 2) (M 1 2) (M 0 2) (M 2 2)
      have hswap : Matrix.IsCongruent M N := by
        refine congruence3_of_fun (rowMat3 0 1 0 1 0 0 0 0 1) (by simp) ?_
        intro i j; fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [N, rowMat3_apply, h00, h10, h20, h21]; ring)
      obtain ⟨c, hc⟩ :=
        hpivot N (by simp [N]) (by simp [N]) (by simp [N]) (by simpa [N] using h11)
      exact ⟨c, isCongruent_trans hswap hc⟩
    · push Not at h11
      by_cases h22 : M 2 2 ≠ 0
      · let N := rowMat3 (M 2 2) (M 1 2) (M 0 2) (M 1 2) 0 (M 0 1) (M 0 2) (M 0 1) 0
        have hswap : Matrix.IsCongruent M N := by
          refine congruence3_of_fun (rowMat3 0 0 1 0 1 0 1 0 0) (by simp) ?_
          intro i j; fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [N, rowMat3_apply, h00, h11, h10, h20, h21]; ring)
        obtain ⟨c, hc⟩ :=
          hpivot N (by simp [N]) (by simp [N]) (by simp [N]) (by simpa [N] using h22)
        exact ⟨c, isCongruent_trans hswap hc⟩
      · push Not at h22
        by_cases h01 : M 0 1 ≠ 0
        · let N := rowMat3 (2 * M 0 1) (M 0 1) (M 0 2 + M 1 2)
            (M 0 1) 0 (M 1 2) (M 0 2 + M 1 2) (M 1 2) 0
          have hstep : Matrix.IsCongruent M N := by
            refine congruence3_of_fun (rowMat3 1 1 0 0 1 0 0 0 1) (by simp) ?_
            intro i j; fin_cases i <;> fin_cases j <;>
              (dsimp only; simp only [N, rowMat3_apply, h00, h11, h22, h10, h20, h21]; ring)
          obtain ⟨c, hc⟩ := hpivot N (by simp [N]) (by simp [N]) (by simp [N])
            (by simp [N, h01])
          exact ⟨c, isCongruent_trans hstep hc⟩
        · push Not at h01
          by_cases h02 : M 0 2 ≠ 0
          · let N := rowMat3 (2 * M 0 2) (M 1 2) (M 0 2) (M 1 2) 0 (M 1 2) (M 0 2) (M 1 2) 0
            have hstep : Matrix.IsCongruent M N := by
              refine congruence3_of_fun (rowMat3 1 0 1 0 1 0 0 0 1) (by simp) ?_
              intro i j; fin_cases i <;> fin_cases j <;>
                (dsimp only; simp only [N, rowMat3_apply, h00, h11, h22, h01, h10, h20, h21]; ring)
            obtain ⟨c, hc⟩ := hpivot N (by simp [N]) (by simp [N]) (by simp [N])
              (by simp [N, h02])
            exact ⟨c, isCongruent_trans hstep hc⟩
          · push Not at h02
            by_cases h12 : M 1 2 ≠ 0
            · let N := rowMat3 (2 * M 1 2) 0 (M 1 2) 0 0 0 (M 1 2) 0 0
              have hstep : Matrix.IsCongruent M N := by
                refine congruence3_of_fun (rowMat3 0 1 1 1 0 0 0 0 1) (by simp) ?_
                intro i j; fin_cases i <;> fin_cases j <;>
                  (dsimp only; simp only [N, rowMat3_apply, h00, h11, h22, h01, h02, h10, h20, h21];
                   ring)
              obtain ⟨c, hc⟩ := hpivot N (by simp [N]) (by simp [N]) (by simp [N])
                (by simp [N, h12])
              exact ⟨c, isCongruent_trans hstep hc⟩
            · push Not at h12
              refine ⟨.zero, ?_⟩
              have hM0 : M = Canon3.zero.toMatrix := by
                ext i j; fin_cases i <;> fin_cases j <;>
                  simp [Canon3.toMatrix, h00, h11, h22, h01, h02, h12, h10, h20, h21]
              rw [hM0]
              exact Matrix.IsCongruent.refl _

private lemma exists_canon3_of_skew_norm (a b c e d f : ℂ) :
    ∃ x : Canon3, Matrix.IsCongruent (rowMat3 a (b + 1) c (b - 1) d e c e f) x.toMatrix := by
  by_cases hf : f ≠ 0
  · obtain ⟨t, ht⟩ := exists_sqrt_complex f
    have ht0 : t ≠ 0 := fun h ↦ hf (by rw [← ht, h]; norm_num)
    let B : Matrix (Fin 2) (Fin 2) ℂ := rowMat2
      (a - c ^ 2 * t⁻¹ ^ 2) (b - c * e * t⁻¹ ^ 2 + 1)
      (b - c * e * t⁻¹ ^ 2 - 1) (d - e ^ 2 * t⁻¹ ^ 2)
    have hstep : Matrix.IsCongruent
        (rowMat3 a (b + 1) c (b - 1) d e c e f) (blockDiag1_2 1 B) := by
      refine congruence3_of_fun
        (rowMat3 0 0 t⁻¹ 1 0 (-c * f⁻¹) 0 1 (-e * f⁻¹)) ?_ ?_
      · simp only [rowMat3_apply]
        intro hdet
        have hEq : t⁻¹ = 0 := by linear_combination hdet
        exact inv_ne_zero ht0 hEq
      · intro i j
        have hft : f * t⁻¹ ^ 2 = 1 := by rw [← ht]; field_simp [ht0]
        have hfinv : f * f⁻¹ = 1 := mul_inv_cancel₀ hf
        have hfinv2 : f⁻¹ = t⁻¹ ^ 2 := by
          calc f⁻¹ = (f * t⁻¹ ^ 2) * f⁻¹ := by rw [hft, one_mul]
            _ = (f * f⁻¹) * t⁻¹ ^ 2 := by ring
            _ = t⁻¹ ^ 2 := by rw [hfinv, one_mul]
        fin_cases i <;> fin_cases j <;>
          (dsimp only; simp only [blockDiag1_2, Matrix.of_apply, rowMat3_apply, rowMat2_apply, B])
        · calc _ = f * t⁻¹ ^ 2 := by ring
            _ = 1 := hft
        · calc _ = c * t⁻¹ * (1 - f * f⁻¹) := by ring
            _ = 0 := by rw [hfinv]; ring
        · calc _ = e * t⁻¹ * (1 - f * f⁻¹) := by ring
            _ = 0 := by rw [hfinv]; ring
        · calc _ = c * t⁻¹ * (1 - f * f⁻¹) := by ring
            _ = 0 := by rw [hfinv]; ring
        · calc _ = a - c ^ 2 * f⁻¹ + c ^ 2 * f⁻¹ * (f * f⁻¹ - 1) := by ring
            _ = a - c ^ 2 * t⁻¹ ^ 2 := by rw [hfinv, hfinv2]; ring
        · calc _ = b + 1 - c * e * f⁻¹ + c * e * f⁻¹ * (f * f⁻¹ - 1) := by ring
            _ = b - c * e * t⁻¹ ^ 2 + 1 := by rw [hfinv, hfinv2]; ring
        · calc _ = e * t⁻¹ * (1 - f * f⁻¹) := by ring
            _ = 0 := by rw [hfinv]; ring
        · calc _ = b - 1 - c * e * f⁻¹ + c * e * f⁻¹ * (f * f⁻¹ - 1) := by ring
            _ = b - c * e * t⁻¹ ^ 2 - 1 := by rw [hfinv, hfinv2]; ring
        · calc _ = d - e ^ 2 * f⁻¹ + e ^ 2 * f⁻¹ * (f * f⁻¹ - 1) := by ring
            _ = d - e ^ 2 * t⁻¹ ^ 2 := by rw [hfinv, hfinv2]; ring
    obtain ⟨x, hx⟩ := exists_canon3_of_blockDiag1_2 B
    exact ⟨x, isCongruent_trans hstep hx⟩
  · push Not at hf
    subst hf
    by_cases hce : c = 0 ∧ e = 0
    · rcases hce with ⟨rfl, rfl⟩
      obtain ⟨c2, hc2⟩ := exists_canon2_congruent (rowMat2 a (b + 1) (b - 1) d)
      rcases hc2 with ⟨P2, hP2⟩
      have hdetP2 : P2.val 0 0 * P2.val 1 1 - P2.val 0 1 * P2.val 1 0 ≠ 0 := by
        rw [← Matrix.det_fin_two]
        exact (Matrix.isUnit_iff_isUnit_det P2.val).mp P2.isUnit |>.ne_zero
      have hlift : Matrix.IsCongruent
          (rowMat3 a (b + 1) 0 (b - 1) d 0 0 0 0)
          (rowMat3 (c2.toMatrix 0 0) (c2.toMatrix 0 1) 0
            (c2.toMatrix 1 0) (c2.toMatrix 1 1) 0 0 0 0) := by
        refine congruence3_of_fun
          (rowMat3 (P2.val 0 0) (P2.val 0 1) 0 (P2.val 1 0) (P2.val 1 1) 0 0 0 1)
          (by simp [hdetP2]) ?_
        intro i j
        have he00 := congrFun (congrFun hP2 0) 0
        have he01 := congrFun (congrFun hP2 0) 1
        have he10 := congrFun (congrFun hP2 1) 0
        have he11 := congrFun (congrFun hP2 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
          rowMat2_apply] at he00 he01 he10 he11
        fin_cases i <;> fin_cases j <;> (dsimp only; simp only [rowMat3_apply])
        · simpa using he00
        · simpa using he01
        · ring
        · simpa using he10
        · simpa using he11
        · ring
        · ring
        · ring
        · ring
      cases c2 with
      | zero =>
        refine ⟨.zero, ?_⟩
        convert hlift using 2
        ext i j; fin_cases i <;> fin_cases j <;> simp [Canon2.toMatrix, Canon3.toMatrix]
      | oneZero =>
        refine ⟨.oneZeroZero, ?_⟩
        convert hlift using 2
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Canon2.toMatrix, Canon3.toMatrix, blockDiag1_2]
      | g2 =>
        refine ⟨.g2Zero, ?_⟩
        convert hlift using 2
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Canon2.toMatrix, Canon3.toMatrix, mat2_G2]
      | h2 lam =>
        refine ⟨.h2Zero lam, ?_⟩
        convert hlift using 2
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Canon2.toMatrix, Canon3.toMatrix, mat2_H2]
    · have hnorm_ce : ∃ a' b' d' : ℂ, Matrix.IsCongruent
          (rowMat3 a (b + 1) c (b - 1) d e c e 0)
          (rowMat3 a' (b' + 1) 0 (b' - 1) d' 1 0 1 0) := by
        by_cases hc : c ≠ 0
        · refine ⟨a * e ^ 2 - 2 * b * c * e + c ^ 2 * d, a * e * c⁻¹ - b, a * c⁻¹ ^ 2,
            congruence3_of_fun (rowMat3 e (-c) 0 c⁻¹ 0 0 0 0 1) ?_ ?_⟩
          · simp only [rowMat3_apply]
            intro hdet
            have hEq : c * c⁻¹ = 0 := by linear_combination hdet
            exact one_ne_zero ((mul_inv_cancel₀ hc).symm.trans hEq)
          · intro i j; fin_cases i <;> fin_cases j <;>
              (dsimp only; simp only [rowMat3_apply]; field_simp [hc]; ring)
        · push Not at hc
          subst hc
          have he : e ≠ 0 := fun h ↦ hce ⟨rfl, h⟩
          refine ⟨a * e ^ 2, b, d * e⁻¹ ^ 2,
            congruence3_of_fun (rowMat3 e 0 0 0 e⁻¹ 0 0 0 1) ?_ ?_⟩
          · simp only [rowMat3_apply]
            intro hdet
            have hEq : e * e⁻¹ = 0 := by linear_combination hdet
            exact one_ne_zero ((mul_inv_cancel₀ he).symm.trans hEq)
          · intro i j; fin_cases i <;> fin_cases j <;>
              (dsimp only; simp only [rowMat3_apply]; field_simp [he]; ring)
      rcases hnorm_ce with ⟨a', b', d', hstep⟩
      by_cases ha' : a' = 0
      · subst ha'
        refine ⟨.j3, isCongruent_trans hstep (congruence3_of_fun
          (rowMat3 (1 / 2) 0 ((1 - b') / 2) 0 1 (-d' / 2) (-1 / 2) 0 ((1 + b') / 2))
          ?_ ?_)⟩
        · simp only [rowMat3_apply]
          intro hdet
          have hEq : (1 / 2 : ℂ) = 0 := by linear_combination hdet
          norm_num at hEq
        · intro i j; fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [Canon3.toMatrix, mat3_J3, rowMat3_apply]; ring)
      · obtain ⟨s, hs⟩ := exists_sqrt_complex (-a')
        have hs0 : s ≠ 0 := fun h ↦ ha' (by
          have h0 : -a' = 0 := by rw [← hs, h]; norm_num
          linear_combination -h0)
        have ha'_eq : a' = -s ^ 2 := eq_neg_of_add_eq_zero_left (by linear_combination hs)
        refine ⟨.g3, isCongruent_trans hstep (congruence3_of_fun
          (rowMat3 0 0 s⁻¹ (-s⁻¹) 0 (b' * s⁻¹) 0 s (-d' * s / 2)) ?_ ?_)⟩
        · simp only [rowMat3_apply]
          intro hdet
          have hEq : s * s⁻¹ ^ 2 = 0 := by linear_combination -hdet
          exact mul_ne_zero hs0 (pow_ne_zero 2 (inv_ne_zero hs0)) hEq
        · intro i j; fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [Canon3.toMatrix, mat3_G3, rowMat3_apply, ha'_eq];
             field_simp [hs0]; ring)

/-- Every $3 \times 3$ complex matrix is congruent to `c.toMatrix` for some `c : Canon3`. -/
theorem exists_canon3_congruent (M : Matrix (Fin 3) (Fin 3) ℂ) :
    ∃ c : Canon3, Matrix.IsCongruent M c.toMatrix := by
  by_cases hsymm : Mᵀ = M
  · exact exists_canon3_of_symm M hsymm
  · have hskew : ∀ N : Matrix (Fin 3) (Fin 3) ℂ, N 0 1 - N 1 0 ≠ 0 →
        ∃ c : Canon3, Matrix.IsCongruent N c.toMatrix := by
      intro N hk01
      let k01 : ℂ := N 0 1 - N 1 0
      let k02 : ℂ := N 0 2 - N 2 0
      let k12 : ℂ := N 1 2 - N 2 1
      let P : Matrix (Fin 3) (Fin 3) ℂ :=
        rowMat3 (2 * k01⁻¹) 0 0 0 1 0 (k12 * k01⁻¹) (-k02 * k01⁻¹) 1
      let M₁ : Matrix (Fin 3) (Fin 3) ℂ := P * N * Pᵀ
      have hPdet : P.det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [P, rowMat3_apply]
        intro hdet
        have hEq : 2 * k01⁻¹ = 0 := by linear_combination hdet
        exact mul_ne_zero (by norm_num) (inv_ne_zero hk01) hEq
      have hM₁ : M₁ = rowMat3 (M₁ 0 0) (M₁ 0 1 - 1 + 1) (M₁ 0 2)
          (M₁ 0 1 - 1 - 1) (M₁ 1 1) (M₁ 1 2) (M₁ 0 2) (M₁ 1 2) (M₁ 2 2) := by
        have h01 : M₁ 0 1 - M₁ 1 0 = 2 := by
          simp only [M₁, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, P,
            rowMat3_apply]
          have hinv : k01 * k01⁻¹ = 1 := mul_inv_cancel₀ hk01
          calc _ = 2 * (k01 * k01⁻¹) := by dsimp [k01]; ring
            _ = 2 := by rw [hinv, mul_one]
        have h02 : M₁ 2 0 = M₁ 0 2 := by
          simp only [M₁, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, P,
            rowMat3_apply]
          have hdiff :
              (k12 * k01⁻¹ * N 0 0 + -k02 * k01⁻¹ * N 1 0 + 1 * N 2 0) * (2 * k01⁻¹) +
              (k12 * k01⁻¹ * N 0 1 + -k02 * k01⁻¹ * N 1 1 + 1 * N 2 1) * 0 +
              (k12 * k01⁻¹ * N 0 2 + -k02 * k01⁻¹ * N 1 2 + 1 * N 2 2) * 0 -
              ((2 * k01⁻¹ * N 0 0 + 0 * N 1 0 + 0 * N 2 0) * (k12 * k01⁻¹) +
              (2 * k01⁻¹ * N 0 1 + 0 * N 1 1 + 0 * N 2 1) * (-k02 * k01⁻¹) +
              (2 * k01⁻¹ * N 0 2 + 0 * N 1 2 + 0 * N 2 2) * 1) =
              2 * k01⁻¹ * (k02 * (k01 * k01⁻¹) - k02) := by
            dsimp [k01, k02, k12]; ring
          rw [mul_inv_cancel₀ hk01] at hdiff
          linear_combination hdiff
        have h12 : M₁ 2 1 = M₁ 1 2 := by
          simp only [M₁, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, P,
            rowMat3_apply]
          have hdiff :
              (k12 * k01⁻¹ * N 0 0 + -k02 * k01⁻¹ * N 1 0 + 1 * N 2 0) * 0 +
              (k12 * k01⁻¹ * N 0 1 + -k02 * k01⁻¹ * N 1 1 + 1 * N 2 1) * 1 +
              (k12 * k01⁻¹ * N 0 2 + -k02 * k01⁻¹ * N 1 2 + 1 * N 2 2) * 0 -
              ((0 * N 0 0 + 1 * N 1 0 + 0 * N 2 0) * (k12 * k01⁻¹) +
              (0 * N 0 1 + 1 * N 1 1 + 0 * N 2 1) * (-k02 * k01⁻¹) +
              (0 * N 0 2 + 1 * N 1 2 + 0 * N 2 2) * 1) =
              k12 * (k01 * k01⁻¹) - k12 := by
            dsimp [k01, k02, k12]; ring
          rw [mul_inv_cancel₀ hk01] at hdiff
          linear_combination hdiff
        ext i j; fin_cases i <;> fin_cases j <;> simp [rowMat3_apply, h02, h12]
        linear_combination -h01
      obtain ⟨c, hc⟩ := exists_canon3_of_skew_norm
        (M₁ 0 0) (M₁ 0 1 - 1) (M₁ 0 2) (M₁ 1 2) (M₁ 1 1) (M₁ 2 2)
      refine ⟨c, isCongruent_trans (isCongruent_of_det_ne_zero P hPdet rfl) ?_⟩
      change M₁.IsCongruent c.toMatrix
      rw [hM₁]; exact hc
    by_cases hk01 : M 0 1 - M 1 0 ≠ 0
    · exact hskew M hk01
    · push Not at hk01
      by_cases hk02 : M 0 2 - M 2 0 ≠ 0
      · let N := rowMat3 (M 0 0) (M 0 2) (M 0 1) (M 2 0) (M 2 2) (M 2 1) (M 1 0) (M 1 2) (M 1 1)
        have hswap : Matrix.IsCongruent M N := by
          refine congruence3_of_fun (rowMat3 1 0 0 0 0 1 0 1 0) (by simp) ?_
          intro i j; fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [N, rowMat3_apply]; ring)
        obtain ⟨c, hc⟩ := hskew N (by simpa [N] using hk02)
        exact ⟨c, isCongruent_trans hswap hc⟩
      · push Not at hk02
        have hk12 : M 1 2 - M 2 1 ≠ 0 := by
          intro h12
          apply hsymm
          ext i j; fin_cases i <;> fin_cases j <;> simp
          · linear_combination -hk01
          · linear_combination -hk02
          · linear_combination hk01
          · linear_combination -h12
          · linear_combination hk02
          · linear_combination h12
        let N := rowMat3 (M 1 1) (M 1 2) (M 1 0) (M 2 1) (M 2 2) (M 2 0) (M 0 1) (M 0 2) (M 0 0)
        have hcyc : Matrix.IsCongruent M N := by
          refine congruence3_of_fun (rowMat3 0 1 0 0 0 1 1 0 0) (by simp) ?_
          intro i j; fin_cases i <;> fin_cases j <;>
            (dsimp only; simp only [N, rowMat3_apply]; ring)
        obtain ⟨c, hc⟩ := hskew N (by simpa [N] using hk12)
        exact ⟨c, isCongruent_trans hcyc hc⟩

end DimThree

end Papers.arxiv_2406_07557
