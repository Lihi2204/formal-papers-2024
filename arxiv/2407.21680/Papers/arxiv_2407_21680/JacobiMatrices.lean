/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Ignacio Zurrián, "The
   Pascal matrix, commuting tridiagonal operators and Fourier algebras", arXiv:2407.21680,
   https://arxiv.org/abs/2407.21680, DOI: https://doi.org/10.1016/j.laa.2025.09.023. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PascalMatrix
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Semi-Infinite and Finite Pascal–Jacobi Matrices and Simple-Spectrum Eigenbasis Sharing

This module formalizes the semi-infinite tridiagonal Jacobi matrices $J$ and $\widetilde{J}$, the
block-decoupled semi-infinite matrix pencil $N^2 J - \widetilde{J}$, and its $N \times N$ upper-left
principal submatrix $J_N$ introduced by Casper and Zurrián (`arXiv:2407.21680`), together with the
complete simple-spectrum and commuting-operator eigenbasis-sharing theory of $J_N$.

## Main declarations

* `pascalJacobiInf`: the semi-infinite symmetric tridiagonal Jacobi matrix $J$ over a ring `R`,
  with diagonal $b_n = -n$ and off-diagonal $a_{n+1} = n + 1$.
* `pascalCubicJacobiInf`: the semi-infinite symmetric tridiagonal Jacobi matrix $\widetilde{J}$ over
  a ring `R`, with diagonal $\beta_n = -2n^3 - 3n^2 - 2n$ and off-diagonal $\alpha_{n+1} =
  (n + 1)^3$.
* `pascalJacobiPencilInf`: the semi-infinite pencil $N^2 J - \widetilde{J}$, together with its exact
  block-diagonal decoupling across $\{0, \dots, N - 1\}$ and $\{N, N + 1, \dots\}$
  (`pascalJacobiPencilInf_apply_eq_zero_of_lt_ge`, `pascalJacobiPencilInf_apply_eq_zero_of_ge_lt`,
  `submatrix_semiInfMul_pascalJacobiPencilInf_left`,
  `submatrix_semiInfMul_pascalJacobiPencilInf_right`).
* `pascalJacobi`: the finite $N \times N$ symmetric Jacobi matrix $J_N$ defined as the upper-left
  $N \times N$ submatrix of $N^2 J - \widetilde{J}$, with interior off-diagonal positivity
  (`pascalJacobi_succ_right_pos`, `pascalJacobi_succ_left_pos`), characteristic-zero nonvanishing
  (`pascalJacobi_succ_right_ne_zero`, `pascalJacobi_succ_left_ne_zero`), three-term row action
  (`mulVec_pascalJacobi_apply`), and trace formulas (`two_mul_trace_pascalJacobi`,
  `trace_pascalJacobi`).
* `eigenvector_pascalJacobi_zero_ne_zero`, `eq_smul_of_mem_eigenspace_pascalJacobi`,
  `finrank_eigenspace_pascalJacobi_le_one`, and `finrank_eigenspace_pascalJacobi_eq_one_iff`:
  nonvanishing initial entry of every eigenvector and one-dimensionality of every eigenspace of
  $J_N$ over any characteristic-zero field.
* `injective_eigenvalues_pascalJacobi`, `strictAnti_eigenvalues₀_pascalJacobi`,
  `pascalJacobiSortedEig`, `strictMono_pascalJacobiSortedEig`, `hasEigenvalue_pascalJacobi_iff`,
  `card_eigenvalues_pascalJacobi`, `squarefree_charpoly_pascalJacobi`, and
  `pascalJacobiSortedBasis`: simple real spectrum $\lambda_0 < \lambda_1 < \dots < \lambda_{N - 1}$,
  squarefree characteristic polynomial, and sorted orthonormal eigenbasis of $J_N$.
* `existsUnique_eigenvalue_of_commute_pascalJacobi`,
  `orthonormalEigenbasis_shared_of_commute_pascalJacobi`, and
  `sortedBasis_shared_of_commute_pascalJacobi`: every eigenvector and every orthonormal eigenbasis
  vector of $J_N$ is automatically an eigenvector with a unique eigenvalue for any matrix $B$
  commuting with $J_N$.
* `pascalJacobi_three_int_witness`, `pascalJacobiSortedEig_three_strictMono`, and
  `commute_pascalJacobi_symmPascal_three_witness`: concrete $N = 3$ entrywise, spectral, and joint
  Pascal–Jacobi eigenbasis-sharing witnesses.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (Main Theorem, lines 312–337) and Section 3.1 (`\label{T1}` lines 650–669, `\label{T2}`
  lines 726–747): definitions of $J$, $\widetilde{J}$, $N^2 J - \widetilde{J}$, $J_N$, and the
  block-diagonal truncation mechanism.
* Section 4 (lines 851–860) and Section 5 (`\label{num}`, lines 953–955): trace of $J_N$,
  simple spectrum $\lambda_0 < \lambda_1 < \dots < \lambda_{N - 1}$ of $J_N$, and automatic
  eigenvector/orthonormal-eigenbasis sharing for matrices commuting with $J_N$.
-/

namespace Papers.arxiv_2407_21680

open scoped Matrix
open Matrix (hasFiniteBandwidth_iff semiInfMul submatrix_semiInfMul_fin_left
  submatrix_semiInfMul_fin_right symmPascal symmPascal_apply)

@[expose] public section

/-! ### 1. Semi-infinite Jacobi matrices $J$ and $\widetilde{J}$ -/

section SemiInfJacobi
variable (R : Type*) [Ring R]

/-- The semi-infinite symmetric tridiagonal Jacobi matrix $J \in R^{\mathbb{N} \times \mathbb{N}}$
with diagonal entries $b_n = -n$ and off-diagonal entries $a_{n+1} = n + 1$. -/
def pascalJacobiInf : Matrix ℕ ℕ R :=
  Matrix.of fun j k : ℕ ↦
    if j = k then -(j : R)
    else if j + 1 = k then ((j + 1 : ℕ) : R)
    else if k + 1 = j then ((k + 1 : ℕ) : R)
    else 0

theorem pascalJacobiInf_def :
    pascalJacobiInf R =
      Matrix.of fun j k : ℕ ↦
        if j = k then -(j : R)
        else if j + 1 = k then ((j + 1 : ℕ) : R)
        else if k + 1 = j then ((k + 1 : ℕ) : R)
        else 0 := rfl

theorem pascalJacobiInf_apply (j k : ℕ) :
    pascalJacobiInf R j k =
      if j = k then -(j : R)
      else if j + 1 = k then ((j + 1 : ℕ) : R)
      else if k + 1 = j then ((k + 1 : ℕ) : R)
      else 0 := rfl

@[simp, grind =] theorem pascalJacobiInf_apply_diag (n : ℕ) :
    pascalJacobiInf R n n = -(n : R) := by
  simp [pascalJacobiInf_apply]

@[simp, grind =] theorem pascalJacobiInf_apply_succ_right (n : ℕ) :
    pascalJacobiInf R n (n + 1) = ((n + 1 : ℕ) : R) := by
  simp [pascalJacobiInf_apply]

@[simp, grind =] theorem pascalJacobiInf_apply_succ_left (n : ℕ) :
    pascalJacobiInf R (n + 1) n = ((n + 1 : ℕ) : R) := by
  simp [pascalJacobiInf_apply, show n + 1 + 1 ≠ n by omega]

theorem pascalJacobiInf_apply_of_ne {j k : ℕ} (h₁ : j ≠ k) (h₂ : j + 1 ≠ k) (h₃ : k + 1 ≠ j) :
    pascalJacobiInf R j k = 0 := by
  simp [pascalJacobiInf_apply, h₁, h₂, h₃]

theorem pascalJacobiInf_apply_of_dist_gt_one {j k : ℕ}
    (h : 1 < Int.natAbs ((k : ℤ) - (j : ℤ))) :
    pascalJacobiInf R j k = 0 :=
  pascalJacobiInf_apply_of_ne R (by omega) (by omega) (by omega)

@[simp] theorem transpose_pascalJacobiInf : (pascalJacobiInf R)ᵀ = pascalJacobiInf R := by
  ext j k
  rw [Matrix.transpose_apply]
  rcases eq_or_ne j k with rfl | h₁
  · rfl
  rcases eq_or_ne (j + 1) k with rfl | h₂
  · rw [pascalJacobiInf_apply_succ_left, pascalJacobiInf_apply_succ_right]
  rcases eq_or_ne (k + 1) j with rfl | h₃
  · rw [pascalJacobiInf_apply_succ_right, pascalJacobiInf_apply_succ_left]
  · rw [pascalJacobiInf_apply_of_ne R h₁.symm h₃ h₂, pascalJacobiInf_apply_of_ne R h₁ h₂ h₃]

/-- `pascalJacobiInf R` is symmetric over any ring `R`. -/
theorem isSymm_pascalJacobiInf : (pascalJacobiInf R).IsSymm :=
  transpose_pascalJacobiInf R

/-- `pascalJacobiInf R` has finite bandwidth (specifically bandwidth `1`). -/
theorem hasFiniteBandwidth_pascalJacobiInf : (pascalJacobiInf R).HasFiniteBandwidth :=
  hasFiniteBandwidth_iff.mpr ⟨1, fun _ _ h ↦ pascalJacobiInf_apply_of_dist_gt_one R h⟩

/-- `pascalJacobiInf R` is row-finite over any ring `R`. -/
theorem isRowFiniteMatrix_pascalJacobiInf : (pascalJacobiInf R).IsRowFiniteMatrix :=
  (hasFiniteBandwidth_pascalJacobiInf R).isRowFiniteMatrix

/-- `pascalJacobiInf R` is column-finite over any ring `R`. -/
theorem isColFiniteMatrix_pascalJacobiInf : (pascalJacobiInf R).IsColFiniteMatrix :=
  (hasFiniteBandwidth_pascalJacobiInf R).isColFiniteMatrix

/-- The semi-infinite symmetric cubic Jacobi matrix $\widetilde{J} \in R^{\mathbb{N} \times
\mathbb{N}}$ with diagonal entries $\beta_n = -2n^3 - 3n^2 - 2n$ and off-diagonal entries
$\alpha_{n+1} = (n + 1)^3$. -/
def pascalCubicJacobiInf : Matrix ℕ ℕ R :=
  Matrix.of fun j k : ℕ ↦
    if j = k then -2 * (j : R) ^ 3 - 3 * (j : R) ^ 2 - 2 * (j : R)
    else if j + 1 = k then ((j + 1 : ℕ) : R) ^ 3
    else if k + 1 = j then ((k + 1 : ℕ) : R) ^ 3
    else 0

theorem pascalCubicJacobiInf_def :
    pascalCubicJacobiInf R =
      Matrix.of fun j k : ℕ ↦
        if j = k then -2 * (j : R) ^ 3 - 3 * (j : R) ^ 2 - 2 * (j : R)
        else if j + 1 = k then ((j + 1 : ℕ) : R) ^ 3
        else if k + 1 = j then ((k + 1 : ℕ) : R) ^ 3
        else 0 := rfl

theorem pascalCubicJacobiInf_apply (j k : ℕ) :
    pascalCubicJacobiInf R j k =
      if j = k then -2 * (j : R) ^ 3 - 3 * (j : R) ^ 2 - 2 * (j : R)
      else if j + 1 = k then ((j + 1 : ℕ) : R) ^ 3
      else if k + 1 = j then ((k + 1 : ℕ) : R) ^ 3
      else 0 := rfl

@[simp, grind =] theorem pascalCubicJacobiInf_apply_diag (n : ℕ) :
    pascalCubicJacobiInf R n n = -2 * (n : R) ^ 3 - 3 * (n : R) ^ 2 - 2 * (n : R) := by
  simp [pascalCubicJacobiInf_apply]

@[simp, grind =] theorem pascalCubicJacobiInf_apply_succ_right (n : ℕ) :
    pascalCubicJacobiInf R n (n + 1) = ((n + 1 : ℕ) : R) ^ 3 := by
  simp [pascalCubicJacobiInf_apply]

@[simp, grind =] theorem pascalCubicJacobiInf_apply_succ_left (n : ℕ) :
    pascalCubicJacobiInf R (n + 1) n = ((n + 1 : ℕ) : R) ^ 3 := by
  simp [pascalCubicJacobiInf_apply, show n + 1 + 1 ≠ n by omega]

theorem pascalCubicJacobiInf_apply_of_ne {j k : ℕ} (h₁ : j ≠ k) (h₂ : j + 1 ≠ k)
    (h₃ : k + 1 ≠ j) :
    pascalCubicJacobiInf R j k = 0 := by
  simp [pascalCubicJacobiInf_apply, h₁, h₂, h₃]

theorem pascalCubicJacobiInf_apply_of_dist_gt_one {j k : ℕ}
    (h : 1 < Int.natAbs ((k : ℤ) - (j : ℤ))) :
    pascalCubicJacobiInf R j k = 0 :=
  pascalCubicJacobiInf_apply_of_ne R (by omega) (by omega) (by omega)

@[simp] theorem transpose_pascalCubicJacobiInf :
    (pascalCubicJacobiInf R)ᵀ = pascalCubicJacobiInf R := by
  ext j k
  rw [Matrix.transpose_apply]
  rcases eq_or_ne j k with rfl | h₁
  · rfl
  rcases eq_or_ne (j + 1) k with rfl | h₂
  · rw [pascalCubicJacobiInf_apply_succ_left, pascalCubicJacobiInf_apply_succ_right]
  rcases eq_or_ne (k + 1) j with rfl | h₃
  · rw [pascalCubicJacobiInf_apply_succ_right, pascalCubicJacobiInf_apply_succ_left]
  · rw [pascalCubicJacobiInf_apply_of_ne R h₁.symm h₃ h₂,
      pascalCubicJacobiInf_apply_of_ne R h₁ h₂ h₃]

/-- `pascalCubicJacobiInf R` is symmetric over any ring `R`. -/
theorem isSymm_pascalCubicJacobiInf : (pascalCubicJacobiInf R).IsSymm :=
  transpose_pascalCubicJacobiInf R

/-- `pascalCubicJacobiInf R` has finite bandwidth (specifically bandwidth `1`). -/
theorem hasFiniteBandwidth_pascalCubicJacobiInf : (pascalCubicJacobiInf R).HasFiniteBandwidth :=
  hasFiniteBandwidth_iff.mpr ⟨1, fun _ _ h ↦ pascalCubicJacobiInf_apply_of_dist_gt_one R h⟩

/-- `pascalCubicJacobiInf R` is row-finite over any ring `R`. -/
theorem isRowFiniteMatrix_pascalCubicJacobiInf : (pascalCubicJacobiInf R).IsRowFiniteMatrix :=
  (hasFiniteBandwidth_pascalCubicJacobiInf R).isRowFiniteMatrix

/-- `pascalCubicJacobiInf R` is column-finite over any ring `R`. -/
theorem isColFiniteMatrix_pascalCubicJacobiInf : (pascalCubicJacobiInf R).IsColFiniteMatrix :=
  (hasFiniteBandwidth_pascalCubicJacobiInf R).isColFiniteMatrix

end SemiInfJacobi

/-! ### 2. Semi-infinite pencil $N^2 J - \widetilde{J}$, block decoupling, and finite $J_N$ -/

section PencilAndFiniteJacobi
variable (N : ℕ) (R : Type*) [CommRing R]

/-- The semi-infinite tridiagonal pencil $N^2 J - \widetilde{J}$ over a commutative ring `R`, which
decouples into an upper-left $N \times N$ block $J_N$ and a complementary $\{N, N + 1, \dots\}$
block because its $(N - 1, N)$ and $(N, N - 1)$ entries vanish. -/
def pascalJacobiPencilInf : Matrix ℕ ℕ R :=
  (N : R) ^ 2 • pascalJacobiInf R - pascalCubicJacobiInf R

theorem pascalJacobiPencilInf_def :
    pascalJacobiPencilInf N R = (N : R) ^ 2 • pascalJacobiInf R - pascalCubicJacobiInf R := rfl

theorem pascalJacobiPencilInf_apply (j k : ℕ) :
    pascalJacobiPencilInf N R j k =
      (N : R) ^ 2 * pascalJacobiInf R j k - pascalCubicJacobiInf R j k := rfl

@[simp, grind =] theorem pascalJacobiPencilInf_apply_diag (n : ℕ) :
    pascalJacobiPencilInf N R n n =
      2 * (n : R) ^ 3 + 3 * (n : R) ^ 2 + 2 * (n : R) - (N : R) ^ 2 * (n : R) := by
  rw [pascalJacobiPencilInf_apply, pascalJacobiInf_apply_diag, pascalCubicJacobiInf_apply_diag]
  ring

@[simp, grind =] theorem pascalJacobiPencilInf_apply_succ_right (n : ℕ) :
    pascalJacobiPencilInf N R n (n + 1) =
      ((n + 1 : ℕ) : R) * ((N : R) ^ 2 - ((n + 1 : ℕ) : R) ^ 2) := by
  rw [pascalJacobiPencilInf_apply, pascalJacobiInf_apply_succ_right,
    pascalCubicJacobiInf_apply_succ_right]
  ring

@[simp, grind =] theorem pascalJacobiPencilInf_apply_succ_left (n : ℕ) :
    pascalJacobiPencilInf N R (n + 1) n =
      ((n + 1 : ℕ) : R) * ((N : R) ^ 2 - ((n + 1 : ℕ) : R) ^ 2) := by
  rw [pascalJacobiPencilInf_apply, pascalJacobiInf_apply_succ_left,
    pascalCubicJacobiInf_apply_succ_left]
  ring

theorem pascalJacobiPencilInf_apply_of_ne {j k : ℕ} (h₁ : j ≠ k) (h₂ : j + 1 ≠ k)
    (h₃ : k + 1 ≠ j) :
    pascalJacobiPencilInf N R j k = 0 := by
  rw [pascalJacobiPencilInf_apply, pascalJacobiInf_apply_of_ne R h₁ h₂ h₃,
    pascalCubicJacobiInf_apply_of_ne R h₁ h₂ h₃, mul_zero, sub_zero]

theorem pascalJacobiPencilInf_apply_of_dist_gt_one {j k : ℕ}
    (h : 1 < Int.natAbs ((k : ℤ) - (j : ℤ))) :
    pascalJacobiPencilInf N R j k = 0 :=
  pascalJacobiPencilInf_apply_of_ne N R (by omega) (by omega) (by omega)

@[simp] theorem transpose_pascalJacobiPencilInf :
    (pascalJacobiPencilInf N R)ᵀ = pascalJacobiPencilInf N R := by
  rw [pascalJacobiPencilInf_def, Matrix.transpose_sub, Matrix.transpose_smul,
    transpose_pascalJacobiInf, transpose_pascalCubicJacobiInf]

/-- `pascalJacobiPencilInf N R` is symmetric over any commutative ring `R`. -/
theorem isSymm_pascalJacobiPencilInf : (pascalJacobiPencilInf N R).IsSymm :=
  transpose_pascalJacobiPencilInf N R

/-- `pascalJacobiPencilInf N R` has finite bandwidth (specifically bandwidth `1`). -/
theorem hasFiniteBandwidth_pascalJacobiPencilInf :
    (pascalJacobiPencilInf N R).HasFiniteBandwidth :=
  hasFiniteBandwidth_iff.mpr ⟨1, fun _ _ h ↦ pascalJacobiPencilInf_apply_of_dist_gt_one N R h⟩

/-- `pascalJacobiPencilInf N R` is row-finite over any commutative ring `R`. -/
theorem isRowFiniteMatrix_pascalJacobiPencilInf :
    (pascalJacobiPencilInf N R).IsRowFiniteMatrix :=
  (hasFiniteBandwidth_pascalJacobiPencilInf N R).isRowFiniteMatrix

/-- `pascalJacobiPencilInf N R` is column-finite over any commutative ring `R`. -/
theorem isColFiniteMatrix_pascalJacobiPencilInf :
    (pascalJacobiPencilInf N R).IsColFiniteMatrix :=
  (hasFiniteBandwidth_pascalJacobiPencilInf N R).isColFiniteMatrix

/-- Upper-right block-decoupling of the pencil $N^2 J - \widetilde{J}$: every entry `(i, j)` with
`i < N` and `N ≤ j` vanishes, because at `(N - 1, N)` the entry is $N^2 \cdot N - N^3 = 0$. -/
theorem pascalJacobiPencilInf_apply_eq_zero_of_lt_ge {i j : ℕ} (hi : i < N) (hj : N ≤ j) :
    pascalJacobiPencilInf N R i j = 0 := by
  rcases eq_or_ne (i + 1) j with rfl | hne
  · have hN : i + 1 = N := by omega
    rw [pascalJacobiPencilInf_apply_succ_right, hN, sub_self, mul_zero]
  · exact pascalJacobiPencilInf_apply_of_ne N R (by omega) hne (by omega)

/-- Lower-left block-decoupling of the pencil $N^2 J - \widetilde{J}$: every entry `(i, j)` with
`N ≤ i` and `j < N` vanishes. -/
theorem pascalJacobiPencilInf_apply_eq_zero_of_ge_lt {i j : ℕ} (hi : N ≤ i) (hj : j < N) :
    pascalJacobiPencilInf N R i j = 0 := by
  rw [← transpose_pascalJacobiPencilInf, Matrix.transpose_apply]
  exact pascalJacobiPencilInf_apply_eq_zero_of_lt_ge N R hj hi

/-- The finite $N \times N$ symmetric tridiagonal Jacobi matrix $J_N$, defined as the upper-left
$N \times N$ principal submatrix of $N^2 J - \widetilde{J}$. -/
def pascalJacobi : Matrix (Fin N) (Fin N) R :=
  (pascalJacobiPencilInf N R).submatrix Fin.val Fin.val

theorem pascalJacobi_def :
    pascalJacobi N R = (pascalJacobiPencilInf N R).submatrix Fin.val Fin.val := rfl

@[simp] theorem submatrix_pascalJacobiPencilInf_fin :
    (pascalJacobiPencilInf N R).submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      pascalJacobi N R := rfl

theorem pascalJacobi_apply (j k : Fin N) :
    pascalJacobi N R j k = pascalJacobiPencilInf N R j k := rfl

/-- Left principal `Fin N` truncation of `semiInfMul (pascalJacobiPencilInf N R) B` factors cleanly
through multiplication by `pascalJacobi N R`. -/
theorem submatrix_semiInfMul_pascalJacobiPencilInf_left (B : Matrix ℕ ℕ R) :
    (semiInfMul (pascalJacobiPencilInf N R) B).submatrix
        (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      pascalJacobi N R * B.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) :=
  submatrix_semiInfMul_fin_left fun _ hi _ hj ↦
    pascalJacobiPencilInf_apply_eq_zero_of_lt_ge N R hi hj

/-- Right principal `Fin N` truncation of `semiInfMul A (pascalJacobiPencilInf N R)` factors cleanly
through multiplication by `pascalJacobi N R`. -/
theorem submatrix_semiInfMul_pascalJacobiPencilInf_right (A : Matrix ℕ ℕ R) :
    (semiInfMul A (pascalJacobiPencilInf N R)).submatrix
        (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) =
      A.submatrix (Fin.val : Fin N → ℕ) (Fin.val : Fin N → ℕ) * pascalJacobi N R :=
  submatrix_semiInfMul_fin_right fun _ hi _ hj ↦
    pascalJacobiPencilInf_apply_eq_zero_of_ge_lt N R hi hj

@[simp, grind =] theorem pascalJacobi_apply_diag (i : Fin N) :
    pascalJacobi N R i i =
      2 * ((i : ℕ) : R) ^ 3 + 3 * ((i : ℕ) : R) ^ 2 + 2 * ((i : ℕ) : R) -
        (N : R) ^ 2 * ((i : ℕ) : R) :=
  pascalJacobiPencilInf_apply_diag N R i

@[simp, grind =] theorem pascalJacobi_apply_succ_right {k : ℕ} (hk : k < N) (hk' : k + 1 < N) :
    pascalJacobi N R ⟨k, hk⟩ ⟨k + 1, hk'⟩ =
      ((k + 1 : ℕ) : R) * ((N : R) ^ 2 - ((k + 1 : ℕ) : R) ^ 2) :=
  pascalJacobiPencilInf_apply_succ_right N R k

@[simp, grind =] theorem pascalJacobi_apply_succ_left {k : ℕ} (hk : k + 1 < N) (hk' : k < N) :
    pascalJacobi N R ⟨k + 1, hk⟩ ⟨k, hk'⟩ =
      ((k + 1 : ℕ) : R) * ((N : R) ^ 2 - ((k + 1 : ℕ) : R) ^ 2) :=
  pascalJacobiPencilInf_apply_succ_left N R k

theorem pascalJacobi_apply_of_ne {j k : Fin N} (h₁ : (j : ℕ) ≠ (k : ℕ))
    (h₂ : (j : ℕ) + 1 ≠ (k : ℕ)) (h₃ : (k : ℕ) + 1 ≠ (j : ℕ)) :
    pascalJacobi N R j k = 0 :=
  pascalJacobiPencilInf_apply_of_ne N R h₁ h₂ h₃

theorem pascalJacobi_apply_of_dist_gt_one {j k : Fin N}
    (h : 1 < Int.natAbs (((k : ℕ) : ℤ) - ((j : ℕ) : ℤ))) :
    pascalJacobi N R j k = 0 :=
  pascalJacobiPencilInf_apply_of_dist_gt_one N R h

/-- Ring-homomorphism functoriality of `pascalJacobi`. -/
theorem map_pascalJacobi {S : Type*} [CommRing S] (f : R →+* S) :
    (pascalJacobi N R).map f = pascalJacobi N S := by
  ext j k
  rw [Matrix.map_apply, pascalJacobi_apply, pascalJacobi_apply]
  rcases eq_or_ne (j : ℕ) (k : ℕ) with h₁ | h₁
  · rw [h₁]; simp [map_ofNat]
  rcases eq_or_ne ((j : ℕ) + 1) (k : ℕ) with h₂ | h₂
  · rw [← h₂]; simp
  rcases eq_or_ne ((k : ℕ) + 1) (j : ℕ) with h₃ | h₃
  · rw [← h₃]; simp
  · rw [pascalJacobiPencilInf_apply_of_ne N R h₁ h₂ h₃,
      pascalJacobiPencilInf_apply_of_ne N S h₁ h₂ h₃, map_zero]

@[simp] theorem transpose_pascalJacobi : (pascalJacobi N R)ᵀ = pascalJacobi N R := by
  ext j k
  rw [Matrix.transpose_apply, pascalJacobi_apply, pascalJacobi_apply,
    ← Matrix.transpose_apply (pascalJacobiPencilInf N R), transpose_pascalJacobiPencilInf]

/-- `pascalJacobi N R` is symmetric over any commutative ring `R`. -/
theorem isSymm_pascalJacobi : (pascalJacobi N R).IsSymm :=
  transpose_pascalJacobi N R

/-- Three-term tridiagonal row formula for `(pascalJacobi N R *ᵥ v) i`, guarded at both boundary
rows `i = 0` and `i = N - 1`. -/
theorem mulVec_pascalJacobi_apply (v : Fin N → R) (i : Fin N) :
    (pascalJacobi N R *ᵥ v) i =
      (if hprev : 0 < (i : ℕ) then
        pascalJacobi N R i ⟨(i : ℕ) - 1, by omega⟩ * v ⟨(i : ℕ) - 1, by omega⟩
      else 0) +
      pascalJacobi N R i i * v i +
      (if hnext : (i : ℕ) + 1 < N then
        pascalJacobi N R i ⟨(i : ℕ) + 1, hnext⟩ * v ⟨(i : ℕ) + 1, hnext⟩
      else 0) := by
  rw [Matrix.mulVec, dotProduct]
  let sPrev : Finset (Fin N) :=
    if hprev : 0 < (i : ℕ) then {⟨(i : ℕ) - 1, by omega⟩} else ∅
  let sDiag : Finset (Fin N) := {i}
  let sNext : Finset (Fin N) :=
    if hnext : (i : ℕ) + 1 < N then {⟨(i : ℕ) + 1, hnext⟩} else ∅
  have hd₁ : Disjoint sPrev sDiag := by
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_singleton] at hj₂; subst hj₂
    by_cases hprev : 0 < (j : ℕ)
    · simp only [sPrev, hprev, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff] at hj₁; omega
    · simp [sPrev, hprev] at hj₁
  have hd₂ : Disjoint (sPrev ∪ sDiag) sNext := by
    rw [Finset.disjoint_right]
    intro j hjNext hjLeft
    by_cases hnext : (i : ℕ) + 1 < N
    · simp only [sNext, hnext, ↓reduceDIte, Finset.mem_singleton] at hjNext; subst hjNext
      rcases Finset.mem_union.mp hjLeft with hjPrev | hjDiag
      · by_cases hprev : 0 < (i : ℕ)
        · simp only [sPrev, hprev, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff] at hjPrev; omega
        · simp [sPrev, hprev] at hjPrev
      · simp only [sDiag, Finset.mem_singleton, Fin.ext_iff] at hjDiag; omega
    · simp [sNext, hnext] at hjNext
  have hsub :
      (∑ j : Fin N, pascalJacobi N R i j * v j) =
        ∑ j ∈ (sPrev ∪ sDiag) ∪ sNext, pascalJacobi N R i j * v j := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hj₁ : (i : ℕ) ≠ (j : ℕ) := fun hEq ↦ hj <| Finset.mem_union_left _ <|
      Finset.mem_union_right _ <| Finset.mem_singleton.mpr (Fin.ext hEq.symm)
    have hj₂ : (i : ℕ) + 1 ≠ (j : ℕ) := fun hEq ↦ hj <| Finset.mem_union_right _ <| by
      have hnext : (i : ℕ) + 1 < N := hEq ▸ j.isLt
      simp only [sNext, hnext, ↓reduceDIte, Finset.mem_singleton]
      exact Fin.ext hEq.symm
    have hj₃ : (j : ℕ) + 1 ≠ (i : ℕ) := fun hEq ↦ hj <| Finset.mem_union_left _ <|
      Finset.mem_union_left _ <| by
        have hprev : 0 < (i : ℕ) := by omega
        simp only [sPrev, hprev, ↓reduceDIte, Finset.mem_singleton, Fin.ext_iff]
        omega
    rw [pascalJacobi_apply_of_ne N R hj₁ hj₂ hj₃, zero_mul]
  rw [hsub, Finset.sum_union hd₂, Finset.sum_union hd₁]
  congr 2
  · by_cases hprev : 0 < (i : ℕ) <;> simp [sPrev, hprev]
  · simp [sDiag]
  · by_cases hnext : (i : ℕ) + 1 < N <;> simp [sNext, hnext]

private lemma sum_range_cubic_quartic_aux (m : ℕ) :
    (∑ n ∈ Finset.range m, (4 * (n : R) ^ 3 + 6 * (n : R) ^ 2 + 4 * (n : R))) =
      (m : R) ^ 4 - (m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_two_mul_aux (m : ℕ) :
    (∑ n ∈ Finset.range m, 2 * (n : R)) = (m : R) ^ 2 - (m : R) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Over any commutative ring `R`, twice the trace of `pascalJacobi N R` equals $N (N^2 - 1)$. -/
theorem two_mul_trace_pascalJacobi :
    2 * Matrix.trace (pascalJacobi N R) = (N : R) * ((N : R) ^ 2 - 1) := by
  rw [Matrix.trace, Finset.mul_sum]
  simp only [Matrix.diag_apply, pascalJacobi_apply_diag]
  rw [Fin.sum_univ_eq_sum_range
    (fun n ↦ 2 * (2 * (n : R) ^ 3 + 3 * (n : R) ^ 2 + 2 * (n : R) - (N : R) ^ 2 * (n : R)))]
  have hsplit :
      (∑ n ∈ Finset.range N,
          2 * (2 * (n : R) ^ 3 + 3 * (n : R) ^ 2 + 2 * (n : R) - (N : R) ^ 2 * (n : R))) =
        (∑ n ∈ Finset.range N, (4 * (n : R) ^ 3 + 6 * (n : R) ^ 2 + 4 * (n : R))) -
          (N : R) ^ 2 * ∑ n ∈ Finset.range N, 2 * (n : R) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sum_range_cubic_quartic_aux, sum_range_two_mul_aux]
  ring

end PencilAndFiniteJacobi

/-- Over `ℝ`, the finite Jacobi matrix `pascalJacobi N ℝ` is Hermitian. -/
theorem isHermitian_pascalJacobi (N : ℕ) : (pascalJacobi N ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_pascalJacobi N ℝ

/-- Every interior superdiagonal entry `(k, k + 1)` (`k + 1 < N`) of `pascalJacobi N ℝ` is strictly
positive. -/
theorem pascalJacobi_succ_right_pos {N k : ℕ} (hk : k < N) (hk' : k + 1 < N) :
    0 < pascalJacobi N ℝ ⟨k, hk⟩ ⟨k + 1, hk'⟩ := by
  rw [pascalJacobi_apply_succ_right]
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hklt : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hk'
  exact mul_pos hkpos (sub_pos.mpr (pow_lt_pow_left₀ hklt hkpos.le (by decide)))

/-- Every interior subdiagonal entry `(k + 1, k)` (`k + 1 < N`) of `pascalJacobi N ℝ` is strictly
positive. -/
theorem pascalJacobi_succ_left_pos {N k : ℕ} (hk : k + 1 < N) (hk' : k < N) :
    0 < pascalJacobi N ℝ ⟨k + 1, hk⟩ ⟨k, hk'⟩ := by
  rw [pascalJacobi_apply_succ_left]
  have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hklt : ((k + 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hk
  exact mul_pos hkpos (sub_pos.mpr (pow_lt_pow_left₀ hklt hkpos.le (by decide)))

/-- Over any characteristic-zero integral domain `R` (in particular any characteristic-zero field
`K`), every interior superdiagonal entry `(k, k + 1)` (`k + 1 < N`) of `pascalJacobi N R` is
nonzero. -/
theorem pascalJacobi_succ_right_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {N k : ℕ} (hk : k < N) (hk' : k + 1 < N) :
    pascalJacobi N R ⟨k, hk⟩ ⟨k + 1, hk'⟩ ≠ 0 := by
  rw [pascalJacobi_apply_succ_right]
  have hfac :
      (N : R) ^ 2 - ((k + 1 : ℕ) : R) ^ 2 =
        ((N : R) - ((k + 1 : ℕ) : R)) * (((N + (k + 1) : ℕ) : R)) := by
    push_cast
    ring
  rw [hfac]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (mul_ne_zero ?_ ?_)
  · exact sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
  · exact Nat.cast_ne_zero.mpr (by omega)

/-- Over any characteristic-zero integral domain `R` (in particular any characteristic-zero field
`K`), every interior subdiagonal entry `(k + 1, k)` (`k + 1 < N`) of `pascalJacobi N R` is
nonzero. -/
theorem pascalJacobi_succ_left_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {N k : ℕ} (hk : k + 1 < N) (hk' : k < N) :
    pascalJacobi N R ⟨k + 1, hk⟩ ⟨k, hk'⟩ ≠ 0 := by
  rw [pascalJacobi_apply_succ_left, ← pascalJacobi_apply_succ_right N R hk' hk]
  exact pascalJacobi_succ_right_ne_zero hk' hk

/-- Over any characteristic-zero field `K`, the trace of `pascalJacobi N K` equals
$N (N^2 - 1) / 2$. -/
@[simp] theorem trace_pascalJacobi (N : ℕ) (K : Type*) [Field K] [CharZero K] :
    Matrix.trace (pascalJacobi N K) = (N : K) * ((N : K) ^ 2 - 1) / 2 := by
  rw [eq_div_iff (two_ne_zero : (2 : K) ≠ 0), mul_comm]
  exact two_mul_trace_pascalJacobi N K

/-! ### 3. One-dimensional eigenspaces and eigenvector sharing over `[Field K] [CharZero K]` -/

section FieldCharZero
variable {K : Type*} [Field K] [CharZero K]

/-- Any vector in the `μ`-eigenspace of `pascalJacobi N K` whose `0`-th coordinate vanishes must be
identically zero, by strong induction along the nonzero superdiagonal of `pascalJacobi N K`. -/
theorem eq_zero_of_mem_eigenspace_pascalJacobi_of_zero_eq {N : ℕ} (hN : 0 < N) {μ : K}
    {v : Fin N → K}
    (hv : v ∈ Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ)
    (hv0 : v ⟨0, hN⟩ = 0) :
    v = 0 := by
  have heig : pascalJacobi N K *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  suffices hall : ∀ k (hk : k < N), v ⟨k, hk⟩ = 0 by
    ext ⟨k, hk⟩
    exact hall k hk
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | m
    · exact hv0
    · have hm : m < N := by omega
      have hvm : v ⟨m, hm⟩ = 0 := ih m (Nat.lt_succ_self m) hm
      have hrow := congr_fun heig ⟨m, hm⟩
      rw [mulVec_pascalJacobi_apply, Pi.smul_apply, smul_eq_mul, hvm, mul_zero, add_zero] at hrow
      have hprev0 :
          (if hprev : 0 < (⟨m, hm⟩ : Fin N).val then
            pascalJacobi N K ⟨m, hm⟩ ⟨m - 1, by omega⟩ * v ⟨m - 1, by omega⟩
          else 0) = 0 := by
        split_ifs with hprev
        · rw [ih (m - 1) (by omega) (by omega), mul_zero]
        · rfl
      simp only [hprev0, zero_add, hk, ↓reduceDIte, mul_zero] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (pascalJacobi_succ_right_ne_zero hm hk)

/-- Every eigenvector `v` of `pascalJacobi N K` (for `0 < N`) has a nonzero initial entry
`v ⟨0, hN⟩ ≠ 0`. -/
theorem eigenvector_pascalJacobi_zero_ne_zero {N : ℕ} (hN : 0 < N) {μ : K} {v : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K)) μ v) :
    v ⟨0, hN⟩ ≠ 0 := fun hv0 ↦
  hv.2 (eq_zero_of_mem_eigenspace_pascalJacobi_of_zero_eq hN hv.1 hv0)

/-- If `v` is a `μ`-eigenvector of `pascalJacobi N K` and `w` belongs to the `μ`-eigenspace, then
`w` is the explicit scalar multiple `(w ⟨0, hN⟩ / v ⟨0, hN⟩) • v` determined by its `0`-th
coordinate. -/
theorem eq_smul_of_mem_eigenspace_pascalJacobi {N : ℕ} (hN : 0 < N) {μ : K} {v w : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K)) μ v)
    (hw : w ∈ Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ) :
    w = (w ⟨0, hN⟩ / v ⟨0, hN⟩) • v := by
  let c : K := w ⟨0, hN⟩ / v ⟨0, hN⟩
  have hmem : w - c • v ∈ Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ :=
    Submodule.sub_mem _ hw (Submodule.smul_mem _ c hv.1)
  have hv0 : v ⟨0, hN⟩ ≠ 0 := eigenvector_pascalJacobi_zero_ne_zero hN hv
  have hzero0 : (w - c • v) ⟨0, hN⟩ = 0 := by
    simp [c, div_mul_cancel₀ _ hv0]
  exact sub_eq_zero.mp (eq_zero_of_mem_eigenspace_pascalJacobi_of_zero_eq hN hmem hzero0)

/-- Dimension-free form of `eq_smul_of_mem_eigenspace_pascalJacobi`: every vector `w` in the
`μ`-eigenspace of `pascalJacobi N K` is a scalar multiple of any `μ`-eigenvector `v`. -/
theorem exists_smul_of_mem_eigenspace_pascalJacobi {N : ℕ} {μ : K} {v w : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K)) μ v)
    (hw : w ∈ Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ) :
    ∃ c : K, w = c • v := by
  have hne : Nonempty (Fin N) := (Module.End.hasEigenvalue_of_hasEigenvector hv).nonempty
  obtain ⟨i₀⟩ := hne
  exact ⟨w ⟨0, i₀.pos⟩ / v ⟨0, i₀.pos⟩, eq_smul_of_mem_eigenspace_pascalJacobi i₀.pos hv hw⟩

/-- Every eigenspace of `pascalJacobi N K` is at most one-dimensional over `K`. -/
theorem finrank_eigenspace_pascalJacobi_le_one (N : ℕ) (μ : K) :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ) ≤ 1 := by
  by_cases hμ : Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N K)) μ
  · obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hle : Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ ≤ K ∙ v := by
      intro w hw
      obtain ⟨c, rfl⟩ := exists_smul_of_mem_eigenspace_pascalJacobi hv hw
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hv.2)
  · rw [Module.End.hasEigenvalue_iff, not_not] at hμ
    rw [hμ, finrank_bot]
    exact Nat.zero_le 1

/-- An eigenspace of `pascalJacobi N K` has dimension `1` if and only if `μ` is an eigenvalue. -/
theorem finrank_eigenspace_pascalJacobi_eq_one_iff {N : ℕ} {μ : K} :
    Module.finrank K (Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ) = 1 ↔
      Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N K)) μ := by
  refine ⟨fun h ↦ ?_, fun hμ ↦ ?_⟩
  · rw [Module.End.hasEigenvalue_iff]
    rintro hbot
    rw [hbot, finrank_bot] at h
    exact zero_ne_one h
  · exact le_antisymm (finrank_eigenspace_pascalJacobi_le_one N μ)
      (Module.End.pos_finrank_genEigenspace_of_hasEigenvalue hμ Nat.one_pos)

/-- If `B` commutes with `pascalJacobi N K`, then every eigenvector `v` of `pascalJacobi N K` is
automatically an eigenvector of `B` for a unique eigenvalue `ν : K`. -/
theorem existsUnique_eigenvalue_of_commute_pascalJacobi {N : ℕ} {B : Matrix (Fin N) (Fin N) K}
    (hcomm : Commute (pascalJacobi N K) B) {μ : K} {v : Fin N → K}
    (hv : Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N K)) μ v) :
    ∃! ν : K, Module.End.HasEigenvector (Matrix.toLin' B) ν v := by
  have hBv : B *ᵥ v ∈ Module.End.eigenspace (Matrix.toLin' (pascalJacobi N K)) μ := by
    rw [Module.End.mem_eigenspace_iff]
    change pascalJacobi N K *ᵥ (B *ᵥ v) = μ • (B *ᵥ v)
    have hvEq : pascalJacobi N K *ᵥ v = μ • v := hv.apply_eq_smul
    rw [Matrix.mulVec_mulVec, hcomm.eq, ← Matrix.mulVec_mulVec, hvEq, Matrix.mulVec_smul]
  obtain ⟨ν, hν⟩ := exists_smul_of_mem_eigenspace_pascalJacobi hv hBv
  refine ⟨ν, ⟨Module.End.mem_eigenspace_iff.mpr hν, hv.2⟩, fun ν' hν' ↦ ?_⟩
  have heq : B *ᵥ v = ν' • v := hν'.apply_eq_smul
  exact smul_left_injective K hv.2 (heq.symm.trans hν)

end FieldCharZero

/-! ### 4. Simple real spectrum, sorted eigenvalues, and orthonormal eigenbasis sharing -/

/-- Every vector of the canonical Hermitian orthonormal eigenbasis of `pascalJacobi N ℝ` is an
eigenvector of `Matrix.toLin' (pascalJacobi N ℝ)`. -/
theorem hasEigenvector_pascalJacobi_eigenvectorBasis (N : ℕ) (i : Fin N) :
    Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N ℝ))
      ((isHermitian_pascalJacobi N).eigenvalues i)
      (WithLp.ofLp ((isHermitian_pascalJacobi N).eigenvectorBasis i)) :=
  ⟨Module.End.mem_eigenspace_iff.mpr ((isHermitian_pascalJacobi N).mulVec_eigenvectorBasis i),
    (WithLp.ofLp_eq_zero 2).ne.mpr
      ((isHermitian_pascalJacobi N).eigenvectorBasis.orthonormal.ne_zero i)⟩

/-- All `N` eigenvalues in `(isHermitian_pascalJacobi N).eigenvalues` are pairwise distinct. -/
theorem injective_eigenvalues_pascalJacobi (N : ℕ) :
    Function.Injective (isHermitian_pascalJacobi N).eigenvalues := by
  intro i j hij
  by_contra hne
  let hH := isHermitian_pascalJacobi N
  have hv_i := hasEigenvector_pascalJacobi_eigenvectorBasis N i
  have hw_j :
      WithLp.ofLp (hH.eigenvectorBasis j) ∈
        Module.End.eigenspace (Matrix.toLin' (pascalJacobi N ℝ)) (hH.eigenvalues i) := by
    rw [hij]
    exact (hasEigenvector_pascalJacobi_eigenvectorBasis N j).1
  obtain ⟨c, hc⟩ := exists_smul_of_mem_eigenspace_pascalJacobi hv_i hw_j
  have hvec : hH.eigenvectorBasis j = c • hH.eigenvectorBasis i :=
    (WithLp.ofLp_injective 2) hc
  have h1 : inner ℝ (hH.eigenvectorBasis j) (hH.eigenvectorBasis j) = 1 := by
    rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 j, one_pow]
  have h0 : inner ℝ (hH.eigenvectorBasis j) (c • hH.eigenvectorBasis i) = 0 := by
    rw [real_inner_smul_right, hH.eigenvectorBasis.orthonormal.2 (Ne.symm hne), mul_zero]
  rw [← hvec] at h0
  exact zero_ne_one (h0.symm.trans h1)

/-- All `N` sorted-descending eigenvalues in `(isHermitian_pascalJacobi N).eigenvalues₀` are
pairwise distinct. -/
theorem injective_eigenvalues₀_pascalJacobi (N : ℕ) :
    Function.Injective (isHermitian_pascalJacobi N).eigenvalues₀ := by
  intro a b hab
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  have heq :
      (isHermitian_pascalJacobi N).eigenvalues (e a) =
        (isHermitian_pascalJacobi N).eigenvalues (e b) := by
    simpa [e, Matrix.IsHermitian.eigenvalues] using hab
  exact e.injective (injective_eigenvalues_pascalJacobi N heq)

/-- The canonical descending eigenvalue sequence `(isHermitian_pascalJacobi N).eigenvalues₀` of
`pascalJacobi N ℝ` is strictly decreasing. -/
theorem strictAnti_eigenvalues₀_pascalJacobi (N : ℕ) :
    StrictAnti (isHermitian_pascalJacobi N).eigenvalues₀ :=
  (isHermitian_pascalJacobi N).eigenvalues₀_antitone.strictAnti_of_injective
    (injective_eigenvalues₀_pascalJacobi N)

/-- The strictly increasing eigenvalue sequence $\lambda_0 < \lambda_1 < \dots < \lambda_{N - 1}$
of the finite Jacobi matrix `pascalJacobi N ℝ`. -/
noncomputable def pascalJacobiSortedEig (N : ℕ) (i : Fin N) : ℝ :=
  (isHermitian_pascalJacobi N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i.rev)

theorem pascalJacobiSortedEig_def (N : ℕ) (i : Fin N) :
    pascalJacobiSortedEig N i =
      (isHermitian_pascalJacobi N).eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm i.rev) := rfl

/-- The sorted eigenvalue sequence `pascalJacobiSortedEig N` is strictly increasing:
`i < j → pascalJacobiSortedEig N i < pascalJacobiSortedEig N j`. -/
theorem strictMono_pascalJacobiSortedEig (N : ℕ) : StrictMono (pascalJacobiSortedEig N) := by
  intro i j hij
  exact strictAnti_eigenvalues₀_pascalJacobi N
    (by simpa only [Fin.cast_lt_cast] using Fin.rev_lt_rev.mpr hij)

/-- `pascalJacobiSortedEig N` is injective. -/
theorem injective_pascalJacobiSortedEig (N : ℕ) :
    Function.Injective (pascalJacobiSortedEig N) :=
  (strictMono_pascalJacobiSortedEig N).injective

/-- Equivalence reindexing `(isHermitian_pascalJacobi N).eigenvectorBasis` into strictly increasing
eigenvalue order `pascalJacobiSortedEig N`. -/
noncomputable def pascalJacobiSortedIndexEquiv (N : ℕ) : Fin N ≃ Fin N :=
  Fin.revPerm.trans
    ((Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))

theorem pascalJacobiSortedIndexEquiv_def (N : ℕ) :
    pascalJacobiSortedIndexEquiv N =
      Fin.revPerm.trans
        ((Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv.trans
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))) := rfl

private lemma eigenvalues_sortedEigIndexEquiv (N : ℕ) (i : Fin N) :
    (isHermitian_pascalJacobi N).eigenvalues (pascalJacobiSortedIndexEquiv N i) =
      pascalJacobiSortedEig N i := by
  simp [pascalJacobiSortedIndexEquiv_def, pascalJacobiSortedEig_def, Matrix.IsHermitian.eigenvalues]

private lemma range_pascalJacobiSortedEig (N : ℕ) :
    Set.range (pascalJacobiSortedEig N) =
      Set.range (isHermitian_pascalJacobi N).eigenvalues := by
  ext μ
  simp only [Set.mem_range, ← eigenvalues_sortedEigIndexEquiv]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨pascalJacobiSortedIndexEquiv N i, hi⟩,
    fun ⟨j, hj⟩ ↦ ⟨(pascalJacobiSortedIndexEquiv N).symm j, ?_⟩⟩
  simpa using hj

/-- A real number `μ` lies in `spectrum ℝ (pascalJacobi N ℝ)` if and only if it is one of the
sorted eigenvalues `pascalJacobiSortedEig N i`. -/
theorem mem_spectrum_pascalJacobi_iff {N : ℕ} {μ : ℝ} :
    μ ∈ spectrum ℝ (pascalJacobi N ℝ) ↔ ∃ i : Fin N, pascalJacobiSortedEig N i = μ := by
  rw [(isHermitian_pascalJacobi N).spectrum_real_eq_range_eigenvalues,
    ← range_pascalJacobiSortedEig, Set.mem_range]

/-- A real number `μ` is an eigenvalue of `Matrix.toLin' (pascalJacobi N ℝ)` if and only if
`μ = pascalJacobiSortedEig N i` for some `i : Fin N`. -/
theorem hasEigenvalue_pascalJacobi_iff {N : ℕ} {μ : ℝ} :
    Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N ℝ)) μ ↔
      ∃ i : Fin N, pascalJacobiSortedEig N i = μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
    mem_spectrum_pascalJacobi_iff]

/-- Each entry `pascalJacobiSortedEig N i` is an eigenvalue of `pascalJacobi N ℝ`. -/
theorem hasEigenvalue_pascalJacobiSortedEig (N : ℕ) (i : Fin N) :
    Module.End.HasEigenvalue (Matrix.toLin' (pascalJacobi N ℝ)) (pascalJacobiSortedEig N i) :=
  hasEigenvalue_pascalJacobi_iff.mpr ⟨i, rfl⟩

/-- `pascalJacobi N ℝ` has `N` distinct real eigenvalues. -/
@[simp] theorem card_eigenvalues_pascalJacobi (N : ℕ) :
    (Finset.univ.image (pascalJacobiSortedEig N)).card = N := by
  rw [Finset.card_image_of_injective _ (injective_pascalJacobiSortedEig N), Finset.card_fin]

/-- Factorization of the characteristic polynomial of `pascalJacobi N ℝ` over its sorted
eigenvalues. -/
theorem charpoly_pascalJacobi_eq_prod_sortedEig (N : ℕ) :
    (pascalJacobi N ℝ).charpoly =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (pascalJacobiSortedEig N i)) := by
  rw [(isHermitian_pascalJacobi N).charpoly_eq]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, eigenvalues_sortedEigIndexEquiv] using
    ((pascalJacobiSortedIndexEquiv N).prod_comp fun k ↦
      Polynomial.X - Polynomial.C ((isHermitian_pascalJacobi N).eigenvalues k)).symm

/-- The characteristic polynomial of `pascalJacobi N ℝ` is squarefree for every `N : ℕ`. -/
theorem squarefree_charpoly_pascalJacobi (N : ℕ) :
    Squarefree (pascalJacobi N ℝ).charpoly := by
  rw [charpoly_pascalJacobi_eq_prod_sortedEig]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun i _ ↦
    (Polynomial.irreducible_X_sub_C _).squarefree
  intro i _ j _ hij
  exact (Polynomial.pairwise_coprime_X_sub_C (injective_pascalJacobiSortedEig N) hij).isRelPrime

/-- Canonical orthonormal eigenbasis of `EuclideanSpace ℝ (Fin N)` indexed in strictly increasing
eigenvalue order `pascalJacobiSortedEig N`. -/
noncomputable def pascalJacobiSortedBasis (N : ℕ) :
    OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
  (isHermitian_pascalJacobi N).eigenvectorBasis.reindex (pascalJacobiSortedIndexEquiv N).symm

theorem pascalJacobiSortedBasis_def (N : ℕ) :
    pascalJacobiSortedBasis N =
      (isHermitian_pascalJacobi N).eigenvectorBasis.reindex
        (pascalJacobiSortedIndexEquiv N).symm := rfl

/-- Matrix-vector eigenvalue equation for `pascalJacobiSortedBasis N i`. -/
@[simp] theorem mulVec_pascalJacobiSortedBasis (N : ℕ) (i : Fin N) :
    pascalJacobi N ℝ *ᵥ WithLp.ofLp (pascalJacobiSortedBasis N i) =
      pascalJacobiSortedEig N i • WithLp.ofLp (pascalJacobiSortedBasis N i) := by
  rw [pascalJacobiSortedBasis_def, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    ← eigenvalues_sortedEigIndexEquiv]
  exact (isHermitian_pascalJacobi N).mulVec_eigenvectorBasis (pascalJacobiSortedIndexEquiv N i)

/-- Every vector of `pascalJacobiSortedBasis N` is an eigenvector of `pascalJacobi N ℝ` with
eigenvalue `pascalJacobiSortedEig N i`. -/
theorem hasEigenvector_pascalJacobiSortedBasis (N : ℕ) (i : Fin N) :
    Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi N ℝ))
      (pascalJacobiSortedEig N i)
      (WithLp.ofLp (pascalJacobiSortedBasis N i)) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (mulVec_pascalJacobiSortedBasis N i),
    (WithLp.ofLp_eq_zero 2).ne.mpr ((pascalJacobiSortedBasis N).orthonormal.ne_zero i)⟩

/-- If `B : Matrix (Fin N) (Fin N) ℝ` commutes with `pascalJacobi N ℝ`, then every vector of the
canonical Hermitian orthonormal eigenbasis `(isHermitian_pascalJacobi N).eigenvectorBasis` is
automatically an eigenvector of `B` with a unique eigenvalue. -/
theorem orthonormalEigenbasis_shared_of_commute_pascalJacobi {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hcomm : Commute (pascalJacobi N ℝ) B) (i : Fin N) :
    ∃! ν : ℝ,
      Module.End.HasEigenvector (Matrix.toLin' B) ν
        (WithLp.ofLp ((isHermitian_pascalJacobi N).eigenvectorBasis i)) :=
  existsUnique_eigenvalue_of_commute_pascalJacobi hcomm
    (hasEigenvector_pascalJacobi_eigenvectorBasis N i)

/-- If `B : Matrix (Fin N) (Fin N) ℝ` commutes with `pascalJacobi N ℝ`, then every vector of the
sorted orthonormal eigenbasis `pascalJacobiSortedBasis N` is automatically an eigenvector of `B`
with a unique eigenvalue. -/
theorem sortedBasis_shared_of_commute_pascalJacobi {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℝ} (hcomm : Commute (pascalJacobi N ℝ) B) (i : Fin N) :
    ∃! ν : ℝ,
      Module.End.HasEigenvector (Matrix.toLin' B) ν
        (WithLp.ofLp (pascalJacobiSortedBasis N i)) :=
  existsUnique_eigenvalue_of_commute_pascalJacobi hcomm
    (hasEigenvector_pascalJacobiSortedBasis N i)

/-! ### 5. Concrete `N = 3` entrywise, spectral, and joint eigenbasis-sharing witnesses -/

/-- Entrywise evaluation of `pascalJacobi 3 ℤ` confirming the `3 × 3` symmetric tridiagonal entries
`(0, 8, 0; 8, -2, 10; 0, 10, 14)` and trace `12`. -/
theorem pascalJacobi_three_int_witness :
    pascalJacobi 3 ℤ 0 0 = 0 ∧ pascalJacobi 3 ℤ 0 1 = 8 ∧ pascalJacobi 3 ℤ 0 2 = 0 ∧
      pascalJacobi 3 ℤ 1 0 = 8 ∧ pascalJacobi 3 ℤ 1 1 = -2 ∧ pascalJacobi 3 ℤ 1 2 = 10 ∧
      pascalJacobi 3 ℤ 2 0 = 0 ∧ pascalJacobi 3 ℤ 2 1 = 10 ∧ pascalJacobi 3 ℤ 2 2 = 14 ∧
      Matrix.trace (pascalJacobi 3 ℤ) = 12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact pascalJacobi_apply_succ_right 3 ℤ (k := 0) (by decide) (by decide)
  · exact pascalJacobi_apply_of_ne 3 ℤ (by decide) (by decide) (by decide)
  · exact pascalJacobi_apply_succ_left 3 ℤ (k := 0) (by decide) (by decide)
  · simp
  · exact pascalJacobi_apply_succ_right 3 ℤ (k := 1) (by decide) (by decide)
  · exact pascalJacobi_apply_of_ne 3 ℤ (by decide) (by decide) (by decide)
  · exact pascalJacobi_apply_succ_left 3 ℤ (k := 1) (by decide) (by decide)
  · simp
  · have htr := two_mul_trace_pascalJacobi 3 ℤ
    omega

/-- Concrete `N = 3` strict eigenvalue separation
`pascalJacobiSortedEig 3 0 < pascalJacobiSortedEig 3 1 < pascalJacobiSortedEig 3 2`. -/
theorem pascalJacobiSortedEig_three_strictMono :
    pascalJacobiSortedEig 3 0 < pascalJacobiSortedEig 3 1 ∧
      pascalJacobiSortedEig 3 1 < pascalJacobiSortedEig 3 2 :=
  ⟨strictMono_pascalJacobiSortedEig 3 (by decide),
    strictMono_pascalJacobiSortedEig 3 (by decide)⟩

/-- Joint intended-domain non-vacuity witness on `N = 3`: `pascalJacobi 3 ℝ` ($J_3$) commutes with
the `3 × 3` symmetric Pascal matrix `symmPascal 3 ℝ` ($T_3$), the vector `![1, 1/2, -1/2]` is a
simultaneous eigenvector of `pascalJacobi 3 ℝ` (eigenvalue `4`) and `symmPascal 3 ℝ` (unique
eigenvalue `1`), and every vector of the orthonormal eigenbasis of `pascalJacobi 3 ℝ` is an
eigenvector of `symmPascal 3 ℝ`. -/
theorem commute_pascalJacobi_symmPascal_three_witness :
    Commute (pascalJacobi 3 ℝ) (symmPascal 3 ℝ) ∧
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi 3 ℝ))
        4 ![1, (1 : ℝ) / 2, -(1 : ℝ) / 2] ∧
      Module.End.HasEigenvector (Matrix.toLin' (symmPascal 3 ℝ))
        1 ![1, (1 : ℝ) / 2, -(1 : ℝ) / 2] ∧
      ∀ i : Fin 3, ∃! ν : ℝ,
        Module.End.HasEigenvector (Matrix.toLin' (symmPascal 3 ℝ)) ν
          (WithLp.ofLp ((isHermitian_pascalJacobi 3).eigenvectorBasis i)) := by
  have hcommZ : pascalJacobi 3 ℤ * symmPascal 3 ℤ = symmPascal 3 ℤ * pascalJacobi 3 ℤ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, pascalJacobi_apply,
        pascalJacobiPencilInf_apply, pascalJacobiInf_apply, pascalCubicJacobiInf_apply,
        symmPascal_apply] <;>
      decide
  have hcomm : Commute (pascalJacobi 3 ℝ) (symmPascal 3 ℝ) := by
    change pascalJacobi 3 ℝ * symmPascal 3 ℝ = symmPascal 3 ℝ * pascalJacobi 3 ℝ
    have hmap := congr_arg (Matrix.map · (Int.castRingHom ℝ)) hcommZ
    have hsymm : (symmPascal 3 ℤ).map (Int.castRingHom ℝ) = symmPascal 3 ℝ := by
      ext i j; simp
    simpa only [Matrix.map_mul, map_pascalJacobi, hsymm] using hmap
  have hv_ne : (![1, (1 : ℝ) / 2, -(1 : ℝ) / 2] : Fin 3 → ℝ) ≠ 0 := by
    intro h0
    have h00 := congr_fun h0 0
    norm_num at h00
  have hvJ :
      Module.End.HasEigenvector (Matrix.toLin' (pascalJacobi 3 ℝ))
        4 ![1, (1 : ℝ) / 2, -(1 : ℝ) / 2] := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    ext i
    fin_cases i <;>
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        pascalJacobi_apply, pascalJacobiPencilInf_apply, pascalJacobiInf_apply,
        pascalCubicJacobiInf_apply, Pi.smul_apply, smul_eq_mul] <;>
      norm_num
  have hvT :
      Module.End.HasEigenvector (Matrix.toLin' (symmPascal 3 ℝ))
        1 ![1, (1 : ℝ) / 2, -(1 : ℝ) / 2] := by
    have hc42 : Nat.choose 4 2 = 6 := by decide
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    ext i
    fin_cases i <;>
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        symmPascal_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Nat.add_zero,
        Nat.zero_add, Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, hc42] <;>
      norm_num
  exact ⟨hcomm, hvJ, hvT, orthonormalEigenbasis_shared_of_commute_pascalJacobi hcomm⟩

end

end Papers.arxiv_2407_21680
