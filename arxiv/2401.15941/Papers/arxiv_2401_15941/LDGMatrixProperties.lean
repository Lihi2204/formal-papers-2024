module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2401_15941.LDGMatrixAssembly

import Mathlib.Algebra.Order.Star.Real

/-!
# Structural Properties of Assembled $\mathcal{Q}^0$ LDG Matrices

Formalization under standard Lean axioms of the structural matrix properties (Z-matrix sign
pattern, nonnegative diagonal, zero row and column sums, symmetry, positive semidefiniteness,
off-diagonal row sums, and weak row diagonal dominance) of the assembled 1D/2D periodic and
homogeneous Neumann $\mathcal{Q}^0$ LDG stiffness matrices `-S_h`, mass matrix `M_h`, absorption
matrix `\Lambda_{h,T}`, and atomic-coupling matrices `Z_h` and `4 Z_h` from Section 3.4 of Zheng,
Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- Row-sum / off-diagonal identity: `offDiagRowSum_eq_diag_of_isZMatrix_of_sum_row`.
- 1D periodic and Neumann $\mathcal{Q}^0$ stiffness properties:
  `isZMatrix_neg_stiffnessQ0Periodic1D`, `neg_stiffnessQ0Periodic1D_diag_nonneg`,
  `sum_row_neg_stiffnessQ0Periodic1D`, `isSymm_neg_stiffnessQ0Periodic1D`,
  `sum_col_neg_stiffnessQ0Periodic1D`, `posSemidef_neg_stiffnessQ0Periodic1D`,
  `offDiagRowSum_neg_stiffnessQ0Periodic1D`, `isRowDiagDominant_neg_stiffnessQ0Periodic1D`,
  `isZMatrix_neg_stiffnessQ0Neumann1D`, `neg_stiffnessQ0Neumann1D_diag_nonneg`,
  `sum_row_neg_stiffnessQ0Neumann1D`, `isSymm_neg_stiffnessQ0Neumann1D`,
  `sum_col_neg_stiffnessQ0Neumann1D`, `posSemidef_neg_stiffnessQ0Neumann1D`,
  `offDiagRowSum_neg_stiffnessQ0Neumann1D`, `isRowDiagDominant_neg_stiffnessQ0Neumann1D`.
- 2D periodic and Neumann $\mathcal{Q}^0$ stiffness properties:
  `isZMatrix_neg_stiffnessQ0Periodic2D`, `neg_stiffnessQ0Periodic2D_diag_nonneg`,
  `sum_row_neg_stiffnessQ0Periodic2D`, `isSymm_neg_stiffnessQ0Periodic2D`,
  `sum_col_neg_stiffnessQ0Periodic2D`, `posSemidef_neg_stiffnessQ0Periodic2D`,
  `offDiagRowSum_neg_stiffnessQ0Periodic2D`, `isRowDiagDominant_neg_stiffnessQ0Periodic2D`,
  `isZMatrix_neg_stiffnessQ0Neumann2D`, `neg_stiffnessQ0Neumann2D_diag_nonneg`,
  `sum_row_neg_stiffnessQ0Neumann2D`, `isSymm_neg_stiffnessQ0Neumann2D`,
  `sum_col_neg_stiffnessQ0Neumann2D`, `posSemidef_neg_stiffnessQ0Neumann2D`,
  `offDiagRowSum_neg_stiffnessQ0Neumann2D`, `isRowDiagDominant_neg_stiffnessQ0Neumann2D`.
- Mass, absorption, atomic-coupling matrices, and witness:
  `posDef_massMatrixQ0`, `isZMatrix_massMatrixQ0`, `isZMatrix_absorptionMatrixQ0`,
  `isZMatrix_atomicMatrixQ0`, `isZMatrix_atomicMatrixQ0Scaled`,
  `witness_neg_stiffnessQ0Neumann2D_two_two`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 3.4, Eqs. (3.6)–(3.9) (lines 604–670).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators Kronecker Matrix

/-! ### Structural Matrix Properties of `-S_h`, Mass, Absorption, and Atomic Matrices -/

section MatrixProperties

private lemma isZMatrix_periodicLaplacian (N : ℕ) [NeZero N] :
    (Matrix.periodicLaplacian N).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [Matrix.periodicLaplacian_apply, ite_eq_right (fun heq ↦ hij heq.symm)]
  split_ifs <;> norm_num

private lemma periodicLaplacian_diag_nonneg (N : ℕ) [NeZero N] (i : ZMod N) :
    0 ≤ Matrix.periodicLaplacian N i i := by
  rw [Matrix.periodicLaplacian_apply, ite_eq_left rfl]
  split_ifs <;> norm_num

private lemma sum_row_periodicLaplacian (N : ℕ) [NeZero N] (i : ZMod N) :
    ∑ j : ZMod N, Matrix.periodicLaplacian N i j = 0 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun (Matrix.periodicLaplacian_mulVec_const N 1) i

private lemma isZMatrix_neumannLaplacian1D (N : ℕ) : (Matrix.neumannLaplacian1D N).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [Matrix.neumannLaplacian1D_apply, ite_eq_right (fun h ↦ hij (Fin.ext h))]
  split_ifs <;> norm_num

private lemma neumannLaplacian1D_diag_nonneg (N : ℕ) (i : Fin N) :
    0 ≤ Matrix.neumannLaplacian1D N i i := by
  rw [Matrix.neumannLaplacian1D_apply, ite_eq_left rfl]
  split_ifs <;> norm_num

private lemma sum_row_neumannLaplacian1D (N : ℕ) (i : Fin N) :
    ∑ j : Fin N, Matrix.neumannLaplacian1D N i j = 0 := by
  simpa [Matrix.mulVec, dotProduct, Function.const] using
    congrFun (Matrix.neumannLaplacian1D_mulVec_const_eq_zero N 1) i

private lemma isZMatrix_kronecker_one {m n : Type*} [DecidableEq n]
    {A : Matrix m m ℝ} (hA : A.IsZMatrix) : (A ⊗ₖ (1 : Matrix n n ℝ)).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  simp only [Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · simp only [hj, ite_true, mul_one]; exact hA.offDiag_nonpos (fun hi ↦ hne (Prod.ext hi hj))
  · simp [hj]

private lemma isZMatrix_one_kronecker {m n : Type*} [DecidableEq m]
    {B : Matrix n n ℝ} (hB : B.IsZMatrix) : ((1 : Matrix m m ℝ) ⊗ₖ B).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
  simp only [Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hi : i₁ = i₂
  · simp only [hi, ite_true, one_mul]; exact hB.offDiag_nonpos (fun hj ↦ hne (Prod.ext hi hj))
  · simp [hi]

private lemma sum_row_weightedKroneckerSum {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a b : ℝ) (A : Matrix m m ℝ) (B : Matrix n n ℝ)
    (hrowA : ∀ i, ∑ i', A i i' = 0) (hrowB : ∀ j, ∑ j', B j j' = 0) (c : m × n) :
    ∑ c' : m × n, (a • (A ⊗ₖ (1 : Matrix n n ℝ)) + b • ((1 : Matrix m m ℝ) ⊗ₖ B)) c c' = 0 := by
  rcases c with ⟨c₁, c₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one, hrowA, mul_zero, zero_add, hrowB,
    Finset.sum_const_zero]

private lemma sum_col_of_isSymm_of_sum_row {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hsym : M.IsSymm) (hrow : ∀ c, ∑ c', M c c' = 0) (c' : ι) : ∑ c : ι, M c c' = 0 :=
  (Finset.sum_congr rfl fun c _ ↦ (hsym.apply c c').symm).trans (hrow c')

/-- Off-diagonal row sum of any Z-matrix with zero row sums equals its diagonal entry. -/
theorem offDiagRowSum_eq_diag_of_isZMatrix_of_sum_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix)
    (hrow : ∀ c, ∑ c', M c c' = 0) (c : ι) : M.offDiagRowSum c = M c c := by
  rw [Matrix.offDiagRowSum_def, Finset.sum_congr rfl fun c' hc' ↦
    Real.norm_of_nonpos (hZ.offDiag_nonpos (Finset.ne_of_mem_erase hc').symm),
    Finset.sum_neg_distrib]
  have hsplit := Finset.add_sum_erase Finset.univ (fun c' ↦ M c c') (Finset.mem_univ c)
  rw [hrow c] at hsplit
  linarith

private lemma isRowDiagDominant_of_isZMatrix_diag_nonneg_sum_row {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix) (hdiag : ∀ c, 0 ≤ M c c)
    (hrow : ∀ c, ∑ c', M c c' = 0) : M.IsRowDiagDominant := by
  rw [Matrix.isRowDiagDominant_iff]
  intro c
  rw [offDiagRowSum_eq_diag_of_isZMatrix_of_sum_row hZ hrow c, Real.norm_of_nonneg (hdiag c)]

private lemma isZMatrix_weightedKroneckerSum {m n : Type*} [DecidableEq m] [DecidableEq n]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsZMatrix) (hB : B.IsZMatrix) :
    (a • (A ⊗ₖ (1 : Matrix n n ℝ)) + b • ((1 : Matrix m m ℝ) ⊗ₖ B)).IsZMatrix :=
  ((isZMatrix_kronecker_one hA).smul_of_nonneg ha).add
    ((isZMatrix_one_kronecker hB).smul_of_nonneg hb)

private lemma weightedKroneckerSum_diag_nonneg {m n : Type*} [DecidableEq m] [DecidableEq n]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : ∀ i, 0 ≤ A i i) (hB : ∀ j, 0 ≤ B j j) (c : m × n) :
    0 ≤ (a • (A ⊗ₖ (1 : Matrix n n ℝ)) + b • ((1 : Matrix m m ℝ) ⊗ₖ B)) c c := by
  rcases c with ⟨c₁, c₂⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.kronecker_apply, Matrix.one_apply, ite_true, mul_one, one_mul]
  exact add_nonneg (mul_nonneg ha (hA c₁)) (mul_nonneg hb (hB c₂))

private lemma isSymm_weightedKroneckerSum {m n : Type*} [DecidableEq m] [DecidableEq n]
    (a b : ℝ) {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (a • (A ⊗ₖ (1 : Matrix n n ℝ)) + b • ((1 : Matrix m m ℝ) ⊗ₖ B)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose]
  simp only [Matrix.transpose_one, hA.eq, hB.eq]

private lemma posSemidef_weightedKroneckerSum {m n : Type*} [Finite m] [Finite n]
    [DecidableEq m] [DecidableEq n] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (a • (A ⊗ₖ (1 : Matrix n n ℝ)) + b • ((1 : Matrix m m ℝ) ⊗ₖ B)).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  exact ((hA.kronecker Matrix.PosSemidef.one).smul ha).add
    ((Matrix.PosSemidef.one.kronecker hB).smul hb)

private lemma neg_stiffnessQ0Periodic1D_eq (N : ℕ) [NeZero N] (h : ℝ) :
    -stiffnessQ0Periodic1D N h = (1 / h) • Matrix.periodicLaplacian N := by
  rw [stiffnessQ0Periodic1D_def, neg_smul, neg_neg]

private lemma neg_stiffnessQ0Neumann1D_eq (N : ℕ) (h : ℝ) :
    -stiffnessQ0Neumann1D N h = (1 / h) • Matrix.neumannLaplacian1D N := by
  rw [stiffnessQ0Neumann1D_def, neg_smul, neg_neg]

private lemma neg_stiffnessQ0Periodic2D_eq (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ) :
    -stiffnessQ0Periodic2D Nx Ny hx hy =
      (hy / hx) • (Matrix.periodicLaplacian Nx ⊗ₖ (1 : Matrix (ZMod Ny) (ZMod Ny) ℝ)) +
      (hx / hy) • ((1 : Matrix (ZMod Nx) (ZMod Nx) ℝ) ⊗ₖ Matrix.periodicLaplacian Ny) := by
  rw [stiffnessQ0Periodic2D_def, neg_neg]

private lemma neg_stiffnessQ0Neumann2D_eq (Nx Ny : ℕ) (hx hy : ℝ) :
    -stiffnessQ0Neumann2D Nx Ny hx hy =
      (hy / hx) • (Matrix.neumannLaplacian1D Nx ⊗ₖ (1 : Matrix (Fin Ny) (Fin Ny) ℝ)) +
      (hx / hy) • ((1 : Matrix (Fin Nx) (Fin Nx) ℝ) ⊗ₖ Matrix.neumannLaplacian1D Ny) := by
  rw [stiffnessQ0Neumann2D_def, neg_neg]

/-- For `h > 0`, `-stiffnessQ0Periodic1D N h` is a Z-matrix. -/
theorem isZMatrix_neg_stiffnessQ0Periodic1D (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) :
    (-stiffnessQ0Periodic1D N h).IsZMatrix := neg_stiffnessQ0Periodic1D_eq N h ▸
  (isZMatrix_periodicLaplacian N).smul_of_nonneg (one_div_nonneg.mpr hh.le)

/-- For `h > 0`, `-stiffnessQ0Periodic1D N h` has nonnegative diagonal entries. -/
theorem neg_stiffnessQ0Periodic1D_diag_nonneg (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    (i : ZMod N) : 0 ≤ (-stiffnessQ0Periodic1D N h) i i := by
  rw [neg_stiffnessQ0Periodic1D_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (one_div_nonneg.mpr hh.le) (periodicLaplacian_diag_nonneg N i)

/-- Every row sum of `-stiffnessQ0Periodic1D N h` equals `0`. -/
theorem sum_row_neg_stiffnessQ0Periodic1D (N : ℕ) [NeZero N] (h : ℝ) (i : ZMod N) :
    ∑ j : ZMod N, (-stiffnessQ0Periodic1D N h) i j = 0 := by
  simp only [neg_stiffnessQ0Periodic1D_eq, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_row_periodicLaplacian, mul_zero]

/-- `-stiffnessQ0Periodic1D N h` is symmetric. -/
theorem isSymm_neg_stiffnessQ0Periodic1D (N : ℕ) [NeZero N] (h : ℝ) :
    (-stiffnessQ0Periodic1D N h).IsSymm := by
  rw [neg_stiffnessQ0Periodic1D_eq, Matrix.IsSymm, Matrix.transpose_smul,
    (Matrix.isSymm_periodicLaplacian N).eq]

/-- Every column sum of `-stiffnessQ0Periodic1D N h` equals `0`. -/
theorem sum_col_neg_stiffnessQ0Periodic1D (N : ℕ) [NeZero N] (h : ℝ) (j : ZMod N) :
    ∑ i : ZMod N, (-stiffnessQ0Periodic1D N h) i j = 0 := sum_col_of_isSymm_of_sum_row
  (isSymm_neg_stiffnessQ0Periodic1D N h) (sum_row_neg_stiffnessQ0Periodic1D N h) j

/-- For `h > 0`, `-stiffnessQ0Periodic1D N h` is positive semidefinite. -/
theorem posSemidef_neg_stiffnessQ0Periodic1D (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) :
    (-stiffnessQ0Periodic1D N h).PosSemidef := neg_stiffnessQ0Periodic1D_eq N h ▸
  (Matrix.posSemidef_periodicLaplacian N).smul (one_div_nonneg.mpr hh.le)

/-- Off-diagonal row sum of `-stiffnessQ0Periodic1D N h` equals its diagonal entry. -/
theorem offDiagRowSum_neg_stiffnessQ0Periodic1D (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h)
    (i : ZMod N) :
    (-stiffnessQ0Periodic1D N h).offDiagRowSum i = (-stiffnessQ0Periodic1D N h) i i :=
  offDiagRowSum_eq_diag_of_isZMatrix_of_sum_row (isZMatrix_neg_stiffnessQ0Periodic1D N hh)
    (sum_row_neg_stiffnessQ0Periodic1D N h) i

/-- For `h > 0`, `-stiffnessQ0Periodic1D N h` is weakly row diagonally dominant. -/
theorem isRowDiagDominant_neg_stiffnessQ0Periodic1D (N : ℕ) [NeZero N] {h : ℝ} (hh : 0 < h) :
    (-stiffnessQ0Periodic1D N h).IsRowDiagDominant :=
  isRowDiagDominant_of_isZMatrix_diag_nonneg_sum_row (isZMatrix_neg_stiffnessQ0Periodic1D N hh)
    (neg_stiffnessQ0Periodic1D_diag_nonneg N hh) (sum_row_neg_stiffnessQ0Periodic1D N h)

/-- For `h > 0`, `-stiffnessQ0Neumann1D N h` is a Z-matrix. -/
theorem isZMatrix_neg_stiffnessQ0Neumann1D (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (-stiffnessQ0Neumann1D N h).IsZMatrix := neg_stiffnessQ0Neumann1D_eq N h ▸
  (isZMatrix_neumannLaplacian1D N).smul_of_nonneg (one_div_nonneg.mpr hh.le)

/-- For `h > 0`, `-stiffnessQ0Neumann1D N h` has nonnegative diagonal entries. -/
theorem neg_stiffnessQ0Neumann1D_diag_nonneg (N : ℕ) {h : ℝ} (hh : 0 < h) (i : Fin N) :
    0 ≤ (-stiffnessQ0Neumann1D N h) i i := by
  rw [neg_stiffnessQ0Neumann1D_eq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (one_div_nonneg.mpr hh.le) (neumannLaplacian1D_diag_nonneg N i)

/-- Every row sum of `-stiffnessQ0Neumann1D N h` equals `0`. -/
theorem sum_row_neg_stiffnessQ0Neumann1D (N : ℕ) (h : ℝ) (i : Fin N) :
    ∑ j : Fin N, (-stiffnessQ0Neumann1D N h) i j = 0 := by
  simp only [neg_stiffnessQ0Neumann1D_eq, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    sum_row_neumannLaplacian1D, mul_zero]

/-- `-stiffnessQ0Neumann1D N h` is symmetric. -/
theorem isSymm_neg_stiffnessQ0Neumann1D (N : ℕ) (h : ℝ) : (-stiffnessQ0Neumann1D N h).IsSymm := by
  rw [neg_stiffnessQ0Neumann1D_eq, Matrix.IsSymm, Matrix.transpose_smul,
    (Matrix.isSymm_neumannLaplacian1D N).eq]

/-- Every column sum of `-stiffnessQ0Neumann1D N h` equals `0`. -/
theorem sum_col_neg_stiffnessQ0Neumann1D (N : ℕ) (h : ℝ) (j : Fin N) :
    ∑ i : Fin N, (-stiffnessQ0Neumann1D N h) i j = 0 := sum_col_of_isSymm_of_sum_row
  (isSymm_neg_stiffnessQ0Neumann1D N h) (sum_row_neg_stiffnessQ0Neumann1D N h) j

/-- For `h > 0`, `-stiffnessQ0Neumann1D N h` is positive semidefinite. -/
theorem posSemidef_neg_stiffnessQ0Neumann1D (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (-stiffnessQ0Neumann1D N h).PosSemidef := neg_stiffnessQ0Neumann1D_eq N h ▸
  (Matrix.posSemidef_neumannLaplacian1D N).smul (one_div_nonneg.mpr hh.le)

/-- Off-diagonal row sum of `-stiffnessQ0Neumann1D N h` equals its diagonal entry. -/
theorem offDiagRowSum_neg_stiffnessQ0Neumann1D (N : ℕ) {h : ℝ} (hh : 0 < h) (i : Fin N) :
    (-stiffnessQ0Neumann1D N h).offDiagRowSum i = (-stiffnessQ0Neumann1D N h) i i :=
  offDiagRowSum_eq_diag_of_isZMatrix_of_sum_row (isZMatrix_neg_stiffnessQ0Neumann1D N hh)
    (sum_row_neg_stiffnessQ0Neumann1D N h) i

/-- For `h > 0`, `-stiffnessQ0Neumann1D N h` is weakly row diagonally dominant. -/
theorem isRowDiagDominant_neg_stiffnessQ0Neumann1D (N : ℕ) {h : ℝ} (hh : 0 < h) :
    (-stiffnessQ0Neumann1D N h).IsRowDiagDominant :=
  isRowDiagDominant_of_isZMatrix_diag_nonneg_sum_row (isZMatrix_neg_stiffnessQ0Neumann1D N hh)
    (neg_stiffnessQ0Neumann1D_diag_nonneg N hh) (sum_row_neg_stiffnessQ0Neumann1D N h)

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Periodic2D Nx Ny hx hy` is a Z-matrix. -/
theorem isZMatrix_neg_stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) : (-stiffnessQ0Periodic2D Nx Ny hx hy).IsZMatrix :=
  neg_stiffnessQ0Periodic2D_eq Nx Ny hx hy ▸ isZMatrix_weightedKroneckerSum
    (div_nonneg hhy.le hhx.le) (div_nonneg hhx.le hhy.le)
    (isZMatrix_periodicLaplacian Nx) (isZMatrix_periodicLaplacian Ny)

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Periodic2D Nx Ny hx hy` has nonnegative diagonal entries. -/
theorem neg_stiffnessQ0Periodic2D_diag_nonneg (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (c : ZMod Nx × ZMod Ny) :
    0 ≤ (-stiffnessQ0Periodic2D Nx Ny hx hy) c c :=
  neg_stiffnessQ0Periodic2D_eq Nx Ny hx hy ▸ weightedKroneckerSum_diag_nonneg
    (div_nonneg hhy.le hhx.le) (div_nonneg hhx.le hhy.le)
    (periodicLaplacian_diag_nonneg Nx) (periodicLaplacian_diag_nonneg Ny) c

/-- Every row sum of `-stiffnessQ0Periodic2D Nx Ny hx hy` equals `0`. -/
theorem sum_row_neg_stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (c : ZMod Nx × ZMod Ny) : ∑ c', (-stiffnessQ0Periodic2D Nx Ny hx hy) c c' = 0 :=
  neg_stiffnessQ0Periodic2D_eq Nx Ny hx hy ▸ sum_row_weightedKroneckerSum (hy / hx) (hx / hy)
    (Matrix.periodicLaplacian Nx) (Matrix.periodicLaplacian Ny)
    (sum_row_periodicLaplacian Nx) (sum_row_periodicLaplacian Ny) c

/-- `-stiffnessQ0Periodic2D Nx Ny hx hy` is symmetric. -/
theorem isSymm_neg_stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ) :
    (-stiffnessQ0Periodic2D Nx Ny hx hy).IsSymm :=
  neg_stiffnessQ0Periodic2D_eq Nx Ny hx hy ▸ isSymm_weightedKroneckerSum (hy / hx) (hx / hy)
    (Matrix.isSymm_periodicLaplacian Nx) (Matrix.isSymm_periodicLaplacian Ny)

/-- Every column sum of `-stiffnessQ0Periodic2D Nx Ny hx hy` equals `0`. -/
theorem sum_col_neg_stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (hx hy : ℝ)
    (c' : ZMod Nx × ZMod Ny) : ∑ c, (-stiffnessQ0Periodic2D Nx Ny hx hy) c c' = 0 :=
  sum_col_of_isSymm_of_sum_row (isSymm_neg_stiffnessQ0Periodic2D Nx Ny hx hy)
    (sum_row_neg_stiffnessQ0Periodic2D Nx Ny hx hy) c'

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Periodic2D Nx Ny hx hy` is positive semidefinite. -/
theorem posSemidef_neg_stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) : (-stiffnessQ0Periodic2D Nx Ny hx hy).PosSemidef :=
  neg_stiffnessQ0Periodic2D_eq Nx Ny hx hy ▸ posSemidef_weightedKroneckerSum
    (div_nonneg hhy.le hhx.le) (div_nonneg hhx.le hhy.le)
    (Matrix.posSemidef_periodicLaplacian Nx) (Matrix.posSemidef_periodicLaplacian Ny)

/-- Off-diagonal row sum of `-stiffnessQ0Periodic2D Nx Ny hx hy` equals its diagonal entry. -/
theorem offDiagRowSum_neg_stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (c : ZMod Nx × ZMod Ny) :
    (-stiffnessQ0Periodic2D Nx Ny hx hy).offDiagRowSum c =
      (-stiffnessQ0Periodic2D Nx Ny hx hy) c c :=
  offDiagRowSum_eq_diag_of_isZMatrix_of_sum_row
    (isZMatrix_neg_stiffnessQ0Periodic2D Nx Ny hhx hhy)
    (sum_row_neg_stiffnessQ0Periodic2D Nx Ny hx hy) c

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Periodic2D Nx Ny hx hy` is weakly row diagonally dominant. -/
theorem isRowDiagDominant_neg_stiffnessQ0Periodic2D (Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) :
    (-stiffnessQ0Periodic2D Nx Ny hx hy).IsRowDiagDominant :=
  isRowDiagDominant_of_isZMatrix_diag_nonneg_sum_row
    (isZMatrix_neg_stiffnessQ0Periodic2D Nx Ny hhx hhy)
    (neg_stiffnessQ0Periodic2D_diag_nonneg Nx Ny hhx hhy)
    (sum_row_neg_stiffnessQ0Periodic2D Nx Ny hx hy)

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Neumann2D Nx Ny hx hy` is a Z-matrix. -/
theorem isZMatrix_neg_stiffnessQ0Neumann2D (Nx Ny : ℕ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) : (-stiffnessQ0Neumann2D Nx Ny hx hy).IsZMatrix :=
  neg_stiffnessQ0Neumann2D_eq Nx Ny hx hy ▸ isZMatrix_weightedKroneckerSum
    (div_nonneg hhy.le hhx.le) (div_nonneg hhx.le hhy.le)
    (isZMatrix_neumannLaplacian1D Nx) (isZMatrix_neumannLaplacian1D Ny)

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Neumann2D Nx Ny hx hy` has nonnegative diagonal entries. -/
theorem neg_stiffnessQ0Neumann2D_diag_nonneg (Nx Ny : ℕ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (c : Fin Nx × Fin Ny) :
    0 ≤ (-stiffnessQ0Neumann2D Nx Ny hx hy) c c :=
  neg_stiffnessQ0Neumann2D_eq Nx Ny hx hy ▸ weightedKroneckerSum_diag_nonneg
    (div_nonneg hhy.le hhx.le) (div_nonneg hhx.le hhy.le)
    (neumannLaplacian1D_diag_nonneg Nx) (neumannLaplacian1D_diag_nonneg Ny) c

/-- Every row sum of `-stiffnessQ0Neumann2D Nx Ny hx hy` equals `0`. -/
theorem sum_row_neg_stiffnessQ0Neumann2D (Nx Ny : ℕ) (hx hy : ℝ) (c : Fin Nx × Fin Ny) :
    ∑ c' : Fin Nx × Fin Ny, (-stiffnessQ0Neumann2D Nx Ny hx hy) c c' = 0 :=
  neg_stiffnessQ0Neumann2D_eq Nx Ny hx hy ▸ sum_row_weightedKroneckerSum (hy / hx) (hx / hy)
    (Matrix.neumannLaplacian1D Nx) (Matrix.neumannLaplacian1D Ny)
    (sum_row_neumannLaplacian1D Nx) (sum_row_neumannLaplacian1D Ny) c

/-- `-stiffnessQ0Neumann2D Nx Ny hx hy` is symmetric. -/
theorem isSymm_neg_stiffnessQ0Neumann2D (Nx Ny : ℕ) (hx hy : ℝ) :
    (-stiffnessQ0Neumann2D Nx Ny hx hy).IsSymm :=
  neg_stiffnessQ0Neumann2D_eq Nx Ny hx hy ▸ isSymm_weightedKroneckerSum (hy / hx) (hx / hy)
    (Matrix.isSymm_neumannLaplacian1D Nx) (Matrix.isSymm_neumannLaplacian1D Ny)

/-- Every column sum of `-stiffnessQ0Neumann2D Nx Ny hx hy` equals `0`. -/
theorem sum_col_neg_stiffnessQ0Neumann2D (Nx Ny : ℕ) (hx hy : ℝ) (c' : Fin Nx × Fin Ny) :
    ∑ c : Fin Nx × Fin Ny, (-stiffnessQ0Neumann2D Nx Ny hx hy) c c' = 0 :=
  sum_col_of_isSymm_of_sum_row (isSymm_neg_stiffnessQ0Neumann2D Nx Ny hx hy)
    (sum_row_neg_stiffnessQ0Neumann2D Nx Ny hx hy) c'

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Neumann2D Nx Ny hx hy` is positive semidefinite. -/
theorem posSemidef_neg_stiffnessQ0Neumann2D (Nx Ny : ℕ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) : (-stiffnessQ0Neumann2D Nx Ny hx hy).PosSemidef :=
  neg_stiffnessQ0Neumann2D_eq Nx Ny hx hy ▸ posSemidef_weightedKroneckerSum
    (div_nonneg hhy.le hhx.le) (div_nonneg hhx.le hhy.le)
    (Matrix.posSemidef_neumannLaplacian1D Nx) (Matrix.posSemidef_neumannLaplacian1D Ny)

/-- Off-diagonal row sum of `-stiffnessQ0Neumann2D Nx Ny hx hy` equals its diagonal entry. -/
theorem offDiagRowSum_neg_stiffnessQ0Neumann2D (Nx Ny : ℕ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (c : Fin Nx × Fin Ny) :
    (-stiffnessQ0Neumann2D Nx Ny hx hy).offDiagRowSum c =
      (-stiffnessQ0Neumann2D Nx Ny hx hy) c c :=
  offDiagRowSum_eq_diag_of_isZMatrix_of_sum_row
    (isZMatrix_neg_stiffnessQ0Neumann2D Nx Ny hhx hhy)
    (sum_row_neg_stiffnessQ0Neumann2D Nx Ny hx hy) c

/-- For `hx > 0, hy > 0`, `-stiffnessQ0Neumann2D Nx Ny hx hy` is weakly row diagonally dominant.
-/
theorem isRowDiagDominant_neg_stiffnessQ0Neumann2D (Nx Ny : ℕ) {hx hy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) : (-stiffnessQ0Neumann2D Nx Ny hx hy).IsRowDiagDominant :=
  isRowDiagDominant_of_isZMatrix_diag_nonneg_sum_row
    (isZMatrix_neg_stiffnessQ0Neumann2D Nx Ny hhx hhy)
    (neg_stiffnessQ0Neumann2D_diag_nonneg Nx Ny hhx hhy)
    (sum_row_neg_stiffnessQ0Neumann2D Nx Ny hx hy)

/-- For `vol > 0`, `massMatrixQ0 ι vol` is symmetric positive definite. -/
theorem posDef_massMatrixQ0 {ι : Type*} [Finite ι] [DecidableEq ι] {vol : ℝ} (hvol : 0 < vol) :
    (massMatrixQ0 ι vol).PosDef := by
  let _ := Fintype.ofFinite ι
  rw [massMatrixQ0_def]
  exact Matrix.PosDef.one.smul hvol

/-- `massMatrixQ0 ι vol` is a Z-matrix. -/
theorem isZMatrix_massMatrixQ0 (ι : Type*) [DecidableEq ι] (vol : ℝ) :
    (massMatrixQ0 ι vol).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  rw [massMatrixQ0_apply, ite_eq_right hij]

/-- `absorptionMatrixQ0 vol σ` is a Z-matrix. -/
theorem isZMatrix_absorptionMatrixQ0 {ι : Type*} [DecidableEq ι] (vol : ℝ) (σ : ι → ℝ) :
    (absorptionMatrixQ0 vol σ).IsZMatrix :=
  absorptionMatrixQ0_def vol σ ▸ Matrix.isZMatrix_diagonal _

/-- `atomicMatrixQ0 vol z` is a Z-matrix. -/
theorem isZMatrix_atomicMatrixQ0 {ι : Type*} [DecidableEq ι] (vol : ℝ) (z : ι → ℝ) :
    (atomicMatrixQ0 vol z).IsZMatrix := atomicMatrixQ0_def vol z ▸ Matrix.isZMatrix_diagonal _

/-- `atomicMatrixQ0Scaled vol z` is a Z-matrix. -/
theorem isZMatrix_atomicMatrixQ0Scaled {ι : Type*} [DecidableEq ι] (vol : ℝ) (z : ι → ℝ) :
    (atomicMatrixQ0Scaled vol z).IsZMatrix :=
  atomicMatrixQ0Scaled_def vol z ▸ Matrix.isZMatrix_diagonal _

/-- Non-vacuity witness on `Fin 2 × Fin 2` for `-stiffnessQ0Neumann2D`: with `hx = 1, hy = 2`,
it is a symmetric positive semidefinite Z-matrix with zero row sums, nonzero off-diagonal
entries `-2` and `-1/2`, and constant kernel. -/
theorem witness_neg_stiffnessQ0Neumann2D_two_two :
    let M := -stiffnessQ0Neumann2D 2 2 1 2
    M.IsZMatrix ∧ M.IsSymm ∧ M.PosSemidef ∧ M.IsRowDiagDominant ∧
      M (0, 0) (1, 0) = -2 ∧ M (0, 0) (0, 1) = -(1 / 2 : ℝ) ∧ M *ᵥ (fun _ ↦ 1) = 0 := by
  intro M
  refine ⟨isZMatrix_neg_stiffnessQ0Neumann2D 2 2 one_pos two_pos,
    isSymm_neg_stiffnessQ0Neumann2D 2 2 1 2,
    posSemidef_neg_stiffnessQ0Neumann2D 2 2 one_pos two_pos,
    isRowDiagDominant_neg_stiffnessQ0Neumann2D 2 2 one_pos two_pos, ?_, ?_, ?_⟩
  · simp [M, stiffnessQ0Neumann2D_apply, Matrix.neumannLaplacian1D_apply]
  · simp [M, stiffnessQ0Neumann2D_apply, Matrix.neumannLaplacian1D_apply]
  · ext c; simpa [M, Matrix.mulVec, dotProduct] using sum_row_neg_stiffnessQ0Neumann2D 2 2 1 2 c

end MatrixProperties

end Papers.arxiv_2401_15941
