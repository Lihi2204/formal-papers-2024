module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Kucherova, Gbocho M. Terasaki, Selma
   Strango, Maxime Theillard, "Least SQuares Discretizations (LSQD): a robust and versatile
   meshless paradigm for solving elliptic PDEs", arXiv:2406.13872,
   https://arxiv.org/abs/2406.13872. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BhatiaDavis
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Row `ℓ¹`-Equilibration, Tikhonov Stabilization, and Gershgorin Conditioning

This module formalizes the linear-algebraic preconditioning and spectral stabilization theory of
Least Squares Discretizations (LSQD) from Kucherova, Terasaki, Strango, and Theillard
(`arXiv:2406.13872`):

1. **Matrix row `ℓ¹`-equilibration**: row `ℓ¹` norms `rowL1Norm`, inverse weights `rowL1Weight`,
   row-rescaled matrix `rowEquilibrate A = Matrix.diagonal (rowL1Weight A) * A`, rescaled right-hand
   side `rowEquilibrateVec`, entrywise bound `|rowEquilibrate A k l| ≤ 1` (guarded on zero rows),
   unit row `ℓ¹` norm on nonzero rows, solution-set invariance for consistent systems, and
   unconditional preservation of `Matrix.mulVec` injectivity.
2. **Tikhonov regularization and spectral shift calculus**: normal-equation Gram matrix
   `tikhonovMatrixGram A ε = Aᵀ * A + ε • 1`, positive definiteness and invertibility for `0 < ε`,
   unique solvability `existsUnique_tikhonov_solve` and identification with `A.tikhonovMatrix ε`,
   exact eigenvalue shifts `λ_min(C + ε • 1) = λ_min(C) + ε` and
   `λ_max(C + ε • 1) = λ_max(C) + ε`, condition number formula
   `κ₂(C + ε • 1) = (λ_max(C) + ε) / (λ_min(C) + ε)`, and the target condition-number damping
   parameter `tikhonovDampingParam lmin lmax kmax = (lmax - kmax * lmin) / (kmax - 1)`.
3. **Signed Gershgorin spectral bounds and Section 3.5 counterexample**: nonnegative signed
   Gershgorin lower bound `gershgorinLower C = max 0 (inf'_k (C k k - C.offDiagRowSum k))` and
   upper bound `gershgorinUpper C = sup'_k (C k k + C.offDiagRowSum k)`, the repaired conditioning
   theorem `spectralCond_tikhonov_le_of_gershgorin`, and explicit `3 × 2` full-column-rank
   counterexamples refuting the paper's `+`-signed Gershgorin lower bound and its resulting
   damping parameter.

## Main declarations

* `rowL1Norm`, `rowL1Weight`, `rowEquilibrate`, `rowEquilibrateVec`, `abs_rowEquilibrate_le_one`,
  `rowL1Norm_rowEquilibrate_eq_one`, `rowEquilibrate_mulVec`, `rowEquilibrate_mulVec_eq_iff`,
  `mulVec_injective_rowEquilibrate_iff`: matrix row `ℓ¹`-equilibration API and invariance.
* `tikhonovMatrixGram`, `posDef_tikhonovMatrixGram`, `isUnit_tikhonovMatrixGram`,
  `existsUnique_tikhonov_solve`, `tikhonovMatrix_mulVec_eq`,
  `tikhonovMatrixGram_mulVec_tikhonovMatrix`: Tikhonov normal equations and well-posedness.
* `isSymm_add_smul_one`, `minEigenvalue_add_smul_one`, `maxEigenvalue_add_smul_one`,
  `posDef_add_smul_one`, `spectralCond_add_smul_one`, `tikhonovDampingParam`,
  `tikhonovDampingParam_pos`, `shifted_cond_ratio_eq`, `spectralCond_add_smul_one_le`,
  `spectralCond_add_smul_one_eq`: spectral shift calculus and damping parameter formulas.
* `gershgorinLower`, `gershgorinUpper`, `gershgorinLower_nonneg`,
  `gershgorinLower_le_minEigenvalue`, `maxEigenvalue_le_gershgorinUpper`,
  `spectralCond_tikhonov_le_of_gershgorin`: signed Gershgorin bounds and repaired Tikhonov
  conditioning theorem.
* `paperGershgorinLowerPlus`, `counterexampleDesignMatrix`,
  `exists_not_paperGershgorinLowerPlus_le_minEigenvalue`,
  `exists_paperGershgorin_insufficient_damping`: explicit counterexamples to the `+`-signed
  Gershgorin lower bound in Section 3.5.

## Source correspondence

* Section 2.1, eq. (10): `tikhonovMatrixGram`, `posDef_tikhonovMatrixGram`,
  `isUnit_tikhonovMatrixGram`, `existsUnique_tikhonov_solve`, `tikhonovMatrix_mulVec_eq`.
* Section 3.4, eqs. (18)--(20): `rowL1Norm`, `rowL1Weight`, `rowEquilibrate`, `rowEquilibrateVec`,
  `abs_rowEquilibrate_le_one`, `rowL1Norm_rowEquilibrate_eq_one`, `rowEquilibrate_mulVec_eq_iff`,
  `mulVec_injective_rowEquilibrate_iff`.
* Section 3.5, unnumbered displays following eq. (20): `minEigenvalue_add_smul_one`,
  `maxEigenvalue_add_smul_one`, `spectralCond_add_smul_one`, `tikhonovDampingParam`,
  `shifted_cond_ratio_eq`, `spectralCond_add_smul_one_le`, `spectralCond_add_smul_one_eq`,
  `gershgorinLower`, `gershgorinUpper`, `spectralCond_tikhonov_le_of_gershgorin`.

## Formalization notes

1. **Section 3.5 (sign of the off-diagonal sum in the Gershgorin lower eigenvalue estimate)**:
   In the unnumbered display following eq. (20), the lower eigenvalue estimate for $C = A^T A$ is
   written as $\lambda_{\min} = \max(0, \min_k (c_{kk} + \sum_{l \neq k} |c_{kl}|))$ with a `+`
   sign instead of `-`. Whenever $C$ has nonzero off-diagonal entries in its minimizing row, this
   expression overestimates $\lambda_{\min}(C)$ and therefore underestimates the Tikhonov damping
   parameter $\epsilon_{\min} = (\lambda_{\max} - \kappa_{\max}\lambda_{\min})/(\kappa_{\max} - 1)$.
   For the full-column-rank $3 \times 2$ design matrix
   `A = Matrix.of ![![1, 1], ![1, 0], ![0, 1]]`, the Gram matrix `C = Aᵀ * A = ![![2, 1], ![1, 2]]`
   is strictly positive definite with $\lambda_{\min}(C) = 1$, $\lambda_{\max}(C) = 3$, and
   $\kappa_2(C) = 3$; the paper's `+` formula produces $\lambda_{\min}^+ = 3 \not\le 1$
   (`exists_not_paperGershgorinLowerPlus_le_minEigenvalue`) and clamped damping
   $\max(0, (3 - 2 \cdot 3)/(2 - 1)) = 0$ for target $\kappa_{\max} = 2$, leaving the system
   unstabilized with $\kappa_2 = 3 > 2$, whereas the repaired `-`-signed Gershgorin bound gives
   $\lambda_{\min}^{\mathrm{G}} = 1$, $\epsilon_{\min} = 1 > 0$, and $\kappa_2(C + I) = 2 \le 2$
   (`exists_paperGershgorin_insufficient_damping` and `spectralCond_tikhonov_le_of_gershgorin`).
-/

@[expose] public section

namespace Papers.arxiv_2406_13872

open scoped Matrix

/-! ### 1. Matrix Row `ℓ¹`-Equilibration -/

section RowEquilibration

/-- Row `ℓ¹` norm `∑ l, |A k l|` of row `k` of a real matrix `A`. -/
noncomputable def rowL1Norm {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) : ℝ :=
  ∑ l : n, |A k l|

/-- Definitional unfolding of `rowL1Norm`. -/
theorem rowL1Norm_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) :
    rowL1Norm A k = ∑ l : n, |A k l| :=
  rfl

/-- Every row `ℓ¹` norm is nonnegative. -/
theorem rowL1Norm_nonneg {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) :
    0 ≤ rowL1Norm A k :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Every entry `|A k l|` is bounded above by the row `ℓ¹` norm `rowL1Norm A k`. -/
theorem abs_le_rowL1Norm {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) (l : n) :
    |A k l| ≤ rowL1Norm A k :=
  Finset.single_le_sum (fun j _ ↦ abs_nonneg (A k j)) (Finset.mem_univ l)

/-- The row `ℓ¹` norm `rowL1Norm A k` vanishes if and only if every entry in row `k` is zero. -/
theorem rowL1Norm_eq_zero_iff {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) :
    rowL1Norm A k = 0 ↔ ∀ l : n, A k l = 0 := by
  rw [rowL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg (A k j))]
  simp

/-- Inverse row `ℓ¹` equilibration weight `(rowL1Norm A k)⁻¹` for row `k` of `A`
(taking value `0` on zero rows). -/
noncomputable def rowL1Weight {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) : ℝ :=
  (rowL1Norm A k)⁻¹

/-- Definitional unfolding of `rowL1Weight`. -/
theorem rowL1Weight_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) :
    rowL1Weight A k = (rowL1Norm A k)⁻¹ :=
  rfl

/-- Every row `ℓ¹` equilibration weight is nonnegative. -/
theorem rowL1Weight_nonneg {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (k : m) :
    0 ≤ rowL1Weight A k :=
  inv_nonneg.mpr (rowL1Norm_nonneg A k)

/-- The row `ℓ¹` equilibration weight is strictly positive on every nonzero row. -/
theorem rowL1Weight_pos {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {k : m}
    (hk : rowL1Norm A k ≠ 0) :
    0 < rowL1Weight A k :=
  inv_pos.mpr (lt_of_le_of_ne (rowL1Norm_nonneg A k) hk.symm)

/-- The row `ℓ¹` equilibration weight is nonzero on every nonzero row. -/
theorem rowL1Weight_ne_zero {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {k : m}
    (hk : rowL1Norm A k ≠ 0) :
    rowL1Weight A k ≠ 0 :=
  inv_ne_zero hk

/-- Row `ℓ¹`-equilibrated matrix `Matrix.diagonal (rowL1Weight A) * A`, rescaling each row of `A`
by the reciprocal of its `ℓ¹` norm. -/
noncomputable def rowEquilibrate {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.diagonal (rowL1Weight A) * A

/-- Definitional unfolding of `rowEquilibrate`. -/
theorem rowEquilibrate_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) :
    rowEquilibrate A = Matrix.diagonal (rowL1Weight A) * A :=
  rfl

/-- Entrywise formula `(rowEquilibrate A) k l = rowL1Weight A k * A k l`. -/
@[simp, grind =]
theorem rowEquilibrate_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (k : m) (l : n) :
    rowEquilibrate A k l = rowL1Weight A k * A k l := by
  rw [rowEquilibrate_def, Matrix.diagonal_mul]

/-- Row `ℓ¹`-equilibrated right-hand side vector `k ↦ rowL1Weight A k * b k`. -/
noncomputable def rowEquilibrateVec {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) : m → ℝ :=
  fun k ↦ rowL1Weight A k * b k

/-- Definitional unfolding of `rowEquilibrateVec`. -/
theorem rowEquilibrateVec_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    rowEquilibrateVec A b = fun k ↦ rowL1Weight A k * b k :=
  rfl

/-- Coordinate evaluation `rowEquilibrateVec A b k = rowL1Weight A k * b k`. -/
@[simp, grind =]
theorem rowEquilibrateVec_apply {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (k : m) :
    rowEquilibrateVec A b k = rowL1Weight A k * b k :=
  rfl

/-- Every entry of the row `ℓ¹`-equilibrated matrix `rowEquilibrate A` has absolute value at most
`1` (including on zero rows, where the weight is `0`). -/
theorem abs_rowEquilibrate_le_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (k : m) (l : n) :
    |rowEquilibrate A k l| ≤ 1 := by
  rw [rowEquilibrate_apply, abs_mul, abs_of_nonneg (rowL1Weight_nonneg A k), rowL1Weight_def]
  rcases eq_or_lt_of_le (rowL1Norm_nonneg A k) with h0 | hpos
  · have hk : A k l = 0 := (rowL1Norm_eq_zero_iff A k).mp h0.symm l
    rw [hk, abs_zero, mul_zero]
    exact zero_le_one
  · rw [inv_mul_le_one₀ hpos]
    exact abs_le_rowL1Norm A k l

/-- Every nonzero row of `rowEquilibrate A` has unit `ℓ¹` norm. -/
theorem rowL1Norm_rowEquilibrate_eq_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} {k : m} (hk : rowL1Norm A k ≠ 0) :
    rowL1Norm (rowEquilibrate A) k = 1 := by
  simp only [rowL1Norm_def, rowEquilibrate_apply, abs_mul,
    abs_of_nonneg (rowL1Weight_nonneg A k), ← Finset.mul_sum]
  rw [← rowL1Norm_def, rowL1Weight_def, inv_mul_cancel₀ hk]

/-- Left multiplication by `rowEquilibrate A` rescales `A *ᵥ α` rowwise by `rowL1Weight A`. -/
theorem rowEquilibrate_mulVec {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) (α : n → ℝ) :
    rowEquilibrate A *ᵥ α = rowEquilibrateVec A (A *ᵥ α) := by
  rw [rowEquilibrate_def, ← Matrix.mulVec_mulVec]
  ext k
  rw [Matrix.mulVec_diagonal, rowEquilibrateVec_apply]

/-- When every row of `A` is nonzero, the equilibrated linear system
`rowEquilibrate A *ᵥ α = rowEquilibrateVec A b` has the exact same solutions as `A *ᵥ α = b`. -/
theorem rowEquilibrate_mulVec_eq_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ k : m, rowL1Norm A k ≠ 0) (α : n → ℝ) (b : m → ℝ) :
    rowEquilibrate A *ᵥ α = rowEquilibrateVec A b ↔ A *ᵥ α = b := by
  rw [rowEquilibrate_mulVec, funext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [rowEquilibrateVec_apply]
  exact mul_right_inj' (rowL1Weight_ne_zero (hA k))

/-- Row `ℓ¹`-equilibration preserves injectivity of `Matrix.mulVec` (full column rank) for every
matrix `A`, regardless of zero rows. -/
theorem mulVec_injective_rowEquilibrate_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) :
    Function.Injective (rowEquilibrate A).mulVec ↔ Function.Injective A.mulVec := by
  have hkernel : ∀ α₁ α₂ : n → ℝ,
      rowEquilibrate A *ᵥ α₁ = rowEquilibrate A *ᵥ α₂ ↔ A *ᵥ α₁ = A *ᵥ α₂ := by
    intro α₁ α₂
    rw [rowEquilibrate_mulVec, rowEquilibrate_mulVec, funext_iff, funext_iff]
    refine forall_congr' fun k ↦ ?_
    simp only [rowEquilibrateVec_apply]
    by_cases hk : rowL1Norm A k = 0
    · have hrow : ∀ l : n, A k l = 0 := (rowL1Norm_eq_zero_iff A k).mp hk
      have h1 : (A *ᵥ α₁) k = 0 := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hrow l, zero_mul]
      have h2 : (A *ᵥ α₂) k = 0 := by
        rw [Matrix.mulVec_apply_eq_sum]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [hrow l, zero_mul]
      rw [h1, h2, mul_zero]
    · exact mul_right_inj' (rowL1Weight_ne_zero hk)
  constructor
  · intro hinj α₁ α₂ h
    exact hinj ((hkernel α₁ α₂).mpr h)
  · intro hinj α₁ α₂ h
    exact hinj ((hkernel α₁ α₂).mp h)

end RowEquilibration

/-! ### 2. Tikhonov Regularization & Spectral Shift Calculus -/

section TikhonovStabilization

/-- Tikhonov-stabilized normal-equation matrix `Aᵀ * A + ε • 1` for damping parameter `ε : ℝ`. -/
noncomputable def tikhonovMatrixGram {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (ε : ℝ) : Matrix n n ℝ :=
  Aᵀ * A + ε • 1

/-- Definitional unfolding of `tikhonovMatrixGram`. -/
theorem tikhonovMatrixGram_def {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (ε : ℝ) :
    tikhonovMatrixGram A ε = Aᵀ * A + ε • 1 :=
  rfl

/-- Entrywise evaluation of `tikhonovMatrixGram`. -/
@[simp, grind =]
theorem tikhonovMatrixGram_apply {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (ε : ℝ) (i j : n) :
    tikhonovMatrixGram A ε i j = (Aᵀ * A) i j + ε * (1 : Matrix n n ℝ) i j :=
  rfl

/-- The Tikhonov-stabilized normal-equation matrix `tikhonovMatrixGram A ε` is symmetric for
every `ε : ℝ`. -/
theorem isSymm_tikhonovMatrixGram {m n : Type*} [Fintype m] [DecidableEq n]
    (A : Matrix m n ℝ) (ε : ℝ) :
    (tikhonovMatrixGram A ε).IsSymm := by
  rw [tikhonovMatrixGram_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- For every strictly positive damping parameter `0 < ε`, the Tikhonov-stabilized matrix
`Aᵀ * A + ε • 1` is symmetric positive definite. -/
theorem posDef_tikhonovMatrixGram {m n : Type*} [Fintype m] [Finite n] [DecidableEq n]
    (A : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    (tikhonovMatrixGram A ε).PosDef := by
  rw [tikhonovMatrixGram_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    Matrix.posDef_conjTranspose_mul_self_add_smul_one A hε

/-- For every strictly positive damping parameter `0 < ε`, the Tikhonov-stabilized matrix
`Aᵀ * A + ε • 1` is nonsingular (`IsUnit`). -/
theorem isUnit_tikhonovMatrixGram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (tikhonovMatrixGram A ε) := by
  rw [tikhonovMatrixGram_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
    Matrix.isUnit_conjTranspose_mul_self_add_smul_one A hε

/-- For `0 < ε`, `tikhonovMatrixGram A ε *ᵥ α = rhs` holds if and only if
`α = (tikhonovMatrixGram A ε)⁻¹ *ᵥ rhs`. -/
theorem tikhonov_solve_eq_inv_mulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) (α rhs : n → ℝ) :
    tikhonovMatrixGram A ε *ᵥ α = rhs ↔ α = (tikhonovMatrixGram A ε)⁻¹ *ᵥ rhs := by
  have hdet : IsUnit (tikhonovMatrixGram A ε).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_tikhonovMatrixGram A hε)
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- For every `0 < ε` and right-hand side `rhs : n → ℝ`, the stabilized normal system
`tikhonovMatrixGram A ε *ᵥ α = rhs` admits a unique solution
`α = (tikhonovMatrixGram A ε)⁻¹ *ᵥ rhs`. -/
theorem existsUnique_tikhonov_solve {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) (rhs : n → ℝ) :
    ∃! α : n → ℝ, tikhonovMatrixGram A ε *ᵥ α = rhs := by
  refine ⟨(tikhonovMatrixGram A ε)⁻¹ *ᵥ rhs,
    (tikhonov_solve_eq_inv_mulVec A hε _ rhs).mpr rfl, fun α hα ↦ ?_⟩
  exact (tikhonov_solve_eq_inv_mulVec A hε α rhs).mp hα

/-- Relation between the Tikhonov regularized operator `A.tikhonovMatrix ε` and the stabilized
Gram inverse `(tikhonovMatrixGram A ε)⁻¹ *ᵥ (Aᵀ *ᵥ b)`. -/
theorem tikhonovMatrix_mulVec_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (ε : ℝ) (b : m → ℝ) :
    A.tikhonovMatrix ε *ᵥ b = (tikhonovMatrixGram A ε)⁻¹ *ᵥ (Aᵀ *ᵥ b) := by
  rw [Matrix.tikhonovMatrix_def, tikhonovMatrixGram_def, Matrix.mulVec_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]

/-- For `0 < ε`, `A.tikhonovMatrix ε *ᵥ b` is the unique solution to the stabilized normal
equations `(Aᵀ * A + ε • 1) *ᵥ α = Aᵀ *ᵥ b`. -/
theorem tikhonovMatrixGram_mulVec_tikhonovMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) (b : m → ℝ) :
    tikhonovMatrixGram A ε *ᵥ (A.tikhonovMatrix ε *ᵥ b) = Aᵀ *ᵥ b := by
  rw [tikhonovMatrix_mulVec_eq]
  exact (tikhonov_solve_eq_inv_mulVec A hε _ (Aᵀ *ᵥ b)).mpr rfl

/-- Adding a real scalar multiple `ε • 1` of the identity preserves matrix symmetry. -/
theorem isSymm_add_smul_one {n : Type*} [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.IsSymm) (ε : ℝ) :
    (C + ε • (1 : Matrix n n ℝ)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, hC.eq, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- Shifting a real symmetric matrix `C` by `ε • 1` shifts its smallest eigenvalue by `ε`:
`λ_min(C + ε • 1) = λ_min(C) + ε`. -/
theorem minEigenvalue_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) (ε : ℝ) :
    (isSymm_add_smul_one hC ε).minEigenvalue = hC.minEigenvalue + ε := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hC.exists_unit_eigenvector_minEigenvalue
    have h := (isSymm_add_smul_one hC ε).minEigenvalue_mul_dotProduct_le v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one,
      mul_one, mul_one] at h
    exact h
  · refine (isSymm_add_smul_one hC ε).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, add_mul]
    exact add_le_add (hC.minEigenvalue_mul_dotProduct_le c) le_rfl

/-- Shifting a real symmetric matrix `C` by `ε • 1` shifts its largest eigenvalue by `ε`:
`λ_max(C + ε • 1) = λ_max(C) + ε`. -/
theorem maxEigenvalue_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) (ε : ℝ) :
    (isSymm_add_smul_one hC ε).maxEigenvalue = hC.maxEigenvalue + ε := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_add_smul_one hC ε).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, add_mul]
    exact add_le_add (hC.dotProduct_mulVec_le_maxEigenvalue_mul c) le_rfl
  · obtain ⟨v, hv1, heig⟩ := hC.exists_unit_eigenvector_maxEigenvalue
    have h := (isSymm_add_smul_one hC ε).dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one,
      mul_one, mul_one] at h
    exact h

/-- Adding a strictly positive scalar multiple `ε • 1` (`0 < ε`) to a real positive semidefinite
matrix yields a positive definite matrix. -/
theorem posDef_add_smul_one {n : Type*} [DecidableEq n] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (C + ε • (1 : Matrix n n ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hC (Matrix.PosDef.one.smul hε)

private lemma isSymm_minEigenvalue_eq_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {C : Matrix n n ℝ} (hC : C.IsHermitian) :
    hC.isSymm.minEigenvalue = hC.minEigenvalue := by
  rw [Matrix.IsSymm.minEigenvalue_def, Matrix.IsHermitian.minEigenvalue_eq_sInf_range]
  congr 1

private lemma isSymm_maxEigenvalue_eq_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {C : Matrix n n ℝ} (hC : C.IsHermitian) :
    hC.isSymm.maxEigenvalue = hC.maxEigenvalue := by
  rw [Matrix.IsSymm.maxEigenvalue_def, Matrix.IsHermitian.maxEigenvalue_eq_sSup_range]
  congr 1

private lemma posSemidef_isSymm_minEigenvalue_nonneg {n : Type*} [Fintype n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    0 ≤ hC.isHermitian.isSymm.minEigenvalue := by
  refine hC.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
  rw [zero_mul]
  simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg c

/-- Exact spectral condition number of a shifted real positive semidefinite matrix `C + ε • 1`
for `0 < ε`: `κ₂(C + ε • 1) = (λ_max(C) + ε) / (λ_min(C) + ε)`. -/
theorem spectralCond_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (posDef_add_smul_one hC hε).spectralCond =
      (hC.isHermitian.isSymm.maxEigenvalue + ε) /
        (hC.isHermitian.isSymm.minEigenvalue + ε) := by
  rw [Matrix.PosDef.spectralCond_def,
    minEigenvalue_add_smul_one hC.isHermitian.isSymm ε,
    maxEigenvalue_add_smul_one hC.isHermitian.isSymm ε]

/-- Minimum Tikhonov damping parameter `(lmax - kmax * lmin) / (kmax - 1)` needed to bring
the shifted condition ratio `(lmax + ε) / (lmin + ε)` down to target bound `kmax`. -/
noncomputable def tikhonovDampingParam (lmin lmax kmax : ℝ) : ℝ :=
  (lmax - kmax * lmin) / (kmax - 1)

/-- Definitional unfolding of `tikhonovDampingParam`. -/
theorem tikhonovDampingParam_def (lmin lmax kmax : ℝ) :
    tikhonovDampingParam lmin lmax kmax = (lmax - kmax * lmin) / (kmax - 1) :=
  rfl

/-- Positivity of `tikhonovDampingParam`: when `1 < kmax` and `kmax * lmin < lmax`, the
required damping parameter is strictly positive. -/
theorem tikhonovDampingParam_pos {lmin lmax kmax : ℝ} (hk : 1 < kmax)
    (hlt : kmax * lmin < lmax) :
    0 < tikhonovDampingParam lmin lmax kmax :=
  div_pos (sub_pos.mpr hlt) (sub_pos.mpr hk)

/-- Monotonicity of `tikhonovDampingParam`: decreasing the lower eigenvalue estimate `lmin` or
increasing the upper eigenvalue estimate `lmax` increases the required damping parameter when
`1 < kmax`. -/
theorem tikhonovDampingParam_le_tikhonovDampingParam {lmin₁ lmax₁ lmin₂ lmax₂ kmax : ℝ}
    (hk : 1 < kmax) (hl : lmin₂ ≤ lmin₁) (hu : lmax₁ ≤ lmax₂) :
    tikhonovDampingParam lmin₁ lmax₁ kmax ≤ tikhonovDampingParam lmin₂ lmax₂ kmax := by
  rw [tikhonovDampingParam_def, tikhonovDampingParam_def]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hk).le
  have hmul : kmax * lmin₂ ≤ kmax * lmin₁ := mul_le_mul_of_nonneg_left hl (by linarith)
  linarith

/-- Exact shifted condition ratio identity: for `kmax ≠ 1` and `lmin ≠ lmax`, setting
`ε = tikhonovDampingParam lmin lmax kmax` yields `(lmax + ε) / (lmin + ε) = kmax`. -/
theorem shifted_cond_ratio_eq {lmin lmax kmax : ℝ} (hk : kmax ≠ 1) (hl : lmin ≠ lmax) :
    (lmax + tikhonovDampingParam lmin lmax kmax) /
      (lmin + tikhonovDampingParam lmin lmax kmax) = kmax := by
  rw [tikhonovDampingParam_def]
  have hk1 : kmax - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hl1 : lmax - lmin ≠ 0 := sub_ne_zero.mpr hl.symm
  have hnum : lmax + (lmax - kmax * lmin) / (kmax - 1) =
      kmax * (lmax - lmin) / (kmax - 1) := by
    field_simp
    ring
  have hden : lmin + (lmax - kmax * lmin) / (kmax - 1) =
      (lmax - lmin) / (kmax - 1) := by
    field_simp
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hk1, mul_div_cancel_right₀ _ hl1]

/-- Any positive damping `ε` at least `tikhonovDampingParam λ_min(C) λ_max(C) kmax` bounds the
spectral condition number of `C + ε • 1` by `kmax`. -/
theorem spectralCond_add_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {kmax ε : ℝ} (hk : 1 < kmax) (hε : 0 < ε)
    (hdamp : tikhonovDampingParam
      hC.isHermitian.isSymm.minEigenvalue hC.isHermitian.isSymm.maxEigenvalue kmax ≤ ε) :
    (posDef_add_smul_one hC hε).spectralCond ≤ kmax := by
  rw [spectralCond_add_smul_one hC hε]
  have hden : 0 < hC.isHermitian.isSymm.minEigenvalue + ε :=
    add_pos_of_nonneg_of_pos (posSemidef_isSymm_minEigenvalue_nonneg hC) hε
  rw [div_le_iff₀ hden]
  rw [tikhonovDampingParam_def, div_le_iff₀ (sub_pos.mpr hk)] at hdamp
  linarith

/-- When `1 < kmax` and `kmax * λ_min(C) < λ_max(C)`, choosing the exact damping parameter
`ε = tikhonovDampingParam λ_min(C) λ_max(C) kmax` achieves `κ₂(C + ε • 1) = kmax`. -/
theorem spectralCond_add_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {kmax : ℝ} (hk : 1 < kmax)
    (hlt : kmax * hC.isHermitian.isSymm.minEigenvalue <
      hC.isHermitian.isSymm.maxEigenvalue) :
    (posDef_add_smul_one hC (tikhonovDampingParam_pos hk hlt)).spectralCond = kmax := by
  rw [spectralCond_add_smul_one hC (tikhonovDampingParam_pos hk hlt)]
  have hmin_nonneg : 0 ≤ hC.isHermitian.isSymm.minEigenvalue :=
    posSemidef_isSymm_minEigenvalue_nonneg hC
  have hmin_lt_max :
      hC.isHermitian.isSymm.minEigenvalue < hC.isHermitian.isSymm.maxEigenvalue := by
    nlinarith
  exact shifted_cond_ratio_eq hk.ne' hmin_lt_max.ne

end TikhonovStabilization

/-! ### 3. Signed Gershgorin Spectral Bounds & Counterexample -/

section GershgorinAndCounterexample

/-- Nonnegative signed Gershgorin lower eigenvalue bound
`max 0 (inf'_k (C k k - C.offDiagRowSum k))` for a real square matrix `C`. -/
noncomputable def gershgorinLower {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Matrix n n ℝ) : ℝ :=
  max 0 (Finset.univ.inf' Finset.univ_nonempty fun k ↦ C k k - C.offDiagRowSum k)

/-- Definitional unfolding of `gershgorinLower`. -/
theorem gershgorinLower_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Matrix n n ℝ) :
    gershgorinLower C =
      max 0 (Finset.univ.inf' Finset.univ_nonempty fun k ↦ C k k - C.offDiagRowSum k) :=
  rfl

/-- Signed Gershgorin upper eigenvalue bound `sup'_k (C k k + C.offDiagRowSum k)` for a real
square matrix `C`. -/
noncomputable def gershgorinUpper {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Matrix n n ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ C k k + C.offDiagRowSum k

/-- Definitional unfolding of `gershgorinUpper`. -/
theorem gershgorinUpper_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Matrix n n ℝ) :
    gershgorinUpper C =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ C k k + C.offDiagRowSum k :=
  rfl

/-- The nonnegative signed Gershgorin lower bound `gershgorinLower C` is nonnegative. -/
theorem gershgorinLower_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Matrix n n ℝ) :
    0 ≤ gershgorinLower C :=
  le_max_left 0 _

/-- For every real positive semidefinite matrix `C`, `gershgorinLower C ≤ λ_min(C)`. -/
theorem gershgorinLower_le_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    gershgorinLower C ≤ hC.isHermitian.isSymm.minEigenvalue := by
  rw [gershgorinLower_def, isSymm_minEigenvalue_eq_isHermitian hC.isHermitian]
  refine max_le ?_ ?_
  · rw [← isSymm_minEigenvalue_eq_isHermitian hC.isHermitian]
    exact posSemidef_isSymm_minEigenvalue_nonneg hC
  · simpa only [RCLike.re_to_real] using
      hC.isHermitian.inf'_diag_sub_offDiagRowSum_le_minEigenvalue

/-- For every real positive semidefinite matrix `C`, `λ_max(C) ≤ gershgorinUpper C`. -/
theorem maxEigenvalue_le_gershgorinUpper {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) :
    hC.isHermitian.isSymm.maxEigenvalue ≤ gershgorinUpper C := by
  rw [gershgorinUpper_def, isSymm_maxEigenvalue_eq_isHermitian hC.isHermitian]
  simpa only [RCLike.re_to_real] using
    hC.isHermitian.maxEigenvalue_le_sup'_diag_add_offDiagRowSum

/-- **Repaired Gershgorin spectral conditioning bound for Tikhonov-stabilized LSQD systems.**
For any `A : Matrix m n ℝ`, target condition bound `1 < kmax`, and damping `0 < ε` satisfying
`tikhonovDampingParam (gershgorinLower (Aᵀ * A)) (gershgorinUpper (Aᵀ * A)) kmax ≤ ε`, the
stabilized normal matrix `Aᵀ * A + ε • 1` has spectral condition number at most `kmax`. -/
theorem spectralCond_tikhonov_le_of_gershgorin {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n ℝ) {kmax ε : ℝ} (hk : 1 < kmax) (hε : 0 < ε)
    (hdamp : tikhonovDampingParam (gershgorinLower (Aᵀ * A)) (gershgorinUpper (Aᵀ * A)) kmax ≤
      ε) :
    (posDef_tikhonovMatrixGram A hε).spectralCond ≤ kmax := by
  have hC : (Aᵀ * A).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hdamp_eig : tikhonovDampingParam
      hC.isHermitian.isSymm.minEigenvalue hC.isHermitian.isSymm.maxEigenvalue kmax ≤ ε :=
    (tikhonovDampingParam_le_tikhonovDampingParam hk
      (gershgorinLower_le_minEigenvalue hC)
      (maxEigenvalue_le_gershgorinUpper hC)).trans hdamp
  exact spectralCond_add_smul_one_le hC hk hε hdamp_eig

/-- Erroneous Gershgorin lower eigenvalue estimate `max 0 (inf'_k (C k k + C.offDiagRowSum k))`
using `+` instead of `-` for the off-diagonal row sum. -/
noncomputable def paperGershgorinLowerPlus {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Matrix n n ℝ) : ℝ :=
  max 0 (Finset.univ.inf' Finset.univ_nonempty fun k ↦ C k k + C.offDiagRowSum k)

/-- Definitional unfolding of `paperGershgorinLowerPlus`. -/
theorem paperGershgorinLowerPlus_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (C : Matrix n n ℝ) :
    paperGershgorinLowerPlus C =
      max 0 (Finset.univ.inf' Finset.univ_nonempty fun k ↦ C k k + C.offDiagRowSum k) :=
  rfl

/-- Explicit full-column-rank `3 × 2` design matrix `[[1, 1], [1, 0], [0, 1]]` whose Gram matrix
`Aᵀ * A = [[2, 1], [1, 2]]` refutes the `+`-signed Gershgorin lower bound. -/
def counterexampleDesignMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1], ![1, 0], ![0, 1]]

private lemma counterexampleDesignMatrix_mulVec_apply (x : Fin 2 → ℝ) :
    (counterexampleDesignMatrix *ᵥ x) 0 = x 0 + x 1 ∧
      (counterexampleDesignMatrix *ᵥ x) 1 = x 0 ∧
      (counterexampleDesignMatrix *ᵥ x) 2 = x 1 := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, counterexampleDesignMatrix]

private lemma mulVec_injective_counterexampleDesignMatrix :
    Function.Injective counterexampleDesignMatrix.mulVec := by
  intro x y hxy
  have hx := counterexampleDesignMatrix_mulVec_apply x
  have hy := counterexampleDesignMatrix_mulVec_apply y
  have h1 : x 0 = y 0 := by rw [← hx.2.1, ← hy.2.1, hxy]
  have h2 : x 1 = y 1 := by rw [← hx.2.2, ← hy.2.2, hxy]
  ext i
  fin_cases i
  · exact h1
  · exact h2

private lemma counterexampleGram_eq :
    counterexampleDesignMatrixᵀ * counterexampleDesignMatrix =
      Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, counterexampleDesignMatrix] <;> norm_num

private lemma dotProduct_fin_two (v w : Fin 2 → ℝ) :
    v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 :=
  Fin.sum_univ_two _

private lemma counterexampleGram_quad (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((counterexampleDesignMatrixᵀ * counterexampleDesignMatrix) *ᵥ x) =
      2 * x 0 ^ 2 + 2 * x 0 * x 1 + 2 * x 1 ^ 2 := by
  rw [counterexampleGram_eq, dotProduct_fin_two, Matrix.mulVec_apply_eq_sum,
    Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma posDef_counterexampleGram :
    (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [star_trivial, counterexampleGram_quad]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    have hsum : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hsq : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
    linarith

private lemma minEigenvalue_counterexampleGram :
    posDef_counterexampleGram.isHermitian.isSymm.minEigenvalue = 1 := by
  refine le_antisymm ?_ ?_
  · let v : Fin 2 → ℝ := ![1, -1]
    have hv1 : v ⬝ᵥ v = 2 := by
      rw [dotProduct_fin_two]
      simp [v]
      norm_num
    have hquad :
        v ⬝ᵥ ((counterexampleDesignMatrixᵀ * counterexampleDesignMatrix) *ᵥ v) = 2 := by
      rw [counterexampleGram_quad]
      simp [v]
    have hle := posDef_counterexampleGram.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v
    rw [hv1, hquad] at hle
    linarith
  · refine posDef_counterexampleGram.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le
      fun c ↦ ?_
    rw [counterexampleGram_quad, dotProduct_fin_two]
    have hsq : 0 ≤ (c 0 + c 1) ^ 2 := sq_nonneg _
    linarith

private lemma maxEigenvalue_counterexampleGram :
    posDef_counterexampleGram.isHermitian.isSymm.maxEigenvalue = 3 := by
  refine le_antisymm ?_ ?_
  · refine posDef_counterexampleGram.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct
      fun c ↦ ?_
    rw [counterexampleGram_quad, dotProduct_fin_two]
    have hsq : 0 ≤ (c 0 - c 1) ^ 2 := sq_nonneg _
    linarith
  · let v : Fin 2 → ℝ := ![1, 1]
    have hv1 : v ⬝ᵥ v = 2 := by
      rw [dotProduct_fin_two]
      simp [v]
      norm_num
    have hquad :
        v ⬝ᵥ ((counterexampleDesignMatrixᵀ * counterexampleDesignMatrix) *ᵥ v) = 6 := by
      rw [counterexampleGram_quad]
      simp [v]
      norm_num
    have hle :=
      posDef_counterexampleGram.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [hv1, hquad] at hle
    linarith

private lemma offDiagRowSum_counterexampleGram (k : Fin 2) :
    (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix).offDiagRowSum k = 1 := by
  rw [Matrix.offDiagRowSum_def]
  fin_cases k <;> dsimp
  · have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [herase, Finset.sum_singleton, counterexampleGram_eq]
    simp
  · have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase, Finset.sum_singleton, counterexampleGram_eq]
    simp

private lemma inf'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · exact le_min (Finset.inf'_le f (Finset.mem_univ 0)) (Finset.inf'_le f (Finset.mem_univ 1))
  · refine Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1))

private lemma gershgorinLower_counterexampleGram :
    gershgorinLower (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix) = 1 := by
  rw [gershgorinLower_def, inf'_fin_two, offDiagRowSum_counterexampleGram 0,
    offDiagRowSum_counterexampleGram 1, counterexampleGram_eq]
  simp
  norm_num

private lemma gershgorinUpper_counterexampleGram :
    gershgorinUpper (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix) = 3 := by
  rw [gershgorinUpper_def, sup'_fin_two, offDiagRowSum_counterexampleGram 0,
    offDiagRowSum_counterexampleGram 1, counterexampleGram_eq]
  simp
  norm_num

private lemma paperGershgorinLowerPlus_counterexampleGram :
    paperGershgorinLowerPlus (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix) = 3 := by
  rw [paperGershgorinLowerPlus_def, inf'_fin_two, offDiagRowSum_counterexampleGram 0,
    offDiagRowSum_counterexampleGram 1, counterexampleGram_eq]
  simp
  norm_num

/-- Explicit counterexample showing that the `+`-signed Gershgorin estimate
`paperGershgorinLowerPlus` fails to lower-bound `λ_min(Aᵀ * A)` even for a full-column-rank
`3 × 2` matrix `A` with positive definite `Aᵀ * A`: here `λ_min(Aᵀ * A) = 1` and
`gershgorinLower (Aᵀ * A) = 1`, whereas `paperGershgorinLowerPlus (Aᵀ * A) = 3`. -/
theorem exists_not_paperGershgorinLowerPlus_le_minEigenvalue :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (hC : (Aᵀ * A).PosDef),
      Function.Injective A.mulVec ∧
      hC.isHermitian.isSymm.minEigenvalue = 1 ∧
      gershgorinLower (Aᵀ * A) = 1 ∧
      paperGershgorinLowerPlus (Aᵀ * A) = 3 ∧
      ¬ (paperGershgorinLowerPlus (Aᵀ * A) ≤ hC.isHermitian.isSymm.minEigenvalue) := by
  refine ⟨counterexampleDesignMatrix, posDef_counterexampleGram,
    mulVec_injective_counterexampleDesignMatrix, minEigenvalue_counterexampleGram,
    gershgorinLower_counterexampleGram, paperGershgorinLowerPlus_counterexampleGram, ?_⟩
  rw [paperGershgorinLowerPlus_counterexampleGram, minEigenvalue_counterexampleGram]
  norm_num

/-- Explicit counterexample showing that using `paperGershgorinLowerPlus` in the Tikhonov
damping formula fails to enforce target conditioning `κ_max = 2` on the full-rank `3 × 2` matrix
`A`: the unstabilized condition number is `κ₂(Aᵀ * A) = 3 > 2`, the `+`-signed formula yields
clamped damping `max 0 (tikhonovDampingParam 3 3 2) = 0` (leaving `κ₂ = 3 > 2`), whereas the
repaired signed Gershgorin formula yields `ε = 1 > 0` and `κ₂(Aᵀ * A + 1 • 1) = 2 ≤ 2`. -/
theorem exists_paperGershgorin_insufficient_damping :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (hC : (Aᵀ * A).PosDef),
      Function.Injective A.mulVec ∧
      hC.spectralCond = 3 ∧
      max 0 (tikhonovDampingParam
        (paperGershgorinLowerPlus (Aᵀ * A)) (gershgorinUpper (Aᵀ * A)) 2) = 0 ∧
      ∃ hε : 0 < tikhonovDampingParam (gershgorinLower (Aᵀ * A)) (gershgorinUpper (Aᵀ * A)) 2,
        tikhonovDampingParam (gershgorinLower (Aᵀ * A)) (gershgorinUpper (Aᵀ * A)) 2 = 1 ∧
        (posDef_tikhonovMatrixGram A hε).spectralCond = 2 := by
  refine ⟨counterexampleDesignMatrix, posDef_counterexampleGram,
    mulVec_injective_counterexampleDesignMatrix, ?_, ?_, ?_⟩
  · rw [Matrix.PosDef.spectralCond_def, maxEigenvalue_counterexampleGram,
      minEigenvalue_counterexampleGram]
    norm_num
  · rw [paperGershgorinLowerPlus_counterexampleGram, gershgorinUpper_counterexampleGram,
      tikhonovDampingParam_def]
    norm_num
  · have hdamp_eq : tikhonovDampingParam
        (gershgorinLower (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix))
        (gershgorinUpper (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix)) 2 = 1 := by
      rw [gershgorinLower_counterexampleGram, gershgorinUpper_counterexampleGram,
        tikhonovDampingParam_def]
      norm_num
    have hε : 0 < tikhonovDampingParam
        (gershgorinLower (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix))
        (gershgorinUpper (counterexampleDesignMatrixᵀ * counterexampleDesignMatrix)) 2 := by
      linarith
    refine ⟨hε, hdamp_eq, ?_⟩
    have hcond : (posDef_tikhonovMatrixGram counterexampleDesignMatrix hε).spectralCond =
        (posDef_add_smul_one posDef_counterexampleGram.posSemidef hε).spectralCond := rfl
    rw [hcond, spectralCond_add_smul_one posDef_counterexampleGram.posSemidef hε,
      maxEigenvalue_counterexampleGram, minEigenvalue_counterexampleGram, hdamp_eq]
    norm_num

end GershgorinAndCounterexample

end Papers.arxiv_2406_13872
