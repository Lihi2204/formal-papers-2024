module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Lu, "Low-Rank Approximation,
   Adaptation, and Other Tales", arXiv:2408.05883 (v1), https://arxiv.org/abs/2408.05883.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2408_05883.HadamardDecomposition

/-!
# Rank-One and Masked Low-Rank Hadamard Decomposition

This module formalizes Subsections 4.1 ("Rank-One Update") and 4.2 ("Missing Entries", including
Algorithm 5) of Section 4 of Jun Lu, *Low-Rank Approximation,
Adaptation, and Other Tales* (`arXiv:2408.05883v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_05883.hadamardColGradD₁`, `Papers.arxiv_2408_05883.hadamardColGradD₂`,
  `Papers.arxiv_2408_05883.hadamardRowGradC₁`, `Papers.arxiv_2408_05883.hadamardRowGradC₂`,
  `Papers.arxiv_2408_05883.hadamardColGradD₁_eq_sub`,
  `Papers.arxiv_2408_05883.col_hadamardGradD₁`,
  `Papers.arxiv_2408_05883.col_hadamardGradD₂`,
  `Papers.arxiv_2408_05883.row_hadamardGradC₁`,
  `Papers.arxiv_2408_05883.row_hadamardGradC₂`: rank-one column and row gradients matching the
  full matrix gradients.
* `Papers.arxiv_2408_05883.hadamardMaskedLoss`,
  `Papers.arxiv_2408_05883.hadamardMaskedColLoss`,
  `Papers.arxiv_2408_05883.hadamardMaskedRowLoss`,
  `Papers.arxiv_2408_05883.hadamardMaskedLoss_indicator_col`,
  `Papers.arxiv_2408_05883.hadamardMaskedLoss_indicator_row`: Hadamard-masked reconstruction loss
  and its column-wise and row-wise decompositions.
* `Papers.arxiv_2408_05883.hadamardMaskedColGradD₁`,
  `Papers.arxiv_2408_05883.hadamardMaskedColGradD₂`,
  `Papers.arxiv_2408_05883.hadamardMaskedRowGradC₁`,
  `Papers.arxiv_2408_05883.hadamardMaskedRowGradC₂`,
  `Papers.arxiv_2408_05883.hadamardMaskedGDStep`,
  `Papers.arxiv_2408_05883.exists_hadamardMaskedGDStep_strict_descent`,
  `Papers.arxiv_2408_05883.exists_hadamardMaskedGDStep_strict_descent_witness`: submatrix
  missing-entry gradients, indicator-vector equivalences, perturbation laws, Algorithm 5 strict
  descent, and partial-mask non-vacuity witness.

## Source correspondence

Corresponds to Subsections 4.1 and 4.2 (`\label{equation:hada_rkone1}`–
`\label{equation:hada_rkone4}`, Algorithm 5 `\label{alg:ad_hadamad_missen}`, lines 1101–1166) of
`low_adaptation_approx.tex`.
-/

public section

namespace Papers.arxiv_2408_05883

open Matrix WithLp
open scoped Matrix.Norms.Frobenius

variable {m n k : Type*}

/-! ### Private Frobenius and Euclidean norm helpers -/

private theorem frobenius_norm_sq_eq [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity

private theorem trace_transpose_mul_eq_sum [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    (Aᵀ * B).trace = ∑ i : m, ∑ j : n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobenius_norm_sq_eq_trace_transpose_mul [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq, trace_transpose_mul_eq_sum]; simp [sq]

private theorem frobenius_norm_add_sq [Fintype m] [Fintype n] (E D : Matrix m n ℝ) :
    ‖E + D‖ ^ 2 = ‖E‖ ^ 2 + 2 * (Eᵀ * D).trace + ‖D‖ ^ 2 := by
  simp_rw [frobenius_norm_sq_eq_trace_transpose_mul]
  have htr : (Dᵀ * E).trace = (Eᵀ * D).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr]; ring

private theorem frobenius_norm_sub_sq [Fintype m] [Fintype n] (E D : Matrix m n ℝ) :
    ‖E - D‖ ^ 2 = ‖E‖ ^ 2 - 2 * (Eᵀ * D).trace + ‖D‖ ^ 2 := by
  rw [sub_eq_add_neg, frobenius_norm_add_sq, Matrix.mul_neg, Matrix.trace_neg, norm_neg]; ring

private theorem toLp_norm_sq_eq [Fintype m] (v : m → ℝ) :
    ‖toLp 2 v‖ ^ 2 = ∑ i : m, (v i) ^ 2 := by
  simpa using EuclideanSpace.real_norm_sq_eq (toLp 2 v)

private theorem frobenius_norm_hadamard_sq_le [Fintype m] [Fintype n] (X Y : Matrix m n ℝ) :
    ‖X ⊙ Y‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Matrix.hadamard_apply, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg (Y i j')) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (Y i' j'))
      (Finset.mem_univ i))

private theorem frobenius_norm_mul_sq_le [Fintype m] [Fintype k] [Fintype n]
    (X : Matrix m k ℝ) (Y : Matrix k n ℝ) : ‖X * Y‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq]
  have hY : (∑ r : k, ∑ j : n, Y r j ^ 2) = ∑ j : n, ∑ r : k, Y r j ^ 2 := Finset.sum_comm
  rw [hY, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa [Matrix.mul_apply] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ X i r) (fun r ↦ Y r j)

private theorem frobenius_norm_sub_smul_sq_le [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) {η : ℝ} (hη₁ : η ≤ 1) (hη₀ : 0 ≤ η) :
    ‖X - η • Y‖ ^ 2 ≤ 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
  have h0 : 0 ≤ ‖X + η • Y‖ ^ 2 := sq_nonneg _
  have hadd := frobenius_norm_add_sq X (η • Y)
  have hsub := frobenius_norm_sub_sq X (η • Y)
  have hsmul : ‖η • Y‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  linarith

/-! ### Rank-one column/row updates and missing-entry gradients -/

/-- Column gradient $2 C_1^\top (((C_1 d_{1,j}) \odot a_{2,j} - a_j) \odot a_{2,j})$. -/
def hadamardColGradD₁ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    k → ℝ := (2 : ℝ) • (C₁ᵀ *ᵥ (((C₁ *ᵥ D₁.col j) * (C₂ * D₂).col j - A.col j) * (C₂ * D₂).col j))

private theorem hadamardColGradD₁_def [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardColGradD₁ A C₁ D₁ C₂ D₂ j =
      (2 : ℝ) • (C₁ᵀ *ᵥ (((C₁ *ᵥ D₁.col j) * (C₂ * D₂).col j - A.col j) *
        (C₂ * D₂).col j)) := by rfl

/-- Expanded two-term form of `hadamardColGradD₁`. -/
theorem hadamardColGradD₁_eq_sub [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardColGradD₁ A C₁ D₁ C₂ D₂ j =
      (2 : ℝ) • (C₁ᵀ *ᵥ ((C₁ *ᵥ D₁.col j) * (C₂ * D₂).col j * (C₂ * D₂).col j)) -
        (2 : ℝ) • (C₁ᵀ *ᵥ (A.col j * (C₂ * D₂).col j)) := by
  rw [hadamardColGradD₁_def, ← smul_sub, ← Matrix.mulVec_sub]; congr 2; ext i; simp [sub_mul]

/-- Column $j$ of `hadamardGradD₁` equals `hadamardColGradD₁`. -/
theorem col_hadamardGradD₁ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    (hadamardGradD₁ A C₁ D₁ C₂ D₂).col j = hadamardColGradD₁ A C₁ D₁ C₂ D₂ j := by
  ext l; rw [Matrix.col_apply, hadamardGradD₁_apply, hadamardColGradD₁_def]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, hadamardResidual_apply, Matrix.mulVec, dotProduct, Pi.mul_apply,
    Pi.sub_apply, Matrix.col_apply]

/-- Column gradient $\nabla_{d_{2,j}} L$ with respect to column $j$ of $D_2$. -/
def hadamardColGradD₂ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    k → ℝ := (2 : ℝ) • (C₂ᵀ *ᵥ (((C₁ * D₁).col j * (C₂ *ᵥ D₂.col j) - A.col j) * (C₁ * D₁).col j))

private theorem hadamardColGradD₂_def [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardColGradD₂ A C₁ D₁ C₂ D₂ j =
      (2 : ℝ) • (C₂ᵀ *ᵥ (((C₁ * D₁).col j * (C₂ *ᵥ D₂.col j) - A.col j) *
        (C₁ * D₁).col j)) := by rfl

/-- Column $j$ of `hadamardGradD₂` equals `hadamardColGradD₂`. -/
theorem col_hadamardGradD₂ [Fintype m] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    (hadamardGradD₂ A C₁ D₁ C₂ D₂).col j = hadamardColGradD₂ A C₁ D₁ C₂ D₂ j := by
  ext l; rw [Matrix.col_apply, hadamardGradD₂_apply, hadamardColGradD₂_def]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, hadamardResidual_apply, Matrix.mulVec, dotProduct, Pi.mul_apply,
    Pi.sub_apply, Matrix.col_apply]

/-- Row gradient $2 D_1 (((D_1^\top c_{1,i}) \odot b_{2,i} - b_i) \odot b_{2,i})$. -/
def hadamardRowGradC₁ [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    k → ℝ := (2 : ℝ) • (D₁ *ᵥ (((D₁ᵀ *ᵥ C₁.row i) * (C₂ * D₂).row i - A.row i) * (C₂ * D₂).row i))

private theorem hadamardRowGradC₁_def [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    hadamardRowGradC₁ A C₁ D₁ C₂ D₂ i =
      (2 : ℝ) • (D₁ *ᵥ (((D₁ᵀ *ᵥ C₁.row i) * (C₂ * D₂).row i - A.row i) *
        (C₂ * D₂).row i)) := by rfl

/-- Row $i$ of `hadamardGradC₁` equals `hadamardRowGradC₁`. -/
theorem row_hadamardGradC₁ [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    (hadamardGradC₁ A C₁ D₁ C₂ D₂).row i = hadamardRowGradC₁ A C₁ D₁ C₂ D₂ i := by
  ext l; rw [Matrix.row_apply, hadamardGradC₁_apply, hadamardRowGradC₁_def]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, hadamardResidual_apply, Matrix.mulVec, dotProduct,
    Pi.mul_apply, Pi.sub_apply, Matrix.row_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : (∑ r : k, D₁ r j * C₁ i r) = ∑ r : k, C₁ i r * D₁ r j :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hcomm]; ring

/-- Row gradient $\nabla_{c_{2,i}} L$ with respect to row $i$ of $C_2$. -/
def hadamardRowGradC₂ [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    k → ℝ := (2 : ℝ) • (D₂ *ᵥ (((C₁ * D₁).row i * (D₂ᵀ *ᵥ C₂.row i) - A.row i) * (C₁ * D₁).row i))

private theorem hadamardRowGradC₂_def [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    hadamardRowGradC₂ A C₁ D₁ C₂ D₂ i =
      (2 : ℝ) • (D₂ *ᵥ (((C₁ * D₁).row i * (D₂ᵀ *ᵥ C₂.row i) - A.row i) *
        (C₁ * D₁).row i)) := by rfl

/-- Row $i$ of `hadamardGradC₂` equals `hadamardRowGradC₂`. -/
theorem row_hadamardGradC₂ [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    (hadamardGradC₂ A C₁ D₁ C₂ D₂).row i = hadamardRowGradC₂ A C₁ D₁ C₂ D₂ i := by
  ext l; rw [Matrix.row_apply, hadamardGradC₂_apply, hadamardRowGradC₂_def]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply, hadamardResidual_apply, Matrix.mulVec, dotProduct,
    Pi.mul_apply, Pi.sub_apply, Matrix.row_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : (∑ r : k, D₂ r j * C₂ i r) = ∑ r : k, C₂ i r * D₂ r j :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hcomm]; ring

/-- Hadamard-masked reconstruction loss $\|M \odot ((C_1 D_1) \odot (C_2 D_2) - A)\|_F^2$. -/
noncomputable def hadamardMaskedLoss [Fintype m] [Fintype n] [Fintype k]
    (M A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) : ℝ := ‖M ⊙ ((C₁ * D₁) ⊙ (C₂ * D₂) - A)‖ ^ 2

theorem hadamardMaskedLoss_def [Fintype m] [Fintype n] [Fintype k]
    (M A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardMaskedLoss M A C₁ D₁ C₂ D₂ = ‖M ⊙ ((C₁ * D₁) ⊙ (C₂ * D₂) - A)‖ ^ 2 := by rfl

/-- When the mask $M$ is all ones, `hadamardMaskedLoss` reduces to `hadamardDecompLoss`. -/
theorem hadamardMaskedLoss_ones [Fintype m] [Fintype n] [Fintype k] (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardMaskedLoss (Matrix.of fun _ _ ↦ (1 : ℝ)) A C₁ D₁ C₂ D₂ =
      hadamardDecompLoss A C₁ D₁ C₂ D₂ := by
  rw [hadamardMaskedLoss_def, hadamardDecompLoss_def]; congr 2; ext; simp

/-- Nonnegativity of `hadamardMaskedLoss`. -/
theorem hadamardMaskedLoss_nonneg [Fintype m] [Fintype n] [Fintype k] (M A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    0 ≤ hadamardMaskedLoss M A C₁ D₁ C₂ D₂ := by
  rw [hadamardMaskedLoss_def]; positivity

/-- Observed-entry reconstruction loss for column $j$ over observed row subset $o \subseteq m$. -/
def hadamardMaskedColLoss [Fintype k]
    (A : Matrix m n ℝ) (C₁ C₂ : Matrix m k ℝ) (o : Finset m) (j : n) (d₁ d₂ : k → ℝ) : ℝ :=
  ∑ i ∈ o, ((C₁ *ᵥ d₁) i * (C₂ *ᵥ d₂) i - A i j) ^ 2

theorem hadamardMaskedColLoss_def [Fintype k]
    (A : Matrix m n ℝ) (C₁ C₂ : Matrix m k ℝ) (o : Finset m) (j : n) (d₁ d₂ : k → ℝ) :
    hadamardMaskedColLoss A C₁ C₂ o j d₁ d₂ =
      ∑ i ∈ o, ((C₁ *ᵥ d₁) i * (C₂ *ᵥ d₂) i - A i j) ^ 2 := by rfl

/-- Observed-entry reconstruction loss for row $i$ over observed column subset $p \subseteq n$. -/
def hadamardMaskedRowLoss [Fintype k]
    (A : Matrix m n ℝ) (D₁ D₂ : Matrix k n ℝ) (p : Finset n) (i : m) (c₁ c₂ : k → ℝ) : ℝ :=
  ∑ j ∈ p, ((D₁ᵀ *ᵥ c₁) j * (D₂ᵀ *ᵥ c₂) j - A i j) ^ 2

theorem hadamardMaskedRowLoss_def [Fintype k]
    (A : Matrix m n ℝ) (D₁ D₂ : Matrix k n ℝ) (p : Finset n) (i : m) (c₁ c₂ : k → ℝ) :
    hadamardMaskedRowLoss A D₁ D₂ p i c₁ c₂ =
      ∑ j ∈ p, ((D₁ᵀ *ᵥ c₁) j * (D₂ᵀ *ᵥ c₂) j - A i j) ^ 2 := by rfl

/-- Transpose duality between `hadamardMaskedRowLoss` and `hadamardMaskedColLoss`. -/
theorem hadamardMaskedRowLoss_eq_colLoss_transpose [Fintype k]
    (A : Matrix m n ℝ) (D₁ D₂ : Matrix k n ℝ) (p : Finset n) (i : m) (c₁ c₂ : k → ℝ) :
    hadamardMaskedRowLoss A D₁ D₂ p i c₁ c₂ = hadamardMaskedColLoss Aᵀ D₁ᵀ D₂ᵀ p i c₁ c₂ := by rfl

/-- For the column-indicator mask $M_{ij} = \mathbf{1}_{i \in o_j}$, `hadamardMaskedLoss` equals the
sum of `hadamardMaskedColLoss` across columns $j \in n$. -/
theorem hadamardMaskedLoss_indicator_col [Fintype m] [Fintype n] [Fintype k] [DecidableEq m]
    (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardMaskedLoss (Matrix.of fun i j ↦ if i ∈ o j then (1 : ℝ) else 0) A C₁ D₁ C₂ D₂ =
      ∑ j : n, hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁.col j) (D₂.col j) := by
  rw [hadamardMaskedLoss_def, frobenius_norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hadamardMaskedColLoss_def, ← Finset.sum_subset (Finset.subset_univ (o j))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : (C₁ *ᵥ D₁.col j) i = (C₁ * D₁) i j := by rfl
    have h2 : (C₂ *ᵥ D₂.col j) i = (C₂ * D₂) i j := by rfl
    simp [hi, h1, h2]
  · intro i _ hi; simp [hi]

/-- For the row-indicator mask $M_{ij} = \mathbf{1}_{j \in p_i}$, `hadamardMaskedLoss` equals the
sum of `hadamardMaskedRowLoss` across rows $i \in m$. -/
theorem hadamardMaskedLoss_indicator_row [Fintype m] [Fintype n] [Fintype k] [DecidableEq n]
    (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    hadamardMaskedLoss (Matrix.of fun i j ↦ if j ∈ p i then (1 : ℝ) else 0) A C₁ D₁ C₂ D₂ =
      ∑ i : m, hadamardMaskedRowLoss A D₁ D₂ (p i) i (C₁.row i) (C₂.row i) := by
  rw [hadamardMaskedLoss_def, frobenius_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hadamardMaskedRowLoss_def, ← Finset.sum_subset (Finset.subset_univ (p i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have h1 : (D₁ᵀ *ᵥ C₁.row i) j = (C₁ * D₁) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    have h2 : (D₂ᵀ *ᵥ C₂.row i) j = (C₂ * D₂) i j := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    simp [hj, h1, h2]
  · intro j _ hj; simp [hj]

/-- Submatrix masked column gradient $\nabla_{d_{1,j}} L$ on observed rows $o_j \subseteq m$. -/
def hadamardMaskedColGradD₁ [Fintype k] (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    k → ℝ :=
  let C₁o : Matrix (o j) k ℝ := C₁.submatrix (Subtype.val : o j → m) id
  let a₂o : o j → ℝ := fun i ↦ (C₂ * D₂) i.1 j
  (2 : ℝ) • (C₁oᵀ *ᵥ (((C₁o *ᵥ D₁.col j) * a₂o - fun i ↦ A i.1 j) * a₂o))

private theorem hadamardMaskedColGradD₁_def [Fintype k] (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j =
      (let C₁o : Matrix (o j) k ℝ := C₁.submatrix (Subtype.val : o j → m) id
       let a₂o : o j → ℝ := fun i ↦ (C₂ * D₂) i.1 j
       (2 : ℝ) • (C₁oᵀ *ᵥ (((C₁o *ᵥ D₁.col j) * a₂o - fun i ↦ A i.1 j) * a₂o))) := by rfl

/-- Submatrix masked column gradient $\nabla_{d_{2,j}} L$ on observed rows $o_j \subseteq m$. -/
def hadamardMaskedColGradD₂ [Fintype k] (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    k → ℝ :=
  let C₂o : Matrix (o j) k ℝ := C₂.submatrix (Subtype.val : o j → m) id
  let a₁o : o j → ℝ := fun i ↦ (C₁ * D₁) i.1 j
  (2 : ℝ) • (C₂oᵀ *ᵥ ((a₁o * (C₂o *ᵥ D₂.col j) - fun i ↦ A i.1 j) * a₁o))

private theorem hadamardMaskedColGradD₂_def [Fintype k] (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardMaskedColGradD₂ o A C₁ D₁ C₂ D₂ j =
      (let C₂o : Matrix (o j) k ℝ := C₂.submatrix (Subtype.val : o j → m) id
       let a₁o : o j → ℝ := fun i ↦ (C₁ * D₁) i.1 j
       (2 : ℝ) • (C₂oᵀ *ᵥ ((a₁o * (C₂o *ᵥ D₂.col j) - fun i ↦ A i.1 j) * a₁o))) := by rfl

/-- Submatrix masked row gradient $\nabla_{c_{1,i}} L$ on observed columns $p_i \subseteq n$. -/
def hadamardMaskedRowGradC₁ [Fintype k] (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    k → ℝ :=
  let D₁p : Matrix k (p i) ℝ := D₁.submatrix id (Subtype.val : p i → n)
  let b₂p : p i → ℝ := fun j ↦ (C₂ * D₂) i j.1
  (2 : ℝ) • (D₁p *ᵥ (((D₁pᵀ *ᵥ C₁.row i) * b₂p - fun j ↦ A i j.1) * b₂p))

private theorem hadamardMaskedRowGradC₁_def [Fintype k] (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    hadamardMaskedRowGradC₁ p A C₁ D₁ C₂ D₂ i =
      (let D₁p : Matrix k (p i) ℝ := D₁.submatrix id (Subtype.val : p i → n)
       let b₂p : p i → ℝ := fun j ↦ (C₂ * D₂) i j.1
       (2 : ℝ) • (D₁p *ᵥ (((D₁pᵀ *ᵥ C₁.row i) * b₂p - fun j ↦ A i j.1) * b₂p))) := by rfl

/-- Submatrix masked row gradient $\nabla_{c_{2,i}} L$ on observed columns $p_i \subseteq n$. -/
def hadamardMaskedRowGradC₂ [Fintype k] (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    k → ℝ :=
  let D₂p : Matrix k (p i) ℝ := D₂.submatrix id (Subtype.val : p i → n)
  let b₁p : p i → ℝ := fun j ↦ (C₁ * D₁) i j.1
  (2 : ℝ) • (D₂p *ᵥ ((b₁p * (D₂pᵀ *ᵥ C₂.row i) - fun j ↦ A i j.1) * b₁p))

private theorem hadamardMaskedRowGradC₂_def [Fintype k] (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    hadamardMaskedRowGradC₂ p A C₁ D₁ C₂ D₂ i =
      (let D₂p : Matrix k (p i) ℝ := D₂.submatrix id (Subtype.val : p i → n)
       let b₁p : p i → ℝ := fun j ↦ (C₁ * D₁) i j.1
       (2 : ℝ) • (D₂p *ᵥ ((b₁p * (D₂pᵀ *ᵥ C₂.row i) - fun j ↦ A i j.1) * b₁p))) := by rfl

/-- Equivalence of `hadamardMaskedColGradD₁` with the $\{0,1\}^m$ indicator-vector formulation. -/
theorem hadamardMaskedColGradD₁_eq_indicator [Fintype m] [Fintype k] [DecidableEq m]
    (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j =
      (2 : ℝ) • (C₁ᵀ *ᵥ ((fun i ↦ if i ∈ o j then (1 : ℝ) else 0) *
        (((C₁ *ᵥ D₁.col j) * (C₂ * D₂).col j - A.col j) * (C₂ * D₂).col j))) := by
  ext l; simp only [hadamardMaskedColGradD₁_def, Pi.smul_apply, smul_eq_mul]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Pi.mul_apply, Pi.sub_apply, Matrix.col_apply]
  rw [Finset.univ_eq_attach, Finset.sum_attach (o j) (fun i ↦
    C₁ i l * (((∑ r, C₁ i r * D₁ r j) * (C₂ * D₂) i j - A i j) * (C₂ * D₂) i j)),
    ← Finset.sum_subset (Finset.subset_univ (o j))]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · intro i _ hi; simp [hi]

/-- Equivalence of `hadamardMaskedColGradD₂` with the $\{0,1\}^m$ indicator-vector formulation. -/
theorem hadamardMaskedColGradD₂_eq_indicator [Fintype m] [Fintype k] [DecidableEq m]
    (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardMaskedColGradD₂ o A C₁ D₁ C₂ D₂ j =
      (2 : ℝ) • (C₂ᵀ *ᵥ ((fun i ↦ if i ∈ o j then (1 : ℝ) else 0) *
        (((C₁ * D₁).col j * (C₂ *ᵥ D₂.col j) - A.col j) * (C₁ * D₁).col j))) := by
  ext l; simp only [hadamardMaskedColGradD₂_def, Pi.smul_apply, smul_eq_mul]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Pi.mul_apply, Pi.sub_apply, Matrix.col_apply]
  rw [Finset.univ_eq_attach, Finset.sum_attach (o j) (fun i ↦
    C₂ i l * (((C₁ * D₁) i j * (∑ r, C₂ i r * D₂ r j) - A i j) * (C₁ * D₁) i j)),
    ← Finset.sum_subset (Finset.subset_univ (o j))]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · intro i _ hi; simp [hi]

/-- Equivalence of `hadamardMaskedRowGradC₁` with the $\{0,1\}^n$ indicator-vector formulation. -/
theorem hadamardMaskedRowGradC₁_eq_indicator [Fintype n] [Fintype k] [DecidableEq n]
    (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    hadamardMaskedRowGradC₁ p A C₁ D₁ C₂ D₂ i =
      (2 : ℝ) • (D₁ *ᵥ ((fun j ↦ if j ∈ p i then (1 : ℝ) else 0) *
        (((D₁ᵀ *ᵥ C₁.row i) * (C₂ * D₂).row i - A.row i) * (C₂ * D₂).row i))) := by
  ext l; simp only [hadamardMaskedRowGradC₁_def, Pi.smul_apply, smul_eq_mul]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Pi.mul_apply, Pi.sub_apply, Matrix.row_apply]
  rw [Finset.univ_eq_attach, Finset.sum_attach (p i) (fun j ↦
    D₁ l j * (((∑ r, D₁ r j * C₁ i r) * (C₂ * D₂) i j - A i j) * (C₂ * D₂) i j)),
    ← Finset.sum_subset (Finset.subset_univ (p i))]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  · intro j _ hj; simp [hj]

/-- Equivalence of `hadamardMaskedRowGradC₂` with the $\{0,1\}^n$ indicator-vector formulation. -/
theorem hadamardMaskedRowGradC₂_eq_indicator [Fintype n] [Fintype k] [DecidableEq n]
    (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (i : m) :
    hadamardMaskedRowGradC₂ p A C₁ D₁ C₂ D₂ i =
      (2 : ℝ) • (D₂ *ᵥ ((fun j ↦ if j ∈ p i then (1 : ℝ) else 0) *
        (((C₁ * D₁).row i * (D₂ᵀ *ᵥ C₂.row i) - A.row i) * (C₁ * D₁).row i))) := by
  ext l; simp only [hadamardMaskedRowGradC₂_def, Pi.smul_apply, smul_eq_mul]
  congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Pi.mul_apply, Pi.sub_apply, Matrix.row_apply]
  rw [Finset.univ_eq_attach, Finset.sum_attach (p i) (fun j ↦
    D₂ l j * (((C₁ * D₁) i j * (∑ r, D₂ r j * C₂ i r) - A i j) * (C₁ * D₁) i j)),
    ← Finset.sum_subset (Finset.subset_univ (p i))]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  · intro j _ hj; simp [hj]

private theorem hadamardMaskedColGradD₂_eq_D₁ [Fintype k] (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) :
    hadamardMaskedColGradD₂ o A C₁ D₁ C₂ D₂ j = hadamardMaskedColGradD₁ o A C₂ D₂ C₁ D₁ j := by
  ext l
  simp only [hadamardMaskedColGradD₂_def, hadamardMaskedColGradD₁_def, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Pi.mul_apply, Pi.sub_apply, Matrix.col_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm ((C₁ * D₁) i.1 j)]

private theorem hadamardMaskedRowGradC₁_eq_colGradD₁ [Fintype k] (p : m → Finset n)
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ)
    (D₂ : Matrix k n ℝ) (i : m) :
    hadamardMaskedRowGradC₁ p A C₁ D₁ C₂ D₂ i =
      hadamardMaskedColGradD₁ p Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ i := by
  ext l
  simp only [hadamardMaskedRowGradC₁_def, hadamardMaskedColGradD₁_def, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Pi.mul_apply, Pi.sub_apply, Matrix.row_apply, Matrix.col_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (∑ r : k, D₁ r j.1 * C₁ i r) = ∑ r : k, C₁ i r * D₁ r j.1 :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have h2 : (D₂ᵀ * C₂ᵀ) j.1 i = (C₂ * D₂) i j.1 := by
    simp [Matrix.mul_apply, mul_comm]
  rw [h1, h2]

private theorem hadamardMaskedRowGradC₂_eq_colGradD₁ [Fintype k] (p : m → Finset n)
    (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ)
    (D₂ : Matrix k n ℝ) (i : m) :
    hadamardMaskedRowGradC₂ p A C₁ D₁ C₂ D₂ i =
      hadamardMaskedColGradD₁ p Aᵀ D₂ᵀ C₂ᵀ D₁ᵀ C₁ᵀ i := by
  ext l
  simp only [hadamardMaskedRowGradC₂_def, hadamardMaskedColGradD₁_def, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, Pi.mul_apply, Pi.sub_apply, Matrix.row_apply, Matrix.col_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (∑ r : k, D₂ r j.1 * C₂ i r) = ∑ r : k, C₂ i r * D₂ r j.1 :=
    Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have h2 : (D₁ᵀ * C₁ᵀ) j.1 i = (C₁ * D₁) i j.1 := by
    simp [Matrix.mul_apply, mul_comm]
  rw [h1, h2, mul_comm ((C₁ * D₁) i j.1)]

/-- Second-order perturbation identity for `hadamardMaskedColLoss` in $d_{1,j} + \Delta d_1$. -/
theorem hadamardMaskedColLoss_add_left [Fintype k] (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (j : n) (Δd₁ : k → ℝ) :
    hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁.col j + Δd₁) (D₂.col j) =
      hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁.col j) (D₂.col j) +
        hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j ⬝ᵥ Δd₁ +
        ‖toLp 2 (((C₁.submatrix (Subtype.val : o j → m) id) *ᵥ Δd₁) *
          fun i : o j ↦ (C₂ * D₂) i.1 j)‖ ^ 2 := by
  rw [hadamardMaskedColLoss_def, hadamardMaskedColLoss_def, ← Finset.sum_attach (o j),
    ← Finset.sum_attach (o j), ← Finset.univ_eq_attach, toLp_norm_sq_eq]
  have hgrad : hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j ⬝ᵥ Δd₁ =
      ∑ i : o j, 2 * (((C₁ *ᵥ D₁.col j) i.1 * (C₂ * D₂) i.1 j - A i.1 j) *
        (C₂ * D₂) i.1 j) * (C₁ *ᵥ Δd₁) i.1 := by
    rw [hadamardMaskedColGradD₁_def, smul_dotProduct, smul_eq_mul,
      ← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
      dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ((C₁.submatrix (Subtype.val : o j → m) id) *ᵥ D₁.col j) i =
        (C₁ *ᵥ D₁.col j) i.1 := rfl
    have h2 : ((C₁.submatrix (Subtype.val : o j → m) id) *ᵥ Δd₁) i = (C₁ *ᵥ Δd₁) i.1 := rfl
    simp only [Pi.mul_apply, Pi.sub_apply, h1, h2]; ring
  rw [hgrad, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : (C₁ *ᵥ (D₁.col j + Δd₁)) i.1 = (C₁ *ᵥ D₁.col j) i.1 + (C₁ *ᵥ Δd₁) i.1 := by
    rw [Matrix.mulVec_add]; rfl
  have hcol2 : (C₂ *ᵥ D₂.col j) i.1 = (C₂ * D₂) i.1 j := rfl
  have hsub : ((C₁.submatrix (Subtype.val : o j → m) id) *ᵥ Δd₁) i = (C₁ *ᵥ Δd₁) i.1 := rfl
  simp only [Pi.mul_apply, hadd, hcol2, hsub]; ring

/-- Second-order perturbation identity for `hadamardMaskedColLoss` in $d_{2,j} + \Delta d_2$. -/
theorem hadamardMaskedColLoss_add_right [Fintype k] (o : n → Finset m) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (j : n) (Δd₂ : k → ℝ) :
    hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁.col j) (D₂.col j + Δd₂) =
      hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁.col j) (D₂.col j) +
        hadamardMaskedColGradD₂ o A C₁ D₁ C₂ D₂ j ⬝ᵥ Δd₂ +
        ‖toLp 2 ((fun i : o j ↦ (C₁ * D₁) i.1 j) *
          ((C₂.submatrix (Subtype.val : o j → m) id) *ᵥ Δd₂))‖ ^ 2 := by
  have hcomm (u v : k → ℝ) : hadamardMaskedColLoss A C₁ C₂ (o j) j u v =
      hadamardMaskedColLoss A C₂ C₁ (o j) j v u := by
    rw [hadamardMaskedColLoss_def, hadamardMaskedColLoss_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm ((C₁ *ᵥ u) i)]
  rw [hcomm, hcomm (D₁.col j), hadamardMaskedColGradD₂_eq_D₁,
    mul_comm (fun i : o j ↦ (C₁ * D₁) i.1 j)]
  exact hadamardMaskedColLoss_add_left o A C₂ D₂ C₁ D₁ j Δd₂

/-- Second-order perturbation identity for `hadamardMaskedRowLoss` in $c_{1,i} + \Delta c_1$. -/
theorem hadamardMaskedRowLoss_add_left [Fintype k] (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (i : m) (Δc₁ : k → ℝ) :
    hadamardMaskedRowLoss A D₁ D₂ (p i) i (C₁.row i + Δc₁) (C₂.row i) =
      hadamardMaskedRowLoss A D₁ D₂ (p i) i (C₁.row i) (C₂.row i) +
        hadamardMaskedRowGradC₁ p A C₁ D₁ C₂ D₂ i ⬝ᵥ Δc₁ +
        ‖toLp 2 (((D₁.submatrix id (Subtype.val : p i → n))ᵀ *ᵥ Δc₁) *
          fun j : p i ↦ (C₂ * D₂) i j.1)‖ ^ 2 := by
  have h := hadamardMaskedColLoss_add_left p Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ i Δc₁
  have hq : (D₁ᵀ.submatrix (Subtype.val : p i → n) id *ᵥ Δc₁) *
        (fun j : p i ↦ (D₂ᵀ * C₂ᵀ) j.1 i) =
      ((D₁.submatrix id (Subtype.val : p i → n))ᵀ *ᵥ Δc₁) *
        fun j : p i ↦ (C₂ * D₂) i j.1 := by
    ext j; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  rw [← hadamardMaskedRowGradC₁_eq_colGradD₁, hq] at h
  exact h

/-- Second-order perturbation identity for `hadamardMaskedRowLoss` in $c_{2,i} + \Delta c_2$. -/
theorem hadamardMaskedRowLoss_add_right [Fintype k] (p : m → Finset n) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (i : m) (Δc₂ : k → ℝ) :
    hadamardMaskedRowLoss A D₁ D₂ (p i) i (C₁.row i) (C₂.row i + Δc₂) =
      hadamardMaskedRowLoss A D₁ D₂ (p i) i (C₁.row i) (C₂.row i) +
        hadamardMaskedRowGradC₂ p A C₁ D₁ C₂ D₂ i ⬝ᵥ Δc₂ +
        ‖toLp 2 ((fun j : p i ↦ (C₁ * D₁) i j.1) *
          ((D₂.submatrix id (Subtype.val : p i → n))ᵀ *ᵥ Δc₂))‖ ^ 2 := by
  have h := hadamardMaskedColLoss_add_right p Aᵀ D₁ᵀ C₁ᵀ D₂ᵀ C₂ᵀ i Δc₂
  have hq : (fun j : p i ↦ (D₁ᵀ * C₁ᵀ) j.1 i) *
        (D₂ᵀ.submatrix (Subtype.val : p i → n) id *ᵥ Δc₂) =
      (fun j : p i ↦ (C₁ * D₁) i j.1) *
        ((D₂.submatrix id (Subtype.val : p i → n))ᵀ *ᵥ Δc₂) := by
    ext j; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
  rw [hadamardMaskedColGradD₂_eq_D₁, ← hadamardMaskedRowGradC₂_eq_colGradD₁, hq] at h
  exact h

/-- One iteration of missing-entry alternating gradient descent updating columns of $(D_1, D_2)$
then rows of $(C_1, C_2)$ over observed index sets $(o, p)$. -/
def hadamardMaskedGDStep [Fintype k] (o : n → Finset m) (p : m → Finset n)
    (A : Matrix m n ℝ) (η : ℝ)
    (F : Matrix m k ℝ × Matrix k n ℝ × Matrix m k ℝ × Matrix k n ℝ) :
    Matrix m k ℝ × Matrix k n ℝ × Matrix m k ℝ × Matrix k n ℝ :=
  let (C₁, D₁, C₂, D₂) := F
  let D₁' : Matrix k n ℝ := Matrix.of fun l j ↦
    D₁ l j - η * hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j l
  let D₂' : Matrix k n ℝ := Matrix.of fun l j ↦
    D₂ l j - η * hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j l
  let C₁' : Matrix m k ℝ := Matrix.of fun i l ↦
    C₁ i l - η * hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i l
  let C₂' : Matrix m k ℝ := Matrix.of fun i l ↦
    C₂ i l - η * hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i l
  (C₁', D₁', C₂', D₂')

theorem hadamardMaskedGDStep_def [Fintype k] (o : n → Finset m) (p : m → Finset n)
    (A : Matrix m n ℝ) (η : ℝ)
    (F : Matrix m k ℝ × Matrix k n ℝ × Matrix m k ℝ × Matrix k n ℝ) :
    hadamardMaskedGDStep o p A η F =
      (let (C₁, D₁, C₂, D₂) := F
       let D₁' : Matrix k n ℝ := Matrix.of fun l j ↦
         D₁ l j - η * hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j l
       let D₂' : Matrix k n ℝ := Matrix.of fun l j ↦
         D₂ l j - η * hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j l
       let C₁' : Matrix m k ℝ := Matrix.of fun i l ↦
         C₁ i l - η * hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i l
       let C₂' : Matrix m k ℝ := Matrix.of fun i l ↦
         C₂ i l - η * hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i l
       (C₁', D₁', C₂', D₂')) := by rfl

private theorem hadamardMaskedColLoss_sub_smul_bound [Fintype m] [Fintype n] [Fintype k]
    (o : n → Finset m) (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) (j : n) {η : ℝ} (hη : 0 < η)
    (hη_le : η * (‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ 1 / 2) :
    hadamardMaskedColLoss A C₁ C₂ (o j) j
        (D₁.col j - η • hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j) (D₂.col j) ≤
      hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁.col j) (D₂.col j) -
        η / 2 * ‖toLp 2 (hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j)‖ ^ 2 := by
  set g := hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j
  have hexp := hadamardMaskedColLoss_add_left o A C₁ D₁ C₂ D₂ j (-(η • g))
  rw [← sub_eq_add_neg] at hexp
  have hdot : g ⬝ᵥ -(η • g) = -η * ‖toLp 2 g‖ ^ 2 := by
    rw [dotProduct_neg, dotProduct_smul, smul_eq_mul, toLp_norm_sq_eq]
    simp only [dotProduct, sq]; ring
  have hquad : ‖toLp 2 ((C₁.submatrix (Subtype.val : o j → m) id *ᵥ -(η • g)) *
        fun i : o j ↦ (C₂ * D₂) i.1 j)‖ ^ 2 =
      η ^ 2 * ‖toLp 2 ((C₁.submatrix (Subtype.val : o j → m) id *ᵥ g) *
        fun i : o j ↦ (C₂ * D₂) i.1 j)‖ ^ 2 := by
    rw [toLp_norm_sq_eq, toLp_norm_sq_eq, Matrix.mulVec_neg, Matrix.mulVec_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsub : ‖toLp 2 ((C₁.submatrix (Subtype.val : o j → m) id *ᵥ g) *
        fun i : o j ↦ (C₂ * D₂) i.1 j)‖ ^ 2 ≤
      ‖toLp 2 g‖ ^ 2 * (‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) := by
    rw [toLp_norm_sq_eq, toLp_norm_sq_eq, frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    calc ∑ i : o j, ((C₁.submatrix (Subtype.val : o j → m) id *ᵥ g) i * (C₂ * D₂) i.1 j) ^ 2
        ≤ ∑ i : o j, ((∑ r : k, C₁ i.1 r ^ 2) * ∑ r : k, g r ^ 2) *
            (∑ i' : m, ∑ j' : n, (C₂ * D₂) i' j' ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [mul_pow]
          refine mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)
          · simpa [Matrix.mulVec, dotProduct] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ C₁ i.1 r) g
          · exact (Finset.single_le_sum (fun j' _ ↦ sq_nonneg ((C₂ * D₂) i.1 j'))
              (Finset.mem_univ j)).trans (Finset.single_le_sum
              (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg ((C₂ * D₂) i' j'))
              (Finset.mem_univ i.1))
      _ = (∑ r : k, g r ^ 2) * ((∑ i : o j, ∑ r : k, C₁ i.1 r ^ 2) *
            ∑ i' : m, ∑ j' : n, (C₂ * D₂) i' j' ^ 2) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (∑ r : k, g r ^ 2) * ((∑ i : m, ∑ r : k, C₁ i r ^ 2) *
            ∑ i' : m, ∑ j' : n, (C₂ * D₂) i' j' ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          rw [Finset.univ_eq_attach, Finset.sum_attach (o j) fun i ↦ ∑ r : k, C₁ i r ^ 2]
          exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have hη_quad : η ^ 2 * ‖toLp 2 ((C₁.submatrix (Subtype.val : o j → m) id *ᵥ g) *
        fun i : o j ↦ (C₂ * D₂) i.1 j)‖ ^ 2 ≤ η / 2 * ‖toLp 2 g‖ ^ 2 := by
    calc η ^ 2 * _ ≤ η ^ 2 * (‖toLp 2 g‖ ^ 2 * (‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
      _ = η * (η * (‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2)) * ‖toLp 2 g‖ ^ 2 := by ring
      _ ≤ η * (1 / 2) * ‖toLp 2 g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le hη.le) (sq_nonneg _)
      _ = η / 2 * ‖toLp 2 g‖ ^ 2 := by ring
  rw [hdot, hquad] at hexp; linarith only [hexp, hη_quad]

private theorem norm_sq_indicator_matrix_gradD₁_le [Fintype m] [Fintype n] [Fintype k]
    (o : n → Finset m) (A : Matrix m n ℝ) (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ)
    (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ) :
    ‖Matrix.of (fun l j ↦ hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j l)‖ ^ 2 ≤
      4 * ((2 * (‖D₁‖ ^ 2 * ‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) + 2 * ‖A‖ ^ 2) *
        ‖C₂ * D₂‖ ^ 2) * ‖C₁‖ ^ 2 := by
  classical
  let M : Matrix m n ℝ := Matrix.of fun i j ↦ if i ∈ o j then (1 : ℝ) else 0
  have hG : Matrix.of (fun l j ↦ hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j l) =
      (2 : ℝ) • (C₁ᵀ * (M ⊙ (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)))) := by
    ext l j
    rw [Matrix.of_apply, hadamardMaskedColGradD₁_eq_indicator]
    simp [M, hadamardResidual_def, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hG, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  norm_num
  have h1 := frobenius_norm_mul_sq_le C₁ᵀ (M ⊙ (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)))
  rw [frobenius_norm_transpose] at h1
  have hM : ‖M ⊙ (hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂))‖ ^ 2 ≤
      ‖hadamardResidual A C₁ D₁ C₂ D₂ ⊙ (C₂ * D₂)‖ ^ 2 := by
    rw [frobenius_norm_sq_eq, frobenius_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [M, Matrix.hadamard_apply, Matrix.of_apply]
    split_ifs <;> simp [sq_nonneg]
  have h2 := frobenius_norm_hadamard_sq_le (hadamardResidual A C₁ D₁ C₂ D₂) (C₂ * D₂)
  have hres : ‖hadamardResidual A C₁ D₁ C₂ D₂‖ ^ 2 ≤
      2 * (‖D₁‖ ^ 2 * ‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) + 2 * ‖A‖ ^ 2 := by
    rw [hadamardResidual_def]
    have h0 := frobenius_norm_sub_smul_sq_le ((C₁ * D₁) ⊙ (C₂ * D₂)) A (η := 1)
      le_rfl zero_le_one
    simp only [one_smul] at h0
    have h3 : ‖(C₁ * D₁) ⊙ (C₂ * D₂)‖ ^ 2 ≤ ‖D₁‖ ^ 2 * ‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2 :=
      (frobenius_norm_hadamard_sq_le _ _).trans
        (mul_le_mul_of_nonneg_right
          ((frobenius_norm_mul_sq_le C₁ D₁).trans_eq (by ring)) (sq_nonneg _))
    linarith only [h0, h3]
  have h2' := hM.trans (h2.trans (mul_le_mul_of_nonneg_right hres (sq_nonneg _)))
  nlinarith [sq_nonneg ‖C₁‖]

/-- If `o` and `p` describe the same observed entry mask `i ∈ o j ↔ j ∈ p i` and at least one
masked column or row gradient is nonzero, then one sweep of Algorithm 5 (`hadamardMaskedGDStep`)
strictly decreases the observed reconstruction loss `hadamardMaskedLoss` for sufficiently small
step size `η > 0`. -/
theorem exists_hadamardMaskedGDStep_strict_descent [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] (o : n → Finset m) (p : m → Finset n)
    (hmask : ∀ i j, i ∈ o j ↔ j ∈ p i) (A : Matrix m n ℝ)
    (C₁ : Matrix m k ℝ) (D₁ : Matrix k n ℝ) (C₂ : Matrix m k ℝ) (D₂ : Matrix k n ℝ)
    (hne : (∃ j, hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j ≠ 0) ∨
      (∃ j, hadamardMaskedColGradD₂ o A C₁ D₁ C₂ D₂ j ≠ 0) ∨
      (∃ i, hadamardMaskedRowGradC₁ p A C₁ D₁ C₂ D₂ i ≠ 0) ∨
      (∃ i, hadamardMaskedRowGradC₂ p A C₁ D₁ C₂ D₂ i ≠ 0)) :
    ∃ η : ℝ, 0 < η ∧
      let M : Matrix m n ℝ := Matrix.of fun i j ↦ if i ∈ o j then (1 : ℝ) else 0
      let (C₁', D₁', C₂', D₂') := hadamardMaskedGDStep o p A η (C₁, D₁, C₂, D₂)
      hadamardMaskedLoss M A C₁' D₁' C₂' D₂' < hadamardMaskedLoss M A C₁ D₁ C₂ D₂ := by
  classical
  let M : Matrix m n ℝ := Matrix.of fun i j ↦ if i ∈ o j then (1 : ℝ) else 0
  let G₁ : Matrix k n ℝ := Matrix.of fun l j ↦ hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j l
  set B₁ : ℝ := 2 * ‖D₁‖ ^ 2 + 2 * ‖G₁‖ ^ 2
  set BG₂ : ℝ := 4 * ((2 * (‖D₂‖ ^ 2 * ‖C₂‖ ^ 2 * (‖C₁‖ ^ 2 * B₁)) + 2 * ‖A‖ ^ 2) *
    (‖C₁‖ ^ 2 * B₁)) * ‖C₂‖ ^ 2
  set B₂ : ℝ := 2 * ‖D₂‖ ^ 2 + 2 * BG₂
  set BG₃ : ℝ := 4 * ((2 * (‖C₁‖ ^ 2 * B₁ * (‖C₂‖ ^ 2 * B₂)) + 2 * ‖A‖ ^ 2) *
    (‖C₂‖ ^ 2 * B₂)) * B₁
  set B₃ : ℝ := 2 * ‖C₁‖ ^ 2 + 2 * BG₃
  set K : ℝ := max (‖C₁‖ ^ 2 * (‖C₂‖ ^ 2 * ‖D₂‖ ^ 2))
    (max (‖C₂‖ ^ 2 * (‖C₁‖ ^ 2 * B₁))
      (max (B₁ * (‖C₂‖ ^ 2 * B₂)) (B₂ * (B₃ * B₁))))
  have hB₁ : 0 ≤ B₁ := by positivity
  have hBG₂ : 0 ≤ BG₂ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hBG₃ : 0 ≤ BG₃ := by positivity
  have hB₃ : 0 ≤ B₃ := by positivity
  have hK : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  let η : ℝ := 1 / (2 * K + 2)
  have hη : 0 < η := by positivity
  have hη₁ : η ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith only [hK]
  let D₁' : Matrix k n ℝ := Matrix.of fun l j ↦
    D₁ l j - η * hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j l
  let D₂' : Matrix k n ℝ := Matrix.of fun l j ↦
    D₂ l j - η * hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j l
  let C₁' : Matrix m k ℝ := Matrix.of fun i l ↦
    C₁ i l - η * hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i l
  let C₂' : Matrix m k ℝ := Matrix.of fun i l ↦
    C₂ i l - η * hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i l
  have hD₁_eq : D₁' = D₁ - η • G₁ := by ext l j; rfl
  have hD₁' : ‖D₁'‖ ^ 2 ≤ B₁ := by
    rw [hD₁_eq]; exact frobenius_norm_sub_smul_sq_le _ _ hη₁ hη.le
  let G₂ : Matrix k n ℝ := Matrix.of fun l j ↦ hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j l
  have hG₂_eq : G₂ = Matrix.of fun l j ↦ hadamardMaskedColGradD₁ o A C₂ D₂ C₁ D₁' j l := by
    ext l j
    exact congrFun (hadamardMaskedColGradD₂_eq_D₁ o A C₁ D₁' C₂ D₂ j) l
  have hG₂_le : ‖G₂‖ ^ 2 ≤ BG₂ := by
    rw [hG₂_eq]
    refine (norm_sq_indicator_matrix_gradD₁_le o A C₂ D₂ C₁ D₁').trans ?_
    have h1 : ‖C₁ * D₁'‖ ^ 2 ≤ ‖C₁‖ ^ 2 * B₁ :=
      (frobenius_norm_mul_sq_le _ _).trans (mul_le_mul_of_nonneg_left hD₁' (sq_nonneg _))
    dsimp only [BG₂]; gcongr
  have hD₂' : ‖D₂'‖ ^ 2 ≤ B₂ := by
    have h := frobenius_norm_sub_smul_sq_le D₂ G₂ hη₁ hη.le
    rw [show D₂' = D₂ - η • G₂ from by ext l j; rfl]
    linarith only [h, hG₂_le]
  let G₃ : Matrix m k ℝ := Matrix.of fun i l ↦ hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i l
  have hG₃_eq : G₃ᵀ = Matrix.of fun l i ↦
      hadamardMaskedColGradD₁ p Aᵀ D₁'ᵀ C₁ᵀ D₂'ᵀ C₂ᵀ i l := by
    ext l i
    exact congrFun (hadamardMaskedRowGradC₁_eq_colGradD₁ p A C₁ D₁' C₂ D₂' i) l
  have hG₃_le : ‖G₃‖ ^ 2 ≤ BG₃ := by
    rw [← frobenius_norm_transpose G₃, hG₃_eq]
    refine (norm_sq_indicator_matrix_gradD₁_le p Aᵀ D₁'ᵀ C₁ᵀ D₂'ᵀ C₂ᵀ).trans ?_
    simp only [frobenius_norm_transpose]
    have hT : D₂'ᵀ * C₂ᵀ = (C₂ * D₂')ᵀ := (Matrix.transpose_mul C₂ D₂').symm
    rw [hT, frobenius_norm_transpose]
    have h1 : ‖C₂ * D₂'‖ ^ 2 ≤ ‖C₂‖ ^ 2 * B₂ :=
      (frobenius_norm_mul_sq_le _ _).trans (mul_le_mul_of_nonneg_left hD₂' (sq_nonneg _))
    dsimp only [BG₃]; gcongr
  have hC₁' : ‖C₁'‖ ^ 2 ≤ B₃ := by
    have h := frobenius_norm_sub_smul_sq_le C₁ G₃ hη₁ hη.le
    rw [show C₁' = C₁ - η • G₃ from by ext i l; rfl]
    linarith only [h, hG₃_le]
  have hK₁ : η * (‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖C₁‖ ^ 2 * ‖C₂ * D₂‖ ^ 2 ≤ K :=
      (mul_le_mul_of_nonneg_left (frobenius_norm_mul_sq_le _ _) (sq_nonneg _)).trans
        (le_max_left _ _)
    calc η * _ ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK]
  have hK₂ : η * (‖C₂‖ ^ 2 * ‖C₁ * D₁'‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖C₂‖ ^ 2 * ‖C₁ * D₁'‖ ^ 2 ≤ K :=
      (mul_le_mul_of_nonneg_left ((frobenius_norm_mul_sq_le _ _).trans
        (mul_le_mul_of_nonneg_left hD₁' (sq_nonneg _))) (sq_nonneg _)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    calc η * _ ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK]
  have hK₃ : η * (‖D₁'‖ ^ 2 * ‖C₂ * D₂'‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖D₁'‖ ^ 2 * ‖C₂ * D₂'‖ ^ 2 ≤ K :=
      (mul_le_mul hD₁' ((frobenius_norm_mul_sq_le _ _).trans
        (mul_le_mul_of_nonneg_left hD₂' (sq_nonneg _))) (sq_nonneg _) hB₁).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc η * _ ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK]
  have hK₄ : η * (‖D₂'‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2) ≤ 1 / 2 := by
    have hle : ‖D₂'‖ ^ 2 * ‖C₁' * D₁'‖ ^ 2 ≤ K :=
      (mul_le_mul hD₂' ((frobenius_norm_mul_sq_le _ _).trans
        (mul_le_mul hC₁' hD₁' (sq_nonneg _) hB₃)) (sq_nonneg _) hB₂).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc η * _ ≤ η * K := mul_le_mul_of_nonneg_left hle hη.le
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK]
  have hc₁ (j : n) : hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁'.col j) (D₂.col j) ≤
      hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁.col j) (D₂.col j) -
        η / 2 * ‖toLp 2 (hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j)‖ ^ 2 := by
    rw [show D₁'.col j = D₁.col j - η • hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j by
      ext l; rfl]
    exact hadamardMaskedColLoss_sub_smul_bound o A C₁ D₁ C₂ D₂ j hη hK₁
  have hc₂ (j : n) : hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁'.col j) (D₂'.col j) ≤
      hadamardMaskedColLoss A C₁ C₂ (o j) j (D₁'.col j) (D₂.col j) -
        η / 2 * ‖toLp 2 (hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j)‖ ^ 2 := by
    have hcomm (u v : k → ℝ) : hadamardMaskedColLoss A C₁ C₂ (o j) j u v =
        hadamardMaskedColLoss A C₂ C₁ (o j) j v u := by
      rw [hadamardMaskedColLoss_def, hadamardMaskedColLoss_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm ((C₁ *ᵥ u) i)]
    have hg := hadamardMaskedColGradD₂_eq_D₁ o A C₁ D₁' C₂ D₂ j
    rw [hcomm, hcomm (D₁'.col j), show D₂'.col j =
      D₂.col j - η • hadamardMaskedColGradD₁ o A C₂ D₂ C₁ D₁' j by
        ext l
        change D₂ l j - η * hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j l =
          D₂ l j - η * hadamardMaskedColGradD₁ o A C₂ D₂ C₁ D₁' j l
        rw [congrFun hg l], hg]
    exact hadamardMaskedColLoss_sub_smul_bound o A C₂ D₂ C₁ D₁' j hη hK₂
  have hr₁ (i : m) : hadamardMaskedRowLoss A D₁' D₂' (p i) i (C₁'.row i) (C₂.row i) ≤
      hadamardMaskedRowLoss A D₁' D₂' (p i) i (C₁.row i) (C₂.row i) -
        η / 2 * ‖toLp 2 (hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i)‖ ^ 2 := by
    have hg := hadamardMaskedRowGradC₁_eq_colGradD₁ p A C₁ D₁' C₂ D₂' i
    have h := hadamardMaskedColLoss_sub_smul_bound p Aᵀ D₁'ᵀ C₁ᵀ D₂'ᵀ C₂ᵀ i hη (by
      have hT : D₂'ᵀ * C₂ᵀ = (C₂ * D₂')ᵀ := (Matrix.transpose_mul C₂ D₂').symm
      rwa [frobenius_norm_transpose, hT, frobenius_norm_transpose])
    rw [← hg, show C₁ᵀ.col i - η • hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i =
      C₁'.row i by ext l; rfl] at h
    simpa only [hadamardMaskedRowLoss_eq_colLoss_transpose, Matrix.col_transpose] using h
  have hr₂ (i : m) : hadamardMaskedRowLoss A D₁' D₂' (p i) i (C₁'.row i) (C₂'.row i) ≤
      hadamardMaskedRowLoss A D₁' D₂' (p i) i (C₁'.row i) (C₂.row i) -
        η / 2 * ‖toLp 2 (hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i)‖ ^ 2 := by
    have hcomm (u v : k → ℝ) : hadamardMaskedRowLoss A D₁' D₂' (p i) i u v =
        hadamardMaskedRowLoss A D₂' D₁' (p i) i v u := by
      rw [hadamardMaskedRowLoss_def, hadamardMaskedRowLoss_def]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm ((D₁'ᵀ *ᵥ u) j)]
    have hg := hadamardMaskedRowGradC₂_eq_colGradD₁ p A C₁' D₁' C₂ D₂' i
    have h := hadamardMaskedColLoss_sub_smul_bound p Aᵀ D₂'ᵀ C₂ᵀ D₁'ᵀ C₁'ᵀ i hη (by
      have hT : D₁'ᵀ * C₁'ᵀ = (C₁' * D₁')ᵀ := (Matrix.transpose_mul C₁' D₁').symm
      rwa [frobenius_norm_transpose, hT, frobenius_norm_transpose])
    rw [← hg, show C₂ᵀ.col i - η • hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i =
      C₂'.row i by ext l; rfl] at h
    rw [hcomm, hcomm (C₁'.row i)]
    simpa only [hadamardMaskedRowLoss_eq_colLoss_transpose, Matrix.col_transpose] using h
  have hM_eq : M = Matrix.of fun i j ↦ if j ∈ p i then (1 : ℝ) else 0 := by
    ext i j; simp [M, hmask i j]
  have hs1 : hadamardMaskedLoss M A C₁ D₁' C₂ D₂ ≤ hadamardMaskedLoss M A C₁ D₁ C₂ D₂ -
      η / 2 * ∑ j : n, ‖toLp 2 (hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j)‖ ^ 2 := by
    rw [hadamardMaskedLoss_indicator_col, hadamardMaskedLoss_indicator_col,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hc₁ j
  have hs2 : hadamardMaskedLoss M A C₁ D₁' C₂ D₂' ≤ hadamardMaskedLoss M A C₁ D₁' C₂ D₂ -
      η / 2 * ∑ j : n, ‖toLp 2 (hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j)‖ ^ 2 := by
    rw [hadamardMaskedLoss_indicator_col, hadamardMaskedLoss_indicator_col,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hc₂ j
  have hs3 : hadamardMaskedLoss M A C₁' D₁' C₂ D₂' ≤ hadamardMaskedLoss M A C₁ D₁' C₂ D₂' -
      η / 2 * ∑ i : m, ‖toLp 2 (hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i)‖ ^ 2 := by
    rw [hM_eq, hadamardMaskedLoss_indicator_row, hadamardMaskedLoss_indicator_row,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hr₁ i
  have hs4 : hadamardMaskedLoss M A C₁' D₁' C₂' D₂' ≤ hadamardMaskedLoss M A C₁' D₁' C₂ D₂' -
      η / 2 * ∑ i : m, ‖toLp 2 (hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i)‖ ^ 2 := by
    rw [hM_eq, hadamardMaskedLoss_indicator_row, hadamardMaskedLoss_indicator_row,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hr₂ i
  have hn1 : 0 ≤ η / 2 * ∑ j : n, ‖toLp 2 (hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j)‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hn2 : 0 ≤ η / 2 * ∑ j : n, ‖toLp 2 (hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j)‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hn3 : 0 ≤ η / 2 * ∑ i : m, ‖toLp 2 (hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i)‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hn4 : 0 ≤ η / 2 * ∑ i : m, ‖toLp 2 (hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i)‖ ^ 2 :=
    mul_nonneg (half_pos hη).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨η, hη, ?_⟩
  change hadamardMaskedLoss M A C₁' D₁' C₂' D₂' < hadamardMaskedLoss M A C₁ D₁ C₂ D₂
  by_cases h1 : ∃ j, hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j ≠ 0
  · obtain ⟨j₀, hj₀⟩ := h1
    have hpos : 0 < η / 2 * ∑ j : n,
        ‖toLp 2 (hadamardMaskedColGradD₁ o A C₁ D₁ C₂ D₂ j)‖ ^ 2 :=
      mul_pos (half_pos hη) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨j₀, Finset.mem_univ _,
          sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hj₀ (congr_arg WithLp.ofLp h))⟩)
    linarith only [hs1, hs2, hs3, hs4, hpos, hn2, hn3, hn4]
  · push Not at h1
    have hD1eq : D₁' = D₁ := by ext l j; simp [D₁', h1 j]
    by_cases h2 : ∃ j, hadamardMaskedColGradD₂ o A C₁ D₁ C₂ D₂ j ≠ 0
    · obtain ⟨j₀, hj₀⟩ := h2
      have hpos : 0 < η / 2 * ∑ j : n,
          ‖toLp 2 (hadamardMaskedColGradD₂ o A C₁ D₁' C₂ D₂ j)‖ ^ 2 := by
        rw [hD1eq]
        exact mul_pos (half_pos hη) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ _,
            sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hj₀ (congr_arg WithLp.ofLp h))⟩)
      linarith only [hs1, hs2, hs3, hs4, hn1, hpos, hn3, hn4]
    · push Not at h2
      have hD2eq : D₂' = D₂ := by ext l j; simp [D₂', hD1eq, h2 j]
      by_cases h3 : ∃ i, hadamardMaskedRowGradC₁ p A C₁ D₁ C₂ D₂ i ≠ 0
      · obtain ⟨i₀, hi₀⟩ := h3
        have hpos : 0 < η / 2 * ∑ i : m,
            ‖toLp 2 (hadamardMaskedRowGradC₁ p A C₁ D₁' C₂ D₂' i)‖ ^ 2 := by
          rw [hD1eq, hD2eq]
          exact mul_pos (half_pos hη) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
            ⟨i₀, Finset.mem_univ _,
              sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hi₀ (congr_arg WithLp.ofLp h))⟩)
        linarith only [hs1, hs2, hs3, hs4, hn1, hn2, hpos, hn4]
      · push Not at h3
        have hC1eq : C₁' = C₁ := by ext i l; simp [C₁', hD1eq, hD2eq, h3 i]
        have h4 : ∃ i, hadamardMaskedRowGradC₂ p A C₁ D₁ C₂ D₂ i ≠ 0 := by
          rcases hne with ha | ha | ha | ha
          · obtain ⟨j, hj⟩ := ha; exact False.elim (hj (h1 j))
          · obtain ⟨j, hj⟩ := ha; exact False.elim (hj (h2 j))
          · obtain ⟨i, hi⟩ := ha; exact False.elim (hi (h3 i))
          · exact ha
        obtain ⟨i₀, hi₀⟩ := h4
        have hpos : 0 < η / 2 * ∑ i : m,
            ‖toLp 2 (hadamardMaskedRowGradC₂ p A C₁' D₁' C₂ D₂' i)‖ ^ 2 := by
          rw [hC1eq, hD1eq, hD2eq]
          exact mul_pos (half_pos hη) (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
            ⟨i₀, Finset.mem_univ _,
              sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hi₀ (congr_arg WithLp.ofLp h))⟩)
        linarith only [hs1, hs2, hs3, hs4, hn1, hn2, hn3, hpos]

/-- Non-vacuity witness for Algorithm 5 (`hadamardMaskedGDStep`) on a partial $2 \times 2$ mask
(observing diagonal entries only): `hadamardMaskedGDStep` strictly decreases
`hadamardMaskedLoss`. -/
theorem exists_hadamardMaskedGDStep_strict_descent_witness :
    ∃ (o : Fin 2 → Finset (Fin 2)) (p : Fin 2 → Finset (Fin 2))
      (A C₁ D₁ C₂ D₂ : Matrix (Fin 2) (Fin 2) ℝ) (η : ℝ),
      (∀ i j, i ∈ o j ↔ j ∈ p i) ∧ 0 < η ∧
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ∈ o j then (1 : ℝ) else 0
      let (C₁', D₁', C₂', D₂') := hadamardMaskedGDStep o p A η (C₁, D₁, C₂, D₂)
      hadamardMaskedLoss M A C₁' D₁' C₂' D₂' < hadamardMaskedLoss M A C₁ D₁ C₂ D₂ := by
  let o : Fin 2 → Finset (Fin 2) := fun j ↦ {j}
  have hmask : ∀ i j : Fin 2, i ∈ o j ↔ j ∈ o i := fun i j ↦ by simp [o, eq_comm]
  have hne : ∃ j : Fin 2,
      hadamardMaskedColGradD₁ o (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 j ≠ 0 := by
    refine ⟨0, fun h ↦ ?_⟩
    have h0 : hadamardMaskedColGradD₁ o (0 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 0 0 = 0 := congr_fun h 0
    rw [hadamardMaskedColGradD₁_eq_indicator] at h0
    simp [o] at h0
  obtain ⟨η, hη, hlt⟩ := exists_hadamardMaskedGDStep_strict_descent o o hmask
    (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 1 (Or.inl hne)
  exact ⟨o, o, 0, 1, 1, 1, 1, η, hmask, hη, hlt⟩

end Papers.arxiv_2408_05883
