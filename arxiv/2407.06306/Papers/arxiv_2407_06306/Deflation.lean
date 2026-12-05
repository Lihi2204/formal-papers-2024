module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Baglama, Jonathan A. Chávez-Casillas, and Vasilije Perović, "A Hybrid Algorithm for
Computing a Partial Singular Value Decomposition Satisfying a Given Threshold",
arXiv:2407.06306 (v1), https://arxiv.org/abs/2407.06306.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_06306.PartialSVD

/-!
# Explicit One-Sided Deflation and Partial SVD Block Concatenation

This module formalizes the one-sided explicit deflation operators and partial SVD block
concatenation from Section 2 (`\label{alg1}`) of James Baglama, Jonathan A. Chávez-Casillas, and
Vasilije Perović, *A Hybrid Algorithm for Computing a Partial Singular Value Decomposition
Satisfying a Given Threshold* (`arXiv:2407.06306v1`):

1. **One-sided explicit deflation**:
   - Left deflation `deflateLeft` (`A - U * (Uᵀ * A)`, used when `m ≤ n`),
   - Right deflation `deflateRight` (`A - (A * V) * Vᵀ`, used when `m > n`, equivalently
     `A_dᵀ = Aᵀ - V * (A * V)ᵀ`),
   - Unified dimension-selecting deflation `deflateMatrix` choosing `deflateLeft` when `m ≤ n`
     and `deflateRight` when `m > n`.
   We prove exact orthogonality of deflated ranges/kernels (`transpose_mul_deflateLeft`,
   `deflateRight_mul_self`), idempotency, Frobenius-norm Pythagorean splitting, exact preservation
   of orthogonal singular triplets, and implicit orthogonality of nonzero singular vectors of
   deflated matrices.
2. **Block concatenation of deflated partial SVDs**:
   - Horizontal column concatenation `PartialSVD.hcatCols` and PSVD concatenation
     `PartialSVD.append`,
   - Exact residual transfer formulas (`PartialSVD.append_rightResidual_of_deflateLeft`,
     `PartialSVD.append_leftResidual_of_deflateRight`) and exact residual vanishing for exact
     PSVDs (`PartialSVD.append_rightResidual_eq_zero_of_isExactPSVD`,
     `PartialSVD.append_leftResidual_eq_zero_of_isExactPSVD`).

## Main declarations

* `Papers.arxiv_2407_06306.deflateLeft`, `Papers.arxiv_2407_06306.deflateRight`,
  `Papers.arxiv_2407_06306.deflateMatrix`, `Papers.arxiv_2407_06306.transpose_mul_deflateLeft`,
  `Papers.arxiv_2407_06306.deflateRight_mul_self`,
  `Papers.arxiv_2407_06306.frobenius_norm_sq_eq_deflateLeft_add`,
  `Papers.arxiv_2407_06306.frobenius_norm_sq_eq_deflateRight_add`,
  `Papers.arxiv_2407_06306.deflateLeft_preserves_orthogonal_triplet`,
  `Papers.arxiv_2407_06306.deflateRight_preserves_orthogonal_triplet`,
  `Papers.arxiv_2407_06306.transpose_mulVec_eq_zero_of_deflateLeft_mulVec`,
  `Papers.arxiv_2407_06306.transpose_mulVec_eq_zero_of_deflateRight_transpose_mulVec`.
* `Papers.arxiv_2407_06306.PartialSVD.hcatCols`, `Papers.arxiv_2407_06306.PartialSVD.append`,
  `Papers.arxiv_2407_06306.PartialSVD.append_eval`,
  `Papers.arxiv_2407_06306.PartialSVD.isOrthonormalCols_hcatCols_iff`,
  `Papers.arxiv_2407_06306.PartialSVD.append_rightResidual_of_deflateLeft`,
  `Papers.arxiv_2407_06306.PartialSVD.append_leftResidual_of_deflateRight`,
  `Papers.arxiv_2407_06306.PartialSVD.append_rightResidual_eq_zero_of_isExactPSVD`,
  `Papers.arxiv_2407_06306.PartialSVD.append_leftResidual_eq_zero_of_isExactPSVD`.

## Source correspondence

Corresponds to `BagCP2024_ARXIV_Version_Submission.tex`
(`arXiv:2407.06306v1`), Section 2 (`\label{sec:alg}`):
* Algorithm 1 (`\label{alg1}`), lines 12–16 & Remark 2 (`\label{rem:irlbaR}`): `deflateLeft`,
  `deflateRight`, `deflateMatrix`, `deflateRight_transpose`,
  `deflateRight_transpose_eq_deflateLeft`, `deflateLeft_transpose_eq_deflateRight`,
  `transpose_mul_deflateLeft`, `deflateLeft_transpose_mul`, `deflateRight_mul_self`,
  `deflateLeft_idem`, `deflateRight_idem`, `frobenius_norm_sq_eq_deflateLeft_add`,
  `frobenius_norm_sq_eq_deflateRight_add`, `deflateLeft_eq_sub_eval_of_isLeftOneSided`,
  `deflateRight_eq_sub_eval_of_isRightOneSided`,
  `deflateLeft_preserves_orthogonal_triplet`, `deflateRight_preserves_orthogonal_triplet`,
  `transpose_mulVec_eq_zero_of_deflateLeft_mulVec`,
  `transpose_mulVec_eq_zero_of_deflateRight_transpose_mulVec`.
* Algorithm 1 (`\label{alg1}`), line 24 (`[U U₁]`, `[V V₁]`, `blkdiag(S, S₁)`):
  `PartialSVD.hcatCols`, `PartialSVD.append`, `PartialSVD.append_eval`,
  `PartialSVD.isOrthonormalCols_hcatCols_iff`, `PartialSVD.append_rightResidual_of_deflateLeft`,
  `PartialSVD.append_leftResidual_of_deflateRight`,
  `PartialSVD.append_rightResidual_eq_zero_of_isExactPSVD`,
  `PartialSVD.append_leftResidual_eq_zero_of_isExactPSVD`.
-/

@[expose] public section

namespace Papers.arxiv_2407_06306

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. One-Sided Explicit Deflation -/

section Deflation

variable {m n k : ℕ}

/-- Left explicit deflation `A_d = A - U * (Uᵀ * A)` projecting out the column space of `U`. -/
def deflateLeft (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  A - U * (Uᵀ * A)

/-- Definitional formula for `deflateLeft`. -/
theorem deflateLeft_def (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ) :
    deflateLeft A U = A - U * (Uᵀ * A) := rfl

/-- Right explicit deflation `A_d = A - (A * V) * Vᵀ` projecting out the row-action of `V`. -/
def deflateRight (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  A - (A * V) * Vᵀ

/-- Definitional formula for `deflateRight`. -/
theorem deflateRight_def (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    deflateRight A V = A - (A * V) * Vᵀ := rfl

/-- Transpose expansion of right deflation: `(deflateRight A V)ᵀ = Aᵀ - V * (A * V)ᵀ`. -/
@[simp, grind =]
theorem deflateRight_transpose (A : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) :
    (deflateRight A V)ᵀ = Aᵀ - V * (A * V)ᵀ := by
  rw [deflateRight_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Transpose duality between left and right deflation:
`(deflateRight A V)ᵀ = deflateLeft Aᵀ V`. -/
theorem deflateRight_transpose_eq_deflateLeft (A : Matrix (Fin m) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    (deflateRight A V)ᵀ = deflateLeft Aᵀ V := by
  rw [deflateRight_transpose, deflateLeft_def, Matrix.transpose_mul]

/-- Transpose duality: `(deflateLeft A U)ᵀ = deflateRight Aᵀ U`. -/
@[simp, grind =]
theorem deflateLeft_transpose_eq_deflateRight (A : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin k) ℝ) :
    (deflateLeft A U)ᵀ = deflateRight Aᵀ U := by
  rw [deflateLeft_def, deflateRight_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Unified dimension-selecting deflation operator: uses left deflation `A - U (Uᵀ A)` when
`m ≤ n` and right deflation `A - (A V) Vᵀ` when `m > n`. -/
def deflateMatrix (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  if m ≤ n then deflateLeft A U else deflateRight A V

/-- Definitional formula for `deflateMatrix`. -/
theorem deflateMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (U : Matrix (Fin m) (Fin k) ℝ)
    (V : Matrix (Fin n) (Fin k) ℝ) :
    deflateMatrix A U V = if m ≤ n then deflateLeft A U else deflateRight A V := rfl

/-- Left deflation annihilates the column space of `U`: `Uᵀ * deflateLeft A U = 0` whenever
`Uᵀ * U = 1`. -/
theorem transpose_mul_deflateLeft (A : Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin m) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) : Uᵀ * deflateLeft A U = 0 := by
  rw [deflateLeft_def, Matrix.mul_sub, ← Matrix.mul_assoc Uᵀ U (Uᵀ * A),
    Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul, sub_self]

/-- Left deflation maps all columns of `U` to zero under `A_dᵀ`: `(deflateLeft A U)ᵀ * U = 0`. -/
theorem deflateLeft_transpose_mul (A : Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin m) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) : (deflateLeft A U)ᵀ * U = 0 := by
  have h := congrArg Matrix.transpose (transpose_mul_deflateLeft A hU)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

/-- Right deflation annihilates the column space of `V`: `deflateRight A V * V = 0` whenever
`Vᵀ * V = 1`. -/
theorem deflateRight_mul_self (A : Matrix (Fin m) (Fin n) ℝ) {V : Matrix (Fin n) (Fin k) ℝ}
    (hV : V.IsOrthonormalCols) : deflateRight A V * V = 0 := by
  rw [deflateRight_def, Matrix.sub_mul, Matrix.mul_assoc (A * V) Vᵀ V,
    Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one, sub_self]

/-- Left deflation is idempotent: deflating twice with the same orthonormal `U` is unchanged. -/
theorem deflateLeft_idem (A : Matrix (Fin m) (Fin n) ℝ) {U : Matrix (Fin m) (Fin k) ℝ}
    (hU : U.IsOrthonormalCols) : deflateLeft (deflateLeft A U) U = deflateLeft A U := by
  rw [deflateLeft_def (deflateLeft A U), transpose_mul_deflateLeft A hU, Matrix.mul_zero, sub_zero]

/-- Right deflation is idempotent: deflating twice with the same orthonormal `V` is unchanged. -/
theorem deflateRight_idem (A : Matrix (Fin m) (Fin n) ℝ) {V : Matrix (Fin n) (Fin k) ℝ}
    (hV : V.IsOrthonormalCols) : deflateRight (deflateRight A V) V = deflateRight A V := by
  rw [deflateRight_def (deflateRight A V), deflateRight_mul_self A hV, Matrix.zero_mul, sub_zero]

/-- Frobenius-norm Pythagorean splitting for left deflation:
`‖A‖_F² = ‖deflateLeft A U‖_F² + ‖U * (Uᵀ * A)‖_F²`. -/
theorem frobenius_norm_sq_eq_deflateLeft_add (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : U.IsOrthonormalCols) :
    ‖A‖ ^ 2 = ‖deflateLeft A U‖ ^ 2 + ‖U * (Uᵀ * A)‖ ^ 2 := by
  have horth : (U * (Uᵀ * A))ᵀ * deflateLeft A U = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, transpose_mul_deflateLeft A hU, Matrix.mul_zero]
  have hpyth := frobenius_norm_add_sq_of_transpose_mul_eq_zero horth
  rwa [deflateLeft_def, sub_add_cancel] at hpyth

/-- Frobenius-norm Pythagorean splitting for right deflation:
`‖A‖_F² = ‖deflateRight A V‖_F² + ‖(A * V) * Vᵀ‖_F²`. -/
theorem frobenius_norm_sq_eq_deflateRight_add (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : V.IsOrthonormalCols) :
    ‖A‖ ^ 2 = ‖deflateRight A V‖ ^ 2 + ‖(A * V) * Vᵀ‖ ^ 2 := by
  have ht := frobenius_norm_sq_eq_deflateLeft_add Aᵀ hV
  rw [Matrix.frobenius_norm_transpose, ← deflateRight_transpose_eq_deflateLeft,
    Matrix.frobenius_norm_transpose] at ht
  have heq : (V * (Vᵀ * Aᵀ))ᵀ = (A * V) * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  rw [← Matrix.frobenius_norm_transpose (V * (Vᵀ * Aᵀ)), heq] at ht
  exact ht

/-- For a left one-sided PSVD (`E₂ = 0`), left deflation equals `A - P.eval`. -/
theorem deflateLeft_eq_sub_eval_of_isLeftOneSided {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsLeftOneSided A) :
    deflateLeft A P.U = A - P.eval := by
  rw [deflateLeft_def, PartialSVD.eval_eq_proj_mul_of_isLeftOneSided h, Matrix.mul_assoc]

/-- For a right one-sided PSVD (`E₁ = 0`), right deflation equals `A - P.eval`. -/
theorem deflateRight_eq_sub_eval_of_isRightOneSided {P : PartialSVD m n k}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : P.IsRightOneSided A) :
    deflateRight A P.V = A - P.eval := by
  rw [deflateRight_def, PartialSVD.eval_eq_mul_proj_of_isRightOneSided h, Matrix.mul_assoc]

/-- **Spectral preservation under left deflation**: for any matrix `U : Matrix (Fin m) (Fin k) ℝ`,
every triplet `(u, σ, v)` satisfying `Uᵀ *ᵥ u = 0`, `A *ᵥ v = σ • u`, and `Aᵀ *ᵥ u = σ • v`
also satisfies `deflateLeft A U *ᵥ v = σ • u` and `(deflateLeft A U)ᵀ *ᵥ u = σ • v`. -/
theorem deflateLeft_preserves_orthogonal_triplet (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin k) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ} {σ : ℝ}
    (hu : Uᵀ *ᵥ u = 0) (hAv : A *ᵥ v = σ • u) (hAu : Aᵀ *ᵥ u = σ • v) :
    deflateLeft A U *ᵥ v = σ • u ∧ (deflateLeft A U)ᵀ *ᵥ u = σ • v := by
  constructor
  · rw [deflateLeft_def, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hAv, Matrix.mulVec_smul, hu, smul_zero, Matrix.mulVec_zero, sub_zero]
  · rw [deflateLeft_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec u (Aᵀ * U) Uᵀ,
      hu, Matrix.mulVec_zero, sub_zero, hAu]

/-- **Spectral preservation under right deflation**: for any matrix `V : Matrix (Fin n) (Fin k) ℝ`,
every triplet `(u, σ, v)` satisfying `Vᵀ *ᵥ v = 0`, `A *ᵥ v = σ • u`, and `Aᵀ *ᵥ u = σ • v`
also satisfies `deflateRight A V *ᵥ v = σ • u` and `(deflateRight A V)ᵀ *ᵥ u = σ • v`. -/
theorem deflateRight_preserves_orthogonal_triplet (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin k) ℝ} {u : Fin m → ℝ} {v : Fin n → ℝ} {σ : ℝ}
    (hv : Vᵀ *ᵥ v = 0) (hAv : A *ᵥ v = σ • u) (hAu : Aᵀ *ᵥ u = σ • v) :
    deflateRight A V *ᵥ v = σ • u ∧ (deflateRight A V)ᵀ *ᵥ u = σ • v := by
  have h := deflateLeft_preserves_orthogonal_triplet Aᵀ hv hAu
    (by rwa [Matrix.transpose_transpose])
  rw [← deflateRight_transpose_eq_deflateLeft, Matrix.transpose_transpose] at h
  exact ⟨h.2, h.1⟩

/-- **Implicit orthogonality under left deflation**: if `U` has orthonormal columns and
`deflateLeft A U *ᵥ v = σ • u` with `σ ≠ 0`, then `Uᵀ *ᵥ u = 0`. -/
theorem transpose_mulVec_eq_zero_of_deflateLeft_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    {U : Matrix (Fin m) (Fin k) ℝ} (hU : U.IsOrthonormalCols)
    {u : Fin m → ℝ} {v : Fin n → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (h : deflateLeft A U *ᵥ v = σ • u) : Uᵀ *ᵥ u = 0 := by
  have h0 : σ • (Uᵀ *ᵥ u) = 0 := by
    rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, transpose_mul_deflateLeft A hU,
      Matrix.zero_mulVec]
  exact (smul_eq_zero.mp h0).resolve_left hσ

/-- **Implicit orthogonality under right deflation**: if `V` has orthonormal columns and
`(deflateRight A V)ᵀ *ᵥ u = σ • v` with `σ ≠ 0`, then `Vᵀ *ᵥ v = 0`. -/
theorem transpose_mulVec_eq_zero_of_deflateRight_transpose_mulVec (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin k) ℝ} (hV : V.IsOrthonormalCols)
    {u : Fin m → ℝ} {v : Fin n → ℝ} {σ : ℝ} (hσ : σ ≠ 0)
    (h : (deflateRight A V)ᵀ *ᵥ u = σ • v) : Vᵀ *ᵥ v = 0 := by
  rw [deflateRight_transpose_eq_deflateLeft] at h
  exact transpose_mulVec_eq_zero_of_deflateLeft_mulVec Aᵀ hV hσ h

end Deflation

/-! ### 2. Concatenation of Deflated Partial SVDs -/

namespace PartialSVD

section Append

variable {m n k₁ k₂ : ℕ}

/-- Horizontal column concatenation `[M₁  M₂]` on `Fin (k₁ + k₂)`. -/
def hcatCols {p : ℕ} (M₁ : Matrix (Fin p) (Fin k₁) ℝ) (M₂ : Matrix (Fin p) (Fin k₂) ℝ) :
    Matrix (Fin p) (Fin (k₁ + k₂)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ M₁ i j₁) (fun j₂ ↦ M₂ i j₂) j

/-- Definitional formula for `PartialSVD.hcatCols`. -/
theorem hcatCols_def {p : ℕ} (M₁ : Matrix (Fin p) (Fin k₁) ℝ) (M₂ : Matrix (Fin p) (Fin k₂) ℝ) :
    hcatCols M₁ M₂ =
      Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ M₁ i j₁) (fun j₂ ↦ M₂ i j₂) j := rfl

@[simp, grind =]
theorem hcatCols_castAdd {p : ℕ} (M₁ : Matrix (Fin p) (Fin k₁) ℝ) (M₂ : Matrix (Fin p) (Fin k₂) ℝ)
    (i : Fin p) (j₁ : Fin k₁) : hcatCols M₁ M₂ i (Fin.castAdd k₂ j₁) = M₁ i j₁ := by
  simp [hcatCols]

@[simp, grind =]
theorem hcatCols_natAdd {p : ℕ} (M₁ : Matrix (Fin p) (Fin k₁) ℝ) (M₂ : Matrix (Fin p) (Fin k₂) ℝ)
    (i : Fin p) (j₂ : Fin k₂) : hcatCols M₁ M₂ i (Fin.natAdd k₁ j₂) = M₂ i j₂ := by
  simp [hcatCols]

/-- Block concatenation `[P₁, P₂]` of two partial SVDs (`U = [U₁ U₂]`, `s = addCases s₁ s₂`,
`V = [V₁ V₂]`). -/
def append (P₁ : PartialSVD m n k₁) (P₂ : PartialSVD m n k₂) : PartialSVD m n (k₁ + k₂) where
  U := hcatCols P₁.U P₂.U
  s := Fin.addCases P₁.s P₂.s
  V := hcatCols P₁.V P₂.V

/-- Definitional formula for `PartialSVD.append`. -/
theorem append_def (P₁ : PartialSVD m n k₁) (P₂ : PartialSVD m n k₂) :
    P₁.append P₂ = ⟨hcatCols P₁.U P₂.U, Fin.addCases P₁.s P₂.s, hcatCols P₁.V P₂.V⟩ := rfl

@[simp, grind =] theorem append_U (P₁ : PartialSVD m n k₁) (P₂ : PartialSVD m n k₂) :
    (P₁.append P₂).U = hcatCols P₁.U P₂.U := rfl

@[simp, grind =] theorem append_s (P₁ : PartialSVD m n k₁) (P₂ : PartialSVD m n k₂) :
    (P₁.append P₂).s = Fin.addCases P₁.s P₂.s := rfl

@[simp, grind =] theorem append_V (P₁ : PartialSVD m n k₁) (P₂ : PartialSVD m n k₂) :
    (P₁.append P₂).V = hcatCols P₁.V P₂.V := rfl

/-- The reconstructed matrix of `[P₁, P₂]` is the sum `P₁.eval + P₂.eval`. -/
theorem append_eval (P₁ : PartialSVD m n k₁) (P₂ : PartialSVD m n k₂) :
    (P₁.append P₂).eval = P₁.eval + P₂.eval := by
  ext i j
  simp only [Matrix.CompactSVD.eval_apply, Matrix.add_apply, append_U, append_s, append_V]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by simp

/-- Orthonormality of horizontally concatenated matrices `[M₁ M₂]`:
`[M₁ M₂]` has orthonormal columns iff `M₁`, `M₂` have orthonormal columns and `M₁ᵀ * M₂ = 0`. -/
theorem isOrthonormalCols_hcatCols_iff {p : ℕ} (M₁ : Matrix (Fin p) (Fin k₁) ℝ)
    (M₂ : Matrix (Fin p) (Fin k₂) ℝ) :
    (hcatCols M₁ M₂).IsOrthonormalCols ↔
      M₁.IsOrthonormalCols ∧ M₂.IsOrthonormalCols ∧ M₁ᵀ * M₂ = 0 := by
  simp only [Matrix.isOrthonormalCols_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext a b
      have hab := congrFun (congrFun h (Fin.castAdd k₂ a)) (Fin.castAdd k₂ b)
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_inj] using hab
    · ext a b
      have hab := congrFun (congrFun h (Fin.natAdd k₁ a)) (Fin.natAdd k₁ b)
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_inj] using hab
    · ext a b
      have hab := congrFun (congrFun h (Fin.castAdd k₂ a)) (Fin.natAdd k₁ b)
      have hne : Fin.castAdd k₂ a ≠ Fin.natAdd k₁ b := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using hab
  · rintro ⟨h₁, h₂, h12⟩
    have h21 : M₂ᵀ * M₁ = 0 := by
      have := congrArg Matrix.transpose h12
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_zero] using this
    ext a b
    refine Fin.addCases (fun a₁ ↦ ?_) (fun a₂ ↦ ?_) a <;>
      refine Fin.addCases (fun b₁ ↦ ?_) (fun b₂ ↦ ?_) b
    · have hab := congrFun (congrFun h₁ a₁) b₁
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_inj] using hab
    · have hab := congrFun (congrFun h12 a₁) b₂
      have hne : Fin.castAdd k₂ a₁ ≠ Fin.natAdd k₁ b₂ := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using hab
    · have hab := congrFun (congrFun h21 a₂) b₁
      have hne : Fin.natAdd k₁ a₂ ≠ Fin.castAdd k₂ b₁ := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      simpa [Matrix.mul_apply, Matrix.one_apply, hne] using hab
    · have hab := congrFun (congrFun h₂ a₂) b₂
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_inj] using hab

/-- **Exact right-residual decomposition under left deflation**: if `P₁.rightResidual A = 0`
(`A * V₁ = U₁ * Σ₁`) and `P₂.rightResidual (deflateLeft A P₁.U) = 0` (`A_d * V₂ = U₂ * Σ₂`),
then the concatenated right residual `(P₁.append P₂).rightResidual A` vanishes on the first block
and equals `P₁.U * (P₁.Uᵀ * A * P₂.V)` on the second block. -/
theorem append_rightResidual_of_deflateLeft {A : Matrix (Fin m) (Fin n) ℝ}
    {P₁ : PartialSVD m n k₁} {P₂ : PartialSVD m n k₂}
    (h₁ : P₁.rightResidual A = 0)
    (h₂ : P₂.rightResidual (deflateLeft A P₁.U) = 0) :
    (P₁.append P₂).rightResidual A = hcatCols 0 (P₁.U * (P₁.Uᵀ * A * P₂.V)) := by
  have h1' : A * P₁.V = P₁.U * Matrix.diagonal P₁.s := sub_eq_zero.mp h₁
  have h2' : deflateLeft A P₁.U * P₂.V = P₂.U * Matrix.diagonal P₂.s := sub_eq_zero.mp h₂
  have h2'' : A * P₂.V - P₂.U * Matrix.diagonal P₂.s = P₁.U * (P₁.Uᵀ * A * P₂.V) := by
    rw [deflateLeft_def, Matrix.sub_mul] at h2'
    calc A * P₂.V - P₂.U * Matrix.diagonal P₂.s
        = A * P₂.V - (A * P₂.V - P₁.U * (P₁.Uᵀ * A) * P₂.V) := by rw [← h2']
      _ = P₁.U * (P₁.Uᵀ * A * P₂.V) := by simp only [Matrix.mul_assoc]; abel
  ext i j
  rw [rightResidual_def, Matrix.sub_apply]
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · have hmul : (A * (P₁.append P₂).V) i (Fin.castAdd k₂ j₁) = (A * P₁.V) i j₁ := by
      simp [Matrix.mul_apply]
    have hdiag :
        ((P₁.append P₂).U * Matrix.diagonal (P₁.append P₂).s) i (Fin.castAdd k₂ j₁) =
          (P₁.U * Matrix.diagonal P₁.s) i j₁ := by
      simp [Matrix.mul_diagonal]
    rw [hmul, hdiag, h1', sub_self, hcatCols_castAdd, Matrix.zero_apply]
  · have hmul : (A * (P₁.append P₂).V) i (Fin.natAdd k₁ j₂) = (A * P₂.V) i j₂ := by
      simp [Matrix.mul_apply]
    have hdiag :
        ((P₁.append P₂).U * Matrix.diagonal (P₁.append P₂).s) i (Fin.natAdd k₁ j₂) =
          (P₂.U * Matrix.diagonal P₂.s) i j₂ := by
      simp [Matrix.mul_diagonal]
    rw [hmul, hdiag, hcatCols_natAdd, ← Matrix.sub_apply, h2'']

/-- **Exact left-residual decomposition under right deflation**: if `P₁.leftResidual A = 0`
(`Aᵀ * U₁ = V₁ * Σ₁`) and `P₂.leftResidual (deflateRight A P₁.V) = 0`, then the concatenated
left residual `(P₁.append P₂).leftResidual A` vanishes on the first block and equals
`P₁.V * (P₁.Vᵀ * Aᵀ * P₂.U)` on the second block. -/
theorem append_leftResidual_of_deflateRight {A : Matrix (Fin m) (Fin n) ℝ}
    {P₁ : PartialSVD m n k₁} {P₂ : PartialSVD m n k₂}
    (h₁ : P₁.leftResidual A = 0)
    (h₂ : P₂.leftResidual (deflateRight A P₁.V) = 0) :
    (P₁.append P₂).leftResidual A = hcatCols 0 (P₁.V * (P₁.Vᵀ * Aᵀ * P₂.U)) := by
  have h₁t : PartialSVD.rightResidual P₁.transpose Aᵀ = 0 := by rwa [transpose_rightResidual]
  have h₂t : PartialSVD.rightResidual P₂.transpose (deflateLeft Aᵀ P₁.transpose.U) = 0 := by
    rwa [Matrix.CompactSVD.transpose_U, ← deflateRight_transpose_eq_deflateLeft,
      transpose_rightResidual]
  have hres := append_rightResidual_of_deflateLeft h₁t h₂t
  have htr : (P₁.append P₂).transpose = PartialSVD.append P₁.transpose P₂.transpose := rfl
  rw [← transpose_rightResidual, htr]
  exact hres

/-- **Exact right-residual vanishing on deflation of an exact PSVD**: if `P₁` is an exact PSVD of
`A`, `P₂.rightResidual (deflateLeft A P₁.U) = 0`, and `P₁.Vᵀ * P₂.V = 0`, then
`(P₁.append P₂).rightResidual A = 0`. -/
theorem append_rightResidual_eq_zero_of_isExactPSVD {A : Matrix (Fin m) (Fin n) ℝ}
    {P₁ : PartialSVD m n k₁} {P₂ : PartialSVD m n k₂}
    (h₁ : P₁.IsExactPSVD A)
    (h₂ : P₂.rightResidual (deflateLeft A P₁.U) = 0)
    (hVorth : P₁.Vᵀ * P₂.V = 0) :
    (P₁.append P₂).rightResidual A = 0 := by
  rw [append_rightResidual_of_deflateLeft h₁.1.2 h₂]
  have hUAt : P₁.Uᵀ * A = Matrix.diagonal P₁.s * P₁.Vᵀ := by
    have h := congrArg Matrix.transpose ((isLeftOneSided_iff P₁ A).mp h₁.2).2
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose] using h
  have hzero : P₁.U * (P₁.Uᵀ * A * P₂.V) = 0 := by
    rw [hUAt, Matrix.mul_assoc (Matrix.diagonal P₁.s), hVorth, Matrix.mul_zero, Matrix.mul_zero]
  rw [hzero]
  ext i j
  refine Fin.addCases (fun j₁ ↦ by simp) (fun j₂ ↦ by simp) j

/-- **Exact left-residual vanishing on right deflation of an exact PSVD**: if `P₁` is an exact PSVD
of `A`, `P₂.leftResidual (deflateRight A P₁.V) = 0`, and `P₁.Uᵀ * P₂.U = 0`, then
`(P₁.append P₂).leftResidual A = 0`. -/
theorem append_leftResidual_eq_zero_of_isExactPSVD {A : Matrix (Fin m) (Fin n) ℝ}
    {P₁ : PartialSVD m n k₁} {P₂ : PartialSVD m n k₂}
    (h₁ : P₁.IsExactPSVD A)
    (h₂ : P₂.leftResidual (deflateRight A P₁.V) = 0)
    (hUorth : P₁.Uᵀ * P₂.U = 0) :
    (P₁.append P₂).leftResidual A = 0 := by
  have h₁t : PartialSVD.IsExactPSVD P₁.transpose Aᵀ := ⟨h₁.2.transpose, h₁.1.transpose⟩
  have h₂t : PartialSVD.rightResidual P₂.transpose (deflateLeft Aᵀ P₁.transpose.U) = 0 := by
    rw [Matrix.CompactSVD.transpose_U, ← deflateRight_transpose_eq_deflateLeft,
      transpose_rightResidual]
    exact h₂
  have hres := append_rightResidual_eq_zero_of_isExactPSVD h₁t h₂t hUorth
  have htr : (P₁.append P₂).transpose = PartialSVD.append P₁.transpose P₂.transpose := rfl
  rw [← transpose_rightResidual, htr]
  exact hres

end Append

end PartialSVD

end Papers.arxiv_2407_06306
