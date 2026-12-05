module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.LyapunovODE

/-!
# Block Schur Complements, Simplified Weights, and Forward Riccati Algebra

Algebraic block-matrix and Riccati comparison theory for Wencan Wang and Huanjun Zhang,
*Indefinite linear quadratic control of mean-field backward stochastic differential equation*
(`arXiv:2412.20650v1`): symmetric block helpers (`symmBlockMat`, `colStackMat`, `blockInl`,
`blockInr`), diagonal block coercivity and simplified-weight reductions (`lines 530–538, 776–796`),
algebraic Riccati completion-of-squares difference identities, uniqueness (`Corollary 3.2`), strict
`λ`-monotonicity (`Proposition 3.3`, `lines 798–886`), and nonnegativity propagation
(`lines 799, 816–850`).

## Main declarations

- `Papers.arxiv_2412_20650.{symm_inv_transpose, symmBlockMat, colStackMat, blockInl, blockInr}`.
- `Papers.arxiv_2412_20650.IsUniformlyPosDefOn.{of_forwardRiccatiBlockR1,
  of_forwardRiccatiBlockR2}`,
  `Papers.arxiv_2412_20650.IsSimplifiedWeights.{isUniformlyPosDefOn_forwardRiccatiBlockR1_iff,
  isUniformlyPosDefOn_forwardRiccatiBlockR2_iff, ae_forwardRiccati1RHS_eq,
  ae_forwardRiccati2RHS_eq}`.
- `Papers.arxiv_2412_20650.{IsForwardRiccati1Sol.eqOn, IsForwardRiccati2Sol.eqOn}`,
  `Papers.arxiv_2412_20650.{posSemidef_sub_of_isForwardRiccati1Sol,
  posDef_sub_of_isForwardRiccati1Sol, posSemidef_sub_of_isForwardRiccati2Sol,
  posDef_sub_of_isForwardRiccati2Sol}`,
  `Papers.arxiv_2412_20650.posSemidef_of_isForwardRiccati1Sol_of_initial_posSemidef`,
  `Papers.arxiv_2412_20650.posSemidef_of_isForwardRiccati2Sol_of_initial_posSemidef`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Remark 3.1 (`lines 530–538`),
  Section 3.2 (`lines 776–796`), and Proposition 3.3 (`lines 798–886`).
- Proposition 3.3 (`lines 799–801, 878`): writes `\widehat{\Pi}_\lambda` for
  `\widetilde{\Pi}_\lambda` and omits the tilde on the second `S` on `line 878`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section MatrixAlgebraHelpers

private lemma eq_zero_of_posSemidef_and_neg {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (h1 : S.PosSemidef) (h2 : (-S).PosSemidef) : S = 0 := by
  have hmul : ∀ v : Fin n → ℝ, S *ᵥ v = 0 := fun v ↦ h1.dotProduct_mulVec_zero_iff.mp <| by
    have ha := h1.dotProduct_mulVec_nonneg v; have hb := h2.dotProduct_mulVec_nonneg v
    simp only [Matrix.neg_mulVec, dotProduct_neg] at hb; linarith
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hmul (Pi.single j 1)) i

/-- Transposition fixes the inverse of a symmetric matrix. -/
theorem symm_inv_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A⁻¹ᵀ = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv,
    show Aᵀ = A by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq]

private lemma posDef_inv_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : A⁻¹.PosSemidef := by
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hid : A⁻¹ᵀ * A * A⁻¹ = A⁻¹ := by
    rw [symm_inv_transpose ((posDef_iff_isSymm_and_inner_pos A).mp hA).1,
      Matrix.nonsing_inv_mul _ hdA, Matrix.one_mul]
  exact hid ▸ (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.posSemidef.conjTranspose_mul_mul_same A⁻¹)
private lemma posDef_inv_sub_inv_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by simpa only [add_sub_cancel] using hA.add_posSemidef hBA
  have hdA := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hdB := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have h1 : ((A⁻¹ - B⁻¹)ᵀ * A * (A⁻¹ - B⁻¹)).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)
  have h2 : (B⁻¹ᵀ * (B - A) * B⁻¹).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hBA.conjTranspose_mul_mul_same B⁻¹
  have hid : (A⁻¹ - B⁻¹)ᵀ * A * (A⁻¹ - B⁻¹) + B⁻¹ᵀ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
    rw [Matrix.transpose_sub, symm_inv_transpose ((posDef_iff_isSymm_and_inner_pos A).mp hA).1,
      symm_inv_transpose ((posDef_iff_isSymm_and_inner_pos B).mp hB).1]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdA,
      Matrix.nonsing_inv_mul _ hdB, Matrix.mul_nonsing_inv _ hdA, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]; abel
  exact hid ▸ h1.add h2
private lemma ae_posDef_of_isUniformlyPosDefOn {k : ℕ} {T : ℝ≥0}
    {S : ℝ → Matrix (Fin k) (Fin k) ℝ} (hS : IsUniformlyPosDefOn T S) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (S t).PosDef := by
  obtain ⟨hSymm, α, hα, hquad⟩ := hS; filter_upwards [hSymm, hquad] with t htSymm htQuad
  exact (posDef_iff_isSymm_and_inner_pos (S t)).mpr ⟨htSymm, fun x hx ↦
    lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hx))) (htQuad x)⟩

end MatrixAlgebraHelpers

/-! ### 1. Block Schur Complements, Simplified Weights, and Forward Riccati Monotonicity -/

section BlockSchurAndRiccatiAlgebra

/-- Symmetric `(n + m) × (n + m)` block matrix reindexed via `finSumFinEquiv`. -/
def symmBlockMat {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂)
/-- Definitional expansion of `symmBlockMat`. -/
theorem symmBlockMat_def {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    symmBlockMat A₁₁ A₁₂ A₂₂ = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks A₁₁ A₁₂ A₁₂ᵀ A₂₂) := by rfl
/-- Top-left block entry of `symmBlockMat`. -/
@[simp] theorem symmBlockMat_castAdd_castAdd {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) (i j : Fin n) :
    symmBlockMat A₁₁ A₁₂ A₂₂ (Fin.castAdd m i) (Fin.castAdd m j) = A₁₁ i j := by simp [symmBlockMat]
/-- Top-right block entry of `symmBlockMat`. -/
@[simp] theorem symmBlockMat_castAdd_natAdd {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    symmBlockMat A₁₁ A₁₂ A₂₂ (Fin.castAdd m i) (Fin.natAdd n j) = A₁₂ i j := by simp [symmBlockMat]
/-- Bottom-left block entry of `symmBlockMat`. -/
@[simp] theorem symmBlockMat_natAdd_castAdd {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) (j : Fin n) :
    symmBlockMat A₁₁ A₁₂ A₂₂ (Fin.natAdd n i) (Fin.castAdd m j) = A₁₂ᵀ i j := by simp [symmBlockMat]
/-- Bottom-right block entry of `symmBlockMat`. -/
@[simp] theorem symmBlockMat_natAdd_natAdd {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    symmBlockMat A₁₁ A₁₂ A₂₂ (Fin.natAdd n i) (Fin.natAdd n j) = A₂₂ i j := by simp [symmBlockMat]

/-- Column-stacked `(n + m) × k` block matrix reindexed via `finSumFinEquiv`. -/
def colStackMat {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin (n + m)) (Fin k) ℝ :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin k))
    (Matrix.of fun i j ↦ match i with | Sum.inl i₁ => L₁ i₁ j | Sum.inr i₂ => L₂ i₂ j)
/-- Definitional expansion of `colStackMat`. -/
theorem colStackMat_def {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) :
    colStackMat L₁ L₂ = Matrix.reindex finSumFinEquiv (Equiv.refl (Fin k))
      (Matrix.of fun i j ↦ match i with | Sum.inl i₁ => L₁ i₁ j | Sum.inr i₂ => L₂ i₂ j) := by rfl
/-- Top block entry of `colStackMat`. -/
@[simp] theorem colStackMat_castAdd {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    colStackMat L₁ L₂ (Fin.castAdd m i) j = L₁ i j := by simp [colStackMat]
/-- Bottom block entry of `colStackMat`. -/
@[simp] theorem colStackMat_natAdd {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    colStackMat L₁ L₂ (Fin.natAdd n i) j = L₂ i j := by simp [colStackMat]

/-- Canonical `(n + m) × n` left block injection matrix. -/
def blockInl (n m : ℕ) : Matrix (Fin (n + m)) (Fin n) ℝ := colStackMat 1 0
/-- Definitional expansion of `blockInl`. -/
theorem blockInl_def (n m : ℕ) : blockInl n m = colStackMat 1 0 := by rfl
/-- Canonical `(n + m) × m` right block injection matrix. -/
def blockInr (n m : ℕ) : Matrix (Fin (n + m)) (Fin m) ℝ := colStackMat 0 1
/-- Definitional expansion of `blockInr`. -/
theorem blockInr_def (n m : ℕ) : blockInr n m = colStackMat 0 1 := by rfl

/-- Block-matrix form of `forwardRiccatiBlockR1` via `symmBlockMat`. -/
theorem forwardRiccatiBlockR1_eq {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiBlockR1 w t PiMat = symmBlockMat (w.R11 t + PiMat) (w.R12 t) (w.R22 t) :=
  forwardRiccatiBlockR1_def w t PiMat
/-- Block-matrix form of `forwardRiccatiBlockR2` via `symmBlockMat`. -/
theorem forwardRiccatiBlockR2_eq {n m : ℕ} (w : MeanFieldWeights n m) (t : ℝ)
    (PiMat : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiBlockR2 w t PiMat =
      symmBlockMat (w.R11Tilde t + PiMat) (w.R12Tilde t) (w.R22Tilde t) :=
  forwardRiccatiBlockR2_def w t PiMat
/-- Stacked-matrix form of `forwardRiccatiColL1` via `colStackMat`. -/
theorem forwardRiccatiColL1_eq {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) (PiMat : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiColL1 c w t PiMat =
      colStackMat ((c.C t)ᵀ * PiMat + (w.S1 t)ᵀ) ((c.B t)ᵀ * PiMat + (w.S2 t)ᵀ) :=
  forwardRiccatiColL1_def c w t PiMat
/-- Stacked-matrix form of `forwardRiccatiColL2` via `colStackMat`. -/
theorem forwardRiccatiColL2_eq {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) (PiTilde : Matrix (Fin n) (Fin n) ℝ) :
    forwardRiccatiColL2 c w t PiTilde =
      colStackMat ((c.CTilde t)ᵀ * PiTilde + (w.S1Tilde t)ᵀ)
        ((c.BTilde t)ᵀ * PiTilde + (w.S2Tilde t)ᵀ) :=
  forwardRiccatiColL2_def c w t PiTilde

private lemma blockInl_transpose_mul_self (n m : ℕ) : (blockInl n m)ᵀ * blockInl n m = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [blockInl, colStackMat, Matrix.one_apply, eq_comm]
private lemma blockInr_transpose_mul_self (n m : ℕ) : (blockInr n m)ᵀ * blockInr n m = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp [blockInr, colStackMat, Matrix.one_apply, eq_comm]

/-- Decomposition of `colStackMat L₁ L₂` via `blockInl` and `blockInr`. -/
theorem colStackMat_eq_add {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) :
    colStackMat L₁ L₂ = blockInl n m * L₁ + blockInr n m * L₂ := by
  ext s j; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective s <;>
    simp [colStackMat, blockInl, blockInr, Matrix.mul_apply, Matrix.one_apply]

private lemma blockInl_mul_transpose_add (n m : ℕ) :
    blockInl n m * (blockInl n m)ᵀ + blockInr n m * (blockInr n m)ᵀ = 1 := by
  ext k l; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective l <;>
    · rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      first | (simp [blockInl, blockInr, colStackMat, Matrix.one_apply, eq_comm]; done)
            | (simp [blockInl, blockInr, colStackMat, Matrix.one_apply, Fin.ext_iff]; omega)

/-- Decomposition of `symmBlockMat A₁₁ A₁₂ A₂₂` into block-injection products. -/
theorem symmBlockMat_eq_sum {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    symmBlockMat A₁₁ A₁₂ A₂₂ =
      blockInl n m * A₁₁ * (blockInl n m)ᵀ + blockInl n m * A₁₂ * (blockInr n m)ᵀ +
        blockInr n m * A₁₂ᵀ * (blockInl n m)ᵀ + blockInr n m * A₂₂ * (blockInr n m)ᵀ := by
  ext k l; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective l <;>
    simp [symmBlockMat, blockInl, blockInr, colStackMat, Matrix.mul_apply, Matrix.one_apply]

/-- Symmetry characterization of `symmBlockMat A₁₁ A₁₂ A₂₂`. -/
theorem symmBlockMat_isSymm_iff {n m : ℕ} {A₁₁ : Matrix (Fin n) (Fin n) ℝ}
    {A₁₂ : Matrix (Fin n) (Fin m) ℝ} {A₂₂ : Matrix (Fin m) (Fin m) ℝ} :
    (symmBlockMat A₁₁ A₁₂ A₂₂).IsSymm ↔ A₁₁.IsSymm ∧ A₂₂.IsSymm := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · ext i j; simpa [symmBlockMat] using
      congrFun (congrFun h (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  · ext i j; simpa [symmBlockMat] using
      congrFun (congrFun h (finSumFinEquiv (Sum.inr i))) (finSumFinEquiv (Sum.inr j))
  · rw [Matrix.IsSymm, symmBlockMat_eq_sum]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      h₁.eq, h₂.eq, Matrix.mul_assoc]; abel

private lemma blockInl_transpose_mul_symmBlockMat {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    (blockInl n m)ᵀ * symmBlockMat A₁₁ A₁₂ A₂₂ * blockInl n m = A₁₁ := by
  ext i j
  simp [blockInl, colStackMat, symmBlockMat, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
private lemma blockInr_transpose_mul_symmBlockMat {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₁₂ : Matrix (Fin n) (Fin m) ℝ) (A₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    (blockInr n m)ᵀ * symmBlockMat A₁₁ A₁₂ A₂₂ * blockInr n m = A₂₂ := by
  ext i j
  simp [blockInr, colStackMat, symmBlockMat, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
private lemma norm_sq_matVecMul_blockInl {n m : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖matVecMul (blockInl n m) z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matVecMul_left, matVecMul_matVecMul,
    blockInl_transpose_mul_self, one_matVecMul, real_inner_self_eq_norm_sq]
private lemma norm_sq_matVecMul_blockInr {n m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖matVecMul (blockInr n m) u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_matVecMul_left, matVecMul_matVecMul,
    blockInr_transpose_mul_self, one_matVecMul, real_inner_self_eq_norm_sq]
private lemma norm_sq_split_block {n m : ℕ} (x : EuclideanSpace ℝ (Fin (n + m))) :
    ‖matVecMul (blockInl n m)ᵀ x‖ ^ 2 + ‖matVecMul (blockInr n m)ᵀ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (matVecMul (blockInl n m)ᵀ x),
    ← real_inner_self_eq_norm_sq (matVecMul (blockInr n m)ᵀ x),
    inner_matVecMul_left, inner_matVecMul_left, Matrix.transpose_transpose,
    Matrix.transpose_transpose, matVecMul_matVecMul, matVecMul_matVecMul,
    ← inner_add_right, ← add_matVecMul, blockInl_mul_transpose_add, one_matVecMul,
    real_inner_self_eq_norm_sq]
private lemma inner_symmBlockMat_diag {n m : ℕ} (A₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₂₂ : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin (n + m))) :
    ⟪matVecMul (symmBlockMat A₁₁ 0 A₂₂) x, x⟫_ℝ =
      ⟪matVecMul A₁₁ (matVecMul (blockInl n m)ᵀ x), matVecMul (blockInl n m)ᵀ x⟫_ℝ +
        ⟪matVecMul A₂₂ (matVecMul (blockInr n m)ᵀ x), matVecMul (blockInr n m)ᵀ x⟫_ℝ := by
  rw [symmBlockMat_eq_sum]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, add_zero,
    add_matVecMul, inner_add_left]; congr 1
  · rw [Matrix.mul_assoc, ← matVecMul_matVecMul (blockInl _ _), ← matVecMul_matVecMul A₁₁,
      inner_matVecMul_left]
  · rw [Matrix.mul_assoc, ← matVecMul_matVecMul (blockInr _ _), ← matVecMul_matVecMul A₂₂,
      inner_matVecMul_left]
private lemma symmBlockMat_diag_mul {n m : ℕ} (A₁₁ B₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (A₂₂ B₂₂ : Matrix (Fin m) (Fin m) ℝ) :
    symmBlockMat A₁₁ 0 A₂₂ * symmBlockMat B₁₁ 0 B₂₂ =
      symmBlockMat (A₁₁ * B₁₁) 0 (A₂₂ * B₂₂) := by
  ext k l; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective l <;>
    simp [symmBlockMat, Matrix.mul_apply, Fin.sum_univ_add]
private lemma symmBlockMat_diag_inv {n m : ℕ} {A₁₁ : Matrix (Fin n) (Fin n) ℝ}
    {A₂₂ : Matrix (Fin m) (Fin m) ℝ} (h₁ : IsUnit A₁₁) (h₂ : IsUnit A₂₂) :
    (symmBlockMat A₁₁ 0 A₂₂)⁻¹ = symmBlockMat A₁₁⁻¹ 0 A₂₂⁻¹ := by
  have hd₁ := (Matrix.isUnit_iff_isUnit_det _).mp h₁
  have hd₂ := (Matrix.isUnit_iff_isUnit_det _).mp h₂
  have hone : symmBlockMat (1 : Matrix (Fin n) (Fin n) ℝ) 0 (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    rw [symmBlockMat_eq_sum]; simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.transpose_zero, add_zero, blockInl_mul_transpose_add]
  exact Matrix.inv_eq_right_inv (by
    rw [symmBlockMat_diag_mul, Matrix.mul_nonsing_inv _ hd₁, Matrix.mul_nonsing_inv _ hd₂, hone])
private lemma colStackMat_quad_diag {n m k : ℕ} (L₁ : Matrix (Fin n) (Fin k) ℝ)
    (L₂ : Matrix (Fin m) (Fin k) ℝ) (M₁ : Matrix (Fin n) (Fin n) ℝ)
    (M₂ : Matrix (Fin m) (Fin m) ℝ) :
    (colStackMat L₁ L₂)ᵀ * symmBlockMat M₁ 0 M₂ * colStackMat L₁ L₂ =
      L₁ᵀ * M₁ * L₁ + L₂ᵀ * M₂ * L₂ := by
  ext i j; simp [colStackMat, symmBlockMat, Matrix.mul_apply, Fin.sum_univ_add,
    Finset.sum_add_distrib, add_mul]
private lemma isUniformlyPosDefOn_of_symmBlockMat {n m : ℕ} {T : ℝ≥0}
    {A₁₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₁₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {A₂₂ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (h : IsUniformlyPosDefOn T (fun t ↦ symmBlockMat (A₁₁ t) (A₁₂ t) (A₂₂ t))) :
    IsUniformlyPosDefOn T A₁₁ ∧ IsUniformlyPosDefOn T A₂₂ := by
  obtain ⟨hSymm, α, hα, hquad⟩ := h
  refine ⟨⟨hSymm.mono fun t ht ↦ (symmBlockMat_isSymm_iff.mp ht).1, α, hα, ?_⟩,
    ⟨hSymm.mono fun t ht ↦ (symmBlockMat_isSymm_iff.mp ht).2, α, hα, ?_⟩⟩
  · filter_upwards [hquad] with t ht z
    have hz := ht (matVecMul (blockInl n m) z)
    rwa [norm_sq_matVecMul_blockInl, real_inner_comm, inner_matVecMul_left, matVecMul_matVecMul,
      matVecMul_matVecMul, blockInl_transpose_mul_symmBlockMat, real_inner_comm] at hz
  · filter_upwards [hquad] with t ht u
    have hu := ht (matVecMul (blockInr n m) u)
    rwa [norm_sq_matVecMul_blockInr, real_inner_comm, inner_matVecMul_left, matVecMul_matVecMul,
      matVecMul_matVecMul, blockInr_transpose_mul_symmBlockMat, real_inner_comm] at hu
private lemma isUniformlyPosDefOn_symmBlockMat_iff_of_ae_zero {n m : ℕ} {T : ℝ≥0}
    {A₁₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₁₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {A₂₂ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (h0 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), A₁₂ t = 0) :
    IsUniformlyPosDefOn T (fun t ↦ symmBlockMat (A₁₁ t) (A₁₂ t) (A₂₂ t)) ↔
      IsUniformlyPosDefOn T A₁₁ ∧ IsUniformlyPosDefOn T A₂₂ := by
  refine ⟨isUniformlyPosDefOn_of_symmBlockMat, fun ⟨⟨hS₁, α₁, hα₁, hq₁⟩, ⟨hS₂, α₂, hα₂, hq₂⟩⟩ ↦
    ⟨?_, min α₁ α₂, lt_min hα₁ hα₂, ?_⟩⟩
  · filter_upwards [hS₁, hS₂] with t ht₁ ht₂; exact symmBlockMat_isSymm_iff.mpr ⟨ht₁, ht₂⟩
  · filter_upwards [h0, hq₁, hq₂] with t ht0 ht₁ ht₂ x
    rw [ht0, inner_symmBlockMat_diag, ← norm_sq_split_block x, mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (ht₁ (matVecMul (blockInl n m)ᵀ x)))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (ht₂ (matVecMul (blockInr n m)ᵀ x)))

/-- Diagonal block uniform positive definiteness extracted from `forwardRiccatiBlockR1 ≫ 0`
(`Remark 3.1`, `lines 530–538` of `main.tex`). -/
theorem IsUniformlyPosDefOn.of_forwardRiccatiBlockR1 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t))) :
    IsUniformlyPosDefOn T (fun t ↦ w.R11 t + PiMat t) ∧ IsUniformlyPosDefOn T w.R22 := by
  simp only [forwardRiccatiBlockR1_eq] at h; exact isUniformlyPosDefOn_of_symmBlockMat h
/-- `R_{11} + Π ≫ 0` extracted from `forwardRiccatiBlockR1 ≫ 0`. -/
theorem IsUniformlyPosDefOn.r11_add_of_forwardRiccatiBlockR1 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t))) :
    IsUniformlyPosDefOn T (fun t ↦ w.R11 t + PiMat t) := h.of_forwardRiccatiBlockR1.1
/-- `R_{22} ≫ 0` extracted from `forwardRiccatiBlockR1 ≫ 0` (`Remark 3.1`, `line 537`). -/
theorem IsUniformlyPosDefOn.r22_of_forwardRiccatiBlockR1 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t))) :
    IsUniformlyPosDefOn T w.R22 := h.of_forwardRiccatiBlockR1.2

/-- Diagonal block uniform positive definiteness extracted from `forwardRiccatiBlockR2 ≫ 0`
(`Remark 3.1`, `lines 530–538` of `main.tex`). -/
theorem IsUniformlyPosDefOn.of_forwardRiccatiBlockR2 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t))) :
    IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + PiMat t) ∧ IsUniformlyPosDefOn T w.R22Tilde := by
  simp only [forwardRiccatiBlockR2_eq] at h; exact isUniformlyPosDefOn_of_symmBlockMat h
/-- `R̃_{11} + Π ≫ 0` extracted from `forwardRiccatiBlockR2 ≫ 0`. -/
theorem IsUniformlyPosDefOn.r11Tilde_add_of_forwardRiccatiBlockR2 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t))) :
    IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + PiMat t) := h.of_forwardRiccatiBlockR2.1
/-- `R̃_{22} ≫ 0` extracted from `forwardRiccatiBlockR2 ≫ 0` (`Remark 3.1`, `line 537`). -/
theorem IsUniformlyPosDefOn.r22Tilde_of_forwardRiccatiBlockR2 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t))) :
    IsUniformlyPosDefOn T w.R22Tilde := h.of_forwardRiccatiBlockR2.2

/-- Under `IsSimplifiedWeights T w`, `forwardRiccatiBlockR1 ≫ 0` is equivalent to
`R_{11} + Π ≫ 0` and `R_{22} ≫ 0` (`lines 776–786` of `main.tex`). -/
theorem IsSimplifiedWeights.isUniformlyPosDefOn_forwardRiccatiBlockR1_iff {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsSimplifiedWeights T w)
    (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) ↔
      IsUniformlyPosDefOn T (fun t ↦ w.R11 t + PiMat t) ∧ IsUniformlyPosDefOn T w.R22 := by
  simp only [forwardRiccatiBlockR1_eq]
  exact isUniformlyPosDefOn_symmBlockMat_iff_of_ae_zero (hw.2.2.mono fun _ ht ↦ ht.2.2.1)

/-- Under `IsSimplifiedWeights T w`, `forwardRiccatiBlockR2 ≫ 0` is equivalent to
`R̃_{11} + Π ≫ 0` and `R̃_{22} ≫ 0` (`lines 776–795` of `main.tex`). -/
theorem IsSimplifiedWeights.isUniformlyPosDefOn_forwardRiccatiBlockR2_iff {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} (hw : IsSimplifiedWeights T w)
    (PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) ↔
      IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + PiMat t) ∧
        IsUniformlyPosDefOn T w.R22Tilde := by
  simp only [forwardRiccatiBlockR2_eq]
  exact isUniformlyPosDefOn_symmBlockMat_iff_of_ae_zero (hw.2.2.mono fun _ ht ↦ ht.2.2.2)

/-- Pointwise decoupled simplification of `forwardRiccati1RHS` when `w.Q t = 0` and
`w.R12 t = 0` (`\eqref{eq: Pi riccati1 simp}`, `lines 780–786` of `main.tex`). -/
theorem forwardRiccati1RHS_eq_of_simplified {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) (PiMat : Matrix (Fin n) (Fin n) ℝ)
    (hQ : w.Q t = 0) (hR12 : w.R12 t = 0) (h₁ : IsUnit (w.R11 t + PiMat)) (h₂ : IsUnit (w.R22 t)) :
    forwardRiccati1RHS c w t PiMat =
      -(PiMat * c.A t + (c.A t)ᵀ * PiMat -
        (((c.C t)ᵀ * PiMat + (w.S1 t)ᵀ)ᵀ * (w.R11 t + PiMat)⁻¹ * ((c.C t)ᵀ * PiMat + (w.S1 t)ᵀ) +
          ((c.B t)ᵀ * PiMat + (w.S2 t)ᵀ)ᵀ * (w.R22 t)⁻¹ * ((c.B t)ᵀ * PiMat + (w.S2 t)ᵀ))) := by
  rw [forwardRiccati1RHS_def, forwardRiccatiBlockR1_eq, forwardRiccatiColL1_eq, hQ, hR12,
    add_zero, symmBlockMat_diag_inv h₁ h₂, colStackMat_quad_diag]

/-- Pointwise decoupled simplification of `forwardRiccati2RHS` when `w.QTilde t = 0` and
`w.R12Tilde t = 0` (`\eqref{eq: Pi riccati2 simp}`, `lines 788–795` of `main.tex`). -/
theorem forwardRiccati2RHS_eq_of_simplified {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) (PiMat PiTilde : Matrix (Fin n) (Fin n) ℝ)
    (hQ : w.QTilde t = 0) (hR12 : w.R12Tilde t = 0)
    (h₁ : IsUnit (w.R11Tilde t + PiMat)) (h₂ : IsUnit (w.R22Tilde t)) :
    forwardRiccati2RHS c w t PiMat PiTilde =
      -(PiTilde * c.ATilde t + (c.ATilde t)ᵀ * PiTilde -
        (((c.CTilde t)ᵀ * PiTilde + (w.S1Tilde t)ᵀ)ᵀ * (w.R11Tilde t + PiMat)⁻¹ *
            ((c.CTilde t)ᵀ * PiTilde + (w.S1Tilde t)ᵀ) +
          ((c.BTilde t)ᵀ * PiTilde + (w.S2Tilde t)ᵀ)ᵀ * (w.R22Tilde t)⁻¹ *
            ((c.BTilde t)ᵀ * PiTilde + (w.S2Tilde t)ᵀ))) := by
  rw [forwardRiccati2RHS_def, forwardRiccatiBlockR2_eq, forwardRiccatiColL2_eq, hQ, hR12,
    add_zero, symmBlockMat_diag_inv h₁ h₂, colStackMat_quad_diag]

/-- Almost-everywhere reduction of `forwardRiccati1RHS` under `IsSimplifiedWeights T w`
(`\eqref{eq: Pi riccati1 simp}`, `lines 780–786` of `main.tex`). -/
theorem IsSimplifiedWeights.ae_forwardRiccati1RHS_eq {n m : ℕ} {T : ℝ≥0}
    (c : MeanFieldCoeffs n m) {w : MeanFieldWeights n m} (hw : IsSimplifiedWeights T w)
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hR : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t))) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      forwardRiccati1RHS c w t (PiMat t) =
        -(PiMat t * c.A t + (c.A t)ᵀ * PiMat t -
          (((c.C t)ᵀ * PiMat t + (w.S1 t)ᵀ)ᵀ * (w.R11 t + PiMat t)⁻¹ *
              ((c.C t)ᵀ * PiMat t + (w.S1 t)ᵀ) +
            ((c.B t)ᵀ * PiMat t + (w.S2 t)ᵀ)ᵀ * (w.R22 t)⁻¹ *
              ((c.B t)ᵀ * PiMat t + (w.S2 t)ᵀ))) := by
  filter_upwards [hw.2.2, hR.r11_add_of_forwardRiccatiBlockR1.ae_isUnit_and_inv_norm_le.1,
    hR.r22_of_forwardRiccatiBlockR1.ae_isUnit_and_inv_norm_le.1] with t ⟨hQ, _, hR12, _⟩ h₁ h₂
  exact forwardRiccati1RHS_eq_of_simplified c w t (PiMat t) hQ hR12 h₁ h₂

/-- Almost-everywhere reduction of `forwardRiccati2RHS` under `IsSimplifiedWeights T w`
(`\eqref{eq: Pi riccati2 simp}`, `lines 788–795` of `main.tex`). -/
theorem IsSimplifiedWeights.ae_forwardRiccati2RHS_eq {n m : ℕ} {T : ℝ≥0}
    (c : MeanFieldCoeffs n m) {w : MeanFieldWeights n m} (hw : IsSimplifiedWeights T w)
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ} (PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hR : IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t))) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      forwardRiccati2RHS c w t (PiMat t) (PiTilde t) =
        -(PiTilde t * c.ATilde t + (c.ATilde t)ᵀ * PiTilde t -
          (((c.CTilde t)ᵀ * PiTilde t + (w.S1Tilde t)ᵀ)ᵀ * (w.R11Tilde t + PiMat t)⁻¹ *
              ((c.CTilde t)ᵀ * PiTilde t + (w.S1Tilde t)ᵀ) +
            ((c.BTilde t)ᵀ * PiTilde t + (w.S2Tilde t)ᵀ)ᵀ * (w.R22Tilde t)⁻¹ *
              ((c.BTilde t)ᵀ * PiTilde t + (w.S2Tilde t)ᵀ))) := by
  filter_upwards [hw.2.2, hR.r11Tilde_add_of_forwardRiccatiBlockR2.ae_isUnit_and_inv_norm_le.1,
    hR.r22Tilde_of_forwardRiccatiBlockR2.ae_isUnit_and_inv_norm_le.1]
    with t ⟨_, hQ, _, hR12⟩ h₁ h₂
  exact forwardRiccati2RHS_eq_of_simplified c w t (PiMat t) (PiTilde t) hQ hR12 h₁ h₂

private lemma memDetLinfty_symmBlockMat {n m : ℕ} {T : ℝ≥0}
    {A₁₁ : ℝ → Matrix (Fin n) (Fin n) ℝ} {A₁₂ : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {A₂₂ : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (h₁₁ : MemDetLinfty T A₁₁) (h₁₂ : MemDetLinfty T A₁₂) (h₂₂ : MemDetLinfty T A₂₂) :
    MemDetLinfty T (fun t ↦ symmBlockMat (A₁₁ t) (A₁₂ t) (A₂₂ t)) := by
  rw [show (fun t ↦ symmBlockMat (A₁₁ t) (A₁₂ t) (A₂₂ t)) = fun t ↦
    blockInl n m * A₁₁ t * (blockInl n m)ᵀ + blockInl n m * A₁₂ t * (blockInr n m)ᵀ +
      blockInr n m * (A₁₂ t)ᵀ * (blockInl n m)ᵀ +
        blockInr n m * A₂₂ t * (blockInr n m)ᵀ from funext fun t ↦ symmBlockMat_eq_sum _ _ _]
  have hE₁ := memDetLinfty_const T (blockInl n m); have hE₂ := memDetLinfty_const T (blockInr n m)
  exact (((((hE₁.mul h₁₁).mul hE₁.transpose).add ((hE₁.mul h₁₂).mul hE₂.transpose)).add
    ((hE₂.mul h₁₂.transpose).mul hE₁.transpose)).add ((hE₂.mul h₂₂).mul hE₂.transpose))

private lemma memDetLinfty_colStackMat {n m k : ℕ} {T : ℝ≥0}
    {L₁ : ℝ → Matrix (Fin n) (Fin k) ℝ} {L₂ : ℝ → Matrix (Fin m) (Fin k) ℝ}
    (h₁ : MemDetLinfty T L₁) (h₂ : MemDetLinfty T L₂) :
    MemDetLinfty T (fun t ↦ colStackMat (L₁ t) (L₂ t)) := by
  rw [show (fun t ↦ colStackMat (L₁ t) (L₂ t)) =
    fun t ↦ blockInl n m * L₁ t + blockInr n m * L₂ t from funext fun t ↦ colStackMat_eq_add _ _]
  exact ((memDetLinfty_const T (blockInl n m)).mul h₁).add
    ((memDetLinfty_const T (blockInr n m)).mul h₂)

/-- `forwardRiccatiBlockR1` belongs to `MemDetLinfty T` when `w` is bounded and `PiMat ∈ L^∞`. -/
theorem memDetLinfty_forwardRiccatiBlockR1 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hw : IsBoundedSymmWeights T w)
    (hPi : MemDetLinfty T PiMat) :
    MemDetLinfty T (fun t ↦ forwardRiccatiBlockR1 w t (PiMat t)) := by
  simp only [forwardRiccatiBlockR1_eq]
  exact memDetLinfty_symmBlockMat
    (hw.memDetLinfty_R11.add hPi) hw.memDetLinfty_R12 hw.memDetLinfty_R22

/-- `forwardRiccatiBlockR2` belongs to `MemDetLinfty T` when `w` is bounded and `PiMat ∈ L^∞`. -/
theorem memDetLinfty_forwardRiccatiBlockR2 {n m : ℕ} {T : ℝ≥0} {w : MeanFieldWeights n m}
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hw : IsBoundedSymmWeights T w)
    (hPi : MemDetLinfty T PiMat) :
    MemDetLinfty T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) := by
  simp only [forwardRiccatiBlockR2_eq]
  exact memDetLinfty_symmBlockMat (hw.memDetLinfty_R11Tilde.add hPi) hw.memDetLinfty_R12Tilde
    hw.memDetLinfty_R22Tilde

/-- `forwardRiccatiColL1` belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_forwardRiccatiColL1 {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hPi : MemDetLinfty T PiMat) :
    MemDetLinfty T (fun t ↦ forwardRiccatiColL1 c w t (PiMat t)) := by
  simp only [forwardRiccatiColL1_eq]
  exact memDetLinfty_colStackMat ((hc.2.2.2.2.1.transpose.mul hPi).add hw.memDetLinfty_S1.transpose)
    ((hc.2.2.1.transpose.mul hPi).add hw.memDetLinfty_S2.transpose)

/-- `forwardRiccatiColL2` belongs to `MemDetLinfty T`. -/
theorem memDetLinfty_forwardRiccatiColL2 {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hPi : MemDetLinfty T PiTilde) :
    MemDetLinfty T (fun t ↦ forwardRiccatiColL2 c w t (PiTilde t)) := by
  simp only [forwardRiccatiColL2_eq]
  exact memDetLinfty_colStackMat
    ((hc.memDetLinfty_CTilde.transpose.mul hPi).add hw.memDetLinfty_S1Tilde.transpose)
    ((hc.memDetLinfty_BTilde.transpose.mul hPi).add hw.memDetLinfty_S2Tilde.transpose)

/-- Continuity of any `IsForwardRiccati1Sol` solution on `[0, T]`. -/
theorem IsForwardRiccati1Sol.continuousOn {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam : ℝ} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsForwardRiccati1Sol T c w lam PiMat) : ContinuousOn PiMat (Icc (0 : ℝ) T) :=
  uIcc_of_le T.coe_nonneg ▸ h.1.continuousOn
/-- Every `IsForwardRiccati1Sol` solution belongs to `MemDetLinfty T`. -/
theorem IsForwardRiccati1Sol.memDetLinfty {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam : ℝ} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsForwardRiccati1Sol T c w lam PiMat) : MemDetLinfty T PiMat :=
  memDetLinfty_of_continuousOn h.continuousOn

/-- Continuity of any `IsForwardRiccati2Sol` solution on `[0, T]`. -/
theorem IsForwardRiccati2Sol.continuousOn {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam : ℝ} {PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsForwardRiccati2Sol T c w lam PiMat PiTilde) : ContinuousOn PiTilde (Icc (0 : ℝ) T) :=
  uIcc_of_le T.coe_nonneg ▸ h.1.continuousOn
/-- Every `IsForwardRiccati2Sol` solution belongs to `MemDetLinfty T`. -/
theorem IsForwardRiccati2Sol.memDetLinfty {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam : ℝ} {PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (h : IsForwardRiccati2Sol T c w lam PiMat PiTilde) : MemDetLinfty T PiTilde :=
  memDetLinfty_of_continuousOn h.continuousOn

/-- **Algebraic Completion-of-Squares Difference Identity for `forwardRiccati1RHS`**
(`lines 853–874` of `main.tex`). -/
theorem forwardRiccati1RHS_sub_eq {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.IsSymm) (hP₂ : P₂.IsSymm)
    (hR₁_symm : (forwardRiccatiBlockR1 w t P₁).IsSymm)
    (hR₁ : IsUnit (forwardRiccatiBlockR1 w t P₁))
    (hR₂ : IsUnit (forwardRiccatiBlockR1 w t P₂)) :
    let Δ := P₂ - P₁; let R₁ := forwardRiccatiBlockR1 w t P₁
    let R₂ := forwardRiccatiBlockR1 w t P₂; let L₁ := forwardRiccatiColL1 c w t P₁
    let L₂ := forwardRiccatiColL1 c w t P₂
    let BCol := Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))
      (Matrix.of fun i j ↦ match i with
        | Sum.inl i₁ => (c.C t)ᵀ i₁ j | Sum.inr i₂ => (c.B t)ᵀ i₂ j)
    let DInl := Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n))
      (Matrix.of fun i j ↦ match i with
        | Sum.inl i₁ => (1 : Matrix (Fin n) (Fin n) ℝ) i₁ j | Sum.inr _ => 0)
    let Θ₂ := R₂⁻¹ * L₂; let Acl := c.A t - BColᵀ * Θ₂; let Dcl := DInlᵀ * Θ₂
    forwardRiccati1RHS c w t P₂ - forwardRiccati1RHS c w t P₁ =
      -(Δ * Acl + Aclᵀ * Δ + Dclᵀ * Δ * Dcl + (L₁ - R₁ * Θ₂)ᵀ * R₁⁻¹ * (L₁ - R₁ * Θ₂)) := by
  intro Δ R₁ R₂ L₁ L₂ BCol DInl Θ₂ Acl Dcl; have hΔ : Δ.IsSymm := hP₂.sub hP₁
  have hL_sub : L₂ - L₁ = BCol * Δ := by
    dsimp only [L₁, L₂, BCol, Δ]; rw [forwardRiccatiColL1_eq, forwardRiccatiColL1_eq]
    change colStackMat ((c.C t)ᵀ * P₂ + (w.S1 t)ᵀ) ((c.B t)ᵀ * P₂ + (w.S2 t)ᵀ) -
      colStackMat ((c.C t)ᵀ * P₁ + (w.S1 t)ᵀ) ((c.B t)ᵀ * P₁ + (w.S2 t)ᵀ) =
        colStackMat (c.C t)ᵀ (c.B t)ᵀ * (P₂ - P₁)
    rw [colStackMat_eq_add, colStackMat_eq_add, colStackMat_eq_add]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hR_sub : R₂ - R₁ = DInl * Δ * DInlᵀ := by
    dsimp only [R₁, R₂, DInl, Δ]; rw [forwardRiccatiBlockR1_eq, forwardRiccatiBlockR1_eq]
    change symmBlockMat (w.R11 t + P₂) (w.R12 t) (w.R22 t) -
      symmBlockMat (w.R11 t + P₁) (w.R12 t) (w.R22 t) =
        blockInl n m * (P₂ - P₁) * (blockInl n m)ᵀ
    simp only [symmBlockMat_eq_sum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul]; abel
  have hR₂_symm : R₂.IsSymm := by
    rw [show R₂ = R₁ + DInl * Δ * DInlᵀ by rw [← hR_sub]; abel]; refine hR₁_symm.add ?_
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hΔ.eq, Matrix.mul_assoc]
  have hd₁ := (Matrix.isUnit_iff_isUnit_det _).mp hR₁
  have hd₂ := (Matrix.isUnit_iff_isUnit_det _).mp hR₂
  have h1 : Δ * Acl + Aclᵀ * Δ =
      Δ * c.A t + (c.A t)ᵀ * Δ - L₂ᵀ * Θ₂ + L₁ᵀ * Θ₂ - Θ₂ᵀ * L₂ + Θ₂ᵀ * L₁ := by
    have hb₁ : Δ * (BColᵀ * Θ₂) = L₂ᵀ * Θ₂ - L₁ᵀ * Θ₂ := by
      rw [← Matrix.mul_assoc, ← hΔ.eq, ← Matrix.transpose_mul, ← hL_sub,
        Matrix.transpose_sub, Matrix.sub_mul]
    have hb₂ : (BColᵀ * Θ₂)ᵀ * Δ = Θ₂ᵀ * L₂ - Θ₂ᵀ * L₁ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← hL_sub,
        Matrix.mul_sub]
    dsimp only [Acl]
    simp only [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul, hb₁, hb₂]; abel
  have h2 : Dclᵀ * Δ * Dcl = Θ₂ᵀ * R₂ * Θ₂ - Θ₂ᵀ * R₁ * Θ₂ := by
    dsimp only [Dcl]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc Θ₂ᵀ DInl Δ,
      ← Matrix.mul_assoc (Θ₂ᵀ * (DInl * Δ)) DInlᵀ Θ₂, Matrix.mul_assoc Θ₂ᵀ (DInl * Δ) DInlᵀ,
      ← hR_sub, Matrix.mul_sub, Matrix.sub_mul]
  have h3 : (L₁ - R₁ * Θ₂)ᵀ * R₁⁻¹ * (L₁ - R₁ * Θ₂) =
      L₁ᵀ * R₁⁻¹ * L₁ - L₁ᵀ * Θ₂ - Θ₂ᵀ * L₁ + Θ₂ᵀ * R₁ * Θ₂ := by
    have hr1 : R₁ * (R₁⁻¹ * L₁) = L₁ := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd₁, Matrix.one_mul]
    have hr3 : R₁⁻¹ * (R₁ * Θ₂) = Θ₂ := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd₁, Matrix.one_mul]
    have hR₁T : R₁ᵀ = R₁ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR₁_symm.eq
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hR₁T]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hr1, hr3]; abel
  have hΘ_id₁ : Θ₂ᵀ * L₂ = L₂ᵀ * R₂⁻¹ * L₂ := by
    dsimp only [Θ₂]; rw [Matrix.transpose_mul, symm_inv_transpose hR₂_symm]
  have hΘ_id₂ : L₂ᵀ * Θ₂ = L₂ᵀ * R₂⁻¹ * L₂ := by dsimp only [Θ₂]; rw [Matrix.mul_assoc]
  have hΘ_id₃ : Θ₂ᵀ * R₂ * Θ₂ = L₂ᵀ * R₂⁻¹ * L₂ := by
    dsimp only [Θ₂]; rw [Matrix.transpose_mul, symm_inv_transpose hR₂_symm,
      Matrix.mul_assoc L₂ᵀ R₂⁻¹ R₂, Matrix.nonsing_inv_mul _ hd₂, Matrix.mul_one,
      ← Matrix.mul_assoc]
  rw [forwardRiccati1RHS_def, forwardRiccati1RHS_def, h1, h2, h3, hΘ_id₁, hΘ_id₂, hΘ_id₃]
  dsimp only [Δ, R₁, R₂, L₁, L₂]; simp only [Matrix.sub_mul, Matrix.mul_sub]; abel

/-- **Algebraic Completion-of-Squares Difference Identity for `forwardRiccati2RHS`**
(`lines 876–884` of `main.tex`). -/
theorem forwardRiccati2RHS_sub_eq {n m : ℕ} (c : MeanFieldCoeffs n m) (w : MeanFieldWeights n m)
    (t : ℝ) (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) {PTilde₁ PTilde₂ : Matrix (Fin n) (Fin n) ℝ}
    (hPTilde₁ : PTilde₁.IsSymm) (hPTilde₂ : PTilde₂.IsSymm)
    (hRTilde₂_symm : (forwardRiccatiBlockR2 w t P₂).IsSymm) :
    let DeltaTilde := PTilde₂ - PTilde₁; let RTilde₁ := forwardRiccatiBlockR2 w t P₁
    let RTilde₂ := forwardRiccatiBlockR2 w t P₂; let LTilde₁ := forwardRiccatiColL2 c w t PTilde₁
    let BTildeCol := Matrix.reindex finSumFinEquiv (Equiv.refl (Fin n)) (Matrix.of fun i j ↦
      match i with | Sum.inl i₁ => (c.CTilde t)ᵀ i₁ j | Sum.inr i₂ => (c.BTilde t)ᵀ i₂ j)
    let FTildeCl := c.ATilde t - BTildeColᵀ * (RTilde₂⁻¹ * LTilde₁) -
      (1 / 2 : ℝ) • (BTildeColᵀ * RTilde₂⁻¹ * BTildeCol * DeltaTilde)
    forwardRiccati2RHS c w t P₂ PTilde₂ - forwardRiccati2RHS c w t P₁ PTilde₁ =
      -(DeltaTilde * FTildeCl + FTildeClᵀ * DeltaTilde +
        LTilde₁ᵀ * (RTilde₁⁻¹ - RTilde₂⁻¹) * LTilde₁) := by
  intro DeltaTilde RTilde₁ RTilde₂ LTilde₁ BTildeCol FTildeCl
  have hDeltaTilde : DeltaTilde.IsSymm := hPTilde₂.sub hPTilde₁
  have hDeltaTildeT : DeltaTildeᵀ = DeltaTilde := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hDeltaTilde.eq
  have hRTilde₂i : RTilde₂⁻¹ᵀ = RTilde₂⁻¹ := symm_inv_transpose hRTilde₂_symm
  have hLTilde₂ : forwardRiccatiColL2 c w t PTilde₂ = LTilde₁ + BTildeCol * DeltaTilde := by
    dsimp only [LTilde₁, BTildeCol, DeltaTilde]; rw [forwardRiccatiColL2_eq, forwardRiccatiColL2_eq]
    change colStackMat ((c.CTilde t)ᵀ * PTilde₂ + (w.S1Tilde t)ᵀ)
      ((c.BTilde t)ᵀ * PTilde₂ + (w.S2Tilde t)ᵀ) =
      colStackMat ((c.CTilde t)ᵀ * PTilde₁ + (w.S1Tilde t)ᵀ)
        ((c.BTilde t)ᵀ * PTilde₁ + (w.S2Tilde t)ᵀ) +
        colStackMat (c.CTilde t)ᵀ (c.BTilde t)ᵀ * (PTilde₂ - PTilde₁)
    rw [colStackMat_eq_add, colStackMat_eq_add, colStackMat_eq_add]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have h1 : DeltaTilde * FTildeCl + FTildeClᵀ * DeltaTilde =
      DeltaTilde * c.ATilde t + (c.ATilde t)ᵀ * DeltaTilde -
        (BTildeCol * DeltaTilde)ᵀ * RTilde₂⁻¹ * LTilde₁ -
        LTilde₁ᵀ * RTilde₂⁻¹ * (BTildeCol * DeltaTilde) -
        (BTildeCol * DeltaTilde)ᵀ * RTilde₂⁻¹ * (BTildeCol * DeltaTilde) := by
    have hb₁ : DeltaTilde * (BTildeColᵀ * (RTilde₂⁻¹ * LTilde₁)) =
        (BTildeCol * DeltaTilde)ᵀ * RTilde₂⁻¹ * LTilde₁ := by
      rw [Matrix.transpose_mul, hDeltaTildeT]; simp only [Matrix.mul_assoc]
    have hb₂ : (BTildeColᵀ * (RTilde₂⁻¹ * LTilde₁))ᵀ * DeltaTilde =
        LTilde₁ᵀ * RTilde₂⁻¹ * (BTildeCol * DeltaTilde) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hRTilde₂i]
      simp only [Matrix.mul_assoc]
    have hb₃ :
        DeltaTilde * ((1 / 2 : ℝ) • (BTildeColᵀ * RTilde₂⁻¹ * BTildeCol * DeltaTilde)) +
          ((1 / 2 : ℝ) • (BTildeColᵀ * RTilde₂⁻¹ * BTildeCol * DeltaTilde))ᵀ * DeltaTilde =
        (BTildeCol * DeltaTilde)ᵀ * RTilde₂⁻¹ * (BTildeCol * DeltaTilde) := by
      have hlhs : DeltaTilde * (BTildeColᵀ * RTilde₂⁻¹ * BTildeCol * DeltaTilde) =
          (BTildeCol * DeltaTilde)ᵀ * (RTilde₂⁻¹ * (BTildeCol * DeltaTilde)) := by
        rw [Matrix.transpose_mul, hDeltaTildeT]; simp only [Matrix.mul_assoc]
      have hrhs : (BTildeColᵀ * RTilde₂⁻¹ * BTildeCol * DeltaTilde)ᵀ * DeltaTilde =
          (BTildeCol * DeltaTilde)ᵀ * (RTilde₂⁻¹ * (BTildeCol * DeltaTilde)) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hDeltaTildeT, hRTilde₂i]
        simpa only [Matrix.mul_assoc] using hlhs
      rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, hlhs, hrhs, ← two_smul ℝ,
        smul_smul]; norm_num [Matrix.mul_assoc]
    rw [show FTildeCl = c.ATilde t - BTildeColᵀ * (RTilde₂⁻¹ * LTilde₁) -
        (1 / 2 : ℝ) • (BTildeColᵀ * RTilde₂⁻¹ * BTildeCol * DeltaTilde) from rfl,
      Matrix.mul_sub DeltaTilde, Matrix.mul_sub DeltaTilde, Matrix.transpose_sub,
      Matrix.transpose_sub, Matrix.sub_mul _ _ DeltaTilde, Matrix.sub_mul _ _ DeltaTilde,
      hb₁, hb₂, ← hb₃]
    abel
  rw [forwardRiccati2RHS_def, forwardRiccati2RHS_def, hLTilde₂, h1]
  dsimp only [DeltaTilde, RTilde₁, RTilde₂, LTilde₁]
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]; abel

private lemma riccati1_sub_setup {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam₁ lam₂ : ℝ} {PiMat₁ PiMat₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (h₁ : IsForwardRiccati1Sol T c w lam₁ PiMat₁)
    (h₂ : IsForwardRiccati1Sol T c w lam₂ PiMat₂) :
    ∃ Acl Dcl M : ℝ → Matrix (Fin n) (Fin n) ℝ,
      MemDetLinfty T Acl ∧ MemDetLinfty T Dcl ∧ MemDetLinfty T M ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (M t).PosSemidef) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt (fun s ↦ PiMat₂ s - PiMat₁ s)
        (-((PiMat₂ t - PiMat₁ t) * Acl t + (Acl t)ᵀ * (PiMat₂ t - PiMat₁ t) +
          (Dcl t)ᵀ * (PiMat₂ t - PiMat₁ t) * Dcl t + M t)) t := by
  let R₁ := fun t ↦ forwardRiccatiBlockR1 w t (PiMat₁ t)
  let R₂ := fun t ↦ forwardRiccatiBlockR1 w t (PiMat₂ t)
  let L₁ := fun t ↦ forwardRiccatiColL1 c w t (PiMat₁ t)
  let L₂ := fun t ↦ forwardRiccatiColL1 c w t (PiMat₂ t)
  let BCol := fun t ↦ colStackMat (c.C t)ᵀ (c.B t)ᵀ; let Θ₂ := fun t ↦ (R₂ t)⁻¹ * L₂ t
  let Acl := fun t ↦ c.A t - (BCol t)ᵀ * Θ₂ t; let Dcl := fun t ↦ (blockInl n m)ᵀ * Θ₂ t
  let M := fun t ↦ (L₁ t - R₁ t * Θ₂ t)ᵀ * (R₁ t)⁻¹ * (L₁ t - R₁ t * Θ₂ t)
  have hR₁_mem := memDetLinfty_forwardRiccatiBlockR1 hw h₁.memDetLinfty
  have hR₂_mem := memDetLinfty_forwardRiccatiBlockR1 hw h₂.memDetLinfty
  have hL₁_mem := memDetLinfty_forwardRiccatiColL1 hc hw h₁.memDetLinfty
  have hL₂_mem := memDetLinfty_forwardRiccatiColL1 hc hw h₂.memDetLinfty
  have hBCol_mem := memDetLinfty_colStackMat hc.2.2.2.2.1.transpose hc.2.2.1.transpose
  have hR₁i_mem := h₁.2.2.2.1.memDetLinfty_inv hR₁_mem
  have hR₂i_mem := h₂.2.2.2.1.memDetLinfty_inv hR₂_mem
  have hΘ₂_mem := hR₂i_mem.mul hL₂_mem; have hDiff_mem := hL₁_mem.sub (hR₁_mem.mul hΘ₂_mem)
  refine ⟨Acl, Dcl, M, hc.1.sub (hBCol_mem.transpose.mul hΘ₂_mem),
    (memDetLinfty_const T (blockInl n m)ᵀ).mul hΘ₂_mem,
    (hDiff_mem.transpose.mul hR₁i_mem).mul hDiff_mem, ?_, ?_⟩
  · filter_upwards [ae_posDef_of_isUniformlyPosDefOn h₁.2.2.2.1] with t hpd₁
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_inv_posSemidef hpd₁).conjTranspose_mul_mul_same (L₁ t - R₁ t * Θ₂ t)
  · filter_upwards [ae_restrict_mem measurableSet_Icc, h₁.2.2.2.2, h₂.2.2.2.2,
      ae_posDef_of_isUniformlyPosDefOn h₁.2.2.2.1,
      ae_posDef_of_isUniformlyPosDefOn h₂.2.2.2.1] with t ht hd₁ hd₂ hpd₁ hpd₂
    exact (hd₂.sub hd₁).congr_deriv
      (forwardRiccati1RHS_sub_eq c w t (h₁.2.1 t ht) (h₂.2.1 t ht) hpd₁.1 hpd₁.isUnit hpd₂.isUnit)
/-- Monotonicity (`lam₁ ≤ lam₂`) of `IsForwardRiccati1Sol` on `[0, T]`:
`PiMat₂ t - PiMat₁ t` is positive semidefinite for every `t ∈ [0, T]`. -/
theorem posSemidef_sub_of_isForwardRiccati1Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam₁ lam₂ : ℝ} {PiMat₁ PiMat₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (h₁ : IsForwardRiccati1Sol T c w lam₁ PiMat₁) (h₂ : IsForwardRiccati1Sol T c w lam₂ PiMat₂)
    (hlam : lam₁ ≤ lam₂) : ∀ t ∈ Icc (0 : ℝ) T, (PiMat₂ t - PiMat₁ t).PosSemidef := by
  obtain ⟨Acl, Dcl, M, hAcl, hDcl, hM, hM_psd, hderiv⟩ := riccati1_sub_setup hc hw h₁ h₂
  refine posSemidef_of_backward_stochasticLyapunov_posSemidef hAcl hDcl hM
    (h₂.1.sub h₁.1) (fun t ht ↦ (h₂.2.1 t ht).sub (h₁.2.1 t ht)) hderiv hM_psd ?_
  rw [h₂.2.2.1, h₁.2.2.1, ← sub_smul]; exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hlam)
/-- **Strict Monotonicity (`lam₁ < lam₂`) of `IsForwardRiccati1Sol`** (`Proposition 3.3`,
`lines 800–801, 867–886` of `main.tex`). -/
theorem posDef_sub_of_isForwardRiccati1Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam₁ lam₂ : ℝ} {PiMat₁ PiMat₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (h₁ : IsForwardRiccati1Sol T c w lam₁ PiMat₁) (h₂ : IsForwardRiccati1Sol T c w lam₂ PiMat₂)
    (hlam : lam₁ < lam₂) : ∀ t ∈ Icc (0 : ℝ) T, (PiMat₂ t - PiMat₁ t).PosDef := by
  obtain ⟨Acl, Dcl, M, hAcl, hDcl, hM, hM_psd, hderiv⟩ := riccati1_sub_setup hc hw h₁ h₂
  refine posDef_of_backward_stochasticLyapunov_posDef hAcl hDcl hM
    (h₂.1.sub h₁.1) (fun t ht ↦ (h₂.2.1 t ht).sub (h₁.2.1 t ht)) hderiv hM_psd ?_
  rw [h₂.2.2.1, h₁.2.2.1, ← sub_smul]; exact Matrix.PosDef.one.smul (sub_pos.mpr hlam)
/-- **Uniqueness of `IsForwardRiccati1Sol` on `[0, T]`** (`Corollary 3.2`, `lines 512–528` of
`main.tex`). -/
theorem IsForwardRiccati1Sol.eqOn {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam : ℝ} {PiMat₁ PiMat₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (h₁ : IsForwardRiccati1Sol T c w lam PiMat₁) (h₂ : IsForwardRiccati1Sol T c w lam PiMat₂) :
    EqOn PiMat₁ PiMat₂ (Icc (0 : ℝ) T) := fun t ht ↦ by
  have h12 := posSemidef_sub_of_isForwardRiccati1Sol hc hw h₁ h₂ le_rfl t ht
  have h21 := posSemidef_sub_of_isForwardRiccati1Sol hc hw h₂ h₁ le_rfl t ht
  exact (sub_eq_zero.mp (eq_zero_of_posSemidef_and_neg h12 (by simpa using h21))).symm

private lemma riccati2_sub_setup {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam₁ lam₂ : ℝ}
    {PiMat₁ PiMat₂ PiTilde₁ PiTilde₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hP₁_mem : MemDetLinfty T PiMat₁) (hP₂_mem : MemDetLinfty T PiMat₂)
    (hP_psd : ∀ t ∈ Icc (0 : ℝ) T, (PiMat₂ t - PiMat₁ t).PosSemidef)
    (h₁ : IsForwardRiccati2Sol T c w lam₁ PiMat₁ PiTilde₁)
    (h₂ : IsForwardRiccati2Sol T c w lam₂ PiMat₂ PiTilde₂) :
    ∃ FTildeCl M : ℝ → Matrix (Fin n) (Fin n) ℝ,
      MemDetLinfty T FTildeCl ∧ MemDetLinfty T M ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (M t).PosSemidef) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt (fun s ↦ PiTilde₂ s - PiTilde₁ s)
        (-((PiTilde₂ t - PiTilde₁ t) * FTildeCl t +
          (FTildeCl t)ᵀ * (PiTilde₂ t - PiTilde₁ t) + M t)) t := by
  let RTilde₁ := fun t ↦ forwardRiccatiBlockR2 w t (PiMat₁ t)
  let RTilde₂ := fun t ↦ forwardRiccatiBlockR2 w t (PiMat₂ t)
  let LTilde₁ := fun t ↦ forwardRiccatiColL2 c w t (PiTilde₁ t)
  let BTildeCol := fun t ↦ colStackMat (c.CTilde t)ᵀ (c.BTilde t)ᵀ
  let DeltaTilde := fun t ↦ PiTilde₂ t - PiTilde₁ t
  let FTildeCl := fun t ↦ c.ATilde t - (BTildeCol t)ᵀ * ((RTilde₂ t)⁻¹ * LTilde₁ t) -
    (1 / 2 : ℝ) • ((BTildeCol t)ᵀ * (RTilde₂ t)⁻¹ * BTildeCol t * DeltaTilde t)
  let M := fun t ↦ (LTilde₁ t)ᵀ * ((RTilde₁ t)⁻¹ - (RTilde₂ t)⁻¹) * LTilde₁ t
  have hRTilde₁_mem := memDetLinfty_forwardRiccatiBlockR2 hw hP₁_mem
  have hRTilde₂_mem := memDetLinfty_forwardRiccatiBlockR2 hw hP₂_mem
  have hLTilde₁_mem := memDetLinfty_forwardRiccatiColL2 hc hw h₁.memDetLinfty
  have hBT_mem := memDetLinfty_colStackMat hc.memDetLinfty_CTilde.transpose
    hc.memDetLinfty_BTilde.transpose
  have hRTilde₁i_mem := h₁.2.2.2.1.memDetLinfty_inv hRTilde₁_mem
  have hRTilde₂i_mem := h₂.2.2.2.1.memDetLinfty_inv hRTilde₂_mem
  have hQuad := ((hBT_mem.transpose.mul hRTilde₂i_mem).mul hBT_mem).mul
    (h₂.memDetLinfty.sub h₁.memDetLinfty)
  refine ⟨FTildeCl, M,
    (hc.memDetLinfty_ATilde.sub (hBT_mem.transpose.mul (hRTilde₂i_mem.mul hLTilde₁_mem))).sub
      (hQuad.smul (1 / 2 : ℝ)),
    (hLTilde₁_mem.transpose.mul (hRTilde₁i_mem.sub hRTilde₂i_mem)).mul hLTilde₁_mem, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_posDef_of_isUniformlyPosDefOn h₁.2.2.2.1] with t ht hpd₁
    have hR_diff :
        RTilde₂ t - RTilde₁ t = blockInl n m * (PiMat₂ t - PiMat₁ t) * (blockInl n m)ᵀ := by
      simp only [RTilde₁, RTilde₂, forwardRiccatiBlockR2_eq, symmBlockMat_eq_sum,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
    have hR_psd : (RTilde₂ t - RTilde₁ t).PosSemidef := by
      rw [hR_diff]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        (hP_psd t ht).conjTranspose_mul_mul_same (blockInl n m)ᵀ
    simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_inv_sub_inv_posSemidef hpd₁ hR_psd).conjTranspose_mul_mul_same (LTilde₁ t)
  · filter_upwards [ae_restrict_mem measurableSet_Icc, h₁.2.2.2.2, h₂.2.2.2.2,
      ae_posDef_of_isUniformlyPosDefOn h₂.2.2.2.1] with t ht hd₁ hd₂ hpd₂
    exact (hd₂.sub hd₁).congr_deriv
      (forwardRiccati2RHS_sub_eq c w t (PiMat₁ t) (PiMat₂ t) (h₁.2.1 t ht) (h₂.2.1 t ht) hpd₂.1)
/-- Monotonicity of `IsForwardRiccati2Sol` given `PiMat₂ - PiMat₁ ≥ 0` on `[0, T]`. -/
theorem posSemidef_sub_of_isForwardRiccati2Sol_of_posSemidef_sub {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam₁ lam₂ : ℝ}
    {PiMat₁ PiMat₂ PiTilde₁ PiTilde₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hP₁ : MemDetLinfty T PiMat₁)
    (hP₂ : MemDetLinfty T PiMat₂) (hP_psd : ∀ t ∈ Icc (0 : ℝ) T, (PiMat₂ t - PiMat₁ t).PosSemidef)
    (h₁ : IsForwardRiccati2Sol T c w lam₁ PiMat₁ PiTilde₁)
    (h₂ : IsForwardRiccati2Sol T c w lam₂ PiMat₂ PiTilde₂) (hlam : lam₁ ≤ lam₂) :
    ∀ t ∈ Icc (0 : ℝ) T, (PiTilde₂ t - PiTilde₁ t).PosSemidef := by
  obtain ⟨ATildeCl, M, hAcl, hM, hM_psd, hderiv⟩ :=
    riccati2_sub_setup hc hw hP₁ hP₂ hP_psd h₁ h₂
  refine posSemidef_of_backward_lyapunov_posSemidef hAcl hM (h₂.1.sub h₁.1)
    (fun t ht ↦ (h₂.2.1 t ht).sub (h₁.2.1 t ht)) hderiv hM_psd ?_
  rw [h₂.2.2.1, h₁.2.2.1, ← sub_smul]; exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hlam)
/-- Monotonicity (`lam₁ ≤ lam₂`) of `IsForwardRiccati2Sol` coupled to `IsForwardRiccati1Sol`. -/
theorem posSemidef_sub_of_isForwardRiccati2Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam₁ lam₂ : ℝ}
    {PiMat₁ PiMat₂ PiTilde₁ PiTilde₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (h1₁ : IsForwardRiccati1Sol T c w lam₁ PiMat₁) (h1₂ : IsForwardRiccati1Sol T c w lam₂ PiMat₂)
    (h2₁ : IsForwardRiccati2Sol T c w lam₁ PiMat₁ PiTilde₁)
    (h2₂ : IsForwardRiccati2Sol T c w lam₂ PiMat₂ PiTilde₂) (hlam : lam₁ ≤ lam₂) :
    ∀ t ∈ Icc (0 : ℝ) T, (PiTilde₂ t - PiTilde₁ t).PosSemidef :=
  posSemidef_sub_of_isForwardRiccati2Sol_of_posSemidef_sub hc hw h1₁.memDetLinfty
    h1₂.memDetLinfty (posSemidef_sub_of_isForwardRiccati1Sol hc hw h1₁ h1₂ hlam) h2₁ h2₂ hlam
/-- **Strict Monotonicity (`lam₁ < lam₂`) of `IsForwardRiccati2Sol`** (`Proposition 3.3`,
`lines 800–801, 876–886` of `main.tex`). -/
theorem posDef_sub_of_isForwardRiccati2Sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam₁ lam₂ : ℝ}
    {PiMat₁ PiMat₂ PiTilde₁ PiTilde₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (h1₁ : IsForwardRiccati1Sol T c w lam₁ PiMat₁) (h1₂ : IsForwardRiccati1Sol T c w lam₂ PiMat₂)
    (h2₁ : IsForwardRiccati2Sol T c w lam₁ PiMat₁ PiTilde₁)
    (h2₂ : IsForwardRiccati2Sol T c w lam₂ PiMat₂ PiTilde₂) (hlam : lam₁ < lam₂) :
    ∀ t ∈ Icc (0 : ℝ) T, (PiTilde₂ t - PiTilde₁ t).PosDef := by
  obtain ⟨ATildeCl, M, hAcl, hM, hM_psd, hderiv⟩ := riccati2_sub_setup hc hw h1₁.memDetLinfty
    h1₂.memDetLinfty (posSemidef_sub_of_isForwardRiccati1Sol hc hw h1₁ h1₂ hlam.le) h2₁ h2₂
  refine posDef_of_backward_lyapunov_posDef hAcl hM (h2₂.1.sub h2₁.1)
    (fun t ht ↦ (h2₂.2.1 t ht).sub (h2₁.2.1 t ht)) hderiv hM_psd ?_
  rw [h2₂.2.2.1, h2₁.2.2.1, ← sub_smul]; exact Matrix.PosDef.one.smul (sub_pos.mpr hlam)
/-- **Uniqueness of `IsForwardRiccati2Sol` on `[0, T]`** (`Corollary 3.2`, `lines 520–528`). -/
theorem IsForwardRiccati2Sol.eqOn {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {lam : ℝ} {PiMat PiTilde₁ PiTilde₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w) (hPi : MemDetLinfty T PiMat)
    (h₁ : IsForwardRiccati2Sol T c w lam PiMat PiTilde₁)
    (h₂ : IsForwardRiccati2Sol T c w lam PiMat PiTilde₂) :
    EqOn PiTilde₁ PiTilde₂ (Icc (0 : ℝ) T) := fun t ht ↦ by
  have h0 : ∀ s ∈ Icc (0 : ℝ) T, (PiMat s - PiMat s).PosSemidef := fun s _ ↦ by
    simp [Matrix.PosSemidef.zero]
  have h12 :=
    posSemidef_sub_of_isForwardRiccati2Sol_of_posSemidef_sub hc hw hPi hPi h0 h₁ h₂ le_rfl t ht
  have h21 :=
    posSemidef_sub_of_isForwardRiccati2Sol_of_posSemidef_sub hc hw hPi hPi h0 h₂ h₁ le_rfl t ht
  exact (sub_eq_zero.mp (eq_zero_of_posSemidef_and_neg h12 (by simpa using h21))).symm

/-- Nonnegativity propagation for `IsForwardRiccati1Sol` under `IsSimplifiedWeights`
(`Proposition 3.3`, `lines 799, 816–850` of `main.tex`). -/
theorem posSemidef_of_isForwardRiccati1Sol_of_initial_posSemidef {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (hPi : IsForwardRiccati1Sol T c w lam PiMat) (h0 : (PiMat 0).PosSemidef) :
    ∀ t ∈ Icc (0 : ℝ) T, (PiMat t).PosSemidef := by
  let L := fun t ↦ forwardRiccatiColL1 c w t (PiMat t)
  let R := fun t ↦ forwardRiccatiBlockR1 w t (PiMat t); let N := fun t ↦ (L t)ᵀ * (R t)⁻¹ * L t
  have hL_mem := memDetLinfty_forwardRiccatiColL1 hc hw hPi.memDetLinfty
  have hRi_mem :=
    hPi.2.2.2.1.memDetLinfty_inv (memDetLinfty_forwardRiccatiBlockR1 hw hPi.memDetLinfty)
  refine posSemidef_of_forward_lyapunov_posSemidef hc.1
    ((hL_mem.transpose.mul hRi_mem).mul hL_mem) hPi.1 ?_ ?_ h0
  · filter_upwards [hPi.2.2.2.2, hsimp.2.2] with t hd ⟨hQt, _⟩
    exact hd.congr_deriv (by rw [forwardRiccati1RHS_def, hQt, add_zero])
  · filter_upwards [ae_posDef_of_isUniformlyPosDefOn hPi.2.2.2.1] with t hpd
    simpa only [N, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_inv_posSemidef hpd).conjTranspose_mul_mul_same (L t)
/-- Nonnegativity propagation for `IsForwardRiccati2Sol` under `IsSimplifiedWeights`
(`Proposition 3.3`, `lines 799, 824–850` of `main.tex`). -/
theorem posSemidef_of_isForwardRiccati2Sol_of_initial_posSemidef {n m : ℕ} {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} {w : MeanFieldWeights n m} {lam : ℝ}
    {PiMat PiTilde : ℝ → Matrix (Fin n) (Fin n) ℝ} (hc : IsBoundedCoeffs T c)
    (hw : IsBoundedSymmWeights T w) (hsimp : IsSimplifiedWeights T w)
    (hPi : MemDetLinfty T PiMat) (hPiTilde : IsForwardRiccati2Sol T c w lam PiMat PiTilde)
    (h0 : (PiTilde 0).PosSemidef) : ∀ t ∈ Icc (0 : ℝ) T, (PiTilde t).PosSemidef := by
  let L := fun t ↦ forwardRiccatiColL2 c w t (PiTilde t)
  let R := fun t ↦ forwardRiccatiBlockR2 w t (PiMat t); let N := fun t ↦ (L t)ᵀ * (R t)⁻¹ * L t
  have hL_mem := memDetLinfty_forwardRiccatiColL2 hc hw hPiTilde.memDetLinfty
  have hRi_mem := hPiTilde.2.2.2.1.memDetLinfty_inv (memDetLinfty_forwardRiccatiBlockR2 hw hPi)
  refine posSemidef_of_forward_lyapunov_posSemidef hc.memDetLinfty_ATilde
    ((hL_mem.transpose.mul hRi_mem).mul hL_mem) hPiTilde.1 ?_ ?_ h0
  · filter_upwards [hPiTilde.2.2.2.2, hsimp.2.2] with t hd ⟨_, hQt, _⟩
    exact hd.congr_deriv (by rw [forwardRiccati2RHS_def, hQt, add_zero])
  · filter_upwards [ae_posDef_of_isUniformlyPosDefOn hPiTilde.2.2.2.1] with t hpd
    simpa only [N, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posDef_inv_posSemidef hpd).conjTranspose_mul_mul_same (L t)

end BlockSchurAndRiccatiAlgebra

end Papers.arxiv_2412_20650

end
