module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brij Nandan Tripathi, Hanumant Singh
   Shekhawat, Seip Weiland, "Tensor-based empirical interpolation method and its application in
   model reduction", arXiv:2410.21770, https://arxiv.org/abs/2410.21770. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21770.TensorOperators

/-!
# Vectorized TEIM, Greedy Index Selection, and Rectangular Grid Collapse

Formalization of Section 3 (`\label{section:sec2}` through `\label{lem:lem61}`) and Appendix A
of Tripathi, Shekhawat, and Weiland,
*"Tensor-based empirical interpolation method and its application in model reduction"*
(`arXiv:2410.21770`):

1. **Vectorized Khatri–Rao TEIM approximation** (`teimVecApprox`, `teimVecApprox_eq_mul`,
   `vec_teimVecApprox`, `maskOp_teimVecApprox`, `teimVecApprox_tensorPodSynthesisOp`).
2. **Appendix A 1D DEIM and Algorithm 1 (TEIM) greedy selection** (`deimRowSelector`,
   `deimRowSelector_injective`, `isUnit_deimRowSelector_mul`, `teimAlgorithmPoints`,
   `teimRowSelector`, `teimColSelector`, `teimResidualMatrix`, `isUnit_maskedSynthesisMatrix_teim`,
   `teimAlgorithmPoints_eq_prod`).
3. **Rank-one argmax separation and rectangular-grid collapse** (`outerProduct_abs_max`,
   `outerProduct_firstArgmax`, `teimCollapsedRowSelector`, `teimCollapsedColSelector`, repaired
   `teim_khatriRao_eq_kronecker`, and formal disproof `theorem1_unrepaired_counterexample`).

## Source correspondence

* Appendix A, Algorithm DEIM: `deimRowSelector`, `deimRowSelector_injective`,
  `isUnit_deimRowSelector_mul`.
* Section 3, Algorithm 1: `teimAlgorithmPoints`, `teimRowSelector`,
  `teimColSelector`, `teimResidualMatrix`, `isUnit_maskedSynthesisMatrix_teim`,
  `teimAlgorithmPoints_eq_prod`.
* Section 3, eqs. `\label{eq14}` & `\label{eq56}`: `teimVecApprox`, `teimVecApprox_eq_mul`,
  `vec_teimVecApprox`, `maskOp_teimVecApprox`, `teimVecApprox_tensorPodSynthesisOp`.
* Section 3.1, Lemma 4: `outerProduct_abs_max`, `outerProduct_firstArgmax`.
* Section 3.1, Theorem 1 (`\label{lem:lem61}`, repaired): `teimCollapsedRowSelector`,
  `teimCollapsedColSelector`, `teim_khatriRao_eq_kronecker`, `theorem1_unrepaired_counterexample`.

## Formalization Notes

* Theorem 1 writes `P₃ᵀ(:, i) = P₁ᵀ(:, i * m₂ + 1)` and
  `P₄ᵀ(:, j) = P₁ᵀ(:, j)` for `1 ≤ i ≤ m₁`, `1 ≤ j ≤ m₂`: `i * m₂ + 1` overflows `m₁ * m₂` at
  `i = m₁`, and `P₄ᵀ(:, j)` cites `P₁ᵀ` instead of `P₂ᵀ`. The sharp index is `(i - 1) * m₂ + 1`
  with `P₂ᵀ(:, j)` (`teim_khatriRao_eq_kronecker`; disproof `theorem1_unrepaired_counterexample`).
-/

@[expose] public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2410_21770

/-! ### 1. Vectorized Khatri–Rao TEIM Approximation -/

section VectorizedTeim

variable {m₁ m₂ n₁ n₂ : ℕ}

/-- Vectorized Khatri–Rao TEIM approximation
`Ã = U₁ * (M 𝒰)⁻¹(M(A)) * U₂ᵀ = U₁ * vec_{m₁ m₂}⁻¹(M_u⁻¹ *ᵥ vec(M(A))) * U₂ᵀ`
(eqs. `\label{eq14}` and `\label{eq56}`). -/
noncomputable def teimVecApprox (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  tensorPodSynthesisOp U₁ U₂ (invMaskSynthesisOp pts U₁ U₂ (maskOp pts A))

/-- Definitional expansion of `teimVecApprox`. -/
theorem teimVecApprox_def (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    teimVecApprox pts U₁ U₂ A =
      tensorPodSynthesisOp U₁ U₂ (invMaskSynthesisOp pts U₁ U₂ (maskOp pts A)) := rfl

/-- Explicit two-sided product representation of `teimVecApprox` matching eq. `\label{eq14}`. -/
theorem teimVecApprox_eq_mul (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    teimVecApprox pts U₁ U₂ A =
      U₁ * vecUnstack m₁ m₂ ((maskedSynthesisMatrix pts U₁ U₂)⁻¹ *ᵥ
        ((maskOp pts A).vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm)) * U₂ᵀ := by
  rw [teimVecApprox_def, tensorPodSynthesisOp_eq_mul, invMaskSynthesisOp_def]

/-- Kronecker-Khatri–Rao vectorized formula for `teimVecApprox` matching eq. `\label{eq56}`. -/
theorem vec_teimVecApprox (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    (teimVecApprox pts U₁ U₂ A).vec =
      (U₂ ⊗ₖ U₁) *ᵥ (((maskedSynthesisMatrix pts U₁ U₂)⁻¹ *ᵥ
        ((maskOp pts A).vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm)) ∘
        Matrix.maskIndexEquiv m₁ m₂) := by
  rw [teimVecApprox_eq_mul, ← Matrix.kronecker_mulVec_vec]
  congr 1

/-- Interpolation consistency of `teimVecApprox`: when `M_u = maskedSynthesisMatrix pts U₁ U₂` is
invertible, `M(Ã) = M(A)`. -/
theorem maskOp_teimVecApprox (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hInv : IsUnit (maskedSynthesisMatrix pts U₁ U₂)) (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    maskOp pts (teimVecApprox pts U₁ U₂ A) = maskOp pts A :=
  maskOp_tensorPodSynthesisOp_invMaskSynthesisOp pts hInv (maskOp pts A)

/-- Subspace reproduction of `teimVecApprox`: for `A = U₁ * X * U₂ᵀ`, `teimVecApprox` recovers `A`
identically whenever `maskedSynthesisMatrix pts U₁ U₂` is invertible. -/
theorem teimVecApprox_tensorPodSynthesisOp (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hInv : IsUnit (maskedSynthesisMatrix pts U₁ U₂)) (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    teimVecApprox pts U₁ U₂ (tensorPodSynthesisOp U₁ U₂ X) =
      tensorPodSynthesisOp U₁ U₂ X := by
  rw [teimVecApprox_def, invMaskSynthesisOp_maskOp_tensorPodSynthesisOp pts hInv X]

end VectorizedTeim

/-! ### 2. Appendix A 1D DEIM and Algorithm 1 (TEIM) Selection -/

section GreedySelection

variable {m₁ m₂ n₁ n₂ : ℕ}

/-- 1D DEIM row-selection matrix `P ∈ ℝ^{m₁ × n₁}` whose `k`-th row is `e_{φ_k}ᵀ` for the greedy
index sequence `φ` produced by the 1D DEIM algorithm (Appendix A). -/
noncomputable def deimRowSelector [NeZero n₁] (U : Matrix (Fin n₁) (Fin m₁) ℝ) :
    Matrix (Fin m₁) (Fin n₁) ℝ :=
  (Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U))ᵀ

/-- Definitional expansion of `deimRowSelector`. -/
theorem deimRowSelector_def [NeZero n₁] (U : Matrix (Fin n₁) (Fin m₁) ℝ) :
    deimRowSelector U = (Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U))ᵀ := rfl

/-- Entrywise evaluation of `deimRowSelector`. -/
@[simp, grind =]
theorem deimRowSelector_apply [NeZero n₁] (U : Matrix (Fin n₁) (Fin m₁) ℝ)
    (k : Fin m₁) (i : Fin n₁) :
    deimRowSelector U k i = if i = Matrix.deimFirstIndices U k then 1 else 0 := by
  simp [deimRowSelector_def]

/-- Distinctness of the 1D DEIM interpolation indices when `U.col` is linearly independent
(Appendix A). -/
theorem deimRowSelector_injective [NeZero n₁] {U : Matrix (Fin n₁) (Fin m₁) ℝ}
    (hU : LinearIndependent ℝ U.col) :
    Function.Injective (Matrix.deimFirstIndices U) :=
  Matrix.deimFirstIndices_injective hU

/-- Invertibility of `P * U` in the 1D DEIM algorithm when `U.col` is linearly independent
(Appendix A). -/
theorem isUnit_deimRowSelector_mul [NeZero n₁] {U : Matrix (Fin n₁) (Fin m₁) ℝ}
    (hU : LinearIndependent ℝ U.col) :
    IsUnit (deimRowSelector U * U) :=
  Matrix.isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices hU

/-- Interpolation point sequence `((p₁(s), p₂(s)))_{s < m₁ * m₂}` produced by Algorithm 1. -/
noncomputable def teimAlgorithmPoints [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Fin (m₁ * m₂) → Fin n₁ × Fin n₂ :=
  Matrix.teimIndicesSeq U₁ U₂

/-- Definitional expansion of `teimAlgorithmPoints`. -/
theorem teimAlgorithmPoints_def [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    teimAlgorithmPoints U₁ U₂ = Matrix.teimIndicesSeq U₁ U₂ := rfl

/-- Row-selection matrix `P₁ ∈ ℝ^{(m₁ m₂) × n₁}` produced by Algorithm 1. -/
noncomputable def teimRowSelector [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Matrix (Fin (m₁ * m₂)) (Fin n₁) ℝ :=
  rowSelectorMatrix (teimAlgorithmPoints U₁ U₂)

/-- Definitional expansion of `teimRowSelector`. -/
theorem teimRowSelector_def [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    teimRowSelector U₁ U₂ = rowSelectorMatrix (teimAlgorithmPoints U₁ U₂) := rfl

/-- Entrywise evaluation of `teimRowSelector`. -/
@[simp, grind =]
theorem teimRowSelector_apply [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (s : Fin (m₁ * m₂)) (i : Fin n₁) :
    teimRowSelector U₁ U₂ s i = if i = (teimAlgorithmPoints U₁ U₂ s).1 then 1 else 0 := by
  simp [teimRowSelector_def]

/-- Column-selection matrix `P₂ ∈ ℝ^{(m₁ m₂) × n₂}` produced by Algorithm 1.
-/
noncomputable def teimColSelector [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Matrix (Fin (m₁ * m₂)) (Fin n₂) ℝ :=
  colSelectorMatrix (teimAlgorithmPoints U₁ U₂)

/-- Definitional expansion of `teimColSelector`. -/
theorem teimColSelector_def [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    teimColSelector U₁ U₂ = colSelectorMatrix (teimAlgorithmPoints U₁ U₂) := rfl

/-- Entrywise evaluation of `teimColSelector`. -/
@[simp, grind =]
theorem teimColSelector_apply [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (s : Fin (m₁ * m₂)) (j : Fin n₂) :
    teimColSelector U₁ U₂ s j = if j = (teimAlgorithmPoints U₁ U₂ s).2 then 1 else 0 := by
  simp [teimColSelector_def]

/-- Residual matrix `R_{(k-1)m₂ + ℓ}` at step `s = (k - 1) m₂ + ℓ` (`0`-based `s + 1 ≤ m₁ * m₂`)
of Algorithm 1 (`\label{alg:TEIM}`, eq. `\label{eq511}`). -/
noncomputable def teimResidualMatrix [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (s : ℕ) (hs : s + 1 ≤ m₁ * m₂) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.teimResidual U₁ U₂ (Matrix.teimIndicesPrefix U₁ U₂ s (Nat.le_of_succ_le hs)) hs

/-- Definitional expansion of `teimResidualMatrix`. -/
theorem teimResidualMatrix_def [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (s : ℕ) (hs : s + 1 ≤ m₁ * m₂) :
    teimResidualMatrix U₁ U₂ s hs =
      Matrix.teimResidual U₁ U₂ (Matrix.teimIndicesPrefix U₁ U₂ s (Nat.le_of_succ_le hs)) hs := rfl

/-- Unconditional invertibility of `M_u = maskedSynthesisMatrix (teimAlgorithmPoints U₁ U₂) U₁ U₂`
at termination of Algorithm 1 whenever `U₁.col` and `U₂.col` are linearly independent
(Section `\label{section:sec2}`). -/
theorem isUnit_maskedSynthesisMatrix_teim [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col) :
    IsUnit (maskedSynthesisMatrix (teimAlgorithmPoints U₁ U₂) U₁ U₂) := by
  have heq : maskedSynthesisMatrix (teimAlgorithmPoints U₁ U₂) U₁ U₂ =
      Matrix.teimMaskMatrix U₁ U₂ := by
    ext a b
    simp [teimAlgorithmPoints_def, Matrix.teimIndices_def, Matrix.teimIndicesSeq_def]
  rw [heq]
  exact Matrix.isUnit_teimMaskMatrix hU₁ hU₂

/-- Cartesian product structure of `teimAlgorithmPoints`: for linearly independent `U₁.col` and
`U₂.col`, `teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (k, l))` equals
`(Matrix.deimFirstIndices U₁ k, Matrix.deimFirstIndices U₂ l)`. -/
theorem teimAlgorithmPoints_eq_prod [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (k : Fin m₁) (l : Fin m₂) :
    teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (k, l)) =
      (Matrix.deimFirstIndices U₁ k, Matrix.deimFirstIndices U₂ l) := by
  simpa [teimAlgorithmPoints_def, Matrix.teimIndicesSeq_def, Matrix.teimIndices_def] using
    Matrix.teimIndices_eq_prod hU₁ hU₂ (k, l)

end GreedySelection

/-! ### 3. Lemma 4 (Outer-Product Argmax) and Repaired Theorem 1 (Rectangular Grid) -/

section RectangularGrid

variable {m₁ m₂ n₁ n₂ : ℕ}

private lemma deimFirstIndicesPrefix_zero_col {n k : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin k) ℝ) (hk : 1 ≤ k) :
    Matrix.deimFirstIndicesPrefix U 1 hk (0 : Fin 1) =
      Matrix.deimFirstArgmax (fun i ↦ U i ⟨0, hk⟩) := by
  change Fin.snoc (α := fun _ ↦ Fin n)
    (Matrix.deimFirstIndicesPrefix U 0 (Nat.le_of_succ_le hk))
    (Matrix.deimFirstArgmax (Matrix.deimResidual
      (Matrix.deimPrefixMatrix U 0 (Nat.le_of_succ_le hk))
      (Matrix.deimFirstIndicesPrefix U 0 (Nat.le_of_succ_le hk))
      (fun i ↦ U i ⟨0, hk⟩))) (Fin.last 0) = _
  rw [Fin.snoc_last]
  congr 1
  ext i
  simp [Matrix.deimResidual_def]

private lemma deimFirstIndices_fin_two_zero {n : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin 2) ℝ) :
    Matrix.deimFirstIndices U 0 = Matrix.deimFirstArgmax (fun i ↦ U i 0) := by
  rw [Matrix.deimFirstIndices_def]
  change Fin.snoc (α := fun _ ↦ Fin n) (Matrix.deimFirstIndicesPrefix U 1 (by decide))
    (Matrix.deimFirstArgmax (Matrix.deimResidual
      (Matrix.deimPrefixMatrix U 1 (by decide))
      (Matrix.deimFirstIndicesPrefix U 1 (by decide))
      (fun i ↦ U i 1))) ((0 : Fin 1).castSucc) = _
  rw [Fin.snoc_castSucc]
  exact deimFirstIndicesPrefix_zero_col U (by decide)

/-- **Lemma 4** (`\label{lem:lem521}`, general maximizer form): if `i` maximizes `|a|` and `j`
maximizes `|b|`, then `(i, j)` maximizes `|(a ⊗ b) p q| = |a p * b q|`. -/
theorem outerProduct_abs_max (a : Fin m₁ → ℝ) (b : Fin m₂ → ℝ) (i : Fin m₁) (j : Fin m₂)
    (ha : ∀ p : Fin m₁, |a p| ≤ |a i|) (hb : ∀ q : Fin m₂, |b q| ≤ |b j|)
    (p : Fin m₁) (q : Fin m₂) :
    |vecMulVec a b p q| ≤ |vecMulVec a b i j| := by
  simp only [vecMulVec_apply, abs_mul]
  exact mul_le_mul (ha p) (hb q) (abs_nonneg _) (abs_nonneg _)

/-- **Lemma 4** (`\label{lem:lem521}`, deterministic tie-breaking form): for nonzero vectors
`a : Fin m₁ → ℝ` and `b : Fin m₂ → ℝ`, the lexicographically first maximizer of `|a ⊗ b|` is
`(deimFirstArgmax a, deimFirstArgmax b)`. -/
theorem outerProduct_firstArgmax [NeZero m₁] [NeZero m₂]
    {a : Fin m₁ → ℝ} {b : Fin m₂ → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Matrix.deimFirstArgmaxMat (vecMulVec a b) =
      (Matrix.deimFirstArgmax a, Matrix.deimFirstArgmax b) :=
  Matrix.deimFirstArgmaxMat_vecMulVec ha hb

/-- Collapsed `m₁ × n₁` row-selection matrix `P₃` constructed from the first column (`l = 0`) of
each outer-loop block of `P₁`: `P₃ᵀ(:, i) = P₁ᵀ(:, (i - 1) * m₂ + 1)` in 1-based indexing
(repaired Theorem 1). -/
noncomputable def teimCollapsedRowSelector [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hm₂ : 0 < m₂) : Matrix (Fin m₁) (Fin n₁) ℝ :=
  Matrix.of fun i a ↦ teimRowSelector U₁ U₂ (finProdFinEquiv (i, ⟨0, hm₂⟩)) a

/-- Definitional expansion of `teimCollapsedRowSelector`. -/
theorem teimCollapsedRowSelector_def [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hm₂ : 0 < m₂) :
    teimCollapsedRowSelector U₁ U₂ hm₂ =
      Matrix.of fun i a ↦ teimRowSelector U₁ U₂ (finProdFinEquiv (i, ⟨0, hm₂⟩)) a := rfl

/-- Entrywise evaluation of `teimCollapsedRowSelector`. -/
@[simp, grind =]
theorem teimCollapsedRowSelector_apply [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hm₂ : 0 < m₂) (i : Fin m₁) (a : Fin n₁) :
    teimCollapsedRowSelector U₁ U₂ hm₂ i a =
      if a = (teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (i, ⟨0, hm₂⟩))).1 then 1 else 0 := by
  simp [teimCollapsedRowSelector_def]

/-- Collapsed `m₂ × n₂` column-selection matrix `P₄` constructed from the first outer-loop block
(`k = 0`) of `P₂`: `P₄ᵀ(:, j) = P₂ᵀ(:, j)` in 1-based indexing (repaired Theorem 1). -/
noncomputable def teimCollapsedColSelector [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hm₁ : 0 < m₁) : Matrix (Fin m₂) (Fin n₂) ℝ :=
  Matrix.of fun j b ↦ teimColSelector U₁ U₂ (finProdFinEquiv (⟨0, hm₁⟩, j)) b

/-- Definitional expansion of `teimCollapsedColSelector`. -/
theorem teimCollapsedColSelector_def [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hm₁ : 0 < m₁) :
    teimCollapsedColSelector U₁ U₂ hm₁ =
      Matrix.of fun j b ↦ teimColSelector U₁ U₂ (finProdFinEquiv (⟨0, hm₁⟩, j)) b := rfl

/-- Entrywise evaluation of `teimCollapsedColSelector`. -/
@[simp, grind =]
theorem teimCollapsedColSelector_apply [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (hm₁ : 0 < m₁) (j : Fin m₂) (b : Fin n₂) :
    teimCollapsedColSelector U₁ U₂ hm₁ j b =
      if b = (teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (⟨0, hm₁⟩, j))).2 then 1 else 0 := by
  simp [teimCollapsedColSelector_def]

/-- **Repaired Theorem 1**: when `U₁.col` and `U₂.col` are linearly
independent (`0 < m₁`, `0 < m₂`), the Khatri–Rao product `P₁ᵀ ⊙ₖᵣ P₂ᵀ` collapses to the Kronecker
product `P₃ᵀ ⊗ₖ P₄ᵀ` where `P₃ᵀ(:, i) = P₁ᵀ(:, (i - 1) * m₂ + 1)` and `P₄ᵀ(:, j) = P₂ᵀ(:, j)`. -/
theorem teim_khatriRao_eq_kronecker [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    ((teimRowSelector U₁ U₂).submatrix finProdFinEquiv id)ᵀ ⊙ₖᵣ
        ((teimColSelector U₁ U₂).submatrix finProdFinEquiv id)ᵀ =
      (teimCollapsedRowSelector U₁ U₂ hm₂)ᵀ ⊗ₖ (teimCollapsedColSelector U₁ U₂ hm₁)ᵀ := by
  ext ⟨a, b⟩ ⟨i, j⟩
  have h1 := Matrix.teimIndices_fst_eq hU₁ hU₂ hm₂ i
  have h2 := Matrix.teimIndices_snd_eq hU₁ hU₂ hm₁ j
  have hij := Matrix.teimIndices_eq_prod hU₁ hU₂ (i, j)
  simp only [Matrix.khatriRao_apply, kroneckerMap_apply, transpose_apply, submatrix_apply, id_eq,
    teimRowSelector_apply, teimColSelector_apply, teimCollapsedRowSelector_apply,
    teimCollapsedColSelector_apply, teimAlgorithmPoints_def, Matrix.teimIndicesSeq_def]
  change (if a = (Matrix.teimIndices U₁ U₂ (i, j)).1 then (1 : ℝ) else 0) *
      (if b = (Matrix.teimIndices U₁ U₂ (i, j)).2 then 1 else 0) =
    (if a = (Matrix.teimIndices U₁ U₂ (i, ⟨0, hm₂⟩)).1 then 1 else 0) *
      (if b = (Matrix.teimIndices U₁ U₂ (⟨0, hm₁⟩, j)).2 then 1 else 0)
  rw [h1, h2, congrArg Prod.fst hij, congrArg Prod.snd hij]

/-- **Formal counterexample disproving the literal index formulas in Theorem 1**: on `n₁ = n₂ =
2`, `m₁ = m₂ = 2` with orthonormal `U₁ = I₂` and
`U₂ = !![0, 1; 1, 0]`:
1. The literal 1-based formula `i * m₂ + 1` at `i = m₁ = 2` equals `5 > m₁ * m₂ = 4` (exceeding
   the `4` columns of `P₁ᵀ`), and at 1-based `i = 1` (0-based `i = 0`) selects column `2`
   (`0 * m₂ + 1` in 1-based = `1`, or `1 * m₂` in 0-based) where `P₁ᵀ` differs from column `0`;
2. Setting `P₄ᵀ(:, j) = P₁ᵀ(:, j)` instead of `P₂ᵀ(:, j)` violates `P₁ᵀ ⊙ₖᵣ P₂ᵀ = P₃ᵀ ⊗ₖ P₄ᵀ`.
-/
theorem theorem1_unrepaired_counterexample :
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let P₁ := teimRowSelector U₁ U₂
    let P₂ := teimColSelector U₁ U₂
    let P₃ := teimCollapsedRowSelector U₁ U₂ (by decide : 0 < 2)
    let P₄bad : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun j b ↦ P₁ (finProdFinEquiv (⟨0, by decide⟩, j)) b
    (2 * 2 + 1 > 2 * 2) ∧
      (P₁ᵀ.col ⟨0, by decide⟩ ≠ P₁ᵀ.col ⟨2, by decide⟩) ∧
      (((P₁.submatrix finProdFinEquiv id)ᵀ ⊙ₖᵣ (P₂.submatrix finProdFinEquiv id)ᵀ) ≠
        P₃ᵀ ⊗ₖ P₄badᵀ) := by
  intro U₁ U₂ P₁ P₂ P₃ P₄bad
  have hU₁ : LinearIndependent ℝ U₁.col := by
    rw [← Matrix.mulVec_injective_iff]
    intro x y hxy
    simpa [U₁] using hxy
  have hU₂ : LinearIndependent ℝ U₂.col := by
    rw [← Matrix.mulVec_injective_iff]
    intro x y hxy
    have h0 : x 1 = y 1 := by
      simpa [U₂, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 0
    have h1 : x 0 = y 0 := by
      simpa [U₂, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxy 1
    ext i
    fin_cases i <;> simp [h0, h1]
  have hp_id : Matrix.deimFirstIndices U₁ = id := Matrix.deimFirstIndices_one_eq_id 2
  have hp0 : Matrix.deimFirstIndices U₁ 0 = 0 := congrFun hp_id 0
  have hp1 : Matrix.deimFirstIndices U₁ 1 = 1 := congrFun hp_id 1
  have hq0 : Matrix.deimFirstIndices U₂ 0 = 1 := by
    rw [deimFirstIndices_fin_two_zero]
    by_contra hne
    have hlt := (Matrix.deimFirstArgmax (fun j ↦ U₂ j 0)).isLt
    have h0 : Matrix.deimFirstArgmax (fun j ↦ U₂ j 0) = 0 := by omega
    have hne0 := @Matrix.deimFirstArgmax_apply_ne_zero 2 _ (fun j ↦ U₂ j 0) (fun hz ↦ by
      have hz1 := congrFun hz 1
      simp [U₂] at hz1)
    rw [h0] at hne0
    simp [U₂] at hne0
  refine ⟨by decide, ?_, ?_⟩
  · intro hcol
    have h0 := congrFun hcol (0 : Fin 2)
    have h00 : finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = ⟨0, by decide⟩ := rfl
    have h10 : finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = ⟨2, by decide⟩ := rfl
    have hpt0 : (teimAlgorithmPoints U₁ U₂ ⟨0, by decide⟩).1 = 0 := by
      have h := teimAlgorithmPoints_eq_prod hU₁ hU₂ 0 0
      rw [h00, hp0] at h
      exact congrArg Prod.fst h
    have hpt2 : (teimAlgorithmPoints U₁ U₂ ⟨2, by decide⟩).1 = 1 := by
      have h := teimAlgorithmPoints_eq_prod hU₁ hU₂ 1 0
      rw [h10, hp1] at h
      exact congrArg Prod.fst h
    simp only [P₁, col_apply, transpose_apply, teimRowSelector_apply] at h0
    rw [hpt0, hpt2] at h0
    simp at h0
  · intro heq
    have hent := congrFun (congrFun heq (0, 1)) (0, 0)
    have hpt00 : teimAlgorithmPoints U₁ U₂ (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) =
        (0, 1) := by
      rw [teimAlgorithmPoints_eq_prod hU₁ hU₂ 0 0, hp0, hq0]
    simp only [P₁, P₂, P₃, P₄bad, Matrix.khatriRao_apply, kroneckerMap_apply, transpose_apply,
      submatrix_apply, id_eq, of_apply, teimRowSelector_apply, teimColSelector_apply,
      teimCollapsedRowSelector_apply] at hent
    change
      (if (0 : Fin 2) = (teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (0, 0))).1 then 1 else 0) *
        (if (1 : Fin 2) = (teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (0, 0))).2 then 1 else 0) =
      (if (0 : Fin 2) = (teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (0, 0))).1 then 1 else 0) *
        (if (1 : Fin 2) = (teimAlgorithmPoints U₁ U₂ (finProdFinEquiv (0, 0))).1 then 1 else 0)
      at hent
    rw [hpt00] at hent
    simp at hent

end RectangularGrid

end Papers.arxiv_2410_21770
