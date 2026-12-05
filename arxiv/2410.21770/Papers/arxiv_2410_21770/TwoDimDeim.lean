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

public import Papers.arxiv_2410_21770.TeimSelection

/-!
# 2D-DEIM Equivalence, Kronecker Commutation Factorization, and Matrix TEIM

Formalization of Sections 3.1 (Algorithm 2 through Theorem 3), 3.2, 3.3, and 3.4 of Tripathi,
Shekhawat, and Weiland,
*"Tensor-based empirical interpolation method and its application in model reduction"*
(`arXiv:2410.21770`):

1. **Algorithm 2 (2D-DEIM) and Theorem 2** (`twoDimDeimRowSelector`, `twoDimDeimColSelector`,
   `teim_eq_twoDimDeim`).
2. **Definition 2 (commutation matrix) and Theorem 3** (`commutationPermMatrix`,
   `commutationPermMatrix_eq_kroneckerComm`, `commutationPermMatrixSq`, repaired
   `vec_maskOp_tensorPodSynthesisOp_twoDimDeim`, `vec_invMaskSynthesisOp_twoDimDeim`,
   `vec_inv_maskOp_tensorPodSynthesisOp_twoDimDeim`,
   `theorem3_part1_unrepaired_counterexample`).
3. **Fast two-sided matrix TEIM and Frobenius error bound** (`maskVec_maskOp_eq_vecd`,
   `teimMatrixApprox`, `teimMatrixApprox_eq_teimVecApprox`, `teimMatrixApprox_interp`,
   `teimMatrixApprox_reproduces`, `teimMatrixApprox_frobenius_error_bound`).
4. **Online complexity counts and orthogonal remainder decompositions**
   (`teimOnlineMulCountLR`, `teimOnlineMulCountRL`, `deimOnlineMulCount`,
   `teimOnlineMulCountLR_lt_RL_iff`, `teimOnlineMulCount_lt_deim`,
   `complexity_direction_counterexample`, `teimFourBlockDecomp`, `deimTwoBlockDecomp`).

## Source correspondence

* Section 3.1, Algorithm 2 & Theorem 2:
  `twoDimDeimRowSelector`, `twoDimDeimColSelector`, `teim_eq_twoDimDeim`.
* Section 3.1, Definition 2 & Theorem 3 (`\label{lem:lem62}`, repaired Part 1):
  `commutationPermMatrix`, `commutationPermMatrix_eq_kroneckerComm`, `commutationPermMatrixSq`,
  `vec_maskOp_tensorPodSynthesisOp_twoDimDeim`, `vec_invMaskSynthesisOp_twoDimDeim`,
  `vec_inv_maskOp_tensorPodSynthesisOp_twoDimDeim`, `theorem3_part1_unrepaired_counterexample`.
* Section 3.2, eq. `\label{eq416}`: `maskVec_maskOp_eq_vecd`, `teimMatrixApprox`,
  `teimMatrixApprox_eq_teimVecApprox`, `teimMatrixApprox_interp`, `teimMatrixApprox_reproduces`,
  `teimMatrixApprox_frobenius_error_bound`.
* Section 3.3 & Table `\label{tab:table41}`:
  `teimOnlineMulCountLR`, `teimOnlineMulCountRL`, `deimOnlineMulCount`,
  `teimOnlineMulCountLR_lt_RL_iff`, `teimOnlineMulCount_lt_deim`,
  `complexity_direction_counterexample`.
* Section 3.4, eqs. `\label{eq41116}` & `\label{eq41117}`:
  `teimFourBlockDecomp`, `deimTwoBlockDecomp`.

## Formalization Notes

* Theorem 3, Part 1 writes
  `vec(M(𝒰 X)) = (Pᵀ (P₆ U₂) ⊗_k (P₅ U₁)) vec(X)` with `P = P_{n₁ n₂}`, which is non-conformable
  when `(n₁, n₂) ≠ (m₁, m₂)` and false when `(n₁, n₂) = (m₁, m₂) = (2, 3)`. The sharp matrix is
  `P_{m₂ m₁}ᵀ` (`vec_maskOp_tensorPodSynthesisOp_twoDimDeim`; disproof
  `theorem3_part1_unrepaired_counterexample`).
* Section 3.3 states that left-to-right evaluation
  (`n₁ n₂ m₂ + n₁ m₁ m₂`) is cheaper than right-to-left (`n₁ n₂ m₁ + n₂ m₁ m₂`) when `m₁ < m₂`;
  the inequality is reversed (`teimOnlineMulCountLR_lt_RL_iff`,
  `complexity_direction_counterexample`).
-/

@[expose] public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2410_21770

/-! ### 1. Algorithm 2 (2D-DEIM), Definition 2, Theorem 3, and Fast Matrix Form -/

section TwoDimDeimAndFactorization

variable {m₁ m₂ n₁ n₂ : ℕ}

/-- Row-selection matrix `P₅ ∈ ℝ^{m₁ × n₁}` produced by Algorithm 2 via
1D DEIM on the columns of `U₁`. -/
noncomputable def twoDimDeimRowSelector [NeZero n₁] (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) :
    Matrix (Fin m₁) (Fin n₁) ℝ :=
  deimRowSelector U₁

/-- Definitional expansion of `twoDimDeimRowSelector`. -/
theorem twoDimDeimRowSelector_def [NeZero n₁] (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) :
    twoDimDeimRowSelector U₁ = deimRowSelector U₁ := rfl

/-- Entrywise evaluation of `twoDimDeimRowSelector`. -/
@[simp, grind =]
theorem twoDimDeimRowSelector_apply [NeZero n₁] (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ)
    (i : Fin m₁) (a : Fin n₁) :
    twoDimDeimRowSelector U₁ i a = if a = Matrix.deimFirstIndices U₁ i then 1 else 0 := by
  simp [twoDimDeimRowSelector_def]

/-- Column-selection matrix `P₆ ∈ ℝ^{m₂ × n₂}` produced by Algorithm 2 via
1D DEIM on the columns of `U₂`. -/
noncomputable def twoDimDeimColSelector [NeZero n₂] (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    Matrix (Fin m₂) (Fin n₂) ℝ :=
  deimRowSelector U₂

/-- Definitional expansion of `twoDimDeimColSelector`. -/
theorem twoDimDeimColSelector_def [NeZero n₂] (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    twoDimDeimColSelector U₂ = deimRowSelector U₂ := rfl

/-- Entrywise evaluation of `twoDimDeimColSelector`. -/
@[simp, grind =]
theorem twoDimDeimColSelector_apply [NeZero n₂] (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (j : Fin m₂) (b : Fin n₂) :
    twoDimDeimColSelector U₂ j b = if b = Matrix.deimFirstIndices U₂ j then 1 else 0 := by
  simp [twoDimDeimColSelector_def]

/-- **Theorem 2**: the collapsed TEIM selectors `P₃` and `P₄` equal the 1D DEIM
selectors `P₅` and `P₆` obtained from Algorithm 2. -/
theorem teim_eq_twoDimDeim [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    teimCollapsedRowSelector U₁ U₂ hm₂ = twoDimDeimRowSelector U₁ ∧
      teimCollapsedColSelector U₁ U₂ hm₁ = twoDimDeimColSelector U₂ := by
  refine ⟨?_, ?_⟩
  · ext i a
    have h1 := Matrix.teimIndices_fst_eq hU₁ hU₂ hm₂ i
    rw [Matrix.teimIndices_def, Function.comp_apply] at h1
    simp [teimCollapsedRowSelector_apply, twoDimDeimRowSelector_apply, teimAlgorithmPoints_def,
      Matrix.teimIndicesSeq_def, h1]
  · ext j b
    have h2 := Matrix.teimIndices_snd_eq hU₁ hU₂ hm₁ j
    rw [Matrix.teimIndices_def, Function.comp_apply] at h2
    simp [teimCollapsedColSelector_apply, twoDimDeimColSelector_apply, teimAlgorithmPoints_def,
      Matrix.teimIndicesSeq_def, h2]

/-- **Definition 2**: Kronecker commutation permutation matrix
`P_{mn} = ∑ i, ∑ j, E_{ij} ⊗ₖ E_{ij}ᵀ` where `E_{ij} = e_i e_jᵀ` of order `m × n`. -/
def commutationPermMatrix (m n : ℕ) : Matrix (Fin m × Fin n) (Fin n × Fin m) ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    (Matrix.single i j (1 : ℝ)) ⊗ₖ (Matrix.single i j (1 : ℝ))ᵀ

/-- Definitional expansion of `commutationPermMatrix`. -/
theorem commutationPermMatrix_def (m n : ℕ) :
    commutationPermMatrix m n =
      ∑ i : Fin m, ∑ j : Fin n,
        (Matrix.single i j (1 : ℝ)) ⊗ₖ (Matrix.single i j (1 : ℝ))ᵀ := rfl

/-- Identification of `commutationPermMatrix m n` with `Matrix.kroneckerComm ℝ (Fin m) (Fin n)`
(Definition 2). -/
theorem commutationPermMatrix_eq_kroneckerComm (m n : ℕ) :
    commutationPermMatrix m n = Matrix.kroneckerComm ℝ (Fin m) (Fin n) :=
  (Matrix.kroneckerComm_eq_sum_single (R := ℝ) (m := Fin m) (n := Fin n)).symm

/-- Entrywise evaluation of `commutationPermMatrix m n`: the `(i, j)` sub-matrix has `1` at the
`(j, i)` position and `0` elsewhere (Definition 2). -/
@[simp, grind =]
theorem commutationPermMatrix_apply (m n : ℕ) (a : Fin m) (b : Fin n) (c : Fin n) (d : Fin m) :
    commutationPermMatrix m n (a, b) (c, d) = if a = d ∧ b = c then 1 else 0 := by
  rw [commutationPermMatrix_eq_kroneckerComm, Matrix.kroneckerComm_apply]
  simp [Prod.ext_iff, and_comm]

/-- Square `(m * n) × (m * n)` commutation matrix `P_{mn}` flattened in row-major order on rows and
column-major order on columns so that `vec_{nm}(Xᵀ) = P_{mn} *ᵥ vec_{mn}(X)`. -/
def commutationPermMatrixSq (m n : ℕ) : Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  (commutationPermMatrix m n).submatrix finProdFinEquiv.symm (Matrix.maskIndexEquiv m n).symm

/-- Definitional expansion of `commutationPermMatrixSq`. -/
theorem commutationPermMatrixSq_def (m n : ℕ) :
    commutationPermMatrixSq m n =
      (commutationPermMatrix m n).submatrix finProdFinEquiv.symm
        (Matrix.maskIndexEquiv m n).symm := rfl

/-- Entrywise evaluation of `commutationPermMatrixSq`. -/
@[simp, grind =]
theorem commutationPermMatrixSq_apply (m n : ℕ) (r c : Fin (m * n)) :
    commutationPermMatrixSq m n r c =
      if (finProdFinEquiv.symm r).1 = ((Matrix.maskIndexEquiv m n).symm c).2 ∧
        (finProdFinEquiv.symm r).2 = ((Matrix.maskIndexEquiv m n).symm c).1
      then 1 else 0 := by
  rw [commutationPermMatrixSq_def, submatrix_apply, commutationPermMatrix_apply]

/-- Identification of `commutationPermMatrixSq m₂ m₁` (cast along `Fin (m₁ * m₂) ≃ Fin (m₂ * m₁)`)
with `Matrix.teimCommMatrix m₁ m₂`. -/
theorem commutationPermMatrixSq_eq_teimCommMatrix (m₁ m₂ : ℕ) :
    let e := finCongr (mul_comm m₁ m₂)
    (commutationPermMatrixSq m₂ m₁).submatrix e e = Matrix.teimCommMatrix m₁ m₂ := by
  ext r c
  simp only [submatrix_apply, commutationPermMatrixSq_apply, Matrix.teimCommMatrix_apply,
    Matrix.maskIndexEquiv_def, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
    Fin.cast_cast, Fin.cast_eq_self, Prod.swap, Prod.ext_iff, and_comm]

/-- **Repaired Theorem 3, Part 1**: when `U₁.col` and `U₂.col` are linearly
independent and `P₅, P₆` are obtained from Algorithm 2,
`vec(M(𝒰 X)) = (P_{m₂ m₁}ᵀ * ((P₆ U₂) ⊗ₖ (P₅ U₁))) *ᵥ vec(X)`. -/
theorem vec_maskOp_tensorPodSynthesisOp_twoDimDeim [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    let pts := teimAlgorithmPoints U₁ U₂
    let P₅ := twoDimDeimRowSelector U₁
    let P₆ := twoDimDeimColSelector U₂
    let e := finCongr (mul_comm m₁ m₂)
    let P_comm := (commutationPermMatrixSq m₂ m₁).submatrix e e
    ((maskOp pts (tensorPodSynthesisOp U₁ U₂ X)).vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) =
      (P_commᵀ * (((P₆ * U₂) ⊗ₖ (P₅ * U₁)).submatrix
        (Matrix.maskIndexEquiv m₁ m₂).symm (Matrix.maskIndexEquiv m₁ m₂).symm)) *ᵥ
        (X.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) := by
  dsimp only
  rw [vec_maskOp_tensorPodSynthesisOp_eq]
  have hmask : maskedSynthesisMatrix (teimAlgorithmPoints U₁ U₂) U₁ U₂ =
      Matrix.teimMaskMatrix U₁ U₂ := by
    ext a b
    simp [teimAlgorithmPoints_def, Matrix.teimIndices_def, Matrix.teimIndicesSeq_def]
  rw [hmask, Matrix.teimMaskMatrix_eq hU₁ hU₂, commutationPermMatrixSq_eq_teimCommMatrix]
  rfl

/-- **Theorem 3, Part 2** (`\label{lem:lem62}`, operator form): when `U₁.col` and `U₂.col` are
linearly independent, `vec((M 𝒰)⁻¹ Y) = ((P₆ U₂)⁻¹ ⊗ₖ (P₅ U₁)⁻¹) * P_{m₂ m₁} *ᵥ vec(Y)`. -/
theorem vec_invMaskSynthesisOp_twoDimDeim [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (Y : Matrix (Fin m₁) (Fin m₂) ℝ) :
    let P₅ := twoDimDeimRowSelector U₁
    let P₆ := twoDimDeimColSelector U₂
    let e := finCongr (mul_comm m₁ m₂)
    let P_comm := (commutationPermMatrixSq m₂ m₁).submatrix e e
    ((invMaskSynthesisOp (teimAlgorithmPoints U₁ U₂) U₁ U₂ Y).vec ∘
        (Matrix.maskIndexEquiv m₁ m₂).symm) =
      ((((P₆ * U₂)⁻¹ ⊗ₖ (P₅ * U₁)⁻¹).submatrix
        (Matrix.maskIndexEquiv m₁ m₂).symm (Matrix.maskIndexEquiv m₁ m₂).symm) * P_comm) *ᵥ
        (Y.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) := by
  dsimp only
  rw [vec_invMaskSynthesisOp]
  have hmask : maskedSynthesisMatrix (teimAlgorithmPoints U₁ U₂) U₁ U₂ =
      Matrix.teimMaskMatrix U₁ U₂ := by
    ext a b
    simp [teimAlgorithmPoints_def, Matrix.teimIndices_def, Matrix.teimIndicesSeq_def]
  rw [hmask, Matrix.teimMaskMatrix_inv_eq hU₁ hU₂, commutationPermMatrixSq_eq_teimCommMatrix]
  rfl

/-- **Theorem 3, Part 2** (`\label{lem:lem62}`, relational form): when `U₁.col` and `U₂.col` are
linearly independent, `vec((M 𝒰)⁻¹ X) = ((P₆ U₂)⁻¹ ⊗ₖ (P₅ U₁)⁻¹) * P_{m₂ m₁} *ᵥ vec(X)`. -/
theorem vec_inv_maskOp_tensorPodSynthesisOp_twoDimDeim [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (X Y : Matrix (Fin m₁) (Fin m₂) ℝ)
    (hXY : maskOp (teimAlgorithmPoints U₁ U₂) (tensorPodSynthesisOp U₁ U₂ X) = Y) :
    let P₅ := twoDimDeimRowSelector U₁
    let P₆ := twoDimDeimColSelector U₂
    let e := finCongr (mul_comm m₁ m₂)
    let P_comm := (commutationPermMatrixSq m₂ m₁).submatrix e e
    (X.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) =
      ((((P₆ * U₂)⁻¹ ⊗ₖ (P₅ * U₁)⁻¹).submatrix
        (Matrix.maskIndexEquiv m₁ m₂).symm (Matrix.maskIndexEquiv m₁ m₂).symm) * P_comm) *ᵥ
        (Y.vec ∘ (Matrix.maskIndexEquiv m₁ m₂).symm) := by
  have hinv : invMaskSynthesisOp (teimAlgorithmPoints U₁ U₂) U₁ U₂ Y = X := by
    rw [← hXY, invMaskSynthesisOp_maskOp_tensorPodSynthesisOp (teimAlgorithmPoints U₁ U₂)
      (isUnit_maskedSynthesisMatrix_teim hU₁ hU₂) X]
  rw [← hinv, vec_invMaskSynthesisOp_twoDimDeim hU₁ hU₂]

/-- **Formal counterexample disproving the literal Part 1 formula in Theorem 3**: on `(n₁, n₂) =
(m₁, m₂) = (2, 3)` with `U₁ = I₂`, `U₂ = I₃`, and
`X = Matrix.single 0 1 1`, using `P = P_{n₁ n₂}` (`commutationPermMatrixSq 2 3`) gives a
different vector from `vec(M(𝒰 X))` (entry `1` is `0` instead of `1`, because
`P_{2,3}ᵀ = P_{3,2} ≠ P_{2,3} = P_{3,2}ᵀ = P_{m₂ m₁}ᵀ`), while when `(n₁, n₂) ≠ (m₁, m₂)`,
`P_{n₁ n₂}ᵀ` has size `(n₁ n₂) × (n₁ n₂)` and is non-conformable with
`((P₆ U₂) ⊗ₖ (P₅ U₁))`. -/
theorem theorem3_part1_unrepaired_counterexample :
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U₂ : Matrix (Fin 3) (Fin 3) ℝ := 1
    let P₅ := twoDimDeimRowSelector U₁
    let P₆ := twoDimDeimColSelector U₂
    let Pbad := commutationPermMatrixSq 2 3
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.single 0 1 1
    ((maskOp (teimAlgorithmPoints U₁ U₂) (tensorPodSynthesisOp U₁ U₂ X)).vec ∘
        (Matrix.maskIndexEquiv 2 3).symm) ≠
      (Pbadᵀ * (((P₆ * U₂) ⊗ₖ (P₅ * U₁)).submatrix
        (Matrix.maskIndexEquiv 2 3).symm (Matrix.maskIndexEquiv 2 3).symm)) *ᵥ
        (X.vec ∘ (Matrix.maskIndexEquiv 2 3).symm) := by
  intro U₁ U₂ P₅ P₆ Pbad X h
  have hU₁ : LinearIndependent ℝ U₁.col := by
    rw [← Matrix.mulVec_injective_iff]; intro x y hxy; simpa [U₁] using hxy
  have hU₂ : LinearIndependent ℝ U₂.col := by
    rw [← Matrix.mulVec_injective_iff]; intro x y hxy; simpa [U₂] using hxy
  have htrue := vec_maskOp_tensorPodSynthesisOp_twoDimDeim hU₁ hU₂ X
  have h1 := congrFun (htrue.symm.trans h) ⟨1, by decide⟩
  have hp_id : Matrix.deimFirstIndices U₁ = id := Matrix.deimFirstIndices_one_eq_id 2
  have hq_id : Matrix.deimFirstIndices U₂ = id := Matrix.deimFirstIndices_one_eq_id 3
  have hP₅ : P₅ * U₁ = 1 := by
    ext i j
    simp [P₅, U₁, Matrix.mul_apply, hp_id]
  have hP₆ : P₆ * U₂ = 1 := by
    ext j k
    simp [P₆, U₂, Matrix.mul_apply, hq_id]
  rw [hP₅, hP₆, one_kronecker_one, submatrix_one_equiv, Matrix.mul_one, Matrix.mul_one] at h1
  have hiff : ∀ x : Fin 6,
      (0 = ((Matrix.maskIndexEquiv 2 3).symm x).2 ∧
        1 = ((Matrix.maskIndexEquiv 2 3).symm x).1) ↔ x = ⟨2, by decide⟩ := by decide
  have hv : (X.vec ∘ (Matrix.maskIndexEquiv 2 3).symm) =
      fun x : Fin 6 ↦ if x = ⟨2, by decide⟩ then (1 : ℝ) else 0 := by
    ext x
    simp only [Function.comp_apply, Matrix.vec, X, single_apply, hiff]
  rw [hv] at h1
  simp only [Pbad, mulVec, dotProduct, transpose_apply, submatrix_apply,
    commutationPermMatrixSq_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at h1
  have hP : (finProdFinEquiv.symm (finCongr (mul_comm 2 3) ⟨2, by decide⟩)).1 =
      ((Matrix.maskIndexEquiv 3 2).symm (finCongr (mul_comm 2 3) ⟨1, by decide⟩)).2 ∧
      (finProdFinEquiv.symm (finCongr (mul_comm 2 3) ⟨2, by decide⟩)).2 =
      ((Matrix.maskIndexEquiv 3 2).symm (finCongr (mul_comm 2 3) ⟨1, by decide⟩)).1 := by
    decide
  have hQ : ¬ ((finProdFinEquiv.symm (⟨2, by decide⟩ : Fin (2 * 3))).1 =
      ((Matrix.maskIndexEquiv 2 3).symm (⟨1, by decide⟩ : Fin (2 * 3))).2 ∧
      (finProdFinEquiv.symm (⟨2, by decide⟩ : Fin (2 * 3))).2 =
      ((Matrix.maskIndexEquiv 2 3).symm (⟨1, by decide⟩ : Fin (2 * 3))).1) := by
    decide
  rw [ite_eq_left hP, ite_eq_right hQ] at h1
  exact one_ne_zero h1

/-- Diagonal-extraction and Khatri–Rao identity for matrix masking (Section 3.2):
`vec(M(A)) = vecd(P₁ A P₂ᵀ) = (P₂ᵀ ⊙ₖᵣ P₁ᵀ)ᵀ *ᵥ vec(A)`. -/
theorem maskVec_maskOp_eq_vecd (pts : Fin (m₁ * m₂) → Fin n₁ × Fin n₂)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let P₁ := (rowSelectorMatrix pts).submatrix finProdFinEquiv id
    let P₂ := (colSelectorMatrix pts).submatrix finProdFinEquiv id
    Matrix.maskVec (maskOp pts A) = Matrix.diag (P₁ * A * P₂ᵀ) ∧
      Matrix.maskVec (maskOp pts A) = (P₂ᵀ ⊙ₖᵣ P₁ᵀ)ᵀ *ᵥ A.vec := by
  dsimp only
  have h1 : Matrix.deimSelectionMatrix (fun kl : Fin m₁ × Fin m₂ ↦
      (pts (finProdFinEquiv kl)).1) =
      ((rowSelectorMatrix pts).submatrix finProdFinEquiv id)ᵀ := by
    ext i kl; simp
  have h2 : Matrix.deimSelectionMatrix (fun kl : Fin m₁ × Fin m₂ ↦
      (pts (finProdFinEquiv kl)).2) =
      ((colSelectorMatrix pts).submatrix finProdFinEquiv id)ᵀ := by
    ext j kl; simp
  have hkr : Matrix.maskVec (maskOp pts A) =
      (((colSelectorMatrix pts).submatrix finProdFinEquiv id)ᵀ ⊙ₖᵣ
        ((rowSelectorMatrix pts).submatrix finProdFinEquiv id)ᵀ)ᵀ *ᵥ A.vec := by
    rw [maskOp_def, Matrix.maskVec_matrixMask, h1, h2]
  refine ⟨?_, hkr⟩
  rw [hkr, Matrix.transpose_khatriRao_mulVec_vec]

/-- Fast two-sided matrix TEIM approximation
`Ã(t) = U₁ * (P₅ U₁)⁻¹ * (P₅ A(t) P₆ᵀ) * (U₂ * (P₆ U₂)⁻¹)ᵀ` (eq. `\label{eq416}`). -/
noncomputable def teimMatrixApprox [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) : Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.teimInterp U₁ U₂ (twoDimDeimRowSelector U₁)ᵀ (twoDimDeimColSelector U₂)ᵀ A

/-- Definitional expansion of `teimMatrixApprox` matching eq. `\label{eq416}`. -/
theorem teimMatrixApprox_def [NeZero n₁] [NeZero n₂]
    (U₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (U₂ : Matrix (Fin n₂) (Fin m₂) ℝ)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    teimMatrixApprox U₁ U₂ A =
      U₁ * (twoDimDeimRowSelector U₁ * U₁)⁻¹ *
        (twoDimDeimRowSelector U₁ * A * (twoDimDeimColSelector U₂)ᵀ) *
        (U₂ * (twoDimDeimColSelector U₂ * U₂)⁻¹)ᵀ := by
  simp [teimMatrixApprox, Matrix.teimInterp_def]

/-- **Equivalence between fast two-sided matrix TEIM and vectorized Khatri–Rao
TEIM**: for any `A` and linearly independent `U₁.col`, `U₂.col`,
`teimMatrixApprox U₁ U₂ A = teimVecApprox (teimAlgorithmPoints U₁ U₂) U₁ U₂ A`. -/
theorem teimMatrixApprox_eq_teimVecApprox [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    teimMatrixApprox U₁ U₂ A = teimVecApprox (teimAlgorithmPoints U₁ U₂) U₁ U₂ A := by
  have hvec := Matrix.vec_teimInterp_of_isUnit hU₁ hU₂ A
  dsimp only at hvec
  have hmask : maskedSynthesisMatrix (teimAlgorithmPoints U₁ U₂) U₁ U₂ =
      Matrix.teimMaskMatrix U₁ U₂ := by
    ext a b
    simp [teimAlgorithmPoints_def, Matrix.teimIndices_def, Matrix.teimIndicesSeq_def]
  have hsub : Matrix.matrixMask (Matrix.teimIndicesSeq U₁ U₂) A =
      maskOp (teimAlgorithmPoints U₁ U₂) A := rfl
  have hE₃ : Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U₁) =
      (twoDimDeimRowSelector U₁)ᵀ := by
    ext i a; simp [twoDimDeimRowSelector_def, deimRowSelector_def]
  have hE₄ : Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U₂) =
      (twoDimDeimColSelector U₂)ᵀ := by
    ext j b; simp [twoDimDeimColSelector_def, deimRowSelector_def]
  rw [hE₃, hE₄, ← hmask, hsub, ← teimMatrixApprox] at hvec
  ext i j
  have hcongr := congrFun (hvec.trans (vec_teimVecApprox (teimAlgorithmPoints U₁ U₂) U₁ U₂ A).symm)
    (j, i)
  simpa only [Matrix.vec] using hcongr

/-- Exact coordinate interpolation of `teimMatrixApprox`: `P₅ * Ã * P₆ᵀ = P₅ * A * P₆ᵀ`. -/
theorem teimMatrixApprox_interp [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    twoDimDeimRowSelector U₁ * teimMatrixApprox U₁ U₂ A * (twoDimDeimColSelector U₂)ᵀ =
      twoDimDeimRowSelector U₁ * A * (twoDimDeimColSelector U₂)ᵀ := by
  have h1 : IsUnit (((twoDimDeimRowSelector U₁)ᵀ)ᵀ * U₁) := by
    rw [transpose_transpose, twoDimDeimRowSelector_def]
    exact isUnit_deimRowSelector_mul hU₁
  have h2 : IsUnit (((twoDimDeimColSelector U₂)ᵀ)ᵀ * U₂) := by
    rw [transpose_transpose, twoDimDeimColSelector_def]
    exact isUnit_deimRowSelector_mul hU₂
  simpa only [teimMatrixApprox, transpose_transpose] using
    Matrix.transpose_mul_teimInterp_mul h1 h2 A

/-- Exact subspace reproduction of `teimMatrixApprox` on `U₁ * X * U₂ᵀ`. -/
theorem teimMatrixApprox_reproduces [NeZero n₁] [NeZero n₂]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : LinearIndependent ℝ U₁.col) (hU₂ : LinearIndependent ℝ U₂.col)
    (X : Matrix (Fin m₁) (Fin m₂) ℝ) :
    teimMatrixApprox U₁ U₂ (tensorPodSynthesisOp U₁ U₂ X) =
      tensorPodSynthesisOp U₁ U₂ X := by
  have h1 : IsUnit (((twoDimDeimRowSelector U₁)ᵀ)ᵀ * U₁) := by
    rw [transpose_transpose, twoDimDeimRowSelector_def]
    exact isUnit_deimRowSelector_mul hU₁
  have h2 : IsUnit (((twoDimDeimColSelector U₂)ᵀ)ᵀ * U₂) := by
    rw [transpose_transpose, twoDimDeimColSelector_def]
    exact isUnit_deimRowSelector_mul hU₂
  rw [teimMatrixApprox, tensorPodSynthesisOp_eq_mul, ← Matrix.tensorSynthesisOp_def]
  exact Matrix.teimInterp_tensorSynthesisOp h1 h2 X

/-- **A priori Frobenius error bound for fast matrix TEIM**: for orthonormal mode matrices
`U₁, U₂`,
`‖A - Ã‖_F ≤ ‖(P₅ U₁)⁻¹‖_2 ‖(I - U₁ U₁ᵀ) A‖_F + ‖(P₅ U₁)⁻¹‖_2 ‖(P₆ U₂)⁻¹‖_2 ‖A (I - U₂ U₂ᵀ)‖_F`.
-/
theorem teimMatrixApprox_frobenius_error_bound [NeZero n₁] [NeZero n₂]
    [Nonempty (Fin m₁)] [Nonempty (Fin m₂)]
    {U₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {U₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hU₁ : Matrix.IsQOrthonormal (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U₁)
    (hU₂ : Matrix.IsQOrthonormal (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let P₅ := twoDimDeimRowSelector U₁
    let P₆ := twoDimDeimColSelector U₂
    Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
        (1 : Matrix (Fin n₂) (Fin n₂) ℝ) (A - teimMatrixApprox U₁ U₂ A) ≤
      Matrix.qOpNorm (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (P₅ * U₁)⁻¹ *
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
          (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
          ((1 - Matrix.qOrthProj (1 : Matrix (Fin n₁) (Fin n₁) ℝ) U₁) * A) +
      Matrix.qOpNorm (1 : Matrix (Fin m₁) (Fin m₁) ℝ) (P₅ * U₁)⁻¹ *
        Matrix.qOpNorm (1 : Matrix (Fin m₂) (Fin m₂) ℝ) (P₆ * U₂)⁻¹ *
        Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n₁) (Fin n₁) ℝ)
          (1 : Matrix (Fin n₂) (Fin n₂) ℝ)
          (A * (1 - Matrix.qOrthProj (1 : Matrix (Fin n₂) (Fin n₂) ℝ) U₂)ᵀ) := by
  dsimp only
  have hU₁_li : LinearIndependent ℝ U₁.col := Matrix.mulVec_injective_iff.mp hU₁.mulVec_injective
  have hU₂_li : LinearIndependent ℝ U₂.col := Matrix.mulVec_injective_iff.mp hU₂.mulVec_injective
  have hp₁ : Function.Injective (Matrix.deimFirstIndices U₁) :=
    Matrix.deimFirstIndices_injective hU₁_li
  have hp₂ : Function.Injective (Matrix.deimFirstIndices U₂) :=
    Matrix.deimFirstIndices_injective hU₂_li
  have h1 : IsUnit ((Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U₁))ᵀ * U₁) :=
    Matrix.isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices hU₁_li
  have h2 : IsUnit ((Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U₂))ᵀ * U₂) :=
    Matrix.isUnit_transpose_deimSelectionMatrix_mul_deimFirstIndices hU₂_li
  have hE₁ : Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U₁) =
      (twoDimDeimRowSelector U₁)ᵀ := by
    ext i a; simp [twoDimDeimRowSelector_def, deimRowSelector_def]
  have hE₂ : Matrix.deimSelectionMatrix (Matrix.deimFirstIndices U₂) =
      (twoDimDeimColSelector U₂)ᵀ := by
    ext j b; simp [twoDimDeimColSelector_def, deimRowSelector_def]
  have hbound := Matrix.weightedFrobeniusNorm_sub_teimInterp_le hU₁ hU₂ hp₁ hp₂ h1 h2 A
  simpa only [teimMatrixApprox, hE₁, hE₂, transpose_transpose] using hbound

end TwoDimDeimAndFactorization

/-! ### 2. Complexity Counts and Four-Block Remainder Decomposition -/

section ComplexityAndAccuracy

variable {m₁ m₂ n₁ n₂ : ℕ}

/-- Leading scalar multiplication count `n₁ * n₂ * m₂ + n₁ * m₁ * m₂` for left-to-right online
evaluation `(W₁ * S) * W₂ᵀ` of eq. `\label{eq416}` (Section `\label{sec:ComputationalComplexity}`,
Table `\label{tab:table41}`). -/
def teimOnlineMulCountLR (n₁ n₂ m₁ m₂ : ℕ) : ℕ :=
  n₁ * n₂ * m₂ + n₁ * m₁ * m₂

/-- Definitional expansion of `teimOnlineMulCountLR`. -/
theorem teimOnlineMulCountLR_def (n₁ n₂ m₁ m₂ : ℕ) :
    teimOnlineMulCountLR n₁ n₂ m₁ m₂ = n₁ * n₂ * m₂ + n₁ * m₁ * m₂ := rfl

/-- Leading scalar multiplication count `n₁ * n₂ * m₁ + n₂ * m₁ * m₂` for right-to-left online
evaluation `W₁ * (S * W₂ᵀ)` of eq. `\label{eq416}` (Section `\label{sec:ComputationalComplexity}`,
Table `\label{tab:table41}`). -/
def teimOnlineMulCountRL (n₁ n₂ m₁ m₂ : ℕ) : ℕ :=
  n₁ * n₂ * m₁ + n₂ * m₁ * m₂

/-- Definitional expansion of `teimOnlineMulCountRL`. -/
theorem teimOnlineMulCountRL_def (n₁ n₂ m₁ m₂ : ℕ) :
    teimOnlineMulCountRL n₁ n₂ m₁ m₂ = n₁ * n₂ * m₁ + n₂ * m₁ * m₂ := rfl

/-- Leading scalar multiplication count `n₁ * n₂ * m₁ * m₂` for vectorized/DEIM evaluation using
`m = m₁ * m₂` interpolation points (Section `\label{sec:ComputationalComplexity}`,
Table `\label{tab:table41}`). -/
def deimOnlineMulCount (n₁ n₂ m₁ m₂ : ℕ) : ℕ :=
  n₁ * n₂ * m₁ * m₂

/-- Definitional expansion of `deimOnlineMulCount`. -/
theorem deimOnlineMulCount_def (n₁ n₂ m₁ m₂ : ℕ) :
    deimOnlineMulCount n₁ n₂ m₁ m₂ = n₁ * n₂ * m₁ * m₂ := rfl

/-- Exact comparison criterion between left-to-right and right-to-left online evaluation of
eq. `\label{eq416}`: for square matrices (`n₁ = n₂ = n` with `0 < n`), left-to-right uses strictly
fewer scalar multiplications than right-to-left iff `m₂ < m₁` (and right-to-left is cheaper iff
`m₁ < m₂`). -/
theorem teimOnlineMulCountLR_lt_RL_iff {n : ℕ} (hn : 0 < n) (m₁ m₂ : ℕ) :
    teimOnlineMulCountLR n n m₁ m₂ < teimOnlineMulCountRL n n m₁ m₂ ↔ m₂ < m₁ := by
  simp only [teimOnlineMulCountLR_def, teimOnlineMulCountRL_def]
  have hn2 : 0 < n * n := Nat.mul_pos hn hn
  constructor
  · intro h
    by_contra hle
    have hge : m₁ ≤ m₂ := Nat.le_of_not_lt hle
    have h1 : n * n * m₁ ≤ n * n * m₂ := Nat.mul_le_mul_left (n * n) hge
    have h2 : n * m₁ * m₂ = n * m₁ * m₂ := rfl
    omega
  · intro h
    have h1 : n * n * m₂ < n * n * m₁ := Nat.mul_lt_mul_of_pos_left h hn2
    omega

/-- **Counterexample to the reversed inequality direction in Section 3.3**: for `n₁ = n₂ = 10`,
`m₁ = 2`, `m₂ = 4` (where
`m₁ < m₂` and `m₁ ≪ n₁`, `m₂ ≪ n₂`), right-to-left evaluation requires `280` scalar
multiplications whereas left-to-right evaluation requires `480`. -/
theorem complexity_direction_counterexample :
    (2 < 4) ∧
      teimOnlineMulCountRL 10 10 2 4 = 280 ∧
      teimOnlineMulCountLR 10 10 2 4 = 480 ∧
      teimOnlineMulCountRL 10 10 2 4 < teimOnlineMulCountLR 10 10 2 4 := by
  decide

/-- Online complexity dominance of fast matrix TEIM over vectorized DEIM
(Table `\label{tab:table41}`): whenever `2 ≤ m₁`, `0 < m₂`, `0 < n₁`, and `m₁ < n₂`,
`teimOnlineMulCountLR n₁ n₂ m₁ m₂ < deimOnlineMulCount n₁ n₂ m₁ m₂`. -/
theorem teimOnlineMulCount_lt_deim {n₁ n₂ m₁ m₂ : ℕ} (hn₁ : 0 < n₁) (hm₁ : 2 ≤ m₁)
    (hm₂ : 0 < m₂) (hmn : m₁ < n₂) :
    teimOnlineMulCountLR n₁ n₂ m₁ m₂ < deimOnlineMulCount n₁ n₂ m₁ m₂ := by
  simp only [teimOnlineMulCountLR_def, deimOnlineMulCount_def]
  have hm1_pos : 1 ≤ m₁ - 1 := Nat.sub_pos_of_lt hm₁
  have h1 : n₁ * m₁ * m₂ < n₁ * n₂ * m₂ := by
    have hmul : n₁ * m₁ < n₁ * n₂ := Nat.mul_lt_mul_of_pos_left hmn hn₁
    exact Nat.mul_lt_mul_of_pos_right hmul hm₂
  have h2 : n₁ * n₂ * m₂ ≤ n₁ * n₂ * (m₁ - 1) * m₂ := by
    calc n₁ * n₂ * m₂
        = n₁ * n₂ * 1 * m₂ := by ring
      _ ≤ n₁ * n₂ * (m₁ - 1) * m₂ := by gcongr
  have hsplit : n₁ * n₂ * m₁ * m₂ = n₁ * n₂ * (m₁ - 1) * m₂ + n₁ * n₂ * m₂ := by
    have hm1_eq : (m₁ - 1) + 1 = m₁ := Nat.sub_add_cancel (by omega)
    calc n₁ * n₂ * m₁ * m₂
        = n₁ * n₂ * ((m₁ - 1) + 1) * m₂ := by rw [hm1_eq]
      _ = n₁ * n₂ * (m₁ - 1) * m₂ + n₁ * n₂ * m₂ := by ring
  omega

/-- **Four-block orthogonal remainder decomposition of TEIM** (Section `\label{sec:ATD}`,
eq. `\label{eq41116}`): for full orthogonal factor matrices `Z = [Z₁ | Z₂]` and `V = [V₁ | V₂]`
satisfying `Z₁ Z₁ᵀ + Z₂ Z₂ᵀ = I_{n₁}` and `V₁ V₁ᵀ + V₂ V₂ᵀ = I_{n₂}`, `teimMatrixApprox Z₁ V₁ A`
decomposes into the orthogonal tensor projection `Z₁ (Z₁ᵀ A V₁) V₁ᵀ` plus three oblique
remainder blocks. -/
theorem teimFourBlockDecomp [NeZero n₁] [NeZero n₂] {k₁ k₂ : ℕ}
    {Z₁ : Matrix (Fin n₁) (Fin m₁) ℝ} {Z₂ : Matrix (Fin n₁) (Fin k₁) ℝ}
    {V₁ : Matrix (Fin n₂) (Fin m₂) ℝ} {V₂ : Matrix (Fin n₂) (Fin k₂) ℝ}
    (hZ : Z₁ * Z₁ᵀ + Z₂ * Z₂ᵀ = 1) (hV : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1)
    (hZ₁ : LinearIndependent ℝ Z₁.col) (hV₁ : LinearIndependent ℝ V₁.col)
    (A : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let P₅ := twoDimDeimRowSelector Z₁
    let P₆ := twoDimDeimColSelector V₁
    let W₁ := Z₁ * (P₅ * Z₁)⁻¹
    let W₂ := V₁ * (P₆ * V₁)⁻¹
    let C₁₁ := Z₁ᵀ * A * V₁
    let C₁₂ := Z₁ᵀ * A * V₂
    let C₂₁ := Z₂ᵀ * A * V₁
    let C₂₂ := Z₂ᵀ * A * V₂
    teimMatrixApprox Z₁ V₁ A =
      Z₁ * C₁₁ * V₁ᵀ +
      W₁ * (P₅ * Z₂) * C₂₁ * V₁ᵀ +
      Z₁ * C₁₂ * (W₂ * (P₆ * V₂))ᵀ +
      W₁ * (P₅ * Z₂) * C₂₂ * (W₂ * (P₆ * V₂))ᵀ := by
  have h1 : IsUnit (((twoDimDeimRowSelector Z₁)ᵀ)ᵀ * Z₁) := by
    rw [transpose_transpose, twoDimDeimRowSelector_def]
    exact isUnit_deimRowSelector_mul hZ₁
  have h2 : IsUnit (((twoDimDeimColSelector V₁)ᵀ)ᵀ * V₁) := by
    rw [transpose_transpose, twoDimDeimColSelector_def]
    exact isUnit_deimRowSelector_mul hV₁
  simpa only [teimMatrixApprox, transpose_transpose] using
    Matrix.teimInterp_block_decomp hZ hV h1 h2 A

/-- **Two-block orthogonal remainder decomposition of vectorized DEIM** (Section `\label{sec:ATD}`,
eq. `\label{eq41117}`): for a complete orthogonal POD basis `Φ = [Φ₁ | Φ₂]` satisfying
`Φ₁ Φ₁ᵀ + Φ₂ Φ₂ᵀ = I_N` and selection matrix `P` with `P Φ₁` invertible,
`deimProj Φ₁ Pᵀ *ᵥ f = (Φ₁ Φ₁ᵀ) *ᵥ f + (Φ₁ (P Φ₁)⁻¹ P Φ₂ Φ₂ᵀ) *ᵥ f`. -/
theorem deimTwoBlockDecomp {N m k : ℕ}
    {Φ₁ : Matrix (Fin N) (Fin m) ℝ} {Φ₂ : Matrix (Fin N) (Fin k) ℝ}
    (P : Matrix (Fin m) (Fin N) ℝ)
    (hΦ : Φ₁ * Φ₁ᵀ + Φ₂ * Φ₂ᵀ = 1) (hInv : IsUnit (P * Φ₁)) (f : Fin N → ℝ) :
    Matrix.deimProj Φ₁ Pᵀ *ᵥ f =
      (Φ₁ * Φ₁ᵀ) *ᵥ f + (Φ₁ * (P * Φ₁)⁻¹ * P * Φ₂ * Φ₂ᵀ) *ᵥ f := by
  have hmat : Matrix.deimProj Φ₁ Pᵀ = Φ₁ * Φ₁ᵀ + Φ₁ * (P * Φ₁)⁻¹ * P * Φ₂ * Φ₂ᵀ := by
    calc Matrix.deimProj Φ₁ Pᵀ
        = Φ₁ * (P * Φ₁)⁻¹ * P := by rw [Matrix.deimProj_def, transpose_transpose]
      _ = Φ₁ * (P * Φ₁)⁻¹ * P * (Φ₁ * Φ₁ᵀ + Φ₂ * Φ₂ᵀ) := by rw [hΦ, Matrix.mul_one]
      _ = Φ₁ * ((P * Φ₁)⁻¹ * (P * Φ₁)) * Φ₁ᵀ + Φ₁ * (P * Φ₁)⁻¹ * P * Φ₂ * Φ₂ᵀ := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = Φ₁ * Φ₁ᵀ + Φ₁ * (P * Φ₁)⁻¹ * P * Φ₂ * Φ₂ᵀ := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.mul_one]
  rw [hmat, add_mulVec]

end ComplexityAndAccuracy

end Papers.arxiv_2410_21770
