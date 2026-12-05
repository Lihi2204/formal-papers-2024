module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samapti Pratihar, K. C. Sivakumar, "Inverse
   $Z$-matrices with the bi-diagonal south-west structure", arXiv:2412.00003,
   https://arxiv.org/abs/2412.00003. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_00003/README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Papers.arxiv_2412_00003.ZSurveyNAndF0

import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi

/-!
# Type-$D$ Matrices, Explicit Tridiagonal Inverses, and $L_s$ Classification

This module formalizes Section 1.1 (part 2) of Samapti Pratihar and K. C. Sivakumar, *Inverse
$Z$-matrices with the bi-diagonal south-west structure* (`arXiv:2412.00003`), covering type-$D$
matrices and their inverses across the Fiedler–Markham $L_s$ hierarchy:

1. **Type-$D$ matrices and block recurrence**: `typeDMatrix` ($A_{ij} = a_{\min(i, j)}$),
   `IsTypeDMatrix` (with strictly increasing parameters $a_n > \dots > a_1$), symmetry, preservation
   under strictly monotone principal submatrices (`typeDMatrix_submatrix_strictMono`), the block
   recurrence `typeDMatrix_succ_fromBlocks`, and the exact determinant factorization
   `det_typeDMatrix` ($\det A = a_0 \prod_{m} (a_{m+1} - a_m)$).
2. **Explicit tridiagonal Z-matrix inverse**: `typeDInvMatrix` and proof that
   `(typeDMatrix a)⁻¹ = typeDInvMatrix a` whenever `1 ≤ n`, `StrictMono a`, and `a 0 ≠ 0`,
   establishing tridiagonality (`Matrix.IsTridiagonal`) and the Z-matrix sign pattern.
3. **Jacobi principal-minor sign formula**: the complementary minor formula
   `inv_principalMinor_eq_compl` for invertible matrices (via
   `Matrix.det_mul_det_submatrix_adjugate`), yielding `inv_typeDMatrix_principalMinor_ne_univ` and
   an exact principal-submatrix $M$-matrix criterion in terms of `nonposParamCount a`.
4. **Nabben's $L_s$ classification (Theorem 1.7), Theorem 1.6, and Theorem 1.8**:
   - Characterization `inLClass_iff_principalSubmatrix_isMMatrix` of `InLClass r M` for Z-matrices
     via principal submatrices of orders `r` and `r + 1`.
   - `typeDMatrix_inv_inLClass` (Theorem 1.7 / Nabben 1997 Theorem 3.12): `A⁻¹ ∈ L_{s-1}` with
     `L_{-1} := L_n`.
   - `typeDMatrix_isInverseMMatrix`, `typeDMatrix_isInverseN0Matrix`, and
     `typeDMatrix_inv_isF0Matrix_of_neg_pos` (Theorem 1.6).
   - `typeDMatrix_inv_isNMatrix_of_last_neg`,
     `typeDMatrix_inv_isN0Matrix_not_isNMatrix_of_last_zero`,
     and `typeDMatrix_inv_isF0Matrix_of_penultimate_zero` (Theorem 1.8).
5. **Concrete non-vacuity witnesses**: explicit `n = 3` and `n = 4` examples realizing all four
   regimes (`a_1 > 0`, `a_n < 0`, `a_n = 0`, `a_{n-1} = 0`) plus an interior `L_1` `n = 4` example.

## Main declarations

- `typeDMatrix`, `IsTypeDMatrix`, `finSumUnitEquiv`, `typeDMatrix_succ_fromBlocks`
- `det_typeDMatrix_succ`, `det_typeDMatrix`, `typeDInvMatrix`, `typeDMatrix_mul_typeDInvMatrix`,
  `inv_typeDMatrix_eq`
- `inv_principalMinor_eq_compl`, `nonposParamCount`, `inv_typeDMatrix_principalMinor_ne_univ`,
  `inv_typeDMatrix_submatrixClass_isMMatrix_iff_of_neg`
- `inLClass_iff_principalSubmatrix_isMMatrix`, `typeDMatrix_inv_inLClass`
- `typeDMatrix_isInverseMMatrix`, `typeDMatrix_isInverseN0Matrix`,
  `typeDMatrix_inv_isF0Matrix_of_neg_pos`
- `typeDMatrix_inv_isNMatrix_of_last_neg`, `typeDMatrix_inv_isN0Matrix_not_isNMatrix_of_last_zero`,
  `typeDMatrix_inv_isF0Matrix_of_penultimate_zero`

## Source correspondence

- `main.tex` (Section 1.1, lines 156–204):
  - Lines 156–163: `typeDMatrix`, `IsTypeDMatrix`, `isSymm_typeDMatrix`.
  - Lines 172–177: `typeDMatrix_succ_fromBlocks`, `det_typeDMatrix`, `typeDInvMatrix`,
    `inv_typeDMatrix_eq`.
  - Lines 179–186 (Theorem 1.6): `typeDMatrix_isInverseMMatrix`, `typeDMatrix_isInverseN0Matrix`,
    `typeDMatrix_inv_isF0Matrix_of_neg_pos`.
  - Lines 188–192 (Theorem 1.7 / `\label{Tridiagonal Z matrix}`):
    `inLClass_iff_principalSubmatrix_isMMatrix`, `typeDMatrix_inv_inLClass`.
  - Lines 196–203 (Theorem 1.8): `typeDMatrix_inv_isNMatrix_of_last_neg`,
    `typeDMatrix_inv_isN0Matrix_not_isNMatrix_of_last_zero`,
    `typeDMatrix_inv_isF0Matrix_of_penultimate_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

open Matrix

/-! ### 1. Type-$D$ Matrices, Block Recurrence, and Determinant -/

section TypeDBasic

/-- The `n × n` matrix associated with a parameter tuple `a : Fin n → ℝ`, with `(i, j)`-entry
`a (min i j)` (i.e., `a i` when `i ≤ j` and `a j` when `j ≤ i`). -/
def typeDMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ a (min i j)

/-- Definitional expansion of `typeDMatrix`. -/
lemma typeDMatrix_def {n : ℕ} (a : Fin n → ℝ) :
    typeDMatrix a = Matrix.of fun i j ↦ a (min i j) := rfl

/-- Entrywise evaluation of `typeDMatrix`. -/
@[simp, grind =]
theorem typeDMatrix_apply {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    typeDMatrix a i j = a (min i j) := rfl

/-- When `i ≤ j`, entry `(i, j)` of `typeDMatrix a` equals `a i`. -/
theorem typeDMatrix_apply_of_le {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hij : i ≤ j) :
    typeDMatrix a i j = a i := by
  simp [min_eq_left hij]

/-- When `j ≤ i`, entry `(i, j)` of `typeDMatrix a` equals `a j`. -/
theorem typeDMatrix_apply_of_ge {n : ℕ} (a : Fin n → ℝ) {i j : Fin n} (hji : j ≤ i) :
    typeDMatrix a i j = a j := by
  simp [min_eq_right hji]

/-- Every `typeDMatrix a` is symmetric. -/
theorem isSymm_typeDMatrix {n : ℕ} (a : Fin n → ℝ) : (typeDMatrix a).IsSymm := by
  ext i j
  simp [min_comm]

/-- Extracting a principal submatrix of `typeDMatrix a` along a strictly monotone index map `e`
yields `typeDMatrix (a ∘ e)`. -/
theorem typeDMatrix_submatrix_strictMono {m n : ℕ} (a : Fin n → ℝ) {e : Fin m → Fin n}
    (he : StrictMono e) :
    (typeDMatrix a).submatrix e e = typeDMatrix (a ∘ e) := by
  ext i j
  simp [he.monotone.map_min]

/-- A real `n × n` matrix `A` is a **matrix of type $D$** if `A = typeDMatrix a` for some strictly
increasing sequence `a : Fin n → ℝ`. -/
def IsTypeDMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ a : Fin n → ℝ, StrictMono a ∧ A = typeDMatrix a

/-- Definitional expansion of `IsTypeDMatrix`. -/
lemma isTypeDMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsTypeDMatrix A = ∃ a : Fin n → ℝ, StrictMono a ∧ A = typeDMatrix a := rfl

/-- Characterization of `IsTypeDMatrix`. -/
@[simp, grind =]
theorem isTypeDMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    IsTypeDMatrix A ↔ ∃ a : Fin n → ℝ, StrictMono a ∧ A = typeDMatrix a := Iff.rfl

/-- `typeDMatrix a` is a matrix of type $D$ whenever `a` is strictly monotone. -/
theorem typeDMatrix_isTypeDMatrix {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) :
    IsTypeDMatrix (typeDMatrix a) :=
  ⟨a, ha, rfl⟩

/-- Every matrix of type $D$ is symmetric. -/
theorem IsTypeDMatrix.isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsTypeDMatrix A) :
    A.IsSymm := by
  obtain ⟨a, _, rfl⟩ := hA
  exact isSymm_typeDMatrix a

/-- Any principal submatrix of a matrix of type $D$ along a strictly monotone embedding is again
of type $D$. -/
theorem IsTypeDMatrix.submatrix_strictMono {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsTypeDMatrix A) {e : Fin m → Fin n} (he : StrictMono e) :
    IsTypeDMatrix (A.submatrix e e) := by
  obtain ⟨a, ha, rfl⟩ := hA
  exact ⟨a ∘ e, ha.comp he, typeDMatrix_submatrix_strictMono a he⟩

/-- Equivalence `(Fin n) ⊕ Unit ≃ Fin (n + 1)` placing `Fin n` before the last index `Fin.last n`.
-/
def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun i := if hi : i = Fin.last n then Sum.inr () else Sum.inl (i.castPred hi)
  left_inv x := by
    rcases x with i | ⟨⟩
    · simp [Fin.castSucc_ne_last]
    · simp
  right_inv i := by
    by_cases hi : i = Fin.last n
    · subst hi; simp
    · simp [hi]

@[simp]
theorem finSumUnitEquiv_inl {n : ℕ} (i : Fin n) :
    finSumUnitEquiv n (Sum.inl i) = i.castSucc := rfl

@[simp]
theorem finSumUnitEquiv_inr {n : ℕ} (u : Unit) :
    finSumUnitEquiv n (Sum.inr u) = Fin.last n := rfl

/-- Block recurrence for type-$D$ matrices: under `finSumUnitEquiv n`, `typeDMatrix a` partitions
into `typeDMatrix (Fin.init a)` bordered by the column and row vectors `(a i.castSucc)` and the
lower-right entry `a (Fin.last n)`. -/
theorem typeDMatrix_succ_fromBlocks {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (typeDMatrix a).submatrix (finSumUnitEquiv n) (finSumUnitEquiv n) =
      Matrix.fromBlocks (typeDMatrix (Fin.init a))
        (Matrix.of fun (i : Fin n) (_ : Unit) ↦ a i.castSucc)
        (Matrix.of fun (_ : Unit) (j : Fin n) ↦ a j.castSucc)
        (Matrix.of fun (_ _ : Unit) ↦ a (Fin.last n)) := by
  ext (i | ⟨⟩) (j | ⟨⟩)
  · simp only [submatrix_apply, finSumUnitEquiv_inl, typeDMatrix_apply, fromBlocks_apply₁₁,
      Fin.init]
    exact congrArg a (Fin.strictMono_castSucc (n := n)).monotone.map_min.symm
  · simp only [submatrix_apply, finSumUnitEquiv_inl, finSumUnitEquiv_inr, typeDMatrix_apply,
      fromBlocks_apply₁₂, of_apply, min_eq_left (Fin.le_last i.castSucc)]
  · simp only [submatrix_apply, finSumUnitEquiv_inl, finSumUnitEquiv_inr, typeDMatrix_apply,
      fromBlocks_apply₂₁, of_apply, min_eq_right (Fin.le_last j.castSucc)]
  · simp

private def unitLowerBidiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦ if i = j then 1 else if j.1 + 1 = i.1 then -1 else 0

private lemma unitLowerBidiag_isLowerTriangular (n : ℕ) :
    (unitLowerBidiag n).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := hij
  have h1 : i ≠ j := hlt.ne
  have h2 : j.1 + 1 ≠ i.1 := by
    have : (i : ℕ) < j := hlt
    omega
  simp only [unitLowerBidiag, Matrix.of_apply, h1, ↓reduceIte]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h h2

private lemma det_unitLowerBidiag (n : ℕ) : (unitLowerBidiag n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (unitLowerBidiag_isLowerTriangular n)]
  simp [unitLowerBidiag]

private lemma unitLowerBidiag_mul_typeDMatrix_isUpperTriangular {n : ℕ} (a : Fin n → ℝ) :
    (unitLowerBidiag n * typeDMatrix a).IsUpperTriangular := by
  intro i j hji
  have hij : (j : ℕ) < i := hji
  have hi0 : 0 < (i : ℕ) := by omega
  let iPrev : Fin n := ⟨(i : ℕ) - 1, by omega⟩
  rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin n, unitLowerBidiag n i k * typeDMatrix a k j =
      ∑ k ∈ ({iPrev, i} : Finset (Fin n)), unitLowerBidiag n i k * typeDMatrix a k j := by
    rw [← Finset.sum_subset (Finset.subset_univ {iPrev, i})]
    intro k _ hk
    have hk1 : i ≠ k := by
      rintro rfl; exact hk (by simp)
    have hk2 : k.1 + 1 ≠ i.1 := by
      intro h
      exact hk (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [iPrev]; omega))))
    have hL0 : unitLowerBidiag n i k = 0 := by
      simp only [unitLowerBidiag, Matrix.of_apply, hk1, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hk2
    rw [hL0, zero_mul]
  have hne : iPrev ≠ i := Fin.ne_of_val_ne (by dsimp [iPrev]; omega)
  rw [hsum, Finset.sum_pair hne]
  have hLi : unitLowerBidiag n i i = 1 := by simp [unitLowerBidiag]
  have hLp : unitLowerBidiag n i iPrev = -1 := by
    have h1 : i ≠ iPrev := hne.symm
    have h2 : iPrev.1 + 1 = i.1 := by dsimp [iPrev]; omega
    simp only [unitLowerBidiag, Matrix.of_apply, h1, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h ↦ absurd h2 h
  have hji1 : j ≤ iPrev := Fin.le_iff_val_le_val.mpr (by dsimp [iPrev]; omega)
  have hji2 : j ≤ i := Fin.le_iff_val_le_val.mpr hij.le
  rw [hLp, hLi, typeDMatrix_apply_of_ge a hji1, typeDMatrix_apply_of_ge a hji2]
  ring

private lemma unitLowerBidiag_mul_typeDMatrix_diag_zero {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    (unitLowerBidiag n * typeDMatrix a) ⟨0, hn⟩ ⟨0, hn⟩ = a ⟨0, hn⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [unitLowerBidiag]
  · intro k _ hk
    have hk1 : (⟨0, hn⟩ : Fin n) ≠ k := hk.symm
    have hL0 : unitLowerBidiag n ⟨0, hn⟩ k = 0 := by
      simp [unitLowerBidiag, hk1]
    rw [hL0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma unitLowerBidiag_mul_typeDMatrix_diag_succ {n : ℕ} (a : Fin (n + 1) → ℝ)
    (k : Fin n) :
    (unitLowerBidiag (n + 1) * typeDMatrix a) k.succ k.succ = a k.succ - a k.castSucc := by
  rw [Matrix.mul_apply]
  have hne : k.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp)
  have hsum : ∑ l : Fin (n + 1), unitLowerBidiag (n + 1) k.succ l * typeDMatrix a l k.succ =
      ∑ l ∈ ({k.castSucc, k.succ} : Finset (Fin (n + 1))),
        unitLowerBidiag (n + 1) k.succ l * typeDMatrix a l k.succ := by
    rw [← Finset.sum_subset (Finset.subset_univ {k.castSucc, k.succ})]
    intro l _ hl
    have hl1 : k.succ ≠ l := by rintro rfl; exact hl (by simp)
    have hl2 : l.1 + 1 ≠ k.succ.1 := by
      intro h; exact hl (Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa using h))))
    have hL0 : unitLowerBidiag (n + 1) k.succ l = 0 := by
      simp only [unitLowerBidiag, Matrix.of_apply, hl1, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hl2
    rw [hL0, zero_mul]
  rw [hsum, Finset.sum_pair hne]
  have hLs : unitLowerBidiag (n + 1) k.succ k.succ = 1 := by simp [unitLowerBidiag]
  have hLc : unitLowerBidiag (n + 1) k.succ k.castSucc = -1 := by
    have h1 : k.succ ≠ k.castSucc := hne.symm
    have h2 : k.castSucc.1 + 1 = k.succ.1 := by simp
    simp only [unitLowerBidiag, Matrix.of_apply, h1, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h ↦ absurd h2 h
  rw [hLc, hLs, typeDMatrix_apply_of_le a (Fin.castSucc_le_succ k),
    typeDMatrix_apply_of_le a le_rfl]
  ring

/-- Determinant formula for `(n + 1) × (n + 1)` type-$D$ matrices:
`(typeDMatrix a).det = a 0 * ∏ m : Fin n, (a m.succ - a m.castSucc)`. -/
theorem det_typeDMatrix_succ {n : ℕ} (a : Fin (n + 1) → ℝ) :
    (typeDMatrix a).det = a 0 * ∏ m : Fin n, (a m.succ - a m.castSucc) := by
  have hmul : (unitLowerBidiag (n + 1) * typeDMatrix a).det =
      (unitLowerBidiag (n + 1)).det * (typeDMatrix a).det := Matrix.det_mul _ _
  rw [det_unitLowerBidiag, one_mul] at hmul
  rw [← hmul, Matrix.det_of_isUpperTriangular (unitLowerBidiag_mul_typeDMatrix_isUpperTriangular a)]
  rw [Fin.prod_univ_succ]
  congr 1
  · exact unitLowerBidiag_mul_typeDMatrix_diag_zero (Nat.succ_pos n) a
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    exact unitLowerBidiag_mul_typeDMatrix_diag_succ a m

/-- Determinant formula for `n × n` type-$D$ matrices with `1 ≤ n`:
`(typeDMatrix a).det = a ⟨0, hn⟩ * ∏ m : Fin (n - 1), (a (m.succ.cast _) - a (m.castSucc.cast _))`.
-/
theorem det_typeDMatrix {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    (typeDMatrix a).det =
      a ⟨0, hn⟩ * ∏ m : Fin (n - 1),
        (a (m.succ.cast (by omega)) - a (m.castSucc.cast (by omega))) := by
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (by omega)
  have hsub : (typeDMatrix a).submatrix e e = typeDMatrix (a ∘ e) :=
    typeDMatrix_submatrix_strictMono a (fun i j hij ↦ by simpa [e] using hij)
  rw [← Matrix.det_submatrix_equiv_self e, hsub, det_typeDMatrix_succ]
  congr 1

/-- For `1 ≤ n`, if `a : Fin n → ℝ` is strictly monotone, the difference product
`∏ m : Fin (n - 1), (a (m.succ.cast _) - a (m.castSucc.cast _))` is strictly positive. -/
theorem prod_succ_sub_castSucc_pos {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a) :
    0 < ∏ m : Fin (n - 1),
      (a (m.succ.cast (by omega)) - a (m.castSucc.cast (by omega))) := by
  refine Finset.prod_pos fun m _ ↦ sub_pos.mpr (ha ?_)
  exact Fin.lt_def.mpr (by simp)

/-- When `1 ≤ n`, `StrictMono a`, and `0 < a ⟨0, hn⟩`, `(typeDMatrix a).det > 0`. -/
theorem det_typeDMatrix_pos {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : 0 < a ⟨0, hn⟩) : 0 < (typeDMatrix a).det := by
  rw [det_typeDMatrix hn]
  exact mul_pos ha0 (prod_succ_sub_castSucc_pos hn ha)

/-- When `1 ≤ n`, `StrictMono a`, and `a ⟨0, hn⟩ < 0`, `(typeDMatrix a).det < 0`. -/
theorem det_typeDMatrix_neg {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ < 0) : (typeDMatrix a).det < 0 := by
  rw [det_typeDMatrix hn]
  exact mul_neg_of_neg_of_pos ha0 (prod_succ_sub_castSucc_pos hn ha)

/-- When `1 ≤ n`, `StrictMono a`, and `a ⟨0, hn⟩ ≠ 0`, `typeDMatrix a` has nonzero determinant. -/
theorem det_typeDMatrix_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) : (typeDMatrix a).det ≠ 0 := by
  rw [det_typeDMatrix hn]
  exact mul_ne_zero ha0 (prod_succ_sub_castSucc_pos hn ha).ne'

end TypeDBasic

/-! ### 2. Explicit Tridiagonal Z-Matrix Inverse of Type-$D$ Matrices -/

section TypeDInv

/-- The explicit symmetric tridiagonal matrix inverse to `typeDMatrix a` when `1 ≤ n`,
`StrictMono a`, and `a ⟨0, _⟩ ≠ 0`. -/
noncomputable def typeDInvMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun (i j : Fin n) ↦
    if i = j then
      (if _ : i.1 = 0 then (a i)⁻¹ else (a i - a ⟨i.1 - 1, by omega⟩)⁻¹) +
        (if h : i.1 + 1 < n then (a ⟨i.1 + 1, h⟩ - a i)⁻¹ else 0)
    else if i.1 + 1 = j.1 then -(a j - a i)⁻¹
    else if j.1 + 1 = i.1 then -(a i - a j)⁻¹
    else 0

/-- Definitional expansion of `typeDInvMatrix`. -/
lemma typeDInvMatrix_def {n : ℕ} (a : Fin n → ℝ) :
    typeDInvMatrix a = Matrix.of fun (i j : Fin n) ↦
      if i = j then
        (if _ : i.1 = 0 then (a i)⁻¹ else (a i - a ⟨i.1 - 1, by omega⟩)⁻¹) +
          (if h : i.1 + 1 < n then (a ⟨i.1 + 1, h⟩ - a i)⁻¹ else 0)
      else if i.1 + 1 = j.1 then -(a j - a i)⁻¹
      else if j.1 + 1 = i.1 then -(a i - a j)⁻¹
      else 0 := rfl

/-- Entrywise evaluation of `typeDInvMatrix`. -/
@[simp, grind =]
theorem typeDInvMatrix_apply {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) :
    typeDInvMatrix a i j =
      if i = j then
        (if _ : i.1 = 0 then (a i)⁻¹ else (a i - a ⟨i.1 - 1, by omega⟩)⁻¹) +
          (if h : i.1 + 1 < n then (a ⟨i.1 + 1, h⟩ - a i)⁻¹ else 0)
      else if i.1 + 1 = j.1 then -(a j - a i)⁻¹
      else if j.1 + 1 = i.1 then -(a i - a j)⁻¹
      else 0 := rfl

/-- `typeDInvMatrix a` is always symmetric. -/
theorem typeDInvMatrix_isSymm {n : ℕ} (a : Fin n → ℝ) : (typeDInvMatrix a).IsSymm := by
  ext i j
  simp only [transpose_apply, typeDInvMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, hji]
    by_cases h1 : (i : ℕ) + 1 = j
    · have h2 : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
      simp [h1, h2]
    · by_cases h2 : (j : ℕ) + 1 = i
      · simp [h1, h2]
      · simp [h1, h2]

/-- `typeDInvMatrix a` is always tridiagonal. -/
theorem typeDInvMatrix_isTridiagonal {n : ℕ} (a : Fin n → ℝ) :
    (typeDInvMatrix a).IsTridiagonal := by
  intro i j hij
  have hij_ne : i ≠ j := by rintro rfl; omega
  have h1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
  have h2 : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
  simp [typeDInvMatrix_apply, hij_ne, h1, h2]

/-- When `a` is strictly monotone, `typeDInvMatrix a` is a Z-matrix. -/
theorem typeDInvMatrix_isZMatrix {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) :
    (typeDInvMatrix a).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]
  intro i j hij
  simp only [typeDInvMatrix_apply, hij, ↓reduceIte]
  split_ifs with h1 h2
  · have hlt : i < j := Fin.lt_def.mpr (by omega)
    have hpos : 0 < (a j - a i)⁻¹ := inv_pos.mpr (sub_pos.mpr (ha hlt))
    linarith
  · have hlt : j < i := Fin.lt_def.mpr (by omega)
    have hpos : 0 < (a i - a j)⁻¹ := inv_pos.mpr (sub_pos.mpr (ha hlt))
    linarith
  · exact le_rfl

/-- Explicit right-inverse identity `(typeDMatrix a) * (typeDInvMatrix a) = 1` for `1 ≤ n`,
`StrictMono a`, and `a ⟨0, hn⟩ ≠ 0`. -/
theorem typeDMatrix_mul_typeDInvMatrix {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    typeDMatrix a * typeDInvMatrix a = 1 := by
  have _ : NeZero n := ⟨by omega⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj0 : (j : ℕ) = 0
  · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
    subst hj_eq
    by_cases h1n : 1 < n
    · let j1 : Fin n := ⟨1, h1n⟩
      have hne01 : (⟨0, hn⟩ : Fin n) ≠ j1 := Fin.ne_of_val_ne (by simp [j1])
      have hsum : ∑ k : Fin n, typeDMatrix a i k * typeDInvMatrix a k ⟨0, hn⟩ =
          ∑ k ∈ ({⟨0, hn⟩, j1} : Finset (Fin n)),
            typeDMatrix a i k * typeDInvMatrix a k ⟨0, hn⟩ := by
        rw [← Finset.sum_subset (Finset.subset_univ {⟨0, hn⟩, j1})]
        intro k _ hk
        have hk0 : k ≠ ⟨0, hn⟩ := fun h ↦ hk (Finset.mem_insert.mpr (Or.inl h))
        have hk1 : (0 : ℕ) + 1 ≠ (k : ℕ) := by
          intro h; exact hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (Fin.ext (by simp [j1, h.symm])))))
        have hB0 : typeDInvMatrix a k ⟨0, hn⟩ = 0 := by
          simp only [typeDInvMatrix_apply, hk0, ↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
        rw [hB0, mul_zero]
      rw [hsum, Finset.sum_pair hne01]
      have hB00 : typeDInvMatrix a ⟨0, hn⟩ ⟨0, hn⟩ =
          (a ⟨0, hn⟩)⁻¹ + (a j1 - a ⟨0, hn⟩)⁻¹ := by
        simp [typeDInvMatrix_apply, h1n, j1]
      have hB10 : typeDInvMatrix a j1 ⟨0, hn⟩ = -(a j1 - a ⟨0, hn⟩)⁻¹ := by
        have h10 : j1 ≠ ⟨0, hn⟩ := hne01.symm
        have h10' : j1.1 + 1 ≠ 0 := by omega
        have h01' : (0 : ℕ) + 1 = j1.1 := by simp [j1]
        simp only [typeDInvMatrix_apply, h10, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h10',
          ite_eq_left_iff.mpr fun h ↦ absurd h01' h]
      have hdiff : a j1 - a ⟨0, hn⟩ ≠ 0 :=
        sub_ne_zero.mpr (ha (Fin.lt_def.mpr (by simp [j1]))).ne'
      rw [hB00, hB10]
      by_cases hi0 : i = ⟨0, hn⟩
      · subst hi0
        rw [typeDMatrix_apply_of_le a le_rfl,
          typeDMatrix_apply_of_le a (Fin.le_def.mpr (Nat.zero_le _))]
        simp only [↓reduceIte]
        field_simp
        ring
      · have hi1 : j1 ≤ i := Fin.le_iff_val_le_val.mpr (by
          have : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
          simp only [j1]; omega)
        rw [typeDMatrix_apply_of_ge a (Fin.le_def.mpr (Nat.zero_le _)),
          typeDMatrix_apply_of_ge a hi1]
        have hne_i0 : i ≠ ⟨0, hn⟩ := hi0
        simp only [hne_i0, ↓reduceIte]
        field_simp
        ring
    · have hn1 : n = 1 := by omega
      subst hn1
      have hi_eq : i = 0 := Fin.eq_zero i
      subst hi_eq
      have ha0' : a 0 ≠ 0 := by simpa [Fin.ext_iff] using ha0
      rw [Finset.sum_eq_single 0]
      · simp [typeDInvMatrix_apply]; field_simp [ha0']
      · intro k _ hk; exact absurd (Fin.eq_zero k) hk
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
    let jPrev : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    have hne_pj : jPrev ≠ j := Fin.ne_of_val_ne (by dsimp [jPrev]; omega)
    have hBp : typeDInvMatrix a jPrev j = -(a j - a jPrev)⁻¹ := by
      have hpj : jPrev.1 + 1 = j.1 := by dsimp [jPrev]; omega
      simp only [typeDInvMatrix_apply, hne_pj, ↓reduceIte]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hpj h
    have hdiffp : a j - a jPrev ≠ 0 :=
      sub_ne_zero.mpr (ha (Fin.lt_def.mpr (by dsimp [jPrev]; omega))).ne'
    by_cases hjn : (j : ℕ) + 1 < n
    · let jNext : Fin n := ⟨(j : ℕ) + 1, hjn⟩
      have hne_jn : j ≠ jNext := Fin.ne_of_val_ne (by dsimp [jNext]; omega)
      have hne_pn : jPrev ≠ jNext := Fin.ne_of_val_ne (by dsimp [jPrev, jNext]; omega)
      have hsum : ∑ k : Fin n, typeDMatrix a i k * typeDInvMatrix a k j =
          ∑ k ∈ ({jPrev, j, jNext} : Finset (Fin n)),
            typeDMatrix a i k * typeDInvMatrix a k j := by
        rw [← Finset.sum_subset (Finset.subset_univ {jPrev, j, jNext})]
        intro k _ hk
        have hkj : k ≠ j := fun h ↦
          hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl h))))
        have hk1 : k.1 + 1 ≠ j.1 := fun h ↦
          hk (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [jPrev]; omega))))
        have hk2 : j.1 + 1 ≠ k.1 := fun h ↦
          hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by dsimp [jNext]; omega)))))))
        have hB0 : typeDInvMatrix a k j = 0 := by
          simp only [typeDInvMatrix_apply, hkj, ↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk2]
        rw [hB0, mul_zero]
      have hp_notMem : jPrev ∉ ({j, jNext} : Finset (Fin n)) := by
        simp [hne_pj, hne_pn]
      rw [hsum, Finset.sum_insert hp_notMem, Finset.sum_pair hne_jn]
      have hBjj : typeDInvMatrix a j j =
          (a j - a jPrev)⁻¹ + (a jNext - a j)⁻¹ := by
        simp [typeDInvMatrix_apply, hj0, hjn, jPrev, jNext]
      have hBn : typeDInvMatrix a jNext j = -(a jNext - a j)⁻¹ := by
        have hnj1 : jNext ≠ j := hne_jn.symm
        have hnj2 : jNext.1 + 1 ≠ j.1 := by dsimp [jNext]; omega
        have hjn2 : j.1 + 1 = jNext.1 := by dsimp [jNext]
        simp only [typeDInvMatrix_apply, hnj1, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnj2,
          ite_eq_left_iff.mpr fun h ↦ absurd hjn2 h]
      have hdiffn : a jNext - a j ≠ 0 :=
        sub_ne_zero.mpr (ha (Fin.lt_def.mpr (by dsimp [jNext]; omega))).ne'
      rw [hBp, hBjj, hBn]
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hip : i ≤ jPrev := Fin.le_iff_val_le_val.mpr (by
          have : (i : ℕ) < j := hij
          dsimp [jPrev]; omega)
        have hijn : i ≤ jNext := hij.le.trans (Fin.le_iff_val_le_val.mpr (by dsimp [jNext]; omega))
        rw [typeDMatrix_apply_of_le a hip, typeDMatrix_apply_of_le a hij.le,
          typeDMatrix_apply_of_le a hijn]
        simp only [hij.ne, ↓reduceIte]
        field_simp
        ring
      · have hpj : jPrev ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp [jPrev]; omega)
        have hjn_le : i ≤ jNext := Fin.le_iff_val_le_val.mpr (by dsimp [jNext]; omega)
        rw [typeDMatrix_apply_of_ge a hpj, typeDMatrix_apply_of_le a le_rfl,
          typeDMatrix_apply_of_le a hjn_le]
        simp only [↓reduceIte]
        field_simp
        ring
      · have hpj : jPrev ≤ i := Fin.le_iff_val_le_val.mpr (by
          have : (j : ℕ) < i := hij
          dsimp [jPrev]; omega)
        have hni : jNext ≤ i := Fin.le_iff_val_le_val.mpr (by
          have : (j : ℕ) < i := hij
          dsimp [jNext]; omega)
        rw [typeDMatrix_apply_of_ge a hpj, typeDMatrix_apply_of_ge a hij.le,
          typeDMatrix_apply_of_ge a hni]
        simp only [hij.ne', ↓reduceIte]
        field_simp
        ring
    · have hsum : ∑ k : Fin n, typeDMatrix a i k * typeDInvMatrix a k j =
          ∑ k ∈ ({jPrev, j} : Finset (Fin n)), typeDMatrix a i k * typeDInvMatrix a k j := by
        rw [← Finset.sum_subset (Finset.subset_univ {jPrev, j})]
        intro k _ hk
        have hkj : k ≠ j := fun h ↦ hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        have hk1 : k.1 + 1 ≠ j.1 := fun h ↦
          hk (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp [jPrev]; omega))))
        have hk2 : j.1 + 1 ≠ k.1 := by omega
        have hB0 : typeDInvMatrix a k j = 0 := by
          simp only [typeDInvMatrix_apply, hkj, ↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk2]
        rw [hB0, mul_zero]
      rw [hsum, Finset.sum_pair hne_pj]
      have hBjj : typeDInvMatrix a j j = (a j - a jPrev)⁻¹ := by
        simp [typeDInvMatrix_apply, hj0, hjn, jPrev]
      rw [hBp, hBjj]
      have hij_le : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
      rcases eq_or_lt_of_le hij_le with rfl | hij
      · have hpj : jPrev ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp [jPrev]; omega)
        rw [typeDMatrix_apply_of_ge a hpj, typeDMatrix_apply_of_le a le_rfl]
        simp only [↓reduceIte]
        field_simp
        ring
      · have hip : i ≤ jPrev := Fin.le_iff_val_le_val.mpr (by
          have : (i : ℕ) < j := hij
          dsimp [jPrev]; omega)
        rw [typeDMatrix_apply_of_le a hip, typeDMatrix_apply_of_le a hij.le]
        simp only [hij.ne, ↓reduceIte]
        field_simp
        ring

/-- Explicit left-inverse identity `(typeDInvMatrix a) * (typeDMatrix a) = 1`. -/
theorem typeDInvMatrix_mul_typeDMatrix {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    typeDInvMatrix a * typeDMatrix a = 1 :=
  mul_eq_one_comm.mp (typeDMatrix_mul_typeDInvMatrix hn ha ha0)

/-- When `1 ≤ n`, `StrictMono a`, and `a ⟨0, hn⟩ ≠ 0`, `typeDMatrix a` is invertible (`IsUnit`). -/
theorem isUnit_typeDMatrix {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    IsUnit (typeDMatrix a) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (det_typeDMatrix_ne_zero hn ha ha0).isUnit

/-- The inverse of `typeDMatrix a` equals `typeDInvMatrix a`. -/
theorem inv_typeDMatrix_eq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    (typeDMatrix a)⁻¹ = typeDInvMatrix a :=
  Matrix.inv_eq_right_inv (typeDMatrix_mul_typeDInvMatrix hn ha ha0)

/-- The inverse `(typeDMatrix a)⁻¹` is tridiagonal. -/
theorem inv_typeDMatrix_isTridiagonal {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    (typeDMatrix a)⁻¹.IsTridiagonal := by
  rw [inv_typeDMatrix_eq hn ha ha0]
  exact typeDInvMatrix_isTridiagonal a

/-- The inverse `(typeDMatrix a)⁻¹` is a Z-matrix. -/
theorem inv_typeDMatrix_isZMatrix {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    (typeDMatrix a)⁻¹.IsZMatrix := by
  rw [inv_typeDMatrix_eq hn ha ha0]
  exact typeDInvMatrix_isZMatrix ha

end TypeDInv

/-! ### 3. Jacobi Principal-Minor Formula and $M$-Matrix Criterion -/

section PrincipalMinors

private lemma det_submatrix_orderEmbOfFin {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (hS : S.card = k) :
    (M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS)).det = M.principalMinor S := by
  have heq : M.submatrix (S.orderEmbOfFin hS) (S.orderEmbOfFin hS) =
      (M.submatrix (Subtype.val : S → Fin n) Subtype.val).submatrix
        (S.orderIsoOfFin hS).toEquiv (S.orderIsoOfFin hS).toEquiv := by
    ext i j
    simp [Finset.coe_orderIsoOfFin_apply]
  rw [heq, Matrix.det_submatrix_equiv_self, ← Matrix.principalMinor_def]

/-- **Jacobi complementary principal-minor formula**: for any invertible matrix
`M : Matrix (Fin n) (Fin n) ℝ` and any index subset `α : Finset (Fin n)`,
`M⁻¹.principalMinor α = M.principalMinor αᶜ / M.det`. -/
theorem inv_principalMinor_eq_compl {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M)
    (α : Finset (Fin n)) :
    M⁻¹.principalMinor α = M.principalMinor αᶜ / M.det := by
  have hdet0 : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  have hJac := Matrix.det_mul_det_submatrix_adjugate M (I := αᶜ) (J := αᶜ) rfl rfl
  have hcard : n - αᶜ.card = α.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_univ α
    simp only [Fintype.card_fin] at this
    omega
  have hsign : (-1 : ℝ) ^ (∑ i ∈ αᶜ, (i : ℕ) + ∑ j ∈ αᶜ, (j : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hL : ((Matrix.adjugate M).submatrix
      ((αᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))
      ((αᶜ)ᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]))).det =
      (Matrix.adjugate M).principalMinor α := by
    have h1 := det_submatrix_orderEmbOfFin (Matrix.adjugate M) (αᶜ)ᶜ
      (by rw [Finset.card_compl, Fintype.card_fin])
    simpa [compl_compl] using h1
  have hR : (M.submatrix ((αᶜ).orderEmbOfFin rfl) ((αᶜ).orderEmbOfFin rfl)).det =
      M.principalMinor αᶜ := det_submatrix_orderEmbOfFin M αᶜ rfl
  rw [hL, hsign, one_mul, hR, hcard] at hJac
  have hadj : M⁻¹.principalMinor α = (M.det⁻¹) ^ α.card * (Matrix.adjugate M).principalMinor α := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.principalMinor_smul]
  have hpow0 : M.det ^ α.card ≠ 0 := pow_ne_zero _ hdet0
  have hmul : M.det * (M.det ^ α.card * M⁻¹.principalMinor α) =
      M.det ^ α.card * M.principalMinor αᶜ := by
    calc M.det * (M.det ^ α.card * M⁻¹.principalMinor α)
        = M.det * (M.det ^ α.card * ((M.det⁻¹) ^ α.card *
            (Matrix.adjugate M).principalMinor α)) := by rw [hadj]
      _ = M.det * ((M.det * M.det⁻¹) ^ α.card * (Matrix.adjugate M).principalMinor α) := by
          rw [mul_pow]; ring
      _ = M.det * (Matrix.adjugate M).principalMinor α := by
          rw [mul_inv_cancel₀ hdet0, one_pow, one_mul]
      _ = M.det ^ α.card * M.principalMinor αᶜ := hJac
  have hstep : M.det * M⁻¹.principalMinor α = M.principalMinor αᶜ :=
    mul_left_cancel₀ hpow0 (by linear_combination hmul)
  exact eq_div_of_mul_eq hdet0 (by linarith)

/-- Exact formula for a nonempty principal minor of `typeDMatrix a`: it equals
`a (γ.min' hγ)` multiplied by a strictly positive product when `StrictMono a`. -/
theorem typeDMatrix_principalMinor_nonempty {n : ℕ} (a : Fin n → ℝ)
    {γ : Finset (Fin n)} (hγ : γ.Nonempty) :
    ∃ (e : Fin γ.card ≃o (γ : Set (Fin n))),
      (typeDMatrix a).principalMinor γ =
        a (γ.min' hγ) * ∏ m : Fin (γ.card - 1),
          (a ((e (m.succ.cast (by have := hγ.card_pos; omega))).1) -
            a ((e (m.castSucc.cast (by have := hγ.card_pos; omega))).1)) := by
  let e : Fin γ.card ≃o (γ : Set (Fin n)) := γ.orderIsoOfFin rfl
  refine ⟨e, ?_⟩
  rw [← det_submatrix_orderEmbOfFin (typeDMatrix a) γ rfl]
  have he_strict : StrictMono (γ.orderEmbOfFin rfl) := (γ.orderEmbOfFin rfl).strictMono
  rw [typeDMatrix_submatrix_strictMono a he_strict]
  have hpos : 1 ≤ γ.card := hγ.card_pos
  rw [det_typeDMatrix hpos (a ∘ γ.orderEmbOfFin rfl)]
  congr 1
  simp only [Function.comp_apply]
  rw [Finset.orderEmbOfFin_zero rfl hpos]

/-- For `α = Finset.univ`, `(typeDMatrix a)⁻¹.principalMinor Finset.univ = (1 / a ⟨0, hn⟩) * c`
for some `c > 0`. -/
theorem inv_typeDMatrix_principalMinor_univ {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : StrictMono a) (ha0 : a ⟨0, hn⟩ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      (typeDMatrix a)⁻¹.principalMinor Finset.univ = (1 / a ⟨0, hn⟩) * c := by
  have hunit := isUnit_typeDMatrix hn ha ha0
  rw [inv_principalMinor_eq_compl hunit, Finset.compl_univ, Matrix.principalMinor_empty,
    det_typeDMatrix hn]
  let p : ℝ := ∏ m : Fin (n - 1),
    (a (m.succ.cast (by omega)) - a (m.castSucc.cast (by omega)))
  have hp : 0 < p := prod_succ_sub_castSucc_pos hn ha
  refine ⟨p⁻¹, inv_pos.mpr hp, ?_⟩
  change 1 / (a ⟨0, hn⟩ * p) = 1 / a ⟨0, hn⟩ * p⁻¹
  ring

/-- For any `α : Finset (Fin n)` with nonempty complement (`i₀ = αᶜ.min' hαc`),
`(typeDMatrix a)⁻¹.principalMinor α = (a i₀ / a ⟨0, hn⟩) * c` for some `c > 0`. -/
theorem inv_typeDMatrix_principalMinor_ne_univ {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : StrictMono a) (ha0 : a ⟨0, hn⟩ ≠ 0) {α : Finset (Fin n)} (hαc : αᶜ.Nonempty) :
    ∃ c : ℝ, 0 < c ∧
      (typeDMatrix a)⁻¹.principalMinor α = (a (αᶜ.min' hαc) / a ⟨0, hn⟩) * c := by
  have hunit := isUnit_typeDMatrix hn ha ha0
  rw [inv_principalMinor_eq_compl hunit]
  obtain ⟨e, hnum⟩ := typeDMatrix_principalMinor_nonempty a hαc
  let pnum : ℝ := ∏ m : Fin (αᶜ.card - 1),
    (a ((e (m.succ.cast (Nat.sub_add_cancel hαc.card_pos))).1) -
      a ((e (m.castSucc.cast (Nat.sub_add_cancel hαc.card_pos))).1))
  have hpnum : 0 < pnum := by
    refine Finset.prod_pos fun m _ ↦ sub_pos.mpr (ha ?_)
    have hlt : (m.castSucc.cast (Nat.sub_add_cancel hαc.card_pos) : Fin αᶜ.card) <
        (m.succ.cast (Nat.sub_add_cancel hαc.card_pos) : Fin αᶜ.card) :=
      Fin.lt_def.mpr (by simp)
    exact Subtype.coe_lt_coe.mpr (e.strictMono hlt)
  let pden : ℝ := ∏ m : Fin (n - 1),
    (a (m.succ.cast (by omega)) - a (m.castSucc.cast (by omega)))
  have hpden : 0 < pden := prod_succ_sub_castSucc_pos hn ha
  refine ⟨pnum / pden, div_pos hpnum hpden, ?_⟩
  rw [hnum, det_typeDMatrix hn]
  change (a (αᶜ.min' hαc) * pnum) / (a ⟨0, hn⟩ * pden) =
    (a (αᶜ.min' hαc) / a ⟨0, hn⟩) * (pnum / pden)
  ring

/-- When `0 < a ⟨0, hn⟩`, every principal minor of `(typeDMatrix a)⁻¹` is strictly positive. -/
theorem inv_typeDMatrix_principalMinor_pos_of_pos {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : StrictMono a) (ha0 : 0 < a ⟨0, hn⟩) (α : Finset (Fin n)) :
    0 < (typeDMatrix a)⁻¹.principalMinor α := by
  by_cases hαc : αᶜ.Nonempty
  · obtain ⟨c, hc, hEq⟩ := inv_typeDMatrix_principalMinor_ne_univ hn ha ha0.ne' hαc
    rw [hEq]
    have hmin : 0 < a (αᶜ.min' hαc) :=
      lt_of_lt_of_le ha0 (ha.monotone (Fin.le_def.mpr (Nat.zero_le _)))
    exact mul_pos (div_pos hmin ha0) hc
  · rw [Finset.not_nonempty_iff_eq_empty] at hαc
    have hαu : α = Finset.univ := by rw [← compl_compl α, hαc, Finset.compl_empty]
    subst hαu
    obtain ⟨c, hc, hEq⟩ := inv_typeDMatrix_principalMinor_univ hn ha ha0.ne'
    rw [hEq]
    exact mul_pos (one_div_pos.mpr ha0) hc

/-- Number of nonpositive parameters `a i ≤ 0` in `a : Fin n → ℝ`. -/
noncomputable def nonposParamCount {n : ℕ} (a : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ a i ≤ 0).card

/-- Definitional expansion of `nonposParamCount`. -/
lemma nonposParamCount_def {n : ℕ} (a : Fin n → ℝ) :
    nonposParamCount a = (Finset.univ.filter fun i : Fin n ↦ a i ≤ 0).card := rfl

/-- `nonposParamCount a ≤ n`. -/
theorem nonposParamCount_le {n : ℕ} (a : Fin n → ℝ) : nonposParamCount a ≤ n := by
  simpa [nonposParamCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

/-- For strictly monotone `a : Fin n → ℝ`, `a i ≤ 0` holds if and only if
`(i : ℕ) < nonposParamCount a`. -/
theorem apply_nonpos_iff_lt_nonposParamCount {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    (i : Fin n) :
    a i ≤ 0 ↔ (i : ℕ) < nonposParamCount a := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ a j ≤ 0
  have hS : S.card = nonposParamCount a := rfl
  rw [← hS]
  constructor
  · intro hi
    let I : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ i
    have hsub : I ⊆ S := fun j hj ↦ by
      have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (ha.monotone hji).trans hi⟩
    have hcard : I.card = (i : ℕ) + 1 := by
      have hI : I = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ) + 1 := by
        ext j; simp [I]
      rw [hI, Fin.card_filter_val_lt]
      exact Nat.min_eq_right (by omega)
    have hle := Finset.card_le_card hsub
    omega
  · intro hi_lt
    by_contra hpos
    push Not at hpos
    let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)
    have hsub : S ⊆ J := fun j hj ↦ by
      have hj_le : a j ≤ 0 := (Finset.mem_filter.mp hj).2
      have hij_not : ¬ i ≤ j := fun hij ↦ by linarith [ha.monotone hij]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Fin.lt_def.mp (not_le.mp hij_not)⟩
    have hcard : J.card = (i : ℕ) := by
      rw [Fin.card_filter_val_lt]
      exact Nat.min_eq_right i.2.le
    have hle := Finset.card_le_card hsub
    omega

/-- Under `StrictMono a` and `1 ≤ n`, `nonposParamCount a = 0 ↔ 0 < a ⟨0, hn⟩`. -/
theorem nonposParamCount_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a) :
    nonposParamCount a = 0 ↔ 0 < a ⟨0, hn⟩ := by
  have h0 := apply_nonpos_iff_lt_nonposParamCount ha ⟨0, hn⟩
  constructor
  · intro hzero
    rw [hzero] at h0
    by_contra hle
    push Not at hle
    exact absurd (h0.mp hle) (Nat.not_lt_zero 0)
  · intro hpos
    by_contra hne
    have hlt : (0 : ℕ) < nonposParamCount a := Nat.pos_of_ne_zero hne
    linarith [h0.mpr hlt]

/-- When `1 ≤ n`, `StrictMono a`, and `0 < a ⟨0, hn⟩`, every nonempty principal submatrix of
`(typeDMatrix a)⁻¹` is an $M$-matrix (in fact, a nonsingular $M$-matrix). -/
theorem inv_typeDMatrix_submatrixClass_isNonsingularMMatrix_of_pos {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : StrictMono a) (ha0 : 0 < a ⟨0, hn⟩) (β : Finset (Fin n)) :
    (Matrix.submatrixClass (typeDMatrix a)⁻¹ (β : Set (Fin n))).IsNonsingularMMatrix := by
  let _ : DecidableEq (β : Set (Fin n)) := Subtype.instDecidableEq
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  have hZ : (typeDMatrix a)⁻¹.IsZMatrix := inv_typeDMatrix_isZMatrix hn ha ha0.ne'
  refine ⟨?_, ?_⟩
  · rw [Matrix.isZMatrix_iff]
    exact fun r c hrc ↦ hZ.offDiag_nonpos (fun h ↦ hrc (Subtype.ext h))
  · rw [isPMatrix_iff]
    intro γ _
    let emb : (β : Set (Fin n)) ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    have hminor : (Matrix.submatrixClass (typeDMatrix a)⁻¹ (β : Set (Fin n))).principalMinor γ =
        (typeDMatrix a)⁻¹.principalMinor (γ.map emb) := by
      rw [← Matrix.principalMinor_submatrix (typeDMatrix a)⁻¹ emb γ]
      rfl
    rw [hminor]
    exact inv_typeDMatrix_principalMinor_pos_of_pos hn ha ha0 (γ.map emb)

/-- **Exact $M$-matrix criterion for principal submatrices of `(typeDMatrix a)⁻¹` when
`a ⟨0, hn⟩ < 0`**: a nonempty principal submatrix `(typeDMatrix a)⁻¹[β]` is an $M$-matrix if and
only if `β` does not contain `{i | a i ≤ 0}`. -/
theorem inv_typeDMatrix_submatrixClass_isMMatrix_iff_of_neg {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : StrictMono a) (ha0 : a ⟨0, hn⟩ < 0) (β : Finset (Fin n)) :
    (Matrix.submatrixClass (typeDMatrix a)⁻¹ (β : Set (Fin n))).IsMMatrix ↔
      ¬ ((Finset.univ.filter fun i : Fin n ↦ a i ≤ 0) ⊆ β) := by
  let _ : DecidableEq (β : Set (Fin n)) := Subtype.instDecidableEq
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≤ 0
  let emb : (β : Set (Fin n)) ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hZ : (typeDMatrix a)⁻¹.IsZMatrix := inv_typeDMatrix_isZMatrix hn ha ha0.ne
  have hβZ : (Matrix.submatrixClass (typeDMatrix a)⁻¹ (β : Set (Fin n))).IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    exact fun r c hrc ↦ hZ.offDiag_nonpos (fun h ↦ hrc (Subtype.ext h))
  rw [isMMatrix_iff_forall_principalMinor_nonneg]
  constructor
  · rintro ⟨_, hmin⟩ hSsub
    let γ : Finset (β : Set (Fin n)) := Finset.univ.filter fun x : (β : Set (Fin n)) ↦ x.1 ∈ S
    have hγ_map : γ.map emb = S := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
        Function.Embedding.coeFn_mk, γ]
      exact ⟨fun ⟨x, hx, hxi⟩ ↦ hxi ▸ hx, fun hi ↦ ⟨⟨i, hSsub hi⟩, hi, rfl⟩⟩
    have hnonneg : 0 ≤ (typeDMatrix a)⁻¹.principalMinor S := by
      have h1 := hmin γ
      have h2 : (Matrix.submatrixClass (typeDMatrix a)⁻¹ (β : Set (Fin n))).principalMinor γ =
          (typeDMatrix a)⁻¹.principalMinor S := by
        rw [← hγ_map, ← Matrix.principalMinor_submatrix (typeDMatrix a)⁻¹ emb γ]
        rfl
      rwa [h2] at h1
    by_cases hSc : Sᶜ.Nonempty
    · obtain ⟨c, hc, hEq⟩ := inv_typeDMatrix_principalMinor_ne_univ hn ha ha0.ne hSc
      have hmin_mem : Sᶜ.min' hSc ∈ Sᶜ := Finset.min'_mem Sᶜ hSc
      have hpos_a : 0 < a (Sᶜ.min' hSc) := by
        by_contra hle
        push Not at hle
        exact (Finset.mem_compl.mp hmin_mem) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hneg : (typeDMatrix a)⁻¹.principalMinor S < 0 := by
        rw [hEq]
        exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hpos_a ha0) hc
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSc
      have hSu : S = Finset.univ := by rw [← compl_compl S, hSc, Finset.compl_empty]
      rw [hSu] at hnonneg
      obtain ⟨c, hc, hEq⟩ := inv_typeDMatrix_principalMinor_univ hn ha ha0.ne
      have hneg : (typeDMatrix a)⁻¹.principalMinor Finset.univ < 0 := by
        rw [hEq]
        exact mul_neg_of_neg_of_pos (one_div_neg.mpr ha0) hc
      linarith
  · intro hnotSub
    refine ⟨hβZ, fun γ ↦ ?_⟩
    rw [Finset.not_subset] at hnotSub
    obtain ⟨j₀, hj₀S, hj₀β⟩ := hnotSub
    have hj₀_le : a j₀ ≤ 0 := (Finset.mem_filter.mp hj₀S).2
    let α : Finset (Fin n) := γ.map emb
    have hminor : (Matrix.submatrixClass (typeDMatrix a)⁻¹ (β : Set (Fin n))).principalMinor γ =
        (typeDMatrix a)⁻¹.principalMinor α := by
      rw [← Matrix.principalMinor_submatrix (typeDMatrix a)⁻¹ emb γ]
      rfl
    rw [hminor]
    have hj₀α : j₀ ∉ α := fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨x, _, rfl⟩
      exact hj₀β x.2
    have hαc : αᶜ.Nonempty := ⟨j₀, Finset.mem_compl.mpr hj₀α⟩
    obtain ⟨c, hc, hEq⟩ := inv_typeDMatrix_principalMinor_ne_univ hn ha ha0.ne hαc
    rw [hEq]
    have hmin_le : αᶜ.min' hαc ≤ j₀ := Finset.min'_le αᶜ j₀ (Finset.mem_compl.mpr hj₀α)
    have ha_min : a (αᶜ.min' hαc) ≤ 0 := (ha.monotone hmin_le).trans hj₀_le
    exact mul_nonneg (div_nonneg_of_nonpos ha_min ha0.le) hc.le

end PrincipalMinors

/-! ### 4. $L_s$ Characterization, Nabben's Theorem, and Theorems 1.6 & 1.8 -/

section Classification

/-- Principal-submatrix characterization of `InLClass r M` for any Z-matrix `M` on a finite
index type (`r ≤ Fintype.card ι`): `InLClass r M` holds if and only if every nonempty
principal submatrix of order at most `r` is an $M$-matrix and (when `r < Fintype.card ι`) at least
one `(r + 1) × (r + 1)` principal submatrix fails to be an $M$-matrix. -/
theorem inLClass_iff_principalSubmatrix_isMMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hZ : M.IsZMatrix) {r : ℕ} (hr : r ≤ Fintype.card ι) :
    InLClass r M ↔
      (∀ β : Finset ι, β.Nonempty → β.card ≤ r →
        (Matrix.submatrixClass M (β : Set ι)).IsMMatrix) ∧
      (r < Fintype.card ι →
        ∃ β : Finset ι, β.card = r + 1 ∧ ¬ (Matrix.submatrixClass M (β : Set ι)).IsMMatrix) := by
  constructor
  · intro hL
    obtain ⟨t, B, hB, hle, hlt, rfl⟩ := hL
    constructor
    · intro β hβ_ne hβ_card
      have hr_pos : 0 < r := lt_of_lt_of_le (Finset.card_pos.mpr hβ_ne) hβ_card
      obtain ⟨γ, hβγ, hγ_card⟩ := Finset.exists_superset_card_eq hβ_card hr
      have hrho_γ : perronRoot (Matrix.submatrixClass B (γ : Set ι)) ≤ t :=
        perronRoot_submatrixClass_le_of_coe_ge hr_pos hr hle hγ_card
      have hrho_β : perronRoot (Matrix.submatrixClass B (β : Set ι)) ≤ t :=
        (perronRoot_submatrixClass_mono hB hβγ).trans hrho_γ
      have ht0 : 0 ≤ t := (perronRoot_nonneg _).trans hrho_β
      let _ : DecidableEq (β : Set ι) := Subtype.instDecidableEq
      have hsub : Matrix.submatrixClass (t • (1 : Matrix ι ι ℝ) - B) (β : Set ι) =
          t • (1 : Matrix (β : Set ι) (β : Set ι) ℝ) - Matrix.submatrixClass B (β : Set ι) := by
        ext a b; by_cases hab : a = b
        · subst hab; simp
        · simp [hab, show (a : ι) ≠ b from fun h ↦ hab (Subtype.ext h)]
      rw [hsub]
      exact ⟨t, Matrix.submatrixClass B (β : Set ι), ht0,
        fun a b ↦ hB.apply a.1 b.1, hrho_β, rfl⟩
    · intro hr_lt
      by_contra hnot
      push Not at hnot
      have hle_sup : maxPrincipalPerronRoot B (r + 1) ≤ (t : EReal) := by
        rw [maxPrincipalPerronRoot_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hr_lt))]
        refine iSup₂_le fun u hu ↦ ?_
        have hM := hnot u hu
        let _ : DecidableEq (u : Set ι) := Subtype.instDecidableEq
        have _ : Nonempty (u : Set ι) := (Finset.card_pos.mp (by omega)).coe_sort
        let Bu : Matrix (u : Set ι) (u : Set ι) ℝ := Matrix.submatrixClass B (u : Set ι)
        have hBu : Bu.IsEntrywiseNonneg := fun a b ↦ hB.apply a.1 b.1
        have hsub : Matrix.submatrixClass (t • (1 : Matrix ι ι ℝ) - B) (u : Set ι) =
            t • (1 : Matrix (u : Set ι) (u : Set ι) ℝ) - Bu := by
          ext a b; by_cases hab : a = b
          · subst hab; simp [Bu]
          · simp [Bu, hab, show (a : ι) ≠ b from fun h ↦ hab (Subtype.ext h)]
        have hInL := (inLClass_card_iff_isMMatrix _).mpr hM
        have hbounds := hInL.perronRoot_bounds_of_eq le_rfl hBu hsub
        rw [maxPrincipalPerronRoot_card Bu] at hbounds
        exact hbounds.1
      exact hlt.not_ge hle_sup
  · rintro ⟨hm, hnot⟩
    obtain ⟨t, ht_pos, _, hB⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let B : Matrix ι ι ℝ := t • (1 : Matrix ι ι ℝ) - M
    have hMB : M = t • (1 : Matrix ι ι ℝ) - B := by simp [B]
    have hle : maxPrincipalPerronRoot B r ≤ (t : EReal) := by
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B hr_pos hr, EReal.coe_le_coe_iff]
        have hs_card : r ≤ (Finset.univ : Finset ι).card := by
          rw [Finset.card_univ]; exact hr
        obtain ⟨s₀, _, hs₀⟩ := Finset.exists_subset_card_eq hs_card
        let _ : Nonempty {s : Finset ι // s.card = r} := ⟨⟨s₀, hs₀⟩⟩
        refine ciSup_le fun s ↦ ?_
        have hs_ne : s.1.Nonempty := Finset.card_pos.mp (s.2.symm ▸ hr_pos)
        have hM := hm s.1 hs_ne s.2.le
        let _ : DecidableEq (s.1 : Set ι) := Subtype.instDecidableEq
        have _ : Nonempty (s.1 : Set ι) := hs_ne.coe_sort
        let Bs : Matrix (s.1 : Set ι) (s.1 : Set ι) ℝ := Matrix.submatrixClass B (s.1 : Set ι)
        have hBs : Bs.IsEntrywiseNonneg := fun a b ↦ hB.apply a.1 b.1
        have hsub : Matrix.submatrixClass M (s.1 : Set ι) =
            t • (1 : Matrix (s.1 : Set ι) (s.1 : Set ι) ℝ) - Bs := by
          ext a b; by_cases hab : a = b
          · subst hab; simp [Bs, B]
          · simp [Bs, B, hab, show (a : ι) ≠ b from fun h ↦ hab (Subtype.ext h)]
        have hInL := (inLClass_card_iff_isMMatrix _).mpr hM
        have hbounds := hInL.perronRoot_bounds_of_eq le_rfl hBs hsub
        rw [maxPrincipalPerronRoot_card Bs, EReal.coe_le_coe_iff] at hbounds
        exact hbounds.1
    have hlt : (t : EReal) < maxPrincipalPerronRoot B (r + 1) := by
      rcases eq_or_lt_of_le hr with rfl | hr_lt
      · rw [maxPrincipalPerronRoot_eq_top_of_card_lt B (Nat.lt_succ_self _)]
        exact EReal.coe_lt_top t
      · rw [maxPrincipalPerronRoot_eq_coe_of_pos_of_le B (Nat.succ_pos r) hr_lt,
          EReal.coe_lt_coe_iff]
        obtain ⟨β, hβ_card, hβ_notM⟩ := hnot hr_lt
        let _ : DecidableEq (β : Set ι) := Subtype.instDecidableEq
        let Bβ : Matrix (β : Set ι) (β : Set ι) ℝ := Matrix.submatrixClass B (β : Set ι)
        have hlt_β : t < perronRoot Bβ := by
          by_contra hle_β
          push Not at hle_β
          have hsub : Matrix.submatrixClass M (β : Set ι) =
              t • (1 : Matrix (β : Set ι) (β : Set ι) ℝ) - Bβ := by
            ext a b; by_cases hab : a = b
            · subst hab; simp [Bβ, B]
            · simp [Bβ, B, hab, show (a : ι) ≠ b from fun h ↦ hab (Subtype.ext h)]
          exact hβ_notM ⟨t, Bβ, ht_pos.le, fun a b ↦ hB.apply a.1 b.1, hle_β, hsub⟩
        have hle_sup := le_ciSup (Set.Finite.bddAbove (Set.finite_range
          (fun u : {u : Finset ι // u.card = r + 1} ↦
            perronRoot (Matrix.submatrixClass B (u.1 : Set ι))))) ⟨β, hβ_card⟩
        exact hlt_β.trans_le hle_sup
    exact ⟨t, B, hB, hle, hlt, hMB⟩

/-- **Nabben's $L_s$ classification of inverses of type-$D$ matrices**: for `1 ≤ n`, `StrictMono a`,
and `a ⟨0, hn⟩ ≠ 0`, letting `s := nonposParamCount a`, `(typeDMatrix a)⁻¹` is a tridiagonal
Z-matrix in `L_{s-1}` (with `L_{-1} := L_n`, expressed as `if s = 0 then n else s - 1`). -/
theorem typeDMatrix_inv_inLClass {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : a ⟨0, hn⟩ ≠ 0) :
    IsUnit (typeDMatrix a) ∧ (typeDMatrix a)⁻¹.IsTridiagonal ∧ (typeDMatrix a)⁻¹.IsZMatrix ∧
      InLClass (if nonposParamCount a = 0 then n else nonposParamCount a - 1)
        (typeDMatrix a)⁻¹ := by
  have hunit := isUnit_typeDMatrix hn ha ha0
  have htri := inv_typeDMatrix_isTridiagonal hn ha ha0
  have hZ := inv_typeDMatrix_isZMatrix hn ha ha0
  refine ⟨hunit, htri, hZ, ?_⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases lt_or_gt_of_ne ha0 with ha0_neg | ha0_pos
  · have hs_pos : 1 ≤ nonposParamCount a := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, nonposParamCount_eq_zero_iff hn ha]
      linarith
    have hs_ne0 : nonposParamCount a ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne0]
    have hs_le : nonposParamCount a ≤ n := nonposParamCount_le a
    rw [inLClass_iff_principalSubmatrix_isMMatrix hZ (by simp; omega)]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≤ 0
    have hScard : S.card = nonposParamCount a := rfl
    constructor
    · intro β _ hβ_card
      rw [inv_typeDMatrix_submatrixClass_isMMatrix_iff_of_neg hn ha ha0_neg β]
      intro hSsub
      have hcard := Finset.card_le_card hSsub
      rw [hScard] at hcard
      omega
    · intro _
      refine ⟨S, by rw [hScard]; omega, ?_⟩
      rw [inv_typeDMatrix_submatrixClass_isMMatrix_iff_of_neg hn ha ha0_neg S]
      exact not_not.mpr Finset.Subset.rfl
  · have hs0 : nonposParamCount a = 0 := (nonposParamCount_eq_zero_iff hn ha).mpr ha0_pos
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h]
    have hM : (typeDMatrix a)⁻¹.IsMMatrix := by
      have hsub := inv_typeDMatrix_submatrixClass_isNonsingularMMatrix_of_pos hn ha ha0_pos
        Finset.univ
      let _ : DecidableEq ((Finset.univ : Finset (Fin n)) : Set (Fin n)) :=
        Subtype.instDecidableEq
      let e : ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃ Fin n :=
        { toFun := Subtype.val
          invFun := fun i ↦ ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub_eq : (typeDMatrix a)⁻¹ =
          (Matrix.submatrixClass (typeDMatrix a)⁻¹
            ((Finset.univ : Finset (Fin n)) : Set (Fin n))).submatrix
            e.symm e.symm := by
        ext i j; rfl
      rw [hsub_eq]
      obtain ⟨α, N, hα, hN, hρ, hEq⟩ := hsub.isMMatrix
      refine ⟨α, N.submatrix e.symm e.symm, hα, fun i j ↦ hN.apply _ _, ?_, ?_⟩
      · rwa [perronRoot_reindex]
      · ext i j
        have hij := congrArg (fun M : Matrix _ _ ℝ ↦ M (e.symm i) (e.symm j)) hEq
        by_cases h : i = j
        · subst h; simpa using hij
        · have he : e.symm i ≠ e.symm j := fun heq ↦ h (e.symm.injective heq)
          simpa [h, he] using hij
    simpa [Fintype.card_fin] using (inLClass_card_iff_isMMatrix _).mpr hM

/-- **Survey classification (1)**: a type-$D$ matrix with `1 ≤ n` and `0 < a ⟨0, hn⟩` is an
inverse $M$-matrix with tridiagonal inverse. -/
theorem typeDMatrix_isInverseMMatrix {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (ha0 : 0 < a ⟨0, hn⟩) :
    IsInverseMMatrix (typeDMatrix a) ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  obtain ⟨hunit, htri, _, hInL⟩ := typeDMatrix_inv_inLClass hn ha ha0.ne'
  have hs0 : nonposParamCount a = 0 := (nonposParamCount_eq_zero_iff hn ha).mpr ha0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hs0 h] at hInL
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM : (typeDMatrix a)⁻¹.IsMMatrix :=
    (inLClass_card_iff_isMMatrix (typeDMatrix a)⁻¹).mp (by simpa using hInL)
  exact ⟨⟨hunit, hM⟩, htri⟩

/-- **Strict $N$-matrix refinement**: a type-$D$ matrix with `2 ≤ n` and `a ⟨n - 1, _⟩ < 0` is
invertible, and `(typeDMatrix a)⁻¹` is a tridiagonal $N$-matrix (and hence a tridiagonal
$N_0$-matrix). -/
theorem typeDMatrix_inv_isNMatrix_of_last_neg {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (ha : StrictMono a) (han : a ⟨n - 1, by omega⟩ < 0) :
    IsUnit (typeDMatrix a) ∧ IsNMatrix (typeDMatrix a)⁻¹ ∧ IsN0Matrix (typeDMatrix a)⁻¹ ∧
      (typeDMatrix a)⁻¹.IsTridiagonal := by
  have ha0 : a ⟨0, by omega⟩ < 0 :=
    (ha (Fin.lt_def.mpr (by simp; omega))).trans han
  have hunit := isUnit_typeDMatrix (by omega) ha ha0.ne
  have htri := inv_typeDMatrix_isTridiagonal (by omega) ha ha0.ne
  have hZ := inv_typeDMatrix_isZMatrix (by omega) ha ha0.ne
  have hunitInv : IsUnit (typeDMatrix a)⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hunit
  have hdet : IsUnit (typeDMatrix a).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinv_inv : IsEntrywiseNeg ((typeDMatrix a)⁻¹)⁻¹ := by
    rw [Matrix.nonsing_inv_nonsing_inv _ hdet]
    intro i j
    have hij : min i j ≤ ⟨n - 1, by omega⟩ :=
      Fin.le_iff_val_le_val.mpr (by have := (min i j).isLt; dsimp; omega)
    exact (ha.monotone hij).trans_lt han
  have hN : IsNMatrix (typeDMatrix a)⁻¹ :=
    (isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg hZ).mpr ⟨by simpa using hn, hunitInv, hinv_inv⟩
  exact ⟨hunit, hN, hN.isN0Matrix, htri⟩

/-- **Survey classification (2)**: a type-$D$ matrix with `2 ≤ n` and `a ⟨n - 1, _⟩ < 0` is an
inverse $N_0$-matrix with tridiagonal inverse. -/
theorem typeDMatrix_isInverseN0Matrix {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : StrictMono a)
    (han : a ⟨n - 1, by omega⟩ < 0) :
    IsInverseN0Matrix (typeDMatrix a) ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  obtain ⟨hunit, _, hN0, htri⟩ := typeDMatrix_inv_isNMatrix_of_last_neg hn ha han
  exact ⟨⟨hunit, hN0⟩, htri⟩

/-- **Survey classification (3)**: for a type-$D$ matrix with `3 ≤ n`, `0 < a ⟨n - 1, _⟩`, and
`a ⟨n - 2, _⟩ < 0`, `typeDMatrix a` is invertible and `(typeDMatrix a)⁻¹` is a tridiagonal
$F_0$-matrix. -/
theorem typeDMatrix_inv_isF0Matrix_of_neg_pos {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ}
    (ha : StrictMono a) (han1 : 0 < a ⟨n - 1, by omega⟩) (han2 : a ⟨n - 2, by omega⟩ < 0) :
    IsUnit (typeDMatrix a) ∧ IsF0Matrix (typeDMatrix a)⁻¹ ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  have ha0 : a ⟨0, by omega⟩ < 0 :=
    (ha (Fin.lt_def.mpr (by simp; omega))).trans han2
  obtain ⟨hunit, htri, _, hInL⟩ := typeDMatrix_inv_inLClass (by omega) ha ha0.ne
  have hs : nonposParamCount a = n - 1 := by
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≤ 0
    have hS : S = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n - 1 := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_contra hge
        push Not at hge
        have hi_last : (⟨n - 1, by omega⟩ : Fin n) ≤ i := Fin.le_iff_val_le_val.mpr hge
        linarith [ha.monotone hi_last]
      · intro hi
        have hi_pen : i ≤ ⟨n - 2, by omega⟩ := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
        exact (ha.monotone hi_pen).trans han2.le
    change S.card = n - 1
    rw [hS, Fin.card_filter_val_lt]
    exact Nat.min_eq_right (by omega)
  have hs_ne0 : nonposParamCount a ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne0, hs] at hInL
  have hF0 : IsF0Matrix (typeDMatrix a)⁻¹ :=
    isF0Matrix_iff_inLClass.mpr ⟨by simpa using hn, by simpa [Nat.sub_sub] using hInL⟩
  exact ⟨hunit, hF0, htri⟩

/-- **Boundary $N_0$-matrix refinement**: for a type-$D$ matrix with `2 ≤ n` and `a ⟨n - 1, _⟩ = 0`,
`typeDMatrix a` is invertible and `(typeDMatrix a)⁻¹` is a tridiagonal $N_0$-matrix that is not an
$N$-matrix. -/
theorem typeDMatrix_inv_isN0Matrix_not_isNMatrix_of_last_zero {n : ℕ} (hn : 2 ≤ n)
    {a : Fin n → ℝ} (ha : StrictMono a) (han : a ⟨n - 1, by omega⟩ = 0) :
    IsUnit (typeDMatrix a) ∧ IsN0Matrix (typeDMatrix a)⁻¹ ∧ ¬ IsNMatrix (typeDMatrix a)⁻¹ ∧
      (typeDMatrix a)⁻¹.IsTridiagonal := by
  have ha0 : a ⟨0, by omega⟩ < 0 :=
    (ha (Fin.lt_def.mpr (by simp; omega))).trans_eq han
  obtain ⟨hunit, htri, hZ, hInL⟩ := typeDMatrix_inv_inLClass (by omega) ha ha0.ne
  have hs : nonposParamCount a = n := by
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≤ 0
    have hS : S = Finset.univ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hi_last : i ≤ ⟨n - 1, by omega⟩ :=
        Fin.le_iff_val_le_val.mpr (by have := i.isLt; dsimp; omega)
      exact (ha.monotone hi_last).trans_eq han
    change S.card = n
    rw [hS, Finset.card_univ, Fintype.card_fin]
  have hs_ne0 : nonposParamCount a ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne0, hs] at hInL
  have hN0 : IsN0Matrix (typeDMatrix a)⁻¹ :=
    isN0Matrix_iff_inLClass.mpr ⟨by simpa using hn, by simpa using hInL⟩
  have hnotN : ¬ IsNMatrix (typeDMatrix a)⁻¹ := by
    intro hN
    have hneg := ((isNMatrix_iff_isUnit_and_inv_isEntrywiseNeg hZ).mp hN).2.2
    have hdet : IsUnit (typeDMatrix a).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [Matrix.nonsing_inv_nonsing_inv _ hdet] at hneg
    have hlt := hneg ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
    simp [typeDMatrix_apply, han] at hlt
  exact ⟨hunit, hN0, hnotN, htri⟩

/-- **Boundary $F_0$-matrix refinement**: for a type-$D$ matrix with `3 ≤ n` and `a ⟨n - 2, _⟩ = 0`,
`typeDMatrix a` is invertible and `(typeDMatrix a)⁻¹` is a tridiagonal $F_0$-matrix. -/
theorem typeDMatrix_inv_isF0Matrix_of_penultimate_zero {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ}
    (ha : StrictMono a) (han2 : a ⟨n - 2, by omega⟩ = 0) :
    IsUnit (typeDMatrix a) ∧ IsF0Matrix (typeDMatrix a)⁻¹ ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  have ha0 : a ⟨0, by omega⟩ < 0 :=
    (ha (Fin.lt_def.mpr (by simp; omega))).trans_eq han2
  obtain ⟨hunit, htri, _, hInL⟩ := typeDMatrix_inv_inLClass (by omega) ha ha0.ne
  have hs : nonposParamCount a = n - 1 := by
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a i ≤ 0
    have hS : S = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n - 1 := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        by_contra hge
        push Not at hge
        have hlt : (⟨n - 2, by omega⟩ : Fin n) < i := Fin.lt_def.mpr (by dsimp; omega)
        have hpos : 0 < a i := han2 ▸ ha hlt
        linarith
      · intro hi
        have hi_pen : i ≤ ⟨n - 2, by omega⟩ := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
        exact (ha.monotone hi_pen).trans_eq han2
    change S.card = n - 1
    rw [hS, Fin.card_filter_val_lt]
    exact Nat.min_eq_right (by omega)
  have hs_ne0 : nonposParamCount a ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne0, hs] at hInL
  have hF0 : IsF0Matrix (typeDMatrix a)⁻¹ :=
    isF0Matrix_iff_inLClass.mpr ⟨by simpa using hn, by simpa [Nat.sub_sub] using hInL⟩
  exact ⟨hunit, hF0, htri⟩

end Classification

/-! ### 5. Concrete Non-Vacuity Witnesses (`n = 3` and `n = 4`) -/

section Witnesses

/-- Non-vacuity witness (`n = 3`, `a_1 > 0`): `a i = i + 1` gives an inverse $M$-matrix of type $D$
with tridiagonal inverse. -/
theorem exists_typeD_inverseMMatrix_fin3 :
    ∃ a : Fin 3 → ℝ, StrictMono a ∧ 0 < a 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsInverseMMatrix (typeDMatrix a) ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 3 → ℝ := fun i ↦ (i : ℝ) + 1
  have ha : StrictMono a := fun i j hij ↦ by
    dsimp [a]
    linarith [show ((i : ℕ) : ℝ) < (j : ℕ) from Nat.cast_lt.mpr hij]
  have ha0 : 0 < a 0 := by norm_num [a]
  obtain ⟨hM, htri⟩ := typeDMatrix_isInverseMMatrix (n := 3) (by decide) ha ha0
  exact ⟨a, ha, ha0, typeDMatrix_isTypeDMatrix ha, hM, htri⟩

/-- Non-vacuity witness (`n = 3`, `a_n < 0`): `a i = i - 3` gives a type-$D$ matrix whose inverse is
a tridiagonal $N$-matrix (and hence an $N_0$-matrix). -/
theorem exists_typeD_inv_isNMatrix_fin3 :
    ∃ a : Fin 3 → ℝ, StrictMono a ∧ a 2 < 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsUnit (typeDMatrix a) ∧ IsNMatrix (typeDMatrix a)⁻¹ ∧ IsN0Matrix (typeDMatrix a)⁻¹ ∧
      (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 3 → ℝ := fun i ↦ (i : ℝ) - 3
  have ha : StrictMono a := fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) 3
  have han : a 2 < 0 := by norm_num [a]
  obtain ⟨hunit, hN, hN0, htri⟩ := typeDMatrix_inv_isNMatrix_of_last_neg (n := 3) (by decide) ha han
  exact ⟨a, ha, han, typeDMatrix_isTypeDMatrix ha, hunit, hN, hN0, htri⟩

/-- Non-vacuity witness (`n = 3`, `a_n = 0`): `a i = i - 2` gives a type-$D$ matrix whose inverse is
a tridiagonal $N_0$-matrix that is not an $N$-matrix. -/
theorem exists_typeD_inv_isN0Matrix_not_isNMatrix_fin3 :
    ∃ a : Fin 3 → ℝ, StrictMono a ∧ a 2 = 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsUnit (typeDMatrix a) ∧ IsN0Matrix (typeDMatrix a)⁻¹ ∧ ¬ IsNMatrix (typeDMatrix a)⁻¹ ∧
      (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 3 → ℝ := fun i ↦ (i : ℝ) - 2
  have ha : StrictMono a := fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) 2
  have han : a 2 = 0 := by norm_num [a]
  obtain ⟨hunit, hN0, hnotN, htri⟩ :=
    typeDMatrix_inv_isN0Matrix_not_isNMatrix_of_last_zero (n := 3) (by decide) ha han
  exact ⟨a, ha, han, typeDMatrix_isTypeDMatrix ha, hunit, hN0, hnotN, htri⟩

/-- Non-vacuity witness (`n = 3`, `a_{n-1} = 0`): `a i = i - 1` gives a type-$D$ matrix whose
inverse is a tridiagonal $F_0$-matrix. -/
theorem exists_typeD_inv_isF0Matrix_fin3 :
    ∃ a : Fin 3 → ℝ, StrictMono a ∧ a 1 = 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsUnit (typeDMatrix a) ∧ IsF0Matrix (typeDMatrix a)⁻¹ ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 3 → ℝ := fun i ↦ (i : ℝ) - 1
  have ha : StrictMono a := fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) 1
  have hapen : a 1 = 0 := by norm_num [a]
  obtain ⟨hunit, hF0, htri⟩ :=
    typeDMatrix_inv_isF0Matrix_of_penultimate_zero (n := 3) (by decide) ha hapen
  exact ⟨a, ha, hapen, typeDMatrix_isTypeDMatrix ha, hunit, hF0, htri⟩

/-- Non-vacuity witness (`n = 4`, `a_1 > 0`): `a i = i + 1` gives an inverse $M$-matrix of type $D$
with tridiagonal inverse. -/
theorem exists_typeD_inverseMMatrix_fin4 :
    ∃ a : Fin 4 → ℝ, StrictMono a ∧ 0 < a 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsInverseMMatrix (typeDMatrix a) ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 4 → ℝ := fun i ↦ (i : ℝ) + 1
  have ha : StrictMono a := fun i j hij ↦ by
    dsimp [a]
    linarith [show ((i : ℕ) : ℝ) < (j : ℕ) from Nat.cast_lt.mpr hij]
  have ha0 : 0 < a 0 := by norm_num [a]
  obtain ⟨hM, htri⟩ := typeDMatrix_isInverseMMatrix (n := 4) (by decide) ha ha0
  exact ⟨a, ha, ha0, typeDMatrix_isTypeDMatrix ha, hM, htri⟩

/-- Non-vacuity witness (`n = 4`, `a_n < 0`): `a i = i - 4` gives a type-$D$ matrix whose inverse is
a tridiagonal $N$-matrix (and hence an $N_0$-matrix). -/
theorem exists_typeD_inv_isNMatrix_fin4 :
    ∃ a : Fin 4 → ℝ, StrictMono a ∧ a 3 < 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsUnit (typeDMatrix a) ∧ IsNMatrix (typeDMatrix a)⁻¹ ∧ IsN0Matrix (typeDMatrix a)⁻¹ ∧
      (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 4 → ℝ := fun i ↦ (i : ℝ) - 4
  have ha : StrictMono a := fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) 4
  have han : a 3 < 0 := by norm_num [a]
  obtain ⟨hunit, hN, hN0, htri⟩ := typeDMatrix_inv_isNMatrix_of_last_neg (n := 4) (by decide) ha han
  exact ⟨a, ha, han, typeDMatrix_isTypeDMatrix ha, hunit, hN, hN0, htri⟩

/-- Non-vacuity witness (`n = 4`, `a_n = 0`): `a i = i - 3` gives a type-$D$ matrix whose inverse is
a tridiagonal $N_0$-matrix that is not an $N$-matrix. -/
theorem exists_typeD_inv_isN0Matrix_not_isNMatrix_fin4 :
    ∃ a : Fin 4 → ℝ, StrictMono a ∧ a 3 = 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsUnit (typeDMatrix a) ∧ IsN0Matrix (typeDMatrix a)⁻¹ ∧ ¬ IsNMatrix (typeDMatrix a)⁻¹ ∧
      (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 4 → ℝ := fun i ↦ (i : ℝ) - 3
  have ha : StrictMono a := fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) 3
  have han : a 3 = 0 := by norm_num [a]
  obtain ⟨hunit, hN0, hnotN, htri⟩ :=
    typeDMatrix_inv_isN0Matrix_not_isNMatrix_of_last_zero (n := 4) (by decide) ha han
  exact ⟨a, ha, han, typeDMatrix_isTypeDMatrix ha, hunit, hN0, hnotN, htri⟩

/-- Non-vacuity witness (`n = 4`, `a_{n-1} = 0`): `a i = i - 2` gives a type-$D$ matrix whose
inverse is a tridiagonal $F_0$-matrix. -/
theorem exists_typeD_inv_isF0Matrix_fin4 :
    ∃ a : Fin 4 → ℝ, StrictMono a ∧ a 2 = 0 ∧ IsTypeDMatrix (typeDMatrix a) ∧
      IsUnit (typeDMatrix a) ∧ IsF0Matrix (typeDMatrix a)⁻¹ ∧ (typeDMatrix a)⁻¹.IsTridiagonal := by
  let a : Fin 4 → ℝ := fun i ↦ (i : ℝ) - 2
  have ha : StrictMono a := fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) 2
  have hapen : a 2 = 0 := by norm_num [a]
  obtain ⟨hunit, hF0, htri⟩ :=
    typeDMatrix_inv_isF0Matrix_of_penultimate_zero (n := 4) (by decide) ha hapen
  exact ⟨a, ha, hapen, typeDMatrix_isTypeDMatrix ha, hunit, hF0, htri⟩

/-- Non-vacuity witness (`n = 4`, `s = 2`, `L_1`): `a i = i - 3/2` has two negative and two
positive parameters, yielding a tridiagonal inverse Z-matrix strictly in `L_1`. -/
theorem exists_typeD_inv_inLClass_one_fin4 :
    ∃ a : Fin 4 → ℝ, StrictMono a ∧ a 0 ≠ 0 ∧ nonposParamCount a = 2 ∧
      IsUnit (typeDMatrix a) ∧ (typeDMatrix a)⁻¹.IsTridiagonal ∧ (typeDMatrix a)⁻¹.IsZMatrix ∧
      InLClass 1 (typeDMatrix a)⁻¹ := by
  let a : Fin 4 → ℝ := fun i ↦ (i : ℝ) - 3 / 2
  have ha : StrictMono a := fun i j hij ↦ sub_lt_sub_right (Nat.cast_lt.mpr hij) (3 / 2)
  have ha0 : a 0 ≠ 0 := by norm_num [a]
  have hs : nonposParamCount a = 2 := by
    let S : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ a i ≤ 0
    have hS : S = Finset.univ.filter fun i : Fin 4 ↦ (i : ℕ) < 2 := by
      ext i
      fin_cases i <;> simp [S, a] <;> norm_num
    change S.card = 2
    rw [hS, Fin.card_filter_val_lt]
    decide
  obtain ⟨hunit, htri, hZ, hInL⟩ := typeDMatrix_inv_inLClass (n := 4) (by decide) ha ha0
  rw [hs] at hInL
  exact ⟨a, ha, ha0, hs, hunit, htri, hZ, by simpa using hInL⟩

end Witnesses

end Papers.arxiv_2412_00003
