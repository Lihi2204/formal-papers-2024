module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher Hojny, "Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming", arXiv:2405.08379, https://arxiv.org/abs/2405.08379. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.PiLex

import Mathlib.Data.Finset.Max

/-!
# Matrix Symmetry Actions and Lexicographic Row and Column Sorting

This module formalizes matrix row-permutation, column-permutation, and column-reflection symmetry
actions together with lexicographic vector comparison and simultaneous row- and column-sorting
characterizations from Section 6 of Christopher Hojny, *"Detecting and Handling Reflection
Symmetries in Mixed-Integer (Nonlinear) Programming"*
(`preprint_reflection_symmetries.tex`, `arXiv:2405.08379v1`)
under standard Lean axioms.

## Main declarations

- **Matrix symmetry actions & commutation laws** (`Papers.arxiv_2405_08379`):
  - `rowPermAction`, `rowMulAction`, `colPermAction`, `colMulAction`, `colReflAction`:
    left group actions of row permutations and column permutations on `Matrix (Fin p) (Fin q) ℝ`
    and involutive column-wise reflections around column centers `ξ : Fin q → ℝ`.
  - `rowPermAction_transpose`, `colPermAction_transpose`, `rowPermAction_colPermAction_comm`,
    `rowPermAction_colReflAction_comm`, `colPermAction_colReflAction_comm`,
    `colPermAction_colReflAction_const`: transpose dualities and pairwise commutation identities.
- **Lexicographic order on `Fin n → ℝ`** (`Papers.arxiv_2405_08379`):
  - `LexGe`, `LexGt`, `lexGt_iff`, `lexGe_iff`, `lexGe_iff_forall_le`, `lexGe_refl`,
    `lexGe_trans`, `lexGe_total`, `lexGe_antisymm`, `lexGe_of_lexGt`, `lexGt_iff_not_lexGe`,
    `lexGe_zero_le`: weak and strict lexicographic comparisons and coordinate characterizations.
- **Row and column lexicographic sorting** (`Papers.arxiv_2405_08379`):
  - `RowsLexSorted`, `ColsLexSorted`, `rowMajorVec`, `colMajorVec`,
    `lexGe_of_rowMajorVec_swap`, `rowsLexSorted_iff_adj`, `rowsLexSorted_iff_adj_swap`,
    `rowsLexSorted_iff_rowMajorVec_lexMax`, `exists_rowPerm_rowsLexSorted`,
    `rowsLexSorted_iff_colMajorVec_lexMax`, `colsLexSorted_iff_colMajorVec_lexMax`,
    `colsLexSorted_iff_rowMajorVec_lexMax`,
    `exists_rowPerm_colPerm_rowsLexSorted_colsLexSorted`: adjacent-row criteria, row-major and
    column-major orbit-maximality characterizations, and simultaneous row/column sorting.

## Source correspondence

Corresponds to `preprint_reflection_symmetries.tex`
(`arXiv:2405.08379v1`):
- Section 6 (`\label{sec:handling}`, Figure 8 `\label{fig:matrixsym}`, lines 2352–2485):
  `rowPermAction`, `colPermAction`, `colReflAction`, and their group-action and commutation laws.
- Section 6.1 (lines 2487–2543): `LexGe`, `LexGt`, and lexicographic order characterizations.
- Section 6.2 (`\label{sec:rowsymmetries}`, lines 2545–2597): `RowsLexSorted`, `rowMajorVec`,
  `rowsLexSorted_iff_adj`, `rowsLexSorted_iff_adj_swap`,
  `rowsLexSorted_iff_rowMajorVec_lexMax`, `exists_rowPerm_rowsLexSorted`.
- Section 6.4 (lines 2683–2710): `ColsLexSorted`, `colMajorVec`,
  `rowsLexSorted_iff_colMajorVec_lexMax`, `colsLexSorted_iff_colMajorVec_lexMax`,
  `colsLexSorted_iff_rowMajorVec_lexMax`, `exists_rowPerm_colPerm_rowsLexSorted_colsLexSorted`.

## Formalization Notes

In Section 6.4 (lines 2700–2706, `arXiv:2405.08379v1`), the informal stride formulas comparing the
flattened vectors `x` and `x'` of a `p × q` matrix write `x_{(i-1)p+j}` and `x'_{(j-1)q+i}`,
swapping the row count `p` and column count `q` in the stride multipliers; `rowMajorVec`
(`Fin (p * q)`) and `colMajorVec` (`Fin (q * p)`) use the exact `q`- and `p`-strides induced by
`finProdFinEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08379

open scoped Matrix

section MatrixActions

variable {p q : ℕ}

/-- Action of a row permutation `π : Equiv.Perm (Fin p)` on a `p × q` real matrix, sending
entry `(i, j)` to `M (π⁻¹ i) j`. -/
def rowPermAction (π : Equiv.Perm (Fin p)) (M : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ M (π⁻¹ i) j

lemma rowPermAction_def (π : Equiv.Perm (Fin p)) (M : Matrix (Fin p) (Fin q) ℝ) :
    rowPermAction π M = Matrix.of fun i j ↦ M (π⁻¹ i) j := rfl

@[simp, grind =] lemma rowPermAction_apply (π : Equiv.Perm (Fin p)) (M : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) (j : Fin q) : rowPermAction π M i j = M (π⁻¹ i) j := rfl

lemma rowPermAction_row (π : Equiv.Perm (Fin p)) (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) :
    rowPermAction π M i = M (π⁻¹ i) := rfl

/-- The identity row permutation acts trivially on any matrix. -/
@[simp, grind =] theorem rowPermAction_one (M : Matrix (Fin p) (Fin q) ℝ) :
    rowPermAction 1 M = M := by ext i j; simp

/-- Row permutation defines a left group action on matrices. -/
theorem rowPermAction_mul (π₁ π₂ : Equiv.Perm (Fin p)) (M : Matrix (Fin p) (Fin q) ℝ) :
    rowPermAction (π₁ * π₂) M = rowPermAction π₁ (rowPermAction π₂ M) := by
  ext i j; simp [mul_inv_rev]

/-- Left inversion identity for `rowPermAction`. -/
@[simp, grind =] theorem rowPermAction_inv_left (π : Equiv.Perm (Fin p))
    (M : Matrix (Fin p) (Fin q) ℝ) : rowPermAction π⁻¹ (rowPermAction π M) = M := by
  rw [← rowPermAction_mul, inv_mul_cancel, rowPermAction_one]

/-- Right inversion identity for `rowPermAction`. -/
@[simp, grind =] theorem rowPermAction_inv_right (π : Equiv.Perm (Fin p))
    (M : Matrix (Fin p) (Fin q) ℝ) : rowPermAction π (rowPermAction π⁻¹ M) = M := by
  rw [← rowPermAction_mul, mul_inv_cancel, rowPermAction_one]

/-- Left `MulAction` of `Equiv.Perm (Fin p)` on `Matrix (Fin p) (Fin q) ℝ` via `rowPermAction`. -/
@[instance_reducible]
def rowMulAction : MulAction (Equiv.Perm (Fin p)) (Matrix (Fin p) (Fin q) ℝ) where
  smul := rowPermAction
  one_smul := rowPermAction_one
  mul_smul := rowPermAction_mul

lemma rowMulAction_smul (π : Equiv.Perm (Fin p)) (M : Matrix (Fin p) (Fin q) ℝ) :
    rowMulAction.toSMul.smul π M = rowPermAction π M := rfl

/-- Action of a column permutation `σ : Equiv.Perm (Fin q)` on a `p × q` real matrix, sending
entry `(i, j)` to `M i (σ⁻¹ j)`. -/
def colPermAction (σ : Equiv.Perm (Fin q)) (M : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ M i (σ⁻¹ j)

lemma colPermAction_def (σ : Equiv.Perm (Fin q)) (M : Matrix (Fin p) (Fin q) ℝ) :
    colPermAction σ M = Matrix.of fun i j ↦ M i (σ⁻¹ j) := rfl

@[simp, grind =] lemma colPermAction_apply (σ : Equiv.Perm (Fin q)) (M : Matrix (Fin p) (Fin q) ℝ)
    (i : Fin p) (j : Fin q) : colPermAction σ M i j = M i (σ⁻¹ j) := rfl

/-- The identity column permutation acts trivially on any matrix. -/
@[simp, grind =] theorem colPermAction_one (M : Matrix (Fin p) (Fin q) ℝ) :
    colPermAction 1 M = M := by ext i j; simp

/-- Column permutation defines a left group action on matrices. -/
theorem colPermAction_mul (σ₁ σ₂ : Equiv.Perm (Fin q)) (M : Matrix (Fin p) (Fin q) ℝ) :
    colPermAction (σ₁ * σ₂) M = colPermAction σ₁ (colPermAction σ₂ M) := by
  ext i j; simp [mul_inv_rev]

/-- Left inversion identity for `colPermAction`. -/
@[simp, grind =] theorem colPermAction_inv_left (σ : Equiv.Perm (Fin q))
    (M : Matrix (Fin p) (Fin q) ℝ) : colPermAction σ⁻¹ (colPermAction σ M) = M := by
  rw [← colPermAction_mul, inv_mul_cancel, colPermAction_one]

/-- Right inversion identity for `colPermAction`. -/
@[simp, grind =] theorem colPermAction_inv_right (σ : Equiv.Perm (Fin q))
    (M : Matrix (Fin p) (Fin q) ℝ) : colPermAction σ (colPermAction σ⁻¹ M) = M := by
  rw [← colPermAction_mul, mul_inv_cancel, colPermAction_one]

/-- Left `MulAction` of `Equiv.Perm (Fin q)` on `Matrix (Fin p) (Fin q) ℝ` via `colPermAction`. -/
@[instance_reducible]
def colMulAction : MulAction (Equiv.Perm (Fin q)) (Matrix (Fin p) (Fin q) ℝ) where
  smul := colPermAction
  one_smul := colPermAction_one
  mul_smul := colPermAction_mul

lemma colMulAction_smul (σ : Equiv.Perm (Fin q)) (M : Matrix (Fin p) (Fin q) ℝ) :
    colMulAction.toSMul.smul σ M = colPermAction σ M := rfl

/-- Transposing a row-permuted matrix yields the corresponding column-permuted transpose. -/
@[simp, grind =] theorem rowPermAction_transpose (π : Equiv.Perm (Fin p))
    (M : Matrix (Fin p) (Fin q) ℝ) : (rowPermAction π M)ᵀ = colPermAction π Mᵀ := by ext; rfl

/-- Transposing a column-permuted matrix yields the corresponding row-permuted transpose. -/
@[simp, grind =] theorem colPermAction_transpose (σ : Equiv.Perm (Fin q))
    (M : Matrix (Fin p) (Fin q) ℝ) : (colPermAction σ M)ᵀ = rowPermAction σ Mᵀ := by ext; rfl

/-- Column reflection action around column centers `ξ : Fin q → ℝ`: reflects column `j`
around `ξ j` (`x ↦ 2 * ξ j - x`) whenever `s j = true`. -/
def colReflAction (ξ : Fin q → ℝ) (s : Fin q → Bool) (M : Matrix (Fin p) (Fin q) ℝ) :
    Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ if s j then 2 * ξ j - M i j else M i j

lemma colReflAction_def (ξ : Fin q → ℝ) (s : Fin q → Bool) (M : Matrix (Fin p) (Fin q) ℝ) :
    colReflAction ξ s M = Matrix.of fun i j ↦ if s j then 2 * ξ j - M i j else M i j := rfl

@[simp, grind =] lemma colReflAction_apply (ξ : Fin q → ℝ) (s : Fin q → Bool)
    (M : Matrix (Fin p) (Fin q) ℝ) (i : Fin p) (j : Fin q) :
    colReflAction ξ s M i j = if s j then 2 * ξ j - M i j else M i j := rfl

/-- Reflecting no columns leaves a matrix unchanged. -/
@[simp, grind =] theorem colReflAction_false (ξ : Fin q → ℝ) (M : Matrix (Fin p) (Fin q) ℝ) :
    colReflAction ξ (fun _ ↦ false) M = M := by ext i j; simp

/-- Composition of column reflections corresponds to coordinatewise `xor` of reflection bits. -/
theorem colReflAction_xor (ξ : Fin q → ℝ) (s₁ s₂ : Fin q → Bool) (M : Matrix (Fin p) (Fin q) ℝ) :
    colReflAction ξ (fun j ↦ xor (s₁ j) (s₂ j)) M =
      colReflAction ξ s₁ (colReflAction ξ s₂ M) := by
  ext i j; cases h₁ : s₁ j <;> cases h₂ : s₂ j <;> simp [h₁, h₂]

/-- Every column reflection mask `s` is an involution on matrices. -/
@[simp, grind =] theorem colReflAction_self (ξ : Fin q → ℝ) (s : Fin q → Bool)
    (M : Matrix (Fin p) (Fin q) ℝ) : colReflAction ξ s (colReflAction ξ s M) = M := by
  rw [← colReflAction_xor]; simp only [Bool.xor_self, colReflAction_false]

/-- Row permutations commute with column permutations. -/
theorem rowPermAction_colPermAction_comm (π : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q))
    (M : Matrix (Fin p) (Fin q) ℝ) :
    rowPermAction π (colPermAction σ M) = colPermAction σ (rowPermAction π M) := by ext; rfl

/-- Row permutations commute with column reflections. -/
theorem rowPermAction_colReflAction_comm (π : Equiv.Perm (Fin p)) (ξ : Fin q → ℝ)
    (s : Fin q → Bool) (M : Matrix (Fin p) (Fin q) ℝ) :
    rowPermAction π (colReflAction ξ s M) = colReflAction ξ s (rowPermAction π M) := by ext; rfl

/-- Column permutations intertwine column reflections by permuting both the column centers and
the reflection bitmask. -/
theorem colPermAction_colReflAction_comm (σ : Equiv.Perm (Fin q)) (ξ : Fin q → ℝ)
    (s : Fin q → Bool) (M : Matrix (Fin p) (Fin q) ℝ) :
    colPermAction σ (colReflAction ξ s M) =
      colReflAction (fun j ↦ ξ (σ⁻¹ j)) (fun j ↦ s (σ⁻¹ j)) (colPermAction σ M) := by
  ext i j; simp

/-- Column permutations commute with uniform-center column reflections up to permuting the
reflection bitmask. -/
theorem colPermAction_colReflAction_const (σ : Equiv.Perm (Fin q)) (c : ℝ) (s : Fin q → Bool)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    colPermAction σ (colReflAction (fun _ ↦ c) s M) =
      colReflAction (fun _ ↦ c) (fun j ↦ s (σ⁻¹ j)) (colPermAction σ M) :=
  colPermAction_colReflAction_comm σ (fun _ ↦ c) s M

end MatrixActions

section LexicographicOrder

variable {n : ℕ}

/-- Lexicographic greater-or-equal relation `x ≥_lex y` on `Fin n → ℝ`, defined via Mathlib's
`Lex` synonym (`toLex y ≤ toLex x`). -/
def LexGe (x y : Fin n → ℝ) : Prop := toLex y ≤ toLex x

/-- Strict lexicographic greater-than relation `x >_lex y` on `Fin n → ℝ`, defined via
Mathlib's `Lex` synonym (`toLex y < toLex x`). -/
def LexGt (x y : Fin n → ℝ) : Prop := toLex y < toLex x

lemma lexGe_def (x y : Fin n → ℝ) : LexGe x y = (toLex y ≤ toLex x) := rfl
lemma lexGt_def (x y : Fin n → ℝ) : LexGt x y = (toLex y < toLex x) := rfl
lemma lexGe_toLex_iff (x y : Fin n → ℝ) : LexGe x y ↔ toLex y ≤ toLex x := Iff.rfl
lemma lexGt_toLex_iff (x y : Fin n → ℝ) : LexGt x y ↔ toLex y < toLex x := Iff.rfl

/-- Coordinatewise characterization of strict lexicographic comparison `LexGt x y`. -/
theorem lexGt_iff {x y : Fin n → ℝ} :
    LexGt x y ↔ ∃ i : Fin n, (∀ j : Fin n, j < i → x j = y j) ∧ y i < x i := by
  rw [lexGt_toLex_iff]
  exact ⟨fun ⟨i, h, hlt⟩ ↦ ⟨i, fun j hj ↦ (h j hj).symm, hlt⟩,
    fun ⟨i, h, hlt⟩ ↦ ⟨i, fun j hj ↦ (h j hj).symm, hlt⟩⟩

/-- Coordinatewise characterization of weak lexicographic comparison `LexGe x y`. -/
theorem lexGe_iff {x y : Fin n → ℝ} :
    LexGe x y ↔ x = y ∨ ∃ i : Fin n, (∀ j : Fin n, j < i → x j = y j) ∧ y i < x i := by
  rw [lexGe_toLex_iff, le_iff_eq_or_lt, eq_comm, toLex_inj]
  exact or_congr Iff.rfl lexGt_iff

/-- Characterization of `LexGe x y` by prefix agreement implying `y i ≤ x i`. -/
theorem lexGe_iff_forall_le {x y : Fin n → ℝ} :
    LexGe x y ↔ ∀ i : Fin n, (∀ j : Fin n, j < i → x j = y j) → y i ≤ x i := by
  rw [lexGe_toLex_iff]
  refine ⟨fun h i hi ↦ Pi.apply_le_of_toLex h fun j hj ↦ (hi j hj).symm, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨i, hi, hlt⟩ := lexGt_iff.mp (lt_of_not_ge hnot)
  exact not_lt_of_ge (h i fun j hj ↦ (hi j hj).symm) hlt

/-- Reflexivity of `LexGe`. -/
theorem lexGe_refl (x : Fin n → ℝ) : LexGe x x := le_rfl

/-- Transitivity of `LexGe`. -/
theorem lexGe_trans {x y z : Fin n → ℝ} (hxy : LexGe x y) (hyz : LexGe y z) : LexGe x z :=
  le_trans hyz hxy

/-- Totality of `LexGe`. -/
theorem lexGe_total (x y : Fin n → ℝ) : LexGe x y ∨ LexGe y x := le_total (toLex y) (toLex x)

/-- Antisymmetry of `LexGe`. -/
theorem lexGe_antisymm {x y : Fin n → ℝ} (hxy : LexGe x y) (hyx : LexGe y x) : x = y :=
  toLex.injective (le_antisymm hyx hxy)

/-- Strict lexicographic comparison implies weak lexicographic comparison. -/
theorem lexGe_of_lexGt {x y : Fin n → ℝ} (h : LexGt x y) : LexGe x y := le_of_lt h

/-- Negation of `LexGe y x` is equivalent to `LexGt x y`. -/
theorem lexGt_iff_not_lexGe {x y : Fin n → ℝ} : LexGt x y ↔ ¬ LexGe y x := lt_iff_not_ge

/-- Weak lexicographic comparison implies comparison at the first coordinate `0`. -/
theorem lexGe_zero_le {m : ℕ} (hm : 0 < m) {x y : Fin m → ℝ} (h : LexGe x y) :
    y ⟨0, hm⟩ ≤ x ⟨0, hm⟩ :=
  lexGe_iff_forall_le.mp h ⟨0, hm⟩ fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

end LexicographicOrder

section RowAndColumnSymmetries

variable {p q : ℕ}

/-- A matrix `M` has lexicographically non-increasing rows (`M i₁ ≥_lex M i₂` for `i₁ ≤ i₂`). -/
def RowsLexSorted (M : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∀ i₁ i₂ : Fin p, i₁ ≤ i₂ → LexGe (M i₁) (M i₂)

lemma rowsLexSorted_def (M : Matrix (Fin p) (Fin q) ℝ) :
    RowsLexSorted M = ∀ i₁ i₂ : Fin p, i₁ ≤ i₂ → LexGe (M i₁) (M i₂) := rfl

lemma rowsLexSorted_iff {M : Matrix (Fin p) (Fin q) ℝ} :
    RowsLexSorted M ↔ ∀ i₁ i₂ : Fin p, i₁ ≤ i₂ → LexGe (M i₁) (M i₂) := Iff.rfl

/-- A matrix `M` has lexicographically non-increasing columns (its transpose has sorted rows). -/
def ColsLexSorted (M : Matrix (Fin p) (Fin q) ℝ) : Prop := RowsLexSorted Mᵀ

lemma colsLexSorted_def (M : Matrix (Fin p) (Fin q) ℝ) :
    ColsLexSorted M = RowsLexSorted Mᵀ := rfl

lemma colsLexSorted_iff {M : Matrix (Fin p) (Fin q) ℝ} :
    ColsLexSorted M ↔ RowsLexSorted Mᵀ := Iff.rfl

/-- Row-major flattening of a `p × q` matrix into `Fin (p * q) → ℝ`, mapping `(i, j)` to
index `i * q + j` via `finProdFinEquiv`. -/
def rowMajorVec (M : Matrix (Fin p) (Fin q) ℝ) : Fin (p * q) → ℝ :=
  fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

lemma rowMajorVec_def (M : Matrix (Fin p) (Fin q) ℝ) :
    rowMajorVec M = fun k ↦ M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp, grind =] lemma rowMajorVec_apply (M : Matrix (Fin p) (Fin q) ℝ) (k : Fin (p * q)) :
    rowMajorVec M k = M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Column-major flattening of a `p × q` matrix into `Fin (q * p) → ℝ` (`rowMajorVec Mᵀ`). -/
def colMajorVec (M : Matrix (Fin p) (Fin q) ℝ) : Fin (q * p) → ℝ := rowMajorVec Mᵀ

lemma colMajorVec_def (M : Matrix (Fin p) (Fin q) ℝ) : colMajorVec M = rowMajorVec Mᵀ := rfl

@[simp, grind =] lemma colMajorVec_apply (M : Matrix (Fin p) (Fin q) ℝ) (k : Fin (q * p)) :
    colMajorVec M k = M (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := rfl

@[simp, grind =] lemma colMajorVec_transpose (M : Matrix (Fin p) (Fin q) ℝ) :
    colMajorVec Mᵀ = rowMajorVec M := rfl

private theorem finProdFinEquiv_lt_iff {a b : Fin p × Fin q} :
    finProdFinEquiv a < finProdFinEquiv b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  rw [Fin.lt_def]; change a.2.val + q * a.1.val < b.2.val + q * b.1.val ↔ _
  have ha₂ := a.2.isLt; have hb₂ := b.2.isLt
  rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
  · have hmul : q * (a.1.val + 1) ≤ q * b.1.val := Nat.mul_le_mul_left q (Fin.lt_def.mp h1)
    rw [Nat.mul_add, mul_one] at hmul; exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by omega⟩
  · simp only [Fin.lt_def, h1, lt_self_iff_false, false_or, true_and]; omega
  · have hmul : q * (b.1.val + 1) ≤ q * a.1.val := Nat.mul_le_mul_left q (Fin.lt_def.mp h1)
    rw [Nat.mul_add, mul_one] at hmul
    refine ⟨fun h ↦ by omega, fun h ↦ h.elim (fun h ↦ absurd (lt_trans h h1) (lt_irrefl _))
      fun h ↦ absurd h.1 (ne_of_gt h1)⟩

/-- If `i₁ ≤ i₂` and `rowMajorVec M` is lexicographically at least the row-major vector obtained
by swapping rows `i₁` and `i₂`, then row `i₁` is lexicographically at least row `i₂`. -/
theorem lexGe_of_rowMajorVec_swap {M : Matrix (Fin p) (Fin q) ℝ} {i₁ i₂ : Fin p}
    (hle : i₁ ≤ i₂)
    (hmax : LexGe (rowMajorVec M) (rowMajorVec (rowPermAction (Equiv.swap i₁ i₂) M))) :
    LexGe (M i₁) (M i₂) := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact lexGe_refl _
  · by_contra hnot
    obtain ⟨j₀, hjprefix, hjlt⟩ := lexGt_iff.mp (lexGt_iff_not_lexGe.mpr hnot)
    let k₀ : Fin (p * q) := finProdFinEquiv (i₁, j₀)
    have hpref : ∀ k : Fin (p * q), k < k₀ →
        rowMajorVec (rowPermAction (Equiv.swap i₁ i₂) M) k = rowMajorVec M k := by
      intro k hk; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      rcases finProdFinEquiv_lt_iff.mp hk with hi | ⟨rfl, hj⟩
      · simp [rowPermAction_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hi)
          (ne_of_lt (lt_trans hi hlt))]
      · simp [rowPermAction_apply, hjprefix j hj]
    have hle_k₀ := lexGe_iff_forall_le.mp hmax k₀ fun k hk ↦ (hpref k hk).symm
    have hswap : (Equiv.swap i₁ i₂)⁻¹ i₁ = i₂ := by simp
    simp only [k₀, rowMajorVec_apply, finProdFinEquiv.symm_apply_apply,
      rowPermAction_apply, hswap] at hle_k₀
    exact not_lt_of_ge hle_k₀ hjlt

/-- A matrix has lexicographically sorted rows if and only if adjacent rows are in
lexicographic order. -/
theorem rowsLexSorted_iff_adj {M : Matrix (Fin p) (Fin q) ℝ} :
    RowsLexSorted M ↔ ∀ (i : Fin p) (hi : i.val + 1 < p), LexGe (M i) (M ⟨i.val + 1, hi⟩) := by
  refine ⟨fun h i hi ↦ h i ⟨i.val + 1, hi⟩ (Nat.le_succ i.val), fun hadj i₁ i₂ hle ↦ ?_⟩
  have hdiff : ∀ d : ℕ, ∀ a b : Fin p, b.val = a.val + d → LexGe (M a) (M b) := by
    intro d; induction d with
    | zero => intro a b hab; obtain rfl : a = b := Fin.ext (by omega); exact lexGe_refl _
    | succ d ih =>
      intro a b hab; let mid : Fin p := ⟨a.val + d, by omega⟩
      have h2 := hadj mid (by simpa [mid] using hab ▸ b.isLt)
      have hb_eq : (⟨mid.val + 1, by simpa [mid] using hab ▸ b.isLt⟩ : Fin p) = b :=
        Fin.ext (by dsimp [mid]; omega)
      rw [hb_eq] at h2; exact lexGe_trans (ih a mid rfl) h2
  exact hdiff (i₂.val - i₁.val) i₁ i₂ (Nat.add_sub_cancel' (Fin.le_def.mp hle)).symm

/-- A matrix has lexicographically sorted rows if and only if its row-major vector is
lexicographically maximal among all row permutations. -/
theorem rowsLexSorted_iff_rowMajorVec_lexMax {M : Matrix (Fin p) (Fin q) ℝ} :
    RowsLexSorted M ↔
      ∀ π : Equiv.Perm (Fin p), LexGe (rowMajorVec M) (rowMajorVec (rowPermAction π M)) := by
  classical
  refine ⟨fun hsort π ↦ ?_, fun hmax i₁ i₂ hle ↦ lexGe_of_rowMajorVec_swap hle (hmax _)⟩
  rw [lexGe_iff_forall_le]; intro k₀ hkpref
  obtain ⟨⟨i₀, j₀⟩, rfl⟩ := finProdFinEquiv.surjective k₀
  simp only [rowMajorVec_apply, finProdFinEquiv.symm_apply_apply, rowPermAction_apply]
  by_contra hlt_not; have hlt_entry : M i₀ j₀ < M (π⁻¹ i₀) j₀ := lt_of_not_ge hlt_not
  have hrow_pref : ∀ j : Fin q, j < j₀ → M i₀ j = M (π⁻¹ i₀) j := fun j hj ↦ by
    have hk_lt : finProdFinEquiv (i₀, j) < finProdFinEquiv (i₀, j₀) :=
      finProdFinEquiv_lt_iff.mpr (Or.inr ⟨rfl, hj⟩)
    simpa [rowMajorVec_apply, rowPermAction_apply] using hkpref _ hk_lt
  have hlex_lt : toLex (M i₀) < toLex (M (π⁻¹ i₀)) :=
    lexGt_iff.mpr ⟨j₀, fun j hj ↦ (hrow_pref j hj).symm, hlt_entry⟩
  let T : Finset (Fin p) := Finset.univ.filter fun i ↦ M i = M (π⁻¹ i₀)
  have hT_lt : ∀ i ∈ T, i < i₀ := fun i hiT ↦ by
    rw [Finset.mem_filter] at hiT; by_contra hi_not
    have hlex_ge : toLex (M i) ≤ toLex (M i₀) := hsort i₀ i (le_of_not_gt hi_not)
    rw [hiT.2] at hlex_ge; exact not_lt_of_ge hlex_ge hlex_lt
  have hT_map : T.image (fun i ↦ π⁻¹ i) ⊆ T := by
    intro x hx; obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
    have hi_lt : i < i₀ := hT_lt i hiT
    rw [Finset.mem_filter] at hiT ⊢
    refine ⟨Finset.mem_univ _, funext fun j ↦ ?_⟩
    have hk_lt : finProdFinEquiv (i, j) < finProdFinEquiv (i₀, j₀) :=
      finProdFinEquiv_lt_iff.mpr (Or.inl hi_lt)
    have heq := hkpref _ hk_lt
    simp only [rowMajorVec_apply, finProdFinEquiv.symm_apply_apply, rowPermAction_apply] at heq
    rw [← heq]; exact congrFun hiT.2 j
  have hT_eq : T.image (fun i ↦ π⁻¹ i) = T :=
    Finset.eq_of_subset_of_card_le hT_map
      (by rw [Finset.card_image_of_injective T (Equiv.injective π⁻¹)])
  have hmem : π⁻¹ i₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [← hT_eq, Finset.mem_image] at hmem; obtain ⟨i, hiT, hieq⟩ := hmem
  exact lt_irrefl i₀ (Equiv.injective π⁻¹ hieq ▸ hT_lt i hiT)

/-- A matrix has lexicographically sorted rows if and only if its row-major vector is
lexicographically at least the row-major vector under each of the `p - 1` adjacent row swaps. -/
theorem rowsLexSorted_iff_adj_swap {M : Matrix (Fin p) (Fin q) ℝ} :
    RowsLexSorted M ↔ ∀ (i : Fin p) (hi : i.val + 1 < p),
      LexGe (rowMajorVec M) (rowMajorVec (rowPermAction (Equiv.swap i ⟨i.val + 1, hi⟩) M)) :=
  ⟨fun h _ _ ↦ rowsLexSorted_iff_rowMajorVec_lexMax.mp h _,
    fun hadj ↦ rowsLexSorted_iff_adj.mpr fun i hi ↦
      lexGe_of_rowMajorVec_swap (Nat.le_succ i.val) (hadj i hi)⟩

/-- Every real matrix can be row-permuted so that its rows are lexicographically sorted. -/
theorem exists_rowPerm_rowsLexSorted (M : Matrix (Fin p) (Fin q) ℝ) :
    ∃ π : Equiv.Perm (Fin p), RowsLexSorted (rowPermAction π M) := by
  classical
  obtain ⟨π₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin p)))
    (fun π ↦ toLex (rowMajorVec (rowPermAction π M))) ⟨1, Finset.mem_univ 1⟩
  refine ⟨π₀, rowsLexSorted_iff_rowMajorVec_lexMax.mpr fun τ ↦ ?_⟩
  rw [← rowPermAction_mul]; exact hmax (τ * π₀) (Finset.mem_univ _)

/-- A matrix has lexicographically sorted rows if and only if its column-major vector is
lexicographically maximal among all row permutations. -/
theorem rowsLexSorted_iff_colMajorVec_lexMax {M : Matrix (Fin p) (Fin q) ℝ} :
    RowsLexSorted M ↔
      ∀ π : Equiv.Perm (Fin p), LexGe (colMajorVec M) (colMajorVec (rowPermAction π M)) := by
  classical
  constructor
  · intro hsort π; rw [lexGe_iff_forall_le]; intro k₀ hkpref
    obtain ⟨⟨j₀, i₀⟩, rfl⟩ := finProdFinEquiv.surjective k₀
    simp only [colMajorVec_apply, finProdFinEquiv.symm_apply_apply, rowPermAction_apply]
    by_contra hlt_not; have hlt_entry : M i₀ j₀ < M (π⁻¹ i₀) j₀ := lt_of_not_ge hlt_not
    have hcol_prev : ∀ (j : Fin q) (i : Fin p), j < j₀ → M i j = M (π⁻¹ i) j := fun j i hj ↦ by
      have hk_lt : finProdFinEquiv (j, i) < finProdFinEquiv (j₀, i₀) :=
        finProdFinEquiv_lt_iff.mpr (Or.inl hj)
      simpa [colMajorVec_apply, rowPermAction_apply] using hkpref _ hk_lt
    have hcol_cur : ∀ i : Fin p, i < i₀ → M i j₀ = M (π⁻¹ i) j₀ := fun i hi ↦ by
      have hk_lt : finProdFinEquiv (j₀, i) < finProdFinEquiv (j₀, i₀) :=
        finProdFinEquiv_lt_iff.mpr (Or.inr ⟨rfl, hi⟩)
      simpa [colMajorVec_apply, rowPermAction_apply] using hkpref _ hk_lt
    let T : Finset (Fin p) :=
      Finset.univ.filter fun i ↦ ∀ j : Fin q, j ≤ j₀ → M i j = M (π⁻¹ i₀) j
    have hT_lt : ∀ i ∈ T, i < i₀ := fun i hiT ↦ by
      rw [Finset.mem_filter] at hiT; by_contra hi_not
      have hlex_ge : toLex (M i) ≤ toLex (M i₀) := hsort i₀ i (le_of_not_gt hi_not)
      have hpref : ∀ j : Fin q, j < j₀ → M i₀ j = M i j := fun j hj ↦ by
        rw [hcol_prev j i₀ hj, ← hiT.2 j (le_of_lt hj)]
      have hlex_lt : toLex (M i₀) < toLex (M i) :=
        lexGt_iff.mpr ⟨j₀, fun j hj ↦ (hpref j hj).symm, by rw [hiT.2 j₀ le_rfl]; exact hlt_entry⟩
      exact not_lt_of_ge hlex_ge hlex_lt
    have hT_map : T.image (fun i ↦ π⁻¹ i) ⊆ T := by
      intro x hx; obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hx
      have hi_lt : i < i₀ := hT_lt i hiT
      rw [Finset.mem_filter] at hiT ⊢
      refine ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      rcases hj.eq_or_lt with rfl | hj_lt
      · rw [← hcol_cur i hi_lt]; exact hiT.2 j le_rfl
      · rw [← hcol_prev j i hj_lt]; exact hiT.2 j (le_of_lt hj_lt)
    have hT_eq : T.image (fun i ↦ π⁻¹ i) = T :=
      Finset.eq_of_subset_of_card_le hT_map
        (by rw [Finset.card_image_of_injective T (Equiv.injective π⁻¹)])
    have hmem : π⁻¹ i₀ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩
    rw [← hT_eq, Finset.mem_image] at hmem; obtain ⟨i, hiT, hieq⟩ := hmem
    exact lt_irrefl i₀ (Equiv.injective π⁻¹ hieq ▸ hT_lt i hiT)
  · intro hmax i₁ i₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact lexGe_refl _
    · by_contra hnot
      obtain ⟨j₀, hjprefix, hjlt⟩ := lexGt_iff.mp (lexGt_iff_not_lexGe.mpr hnot)
      let π : Equiv.Perm (Fin p) := Equiv.swap i₁ i₂
      let k₀ : Fin (q * p) := finProdFinEquiv (j₀, i₁)
      have hpref : ∀ k : Fin (q * p), k < k₀ →
          colMajorVec (rowPermAction π M) k = colMajorVec M k := by
        intro k hk; obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
        rcases finProdFinEquiv_lt_iff.mp hk with hj | ⟨rfl, hi⟩
        · simp only [colMajorVec_apply, finProdFinEquiv.symm_apply_apply, rowPermAction_apply]
          by_cases h1 : i = i₁
          · subst h1; simp [π, hjprefix j hj]
          · by_cases h2 : i = i₂
            · subst h2; simp [π, hjprefix j hj]
            · have hinv : π⁻¹ i = i := by simp [π, Equiv.swap_apply_of_ne_of_ne h1 h2]
              rw [hinv]
        · have hinv : π⁻¹ i = i := by
            simp [π, Equiv.swap_apply_of_ne_of_ne (ne_of_lt hi) (ne_of_lt (lt_trans hi hlt))]
          simp [colMajorVec_apply, rowPermAction_apply, hinv]
      have hle_k₀ := lexGe_iff_forall_le.mp (hmax π) k₀ fun k hk ↦ (hpref k hk).symm
      have hπ_i₁ : π⁻¹ i₁ = i₂ := by simp [π]
      simp only [k₀, colMajorVec_apply, finProdFinEquiv.symm_apply_apply, rowPermAction_apply,
        hπ_i₁] at hle_k₀
      exact not_lt_of_ge hle_k₀ hjlt

/-- A matrix has lexicographically sorted columns if and only if its column-major vector is
lexicographically maximal among all column permutations. -/
theorem colsLexSorted_iff_colMajorVec_lexMax {M : Matrix (Fin p) (Fin q) ℝ} :
    ColsLexSorted M ↔
      ∀ σ : Equiv.Perm (Fin q), LexGe (colMajorVec M) (colMajorVec (colPermAction σ M)) := by
  rw [colsLexSorted_iff, rowsLexSorted_iff_rowMajorVec_lexMax]
  exact forall_congr' fun σ ↦ by
    rw [← colPermAction_transpose, ← colMajorVec_def, ← colMajorVec_def]

/-- A matrix has lexicographically sorted columns if and only if its row-major vector is
lexicographically maximal among all column permutations. -/
theorem colsLexSorted_iff_rowMajorVec_lexMax {M : Matrix (Fin p) (Fin q) ℝ} :
    ColsLexSorted M ↔
      ∀ σ : Equiv.Perm (Fin q), LexGe (rowMajorVec M) (rowMajorVec (colPermAction σ M)) := by
  rw [colsLexSorted_iff, rowsLexSorted_iff_colMajorVec_lexMax]
  exact forall_congr' fun σ ↦ by
    rw [colMajorVec_transpose, ← colPermAction_transpose, colMajorVec_transpose]

/-- Every real matrix can be simultaneously row- and column-permuted so that both its rows
and its columns are lexicographically sorted. -/
theorem exists_rowPerm_colPerm_rowsLexSorted_colsLexSorted (M : Matrix (Fin p) (Fin q) ℝ) :
    ∃ (π : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)),
      RowsLexSorted (colPermAction σ (rowPermAction π M)) ∧
      ColsLexSorted (colPermAction σ (rowPermAction π M)) := by
  classical
  let act : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) → Matrix (Fin p) (Fin q) ℝ :=
    fun g ↦ colPermAction g.2 (rowPermAction g.1 M)
  obtain ⟨⟨π₀, σ₀⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)))
    (fun g ↦ toLex (rowMajorVec (act g))) ⟨(1, 1), Finset.mem_univ _⟩
  refine ⟨π₀, σ₀, ?_, ?_⟩
  · rw [rowsLexSorted_iff_rowMajorVec_lexMax]; intro π
    have hcomm : rowPermAction π (act (π₀, σ₀)) = act (π * π₀, σ₀) := by
      dsimp only [act]; rw [rowPermAction_colPermAction_comm, ← rowPermAction_mul]
    rw [hcomm]; exact hmax (π * π₀, σ₀) (Finset.mem_univ _)
  · rw [colsLexSorted_iff_rowMajorVec_lexMax]; intro σ
    have hcomm : colPermAction σ (act (π₀, σ₀)) = act (π₀, σ * σ₀) := by
      dsimp only [act]; rw [← colPermAction_mul]
    rw [hcomm]; exact hmax (π₀, σ * σ₀) (Finset.mem_univ _)

end RowAndColumnSymmetries

end Papers.arxiv_2405_08379
