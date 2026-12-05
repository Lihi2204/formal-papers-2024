module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic

/-!
# The Number-Filling Puzzle and Valid Precoding Index Matrices

This module formalizes Section I (Introduction, Notations, Examples 1 and 2) and Section III
(Definition 1 and the puzzle lower bound $\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}}$) of
`arXiv:2402.02189v1`:

1. **Notations**: offset-1 modulo `modOne` ($\mathsf{mod}_1$), $\{0, 1\}$-matrix predicate
   `IsZeroOneMatrix`, zero-replacement ordering `MatrixSub` ($\mathbf{A} \subseteq \mathbf{B}$),
   and matrix/row/column $\ell_0$-norms `matrixL0Norm` ($\|\mathbf{G}\|_0$), `rowL0Norm`
   ($\|\mathbf{G}[p, :]\|_0$), and `colL0Norm` ($\|\mathbf{G}[:, q]\|_0$).
2. **Valid precoding index matrices (Definition 1)**: `IsValidPrecodingMatrix` and the set
   `validPrecodingMatrices` ($\mathcal{G}_{\mathbf{M}}$).
3. **Submatrices and puzzle score**: the interference submatrix `submatrixG` ($\mathbf{G}^{(p)}$),
   its distinct positive symbol set `submatrixSymbols` and cardinality `gCount` ($g^{(p)}$),
   row load `rowLoad` ($\|\mathbf{G}[p, :]\|_0 + g^{(p)}$), worst-case load `maxRowLoad`,
   puzzle score `puzzleScore` ($\mathsf{S}$), and maximum puzzle score `sumDoFLb`
   ($\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}}$).
4. **Introductory Examples 1 and 2**: complete verification of the $3$-user interference channel
   fillings ($\mathsf{S} = 3/2$ vs. $\mathsf{S} = 1$) and the $4$-user partially connected
   X-channel fillings ($\mathsf{S} = 11/5$ vs. $\mathsf{S} = 2$).

## Main declarations

- `Papers.«arxiv-2402.02189».modOne`
- `Papers.«arxiv-2402.02189».IsZeroOneMatrix`, `Papers.«arxiv-2402.02189».MatrixSub`
- `Papers.«arxiv-2402.02189».matrixL0Norm`, `Papers.«arxiv-2402.02189».rowL0Norm`,
  `Papers.«arxiv-2402.02189».colL0Norm`
- `Papers.«arxiv-2402.02189».IsValidPrecodingMatrix`,
  `Papers.«arxiv-2402.02189».validPrecodingMatrices`
- `Papers.«arxiv-2402.02189».submatrixG`, `Papers.«arxiv-2402.02189».submatrixSymbols`,
  `Papers.«arxiv-2402.02189».gCount`, `Papers.«arxiv-2402.02189».rowLoad`,
  `Papers.«arxiv-2402.02189».maxRowLoad`, `Papers.«arxiv-2402.02189».puzzleScore`,
  `Papers.«arxiv-2402.02189».sumDoFLb`
- `Papers.«arxiv-2402.02189».example1_scores`, `Papers.«arxiv-2402.02189».example2_scores`

## Source correspondence

In `conference_isit_sudoku_verlong.tex` (`arXiv:2402.02189v1`):
- Section I, `\label{eqn:intro_example}` (lines 122–133): `example1M`, `example1N`
- Section I, `\label{eq:score}` (lines 148–152): `puzzleScore`, `rowLoad`, `maxRowLoad`
- Section I, Example 1, `\label{eqn:intro_example_pre}` (lines 156–170): `example1G1`,
  `example1G2`, `example1_scores`
- Section I, Example 2, `\label{eqn:example_mm}` (lines 172–201): `example2M`, `example2G1`,
  `example2G2`, `example2_scores`
- Section I, Notations (lines 210–213): `modOne`, `matrixL0Norm`, `rowL0Norm`, `colL0Norm`,
  `IsZeroOneMatrix`, `MatrixSub`
- Section III, Definition 1, `\label{def:valide_precoding_index_matrix}` (lines 258–264):
  `IsValidPrecodingMatrix`, `validPrecodingMatrices`
- Section III, `\label{eqn:sub_G}` (lines 266–271): `submatrixG`, `submatrixSymbols`, `gCount`
- Section III, `\label{eqn:dof_lower_bound}` (lines 281–289): `sumDoFLb`,
  `puzzleScore_le_sumDoFLb`

## Formalization Notes

None in this module (see `Papers/arxiv-2402.02189/README.md` (`## Formalization Notes`) and
`SymmetricChannels.lean` for Section III-A / Section V notes).
-/

@[expose] public section

namespace Papers.arxiv_2402_02189

open scoped BigOperators

/-! ### 1. Notations: Offset-1 Modulo, `{0, 1}`-Matrices, and Matrix $\ell_0$-Norms -/

section Notations

/-- The offset-$1$ modulo operation $a \;\mathsf{mod}_1\; n$, returning $a \bmod n$ when the
remainder is non-zero and returning the divisor $n$ when $a \bmod n = 0$. -/
def modOne (a n : ℕ) : ℕ :=
  if a % n = 0 then n else a % n

/-- Definitional unfolding of `modOne`. -/
lemma modOne_def (a n : ℕ) : modOne a n = if a % n = 0 then n else a % n := rfl

/-- When $n \mid a$, `modOne a n = n`. -/
theorem modOne_eq_of_dvd {a n : ℕ} (h : n ∣ a) : modOne a n = n := by
  rw [modOne_def, ite_eq_left (Nat.mod_eq_zero_of_dvd h)]

/-- When $n \nmid a$, `modOne a n = a % n`. -/
theorem modOne_eq_mod_of_not_dvd {a n : ℕ} (h : ¬ n ∣ a) : modOne a n = a % n := by
  have hne : a % n ≠ 0 := fun h0 ↦ h (Nat.dvd_of_mod_eq_zero h0)
  rw [modOne_def, ite_eq_right hne]

/-- On $1$-indexed successors $k + 1$, `modOne (k + 1) n` coincides with `(k % n) + 1` for every
positive divisor `0 < n`. -/
theorem modOne_succ_eq (k n : ℕ) (hn : 0 < n) : modOne (k + 1) n = (k % n) + 1 := by
  rw [modOne_def]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [Nat.mod_one]
  · have hlt : k % n < n := Nat.mod_lt k hn
    by_cases hlast : k % n + 1 = n
    · have hmod : (k + 1) % n = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hlast, Nat.mod_self]
      rw [ite_eq_left hmod, hlast]
    · have hlt' : k % n + 1 < n := by omega
      have hmod : (k + 1) % n = k % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt']
      have hne : (k + 1) % n ≠ 0 := by omega
      rw [ite_eq_right hne, hmod]

/-- For $0 < n$, `modOne a n` is strictly positive. -/
theorem modOne_pos (a : ℕ) {n : ℕ} (hn : 0 < n) : 0 < modOne a n := by
  rw [modOne_def]
  split_ifs with h
  · exact hn
  · exact Nat.pos_of_ne_zero h

/-- For $0 < n$, `modOne a n ≤ n`. -/
theorem modOne_le (a : ℕ) {n : ℕ} (hn : 0 < n) : modOne a n ≤ n := by
  rw [modOne_def]
  split_ifs with h
  · exact le_rfl
  · exact (Nat.mod_lt a hn).le

/-- A matrix `A : Matrix m n ℕ` is a `{0, 1}`-matrix if every entry belongs to `{0, 1}`. -/
def IsZeroOneMatrix {m n : Type*} (A : Matrix m n ℕ) : Prop :=
  ∀ p q, A p q = 0 ∨ A p q = 1

/-- Definitional unfolding of `IsZeroOneMatrix`. -/
lemma isZeroOneMatrix_def {m n : Type*} (A : Matrix m n ℕ) :
    IsZeroOneMatrix A = ∀ p q, A p q = 0 ∨ A p q = 1 := rfl

/-- Pointwise characterization of `IsZeroOneMatrix`. -/
@[simp, grind =]
theorem isZeroOneMatrix_iff {m n : Type*} {A : Matrix m n ℕ} :
    IsZeroOneMatrix A ↔ ∀ p q, A p q = 0 ∨ A p q = 1 := Iff.rfl

/-- Every entry of a `{0, 1}`-matrix is at most `1`. -/
theorem IsZeroOneMatrix.entry_le_one {m n : Type*} {A : Matrix m n ℕ} (hA : IsZeroOneMatrix A)
    (p : m) (q : n) : A p q ≤ 1 := by
  rcases hA p q with h0 | h1 <;> omega

/-- For a `{0, 1}`-matrix, an entry is non-zero if and only if it equals `1`. -/
theorem IsZeroOneMatrix.ne_zero_iff_eq_one {m n : Type*} {A : Matrix m n ℕ}
    (hA : IsZeroOneMatrix A) (p : m) (q : n) : A p q ≠ 0 ↔ A p q = 1 := by
  rcases hA p q with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a `{0, 1}`-matrix, an entry is positive if and only if it equals `1`. -/
theorem IsZeroOneMatrix.pos_iff_eq_one {m n : Type*} {A : Matrix m n ℕ}
    (hA : IsZeroOneMatrix A) (p : m) (q : n) : 0 < A p q ↔ A p q = 1 := by
  rcases hA p q with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The matrix inclusion relation $\mathbf{A} \subseteq \mathbf{B}$ from Section I Notations:
$\mathbf{A}$ is obtained from $\mathbf{B}$ by replacing certain entries with $0$, i.e., every
entry of $\mathbf{A}$ either equals $0$ or coincides with the corresponding entry of
$\mathbf{B}$. -/
def MatrixSub {m n : Type*} (A B : Matrix m n ℕ) : Prop :=
  ∀ p q, A p q = 0 ∨ A p q = B p q

/-- Definitional unfolding of `MatrixSub`. -/
lemma matrixSub_def {m n : Type*} (A B : Matrix m n ℕ) :
    MatrixSub A B = ∀ p q, A p q = 0 ∨ A p q = B p q := rfl

/-- Pointwise characterization of `MatrixSub`. -/
@[simp, grind =]
theorem matrixSub_iff {m n : Type*} {A B : Matrix m n ℕ} :
    MatrixSub A B ↔ ∀ p q, A p q = 0 ∨ A p q = B p q := Iff.rfl

/-- Reflexivity of `MatrixSub`: every matrix satisfies $\mathbf{A} \subseteq \mathbf{A}$. -/
theorem MatrixSub.refl {m n : Type*} (A : Matrix m n ℕ) : MatrixSub A A :=
  fun _ _ ↦ Or.inr rfl

/-- Transitivity of `MatrixSub`. -/
theorem MatrixSub.trans {m n : Type*} {A B C : Matrix m n ℕ}
    (hAB : MatrixSub A B) (hBC : MatrixSub B C) : MatrixSub A C := by
  intro p q
  rcases hAB p q with h0 | h1
  · exact Or.inl h0
  · rcases hBC p q with h0' | h1'
    · exact Or.inl (h1.trans h0')
    · exact Or.inr (h1.trans h1')

/-- Under `MatrixSub A B`, zeros of `B` force zeros of `A`. -/
theorem MatrixSub.zero_of_zero {m n : Type*} {A B : Matrix m n ℕ}
    (hAB : MatrixSub A B) {p : m} {q : n} (hB : B p q = 0) : A p q = 0 := by
  rcases hAB p q with h0 | h1
  · exact h0
  · exact h1.trans hB

/-- Under `MatrixSub A B`, a non-zero entry of `A` equals the corresponding entry of `B`. -/
theorem MatrixSub.eq_of_ne_zero {m n : Type*} {A B : Matrix m n ℕ}
    (hAB : MatrixSub A B) {p : m} {q : n} (hA : A p q ≠ 0) : B p q = A p q := by
  rcases hAB p q with h0 | h1
  · exact absurd h0 hA
  · exact h1.symm

/-- For `{0, 1}`-matrices, `MatrixSub A B` is equivalent to entrywise inequality `A p q ≤ B p q`. -/
theorem IsZeroOneMatrix.matrixSub_iff_le {m n : Type*} {A B : Matrix m n ℕ}
    (hA : IsZeroOneMatrix A) (hB : IsZeroOneMatrix B) :
    MatrixSub A B ↔ ∀ p q, A p q ≤ B p q := by
  refine ⟨fun h p q ↦ ?_, fun h p q ↦ ?_⟩
  · rcases h p q with h0 | h1 <;> omega
  · have hle := h p q
    rcases hA p q with hA0 | hA1
    · exact Or.inl hA0
    · rcases hB p q with hB0 | hB1
      · omega
      · exact Or.inr (hA1.trans hB1.symm)

/-- The $\ell_0$-norm $\|\mathbf{A}\|_0$ of a finite matrix `A`: the total number of non-zero
entries in `A`. -/
def matrixL0Norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℕ) : ℕ :=
  ((Finset.univ : Finset (m × n)).filter fun pq ↦ 0 < A pq.1 pq.2).card

/-- Definitional unfolding of `matrixL0Norm`. -/
lemma matrixL0Norm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℕ) :
    matrixL0Norm A =
      ((Finset.univ : Finset (m × n)).filter fun pq ↦ 0 < A pq.1 pq.2).card := rfl

/-- The row $\ell_0$-norm $\|\mathbf{A}[p, :]\|_0$: the number of non-zero entries in row `p` of
`A`. -/
def rowL0Norm {m n : Type*} [Fintype n] (A : Matrix m n ℕ) (p : m) : ℕ :=
  ((Finset.univ : Finset n).filter fun q ↦ 0 < A p q).card

/-- Definitional unfolding of `rowL0Norm`. -/
lemma rowL0Norm_def {m n : Type*} [Fintype n] (A : Matrix m n ℕ) (p : m) :
    rowL0Norm A p = ((Finset.univ : Finset n).filter fun q ↦ 0 < A p q).card := rfl

/-- The column $\ell_0$-norm $\|\mathbf{A}[:, q]\|_0$: the number of non-zero entries in column `q`
of `A`. -/
def colL0Norm {m n : Type*} [Fintype m] (A : Matrix m n ℕ) (q : n) : ℕ :=
  ((Finset.univ : Finset m).filter fun p ↦ 0 < A p q).card

/-- Definitional unfolding of `colL0Norm`. -/
lemma colL0Norm_def {m n : Type*} [Fintype m] (A : Matrix m n ℕ) (q : n) :
    colL0Norm A q = ((Finset.univ : Finset m).filter fun p ↦ 0 < A p q).card := rfl

/-- The zero matrix has `matrixL0Norm 0 = 0`. -/
@[simp]
theorem matrixL0Norm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matrixL0Norm (0 : Matrix m n ℕ) = 0 := by
  simp [matrixL0Norm_def]

/-- The zero matrix has `rowL0Norm 0 p = 0` for every row `p`. -/
@[simp]
theorem rowL0Norm_zero {m n : Type*} [Fintype n] (p : m) :
    rowL0Norm (0 : Matrix m n ℕ) p = 0 := by
  simp [rowL0Norm_def]

/-- The zero matrix has `colL0Norm 0 q = 0` for every column `q`. -/
@[simp]
theorem colL0Norm_zero {m n : Type*} [Fintype m] (q : n) :
    colL0Norm (0 : Matrix m n ℕ) q = 0 := by
  simp [colL0Norm_def]

/-- Row-wise decomposition of $\|\mathbf{A}\|_0$:
`matrixL0Norm A = ∑ p, rowL0Norm A p`. -/
theorem matrixL0Norm_eq_sum_rowL0Norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℕ) :
    matrixL0Norm A = ∑ p : m, rowL0Norm A p := by
  simp only [matrixL0Norm_def, rowL0Norm_def, Finset.card_eq_sum_ones]
  rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_filter]

/-- Column-wise decomposition of $\|\mathbf{A}\|_0$:
`matrixL0Norm A = ∑ q, colL0Norm A q`. -/
theorem matrixL0Norm_eq_sum_colL0Norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℕ) :
    matrixL0Norm A = ∑ q : n, colL0Norm A q := by
  simp only [matrixL0Norm_def, colL0Norm_def, Finset.card_eq_sum_ones]
  rw [← Finset.univ_product_univ, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_filter]

/-- Every row $\ell_0$-norm is bounded above by the number of columns `Fintype.card n`. -/
theorem rowL0Norm_le_card {m n : Type*} [Fintype n] (A : Matrix m n ℕ) (p : m) :
    rowL0Norm A p ≤ Fintype.card n :=
  Finset.card_filter_le _ _

/-- The matrix $\ell_0$-norm is bounded above by `Fintype.card m * Fintype.card n`. -/
theorem matrixL0Norm_le_mul_card {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℕ) :
    matrixL0Norm A ≤ Fintype.card m * Fintype.card n := by
  rw [matrixL0Norm_def]
  exact (Finset.card_filter_le (Finset.univ : Finset (m × n))
    (fun pq ↦ 0 < A pq.1 pq.2)).trans (by simp [Fintype.card_prod])

/-- Transposing a matrix exchanges `rowL0Norm` and `colL0Norm`. -/
@[simp]
theorem rowL0Norm_transpose {m n : Type*} [Fintype m] (A : Matrix m n ℕ) (q : n) :
    rowL0Norm A.transpose q = colL0Norm A q := rfl

/-- Transposing a matrix exchanges `colL0Norm` and `rowL0Norm`. -/
@[simp]
theorem colL0Norm_transpose {m n : Type*} [Fintype n] (A : Matrix m n ℕ) (p : m) :
    colL0Norm A.transpose p = rowL0Norm A p := rfl

end Notations

/-! ### 2. Valid Precoding Index Matrices (Definition 1) -/

section ValidPrecodingMatrix

variable {K : ℕ}

/-- **Definition 1 (`\label{def:valide_precoding_index_matrix}`)**: For a message flow matrix
$\mathbf{M} \in \{0, 1\}^{\mathsf{K} \times \mathsf{K}}$, a matrix
$\mathbf{G} \in \mathbb{N}_0^{\mathsf{K} \times \mathsf{K}}$ is a **valid precoding index matrix**
if:
1. $\mathbf{G}$ inherits zeros from $\mathbf{M}$:
   $\mathbf{M}[p, q] = 0 \implies \mathbf{G}[p, q] = 0$;
2. all non-zero entries in each column are distinct:
   $\mathbf{G}[p, q] = \mathbf{G}[p', q]$ for $p \neq p' \implies \mathbf{G}[p, q] = 0$. -/
def IsValidPrecodingMatrix (M G : Matrix (Fin K) (Fin K) ℕ) : Prop :=
  (∀ p q, M p q = 0 → G p q = 0) ∧
    (∀ p p' q, p ≠ p' → G p q = G p' q → G p q = 0)

/-- Decidability of `IsValidPrecodingMatrix` on finite matrices. -/
instance instDecidableIsValidPrecodingMatrix (M G : Matrix (Fin K) (Fin K) ℕ) :
    Decidable (IsValidPrecodingMatrix M G) :=
  @instDecidableAnd _ _
    (@Nat.decidableForallFin K _ fun _ ↦
      @Nat.decidableForallFin K _ fun _ ↦ inferInstance)
    (@Nat.decidableForallFin K _ fun _ ↦
      @Nat.decidableForallFin K _ fun _ ↦
        @Nat.decidableForallFin K _ fun _ ↦ inferInstance)

/-- Definitional unfolding of `IsValidPrecodingMatrix`. -/
lemma isValidPrecodingMatrix_def (M G : Matrix (Fin K) (Fin K) ℕ) :
    IsValidPrecodingMatrix M G =
      ((∀ p q, M p q = 0 → G p q = 0) ∧
        (∀ p p' q, p ≠ p' → G p q = G p' q → G p q = 0)) := rfl

/-- Logical characterization of `IsValidPrecodingMatrix`. -/
@[simp, grind =]
theorem isValidPrecodingMatrix_iff {M G : Matrix (Fin K) (Fin K) ℕ} :
    IsValidPrecodingMatrix M G ↔
      (∀ p q, M p q = 0 → G p q = 0) ∧
        (∀ p p' q, p ≠ p' → G p q = G p' q → G p q = 0) := Iff.rfl

/-- The set $\mathcal{G}_{\mathbf{M}}$ of all valid precoding index matrices for $\mathbf{M}$. -/
def validPrecodingMatrices (M : Matrix (Fin K) (Fin K) ℕ) : Set (Matrix (Fin K) (Fin K) ℕ) :=
  {G | IsValidPrecodingMatrix M G}

/-- Definitional unfolding of `validPrecodingMatrices`. -/
lemma validPrecodingMatrices_def (M : Matrix (Fin K) (Fin K) ℕ) :
    validPrecodingMatrices M = {G | IsValidPrecodingMatrix M G} := rfl

/-- Membership characterization for `validPrecodingMatrices`. -/
@[simp, grind =]
theorem mem_validPrecodingMatrices_iff {M G : Matrix (Fin K) (Fin K) ℕ} :
    G ∈ validPrecodingMatrices M ↔ IsValidPrecodingMatrix M G := Iff.rfl

/-- The zero matrix is always a valid precoding index matrix for any message matrix `M`. -/
theorem isValidPrecodingMatrix_zero (M : Matrix (Fin K) (Fin K) ℕ) :
    IsValidPrecodingMatrix M 0 :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- The set $\mathcal{G}_{\mathbf{M}}$ of valid precoding index matrices is always nonempty. -/
theorem validPrecodingMatrices_nonempty (M : Matrix (Fin K) (Fin K) ℕ) :
    (validPrecodingMatrices M).Nonempty :=
  ⟨0, isValidPrecodingMatrix_zero M⟩

/-- If `G` is a valid precoding index matrix for `M` and `0 < G p q`, then `M p q ≠ 0`. -/
theorem IsValidPrecodingMatrix.msg_ne_zero_of_pos {M G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) {p q : Fin K} (hpos : 0 < G p q) : M p q ≠ 0 := by
  intro hM0
  have hG0 : G p q = 0 := hG.1 p q hM0
  exact hpos.ne' hG0

/-- If `M` is a `{0, 1}`-matrix, `G` is a valid precoding index matrix for `M`, and `0 < G p q`,
then `M p q = 1`. -/
theorem IsValidPrecodingMatrix.msg_eq_one_of_pos {M G : Matrix (Fin K) (Fin K) ℕ}
    (hM : IsZeroOneMatrix M) (hG : IsValidPrecodingMatrix M G) {p q : Fin K} (hpos : 0 < G p q) :
    M p q = 1 :=
  (hM.ne_zero_iff_eq_one p q).mp (hG.msg_ne_zero_of_pos hpos)

/-- If `M ⊆ N`, `N` is a `{0, 1}`-matrix, and `G` is valid for `M`, then `0 < G p q` forces
`N p q = 1`. -/
theorem IsValidPrecodingMatrix.conn_eq_one_of_pos {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N) (hG : IsValidPrecodingMatrix M G)
    {p q : Fin K} (hpos : 0 < G p q) : N p q = 1 := by
  have hMne : M p q ≠ 0 := hG.msg_ne_zero_of_pos hpos
  have hNne : N p q ≠ 0 := fun hN0 ↦ hMne (hMN.zero_of_zero hN0)
  exact (hN.ne_zero_iff_eq_one p q).mp hNne

/-- Column-wise injectivity of positive entries in a valid precoding index matrix: if
`0 < G p q` and `G p q = G p' q`, then `p = p'`. -/
theorem IsValidPrecodingMatrix.eq_of_pos_of_eq {M G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) {p p' q : Fin K} (hpos : 0 < G p q)
    (heq : G p q = G p' q) : p = p' := by
  by_contra hne
  exact hpos.ne' (hG.2 p p' q hne heq)

/-- If `G` is a valid precoding index matrix for `M`, then `rowL0Norm G p ≤ rowL0Norm M p`. -/
theorem IsValidPrecodingMatrix.rowL0Norm_le {M G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) (p : Fin K) : rowL0Norm G p ≤ rowL0Norm M p := by
  rw [rowL0Norm_def, rowL0Norm_def]
  refine Finset.card_le_card fun q hq ↦ ?_
  rw [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, Nat.pos_of_ne_zero (hG.msg_ne_zero_of_pos hq.2)⟩

/-- If `G` is a valid precoding index matrix for `M`, then `matrixL0Norm G ≤ matrixL0Norm M`. -/
theorem IsValidPrecodingMatrix.matrixL0Norm_le {M G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) : matrixL0Norm G ≤ matrixL0Norm M := by
  rw [matrixL0Norm_eq_sum_rowL0Norm, matrixL0Norm_eq_sum_rowL0Norm]
  exact Finset.sum_le_sum fun p _ ↦ hG.rowL0Norm_le p

end ValidPrecodingMatrix

/-! ### 3. Submatrix $\mathbf{G}^{(p)}$, Symbol Count $g^{(p)}$, and Puzzle Score $\mathsf{S}$ -/

section SubmatrixAndScore

variable {K : ℕ}

/-- **Section III, Eq. (12) (`\label{eqn:sub_G}`, line 267)**: The submatrix $\mathbf{G}^{(p)}$
of $\mathbf{G}$ obtained by removing the $p$-th row and all columns $q$ for which
$\mathbf{N}[p, q] \neq 1$ (i.e. $\mathbf{N}[p, q] = 0$ when $\mathbf{N}$ is a
$\{0, 1\}$-matrix). -/
def submatrixG (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    Matrix {p' : Fin K // p' ≠ p} {q : Fin K // N p q = 1} ℕ :=
  Matrix.of fun p' q ↦ G p'.1 q.1

/-- Definitional unfolding of `submatrixG`. -/
lemma submatrixG_def (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    submatrixG N G p = Matrix.of fun p' q ↦ G p'.1 q.1 := rfl

/-- Entry evaluation of `submatrixG N G p`. -/
@[simp, grind =]
theorem submatrixG_apply (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K)
    (p' : {p' : Fin K // p' ≠ p}) (q : {q : Fin K // N p q = 1}) :
    submatrixG N G p p' q = G p'.1 q.1 := rfl

/-- The finset of distinct positive integers appearing in the submatrix $\mathbf{G}^{(p)}$. -/
def submatrixSymbols (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) : Finset ℕ :=
  (((Finset.univ.erase p) ×ˢ (Finset.univ.filter fun q : Fin K ↦ N p q = 1)).image
    fun pq : Fin K × Fin K ↦ G pq.1 pq.2).filter fun g ↦ 0 < g

/-- Definitional unfolding of `submatrixSymbols`. -/
lemma submatrixSymbols_def (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    submatrixSymbols N G p =
      (((Finset.univ.erase p) ×ˢ (Finset.univ.filter fun q : Fin K ↦ N p q = 1)).image
        fun pq : Fin K × Fin K ↦ G pq.1 pq.2).filter fun g ↦ 0 < g := rfl

/-- Membership characterization for `submatrixSymbols N G p`. -/
@[simp, grind =]
theorem mem_submatrixSymbols_iff {N G : Matrix (Fin K) (Fin K) ℕ} {p : Fin K} {g : ℕ} :
    g ∈ submatrixSymbols N G p ↔
      0 < g ∧ ∃ p' : Fin K, p' ≠ p ∧ ∃ q : Fin K, N p q = 1 ∧ G p' q = g := by
  simp only [submatrixSymbols_def, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_erase, Finset.mem_univ, and_true, Prod.exists]
  tauto

/-- Bridge between `submatrixSymbols N G p` and the entries of `submatrixG N G p`. -/
theorem mem_submatrixSymbols_iff_submatrixG {N G : Matrix (Fin K) (Fin K) ℕ}
    {p : Fin K} {g : ℕ} :
    g ∈ submatrixSymbols N G p ↔
      0 < g ∧ ∃ (p' : {p' : Fin K // p' ≠ p}) (q : {q : Fin K // N p q = 1}),
        submatrixG N G p p' q = g := by
  rw [mem_submatrixSymbols_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨p', hp', q, hq, hG⟩
    exact ⟨⟨p', hp'⟩, ⟨q, hq⟩, hG⟩
  · rintro ⟨⟨p', hp'⟩, ⟨q, hq⟩, hG⟩
    exact ⟨p', hp', q, hq, hG⟩

/-- The quantity $g^{(p)}$ from Section I and Section III: the number of distinct non-zero
integers in the submatrix $\mathbf{G}^{(p)}$. -/
def gCount (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) : ℕ :=
  (submatrixSymbols N G p).card

/-- Definitional unfolding of `gCount`. -/
lemma gCount_def (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    gCount N G p = (submatrixSymbols N G p).card := rfl

/-- For the zero matrix, `submatrixSymbols N 0 p = ∅`. -/
@[simp]
theorem submatrixSymbols_zero (N : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    submatrixSymbols N 0 p = ∅ := by
  ext g
  simp only [mem_submatrixSymbols_iff, Matrix.zero_apply, Finset.notMem_empty, iff_false, not_and,
    not_exists]
  intro hg _ _ _ _ h0
  omega

/-- For the zero matrix, `gCount N 0 p = 0`. -/
@[simp]
theorem gCount_zero (N : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    gCount N 0 p = 0 := by
  simp [gCount_def]

/-- Every `gCount N G p` is at most $K^2$. -/
theorem gCount_le_mul_card (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    gCount N G p ≤ K * K := by
  rw [gCount_def, submatrixSymbols_def]
  refine (Finset.card_filter_le _ _).trans ?_
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product]
  exact Nat.mul_le_mul ((Finset.card_erase_le).trans (by simp))
    ((Finset.card_filter_le _ _).trans (by simp))

/-- The row load $\|\mathbf{G}[p, :]\|_0 + g^{(p)}$ at receiver $p$. -/
def rowLoad (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) : ℕ :=
  rowL0Norm G p + gCount N G p

/-- Definitional unfolding of `rowLoad`. -/
lemma rowLoad_def (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    rowLoad N G p = rowL0Norm G p + gCount N G p := rfl

/-- The worst-case receiver load $\max_{p \in [\mathsf{K}]} \{\|\mathbf{G}[p, :]\|_0 + g^{(p)}\}$
appearing in the denominator of Equation (2) (`\label{eq:score}`). -/
def maxRowLoad (N G : Matrix (Fin K) (Fin K) ℕ) : ℕ :=
  (Finset.univ : Finset (Fin K)).sup fun p ↦ rowLoad N G p

/-- Definitional unfolding of `maxRowLoad`. -/
lemma maxRowLoad_def (N G : Matrix (Fin K) (Fin K) ℕ) :
    maxRowLoad N G = (Finset.univ : Finset (Fin K)).sup fun p ↦ rowLoad N G p := rfl

/-- Every receiver's `rowLoad N G p` is bounded above by `maxRowLoad N G`. -/
theorem rowLoad_le_maxRowLoad (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    rowLoad N G p ≤ maxRowLoad N G :=
  Finset.le_sup (f := fun p ↦ rowLoad N G p) (Finset.mem_univ p)

/-- If every receiver `p` has the same constant load `rowLoad N G p = c` (and `0 < K`), then
`maxRowLoad N G = c`. -/
theorem maxRowLoad_eq_of_forall_eq {N G : Matrix (Fin K) (Fin K) ℕ} {c : ℕ} (hK : 0 < K)
    (h : ∀ p : Fin K, rowLoad N G p = c) : maxRowLoad N G = c := by
  have _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  rw [maxRowLoad_def]
  exact le_antisymm (Finset.sup_le fun p _ ↦ (h p).le)
    ((h (Classical.arbitrary (Fin K))).symm.le.trans
      (Finset.le_sup (f := fun p ↦ rowLoad N G p) (Finset.mem_univ _)))

/-- When `0 < matrixL0Norm G`, `0 < maxRowLoad N G`. -/
theorem maxRowLoad_pos_of_matrixL0Norm_pos {N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : 0 < matrixL0Norm G) : 0 < maxRowLoad N G := by
  rw [matrixL0Norm_def, Finset.card_pos] at hG
  obtain ⟨⟨p, q⟩, hpq⟩ := hG
  rw [Finset.mem_filter] at hpq
  have hrow : 0 < rowL0Norm G p := by
    rw [rowL0Norm_def, Finset.card_pos]
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq.2⟩⟩
  have hload : 0 < rowLoad N G p := by
    rw [rowLoad_def]
    omega
  exact hload.trans_le (rowLoad_le_maxRowLoad N G p)

/-- **Equation (2) (`\label{eq:score}`)**: The score $\mathsf{S}$ of a precoding index matrix
$\mathbf{G}$ under connectivity matrix $\mathbf{N}$:
$$\mathsf{S}(\mathbf{N}, \mathbf{G}) =
  \frac{\|\mathbf{G}\|_0}{\max_{p \in [\mathsf{K}]} \{\|\mathbf{G}[p, :]\|_0 + g^{(p)}\}}.$$ -/
noncomputable def puzzleScore (N G : Matrix (Fin K) (Fin K) ℕ) : ℝ :=
  (matrixL0Norm G : ℝ) / (maxRowLoad N G : ℝ)

/-- Definitional unfolding of `puzzleScore`. -/
lemma puzzleScore_def (N G : Matrix (Fin K) (Fin K) ℕ) :
    puzzleScore N G = (matrixL0Norm G : ℝ) / (maxRowLoad N G : ℝ) := rfl

/-- The puzzle score of the zero matrix is `0`. -/
@[simp]
theorem puzzleScore_zero (N : Matrix (Fin K) (Fin K) ℕ) :
    puzzleScore N (0 : Matrix (Fin K) (Fin K) ℕ) = 0 := by
  simp [puzzleScore_def]

/-- The puzzle score is always nonnegative. -/
theorem puzzleScore_nonneg (N G : Matrix (Fin K) (Fin K) ℕ) :
    0 ≤ puzzleScore N G :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every puzzle score is bounded above by $(K * K : ℝ)$. -/
theorem puzzleScore_le_mul_card (N G : Matrix (Fin K) (Fin K) ℕ) :
    puzzleScore N G ≤ (K * K : ℝ) := by
  rw [puzzleScore_def]
  rcases Nat.eq_zero_or_pos (maxRowLoad N G) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    positivity
  · have h1 : (1 : ℝ) ≤ (maxRowLoad N G : ℝ) := by exact_mod_cast hpos
    calc
      (matrixL0Norm G : ℝ) / (maxRowLoad N G : ℝ)
        ≤ (matrixL0Norm G : ℝ) / 1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one h1
      _ = (matrixL0Norm G : ℝ) := div_one _
      _ ≤ (K * K : ℝ) := by
          have hle := matrixL0Norm_le_mul_card G
          simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ).mpr hle)

/-- **Section III (`\label{eqn:dof_lower_bound}`, lines 281–284)**: The puzzle maximum score
$$\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}}(\mathbf{M}, \mathbf{N}) \triangleq
  \sup_{\mathbf{G} \in \mathcal{G}_{\mathbf{M}}}
    \frac{\|\mathbf{G}\|_0}{\max_{p \in [\mathsf{K}]} \{\|\mathbf{G}[p, :]\|_0 + g^{(p)}\}}.$$ -/
noncomputable def sumDoFLb (M N : Matrix (Fin K) (Fin K) ℕ) : ℝ :=
  sSup (puzzleScore N '' validPrecodingMatrices M)

/-- Definitional unfolding of `sumDoFLb`. -/
lemma sumDoFLb_def (M N : Matrix (Fin K) (Fin K) ℕ) :
    sumDoFLb M N = sSup (puzzleScore N '' validPrecodingMatrices M) := rfl

/-- The set of puzzle scores over $\mathcal{G}_{\mathbf{M}}$ is bounded above. -/
theorem bddAbove_puzzleScore_validPrecodingMatrices (M N : Matrix (Fin K) (Fin K) ℕ) :
    BddAbove (puzzleScore N '' validPrecodingMatrices M) :=
  ⟨(K * K : ℝ), by rintro _ ⟨G, -, rfl⟩; exact puzzleScore_le_mul_card N G⟩

/-- Every valid precoding index matrix $\mathbf{G} \in \mathcal{G}_{\mathbf{M}}$ satisfies
`puzzleScore N G ≤ sumDoFLb M N`. -/
theorem puzzleScore_le_sumDoFLb {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hG : IsValidPrecodingMatrix M G) : puzzleScore N G ≤ sumDoFLb M N := by
  rw [sumDoFLb_def]
  exact le_csSup (bddAbove_puzzleScore_validPrecodingMatrices M N) ⟨G, hG, rfl⟩

/-- `sumDoFLb M N` is always nonnegative. -/
theorem sumDoFLb_nonneg (M N : Matrix (Fin K) (Fin K) ℕ) : 0 ≤ sumDoFLb M N := by
  have h0 := puzzleScore_le_sumDoFLb (N := N) (isValidPrecodingMatrix_zero M)
  rwa [puzzleScore_zero] at h0

/-- Upper-bound characterization of `sumDoFLb M N`. -/
theorem sumDoFLb_le_iff {M N : Matrix (Fin K) (Fin K) ℕ} {B : ℝ} :
    sumDoFLb M N ≤ B ↔ ∀ G : Matrix (Fin K) (Fin K) ℕ,
      IsValidPrecodingMatrix M G → puzzleScore N G ≤ B := by
  rw [sumDoFLb_def, csSup_le_iff (bddAbove_puzzleScore_validPrecodingMatrices M N)
    ((validPrecodingMatrices_nonempty M).image _), Set.forall_mem_image]
  rfl

end SubmatrixAndScore

/-! ### 4. Introductory Examples 1 and 2 (`\label{eqn:intro_example}`, `\label{eqn:example_mm}`) -/

section IntroExamples

/-- **Equation (1) (`\label{eqn:intro_example}`)**: Message flow matrix $\mathbf{M} = I_3$ of the
standard $3$-user interference channel. -/
def example1M : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun p q ↦ if p = q then 1 else 0

/-- **Equation (1) (`\label{eqn:intro_example}`)**: All-ones connectivity matrix $\mathbf{N} = J_3$
of the standard $3$-user interference channel. -/
def example1N : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun _ _ ↦ 1

/-- **Example 1, first filling (`\label{eqn:intro_example_pre}`)**:
$\mathbf{G}_1 = \mathrm{diag}(1, 1, 1)$. -/
def example1G1 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun p q ↦ if p = q then 1 else 0

/-- **Example 1, second filling (`\label{eqn:intro_example_pre}`)**:
$\mathbf{G}_2 = \mathrm{diag}(1, 2, 3)$. -/
def example1G2 : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun p q ↦ if p = q then p.1 + 1 else 0

/-- **Example 1 (`\label{eqn:intro_example_pre}`, lines 156–170)**: For the $3$-user interference
channel $(\mathbf{M}, \mathbf{N})$ of Equation (1), both $\mathbf{G}_1 = \mathrm{diag}(1, 1, 1)$
and $\mathbf{G}_2 = \mathrm{diag}(1, 2, 3)$ are valid precoding index matrices with
$\|\mathbf{G}_1\|_0 = \|\mathbf{G}_2\|_0 = 3$ and $\|\mathbf{G}_i[p, :]\|_0 = 1$, while
$g^{(p)}(\mathbf{G}_1) = 1$ and $g^{(p)}(\mathbf{G}_2) = 2$ for all $p \in [3]$, yielding scores
$\mathsf{S}(\mathbf{G}_1) = 3/2$ and $\mathsf{S}(\mathbf{G}_2) = 1$. -/
theorem example1_scores :
    IsValidPrecodingMatrix example1M example1G1 ∧
      IsValidPrecodingMatrix example1M example1G2 ∧
      matrixL0Norm example1G1 = 3 ∧
      matrixL0Norm example1G2 = 3 ∧
      (∀ p : Fin 3, rowL0Norm example1G1 p = 1 ∧ gCount example1N example1G1 p = 1) ∧
      (∀ p : Fin 3, rowL0Norm example1G2 p = 1 ∧ gCount example1N example1G2 p = 2) ∧
      puzzleScore example1N example1G1 = 3 / 2 ∧
      puzzleScore example1N example1G2 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have hnum : matrixL0Norm example1G1 = 3 := by decide
    have hden : maxRowLoad example1N example1G1 = 2 := by decide
    rw [puzzleScore_def, hnum, hden]
    norm_num
  · have hnum : matrixL0Norm example1G2 = 3 := by decide
    have hden : maxRowLoad example1N example1G2 = 3 := by decide
    rw [puzzleScore_def, hnum, hden]
    norm_num

/-- **Equation (4) (`\label{eqn:example_mm}`)**: The $4 \times 4$ off-diagonal matrix
$\mathbf{M} = \mathbf{N} = J_4 - I_4$ of Example 2. -/
def example2M : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun p q ↦ if p = q then 0 else 1

/-- **Example 2, first filling (Equation (5), left)**: the $4 \times 4$ matrix with one suppressed
entry $\mathbf{G}_1[4, 1] = 0$ and entries from $\{1, 2, 3\}$. -/
def example2G1 : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![
    ![0, 1, 1, 1],
    ![2, 0, 2, 2],
    ![3, 3, 0, 3],
    ![0, 2, 3, 0]
  ]

/-- **Example 2, second filling (Equation (5), right)**: the $4 \times 4$ row-constant filling
with row $p$ containing $p$ off the diagonal. -/
def example2G2 : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of ![
    ![0, 1, 1, 1],
    ![2, 0, 2, 2],
    ![3, 3, 0, 3],
    ![4, 4, 4, 0]
  ]

/-- **Example 2 (`\label{eqn:example_mm}`, lines 172–201)**: For the $4$-user partially connected
X-channel $\mathbf{M} = \mathbf{N} = J_4 - I_4$, both $\mathbf{G}_1$ and $\mathbf{G}_2$ are valid
precoding index matrices; $\mathbf{G}_1$ has $\|\mathbf{G}_1\|_0 = 11$,
$\max_p (\|\mathbf{G}_1[p, :]\|_0 + g^{(p)}) = 5$, and score $\mathsf{S}(\mathbf{G}_1) = 11/5$,
strictly improving upon the full-support filling $\mathbf{G}_2$ which has
$\|\mathbf{G}_2\|_0 = 12$, $\max_p (\|\mathbf{G}_2[p, :]\|_0 + g^{(p)}) = 6$, and score
$\mathsf{S}(\mathbf{G}_2) = 2$. -/
theorem example2_scores :
    IsValidPrecodingMatrix example2M example2G1 ∧
      IsValidPrecodingMatrix example2M example2G2 ∧
      matrixL0Norm example2G1 = 11 ∧
      maxRowLoad example2M example2G1 = 5 ∧
      matrixL0Norm example2G2 = 12 ∧
      maxRowLoad example2M example2G2 = 6 ∧
      puzzleScore example2M example2G1 = 11 / 5 ∧
      puzzleScore example2M example2G2 = 2 ∧
      puzzleScore example2M example2G2 < puzzleScore example2M example2G1 := by
  have h1num : matrixL0Norm example2G1 = 11 := by decide
  have h1den : maxRowLoad example2M example2G1 = 5 := by decide
  have h2num : matrixL0Norm example2G2 = 12 := by decide
  have h2den : maxRowLoad example2M example2G2 = 6 := by decide
  have hsc1 : puzzleScore example2M example2G1 = 11 / 5 := by
    rw [puzzleScore_def, h1num, h1den]; norm_num
  have hsc2 : puzzleScore example2M example2G2 = 2 := by
    rw [puzzleScore_def, h2num, h2den]; norm_num
  refine ⟨by decide, by decide, h1num, h1den, h2num, h2den, hsc1, hsc2, ?_⟩
  rw [hsc1, hsc2]
  norm_num

end IntroExamples

end Papers.arxiv_2402_02189
