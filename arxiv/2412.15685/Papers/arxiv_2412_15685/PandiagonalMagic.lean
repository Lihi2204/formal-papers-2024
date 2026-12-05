module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "Shiftable
   Heffter spaces", arXiv:2412.15685, https://arxiv.org/abs/2412.15685v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15685.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonals, Pandiagonal Magic Squares, and Margossian Squares

Array diagonals, resolvable $(n^2, n; 4)$ and $(n^2, n; 3)$ spaces from array rows, columns, and
diagonals, normal/pandiagonal/Margossian magic squares, and the explicit doubly-even Margossian
construction from Section 3 of Marco Buratti and Anita Pasotti, *Shiftable Heffter Spaces*
(`arXiv:2412.15685v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_15685.rightDiagCol`, `Papers.arxiv_2412_15685.leftDiagCol`: column
  indices of the $j$-th right and left diagonals of an $n \times n$ array.
- `Papers.arxiv_2412_15685.matrixEntries`, `Papers.arxiv_2412_15685.rowClass`,
  `Papers.arxiv_2412_15685.colClass`, `Papers.arxiv_2412_15685.rightDiagClass`,
  `Papers.arxiv_2412_15685.leftDiagClass`, `Papers.arxiv_2412_15685.goodDiagClass`: entry set
  and parallel classes of rows, columns, right diagonals, left diagonals, and good diagonals.
- `Papers.arxiv_2412_15685.isResolvableSpace_odd_diagonals`,
  `Papers.arxiv_2412_15685.isResolvableSpace_rightDiags`,
  `Papers.arxiv_2412_15685.isResolvableSpace_leftDiags`,
  `Papers.arxiv_2412_15685.isResolvableSpace_even_goodDiags`,
  `Papers.arxiv_2412_15685.isResolvableSpace_even_diagonals`,
  `Papers.arxiv_2412_15685.not_isResolvableSpace_even_four_diagonals`: resolvable spaces from
  array rows, columns, and diagonals, plus the even-order obstruction to degree $4$.
- `Papers.arxiv_2412_15685.IsMagicSquare`, `Papers.arxiv_2412_15685.IsNormalMagicSquare`,
  `Papers.arxiv_2412_15685.IsPandiagonalMagicSquare`,
  `Papers.arxiv_2412_15685.IsMargossianMagicSquare`: magic, normal, pandiagonal, and Margossian
  magic squares, with magic constant $\frac{n(n^2 + 1)}{2}$.
- `Papers.arxiv_2412_15685.margossianSquare`,
  `Papers.arxiv_2412_15685.isMargossianMagicSquare_margossianSquare`,
  `Papers.arxiv_2412_15685.exists_isMargossianMagicSquare`: explicit Margossian magic square of
  every positive doubly-even order $4 \mid n$.

## Source correspondence

- `main.tex` (`arXiv:2412.15685v1`):
  - Lines 465–475: right, left, and good diagonals of an $n \times n$ array.
  - Lines 476–485 (Proposition 3.1 and subsequent remark): resolvable $(n^2, n; 4)$ and
    $(n^2, n; 3)$ spaces from rows, columns, and diagonals, and non-resolvability of
    $\{R, C, D^r, D^\ell\}$ for even $n$.
  - Lines 488–500: conjugate entries, magic, normal, pandiagonal, and Margossian magic squares.
  - Lines 502–518 (Lemma 3.2): explicit Graeco-Latin and permutation construction of Margossian
    magic squares of every doubly-even order.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_15685

open Finset BlockDesign

/-! ### Modular Arithmetic and Entry-Injectivity Helpers -/

private lemma mod_eq_of_lt_three_mul {x n r : ℕ} (hr : r < n)
    (h : x = r ∨ x = r + n ∨ x = r + 2 * n) : x % n = r := by
  rcases h with rfl | rfl | rfl
  · exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · rw [show r + 2 * n = r + n * 2 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma eq_of_lt_three_mul_mod {x n : ℕ} (hx : x < 3 * n) :
    x = x % n ∨ x = x % n + n ∨ x = x % n + 2 * n := by
  have hdiv := Nat.div_add_mod x n
  have hq : x / n < 3 := by
    by_contra hge
    have := Nat.mul_le_mul_left n (show 3 ≤ x / n by omega)
    omega
  match x / n, hdiv, hq with
  | 0, hdiv, _ => rw [mul_zero, zero_add] at hdiv; exact Or.inl hdiv.symm
  | 1, hdiv, _ => exact Or.inr (Or.inl (by linarith))
  | 2, hdiv, _ => exact Or.inr (Or.inr (by linarith))
  | _ + 3, _, hq => omega

private lemma eq_of_lt_four_mul_mod {x n : ℕ} (hx : x < 4 * n) :
    x = x % n ∨ x = x % n + n ∨ x = x % n + 2 * n ∨ x = x % n + 3 * n := by
  have hdiv := Nat.div_add_mod x n
  have hq : x / n < 4 := by
    by_contra hge
    have := Nat.mul_le_mul_left n (show 4 ≤ x / n by omega)
    omega
  match x / n, hdiv, hq with
  | 0, hdiv, _ => rw [mul_zero, zero_add] at hdiv; exact Or.inl hdiv.symm
  | 1, hdiv, _ => exact Or.inr (Or.inl (by linarith))
  | 2, hdiv, _ => exact Or.inr (Or.inr (Or.inl (by linarith)))
  | 3, hdiv, _ => exact Or.inr (Or.inr (Or.inr (by linarith)))
  | _ + 4, _, hq => omega

private lemma add_mul_mod_congr {a k y z n : ℕ} (h : y % n = z % n) :
    (a + k * y) % n = (a + k * z) % n := by
  rw [Nat.add_mod a, Nat.mul_mod k y, h, ← Nat.mul_mod k z, ← Nat.add_mod a]

private lemma inj_iff_of_uncurry {α : Type*} {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) {i₁ j₁ i₂ j₂ : Fin n}
    (h : A i₁ j₁ = A i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hp : (i₁, j₁) = (i₂, j₂) := hinj h
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-! ### Array Diagonals, Entry Sets, and Parallel Classes -/

/-- Column index `(i + j) mod n` at row `i` of the `j`-th right diagonal of an `n × n` array
(corresponding to 1-indexed `(i₁, i₁ + j)` modulo `n`). -/
def rightDiagCol {n : ℕ} (j i : Fin n) : Fin n := ⟨(i.1 + j.1) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional equation for `rightDiagCol`. -/
lemma rightDiagCol_def {n : ℕ} :
    rightDiagCol (n := n) = fun j i ↦ ⟨(i.1 + j.1) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =]
lemma val_rightDiagCol {n : ℕ} (j i : Fin n) : (rightDiagCol j i).1 = (i.1 + j.1) % n := by rfl

/-- The `0`-th right diagonal is the main diagonal `i ↦ i`. -/
@[simp]
lemma rightDiagCol_mk_zero {n : ℕ} (hn : 0 < n) (i : Fin n) : rightDiagCol ⟨0, hn⟩ i = i := by
  ext; simp [Nat.mod_eq_of_lt i.isLt]

/-- Unique right-diagonal index passing through cell `(i, c)`. -/
def rightDiagIdx {n : ℕ} (i c : Fin n) : Fin n := ⟨(c.1 + n - i.1) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional equation for `rightDiagIdx`. -/
lemma rightDiagIdx_def {n : ℕ} :
    rightDiagIdx (n := n) = fun i c ↦ ⟨(c.1 + n - i.1) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =]
lemma val_rightDiagIdx {n : ℕ} (i c : Fin n) :
    (rightDiagIdx i c).1 = (c.1 + n - i.1) % n := by rfl

/-- Cell `(i, c)` lies on the `j`-th right diagonal if and only if `j = rightDiagIdx i c`. -/
lemma rightDiagCol_eq_iff {n : ℕ} {j i c : Fin n} :
    rightDiagCol j i = c ↔ j = rightDiagIdx i c := by
  simp only [Fin.ext_iff, val_rightDiagCol, val_rightDiagIdx]
  have hi := i.isLt; have hj := j.isLt; have hc := c.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_of_lt_three_mul_mod (n := n) (x := i.1 + j.1) (by omega) with h1 | h1 | h1
    · exact (mod_eq_of_lt_three_mul hj (Or.inr (Or.inl (by omega)))).symm
    · exact (mod_eq_of_lt_three_mul hj (Or.inl (by omega))).symm
    · omega
  · rcases eq_of_lt_three_mul_mod (n := n) (x := c.1 + n - i.1) (by omega) with h1 | h1 | h1
    · exact mod_eq_of_lt_three_mul hc (Or.inr (Or.inl (by omega)))
    · exact mod_eq_of_lt_three_mul hc (Or.inl (by omega))
    · omega

/-- For each `j`, `rightDiagCol j` is a bijection on `Fin n`. -/
lemma bijective_rightDiagCol {n : ℕ} (j : Fin n) : Function.Bijective (rightDiagCol j) := by
  have hcomm : ∀ i : Fin n, rightDiagCol j i = rightDiagCol i j := fun i ↦ by
    ext; simp [Nat.add_comm]
  refine ⟨fun i₁ i₂ h ↦ ?_, fun c ↦ ⟨rightDiagIdx j c, by rw [hcomm, rightDiagCol_eq_iff]⟩⟩
  have h₁ : i₁ = rightDiagIdx j (rightDiagCol j i₁) := rightDiagCol_eq_iff.mp (hcomm i₁).symm
  have h₂ : i₂ = rightDiagIdx j (rightDiagCol j i₂) := rightDiagCol_eq_iff.mp (hcomm i₂).symm
  rw [h₁, h₂, h]

/-- Column index `(j + 2n - 2 - i) mod n` at row `i` of the `j`-th left diagonal of an `n × n`
array (corresponding to 1-indexed `(i₁, j - i₁)` modulo `n`). -/
def leftDiagCol {n : ℕ} (j i : Fin n) : Fin n :=
  ⟨(j.1 + 2 * n - 2 - i.1) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional equation for `leftDiagCol`. -/
lemma leftDiagCol_def {n : ℕ} :
    leftDiagCol (n := n) = fun j i ↦ ⟨(j.1 + 2 * n - 2 - i.1) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =]
lemma val_leftDiagCol {n : ℕ} (j i : Fin n) :
    (leftDiagCol j i).1 = (j.1 + 2 * n - 2 - i.1) % n := by rfl

/-- The `1`-st left diagonal (for `2 ≤ n`) is the secondary diagonal `i ↦ n - 1 - i`. -/
@[simp]
lemma leftDiagCol_mk_one {n : ℕ} (hn : 1 < n) (i : Fin n) :
    leftDiagCol ⟨1, hn⟩ i = ⟨n - 1 - i.1, by omega⟩ := by
  ext; simp only [val_leftDiagCol]; have := i.isLt
  exact mod_eq_of_lt_three_mul (by omega) (Or.inr (Or.inl (by omega)))

/-- Unique left-diagonal index passing through cell `(i, c)`. -/
def leftDiagIdx {n : ℕ} (i c : Fin n) : Fin n := ⟨(i.1 + c.1 + 2) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional equation for `leftDiagIdx`. -/
lemma leftDiagIdx_def {n : ℕ} :
    leftDiagIdx (n := n) = fun i c ↦ ⟨(i.1 + c.1 + 2) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =]
lemma val_leftDiagIdx {n : ℕ} (i c : Fin n) :
    (leftDiagIdx i c).1 = (i.1 + c.1 + 2) % n := by rfl

/-- Cell `(i, c)` lies on the `j`-th left diagonal if and only if `j = leftDiagIdx i c`. -/
lemma leftDiagCol_eq_iff {n : ℕ} {j i c : Fin n} :
    leftDiagCol j i = c ↔ j = leftDiagIdx i c := by
  simp only [Fin.ext_iff, val_leftDiagCol, val_leftDiagIdx]
  have hi := i.isLt; have hj := j.isLt; have hc := c.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_of_lt_three_mul_mod (n := n) (x := j.1 + 2 * n - 2 - i.1) (by omega) with
        h1 | h1 | h1
    · exact (mod_eq_of_lt_three_mul hj (Or.inr (Or.inr (by omega)))).symm
    · exact (mod_eq_of_lt_three_mul hj (Or.inr (Or.inl (by omega)))).symm
    · exact (mod_eq_of_lt_three_mul hj (Or.inl (by omega))).symm
  · rcases eq_of_lt_three_mul_mod (n := n) (x := i.1 + c.1 + 2) (by omega) with h1 | h1 | h1
    · exact mod_eq_of_lt_three_mul hc (Or.inr (Or.inr (by omega)))
    · exact mod_eq_of_lt_three_mul hc (Or.inr (Or.inl (by omega)))
    · exact mod_eq_of_lt_three_mul hc (Or.inl (by omega))

/-- For each `j`, `leftDiagCol j` is an involution on `Fin n`. -/
@[simp]
lemma leftDiagCol_leftDiagCol {n : ℕ} (j i : Fin n) : leftDiagCol j (leftDiagCol j i) = i := by
  rw [leftDiagCol_eq_iff]
  refine ((leftDiagCol_eq_iff (j := j) (i := i) (c := leftDiagCol j i)).mp rfl).trans ?_
  ext; simp [Nat.add_comm i.1]

/-- For each `j`, `leftDiagCol j` is a bijection on `Fin n`. -/
lemma bijective_leftDiagCol {n : ℕ} (j : Fin n) : Function.Bijective (leftDiagCol j) :=
  (show Function.Involutive (leftDiagCol j) from leftDiagCol_leftDiagCol j).bijective

/-- Finset of all entries of an `n × n` matrix `A`. -/
def matrixEntries {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) : Finset α :=
  (Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ A p.1 p.2)

/-- Definitional equation for `matrixEntries`. -/
lemma matrixEntries_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    matrixEntries A = (Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ A p.1 p.2) := by rfl

@[simp, grind =]
lemma mem_matrixEntries {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {x : α} : x ∈ matrixEntries A ↔ ∃ i j : Fin n, A i j = x := by
  rw [matrixEntries_def, mem_image]; simp [Prod.exists]

/-- Finset of entries in row `i` of `A`. -/
def rowSet {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) (i : Fin n) :
    Finset α := Finset.univ.image (fun j ↦ A i j)

/-- Definitional equation for `rowSet`. -/
lemma rowSet_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    rowSet A = fun i ↦ Finset.univ.image (fun j ↦ A i j) := by rfl

/-- Applied equation for `rowSet`. -/
lemma rowSet_apply {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α)
    (i : Fin n) : rowSet A i = Finset.univ.image (fun j ↦ A i j) := by rfl

@[simp, grind =]
lemma mem_rowSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {i : Fin n} {x : α} : x ∈ rowSet A i ↔ ∃ j : Fin n, A i j = x := by
  rw [rowSet_apply, mem_image]; simp

/-- Finset of entries in column `j` of `A`. -/
def colSet {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) (j : Fin n) :
    Finset α := Finset.univ.image (fun i ↦ A i j)

/-- Definitional equation for `colSet`. -/
lemma colSet_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    colSet A = fun j ↦ Finset.univ.image (fun i ↦ A i j) := by rfl

/-- Applied equation for `colSet`. -/
lemma colSet_apply {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α)
    (j : Fin n) : colSet A j = Finset.univ.image (fun i ↦ A i j) := by rfl

@[simp, grind =]
lemma mem_colSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {j : Fin n} {x : α} : x ∈ colSet A j ↔ ∃ i : Fin n, A i j = x := by
  rw [colSet_apply, mem_image]; simp

/-- Finset of entries in the `j`-th right diagonal of `A`. -/
def rightDiagSet {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) (j : Fin n) :
    Finset α := Finset.univ.image (fun i ↦ A i (rightDiagCol j i))

/-- Definitional equation for `rightDiagSet`. -/
lemma rightDiagSet_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    rightDiagSet A = fun j ↦ Finset.univ.image (fun i ↦ A i (rightDiagCol j i)) := by rfl

/-- Applied equation for `rightDiagSet`. -/
lemma rightDiagSet_apply {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α)
    (j : Fin n) : rightDiagSet A j = Finset.univ.image (fun i ↦ A i (rightDiagCol j i)) := by rfl

@[simp, grind =]
lemma mem_rightDiagSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {j : Fin n} {x : α} : x ∈ rightDiagSet A j ↔ ∃ i : Fin n, A i (rightDiagCol j i) = x := by
  rw [rightDiagSet_apply, mem_image]; simp

/-- Finset of entries in the `j`-th left diagonal of `A`. -/
def leftDiagSet {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) (j : Fin n) :
    Finset α := Finset.univ.image (fun i ↦ A i (leftDiagCol j i))

/-- Definitional equation for `leftDiagSet`. -/
lemma leftDiagSet_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    leftDiagSet A = fun j ↦ Finset.univ.image (fun i ↦ A i (leftDiagCol j i)) := by rfl

/-- Applied equation for `leftDiagSet`. -/
lemma leftDiagSet_apply {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α)
    (j : Fin n) : leftDiagSet A j = Finset.univ.image (fun i ↦ A i (leftDiagCol j i)) := by rfl

@[simp, grind =]
lemma mem_leftDiagSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {j : Fin n} {x : α} : x ∈ leftDiagSet A j ↔ ∃ i : Fin n, A i (leftDiagCol j i) = x := by
  rw [leftDiagSet_apply, mem_image]; simp

/-- Parallel class `R` of all row sets of `A`. -/
def rowClass {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    Finset (Finset α) := Finset.univ.image (rowSet A)

/-- Definitional equation for `rowClass`. -/
lemma rowClass_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    rowClass A = Finset.univ.image (rowSet A) := by rfl

@[simp, grind =]
lemma mem_rowClass {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {B : Finset α} : B ∈ rowClass A ↔ ∃ i : Fin n, rowSet A i = B := by
  rw [rowClass_def, mem_image]; simp

/-- Parallel class `C` of all column sets of `A`. -/
def colClass {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    Finset (Finset α) := Finset.univ.image (colSet A)

/-- Definitional equation for `colClass`. -/
lemma colClass_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    colClass A = Finset.univ.image (colSet A) := by rfl

@[simp, grind =]
lemma mem_colClass {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {B : Finset α} : B ∈ colClass A ↔ ∃ j : Fin n, colSet A j = B := by
  rw [colClass_def, mem_image]; simp

/-- Parallel class `D^r` of all right-diagonal sets of `A`. -/
def rightDiagClass {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    Finset (Finset α) := Finset.univ.image (rightDiagSet A)

/-- Definitional equation for `rightDiagClass`. -/
lemma rightDiagClass_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    rightDiagClass A = Finset.univ.image (rightDiagSet A) := by rfl

@[simp, grind =]
lemma mem_rightDiagClass {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {B : Finset α} : B ∈ rightDiagClass A ↔ ∃ j : Fin n, rightDiagSet A j = B := by
  rw [rightDiagClass_def, mem_image]; simp

/-- Parallel class `D^ℓ` of all left-diagonal sets of `A`. -/
def leftDiagClass {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    Finset (Finset α) := Finset.univ.image (leftDiagSet A)

/-- Definitional equation for `leftDiagClass`. -/
lemma leftDiagClass_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    leftDiagClass A = Finset.univ.image (leftDiagSet A) := by rfl

@[simp, grind =]
lemma mem_leftDiagClass {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {B : Finset α} : B ∈ leftDiagClass A ↔ ∃ j : Fin n, leftDiagSet A j = B := by
  rw [leftDiagClass_def, mem_image]; simp

/-- Parallel class `G` of all good diagonals of `A` (even-indexed right diagonals together with
odd-indexed left diagonals). -/
def goodDiagClass {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    Finset (Finset α) :=
  ((Finset.univ.filter (fun j : Fin n ↦ Even j.1)).image (rightDiagSet A)) ∪
    ((Finset.univ.filter (fun j : Fin n ↦ Odd j.1)).image (leftDiagSet A))

/-- Definitional equation for `goodDiagClass`. -/
lemma goodDiagClass_def {α : Type*} [DecidableEq α] {n : ℕ} (A : Matrix (Fin n) (Fin n) α) :
    goodDiagClass A =
      ((Finset.univ.filter (fun j : Fin n ↦ Even j.1)).image (rightDiagSet A)) ∪
        ((Finset.univ.filter (fun j : Fin n ↦ Odd j.1)).image (leftDiagSet A)) := by rfl

@[simp, grind =]
lemma mem_goodDiagClass {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    {B : Finset α} :
    B ∈ goodDiagClass A ↔
      (∃ j : Fin n, Even j.1 ∧ rightDiagSet A j = B) ∨
        (∃ j : Fin n, Odd j.1 ∧ leftDiagSet A j = B) := by
  rw [goodDiagClass_def, mem_union, mem_image, mem_image]; simp

/-! ### Cardinality, Sum, and Partition Properties of Array Classes -/

/-- When `A` has pairwise distinct entries, `#(matrixEntries A) = n * n`. -/
lemma card_matrixEntries {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) : #(matrixEntries A) = n * n := by
  rw [matrixEntries_def]
  refine (card_image_of_injective _ fun p q h ↦ ?_).trans (by simp)
  exact Prod.ext (inj_iff_of_uncurry hinj h).1 (inj_iff_of_uncurry hinj h).2

/-- When `A` has pairwise distinct entries, every row set has cardinality `n`. -/
lemma card_rowSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) (i : Fin n) : #(rowSet A i) = n := by
  rw [rowSet_apply]
  exact (card_image_of_injective _ fun _ _ h ↦ (inj_iff_of_uncurry hinj h).2).trans (by simp)

/-- When `A` has pairwise distinct entries, every column set has cardinality `n`. -/
lemma card_colSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) (j : Fin n) : #(colSet A j) = n := by
  rw [colSet_apply]
  exact (card_image_of_injective _ fun _ _ h ↦ (inj_iff_of_uncurry hinj h).1).trans (by simp)

/-- When `A` has pairwise distinct entries, every right-diagonal set has cardinality `n`. -/
lemma card_rightDiagSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) (j : Fin n) : #(rightDiagSet A j) = n := by
  rw [rightDiagSet_apply]
  exact (card_image_of_injective _ fun _ _ h ↦ (inj_iff_of_uncurry hinj h).1).trans (by simp)

/-- When `A` has pairwise distinct entries, every left-diagonal set has cardinality `n`. -/
lemma card_leftDiagSet {α : Type*} [DecidableEq α] {n : ℕ} {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) (j : Fin n) : #(leftDiagSet A j) = n := by
  rw [leftDiagSet_apply]
  exact (card_image_of_injective _ fun _ _ h ↦ (inj_iff_of_uncurry hinj h).1).trans (by simp)

/-- Sum over `matrixEntries A` for an entry-injective matrix `A`. -/
lemma sum_matrixEntries {α : Type*} [DecidableEq α] [AddCommMonoid α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    ∑ x ∈ matrixEntries A, x = ∑ i : Fin n, ∑ j : Fin n, A i j := by
  rw [matrixEntries_def]
  refine (sum_image fun p _ q _ h ↦ ?_).trans (Fintype.sum_prod_type _)
  exact Prod.ext (inj_iff_of_uncurry hinj h).1 (inj_iff_of_uncurry hinj h).2

/-- Sum over `rowSet A i` for an entry-injective matrix `A`. -/
lemma sum_rowSet {α : Type*} [DecidableEq α] [AddCommMonoid α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) (i : Fin n) :
    ∑ x ∈ rowSet A i, x = ∑ j : Fin n, A i j := by
  rw [rowSet_apply]; exact sum_image fun _ _ _ _ h ↦ (inj_iff_of_uncurry hinj h).2

/-- Sum over `colSet A j` for an entry-injective matrix `A`. -/
lemma sum_colSet {α : Type*} [DecidableEq α] [AddCommMonoid α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) (j : Fin n) :
    ∑ x ∈ colSet A j, x = ∑ i : Fin n, A i j := by
  rw [colSet_apply]; exact sum_image fun _ _ _ _ h ↦ (inj_iff_of_uncurry hinj h).1

/-- Sum over `rightDiagSet A j` for an entry-injective matrix `A`. -/
lemma sum_rightDiagSet {α : Type*} [DecidableEq α] [AddCommMonoid α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) (j : Fin n) :
    ∑ x ∈ rightDiagSet A j, x = ∑ i : Fin n, A i (rightDiagCol j i) := by
  rw [rightDiagSet_apply]; exact sum_image fun _ _ _ _ h ↦ (inj_iff_of_uncurry hinj h).1

/-- Sum over `leftDiagSet A j` for an entry-injective matrix `A`. -/
lemma sum_leftDiagSet {α : Type*} [DecidableEq α] [AddCommMonoid α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) (j : Fin n) :
    ∑ x ∈ leftDiagSet A j, x = ∑ i : Fin n, A i (leftDiagCol j i) := by
  rw [leftDiagSet_apply]; exact sum_image fun _ _ _ _ h ↦ (inj_iff_of_uncurry hinj h).1

private def IsClassPartition {α : Type*} (V : Finset α) (k : ℕ) (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, #B = k) ∧ (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ B ∈ P, B ⊆ V) ∧ (∀ x ∈ V, ∃ B ∈ P, x ∈ B)

private lemma isClassPartition_rowClass {α : Type*} [DecidableEq α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsClassPartition (matrixEntries A) n (rowClass A) := by
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hBne ↦ ?_, fun B hB x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases mem_rowClass.mp hB with ⟨i, rfl⟩; exact card_rowSet hinj i
  · rcases mem_rowClass.mp hB₁ with ⟨i₁, rfl⟩; rcases mem_rowClass.mp hB₂ with ⟨i₂, rfl⟩
    rw [disjoint_left]; intro x hx₁ hx₂
    rcases mem_rowSet.mp hx₁ with ⟨j₁, rfl⟩; rcases mem_rowSet.mp hx₂ with ⟨j₂, heq⟩
    exact hBne ((inj_iff_of_uncurry hinj heq.symm).1 ▸ rfl)
  · rcases mem_rowClass.mp hB with ⟨i, rfl⟩; rcases mem_rowSet.mp hx with ⟨j, rfl⟩
    exact mem_matrixEntries.mpr ⟨i, j, rfl⟩
  · rcases mem_matrixEntries.mp hx with ⟨i, j, rfl⟩
    exact ⟨rowSet A i, mem_rowClass.mpr ⟨i, rfl⟩, mem_rowSet.mpr ⟨j, rfl⟩⟩

private lemma isClassPartition_of_colMap {α : Type*} [DecidableEq α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A))
    (colOf idxOf : Fin n → Fin n → Fin n)
    (heq_iff : ∀ j i c : Fin n, colOf j i = c ↔ j = idxOf i c) :
    IsClassPartition (matrixEntries A) n
      (Finset.univ.image (fun j ↦ Finset.univ.image (fun i ↦ A i (colOf j i)))) := by
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hBne ↦ ?_, fun B hB x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases mem_image.mp hB with ⟨j, _, rfl⟩
    exact (card_image_of_injective _ fun _ _ h ↦ (inj_iff_of_uncurry hinj h).1).trans (by simp)
  · rcases mem_image.mp hB₁ with ⟨j₁, _, rfl⟩; rcases mem_image.mp hB₂ with ⟨j₂, _, rfl⟩
    rw [disjoint_left]; intro x hx₁ hx₂
    rcases mem_image.mp hx₁ with ⟨i₁, _, rfl⟩; rcases mem_image.mp hx₂ with ⟨i₂, _, heq⟩
    obtain ⟨rfl, hc⟩ := inj_iff_of_uncurry hinj heq.symm
    have hj : j₁ = j₂ := ((heq_iff _ _ _).mp rfl).trans ((heq_iff _ _ _).mp hc.symm).symm
    exact hBne (hj ▸ rfl)
  · rcases mem_image.mp hB with ⟨j, _, rfl⟩; rcases mem_image.mp hx with ⟨i, _, rfl⟩
    exact mem_matrixEntries.mpr ⟨i, colOf j i, rfl⟩
  · rcases mem_matrixEntries.mp hx with ⟨i, c, rfl⟩
    refine ⟨_, mem_image.mpr ⟨idxOf i c, mem_univ _, rfl⟩,
      mem_image.mpr ⟨i, mem_univ _, by rw [(heq_iff _ _ _).mpr rfl]⟩⟩

private lemma isClassPartition_colClass {α : Type*} [DecidableEq α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsClassPartition (matrixEntries A) n (colClass A) :=
  isClassPartition_of_colMap hinj (fun j _ ↦ j) (fun _ c ↦ c) (fun _ _ _ ↦ Iff.rfl)

private lemma isClassPartition_rightDiagClass {α : Type*} [DecidableEq α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsClassPartition (matrixEntries A) n (rightDiagClass A) :=
  isClassPartition_of_colMap hinj rightDiagCol rightDiagIdx (fun _ _ _ ↦ rightDiagCol_eq_iff)

private lemma isClassPartition_leftDiagClass {α : Type*} [DecidableEq α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsClassPartition (matrixEntries A) n (leftDiagClass A) :=
  isClassPartition_of_colMap hinj leftDiagCol leftDiagIdx (fun _ _ _ ↦ leftDiagCol_eq_iff)

private lemma even_rightDiagIdx_iff_even_leftDiagIdx {n : ℕ} (hne : Even n) (i c : Fin n) :
    Even (rightDiagIdx i c).1 ↔ Even (leftDiagIdx i c).1 := by
  have hi := i.isLt; have hc := c.isLt
  rcases hne with ⟨m, rfl⟩
  have hr := eq_of_lt_three_mul_mod (n := m + m) (x := c.1 + (m + m) - i.1) (by omega)
  have hl := eq_of_lt_three_mul_mod (n := m + m) (x := i.1 + c.1 + 2) (by omega)
  simp only [val_rightDiagIdx, val_leftDiagIdx, Nat.even_iff]
  rcases hr with hr | hr | hr <;> rcases hl with hl | hl | hl <;> omega

private lemma isClassPartition_goodDiagClass {α : Type*} [DecidableEq α] {n : ℕ} (hne : Even n)
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsClassPartition (matrixEntries A) n (goodDiagClass A) := by
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hBne ↦ ?_, fun B hB x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases mem_goodDiagClass.mp hB with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact card_rightDiagSet hinj j
    · exact card_leftDiagSet hinj j
  · rw [disjoint_left]; intro x hx₁ hx₂
    rcases mem_goodDiagClass.mp hB₁ with ⟨j₁, hj₁, rfl⟩ | ⟨j₁, hj₁, rfl⟩ <;>
      rcases mem_goodDiagClass.mp hB₂ with ⟨j₂, hj₂, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · exact disjoint_left.mp ((isClassPartition_rightDiagClass hinj).2.1 _
        (mem_rightDiagClass.mpr ⟨j₁, rfl⟩) _ (mem_rightDiagClass.mpr ⟨j₂, rfl⟩) hBne) hx₁ hx₂
    · rcases mem_rightDiagSet.mp hx₁ with ⟨i₁, rfl⟩
      rcases mem_leftDiagSet.mp hx₂ with ⟨i₂, heq⟩
      obtain ⟨rfl, hc⟩ := inj_iff_of_uncurry hinj heq.symm
      have hr : j₁ = rightDiagIdx i₁ (rightDiagCol j₁ i₁) := rightDiagCol_eq_iff.mp rfl
      have hl : j₂ = leftDiagIdx i₁ (rightDiagCol j₁ i₁) := leftDiagCol_eq_iff.mp hc.symm
      exact (Nat.not_even_iff_odd.mpr hj₂)
        (by rw [hl, ← even_rightDiagIdx_iff_even_leftDiagIdx hne, ← hr]; exact hj₁)
    · rcases mem_leftDiagSet.mp hx₁ with ⟨i₁, rfl⟩
      rcases mem_rightDiagSet.mp hx₂ with ⟨i₂, heq⟩
      obtain ⟨rfl, hc⟩ := inj_iff_of_uncurry hinj heq.symm
      have hl : j₁ = leftDiagIdx i₁ (leftDiagCol j₁ i₁) := leftDiagCol_eq_iff.mp rfl
      have hr : j₂ = rightDiagIdx i₁ (leftDiagCol j₁ i₁) := rightDiagCol_eq_iff.mp hc.symm
      exact (Nat.not_even_iff_odd.mpr hj₁)
        (by rw [hl, ← even_rightDiagIdx_iff_even_leftDiagIdx hne, ← hr]; exact hj₂)
    · exact disjoint_left.mp ((isClassPartition_leftDiagClass hinj).2.1 _
        (mem_leftDiagClass.mpr ⟨j₁, rfl⟩) _ (mem_leftDiagClass.mpr ⟨j₂, rfl⟩) hBne) hx₁ hx₂
  · rcases mem_goodDiagClass.mp hB with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
    · exact (isClassPartition_rightDiagClass hinj).2.2.1 _ (mem_rightDiagClass.mpr ⟨j, rfl⟩) hx
    · exact (isClassPartition_leftDiagClass hinj).2.2.1 _ (mem_leftDiagClass.mpr ⟨j, rfl⟩) hx
  · rcases mem_matrixEntries.mp hx with ⟨i, c, rfl⟩
    by_cases hev : Even (rightDiagIdx i c).1
    · exact ⟨rightDiagSet A (rightDiagIdx i c), mem_goodDiagClass.mpr (Or.inl ⟨_, hev, rfl⟩),
        mem_rightDiagSet.mpr ⟨i, by rw [rightDiagCol_eq_iff.mpr rfl]⟩⟩
    · have hodd : Odd (leftDiagIdx i c).1 := by
        rwa [← Nat.not_even_iff_odd, ← even_rightDiagIdx_iff_even_leftDiagIdx hne]
      exact ⟨leftDiagSet A (leftDiagIdx i c), mem_goodDiagClass.mpr (Or.inr ⟨_, hodd, rfl⟩),
        mem_leftDiagSet.mpr ⟨i, by rw [leftDiagCol_eq_iff.mpr rfl]⟩⟩

/-! ### Pairwise Intersection Bounds and Resolvable Spaces -/

private lemma card_inter_rowSet_colMap_le_one {α : Type*} [DecidableEq α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A))
    (i : Fin n) (f : Fin n → Fin n) :
    #(rowSet A i ∩ Finset.univ.image (fun r ↦ A r (f r))) ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_rowSet.mp (mem_inter.mp hx).1 with ⟨jx, rfl⟩
  rcases mem_image.mp (mem_inter.mp hx).2 with ⟨ix, _, hxeq⟩
  rcases mem_rowSet.mp (mem_inter.mp hy).1 with ⟨jy, rfl⟩
  rcases mem_image.mp (mem_inter.mp hy).2 with ⟨iy, _, hyeq⟩
  obtain ⟨rfl, hcx⟩ := inj_iff_of_uncurry hinj hxeq
  obtain ⟨hieq, hcy⟩ := inj_iff_of_uncurry hinj hyeq
  subst hieq; exact congrArg (A iy) (hcx.symm.trans hcy)

private lemma card_inter_colSet_injMap_le_one {α : Type*} [DecidableEq α] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A))
    (c : Fin n) {f : Fin n → Fin n} (hf : Function.Injective f) :
    #(colSet A c ∩ Finset.univ.image (fun r ↦ A r (f r))) ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_colSet.mp (mem_inter.mp hx).1 with ⟨ix, rfl⟩
  rcases mem_image.mp (mem_inter.mp hx).2 with ⟨ix', _, hxeq⟩
  rcases mem_colSet.mp (mem_inter.mp hy).1 with ⟨iy, rfl⟩
  rcases mem_image.mp (mem_inter.mp hy).2 with ⟨iy', _, hyeq⟩
  obtain ⟨hix, hcx⟩ := inj_iff_of_uncurry hinj hxeq
  obtain ⟨hiy, hcy⟩ := inj_iff_of_uncurry hinj hyeq
  rw [← hix, ← hiy, hf (hcx.trans hcy.symm)]

private lemma card_inter_rightDiagSet_leftDiagSet_le_one_of_odd {α : Type*} [DecidableEq α]
    {n : ℕ} (hn : Odd n) {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) (j₁ j₂ : Fin n) :
    #(rightDiagSet A j₁ ∩ leftDiagSet A j₂) ≤ 1 := by
  refine card_le_one.mpr fun x hx y hy ↦ ?_
  rcases mem_rightDiagSet.mp (mem_inter.mp hx).1 with ⟨i₁, rfl⟩
  rcases mem_leftDiagSet.mp (mem_inter.mp hx).2 with ⟨i₁', hxeq⟩
  rcases mem_rightDiagSet.mp (mem_inter.mp hy).1 with ⟨i₂, rfl⟩
  rcases mem_leftDiagSet.mp (mem_inter.mp hy).2 with ⟨i₂', hyeq⟩
  obtain ⟨rfl, hcx⟩ := inj_iff_of_uncurry hinj hxeq
  obtain ⟨rfl, hcy⟩ := inj_iff_of_uncurry hinj hyeq
  have hmod : ∀ i : Fin n, leftDiagCol j₂ i = rightDiagCol j₁ i →
      (2 * i.1 + j₁.1 + 2) % n = j₂.1 := fun i hc ↦ by
    have hl : (i.1 + (rightDiagCol j₁ i).1 + 2) % n = j₂.1 :=
      congrArg Fin.val (leftDiagCol_eq_iff.mp hc).symm
    have h1 : (i.1 + (rightDiagCol j₁ i).1 + 2) % n = (i.1 + 1 * ((i.1 + j₁.1) % n + 2)) % n := by
      congr 1; rw [val_rightDiagCol]; ring
    have h2 : (i.1 + 1 * ((i.1 + j₁.1) % n + 2)) % n = (2 * i.1 + j₁.1 + 2) % n := by
      rw [add_mul_mod_congr (Nat.mod_add_mod _ _ _)]; congr 1; ring
    rw [← h2, ← h1, hl]
  have hmod₁ := hmod i₁' hcx; have hmod₂ := hmod i₂' hcy
  have hi_eq : i₁' = i₂' := by
    ext
    have := i₁'.isLt; have := i₂'.isLt; have := j₁.isLt; have := j₂.isLt
    rcases hn with ⟨m, rfl⟩
    have hd₁ := eq_of_lt_four_mul_mod (n := 2 * m + 1) (x := 2 * i₁'.1 + j₁.1 + 2) (by omega)
    have hd₂ := eq_of_lt_four_mul_mod (n := 2 * m + 1) (x := 2 * i₂'.1 + j₁.1 + 2) (by omega)
    rw [hmod₁] at hd₁; rw [hmod₂] at hd₂
    rcases hd₁ with h₁ | h₁ | h₁ | h₁ <;> rcases hd₂ with h₂ | h₂ | h₂ | h₂ <;> omega
  rw [hi_eq]

private lemma isResolvableSpace_three_of_parts {α : Type*} [DecidableEq α] {V : Finset α}
    {n : ℕ} (hn0 : 0 < n) (hV : #V = n * n) (c₀ c₁ c₂ : Finset (Finset α))
    (hp₀ : IsClassPartition V n c₀) (hp₁ : IsClassPartition V n c₁)
    (hp₂ : IsClassPartition V n c₂)
    (h01 : ∀ A ∈ c₀, ∀ B ∈ c₁, #(A ∩ B) ≤ 1) (h02 : ∀ A ∈ c₀, ∀ B ∈ c₂, #(A ∩ B) ≤ 1)
    (h12 : ∀ A ∈ c₁, ∀ B ∈ c₂, #(A ∩ B) ≤ 1) :
    IsResolvableSpace V (n * n) n 3 ![c₀, c₁, c₂] := by
  rw [isResolvableSpace_iff]
  refine ⟨Nat.mul_pos hn0 hn0, hn0, by decide, hV, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hp₀
    · exact hp₁
    · exact hp₂
  · intro i j hij A hA B hB
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01 A hA B hB
    · exact h02 A hA B hB
    · rw [inter_comm]; exact h01 B hB A hA
    · exact absurd rfl hij
    · exact h12 A hA B hB
    · rw [inter_comm]; exact h02 B hB A hA
    · rw [inter_comm]; exact h12 B hB A hA
    · exact absurd rfl hij

/-- For odd `n` and an `n × n` array `A` with pairwise distinct entries, `{R, C, D^r, D^ℓ}` is the
resolution of a `(n^2, n; 4)` resolvable space on `matrixEntries A`. -/
theorem isResolvableSpace_odd_diagonals {α : Type*} [DecidableEq α] {n : ℕ} (hn : Odd n)
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsResolvableSpace (matrixEntries A) (n * n) n 4
      ![rowClass A, colClass A, rightDiagClass A, leftDiagClass A] := by
  have hn0 : 0 < n := by rcases hn with ⟨m, rfl⟩; omega
  have h01 : ∀ B₁ ∈ rowClass A, ∀ B₂ ∈ colClass A, #(B₁ ∩ B₂) ≤ 1 := fun B₁ h₁ B₂ h₂ ↦ by
    rcases mem_rowClass.mp h₁ with ⟨r, rfl⟩; rcases mem_colClass.mp h₂ with ⟨c, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  have h02 : ∀ B₁ ∈ rowClass A, ∀ B₂ ∈ rightDiagClass A, #(B₁ ∩ B₂) ≤ 1 := fun B₁ h₁ B₂ h₂ ↦ by
    rcases mem_rowClass.mp h₁ with ⟨r, rfl⟩; rcases mem_rightDiagClass.mp h₂ with ⟨d, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  have h03 : ∀ B₁ ∈ rowClass A, ∀ B₂ ∈ leftDiagClass A, #(B₁ ∩ B₂) ≤ 1 := fun B₁ h₁ B₂ h₂ ↦ by
    rcases mem_rowClass.mp h₁ with ⟨r, rfl⟩; rcases mem_leftDiagClass.mp h₂ with ⟨d, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  have h12 : ∀ B₁ ∈ colClass A, ∀ B₂ ∈ rightDiagClass A, #(B₁ ∩ B₂) ≤ 1 := fun B₁ h₁ B₂ h₂ ↦ by
    rcases mem_colClass.mp h₁ with ⟨c, rfl⟩; rcases mem_rightDiagClass.mp h₂ with ⟨d, rfl⟩
    exact card_inter_colSet_injMap_le_one hinj c (bijective_rightDiagCol d).1
  have h13 : ∀ B₁ ∈ colClass A, ∀ B₂ ∈ leftDiagClass A, #(B₁ ∩ B₂) ≤ 1 := fun B₁ h₁ B₂ h₂ ↦ by
    rcases mem_colClass.mp h₁ with ⟨c, rfl⟩; rcases mem_leftDiagClass.mp h₂ with ⟨d, rfl⟩
    exact card_inter_colSet_injMap_le_one hinj c (bijective_leftDiagCol d).1
  have h23 : ∀ B₁ ∈ rightDiagClass A, ∀ B₂ ∈ leftDiagClass A, #(B₁ ∩ B₂) ≤ 1 :=
    fun B₁ h₁ B₂ h₂ ↦ by
      rcases mem_rightDiagClass.mp h₁ with ⟨d₁, rfl⟩
      rcases mem_leftDiagClass.mp h₂ with ⟨d₂, rfl⟩
      exact card_inter_rightDiagSet_leftDiagSet_le_one_of_odd hn hinj d₁ d₂
  rw [isResolvableSpace_iff]
  refine ⟨Nat.mul_pos hn0 hn0, hn0, by decide, card_matrixEntries hinj, ?_, ?_⟩
  · intro i; fin_cases i
    · exact isClassPartition_rowClass hinj
    · exact isClassPartition_colClass hinj
    · exact isClassPartition_rightDiagClass hinj
    · exact isClassPartition_leftDiagClass hinj
  · intro i j hij B₁ hB₁ B₂ hB₂
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01 B₁ hB₁ B₂ hB₂
    · exact h02 B₁ hB₁ B₂ hB₂
    · exact h03 B₁ hB₁ B₂ hB₂
    · rw [inter_comm]; exact h01 B₂ hB₂ B₁ hB₁
    · exact absurd rfl hij
    · exact h12 B₁ hB₁ B₂ hB₂
    · exact h13 B₁ hB₁ B₂ hB₂
    · rw [inter_comm]; exact h02 B₂ hB₂ B₁ hB₁
    · rw [inter_comm]; exact h12 B₂ hB₂ B₁ hB₁
    · exact absurd rfl hij
    · exact h23 B₁ hB₁ B₂ hB₂
    · rw [inter_comm]; exact h03 B₂ hB₂ B₁ hB₁
    · rw [inter_comm]; exact h13 B₂ hB₂ B₁ hB₁
    · rw [inter_comm]; exact h23 B₂ hB₂ B₁ hB₁
    · exact absurd rfl hij

/-- For any positive `n` and an `n × n` array `A` with pairwise distinct entries, `{R, C, D^r}` is
the resolution of a `(n^2, n; 3)` resolvable space on `matrixEntries A`. -/
theorem isResolvableSpace_rightDiags {α : Type*} [DecidableEq α] {n : ℕ} (hn0 : 0 < n)
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsResolvableSpace (matrixEntries A) (n * n) n 3
      ![rowClass A, colClass A, rightDiagClass A] := by
  refine isResolvableSpace_three_of_parts hn0 (card_matrixEntries hinj) _ _ _
    (isClassPartition_rowClass hinj) (isClassPartition_colClass hinj)
    (isClassPartition_rightDiagClass hinj) (fun B₁ hB₁ B₂ hB₂ ↦ ?_) (fun B₁ hB₁ B₂ hB₂ ↦ ?_)
    (fun B₁ hB₁ B₂ hB₂ ↦ ?_)
  · rcases mem_rowClass.mp hB₁ with ⟨r, rfl⟩; rcases mem_colClass.mp hB₂ with ⟨c, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  · rcases mem_rowClass.mp hB₁ with ⟨r, rfl⟩; rcases mem_rightDiagClass.mp hB₂ with ⟨d, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  · rcases mem_colClass.mp hB₁ with ⟨c, rfl⟩; rcases mem_rightDiagClass.mp hB₂ with ⟨d, rfl⟩
    exact card_inter_colSet_injMap_le_one hinj c (bijective_rightDiagCol d).1

/-- For any positive `n` and an `n × n` array `A` with pairwise distinct entries, `{R, C, D^ℓ}` is
the resolution of a `(n^2, n; 3)` resolvable space on `matrixEntries A`. -/
theorem isResolvableSpace_leftDiags {α : Type*} [DecidableEq α] {n : ℕ} (hn0 : 0 < n)
    {A : Matrix (Fin n) (Fin n) α} (hinj : Function.Injective (Function.uncurry A)) :
    IsResolvableSpace (matrixEntries A) (n * n) n 3
      ![rowClass A, colClass A, leftDiagClass A] := by
  refine isResolvableSpace_three_of_parts hn0 (card_matrixEntries hinj) _ _ _
    (isClassPartition_rowClass hinj) (isClassPartition_colClass hinj)
    (isClassPartition_leftDiagClass hinj) (fun B₁ hB₁ B₂ hB₂ ↦ ?_) (fun B₁ hB₁ B₂ hB₂ ↦ ?_)
    (fun B₁ hB₁ B₂ hB₂ ↦ ?_)
  · rcases mem_rowClass.mp hB₁ with ⟨r, rfl⟩; rcases mem_colClass.mp hB₂ with ⟨c, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  · rcases mem_rowClass.mp hB₁ with ⟨r, rfl⟩; rcases mem_leftDiagClass.mp hB₂ with ⟨d, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  · rcases mem_colClass.mp hB₁ with ⟨c, rfl⟩; rcases mem_leftDiagClass.mp hB₂ with ⟨d, rfl⟩
    exact card_inter_colSet_injMap_le_one hinj c (bijective_leftDiagCol d).1

/-- For positive even `n` and an `n × n` array `A` with pairwise distinct entries, `{R, C, G}` is
the resolution of a `(n^2, n; 3)` resolvable space on `matrixEntries A`. -/
theorem isResolvableSpace_even_goodDiags {α : Type*} [DecidableEq α] {n : ℕ} (hn0 : 0 < n)
    (hne : Even n) {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) :
    IsResolvableSpace (matrixEntries A) (n * n) n 3
      ![rowClass A, colClass A, goodDiagClass A] := by
  refine isResolvableSpace_three_of_parts hn0 (card_matrixEntries hinj) _ _ _
    (isClassPartition_rowClass hinj) (isClassPartition_colClass hinj)
    (isClassPartition_goodDiagClass hne hinj) (fun B₁ hB₁ B₂ hB₂ ↦ ?_) (fun B₁ hB₁ B₂ hB₂ ↦ ?_)
    (fun B₁ hB₁ B₂ hB₂ ↦ ?_)
  · rcases mem_rowClass.mp hB₁ with ⟨r, rfl⟩; rcases mem_colClass.mp hB₂ with ⟨c, rfl⟩
    exact card_inter_rowSet_colMap_le_one hinj r _
  · rcases mem_rowClass.mp hB₁ with ⟨r, rfl⟩
    rcases mem_goodDiagClass.mp hB₂ with ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩
    · exact card_inter_rowSet_colMap_le_one hinj r _
    · exact card_inter_rowSet_colMap_le_one hinj r _
  · rcases mem_colClass.mp hB₁ with ⟨c, rfl⟩
    rcases mem_goodDiagClass.mp hB₂ with ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩
    · exact card_inter_colSet_injMap_le_one hinj c (bijective_rightDiagCol d).1
    · exact card_inter_colSet_injMap_le_one hinj c (bijective_leftDiagCol d).1

/-- For positive even `n` and an `n × n` array `A` with pairwise distinct entries, `{R, C, D^r}`,
`{R, C, D^ℓ}`, and `{R, C, G}` are all resolutions of a `(n^2, n; 3)` resolvable space on
`matrixEntries A`. -/
theorem isResolvableSpace_even_diagonals {α : Type*} [DecidableEq α] {n : ℕ} (hn0 : 0 < n)
    (hne : Even n) {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) :
    IsResolvableSpace (matrixEntries A) (n * n) n 3
        ![rowClass A, colClass A, rightDiagClass A] ∧
      IsResolvableSpace (matrixEntries A) (n * n) n 3
        ![rowClass A, colClass A, leftDiagClass A] ∧
      IsResolvableSpace (matrixEntries A) (n * n) n 3
        ![rowClass A, colClass A, goodDiagClass A] :=
  ⟨isResolvableSpace_rightDiags hn0 hinj, isResolvableSpace_leftDiags hn0 hinj,
    isResolvableSpace_even_goodDiags hn0 hne hinj⟩

/-- For positive even `n` and an entry-injective `n × n` array `A`, the right diagonal `d_1^r(A)`
and the left diagonal `d_1^ℓ(A)` share the two distinct entries `a_{n/2, n/2+1}` and `a_{n, 1}`,
so `{R, C, D^r, D^ℓ}` is never a `(n^2, n; 4)` resolvable space. -/
theorem not_isResolvableSpace_even_four_diagonals {α : Type*} [DecidableEq α] {n : ℕ}
    (hn0 : 0 < n) (hne : Even n) {A : Matrix (Fin n) (Fin n) α}
    (hinj : Function.Injective (Function.uncurry A)) :
    ¬ IsResolvableSpace (matrixEntries A) (n * n) n 4
        ![rowClass A, colClass A, rightDiagClass A, leftDiagClass A] := by
  intro hres
  have hn1 : 1 < n := by rcases hne with ⟨m, rfl⟩; omega
  let j₁ : Fin n := ⟨1, hn1⟩
  let i₁ : Fin n := ⟨n / 2 - 1, by rcases hne with ⟨m, rfl⟩; omega⟩
  let c₁ : Fin n := ⟨n / 2, by rcases hne with ⟨m, rfl⟩; omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  let c₂ : Fin n := ⟨0, hn0⟩
  have hr₁ : rightDiagCol j₁ i₁ = c₁ := by
    ext; simp only [val_rightDiagCol, j₁, i₁, c₁]; rcases hne with ⟨m, rfl⟩
    rw [show (m + m) / 2 - 1 + 1 = (m + m) / 2 by omega]
    exact Nat.mod_eq_of_lt (h := by omega)
  have hl₁ : leftDiagCol j₁ i₁ = c₁ := by
    rw [leftDiagCol_mk_one hn1]; ext; dsimp [i₁, c₁]; rcases hne with ⟨m, rfl⟩; omega
  have hr₂ : rightDiagCol j₁ i₂ = c₂ := by
    ext; simp only [val_rightDiagCol, j₁, i₂, c₂]
    rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  have hl₂ : leftDiagCol j₁ i₂ = c₂ := by
    rw [leftDiagCol_mk_one hn1]; ext; dsimp [i₂, c₂]; omega
  have hx₁ : A i₁ c₁ ∈ rightDiagSet A j₁ ∩ leftDiagSet A j₁ :=
    mem_inter.mpr ⟨mem_rightDiagSet.mpr ⟨i₁, by rw [hr₁]⟩, mem_leftDiagSet.mpr ⟨i₁, by rw [hl₁]⟩⟩
  have hx₂ : A i₂ c₂ ∈ rightDiagSet A j₁ ∩ leftDiagSet A j₁ :=
    mem_inter.mpr ⟨mem_rightDiagSet.mpr ⟨i₂, by rw [hr₂]⟩, mem_leftDiagSet.mpr ⟨i₂, by rw [hl₂]⟩⟩
  have hle : #(rightDiagSet A j₁ ∩ leftDiagSet A j₁) ≤ 1 :=
    hres.card_inter_le_one (i := 2) (j := 3) (by decide)
      (mem_rightDiagClass.mpr ⟨j₁, rfl⟩) (mem_leftDiagClass.mpr ⟨j₁, rfl⟩)
  have hi_eq : i₁ = i₂ := (inj_iff_of_uncurry hinj (card_le_one.mp hle _ hx₁ _ hx₂)).1
  have hval : n / 2 - 1 = n - 1 := congrArg Fin.val hi_eq
  rcases hne with ⟨m, rfl⟩; omega

/-! ### Magic, Normal, Pandiagonal, and Margossian Magic Squares -/

/-- Conjugate index `(i + n / 2) mod n` in `Fin n`. -/
def conjugateIdx {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + n / 2) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional equation for `conjugateIdx`. -/
lemma conjugateIdx_def {n : ℕ} :
    conjugateIdx (n := n) = fun i ↦ ⟨(i.1 + n / 2) % n, Nat.mod_lt _ i.pos⟩ := by rfl

@[simp, grind =]
lemma val_conjugateIdx {n : ℕ} (i : Fin n) : (conjugateIdx i).1 = (i.1 + n / 2) % n := by rfl

/-- For even `n`, `conjugateIdx` is an involution on `Fin n`. -/
@[simp]
lemma conjugateIdx_conjugateIdx {n : ℕ} (hne : Even n) (i : Fin n) :
    conjugateIdx (conjugateIdx i) = i := by
  ext; simp only [val_conjugateIdx]; have hi := i.isLt; rcases hne with ⟨m, rfl⟩
  rw [Nat.mod_add_mod, Nat.add_assoc, show (m + m) / 2 + (m + m) / 2 = m + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- For even `n`, `conjugateIdx` has no fixed points on `Fin n`. -/
lemma conjugateIdx_ne_self {n : ℕ} (hne : Even n) (i : Fin n) : conjugateIdx i ≠ i := by
  intro h
  have hval : (i.1 + n / 2) % n = i.1 := congrArg Fin.val h
  have := i.isLt; have := i.pos; rcases hne with ⟨m, rfl⟩
  rcases eq_of_lt_three_mul_mod (n := m + m) (x := i.1 + (m + m) / 2) (by omega) with h1 | h1 | h1
    <;> omega

/-- An `n × n` integer matrix `M` is a *magic square* of order `n` with magic constant `d` if
`0 < n` and all rows, all columns, the main diagonal, and the secondary diagonal sum to `d`. -/
def IsMagicSquare (n : ℕ) (d : ℤ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  0 < n ∧ (∀ i : Fin n, ∑ j : Fin n, M i j = d) ∧ (∀ j : Fin n, ∑ i : Fin n, M i j = d) ∧
    (∑ i : Fin n, M i i = d) ∧ (∑ i : Fin n, M i ⟨n - 1 - i.1, by omega⟩ = d)

/-- Definitional unfolding of `IsMagicSquare`. -/
lemma isMagicSquare_def (n : ℕ) (d : ℤ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsMagicSquare n d M ↔
      0 < n ∧ (∀ i : Fin n, ∑ j : Fin n, M i j = d) ∧ (∀ j : Fin n, ∑ i : Fin n, M i j = d) ∧
        (∑ i : Fin n, M i i = d) ∧ (∑ i : Fin n, M i ⟨n - 1 - i.1, by omega⟩ = d) := by rfl

@[simp, grind =]
lemma isMagicSquare_iff {n : ℕ} {d : ℤ} {M : Matrix (Fin n) (Fin n) ℤ} :
    IsMagicSquare n d M ↔
      0 < n ∧ (∀ i : Fin n, ∑ j : Fin n, M i j = d) ∧ (∀ j : Fin n, ∑ i : Fin n, M i j = d) ∧
        (∑ i : Fin n, M i i = d) ∧ (∑ i : Fin n, M i ⟨n - 1 - i.1, by omega⟩ = d) := by rfl

/-- An `n × n` integer matrix `M` is a *normal magic square* of order `n` if `0 < n`, its entry
set is `[1, n^2]`, and it is a magic square for some magic constant `d`. -/
def IsNormalMagicSquare (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  0 < n ∧ matrixEntries M = Icc (1 : ℤ) (n ^ 2 : ℤ) ∧ ∃ d : ℤ, IsMagicSquare n d M

/-- Definitional unfolding of `IsNormalMagicSquare`. -/
lemma isNormalMagicSquare_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsNormalMagicSquare n M ↔
      0 < n ∧ matrixEntries M = Icc (1 : ℤ) (n ^ 2 : ℤ) ∧ ∃ d : ℤ, IsMagicSquare n d M := by rfl

@[simp, grind =]
lemma isNormalMagicSquare_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    IsNormalMagicSquare n M ↔
      0 < n ∧ matrixEntries M = Icc (1 : ℤ) (n ^ 2 : ℤ) ∧ ∃ d : ℤ, IsMagicSquare n d M := by rfl

/-- Every normal magic square has pairwise distinct entries. -/
theorem IsNormalMagicSquare.injective_uncurry {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsNormalMagicSquare n M) : Function.Injective (Function.uncurry M) := by
  have hcard : #((Finset.univ : Finset (Fin n × Fin n)).image (fun p ↦ M p.1 p.2)) =
      #(Finset.univ : Finset (Fin n × Fin n)) := by
    rw [← matrixEntries_def, h.2.1, Int.card_Icc,
      show (n ^ 2 : ℤ) + 1 - 1 = ((n * n : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    simp
  have hinjOn := Finset.injOn_of_card_image_eq hcard
  exact fun p q hpq ↦ hinjOn (mem_coe.mpr (mem_univ p)) (mem_coe.mpr (mem_univ q)) hpq

private lemma two_mul_sum_Icc_one_nat (N : ℕ) :
    2 * (∑ x ∈ Icc (1 : ℤ) (N : ℤ), x) = (N : ℤ) * ((N : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hins : Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) = insert ((k : ℤ) + 1) (Icc (1 : ℤ) (k : ℤ)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    rw [hins, sum_insert (by simp), mul_add, ih]; push_cast; ring

private lemma two_mul_div_two_magic (n : ℕ) : 2 * (n * (n ^ 2 + 1) / 2) = n * (n ^ 2 + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (m + m) * ((m + m) ^ 2 + 1) = 2 * (m * ((m + m) ^ 2 + 1)) := by ring
    omega
  · have : (2 * m + 1) * ((2 * m + 1) ^ 2 + 1) =
        2 * ((2 * m + 1) * (2 * m ^ 2 + 2 * m + 1)) := by ring
    omega

/-- Double counting the entry sum `[1, n^2]` across the `n` rows shows that the magic constant of
a normal magic square of order `n` equals `n * (n^2 + 1) / 2`. -/
theorem IsNormalMagicSquare.magicConstant_eq {n : ℕ} {d : ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsNormalMagicSquare n M) (hd : IsMagicSquare n d M) :
    d = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ) := by
  have htot₁ : ∑ x ∈ matrixEntries M, x = (n : ℤ) * d := by
    rw [sum_matrixEntries h.injective_uncurry]; simp [hd.2.1]
  have htot₂ : 2 * (∑ x ∈ matrixEntries M, x) = (n ^ 2 : ℤ) * ((n ^ 2 : ℤ) + 1) := by
    rw [h.2.1]; have h2 := two_mul_sum_Icc_one_nat (n ^ 2); push_cast at h2; exact h2
  have hm : (2 : ℤ) * ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n ^ 2 : ℤ) + 1) := by
    exact_mod_cast two_mul_div_two_magic n
  have hn0 : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hmul : (n : ℤ) * (2 * d) = (n : ℤ) * (2 * ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) := by
    calc (n : ℤ) * (2 * d) = 2 * (∑ x ∈ matrixEntries M, x) := by rw [htot₁]; ring
      _ = (n : ℤ) * ((n : ℤ) * ((n ^ 2 : ℤ) + 1)) := by rw [htot₂]; ring
      _ = (n : ℤ) * (2 * ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) := by rw [← hm]
  linarith [mul_left_cancel₀ hn0 hmul]

/-- Every normal magic square of order `n` is a magic square with constant `n * (n^2 + 1) / 2`. -/
theorem IsNormalMagicSquare.isMagicSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsNormalMagicSquare n M) : IsMagicSquare n ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ) M := by
  rcases h.2.2 with ⟨d, hd⟩; rwa [h.magicConstant_eq hd] at hd

/-- A *pandiagonal magic square* of order `n` is a normal magic square in which every right
diagonal and every left diagonal sums to `n * (n^2 + 1) / 2`. -/
def IsPandiagonalMagicSquare (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsNormalMagicSquare n M ∧
    (∀ j : Fin n, ∑ i : Fin n, M i (rightDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) ∧
    (∀ j : Fin n, ∑ i : Fin n, M i (leftDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ))

/-- Definitional unfolding of `IsPandiagonalMagicSquare`. -/
lemma isPandiagonalMagicSquare_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsPandiagonalMagicSquare n M ↔
      IsNormalMagicSquare n M ∧
        (∀ j : Fin n, ∑ i : Fin n, M i (rightDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) ∧
        (∀ j : Fin n, ∑ i : Fin n, M i (leftDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) := by
  rfl

@[simp, grind =]
lemma isPandiagonalMagicSquare_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    IsPandiagonalMagicSquare n M ↔
      IsNormalMagicSquare n M ∧
        (∀ j : Fin n, ∑ i : Fin n, M i (rightDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) ∧
        (∀ j : Fin n, ∑ i : Fin n, M i (leftDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) := by
  rfl

/-- Underlying normal magic square of a pandiagonal magic square. -/
lemma IsPandiagonalMagicSquare.isNormalMagicSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsPandiagonalMagicSquare n M) : IsNormalMagicSquare n M := h.1

/-- Every row of a pandiagonal magic square sums to `n * (n^2 + 1) / 2`. -/
lemma IsPandiagonalMagicSquare.sum_row {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsPandiagonalMagicSquare n M) (i : Fin n) :
    ∑ j : Fin n, M i j = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ) :=
  h.isNormalMagicSquare.isMagicSquare.2.1 i

/-- Every column of a pandiagonal magic square sums to `n * (n^2 + 1) / 2`. -/
lemma IsPandiagonalMagicSquare.sum_col {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsPandiagonalMagicSquare n M) (j : Fin n) :
    ∑ i : Fin n, M i j = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ) :=
  h.isNormalMagicSquare.isMagicSquare.2.2.1 j

/-- Every right diagonal of a pandiagonal magic square sums to `n * (n^2 + 1) / 2`. -/
lemma IsPandiagonalMagicSquare.sum_rightDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsPandiagonalMagicSquare n M) (j : Fin n) :
    ∑ i : Fin n, M i (rightDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ) := h.2.1 j

/-- Every left diagonal of a pandiagonal magic square sums to `n * (n^2 + 1) / 2`. -/
lemma IsPandiagonalMagicSquare.sum_leftDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsPandiagonalMagicSquare n M) (j : Fin n) :
    ∑ i : Fin n, M i (leftDiagCol j i) = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ) := h.2.2 j

/-- A *Margossian magic square* of order `n` is an even-order pandiagonal magic square in which
every pair of conjugate entries `(i, j)` and `(i + n/2, j + n/2)` sums to `n^2 + 1`. -/
def IsMargossianMagicSquare (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Even n ∧ IsPandiagonalMagicSquare n M ∧
    ∀ i j : Fin n, M i j + M (conjugateIdx i) (conjugateIdx j) = (n : ℤ) ^ 2 + 1

/-- Definitional unfolding of `IsMargossianMagicSquare`. -/
lemma isMargossianMagicSquare_def (n : ℕ) (M : Matrix (Fin n) (Fin n) ℤ) :
    IsMargossianMagicSquare n M ↔
      Even n ∧ IsPandiagonalMagicSquare n M ∧
        ∀ i j : Fin n, M i j + M (conjugateIdx i) (conjugateIdx j) = (n : ℤ) ^ 2 + 1 := by rfl

@[simp, grind =]
lemma isMargossianMagicSquare_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    IsMargossianMagicSquare n M ↔
      Even n ∧ IsPandiagonalMagicSquare n M ∧
        ∀ i j : Fin n, M i j + M (conjugateIdx i) (conjugateIdx j) = (n : ℤ) ^ 2 + 1 := by rfl

/-- Order `n` of a Margossian magic square is even. -/
lemma IsMargossianMagicSquare.even_n {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsMargossianMagicSquare n M) : Even n := h.1

/-- Underlying pandiagonal magic square of a Margossian magic square. -/
lemma IsMargossianMagicSquare.isPandiagonalMagicSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsMargossianMagicSquare n M) : IsPandiagonalMagicSquare n M := h.2.1

/-- Conjugate entries of a Margossian magic square sum to `n^2 + 1`. -/
lemma IsMargossianMagicSquare.add_conjugate {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsMargossianMagicSquare n M) (i j : Fin n) :
    M i j + M (conjugateIdx i) (conjugateIdx j) = (n : ℤ) ^ 2 + 1 := h.2.2 i j

/-! ### Explicit Margossian Construction for Doubly-Even Order -/

/-- Graeco-Latin pair `((n/2 * i₁ + j₁) mod n, (i₁ + n/2 * j₁) mod n)` with `i₁ = i + 1` and
`j₁ = j + 1`. -/
def margossianPair (n : ℕ) (i j : Fin n) : ℕ × ℕ :=
  (((n / 2) * (i.1 + 1) + (j.1 + 1)) % n, ((i.1 + 1) + (n / 2) * (j.1 + 1)) % n)

/-- Definitional equation for `margossianPair`. -/
lemma margossianPair_def (n : ℕ) :
    margossianPair n = fun i j ↦
      (((n / 2) * (i.1 + 1) + (j.1 + 1)) % n, ((i.1 + 1) + (n / 2) * (j.1 + 1)) % n) := by rfl

@[simp, grind =]
lemma margossianPair_apply (n : ℕ) (i j : Fin n) :
    margossianPair n i j =
      (((n / 2) * (i.1 + 1) + (j.1 + 1)) % n, ((i.1 + 1) + (n / 2) * (j.1 + 1)) % n) := by rfl

private lemma margossianPair_snd_eq_swap_fst (n : ℕ) (i j : Fin n) :
    (margossianPair n i j).2 = (margossianPair n j i).1 := by
  simp [margossianPair_apply, Nat.add_comm]

/-- Permutation `π` on `{0, ..., n - 1}` fixing `[0, n/2 - 1]` and reversing `[n/2, n - 1]`. -/
def margossianPerm (n x : ℕ) : ℕ := if x < n / 2 then x else (3 * n) / 2 - 1 - x

/-- Definitional equation for `margossianPerm`. -/
lemma margossianPerm_def (n : ℕ) :
    margossianPerm n = fun x ↦ if x < n / 2 then x else (3 * n) / 2 - 1 - x := by rfl

@[simp, grind =]
lemma margossianPerm_apply (n x : ℕ) :
    margossianPerm n x = if x < n / 2 then x else (3 * n) / 2 - 1 - x := by rfl

/-- Explicit Margossian square `M(n)` with entry `n * π(x) + π(y) + 1` at `(x, y) = A_{i, j}`. -/
def margossianSquare (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    ((n * margossianPerm n (margossianPair n i j).1 +
      margossianPerm n (margossianPair n i j).2 + 1 : ℕ) : ℤ)

/-- Definitional equation for `margossianSquare`. -/
lemma margossianSquare_def (n : ℕ) :
    margossianSquare n = Matrix.of fun i j ↦
      ((n * margossianPerm n (margossianPair n i j).1 +
        margossianPerm n (margossianPair n i j).2 + 1 : ℕ) : ℤ) := by rfl

@[simp, grind =]
lemma margossianSquare_apply (n : ℕ) (i j : Fin n) :
    margossianSquare n i j =
      ((n * margossianPerm n (margossianPair n i j).1 +
        margossianPerm n (margossianPair n i j).2 + 1 : ℕ) : ℤ) := by rfl

private lemma margossianPerm_lt {n x : ℕ} (he : Even n) (hx : x < n) :
    margossianPerm n x < n := by
  rw [margossianPerm_apply]; rcases he with ⟨k, rfl⟩
  have : (3 * (k + k)) / 2 = 3 * k := by omega
  split_ifs <;> omega

private lemma margossianPerm_involutive {n x : ℕ} (he : Even n) (hx : x < n) :
    margossianPerm n (margossianPerm n x) = x := by
  rcases he with ⟨k, rfl⟩
  simp only [margossianPerm_apply, show (k + k) / 2 = k by omega,
    show (3 * (k + k)) / 2 = 3 * k by omega]
  split_ifs <;> omega

private lemma margossianPerm_add_half {n x : ℕ} (he : Even n) (hx : x < n) :
    margossianPerm n x + margossianPerm n ((x + n / 2) % n) = n - 1 := by
  rcases he with ⟨k, rfl⟩
  have h2 : (k + k) / 2 = k := by omega
  have h3 : (3 * (k + k)) / 2 = 3 * k := by omega
  by_cases hlt : x < k
  · rw [h2, Nat.mod_eq_of_lt (by omega : x + k < k + k)]
    simp only [margossianPerm_apply, h2, h3]; split_ifs <;> omega
  · rw [h2, mod_eq_of_lt_three_mul (r := x - k) (by omega) (Or.inr (Or.inl (by omega)))]
    simp only [margossianPerm_apply, h2, h3]; split_ifs <;> omega

private def margossianPermEquiv {n : ℕ} (he : Even n) : Equiv.Perm (Fin n) where
  toFun u := ⟨margossianPerm n u.1, margossianPerm_lt he u.isLt⟩
  invFun u := ⟨margossianPerm n u.1, margossianPerm_lt he u.isLt⟩
  left_inv u := Fin.ext (margossianPerm_involutive he u.isLt)
  right_inv u := Fin.ext (margossianPerm_involutive he u.isLt)

private lemma two_mul_sum_fin_val (n : ℕ) : 2 * (∑ u : Fin n, u.1) = n * (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  · let rev : Equiv.Perm (Fin n) :=
      { toFun := fun u ↦ ⟨n - 1 - u.1, by omega⟩
        invFun := fun u ↦ ⟨n - 1 - u.1, by omega⟩
        left_inv := fun u ↦ by ext; dsimp; have := u.isLt; omega
        right_inv := fun u ↦ by ext; dsimp; have := u.isLt; omega }
    have hrev : ∑ u : Fin n, (rev u).1 = ∑ u : Fin n, u.1 := Equiv.sum_comp rev Fin.val
    have hadd : (∑ u : Fin n, u.1) + (∑ u : Fin n, (rev u).1) = ∑ _u : Fin n, (n - 1) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun u _ ↦ ?_
      dsimp [rev]; have := u.isLt; omega
    rw [hrev, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd; omega

private lemma sum_margossianPerm_of_bijective {n : ℕ} (he : Even n) {f : Fin n → Fin n}
    (hf : Function.Bijective f) :
    ∑ i : Fin n, margossianPerm n (f i).1 = n * (n - 1) / 2 := by
  let e : Equiv.Perm (Fin n) := (Equiv.ofBijective f hf).trans (margossianPermEquiv he)
  have hsum : ∑ i : Fin n, margossianPerm n (f i).1 = ∑ u : Fin n, u.1 :=
    Equiv.sum_comp e Fin.val
  have h2 := two_mul_sum_fin_val n; omega

private lemma bijective_affine_of_sq_mod_one {n a b : ℕ} (hn : 0 < n)
    (ha : (a * a) % n = 1 % n) :
    Function.Bijective (fun i : Fin n ↦ (⟨(a * i.1 + b) % n, Nat.mod_lt _ hn⟩ : Fin n)) := by
  let mulA : Fin n → Fin n := fun i ↦ ⟨(a * i.1) % n, Nat.mod_lt _ hn⟩
  have hmul : Function.Involutive mulA := fun i ↦ by
    ext; dsimp [mulA]; have hi := i.isLt
    calc (a * ((a * i.1) % n)) % n = (0 + a * ((a * i.1) % n)) % n := by rw [zero_add]
      _ = ((a * a) * i.1) % n := by
        rw [add_mul_mod_congr (Nat.mod_mod _ _), zero_add, Nat.mul_assoc]
      _ = (1 * i.1) % n := by rw [Nat.mul_mod, ha, ← Nat.mul_mod]
      _ = i.1 := by rw [one_mul, Nat.mod_eq_of_lt hi]
  let addB : Fin n → Fin n := rightDiagCol ⟨b % n, Nat.mod_lt _ hn⟩
  have hcomp : (fun i : Fin n ↦ (⟨(a * i.1 + b) % n, Nat.mod_lt _ hn⟩ : Fin n)) =
      addB ∘ mulA := by
    funext i; ext; dsimp [addB, mulA]; rw [val_rightDiagCol]; dsimp
    rw [Nat.add_mod_mod, Nat.mod_add_mod]
  rw [hcomp]; exact (bijective_rightDiagCol _).comp hmul.bijective

private lemma bijective_margossianEncoded {m : ℕ} (hm : 0 < m) :
    let n := 4 * m
    Function.Bijective (fun p : Fin n × Fin n ↦
      (⟨margossianPerm n (margossianPair n p.1 p.2).1,
        margossianPerm_lt ⟨2 * m, by ring⟩ (Nat.mod_lt _ (by omega))⟩,
       ⟨margossianPerm n (margossianPair n p.1 p.2).2,
        margossianPerm_lt ⟨2 * m, by ring⟩ (Nat.mod_lt _ (by omega))⟩) :
        Fin n × Fin n → Fin n × Fin n) := by
  intro n
  have hn : 0 < n := by omega
  have he : Even n := ⟨2 * m, by dsimp [n]; ring⟩
  let sh : Fin n → Fin n := rightDiagCol ⟨1 % n, Nat.mod_lt _ hn⟩
  let lin : Fin n × Fin n → Fin n × Fin n := fun q ↦
    (⟨((2 * m) * q.1.1 + q.2.1) % n, Nat.mod_lt _ hn⟩,
     ⟨(q.1.1 + (2 * m) * q.2.1) % n, Nat.mod_lt _ hn⟩)
  have hlin_snd : ∀ a b : Fin n,
      (((2 * m) * a.1 + b.1) % n + (2 * m) * ((a.1 + (2 * m) * b.1) % n)) % n = b.1 :=
    fun a b ↦ by
    dsimp [n]; rw [Nat.mod_add_mod, add_mul_mod_congr (Nat.mod_mod _ _),
      show (2 * m) * a.1 + b.1 + (2 * m) * (a.1 + (2 * m) * b.1) =
        b.1 + (4 * m) * (a.1 + m * b.1) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  have hlin_inv : Function.Involutive lin := by
    rintro ⟨a, b⟩; ext <;> dsimp [lin]
    · rw [Nat.add_comm ((2 * m) * _), Nat.add_comm a.1,
        show (2 * m) * b.1 + a.1 = (2 * m) * b.1 + a.1 from rfl]
      simpa [Nat.add_comm] using hlin_snd b a
    · exact hlin_snd a b
  let permP : Fin n × Fin n → Fin n × Fin n := fun q ↦
    (margossianPermEquiv he q.1, margossianPermEquiv he q.2)
  let shP : Fin n × Fin n → Fin n × Fin n := fun p ↦ (sh p.1, sh p.2)
  have hpair_sh : ∀ i j : Fin n,
      (margossianPair n i j).2 = ((sh i).1 + (2 * m) * (sh j).1) % n := fun i j ↦ by
    have hsi : (sh i).1 = (i.1 + 1) % n := by
      dsimp [sh]; rw [val_rightDiagCol]; dsimp; rw [Nat.add_mod_mod]
    have hsj : (sh j).1 = (j.1 + 1) % n := by
      dsimp [sh]; rw [val_rightDiagCol]; dsimp; rw [Nat.add_mod_mod]
    rw [margossianPair_apply, show n / 2 = 2 * m by dsimp [n]; omega, hsi, hsj]; dsimp
    rw [Nat.mod_add_mod, add_mul_mod_congr (Nat.mod_mod _ _)]
  have heq : (fun p : Fin n × Fin n ↦
      (⟨margossianPerm n (margossianPair n p.1 p.2).1, margossianPerm_lt he (Nat.mod_lt _ hn)⟩,
       ⟨margossianPerm n (margossianPair n p.1 p.2).2,
        margossianPerm_lt he (Nat.mod_lt _ hn)⟩)) = permP ∘ lin ∘ shP := by
    funext ⟨i, j⟩; ext <;> dsimp [permP, lin, shP, margossianPermEquiv]
    · rw [← margossianPair_snd_eq_swap_fst, hpair_sh j i, Nat.add_comm]
    · rw [hpair_sh i j]
  rw [heq]
  exact ((margossianPermEquiv he).bijective.prodMap (margossianPermEquiv he).bijective).comp
    (hlin_inv.bijective.comp ((bijective_rightDiagCol _).prodMap (bijective_rightDiagCol _)))

private lemma sum_margossianPair_fst_row {m : ℕ} (hm : 0 < m) (i : Fin (4 * m)) :
    ∑ j : Fin (4 * m), margossianPerm (4 * m) (margossianPair (4 * m) i j).1 =
      (4 * m) * (4 * m - 1) / 2 := by
  let f : Fin (4 * m) → Fin (4 * m) := fun j ↦
    ⟨(1 * j.1 + ((2 * m) * (i.1 + 1) + 1)) % (4 * m), Nat.mod_lt _ (by omega)⟩
  have heq : ∀ j : Fin (4 * m), (margossianPair (4 * m) i j).1 = (f j).1 := fun j ↦ by
    dsimp [f]; rw [margossianPair_apply, show (4 * m) / 2 = 2 * m by omega]; dsimp; congr 1; ring
  simp_rw [heq]
  exact sum_margossianPerm_of_bijective ⟨2 * m, by ring⟩
    (bijective_affine_of_sq_mod_one (by omega) (by rw [one_mul]))

private lemma sum_margossianPair_snd_row {m : ℕ} (hm : 0 < m) (i : Fin (4 * m)) :
    ∑ j : Fin (4 * m), margossianPerm (4 * m) (margossianPair (4 * m) i j).2 =
      (4 * m) * (4 * m - 1) / 2 := by
  let n := 4 * m
  have hn : 0 < n := by omega
  have he : Even n := ⟨2 * m, by dsimp [n]; ring⟩
  let sh : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (rightDiagCol ⟨1 % n, Nat.mod_lt _ hn⟩) (bijective_rightDiagCol _)
  have hsh_sum := Equiv.sum_comp sh (fun j ↦ margossianPerm n (margossianPair n i j).2)
  have hshift : ∀ j : Fin n, (margossianPair n i (sh j)).2 =
      ((margossianPair n i j).2 + n / 2) % n := fun j ↦ by
    have hj1 : ((sh j).1 + 1) % n = (j.1 + 2) % n := by
      have hv : (sh j).1 = (j.1 + 1) % n := by
        change (j.1 + 1 % n) % n = (j.1 + 1) % n; rw [Nat.add_mod_mod]
      rw [hv, Nat.mod_add_mod, Nat.add_assoc]
    rw [margossianPair_apply, margossianPair_apply, show n / 2 = 2 * m by dsimp [n]; omega]; dsimp
    rw [add_mul_mod_congr hj1,
      show (i.1 + 1) + (2 * m) * (j.1 + 2) = ((i.1 + 1) + (2 * m) * (j.1 + 1)) + 2 * m by ring,
      Nat.mod_add_mod]
  have hadd : (∑ j : Fin n, margossianPerm n (margossianPair n i j).2) +
      (∑ j : Fin n, margossianPerm n (margossianPair n i (sh j)).2) = ∑ _j : Fin n, (n - 1) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    rw [hshift j]; exact margossianPerm_add_half he (Nat.mod_lt _ hn)
  rw [hsh_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
  dsimp [n] at hadd
  have : (4 * m) * (4 * m - 1) = 2 * (2 * m * (4 * m - 1)) := by ring
  omega

private lemma combine_margossian_line_sum {m : ℕ} (hm : 0 < m) {f g : Fin (4 * m) → ℕ}
    (hf : ∑ i : Fin (4 * m), f i = (4 * m) * (4 * m - 1) / 2)
    (hg : ∑ i : Fin (4 * m), g i = (4 * m) * (4 * m - 1) / 2) :
    ∑ i : Fin (4 * m), (((4 * m) * f i + g i + 1 : ℕ) : ℤ) =
      (((4 * m) * ((4 * m) ^ 2 + 1) / 2 : ℕ) : ℤ) := by
  have hnat : ∑ i : Fin (4 * m), ((4 * m) * f i + g i + 1) = (4 * m) * ((4 * m) ^ 2 + 1) / 2 := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hf, hg, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hd1 : (4 * m) * (4 * m - 1) / 2 = 2 * m * (4 * m - 1) := by
      have : (4 * m) * (4 * m - 1) = 2 * (2 * m * (4 * m - 1)) := by ring
      omega
    have hd2 : (4 * m) * ((4 * m) ^ 2 + 1) / 2 = 2 * m * (16 * m ^ 2 + 1) := by
      have : (4 * m) * ((4 * m) ^ 2 + 1) = 2 * (2 * m * (16 * m ^ 2 + 1)) := by ring
      omega
    rw [hd1, hd2]; zify [show 1 ≤ 4 * m by omega]; ring
  rw [← Nat.cast_sum, hnat]

/-- For every positive doubly-even integer `n` (`0 < n` and `4 ∣ n`), `margossianSquare n` is a
Margossian magic square of order `n`. -/
theorem isMargossianMagicSquare_margossianSquare {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    IsMargossianMagicSquare n (margossianSquare n) := by
  rcases h4 with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have he : Even (4 * m) := ⟨2 * m, by ring⟩
  have h2m : (4 * m) / 2 = 2 * m := by omega
  have hrow : ∀ i : Fin (4 * m), ∑ j : Fin (4 * m), margossianSquare (4 * m) i j =
      (((4 * m) * ((4 * m) ^ 2 + 1) / 2 : ℕ) : ℤ) := fun i ↦ by
    simp_rw [margossianSquare_apply]
    exact combine_margossian_line_sum hm (sum_margossianPair_fst_row hm i)
      (sum_margossianPair_snd_row hm i)
  have hcol : ∀ j : Fin (4 * m), ∑ i : Fin (4 * m), margossianSquare (4 * m) i j =
      (((4 * m) * ((4 * m) ^ 2 + 1) / 2 : ℕ) : ℤ) := fun j ↦ by
    simp_rw [margossianSquare_apply, margossianPair_snd_eq_swap_fst (4 * m) _ j,
      ← margossianPair_snd_eq_swap_fst (4 * m) j _]
    exact combine_margossian_line_sum hm (sum_margossianPair_snd_row hm j)
      (sum_margossianPair_fst_row hm j)
  have hsq_plus : ((2 * m + 1) * (2 * m + 1)) % (4 * m) = 1 % (4 * m) := by
    rw [show (2 * m + 1) * (2 * m + 1) = 1 + (4 * m) * (m + 1) by ring, Nat.add_mul_mod_self_left]
  have hsq_minus : ((2 * m - 1) * (2 * m - 1)) % (4 * m) = 1 % (4 * m) := by
    have : (2 * m - 1) * (2 * m - 1) = 1 + (4 * m) * (m - 1) := by
      zify [show 1 ≤ 2 * m by omega, show 1 ≤ m by omega]; ring
    rw [this, Nat.add_mul_mod_self_left]
  have hrdiag : ∀ c : Fin (4 * m),
      ∑ i : Fin (4 * m), margossianSquare (4 * m) i (rightDiagCol c i) =
        (((4 * m) * ((4 * m) ^ 2 + 1) / 2 : ℕ) : ℤ) := fun c ↦ by
    simp_rw [margossianSquare_apply]
    refine combine_margossian_line_sum hm ?_ ?_
    · let f₁ : Fin (4 * m) → Fin (4 * m) := fun i ↦
        ⟨((2 * m + 1) * i.1 + (2 * m + c.1 + 1)) % (4 * m), Nat.mod_lt _ hn⟩
      have heq : ∀ i : Fin (4 * m),
          (margossianPair (4 * m) i (rightDiagCol c i)).1 = (f₁ i).1 := fun i ↦ by
        dsimp [f₁]; rw [margossianPair_apply, h2m, val_rightDiagCol]; dsimp
        have hmod := add_mul_mod_congr (a := (2 * m) * (i.1 + 1)) (k := 1)
          (Nat.mod_add_mod (i.1 + c.1) (4 * m) 1)
        simp only [one_mul] at hmod; rw [hmod]; congr 1; ring
      simp_rw [heq]
      exact sum_margossianPerm_of_bijective he (bijective_affine_of_sq_mod_one hn hsq_plus)
    · let f₂ : Fin (4 * m) → Fin (4 * m) := fun i ↦
        ⟨((2 * m + 1) * i.1 + (2 * m * (c.1 + 1) + 1)) % (4 * m), Nat.mod_lt _ hn⟩
      have heq : ∀ i : Fin (4 * m),
          (margossianPair (4 * m) i (rightDiagCol c i)).2 = (f₂ i).1 := fun i ↦ by
        dsimp [f₂]; rw [margossianPair_apply, h2m, val_rightDiagCol]; dsimp
        rw [add_mul_mod_congr (Nat.mod_add_mod (i.1 + c.1) (4 * m) 1)]; congr 1; ring
      simp_rw [heq]
      exact sum_margossianPerm_of_bijective he (bijective_affine_of_sq_mod_one hn hsq_plus)
  have hldiag : ∀ c : Fin (4 * m),
      ∑ i : Fin (4 * m), margossianSquare (4 * m) i (leftDiagCol c i) =
        (((4 * m) * ((4 * m) ^ 2 + 1) / 2 : ℕ) : ℤ) := fun c ↦ by
    simp_rw [margossianSquare_apply]
    refine combine_margossian_line_sum hm ?_ ?_
    · let g₁ : Fin (4 * m) → Fin (4 * m) := fun i ↦
        ⟨((2 * m - 1) * i.1 + (2 * m + c.1 + 4 * m - 1)) % (4 * m), Nat.mod_lt _ hn⟩
      have heq : ∀ i : Fin (4 * m),
          (margossianPair (4 * m) i (leftDiagCol c i)).1 = (g₁ i).1 := fun i ↦ by
        have := i.isLt; dsimp [g₁]; rw [margossianPair_apply, h2m, val_leftDiagCol]; dsimp
        have hmod := add_mul_mod_congr (a := (2 * m) * (i.1 + 1)) (k := 1)
          (Nat.mod_add_mod (c.1 + 2 * (4 * m) - 2 - i.1) (4 * m) 1)
        simp only [one_mul] at hmod
        have halg : (2 * m) * (i.1 + 1) + (c.1 + 8 * m - 1 - i.1) =
            ((2 * m - 1) * i.1 + (2 * m + c.1 + 4 * m - 1)) + 4 * m := by
          zify [show 1 ≤ 2 * m by omega, show 1 ≤ c.1 + 8 * m by omega,
            show i.1 ≤ c.1 + 8 * m - 1 by omega, show 1 ≤ 2 * m + c.1 + 4 * m by omega]; ring
        rw [hmod, show c.1 + 2 * (4 * m) - 2 - i.1 + 1 = c.1 + 8 * m - 1 - i.1 by omega, halg,
          Nat.add_mod_right]
      simp_rw [heq]
      exact sum_margossianPerm_of_bijective he (bijective_affine_of_sq_mod_one hn hsq_minus)
    · let g₂ : Fin (4 * m) → Fin (4 * m) := fun i ↦
        ⟨((2 * m + 1) * i.1 + (2 * m * c.1 + 2 * m + 1)) % (4 * m), Nat.mod_lt _ hn⟩
      have heq : ∀ i : Fin (4 * m),
          (margossianPair (4 * m) i (leftDiagCol c i)).2 = (g₂ i).1 := fun i ↦ by
        have := i.isLt; dsimp [g₂]; rw [margossianPair_apply, h2m, val_leftDiagCol]; dsimp
        have halg : (i.1 + 1) + (2 * m) * (c.1 + 8 * m - 1 - i.1) =
            ((2 * m + 1) * i.1 + (2 * m * c.1 + 2 * m + 1)) + (4 * m) * (4 * m - 1 - i.1) := by
          zify [show 1 ≤ c.1 + 8 * m by omega, show i.1 ≤ c.1 + 8 * m - 1 by omega,
            show 1 ≤ 4 * m by omega, show i.1 ≤ 4 * m - 1 by omega]; ring
        rw [add_mul_mod_congr (Nat.mod_add_mod (c.1 + 2 * (4 * m) - 2 - i.1) (4 * m) 1),
          show c.1 + 2 * (4 * m) - 2 - i.1 + 1 = c.1 + 8 * m - 1 - i.1 by omega, halg,
          Nat.add_mul_mod_self_left]
      simp_rw [heq]
      exact sum_margossianPerm_of_bijective he (bijective_affine_of_sq_mod_one hn hsq_plus)
  have hentries : matrixEntries (margossianSquare (4 * m)) = Icc (1 : ℤ) ((4 * m) ^ 2 : ℤ) := by
    have hbij := bijective_margossianEncoded hm
    ext z; simp only [mem_matrixEntries, mem_Icc, margossianSquare_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, j, rfl⟩
      have hu := margossianPerm_lt he (Nat.mod_lt ((4 * m / 2) * (i.1 + 1) + (j.1 + 1)) hn)
      have hv := margossianPerm_lt he (Nat.mod_lt ((i.1 + 1) + (4 * m / 2) * (j.1 + 1)) hn)
      have hle : (4 * m) * margossianPerm (4 * m) (margossianPair (4 * m) i j).1 +
          margossianPerm (4 * m) (margossianPair (4 * m) i j).2 + 1 ≤ (4 * m) ^ 2 := by
        rw [margossianPair_apply]; dsimp; nlinarith
      exact ⟨by exact_mod_cast Nat.le_add_left 1 _, by exact_mod_cast hle⟩
    · rintro ⟨hz₁, hz₂⟩
      let w : ℕ := (z - 1).toNat
      have hw_lt : w < (4 * m) * (4 * m) :=
        (Int.toNat_lt (by omega)).mpr (by push_cast; linarith)
      let u : Fin (4 * m) := ⟨w / (4 * m), by
        by_contra hge
        have := Nat.mul_le_mul_left (4 * m) (show 4 * m ≤ w / (4 * m) by omega)
        have := Nat.div_add_mod w (4 * m); omega⟩
      obtain ⟨⟨i, j⟩, hij⟩ := hbij.2 (u, ⟨w % (4 * m), Nat.mod_lt _ hn⟩)
      have hu_eq : margossianPerm (4 * m) (margossianPair (4 * m) i j).1 = w / (4 * m) :=
        congrArg (fun p ↦ p.1.1) hij
      have hv_eq : margossianPerm (4 * m) (margossianPair (4 * m) i j).2 = w % (4 * m) :=
        congrArg (fun p ↦ p.2.1) hij
      refine ⟨i, j, ?_⟩
      rw [hu_eq, hv_eq, Nat.div_add_mod, show ((w + 1 : ℕ) : ℤ) = z by dsimp [w]; omega]
  have hmagic : IsMagicSquare (4 * m) (((4 * m) * ((4 * m) ^ 2 + 1) / 2 : ℕ) : ℤ)
      (margossianSquare (4 * m)) :=
    ⟨hn, hrow, hcol, by simpa using hrdiag ⟨0, hn⟩,
      by simpa [leftDiagCol_mk_one (by omega : 1 < 4 * m)] using hldiag ⟨1, by omega⟩⟩
  have hp_conj : ∀ i j : Fin (4 * m),
      (margossianPair (4 * m) (conjugateIdx i) (conjugateIdx j)).2 =
        ((margossianPair (4 * m) i j).2 + (4 * m) / 2) % (4 * m) := fun i j ↦ by
    have hci : ((conjugateIdx i).1 + 1) % (4 * m) = (i.1 + 2 * m + 1) % (4 * m) := by
      rw [val_conjugateIdx, h2m, Nat.mod_add_mod]
    have hcj : ((conjugateIdx j).1 + 1) % (4 * m) = (j.1 + 2 * m + 1) % (4 * m) := by
      rw [val_conjugateIdx, h2m, Nat.mod_add_mod]
    rw [margossianPair_apply, margossianPair_apply, h2m]; dsimp
    rw [Nat.add_mod, Nat.mul_mod (2 * m), hci, hcj, ← Nat.mul_mod (2 * m), ← Nat.add_mod,
      show (i.1 + 2 * m + 1) + (2 * m) * (j.1 + 2 * m + 1) =
        ((i.1 + 1) + (2 * m) * (j.1 + 1) + 2 * m) + (4 * m) * m by ring,
      Nat.add_mul_mod_self_left, Nat.mod_add_mod]
  have hconj : ∀ i j : Fin (4 * m),
      margossianSquare (4 * m) i j +
        margossianSquare (4 * m) (conjugateIdx i) (conjugateIdx j) =
        ((4 * m : ℕ) : ℤ) ^ 2 + 1 := fun i j ↦ by
    have hp₁ : (margossianPair (4 * m) (conjugateIdx i) (conjugateIdx j)).1 =
        ((margossianPair (4 * m) i j).1 + (4 * m) / 2) % (4 * m) := by
      rw [← margossianPair_snd_eq_swap_fst, hp_conj j i, margossianPair_snd_eq_swap_fst]
    rw [margossianSquare_apply, margossianSquare_apply, hp₁, hp_conj i j]
    have hs₁ := margossianPerm_add_half he (n := 4 * m)
      (x := (margossianPair (4 * m) i j).1) (by rw [margossianPair_apply]; exact Nat.mod_lt _ hn)
    have hs₂ := margossianPerm_add_half he (n := 4 * m)
      (x := (margossianPair (4 * m) i j).2) (by rw [margossianPair_apply]; exact Nat.mod_lt _ hn)
    have hnat : ((4 * m) * margossianPerm (4 * m) (margossianPair (4 * m) i j).1 +
          margossianPerm (4 * m) (margossianPair (4 * m) i j).2 + 1) +
        ((4 * m) * margossianPerm (4 * m)
            (((margossianPair (4 * m) i j).1 + (4 * m) / 2) % (4 * m)) +
          margossianPerm (4 * m)
            (((margossianPair (4 * m) i j).2 + (4 * m) / 2) % (4 * m)) + 1) =
        (4 * m) ^ 2 + 1 := by
      calc _ = (4 * m) * (margossianPerm (4 * m) (margossianPair (4 * m) i j).1 +
            margossianPerm (4 * m) (((margossianPair (4 * m) i j).1 + (4 * m) / 2) % (4 * m))) +
          (margossianPerm (4 * m) (margossianPair (4 * m) i j).2 +
            margossianPerm (4 * m) (((margossianPair (4 * m) i j).2 + (4 * m) / 2) % (4 * m))) +
          2 := by ring
        _ = (4 * m) * (4 * m - 1) + (4 * m - 1) + 2 := by rw [hs₁, hs₂]
        _ = (4 * m) ^ 2 + 1 := by zify [show 1 ≤ 4 * m by omega]; ring
    exact_mod_cast hnat
  exact ⟨he, ⟨⟨hn, hentries, ⟨_, hmagic⟩⟩, hrdiag, hldiag⟩, hconj⟩

/-- There exists a Margossian magic square of order `n` for every positive doubly-even integer
`n`. -/
theorem exists_isMargossianMagicSquare {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, IsMargossianMagicSquare n M :=
  ⟨margossianSquare n, isMargossianMagicSquare_margossianSquare hn h4⟩

end Papers.arxiv_2412_15685
