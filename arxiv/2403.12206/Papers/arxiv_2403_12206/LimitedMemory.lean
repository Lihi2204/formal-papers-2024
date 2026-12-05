module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J. Brust, "Useful Compact
   Representations for Data-Fitting", arXiv:2403.12206, https://arxiv.org/abs/2403.12206.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2403_12206.Defs

/-!
# Limited-Memory Column and Matrix-Product Updating

Bounded-memory column-buffer updates and incremental cross-Gram matrix-product updates for
compact quasi-Newton representations over finite-dimensional real Euclidean space under standard
Lean axioms.

## Main declarations

* **First-column and first-row removal operators**: `dropFirstCol` (`dropFirstCol_colMatrix`,
  `mul_dropFirstCol`), `dropFirstRow` (`transpose_dropFirstCol`, `transpose_dropFirstRow`,
  `dropFirstRow_mul`), and `dropFirstRowCol` (`dropFirstRowCol_eq_dropFirstRow_dropFirstCol`,
  `dropFirstRowCol_mul`, `dropFirstRowCol_diagPart`, `dropFirstRowCol_upperPart`,
  `dropFirstRowCol_strictLowerPart`, `isUpperTriangular_dropFirstRowCol`,
  `isSymm_dropFirstRowCol`).
* **Limited-memory column updates and sliding-window trace**: `colUpdateGrow`
  (`colUpdateGrow_colMatrix`), `colUpdateSlide` (`colUpdateSlide_colMatrix`,
  `dropFirstCol_colUpdateGrow`), `lmWindowLen`, and `lmColHistory` (`lmColHistory_apply`,
  `lmColHistory_apply_of_le`, `lmColHistory_apply_of_ge`, `lmColHistory_eq_colMatrix_of_le`,
  `lmColHistory_eq_colMatrix_of_ge`).
* **Incremental product updates and structural specializations**: `borderMatrix`
  (`transpose_borderMatrix`, `diagPart_borderMatrix`, `upperPart_borderMatrix`,
  `strictLowerPart_borderMatrix`, `det_borderMatrix_of_isUpperTriangular`), `prodUpdateGrow`
  (`prodUpdateGrow_eq_mul`), `prodUpdateSlide` (`prodUpdateSlide_eq_mul`), symmetric product
  reuse (`vecMul_dropFirstCol_eq_transpose_mulVec`, `prodUpdateSlide_self_eq_borderMatrix`,
  `isSymm_prodUpdateSlide_self`), diagonal/upper/strict-lower updates
  (`prodUpdateGrow_diagPart`, `prodUpdateSlide_diagPart`, `prodUpdateGrow_upperPart`,
  `prodUpdateSlide_upperPart`, `prodUpdateGrow_upperPart_mul`, `prodUpdateSlide_upperPart_mul`,
  `prodUpdateGrow_strictLowerPart`, `prodUpdateSlide_strictLowerPart`), and the multi-step
  product buffer trace `lmProdHistory` (`lmProdHistory_eq_mul`).
* **Fourth-argument sensitivity of upper-triangular updates**:
  `prodUpdateGrow_upperPart_zero_fourth_ne`, `prodUpdateSlide_upperPart_zero_fourth_ne`,
  `det_prodUpdateGrow_upperPart_zero_fourth`, `det_prodUpdateSlide_upperPart_zero_fourth`, and
  `exists_finTwo_prodUpdate_upperPart_zero_fourth_counterexample`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.12206v2`):
* `\label{sec:notation}` (lines 157–158) and `\label{sec:lm}` (lines 814–815, 858–859, 873):
  `dropFirstCol` ($\underline{S}$), `dropFirstRow` ($\overline{A}$), and `dropFirstRowCol`
  ($\underline{\overline{A}}$).
* `\label{sec:compact}` (line 246), discussion after `\label{thm:compH}` (line 557), and
  `\label{sec:lm}` (lines 816–825): `colUpdateGrow`, `colUpdateSlide`, `lmWindowLen`, and
  `lmColHistory` storing the $l$ most recent vectors $\{x_{k - l}, \dots, x_{k - 1}\}$ once
  $l \le k$.
* `\label{sec:lm}` (lines 856–928): `borderMatrix`, `prodUpdateGrow`, `prodUpdateSlide`,
  `prodUpdateGrow_eq_mul`, `prodUpdateSlide_eq_mul`, `vecMul_dropFirstCol_eq_transpose_mulVec`,
  `isSymm_prodUpdateSlide_self`, `prodUpdateGrow_diagPart`, `prodUpdateSlide_diagPart`,
  `prodUpdateGrow_upperPart`, `prodUpdateSlide_upperPart`, `prodUpdateGrow_strictLowerPart`,
  `prodUpdateSlide_strictLowerPart`, and `lmProdHistory_eq_mul`.

## Formalization Notes

In `\label{sec:lm}` (`arXiv:2403.12206v2`, `main.tex` line 926), the inline formula for updating
the upper-triangular factor $R_k$ is printed as $\mathrm{prodUpdate}(R_k, S_k, 0, 0, y_k)$.
Passing $0$ in the fourth argument sets the bottom-right corner entry to $0^T y_k = 0$ rather
than $s_k^T y_k$, making the updated upper-triangular matrix singular whenever $s_k^T y_k \ne 0$
(`prodUpdateGrow_upperPart_zero_fourth_ne`, `prodUpdateSlide_upperPart_zero_fourth_ne`,
`det_prodUpdateSlide_upperPart_zero_fourth`, and
`exists_finTwo_prodUpdate_upperPart_zero_fourth_counterexample`). Retaining $s_k$ in the fourth
slot, $\mathrm{prodUpdate}(R_k, S_k, 0, s_k, y_k)$, produces the exact updated upper-triangular
factor (`prodUpdateGrow_upperPart_mul`, `prodUpdateSlide_upperPart_mul`).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2403_12206

/-! ### First-Column and First-Row Removal Operators -/

/-- Matrix obtained from `S` by removing its first column (`(i, j) ↦ S i j.succ`). -/
def dropFirstCol {m n : ℕ} (S : Matrix (Fin m) (Fin (n + 1)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  S.submatrix id Fin.succ

/-- Definitional unfolding of `dropFirstCol`. -/
theorem dropFirstCol_def {m n : ℕ} (S : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    dropFirstCol S = S.submatrix id Fin.succ := rfl

@[simp, grind =]
theorem dropFirstCol_apply {m n : ℕ} (S : Matrix (Fin m) (Fin (n + 1)) ℝ) (i : Fin m)
    (j : Fin n) :
    dropFirstCol S i j = S i j.succ := rfl

@[simp]
theorem dropFirstCol_zero {m n : ℕ} :
    dropFirstCol (0 : Matrix (Fin m) (Fin (n + 1)) ℝ) = 0 := by
  ext i j
  simp

/-- Removing the first column of `colMatrix x` shifts the column sequence by `Fin.succ`. -/
theorem dropFirstCol_colMatrix {d n : ℕ} (x : Fin (n + 1) → Fin d → ℝ) :
    dropFirstCol (colMatrix x) = colMatrix (x ∘ Fin.succ) := by
  ext p j
  simp

/-- Left matrix multiplication commutes with `dropFirstCol`. -/
theorem mul_dropFirstCol {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    A * dropFirstCol S = dropFirstCol (A * S) := by
  ext i j
  simp [Matrix.mul_apply]

/-- Matrix obtained from `A` by removing its first row (`(i, j) ↦ A i.succ j`). -/
def dropFirstRow {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  A.submatrix Fin.succ id

/-- Definitional unfolding of `dropFirstRow`. -/
theorem dropFirstRow_def {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    dropFirstRow A = A.submatrix Fin.succ id := rfl

@[simp, grind =]
theorem dropFirstRow_apply {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℝ) (i : Fin m)
    (j : Fin n) :
    dropFirstRow A i j = A i.succ j := rfl

@[simp]
theorem dropFirstRow_zero {m n : ℕ} :
    dropFirstRow (0 : Matrix (Fin (m + 1)) (Fin n) ℝ) = 0 := by
  ext i j
  simp

/-- Transposing `dropFirstCol S` yields `dropFirstRow Sᵀ`. -/
theorem transpose_dropFirstCol {m n : ℕ} (S : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    (dropFirstCol S)ᵀ = dropFirstRow Sᵀ := by
  ext i j
  rfl

/-- Transposing `dropFirstRow A` yields `dropFirstCol Aᵀ`. -/
theorem transpose_dropFirstRow {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℝ) :
    (dropFirstRow A)ᵀ = dropFirstCol Aᵀ := by
  ext i j
  rfl

/-- Right matrix multiplication commutes with `dropFirstRow`. -/
theorem dropFirstRow_mul {m n k : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    dropFirstRow (A * B) = dropFirstRow A * B := by
  ext i j
  simp [Matrix.mul_apply]

/-- Trailing `n × n` principal submatrix obtained by removing the first row and first column
of `A` (`(i, j) ↦ A i.succ j.succ`). -/
def dropFirstRowCol {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  dropFirstCol (dropFirstRow A)

/-- Definitional unfolding of `dropFirstRowCol`. -/
theorem dropFirstRowCol_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    dropFirstRowCol A = dropFirstCol (dropFirstRow A) := rfl

@[simp, grind =]
theorem dropFirstRowCol_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    dropFirstRowCol A i j = A i.succ j.succ := rfl

@[simp]
theorem dropFirstRowCol_zero {n : ℕ} :
    dropFirstRowCol (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 0 := by
  ext i j
  simp

/-- Removing the first row and first column commutes in order. -/
theorem dropFirstRowCol_eq_dropFirstRow_dropFirstCol {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    dropFirstRowCol A = dropFirstRow (dropFirstCol A) := by
  ext i j
  rfl

/-- `dropFirstRowCol` commutes with matrix transposition. -/
theorem transpose_dropFirstRowCol {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (dropFirstRowCol A)ᵀ = dropFirstRowCol Aᵀ := by
  ext i j
  rfl

/-- Trailing principal submatrix of a cross-Gram product `Sᵀ * Y` equals the cross-Gram product
of `dropFirstCol S` and `dropFirstCol Y`. -/
theorem dropFirstRowCol_mul {d n : ℕ} (S Y : Matrix (Fin d) (Fin (n + 1)) ℝ) :
    dropFirstRowCol (Sᵀ * Y) = (dropFirstCol S)ᵀ * dropFirstCol Y := by
  ext i j
  simp [Matrix.mul_apply]

/-- `dropFirstRowCol` shifts both sequence arguments of `gramMatrix` by `Fin.succ`. -/
theorem dropFirstRowCol_gramMatrix {d n : ℕ} (x y : Fin (n + 1) → Fin d → ℝ) :
    dropFirstRowCol (gramMatrix x y) = gramMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) := by
  ext i j
  simp

/-- `dropFirstRowCol` commutes with `diagPart`. -/
theorem dropFirstRowCol_diagPart {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    dropFirstRowCol (diagPart A) = diagPart (dropFirstRowCol A) := by
  ext i j
  simp [Fin.succ_inj]

/-- `dropFirstRowCol` commutes with `upperPart`. -/
theorem dropFirstRowCol_upperPart {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    dropFirstRowCol (upperPart A) = upperPart (dropFirstRowCol A) := by
  ext i j
  simp [Fin.succ_le_succ_iff]

/-- `dropFirstRowCol` commutes with `strictLowerPart`. -/
theorem dropFirstRowCol_strictLowerPart {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    dropFirstRowCol (strictLowerPart A) = strictLowerPart (dropFirstRowCol A) := by
  ext i j
  simp [Fin.succ_lt_succ_iff]

/-- `dropFirstRowCol` preserves upper triangularity (`Matrix.IsUpperTriangular`). -/
theorem isUpperTriangular_dropFirstRowCol {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsUpperTriangular) :
    (dropFirstRowCol A).IsUpperTriangular :=
  fun _ _ hij ↦ hA (Fin.succ_lt_succ_iff.mpr hij)

/-- `dropFirstRowCol` preserves matrix symmetry (`Matrix.IsSymm`). -/
theorem isSymm_dropFirstRowCol {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsSymm) :
    (dropFirstRowCol A).IsSymm := by
  rw [Matrix.IsSymm, transpose_dropFirstRowCol, hA.eq]

/-! ### Limited-Memory Column Updates and Bounded-Window History -/

/-- Growing limited-memory column update `[S, s]` appending `s` as the final column. -/
def colUpdateGrow {d k : ℕ} (S : Matrix (Fin d) (Fin k) ℝ) (s : Fin d → ℝ) :
    Matrix (Fin d) (Fin (k + 1)) ℝ :=
  Matrix.of fun p ↦ Fin.snoc (S p) (s p)

/-- Definitional unfolding of `colUpdateGrow`. -/
theorem colUpdateGrow_def {d k : ℕ} (S : Matrix (Fin d) (Fin k) ℝ) (s : Fin d → ℝ) :
    colUpdateGrow S s = Matrix.of fun p ↦ Fin.snoc (S p) (s p) := rfl

@[simp, grind =]
theorem colUpdateGrow_apply_castSucc {d k : ℕ} (S : Matrix (Fin d) (Fin k) ℝ) (s : Fin d → ℝ)
    (p : Fin d) (j : Fin k) :
    colUpdateGrow S s p j.castSucc = S p j := by
  simp [colUpdateGrow_def]

@[simp, grind =]
theorem colUpdateGrow_apply_last {d k : ℕ} (S : Matrix (Fin d) (Fin k) ℝ) (s : Fin d → ℝ)
    (p : Fin d) :
    colUpdateGrow S s p (Fin.last k) = s p := by
  simp [colUpdateGrow_def]

/-- Appending `s` to `colMatrix x` via `colUpdateGrow` equals `colMatrix (Fin.snoc x s)`. -/
theorem colUpdateGrow_colMatrix {d k : ℕ} (x : Fin k → Fin d → ℝ) (s : Fin d → ℝ) :
    colUpdateGrow (colMatrix x) s = colMatrix (Fin.snoc x s) := by
  ext p j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i
    simp

/-- Sliding limited-memory column update `[dropFirstCol S, s]` discarding the oldest column and
appending `s` as the newest column. -/
def colUpdateSlide {d m : ℕ} (S : Matrix (Fin d) (Fin (m + 1)) ℝ) (s : Fin d → ℝ) :
    Matrix (Fin d) (Fin (m + 1)) ℝ :=
  colUpdateGrow (dropFirstCol S) s

/-- Definitional unfolding of `colUpdateSlide`. -/
theorem colUpdateSlide_def {d m : ℕ} (S : Matrix (Fin d) (Fin (m + 1)) ℝ) (s : Fin d → ℝ) :
    colUpdateSlide S s = colUpdateGrow (dropFirstCol S) s := rfl

@[simp, grind =]
theorem colUpdateSlide_apply_castSucc {d m : ℕ} (S : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s : Fin d → ℝ) (p : Fin d) (j : Fin m) :
    colUpdateSlide S s p j.castSucc = S p j.succ := by
  simp [colUpdateSlide_def]

@[simp, grind =]
theorem colUpdateSlide_apply_last {d m : ℕ} (S : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s : Fin d → ℝ) (p : Fin d) :
    colUpdateSlide S s p (Fin.last m) = s p := by
  simp [colUpdateSlide_def]

/-- Sliding update on `colMatrix x` drops `x 0` and appends `s`, yielding
`colMatrix (Fin.snoc (x ∘ Fin.succ) s)`. -/
theorem colUpdateSlide_colMatrix {d m : ℕ} (x : Fin (m + 1) → Fin d → ℝ) (s : Fin d → ℝ) :
    colUpdateSlide (colMatrix x) s = colMatrix (Fin.snoc (x ∘ Fin.succ) s) := by
  rw [colUpdateSlide_def, dropFirstCol_colMatrix, colUpdateGrow_colMatrix]

/-- Dropping the first column after `colUpdateGrow` coincides with `colUpdateSlide`. -/
theorem dropFirstCol_colUpdateGrow {d m : ℕ} (S : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s : Fin d → ℝ) :
    dropFirstCol (colUpdateGrow S s) = colUpdateSlide S s := by
  ext p j
  refine Fin.lastCases ?_ ?_ j
  · have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [dropFirstCol_apply, hlast, colUpdateGrow_apply_last, colUpdateSlide_apply_last]
  · intro i
    have hsucc : i.castSucc.succ = i.succ.castSucc := by ext; simp
    rw [dropFirstCol_apply, hsucc, colUpdateGrow_apply_castSucc, colUpdateSlide_apply_castSucc]

/-- Active limited-memory window size `min k l` after `k` steps with memory parameter `l`. -/
def lmWindowLen (l k : ℕ) : ℕ :=
  min k l

/-- Definitional unfolding of `lmWindowLen`. -/
theorem lmWindowLen_def (l k : ℕ) : lmWindowLen l k = min k l := rfl

@[simp, grind =]
theorem lmWindowLen_zero_right (l : ℕ) : lmWindowLen l 0 = 0 :=
  Nat.zero_min l

@[simp, grind =]
theorem lmWindowLen_zero_left (k : ℕ) : lmWindowLen 0 k = 0 :=
  Nat.min_zero k

/-- In the growing regime `k ≤ l`, `lmWindowLen l k` equals `k`. -/
theorem lmWindowLen_eq_left {l k : ℕ} (h : k ≤ l) : lmWindowLen l k = k :=
  min_eq_left h

/-- In the saturated regime `l ≤ k`, `lmWindowLen l k` equals `l`. -/
theorem lmWindowLen_eq_right {l k : ℕ} (h : l ≤ k) : lmWindowLen l k = l :=
  min_eq_right h

/-- Stepwise increment `lmWindowLen l (k + 1) = lmWindowLen l k + 1` when `k < l`. -/
theorem lmWindowLen_succ_of_lt {l k : ℕ} (h : k < l) :
    lmWindowLen l (k + 1) = lmWindowLen l k + 1 := by
  rw [lmWindowLen_eq_left (Nat.succ_le_of_lt h), lmWindowLen_eq_left h.le]

/-- Stepwise constancy `lmWindowLen l (k + 1) = lmWindowLen l k` when `l ≤ k`. -/
theorem lmWindowLen_succ_of_ge {l k : ℕ} (h : l ≤ k) :
    lmWindowLen l (k + 1) = lmWindowLen l k := by
  rw [lmWindowLen_eq_right (Nat.le_succ_of_le h), lmWindowLen_eq_right h]

/-- Bounded-memory `d × lmWindowLen l k` column history buffer updated recursively over `k : ℕ`
via `colUpdateGrow` while `k < l` and via `colUpdateSlide` once `l ≤ k`. -/
def lmColHistory (d l : ℕ) (x : ℕ → Fin d → ℝ) :
    (k : ℕ) → Matrix (Fin d) (Fin (lmWindowLen l k)) ℝ
  | 0 => 0
  | k + 1 =>
    if hkl : k < l then
      (colUpdateGrow (lmColHistory d l x k) (x k)).submatrix id
        (finCongr (lmWindowLen_succ_of_lt hkl))
    else
      match l, hkl with
      | 0, _ => 0
      | m + 1, hkl =>
        have hge : m + 1 ≤ k := Nat.le_of_not_lt hkl
        (colUpdateSlide
          ((lmColHistory d (m + 1) x k).submatrix id (finCongr (lmWindowLen_eq_right hge).symm))
          (x k)).submatrix id
          (finCongr (lmWindowLen_eq_right (Nat.le_succ_of_le hge)))

/-- Definitional unfolding of `lmColHistory` at `k = 0`. -/
theorem lmColHistory_def_zero (d l : ℕ) (x : ℕ → Fin d → ℝ) :
    lmColHistory d l x 0 = 0 := rfl

@[simp]
theorem lmColHistory_zero (d l : ℕ) (x : ℕ → Fin d → ℝ) :
    lmColHistory d l x 0 = 0 := rfl

/-- Stepwise unfolding of `lmColHistory` in the growing regime `k < l` via `colUpdateGrow`. -/
theorem lmColHistory_succ_of_lt (d : ℕ) {l k : ℕ} (x : ℕ → Fin d → ℝ) (hkl : k < l) :
    lmColHistory d l x (k + 1) =
      (colUpdateGrow (lmColHistory d l x k) (x k)).submatrix id
        (finCongr (lmWindowLen_succ_of_lt hkl)) := by
  simp [lmColHistory, hkl]

/-- Stepwise unfolding of `lmColHistory` in the sliding regime `m + 1 ≤ k` via
`colUpdateSlide`. -/
theorem lmColHistory_succ_of_ge (d m : ℕ) {k : ℕ} (x : ℕ → Fin d → ℝ) (hge : m + 1 ≤ k) :
    lmColHistory d (m + 1) x (k + 1) =
      (colUpdateSlide
        ((lmColHistory d (m + 1) x k).submatrix id (finCongr (lmWindowLen_eq_right hge).symm))
        (x k)).submatrix id
        (finCongr (lmWindowLen_eq_right (Nat.le_succ_of_le hge))) := by
  have hnot : ¬ k < m + 1 := not_lt.mpr hge
  simp [lmColHistory, hnot]

/-- Unified entry formula for `lmColHistory`: for every memory cap `l` and step `k`, column `j`
stores `x (k - lmWindowLen l k + j.1)`. -/
@[simp, grind =]
theorem lmColHistory_apply (d l : ℕ) (x : ℕ → Fin d → ℝ) (k : ℕ) (p : Fin d)
    (j : Fin (lmWindowLen l k)) :
    lmColHistory d l x k p j = x (k - lmWindowLen l k + j.1) p := by
  induction k with
  | zero =>
    exact False.elim (Nat.not_lt_zero j.1 (by simpa [lmWindowLen_zero_right] using j.2))
  | succ k ih =>
    by_cases hkl : k < l
    · rw [lmColHistory_succ_of_lt d x hkl, Matrix.submatrix_apply, id_eq]
      have hlen_prev : lmWindowLen l k = k := lmWindowLen_eq_left hkl.le
      have hlen_next : lmWindowLen l (k + 1) = k + 1 :=
        lmWindowLen_eq_left (Nat.succ_le_of_lt hkl)
      refine @Fin.lastCases (lmWindowLen l k)
        (fun q ↦ q.1 = j.1 →
          colUpdateGrow (lmColHistory d l x k) (x k) p q =
            x (k + 1 - lmWindowLen l (k + 1) + j.1) p)
        ?_ ?_ (finCongr (lmWindowLen_succ_of_lt hkl) j) rfl
      · intro hq
        rw [colUpdateGrow_apply_last]
        refine congr_arg (fun n ↦ x n p) ?_
        rw [Fin.val_last] at hq
        omega
      · intro i hq
        rw [colUpdateGrow_apply_castSucc, ih i]
        refine congr_arg (fun n ↦ x n p) ?_
        rw [Fin.val_castSucc] at hq
        omega
    · cases l with
      | zero =>
        exact False.elim (Nat.not_lt_zero j.1 (by simpa [lmWindowLen_zero_left] using j.2))
      | succ m =>
        have hge : m + 1 ≤ k := Nat.le_of_not_lt hkl
        rw [lmColHistory_succ_of_ge d m x hge, Matrix.submatrix_apply, id_eq]
        have hlen_prev : lmWindowLen (m + 1) k = m + 1 := lmWindowLen_eq_right hge
        have hlen_next : lmWindowLen (m + 1) (k + 1) = m + 1 :=
          lmWindowLen_eq_right (Nat.le_succ_of_le hge)
        refine @Fin.lastCases m
          (fun q ↦ q.1 = j.1 →
            colUpdateSlide
              ((lmColHistory d (m + 1) x k).submatrix id
                (finCongr (lmWindowLen_eq_right hge).symm))
              (x k) p q =
              x (k + 1 - lmWindowLen (m + 1) (k + 1) + j.1) p)
          ?_ ?_ (finCongr (lmWindowLen_eq_right (Nat.le_succ_of_le hge)) j) rfl
        · intro hq
          rw [colUpdateSlide_apply_last]
          refine congr_arg (fun n ↦ x n p) ?_
          rw [Fin.val_last] at hq
          omega
        · intro i hq
          rw [colUpdateSlide_apply_castSucc, Matrix.submatrix_apply, id_eq, ih]
          refine congr_arg (fun n ↦ x n p) ?_
          have hisucc : (finCongr (lmWindowLen_eq_right hge).symm i.succ).1 = i.1 + 1 := rfl
          rw [Fin.val_castSucc] at hq
          omega

/-- In the growing regime `k ≤ l`, column `j` of `lmColHistory d l x k` equals `x j.1`. -/
theorem lmColHistory_apply_of_le {d l k : ℕ} (x : ℕ → Fin d → ℝ) (hkl : k ≤ l) (p : Fin d)
    (j : Fin (lmWindowLen l k)) :
    lmColHistory d l x k p j = x j.1 p := by
  rw [lmColHistory_apply]
  refine congr_arg (fun n ↦ x n p) ?_
  have hlen := lmWindowLen_eq_left hkl
  omega

/-- In the saturated regime `l ≤ k`, column `j` of `lmColHistory d l x k` equals
`x (k - l + j.1)`, storing the `l` most recent vectors `{x_{k - l}, …, x_{k - 1}}`. -/
theorem lmColHistory_apply_of_ge {d l k : ℕ} (x : ℕ → Fin d → ℝ) (hlk : l ≤ k) (p : Fin d)
    (j : Fin (lmWindowLen l k)) :
    lmColHistory d l x k p j = x (k - l + j.1) p := by
  rw [lmColHistory_apply]
  refine congr_arg (fun n ↦ x n p) ?_
  have hlen := lmWindowLen_eq_right hlk
  omega

/-- Matrix-level form of `lmColHistory` when `k ≤ l`: reindexing columns along `lmWindowLen l k = k`
recovers `colMatrix (fun j : Fin k ↦ x j.1)`. -/
theorem lmColHistory_eq_colMatrix_of_le {d l k : ℕ} (x : ℕ → Fin d → ℝ) (hkl : k ≤ l) :
    (lmColHistory d l x k).submatrix id (finCongr (lmWindowLen_eq_left hkl).symm) =
      colMatrix (fun j : Fin k ↦ x j.1) := by
  ext p j
  rw [Matrix.submatrix_apply, id_eq, lmColHistory_apply_of_le x hkl, colMatrix_apply]
  rfl

/-- Matrix-level form of `lmColHistory` when `l ≤ k`: reindexing columns along `lmWindowLen l k = l`
recovers `colMatrix (fun j : Fin l ↦ x (k - l + j.1))`. -/
theorem lmColHistory_eq_colMatrix_of_ge {d l k : ℕ} (x : ℕ → Fin d → ℝ) (hlk : l ≤ k) :
    (lmColHistory d l x k).submatrix id (finCongr (lmWindowLen_eq_right hlk).symm) =
      colMatrix (fun j : Fin l ↦ x (k - l + j.1)) := by
  ext p j
  rw [Matrix.submatrix_apply, id_eq, lmColHistory_apply_of_ge x hlk, colMatrix_apply]
  rfl

/-! ### Bordered Matrices and Limited-Memory Product Updates -/

/-- Square `(m + 1) × (m + 1)` matrix obtained by bordering `P` on the right by column `u`, on
the bottom by row `r`, and at the bottom-right corner by scalar `α`. -/
def borderMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (u r : Fin m → ℝ) (α : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (P i) (u i)) (Fin.snoc r α))

/-- Definitional unfolding of `borderMatrix`. -/
theorem borderMatrix_def {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (u r : Fin m → ℝ) (α : ℝ) :
    borderMatrix P u r α =
      Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (P i) (u i)) (Fin.snoc r α)) := rfl

@[simp, grind =]
theorem borderMatrix_apply_castSucc_castSucc {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (u r : Fin m → ℝ) (α : ℝ) (i j : Fin m) :
    borderMatrix P u r α i.castSucc j.castSucc = P i j := by
  simp [borderMatrix_def]

@[simp, grind =]
theorem borderMatrix_apply_castSucc_last {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (u r : Fin m → ℝ) (α : ℝ) (i : Fin m) :
    borderMatrix P u r α i.castSucc (Fin.last m) = u i := by
  simp [borderMatrix_def]

@[simp, grind =]
theorem borderMatrix_apply_last_castSucc {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (u r : Fin m → ℝ) (α : ℝ) (j : Fin m) :
    borderMatrix P u r α (Fin.last m) j.castSucc = r j := by
  simp [borderMatrix_def]

@[simp, grind =]
theorem borderMatrix_apply_last_last {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (u r : Fin m → ℝ) (α : ℝ) :
    borderMatrix P u r α (Fin.last m) (Fin.last m) = α := by
  simp [borderMatrix_def]

private lemma matrix_fin_succ_ext {m : ℕ} {A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (h11 : ∀ i j : Fin m, A i.castSucc j.castSucc = B i.castSucc j.castSucc)
    (h12 : ∀ i : Fin m, A i.castSucc (Fin.last m) = B i.castSucc (Fin.last m))
    (h21 : ∀ j : Fin m, A (Fin.last m) j.castSucc = B (Fin.last m) j.castSucc)
    (h22 : A (Fin.last m) (Fin.last m) = B (Fin.last m) (Fin.last m)) :
    A = B := by
  ext i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases h22 h21 j
  · intro i'
    refine Fin.lastCases (h12 i') (h11 i') j

/-- Transposing `borderMatrix P u r α` transposes `P` and swaps the border vectors `u` and `r`. -/
theorem transpose_borderMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (u r : Fin m → ℝ)
    (α : ℝ) :
    (borderMatrix P u r α)ᵀ = borderMatrix Pᵀ r u α :=
  matrix_fin_succ_ext (fun _ _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (by simp)

/-- `borderMatrix P u r α` is symmetric when `P` is symmetric and `u = r`. -/
theorem isSymm_borderMatrix {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.IsSymm)
    {u r : Fin m → ℝ} (hur : u = r) (α : ℝ) :
    (borderMatrix P u r α).IsSymm := by
  rw [Matrix.IsSymm, transpose_borderMatrix, hP.eq, hur]

/-- Diagonal part of `borderMatrix P u r α` zeroes both border vectors and retains `α`. -/
theorem diagPart_borderMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (u r : Fin m → ℝ)
    (α : ℝ) :
    diagPart (borderMatrix P u r α) = borderMatrix (diagPart P) 0 0 α := by
  refine matrix_fin_succ_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · simp [Fin.castSucc_inj]
  · simp [Fin.castSucc_ne_last]
  · simp [(Fin.castSucc_ne_last j).symm]
  · simp

/-- Upper-triangular part of `borderMatrix P u r α` retains `u` and `α` and zeroes `r`. -/
theorem upperPart_borderMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (u r : Fin m → ℝ)
    (α : ℝ) :
    upperPart (borderMatrix P u r α) = borderMatrix (upperPart P) u 0 α := by
  refine matrix_fin_succ_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · simp
  · simp [Fin.le_last]
  · simp [not_le.mpr (Fin.castSucc_lt_last j)]
  · simp

/-- Strictly lower-triangular part of `borderMatrix P u r α` retains `r` and zeroes `u` and `α`. -/
theorem strictLowerPart_borderMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (u r : Fin m → ℝ)
    (α : ℝ) :
    strictLowerPart (borderMatrix P u r α) = borderMatrix (strictLowerPart P) 0 r 0 := by
  refine matrix_fin_succ_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · simp
  · simp [not_lt.mpr (Fin.le_last i.castSucc)]
  · simp [Fin.castSucc_lt_last]
  · simp

/-- `borderMatrix P u 0 α` is upper triangular whenever `P` is upper triangular. -/
theorem isUpperTriangular_borderMatrix {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsUpperTriangular) (u : Fin m → ℝ) (α : ℝ) :
    (borderMatrix P u 0 α).IsUpperTriangular := by
  intro i j
  refine Fin.lastCases ?_ ?_ i
  · refine Fin.lastCases ?_ ?_ j
    · intro hij
      exact False.elim (lt_irrefl _ hij)
    · intro j' _
      simp
  · intro i'
    refine Fin.lastCases ?_ ?_ j
    · intro hij
      exact False.elim (not_lt.mpr (Fin.le_last i'.castSucc) hij)
    · intro j' hij
      simp [hP (Fin.castSucc_lt_castSucc_iff.mp hij)]

/-- Determinant of an upper-triangular bordered matrix `borderMatrix P u 0 α` equals `P.det * α`. -/
theorem det_borderMatrix_of_isUpperTriangular {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : P.IsUpperTriangular) (u : Fin m → ℝ) (α : ℝ) :
    (borderMatrix P u 0 α).det = P.det * α := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_borderMatrix hP u α),
    Fin.prod_univ_castSucc, Matrix.det_of_isUpperTriangular hP]
  simp

/-- Growing limited-memory product update bordering `P` with `Sᵀ *ᵥ y`, `s ᵥ* Y`, and `s ⬝ᵥ y`. -/
def prodUpdateGrow {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ) (S Y : Matrix (Fin d) (Fin k) ℝ)
    (s y : Fin d → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  borderMatrix P (Sᵀ *ᵥ y) (s ᵥ* Y) (s ⬝ᵥ y)

/-- Definitional unfolding of `prodUpdateGrow`. -/
theorem prodUpdateGrow_def {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) :
    prodUpdateGrow P S Y s y = borderMatrix P (Sᵀ *ᵥ y) (s ᵥ* Y) (s ⬝ᵥ y) := rfl

@[simp, grind =]
theorem prodUpdateGrow_apply_castSucc_castSucc {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) (i j : Fin k) :
    prodUpdateGrow P S Y s y i.castSucc j.castSucc = P i j := by
  simp [prodUpdateGrow_def]

@[simp, grind =]
theorem prodUpdateGrow_apply_castSucc_last {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) (i : Fin k) :
    prodUpdateGrow P S Y s y i.castSucc (Fin.last k) = (Sᵀ *ᵥ y) i := by
  simp [prodUpdateGrow_def]

@[simp, grind =]
theorem prodUpdateGrow_apply_last_castSucc {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) (j : Fin k) :
    prodUpdateGrow P S Y s y (Fin.last k) j.castSucc = (s ᵥ* Y) j := by
  simp [prodUpdateGrow_def]

@[simp, grind =]
theorem prodUpdateGrow_apply_last_last {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) :
    prodUpdateGrow P S Y s y (Fin.last k) (Fin.last k) = s ⬝ᵥ y := by
  simp [prodUpdateGrow_def]

/-- Exact cross-Gram identity for the growing product update:
`prodUpdateGrow (Sᵀ * Y) S Y s y = (colUpdateGrow S s)ᵀ * colUpdateGrow Y y`. -/
theorem prodUpdateGrow_eq_mul {d k : ℕ} (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) :
    prodUpdateGrow (Sᵀ * Y) S Y s y = (colUpdateGrow S s)ᵀ * colUpdateGrow Y y := by
  refine matrix_fin_succ_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  · simp [Matrix.mul_apply, dotProduct]

/-- Sliding limited-memory product update bordering `dropFirstRowCol P` with
`(dropFirstCol S)ᵀ *ᵥ y`, `s ᵥ* dropFirstCol Y`, and `s ⬝ᵥ y`. -/
def prodUpdateSlide {d m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ) (s y : Fin d → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  borderMatrix (dropFirstRowCol P) ((dropFirstCol S)ᵀ *ᵥ y) (s ᵥ* dropFirstCol Y) (s ⬝ᵥ y)

/-- Definitional unfolding of `prodUpdateSlide`. -/
theorem prodUpdateSlide_def {d m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ) (s y : Fin d → ℝ) :
    prodUpdateSlide P S Y s y =
      borderMatrix (dropFirstRowCol P) ((dropFirstCol S)ᵀ *ᵥ y)
        (s ᵥ* dropFirstCol Y) (s ⬝ᵥ y) := rfl

/-- `prodUpdateSlide` is `prodUpdateGrow` applied to `dropFirstRowCol P`, `dropFirstCol S`, and
`dropFirstCol Y`. -/
theorem prodUpdateSlide_eq_prodUpdateGrow {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateSlide P S Y s y =
      prodUpdateGrow (dropFirstRowCol P) (dropFirstCol S) (dropFirstCol Y) s y := rfl

@[simp, grind =]
theorem prodUpdateSlide_apply_castSucc_castSucc {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) (i j : Fin m) :
    prodUpdateSlide P S Y s y i.castSucc j.castSucc = P i.succ j.succ := by
  simp [prodUpdateSlide_def]

@[simp, grind =]
theorem prodUpdateSlide_apply_castSucc_last {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) (i : Fin m) :
    prodUpdateSlide P S Y s y i.castSucc (Fin.last m) = ((dropFirstCol S)ᵀ *ᵥ y) i := by
  simp [prodUpdateSlide_def]

@[simp, grind =]
theorem prodUpdateSlide_apply_last_castSucc {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) (j : Fin m) :
    prodUpdateSlide P S Y s y (Fin.last m) j.castSucc = (s ᵥ* dropFirstCol Y) j := by
  simp [prodUpdateSlide_def]

@[simp, grind =]
theorem prodUpdateSlide_apply_last_last {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateSlide P S Y s y (Fin.last m) (Fin.last m) = s ⬝ᵥ y := by
  simp [prodUpdateSlide_def]

/-- Exact cross-Gram identity for the sliding product update:
`prodUpdateSlide (Sᵀ * Y) S Y s y = (colUpdateSlide S s)ᵀ * colUpdateSlide Y y`. -/
theorem prodUpdateSlide_eq_mul {d m : ℕ} (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateSlide (Sᵀ * Y) S Y s y = (colUpdateSlide S s)ᵀ * colUpdateSlide Y y := by
  rw [prodUpdateSlide_eq_prodUpdateGrow, dropFirstRowCol_mul, prodUpdateGrow_eq_mul,
    ← colUpdateSlide_def, ← colUpdateSlide_def]

/-- Bounded-memory `lmWindowLen l k × lmWindowLen l k` cross-Gram product buffer updated
incrementally over `k : ℕ` via `prodUpdateGrow` when `k < l` and `prodUpdateSlide` when `l ≤ k`. -/
def lmProdHistory (d l : ℕ) (x y : ℕ → Fin d → ℝ) :
    (k : ℕ) → Matrix (Fin (lmWindowLen l k)) (Fin (lmWindowLen l k)) ℝ
  | 0 => 0
  | k + 1 =>
    if hkl : k < l then
      (prodUpdateGrow (lmProdHistory d l x y k) (lmColHistory d l x k) (lmColHistory d l y k)
        (x k) (y k)).submatrix
        (finCongr (lmWindowLen_succ_of_lt hkl))
        (finCongr (lmWindowLen_succ_of_lt hkl))
    else
      match l, hkl with
      | 0, _ => 0
      | m + 1, hkl =>
        have hge : m + 1 ≤ k := Nat.le_of_not_lt hkl
        let ePrev := finCongr (lmWindowLen_eq_right hge).symm
        let eNext := finCongr (lmWindowLen_eq_right (Nat.le_succ_of_le hge))
        (prodUpdateSlide
          ((lmProdHistory d (m + 1) x y k).submatrix ePrev ePrev)
          ((lmColHistory d (m + 1) x k).submatrix id ePrev)
          ((lmColHistory d (m + 1) y k).submatrix id ePrev)
          (x k) (y k)).submatrix eNext eNext

/-- Definitional unfolding of `lmProdHistory` at `k = 0`. -/
theorem lmProdHistory_def_zero (d l : ℕ) (x y : ℕ → Fin d → ℝ) :
    lmProdHistory d l x y 0 = 0 := rfl

@[simp, grind =]
theorem lmProdHistory_zero (d l : ℕ) (x y : ℕ → Fin d → ℝ) :
    lmProdHistory d l x y 0 = 0 := rfl

/-- Multi-step correctness of `lmProdHistory`: at every step `k`, the incrementally updated
product buffer equals `(lmColHistory d l x k)ᵀ * lmColHistory d l y k`. -/
theorem lmProdHistory_eq_mul (d l : ℕ) (x y : ℕ → Fin d → ℝ) (k : ℕ) :
    lmProdHistory d l x y k = (lmColHistory d l x k)ᵀ * lmColHistory d l y k := by
  induction k with
  | zero =>
    ext i j
    simp [lmProdHistory_zero, lmColHistory_zero]
  | succ k ih =>
    by_cases hkl : k < l
    · have hp :
          lmProdHistory d l x y (k + 1) =
            (prodUpdateGrow (lmProdHistory d l x y k) (lmColHistory d l x k)
              (lmColHistory d l y k) (x k) (y k)).submatrix
              (finCongr (lmWindowLen_succ_of_lt hkl))
              (finCongr (lmWindowLen_succ_of_lt hkl)) := by
        simp [lmProdHistory, hkl]
      rw [hp, ih, prodUpdateGrow_eq_mul, lmColHistory_succ_of_lt d x hkl,
        lmColHistory_succ_of_lt d y hkl]
      ext i j
      simp [Matrix.mul_apply]
    · cases l with
      | zero =>
        ext i j
        exact False.elim (Nat.not_lt_zero i.1 (by simpa [lmWindowLen_zero_left] using i.2))
      | succ m =>
        have hge : m + 1 ≤ k := Nat.le_of_not_lt hkl
        have hnot : ¬ k < m + 1 := not_lt.mpr hge
        let ePrev := finCongr (lmWindowLen_eq_right hge).symm
        let eNext := finCongr (lmWindowLen_eq_right (Nat.le_succ_of_le hge))
        have hp :
            lmProdHistory d (m + 1) x y (k + 1) =
              (prodUpdateSlide
                ((lmProdHistory d (m + 1) x y k).submatrix ePrev ePrev)
                ((lmColHistory d (m + 1) x k).submatrix id ePrev)
                ((lmColHistory d (m + 1) y k).submatrix id ePrev)
                (x k) (y k)).submatrix eNext eNext := by
          simp [lmProdHistory, hnot, ePrev, eNext]
        have hsub :
            (lmProdHistory d (m + 1) x y k).submatrix ePrev ePrev =
              ((lmColHistory d (m + 1) x k).submatrix id ePrev)ᵀ *
                (lmColHistory d (m + 1) y k).submatrix id ePrev := by
          rw [ih]
          ext i j
          simp [Matrix.mul_apply]
        rw [hp, hsub, prodUpdateSlide_eq_mul, lmColHistory_succ_of_ge d m x hge,
          lmColHistory_succ_of_ge d m y hge]
        ext i j
        simp [Matrix.mul_apply, ePrev, eNext]

@[simp, grind =]
theorem lmProdHistory_apply (d l : ℕ) (x y : ℕ → Fin d → ℝ) (k : ℕ)
    (i j : Fin (lmWindowLen l k)) :
    lmProdHistory d l x y k i j =
      x (k - lmWindowLen l k + i.1) ⬝ᵥ y (k - lmWindowLen l k + j.1) := by
  rw [lmProdHistory_eq_mul]
  simp [Matrix.mul_apply, dotProduct]

/-! ### Symmetric Product Reuse and Diagonal / Triangular Updates -/

/-- Row-vector product `s ᵥ* dropFirstCol S` equals the transposed matrix-vector product
`(dropFirstCol S)ᵀ *ᵥ s`, allowing a single matrix-vector product to fill both borders of a
symmetric `prodUpdateSlide` call. -/
theorem vecMul_dropFirstCol_eq_transpose_mulVec {d m : ℕ}
    (S : Matrix (Fin d) (Fin (m + 1)) ℝ) (s : Fin d → ℝ) :
    s ᵥ* dropFirstCol S = (dropFirstCol S)ᵀ *ᵥ s := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- Single-product representation of `prodUpdateGrow P S S s s` reusing `Sᵀ *ᵥ s` on both
borders. -/
theorem prodUpdateGrow_self_eq_borderMatrix {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin d) (Fin k) ℝ) (s : Fin d → ℝ) :
    prodUpdateGrow P S S s s = borderMatrix P (Sᵀ *ᵥ s) (Sᵀ *ᵥ s) (s ⬝ᵥ s) := by
  have hvec : s ᵥ* S = Sᵀ *ᵥ s := by
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [prodUpdateGrow_def, hvec]

/-- Single-product representation of `prodUpdateSlide P S S s s` reusing `(dropFirstCol S)ᵀ *ᵥ s`
on both borders. -/
theorem prodUpdateSlide_self_eq_borderMatrix {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s : Fin d → ℝ) :
    prodUpdateSlide P S S s s =
      borderMatrix (dropFirstRowCol P) ((dropFirstCol S)ᵀ *ᵥ s)
        ((dropFirstCol S)ᵀ *ᵥ s) (s ⬝ᵥ s) := by
  rw [prodUpdateSlide_def, vecMul_dropFirstCol_eq_transpose_mulVec]

/-- `prodUpdateGrow P S S s s` preserves symmetry of `P`. -/
theorem isSymm_prodUpdateGrow_self {d k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.IsSymm)
    (S : Matrix (Fin d) (Fin k) ℝ) (s : Fin d → ℝ) :
    (prodUpdateGrow P S S s s).IsSymm := by
  rw [prodUpdateGrow_self_eq_borderMatrix]
  exact isSymm_borderMatrix hP rfl (s ⬝ᵥ s)

/-- `prodUpdateSlide P S S s s` preserves symmetry of `P`. -/
theorem isSymm_prodUpdateSlide_self {d m : ℕ} {P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hP : P.IsSymm) (S : Matrix (Fin d) (Fin (m + 1)) ℝ) (s : Fin d → ℝ) :
    (prodUpdateSlide P S S s s).IsSymm := by
  rw [prodUpdateSlide_self_eq_borderMatrix]
  exact isSymm_borderMatrix (isSymm_dropFirstRowCol hP) rfl (s ⬝ᵥ s)

/-- Diagonal growing update: passing `0` for both rectangular matrix arguments updates
`diagPart`. -/
theorem prodUpdateGrow_diagPart {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) :
    prodUpdateGrow (diagPart P) 0 0 s y = diagPart (prodUpdateGrow P S Y s y) := by
  rw [prodUpdateGrow_def, prodUpdateGrow_def, diagPart_borderMatrix]
  simp

/-- Diagonal sliding update: passing `0` for both rectangular matrix arguments updates
`diagPart`. -/
theorem prodUpdateSlide_diagPart {d m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ) (s y : Fin d → ℝ) :
    prodUpdateSlide (diagPart P) 0 0 s y = diagPart (prodUpdateSlide P S Y s y) := by
  rw [prodUpdateSlide_eq_prodUpdateGrow, prodUpdateSlide_eq_prodUpdateGrow,
    dropFirstRowCol_diagPart, dropFirstCol_zero, prodUpdateGrow_diagPart]

/-- Growing diagonal cross-Gram update `prodUpdateGrow (diagPart (Sᵀ * Y)) 0 0 s y`. -/
theorem prodUpdateGrow_diagPart_mul {d k : ℕ} (S Y : Matrix (Fin d) (Fin k) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateGrow (diagPart (Sᵀ * Y)) 0 0 s y =
      diagPart ((colUpdateGrow S s)ᵀ * colUpdateGrow Y y) := by
  rw [prodUpdateGrow_diagPart, prodUpdateGrow_eq_mul]

/-- Sliding diagonal cross-Gram update `prodUpdateSlide (diagPart (Sᵀ * Y)) 0 0 s y`. -/
theorem prodUpdateSlide_diagPart_mul {d m : ℕ} (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateSlide (diagPart (Sᵀ * Y)) 0 0 s y =
      diagPart ((colUpdateSlide S s)ᵀ * colUpdateSlide Y y) := by
  rw [prodUpdateSlide_diagPart, prodUpdateSlide_eq_mul]

/-- Upper-triangular growing update: zeroing the third argument `Y` while retaining `S`, `s`, and
`y` computes `upperPart (prodUpdateGrow P S Y s y)`. -/
theorem prodUpdateGrow_upperPart {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) :
    prodUpdateGrow (upperPart P) S 0 s y = upperPart (prodUpdateGrow P S Y s y) := by
  rw [prodUpdateGrow_def, prodUpdateGrow_def, upperPart_borderMatrix]
  simp

/-- Upper-triangular sliding update: zeroing the third argument `Y` while retaining `S`, `s`, and
`y` computes `upperPart (prodUpdateSlide P S Y s y)`. -/
theorem prodUpdateSlide_upperPart {d m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ) (s y : Fin d → ℝ) :
    prodUpdateSlide (upperPart P) S 0 s y = upperPart (prodUpdateSlide P S Y s y) := by
  rw [prodUpdateSlide_eq_prodUpdateGrow, prodUpdateSlide_eq_prodUpdateGrow,
    dropFirstRowCol_upperPart, dropFirstCol_zero, prodUpdateGrow_upperPart]

/-- Repaired growing upper-triangular cross-Gram update:
`prodUpdateGrow (upperPart (Sᵀ * Y)) S 0 s y` equals
`upperPart ((colUpdateGrow S s)ᵀ * colUpdateGrow Y y)`. -/
theorem prodUpdateGrow_upperPart_mul {d k : ℕ} (S Y : Matrix (Fin d) (Fin k) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateGrow (upperPart (Sᵀ * Y)) S 0 s y =
      upperPart ((colUpdateGrow S s)ᵀ * colUpdateGrow Y y) := by
  rw [prodUpdateGrow_upperPart, prodUpdateGrow_eq_mul]

/-- Repaired sliding upper-triangular cross-Gram update:
`prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 s y` equals
`upperPart ((colUpdateSlide S s)ᵀ * colUpdateSlide Y y)`. -/
theorem prodUpdateSlide_upperPart_mul {d m : ℕ} (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 s y =
      upperPart ((colUpdateSlide S s)ᵀ * colUpdateSlide Y y) := by
  rw [prodUpdateSlide_upperPart, prodUpdateSlide_eq_mul]

/-- Strictly lower-triangular growing update: zeroing the second and fifth arguments `S` and `y`
computes `strictLowerPart (prodUpdateGrow P S Y s y)`. -/
theorem prodUpdateGrow_strictLowerPart {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S Y : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) :
    prodUpdateGrow (strictLowerPart P) 0 Y s 0 =
      strictLowerPart (prodUpdateGrow P S Y s y) := by
  rw [prodUpdateGrow_def, prodUpdateGrow_def, strictLowerPart_borderMatrix]
  simp

/-- Strictly lower-triangular sliding update: zeroing the second and fifth arguments `S` and `y`
computes `strictLowerPart (prodUpdateSlide P S Y s y)`. -/
theorem prodUpdateSlide_strictLowerPart {d m : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ) (s y : Fin d → ℝ) :
    prodUpdateSlide (strictLowerPart P) 0 Y s 0 =
      strictLowerPart (prodUpdateSlide P S Y s y) := by
  rw [prodUpdateSlide_eq_prodUpdateGrow, prodUpdateSlide_eq_prodUpdateGrow,
    dropFirstRowCol_strictLowerPart, dropFirstCol_zero, prodUpdateGrow_strictLowerPart]

/-- Growing strictly lower-triangular cross-Gram update. -/
theorem prodUpdateGrow_strictLowerPart_mul {d k : ℕ} (S Y : Matrix (Fin d) (Fin k) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateGrow (strictLowerPart (Sᵀ * Y)) 0 Y s 0 =
      strictLowerPart ((colUpdateGrow S s)ᵀ * colUpdateGrow Y y) := by
  rw [prodUpdateGrow_strictLowerPart, prodUpdateGrow_eq_mul]

/-- Sliding strictly lower-triangular cross-Gram update. -/
theorem prodUpdateSlide_strictLowerPart_mul {d m : ℕ} (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateSlide (strictLowerPart (Sᵀ * Y)) 0 Y s 0 =
      strictLowerPart ((colUpdateSlide S s)ᵀ * colUpdateSlide Y y) := by
  rw [prodUpdateSlide_strictLowerPart, prodUpdateSlide_eq_mul]

/-! ### Disproof and Counterexample for Zeroing the Fourth Argument of Upper-Triangular Updates -/

/-- Passing `0` in the fourth slot of `prodUpdateGrow (upperPart P) S 0 0 y` misses the new
bottom-right diagonal entry by `s ⬝ᵥ y`. -/
theorem prodUpdateGrow_upperPart_sub_zero_fourth {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin d) (Fin k) ℝ) (s y : Fin d → ℝ) :
    prodUpdateGrow (upperPart P) S 0 s y - prodUpdateGrow (upperPart P) S 0 0 y =
      borderMatrix 0 0 0 (s ⬝ᵥ y) := by
  refine matrix_fin_succ_ext (fun i j ↦ ?_) (fun i ↦ ?_) (fun j ↦ ?_) ?_
  · simp
  · simp
  · simp
  · simp

/-- Passing `0` in the fourth slot of `prodUpdateSlide (upperPart P) S 0 0 y` misses the new
bottom-right diagonal entry by `s ⬝ᵥ y`. -/
theorem prodUpdateSlide_upperPart_sub_zero_fourth {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (s y : Fin d → ℝ) :
    prodUpdateSlide (upperPart P) S 0 s y - prodUpdateSlide (upperPart P) S 0 0 y =
      borderMatrix 0 0 0 (s ⬝ᵥ y) := by
  rw [prodUpdateSlide_eq_prodUpdateGrow, prodUpdateSlide_eq_prodUpdateGrow,
    dropFirstRowCol_upperPart, dropFirstCol_zero, prodUpdateGrow_upperPart_sub_zero_fourth]

/-- Whenever `s ⬝ᵥ y ≠ 0` (in particular under positive curvature `0 < s ⬝ᵥ y`), passing `0` in
the fourth slot of `prodUpdateGrow` fails to produce the updated upper-triangular factor. -/
theorem prodUpdateGrow_upperPart_zero_fourth_ne {d k : ℕ}
    (S Y : Matrix (Fin d) (Fin k) ℝ) {s y : Fin d → ℝ} (hsy : s ⬝ᵥ y ≠ 0) :
    prodUpdateGrow (upperPart (Sᵀ * Y)) S 0 0 y ≠
      upperPart ((colUpdateGrow S s)ᵀ * colUpdateGrow Y y) := by
  intro h
  have hentry := congr_fun (congr_fun h (Fin.last k)) (Fin.last k)
  rw [← prodUpdateGrow_upperPart_mul S Y s y] at hentry
  simp only [prodUpdateGrow_apply_last_last, zero_dotProduct] at hentry
  exact hsy hentry.symm

/-- Whenever `s ⬝ᵥ y ≠ 0` (in particular under positive curvature `0 < s ⬝ᵥ y`), passing `0` in
the fourth slot of `prodUpdateSlide` fails to produce the updated upper-triangular factor. -/
theorem prodUpdateSlide_upperPart_zero_fourth_ne {d m : ℕ}
    (S Y : Matrix (Fin d) (Fin (m + 1)) ℝ) {s y : Fin d → ℝ} (hsy : s ⬝ᵥ y ≠ 0) :
    prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 0 y ≠
      upperPart ((colUpdateSlide S s)ᵀ * colUpdateSlide Y y) := by
  intro h
  have hentry := congr_fun (congr_fun h (Fin.last m)) (Fin.last m)
  rw [← prodUpdateSlide_upperPart_mul S Y s y] at hentry
  simp only [prodUpdateSlide_apply_last_last, zero_dotProduct] at hentry
  exact hsy hentry.symm

/-- Passing `0` in the fourth slot of `prodUpdateGrow (upperPart P) S 0 0 y` always produces a
singular matrix (`det = 0`) because its bottom-right diagonal entry is `0`. -/
theorem det_prodUpdateGrow_upperPart_zero_fourth {d k : ℕ} (P : Matrix (Fin k) (Fin k) ℝ)
    (S : Matrix (Fin d) (Fin k) ℝ) (y : Fin d → ℝ) :
    (prodUpdateGrow (upperPart P) S 0 0 y).det = 0 := by
  have hbm : prodUpdateGrow (upperPart P) S 0 0 y =
      borderMatrix (upperPart P) (Sᵀ *ᵥ y) 0 0 := by
    rw [prodUpdateGrow_def]
    simp
  rw [hbm, det_borderMatrix_of_isUpperTriangular (isUpperTriangular_upperPart P), mul_zero]

/-- Passing `0` in the fourth slot of `prodUpdateSlide (upperPart P) S 0 0 y` always produces a
singular matrix (`det = 0`). -/
theorem det_prodUpdateSlide_upperPart_zero_fourth {d m : ℕ}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (S : Matrix (Fin d) (Fin (m + 1)) ℝ)
    (y : Fin d → ℝ) :
    (prodUpdateSlide (upperPart P) S 0 0 y).det = 0 := by
  rw [prodUpdateSlide_eq_prodUpdateGrow, dropFirstRowCol_upperPart, dropFirstCol_zero,
    det_prodUpdateGrow_upperPart_zero_fourth]

/-- Concrete `d = 2`, `m = 1` (`2`-column sliding window) witness generated from iterates on the
smooth strongly convex quadratic $f(w_0, w_1) = \frac{1}{2} w_0^2 + w_1^2$ with strict curvature
`0 < s_i ⬝ᵥ y_i` on every stored and incoming secant pair, separating the repaired call
`prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 s y` (invertible, matching the updated upper factor)
from `prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 0 y` (singular, disagreeing at `(1, 1)`). -/
theorem exists_finTwo_prodUpdate_upperPart_zero_fourth_counterexample :
    ∃ (w : Fin 3 → Fin 2 → ℝ) (s y : Fin 2 → ℝ),
      let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u ↦ ![u 0, 2 * u 1]
      let sSeq : Fin 2 → Fin 2 → ℝ := iterDiffSeq w
      let ySeq : Fin 2 → Fin 2 → ℝ := iterDiffSeq (g ∘ w)
      let S : Matrix (Fin 2) (Fin 2) ℝ := colMatrix sSeq
      let Y : Matrix (Fin 2) (Fin 2) ℝ := colMatrix ySeq
      (∀ i : Fin 2, 0 < sSeq i ⬝ᵥ ySeq i) ∧
      0 < s ⬝ᵥ y ∧
      prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 s y =
        upperPart ((colUpdateSlide S s)ᵀ * colUpdateSlide Y y) ∧
      IsUnit (prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 s y) ∧
      prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 0 y ≠
        upperPart ((colUpdateSlide S s)ᵀ * colUpdateSlide Y y) ∧
      (prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 0 y).det = 0 := by
  refine ⟨![![0, 0], ![1, 0], ![1, 1]], ![1, 1], ![1, 2], ?_⟩
  intro g sSeq ySeq S Y
  have hcurvSeq : ∀ i : Fin 2, 0 < sSeq i ⬝ᵥ ySeq i := by
    intro i
    fin_cases i <;>
      simp [sSeq, ySeq, g, Fin.sum_univ_two, dotProduct]
  have hsy : (0 : ℝ) < ![1, 1] ⬝ᵥ ![1, 2] := by
    norm_num [Fin.sum_univ_two, dotProduct]
  have hunit : IsUnit (prodUpdateSlide (upperPart (Sᵀ * Y)) S 0 ![1, 1] ![1, 2]) := by
    rw [prodUpdateSlide_upperPart_mul, colUpdateSlide_colMatrix, colUpdateSlide_colMatrix,
      ← gramMatrix_def, ← gramUpper_def, isUnit_gramUpper_iff]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last, Fin.snoc_last]
      exact hsy.ne'
    · intro j
      fin_cases j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact (hcurvSeq 1).ne'
  exact ⟨hcurvSeq, hsy, prodUpdateSlide_upperPart_mul S Y ![1, 1] ![1, 2], hunit,
    prodUpdateSlide_upperPart_zero_fourth_ne S Y hsy.ne',
    det_prodUpdateSlide_upperPart_zero_fourth (Sᵀ * Y) S ![1, 2]⟩

end Papers.arxiv_2403_12206
