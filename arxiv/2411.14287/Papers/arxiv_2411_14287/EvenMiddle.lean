module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Constructing strictly sign regular matrices of all sizes and sign patterns",
   arXiv:2411.14287, https://arxiv.org/abs/2411.14287v2, DOI: https://doi.org/10.1112/blms.70080.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14287.Defs

/-!
# Middle Line Insertion for Even-Column Order-Bounded and Even-Order Square SSR Matrices

Unified middle-column and middle-row insertion engine for real strictly sign-regular matrices of
bounded order `p` with an even number `2 * q` of columns (`(p + 1) / 2 ≤ q`), together with its
specialization to middle line insertion in even-order `(2 * n) × (2 * n)` square strictly
sign-regular matrices.

Given an `m × (2 * q)` matrix `A` that is strictly sign-regular of order `p` with sign pattern `ε`
and `(p + 1) / 2 ≤ q`, the inserted middle column at index `q` is constructed as an alternating
positive linear combination
`∑ t : Fin ((p + 1) / 2), (-1) ^ t.1 * y t * (A · (q - 1 - t) + A · (q + t))`
of symmetric column pairs straddling the center. By multilinearity of the determinant and Karlin's
contiguous-minor criterion, every contiguous `d × d` minor (`1 ≤ d ≤ p`) containing the middle
column with `l` columns on the left and `r` columns on the right depends only on `y t` for
`t ≥ min l r`, with the leading coefficient at `t = min l r` strictly of sign `ε d`. Downward
induction on `s = min l r` from `(p + 1) / 2 - 1` down to `0` produces strictly positive scalars
`y t > 0` preserving the signs of all contiguous minors up to order `p`.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Candidate middle column & unified order-`p` insertion engine:
  - `middleComboCol`, `middleComboCol_def`, `middleComboCol_apply`
  - `exists_pos_coeffs_middle_insertCol_ofOrderWith`
  - `exists_middle_insertCol_isStrictlySignRegularOfOrderWith`
  - `exists_middle_insertRow_isStrictlySignRegularOfOrderWith`
* Even-order square middle line insertion:
  - `exists_pos_coeffs_middle_insertCol_even_square`
  - `exists_middle_insertCol_even_square`
  - `exists_middle_insertRow_even_square`
  - `even_square_middle_line_insertion`
  - `exists_middle_insertCol_even_square_ssr`
  - `exists_middle_insertRow_even_square_ssr`
  - `even_square_middle_line_insertion_ssr`

## Source correspondence

* `main.tex` (`arXiv:2411.14287v2`), Section 3:
  - Equation `\label{SSR_x_form}` and Theorem 3.2 middle-combination ansatz (lines 350, 480–482)
    -> `middleComboCol`, `middleComboCol_def`, `middleComboCol_apply`.
  - Unified downward-induction contiguous-minor argument powering Theorem 3.1
    (`\label{Theorem_line_insertion_middle}`, lines 348–453) and the `(2p - 2)`-column core of
    Theorem 3.2
    (`\label{Theorem_SSR_k_middle}`, lines 476–498) ->
    `exists_pos_coeffs_middle_insertCol_ofOrderWith`,
    `exists_middle_insertCol_isStrictlySignRegularOfOrderWith`, and
    `exists_middle_insertRow_isStrictlySignRegularOfOrderWith`.
  - Theorem 3.1 (`\label{Theorem_line_insertion_middle}`, lines 344–453) ->
    `exists_pos_coeffs_middle_insertCol_even_square`, `exists_middle_insertCol_even_square`,
    `exists_middle_insertRow_even_square`, `even_square_middle_line_insertion`, and
    `even_square_middle_line_insertion_ssr`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2411_14287

/-! ### 1. Unified middle-column insertion engine for `SSR_p(ε)` matrices -/

section MiddleEngine

/-- Candidate middle column inserted at column index `q` of an `m × (2 * q)` real matrix `A`,
formed as the alternating linear combination
`∑ t : Fin pc, (-1) ^ t.1 * y t * (A · (q - 1 - t.1) + A · (q + t.1))` of symmetric column pairs
around the middle split (`pc ≤ q`). -/
def middleComboCol {m q : ℕ} (A : Matrix (Fin m) (Fin (2 * q)) ℝ) {pc : ℕ} (hpc : pc ≤ q)
    (y : Fin pc → ℝ) : Fin m → ℝ :=
  fun r ↦ ∑ t : Fin pc, (-1 : ℝ) ^ t.1 * y t *
    (A r ⟨q - 1 - t.1, by omega⟩ + A r ⟨q + t.1, by omega⟩)

theorem middleComboCol_def {m q : ℕ} (A : Matrix (Fin m) (Fin (2 * q)) ℝ) {pc : ℕ}
    (hpc : pc ≤ q) (y : Fin pc → ℝ) :
    middleComboCol A hpc y = fun r ↦ ∑ t : Fin pc, (-1 : ℝ) ^ t.1 * y t *
      (A r ⟨q - 1 - t.1, by omega⟩ + A r ⟨q + t.1, by omega⟩) := rfl

@[simp, grind =]
theorem middleComboCol_apply {m q : ℕ} (A : Matrix (Fin m) (Fin (2 * q)) ℝ) {pc : ℕ}
    (hpc : pc ≤ q) (y : Fin pc → ℝ) (r : Fin m) :
    middleComboCol A hpc y r = ∑ t : Fin pc, (-1 : ℝ) ^ t.1 * y t *
      (A r ⟨q - 1 - t.1, by omega⟩ + A r ⟨q + t.1, by omega⟩) := rfl

/-! #### Entrywise and determinant helpers for `insertCol` -/

private lemma insertCol_apply_of_lt {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (p₀ : Fin (n + 1)) (c : Fin m → R) (i : Fin m) {j : Fin (n + 1)} (hj : j.1 < p₀.1) :
    insertCol A p₀ c i j = A i ⟨j.1, by omega⟩ := by
  have hsub : p₀.succAbove ⟨j.1, by omega⟩ = j := by
    rw [Fin.succAbove_of_castSucc_lt p₀ ⟨j.1, by omega⟩ (by change j.1 < p₀.1; exact hj)]
    rfl
  calc
    insertCol A p₀ c i j = insertCol A p₀ c i (p₀.succAbove ⟨j.1, by omega⟩) := by rw [hsub]
    _ = A i ⟨j.1, by omega⟩ := insertCol_apply_succAbove A p₀ c i ⟨j.1, by omega⟩

private lemma insertCol_apply_of_eq {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (p₀ : Fin (n + 1)) (c : Fin m → R) (i : Fin m) {j : Fin (n + 1)} (hj : j.1 = p₀.1) :
    insertCol A p₀ c i j = c i := by
  rw [Fin.ext hj, insertCol_apply_self]

private lemma insertCol_apply_of_gt {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R)
    (p₀ : Fin (n + 1)) (c : Fin m → R) (i : Fin m) {j : Fin (n + 1)} (hj : p₀.1 < j.1) :
    insertCol A p₀ c i j = A i ⟨j.1 - 1, by omega⟩ := by
  have hsub : p₀.succAbove ⟨j.1 - 1, by omega⟩ = j := by
    rw [Fin.succAbove_of_le_castSucc p₀ ⟨j.1 - 1, by omega⟩ (by change p₀.1 ≤ j.1 - 1; omega)]
    ext
    simp
    omega
  calc
    insertCol A p₀ c i j = insertCol A p₀ c i (p₀.succAbove ⟨j.1 - 1, by omega⟩) := by rw [hsub]
    _ = A i ⟨j.1 - 1, by omega⟩ := insertCol_apply_succAbove A p₀ c i ⟨j.1 - 1, by omega⟩

private lemma det_insertCol_eq {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (p₁ : Fin (k + 1)) (v : Fin (k + 1) → ℝ) :
    (insertCol B p₁ v).det =
      (-1 : ℝ) ^ p₁.1 * ∑ i : Fin (k + 1), (-1 : ℝ) ^ i.1 * v i *
        (B.submatrix i.succAbove id).det := by
  rw [Matrix.det_succ_column (insertCol B p₁ v) p₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : (insertCol B p₁ v).submatrix i.succAbove p₁.succAbove =
      B.submatrix i.succAbove id := by
    ext a b
    simp
  rw [insertCol_apply_self, hsub, pow_add]
  ring

private lemma det_insertCol_eq_pow_mul_zero {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (p₁ : Fin (k + 1)) (v : Fin (k + 1) → ℝ) :
    (insertCol B p₁ v).det = (-1 : ℝ) ^ p₁.1 * (insertCol B 0 v).det := by
  rw [det_insertCol_eq B p₁ v, det_insertCol_eq B 0 v]
  simp

private lemma det_insertCol_eq_pow_mul_last {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (p₁ : Fin (k + 1)) (v : Fin (k + 1) → ℝ) :
    (insertCol B p₁ v).det = (-1 : ℝ) ^ (k - p₁.1) * (insertCol B (Fin.last k) v).det := by
  rw [det_insertCol_eq B p₁ v, det_insertCol_eq B (Fin.last k) v, Fin.val_last, ← mul_assoc]
  congr 1
  have hp : p₁.1 ≤ k := Nat.lt_succ_iff.mp p₁.2
  rw [← pow_add, show k - p₁.1 + k = 2 * (k - p₁.1) + p₁.1 by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, one_mul]

private lemma det_insertCol_smul {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (p₁ : Fin (k + 1)) (α : ℝ) (v : Fin (k + 1) → ℝ) :
    (insertCol B p₁ (fun i ↦ α * v i)).det = α * (insertCol B p₁ v).det := by
  rw [det_insertCol_eq, det_insertCol_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma det_insertCol_add {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (p₁ : Fin (k + 1)) (u v : Fin (k + 1) → ℝ) :
    (insertCol B p₁ (fun i ↦ u i + v i)).det =
      (insertCol B p₁ u).det + (insertCol B p₁ v).det := by
  rw [det_insertCol_eq, det_insertCol_eq, det_insertCol_eq, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma det_insertCol_sum {k : ℕ} {ι : Type*} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (p₁ : Fin (k + 1)) (S : Finset ι) (f : ι → Fin (k + 1) → ℝ) :
    (insertCol B p₁ (fun i ↦ ∑ t ∈ S, f t i)).det =
      ∑ t ∈ S, (insertCol B p₁ (f t)).det := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [det_insertCol_eq]
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [det_insertCol_add, ih]

private lemma det_insertCol_col_eq_zero {k : ℕ} (B : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (p₁ : Fin (k + 1)) (b' : Fin k) :
    (insertCol B p₁ (fun i ↦ B i b')).det = 0 := by
  refine Matrix.det_zero_of_column_eq (p₁.succAbove_ne b').symm fun i ↦ ?_
  rw [insertCol_apply_self, insertCol_apply_succAbove]

/-! #### Contiguous submatrices missing the middle column -/

private lemma contiguousSubmatrix_insertCol_of_le_mid {m q d i₀ j₀ : ℕ}
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) (c : Fin m → ℝ)
    (hi : i₀ + d ≤ m) (hj : j₀ + d ≤ 2 * q + 1) (hj_le : j₀ + d ≤ q) :
    (insertCol A ⟨q, by omega⟩ c).contiguousSubmatrix d hi hj =
      A.contiguousSubmatrix d hi (j₀ := j₀) (by omega) := by
  ext a b
  rw [Matrix.contiguousSubmatrix_apply, Matrix.contiguousSubmatrix_apply]
  exact insertCol_apply_of_lt A ⟨q, by omega⟩ c ⟨i₀ + a.1, by omega⟩
    (by have := b.2; simp; omega)

private lemma contiguousSubmatrix_insertCol_of_mid_lt {m q d i₀ j₀ : ℕ}
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) (c : Fin m → ℝ)
    (hi : i₀ + d ≤ m) (hj : j₀ + d ≤ 2 * q + 1) (hj_gt : q + 1 ≤ j₀) :
    (insertCol A ⟨q, by omega⟩ c).contiguousSubmatrix d hi hj =
      A.contiguousSubmatrix d hi (j₀ := j₀ - 1) (by omega) := by
  ext a b
  rw [Matrix.contiguousSubmatrix_apply, Matrix.contiguousSubmatrix_apply,
    insertCol_apply_of_gt A ⟨q, by omega⟩ c ⟨i₀ + a.1, by omega⟩ (by simp; omega)]
  congr 1
  ext
  simp
  omega

/-! #### Contiguous submatrices containing the middle column -/

/-- Finite subtype of contiguous `(k + 1) × (k + 1)` minor windows `(k, i₀, j₀)` (`k < p`) of an
`m × (2 * q + 1)` matrix that contain the middle column `q` (`j₀ ≤ q < j₀ + k + 1`). -/
private abbrev MidWindow (m q p : ℕ) :=
  { w : Fin p × Fin m × Fin (q + 1) //
    w.2.1.1 + (w.1.1 + 1) ≤ m ∧
    q < w.2.2.1 + (w.1.1 + 1) ∧
    w.2.2.1 + (w.1.1 + 1) ≤ 2 * q + 1 }

/-- Number of columns strictly to the left of the middle column `q` in window `w`. -/
private def midWindowLeft {m q p : ℕ} (w : MidWindow m q p) : ℕ :=
  q - w.1.2.2.1

/-- Number of columns strictly to the right of the middle column `q` in window `w`. -/
private def midWindowRight {m q p : ℕ} (w : MidWindow m q p) : ℕ :=
  w.1.1.1 - midWindowLeft w

/-- Minimum `min l r` of left and right column counts around the middle column in window `w`. -/
private def midWindowMin {m q p : ℕ} (w : MidWindow m q p) : ℕ :=
  min (midWindowLeft w) (midWindowRight w)

private lemma midWindowMin_lt {m q p : ℕ} (w : MidWindow m q p) :
    midWindowMin w < (p + 1) / 2 := by
  have hk : w.1.1.1 < p := w.1.1.2
  have hj₀ : w.1.2.2.1 ≤ q := Nat.lt_succ_iff.mp w.1.2.2.2
  have hqlt : q < w.1.2.2.1 + (w.1.1.1 + 1) := w.2.2.1
  dsimp [midWindowMin, midWindowRight, midWindowLeft]
  omega

/-- The `(k + 1) × k` submatrix of `A` obtained by deleting the middle column from window `w`. -/
private def midWindowBase {m q p : ℕ} (A : Matrix (Fin m) (Fin (2 * q)) ℝ)
    (w : MidWindow m q p) : Matrix (Fin (w.1.1.1 + 1)) (Fin w.1.1.1) ℝ :=
  have hi : w.1.2.1.1 + (w.1.1.1 + 1) ≤ m := w.2.1
  have hj : w.1.2.2.1 + (w.1.1.1 + 1) ≤ 2 * q + 1 := w.2.2.2
  A.submatrix (fun a ↦ ⟨w.1.2.1.1 + a.1, by omega⟩) (fun b ↦ ⟨w.1.2.2.1 + b.1, by omega⟩)

/-- Local column position of the middle column `q` inside window `w`. -/
private def midWindowPos {m q p : ℕ} (w : MidWindow m q p) : Fin (w.1.1.1 + 1) :=
  ⟨midWindowLeft w, by
    have := w.2.2.1
    dsimp [midWindowLeft]
    omega⟩

private lemma contiguousSubmatrix_insertCol_mid_eq {m q p : ℕ}
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) (c : Fin m → ℝ) (w : MidWindow m q p) :
    (insertCol A ⟨q, by omega⟩ c).contiguousSubmatrix (w.1.1.1 + 1) w.2.1 w.2.2.2 =
      insertCol (midWindowBase A w) (midWindowPos w)
        (fun a ↦ c ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩) := by
  have hj₀ : w.1.2.2.1 ≤ q := Nat.lt_succ_iff.mp w.1.2.2.2
  let p₁ := midWindowPos w
  ext a b
  refine p₁.succAboveCases ?_ (fun b' ↦ ?_) b
  · rw [insertCol_apply_self, Matrix.contiguousSubmatrix_apply]
    exact insertCol_apply_of_eq A ⟨q, by omega⟩ c ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩
      (by dsimp [p₁, midWindowPos, midWindowLeft]; omega)
  · rw [insertCol_apply_succAbove, Matrix.contiguousSubmatrix_apply]
    by_cases hlt : b'.1 < midWindowLeft w
    · have hval : (p₁.succAbove b').1 = b'.1 := by
        rw [Fin.succAbove_of_castSucc_lt p₁ b' (by change b'.1 < midWindowLeft w; exact hlt)]
        rfl
      rw [insertCol_apply_of_lt A ⟨q, by omega⟩ c ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩
        (by simp only [hval]; dsimp [midWindowLeft] at hlt; omega)]
      simp only [midWindowBase, Matrix.submatrix_apply]
      congr 1
      ext
      simp [hval]
    · have hge : midWindowLeft w ≤ b'.1 := not_lt.mp hlt
      have hval : (p₁.succAbove b').1 = b'.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc p₁ b' (by change midWindowLeft w ≤ b'.1; exact hge)]
        rfl
      rw [insertCol_apply_of_gt A ⟨q, by omega⟩ c ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩
        (by simp only [hval]; dsimp [midWindowLeft] at hge; omega)]
      simp only [midWindowBase, Matrix.submatrix_apply]
      congr 1
      ext
      simp [hval]

/-- Coefficient of `y t` in the determinant expansion of the contiguous minor corresponding to
window `w`. -/
private noncomputable def midWindowTermCoeff {m q p : ℕ} (A : Matrix (Fin m) (Fin (2 * q)) ℝ)
    {pc : ℕ} (hpc : pc ≤ q) (w : MidWindow m q p) (t : Fin pc) : ℝ :=
  (-1 : ℝ) ^ t.1 *
    ((insertCol (midWindowBase A w) (midWindowPos w)
        (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩ ⟨q - 1 - t.1, by omega⟩)).det +
      (insertCol (midWindowBase A w) (midWindowPos w)
        (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩ ⟨q + t.1, by omega⟩)).det)

private lemma det_contiguousSubmatrix_middleComboCol_eq {m q p : ℕ}
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) {pc : ℕ} (hpc : pc ≤ q) (y : Fin pc → ℝ)
    (w : MidWindow m q p) :
    ((insertCol A ⟨q, by omega⟩ (middleComboCol A hpc y)).contiguousSubmatrix
        (w.1.1.1 + 1) w.2.1 w.2.2.2).det =
      ∑ t : Fin pc, y t * midWindowTermCoeff A hpc w t := by
  rw [contiguousSubmatrix_insertCol_mid_eq]
  simp only [middleComboCol_apply]
  rw [det_insertCol_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmul : (fun i : Fin (w.1.1.1 + 1) ↦ (-1 : ℝ) ^ t.1 * y t *
        (A ⟨w.1.2.1.1 + i.1, by have := w.2.1; omega⟩ ⟨q - 1 - t.1, by omega⟩ +
          A ⟨w.1.2.1.1 + i.1, by have := w.2.1; omega⟩ ⟨q + t.1, by omega⟩)) =
      fun i ↦ ((-1 : ℝ) ^ t.1 * y t) *
        (A ⟨w.1.2.1.1 + i.1, by have := w.2.1; omega⟩ ⟨q - 1 - t.1, by omega⟩ +
          A ⟨w.1.2.1.1 + i.1, by have := w.2.1; omega⟩ ⟨q + t.1, by omega⟩) := rfl
  rw [hmul, det_insertCol_smul, det_insertCol_add]
  dsimp [midWindowTermCoeff]
  ring

private lemma det_midWindow_left_eq_zero_of_lt {m q p : ℕ}
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) {pc : ℕ} (hpc : pc ≤ q)
    (w : MidWindow m q p) {t : Fin pc} (ht : t.1 < midWindowLeft w) :
    (insertCol (midWindowBase A w) (midWindowPos w)
      (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩ ⟨q - 1 - t.1, by omega⟩)).det = 0 := by
  have hj₀ : w.1.2.2.1 ≤ q := Nat.lt_succ_iff.mp w.1.2.2.2
  have hlt_k : midWindowLeft w - 1 - t.1 < w.1.1.1 := by
    have := w.2.2.1
    dsimp [midWindowLeft] at ht ⊢
    omega
  have hcol : (fun a : Fin (w.1.1.1 + 1) ↦
        A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩ ⟨q - 1 - t.1, by omega⟩) =
      fun a ↦ midWindowBase A w a ⟨midWindowLeft w - 1 - t.1, hlt_k⟩ := by
    ext a
    simp only [midWindowBase, Matrix.submatrix_apply]
    congr 1
    ext
    dsimp [midWindowLeft] at ht ⊢
    omega
  rw [hcol]
  exact det_insertCol_col_eq_zero (midWindowBase A w) (midWindowPos w) _

private lemma det_midWindow_right_eq_zero_of_lt {m q p : ℕ}
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) {pc : ℕ} (hpc : pc ≤ q)
    (w : MidWindow m q p) {t : Fin pc} (ht : t.1 < midWindowRight w) :
    (insertCol (midWindowBase A w) (midWindowPos w)
      (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩ ⟨q + t.1, by omega⟩)).det = 0 := by
  have hj₀ : w.1.2.2.1 ≤ q := Nat.lt_succ_iff.mp w.1.2.2.2
  have hlt_k : midWindowLeft w + t.1 < w.1.1.1 := by
    have := w.2.2.1
    dsimp [midWindowRight, midWindowLeft] at ht ⊢
    omega
  have hcol : (fun a : Fin (w.1.1.1 + 1) ↦
        A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩ ⟨q + t.1, by omega⟩) =
      fun a ↦ midWindowBase A w a ⟨midWindowLeft w + t.1, hlt_k⟩ := by
    ext a
    simp only [midWindowBase, Matrix.submatrix_apply]
    congr 1
    ext
    dsimp [midWindowLeft]
    omega
  rw [hcol]
  exact det_insertCol_col_eq_zero (midWindowBase A w) (midWindowPos w) _

private lemma midWindowTermCoeff_eq_zero_of_lt {m q p : ℕ}
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) {pc : ℕ} (hpc : pc ≤ q)
    (w : MidWindow m q p) {t : Fin pc} (ht : t.1 < midWindowMin w) :
    midWindowTermCoeff A hpc w t = 0 := by
  have htl : t.1 < midWindowLeft w := lt_of_lt_of_le ht (min_le_left _ _)
  have htr : t.1 < midWindowRight w := lt_of_lt_of_le ht (min_le_right _ _)
  dsimp [midWindowTermCoeff]
  rw [det_midWindow_left_eq_zero_of_lt A hpc w htl,
    det_midWindow_right_eq_zero_of_lt A hpc w htr]
  ring

private lemma pow_mul_det_midWindow_left_pos {m q p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin (2 * q)) ℝ} (hA : A.HasSignedContiguousMinorsOfOrderWith p ε)
    (w : MidWindow m q p) (hlq : midWindowLeft w < q) :
    0 < (ε (w.1.1.1 + 1) : ℝ) * ((-1 : ℝ) ^ midWindowLeft w *
      (insertCol (midWindowBase A w) (midWindowPos w)
        (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩
          ⟨q - 1 - midWindowLeft w, by omega⟩)).det) := by
  have hj₀ : w.1.2.2.1 ≤ q := Nat.lt_succ_iff.mp w.1.2.2.2
  have hj_left : (w.1.2.2.1 - 1) + (w.1.1.1 + 1) ≤ 2 * q := by
    have := w.2.2.2
    dsimp [midWindowLeft] at hlq
    omega
  have hid : insertCol (midWindowBase A w) 0
      (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩
        ⟨q - 1 - midWindowLeft w, by omega⟩) =
      A.contiguousSubmatrix (w.1.1.1 + 1) w.2.1 hj_left := by
    ext a b
    refine Fin.cases ?_ (fun b' ↦ ?_) b
    · rw [insertCol_zero, prependCol_apply_zero, Matrix.contiguousSubmatrix_apply]
      congr 1
      ext
      dsimp [midWindowLeft] at hlq ⊢
      omega
    · rw [insertCol_zero, prependCol_apply_succ, Matrix.contiguousSubmatrix_apply]
      simp only [midWindowBase, Matrix.submatrix_apply]
      congr 1
      ext
      dsimp [midWindowLeft] at hlq
      simp
      omega
  rw [det_insertCol_eq_pow_mul_zero, hid]
  have hpos : midWindowPos w = ⟨midWindowLeft w, _⟩ := rfl
  have hsq : (-1 : ℝ) ^ midWindowLeft w * (-1 : ℝ) ^ (midWindowPos w).1 = 1 := by
    change (-1 : ℝ) ^ midWindowLeft w * (-1 : ℝ) ^ midWindowLeft w = 1
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← mul_assoc ((-1 : ℝ) ^ midWindowLeft w), hsq, one_mul]
  exact hA (Nat.succ_pos _) (Nat.succ_le_of_lt w.1.1.2) w.2.1 hj_left

private lemma pow_mul_det_midWindow_right_pos {m q p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin (2 * q)) ℝ} (hA : A.HasSignedContiguousMinorsOfOrderWith p ε)
    (w : MidWindow m q p) (hrq : midWindowRight w < q) :
    0 < (ε (w.1.1.1 + 1) : ℝ) * ((-1 : ℝ) ^ midWindowRight w *
      (insertCol (midWindowBase A w) (midWindowPos w)
        (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩
          ⟨q + midWindowRight w, by omega⟩)).det) := by
  have hj₀ : w.1.2.2.1 ≤ q := Nat.lt_succ_iff.mp w.1.2.2.2
  have hj_right : w.1.2.2.1 + (w.1.1.1 + 1) ≤ 2 * q := by
    have := w.2.2.1
    dsimp [midWindowRight, midWindowLeft] at hrq
    omega
  have hid : insertCol (midWindowBase A w) (Fin.last w.1.1.1)
      (fun a ↦ A ⟨w.1.2.1.1 + a.1, by have := w.2.1; omega⟩
        ⟨q + midWindowRight w, by omega⟩) =
      A.contiguousSubmatrix (w.1.1.1 + 1) w.2.1 hj_right := by
    ext a b
    refine Fin.lastCases ?_ (fun b' ↦ ?_) b
    · rw [insertCol_last, appendCol_apply_last, Matrix.contiguousSubmatrix_apply]
      congr 1
      ext
      have := w.2.2.1
      dsimp [midWindowRight, midWindowLeft]
      omega
    · rw [insertCol_last, appendCol_apply_castSucc, Matrix.contiguousSubmatrix_apply]
      simp only [midWindowBase, Matrix.submatrix_apply]
      congr 1
  rw [det_insertCol_eq_pow_mul_last, hid]
  have hsq : (-1 : ℝ) ^ midWindowRight w * (-1 : ℝ) ^ (w.1.1.1 - (midWindowPos w).1) = 1 := by
    change (-1 : ℝ) ^ midWindowRight w * (-1 : ℝ) ^ midWindowRight w = 1
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [← mul_assoc ((-1 : ℝ) ^ midWindowRight w), hsq, one_mul]
  exact hA (Nat.succ_pos _) (Nat.succ_le_of_lt w.1.1.2) w.2.1 hj_right

private lemma sign_mul_midWindowTermCoeff_min_pos {m q p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin (2 * q)) ℝ} (hA : A.HasSignedContiguousMinorsOfOrderWith p ε)
    (hq : (p + 1) / 2 ≤ q) (w : MidWindow m q p) :
    0 < (ε (w.1.1.1 + 1) : ℝ) *
      midWindowTermCoeff A hq w ⟨midWindowMin w, midWindowMin_lt w⟩ := by
  have hs_lt_q : midWindowMin w < q := lt_of_lt_of_le (midWindowMin_lt w) hq
  rcases lt_trichotomy (midWindowLeft w) (midWindowRight w) with hlr | hlr | hrl
  · have hs : midWindowMin w = midWindowLeft w := min_eq_left hlr.le
    have htr : (⟨midWindowMin w, midWindowMin_lt w⟩ : Fin ((p + 1) / 2)).1 < midWindowRight w := by
      simp [hs, hlr]
    dsimp [midWindowTermCoeff]
    rw [det_midWindow_right_eq_zero_of_lt A hq w htr, add_zero]
    have hlq : midWindowLeft w < q := hs ▸ hs_lt_q
    simpa [hs] using pow_mul_det_midWindow_left_pos hA w hlq
  · have hsL : midWindowMin w = midWindowLeft w := min_eq_left hlr.le
    have hsR : midWindowMin w = midWindowRight w := min_eq_right hlr.ge
    have hlq : midWindowLeft w < q := hsL ▸ hs_lt_q
    have hrq : midWindowRight w < q := hsR ▸ hs_lt_q
    have hposL := pow_mul_det_midWindow_left_pos hA w hlq
    have hposR := pow_mul_det_midWindow_right_pos hA w hrq
    dsimp [midWindowTermCoeff]
    rw [mul_add, mul_add]
    exact add_pos (by simpa [hsL] using hposL) (by simpa [hsR] using hposR)
  · have hs : midWindowMin w = midWindowRight w := min_eq_right hrl.le
    have htl : (⟨midWindowMin w, midWindowMin_lt w⟩ : Fin ((p + 1) / 2)).1 < midWindowLeft w := by
      simp [hs, hrl]
    dsimp [midWindowTermCoeff]
    rw [det_midWindow_left_eq_zero_of_lt A hq w htl, zero_add]
    have hrq : midWindowRight w < q := hs ▸ hs_lt_q
    simpa [hs] using pow_mul_det_midWindow_right_pos hA w hrq

/-! #### Downward-induction construction of positive coefficients `y : Fin ((p + 1) / 2) → ℝ` -/

private lemma sum_fin_eq_add_filter_gt {pc s : ℕ} (hs : s < pc) (f : Fin pc → ℝ)
    (hzero : ∀ t : Fin pc, t.1 < s → f t = 0) :
    ∑ t : Fin pc, f t =
      f ⟨s, hs⟩ + ∑ t ∈ Finset.univ.filter (fun t : Fin pc ↦ s < t.1), f t := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨s, hs⟩)]
  congr 1
  refine (Finset.sum_subset (fun t ht ↦ ?_) (fun t ht hnot ↦ ?_)).symm
  · rw [Finset.mem_filter] at ht
    exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; exact lt_irrefl s ht.2, ht.1⟩
  · rw [Finset.mem_erase] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hlt : t.1 < s := by
      have hne : t.1 ≠ s := fun h ↦ ht.1 (Fin.ext h)
      omega
    exact hzero t hlt

private lemma linear_lower_bound_step {ι : Type*} (W : Finset ι) (α β : ι → ℝ)
    (hα : ∀ w ∈ W, 0 < α w) :
    let y₀ := 1 + ∑ w ∈ W, |β w| / α w
    0 < y₀ ∧ ∀ w ∈ W, 0 < y₀ * α w + β w := by
  intro y₀
  have hsum_nonneg : 0 ≤ ∑ w ∈ W, |β w| / α w :=
    Finset.sum_nonneg fun w hw ↦ div_nonneg (abs_nonneg _) (hα w hw).le
  refine ⟨by dsimp [y₀]; linarith, fun w₀ hw₀ ↦ ?_⟩
  have hle : |β w₀| / α w₀ ≤ ∑ w ∈ W, |β w| / α w :=
    Finset.single_le_sum (fun w hw ↦ div_nonneg (abs_nonneg _) (hα w hw).le) hw₀
  have hlt : |β w₀| / α w₀ < y₀ := by dsimp [y₀]; linarith
  have hmul : |β w₀| < y₀ * α w₀ := (div_lt_iff₀ (hα w₀ hw₀)).mp hlt
  have hneg : -β w₀ ≤ |β w₀| := neg_le_abs (β w₀)
  linarith

private noncomputable def buildMiddleCoeffs {m q p : ℕ} (ε : ℕ → ℤˣ)
    (A : Matrix (Fin m) (Fin (2 * q)) ℝ) (hq : (p + 1) / 2 ≤ q) :
    ℕ → (Fin ((p + 1) / 2) → ℝ)
  | 0 => fun _ ↦ 1
  | n + 1 =>
    let prev := buildMiddleCoeffs ε A hq n
    if hn : n < (p + 1) / 2 then
      let s := (p + 1) / 2 - 1 - n
      let hs : s < (p + 1) / 2 := by omega
      let W : Finset (MidWindow m q p) :=
        Finset.univ.filter (fun w ↦ midWindowMin w = s)
      let α : MidWindow m q p → ℝ := fun w ↦
        (ε (w.1.1.1 + 1) : ℝ) * midWindowTermCoeff A hq w ⟨s, hs⟩
      let β : MidWindow m q p → ℝ := fun w ↦
        ∑ t ∈ Finset.univ.filter (fun t : Fin ((p + 1) / 2) ↦ s < t.1),
          prev t * ((ε (w.1.1.1 + 1) : ℝ) * midWindowTermCoeff A hq w t)
      Function.update prev ⟨s, hs⟩ (1 + ∑ w ∈ W, |β w| / α w)
    else
      prev

private lemma buildMiddleCoeffs_pos_and_minors {m q p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin (2 * q)) ℝ} (hA : A.HasSignedContiguousMinorsOfOrderWith p ε)
    (hq : (p + 1) / 2 ≤ q) :
    ∀ n : ℕ, n ≤ (p + 1) / 2 →
      (∀ t : Fin ((p + 1) / 2), 0 < buildMiddleCoeffs ε A hq n t) ∧
      (∀ w : MidWindow m q p, (p + 1) / 2 - n ≤ midWindowMin w →
        0 < (ε (w.1.1.1 + 1) : ℝ) *
          ∑ t : Fin ((p + 1) / 2), buildMiddleCoeffs ε A hq n t * midWindowTermCoeff A hq w t) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ ↦ zero_lt_one, fun w hw ↦ ?_⟩
    exact absurd (lt_of_le_of_lt hw (midWindowMin_lt w)) (by simp)
  | succ n ih =>
    intro hn_le
    have hn : n < (p + 1) / 2 := Nat.lt_of_succ_le hn_le
    obtain ⟨hpos_prev, hmin_prev⟩ := ih hn.le
    let prev := buildMiddleCoeffs ε A hq n
    let s := (p + 1) / 2 - 1 - n
    have hs : s < (p + 1) / 2 := by omega
    let W : Finset (MidWindow m q p) := Finset.univ.filter (fun w ↦ midWindowMin w = s)
    let α : MidWindow m q p → ℝ := fun w ↦
      (ε (w.1.1.1 + 1) : ℝ) * midWindowTermCoeff A hq w ⟨s, hs⟩
    let β : MidWindow m q p → ℝ := fun w ↦
      ∑ t ∈ Finset.univ.filter (fun t : Fin ((p + 1) / 2) ↦ s < t.1),
        prev t * ((ε (w.1.1.1 + 1) : ℝ) * midWindowTermCoeff A hq w t)
    have hα_pos : ∀ w ∈ W, 0 < α w := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hfin : (⟨s, hs⟩ : Fin ((p + 1) / 2)) = ⟨midWindowMin w, midWindowMin_lt w⟩ :=
        Fin.ext hw.2.symm
      dsimp [α]
      rw [hfin]
      exact sign_mul_midWindowTermCoeff_min_pos hA hq w
    obtain ⟨hy₀_pos, hy₀_bound⟩ := linear_lower_bound_step W α β hα_pos
    have hstep : buildMiddleCoeffs ε A hq (n + 1) =
        Function.update prev ⟨s, hs⟩ (1 + ∑ w ∈ W, |β w| / α w) := by
      simp [buildMiddleCoeffs, dite_eq_left hn, prev, s, W, α, β]
    rw [hstep]
    refine ⟨fun t ↦ ?_, fun w hw ↦ ?_⟩
    · by_cases hts : t = ⟨s, hs⟩
      · subst hts
        simpa using hy₀_pos
      · simpa [hts] using hpos_prev t
    · have hs_le : s ≤ midWindowMin w := by omega
      rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
      · have hwW : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hs_eq.symm⟩
        have hsplit := sum_fin_eq_add_filter_gt hs
          (fun t ↦ Function.update prev ⟨s, hs⟩ (1 + ∑ w' ∈ W, |β w'| / α w') t *
            ((ε (w.1.1.1 + 1) : ℝ) * midWindowTermCoeff A hq w t))
          (fun t htl ↦ by
            rw [midWindowTermCoeff_eq_zero_of_lt A hq w (hs_eq ▸ htl), mul_zero, mul_zero])
        have hmul_sum : (ε (w.1.1.1 + 1) : ℝ) *
            ∑ t : Fin ((p + 1) / 2),
              Function.update prev ⟨s, hs⟩ (1 + ∑ w' ∈ W, |β w'| / α w') t *
                midWindowTermCoeff A hq w t =
            ∑ t : Fin ((p + 1) / 2),
              Function.update prev ⟨s, hs⟩ (1 + ∑ w' ∈ W, |β w'| / α w') t *
                ((ε (w.1.1.1 + 1) : ℝ) * midWindowTermCoeff A hq w t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
        rw [hmul_sum, hsplit, Function.update_self]
        have htail : (∑ t ∈ Finset.univ.filter (fun t : Fin ((p + 1) / 2) ↦ s < t.1),
              Function.update prev ⟨s, hs⟩ (1 + ∑ w' ∈ W, |β w'| / α w') t *
                ((ε (w.1.1.1 + 1) : ℝ) * midWindowTermCoeff A hq w t)) = β w := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_filter] at ht
          have hne : t ≠ ⟨s, hs⟩ := fun h ↦ by subst h; exact lt_irrefl s ht.2
          rw [Function.update_of_ne hne]
        rw [htail]
        exact hy₀_bound w hwW
      · have hw_prev : (p + 1) / 2 - n ≤ midWindowMin w := by omega
        have hsum_eq : (∑ t : Fin ((p + 1) / 2),
              Function.update prev ⟨s, hs⟩ (1 + ∑ w' ∈ W, |β w'| / α w') t *
                midWindowTermCoeff A hq w t) =
            ∑ t : Fin ((p + 1) / 2), prev t * midWindowTermCoeff A hq w t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases hts : t = ⟨s, hs⟩
          · subst hts
            rw [midWindowTermCoeff_eq_zero_of_lt A hq w hs_lt, mul_zero, mul_zero]
          · rw [Function.update_of_ne hts]
        rw [hsum_eq]
        exact hmin_prev w hw_prev

/-- **Unified middle-column insertion with explicit positive alternating combination**: if `A` is
an `m × (2 * q)` real matrix that is strictly sign-regular of order `p` with sign pattern `ε` and
`(p + 1) / 2 ≤ q`, there exist strictly positive scalars `y : Fin ((p + 1) / 2) → ℝ` such that
inserting `middleComboCol A hq y` at the middle column index `q` preserves strict sign-regularity
of order `p` with sign pattern `ε`. -/
theorem exists_pos_coeffs_middle_insertCol_ofOrderWith {m q p : ℕ}
    (hq : (p + 1) / 2 ≤ q) {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin (2 * q)) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    ∃ y : Fin ((p + 1) / 2) → ℝ,
      (∀ t, 0 < y t) ∧
      (insertCol A ⟨q, by omega⟩ (middleComboCol A hq y)).IsStrictlySignRegularOfOrderWith p ε := by
  have hA_contig : A.HasSignedContiguousMinorsOfOrderWith p ε :=
    (karlin_isStrictlySignRegularOfOrderWith_iff p ε A).mp hA
  obtain ⟨hy_pos, hy_min⟩ := buildMiddleCoeffs_pos_and_minors hA_contig hq ((p + 1) / 2) le_rfl
  let y := buildMiddleCoeffs ε A hq ((p + 1) / 2)
  refine ⟨y, hy_pos, (karlin_isStrictlySignRegularOfOrderWith_iff p ε _).mpr ?_⟩
  intro d hd1 hdp i₀ j₀ hi hj
  by_cases hj_le : j₀ + d ≤ q
  · rw [contiguousSubmatrix_insertCol_of_le_mid A (middleComboCol A hq y) hi hj hj_le]
    exact hA_contig hd1 hdp hi (by omega)
  · by_cases hj_gt : q + 1 ≤ j₀
    · rw [contiguousSubmatrix_insertCol_of_mid_lt A (middleComboCol A hq y) hi hj hj_gt]
      exact hA_contig hd1 hdp hi (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      have hqlt : q < j₀ + (k + 1) := by omega
      let w : MidWindow m q p :=
        ⟨(⟨k, by omega⟩, ⟨i₀, by omega⟩, ⟨j₀, by omega⟩), ⟨hi, hqlt, hj⟩⟩
      have hdet := det_contiguousSubmatrix_middleComboCol_eq A hq y w
      change 0 < (ε (w.1.1.1 + 1) : ℝ) *
        ((insertCol A ⟨q, by omega⟩ (middleComboCol A hq y)).contiguousSubmatrix
          (w.1.1.1 + 1) w.2.1 w.2.2.2).det
      rw [hdet]
      exact hy_min w (by simp)

/-- **Unified middle-column insertion for order-bounded strict sign-regularity**: if `A` is an
`m × (2 * q)` real matrix that is strictly sign-regular of order `p` with sign pattern `ε` and
`(p + 1) / 2 ≤ q`, there exists a column `c : Fin m → ℝ` whose insertion at the middle index `q`
produces an `m × (2 * q + 1)` matrix strictly sign-regular of order `p` with sign pattern `ε`. -/
theorem exists_middle_insertCol_isStrictlySignRegularOfOrderWith {m q p : ℕ}
    (hq : (p + 1) / 2 ≤ q) {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin (2 * q)) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    ∃ c : Fin m → ℝ,
      (insertCol A ⟨q, by omega⟩ c).IsStrictlySignRegularOfOrderWith p ε := by
  obtain ⟨y, _, hy⟩ := exists_pos_coeffs_middle_insertCol_ofOrderWith hq hA
  exact ⟨middleComboCol A hq y, hy⟩

/-- **Unified middle-row insertion for order-bounded strict sign-regularity**: if `A` is a
`(2 * q) × n` real matrix that is strictly sign-regular of order `p` with sign pattern `ε` and
`(p + 1) / 2 ≤ q`, there exists a row `r : Fin n → ℝ` whose insertion at the middle index `q`
produces a `(2 * q + 1) × n` matrix strictly sign-regular of order `p` with sign pattern `ε`. -/
theorem exists_middle_insertRow_isStrictlySignRegularOfOrderWith {q n p : ℕ}
    (hq : (p + 1) / 2 ≤ q) {ε : ℕ → ℤˣ} {A : Matrix (Fin (2 * q)) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    ∃ r : Fin n → ℝ,
      (insertRow A ⟨q, by omega⟩ r).IsStrictlySignRegularOfOrderWith p ε := by
  obtain ⟨r, hr⟩ := exists_middle_insertCol_isStrictlySignRegularOfOrderWith hq hA.transpose
  exact ⟨r, by simpa using hr.transpose⟩

end MiddleEngine

/-! ### 2. Even-order square middle line insertion -/

section EvenSquare

/-- Every `(2 * n) × (2 * n)` real matrix `A` that is strictly sign-regular with sign pattern `ε`
admits strictly positive coefficients `y : Fin n → ℝ` such that inserting the alternating symmetric
combination `∑ i : Fin n, (-1) ^ i.1 * y i * (A · (n - 1 - i.1) + A · (n + i.1))` at the middle
column index `n` yields a `(2 * n) × (2 * n + 1)` strictly sign-regular matrix with sign pattern
`ε`. -/
theorem exists_pos_coeffs_middle_insertCol_even_square {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ y : Fin n → ℝ,
      (∀ i, 0 < y i) ∧
      (insertCol A ⟨n, by omega⟩
        (fun r ↦ ∑ i : Fin n, (-1 : ℝ) ^ i.1 * y i *
          (A r ⟨n - 1 - i.1, by omega⟩ +
            A r ⟨n + i.1, by omega⟩))).IsStrictlySignRegularWith ε := by
  have hpc_eq : (2 * n + 1) / 2 = n := by omega
  have hq : (2 * n + 1) / 2 ≤ n := hpc_eq.le
  obtain ⟨y', hy'_pos, hy'_ssr⟩ :=
    exists_pos_coeffs_middle_insertCol_ofOrderWith hq (hA.ofOrder (2 * n))
  let e : Fin n ≃ Fin ((2 * n + 1) / 2) := finCongr hpc_eq.symm
  refine ⟨fun i ↦ y' (e i), fun i ↦ hy'_pos (e i), ?_⟩
  have hcol : (fun r : Fin (2 * n) ↦ ∑ i : Fin n, (-1 : ℝ) ^ i.1 * y' (e i) *
        (A r ⟨n - 1 - i.1, by omega⟩ + A r ⟨n + i.1, by omega⟩)) =
      middleComboCol A hq y' := by
    ext r
    rw [middleComboCol_apply, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [e]
  rw [hcol]
  exact (Matrix.isStrictlySignRegularWith_iff_ofOrder ε
    (insertCol A ⟨n, by omega⟩ (middleComboCol A hq y')) (by omega)).mpr hy'_ssr

/-- **Middle-column insertion for even-order square SSR matrices**: given any `(2 * n) × (2 * n)`
real matrix `A` that is strictly sign-regular with sign pattern `ε`, one can insert a column at the
middle index `n` so that the resulting `(2 * n) × (2 * n + 1)` matrix remains strictly sign-regular
with sign pattern `ε`. -/
theorem exists_middle_insertCol_even_square {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ c : Fin (2 * n) → ℝ,
      (insertCol A ⟨n, by omega⟩ c).IsStrictlySignRegularWith ε := by
  obtain ⟨y, _, hy⟩ := exists_pos_coeffs_middle_insertCol_even_square hA
  exact ⟨_, hy⟩

/-- **Middle-row insertion for even-order square SSR matrices**: given any `(2 * n) × (2 * n)` real
matrix `A` that is strictly sign-regular with sign pattern `ε`, one can insert a row at the middle
index `n` so that the resulting `(2 * n + 1) × (2 * n)` matrix remains strictly sign-regular with
sign pattern `ε`. -/
theorem exists_middle_insertRow_even_square {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ r : Fin (2 * n) → ℝ,
      (insertRow A ⟨n, by omega⟩ r).IsStrictlySignRegularWith ε := by
  obtain ⟨r, hr⟩ := exists_middle_insertCol_even_square hA.transpose
  exact ⟨r, by simpa using hr.transpose⟩

/-- **Even-order square middle line insertion (fixed sign pattern)**: into any `(2 * n) × (2 * n)`
real matrix that is strictly sign-regular with sign pattern `ε`, one can insert either a middle
column or a middle row at index `n` while preserving strict sign-regularity with sign pattern
`ε`. -/
theorem even_square_middle_line_insertion {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    (∃ c : Fin (2 * n) → ℝ, (insertCol A ⟨n, by omega⟩ c).IsStrictlySignRegularWith ε) ∧
    (∃ r : Fin (2 * n) → ℝ, (insertRow A ⟨n, by omega⟩ r).IsStrictlySignRegularWith ε) :=
  ⟨exists_middle_insertCol_even_square hA, exists_middle_insertRow_even_square hA⟩

/-- Pattern-free middle-column insertion for even-order square strictly sign-regular matrices. -/
theorem exists_middle_insertCol_even_square_ssr {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsStrictlySignRegular) :
    ∃ c : Fin (2 * n) → ℝ, (insertCol A ⟨n, by omega⟩ c).IsStrictlySignRegular := by
  obtain ⟨ε, hε⟩ := hA
  obtain ⟨c, hc⟩ := exists_middle_insertCol_even_square hε
  exact ⟨c, ε, hc⟩

/-- Pattern-free middle-row insertion for even-order square strictly sign-regular matrices. -/
theorem exists_middle_insertRow_even_square_ssr {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsStrictlySignRegular) :
    ∃ r : Fin (2 * n) → ℝ, (insertRow A ⟨n, by omega⟩ r).IsStrictlySignRegular := by
  obtain ⟨ε, hε⟩ := hA
  obtain ⟨r, hr⟩ := exists_middle_insertRow_even_square hε
  exact ⟨r, ε, hr⟩

/-- **Even-order square middle line insertion (pattern-free)**: into any `(2 * n) × (2 * n)` real
strictly sign-regular matrix, one can insert either a middle column or a middle row at index `n`
resulting in another strictly sign-regular matrix. -/
theorem even_square_middle_line_insertion_ssr {n : ℕ}
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hA : A.IsStrictlySignRegular) :
    (∃ c : Fin (2 * n) → ℝ, (insertCol A ⟨n, by omega⟩ c).IsStrictlySignRegular) ∧
    (∃ r : Fin (2 * n) → ℝ, (insertRow A ⟨n, by omega⟩ r).IsStrictlySignRegular) :=
  ⟨exists_middle_insertCol_even_square_ssr hA, exists_middle_insertRow_even_square_ssr hA⟩

end EvenSquare

end Papers.arxiv_2411_14287
