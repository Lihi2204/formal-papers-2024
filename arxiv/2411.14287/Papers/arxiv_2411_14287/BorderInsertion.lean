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

import Mathlib.GroupTheory.Perm.Fin

/-!
# Border Line Insertion and Constructive Left-Column Extension

Constructive downward-recursive left-column insertion (`addColLeft`, `addColLeftOfOrder`, and
right-border counterpart `appendColOfOrder`) together with border line insertion theorems for
square, wide (`m ≤ n`), tall (`n < m`), arbitrary-dimension, and order-`p` strictly sign-regular
real matrices.

All results in this module are proved under standard Lean axioms.

## Main declarations

* Constructive left-column insertion: `addColLeftBound`, `addColLeftCoeffs`, `addColLeftCol`,
  `addColLeft`, together with `_def` and `_apply` lemmas, `addColLeftCoeffs_last`,
  `addColLeftCoeffs_of_lt`, `lt_addColLeftCoeffs_of_lt`, `one_half_le_addColLeftCoeffs`,
  `addColLeftCoeffs_pos`, `addColLeft_denom_ne_zero`,
  `det_contiguousSubmatrix_prependCol_linear_combination`,
  `det_contiguousSubmatrix_addColLeft_zero`, `det_contiguousSubmatrix_addColLeft_top`,
  `contiguousMinor_addColLeft_zero_sign`, `isStrictlySignRegularOfOrderWith_addColLeft`,
  `isStrictlySignRegularWith_addColLeft_of_le`, `hasVanishingMinorsAbove_addColLeft`,
  `isStrictlySignRegularOfOrderWith_addColLeft_of_gt`, and
  `hasVanishingMinorsAbove_addColLeft_of_gt`.
* Constructive order-`p` border column insertion: `addColLeftOfOrder`, `appendColOfOrder`,
  `addColLeftOfOrder_def`, `addColLeftOfOrder_of_le`, `appendColOfOrder_def`,
  `appendColOfOrder_of_le`, `addColLeftOfOrder_exchangeMatrix_mul_exchangeMatrix`,
  `isStrictlySignRegularOfOrderWith_addColLeftOfOrder`, and
  `isStrictlySignRegularOfOrderWith_appendColOfOrder`.
* Square border line insertion: `exists_pos_coeffs_prependCol_square`,
  `exists_prependCol_square_isStrictlySignRegularWith`,
  `exists_appendCol_square_isStrictlySignRegularWith`,
  `exists_prependRow_square_isStrictlySignRegularWith`,
  `exists_appendRow_square_isStrictlySignRegularWith`, and `square_border_line_insertion`.
* Wide/tall pattern-preserving border line insertion (`m ≤ n`, `n ≤ m`, and `n < m`):
  `exists_prependCol_isStrictlySignRegularWith_of_le`,
  `exists_appendCol_isStrictlySignRegularWith_of_le`,
  `exists_prependRow_isStrictlySignRegularWith_of_ge`,
  `exists_appendRow_isStrictlySignRegularWith_of_ge`,
  `exists_prependCol_isStrictlySignRegularWith_of_gt`,
  `exists_appendCol_isStrictlySignRegularWith_of_gt`,
  `exists_prependCol_isStrictlySignRegularWith_update_of_gt`, and
  `exists_appendCol_isStrictlySignRegularWith_update_of_gt`.
* General border line insertion for all matrix sizes:
  `exists_prependCol_isStrictlySignRegularWith`, `exists_appendCol_isStrictlySignRegularWith`,
  `exists_prependRow_isStrictlySignRegularWith`, `exists_appendRow_isStrictlySignRegularWith`,
  `exists_prependCol_isStrictlySignRegularWith_of_pattern`,
  `exists_appendCol_isStrictlySignRegularWith_of_pattern`,
  `exists_prependRow_isStrictlySignRegularWith_of_pattern`,
  `exists_appendRow_isStrictlySignRegularWith_of_pattern`,
  `border_line_insertion_with`, and `border_line_insertion`.
* Order-`p` border line insertion: `exists_prependCol_isStrictlySignRegularOfOrderWith`,
  `exists_appendCol_isStrictlySignRegularOfOrderWith`,
  `exists_prependRow_isStrictlySignRegularOfOrderWith`,
  `exists_appendRow_isStrictlySignRegularOfOrderWith`,
  `border_line_insertion_ofOrderWith`, `border_line_insertion_ofOrderWith_of_lt_min`, and
  `border_line_insertion_ofOrder`.

## Source correspondence

* `main.tex` (`arXiv:2411.14287v2`):
  - Section 4, Algorithm 1 (`add_col_left`, lines 505–541)
    and Section 2 (`main.tex` lines 204–236) -> `addColLeftBound`, `addColLeftCoeffs`,
    `addColLeftCol`, `addColLeft`, `isStrictlySignRegularOfOrderWith_addColLeft`,
    `isStrictlySignRegularWith_addColLeft_of_le`, and `hasVanishingMinorsAbove_addColLeft_of_gt`.
  - Theorem 2.5 ->
    `exists_pos_coeffs_prependCol_square`, `exists_prependCol_square_isStrictlySignRegularWith`,
    `exists_appendCol_square_isStrictlySignRegularWith`,
    `exists_prependRow_square_isStrictlySignRegularWith`,
    `exists_appendRow_square_isStrictlySignRegularWith`, and `square_border_line_insertion`.
  - Remark 2.6 ->
    `exists_prependCol_isStrictlySignRegularWith_of_le`,
    `exists_appendCol_isStrictlySignRegularWith_of_le`,
    `exists_prependRow_isStrictlySignRegularWith_of_ge`, and
    `exists_appendRow_isStrictlySignRegularWith_of_ge`.
  - Theorem 2.7 ->
    `exists_prependCol_isStrictlySignRegularWith_of_gt`,
    `exists_appendCol_isStrictlySignRegularWith_of_gt`,
    `exists_prependCol_isStrictlySignRegularWith_update_of_gt`, and
    `exists_appendCol_isStrictlySignRegularWith_update_of_gt`.
  - Theorem A -> `exists_prependCol_isStrictlySignRegularWith`,
    `exists_appendCol_isStrictlySignRegularWith`, `exists_prependRow_isStrictlySignRegularWith`,
    `exists_appendRow_isStrictlySignRegularWith`, `border_line_insertion_with`, and
    `border_line_insertion`.
  - Remark 2.8 -> `addColLeftOfOrder`, `appendColOfOrder`,
    `isStrictlySignRegularOfOrderWith_addColLeftOfOrder`,
    `isStrictlySignRegularOfOrderWith_appendColOfOrder`,
    `exists_prependCol_isStrictlySignRegularOfOrderWith`,
    `exists_appendCol_isStrictlySignRegularOfOrderWith`,
    `exists_prependRow_isStrictlySignRegularOfOrderWith`,
    `exists_appendRow_isStrictlySignRegularOfOrderWith`,
    `border_line_insertion_ofOrderWith`, `border_line_insertion_ofOrderWith_of_lt_min`, and
    `border_line_insertion_ofOrder`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2411_14287

/-! ### 1. Constructive left-column insertion -/

section AddColLeft

/-- Lower-bound ratio at the contiguous row window `{i₀, …, i₀ + k}` of cardinality `k + 1` in the
downward recursion for left-border column insertion. -/
noncomputable def addColLeftBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin (min m n) → ℝ) (k : Fin (min m n)) (i₀ : Fin (m - k.1)) : ℝ :=
  (- ∑ i ∈ Finset.Ioi k, (-1 : ℝ) ^ (i.1 + k.1) * y i *
      (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀.1 + a.1, by omega⟩)
        (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1, by omega⟩)).det) /
    (A.contiguousSubmatrix (k.1 + 1) (i₀ := i₀.1) (j₀ := 0) (by omega) (by omega)).det

theorem addColLeftBound_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin (min m n) → ℝ) (k : Fin (min m n)) (i₀ : Fin (m - k.1)) :
    addColLeftBound A y k i₀ =
      (- ∑ i ∈ Finset.Ioi k, (-1 : ℝ) ^ (i.1 + k.1) * y i *
          (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀.1 + a.1, by omega⟩)
            (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1, by omega⟩)).det) /
        (A.contiguousSubmatrix (k.1 + 1) (i₀ := i₀.1) (j₀ := 0) (by omega) (by omega)).det := rfl

/-- Positive coefficient vector `y : Fin (min m n) → ℝ` defined by downward recursion from
`min m n - 1` down to `0`: `1` at the top index `min m n - 1`, and `max 0 (max_I bound_I) + 1 / 2`
at each lower index `k`. -/
noncomputable def addColLeftCoeffs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin (min m n)) : ℝ :=
  if k.1 + 1 = min m n then 1
  else
    have hne : (Finset.univ : Finset (Fin (m - k.1))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (Finset.univ.image fun i₀ : Fin (m - k.1) ↦
      (- ∑ i ∈ (Finset.Ioi k).attach,
          (-1 : ℝ) ^ (i.1.1 + k.1) * addColLeftCoeffs A i.1 *
            (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀.1 + a.1, by omega⟩)
              (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1.1, by omega⟩)).det) /
        (A.contiguousSubmatrix (k.1 + 1) (i₀ := i₀.1) (j₀ := 0) (by omega) (by omega)).det).sup'
      (hne.image _) id ⊔ 0 + 1 / 2
termination_by min m n - 1 - k.1
decreasing_by
  have hi : k < i.1 := Finset.mem_Ioi.mp i.2
  change min m n - 1 - i.1.1 < min m n - 1 - k.1
  omega

/-- Left-border column vector constructed as the alternating linear combination of the first
`min m n` columns of `A` weighted by `addColLeftCoeffs A`. -/
noncomputable def addColLeftCol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Fin m → ℝ :=
  fun r ↦ ∑ i : Fin (min m n),
    (-1 : ℝ) ^ i.1 * addColLeftCoeffs A i * A r ⟨i.1, i.2.trans_le (min_le_right m n)⟩

theorem addColLeftCol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftCol A = fun r ↦ ∑ i : Fin (min m n),
      (-1 : ℝ) ^ i.1 * addColLeftCoeffs A i * A r ⟨i.1, i.2.trans_le (min_le_right m n)⟩ := rfl

@[simp, grind =]
theorem addColLeftCol_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    addColLeftCol A r = ∑ i : Fin (min m n),
      (-1 : ℝ) ^ i.1 * addColLeftCoeffs A i * A r ⟨i.1, i.2.trans_le (min_le_right m n)⟩ := rfl

/-- Constructive left-column extension prepending `addColLeftCol A` at column `0` of `A`. -/
noncomputable def addColLeft {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  prependCol A (addColLeftCol A)

theorem addColLeft_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeft A = prependCol A (addColLeftCol A) := rfl

@[simp, grind =]
theorem addColLeft_apply_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    addColLeft A i 0 = addColLeftCol A i :=
  prependCol_apply_zero A (addColLeftCol A) i

@[simp, grind =]
theorem addColLeft_apply_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    addColLeft A i j.succ = A i j :=
  prependCol_apply_succ A (addColLeftCol A) i j

@[simp, grind =]
theorem submatrix_addColLeft_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (addColLeft A).submatrix id Fin.succ = A :=
  submatrix_prependCol_succ A (addColLeftCol A)

/-- At the top index `min m n - 1`, `addColLeftCoeffs A` takes the value `1`. -/
theorem addColLeftCoeffs_last {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hmn : 1 ≤ min m n) :
    addColLeftCoeffs A ⟨min m n - 1, by omega⟩ = 1 := by
  rw [addColLeftCoeffs]
  have htop : (min m n - 1) + 1 = min m n := by omega
  simp [htop]

/-- For `k.1 + 1 < min m n`, `addColLeftCoeffs A k` equals `max 0 (sup_I bound_I) + 1 / 2`. -/
theorem addColLeftCoeffs_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin (min m n)) (hk : k.1 + 1 < min m n) :
    addColLeftCoeffs A k =
      (Finset.univ.image (addColLeftBound A (addColLeftCoeffs A) k)).sup'
        (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _) id ⊔ 0 + 1 / 2 := by
  conv_lhs => rw [addColLeftCoeffs]
  have hne_top : k.1 + 1 ≠ min m n := by omega
  simp only [hne_top, ↓reduceIte]
  have himg : (Finset.univ.image fun i₀ : Fin (m - k.1) ↦
        (- ∑ i ∈ (Finset.Ioi k).attach,
            (-1 : ℝ) ^ (i.1.1 + k.1) * addColLeftCoeffs A i.1 *
              (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀.1 + a.1, by omega⟩)
                (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1.1, by omega⟩)).det) /
          (A.contiguousSubmatrix (k.1 + 1) (i₀ := i₀.1) (j₀ := 0) (by omega) (by omega)).det) =
      Finset.univ.image (addColLeftBound A (addColLeftCoeffs A) k) := by
    congr 1
    ext i₀
    rw [addColLeftBound_def, Finset.sum_attach (Finset.Ioi k) fun i ↦
      (-1 : ℝ) ^ (i.1 + k.1) * addColLeftCoeffs A i *
        (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀.1 + a.1, by omega⟩)
          (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1, by omega⟩)).det]
  congr 2
  exact Finset.sup'_congr _ himg fun _ _ ↦ rfl

/-- For `k.1 + 1 < min m n`, `addColLeftCoeffs A k` strictly exceeds `addColLeftBound` at every
contiguous row window `i₀ : Fin (m - k.1)`. -/
theorem lt_addColLeftCoeffs_of_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin (min m n)) (hk : k.1 + 1 < min m n) (i₀ : Fin (m - k.1)) :
    addColLeftBound A (addColLeftCoeffs A) k i₀ < addColLeftCoeffs A k := by
  rw [addColLeftCoeffs_of_lt A k hk]
  let hs : (Finset.univ.image (addColLeftBound A (addColLeftCoeffs A) k)).Nonempty :=
    Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _
  let S : ℝ := (Finset.univ.image (addColLeftBound A (addColLeftCoeffs A) k)).sup' hs id
  have hmem : addColLeftBound A (addColLeftCoeffs A) k i₀ ∈
      Finset.univ.image (addColLeftBound A (addColLeftCoeffs A) k) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
  have hle : addColLeftBound A (addColLeftCoeffs A) k i₀ ≤ S :=
    Finset.le_sup' (f := id) hmem
  have hmax : S ≤ S ⊔ 0 := le_max_left S 0
  change addColLeftBound A (addColLeftCoeffs A) k i₀ < S ⊔ 0 + 1 / 2
  linarith

/-- Every entry of `addColLeftCoeffs A` is at least `1 / 2`. -/
theorem one_half_le_addColLeftCoeffs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    1 / 2 ≤ addColLeftCoeffs A i := by
  rw [addColLeftCoeffs]
  split_ifs
  · norm_num
  · dsimp only
    refine le_trans (by norm_num : (1 : ℝ) / 2 ≤ 0 + 1 / 2) ?_
    exact add_le_add (le_max_right _ 0) le_rfl

/-- Every coefficient produced by `addColLeftCoeffs A` is strictly positive. -/
theorem addColLeftCoeffs_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (min m n)) :
    0 < addColLeftCoeffs A i :=
  lt_of_lt_of_le (by norm_num) (one_half_le_addColLeftCoeffs A i)

/-- Nonvanishing denominator guard: for a strictly sign-regular matrix `A`, every leading-column
contiguous `(k + 1) × (k + 1)` minor has nonzero determinant. -/
theorem addColLeft_denom_ne_zero {m n : ℕ} {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularWith ε) {k i₀ : ℕ}
    (hi : i₀ + (k + 1) ≤ m) (hj : 0 + (k + 1) ≤ n) :
    (A.contiguousSubmatrix (k + 1) (i₀ := i₀) (j₀ := 0) hi hj).det ≠ 0 := by
  intro hzero
  have hpos := (karlin_isStrictlySignRegularWith_iff ε A).mp hA (Nat.succ_pos k) hi hj
  rw [hzero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma det_updateCol_finset_sum {α : Type*} {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℝ) (j : Fin r) (s : Finset α)
    (w : α → ℝ) (v : α → Fin r → ℝ) :
    (B.updateCol j (∑ x ∈ s, w x • v x)).det =
      ∑ x ∈ s, w x * (B.updateCol j (v x)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← zero_smul ℝ (0 : Fin r → ℝ), Matrix.det_updateCol_smul,
      zero_mul, Finset.sum_empty]
  | insert x s' hx ih =>
    rw [Finset.sum_insert hx, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Finset.sum_insert hx, ih]

private lemma cons_comp_finRotate {α : Type*} {k : ℕ} (x : α) (f : Fin k → α) :
    Fin.cons x f ∘ finRotate (k + 1) = Fin.snoc f x := by
  ext j
  simp only [Function.comp_apply]
  refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · have hlast : finRotate (k + 1) (Fin.last k) = 0 := by ext; simp
    rw [hlast, Fin.cons_zero, Fin.snoc_last]
  · have hcast : finRotate (k + 1) b.castSucc = b.succ := by ext; simp
    rw [hcast, Fin.cons_succ, Fin.snoc_castSucc]

private lemma det_submatrix_cons_eq_pow_mul_snoc {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (rows : Fin (k + 1) → Fin m)
    (cols₀ : Fin k → Fin n) (x : Fin n) :
    (A.submatrix rows (Fin.cons x cols₀)).det =
      (-1 : ℝ) ^ k * (A.submatrix rows (Fin.snoc cols₀ x)).det := by
  have hsnoc : A.submatrix rows (Fin.snoc cols₀ x) =
      (A.submatrix rows (Fin.cons x cols₀)).submatrix id (finRotate (k + 1)) := by
    rw [← cons_comp_finRotate x cols₀]
    rfl
  have hrot : (A.submatrix rows (Fin.snoc cols₀ x)).det =
      (-1 : ℝ) ^ k * (A.submatrix rows (Fin.cons x cols₀)).det := by
    rw [hsnoc, Matrix.det_permute', sign_finRotate]
    simp
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (A.submatrix rows (Fin.cons x cols₀)).det
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (A.submatrix rows (Fin.cons x cols₀)).det := by
          rw [hsq, one_mul]
    _ = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * (A.submatrix rows (Fin.cons x cols₀)).det) := by ring
    _ = (-1 : ℝ) ^ k * (A.submatrix rows (Fin.snoc cols₀ x)).det := by rw [← hrot]

/-- Determinant expansion for any `(k.1 + 1) × (k.1 + 1)` left-border contiguous minor of
`prependCol A c` when `c` is an alternating linear combination of the first `min m n` columns of
`A` with coefficients `y : Fin (min m n) → ℝ`. -/
theorem det_contiguousSubmatrix_prependCol_linear_combination {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin (min m n) → ℝ) (k : Fin (min m n))
    {i₀ : ℕ} (hi : i₀ + (k.1 + 1) ≤ m) (hj : 0 + (k.1 + 1) ≤ n + 1)
    (hj' : 0 + (k.1 + 1) ≤ n) :
    ((prependCol A (fun r ↦ ∑ i : Fin (min m n),
        (-1 : ℝ) ^ i.1 * y i * A r ⟨i.1, i.2.trans_le (min_le_right m n)⟩)).contiguousSubmatrix
        (k.1 + 1) hi hj).det =
      y k * (A.contiguousSubmatrix (k.1 + 1) hi hj').det +
        ∑ i ∈ Finset.Ioi k, (-1 : ℝ) ^ (i.1 + k.1) * y i *
          (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀ + a.1, by omega⟩)
            (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1, by omega⟩)).det := by
  let c : Fin m → ℝ := fun r ↦ ∑ i : Fin (min m n),
    (-1 : ℝ) ^ i.1 * y i * A r ⟨i.1, i.2.trans_le (min_le_right m n)⟩
  let rows : Fin (k.1 + 1) → Fin m := fun a ↦ ⟨i₀ + a.1, by omega⟩
  let cols₀ : Fin k.1 → Fin n := fun b ↦ ⟨b.1, by omega⟩
  let colIdx : Fin (min m n) → Fin n := fun i ↦ ⟨i.1, i.2.trans_le (min_le_right m n)⟩
  let M : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) ℝ :=
    (prependCol A c).contiguousSubmatrix (k.1 + 1) hi hj
  change M.det = _
  have hM_upd : M = M.updateCol 0
      (∑ i ∈ (Finset.univ : Finset (Fin (min m n))),
        ((-1 : ℝ) ^ i.1 * y i) • fun a : Fin (k.1 + 1) ↦ A (rows a) (colIdx i)) := by
    ext a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp [M, c, rows, colIdx, Finset.sum_apply]
    · simp [hb]
  have hcol_sub : ∀ i : Fin (min m n),
      M.updateCol 0 (fun a : Fin (k.1 + 1) ↦ A (rows a) (colIdx i)) =
        A.submatrix rows (Fin.cons (colIdx i) cols₀) := by
    intro i
    ext a b
    refine Fin.cases ?_ (fun b' ↦ ?_) b
    · simp
    · simp only [Matrix.updateCol_ne (Fin.succ_ne_zero b'), M, Matrix.contiguousSubmatrix_apply,
        Matrix.submatrix_apply, Fin.cons_succ]
      have hsucc : (⟨0 + b'.succ.1, by omega⟩ : Fin (n + 1)) = (cols₀ b').succ := by
        ext
        simp [cols₀]
      rw [hsucc, prependCol_apply_succ]
  have hdet_sum : M.det = ∑ i : Fin (min m n),
      ((-1 : ℝ) ^ i.1 * y i) * (A.submatrix rows (Fin.cons (colIdx i) cols₀)).det := by
    conv_lhs => rw [hM_upd]
    rw [det_updateCol_finset_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcol_sub i]
  rw [hdet_sum]
  have hvanish : ∀ i : Fin (min m n), i < k →
      ((-1 : ℝ) ^ i.1 * y i) * (A.submatrix rows (Fin.cons (colIdx i) cols₀)).det = 0 := by
    intro i hik
    have hdet0 : (A.submatrix rows (Fin.cons (colIdx i) cols₀)).det = 0 := by
      let b₀ : Fin k.1 := ⟨i.1, hik⟩
      refine Matrix.det_zero_of_column_eq (i := 0) (j := b₀.succ) (Fin.succ_ne_zero b₀).symm
        fun a ↦ ?_
      simp only [Matrix.submatrix_apply, Fin.cons_zero, Fin.cons_succ]
      have hidx : colIdx i = cols₀ b₀ := rfl
      rw [hidx]
    rw [hdet0, mul_zero]
  have hfilter : ∑ i : Fin (min m n),
        ((-1 : ℝ) ^ i.1 * y i) * (A.submatrix rows (Fin.cons (colIdx i) cols₀)).det =
      ∑ i ∈ Finset.Ici k,
        ((-1 : ℝ) ^ i.1 * y i) * (A.submatrix rows (Fin.cons (colIdx i) cols₀)).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_
    rw [Finset.mem_Ici, not_le] at hi_not
    exact hvanish i hi_not
  have hsplit : Finset.Ici k = insert k (Finset.Ioi k) := by
    ext i
    simp [le_iff_eq_or_lt]
  rw [hfilter, hsplit, Finset.sum_insert (by simp)]
  have hterm : ∀ i : Fin (min m n),
      ((-1 : ℝ) ^ i.1 * y i) * (A.submatrix rows (Fin.cons (colIdx i) cols₀)).det =
        (-1 : ℝ) ^ (i.1 + k.1) * y i * (A.submatrix rows (Fin.snoc cols₀ (colIdx i))).det := by
    intro i
    rw [det_submatrix_cons_eq_pow_mul_snoc, pow_add]
    ring
  rw [hterm k]
  have hk_lead : (-1 : ℝ) ^ (k.1 + k.1) * y k *
        (A.submatrix rows (Fin.snoc cols₀ (colIdx k))).det =
      y k * (A.contiguousSubmatrix (k.1 + 1) hi hj').det := by
    have hpow : (-1 : ℝ) ^ (k.1 + k.1) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    have hmat : A.submatrix rows (Fin.snoc cols₀ (colIdx k)) =
        A.contiguousSubmatrix (k.1 + 1) hi hj' := by
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.contiguousSubmatrix_apply, rows]
      refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · simp [Fin.snoc_last, colIdx]
      · simp [Fin.snoc_castSucc, cols₀]
    rw [hpow, one_mul, hmat]
  rw [hk_lead]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Determinant identity for any `(k.1 + 1) × (k.1 + 1)` left-border contiguous minor of
`addColLeft A`. -/
theorem det_contiguousSubmatrix_addColLeft_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin (min m n))
    {i₀ : ℕ} (hi : i₀ + (k.1 + 1) ≤ m) (hj : 0 + (k.1 + 1) ≤ n + 1)
    (hj' : 0 + (k.1 + 1) ≤ n) :
    ((addColLeft A).contiguousSubmatrix (k.1 + 1) hi hj).det =
      addColLeftCoeffs A k * (A.contiguousSubmatrix (k.1 + 1) hi hj').det +
        ∑ i ∈ Finset.Ioi k, (-1 : ℝ) ^ (i.1 + k.1) * addColLeftCoeffs A i *
          (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀ + a.1, by omega⟩)
            (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1, by omega⟩)).det :=
  det_contiguousSubmatrix_prependCol_linear_combination A (addColLeftCoeffs A) k hi hj hj'

/-- At the top order `r = min m n` (`1 ≤ min m n`), every left-border `(min m n) × (min m n)`
contiguous minor of `addColLeft A` equals the corresponding leading-column contiguous minor of
`A`. -/
theorem det_contiguousSubmatrix_addColLeft_top {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hmn : 1 ≤ min m n)
    {i₀ : ℕ} (hi : i₀ + min m n ≤ m) (hj : 0 + min m n ≤ n + 1)
    (hj' : 0 + min m n ≤ n) :
    ((addColLeft A).contiguousSubmatrix (min m n) hi hj).det =
      (A.contiguousSubmatrix (min m n) hi hj').det := by
  let k : Fin (min m n) := ⟨min m n - 1, by omega⟩
  have hk1 : k.1 + 1 = min m n := by change (min m n - 1) + 1 = min m n; omega
  have hi_k : i₀ + (k.1 + 1) ≤ m := by rw [hk1]; exact hi
  have hj_k : 0 + (k.1 + 1) ≤ n + 1 := by rw [hk1]; exact hj
  have hj'_k : 0 + (k.1 + 1) ≤ n := by rw [hk1]; exact hj'
  let e : Fin (min m n) ≃ Fin (k.1 + 1) := finCongr hk1.symm
  have hsub1 : (addColLeft A).contiguousSubmatrix (min m n) hi hj =
      ((addColLeft A).contiguousSubmatrix (k.1 + 1) hi_k hj_k).submatrix e e := by
    ext a b
    rfl
  have hsub2 : A.contiguousSubmatrix (min m n) hi hj' =
      (A.contiguousSubmatrix (k.1 + 1) hi_k hj'_k).submatrix e e := by
    ext a b
    rfl
  rw [hsub1, hsub2, Matrix.det_submatrix_equiv_self e, Matrix.det_submatrix_equiv_self e,
    det_contiguousSubmatrix_addColLeft_zero A k hi_k hj_k hj'_k,
    addColLeftCoeffs_last A hmn, one_mul]
  have hempty : Finset.Ioi k = ∅ := by
    ext i
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
    change i.1 ≤ min m n - 1
    omega
  rw [hempty, Finset.sum_empty, add_zero]

/-- Every left-border `r × r` contiguous minor (`1 ≤ r ≤ min m n`) of `addColLeft A` has strict
sign `ε r` whenever `A` is strictly sign-regular with sign pattern `ε`. -/
theorem contiguousMinor_addColLeft_zero_sign {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    {r i₀ : ℕ} (hr1 : 1 ≤ r) (hrmn : r ≤ min m n)
    (hi : i₀ + r ≤ m) (hj : 0 + r ≤ n + 1) :
    0 < (ε r : ℝ) * ((addColLeft A).contiguousSubmatrix r hi hj).det := by
  rcases r with _ | k₀
  · omega
  let k : Fin (min m n) := ⟨k₀, by omega⟩
  have hj' : 0 + (k.1 + 1) ≤ n := by change 0 + (k₀ + 1) ≤ n; omega
  change 0 < (ε (k.1 + 1) : ℝ) * ((addColLeft A).contiguousSubmatrix (k.1 + 1) hi hj).det
  rw [det_contiguousSubmatrix_addColLeft_zero A k hi hj hj']
  have hD_pos : 0 < (ε (k.1 + 1) : ℝ) * (A.contiguousSubmatrix (k.1 + 1) hi hj').det :=
    (karlin_isStrictlySignRegularWith_iff ε A).mp hA (Nat.succ_pos k.1) hi hj'
  rcases eq_or_lt_of_le hrmn with htop | hlt
  · have hmn1 : 1 ≤ min m n := by omega
    have hk_eq : k = ⟨min m n - 1, by omega⟩ := by
      ext
      change k₀ = min m n - 1
      omega
    have hk_val : addColLeftCoeffs A k = 1 := by
      rw [hk_eq]
      exact addColLeftCoeffs_last A hmn1
    have hempty : Finset.Ioi k = ∅ := by
      ext i
      simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      change i.1 ≤ k₀
      omega
    rw [hempty, Finset.sum_empty, add_zero, hk_val, one_mul]
    exact hD_pos
  · let i₀_fin : Fin (m - k.1) := ⟨i₀, by change i₀ < m - k₀; omega⟩
    have hbound := lt_addColLeftCoeffs_of_lt A k hlt i₀_fin
    rw [addColLeftBound_def] at hbound
    set D : ℝ := (A.contiguousSubmatrix (k.1 + 1) hi hj').det
    set S : ℝ := ∑ i ∈ Finset.Ioi k, (-1 : ℝ) ^ (i.1 + k.1) * addColLeftCoeffs A i *
      (A.submatrix (fun a : Fin (k.1 + 1) ↦ ⟨i₀_fin.1 + a.1, by omega⟩)
        (Fin.snoc (fun b : Fin k.1 ↦ ⟨b.1, by omega⟩) ⟨i.1, by omega⟩)).det
    change (-S) / D < addColLeftCoeffs A k at hbound
    let e : ℝ := (ε (k.1 + 1) : ℝ)
    have he_ne : e ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
    have hquot : (-S) / D = (e * (-S)) / (e * D) := (mul_div_mul_left (-S) D he_ne).symm
    rw [hquot, div_lt_iff₀ hD_pos] at hbound
    change 0 < e * (addColLeftCoeffs A k * D + S)
    have hlin : e * (addColLeftCoeffs A k * D + S) =
        addColLeftCoeffs A k * (e * D) - e * (-S) := by ring
    linarith

/-- For any `m × n` strictly sign-regular matrix `A` with sign pattern `ε`, `addColLeft A` is
strictly sign-regular of order `min m n` with sign pattern `ε`. -/
theorem isStrictlySignRegularOfOrderWith_addColLeft {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    (addColLeft A).IsStrictlySignRegularOfOrderWith (min m n) ε := by
  rw [karlin_isStrictlySignRegularOfOrderWith_iff]
  intro r hr1 hrmn i₀ j₀ hi hj
  rcases j₀ with _ | j'
  · exact contiguousMinor_addColLeft_zero_sign hA hr1 hrmn hi hj
  · have hj' : j' + r ≤ n := by omega
    have hsub : (addColLeft A).contiguousSubmatrix r hi hj = A.contiguousSubmatrix r hi hj' := by
      ext a b
      simp only [Matrix.contiguousSubmatrix_apply]
      have hcol : (⟨j' + 1 + b.1, by omega⟩ : Fin (n + 1)) = (⟨j' + b.1, by omega⟩ : Fin n).succ :=
        by ext; simp; omega
      rw [hcol, addColLeft_apply_succ]
    rw [hsub]
    exact (karlin_isStrictlySignRegularWith_iff ε A).mp hA hr1 hi hj'

/-- When `m ≤ n`, `addColLeft A` preserves full strict sign-regularity with sign pattern `ε`. -/
theorem isStrictlySignRegularWith_addColLeft_of_le {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hm : m ≤ n) (hA : A.IsStrictlySignRegularWith ε) :
    (addColLeft A).IsStrictlySignRegularWith ε := by
  rw [Matrix.isStrictlySignRegularWith_iff_ofOrder ε (addColLeft A) (k := min m n) (by omega)]
  exact isStrictlySignRegularOfOrderWith_addColLeft hA

private lemma strictMono_fin_self_eq_id {N : ℕ} {f : Fin N → Fin N} (hf : StrictMono f) :
    f = id := by
  ext i
  have hlow : i.1 ≤ (f i).1 := hf.id_le i
  have hstep : ∀ d : ℕ, (hd : i.1 + d < N) →
      (f i).1 + d ≤ (f ⟨i.1 + d, hd⟩).1 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hlt : f ⟨i.1 + d, by omega⟩ < f ⟨i.1 + (d + 1), hd⟩ :=
        hf (Nat.lt_succ_self (i.1 + d))
      change (f ⟨i.1 + d, by omega⟩).1 < (f ⟨i.1 + (d + 1), hd⟩).1 at hlt
      omega
  have htop := hstep (N - 1 - i.1) (by omega)
  have hbound := (f ⟨i.1 + (N - 1 - i.1), by omega⟩).2
  change (f i).1 = i.1
  omega

private lemma hasVanishingMinorsAbove_prependCol_linear_combination {m n : ℕ} {R : Type*}
    [CommRing R] (A : Matrix (Fin m) (Fin n) R) (w : Fin n → R) :
    (prependCol A (fun r ↦ ∑ j : Fin n, w j * A r j)).HasVanishingMinorsAbove n := by
  intro k hnk rows cols hrows hcols
  have hkle : k ≤ n + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  have hk_eq : k = n + 1 := by omega
  subst hk_eq
  have hcols_id : cols = id := strictMono_fin_self_eq_id hcols
  subst hcols_id
  let c : Fin m → R := fun r ↦ ∑ j : Fin n, w j * A r j
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := (prependCol A c).submatrix rows id
  change M.det = 0
  let w' : Fin (n + 1) → R := Fin.cons 0 w
  have hM_upd : M.updateCol 0 (fun a ↦ ∑ i : Fin (n + 1), w' i • M a i) = M := by
    ext a b
    rcases eq_or_ne b 0 with rfl | hb
    · simp only [Matrix.updateCol_self, Fin.sum_univ_succ, w', Fin.cons_zero, Fin.cons_succ,
        smul_eq_mul, zero_mul, zero_add, M, Matrix.submatrix_apply, id_eq, prependCol_apply_succ,
        prependCol_apply_zero, c]
    · simp [hb]
  have hdet := Matrix.det_updateCol_sum M 0 w'
  rw [hM_upd] at hdet
  simpa [w'] using hdet

/-- Every minor of `addColLeft A` of order strictly greater than `n` vanishes, since column `0` is
a linear combination of the remaining `n` columns. -/
theorem hasVanishingMinorsAbove_addColLeft {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (addColLeft A).HasVanishingMinorsAbove n := by
  let w : Fin n → ℝ := fun j ↦
    if hj : j.1 < min m n then (-1 : ℝ) ^ j.1 * addColLeftCoeffs A ⟨j.1, hj⟩ else 0
  have hcol : addColLeftCol A = fun r ↦ ∑ j : Fin n, w j * A r j := by
    ext r
    rw [addColLeftCol_apply]
    let emb : Fin (min m n) ↪ Fin n :=
      ⟨fun i ↦ ⟨i.1, i.2.trans_le (min_le_right m n)⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hmap : ∑ i : Fin (min m n),
          (-1 : ℝ) ^ i.1 * addColLeftCoeffs A i * A r ⟨i.1, i.2.trans_le (min_le_right m n)⟩ =
        ∑ j ∈ (Finset.univ : Finset (Fin (min m n))).map emb, w j * A r j := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [emb, w]
      split_ifs with h
      · rfl
      · exact absurd i.2 h
    rw [hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    dsimp only [w]
    split_ifs with h
    · exact absurd
        (Finset.mem_map.mpr ⟨(⟨j.1, h⟩ : Fin (min m n)), Finset.mem_univ _, Fin.ext rfl⟩) hj_not
    · exact zero_mul _
  rw [addColLeft_def, hcol]
  exact hasVanishingMinorsAbove_prependCol_linear_combination A w

/-- When `n < m`, `addColLeft A` is strictly sign-regular of order `n` with sign pattern `ε`. -/
theorem isStrictlySignRegularOfOrderWith_addColLeft_of_gt {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hmn : n < m) (hA : A.IsStrictlySignRegularWith ε) :
    (addColLeft A).IsStrictlySignRegularOfOrderWith n ε :=
  (isStrictlySignRegularOfOrderWith_addColLeft hA).mono (le_min hmn.le le_rfl)

/-- Full specification of `addColLeft` in the tall regime `n < m`: `addColLeft A` is strictly
sign-regular of order `n` with sign pattern `ε` and all minors of order strictly above `n`
vanish. -/
theorem hasVanishingMinorsAbove_addColLeft_of_gt {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hmn : n < m) (hA : A.IsStrictlySignRegularWith ε) :
    (addColLeft A).IsStrictlySignRegularOfOrderWith n ε ∧
      (addColLeft A).HasVanishingMinorsAbove n :=
  ⟨isStrictlySignRegularOfOrderWith_addColLeft_of_gt hmn hA, hasVanishingMinorsAbove_addColLeft A⟩

end AddColLeft

/-! ### 2. Constructive order-`p` border column insertion -/

section AddColOfOrder

/-- Constructive order-`p` left-border column extension: when `p ≤ n`, prepends `addColLeftCol` of
the first `p` columns of `A`; otherwise falls back to `addColLeft A`. -/
noncomputable def addColLeftOfOrder {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  if hp : p ≤ n then prependCol A (addColLeftCol (A.submatrix id (Fin.castLE hp)))
  else addColLeft A

theorem addColLeftOfOrder_def {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftOfOrder p A =
      if hp : p ≤ n then prependCol A (addColLeftCol (A.submatrix id (Fin.castLE hp)))
      else addColLeft A := rfl

theorem addColLeftOfOrder_of_le {m n p : ℕ} (hp : p ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftOfOrder p A = prependCol A (addColLeftCol (A.submatrix id (Fin.castLE hp))) := by
  simp [addColLeftOfOrder, hp]

@[simp, grind =]
theorem submatrix_addColLeftOfOrder_succ {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (addColLeftOfOrder p A).submatrix id Fin.succ = A := by
  rw [addColLeftOfOrder_def]
  split_ifs <;> simp

/-- Constructive order-`p` right-border column extension obtained by exchange-matrix conjugation of
`addColLeftOfOrder`. -/
noncomputable def appendColOfOrder {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  if hp : p ≤ n then
    appendCol A (addColLeftCol ((A * Matrix.exchangeMatrix n ℝ).submatrix id (Fin.castLE hp)))
  else
    appendCol A (addColLeftCol (A * Matrix.exchangeMatrix n ℝ))

theorem appendColOfOrder_def {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    appendColOfOrder p A =
      if hp : p ≤ n then
        appendCol A (addColLeftCol ((A * Matrix.exchangeMatrix n ℝ).submatrix id (Fin.castLE hp)))
      else
        appendCol A (addColLeftCol (A * Matrix.exchangeMatrix n ℝ)) := rfl

theorem appendColOfOrder_of_le {m n p : ℕ} (hp : p ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) :
    appendColOfOrder p A =
      appendCol A
        (addColLeftCol ((A * Matrix.exchangeMatrix n ℝ).submatrix id (Fin.castLE hp))) := by
  simp [appendColOfOrder, hp]

@[simp, grind =]
theorem submatrix_appendColOfOrder_castSucc {m n : ℕ} (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (appendColOfOrder p A).submatrix id Fin.castSucc = A := by
  rw [appendColOfOrder_def]
  split_ifs <;> simp

/-- Exchange-matrix conjugation converts `addColLeftOfOrder` on `A * exchangeMatrix n ℝ` into
`appendColOfOrder p A`. -/
theorem addColLeftOfOrder_exchangeMatrix_mul_exchangeMatrix {m n : ℕ} (p : ℕ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    addColLeftOfOrder p (A * Matrix.exchangeMatrix n ℝ) * Matrix.exchangeMatrix (n + 1) ℝ =
      appendColOfOrder p A := by
  rw [addColLeftOfOrder_def, appendColOfOrder_def]
  split_ifs with hp
  · exact prependCol_exchangeMatrix_mul_exchangeMatrix A _
  · exact prependCol_exchangeMatrix_mul_exchangeMatrix A _

/-- When `p ≤ m`, `p ≤ n`, and `A` is strictly sign-regular of order `p` with sign pattern `ε`,
`addColLeftOfOrder p A` is strictly sign-regular of order `p` with sign pattern `ε`. -/
theorem isStrictlySignRegularOfOrderWith_addColLeftOfOrder {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    (addColLeftOfOrder p A).IsStrictlySignRegularOfOrderWith p ε := by
  rw [addColLeftOfOrder_of_le hpn]
  let B : Matrix (Fin m) (Fin p) ℝ := A.submatrix id (Fin.castLE hpn)
  have hB_ord : B.IsStrictlySignRegularOfOrderWith p ε :=
    hA.submatrix strictMono_id (fun _ _ hab ↦ hab)
  have hB_ssr : B.IsStrictlySignRegularWith ε :=
    (Matrix.isStrictlySignRegularWith_iff_ofOrder ε B (min_le_right m p)).mpr hB_ord
  have hB_add : (addColLeft B).IsStrictlySignRegularOfOrderWith p ε :=
    (isStrictlySignRegularOfOrderWith_addColLeft hB_ssr).mono (le_min hpm le_rfl)
  rw [karlin_isStrictlySignRegularOfOrderWith_iff] at hB_add ⊢
  intro r hr1 hrp i₀ j₀ hi hj
  rcases j₀ with _ | j'
  · have hjB : 0 + r ≤ p + 1 := by omega
    have hsub : (prependCol A (addColLeftCol B)).contiguousSubmatrix r hi hj =
        (addColLeft B).contiguousSubmatrix r hi hjB := by
      ext a b
      simp only [Matrix.contiguousSubmatrix_apply]
      rcases eq_or_ne b.1 0 with hb0 | hb0
      · have h1 : (⟨0 + b.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp [hb0])
        have h2 : (⟨0 + b.1, by omega⟩ : Fin (p + 1)) = 0 := Fin.ext (by simp [hb0])
        rw [h1, h2, prependCol_apply_zero, addColLeft_apply_zero]
      · let b_pred : Fin p := ⟨b.1 - 1, by omega⟩
        let b_pred_n : Fin n := Fin.castLE hpn b_pred
        have h1 : (⟨0 + b.1, by omega⟩ : Fin (n + 1)) = b_pred_n.succ :=
          Fin.ext (by simp [b_pred_n, b_pred]; omega)
        have h2 : (⟨0 + b.1, by omega⟩ : Fin (p + 1)) = b_pred.succ :=
          Fin.ext (by simp [b_pred]; omega)
        rw [h1, h2, prependCol_apply_succ, addColLeft_apply_succ]
        rfl
    rw [hsub]
    exact hB_add hr1 hrp hi hjB
  · have hj' : j' + r ≤ n := by omega
    have hsub : (prependCol A (addColLeftCol B)).contiguousSubmatrix r hi hj =
        A.contiguousSubmatrix r hi hj' := by
      ext a b
      simp only [Matrix.contiguousSubmatrix_apply]
      have hcol : (⟨j' + 1 + b.1, by omega⟩ : Fin (n + 1)) = (⟨j' + b.1, by omega⟩ : Fin n).succ :=
        Fin.ext (by simp; omega)
      rw [hcol, prependCol_apply_succ]
    rw [hsub]
    exact (karlin_isStrictlySignRegularOfOrderWith_iff p ε A).mp hA hr1 hrp hi hj'

/-- When `p ≤ m`, `p ≤ n`, and `A` is strictly sign-regular of order `p` with sign pattern `ε`,
`appendColOfOrder p A` is strictly sign-regular of order `p` with sign pattern `ε`. -/
theorem isStrictlySignRegularOfOrderWith_appendColOfOrder {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    (appendColOfOrder p A).IsStrictlySignRegularOfOrderWith p ε := by
  have hrev : (A * Matrix.exchangeMatrix n ℝ).IsStrictlySignRegularOfOrderWith p
      (Matrix.revSignPattern ε) := by
    rw [isStrictlySignRegularOfOrderWith_mul_exchangeMatrix_iff,
      Matrix.revSignPattern_revSignPattern]
    exact hA
  have hleft := isStrictlySignRegularOfOrderWith_addColLeftOfOrder hpm hpn hrev
  rw [← addColLeftOfOrder_exchangeMatrix_mul_exchangeMatrix p A,
    isStrictlySignRegularOfOrderWith_mul_exchangeMatrix_iff]
  exact hleft

end AddColOfOrder

/-! ### 3. Square and wide/tall border line insertion -/

section SquareAndRectangular

/-- Constructive positive-coefficient form of left-column insertion for square strictly
sign-regular matrices: there exist strictly positive scalars `y : Fin n → ℝ` such that prepending
`∑ i, (-1) ^ i.1 * y i * A · i` preserves `IsStrictlySignRegularWith ε`. -/
theorem exists_pos_coeffs_prependCol_square {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ y : Fin n → ℝ, (∀ i, 0 < y i) ∧
      (prependCol A (fun r ↦ ∑ i : Fin n, (-1 : ℝ) ^ i.1 * y i * A r i)).IsStrictlySignRegularWith
        ε := by
  let e : Fin (min n n) ≃ Fin n := finCongr (min_self n)
  refine ⟨fun i ↦ addColLeftCoeffs A (e.symm i), fun i ↦ addColLeftCoeffs_pos A (e.symm i), ?_⟩
  have hcol : (fun r ↦ ∑ i : Fin n, (-1 : ℝ) ^ i.1 * addColLeftCoeffs A (e.symm i) * A r i) =
      addColLeftCol A := by
    ext r
    rw [addColLeftCol_apply, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    rfl
  rw [hcol]
  exact isStrictlySignRegularWith_addColLeft_of_le le_rfl hA

/-- When `m ≤ n`, a column can be prepended at the left border of an `m × n` strictly sign-regular
matrix with sign pattern `ε` while preserving `IsStrictlySignRegularWith ε`. -/
theorem exists_prependCol_isStrictlySignRegularWith_of_le {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hm : m ≤ n) (hA : A.IsStrictlySignRegularWith ε) :
    ∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularWith ε :=
  ⟨addColLeftCol A, isStrictlySignRegularWith_addColLeft_of_le hm hA⟩

/-- When `m ≤ n`, a column can be appended at the right border of an `m × n` strictly sign-regular
matrix with sign pattern `ε` while preserving `IsStrictlySignRegularWith ε`. -/
theorem exists_appendCol_isStrictlySignRegularWith_of_le {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hm : m ≤ n) (hA : A.IsStrictlySignRegularWith ε) :
    ∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularWith ε := by
  have hrev : (A * Matrix.exchangeMatrix n ℝ).IsStrictlySignRegularWith
      (Matrix.revSignPattern ε) := by
    rw [Matrix.isStrictlySignRegularWith_mul_exchangeMatrix_iff,
      Matrix.revSignPattern_revSignPattern]
    exact hA
  refine ⟨addColLeftCol (A * Matrix.exchangeMatrix n ℝ), ?_⟩
  rw [← prependCol_exchangeMatrix_mul_exchangeMatrix A _,
    Matrix.isStrictlySignRegularWith_mul_exchangeMatrix_iff]
  exact isStrictlySignRegularWith_addColLeft_of_le hm hrev

/-- When `n ≤ m`, a row can be prepended at the top border of an `m × n` strictly sign-regular
matrix with sign pattern `ε` while preserving `IsStrictlySignRegularWith ε`. -/
theorem exists_prependRow_isStrictlySignRegularWith_of_ge {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hn : n ≤ m) (hA : A.IsStrictlySignRegularWith ε) :
    ∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularWith ε := by
  obtain ⟨r, hr⟩ := exists_prependCol_isStrictlySignRegularWith_of_le hn hA.transpose
  refine ⟨r, ?_⟩
  have htr : (prependCol Aᵀ r)ᵀ = prependRow A r := by simp
  rw [← htr]
  exact hr.transpose

/-- When `n ≤ m`, a row can be appended at the bottom border of an `m × n` strictly sign-regular
matrix with sign pattern `ε` while preserving `IsStrictlySignRegularWith ε`. -/
theorem exists_appendRow_isStrictlySignRegularWith_of_ge {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hn : n ≤ m) (hA : A.IsStrictlySignRegularWith ε) :
    ∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularWith ε := by
  obtain ⟨r, hr⟩ := exists_appendCol_isStrictlySignRegularWith_of_le hn hA.transpose
  refine ⟨r, ?_⟩
  have htr : (appendCol Aᵀ r)ᵀ = appendRow A r := by simp
  rw [← htr]
  exact hr.transpose

/-- Left-border column insertion for a square strictly sign-regular matrix with sign pattern `ε`. -/
theorem exists_prependCol_square_isStrictlySignRegularWith {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ c : Fin n → ℝ, (prependCol A c).IsStrictlySignRegularWith ε :=
  exists_prependCol_isStrictlySignRegularWith_of_le le_rfl hA

/-- Right-border column insertion for a square strictly sign-regular matrix with sign pattern
`ε`. -/
theorem exists_appendCol_square_isStrictlySignRegularWith {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ c : Fin n → ℝ, (appendCol A c).IsStrictlySignRegularWith ε :=
  exists_appendCol_isStrictlySignRegularWith_of_le le_rfl hA

/-- Top-border row insertion for a square strictly sign-regular matrix with sign pattern `ε`. -/
theorem exists_prependRow_square_isStrictlySignRegularWith {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularWith ε :=
  exists_prependRow_isStrictlySignRegularWith_of_ge le_rfl hA

/-- Bottom-border row insertion for a square strictly sign-regular matrix with sign pattern `ε`. -/
theorem exists_appendRow_square_isStrictlySignRegularWith {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    ∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularWith ε :=
  exists_appendRow_isStrictlySignRegularWith_of_ge le_rfl hA

/-- **Square border line insertion**: a line can be added to any of the four borders of a square
strictly sign-regular matrix with sign pattern `ε` so that the resulting matrix remains strictly
sign-regular with sign pattern `ε`. -/
theorem square_border_line_insertion {n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) :
    (∃ c : Fin n → ℝ, (prependCol A c).IsStrictlySignRegularWith ε) ∧
    (∃ c : Fin n → ℝ, (appendCol A c).IsStrictlySignRegularWith ε) ∧
    (∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularWith ε) ∧
    (∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularWith ε) :=
  ⟨exists_prependCol_square_isStrictlySignRegularWith hA,
   exists_appendCol_square_isStrictlySignRegularWith hA,
   exists_prependRow_square_isStrictlySignRegularWith hA,
   exists_appendRow_square_isStrictlySignRegularWith hA⟩

end SquareAndRectangular

/-! ### 4. General and tall-matrix border line insertion -/

section GeneralBorderInsertion

private lemma card_le_min_of_strictMono_fin {m n k : ℕ} {rows : Fin k → Fin m}
    {cols : Fin k → Fin n} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    k ≤ min m n :=
  le_min (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective)
    (by simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective)

/-- Left-border column insertion for arbitrary dimensions `m, n` with prescribed `(n + 1)`-minor
sign `σ : ℤˣ`. -/
theorem exists_prependCol_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ c : Fin m → ℝ,
      (prependCol A c).IsStrictlySignRegularWith (Function.update ε (n + 1) σ) :=
  Matrix.exists_consCol_isStrictlySignRegularWith hA σ

/-- Right-border column insertion for arbitrary dimensions `m, n` with prescribed `(n + 1)`-minor
sign `σ : ℤˣ`. -/
theorem exists_appendCol_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ c : Fin m → ℝ,
      (appendCol A c).IsStrictlySignRegularWith (Function.update ε (n + 1) σ) :=
  Matrix.exists_snocCol_isStrictlySignRegularWith hA σ

/-- Top-border row insertion for arbitrary dimensions `m, n` with prescribed `(m + 1)`-minor sign
`σ : ℤˣ`. -/
theorem exists_prependRow_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ r : Fin n → ℝ,
      (prependRow A r).IsStrictlySignRegularWith (Function.update ε (m + 1) σ) :=
  Matrix.exists_consRow_isStrictlySignRegularWith hA σ

/-- Bottom-border row insertion for arbitrary dimensions `m, n` with prescribed `(m + 1)`-minor
sign `σ : ℤˣ`. -/
theorem exists_appendRow_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ r : Fin n → ℝ,
      (appendRow A r).IsStrictlySignRegularWith (Function.update ε (m + 1) σ) :=
  Matrix.exists_snocRow_isStrictlySignRegularWith hA σ

/-- Left-border column insertion into an `m × n` strictly sign-regular matrix `A` for any target
sign pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ min m n`. -/
theorem exists_prependCol_isStrictlySignRegularWith_of_pattern {m n : ℕ} {ε ε' : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε' : ∀ i, 1 ≤ i → i ≤ min m n → ε' i = ε i) :
    ∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularWith ε' := by
  rcases le_or_gt m n with hm | hmn
  · obtain ⟨c, hc⟩ := exists_prependCol_isStrictlySignRegularWith_of_le hm hA
    refine ⟨c, fun k hk rows cols hrows hcols ↦ ?_⟩
    have hk_le : k ≤ min m (n + 1) := card_le_min_of_strictMono_fin hrows hcols
    rw [hε' k hk (by omega)]
    exact hc hk hrows hcols
  · obtain ⟨c, hc⟩ := exists_prependCol_isStrictlySignRegularWith hA (ε' (n + 1))
    refine ⟨c, fun k hk rows cols hrows hcols ↦ ?_⟩
    have hk_le : k ≤ n + 1 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
    have hpat : Function.update ε (n + 1) (ε' (n + 1)) k = ε' k := by
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · simp
      · rw [Function.update_of_ne (by omega)]
        exact (hε' k hk (by omega)).symm
    rw [← hpat]
    exact hc hk hrows hcols

/-- Right-border column insertion into an `m × n` strictly sign-regular matrix `A` for any target
sign pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ min m n`. -/
theorem exists_appendCol_isStrictlySignRegularWith_of_pattern {m n : ℕ} {ε ε' : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε' : ∀ i, 1 ≤ i → i ≤ min m n → ε' i = ε i) :
    ∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularWith ε' := by
  rcases le_or_gt m n with hm | hmn
  · obtain ⟨c, hc⟩ := exists_appendCol_isStrictlySignRegularWith_of_le hm hA
    refine ⟨c, fun k hk rows cols hrows hcols ↦ ?_⟩
    have hk_le : k ≤ min m (n + 1) := card_le_min_of_strictMono_fin hrows hcols
    rw [hε' k hk (by omega)]
    exact hc hk hrows hcols
  · obtain ⟨c, hc⟩ := exists_appendCol_isStrictlySignRegularWith hA (ε' (n + 1))
    refine ⟨c, fun k hk rows cols hrows hcols ↦ ?_⟩
    have hk_le : k ≤ n + 1 := by
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
    have hpat : Function.update ε (n + 1) (ε' (n + 1)) k = ε' k := by
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · simp
      · rw [Function.update_of_ne (by omega)]
        exact (hε' k hk (by omega)).symm
    rw [← hpat]
    exact hc hk hrows hcols

/-- Top-border row insertion into an `m × n` strictly sign-regular matrix `A` for any target sign
pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ min m n`. -/
theorem exists_prependRow_isStrictlySignRegularWith_of_pattern {m n : ℕ} {ε ε' : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε' : ∀ i, 1 ≤ i → i ≤ min m n → ε' i = ε i) :
    ∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularWith ε' := by
  obtain ⟨r, hr⟩ := exists_prependCol_isStrictlySignRegularWith_of_pattern hA.transpose
    fun i hi1 himn ↦ hε' i hi1 (Nat.min_comm n m ▸ himn)
  refine ⟨r, ?_⟩
  have htr : (prependCol Aᵀ r)ᵀ = prependRow A r := by simp
  rw [← htr]
  exact hr.transpose

/-- Bottom-border row insertion into an `m × n` strictly sign-regular matrix `A` for any target
sign pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ min m n`. -/
theorem exists_appendRow_isStrictlySignRegularWith_of_pattern {m n : ℕ} {ε ε' : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε' : ∀ i, 1 ≤ i → i ≤ min m n → ε' i = ε i) :
    ∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularWith ε' := by
  obtain ⟨r, hr⟩ := exists_appendCol_isStrictlySignRegularWith_of_pattern hA.transpose
    fun i hi1 himn ↦ hε' i hi1 (Nat.min_comm n m ▸ himn)
  refine ⟨r, ?_⟩
  have htr : (appendCol Aᵀ r)ᵀ = appendRow A r := by simp
  rw [← htr]
  exact hr.transpose

/-- **Tall-matrix left-border column insertion**: when `n < m`, any `m × n` strictly sign-regular
matrix `A` with sign pattern `ε` can be extended on the left to an `m × (n + 1)` strictly
sign-regular matrix with any sign pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ n`. -/
theorem exists_prependCol_isStrictlySignRegularWith_of_gt {m n : ℕ} (hmn : n < m)
    {ε ε' : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε' : ∀ i, 1 ≤ i → i ≤ n → ε' i = ε i) :
    ∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularWith ε' :=
  exists_prependCol_isStrictlySignRegularWith_of_pattern hA
    fun i hi1 himn ↦ hε' i hi1 (Nat.min_eq_right hmn.le ▸ himn)

/-- **Tall-matrix right-border column insertion**: when `n < m`, any `m × n` strictly sign-regular
matrix `A` with sign pattern `ε` can be extended on the right to an `m × (n + 1)` strictly
sign-regular matrix with any sign pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ n`. -/
theorem exists_appendCol_isStrictlySignRegularWith_of_gt {m n : ℕ} (hmn : n < m)
    {ε ε' : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε' : ∀ i, 1 ≤ i → i ≤ n → ε' i = ε i) :
    ∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularWith ε' :=
  exists_appendCol_isStrictlySignRegularWith_of_pattern hA
    fun i hi1 himn ↦ hε' i hi1 (Nat.min_eq_right hmn.le ▸ himn)

/-- Specialized tall-matrix left-border column insertion with updated `(n + 1)`-minor sign `σ`. -/
theorem exists_prependCol_isStrictlySignRegularWith_update_of_gt {m n : ℕ} (hmn : n < m)
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ c : Fin m → ℝ,
      (prependCol A c).IsStrictlySignRegularWith (Function.update ε (n + 1) σ) :=
  exists_prependCol_isStrictlySignRegularWith_of_gt hmn hA fun i _ hin ↦ by
    have hne : i ≠ n + 1 := by omega
    simp [hne]

/-- Specialized tall-matrix right-border column insertion with updated `(n + 1)`-minor sign `σ`. -/
theorem exists_appendCol_isStrictlySignRegularWith_update_of_gt {m n : ℕ} (hmn : n < m)
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    ∃ c : Fin m → ℝ,
      (appendCol A c).IsStrictlySignRegularWith (Function.update ε (n + 1) σ) :=
  exists_appendCol_isStrictlySignRegularWith_of_gt hmn hA fun i _ hin ↦ by
    have hne : i ≠ n + 1 := by omega
    simp [hne]

/-- Combined four-border pattern-preserving extension theorem for an arbitrary `m × n` strictly
sign-regular matrix `A` with sign pattern `ε` and prescribed new-order minor sign `σ : ℤˣ`. -/
theorem border_line_insertion_with {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    (∃ c : Fin m → ℝ,
      (prependCol A c).IsStrictlySignRegularWith (Function.update ε (n + 1) σ)) ∧
    (∃ c : Fin m → ℝ,
      (appendCol A c).IsStrictlySignRegularWith (Function.update ε (n + 1) σ)) ∧
    (∃ r : Fin n → ℝ,
      (prependRow A r).IsStrictlySignRegularWith (Function.update ε (m + 1) σ)) ∧
    (∃ r : Fin n → ℝ,
      (appendRow A r).IsStrictlySignRegularWith (Function.update ε (m + 1) σ)) :=
  ⟨exists_prependCol_isStrictlySignRegularWith hA σ,
   exists_appendCol_isStrictlySignRegularWith hA σ,
   exists_prependRow_isStrictlySignRegularWith hA σ,
   exists_appendRow_isStrictlySignRegularWith hA σ⟩

/-- **Border line insertion theorem**: given any `m × n` strictly sign-regular real matrix `A` and
any chosen sign `σ : ℤˣ`, a line can be added to any of the four borders of `A` so that the
resulting matrix remains strictly sign-regular, and whenever minors of a larger size occur (`n < m`
for column borders, `m < n` for row borders), all new top-order minors have strict sign `σ`. -/
theorem border_line_insertion {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegular) (σ : ℤˣ) :
    (∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegular ∧
      ∀ ⦃rows : Fin (n + 1) → Fin m⦄ ⦃cols : Fin (n + 1) → Fin (n + 1)⦄,
        StrictMono rows → StrictMono cols →
        0 < (σ : ℝ) * ((prependCol A c).submatrix rows cols).det) ∧
    (∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegular ∧
      ∀ ⦃rows : Fin (n + 1) → Fin m⦄ ⦃cols : Fin (n + 1) → Fin (n + 1)⦄,
        StrictMono rows → StrictMono cols →
        0 < (σ : ℝ) * ((appendCol A c).submatrix rows cols).det) ∧
    (∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegular ∧
      ∀ ⦃rows : Fin (m + 1) → Fin (m + 1)⦄ ⦃cols : Fin (m + 1) → Fin n⦄,
        StrictMono rows → StrictMono cols →
        0 < (σ : ℝ) * ((prependRow A r).submatrix rows cols).det) ∧
    (∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegular ∧
      ∀ ⦃rows : Fin (m + 1) → Fin (m + 1)⦄ ⦃cols : Fin (m + 1) → Fin n⦄,
        StrictMono rows → StrictMono cols →
        0 < (σ : ℝ) * ((appendRow A r).submatrix rows cols).det) := by
  obtain ⟨ε, hAε⟩ := hA
  obtain ⟨cL, hcL⟩ := exists_prependCol_isStrictlySignRegularWith hAε σ
  obtain ⟨cR, hcR⟩ := exists_appendCol_isStrictlySignRegularWith hAε σ
  obtain ⟨rT, hrT⟩ := exists_prependRow_isStrictlySignRegularWith hAε σ
  obtain ⟨rB, hrB⟩ := exists_appendRow_isStrictlySignRegularWith hAε σ
  refine ⟨⟨cL, hcL.isStrictlySignRegular, fun rows cols hrows hcols ↦ ?_⟩,
    ⟨cR, hcR.isStrictlySignRegular, fun rows cols hrows hcols ↦ ?_⟩,
    ⟨rT, hrT.isStrictlySignRegular, fun rows cols hrows hcols ↦ ?_⟩,
    ⟨rB, hrB.isStrictlySignRegular, fun rows cols hrows hcols ↦ ?_⟩⟩
  · simpa using hcL (Nat.succ_pos n) hrows hcols
  · simpa using hcR (Nat.succ_pos n) hrows hcols
  · simpa using hrT (Nat.succ_pos m) hrows hcols
  · simpa using hrB (Nat.succ_pos m) hrows hcols

end GeneralBorderInsertion

/-! ### 5. Order-`p` border line insertion -/

section OrderBorderInsertion

/-- Left-border column insertion preserving `IsStrictlySignRegularOfOrderWith p ε` (`p ≤ m`,
`p ≤ n`). -/
theorem exists_prependCol_isStrictlySignRegularOfOrderWith {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    ∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularOfOrderWith p ε := by
  refine ⟨addColLeftCol (A.submatrix id (Fin.castLE hpn)), ?_⟩
  rw [← addColLeftOfOrder_of_le hpn A]
  exact isStrictlySignRegularOfOrderWith_addColLeftOfOrder hpm hpn hA

/-- Right-border column insertion preserving `IsStrictlySignRegularOfOrderWith p ε` (`p ≤ m`,
`p ≤ n`). -/
theorem exists_appendCol_isStrictlySignRegularOfOrderWith {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    ∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularOfOrderWith p ε := by
  refine ⟨addColLeftCol ((A * Matrix.exchangeMatrix n ℝ).submatrix id (Fin.castLE hpn)), ?_⟩
  rw [← appendColOfOrder_of_le hpn A]
  exact isStrictlySignRegularOfOrderWith_appendColOfOrder hpm hpn hA

/-- Top-border row insertion preserving `IsStrictlySignRegularOfOrderWith p ε` (`p ≤ m`,
`p ≤ n`). -/
theorem exists_prependRow_isStrictlySignRegularOfOrderWith {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    ∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularOfOrderWith p ε := by
  obtain ⟨r, hr⟩ := exists_prependCol_isStrictlySignRegularOfOrderWith hpn hpm hA.transpose
  refine ⟨r, ?_⟩
  have htr : (prependCol Aᵀ r)ᵀ = prependRow A r := by simp
  rw [← htr]
  exact hr.transpose

/-- Bottom-border row insertion preserving `IsStrictlySignRegularOfOrderWith p ε` (`p ≤ m`,
`p ≤ n`). -/
theorem exists_appendRow_isStrictlySignRegularOfOrderWith {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    ∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularOfOrderWith p ε := by
  obtain ⟨r, hr⟩ := exists_appendCol_isStrictlySignRegularOfOrderWith hpn hpm hA.transpose
  refine ⟨r, ?_⟩
  have htr : (appendCol Aᵀ r)ᵀ = appendRow A r := by simp
  rw [← htr]
  exact hr.transpose

/-- Combined four-border extension preserving `IsStrictlySignRegularOfOrderWith p ε` (`p ≤ m`,
`p ≤ n`). -/
theorem border_line_insertion_ofOrderWith {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    (∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularOfOrderWith p ε) ∧
    (∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularOfOrderWith p ε) ∧
    (∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularOfOrderWith p ε) ∧
    (∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularOfOrderWith p ε) :=
  ⟨exists_prependCol_isStrictlySignRegularOfOrderWith hpm hpn hA,
   exists_appendCol_isStrictlySignRegularOfOrderWith hpm hpn hA,
   exists_prependRow_isStrictlySignRegularOfOrderWith hpm hpn hA,
   exists_appendRow_isStrictlySignRegularOfOrderWith hpm hpn hA⟩

/-- Strictly-submaximal order-`p` border line insertion (`p < min m n`): adding a line at any of
the four borders preserves `IsStrictlySignRegularOfOrderWith p ε`. -/
theorem border_line_insertion_ofOrderWith_of_lt_min {m n p : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hp : p < min m n)
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    (∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularOfOrderWith p ε) ∧
    (∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularOfOrderWith p ε) ∧
    (∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularOfOrderWith p ε) ∧
    (∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularOfOrderWith p ε) :=
  border_line_insertion_ofOrderWith (lt_min_iff.mp hp).1.le (lt_min_iff.mp hp).2.le hA

/-- Pattern-free four-border extension preserving `IsStrictlySignRegularOfOrder p` (`p ≤ m`,
`p ≤ n`). -/
theorem border_line_insertion_ofOrder {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hpm : p ≤ m) (hpn : p ≤ n)
    (hA : A.IsStrictlySignRegularOfOrder p) :
    (∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularOfOrder p) ∧
    (∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularOfOrder p) ∧
    (∃ r : Fin n → ℝ, (prependRow A r).IsStrictlySignRegularOfOrder p) ∧
    (∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularOfOrder p) := by
  obtain ⟨ε, hAε⟩ := hA
  obtain ⟨⟨cL, hcL⟩, ⟨cR, hcR⟩, ⟨rT, hrT⟩, ⟨rB, hrB⟩⟩ :=
    border_line_insertion_ofOrderWith hpm hpn hAε
  exact ⟨⟨cL, hcL.isStrictlySignRegularOfOrder⟩,
    ⟨cR, hcR.isStrictlySignRegularOfOrder⟩,
    ⟨rT, hrT.isStrictlySignRegularOfOrder⟩,
    ⟨rB, hrB.isStrictlySignRegularOfOrder⟩⟩

end OrderBorderInsertion

end Papers.arxiv_2411_14287
