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

public import Papers.arxiv_2411_14287.BorderInsertion
public import Papers.arxiv_2411_14287.EvenMiddle

/-!
# Line Insertion Between Consecutive Columns or Rows

Interior and general line insertion for strictly sign-regular (`SSR`), totally positive (`TP`),
and order-bounded strictly sign-regular (`SSR_p`) real matrices of arbitrary dimensions.

1. **General `SSR` line insertion at any column or row position**: given any `m × n` real matrix
   `A` that is strictly sign-regular with sign pattern `ε`, any insertion index `pos`, and any
   prescribed sign `σ : ℤˣ` for minors of a newly created order, `A` is padded on the left, right,
   and bottom borders into a `(2 * N) × (2 * N)` square strictly sign-regular matrix centering the
   insertion split at index `N`, a middle column is inserted via the even-order square middle
   insertion theorem, and restricting back to the original rows and columns yields an `m × (n + 1)`
   strictly sign-regular matrix with sign pattern `Function.update ε (n + 1) σ`. Row insertion
   follows by transposition, and setting `ε = 1`, `σ = 1` recovers line insertion for totally
   positive matrices (Johnson–Smith, 2000).
2. **Order-`p` `SSR_p` line insertion**: given an `m × n` real matrix `A` (`p ≤ m`, `p ≤ n`) that
   is strictly sign-regular of order `p` with sign pattern `ε` (`1 ≤ p`), padding `p` columns on
   both the left and right borders produces an `m × (p + n + p)` `SSR_p(ε)` matrix `padA`. Applying
   the unified order-`p` middle-column insertion theorem to the `m × (2 * p)` window centered at
   `p + pos.1` yields a column `c` whose insertion into `padA` preserves all contiguous minors of
   order `1 ≤ d ≤ p`, and hence preserves `SSR_p(ε)` by Karlin's contiguous-minor criterion;
   submatrix restriction to `A` together with `c` completes column insertion, and transposition
   gives row insertion.

All results in this module are proved under standard Lean axioms.

## Main declarations

* General `SSR` column and row insertion at arbitrary positions:
  - `exists_insertCol_isStrictlySignRegularWith`
  - `exists_insertRow_isStrictlySignRegularWith`
  - `exists_insertCol_isStrictlySignRegularWith_of_pattern`
  - `exists_insertRow_isStrictlySignRegularWith_of_pattern`
  - `line_insertion_between_consecutive_with`
  - `exists_insertCol_isStrictlySignRegular`
  - `exists_insertRow_isStrictlySignRegular`
  - `line_insertion_between_consecutive`
* Totally positive specialization:
  - `exists_insertCol_isTotallyPositive`
  - `exists_insertRow_isTotallyPositive`
  - `line_insertion_between_consecutive_isTotallyPositive`
* Order-bounded `SSR_p` and `TP_p` column and row insertion:
  - `exists_insertCol_isStrictlySignRegularOfOrderWith`
  - `exists_insertRow_isStrictlySignRegularOfOrderWith`
  - `exists_insertCol_isStrictlySignRegularOfOrder`
  - `exists_insertRow_isStrictlySignRegularOfOrder`
  - `exists_insertCol_isStrictlySignRegularOfOrderWith_of_lt`
  - `exists_insertRow_isStrictlySignRegularOfOrderWith_of_lt`
  - `line_insertion_between_consecutive_ofOrderWith`
  - `line_insertion_between_consecutive_ofOrder`
  - `exists_insertCol_isTotallyPositiveOfOrder`
  - `exists_insertRow_isTotallyPositiveOfOrder`

## Source correspondence

* `main.tex` (`arXiv:2411.14287v2`):
  - Theorem B (`\label{B}`, lines 108–110) and its three-step proof in Section 3 (lines 457–467)
    -> `exists_insertCol_isStrictlySignRegularWith`, `exists_insertRow_isStrictlySignRegularWith`,
    `exists_insertCol_isStrictlySignRegularWith_of_pattern`,
    `exists_insertRow_isStrictlySignRegularWith_of_pattern`,
    `line_insertion_between_consecutive_with`, and `line_insertion_between_consecutive`.
  - Totally positive specialization noted after Theorem B (lines 112–113, citing Johnson–Smith
    `\cite{Smith2000}`) -> `exists_insertCol_isTotallyPositive`,
    `exists_insertRow_isTotallyPositive`, and
    `line_insertion_between_consecutive_isTotallyPositive`.
  - Theorem 3.2 (`\label{Theorem_SSR_k_middle}`, lines 471–498) ->
    `exists_insertCol_isStrictlySignRegularOfOrderWith`,
    `exists_insertRow_isStrictlySignRegularOfOrderWith`,
    `exists_insertCol_isStrictlySignRegularOfOrderWith_of_lt`,
    `exists_insertRow_isStrictlySignRegularOfOrderWith_of_lt`,
    `line_insertion_between_consecutive_ofOrderWith`, and
    `line_insertion_between_consecutive_ofOrder`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2411_14287

/-! ### 1. Submatrix shift and contiguous-minor helpers for `insertCol` -/

section InsertColHelpers

/-- Restricting `insertCol B pBig cB` along a row map `rowEmb` and a `L`-shifted column window
`j ↦ L + j` recovers `insertCol A pos (cB ∘ rowEmb)` whenever `L + pos = pBig` and `B` restricts to
`A` on that window. -/
private lemma submatrix_insertCol_shift {m' M m n : ℕ} {R : Type*}
    (B : Matrix (Fin m') (Fin M) R) (A : Matrix (Fin m) (Fin n) R)
    (rowEmb : Fin m → Fin m') (pos : Fin (n + 1)) (pBig : Fin (M + 1))
    (L : ℕ) (hLp : L + pos.1 = pBig.1) (hLM : L + n ≤ M)
    (cB : Fin m' → R)
    (hBA : ∀ (i : Fin m) (j : Fin n), B (rowEmb i) ⟨L + j.1, by omega⟩ = A i j) :
    (insertCol B pBig cB).submatrix rowEmb (fun j : Fin (n + 1) ↦ ⟨L + j.1, by omega⟩) =
      insertCol A pos (cB ∘ rowEmb) := by
  ext i j
  simp only [Matrix.submatrix_apply]
  refine pos.succAboveCases ?_ (fun j' ↦ ?_) j
  · have hp : (⟨L + pos.1, by omega⟩ : Fin (M + 1)) = pBig := Fin.ext hLp
    rw [hp, insertCol_apply_self, insertCol_apply_self]
    rfl
  · let k' : Fin M := ⟨L + j'.1, by omega⟩
    have hsucc : (⟨L + (pos.succAbove j').1, by omega⟩ : Fin (M + 1)) = pBig.succAbove k' := by
      ext
      simp only
      by_cases hlt : j'.castSucc < pos
      · have hlt' : k'.castSucc < pBig := by
          change L + j'.1 < pBig.1
          change j'.1 < pos.1 at hlt
          omega
        rw [Fin.succAbove_of_castSucc_lt pos j' hlt, Fin.succAbove_of_castSucc_lt pBig k' hlt']
        rfl
      · have hge : pos ≤ j'.castSucc := not_lt.mp hlt
        have hge' : pBig ≤ k'.castSucc := by
          change pBig.1 ≤ L + j'.1
          change pos.1 ≤ j'.1 at hge
          omega
        rw [Fin.succAbove_of_le_castSucc pos j' hge, Fin.succAbove_of_le_castSucc pBig k' hge']
        simp only [Fin.val_succ, k']
        omega
    rw [hsucc, insertCol_apply_succAbove, insertCol_apply_succAbove]
    exact hBA i j'

/-- Any contiguous `d × d` submatrix of `insertCol B p₀ c` lying strictly to the left of `p₀`
(`j₀ + d ≤ p₀.1`) agrees with the corresponding contiguous submatrix of `B`. -/
private lemma contiguousSubmatrix_insertCol_of_le {m M d i₀ j₀ : ℕ} {R : Type*}
    (B : Matrix (Fin m) (Fin M) R) (p₀ : Fin (M + 1)) (c : Fin m → R)
    (hi : i₀ + d ≤ m) (hj : j₀ + d ≤ M + 1) (hj_le : j₀ + d ≤ p₀.1) :
    (insertCol B p₀ c).contiguousSubmatrix d hi hj =
      B.contiguousSubmatrix d hi (j₀ := j₀) (by have := p₀.2; omega) := by
  ext a b
  simp only [Matrix.contiguousSubmatrix_apply]
  let k' : Fin M := ⟨j₀ + b.1, by have := p₀.2; have := b.2; omega⟩
  have hlt : k'.castSucc < p₀ := by
    change j₀ + b.1 < p₀.1
    have := b.2
    omega
  have hcol : (⟨j₀ + b.1, by omega⟩ : Fin (M + 1)) = p₀.succAbove k' := by
    rw [Fin.succAbove_of_castSucc_lt p₀ k' hlt]
    rfl
  rw [hcol, insertCol_apply_succAbove]

/-- Any contiguous `d × d` submatrix of `insertCol B p₀ c` lying strictly to the right of `p₀`
(`p₀.1 + 1 ≤ j₀`) agrees with the `(j₀ - 1)`-shifted contiguous submatrix of `B`. -/
private lemma contiguousSubmatrix_insertCol_of_gt {m M d i₀ j₀ : ℕ} {R : Type*}
    (B : Matrix (Fin m) (Fin M) R) (p₀ : Fin (M + 1)) (c : Fin m → R)
    (hi : i₀ + d ≤ m) (hj : j₀ + d ≤ M + 1) (hj_gt : p₀.1 + 1 ≤ j₀) :
    (insertCol B p₀ c).contiguousSubmatrix d hi hj =
      B.contiguousSubmatrix d hi (j₀ := j₀ - 1) (by omega) := by
  ext a b
  simp only [Matrix.contiguousSubmatrix_apply]
  let k' : Fin M := ⟨j₀ - 1 + b.1, by have := b.2; omega⟩
  have hge : p₀ ≤ k'.castSucc := by
    change p₀.1 ≤ j₀ - 1 + b.1
    omega
  have hcol : (⟨j₀ + b.1, by omega⟩ : Fin (M + 1)) = p₀.succAbove k' := by
    rw [Fin.succAbove_of_le_castSucc p₀ k' hge]
    ext
    simp [k']
    omega
  rw [hcol, insertCol_apply_succAbove]

end InsertColHelpers

/-! ### 2. Line insertion between consecutive columns or rows (`SSR` and `TP`) -/

section GeneralMiddleInsertion

private lemma isStrictlySignRegularWith_update_succ_right {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε) (σ : ℤˣ) :
    A.IsStrictlySignRegularWith (Function.update ε (n + 1) σ) := by
  intro k hk rows cols hrows hcols
  have hkn : k ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  have hne : k ≠ n + 1 := by omega
  rw [Function.update_of_ne hne]
  exact hA hk hrows hcols

private lemma exists_prependCol_same_pattern {m n : ℕ} {η : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith η) :
    ∃ c : Fin m → ℝ, (prependCol A c).IsStrictlySignRegularWith η := by
  obtain ⟨c, hc⟩ := exists_prependCol_isStrictlySignRegularWith hA (η (n + 1))
  have hupd : Function.update η (n + 1) (η (n + 1)) = η := by
    ext i
    by_cases hi : i = n + 1 <;> simp [hi]
  refine ⟨c, ?_⟩
  rwa [hupd] at hc

private lemma exists_appendCol_same_pattern {m n : ℕ} {η : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith η) :
    ∃ c : Fin m → ℝ, (appendCol A c).IsStrictlySignRegularWith η := by
  obtain ⟨c, hc⟩ := exists_appendCol_isStrictlySignRegularWith hA (η (n + 1))
  have hupd : Function.update η (n + 1) (η (n + 1)) = η := by
    ext i
    by_cases hi : i = n + 1 <;> simp [hi]
  refine ⟨c, ?_⟩
  rwa [hupd] at hc

private lemma exists_appendRow_same_pattern {m n : ℕ} {η : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith η) :
    ∃ r : Fin n → ℝ, (appendRow A r).IsStrictlySignRegularWith η := by
  obtain ⟨r, hr⟩ := exists_appendRow_isStrictlySignRegularWith hA (η (m + 1))
  have hupd : Function.update η (m + 1) (η (m + 1)) = η := by
    ext i
    by_cases hi : i = m + 1 <;> simp [hi]
  refine ⟨r, ?_⟩
  rwa [hupd] at hr

private lemma exists_padLeftCols_isStrictlySignRegularWith {m n : ℕ} {η : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith η) (L : ℕ) :
    ∃ B : Matrix (Fin m) (Fin (L + n)) ℝ,
      B.IsStrictlySignRegularWith η ∧
      ∀ (i : Fin m) (j : Fin n), B i ⟨L + j.1, by omega⟩ = A i j := by
  induction L with
  | zero =>
    refine ⟨A.submatrix id (fun j : Fin (0 + n) ↦ ⟨j.1, by omega⟩),
      hA.submatrix strictMono_id (fun _ _ h ↦ h), fun i j ↦ ?_⟩
    simp only [Matrix.submatrix_apply, id_eq]
    congr 1
    ext
    simp
  | succ L ih =>
    obtain ⟨B', hB', hB'_eq⟩ := ih
    obtain ⟨v, hv⟩ := exists_prependCol_same_pattern hB'
    refine ⟨(prependCol B' v).submatrix id (fun j : Fin (L + 1 + n) ↦ ⟨j.1, by omega⟩),
      hv.submatrix strictMono_id (fun _ _ h ↦ h), fun i j ↦ ?_⟩
    simp only [Matrix.submatrix_apply, id_eq]
    have hcol : (⟨L + 1 + j.1, by omega⟩ : Fin (L + n + 1)) =
        (⟨L + j.1, by omega⟩ : Fin (L + n)).succ := by
      ext
      simp
      omega
    rw [hcol, prependCol_apply_succ, hB'_eq]

private lemma exists_padRightCols_isStrictlySignRegularWith {m n : ℕ} {η : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith η) (R : ℕ) :
    ∃ B : Matrix (Fin m) (Fin (n + R)) ℝ,
      B.IsStrictlySignRegularWith η ∧
      ∀ (i : Fin m) (j : Fin n), B i ⟨j.1, by omega⟩ = A i j := by
  induction R with
  | zero => exact ⟨A, hA, fun _ _ ↦ rfl⟩
  | succ R ih =>
    obtain ⟨B', hB', hB'_eq⟩ := ih
    obtain ⟨v, hv⟩ := exists_appendCol_same_pattern hB'
    refine ⟨appendCol B' v, hv, fun i j ↦ ?_⟩
    have hcol : (⟨j.1, by omega⟩ : Fin (n + R + 1)) =
        (⟨j.1, by omega⟩ : Fin (n + R)).castSucc := rfl
    rw [hcol, appendCol_apply_castSucc, hB'_eq]

private lemma exists_padBottomRows_isStrictlySignRegularWith {m n : ℕ} {η : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith η) (D : ℕ) :
    ∃ B : Matrix (Fin (m + D)) (Fin n) ℝ,
      B.IsStrictlySignRegularWith η ∧
      ∀ (i : Fin m) (j : Fin n), B ⟨i.1, by omega⟩ j = A i j := by
  induction D with
  | zero => exact ⟨A, hA, fun _ _ ↦ rfl⟩
  | succ D ih =>
    obtain ⟨B', hB', hB'_eq⟩ := ih
    obtain ⟨v, hv⟩ := exists_appendRow_same_pattern hB'
    refine ⟨appendRow B' v, hv, fun i j ↦ ?_⟩
    have hrow : (⟨i.1, by omega⟩ : Fin (m + D + 1)) =
        (⟨i.1, by omega⟩ : Fin (m + D)).castSucc := rfl
    rw [hrow, appendRow_apply_castSucc, hB'_eq]

/-- Border-padding completion of an `m × n` strictly sign-regular matrix `A` into a
`(2 * N) × (2 * N)` square strictly sign-regular matrix (`N = m + n + 1`) placing column split
`pos : Fin (n + 1)` at the exact center `N`. -/
private lemma exists_evenSquare_completion_centered {m n : ℕ} {η : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith η)
    (pos : Fin (n + 1)) :
    ∃ B : Matrix (Fin (2 * (m + n + 1))) (Fin (2 * (m + n + 1))) ℝ,
      B.IsStrictlySignRegularWith η ∧
      ∀ (i : Fin m) (j : Fin n),
        B ⟨i.1, by omega⟩ ⟨(m + n + 1 - pos.1) + j.1, by omega⟩ = A i j := by
  let N := m + n + 1
  let L := N - pos.1
  let R := N - (n - pos.1)
  let D := 2 * N - m
  have hpos_le : pos.1 ≤ n := Nat.lt_succ_iff.mp pos.2
  obtain ⟨B₁, hB₁, hB₁_eq⟩ := exists_padLeftCols_isStrictlySignRegularWith hA L
  obtain ⟨B₂, hB₂, hB₂_eq⟩ := exists_padRightCols_isStrictlySignRegularWith hB₁ R
  obtain ⟨B₃, hB₃, hB₃_eq⟩ := exists_padBottomRows_isStrictlySignRegularWith hB₂ D
  let B_A : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
    B₃.submatrix (fun r ↦ ⟨r.1, by omega⟩) (fun k ↦ ⟨k.1, by omega⟩)
  refine ⟨B_A, hB₃.submatrix (fun _ _ h ↦ h) (fun _ _ h ↦ h), fun i j ↦ ?_⟩
  simp only [B_A, Matrix.submatrix_apply]
  rw [hB₃_eq, ← hB₁_eq i j, ← hB₂_eq i ⟨L + j.1, by omega⟩]

/-- **Column insertion at any position of a strictly sign-regular matrix**: given an `m × n` real
matrix `A` that is strictly sign-regular with sign pattern `ε`, any insertion index
`pos : Fin (n + 1)` (either between consecutive columns or at a border), and any sign `σ : ℤˣ`,
there exists a column `c : Fin m → ℝ` such that `insertCol A pos c` is strictly sign-regular with
sign pattern `Function.update ε (n + 1) σ`. -/
theorem exists_insertCol_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (pos : Fin (n + 1)) (σ : ℤˣ) :
    ∃ c : Fin m → ℝ,
      (insertCol A pos c).IsStrictlySignRegularWith (Function.update ε (n + 1) σ) := by
  let ε₀ : ℕ → ℤˣ := Function.update ε (n + 1) σ
  have hA₀ : A.IsStrictlySignRegularWith ε₀ := isStrictlySignRegularWith_update_succ_right hA σ
  let N := m + n + 1
  let L := N - pos.1
  have hpos_le : pos.1 ≤ n := Nat.lt_succ_iff.mp pos.2
  -- Step 1: Complete `A` via border extensions to a `(2 * N) × (2 * N)` square `SSR(ε₀)` matrix
  -- `B_A` centering column position `pos` at `N`.
  obtain ⟨B_A, hBA, hBA_eq⟩ := exists_evenSquare_completion_centered hA₀ pos
  -- Step 2: Insert a middle column at index `N` of `B_A`.
  obtain ⟨c_big, hc_big⟩ := exists_middle_insertCol_even_square hBA
  -- Step 3: Restrict back to the `m` rows and `n + 1` columns corresponding to `A` and `c`.
  let rowEmb : Fin m → Fin (2 * N) := fun i ↦ ⟨i.1, by omega⟩
  let colEmb : Fin (n + 1) → Fin (2 * N + 1) := fun j ↦ ⟨L + j.1, by omega⟩
  have hrow : StrictMono rowEmb := fun _ _ h ↦ h
  have hcol : StrictMono colEmb := fun a b (hab : a.1 < b.1) ↦ show L + a.1 < L + b.1 by omega
  refine ⟨c_big ∘ rowEmb, ?_⟩
  have hsub := submatrix_insertCol_shift B_A A rowEmb pos ⟨N, by omega⟩ L
    (by change (N - pos.1) + pos.1 = N; omega) (by omega) c_big hBA_eq
  rw [← hsub]
  exact hc_big.submatrix hrow hcol

/-- **Row insertion at any position of a strictly sign-regular matrix**: given an `m × n` real
matrix `A` that is strictly sign-regular with sign pattern `ε`, any insertion index
`pos : Fin (m + 1)` (either between consecutive rows or at a border), and any sign `σ : ℤˣ`, there
exists a row `r : Fin n → ℝ` such that `insertRow A pos r` is strictly sign-regular with sign
pattern `Function.update ε (m + 1) σ`. -/
theorem exists_insertRow_isStrictlySignRegularWith {m n : ℕ} {ε : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (pos : Fin (m + 1)) (σ : ℤˣ) :
    ∃ r : Fin n → ℝ,
      (insertRow A pos r).IsStrictlySignRegularWith (Function.update ε (m + 1) σ) := by
  obtain ⟨r, hr⟩ := exists_insertCol_isStrictlySignRegularWith hA.transpose pos σ
  exact ⟨r, by simpa using hr.transpose⟩

/-- Column insertion into an `m × n` strictly sign-regular matrix `A` at any position
`pos : Fin (n + 1)` for any target sign pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ min m n`. -/
theorem exists_insertCol_isStrictlySignRegularWith_of_pattern {m n : ℕ} {ε ε' : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (pos : Fin (n + 1)) (hε' : ∀ i, 1 ≤ i → i ≤ min m n → ε' i = ε i) :
    ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegularWith ε' := by
  obtain ⟨c, hc⟩ := exists_insertCol_isStrictlySignRegularWith hA pos (ε' (n + 1))
  refine ⟨c, fun k hk rows cols hrows hcols ↦ ?_⟩
  have hkm : k ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective rows hrows.injective
  have hkn1 : k ≤ n + 1 := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective cols hcols.injective
  have hpat : Function.update ε (n + 1) (ε' (n + 1)) k = ε' k := by
    rcases eq_or_lt_of_le hkn1 with rfl | hlt
    · simp
    · rw [Function.update_of_ne (by omega)]
      exact (hε' k hk (by omega)).symm
  rw [← hpat]
  exact hc hk hrows hcols

/-- Row insertion into an `m × n` strictly sign-regular matrix `A` at any position
`pos : Fin (m + 1)` for any target sign pattern `ε'` agreeing with `ε` on `1 ≤ i ≤ min m n`. -/
theorem exists_insertRow_isStrictlySignRegularWith_of_pattern {m n : ℕ} {ε ε' : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (pos : Fin (m + 1)) (hε' : ∀ i, 1 ≤ i → i ≤ min m n → ε' i = ε i) :
    ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegularWith ε' := by
  obtain ⟨r, hr⟩ := exists_insertCol_isStrictlySignRegularWith_of_pattern hA.transpose pos
    fun i hi1 himn ↦ hε' i hi1 (Nat.min_comm n m ▸ himn)
  exact ⟨r, by simpa using hr.transpose⟩

/-- **Line insertion between consecutive columns or rows (pattern-agreement form)**: for any
`m × n` strictly sign-regular real matrix `A` with sign pattern `ε` and any sign pattern `ε'`
agreeing with `ε` on `1 ≤ i ≤ min m n`, a column or row can be inserted at any position to form an
`m × (n + 1)` or `(m + 1) × n` strictly sign-regular matrix with sign pattern `ε'`. -/
theorem line_insertion_between_consecutive_with {m n : ℕ} {ε ε' : ℕ → ℤˣ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsStrictlySignRegularWith ε)
    (hε' : ∀ i, 1 ≤ i → i ≤ min m n → ε' i = ε i) :
    (∀ pos : Fin (n + 1),
      ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegularWith ε') ∧
    (∀ pos : Fin (m + 1),
      ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegularWith ε') :=
  ⟨fun pos ↦ exists_insertCol_isStrictlySignRegularWith_of_pattern hA pos hε',
   fun pos ↦ exists_insertRow_isStrictlySignRegularWith_of_pattern hA pos hε'⟩

/-- Pattern-free column insertion into an `m × n` strictly sign-regular matrix at any position
`pos : Fin (n + 1)`. -/
theorem exists_insertCol_isStrictlySignRegular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegular) (pos : Fin (n + 1)) :
    ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegular := by
  obtain ⟨ε, hAε⟩ := hA
  obtain ⟨c, hc⟩ := exists_insertCol_isStrictlySignRegularWith hAε pos 1
  exact ⟨c, hc.isStrictlySignRegular⟩

/-- Pattern-free row insertion into an `m × n` strictly sign-regular matrix at any position
`pos : Fin (m + 1)`. -/
theorem exists_insertRow_isStrictlySignRegular {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegular) (pos : Fin (m + 1)) :
    ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegular := by
  obtain ⟨ε, hAε⟩ := hA
  obtain ⟨r, hr⟩ := exists_insertRow_isStrictlySignRegularWith hAε pos 1
  exact ⟨r, hr.isStrictlySignRegular⟩

/-- **Line insertion between consecutive columns or rows**: given any `m × n` strictly sign-regular
real matrix `A` and any chosen sign `σ : ℤˣ`, a column can be inserted at any position
`pos : Fin (n + 1)` and a row can be inserted at any position `pos : Fin (m + 1)` so that the
resulting matrix remains strictly sign-regular, and whenever minors of a larger size occur (`n < m`
for column insertion, `m < n` for row insertion), all new top-order minors have strict sign `σ`. -/
theorem line_insertion_between_consecutive {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegular) (σ : ℤˣ) :
    (∀ pos : Fin (n + 1), ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegular ∧
      ∀ ⦃rows : Fin (n + 1) → Fin m⦄ ⦃cols : Fin (n + 1) → Fin (n + 1)⦄,
        StrictMono rows → StrictMono cols →
        0 < (σ : ℝ) * ((insertCol A pos c).submatrix rows cols).det) ∧
    (∀ pos : Fin (m + 1), ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegular ∧
      ∀ ⦃rows : Fin (m + 1) → Fin (m + 1)⦄ ⦃cols : Fin (m + 1) → Fin n⦄,
        StrictMono rows → StrictMono cols →
        0 < (σ : ℝ) * ((insertRow A pos r).submatrix rows cols).det) := by
  obtain ⟨ε, hAε⟩ := hA
  refine ⟨fun pos ↦ ?_, fun pos ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_insertCol_isStrictlySignRegularWith hAε pos σ
    exact ⟨c, hc.isStrictlySignRegular, fun rows cols hrows hcols ↦ by
      simpa using hc (Nat.succ_pos n) hrows hcols⟩
  · obtain ⟨r, hr⟩ := exists_insertRow_isStrictlySignRegularWith hAε pos σ
    exact ⟨r, hr.isStrictlySignRegular, fun rows cols hrows hcols ↦ by
      simpa using hr (Nat.succ_pos m) hrows hcols⟩

/-- **Column insertion for totally positive matrices** (Johnson–Smith, 2000): given any `m × n`
totally positive real matrix `A` and any column position `pos : Fin (n + 1)`, there exists a column
`c : Fin m → ℝ` such that `insertCol A pos c` is totally positive. -/
theorem exists_insertCol_isTotallyPositive {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) (pos : Fin (n + 1)) :
    ∃ c : Fin m → ℝ, (insertCol A pos c).IsTotallyPositive := by
  have hA1 : A.IsStrictlySignRegularWith 1 :=
    (Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive A).mpr hA
  obtain ⟨c, hc⟩ := exists_insertCol_isStrictlySignRegularWith hA1 pos 1
  have hupd : Function.update (1 : ℕ → ℤˣ) (n + 1) 1 = 1 := by
    ext i
    by_cases hi : i = n + 1 <;> simp [hi]
  rw [hupd] at hc
  exact ⟨c, (Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive _).mp hc⟩

/-- **Row insertion for totally positive matrices** (Johnson–Smith, 2000): given any `m × n`
totally positive real matrix `A` and any row position `pos : Fin (m + 1)`, there exists a row
`r : Fin n → ℝ` such that `insertRow A pos r` is totally positive. -/
theorem exists_insertRow_isTotallyPositive {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyPositive) (pos : Fin (m + 1)) :
    ∃ r : Fin n → ℝ, (insertRow A pos r).IsTotallyPositive := by
  have hA1 : A.IsStrictlySignRegularWith 1 :=
    (Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive A).mpr hA
  obtain ⟨r, hr⟩ := exists_insertRow_isStrictlySignRegularWith hA1 pos 1
  have hupd : Function.update (1 : ℕ → ℤˣ) (m + 1) 1 = 1 := by
    ext i
    by_cases hi : i = m + 1 <;> simp [hi]
  rw [hupd] at hr
  exact ⟨r, (Matrix.isStrictlySignRegularWith_one_iff_isTotallyPositive _).mp hr⟩

/-- Combined column and row insertion at any position for totally positive real matrices. -/
theorem line_insertion_between_consecutive_isTotallyPositive {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsTotallyPositive) :
    (∀ pos : Fin (n + 1), ∃ c : Fin m → ℝ, (insertCol A pos c).IsTotallyPositive) ∧
    (∀ pos : Fin (m + 1), ∃ r : Fin n → ℝ, (insertRow A pos r).IsTotallyPositive) :=
  ⟨exists_insertCol_isTotallyPositive hA, exists_insertRow_isTotallyPositive hA⟩

end GeneralMiddleInsertion

/-! ### 3. Interior and general line insertion for `SSR_p` matrices -/

section OrderMiddleInsertion

private lemma exists_padLeftCols_ofOrderWith {m n p : ℕ} (hpm : p ≤ m) (hpn : p ≤ n)
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) (k : ℕ) :
    ∃ B : Matrix (Fin m) (Fin (k + n)) ℝ,
      B.IsStrictlySignRegularOfOrderWith p ε ∧
      ∀ (i : Fin m) (j : Fin n), B i ⟨k + j.1, by omega⟩ = A i j := by
  induction k with
  | zero =>
    refine ⟨A.submatrix id (fun j : Fin (0 + n) ↦ ⟨j.1, by omega⟩),
      hA.submatrix strictMono_id (fun _ _ h ↦ h), fun i j ↦ ?_⟩
    simp only [Matrix.submatrix_apply, id_eq]
    congr 1
    ext
    simp
  | succ k ih =>
    obtain ⟨B', hB', hB'_eq⟩ := ih
    let M := addColLeftOfOrder p B'
    have hM : M.IsStrictlySignRegularOfOrderWith p ε :=
      isStrictlySignRegularOfOrderWith_addColLeftOfOrder hpm (by omega) hB'
    refine ⟨M.submatrix id (fun j : Fin (k + 1 + n) ↦ ⟨j.1, by omega⟩),
      hM.submatrix strictMono_id (fun _ _ h ↦ h), fun i j ↦ ?_⟩
    simp only [Matrix.submatrix_apply, id_eq]
    have hcol : (⟨k + 1 + j.1, by omega⟩ : Fin (k + n + 1)) =
        (⟨k + j.1, by omega⟩ : Fin (k + n)).succ := by
      ext
      simp
      omega
    have hsucc : M i (⟨k + j.1, by omega⟩ : Fin (k + n)).succ = B' i ⟨k + j.1, by omega⟩ :=
      congrFun (congrFun (submatrix_addColLeftOfOrder_succ p B') i) ⟨k + j.1, by omega⟩
    rw [hcol, hsucc, hB'_eq]

private lemma exists_padRightCols_ofOrderWith {m n p : ℕ} (hpm : p ≤ m) (hpn : p ≤ n)
    {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) (k : ℕ) :
    ∃ B : Matrix (Fin m) (Fin (n + k)) ℝ,
      B.IsStrictlySignRegularOfOrderWith p ε ∧
      ∀ (i : Fin m) (j : Fin n), B i ⟨j.1, by omega⟩ = A i j := by
  induction k with
  | zero => exact ⟨A, hA, fun _ _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨B', hB', hB'_eq⟩ := ih
    let M := appendColOfOrder p B'
    have hM : M.IsStrictlySignRegularOfOrderWith p ε :=
      isStrictlySignRegularOfOrderWith_appendColOfOrder hpm (by omega) hB'
    refine ⟨M, hM, fun i j ↦ ?_⟩
    have hcol : (⟨j.1, by omega⟩ : Fin (n + k + 1)) =
        (⟨j.1, by omega⟩ : Fin (n + k)).castSucc := rfl
    have hcast : M i (⟨j.1, by omega⟩ : Fin (n + k)).castSucc = B' i ⟨j.1, by omega⟩ :=
      congrFun (congrFun (submatrix_appendColOfOrder_castSucc p B') i) ⟨j.1, by omega⟩
    rw [hcol, hcast, hB'_eq]

/-- **Column insertion for order-bounded strictly sign-regular matrices**: given an `m × n` real
matrix `A` (`p ≤ m`, `p ≤ n`) that is strictly sign-regular of order `p` with sign pattern `ε`, and
any insertion position `pos : Fin (n + 1)`, there exists a column `c : Fin m → ℝ` such that
`insertCol A pos c` is strictly sign-regular of order `p` with sign pattern `ε`. -/
theorem exists_insertCol_isStrictlySignRegularOfOrderWith {m n p : ℕ}
    (hpm : p ≤ m) (hpn : p ≤ n) {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) (pos : Fin (n + 1)) :
    ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegularOfOrderWith p ε := by
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · exact ⟨0, Matrix.isStrictlySignRegularOfOrderWith_zero ε _⟩
  · have hpos_le : pos.1 ≤ n := Nat.lt_succ_iff.mp pos.2
    -- Step 1: Pad `p` columns on both left and right borders preserving `SSR_p(ε)`.
    obtain ⟨B₁, hB₁, hB₁_eq⟩ := exists_padLeftCols_ofOrderWith hpm hpn hA p
    obtain ⟨padA, hpadA, hpadA_eq⟩ := exists_padRightCols_ofOrderWith hpm (by omega) hB₁ p
    have hpadA_sub : ∀ (i : Fin m) (j : Fin n), padA i ⟨p + j.1, by omega⟩ = A i j := fun i j ↦ by
      rw [← hB₁_eq i j, ← hpadA_eq i ⟨p + j.1, by omega⟩]
    -- Step 2: Extract the `m × (2 * p)` window around `p + pos.1`.
    let W : Matrix (Fin m) (Fin (2 * p)) ℝ :=
      padA.submatrix id (fun u : Fin (2 * p) ↦ ⟨pos.1 + u.1, by omega⟩)
    have hW_mono : StrictMono (fun u : Fin (2 * p) ↦ (⟨pos.1 + u.1, by omega⟩ : Fin (p + n + p))) :=
      fun a b (hab : a.1 < b.1) ↦ show pos.1 + a.1 < pos.1 + b.1 by omega
    have hW : W.IsStrictlySignRegularOfOrderWith p ε := hpadA.submatrix strictMono_id hW_mono
    -- Step 3: Insert a middle column at index `p` of `W` preserving `SSR_p(ε)`.
    obtain ⟨c, hWc⟩ :=
      exists_middle_insertCol_isStrictlySignRegularOfOrderWith (q := p) (by omega) hW
    -- Step 4: Verify via Karlin's contiguous-minor criterion that `extPad` is `SSR_p(ε)`.
    let extPad : Matrix (Fin m) (Fin (p + n + p + 1)) ℝ :=
      insertCol padA ⟨p + pos.1, by omega⟩ c
    have hW_ext : extPad.submatrix id (fun u : Fin (2 * p + 1) ↦ ⟨pos.1 + u.1, by omega⟩) =
        insertCol W ⟨p, by omega⟩ c :=
      submatrix_insertCol_shift padA W id ⟨p, by omega⟩ ⟨p + pos.1, by omega⟩ pos.1
        (by simp; omega) (by omega) c (fun _ _ ↦ rfl)
    have hextPad : extPad.IsStrictlySignRegularOfOrderWith p ε := by
      rw [karlin_isStrictlySignRegularOfOrderWith_iff]
      have hpadA_contig := (karlin_isStrictlySignRegularOfOrderWith_iff p ε padA).mp hpadA
      have hWc_contig := (karlin_isStrictlySignRegularOfOrderWith_iff p ε _).mp hWc
      intro d hd1 hdp i₀ j₀ hi hj
      by_cases hj_le : j₀ + d ≤ p + pos.1
      · rw [contiguousSubmatrix_insertCol_of_le padA ⟨p + pos.1, by omega⟩ c hi hj hj_le]
        exact hpadA_contig hd1 hdp hi (by omega)
      · by_cases hj_gt : p + pos.1 + 1 ≤ j₀
        · rw [contiguousSubmatrix_insertCol_of_gt padA ⟨p + pos.1, by omega⟩ c hi hj hj_gt]
          exact hpadA_contig hd1 hdp hi (by omega)
        · have hjW : (j₀ - pos.1) + d ≤ 2 * p + 1 := by omega
          have hsub_eq : extPad.contiguousSubmatrix d hi hj =
              (insertCol W ⟨p, by omega⟩ c).contiguousSubmatrix d hi hjW := by
            ext a b
            rw [← hW_ext]
            simp only [Matrix.contiguousSubmatrix_apply, Matrix.submatrix_apply, id_eq]
            congr 1
            ext
            simp
            omega
          rw [hsub_eq]
          exact hWc_contig hd1 hdp hi hjW
    -- Step 5: Restrict `extPad` back to the `n + 1` columns corresponding to `insertCol A pos c`.
    refine ⟨c, ?_⟩
    have hA_ext : extPad.submatrix id (fun j : Fin (n + 1) ↦ ⟨p + j.1, by omega⟩) =
        insertCol A pos c :=
      submatrix_insertCol_shift padA A id pos ⟨p + pos.1, by omega⟩ p rfl (by omega) c hpadA_sub
    rw [← hA_ext]
    exact hextPad.submatrix strictMono_id
      (fun a b (hab : a.1 < b.1) ↦ show p + a.1 < p + b.1 by omega)

/-- **Row insertion for order-bounded strictly sign-regular matrices**: given an `m × n` real
matrix `A` (`p ≤ m`, `p ≤ n`) that is strictly sign-regular of order `p` with sign pattern `ε`, and
any insertion position `pos : Fin (m + 1)`, there exists a row `r : Fin n → ℝ` such that
`insertRow A pos r` is strictly sign-regular of order `p` with sign pattern `ε`. -/
theorem exists_insertRow_isStrictlySignRegularOfOrderWith {m n p : ℕ}
    (hpm : p ≤ m) (hpn : p ≤ n) {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) (pos : Fin (m + 1)) :
    ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegularOfOrderWith p ε := by
  obtain ⟨r, hr⟩ :=
    exists_insertCol_isStrictlySignRegularOfOrderWith hpn hpm hA.transpose pos
  exact ⟨r, by simpa using hr.transpose⟩

/-- Pattern-free column insertion preserving `IsStrictlySignRegularOfOrder p` (`p ≤ m`,
`p ≤ n`). -/
theorem exists_insertCol_isStrictlySignRegularOfOrder {m n p : ℕ}
    (hpm : p ≤ m) (hpn : p ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrder p) (pos : Fin (n + 1)) :
    ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegularOfOrder p := by
  obtain ⟨ε, hAε⟩ := hA
  obtain ⟨c, hc⟩ := exists_insertCol_isStrictlySignRegularOfOrderWith hpm hpn hAε pos
  exact ⟨c, hc.isStrictlySignRegularOfOrder⟩

/-- Pattern-free row insertion preserving `IsStrictlySignRegularOfOrder p` (`p ≤ m`, `p ≤ n`). -/
theorem exists_insertRow_isStrictlySignRegularOfOrder {m n p : ℕ}
    (hpm : p ≤ m) (hpn : p ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrder p) (pos : Fin (m + 1)) :
    ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegularOfOrder p := by
  obtain ⟨ε, hAε⟩ := hA
  obtain ⟨r, hr⟩ := exists_insertRow_isStrictlySignRegularOfOrderWith hpm hpn hAε pos
  exact ⟨r, hr.isStrictlySignRegularOfOrder⟩

/-- Strict-inequality column insertion preserving `IsStrictlySignRegularOfOrderWith p ε` (`p < m`,
`p < n`). -/
theorem exists_insertCol_isStrictlySignRegularOfOrderWith_of_lt {m n p : ℕ}
    (hpm : p < m) (hpn : p < n) {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) (pos : Fin (n + 1)) :
    ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegularOfOrderWith p ε :=
  exists_insertCol_isStrictlySignRegularOfOrderWith hpm.le hpn.le hA pos

/-- Strict-inequality row insertion preserving `IsStrictlySignRegularOfOrderWith p ε` (`p < m`,
`p < n`). -/
theorem exists_insertRow_isStrictlySignRegularOfOrderWith_of_lt {m n p : ℕ}
    (hpm : p < m) (hpn : p < n) {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) (pos : Fin (m + 1)) :
    ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegularOfOrderWith p ε :=
  exists_insertRow_isStrictlySignRegularOfOrderWith hpm.le hpn.le hA pos

/-- **Line insertion between consecutive columns or rows for `SSR_p(ε)` matrices** (`p < m`,
`p < n`): any column or row insertion position admits a column or row preserving strict
sign-regularity of order `p` with sign pattern `ε`. -/
theorem line_insertion_between_consecutive_ofOrderWith {m n p : ℕ}
    (hpm : p < m) (hpn : p < n) {ε : ℕ → ℤˣ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrderWith p ε) :
    (∀ pos : Fin (n + 1),
      ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegularOfOrderWith p ε) ∧
    (∀ pos : Fin (m + 1),
      ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegularOfOrderWith p ε) :=
  ⟨exists_insertCol_isStrictlySignRegularOfOrderWith_of_lt hpm hpn hA,
   exists_insertRow_isStrictlySignRegularOfOrderWith_of_lt hpm hpn hA⟩

/-- **Pattern-free line insertion between consecutive columns or rows for `SSR_p` matrices**
(`p < m`, `p < n`). -/
theorem line_insertion_between_consecutive_ofOrder {m n p : ℕ}
    (hpm : p < m) (hpn : p < n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsStrictlySignRegularOfOrder p) :
    (∀ pos : Fin (n + 1),
      ∃ c : Fin m → ℝ, (insertCol A pos c).IsStrictlySignRegularOfOrder p) ∧
    (∀ pos : Fin (m + 1),
      ∃ r : Fin n → ℝ, (insertRow A pos r).IsStrictlySignRegularOfOrder p) := by
  obtain ⟨ε, hAε⟩ := hA
  obtain ⟨hcol, hrow⟩ := line_insertion_between_consecutive_ofOrderWith hpm hpn hAε
  exact ⟨fun pos ↦ let ⟨c, hc⟩ := hcol pos; ⟨c, hc.isStrictlySignRegularOfOrder⟩,
    fun pos ↦ let ⟨r, hr⟩ := hrow pos; ⟨r, hr.isStrictlySignRegularOfOrder⟩⟩

/-- Column insertion at any position preserving `IsTotallyPositiveOfOrder p` (`p ≤ m`, `p ≤ n`). -/
theorem exists_insertCol_isTotallyPositiveOfOrder {m n p : ℕ}
    (hpm : p ≤ m) (hpn : p ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyPositiveOfOrder p) (pos : Fin (n + 1)) :
    ∃ c : Fin m → ℝ, (insertCol A pos c).IsTotallyPositiveOfOrder p := by
  have hA1 : A.IsStrictlySignRegularOfOrderWith p 1 :=
    (Matrix.isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder p A).mpr hA
  obtain ⟨c, hc⟩ := exists_insertCol_isStrictlySignRegularOfOrderWith hpm hpn hA1 pos
  exact ⟨c, (Matrix.isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder p _).mp hc⟩

/-- Row insertion at any position preserving `IsTotallyPositiveOfOrder p` (`p ≤ m`, `p ≤ n`). -/
theorem exists_insertRow_isTotallyPositiveOfOrder {m n p : ℕ}
    (hpm : p ≤ m) (hpn : p ≤ n) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsTotallyPositiveOfOrder p) (pos : Fin (m + 1)) :
    ∃ r : Fin n → ℝ, (insertRow A pos r).IsTotallyPositiveOfOrder p := by
  have hA1 : A.IsStrictlySignRegularOfOrderWith p 1 :=
    (Matrix.isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder p A).mpr hA
  obtain ⟨r, hr⟩ := exists_insertRow_isStrictlySignRegularOfOrderWith hpm hpn hA1 pos
  exact ⟨r, (Matrix.isStrictlySignRegularOfOrderWith_one_iff_isTotallyPositiveOfOrder p _).mp hr⟩

end OrderMiddleInsertion

end Papers.arxiv_2411_14287
