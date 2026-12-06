module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "k-non-crossing trees and
   edge statistics modulo k", arXiv:2403.13937v1, https://arxiv.org/abs/2403.13937v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13937.NoncrossingTreeEquiv
public import Papers.arxiv_2403_13937.Enumeration

/-!
# Closed-Form Enumeration and Errata Counterexamples for Rooted Non-Crossing Trees

Combines the graph-to-butterfly bijection `noncrossingTreeEquivKNoncrossingTree` with the
Lagrange–Bürmann generating-function extraction in `Enumeration.lean` to establish the closed-form
bivariate enumeration of rooted non-crossing trees (`NoncrossingTree n`) by left and right edge
counts, together with genuine-carrier counterexamples to the typographical exponent `n - 2 - j` on
line 240 of `arXiv:2403.13937v1`, proved under standard Lean axioms.

## Main declarations

- **Closed-form enumeration of `NoncrossingTree n`**: `mul_card_noncrossingTree_edgeProfile`,
  `dvd_noncrossingTree_edgeProfile_numer`, `card_noncrossingTree_edgeProfile_eq`,
  `card_noncrossingTree_edgeProfile_eq_zero_of_sum_ne`, `mul_card_noncrossingTree_leftEdgeCount`,
  `card_noncrossingTree_leftEdgeCount`, `card_noncrossingTree_leftEdgeCount_of_gt`,
  `card_noncrossingTree_one`, `card_noncrossingTree_zero`.
- **Non-vacuity and errata counterexamples**: `card_fig1Tree_profile`,
  `noncrossingTree_three_one_card`, `noncrossingTree_sub_two_sub_counterexample_three`,
  `noncrossingTree_five_two_card`, `noncrossingTree_sub_two_sub_counterexample_five`.

## Source correspondence

- `main.tex` (`arXiv:2403.13937v1`), Section 1 (`lines 209–242`).

## Formalization Notes

- In `main.tex` (`arXiv:2403.13937v1`, Section 1, line 240), the
  displayed coefficient extraction prints $\frac{1}{n-1}\binom{n-2-j}{j}\binom{2n-2-j}{n-2-j}$,
  replacing $n - 2 + j$ by $n - 2 - j$ in the first binomial factor when expanding
  $(1 - \ell v)^{-(n-1)}$. Repaired in `mul_card_noncrossingTree_edgeProfile` and
  `card_noncrossingTree_edgeProfile_eq`, with genuine `NoncrossingTree` counterexamples in
  `noncrossingTree_sub_two_sub_counterexample_three` (`n = 3, j = 1`) and
  `noncrossingTree_sub_two_sub_counterexample_five` (`n = 5, j = 2`).
-/

public section

namespace Papers.arxiv_2403_13937

/-! ### 1. Closed-Form Bivariate Enumeration of `NoncrossingTree n` -/

/-- Cleared-denominator bivariate enumeration of rooted non-crossing trees on `n ≥ 2` vertices with
`j ≤ n - 2` left edges and `n - 1 - j` right edges. -/
theorem mul_card_noncrossingTree_edgeProfile {n : ℕ} [NeZero n] {j : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ n - 2) :
    (n - 1) *
        Fintype.card
          { T : NoncrossingTree n // T.leftEdgeCount = j ∧ T.rightEdgeCount = n - 1 - j } =
      (n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j) := by
  rw [card_noncrossingTree_edgeProfile n j (n - 1 - j)]
  exact mul_card_kNoncrossingTree_two hn hj

/-- Divisibility of `(n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j)` by `n - 1` for
`2 ≤ n` and `j ≤ n - 2`. -/
theorem dvd_noncrossingTree_edgeProfile_numer {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) :
    n - 1 ∣ (n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j) := by
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨_, (mul_card_noncrossingTree_edgeProfile hn hj).symm⟩

/-- Exact closed-form number of rooted non-crossing trees on `n ≥ 2` vertices with `j ≤ n - 2`
left edges and `n - 1 - j` right edges. -/
theorem card_noncrossingTree_edgeProfile_eq {n : ℕ} [NeZero n] {j : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ n - 2) :
    Fintype.card
        { T : NoncrossingTree n // T.leftEdgeCount = j ∧ T.rightEdgeCount = n - 1 - j } =
      ((n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j)) / (n - 1) := by
  rw [card_noncrossingTree_edgeProfile n j (n - 1 - j)]
  exact card_kNoncrossingTree_two hn hj

/-- When `j + r ≠ n - 1`, there are no rooted non-crossing trees on `n` vertices with `j` left
edges and `r` right edges. -/
theorem card_noncrossingTree_edgeProfile_eq_zero_of_sum_ne {n : ℕ} [NeZero n] {j r : ℕ}
    (hne : j + r ≠ n - 1) :
    Fintype.card { T : NoncrossingTree n // T.leftEdgeCount = j ∧ T.rightEdgeCount = r } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨T, hj, hr⟩ ↦ hne ?_⟩
  rw [← hj, ← hr]
  exact T.leftEdgeCount_add_rightEdgeCount

private def leftEdgeSubtypeEquiv {n : ℕ} [NeZero n] (j : ℕ) :
    { T : NoncrossingTree n // T.leftEdgeCount = j } ≃
      { T : NoncrossingTree n // T.leftEdgeCount = j ∧ T.rightEdgeCount = n - 1 - j } :=
  Equiv.subtypeEquivRight fun T ↦
    ⟨fun hj ↦ ⟨hj, by have := T.leftEdgeCount_add_rightEdgeCount; omega⟩, fun h ↦ h.1⟩

/-- Cleared-denominator closed-form enumeration of rooted non-crossing trees on `n ≥ 2` vertices
having `j ≤ n - 2` left edges. -/
theorem mul_card_noncrossingTree_leftEdgeCount {n : ℕ} [NeZero n] {j : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ n - 2) :
    (n - 1) * Fintype.card { T : NoncrossingTree n // T.leftEdgeCount = j } =
      (n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j) := by
  rw [Fintype.card_congr (leftEdgeSubtypeEquiv j)]
  exact mul_card_noncrossingTree_edgeProfile hn hj

/-- Exact closed-form enumeration of rooted non-crossing trees on `n ≥ 2` vertices having
`j ≤ n - 2` left edges. -/
theorem card_noncrossingTree_leftEdgeCount {n : ℕ} [NeZero n] {j : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ n - 2) :
    Fintype.card { T : NoncrossingTree n // T.leftEdgeCount = j } =
      ((n - 2 + j).choose j * (2 * n - 2 - j).choose (n - 2 - j)) / (n - 1) := by
  rw [Fintype.card_congr (leftEdgeSubtypeEquiv j)]
  exact card_noncrossingTree_edgeProfile_eq hn hj

/-- For `2 ≤ n` and `n - 2 < j`, no rooted non-crossing tree on `n` vertices has `j` left edges. -/
theorem card_noncrossingTree_leftEdgeCount_of_gt {n : ℕ} [NeZero n] {j : ℕ} (hn : 2 ≤ n)
    (hj : n - 2 < j) :
    Fintype.card { T : NoncrossingTree n // T.leftEdgeCount = j } = 0 := by
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨T, hT⟩ ↦ by have := T.leftEdgeCount_le_sub_two hn; omega⟩

/-- There are `0` non-crossing trees on `0` vertices. -/
theorem card_noncrossingTree_zero : Fintype.card (NoncrossingTree 0) = 0 :=
  Fintype.card_eq_zero

/-- There is a unique non-crossing tree on `1` vertex. -/
@[simp] theorem card_noncrossingTree_one : Fintype.card (NoncrossingTree 1) = 1 := by
  rw [Fintype.card_congr (noncrossingTreeEquivKNoncrossingTree 1), Fintype.card_eq_one_iff]
  refine ⟨⟨⟨[]⟩, rfl⟩, fun ⟨⟨rc⟩, ht⟩ ↦ Subtype.ext (KNoncrossingTree.ext ?_)⟩
  cases rc with
  | nil => rfl
  | cons b bs =>
    have hb := b.numNodes_pos
    rw [KNoncrossingTree.numNodes_def] at ht
    simp only [List.map_cons, List.sum_cons] at ht
    omega

/-! ### 2. Non-Vacuity Checks and Genuine-Carrier Errata Counterexamples -/

/-- Non-vacuity check on `NoncrossingTree 10` with `(2, 7)` left and right edges (the edge profile
inhabited by `fig1Tree`): there are `40040` such non-crossing trees. -/
theorem card_fig1Tree_profile :
    Fintype.card
        { T : NoncrossingTree 10 // T.leftEdgeCount = 2 ∧ T.rightEdgeCount = 7 } =
      40040 := by
  have h7 : (7 : ℕ) = 10 - 1 - 2 := rfl
  rw [h7, card_noncrossingTree_edgeProfile_eq (n := 10) (j := 2) (by decide) (by decide)]
  decide

/-- At `n = 3, j = 1`, there is `1` rooted non-crossing tree on `Fin 3` with `1` left edge and `1`
right edge. -/
theorem noncrossingTree_three_one_card :
    Fintype.card
        { T : NoncrossingTree 3 // T.leftEdgeCount = 1 ∧ T.rightEdgeCount = 3 - 1 - 1 } =
      1 := by
  rw [card_noncrossingTree_edgeProfile_eq (n := 3) (j := 1) (by decide) (by decide)]
  decide

/-- Genuine-carrier counterexample at `n = 3, j = 1` showing that the unedited printed expression
`((n - 2 - j).choose j * (2 * n - 2 - j).choose (n - 2 - j)) / (n - 1)` evaluates to `0`, whereas
the actual count of `NoncrossingTree 3` with `1` left edge and `1` right edge is `1`. -/
theorem noncrossingTree_sub_two_sub_counterexample_three :
    ((3 - 2 - 1).choose 1 * (2 * 3 - 2 - 1).choose (3 - 2 - 1)) / (3 - 1) ≠
      Fintype.card
        { T : NoncrossingTree 3 // T.leftEdgeCount = 1 ∧ T.rightEdgeCount = 3 - 1 - 1 } := by
  rw [noncrossingTree_three_one_card]
  decide

/-- At `n = 5, j = 2` (where both binomial arguments `n - 2 - j = 1` and `j = 2` are strictly
positive integers), there are `15` rooted non-crossing trees on `Fin 5` with `2` left edges and
`2` right edges. -/
theorem noncrossingTree_five_two_card :
    Fintype.card
        { T : NoncrossingTree 5 // T.leftEdgeCount = 2 ∧ T.rightEdgeCount = 5 - 1 - 2 } =
      15 := by
  rw [card_noncrossingTree_edgeProfile_eq (n := 5) (j := 2) (by decide) (by decide)]
  decide

/-- Genuine-carrier counterexample at `n = 5, j = 2` (strictly positive upper index `5 - 2 - 2 = 1`
and lower index `j = 2`) showing that the unedited printed expression evaluates to `0`, whereas the
actual count of `NoncrossingTree 5` with `2` left edges and `2` right edges is `15`. -/
theorem noncrossingTree_sub_two_sub_counterexample_five :
    ((5 - 2 - 2).choose 2 * (2 * 5 - 2 - 2).choose (5 - 2 - 2)) / (5 - 1) ≠
      Fintype.card
        { T : NoncrossingTree 5 // T.leftEdgeCount = 2 ∧ T.rightEdgeCount = 5 - 1 - 2 } := by
  rw [noncrossingTree_five_two_card]
  decide

end Papers.arxiv_2403_13937
