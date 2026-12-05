module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.ClosedForm
public import Papers.arxiv_2405_12389.Extremal

/-!
# Single-Defect Chains and Two-Defect Comparisons

This module formalizes the single-defect and two-defect comparison results from Section 2
(`L859–933`) of Sigarreta and Cruz-Suárez under standard Lean axioms (fixed-`(n, X_2)` extrema
from `L934–943` are formalized in `Papers.arxiv_2405_12389.FixedKinkExtrema`):

* **Propositions 3 and 4** (`\label{p1d}` and `\label{p2d}`): strict ascending and descending
  chains of single-defect polyomino chains (`singleTwoLinks`, `singleOneLinks`), plateaus for
  interior defect placement, two-defect comparisons (`twoEndTwoLinks`, `twoEndOneLinks`), repaired
  valid thresholds ($n \ge 7$ for Proposition 3, $n \ge 9$ for Proposition 4), and concrete
  counterexamples for the misstated `n ≥ 5` bounds.
* **Reversal symmetry and cross-comparison remark** (`L922–933`): `zc1Chain_twoEndTwoLinks_lt`
  and `zc2Chain_twoEndTwoLinks_lt` ($n \ge 6$), and graph reversal symmetry of single-defect chains.

## Main declarations

* `Papers.arxiv_2405_12389.singleTwoLinks`, `Papers.arxiv_2405_12389.singleOneLinks`,
  `Papers.arxiv_2405_12389.twoEndTwoLinks`, `Papers.arxiv_2405_12389.twoEndOneLinks`:
  one- and two-defect polyomino chain link families.
* `Papers.arxiv_2405_12389.prop3_zc1_ascending`,
  `Papers.arxiv_2405_12389.prop3_zc1_descending`,
  `Papers.arxiv_2405_12389.prop3_zc1_twoEnd`: Proposition 3 (`\label{p1d}`, repaired $n \ge 7$,
  with `n = 5, 6` counterexamples).
* `Papers.arxiv_2405_12389.prop4_zc2_ascending`,
  `Papers.arxiv_2405_12389.prop4_zc2_descending`,
  `Papers.arxiv_2405_12389.prop4_zc2_twoEnd`: Proposition 4 (`\label{p2d}`, repaired $n \ge 9$,
  with `n = 5, 6, 7, 8` counterexamples).
* `Papers.arxiv_2405_12389.zc1Chain_twoEndTwoLinks_lt`,
  `Papers.arxiv_2405_12389.zc2Chain_twoEndTwoLinks_lt`,
  `Papers.arxiv_2405_12389.singleTwoLinks_reverseIso`,
  `Papers.arxiv_2405_12389.singleOneLinks_reverseIso`: Remark (`L922–933`).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Proposition `\label{p1d}` (`L864–903`): `prop3_zc1_ascending`,
    `prop3_zc1_descending`, `prop3_zc1_twoEnd`, `prop3_counterexample_n5_asc`,
    `prop3_counterexample_n5_desc`, `prop3_counterexample_n6_asc`, `prop3_counterexample_n6_desc`.
  * Section 2, Proposition `\label{p2d}` (`L907–920`): `prop4_zc2_ascending`,
    `prop4_zc2_descending`, `prop4_zc2_twoEnd`, `prop4_counterexample_n5_asc`,
    `prop4_counterexample_n6_asc`, `prop4_counterexample_n7_asc`, `prop4_counterexample_n8_asc`,
    `prop4_counterexample_n8_desc`.
  * Section 2, Remark (`L922–933`): `zc1Chain_twoEndTwoLinks_lt`, `zc2Chain_twoEndTwoLinks_lt`,
    `singleTwoLinks_reverseIso`, `singleOneLinks_reverseIso`.

## Formalization Notes

* In `arXiv:2405.12389v1`, Section 2, Proposition `\label{p1d}` (`L864–876`), the main ascending
  and descending strict inequalities are stated for $n \ge 5$, which fails at $n = 5$ and $n = 6$
  and holds for $n \ge 7$ (the "Moreover" inequalities hold for $n \ge 6$ as stated).
* In `arXiv:2405.12389v1`, Section 2, Proposition `\label{p2d}` (`L907–920`), the main ascending
  and descending strict inequalities are stated for $n \ge 5$, which fails at $n = 5, 6, 7, 8$
  and holds for $n \ge 9$ (the "Moreover" inequalities hold for $n \ge 8$ as stated; also `L913`
  prints `(2, ..., 2, 1, 2, 2)` with one fewer trailing `2` than `(2, ..., 2, 1, 2, 2, 2)`).
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### Single- and Two-Defect Link Families -/

/-- Polyomino chain `PC(1,...,1, 2, 1,...,1)` with `i` collinear links, one kink link, and `j`
collinear links (`n = i + j + 3` squares, `X_2 = 1`). -/
def singleTwoLinks (i j : ℕ) : List LinkType :=
  List.replicate i .one ++ [.two] ++ List.replicate j .one

theorem singleTwoLinks_def (i j : ℕ) :
    singleTwoLinks i j = List.replicate i .one ++ [.two] ++ List.replicate j .one := by
  unfold singleTwoLinks; rfl

/-- Polyomino chain `PC(2,...,2, 1, 2,...,2)` with `i` kink links, one collinear link, and `j`
kink links (`n = i + j + 3` squares, `X_2 = i + j`). -/
def singleOneLinks (i j : ℕ) : List LinkType :=
  List.replicate i .two ++ [.one] ++ List.replicate j .two

theorem singleOneLinks_def (i j : ℕ) :
    singleOneLinks i j = List.replicate i .two ++ [.one] ++ List.replicate j .two := by
  unfold singleOneLinks; rfl

/-- Polyomino chain `PC(2, 1,...,1, 2)` on `n` squares (`n ≥ 4`, `X_2 = 2`). -/
def twoEndTwoLinks (n : ℕ) : List LinkType :=
  [.two] ++ List.replicate (n - 4) .one ++ [.two]

theorem twoEndTwoLinks_def (n : ℕ) :
    twoEndTwoLinks n = [.two] ++ List.replicate (n - 4) .one ++ [.two] := by
  unfold twoEndTwoLinks; rfl

/-- Polyomino chain `PC(1, 2,...,2, 1)` on `n` squares (`n ≥ 4`, `X_2 = n - 4`). -/
def twoEndOneLinks (n : ℕ) : List LinkType :=
  [.one] ++ List.replicate (n - 4) .two ++ [.one]

theorem twoEndOneLinks_def (n : ℕ) :
    twoEndOneLinks n = [.one] ++ List.replicate (n - 4) .two ++ [.one] := by
  unfold twoEndOneLinks; rfl

@[simp] theorem length_singleTwoLinks (i j : ℕ) : (singleTwoLinks i j).length = i + j + 1 := by
  simp [singleTwoLinks_def]; omega

@[simp] theorem reverse_singleTwoLinks (i j : ℕ) :
    (singleTwoLinks i j).reverse = singleTwoLinks j i := by
  simp [singleTwoLinks_def, List.append_assoc]

@[simp] theorem count_two_singleTwoLinks (i j : ℕ) : (singleTwoLinks i j).count .two = 1 := by
  simp [singleTwoLinks_def, List.count_append, List.count_replicate]

@[simp] theorem length_singleOneLinks (i j : ℕ) : (singleOneLinks i j).length = i + j + 1 := by
  simp [singleOneLinks_def]; omega

@[simp] theorem reverse_singleOneLinks (i j : ℕ) :
    (singleOneLinks i j).reverse = singleOneLinks j i := by
  simp [singleOneLinks_def, List.append_assoc]

@[simp] theorem count_two_singleOneLinks (i j : ℕ) : (singleOneLinks i j).count .two = i + j := by
  simp [singleOneLinks_def, List.count_append]

@[simp] theorem length_twoEndTwoLinks {n : ℕ} (hn : 4 ≤ n) :
    (twoEndTwoLinks n).length = n - 2 := by
  simp [twoEndTwoLinks_def]; omega

@[simp] theorem length_twoEndOneLinks {n : ℕ} (hn : 4 ≤ n) :
    (twoEndOneLinks n).length = n - 2 := by
  simp [twoEndOneLinks_def]; omega

/-! ### Segment Decompositions for Defect and Extremal Families -/

private lemma replicate_append_singleton {α : Type*} (k : ℕ) (x : α) :
    List.replicate (k + 1) x = List.replicate k x ++ [x] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (x :: ·) ih

private lemma linksOfSegments_replicate_two_succ (k : ℕ) :
    linksOfSegments (List.replicate (k + 1) 2) = List.replicate k .two := by
  induction k with
  | zero =>
    rw [show List.replicate 1 2 = [2] from rfl, linksOfSegments_singleton]
    rfl
  | succ k ih =>
    conv_lhs => rw [List.replicate_succ, List.replicate_succ]
    rw [linksOfSegments_cons_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
      List.singleton_append, ← List.replicate_succ, ih, List.replicate_succ]

private lemma linksOfSegments_cons_replicate_two (l j : ℕ) :
    linksOfSegments (l :: List.replicate j 2) =
      List.replicate (l - 2) .one ++ List.replicate j .two := by
  cases j with
  | zero => simp [linksOfSegments_singleton]
  | succ j =>
    rw [List.replicate_succ, linksOfSegments_cons_cons,
      ← List.replicate_succ, linksOfSegments_replicate_two_succ]
    simp [List.append_assoc]
    rfl

private lemma linksOfSegments_twoSegs (i d j : ℕ) :
    linksOfSegments (List.replicate i 2 ++ [d] ++ List.replicate j 2) =
      List.replicate i .two ++ List.replicate (d - 2) .one ++ List.replicate j .two := by
  induction i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.singleton_append]
    exact linksOfSegments_cons_replicate_two d j
  | succ i ih =>
    have hne : List.replicate i 2 ++ [d] ++ List.replicate j 2 ≠ [] := by simp
    cases h : List.replicate i 2 ++ [d] ++ List.replicate j 2 with
    | nil => exact absurd h hne
    | cons x xs =>
      rw [List.replicate_succ, List.cons_append, List.cons_append, List.append_assoc]
      rw [List.append_assoc] at h
      rw [h, linksOfSegments_cons_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
        List.singleton_append, ← h, ← List.append_assoc, ih]
      simp [List.replicate_succ, List.append_assoc]

private lemma linksOfSegments_replicate_two_append_singleton (r b : ℕ) :
    linksOfSegments (2 :: List.replicate r 2 ++ [b]) =
      List.replicate (r + 1) .two ++ List.replicate (b - 2) .one := by
  induction r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons_append, linksOfSegments_cons_cons,
      Nat.sub_self, List.replicate_zero, List.nil_append,
      linksOfSegments_singleton, List.replicate_succ]
  | succ r ih =>
    simp only [List.replicate_succ, List.cons_append, linksOfSegments_cons_cons, Nat.sub_self,
      List.replicate_zero, List.nil_append] at ih ⊢
    rw [ih]

private lemma linksOfSegments_cons_replicate_two_append (a r b : ℕ) :
    linksOfSegments (a :: List.replicate r 2 ++ [b]) =
      List.replicate (a - 2) .one ++ List.replicate (r + 1) .two ++
        List.replicate (b - 2) .one := by
  cases r with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, List.cons_append, linksOfSegments_cons_cons,
      linksOfSegments_singleton, List.replicate_succ, List.append_assoc]
  | succ r =>
    simp only [List.replicate_succ, List.cons_append, linksOfSegments_cons_cons]
    have heq := linksOfSegments_replicate_two_append_singleton r b
    simp only [List.cons_append] at heq
    rw [heq]
    simp [List.replicate_succ, List.append_assoc]

private lemma segmentsOfLinks_singleTwoLinks (i j : ℕ) :
    segmentsOfLinks (singleTwoLinks i j) = [i + 2, j + 2] := by
  have heq : singleTwoLinks i j = linksOfSegments [i + 2, j + 2] := by
    rw [singleTwoLinks_def, linksOfSegments_cons_cons, linksOfSegments_singleton]
    simp
  rw [heq]
  exact segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega

private lemma segmentsOfLinks_singleOneLinks (i j : ℕ) :
    segmentsOfLinks (singleOneLinks i j) = List.replicate i 2 ++ [3] ++ List.replicate j 2 := by
  have heq : singleOneLinks i j =
      linksOfSegments (List.replicate i 2 ++ [3] ++ List.replicate j 2) := by
    rw [singleOneLinks_def, linksOfSegments_twoSegs]
    rfl
  rw [heq]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
    or_false] at hl
  rcases hl with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

private lemma segmentsOfLinks_twoEndTwoLinks {n : ℕ} (hn : 4 ≤ n) :
    segmentsOfLinks (twoEndTwoLinks n) = [2, n - 2, 2] := by
  have heq : twoEndTwoLinks n = linksOfSegments [2, n - 2, 2] := by
    rw [twoEndTwoLinks_def, linksOfSegments_cons_cons, linksOfSegments_cons_cons,
      linksOfSegments_singleton]
    simp [show n - 2 - 2 = n - 4 by omega]
  rw [heq]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> omega

private lemma segmentsOfLinks_twoEndOneLinks {n : ℕ} (hn : 5 ≤ n) :
    segmentsOfLinks (twoEndOneLinks n) = [3] ++ List.replicate (n - 5) 2 ++ [3] := by
  have heq : twoEndOneLinks n = linksOfSegments (3 :: List.replicate (n - 5) 2 ++ [3]) := by
    rw [twoEndOneLinks_def, linksOfSegments_cons_replicate_two_append]
    simp [show n - 5 + 1 = n - 4 by omega]
  rw [heq]
  refine segmentsOfLinks_linksOfSegments (by simp) fun l hl ↦ ?_
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil,
    or_false] at hl
  rcases hl with (rfl | ⟨_, rfl⟩) | rfl <;> omega

private abbrev twoSegs (i d j : ℕ) : List ℕ :=
  List.replicate i 2 ++ [d] ++ List.replicate j 2

private lemma twoSegs_length (i d j : ℕ) : (twoSegs i d j).length = i + j + 1 := by
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma list_getD_replicate_lt {α : Type*} (n : ℕ) (a d : α) {i : ℕ} (hi : i < n) :
    (List.replicate n a).getD i d = a := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma list_getLastD_append_singleton {α : Type*} (xs : List α) (a d : α) :
    (xs ++ [a]).getLastD d = a := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih d

private lemma twoSegs_getD (i d j idx : ℕ) :
    (twoSegs i d j).getD idx 0 =
      if idx = i then d else if idx < i + j + 1 then 2 else 0 := by
  by_cases hlt : idx < i
  · rw [list_getD_append_left (List.replicate i 2 ++ [d]) _ 0 (by simp; omega),
      list_getD_append_left (List.replicate i 2) [d] 0 (by simp; omega),
      list_getD_replicate_lt i 2 0 hlt]
    have hne : idx ≠ i := by omega
    have htot : idx < i + j + 1 := by omega
    simp [hne, htot]
  · by_cases heq : idx = i
    · subst heq
      rw [list_getD_append_left (List.replicate idx 2 ++ [d]) _ 0 (by simp),
        list_getD_append_right (List.replicate idx 2) [d] 0 (by simp)]
      simp
    · rw [list_getD_append_right (List.replicate i 2 ++ [d]) _ 0 (by simp; omega)]
      simp only [List.length_append, List.length_replicate, List.length_singleton]
      by_cases htot : idx < i + j + 1
      · have hj : idx - (i + 1) < j := by omega
        rw [list_getD_replicate_lt j 2 0 hj]
        simp [heq, htot]
      · have hj : j ≤ idx - (i + 1) := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate,
          show ¬(idx - (i + 1) < j) by omega, ↓reduceIte, Option.getD_none]
        simp [heq, htot]

private lemma twoSegs_headD (i d j : ℕ) :
    (twoSegs i d j).headD 0 = if i = 0 then d else 2 := by
  cases i with
  | zero => simp [twoSegs]
  | succ i => simp [twoSegs, List.replicate_succ]

private lemma twoSegs_getLastD (i d j : ℕ) :
    (twoSegs i d j).getLastD 0 = if j = 0 then d else 2 := by
  cases j with
  | zero => simp [twoSegs]
  | succ j =>
    dsimp only [twoSegs]
    rw [replicate_append_singleton, ← List.append_assoc]
    exact list_getLastD_append_singleton _ 2 0

private lemma twoSegs_gamma1 (i d j : ℕ) (hd : 3 ≤ d) :
    gamma1 (twoSegs i d j) = i + j := by
  simp only [gamma1_def, List.count_append, List.count_replicate, List.count_cons,
    List.count_nil, beq_self_eq_true, ↓reduceIte, beq_iff_eq, show d ≠ 2 by omega]
  omega

private lemma twoSegs_gamma4 (i d j : ℕ) :
    gamma4 (twoSegs i d j) = if d = 4 then 1 else 0 := by
  simp only [gamma4_def, List.count_append, List.count_replicate, List.count_cons,
    List.count_nil, beq_iff_eq]
  have h1 : (2 : ℕ) ≠ 4 := by decide
  simp [h1]

private lemma twoSegs_gamma2 (i d j : ℕ) (hd : 3 ≤ d) :
    gamma2 (twoSegs i d j) = (i - 2) + (j - 2) := by
  rw [gamma2_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  have hfilt :
      ((Finset.Ico 1 (i + j - 1)).filter fun idx ↦
        (twoSegs i d j).getD idx 0 = 2 ∧ (twoSegs i d j).getD (idx + 1) 0 = 2) =
        Finset.Ico 1 (i - 1) ∪ Finset.Ico (i + 1) (i + j - 1) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    rw [twoSegs_getD, twoSegs_getD]
    split_ifs <;> omega
  have hdisj : Disjoint (Finset.Ico 1 (i - 1)) (Finset.Ico (i + 1) (i + j - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
  omega

private lemma twoSegs_gamma3_three (i j : ℕ) :
    gamma3 (twoSegs i 3 j) = i + j - 2 := by
  rw [gamma3_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  have hfilt :
      ((Finset.Ico 1 (i + j - 1)).filter fun idx ↦
        (twoSegs i 3 j).getD (idx + 1) 0 = 3 ∨
          ((twoSegs i 3 j).getD idx 0 = 2 ∧ (twoSegs i 3 j).getD (idx + 1) 0 = 2) ∨
          ((twoSegs i 3 j).getD idx 0 ≠ 2 ∧ (twoSegs i 3 j).getD (idx + 1) 0 ≠ 2) ∨
          (twoSegs i 3 j).getD idx 0 = 3) =
        Finset.Ico 1 (i + j - 1) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
    intro hidx
    rw [twoSegs_getD, twoSegs_getD]
    split_ifs <;> omega
  rw [hfilt, Nat.card_Ico]
  omega

private lemma twoSegs_gamma3_four_le (i d j : ℕ) (hd : 4 ≤ d) :
    gamma3 (twoSegs i d j) = (i - 2) + (j - 2) := by
  rw [gamma3_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  have hfilt :
      ((Finset.Ico 1 (i + j - 1)).filter fun idx ↦
        (twoSegs i d j).getD (idx + 1) 0 = 3 ∨
          ((twoSegs i d j).getD idx 0 = 2 ∧ (twoSegs i d j).getD (idx + 1) 0 = 2) ∨
          ((twoSegs i d j).getD idx 0 ≠ 2 ∧ (twoSegs i d j).getD (idx + 1) 0 ≠ 2) ∨
          (twoSegs i d j).getD idx 0 = 3) =
        Finset.Ico 1 (i - 1) ∪ Finset.Ico (i + 1) (i + j - 1) := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union]
    rw [twoSegs_getD, twoSegs_getD]
    split_ifs <;> omega
  have hdisj : Disjoint (Finset.Ico 1 (i - 1)) (Finset.Ico (i + 1) (i + j - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  rw [hfilt, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Nat.card_Ico]
  omega

private lemma twoSegs_interiorLenTwoCount (i d j : ℕ) (hd : 3 ≤ d) (hij : 3 ≤ i + j) :
    interiorLenTwoCount (twoSegs i d j) =
      if 2 ≤ i ∧ 2 ≤ j then i + j - 4 else i + j - 3 := by
  rw [interiorLenTwoCount_def, twoSegs_length]
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  rw [hsub]
  by_cases hmid : 2 ≤ i ∧ 2 ≤ j
  · have hfilt :
        ((Finset.Ico 2 (i + j - 1)).filter fun idx ↦ (twoSegs i d j).getD idx 0 = 2) =
          Finset.Ico 2 (i + j - 1) \ {i} := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_singleton]
      rw [twoSegs_getD]
      split_ifs <;> omega
    have hi_mem : i ∈ Finset.Ico 2 (i + j - 1) := by
      simp only [Finset.mem_Ico]
      omega
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi_mem),
      Nat.card_Ico, Finset.card_singleton]
    simp only [hmid, and_self, ↓reduceIte]
    omega
  · have hfilt :
        ((Finset.Ico 2 (i + j - 1)).filter fun idx ↦ (twoSegs i d j).getD idx 0 = 2) =
          Finset.Ico 2 (i + j - 1) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro hidx
      rw [twoSegs_getD]
      split_ifs <;> omega
    rw [hfilt, Nat.card_Ico]
    simp only [hmid, ↓reduceIte]
    omega

private lemma twoSegs_gamma5 (i d j : ℕ) (hd : 3 ≤ d) (hij : 3 ≤ i + j) :
    gamma5 (twoSegs i d j) =
      (i : ℤ) + (j : ℤ) - 2 - (if i = 1 then 1 else 0) - (if j = 1 then 1 else 0)
        - 2 * (if 2 ≤ i ∧ 2 ≤ j then 1 else 0) := by
  rw [gamma5_eq_interiorLenTwoCount, twoSegs_length, twoSegs_interiorLenTwoCount i d j hd hij,
    twoSegs_getD, twoSegs_getD]
  have hl2 : (if (if (1 : ℕ) = i then d else if 1 < i + j + 1 then 2 else 0) = 2 then
      (1 : ℤ) else 0) = if i = 1 then 0 else 1 := by
    split_ifs <;> omega
  have hsub : i + j + 1 - 2 = i + j - 1 := by omega
  have hlm1 : (if (if i + j - 1 = i then d else if i + j - 1 < i + j + 1 then 2 else 0) = 2 then
      (1 : ℤ) else 0) = if j = 1 then 0 else 1 := by
    split_ifs <;> omega
  rw [hsub]
  change 2 * ((if 2 ≤ i ∧ 2 ≤ j then i + j - 4 else i + j - 3 : ℕ) : ℤ) - ↑(i + j + 1) +
    (if (if (1 : ℕ) = i then d else if 1 < i + j + 1 then 2 else 0) = 2 then (1 : ℤ) else 0) +
    (if (if i + j - 1 = i then d else if i + j - 1 < i + j + 1 then 2 else 0) = 2 then (1 : ℤ)
      else 0) + 3 = _
  rw [hl2, hlm1]
  by_cases hmid : 2 ≤ i ∧ 2 ≤ j
  · simp only [hmid, and_self, ↓reduceIte]
    split_ifs <;> omega
  · simp only [hmid, ↓reduceIte]
    split_ifs <;> omega

/-! ### Closed-Form Evaluations for Single- and Two-Defect Chains -/

private lemma zc1Chain_singleTwoLinks {i j : ℕ} (h : 1 ≤ i + j) :
    zc1Chain (singleTwoLinks i j) =
      2 * (16 * (i + j + 3) + 20 + (if 2 ≤ i then 1 else 0) + (if 2 ≤ j then 1 else 0)
        - 2 * ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0)) - 34) := by
  have hlen : 2 ≤ (singleTwoLinks i j).length := by rw [length_singleTwoLinks]; omega
  have hcf := zc1Chain_closed_form (singleTwoLinks i j) hlen
  dsimp only at hcf
  rw [length_singleTwoLinks, segmentsOfLinks_singleTwoLinks] at hcf
  have hg1 : gamma1 [i + 2, j + 2] = (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  have hg2 : gamma2 [i + 2, j + 2] = 0 := by simp [gamma2_def]
  rw [hg1, hg2] at hcf
  simp only [List.length_cons, List.length_nil, List.headD_cons, List.getLastD_cons,
    List.getLastD_nil] at hcf
  have h4i : (4 ≤ i + 2) ↔ (2 ≤ i) := by omega
  have h4j : (4 ≤ j + 2) ↔ (2 ≤ j) := by omega
  simp only [h4i, h4j] at hcf
  rw [show i + j + 1 + 2 = i + j + 3 by omega] at hcf
  exact hcf

private lemma zc1Chain_twoEndTwoLinks {n : ℕ} (hn : 5 ≤ n) :
    zc1Chain (twoEndTwoLinks n) = 32 * n - 16 := by
  have hlen : 2 ≤ (twoEndTwoLinks n).length := by rw [length_twoEndTwoLinks (by omega)]; omega
  have hcf := zc1Chain_closed_form (twoEndTwoLinks n) hlen
  dsimp only at hcf
  rw [length_twoEndTwoLinks (by omega), segmentsOfLinks_twoEndTwoLinks (by omega)] at hcf
  have hn2 : n - 2 + 2 = n := by omega
  have hg1 : gamma1 [2, n - 2, 2] = 2 := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      beq_iff_eq, show n - 2 ≠ 2 by omega]
  have hg2 : gamma2 [2, n - 2, 2] = 0 := by
    simp only [gamma2_def, List.length_cons, List.length_nil, List.getD_cons_succ,
      Finset.Ico_eq_empty (by decide : ¬(1 < 3 - 2)),
      Finset.filter_empty, Finset.card_empty]
  rw [hn2, hg1, hg2] at hcf
  simp only [List.length_cons, List.length_nil, List.headD_cons, List.getLastD_cons,
    List.getLastD_nil, show ¬(4 ≤ (2 : ℕ)) by decide, ↓reduceIte] at hcf
  omega

private lemma zc1Chain_singleOneLinks {i j : ℕ} (h : 1 ≤ i + j) :
    zc1Chain (singleOneLinks i j) =
      2 * (16 * (i + j + 3) + 10 * (i + j + 1) + ((i - 2) + (j - 2))
        - 2 * (i + j) - 34) := by
  have hlen : 2 ≤ (singleOneLinks i j).length := by rw [length_singleOneLinks]; omega
  have hcf := zc1Chain_closed_form (singleOneLinks i j) hlen
  dsimp only at hcf
  rw [length_singleOneLinks, segmentsOfLinks_singleOneLinks] at hcf
  change zc1Chain (singleOneLinks i j) =
      2 * (16 * (i + j + 1 + 2) + 10 * (twoSegs i 3 j).length + gamma2 (twoSegs i 3 j) +
        (if 4 ≤ (twoSegs i 3 j).headD 0 then 1 else 0) +
        (if 4 ≤ (twoSegs i 3 j).getLastD 0 then 1 else 0) -
        2 * gamma1 (twoSegs i 3 j) - 34) at hcf
  rw [twoSegs_length, twoSegs_gamma1 i 3 j (by omega), twoSegs_gamma2 i 3 j (by omega),
    twoSegs_headD, twoSegs_getLastD] at hcf
  have h4h : ¬(4 ≤ if i = 0 then (3 : ℕ) else 2) := by split_ifs <;> decide
  have h4l : ¬(4 ≤ if j = 0 then (3 : ℕ) else 2) := by split_ifs <;> decide
  simp only [h4h, h4l, ↓reduceIte, Nat.add_zero] at hcf
  simpa [Nat.add_assoc] using hcf

private lemma zc1Chain_twoEndOneLinks {n : ℕ} (hn : 6 ≤ n) :
    zc1Chain (twoEndOneLinks n) = 50 * n - 120 := by
  have hlen : 2 ≤ (twoEndOneLinks n).length := by rw [length_twoEndOneLinks (by omega)]; omega
  have hcf := zc1Chain_closed_form (twoEndOneLinks n) hlen
  dsimp only at hcf
  rw [length_twoEndOneLinks (by omega), segmentsOfLinks_twoEndOneLinks (by omega)] at hcf
  set s := [3] ++ List.replicate (n - 5) 2 ++ [3]
  have hm : s.length = n - 3 := by simp [s]; omega
  have hget : ∀ idx, idx < n - 3 →
      s.getD idx 0 = if idx = 0 then 3 else if idx = n - 4 then 3 else 2 := by
    intro idx hidx
    by_cases h0 : idx = 0
    · subst h0; simp [s]
    · by_cases hlast : idx = n - 4
      · subst hlast
        have hlen1 : ([3] ++ List.replicate (n - 5) 2).length = n - 4 := by simp; omega
        rw [show s = ([3] ++ List.replicate (n - 5) 2) ++ [3] by rfl,
          list_getD_append_right _ [3] 0 (by omega), hlen1, Nat.sub_self]
        simp [h0]
      · simp only [h0, hlast, ↓reduceIte]
        have hlt : idx < ([3] ++ List.replicate (n - 5) 2).length := by simp; omega
        rw [show s = ([3] ++ List.replicate (n - 5) 2) ++ [3] by rfl,
          list_getD_append_left _ [3] 0 hlt,
          show [3] ++ List.replicate (n - 5) 2 = 3 :: List.replicate (n - 5) 2 by rfl,
          show idx = (idx - 1) + 1 by omega, List.getD_cons_succ,
          list_getD_replicate_lt (n - 5) 2 0 (by omega)]
  have hg1 : gamma1 s = n - 5 := by
    simp only [gamma1_def, s, List.count_append, List.count_cons, List.count_nil,
      List.count_replicate, beq_iff_eq]
    have h32 : (3 : ℕ) ≠ 2 := by decide
    simp [h32]
  have hg2 : gamma2 s = n - 6 := by
    rw [gamma2_def, hm]
    have hsub : n - 3 - 2 = n - 5 := by omega
    rw [hsub]
    have hfilt : ((Finset.Ico 1 (n - 5)).filter fun idx ↦
        s.getD idx 0 = 2 ∧ s.getD (idx + 1) 0 = 2) = Finset.Ico 1 (n - 5) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro hidx
      rw [hget idx (by omega), hget (idx + 1) (by omega)]
      simp only [show idx ≠ 0 by omega, show idx ≠ n - 4 by omega,
        show idx + 1 ≠ 0 by omega, show idx + 1 ≠ n - 4 by omega, ↓reduceIte]
      exact ⟨trivial, trivial⟩
    rw [hfilt, Nat.card_Ico]
    omega
  have hl1 : s.headD 0 = 3 := rfl
  have hlm : s.getLastD 0 = 3 := by
    rw [show s = ([3] ++ List.replicate (n - 5) 2) ++ [3] by rfl]
    exact list_getLastD_append_singleton _ 3 0
  rw [hm, hg1, hg2, hl1, hlm] at hcf
  simp only [show ¬(4 ≤ (3 : ℕ)) by decide, ↓reduceIte, Nat.add_zero] at hcf
  omega

private lemma zc2Chain_singleTwoLinks_int {i j : ℕ} (h : 2 ≤ i + j) :
    (zc2Chain (singleTwoLinks i j) : ℤ) =
      48 * ((i + j + 3 : ℕ) : ℤ) - 44
        - 15 * ((if i = 0 then (1 : ℤ) else 0) + (if j = 0 then 1 else 0))
        - 4 * ((if i = 1 then (1 : ℤ) else 0) + (if j = 1 then 1 else 0))
        - ((if i = 2 then (1 : ℤ) else 0) + (if j = 2 then 1 else 0))
        + (if i = 0 ∧ 2 ≤ j then (1 : ℤ) else 0)
        + (if j = 0 ∧ 2 ≤ i then 1 else 0) := by
  have hlen_eq : (singleTwoLinks i j).length = i + j + 1 := length_singleTwoLinks i j
  have hsegs_eq : segmentsOfLinks (singleTwoLinks i j) = [i + 2, j + 2] :=
    segmentsOfLinks_singleTwoLinks i j
  have hlen : 3 ≤ (singleTwoLinks i j).length := by omega
  have hcf := zc2Chain_closed_form_int (singleTwoLinks i j) hlen
  clear hlen
  rw [zc2FormulaInt_def] at hcf
  dsimp only at hcf
  rw [hlen_eq, hsegs_eq] at hcf
  have hg1 : gamma1 [i + 2, j + 2] = (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  have hg3 : gamma3 [i + 2, j + 2] = 0 := by simp [gamma3_def]
  have hg4 : gamma4 [i + 2, j + 2] = (if i = 2 then 1 else 0) + (if j = 2 then 1 else 0) := by
    simp only [gamma4_def, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  rw [hg1, hg3, hg4] at hcf
  have hlen2 : ([i + 2, j + 2] : List ℕ).length = 2 := rfl
  have hl1 : ([i + 2, j + 2] : List ℕ).headD 0 = i + 2 := rfl
  have hlm : ([i + 2, j + 2] : List ℕ).getLastD 0 = j + 2 := rfl
  have hl2 : ([i + 2, j + 2] : List ℕ).getD 1 0 = j + 2 := rfl
  have hlm1 : ([i + 2, j + 2] : List ℕ).getD (2 - 2) 0 = i + 2 := rfl
  rw [hlen2, hl1, hlm, hl2, hlm1] at hcf
  simp only [show ¬(4 ≤ (2 : ℕ)) by decide, show ¬(3 ≤ (2 : ℕ)) by decide,
    show (2 : ℕ) ≤ 2 by decide, false_and, true_and, ↓reduceIte] at hcf
  rw [hcf]
  clear hcf hlen_eq hsegs_eq hg1 hg3 hg4 hlen2 hl1 hlm hl2 hlm1
  have hi_part : -6 * (if i + 2 = 2 then (1 : ℤ) else 0) - 4 * (if i + 2 = 3 then 1 else 0) -
      2 * (if i + 2 = 4 then 1 else 0) + (if i = 2 then 1 else 0) =
      -6 * (if i = 0 then 1 else 0) - 4 * (if i = 1 then 1 else 0) -
        (if i = 2 then 1 else 0) := by
    split_ifs <;> omega
  have hj_part : -6 * (if j + 2 = 2 then (1 : ℤ) else 0) - 4 * (if j + 2 = 3 then 1 else 0) -
      2 * (if j + 2 = 4 then 1 else 0) + (if j = 2 then 1 else 0) =
      -6 * (if j = 0 then 1 else 0) - 4 * (if j = 1 then 1 else 0) -
        (if j = 2 then 1 else 0) := by
    split_ifs <;> omega
  have hc1 : (if i + 2 = 2 ∧ 4 ≤ j + 2 then (1 : ℤ) else 0) =
      if i = 0 ∧ 2 ≤ j then 1 else 0 := by
    split_ifs <;> omega
  have hc2 : (if j + 2 = 2 ∧ 4 ≤ i + 2 then (1 : ℤ) else 0) =
      if j = 0 ∧ 2 ≤ i then 1 else 0 := by
    split_ifs <;> omega
  simp only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    Nat.cast_ofNat]
  linarith [hi_part, hj_part, hc1, hc2]

private lemma zc2Chain_twoEndTwoLinks_int {n : ℕ} (hn : 5 ≤ n) :
    (zc2Chain (twoEndTwoLinks n) : ℤ) =
      48 * (n : ℤ) - 38 - (if n = 5 then 2 else 0) + (if n = 6 then 1 else 0) := by
  have hlen_eq : (twoEndTwoLinks n).length = n - 2 := length_twoEndTwoLinks (by omega)
  have hsegs_eq : segmentsOfLinks (twoEndTwoLinks n) = [2, n - 2, 2] :=
    segmentsOfLinks_twoEndTwoLinks (by omega)
  have hlen : 3 ≤ (twoEndTwoLinks n).length := by omega
  have hcf := zc2Chain_closed_form_int (twoEndTwoLinks n) hlen
  clear hlen
  rw [zc2FormulaInt_def] at hcf
  dsimp only at hcf
  have hn2 : n - 2 + 2 = n := Nat.sub_add_cancel (by omega)
  rw [hlen_eq, hsegs_eq, hn2] at hcf
  have hg1 : gamma1 [2, n - 2, 2] = 2 := by
    simp only [gamma1_def, List.count_cons, List.count_nil, beq_self_eq_true, ↓reduceIte,
      beq_iff_eq, show n - 2 ≠ 2 by omega]
  have hg3 : gamma3 [2, n - 2, 2] = 0 := by simp [gamma3_def]
  have hg4 : gamma4 [2, n - 2, 2] = if n = 6 then 1 else 0 := by
    simp only [gamma4_def, List.count_cons, List.count_nil, beq_iff_eq]
    split_ifs <;> omega
  rw [hg1, hg3, hg4] at hcf
  rw [hcf]
  clear hcf hlen_eq hsegs_eq hn2 hg1 hg3 hg4
  by_cases hn5 : n = 5
  · subst hn5; decide
  · by_cases hn6 : n = 6
    · subst hn6; decide
    · have h4 : 4 ≤ n - 2 := by omega
      norm_num [hn5, hn6, h4, show n - 2 ≠ 2 by omega, show n - 2 ≠ 3 by omega,
        show n - 2 ≠ 4 by omega]
      ring

private lemma zc2Chain_singleOneLinks_int {i j : ℕ} (h : 3 ≤ i + j) :
    (zc2Chain (singleOneLinks i j) : ℤ) =
      75 * ((i + j + 3 : ℕ) : ℤ) - 163
        - (4 + (if 1 ≤ i then (2 : ℤ) else 0) + (if i = 1 then 1 else 0) +
            (if 3 ≤ i then 1 else 0))
        - (4 + (if 1 ≤ j then (2 : ℤ) else 0) + (if j = 1 then 1 else 0) +
            (if 3 ≤ j then 1 else 0))
        - (if 2 ≤ i ∧ 2 ≤ j then (2 : ℤ) else 0) := by
  have hlen_eq : (singleOneLinks i j).length = i + j + 1 := length_singleOneLinks i j
  have hsegs_eq : segmentsOfLinks (singleOneLinks i j) = twoSegs i 3 j :=
    segmentsOfLinks_singleOneLinks i j
  have hlen : 3 ≤ (singleOneLinks i j).length := by omega
  have hcf := zc2Chain_closed_form_int (singleOneLinks i j) hlen
  clear hlen
  rw [zc2FormulaInt_def] at hcf
  dsimp only at hcf
  rw [hlen_eq, hsegs_eq] at hcf
  change (zc2Chain (singleOneLinks i j) : ℤ) =
    48 * ((i + j + 1 + 2 : ℕ) : ℤ) + 34 * ((twoSegs i 3 j).length : ℤ) -
      9 * (gamma1 (twoSegs i 3 j) : ℤ) -
      6 * ((if (twoSegs i 3 j).headD 0 = 2 then (1 : ℤ) else 0) +
        (if (twoSegs i 3 j).getLastD 0 = 2 then 1 else 0)) -
      4 * ((if (twoSegs i 3 j).headD 0 = 3 then (1 : ℤ) else 0) +
        (if (twoSegs i 3 j).getLastD 0 = 3 then 1 else 0)) -
      2 * ((if (twoSegs i 3 j).headD 0 = 4 then (1 : ℤ) else 0) +
        (if (twoSegs i 3 j).getLastD 0 = 4 then 1 else 0)) -
      ((if 3 ≤ (twoSegs i 3 j).length ∧ (twoSegs i 3 j).headD 0 = 2 ∧
          (twoSegs i 3 j).getD 1 0 = 2 ∧ (twoSegs i 3 j).getD 2 0 = 2 then (1 : ℤ) else 0) +
        (if 3 ≤ (twoSegs i 3 j).length ∧
            (twoSegs i 3 j).getD ((twoSegs i 3 j).length - 3) 0 = 2 ∧
            (twoSegs i 3 j).getD ((twoSegs i 3 j).length - 2) 0 = 2 ∧
            (twoSegs i 3 j).getLastD 0 = 2 then 1 else 0)) +
      (if 2 ≤ (twoSegs i 3 j).length ∧ (twoSegs i 3 j).headD 0 = 2 ∧
          4 ≤ (twoSegs i 3 j).getD 1 0 then (1 : ℤ) else 0) +
      (if 2 ≤ (twoSegs i 3 j).length ∧ (twoSegs i 3 j).getLastD 0 = 2 ∧
          4 ≤ (twoSegs i 3 j).getD ((twoSegs i 3 j).length - 2) 0 then 1 else 0) +
      (gamma3 (twoSegs i 3 j) : ℤ) + (gamma4 (twoSegs i 3 j) : ℤ) +
      (if 4 ≤ (twoSegs i 3 j).length then gamma5 (twoSegs i 3 j) else 0) - 112 at hcf
  rw [twoSegs_length, twoSegs_gamma1 i 3 j (by omega), twoSegs_gamma3_three, twoSegs_gamma4,
    twoSegs_gamma5 i 3 j (by omega) h, twoSegs_headD, twoSegs_getLastD,
    twoSegs_getD, twoSegs_getD, twoSegs_getD, twoSegs_getD] at hcf
  have hm4 : 4 ≤ i + j + 1 := by omega
  have hm3 : 3 ≤ i + j + 1 := by omega
  have hm2 : 2 ≤ i + j + 1 := by omega
  have h1 : (if i = 0 then (3 : ℕ) else 2) ≠ 4 := by split_ifs <;> decide
  have h2 : (if j = 0 then (3 : ℕ) else 2) ≠ 4 := by split_ifs <;> decide
  have hlt4_1 : ¬(4 ≤ if (1 : ℕ) = i then 3 else if 1 < i + j + 1 then 2 else 0) := by
    split_ifs <;> decide
  have hlt4_m1 :
      ¬(4 ≤ if i + j + 1 - 2 = i then 3 else if i + j + 1 - 2 < i + j + 1 then 2 else 0) := by
    split_ifs <;> decide
  have h3a : ((if i = 0 then (3 : ℕ) else 2) = 2 ∧
      (if (1 : ℕ) = i then 3 else if 1 < i + j + 1 then 2 else 0) = 2 ∧
      (if (2 : ℕ) = i then 3 else if 2 < i + j + 1 then 2 else 0) = 2) ↔ 3 ≤ i := by
    split_ifs <;> omega
  have h3b : ((if i + j + 1 - 3 = i then 3 else if i + j + 1 - 3 < i + j + 1 then 2 else 0) = 2 ∧
      (if i + j + 1 - 2 = i then 3 else if i + j + 1 - 2 < i + j + 1 then 2 else 0) = 2 ∧
      (if j = 0 then (3 : ℕ) else 2) = 2) ↔ 3 ≤ j := by
    split_ifs <;> omega
  simp only [hm4, hm3, hm2, h1, h2, hlt4_1, hlt4_m1, true_and, and_false, ↓reduceIte, h3a, h3b,
    show (if (3 : ℕ) = 4 then (1 : ℕ) else 0) = 0 by decide] at hcf
  rw [hcf]
  clear hcf hlen_eq hsegs_eq hm4 hm3 hm2 h1 h2 hlt4_1 hlt4_m1 h3a h3b
  have hi_part :
      -6 * (if (if i = 0 then (3 : ℕ) else 2) = 2 then (1 : ℤ) else 0)
        - 4 * (if (if i = 0 then (3 : ℕ) else 2) = 3 then 1 else 0)
        - (if 3 ≤ i then 1 else 0) - (if i = 1 then 1 else 0) =
      -(4 + (if 1 ≤ i then (2 : ℤ) else 0) + (if i = 1 then 1 else 0) +
          (if 3 ≤ i then 1 else 0)) := by
    split_ifs <;> omega
  have hj_part :
      -6 * (if (if j = 0 then (3 : ℕ) else 2) = 2 then (1 : ℤ) else 0)
        - 4 * (if (if j = 0 then (3 : ℕ) else 2) = 3 then 1 else 0)
        - (if 3 ≤ j then 1 else 0) - (if j = 1 then 1 else 0) =
      -(4 + (if 1 ≤ j then (2 : ℤ) else 0) + (if j = 1 then 1 else 0) +
          (if 3 ≤ j then 1 else 0)) := by
    split_ifs <;> omega
  have h2_mid : 2 * (if 2 ≤ i ∧ 2 ≤ j then (1 : ℤ) else 0) =
      if 2 ≤ i ∧ 2 ≤ j then 2 else 0 := by
    split_ifs <;> rfl
  have hsub2 : ((i + j - 2 : ℕ) : ℤ) = (i : ℤ) + (j : ℤ) - 2 := by omega
  rw [hsub2]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
  linarith [hi_part, hj_part, h2_mid]

private lemma zc2Chain_twoEndOneLinks_int {n : ℕ} (hn : 6 ≤ n) :
    (zc2Chain (twoEndOneLinks n) : ℤ) = 75 * (n : ℤ) - 189 := by
  have hlen_eq : (twoEndOneLinks n).length = n - 2 := length_twoEndOneLinks (by omega)
  have hsegs_eq : segmentsOfLinks (twoEndOneLinks n) = [3] ++ List.replicate (n - 5) 2 ++ [3] :=
    segmentsOfLinks_twoEndOneLinks (by omega)
  have hlen : 3 ≤ (twoEndOneLinks n).length := by omega
  have hsub2 : n - 2 + 2 = n := by omega
  have hm3 : 3 ≤ n - 3 := by omega
  have hm2 : 2 ≤ n - 3 := by omega
  have h5n : 5 ≤ n := by omega
  have h3n : 3 ≤ n := by omega
  have hm4_of_ne6 : n ≠ 6 → 4 ≤ n - 3 := fun hne ↦ by omega
  obtain ⟨s, hs⟩ : ∃ s, s = [3] ++ List.replicate (n - 5) 2 ++ [3] := ⟨_, rfl⟩
  have hm : s.length = n - 3 := by rw [hs]; simp; omega
  have hget : ∀ idx, idx < n - 3 →
      s.getD idx 0 = if idx = 0 then 3 else if idx = n - 4 then 3 else 2 := by
    intro idx hidx
    by_cases h0 : idx = 0
    · subst h0; rw [hs]; simp
    · by_cases hlast : idx = n - 4
      · subst hlast
        have hlen1 : ([3] ++ List.replicate (n - 5) 2).length = n - 4 := by simp; omega
        rw [hs, list_getD_append_right _ [3] 0 (by omega), hlen1, Nat.sub_self]
        simp [h0]
      · simp only [h0, hlast, ↓reduceIte]
        have hlt : idx < ([3] ++ List.replicate (n - 5) 2).length := by simp; omega
        rw [hs, list_getD_append_left _ [3] 0 hlt,
          show [3] ++ List.replicate (n - 5) 2 = 3 :: List.replicate (n - 5) 2 by rfl,
          show idx = (idx - 1) + 1 by omega, List.getD_cons_succ,
          list_getD_replicate_lt (n - 5) 2 0 (by omega)]
  have hg1 : gamma1 s = n - 5 := by
    rw [hs]
    simp only [gamma1_def, List.count_append, List.count_cons, List.count_nil,
      List.count_replicate, beq_iff_eq, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    omega
  have hg4 : gamma4 s = 0 := by
    rw [hs]
    simp only [gamma4_def, List.count_append, List.count_cons, List.count_nil,
      List.count_replicate, beq_iff_eq, show (3 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 4 by decide,
      ↓reduceIte]
  have hg3 : gamma3 s = n - 6 := by
    rw [gamma3_def, hm]
    have hsub : n - 3 - 2 = n - 5 := by omega
    rw [hsub]
    have hfilt :
        ((Finset.Ico 1 (n - 5)).filter fun idx ↦
          s.getD (idx + 1) 0 = 3 ∨
            (s.getD idx 0 = 2 ∧ s.getD (idx + 1) 0 = 2) ∨
            (s.getD idx 0 ≠ 2 ∧ s.getD (idx + 1) 0 ≠ 2) ∨
            s.getD idx 0 = 3) = Finset.Ico 1 (n - 5) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
      intro hidx
      rw [hget idx (by omega), hget (idx + 1) (by omega)]
      simp only [show idx ≠ 0 by omega, show idx ≠ n - 4 by omega,
        show idx + 1 ≠ 0 by omega, show idx + 1 ≠ n - 4 by omega, ↓reduceIte]
      exact Or.inr (Or.inl ⟨trivial, trivial⟩)
    rw [hfilt, Nat.card_Ico]
    omega
  have hg5 : gamma5 s = if n = 6 then 2 else (n : ℤ) - 6 := by
    rw [gamma5_def, hm]
    have hsub_gm : n - 3 - 2 = n - 5 := by omega
    rw [hsub_gm]
    by_cases hn6 : n = 6
    · subst hn6
      have heq1 : s.getD 1 0 = 2 := by rw [hget 1 (by omega)]; simp
      have hfilt : ((Finset.Ico 2 1).filter fun idx ↦ s.getD idx 0 = 2) = ∅ := by simp
      rw [heq1, hfilt, Finset.card_empty]
      norm_num
    · have h1 : s.getD 1 0 = 2 := by rw [hget 1 (by omega)]; simp [show 1 ≠ n - 4 by omega]
      have hm1 : s.getD (n - 5) 0 = 2 := by
        rw [hget (n - 5) (by omega)]; simp [show n - 5 ≠ 0 by omega, show n - 5 ≠ n - 4 by omega]
      have hfilt : ((Finset.Ico 2 (n - 5)).filter fun idx ↦ s.getD idx 0 = 2) =
          Finset.Ico 2 (n - 5) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_Ico, and_iff_left_iff_imp]
        intro hidx
        rw [hget idx (by omega)]
        simp only [show idx ≠ 0 by omega, show idx ≠ n - 4 by omega, ↓reduceIte]
      rw [h1, hm1, hfilt, Nat.card_Ico]
      simp only [hn6, ↓reduceIte]
      omega
  have hl1 : s.headD 0 = 3 := by rw [hs]; rfl
  have hlm : s.getLastD 0 = 3 := by
    rw [hs]
    exact list_getLastD_append_singleton _ 3 0
  have hcf := zc2Chain_closed_form_int (twoEndOneLinks n) hlen
  rw [zc2FormulaInt_def] at hcf
  dsimp only at hcf
  rw [hlen_eq, hsegs_eq, ← hs, hm, hl1, hlm, hg1, hg3, hg4, hg5, hsub2] at hcf
  simp only [hm3, hm2, show (3 : ℕ) ≠ 2 by decide, show (3 : ℕ) ≠ 4 by decide,
    false_and, and_false, ↓reduceIte] at hcf
  by_cases hn6 : n = 6
  · subst hn6
    norm_num at hcf ⊢
    exact hcf
  · have hm4 : 4 ≤ n - 3 := hm4_of_ne6 hn6
    simp only [hn6, hm4, ↓reduceIte] at hcf
    rw [hcf]
    zify [h5n, hn, h3n]
    ring

/-! ### Proposition 3 (`\label{p1d}`, `L864–903`): Single-Defect Chains for $ZC_1$ -/

/-- Exact plateau formula $ZC_1(PC(1^i, 2, 1^{n-3-i})) = 32n - 24$ for $2 \le i \le n - 5$. -/
theorem zc1Chain_singleTwoLinks_eq {n i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ n - 5) :
    zc1Chain (singleTwoLinks i (n - 3 - i)) = 32 * n - 24 := by
  have hj2 : 2 ≤ n - 3 - i := by omega
  have hsum : 1 ≤ i + (n - 3 - i) := by omega
  have hne0 : i ≠ 0 := by omega
  have hnej0 : n - 3 - i ≠ 0 := by omega
  rw [zc1Chain_singleTwoLinks hsum]
  simp only [hi1, hj2, hne0, hnej0, ↓reduceIte]
  omega

/-- Exact plateau formula $ZC_1(PC(2^i, 1, 2^{n-3-i})) = 50n - 110$ for $2 \le i \le n - 5$. -/
theorem zc1Chain_singleOneLinks_eq {n i : ℕ} (hi1 : 2 ≤ i) (hi2 : i ≤ n - 5) :
    zc1Chain (singleOneLinks i (n - 3 - i)) = 50 * n - 110 := by
  have hj2 : 2 ≤ n - 3 - i := by omega
  have hsum : 1 ≤ i + (n - 3 - i) := by omega
  rw [zc1Chain_singleOneLinks hsum]
  omega

/-- **Proposition 3** (`\label{p1d}`, ascending chain, repaired threshold $n \ge 7$):
$$ZC_1(Li_n) < ZC_1(PC(1,\dots,1,2)) < ZC_1(PC(1,\dots,1,2,1))
  < ZC_1(PC(1,\dots,1,2,1,1)) = ZC_1(PC(1^i, 2, 1^{n-3-i}))$$
for $\lfloor (n-2)/2 \rfloor \le i \le n - 6$. -/
theorem prop3_zc1_ascending {n : ℕ} (hn : 7 ≤ n) :
    zc1Chain (linearLinks n) < zc1Chain (singleTwoLinks (n - 3) 0) ∧
      zc1Chain (singleTwoLinks (n - 3) 0) < zc1Chain (singleTwoLinks (n - 4) 1) ∧
      zc1Chain (singleTwoLinks (n - 4) 1) < zc1Chain (singleTwoLinks (n - 5) 2) ∧
      ∀ i, (n - 2) / 2 ≤ i → i ≤ n - 6 →
        zc1Chain (singleTwoLinks (n - 5) 2) = zc1Chain (singleTwoLinks i (n - 3 - i)) := by
  have hlin : zc1Chain (linearLinks n) = 32 * n - 44 := zc1Chain_linearLinks (by omega)
  have h0 : zc1Chain (singleTwoLinks (n - 3) 0) = 32 * n - 30 := by
    rw [zc1Chain_singleTwoLinks (by omega)]
    simp only [show 2 ≤ n - 3 by omega, show ¬(2 ≤ (0 : ℕ)) by decide,
      show n - 3 ≠ 0 by omega, ↓reduceIte]
    omega
  have h1 : zc1Chain (singleTwoLinks (n - 4) 1) = 32 * n - 26 := by
    rw [zc1Chain_singleTwoLinks (by omega)]
    simp only [show 2 ≤ n - 4 by omega, show ¬(2 ≤ (1 : ℕ)) by decide,
      show n - 4 ≠ 0 by omega, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    omega
  have h2 : zc1Chain (singleTwoLinks (n - 5) 2) = 32 * n - 24 := by
    simpa only [show n - 3 - (n - 5) = 2 by omega] using
      zc1Chain_singleTwoLinks_eq (n := n) (i := n - 5) (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, fun i hi1 hi2 ↦ ?_⟩
  rw [h2, zc1Chain_singleTwoLinks_eq (by omega) (by omega)]

/-- **Proposition 3** (`\label{p1d}`, descending chain, repaired threshold $n \ge 7$):
$$ZC_1(Z_n) > ZC_1(PC(2,\dots,2,1)) > ZC_1(PC(2,\dots,2,1,2))
  > ZC_1(PC(2,\dots,2,1,2,2)) = ZC_1(PC(2^i, 1, 2^{n-3-i}))$$
for $\lfloor (n-2)/2 \rfloor \le i \le n - 6$. -/
theorem prop3_zc1_descending {n : ℕ} (hn : 7 ≤ n) :
    zc1Chain (singleOneLinks (n - 3) 0) < zc1Chain (zigzagLinks n) ∧
      zc1Chain (singleOneLinks (n - 4) 1) < zc1Chain (singleOneLinks (n - 3) 0) ∧
      zc1Chain (singleOneLinks (n - 5) 2) < zc1Chain (singleOneLinks (n - 4) 1) ∧
      ∀ i, (n - 2) / 2 ≤ i → i ≤ n - 6 →
        zc1Chain (singleOneLinks (n - 5) 2) = zc1Chain (singleOneLinks i (n - 3 - i)) := by
  have hzig : zc1Chain (zigzagLinks n) = 50 * n - 92 := zc1Chain_zigzagLinks (by omega)
  have h0 : zc1Chain (singleOneLinks (n - 3) 0) = 50 * n - 106 := by
    rw [zc1Chain_singleOneLinks (by omega)]; omega
  have h1 : zc1Chain (singleOneLinks (n - 4) 1) = 50 * n - 108 := by
    rw [zc1Chain_singleOneLinks (by omega)]; omega
  have h2 : zc1Chain (singleOneLinks (n - 5) 2) = 50 * n - 110 := by
    simpa only [show n - 3 - (n - 5) = 2 by omega] using
      zc1Chain_singleOneLinks_eq (n := n) (i := n - 5) (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, fun i hi1 hi2 ↦ ?_⟩
  rw [h2, zc1Chain_singleOneLinks_eq (by omega) (by omega)]

/-- **Proposition 3** (`\label{p1d}`, two-defect comparisons for $n \ge 6$). -/
theorem prop3_zc1_twoEnd {n : ℕ} (hn : 6 ≤ n) :
    zc1Chain (singleTwoLinks (n - 5) 2) < zc1Chain (twoEndTwoLinks n) ∧
      zc1Chain (twoEndOneLinks n) < zc1Chain (singleOneLinks (n - 5) 2) := by
  by_cases hn6 : n = 6
  · subst hn6
    rw [show singleTwoLinks (6 - 5) 2 = [.one, .two, .one, .one] by rfl,
      show singleOneLinks (6 - 5) 2 = [.two, .one, .two, .two] by rfl,
      zc1Chain_six_1211, zc1Chain_six_2122,
      zc1Chain_twoEndTwoLinks (by omega), zc1Chain_twoEndOneLinks (by omega)]
    decide
  · have ht := zc1Chain_singleTwoLinks_eq (n := n) (i := n - 5) (by omega) (by omega)
    have ho := zc1Chain_singleOneLinks_eq (n := n) (i := n - 5) (by omega) (by omega)
    rw [show n - 3 - (n - 5) = 2 by omega] at ht ho
    rw [ht, ho, zc1Chain_twoEndTwoLinks (by omega), zc1Chain_twoEndOneLinks (by omega)]
    omega

/-- Erratum counterexample for Proposition `\label{p1d}` at $n = 5$ (ascending):
$ZC_1(PC(2, 1, 1)) = 130 < 132 = ZC_1(PC(1, 2, 1))$. -/
theorem prop3_counterexample_n5_asc :
    zc1Chain (singleTwoLinks 0 2) < zc1Chain (singleTwoLinks 1 1) := by
  rw [show singleTwoLinks 0 2 = [.two, .one, .one] by rfl,
    show singleTwoLinks 1 1 = [.one, .two, .one] by rfl,
    zc1Chain_five_211, zc1Chain_five_121]
  decide

/-- Erratum counterexample for Proposition `\label{p1d}` at $n = 5$ (descending):
$ZC_1(PC(2, 1, 2)) = 144 = ZC_1(PC(1, 2, 2))$. -/
theorem prop3_counterexample_n5_desc :
    zc1Chain (singleOneLinks 1 1) = zc1Chain (singleOneLinks 0 2) := by
  rw [show singleOneLinks 1 1 = [.two, .one, .two] by rfl,
    show singleOneLinks 0 2 = [.one, .two, .two] by rfl,
    zc1Chain_five_212, zc1Chain_five_122]

/-- Erratum counterexample for Proposition `\label{p1d}` at $n = 6$ (ascending):
$ZC_1(PC(1, 1, 2, 1)) = 166 = ZC_1(PC(1, 2, 1, 1))$. -/
theorem prop3_counterexample_n6_asc :
    zc1Chain (singleTwoLinks 2 1) = zc1Chain (singleTwoLinks 1 2) := by
  rw [show singleTwoLinks 2 1 = [.one, .one, .two, .one] by rfl,
    show singleTwoLinks 1 2 = [.one, .two, .one, .one] by rfl,
    zc1Chain_six_1121, zc1Chain_six_1211]

/-- Erratum counterexample for Proposition `\label{p1d}` at $n = 6$ (descending):
$ZC_1(PC(2, 2, 1, 2)) = 192 = ZC_1(PC(2, 1, 2, 2))$. -/
theorem prop3_counterexample_n6_desc :
    zc1Chain (singleOneLinks 2 1) = zc1Chain (singleOneLinks 1 2) := by
  rw [show singleOneLinks 2 1 = [.two, .two, .one, .two] by rfl,
    show singleOneLinks 1 2 = [.two, .one, .two, .two] by rfl,
    zc1Chain_six_2212, zc1Chain_six_2122]

/-! ### Proposition 4 (`\label{p2d}`, `L907–920`): Single-Defect Chains for $ZC_2$ -/

/-- Exact plateau formula $ZC_2(PC(1^i, 2, 1^{n-3-i})) = 48n - 44$ for $3 \le i \le n - 6$. -/
theorem zc2Chain_singleTwoLinks_eq {n i : ℕ} (hi1 : 3 ≤ i) (hi2 : i ≤ n - 6) :
    (zc2Chain (singleTwoLinks i (n - 3 - i)) : ℤ) = 48 * (n : ℤ) - 44 := by
  have hj3 : 3 ≤ n - 3 - i := by omega
  have hsum : 2 ≤ i + (n - 3 - i) := by omega
  rw [zc2Chain_singleTwoLinks_int hsum]
  simp only [show i ≠ 0 by omega, show n - 3 - i ≠ 0 by omega,
    show i ≠ 1 by omega, show n - 3 - i ≠ 1 by omega,
    show i ≠ 2 by omega, show n - 3 - i ≠ 2 by omega, false_and, ↓reduceIte]
  zify [show 3 ≤ n by omega, show i ≤ n - 3 by omega]
  ring

/-- Exact plateau formula $ZC_2(PC(2^i, 1, 2^{n-3-i})) = 75n - 179$ for $3 \le i \le n - 6$. -/
theorem zc2Chain_singleOneLinks_eq {n i : ℕ} (hi1 : 3 ≤ i) (hi2 : i ≤ n - 6) :
    (zc2Chain (singleOneLinks i (n - 3 - i)) : ℤ) = 75 * (n : ℤ) - 179 := by
  have hj3 : 3 ≤ n - 3 - i := by omega
  have hsum : 3 ≤ i + (n - 3 - i) := by omega
  rw [zc2Chain_singleOneLinks_int hsum]
  simp only [show 1 ≤ i by omega, show 1 ≤ n - 3 - i by omega,
    show i ≠ 1 by omega, show n - 3 - i ≠ 1 by omega,
    hi1, hj3, show 2 ≤ i by omega, show 2 ≤ n - 3 - i by omega, and_self, ↓reduceIte]
  zify [show 3 ≤ n by omega, show i ≤ n - 3 by omega]
  ring

/-- **Proposition 4** (`\label{p2d}`, ascending chain, repaired threshold $n \ge 9$):
$$ZC_2(Li_n) < ZC_2(PC(1,\dots,1,2)) < ZC_2(PC(1,\dots,1,2,1))
  < ZC_2(PC(1,\dots,1,2,1,1)) < ZC_2(PC(1,\dots,1,2,1,1,1))
  = ZC_2(PC(1^i, 2, 1^{n-3-i}))$$
for $\lfloor (n-2)/2 \rfloor \le i \le n - 7$. -/
theorem prop4_zc2_ascending {n : ℕ} (hn : 9 ≤ n) :
    zc2Chain (linearLinks n) < zc2Chain (singleTwoLinks (n - 3) 0) ∧
      zc2Chain (singleTwoLinks (n - 3) 0) < zc2Chain (singleTwoLinks (n - 4) 1) ∧
      zc2Chain (singleTwoLinks (n - 4) 1) < zc2Chain (singleTwoLinks (n - 5) 2) ∧
      zc2Chain (singleTwoLinks (n - 5) 2) < zc2Chain (singleTwoLinks (n - 6) 3) ∧
      ∀ i, (n - 2) / 2 ≤ i → i ≤ n - 7 →
        zc2Chain (singleTwoLinks (n - 6) 3) = zc2Chain (singleTwoLinks i (n - 3 - i)) := by
  have hlin : (zc2Chain (linearLinks n) : ℤ) = 48 * (n : ℤ) - 78 := by
    have := zc2Chain_linearLinks (by omega : 4 ≤ n); omega
  have h0 : (zc2Chain (singleTwoLinks (n - 3) 0) : ℤ) = 48 * (n : ℤ) - 58 := by
    rw [zc2Chain_singleTwoLinks_int (by omega)]
    norm_num [show n - 3 ≠ 0 by omega, show n - 3 ≠ 1 by omega, show n - 3 ≠ 2 by omega,
      show 2 ≤ n - 3 by omega]
    zify [show 3 ≤ n by omega]; ring
  have h1 : (zc2Chain (singleTwoLinks (n - 4) 1) : ℤ) = 48 * (n : ℤ) - 48 := by
    rw [zc2Chain_singleTwoLinks_int (by omega)]
    norm_num [show n - 4 ≠ 0 by omega, show n - 4 ≠ 1 by omega, show n - 4 ≠ 2 by omega]
    zify [show 4 ≤ n by omega]; ring
  have h2 : (zc2Chain (singleTwoLinks (n - 5) 2) : ℤ) = 48 * (n : ℤ) - 45 := by
    rw [zc2Chain_singleTwoLinks_int (by omega)]
    norm_num [show n - 5 ≠ 0 by omega, show n - 5 ≠ 1 by omega, show n - 5 ≠ 2 by omega]
    zify [show 5 ≤ n by omega]; ring
  have h3 : (zc2Chain (singleTwoLinks (n - 6) 3) : ℤ) = 48 * (n : ℤ) - 44 := by
    simpa only [show n - 3 - (n - 6) = 3 by omega] using
      zc2Chain_singleTwoLinks_eq (n := n) (i := n - 6) (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, fun i hi1 hi2 ↦ ?_⟩
  have hi_eq := zc2Chain_singleTwoLinks_eq (n := n) (i := i) (by omega) (by omega)
  omega

/-- **Proposition 4** (`\label{p2d}`, descending chain, repaired threshold $n \ge 9$):
$$ZC_2(Z_n) > ZC_2(PC(2,\dots,2,1)) > ZC_2(PC(2,\dots,2,1,2))
  > ZC_2(PC(2,\dots,2,1,2,2)) > ZC_2(PC(2,\dots,2,1,2,2,2))
  = ZC_2(PC(2^i, 1, 2^{n-3-i}))$$
for $\lfloor (n-2)/2 \rfloor \le i \le n - 7$. -/
theorem prop4_zc2_descending {n : ℕ} (hn : 9 ≤ n) :
    zc2Chain (singleOneLinks (n - 3) 0) < zc2Chain (zigzagLinks n) ∧
      zc2Chain (singleOneLinks (n - 4) 1) < zc2Chain (singleOneLinks (n - 3) 0) ∧
      zc2Chain (singleOneLinks (n - 5) 2) < zc2Chain (singleOneLinks (n - 4) 1) ∧
      zc2Chain (singleOneLinks (n - 6) 3) < zc2Chain (singleOneLinks (n - 5) 2) ∧
      ∀ i, (n - 2) / 2 ≤ i → i ≤ n - 7 →
        zc2Chain (singleOneLinks (n - 6) 3) = zc2Chain (singleOneLinks i (n - 3 - i)) := by
  have hzig : (zc2Chain (zigzagLinks n) : ℤ) = 75 * (n : ℤ) - 159 := by
    have := zc2Chain_zigzagLinks (by omega : 5 ≤ n); omega
  have h0 : (zc2Chain (singleOneLinks (n - 3) 0) : ℤ) = 75 * (n : ℤ) - 174 := by
    rw [zc2Chain_singleOneLinks_int (by omega)]
    norm_num [show 1 ≤ n - 3 by omega, show n - 3 ≠ 1 by omega, show 3 ≤ n - 3 by omega]
    zify [show 3 ≤ n by omega]; ring
  have h1 : (zc2Chain (singleOneLinks (n - 4) 1) : ℤ) = 75 * (n : ℤ) - 177 := by
    rw [zc2Chain_singleOneLinks_int (by omega)]
    norm_num [show 1 ≤ n - 4 by omega, show n - 4 ≠ 1 by omega, show 3 ≤ n - 4 by omega,
      show ¬(2 ≤ n - 4 ∧ 2 ≤ (1 : ℕ)) by omega]
    zify [show 4 ≤ n by omega]; ring
  have h2 : (zc2Chain (singleOneLinks (n - 5) 2) : ℤ) = 75 * (n : ℤ) - 178 := by
    rw [zc2Chain_singleOneLinks_int (by omega)]
    norm_num [show 1 ≤ n - 5 by omega, show n - 5 ≠ 1 by omega, show 3 ≤ n - 5 by omega,
      show 2 ≤ n - 5 by omega]
    zify [show 5 ≤ n by omega]; ring
  have h3 : (zc2Chain (singleOneLinks (n - 6) 3) : ℤ) = 75 * (n : ℤ) - 179 := by
    simpa only [show n - 3 - (n - 6) = 3 by omega] using
      zc2Chain_singleOneLinks_eq (n := n) (i := n - 6) (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, fun i hi1 hi2 ↦ ?_⟩
  have hi_eq := zc2Chain_singleOneLinks_eq (n := n) (i := i) (by omega) (by omega)
  omega

/-- **Proposition 4** (`\label{p2d}`, two-defect comparisons for $n \ge 8$). -/
theorem prop4_zc2_twoEnd {n : ℕ} (hn : 8 ≤ n) :
    zc2Chain (singleTwoLinks (n - 6) 3) < zc2Chain (twoEndTwoLinks n) ∧
      zc2Chain (twoEndOneLinks n) < zc2Chain (singleOneLinks (n - 6) 3) := by
  by_cases hn8 : n = 8
  · subst hn8
    simp only [show 8 - 6 = 2 by rfl]
    have ht1 : (zc2Chain (singleTwoLinks 2 3) : ℤ) = 339 := by
      rw [zc2Chain_singleTwoLinks_int (by decide)]; norm_num
    have ho1 : (zc2Chain (singleOneLinks 2 3) : ℤ) = 422 := by
      rw [zc2Chain_singleOneLinks_int (by decide)]; norm_num
    have ht2 := zc2Chain_twoEndTwoLinks_int (by omega : 5 ≤ 8)
    have ho2 := zc2Chain_twoEndOneLinks_int (by omega : 6 ≤ 8)
    omega
  · have ht1 := zc2Chain_singleTwoLinks_eq (n := n) (i := n - 6) (by omega) (by omega)
    have ho1 := zc2Chain_singleOneLinks_eq (n := n) (i := n - 6) (by omega) (by omega)
    have ht2 := zc2Chain_twoEndTwoLinks_int (by omega : 5 ≤ n)
    have ho2 := zc2Chain_twoEndOneLinks_int (by omega : 6 ≤ n)
    simp only [show n - 3 - (n - 6) = 3 by omega] at ht1 ho1
    simp only [show n ≠ 5 by omega, show n ≠ 6 by omega, ↓reduceIte] at ht2
    omega

/-- Erratum counterexample for Proposition `\label{p2d}` at $n = 5$ (ascending):
$ZC_2(PC(2, 1, 1)) = 181 < 188 = ZC_2(PC(1, 2, 1))$. -/
theorem prop4_counterexample_n5_asc :
    zc2Chain (singleTwoLinks 0 2) < zc2Chain (singleTwoLinks 1 1) := by
  rw [show singleTwoLinks 0 2 = [.two, .one, .one] by rfl,
    show singleTwoLinks 1 1 = [.one, .two, .one] by rfl,
    zc2Chain_five_211, zc2Chain_five_121]
  decide

/-- Erratum counterexample for Proposition `\label{p2d}` at $n = 6$ (ascending):
$ZC_2(PC(1, 1, 2, 1)) = 239 = ZC_2(PC(1, 2, 1, 1))$. -/
theorem prop4_counterexample_n6_asc :
    zc2Chain (singleTwoLinks 2 1) = zc2Chain (singleTwoLinks 1 2) := by
  rw [show singleTwoLinks 2 1 = [.one, .one, .two, .one] by rfl,
    show singleTwoLinks 1 2 = [.one, .two, .one, .one] by rfl,
    zc2Chain_six_1121, zc2Chain_six_1211]

/-- Erratum counterexample for Proposition `\label{p2d}` at $n = 7$ (ascending):
$ZC_2(PC(1, 2, 1, 1, 1)) = 288 < 290 = ZC_2(PC(1, 1, 2, 1, 1))$. -/
theorem prop4_counterexample_n7_asc :
    zc2Chain (singleTwoLinks 1 3) < zc2Chain (singleTwoLinks 2 2) := by
  rw [show singleTwoLinks 1 3 = [.one, .two, .one, .one, .one] by rfl,
    show singleTwoLinks 2 2 = [.one, .one, .two, .one, .one] by rfl,
    zc2Chain_seven_12111, zc2Chain_seven_11211]
  decide

/-- Erratum counterexample for Proposition `\label{p2d}` at $n = 8$ (ascending):
$ZC_2(PC(1, 1, 1, 2, 1, 1)) = 339 = ZC_2(PC(1, 1, 2, 1, 1, 1))$. -/
theorem prop4_counterexample_n8_asc :
    zc2Chain (singleTwoLinks 3 2) = zc2Chain (singleTwoLinks 2 3) := by
  have h1 : (zc2Chain (singleTwoLinks 3 2) : ℤ) = 339 := by
    rw [zc2Chain_singleTwoLinks_int (by decide)]; norm_num
  have h2 : (zc2Chain (singleTwoLinks 2 3) : ℤ) = 339 := by
    rw [zc2Chain_singleTwoLinks_int (by decide)]; norm_num
  omega

/-- Erratum counterexample for Proposition `\label{p2d}` at $n = 8$ (descending):
$ZC_2(PC(2, 2, 2, 1, 2, 2)) = 422 = ZC_2(PC(2, 2, 1, 2, 2, 2))$. -/
theorem prop4_counterexample_n8_desc :
    zc2Chain (singleOneLinks 3 2) = zc2Chain (singleOneLinks 2 3) := by
  have h1 : (zc2Chain (singleOneLinks 3 2) : ℤ) = 422 := by
    rw [zc2Chain_singleOneLinks_int (by decide)]; norm_num
  have h2 : (zc2Chain (singleOneLinks 2 3) : ℤ) = 422 := by
    rw [zc2Chain_singleOneLinks_int (by decide)]; norm_num
  omega

/-! ### Remark (`L922–933`): Cross-Comparison and Reversal Symmetry -/

/-- For $n \ge 6$, $ZC_1(PC(2, 1, \dots, 1, 2)) < ZC_1(PC(1, 2, \dots, 2, 1))$ (Remark `L925`). -/
theorem zc1Chain_twoEndTwoLinks_lt {n : ℕ} (hn : 6 ≤ n) :
    zc1Chain (twoEndTwoLinks n) < zc1Chain (twoEndOneLinks n) := by
  rw [zc1Chain_twoEndTwoLinks (by omega), zc1Chain_twoEndOneLinks hn]
  omega

/-- For $n \ge 6$, $ZC_2(PC(2, 1, \dots, 1, 2)) < ZC_2(PC(1, 2, \dots, 2, 1))$ (Remark `L925`). -/
theorem zc2Chain_twoEndTwoLinks_lt {n : ℕ} (hn : 6 ≤ n) :
    zc2Chain (twoEndTwoLinks n) < zc2Chain (twoEndOneLinks n) := by
  have h1 := zc2Chain_twoEndTwoLinks_int (by omega : 5 ≤ n)
  have h2 := zc2Chain_twoEndOneLinks_int hn
  by_cases hn6 : n = 6
  · subst hn6; norm_num at h1 h2; omega
  · simp only [show n ≠ 5 by omega, hn6, ↓reduceIte] at h1
    omega

private noncomputable def polyominoChainGraph_eq_iso {l₁ l₂ : List LinkType} (h : l₁ = l₂) :
    polyominoChainGraph l₁ ≃g polyominoChainGraph l₂ := by
  subst h
  exact SimpleGraph.Iso.refl

/-- Reversal symmetry of single-kink chains (`L927–928`):
$PC(1^i, 2, 1^j) \simeq_g PC(1^j, 2, 1^i)$. -/
noncomputable def singleTwoLinks_reverseIso (i j : ℕ) :
    polyominoChainGraph (singleTwoLinks i j) ≃g polyominoChainGraph (singleTwoLinks j i) :=
  (polyominoChainGraphReverseIso (singleTwoLinks i j)).trans
    (polyominoChainGraph_eq_iso (reverse_singleTwoLinks i j))

/-- Reversal symmetry of single-collinear chains (`L929–930`):
$PC(2^i, 1, 2^j) \simeq_g PC(2^j, 1, 2^i)$. -/
noncomputable def singleOneLinks_reverseIso (i j : ℕ) :
    polyominoChainGraph (singleOneLinks i j) ≃g polyominoChainGraph (singleOneLinks j i) :=
  (polyominoChainGraphReverseIso (singleOneLinks i j)).trans
    (polyominoChainGraph_eq_iso (reverse_singleOneLinks i j))

end Papers.arxiv_2405_12389

