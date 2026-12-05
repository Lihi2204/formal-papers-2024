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

public import Papers.arxiv_2405_12389.ClosedFormZC1

/-!
# General Closed-Form Formula for $ZC_2(PC_n)$

This module proves Theorem 2 of Sigarreta and Cruz-Suárez under standard Lean
axioms, expressing the second Zagreb connection index $ZC_2(PC_n)$ ($n \ge 5$) in closed form in
terms of square count $n$, segment count $m$, and the segment statistics $\gamma_1, \gamma_3,
\gamma_4, \gamma_5$. Together with `ClosedFormZC1`, `SegmentDecomp`, and `WordCount`, this
completes the general closed-form theory for Section 2 (`L421–612`).

## Main declarations

* `Papers.arxiv_2405_12389.zc2FormulaReal`, `Papers.arxiv_2405_12389.zc2FormulaInt`:
  real- and integer-valued closed-form expressions for $ZC_2(PC_n)$ (Theorem `\label{t13}`).
* `Papers.arxiv_2405_12389.zc2Chain_closed_form_int`,
  `Papers.arxiv_2405_12389.zc2ChainReal_closed_form`,
  `Papers.arxiv_2405_12389.zc2Chain_closed_form`: integer-, real-, and natural-number forms of
  Theorem 2 (`\label{t13}`, $n \ge 5$).

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Theorem `\label{t13}` (`L544–557`): `zc2FormulaReal`, `zc2FormulaInt`,
    `zc2Chain_closed_form_int`, `zc2ChainReal_closed_form`, `zc2Chain_closed_form`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2405_12389

/-! ### Closed-Form Expressions for $ZC_2(PC_n)$ -/

/-- Real-valued closed-form expression for $ZC_2(PC_n)$ in terms of square count `n` and segment
lengths `segs = (l₁, …, lₘ)` (Theorem `\label{t13}`). -/
def zc2FormulaReal (n : ℕ) (segs : List ℕ) : ℝ :=
  let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let l₂ : ℕ := segs.getD 1 0
  let l₃ : ℕ := segs.getD 2 0; let lₘ₂ : ℕ := segs.getD (m - 3) 0
  let lₘ₁ : ℕ := segs.getD (m - 2) 0; let lₘ : ℕ := segs.getLastD 0
  48 * (n : ℝ) + 34 * (m : ℝ) - 9 * (gamma1 segs : ℝ)
    - 6 * ((if l₁ = 2 then (1 : ℝ) else 0) + (if lₘ = 2 then 1 else 0))
    - 4 * ((if l₁ = 3 then (1 : ℝ) else 0) + (if lₘ = 3 then 1 else 0))
    - 2 * ((if l₁ = 4 then (1 : ℝ) else 0) + (if lₘ = 4 then 1 else 0))
    - ((if 3 ≤ m ∧ l₁ = 2 ∧ l₂ = 2 ∧ l₃ = 2 then (1 : ℝ) else 0)
        + (if 3 ≤ m ∧ lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0))
    + (if 2 ≤ m ∧ l₁ = 2 ∧ 4 ≤ l₂ then (1 : ℝ) else 0)
    + (if 2 ≤ m ∧ lₘ = 2 ∧ 4 ≤ lₘ₁ then 1 else 0)
    + (gamma3 segs : ℝ) + (gamma4 segs : ℝ)
    + (if 4 ≤ m then (gamma5 segs : ℝ) else 0) - 112

theorem zc2FormulaReal_def (n : ℕ) (segs : List ℕ) :
    zc2FormulaReal n segs =
      let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let l₂ : ℕ := segs.getD 1 0
      let l₃ : ℕ := segs.getD 2 0; let lₘ₂ : ℕ := segs.getD (m - 3) 0
      let lₘ₁ : ℕ := segs.getD (m - 2) 0; let lₘ : ℕ := segs.getLastD 0
      48 * (n : ℝ) + 34 * (m : ℝ) - 9 * (gamma1 segs : ℝ)
        - 6 * ((if l₁ = 2 then (1 : ℝ) else 0) + (if lₘ = 2 then 1 else 0))
        - 4 * ((if l₁ = 3 then (1 : ℝ) else 0) + (if lₘ = 3 then 1 else 0))
        - 2 * ((if l₁ = 4 then (1 : ℝ) else 0) + (if lₘ = 4 then 1 else 0))
        - ((if 3 ≤ m ∧ l₁ = 2 ∧ l₂ = 2 ∧ l₃ = 2 then (1 : ℝ) else 0)
            + (if 3 ≤ m ∧ lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0))
        + (if 2 ≤ m ∧ l₁ = 2 ∧ 4 ≤ l₂ then (1 : ℝ) else 0)
        + (if 2 ≤ m ∧ lₘ = 2 ∧ 4 ≤ lₘ₁ then 1 else 0)
        + (gamma3 segs : ℝ) + (gamma4 segs : ℝ)
        + (if 4 ≤ m then (gamma5 segs : ℝ) else 0) - 112 := by
  unfold zc2FormulaReal; rfl

/-- Integer-valued closed-form expression for $ZC_2(PC_n)$ in terms of square count `n` and segment
lengths `segs = (l₁, …, lₘ)` (Theorem `\label{t13}`). -/
def zc2FormulaInt (n : ℕ) (segs : List ℕ) : ℤ :=
  let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let l₂ : ℕ := segs.getD 1 0
  let l₃ : ℕ := segs.getD 2 0; let lₘ₂ : ℕ := segs.getD (m - 3) 0
  let lₘ₁ : ℕ := segs.getD (m - 2) 0; let lₘ : ℕ := segs.getLastD 0
  48 * (n : ℤ) + 34 * (m : ℤ) - 9 * (gamma1 segs : ℤ)
    - 6 * ((if l₁ = 2 then (1 : ℤ) else 0) + (if lₘ = 2 then 1 else 0))
    - 4 * ((if l₁ = 3 then (1 : ℤ) else 0) + (if lₘ = 3 then 1 else 0))
    - 2 * ((if l₁ = 4 then (1 : ℤ) else 0) + (if lₘ = 4 then 1 else 0))
    - ((if 3 ≤ m ∧ l₁ = 2 ∧ l₂ = 2 ∧ l₃ = 2 then (1 : ℤ) else 0)
        + (if 3 ≤ m ∧ lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0))
    + (if 2 ≤ m ∧ l₁ = 2 ∧ 4 ≤ l₂ then (1 : ℤ) else 0)
    + (if 2 ≤ m ∧ lₘ = 2 ∧ 4 ≤ lₘ₁ then 1 else 0)
    + (gamma3 segs : ℤ) + (gamma4 segs : ℤ)
    + (if 4 ≤ m then gamma5 segs else 0) - 112

theorem zc2FormulaInt_def (n : ℕ) (segs : List ℕ) :
    zc2FormulaInt n segs =
      let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let l₂ : ℕ := segs.getD 1 0
      let l₃ : ℕ := segs.getD 2 0; let lₘ₂ : ℕ := segs.getD (m - 3) 0
      let lₘ₁ : ℕ := segs.getD (m - 2) 0; let lₘ : ℕ := segs.getLastD 0
      48 * (n : ℤ) + 34 * (m : ℤ) - 9 * (gamma1 segs : ℤ)
        - 6 * ((if l₁ = 2 then (1 : ℤ) else 0) + (if lₘ = 2 then 1 else 0))
        - 4 * ((if l₁ = 3 then (1 : ℤ) else 0) + (if lₘ = 3 then 1 else 0))
        - 2 * ((if l₁ = 4 then (1 : ℤ) else 0) + (if lₘ = 4 then 1 else 0))
        - ((if 3 ≤ m ∧ l₁ = 2 ∧ l₂ = 2 ∧ l₃ = 2 then (1 : ℤ) else 0)
            + (if 3 ≤ m ∧ lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0))
        + (if 2 ≤ m ∧ l₁ = 2 ∧ 4 ≤ l₂ then (1 : ℤ) else 0)
        + (if 2 ≤ m ∧ lₘ = 2 ∧ 4 ≤ lₘ₁ then 1 else 0)
        + (gamma3 segs : ℤ) + (gamma4 segs : ℤ)
        + (if 4 ≤ m then gamma5 segs else 0) - 112 := by
  unfold zc2FormulaInt; rfl

/-! ### Helper Machinery for $ZC_2$ Closed-Form Step Verification -/

private def g2Int : LinkType → LinkType → LinkType → LinkType → ℤ
  | .one, .one, .one, .one => 48
  | .one, .one, .one, .two => 68
  | .one, .one, .two, .one => 58
  | .one, .one, .two, .two => 72
  | .one, .two, .one, .one => 51
  | .one, .two, .one, .two => 71
  | .one, .two, .two, .one => 59
  | .one, .two, .two, .two => 74
  | .two, .one, .one, .one => 49
  | .two, .one, .one, .two => 70
  | .two, .one, .two, .one => 59
  | .two, .one, .two, .two => 74
  | .two, .two, .one, .one => 51
  | .two, .two, .one, .two => 72
  | .two, .two, .two, .one => 60
  | .two, .two, .two, .two => 75

private lemma natCast_g2_eq_g2Int (a b c d : LinkType) : (g2 a b c d : ℤ) = g2Int a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> (simp only [g2Int]; rw [g2_def]; decide)

private lemma exists_eq_append_two_of_two_le_length {α : Type*} (xs : List α)
    (h : 2 ≤ xs.length) : ∃ pre a b, xs = pre ++ [a, b] := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ys b _ =>
    induction ys using List.reverseRecOn with
    | nil => simp at h
    | append_singleton pre a _ => exact ⟨pre, a, b, by simp⟩

private lemma exists_eq_append_three_of_three_le_length {α : Type*} (xs : List α)
    (h : 3 ≤ xs.length) : ∃ pre a b c, xs = pre ++ [a, b, c] := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ys c _ =>
    obtain ⟨pre, a, b, rfl⟩ := exists_eq_append_two_of_two_le_length ys (by simp at h; omega)
    exact ⟨pre, a, b, c, by simp⟩

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma list_headD_append_of_ne_nil {α : Type*} {l₁ l₂ : List α} (d : α) (h : l₁ ≠ []) :
    (l₁ ++ l₂).headD d = l₁.headD d := by
  cases l₁ with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

private lemma list_getLastD_append_of_ne_nil {α : Type*} (l₁ : List α) {l₂ : List α} (d : α)
    (h : l₂ ≠ []) : (l₁ ++ l₂).getLastD d = l₂.getLastD d := by
  induction l₂ using List.reverseRecOn with
  | nil => exact absurd rfl h
  | append_singleton xs a _ => simp [← List.append_assoc]

private def tailSegs2 (x : ℕ) : LinkType → LinkType → List ℕ
  | .one, .one => [x + 2]
  | .one, .two => [x + 1, 2]
  | .two, .one => [x, 3]
  | .two, .two => [x, 2, 2]

private def tailSegs3 (x : ℕ) : LinkType → LinkType → LinkType → List ℕ
  | .one, .one, .one => [x + 3]
  | .one, .one, .two => [x + 2, 2]
  | .one, .two, .one => [x + 1, 3]
  | .one, .two, .two => [x + 1, 2, 2]
  | .two, .one, .one => [x, 4]
  | .two, .one, .two => [x, 3, 2]
  | .two, .two, .one => [x, 2, 3]
  | .two, .two, .two => [x, 2, 2, 2]

private def tailSegs4 (x : ℕ) : LinkType → LinkType → LinkType → LinkType → List ℕ
  | .one, .one, .one, .one => [x + 4]
  | .one, .one, .one, .two => [x + 3, 2]
  | .one, .one, .two, .one => [x + 2, 3]
  | .one, .one, .two, .two => [x + 2, 2, 2]
  | .one, .two, .one, .one => [x + 1, 4]
  | .one, .two, .one, .two => [x + 1, 3, 2]
  | .one, .two, .two, .one => [x + 1, 2, 3]
  | .one, .two, .two, .two => [x + 1, 2, 2, 2]
  | .two, .one, .one, .one => [x, 5]
  | .two, .one, .one, .two => [x, 4, 2]
  | .two, .one, .two, .one => [x, 3, 3]
  | .two, .one, .two, .two => [x, 3, 2, 2]
  | .two, .two, .one, .one => [x, 2, 4]
  | .two, .two, .one, .two => [x, 2, 3, 2]
  | .two, .two, .two, .one => [x, 2, 2, 3]
  | .two, .two, .two, .two => [x, 2, 2, 2, 2]

private lemma segmentsOfLinks_append2 {pre : List LinkType} {init : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ [x]) (a b : LinkType) :
    segmentsOfLinks (pre ++ [a, b]) = init ++ tailSegs2 x a b := by
  have h1 := segmentsOfLinks_append_one_of_eq h
  have h2 := segmentsOfLinks_append_two_of_eq h
  cases a <;> cases b <;> simp only [tailSegs2]
  · simpa [List.append_assoc, Nat.add_assoc] using segmentsOfLinks_append_one_of_eq h1
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_of_eq h1
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x]) h2
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x]) h2

private lemma segmentsOfLinks_append3 {pre : List LinkType} {init : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ [x]) (a b c : LinkType) :
    segmentsOfLinks (pre ++ [a, b, c]) = init ++ tailSegs3 x a b c := by
  have hab := segmentsOfLinks_append2 h a b
  cases a <;> cases b <;> cases c <;> simp only [tailSegs2, tailSegs3] at hab ⊢
  · simpa [List.append_assoc, Nat.add_assoc] using segmentsOfLinks_append_one_of_eq hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_of_eq hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x + 1]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x + 1]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x, 2]) hab
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x, 2]) hab

private lemma segmentsOfLinks_append4 {pre : List LinkType} {init : List ℕ} {x : ℕ}
    (h : segmentsOfLinks pre = init ++ [x]) (a b c d : LinkType) :
    segmentsOfLinks (pre ++ [a, b, c, d]) = init ++ tailSegs4 x a b c d := by
  have habc := segmentsOfLinks_append3 h a b c
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [tailSegs3, tailSegs4] at habc ⊢
  · simpa [List.append_assoc, Nat.add_assoc] using segmentsOfLinks_append_one_of_eq habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_of_eq habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x + 2]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x + 2]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x + 1]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x + 1]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x + 1, 2]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x + 1, 2]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x, 3]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x, 3]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x, 2]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x, 2]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_one_mid (mid := [x, 2, 2]) habc
  · simpa [List.append_assoc] using segmentsOfLinks_append_two_mid (mid := [x, 2, 2]) habc

private def canon5 (k : ℕ) : ℕ := if k < 2 then 1 else min k 5

private lemma canon5_idem (k : ℕ) : canon5 (canon5 k) = canon5 k := by
  simp only [canon5]; split_ifs <;> omega

private lemma canon5_eq_two (k : ℕ) : (canon5 k = 2) = (k = 2) := by
  simp only [canon5]; split_ifs <;> exact propext (by omega)

private lemma canon5_eq_three (k : ℕ) : (canon5 k = 3) = (k = 3) := by
  simp only [canon5]; split_ifs <;> exact propext (by omega)

private lemma canon5_eq_four (k : ℕ) : (canon5 k = 4) = (k = 4) := by
  simp only [canon5]; split_ifs <;> exact propext (by omega)

private lemma four_le_canon5 (k : ℕ) : (4 ≤ canon5 k) = (4 ≤ k) := by
  simp only [canon5]; split_ifs <;> exact propext (by omega)

private lemma canon5_add (x k : ℕ) (hx : 2 ≤ x) :
    canon5 (x + k) = canon5 (canon5 x + k) := by
  simp only [canon5]; split_ifs <;> omega

private lemma mem_canon5_all (k : ℕ) :
    canon5 k ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  simp only [canon5, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> omega

private lemma mem_canon5_ge_two {x : ℕ} (hx : 2 ≤ x) :
    canon5 x ∈ ([2, 3, 4, 5] : List ℕ) := by
  simp only [canon5, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> omega

private lemma list_getD_map_canon5_eq_two (segs : List ℕ) (i : ℕ) :
    ((segs.map canon5).getD i 0 = 2) = (segs.getD i 0 = 2) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases segs[i]? with
  | none => rfl
  | some v => simp [canon5_eq_two]

private lemma list_getD_map_canon5_eq_three (segs : List ℕ) (i : ℕ) :
    ((segs.map canon5).getD i 0 = 3) = (segs.getD i 0 = 3) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases segs[i]? with
  | none => rfl
  | some v => simp [canon5_eq_three]

private lemma list_getD_map_canon5_four_le (segs : List ℕ) (i : ℕ) :
    (4 ≤ (segs.map canon5).getD i 0) = (4 ≤ segs.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases segs[i]? with
  | none => rfl
  | some v => simp [four_le_canon5]

private lemma getD_map_canon5_beq_two (segs : List ℕ) (i : ℕ) :
    ((segs.map canon5).getD i 0 == 2) = (segs.getD i 0 == 2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, list_getD_map_canon5_eq_two]

private lemma getD_map_canon5_beq_three (segs : List ℕ) (i : ℕ) :
    ((segs.map canon5).getD i 0 == 3) = (segs.getD i 0 == 3) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, list_getD_map_canon5_eq_three]

private lemma list_headD_map_canon5_eq_two (segs : List ℕ) :
    ((segs.map canon5).headD 0 = 2) = (segs.headD 0 = 2) := by
  cases segs <;> simp [canon5_eq_two]

private lemma list_headD_map_canon5_eq_three (segs : List ℕ) :
    ((segs.map canon5).headD 0 = 3) = (segs.headD 0 = 3) := by
  cases segs <;> simp [canon5_eq_three]

private lemma list_headD_map_canon5_eq_four (segs : List ℕ) :
    ((segs.map canon5).headD 0 = 4) = (segs.headD 0 = 4) := by
  cases segs <;> simp [canon5_eq_four]

private lemma list_getLastD_map_canon5_eq_two (segs : List ℕ) :
    ((segs.map canon5).getLastD 0 = 2) = (segs.getLastD 0 = 2) := by
  induction segs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a _ => simp [canon5_eq_two]

private lemma list_getLastD_map_canon5_eq_three (segs : List ℕ) :
    ((segs.map canon5).getLastD 0 = 3) = (segs.getLastD 0 = 3) := by
  induction segs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a _ => simp [canon5_eq_three]

private lemma list_getLastD_map_canon5_eq_four (segs : List ℕ) :
    ((segs.map canon5).getLastD 0 = 4) = (segs.getLastD 0 = 4) := by
  induction segs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs a _ => simp [canon5_eq_four]

private lemma list_count_map_canon5_two (segs : List ℕ) :
    (segs.map canon5).count 2 = segs.count 2 := by
  induction segs with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, List.count_cons, beq_iff_eq, canon5_eq_two, ih]

private lemma list_count_map_canon5_four (segs : List ℕ) :
    (segs.map canon5).count 4 = segs.count 4 := by
  induction segs with
  | nil => rfl
  | cons a tl ih => simp only [List.map_cons, List.count_cons, beq_iff_eq, canon5_eq_four, ih]

private lemma list_map_canon5_cons (y : ℕ) (tl : List ℕ) :
    canon5 y :: tl.map canon5 = (canon5 y :: tl).map canon5 := by
  rw [List.map_cons, canon5_idem]

private lemma list_map_canon5_cons₂ (h₁ y : ℕ) (tl : List ℕ) :
    canon5 h₁ :: canon5 y :: tl.map canon5 = (canon5 h₁ :: canon5 y :: tl).map canon5 := by
  rw [List.map_cons, List.map_cons, canon5_idem, canon5_idem]

private lemma list_countP_congr {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.countP_cons, h a (by simp), ih fun x hx ↦ h x (by simp [hx])]

private lemma card_filter_range_eq_countP (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range n).filter P).card = (List.range n).countP (fun r ↦ decide (P r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append,
      List.countP_cons, List.countP_nil]
    by_cases h : P n
    · simp only [h, ↓reduceIte, decide_true, zero_add]
      rw [Finset.card_insert_of_notMem (by simp), ih]
    · simp [h, ih]

private def countIco (lo hi : ℕ) (P : ℕ → Bool) : ℕ :=
  (List.range (hi - lo)).countP (fun r ↦ P (lo + r))

private lemma card_filter_ico_eq_countIco (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico lo hi).filter P).card = countIco lo hi (fun i ↦ decide (P i)) := by
  have himg : Finset.Ico lo hi = (Finset.range (hi - lo)).image (fun r ↦ lo + r) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    exact ⟨fun hx ↦ ⟨x - lo, by omega, by omega⟩, by rintro ⟨r, hr, rfl⟩; omega⟩
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
  exact card_filter_range_eq_countP (hi - lo) (fun r ↦ P (lo + r))

private lemma tailSegs3_map_canon5 {x : ℕ} (hx : 2 ≤ x) (a b c : LinkType) :
    (tailSegs3 x a b c).map canon5 = (tailSegs3 (canon5 x) a b c).map canon5 := by
  cases a <;> cases b <;> cases c <;> simp [tailSegs3, canon5_idem, canon5_add x _ hx]

private lemma tailSegs4_map_canon5 {x : ℕ} (hx : 2 ≤ x) (a b c d : LinkType) :
    (tailSegs4 x a b c d).map canon5 = (tailSegs4 (canon5 x) a b c d).map canon5 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [tailSegs4, canon5_idem, canon5_add x _ hx]

private lemma linkType_mem_list (x : LinkType) :
    x ∈ ([LinkType.one, .two] : List LinkType) := by
  cases x <;> simp

private def zc2FormulaFast (n : ℕ) (segs : List ℕ) : ℤ :=
  let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0; let l₂ : ℕ := segs.getD 1 0
  let l₃ : ℕ := segs.getD 2 0; let lₘ₂ : ℕ := segs.getD (m - 3) 0
  let lₘ₁ : ℕ := segs.getD (m - 2) 0; let lₘ : ℕ := segs.getLastD 0
  let g3c : ℕ := countIco 1 (m - 2) (fun idx ↦
    let a := segs.getD idx 0; let b := segs.getD (idx + 1) 0
    (b == 3) || ((a == 2) && (b == 2)) || (!(a == 2) && !(b == 2)) || (a == 3))
  let g5c : ℤ :=
    2 * ((countIco 2 (m - 2) (fun idx ↦ segs.getD idx 0 == 2) : ℕ) : ℤ) - (m : ℤ)
      + (if segs.getD 1 0 = 2 then 1 else 0)
      + (if segs.getD (m - 2) 0 = 2 then 1 else 0) + 3
  48 * (n : ℤ) + 34 * (m : ℤ) - 9 * (segs.count 2 : ℤ)
    - 6 * ((if l₁ = 2 then (1 : ℤ) else 0) + (if lₘ = 2 then 1 else 0))
    - 4 * ((if l₁ = 3 then (1 : ℤ) else 0) + (if lₘ = 3 then 1 else 0))
    - 2 * ((if l₁ = 4 then (1 : ℤ) else 0) + (if lₘ = 4 then 1 else 0))
    - ((if 3 ≤ m ∧ l₁ = 2 ∧ l₂ = 2 ∧ l₃ = 2 then (1 : ℤ) else 0)
        + (if 3 ≤ m ∧ lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0))
    + (if 2 ≤ m ∧ l₁ = 2 ∧ 4 ≤ l₂ then (1 : ℤ) else 0)
    + (if 2 ≤ m ∧ lₘ = 2 ∧ 4 ≤ lₘ₁ then 1 else 0)
    + (g3c : ℤ) + (segs.count 4 : ℤ)
    + (if 4 ≤ m then g5c else 0) - 112

private lemma zc2FormulaInt_eq_fast (n : ℕ) (segs : List ℕ) :
    zc2FormulaInt n segs = zc2FormulaFast n segs := by
  have hpred3 : ∀ idx,
      decide (segs.getD (idx + 1) 0 = 3 ∨
        (segs.getD idx 0 = 2 ∧ segs.getD (idx + 1) 0 = 2) ∨
        (segs.getD idx 0 ≠ 2 ∧ segs.getD (idx + 1) 0 ≠ 2) ∨
        segs.getD idx 0 = 3) =
      ((segs.getD (idx + 1) 0 == 3) ||
        ((segs.getD idx 0 == 2) && (segs.getD (idx + 1) 0 == 2)) ||
        (!(segs.getD idx 0 == 2) && !(segs.getD (idx + 1) 0 == 2)) ||
        (segs.getD idx 0 == 3)) := fun idx ↦ by
    apply Bool.eq_iff_iff.mpr
    simp [Bool.or_eq_true, Bool.and_eq_true, or_assoc]
  have hpred5 : ∀ idx, decide (segs.getD idx 0 = 2) = (segs.getD idx 0 == 2) := fun idx ↦
    Bool.eq_iff_iff.mpr (by simp)
  dsimp only [zc2FormulaFast]
  simp only [zc2FormulaInt_def, gamma1_def, gamma3_def, gamma4_def, gamma5_def,
    card_filter_ico_eq_countIco, hpred3, hpred5]

private lemma zc2FormulaInt_succ_sub (n : ℕ) (s₁ s₂ : List ℕ) :
    zc2FormulaInt (n + 1) s₁ - zc2FormulaInt n s₂ = zc2FormulaInt 1 s₁ - zc2FormulaInt 0 s₂ := by
  simp only [zc2FormulaInt_def]; push_cast; ring

private lemma zc2FormulaFast_map_canon5 (n : ℕ) (segs : List ℕ) :
    zc2FormulaFast n (segs.map canon5) = zc2FormulaFast n segs := by
  have hg3 : countIco 1 ((segs.map canon5).length - 2) (fun idx ↦
      let a := (segs.map canon5).getD idx 0; let b := (segs.map canon5).getD (idx + 1) 0
      (b == 3) || ((a == 2) && (b == 2)) || (!(a == 2) && !(b == 2)) || (a == 3)) =
      countIco 1 (segs.length - 2) (fun idx ↦
        let a := segs.getD idx 0; let b := segs.getD (idx + 1) 0
        (b == 3) || ((a == 2) && (b == 2)) || (!(a == 2) && !(b == 2)) || (a == 3)) := by
    simp only [countIco, List.length_map]
    refine list_countP_congr fun r _ ↦ ?_
    simp only [getD_map_canon5_beq_two, getD_map_canon5_beq_three]
  have hg5 : countIco 2 ((segs.map canon5).length - 2)
      (fun idx ↦ (segs.map canon5).getD idx 0 == 2) =
      countIco 2 (segs.length - 2) (fun idx ↦ segs.getD idx 0 == 2) := by
    simp only [countIco, List.length_map]
    refine list_countP_congr fun r _ ↦ ?_
    simp only [getD_map_canon5_beq_two]
  dsimp only [zc2FormulaFast]
  rw [hg3, hg5]
  simp only [List.length_map, list_count_map_canon5_two, list_count_map_canon5_four,
    list_headD_map_canon5_eq_two, list_headD_map_canon5_eq_three, list_headD_map_canon5_eq_four,
    list_getLastD_map_canon5_eq_two, list_getLastD_map_canon5_eq_three,
    list_getLastD_map_canon5_eq_four,
    list_getD_map_canon5_eq_two, list_getD_map_canon5_four_le]

private lemma zc2_shape0_table :
    (([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
      ([LinkType.one, .two] : List LinkType).all fun d ↦
        decide (zc2FormulaFast 1 (tailSegs4 x a b c d) -
          zc2FormulaFast 0 (tailSegs3 x a b c) = g2Int a b c d)) = true := by
  decide

private lemma zc2_shape1_table :
    (([1, 2, 3, 4, 5] : List ℕ).all fun y ↦
      ([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
      ([LinkType.one, .two] : List LinkType).all fun d ↦
        decide (zc2FormulaFast 1 (y :: tailSegs4 x a b c d) -
          zc2FormulaFast 0 (y :: tailSegs3 x a b c) = g2Int a b c d)) = true := by
  decide

private lemma zc2_shape2_table :
    (([1, 2, 3, 4, 5] : List ℕ).all fun h₁ ↦
      ([1, 2, 3, 4, 5] : List ℕ).all fun y ↦
      ([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
      ([LinkType.one, .two] : List LinkType).all fun d ↦
        decide (zc2FormulaFast 1 (h₁ :: y :: tailSegs4 x a b c d) -
          zc2FormulaFast 0 (h₁ :: y :: tailSegs3 x a b c) = g2Int a b c d)) = true := by
  decide

private lemma zc2FormulaInt_step_shape0 (n₀ x : ℕ) (hx : 2 ≤ x) (a b c d : LinkType) :
    zc2FormulaInt (n₀ + 1) (tailSegs4 x a b c d) - zc2FormulaInt n₀ (tailSegs3 x a b c) =
      (g2 a b c d : ℤ) := by
  rw [natCast_g2_eq_g2Int, zc2FormulaInt_succ_sub, zc2FormulaInt_eq_fast, zc2FormulaInt_eq_fast,
    ← zc2FormulaFast_map_canon5 1, ← zc2FormulaFast_map_canon5 0,
    tailSegs4_map_canon5 hx, tailSegs3_map_canon5 hx,
    zc2FormulaFast_map_canon5, zc2FormulaFast_map_canon5]
  have hmem := zc2_shape0_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 x) (mem_canon5_ge_two hx) a (linkType_mem_list a)
    b (linkType_mem_list b) c (linkType_mem_list c) d (linkType_mem_list d)

private lemma zc2FormulaInt_step_shape1 (n₀ y x : ℕ) (hx : 2 ≤ x) (a b c d : LinkType) :
    zc2FormulaInt (n₀ + 1) (y :: tailSegs4 x a b c d) -
      zc2FormulaInt n₀ (y :: tailSegs3 x a b c) = (g2 a b c d : ℤ) := by
  rw [natCast_g2_eq_g2Int, zc2FormulaInt_succ_sub, zc2FormulaInt_eq_fast, zc2FormulaInt_eq_fast,
    ← zc2FormulaFast_map_canon5 1, ← zc2FormulaFast_map_canon5 0,
    List.map_cons, List.map_cons, tailSegs4_map_canon5 hx, tailSegs3_map_canon5 hx,
    list_map_canon5_cons, list_map_canon5_cons,
    zc2FormulaFast_map_canon5, zc2FormulaFast_map_canon5]
  have hmem := zc2_shape1_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 y) (mem_canon5_all y) (canon5 x) (mem_canon5_ge_two hx)
    a (linkType_mem_list a) b (linkType_mem_list b) c (linkType_mem_list c) d (linkType_mem_list d)

private lemma zc2FormulaInt_step_shape2 (n₀ h₁ y x : ℕ) (hx : 2 ≤ x) (a b c d : LinkType) :
    zc2FormulaInt (n₀ + 1) (h₁ :: y :: tailSegs4 x a b c d) -
      zc2FormulaInt n₀ (h₁ :: y :: tailSegs3 x a b c) = (g2 a b c d : ℤ) := by
  rw [natCast_g2_eq_g2Int, zc2FormulaInt_succ_sub, zc2FormulaInt_eq_fast, zc2FormulaInt_eq_fast,
    ← zc2FormulaFast_map_canon5 1, ← zc2FormulaFast_map_canon5 0,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    tailSegs4_map_canon5 hx, tailSegs3_map_canon5 hx,
    list_map_canon5_cons₂, list_map_canon5_cons₂,
    zc2FormulaFast_map_canon5, zc2FormulaFast_map_canon5]
  have hmem := zc2_shape2_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 h₁) (mem_canon5_all h₁) (canon5 y) (mem_canon5_all y)
    (canon5 x) (mem_canon5_ge_two hx)
    a (linkType_mem_list a) b (linkType_mem_list b) c (linkType_mem_list c) d (linkType_mem_list d)

private def zc2Shape3Half (y : ℕ) (t : List ℕ) : ℤ :=
  let lₘ₂ := if t.length = 1 then 0 else if t.length = 2 then y else t.getD (t.length - 3) 0
  let lₘ₁ := if t.length = 1 then y else t.getD (t.length - 2) 0
  let lₘ := t.getLastD 0
  let g3Tail : ℕ :=
    (if 2 ≤ t.length ∧ (t.headD 0 = 3 ∨ (y = 2 ∧ t.headD 0 = 2) ∨
        (y ≠ 2 ∧ t.headD 0 ≠ 2) ∨ y = 3) then 1 else 0) +
      (List.range (t.length - 2)).countP (fun r ↦
        let a := t.getD r 0; let b := t.getD (r + 1) 0
        (b == 3) || ((a == 2) && (b == 2)) || (!(a == 2) && !(b == 2)) || (a == 3))
  let g5Tail : ℤ :=
    2 * (((if 2 ≤ t.length ∧ y = 2 then 1 else 0) +
        (List.range (t.length - 2)).countP (fun r ↦ t.getD r 0 == 2) : ℕ) : ℤ) -
      (t.length : ℤ) + (if lₘ₁ = 2 then 1 else 0)
  34 * (t.length : ℤ) - 9 * (t.count 2 : ℤ)
    - 6 * (if lₘ = 2 then (1 : ℤ) else 0)
    - 4 * (if lₘ = 3 then (1 : ℤ) else 0)
    - 2 * (if lₘ = 4 then (1 : ℤ) else 0)
    - (if t.length = 1 then (0 : ℤ) else
        if lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0)
    + (if lₘ = 2 ∧ 4 ≤ lₘ₁ then (1 : ℤ) else 0)
    + (g3Tail : ℤ) + (t.count 4 : ℤ) + g5Tail

private lemma zc2Shape3Half_map_canon5 (y : ℕ) (t : List ℕ) :
    zc2Shape3Half (canon5 y) (t.map canon5) = zc2Shape3Half y t := by
  have hg3 : (List.range ((t.map canon5).length - 2)).countP (fun r ↦
      ((t.map canon5).getD (r + 1) 0 == 3) ||
        (((t.map canon5).getD r 0 == 2) && ((t.map canon5).getD (r + 1) 0 == 2)) ||
        (!((t.map canon5).getD r 0 == 2) && !((t.map canon5).getD (r + 1) 0 == 2)) ||
        ((t.map canon5).getD r 0 == 3)) =
      (List.range (t.length - 2)).countP (fun r ↦
        (t.getD (r + 1) 0 == 3) ||
          ((t.getD r 0 == 2) && (t.getD (r + 1) 0 == 2)) ||
          (!(t.getD r 0 == 2) && !(t.getD (r + 1) 0 == 2)) ||
          (t.getD r 0 == 3)) := by
    rw [List.length_map]
    refine list_countP_congr fun r _ ↦ ?_
    simp only [getD_map_canon5_beq_two, getD_map_canon5_beq_three]
  have hg5 : (List.range ((t.map canon5).length - 2)).countP
      (fun r ↦ (t.map canon5).getD r 0 == 2) =
      (List.range (t.length - 2)).countP (fun r ↦ t.getD r 0 == 2) := by
    rw [List.length_map]
    refine list_countP_congr fun r _ ↦ ?_
    simp only [getD_map_canon5_beq_two]
  have hm2 : ((if (t.map canon5).length = 1 then canon5 y
      else (t.map canon5).getD ((t.map canon5).length - 2) 0) = 2) =
      ((if t.length = 1 then y else t.getD (t.length - 2) 0) = 2) := by
    rw [List.length_map]; split_ifs
    · exact canon5_eq_two y
    · exact list_getD_map_canon5_eq_two t _
  have hm2_le : (4 ≤ if (t.map canon5).length = 1 then canon5 y
      else (t.map canon5).getD ((t.map canon5).length - 2) 0) =
      (4 ≤ if t.length = 1 then y else t.getD (t.length - 2) 0) := by
    rw [List.length_map]; split_ifs
    · exact four_le_canon5 y
    · exact list_getD_map_canon5_four_le t _
  have hm3 : ((if (t.map canon5).length = 1 then 0 else if (t.map canon5).length = 2
      then canon5 y else (t.map canon5).getD ((t.map canon5).length - 3) 0) = 2) =
      ((if t.length = 1 then 0 else if t.length = 2 then y else t.getD (t.length - 3) 0) = 2) := by
    rw [List.length_map]; split_ifs
    · rfl
    · exact canon5_eq_two y
    · exact list_getD_map_canon5_eq_two t _
  dsimp only [zc2Shape3Half]
  simp only [hg3, hg5, hm2, hm2_le, hm3]
  simp only [List.length_map, ne_eq, canon5_eq_two, canon5_eq_three,
    list_headD_map_canon5_eq_two, list_headD_map_canon5_eq_three,
    list_getLastD_map_canon5_eq_two, list_getLastD_map_canon5_eq_three,
    list_getLastD_map_canon5_eq_four, list_count_map_canon5_two, list_count_map_canon5_four]

private lemma zc2FormulaInt_shape3_sub (n₀ h₁ h₂ : ℕ) (mid : List ℕ) (y : ℕ)
    (t₄ t₃ : List ℕ) (ht₄ : 1 ≤ t₄.length) (ht₃ : 1 ≤ t₃.length)
    (h1_4 : t₄.length = 1 → t₄.getLastD 0 ≠ 2) (h1_3 : t₃.length = 1 → t₃.getLastD 0 ≠ 2) :
    let p := [h₁, h₂] ++ mid ++ [y]
    zc2FormulaInt (n₀ + 1) (p ++ t₄) - zc2FormulaInt n₀ (p ++ t₃) =
      48 + zc2Shape3Half y t₄ - zc2Shape3Half y t₃ := by
  intro p
  dsimp only [p]
  have hp_ne : [h₁, h₂] ++ mid ++ [y] ≠ [] := by simp
  have hp_len : ([h₁, h₂] ++ mid ++ [y]).length = mid.length + 3 := by simp
  have hp_head : ([h₁, h₂] ++ mid ++ [y]).headD 0 = h₁ := by simp
  have hp_one : ∀ tail, (([h₁, h₂] ++ mid ++ [y]) ++ tail).getD 1 0 = h₂ := fun tail ↦ by simp
  have hp_two : ∀ tail,
      (([h₁, h₂] ++ mid ++ [y]) ++ tail).getD 2 0 = (mid ++ [y]).headD 0 := by
    intro tail
    have hpeq : ([h₁, h₂] ++ mid ++ [y]) ++ tail = [h₁, h₂] ++ (mid ++ [y] ++ tail) := by simp
    rw [hpeq, list_getD_append_right _ _ _ (by simp)]
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.append_assoc]
    cases mid with
    | nil => rfl
    | cons _ _ => rfl
  have hp_m3_ite : ∀ (tail : List ℕ), 1 ≤ tail.length → (tail.length = 1 → tail.getLastD 0 ≠ 2) →
      (if ([h₁, h₂] ++ mid ++ [y] ++ tail).getD (mid.length + 3 + tail.length - 3) 0 = 2 ∧
          (if tail.length = 1 then y else tail.getD (tail.length - 2) 0) = 2 ∧
          tail.getLastD 0 = 2 then (1 : ℤ) else 0) =
        (if tail.length = 1 then (0 : ℤ) else
          if (if tail.length = 1 then 0 else if tail.length = 2 then y else
              tail.getD (tail.length - 3) 0) = 2 ∧
            (if tail.length = 1 then y else tail.getD (tail.length - 2) 0) = 2 ∧
            tail.getLastD 0 = 2 then (1 : ℤ) else 0) := by
    intro tail htail hnot2
    by_cases ht1 : tail.length = 1
    · simp only [ht1, hnot2 ht1, and_false, ↓reduceIte]
    · by_cases ht2 : tail.length = 2
      · have hm3_eq : ([h₁, h₂] ++ mid ++ [y] ++ tail).getD
            (mid.length + 3 + tail.length - 3) 0 = y := by
          have hsub : mid.length + 3 + tail.length - 3 = mid.length + 2 := by omega
          have hpeq : ([h₁, h₂] ++ mid ++ [y]) ++ tail =
              ([h₁, h₂] ++ mid) ++ ([y] ++ tail) := by simp
          have hq_len : ([h₁, h₂] ++ mid).length = mid.length + 2 := by simp
          rw [hsub, hpeq, list_getD_append_right _ _ _ (by omega), hq_len, Nat.sub_self]
          simp
        rw [hm3_eq]
        simp only [ht1]
        simp only [ht2, ↓reduceIte]
      · have hm3_eq : ([h₁, h₂] ++ mid ++ [y] ++ tail).getD
            (mid.length + 3 + tail.length - 3) 0 = tail.getD (tail.length - 3) 0 := by
          rw [list_getD_append_right _ tail 0 (by omega), hp_len]
          congr 1; omega
        rw [hm3_eq]
        simp only [ht1, ht2, ↓reduceIte]
  have hp_m2 : ∀ (tail : List ℕ), 1 ≤ tail.length →
      (([h₁, h₂] ++ mid ++ [y]) ++ tail).getD
        ((([h₁, h₂] ++ mid ++ [y]) ++ tail).length - 2) 0 =
        if tail.length = 1 then y else tail.getD (tail.length - 2) 0 := by
    intro tail htail
    rw [List.length_append, hp_len]
    split_ifs with ht1
    · have hsub : mid.length + 3 + tail.length - 2 = mid.length + 2 := by omega
      have hpeq : ([h₁, h₂] ++ mid ++ [y]) ++ tail = ([h₁, h₂] ++ mid) ++ ([y] ++ tail) := by simp
      have hq_len : ([h₁, h₂] ++ mid).length = mid.length + 2 := by simp
      rw [hsub, hpeq, list_getD_append_right _ _ _ (by omega), hq_len, Nat.sub_self]; simp
    · rw [list_getD_append_right _ tail 0 (by omega), hp_len]; congr 1; omega
  have ht₄_ne : t₄ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have ht₃_ne : t₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hpred3 : ∀ (t : List ℕ) (r : ℕ),
      decide (t.getD (r + 1) 0 = 3 ∨ (t.getD r 0 = 2 ∧ t.getD (r + 1) 0 = 2) ∨
        (t.getD r 0 ≠ 2 ∧ t.getD (r + 1) 0 ≠ 2) ∨ t.getD r 0 = 3) =
      ((t.getD (r + 1) 0 == 3) || ((t.getD r 0 == 2) && (t.getD (r + 1) 0 == 2)) ||
        (!(t.getD r 0 == 2) && !(t.getD (r + 1) 0 == 2)) || (t.getD r 0 == 3)) := fun t r ↦ by
    apply Bool.eq_iff_iff.mpr
    simp [Bool.or_eq_true, Bool.and_eq_true, or_assoc]
  have hpred5 : ∀ (t : List ℕ) (r : ℕ), decide (t.getD r 0 = 2) = (t.getD r 0 == 2) := fun _ _ ↦
    Bool.eq_iff_iff.mpr (by simp)
  simp only [zc2FormulaInt_def, gamma1_def, gamma3_eq_interiorPairCount, gamma4_def,
    gamma5_eq_interiorLenTwoCount]
  simp only [hp_m2 t₄ ht₄, hp_m2 t₃ ht₃]
  simp only [interiorPairCount_append_shape h₁ h₂ mid y t₄ ht₄,
    interiorPairCount_append_shape h₁ h₂ mid y t₃ ht₃,
    interiorLenTwoCount_append_shape h₁ h₂ mid y t₄ ht₄,
    interiorLenTwoCount_append_shape h₁ h₂ mid y t₃ ht₃,
    list_headD_append_of_ne_nil 0 hp_ne, hp_head, hp_one, hp_two,
    list_getLastD_append_of_ne_nil _ 0 ht₄_ne, list_getLastD_append_of_ne_nil _ 0 ht₃_ne,
    List.length_append, List.count_append, hp_len,
    card_filter_range_eq_countP, hpred3, hpred5, zc2Shape3Half]
  have hlen3_4 : 3 ≤ mid.length + 3 + t₄.length := by omega
  have hlen3_3 : 3 ≤ mid.length + 3 + t₃.length := by omega
  have hlen2_4 : 2 ≤ mid.length + 3 + t₄.length := by omega
  have hlen2_3 : 2 ≤ mid.length + 3 + t₃.length := by omega
  have hlen4_4 : 4 ≤ mid.length + 3 + t₄.length := by omega
  have hlen4_3 : 4 ≤ mid.length + 3 + t₃.length := by omega
  simp only [hlen3_4, hlen3_3, hlen2_4, hlen2_3, hlen4_4, hlen4_3, true_and, ↓reduceIte]
  rw [hp_m3_ite t₄ ht₄ h1_4, hp_m3_ite t₃ ht₃ h1_3]
  push_cast
  ring

private lemma zc2_shape3_table :
    (([1, 2, 3, 4, 5] : List ℕ).all fun y ↦
      ([2, 3, 4, 5] : List ℕ).all fun x ↦
      ([LinkType.one, .two] : List LinkType).all fun a ↦
      ([LinkType.one, .two] : List LinkType).all fun b ↦
      ([LinkType.one, .two] : List LinkType).all fun c ↦
      ([LinkType.one, .two] : List LinkType).all fun d ↦
        decide (48 + zc2Shape3Half y (tailSegs4 x a b c d) -
          zc2Shape3Half y (tailSegs3 x a b c) = g2Int a b c d)) = true := by
  decide

private lemma zc2FormulaInt_step_shape3 (n₀ h₁ h₂ : ℕ) (mid : List ℕ) (y x : ℕ) (hx : 2 ≤ x)
    (a b c d : LinkType) :
    let p := [h₁, h₂] ++ mid ++ [y]
    zc2FormulaInt (n₀ + 1) (p ++ tailSegs4 x a b c d) -
      zc2FormulaInt n₀ (p ++ tailSegs3 x a b c) = (g2 a b c d : ℤ) := by
  intro p
  have ht₄ : 1 ≤ (tailSegs4 x a b c d).length := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [tailSegs4]
  have ht₃ : 1 ≤ (tailSegs3 x a b c).length := by
    cases a <;> cases b <;> cases c <;> simp [tailSegs3]
  have h1_4 : (tailSegs4 x a b c d).length = 1 → (tailSegs4 x a b c d).getLastD 0 ≠ 2 := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [tailSegs4]
  have h1_3 : (tailSegs3 x a b c).length = 1 → (tailSegs3 x a b c).getLastD 0 ≠ 2 := by
    cases a <;> cases b <;> cases c <;> simp [tailSegs3]
  rw [natCast_g2_eq_g2Int, zc2FormulaInt_shape3_sub n₀ h₁ h₂ mid y _ _ ht₄ ht₃ h1_4 h1_3,
    ← zc2Shape3Half_map_canon5 y (tailSegs4 x a b c d),
    ← zc2Shape3Half_map_canon5 y (tailSegs3 x a b c),
    tailSegs4_map_canon5 hx, tailSegs3_map_canon5 hx,
    ← canon5_idem y,
    zc2Shape3Half_map_canon5 (canon5 y), zc2Shape3Half_map_canon5 (canon5 y)]
  have hmem := zc2_shape3_table
  simp only [List.all_eq_true, decide_eq_true_eq] at hmem
  exact hmem (canon5 y) (mem_canon5_all y) (canon5 x) (mem_canon5_ge_two hx)
    a (linkType_mem_list a) b (linkType_mem_list b) c (linkType_mem_list c) d (linkType_mem_list d)

private lemma zc2FormulaInt_step (pre : List LinkType) (a b c d : LinkType) :
    zc2FormulaInt (pre.length + 6) (segmentsOfLinks (pre ++ [a, b, c, d])) -
      zc2FormulaInt (pre.length + 5) (segmentsOfLinks (pre ++ [a, b, c])) =
    (g2 a b c d : ℤ) := by
  obtain ⟨init, x, hx, hpre⟩ := exists_segmentsOfLinks_eq_append_singleton pre
  rw [segmentsOfLinks_append4 hpre, segmentsOfLinks_append3 hpre]
  have hn6 : pre.length + 6 = (pre.length + 5) + 1 := by omega
  rw [hn6]
  rcases exists_init_shape init with rfl | ⟨y, rfl⟩ | ⟨h₁, y, rfl⟩ | ⟨h₁, h₂, mid, y, rfl⟩
  · simpa using zc2FormulaInt_step_shape0 (pre.length + 5) x hx a b c d
  · simpa using zc2FormulaInt_step_shape1 (pre.length + 5) y x hx a b c d
  · simpa using zc2FormulaInt_step_shape2 (pre.length + 5) h₁ y x hx a b c d
  · exact zc2FormulaInt_step_shape3 (pre.length + 5) h₁ h₂ mid y x hx a b c d

/-- **Theorem 2** (integer form): Closed-form expression for $ZC_2(PC_n)$ in $\mathbb{Z}$
($n \ge 5$). -/
theorem zc2Chain_closed_form_int (links : List LinkType) (h : 3 ≤ links.length) :
    (zc2Chain links : ℤ) = zc2FormulaInt (links.length + 2) (segmentsOfLinks links) := by
  induction links using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ls d ih =>
    by_cases hls : 3 ≤ ls.length
    · obtain ⟨pre, a, b, c, rfl⟩ := exists_eq_append_three_of_three_le_length ls hls
      have hstep : pre ++ [a, b, c] ++ [d] = pre ++ [a, b, c, d] := by simp
      have hlen1 : (pre ++ [a, b, c]).length + 2 = pre.length + 5 := by simp
      have hlen2 : (pre ++ [a, b, c, d]).length + 2 = pre.length + 6 := by simp
      have hrec : (zc2Chain (pre ++ [a, b, c, d]) : ℤ) =
          (zc2Chain (pre ++ [a, b, c]) : ℤ) + (g2 a b c d : ℤ) := by
        exact_mod_cast zc2Chain_append pre a b c d
      rw [hstep, hrec, ih hls, hlen1, hlen2]
      linarith [zc2FormulaInt_step pre a b c d]
    · have hlen3 : (ls ++ [d]).length = 3 := by simp at h ⊢; omega
      obtain ⟨a, b, c, habc⟩ : ∃ a b c, ls ++ [d] = [a, b, c] := by
        cases ls with
        | nil => simp at hlen3
        | cons a tl =>
          cases tl with
          | nil => simp at hlen3
          | cons b tl2 =>
            cases tl2 with
            | nil => exact ⟨a, b, d, rfl⟩
            | cons _ _ => simp at hlen3
      rw [habc]
      have h5 : (zc2Chain [a, b, c] : ℤ) =
          zc2FormulaFast 5 (segmentsOfLinks [a, b, c]) := by
        cases a <;> cases b <;> cases c <;>
          simp only [zc2Chain_five_111, zc2Chain_five_112, zc2Chain_five_121, zc2Chain_five_122,
            zc2Chain_five_211, zc2Chain_five_212, zc2Chain_five_221, zc2Chain_five_222,
            segmentsOfLinks_three] <;>
          decide
      rw [zc2FormulaInt_eq_fast]
      simpa using h5

/-- **Theorem 2** (real-valued): Closed-form expression for $ZC_2(PC_n)$ in terms of segment
lengths $(l_1, \dots, l_m)$ ($n \ge 5$). -/
theorem zc2ChainReal_closed_form (links : List LinkType) (h : 3 ≤ links.length) :
    let n : ℕ := links.length + 2; let segs := segmentsOfLinks links
    let m : ℕ := segs.length; let l₁ : ℕ := segs.headD 0
    let l₂ : ℕ := segs.getD 1 0; let l₃ : ℕ := segs.getD 2 0
    let lₘ₂ : ℕ := segs.getD (m - 3) 0; let lₘ₁ : ℕ := segs.getD (m - 2) 0
    let lₘ : ℕ := segs.getLastD 0
    zc2ChainReal links =
      48 * (n : ℝ) + 34 * (m : ℝ) - 9 * (gamma1 segs : ℝ)
        - 6 * ((if l₁ = 2 then (1 : ℝ) else 0) + (if lₘ = 2 then 1 else 0))
        - 4 * ((if l₁ = 3 then (1 : ℝ) else 0) + (if lₘ = 3 then 1 else 0))
        - 2 * ((if l₁ = 4 then (1 : ℝ) else 0) + (if lₘ = 4 then 1 else 0))
        - ((if 3 ≤ m ∧ l₁ = 2 ∧ l₂ = 2 ∧ l₃ = 2 then (1 : ℝ) else 0)
            + (if 3 ≤ m ∧ lₘ₂ = 2 ∧ lₘ₁ = 2 ∧ lₘ = 2 then 1 else 0))
        + (if 2 ≤ m ∧ l₁ = 2 ∧ 4 ≤ l₂ then (1 : ℝ) else 0)
        + (if 2 ≤ m ∧ lₘ = 2 ∧ 4 ≤ lₘ₁ then 1 else 0)
        + (gamma3 segs : ℝ) + (gamma4 segs : ℝ)
        + (if 4 ≤ m then (gamma5 segs : ℝ) else 0) - 112 := by
  have hr := congrArg (Int.cast (R := ℝ)) (zc2Chain_closed_form_int links h)
  rw [Int.cast_natCast, natCast_zc2Chain] at hr
  rw [hr]
  simp only [zc2FormulaInt_def, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero]

/-- **Theorem 2** (natural-number form): Closed-form expression for $ZC_2(PC_n)$ in $\mathbb{N}$
($n \ge 5$). -/
theorem zc2Chain_closed_form (links : List LinkType) (h : 3 ≤ links.length) :
    zc2Chain links = (zc2FormulaInt (links.length + 2) (segmentsOfLinks links)).toNat :=
  (Int.toNat_natCast (zc2Chain links)).symm.trans
    (congrArg Int.toNat (zc2Chain_closed_form_int links h))

end Papers.arxiv_2405_12389
