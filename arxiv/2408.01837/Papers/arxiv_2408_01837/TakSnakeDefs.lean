module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Paul Ellis, Michael Richter,
   and Thotsaporn Aek Thanatipanonda, "The Penults of Tak: Adventures in impartial, normal-play,
   positional games", arXiv:2408.01837 (v1), https://arxiv.org/abs/2408.01837v1. Original paper
   copyright (c) 2024 Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek
   Thanatipanonda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_01837.GridGames

/-!
# Snake Diagrams: Counts, Constructions, Cardinalities, and Vertical / Mod-2 Barriers

This module provides the constructive definitions, exact cardinalities, real-polynomial bounds,
single-token barrier criteria, and vertical / mod-2 horizontal barriers for the $n \times n$
**Snake Diagrams** of **Impartial Tak** (`arXiv:2408.01837v1`, Proposition `\ref{prop:snake}` and
Figure `\ref{fig:snake diagram}`):

1. **`takSnakeCount`**: six-branch integer token count $M_n$, real-polynomial expansions by residue
   mod $6$, and the uniform upper bound $M_n \le \frac{n^2}{3} + 2n - \frac{8}{3}$ for `6 ≤ n`.
2. **`takSnakeBand`, `takSnakePred`, `takSnake`**: periodic $6$-column snake band, six-residue
   predicate realizing Figure 6 (`\ref{fig:snake diagram}`), and exact cardinality `card_takSnake`.
3. **Barrier lemmas**: `not_isTakHorizWin_insert_of_barrier`, `not_isTakVertWin_insert_takSnake`,
   and `not_isTakHorizWin_insert_takSnake_of_mod_eq_two`.

## Main declarations

- `Papers.arxiv_2408_01837.takSnakeCount`, `Papers.arxiv_2408_01837.cast_takSnakeCount_le`
- `Papers.arxiv_2408_01837.takSnakeBand`, `Papers.arxiv_2408_01837.takSnakePred`,
  `Papers.arxiv_2408_01837.takSnake`, `Papers.arxiv_2408_01837.card_takSnake`
- `Papers.arxiv_2408_01837.not_isTakHorizWin_insert_of_barrier`,
  `Papers.arxiv_2408_01837.not_isTakVertWin_insert_takSnake`,
  `Papers.arxiv_2408_01837.not_isTakHorizWin_insert_takSnake_of_mod_eq_two`

## Source correspondence

- `main.tex` (`arXiv:2408.01837v1`):
  - Section 3, Proposition `\ref{prop:snake}` and Figure `\ref{fig:snake diagram}` (lines 433–569).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01837

open Combinatorics.Grid

section SnakeCount

/-- Exact token count $M_n$ of the $n \times n$ **Snake Diagram** in Proposition `\ref{prop:snake}`
for each residue class of $n$ modulo `6`. -/
def takSnakeCount (n : ℕ) : ℕ :=
  match n % 6 with
  | 1 => 2 * n + (n + 2) * ((n - 4) / 3)
  | 2 => 2 * (n - 2) + n * ((n - 2) / 3)
  | 3 => (n - 2) + (n - 1) + (n + 1) * ((n - 3) / 3)
  | 4 => 2 * n + (n + 2) * ((n - 4) / 3)
  | 5 => 2 * n + (n - 2) + (n + 2) * ((n - 5) / 3)
  | _ => 3 * (n - 2) + n * ((n - 3) / 3)

/-- Definitional unfolding of `takSnakeCount`. -/
lemma takSnakeCount_def (n : ℕ) :
    takSnakeCount n =
      match n % 6 with
      | 1 => 2 * n + (n + 2) * ((n - 4) / 3)
      | 2 => 2 * (n - 2) + n * ((n - 2) / 3)
      | 3 => (n - 2) + (n - 1) + (n + 1) * ((n - 3) / 3)
      | 4 => 2 * n + (n + 2) * ((n - 4) / 3)
      | 5 => 2 * n + (n - 2) + (n + 2) * ((n - 5) / 3)
      | _ => 3 * (n - 2) + n * ((n - 3) / 3) := by
  rfl

/-- Formula for `takSnakeCount n` when `n % 6 = 1`. -/
theorem takSnakeCount_of_mod_eq_one {n : ℕ} (h : n % 6 = 1) :
    takSnakeCount n = 2 * n + (n + 2) * ((n - 4) / 3) := by
  rw [takSnakeCount_def, h]; rfl

/-- Formula for `takSnakeCount n` when `n % 6 = 2`. -/
theorem takSnakeCount_of_mod_eq_two {n : ℕ} (h : n % 6 = 2) :
    takSnakeCount n = 2 * (n - 2) + n * ((n - 2) / 3) := by
  rw [takSnakeCount_def, h]; rfl

/-- Formula for `takSnakeCount n` when `n % 6 = 3`. -/
theorem takSnakeCount_of_mod_eq_three {n : ℕ} (h : n % 6 = 3) :
    takSnakeCount n = (n - 2) + (n - 1) + (n + 1) * ((n - 3) / 3) := by
  rw [takSnakeCount_def, h]; rfl

/-- Formula for `takSnakeCount n` when `n % 6 = 4`. -/
theorem takSnakeCount_of_mod_eq_four {n : ℕ} (h : n % 6 = 4) :
    takSnakeCount n = 2 * n + (n + 2) * ((n - 4) / 3) := by
  rw [takSnakeCount_def, h]; rfl

/-- Formula for `takSnakeCount n` when `n % 6 = 5`. -/
theorem takSnakeCount_of_mod_eq_five {n : ℕ} (h : n % 6 = 5) :
    takSnakeCount n = 2 * n + (n - 2) + (n + 2) * ((n - 5) / 3) := by
  rw [takSnakeCount_def, h]; rfl

/-- Formula for `takSnakeCount n` when `n % 6 = 0`. -/
theorem takSnakeCount_of_mod_eq_zero {n : ℕ} (h : n % 6 = 0) :
    takSnakeCount n = 3 * (n - 2) + n * ((n - 3) / 3) := by
  rw [takSnakeCount_def, h]; rfl

/-- Real-polynomial form of `takSnakeCount n` when `6 ≤ n` and `n % 6 = 1`. -/
theorem cast_takSnakeCount_of_mod_eq_one {n : ℕ} (hn : 6 ≤ n) (h : n % 6 = 1) :
    (takSnakeCount n : ℝ) = (n : ℝ) ^ 2 / 3 + 4 / 3 * (n : ℝ) - 8 / 3 := by
  have hq : 3 * ((n - 4) / 3) + 4 = n := by omega
  have hmul : 3 * takSnakeCount n + 8 = n ^ 2 + 4 * n := by
    rw [takSnakeCount_of_mod_eq_one h]; nlinarith
  have hR : (3 * takSnakeCount n + 8 : ℝ) = ((n ^ 2 + 4 * n : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast at hR; linarith

/-- Real-polynomial form of `takSnakeCount n` when `6 ≤ n` and `n % 6 = 2`. -/
theorem cast_takSnakeCount_of_mod_eq_two {n : ℕ} (hn : 6 ≤ n) (h : n % 6 = 2) :
    (takSnakeCount n : ℝ) = (n : ℝ) ^ 2 / 3 + 4 / 3 * (n : ℝ) - 4 := by
  have hq : 3 * ((n - 2) / 3) + 2 = n := by omega
  have hsub : n - 2 + 2 = n := by omega
  have hmul : 3 * takSnakeCount n + 12 = n ^ 2 + 4 * n := by
    rw [takSnakeCount_of_mod_eq_two h]; nlinarith
  have hR : (3 * takSnakeCount n + 12 : ℝ) = ((n ^ 2 + 4 * n : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast at hR; linarith

/-- Real-polynomial form of `takSnakeCount n` when `6 ≤ n` and `n % 6 = 3`. -/
theorem cast_takSnakeCount_of_mod_eq_three {n : ℕ} (hn : 6 ≤ n) (h : n % 6 = 3) :
    (takSnakeCount n : ℝ) = (n : ℝ) ^ 2 / 3 + 4 / 3 * (n : ℝ) - 4 := by
  have hq : 3 * ((n - 3) / 3) + 3 = n := by omega
  have hsub1 : n - 1 + 1 = n := by omega
  have hsub2 : n - 2 + 2 = n := by omega
  have hmul : 3 * takSnakeCount n + 12 = n ^ 2 + 4 * n := by
    rw [takSnakeCount_of_mod_eq_three h]; nlinarith
  have hR : (3 * takSnakeCount n + 12 : ℝ) = ((n ^ 2 + 4 * n : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast at hR; linarith

/-- Real-polynomial form of `takSnakeCount n` when `6 ≤ n` and `n % 6 = 4`. -/
theorem cast_takSnakeCount_of_mod_eq_four {n : ℕ} (hn : 6 ≤ n) (h : n % 6 = 4) :
    (takSnakeCount n : ℝ) = (n : ℝ) ^ 2 / 3 + 4 / 3 * (n : ℝ) - 8 / 3 := by
  have hq : 3 * ((n - 4) / 3) + 4 = n := by omega
  have hmul : 3 * takSnakeCount n + 8 = n ^ 2 + 4 * n := by
    rw [takSnakeCount_of_mod_eq_four h]; nlinarith
  have hR : (3 * takSnakeCount n + 8 : ℝ) = ((n ^ 2 + 4 * n : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast at hR; linarith

/-- Real-polynomial form of `takSnakeCount n` when `6 ≤ n` and `n % 6 = 5`. -/
theorem cast_takSnakeCount_of_mod_eq_five {n : ℕ} (hn : 6 ≤ n) (h : n % 6 = 5) :
    (takSnakeCount n : ℝ) = (n : ℝ) ^ 2 / 3 + 2 * (n : ℝ) - 16 / 3 := by
  have hq : 3 * ((n - 5) / 3) + 5 = n := by omega
  have hsub : n - 2 + 2 = n := by omega
  have hmul : 3 * takSnakeCount n + 16 = n ^ 2 + 6 * n := by
    rw [takSnakeCount_of_mod_eq_five h]; nlinarith
  have hR : (3 * takSnakeCount n + 16 : ℝ) = ((n ^ 2 + 6 * n : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast at hR; linarith

/-- Real-polynomial form of `takSnakeCount n` when `6 ≤ n` and `n % 6 = 0`. -/
theorem cast_takSnakeCount_of_mod_eq_zero {n : ℕ} (hn : 6 ≤ n) (h : n % 6 = 0) :
    (takSnakeCount n : ℝ) = (n : ℝ) ^ 2 / 3 + 2 * (n : ℝ) - 6 := by
  have hq : 3 * ((n - 3) / 3) + 3 = n := by omega
  have hsub : n - 2 + 2 = n := by omega
  have hmul : 3 * takSnakeCount n + 18 = n ^ 2 + 6 * n := by
    rw [takSnakeCount_of_mod_eq_zero h]; nlinarith
  have hR : (3 * takSnakeCount n + 18 : ℝ) = ((n ^ 2 + 6 * n : ℕ) : ℝ) := by exact_mod_cast hmul
  push_cast at hR; linarith

/-- Uniform upper bound $M_n \le \frac{n^2}{3} + 2n - \frac{8}{3}$ on `takSnakeCount n` for all
`6 ≤ n` (Proposition `\ref{prop:snake}`). -/
theorem cast_takSnakeCount_le {n : ℕ} (hn : 6 ≤ n) :
    (takSnakeCount n : ℝ) ≤ (n : ℝ) ^ 2 / 3 + 2 * (n : ℝ) - 8 / 3 := by
  have hnR : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rcases (by omega :
      n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with
    h | h | h | h | h | h
  · rw [cast_takSnakeCount_of_mod_eq_zero hn h]; linarith
  · rw [cast_takSnakeCount_of_mod_eq_one hn h]; linarith
  · rw [cast_takSnakeCount_of_mod_eq_two hn h]; linarith
  · rw [cast_takSnakeCount_of_mod_eq_three hn h]; linarith
  · rw [cast_takSnakeCount_of_mod_eq_four hn h]; linarith
  · rw [cast_takSnakeCount_of_mod_eq_five hn h]; linarith

end SnakeCount

section SnakeConstructionAndCard

/-- Periodic $6$-column snake band of height `h`: alternating vertical pillars at `x % 6 = 0`
(`2 ≤ y < h`) and `x % 6 = 3` (`y + 2 < h`) connected visually by $2$-cell diagonal tails at
`y ∈ {0, 1}` and `y ∈ {h - 2, h - 1}`. -/
def takSnakeBand (h x y : ℕ) : Prop :=
  (x % 6 = 0 ∧ 2 ≤ y ∧ y < h) ∨
    ((x % 6 = 1 ∨ x % 6 = 5) ∧ (y = 1 ∨ y + 1 = h)) ∨
    ((x % 6 = 2 ∨ x % 6 = 4) ∧ (y = 0 ∨ y + 2 = h)) ∨
    (x % 6 = 3 ∧ y + 2 < h)

/-- Definitional unfolding of `takSnakeBand`. -/
lemma takSnakeBand_def (h x y : ℕ) :
    takSnakeBand h x y =
      ((x % 6 = 0 ∧ 2 ≤ y ∧ y < h) ∨
        ((x % 6 = 1 ∨ x % 6 = 5) ∧ (y = 1 ∨ y + 1 = h)) ∨
        ((x % 6 = 2 ∨ x % 6 = 4) ∧ (y = 0 ∨ y + 2 = h)) ∨
        (x % 6 = 3 ∧ y + 2 < h)) := by
  rfl

/-- Coordinate characterization of `takSnakeBand`. -/
@[simp, grind =] theorem takSnakeBand_iff {h x y : ℕ} :
    takSnakeBand h x y ↔
      (x % 6 = 0 ∧ 2 ≤ y ∧ y < h) ∨
        ((x % 6 = 1 ∨ x % 6 = 5) ∧ (y = 1 ∨ y + 1 = h)) ∨
        ((x % 6 = 2 ∨ x % 6 = 4) ∧ (y = 0 ∨ y + 2 = h)) ∨
        (x % 6 = 3 ∧ y + 2 < h) := by
  rfl

/-- Decidability of `takSnakeBand`. -/
instance instDecidableTakSnakeBand (h x y : ℕ) : Decidable (takSnakeBand h x y) :=
  inferInstanceAs (Decidable
    ((x % 6 = 0 ∧ 2 ≤ y ∧ y < h) ∨
      ((x % 6 = 1 ∨ x % 6 = 5) ∧ (y = 1 ∨ y + 1 = h)) ∨
      ((x % 6 = 2 ∨ x % 6 = 4) ∧ (y = 0 ∨ y + 2 = h)) ∨
      (x % 6 = 3 ∧ y + 2 < h)))

/-- Cell membership predicate for the $n \times n$ **Snake Diagram** (`\ref{fig:snake diagram}`)
across all six residue classes of `n` modulo `6`. -/
def takSnakePred (n x y : ℕ) : Prop :=
  match n % 6 with
  | 1 | 4 => takSnakeBand n x y
  | 5 => if x = 0 then y + 2 < n else takSnakeBand n (x + 2) y
  | 3 =>
    if y = 0 then x + 2 < n
    else if n ≤ x + 2 then y = x
    else takSnakeBand (n - 1) (x + 3) (y - 1)
  | 2 =>
    if y = 0 then x + 2 < n
    else if y + 1 = n then 2 ≤ x
    else if x < 2 then y = x + 1
    else if n ≤ x + 2 then y + 1 = x
    else takSnakeBand (n - 2) (x + 4) (y - 1)
  | _ =>
    if y = 0 ∨ y + 1 = n then x + 2 < n
    else if n ≤ x + 2 then y + 1 = x
    else takSnakeBand (n - 2) x (y - 1)

/-- Definitional unfolding of `takSnakePred`. -/
lemma takSnakePred_def (n x y : ℕ) :
    takSnakePred n x y =
      match n % 6 with
      | 1 | 4 => takSnakeBand n x y
      | 5 => if x = 0 then y + 2 < n else takSnakeBand n (x + 2) y
      | 3 =>
        if y = 0 then x + 2 < n
        else if n ≤ x + 2 then y = x
        else takSnakeBand (n - 1) (x + 3) (y - 1)
      | 2 =>
        if y = 0 then x + 2 < n
        else if y + 1 = n then 2 ≤ x
        else if x < 2 then y = x + 1
        else if n ≤ x + 2 then y + 1 = x
        else takSnakeBand (n - 2) (x + 4) (y - 1)
      | _ =>
        if y = 0 ∨ y + 1 = n then x + 2 < n
        else if n ≤ x + 2 then y + 1 = x
        else takSnakeBand (n - 2) x (y - 1) := by
  rfl

/-- Decidability of `takSnakePred`. -/
instance instDecidableTakSnakePred (n x y : ℕ) : Decidable (takSnakePred n x y) := by
  rw [takSnakePred_def]
  split <;> infer_instance

/-- The $n \times n$ **Snake Diagram** token configuration (`\ref{fig:snake diagram}`) on
`Fin n × Fin n`. -/
def takSnake (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ takSnakePred n p.1.val p.2.val

/-- Definitional unfolding of `takSnake`. -/
lemma takSnake_def (n : ℕ) :
    takSnake n = Finset.univ.filter fun p ↦ takSnakePred n p.1.val p.2.val := by rfl

/-- Membership characterization for `takSnake`. -/
@[simp, grind =] theorem mem_takSnake_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ takSnake n ↔ takSnakePred n p.1.val p.2.val := by
  simp only [takSnake_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Specialization of `takSnakePred` when `n % 6 = 1`. -/
lemma takSnakePred_mod1 {n x y : ℕ} (h : n % 6 = 1) :
    takSnakePred n x y ↔ takSnakeBand n x y := by rw [takSnakePred_def, h]; rfl

/-- Specialization of `takSnakePred` when `n % 6 = 4`. -/
lemma takSnakePred_mod4 {n x y : ℕ} (h : n % 6 = 4) :
    takSnakePred n x y ↔ takSnakeBand n x y := by rw [takSnakePred_def, h]; rfl

/-- Specialization of `takSnakePred` when `n % 6 = 5`. -/
lemma takSnakePred_mod5 {n x y : ℕ} (h : n % 6 = 5) :
    takSnakePred n x y ↔ if x = 0 then y + 2 < n else takSnakeBand n (x + 2) y := by
  rw [takSnakePred_def, h]; rfl

/-- Specialization of `takSnakePred` when `n % 6 = 3`. -/
lemma takSnakePred_mod3 {n x y : ℕ} (h : n % 6 = 3) :
    takSnakePred n x y ↔
      if y = 0 then x + 2 < n
      else if n ≤ x + 2 then y = x
      else takSnakeBand (n - 1) (x + 3) (y - 1) := by
  rw [takSnakePred_def, h]; rfl

/-- Specialization of `takSnakePred` when `n % 6 = 2`. -/
lemma takSnakePred_mod2 {n x y : ℕ} (h : n % 6 = 2) :
    takSnakePred n x y ↔
      if y = 0 then x + 2 < n
      else if y + 1 = n then 2 ≤ x
      else if x < 2 then y = x + 1
      else if n ≤ x + 2 then y + 1 = x
      else takSnakeBand (n - 2) (x + 4) (y - 1) := by
  rw [takSnakePred_def, h]; rfl

/-- Specialization of `takSnakePred` when `n % 6 = 0`. -/
lemma takSnakePred_mod0 {n x y : ℕ} (h : n % 6 = 0) :
    takSnakePred n x y ↔
      if y = 0 ∨ y + 1 = n then x + 2 < n
      else if n ≤ x + 2 then y + 1 = x
      else takSnakeBand (n - 2) x (y - 1) := by
  rw [takSnakePred_def, h]; rfl

/-- Column specialization of `takSnakeBand` at `x % 6 = 0`. -/
lemma takSnakeBand_of_mod0 {h x y : ℕ} (hx : x % 6 = 0) :
    takSnakeBand h x y ↔ 2 ≤ y ∧ y < h := by rw [takSnakeBand_iff]; omega

/-- Column specialization of `takSnakeBand` at `x % 6 ∈ {1, 5}`. -/
lemma takSnakeBand_of_mod15 {h x y : ℕ} (hx : x % 6 = 1 ∨ x % 6 = 5) :
    takSnakeBand h x y ↔ y = 1 ∨ y + 1 = h := by rw [takSnakeBand_iff]; omega

/-- Column specialization of `takSnakeBand` at `x % 6 ∈ {2, 4}`. -/
lemma takSnakeBand_of_mod24 {h x y : ℕ} (hx : x % 6 = 2 ∨ x % 6 = 4) :
    takSnakeBand h x y ↔ y = 0 ∨ y + 2 = h := by rw [takSnakeBand_iff]; omega

/-- Column specialization of `takSnakeBand` at `x % 6 = 3`. -/
lemma takSnakeBand_of_mod3 {h x y : ℕ} (hx : x % 6 = 3) :
    takSnakeBand h x y ↔ y + 2 < h := by rw [takSnakeBand_iff]; omega

private lemma card_filter_prod_eq_sum_cols {n : ℕ} (P : ℕ → ℕ → Prop)
    [∀ x y, Decidable (P x y)] :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ P p.1.val p.2.val).card =
      ∑ x ∈ Finset.range n, (Finset.univ.filter fun y : Fin n ↦ P x y.val).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n ↦ p.1.val)
    (t := Finset.range n) (fun p _ ↦ Finset.mem_range.mpr p.1.isLt)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxn : x < n := Finset.mem_range.mp hx
  have hmap : ({p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ P p.1.val p.2.val) |
      p.1.val = x}) =
      (Finset.univ.filter fun y : Fin n ↦ P x y.val).map
        ⟨fun y ↦ (⟨x, hxn⟩, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun ⟨hp, ha⟩ ↦ ⟨b, ha ▸ hp, Prod.ext (Fin.ext ha.symm) rfl⟩, ?_⟩
    rintro ⟨y, hy, h⟩
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    have ha' : a.val = x := (Fin.ext_iff.mp ha).symm
    exact ⟨ha' ▸ (hb ▸ hy), ha'⟩
  rw [hmap, Finset.card_map]

private lemma card_filter_eq_one {n a : ℕ} (ha : a < n) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ y < n, Q y ↔ y = a) :
    (Finset.univ.filter fun y : Fin n ↦ Q y.val).card = 1 := by
  have heq : (Finset.univ.filter fun y : Fin n ↦ Q y.val) = {⟨a, ha⟩} := by
    ext y; simp [hQ y.1 y.2, Fin.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma card_filter_eq_two {n a b : ℕ} (hab : a < b) (hb : b < n) (Q : ℕ → Prop)
    [DecidablePred Q] (hQ : ∀ y < n, Q y ↔ y = a ∨ y = b) :
    (Finset.univ.filter fun y : Fin n ↦ Q y.val).card = 2 := by
  have heq : (Finset.univ.filter fun y : Fin n ↦ Q y.val) = {⟨a, by omega⟩, ⟨b, hb⟩} := by
    ext y; simp [hQ y.1 y.2, Fin.ext_iff]
  rw [heq, Finset.card_pair (fun h ↦ by have := Fin.ext_iff.mp h; dsimp only at this; omega)]

private lemma card_filter_eq_three {n a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < n)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ y < n, Q y ↔ y = a ∨ y = b ∨ y = c) :
    (Finset.univ.filter fun y : Fin n ↦ Q y.val).card = 3 := by
  have heq : (Finset.univ.filter fun y : Fin n ↦ Q y.val) =
      insert (⟨a, by omega⟩ : Fin n) {⟨b, by omega⟩, ⟨c, hc⟩} := by
    ext y; simp [hQ y.1 y.2, Fin.ext_iff]
  rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (fun h ↦ by have := Fin.ext_iff.mp h; dsimp only at this; omega)]

private lemma card_filter_eq_four {n a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < n) (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ y < n, Q y ↔ y = a ∨ y = b ∨ y = c ∨ y = d) :
    (Finset.univ.filter fun y : Fin n ↦ Q y.val).card = 4 := by
  have heq : (Finset.univ.filter fun y : Fin n ↦ Q y.val) =
      insert (⟨a, by omega⟩ : Fin n) (insert ⟨b, by omega⟩ {⟨c, by omega⟩, ⟨d, hd⟩}) := by
    ext y; simp [hQ y.1 y.2, Fin.ext_iff]
  rw [heq, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
    Finset.card_pair (fun h ↦ by have := Fin.ext_iff.mp h; dsimp only at this; omega)]

private lemma card_filter_eq_sub_two {n a b : ℕ} (hab : a < b) (hb : b < n) (Q : ℕ → Prop)
    [DecidablePred Q] (hQ : ∀ y < n, ¬ Q y ↔ y = a ∨ y = b) :
    (Finset.univ.filter fun y : Fin n ↦ Q y.val).card = n - 2 := by
  have hdisj : Disjoint (Finset.univ.filter fun y : Fin n ↦ Q y.val)
      (Finset.univ.filter fun y : Fin n ↦ ¬ Q y.val) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : (Finset.univ.filter fun y : Fin n ↦ Q y.val) ∪
      (Finset.univ.filter fun y : Fin n ↦ ¬ Q y.val) = Finset.univ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hsum : (Finset.univ.filter fun y : Fin n ↦ Q y.val).card +
      (Finset.univ.filter fun y : Fin n ↦ ¬ Q y.val).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have hneg := card_filter_eq_two hab hb (fun y ↦ ¬ Q y) hQ
  omega

private lemma sum_range_three_mul (k C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j < k, f (3 * j) + f (3 * j + 1) + f (3 * j + 2) = C) :
    ∑ x ∈ Finset.range (3 * k), f x = C * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun j hj ↦ hf j (by omega)), Nat.mul_succ]
    have hk := hf k (by omega)
    omega

private lemma sum_range_succ_shift (m : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.range (m + 1), f x = f 0 + ∑ x ∈ Finset.range m, f (x + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; omega

private lemma card_col_takSnakeBand {n z : ℕ} (hn : 6 ≤ n) :
    (Finset.univ.filter fun y : Fin n ↦ takSnakeBand n z y.val).card =
      if z % 3 = 0 then n - 2 else 2 := by
  rcases (by omega :
      z % 6 = 0 ∨ (z % 6 = 1 ∨ z % 6 = 5) ∨ (z % 6 = 2 ∨ z % 6 = 4) ∨ z % 6 = 3) with
    hz | hz | hz | hz
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    exact card_filter_eq_sub_two (a := 0) (b := 1) (by omega) (by omega) _
      fun y hy ↦ by rw [takSnakeBand_iff]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact card_filter_eq_two (a := 1) (b := n - 1) (by omega) (by omega) _
      fun y hy ↦ by rw [takSnakeBand_iff]; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact card_filter_eq_two (a := 0) (b := n - 2) (by omega) (by omega) _
      fun y hy ↦ by rw [takSnakeBand_iff]; omega
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    exact card_filter_eq_sub_two (a := n - 2) (b := n - 1) (by omega) (by omega) _
      fun y hy ↦ by rw [takSnakeBand_iff]; omega

private lemma sum_band_cols_add_four {n k s : ℕ} (hn : 6 ≤ n) (hs : s % 3 = 0) :
    (∑ x ∈ Finset.range (3 * k + 4),
      (Finset.univ.filter fun y : Fin n ↦ takSnakeBand n (x + s) y.val).card) =
      2 * n + (n + 2) * k := by
  have hcol : ∀ x, (Finset.univ.filter fun y : Fin n ↦ takSnakeBand n (x + s) y.val).card =
      if x % 3 = 0 then n - 2 else 2 := fun x ↦ by
    rw [card_col_takSnakeBand hn]
    have hmod : (x + s) % 3 = x % 3 := by omega
    rw [hmod]
  simp_rw [hcol]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    sum_range_three_mul k (n + 2) _ (fun j _ ↦ by split_ifs <;> omega)]
  split_ifs <;> omega

/-- For every `6 ≤ n`, the number of tokens in `takSnake n` equals `takSnakeCount n`. -/
theorem card_takSnake {n : ℕ} (hn : 6 ≤ n) : (takSnake n).card = takSnakeCount n := by
  rw [takSnake_def, card_filter_prod_eq_sum_cols]
  rcases (by omega :
      n % 6 = 1 ∨ n % 6 = 4 ∨ n % 6 = 5 ∨ n % 6 = 3 ∨ n % 6 = 2 ∨ n % 6 = 0) with
    hr | hr | hr | hr | hr | hr
  · rw [takSnakeCount_of_mod_eq_one hr]
    simp_rw [takSnakePred_mod1 hr]
    have hnk : Finset.range n = Finset.range (3 * ((n - 4) / 3) + 4) :=
      congrArg Finset.range (by omega)
    rw [hnk]
    simpa only [Nat.add_zero] using sum_band_cols_add_four hn (k := (n - 4) / 3) (s := 0) (by omega)
  · rw [takSnakeCount_of_mod_eq_four hr]
    simp_rw [takSnakePred_mod4 hr]
    have hnk : Finset.range n = Finset.range (3 * ((n - 4) / 3) + 4) :=
      congrArg Finset.range (by omega)
    rw [hnk]
    simpa only [Nat.add_zero] using sum_band_cols_add_four hn (k := (n - 4) / 3) (s := 0) (by omega)
  · rw [takSnakeCount_of_mod_eq_five hr]
    have hnk : Finset.range n = Finset.range ((3 * ((n - 5) / 3) + 4) + 1) :=
      congrArg Finset.range (by omega)
    rw [hnk, sum_range_succ_shift]
    have hc0 : (Finset.univ.filter fun y : Fin n ↦ takSnakePred n 0 y.val).card = n - 2 :=
      card_filter_eq_sub_two (a := n - 2) (b := n - 1) (by omega) (by omega) _
        fun y hy ↦ by rw [takSnakePred_mod5 hr]; split_ifs <;> omega
    have hcs : ∀ x, (Finset.univ.filter fun y : Fin n ↦ takSnakePred n (x + 1) y.val).card =
        (Finset.univ.filter fun y : Fin n ↦ takSnakeBand n (x + 3) y.val).card := fun x ↦ by
      refine congrArg Finset.card (Finset.filter_congr fun y _ ↦ ?_)
      rw [takSnakePred_mod5 hr, ite_eq_right_iff.mpr (by omega)]
    simp_rw [hc0, hcs]
    rw [sum_band_cols_add_four hn (k := (n - 5) / 3) (s := 3) (by omega)]
    omega
  · rw [takSnakeCount_of_mod_eq_three hr]
    have hcol : ∀ x < n - 2, (Finset.univ.filter fun y : Fin n ↦ takSnakePred n x y.val).card =
        if x % 3 = 0 then n - 2 else 3 := fun x hx ↦ by
      rcases (by omega :
          x % 6 = 0 ∨ (x % 6 = 1 ∨ x % 6 = 5) ∨ (x % 6 = 2 ∨ x % 6 = 4) ∨ x % 6 = 3) with
        hm | hm | hm | hm
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        exact card_filter_eq_sub_two (a := n - 2) (b := n - 1) (by omega) (by omega) _ fun y hy ↦ by
          have hm3 : (x + 3) % 6 = 3 := by omega
          rw [takSnakePred_mod3 hr]; simp only [takSnakeBand_of_mod3 hm3]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact card_filter_eq_three (a := 0) (b := 1) (c := n - 2) (by omega) (by omega) (by omega)
          _ fun y hy ↦ by
          have hm24 : (x + 3) % 6 = 2 ∨ (x + 3) % 6 = 4 := by omega
          rw [takSnakePred_mod3 hr]; simp only [takSnakeBand_of_mod24 hm24]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact card_filter_eq_three (a := 0) (b := 2) (c := n - 1) (by omega) (by omega) (by omega)
          _ fun y hy ↦ by
          have hm15 : (x + 3) % 6 = 1 ∨ (x + 3) % 6 = 5 := by omega
          rw [takSnakePred_mod3 hr]; simp only [takSnakeBand_of_mod15 hm15]; split_ifs <;> omega
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        exact card_filter_eq_sub_two (a := 1) (b := 2) (by omega) (by omega) _ fun y hy ↦ by
          have hm0 : (x + 3) % 6 = 0 := by omega
          rw [takSnakePred_mod3 hr]; simp only [takSnakeBand_of_mod0 hm0]; split_ifs <;> omega
    have hc_end : ∀ x, n - 2 ≤ x → x < n →
        (Finset.univ.filter fun y : Fin n ↦ takSnakePred n x y.val).card = 1 := fun x hx1 hx2 ↦
      card_filter_eq_one (a := x) hx2 _ fun y hy ↦ by
        rw [takSnakePred_mod3 hr]; split_ifs <;> omega
    let k := (n - 3) / 3
    have hnk_eq : n = 3 * k + 3 := by omega
    have hnk : Finset.range n = Finset.range (3 * k + 3) := congrArg Finset.range hnk_eq
    rw [hnk, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_three_mul k (n + 4) _ (fun j hj ↦ by
        rw [hcol _ (by omega), hcol _ (by omega), hcol _ (by omega)]; split_ifs <;> omega),
      hcol (3 * k) (by omega), hc_end (3 * k + 1) (by omega) (by omega),
      hc_end (3 * k + 2) (by omega) (by omega)]
    have h3k : (3 * k) % 3 = 0 := by omega
    have hk_def : (n - 3) / 3 = k := rfl
    have hsub1 : n - 1 + 1 = n := by omega
    have hsub2 : n - 2 + 2 = n := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h3k h, hk_def]
    nlinarith
  · rw [takSnakeCount_of_mod_eq_two hr]
    have hc0 : (Finset.univ.filter fun y : Fin n ↦ takSnakePred n 0 y.val).card = 2 :=
      card_filter_eq_two (a := 0) (b := 1) (by omega) (by omega) _ fun y hy ↦ by
        rw [takSnakePred_mod2 hr]; split_ifs <;> omega
    have hc1 : (Finset.univ.filter fun y : Fin n ↦ takSnakePred n 1 y.val).card = 2 :=
      card_filter_eq_two (a := 0) (b := 2) (by omega) (by omega) _ fun y hy ↦ by
        rw [takSnakePred_mod2 hr]; split_ifs <;> omega
    have hcol : ∀ x, 2 ≤ x → x < n - 2 →
        (Finset.univ.filter fun y : Fin n ↦ takSnakePred n x y.val).card =
          if (x - 2) % 3 = 0 then n - 2 else 4 := fun x hx1 hx2 ↦ by
      rcases (by omega :
          (x + 4) % 6 = 0 ∨ ((x + 4) % 6 = 1 ∨ (x + 4) % 6 = 5) ∨
            ((x + 4) % 6 = 2 ∨ (x + 4) % 6 = 4) ∨ (x + 4) % 6 = 3) with
        hm | hm | hm | hm
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        exact card_filter_eq_sub_two (a := 1) (b := 2) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod2 hr]; simp only [takSnakeBand_of_mod0 hm]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact card_filter_eq_four (a := 0) (b := 2) (c := n - 2) (d := n - 1)
          (by omega) (by omega) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod2 hr]; simp only [takSnakeBand_of_mod15 hm]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact card_filter_eq_four (a := 0) (b := 1) (c := n - 3) (d := n - 1)
          (by omega) (by omega) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod2 hr]; simp only [takSnakeBand_of_mod24 hm]; split_ifs <;> omega
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        exact card_filter_eq_sub_two (a := n - 3) (b := n - 2) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod2 hr]; simp only [takSnakeBand_of_mod3 hm]; split_ifs <;> omega
    have hc_end : ∀ x, n - 2 ≤ x → x < n →
        (Finset.univ.filter fun y : Fin n ↦ takSnakePred n x y.val).card = 2 := fun x hx1 hx2 ↦
      card_filter_eq_two (a := x - 1) (b := n - 1) (by omega) (by omega) _ fun y hy ↦ by
        rw [takSnakePred_mod2 hr]; split_ifs <;> omega
    let m := (n - 5) / 3
    have hm_n : n = ((3 * m + 3) + 1) + 1 := by omega
    have hnk : Finset.range n = Finset.range (((3 * m + 3) + 1) + 1) := congrArg Finset.range hm_n
    rw [hnk, sum_range_succ_shift, sum_range_succ_shift, hc0, hc1,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_three_mul m (n + 6) _ (fun j hj ↦ by
        rw [hcol _ (by omega) (by omega), hcol _ (by omega) (by omega),
          hcol _ (by omega) (by omega)]
        split_ifs <;> omega),
      hcol (3 * m + 2) (by omega) (by omega),
      hc_end (3 * m + 3) (by omega) (by omega), hc_end (3 * m + 4) (by omega) (by omega)]
    have hm_eq : (n - 2) / 3 = m + 1 := by omega
    have hsub2 : n - 2 + 2 = n := by omega
    have h3m : (3 * m + 2 - 2) % 3 = 0 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h3m h, hm_eq]
    nlinarith
  · rw [takSnakeCount_of_mod_eq_zero hr]
    have hcol : ∀ x < n - 2, (Finset.univ.filter fun y : Fin n ↦ takSnakePred n x y.val).card =
        if x % 3 = 0 then n - 2 else 4 := fun x hx ↦ by
      rcases (by omega :
          x % 6 = 0 ∨ (x % 6 = 1 ∨ x % 6 = 5) ∨ (x % 6 = 2 ∨ x % 6 = 4) ∨ x % 6 = 3) with
        hm | hm | hm | hm
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        exact card_filter_eq_sub_two (a := 1) (b := 2) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod0 hr]; simp only [takSnakeBand_of_mod0 hm]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact card_filter_eq_four (a := 0) (b := 2) (c := n - 2) (d := n - 1)
          (by omega) (by omega) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod0 hr]; simp only [takSnakeBand_of_mod15 hm]; split_ifs <;> omega
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
        exact card_filter_eq_four (a := 0) (b := 1) (c := n - 3) (d := n - 1)
          (by omega) (by omega) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod0 hr]; simp only [takSnakeBand_of_mod24 hm]; split_ifs <;> omega
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
        exact card_filter_eq_sub_two (a := n - 3) (b := n - 2) (by omega) (by omega) _ fun y hy ↦ by
          rw [takSnakePred_mod0 hr]; simp only [takSnakeBand_of_mod3 hm]; split_ifs <;> omega
    have hc_end : ∀ x, n - 2 ≤ x → x < n →
        (Finset.univ.filter fun y : Fin n ↦ takSnakePred n x y.val).card = 1 := fun x hx1 hx2 ↦
      card_filter_eq_one (a := x - 1) (by omega) _ fun y hy ↦ by
        rw [takSnakePred_mod0 hr]; split_ifs <;> omega
    let k := (n - 3) / 3
    have hnk_eq : n = 3 * k + 3 := by omega
    have hnk : Finset.range n = Finset.range (3 * k + 3) := congrArg Finset.range hnk_eq
    rw [hnk, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_three_mul k (n + 6) _ (fun j hj ↦ by
        rw [hcol _ (by omega), hcol _ (by omega), hcol _ (by omega)]; split_ifs <;> omega),
      hcol (3 * k) (by omega), hc_end (3 * k + 1) (by omega) (by omega),
      hc_end (3 * k + 2) (by omega) (by omega)]
    have h3k : (3 * k) % 3 = 0 := by omega
    have hk_def : (n - 3) / 3 = k := rfl
    have hsub2 : n - 2 + 2 = n := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h3k h, hk_def]
    nlinarith

end SnakeConstructionAndCard

section SnakeBarrier

private def outsideCount {α : Type*} [DecidableEq α] (S : Finset α) : List α → ℕ
  | [] => 0
  | x :: xs => (if x ∈ S then 0 else 1) + outsideCount S xs

private lemma outsideCount_eq_zero {α : Type*} [DecidableEq α] (S : Finset α) :
    ∀ {l : List α}, (∀ z ∈ l, z ∈ S) → outsideCount S l = 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [outsideCount, h x (.head _), ↓reduceIte, Nat.zero_add]
    exact outsideCount_eq_zero S (fun z hz ↦ h z (List.mem_cons_of_mem x hz))

private lemma outsideCount_le_one_of_nodup {α : Type*} [DecidableEq α] (S : Finset α) (p : α) :
    ∀ {l : List α}, l.Nodup → (∀ z ∈ l, z ∈ insert p S) → outsideCount S l ≤ 1
  | [], _, _ => Nat.zero_le 1
  | x :: xs, hnd, hmem => by
    obtain ⟨hx_xs, hnd_xs⟩ := List.nodup_cons.mp hnd
    have hxs_mem : ∀ z ∈ xs, z ∈ insert p S := fun z hz ↦ hmem z (List.mem_cons_of_mem x hz)
    simp only [outsideCount]
    by_cases hxS : x ∈ S
    · simp only [hxS, ↓reduceIte, Nat.zero_add]
      exact outsideCount_le_one_of_nodup S p hnd_xs hxs_mem
    · simp only [hxS, ↓reduceIte]
      have hxp : x = p :=
        (Finset.mem_insert.mp (hmem x (.head _))).resolve_right hxS
      have hxs_S : ∀ z ∈ xs, z ∈ S := fun z hz ↦
        (Finset.mem_insert.mp (hxs_mem z hz)).resolve_left fun hzp ↦ hx_xs (hxp.trans hzp.symm ▸ hz)
      rw [outsideCount_eq_zero S hxs_S]

private lemma barrier_walk_le {n : ℕ} (S : Finset (Fin n × Fin n)) (d : Fin n × Fin n → ℕ)
    (hstep : ∀ u v : Fin n × Fin n, (rectGridGraph n n).Adj u v →
      d v ≤ d u + if v ∈ S then 0 else 1)
    {a b : Fin n × Fin n} (w : (rectGridGraph n n).Walk a b) :
    d b + (if a ∈ S then 0 else 1) ≤ d a + outsideCount S w.support := by
  induction w with
  | nil => simp [outsideCount]
  | @cons a y b hay rest ih =>
    have h1 := hstep a y hay
    rw [SimpleGraph.Walk.support_cons]
    simp only [outsideCount]
    omega

private lemma not_isTakVertWin_insert_of_barrier {n : ℕ} {S : Finset (Fin n × Fin n)}
    (d : Fin n × Fin n → ℕ)
    (hstart : ∀ u : Fin n × Fin n, u.2.val = 0 → d u ≤ if u ∈ S then 0 else 1)
    (hstep : ∀ u v : Fin n × Fin n, (rectGridGraph n n).Adj u v →
      d v ≤ d u + if v ∈ S then 0 else 1)
    (hend : ∀ v : Fin n × Fin n, v.2.val = n - 1 → 2 ≤ d v)
    (p : Fin n × Fin n) : ¬ IsTakVertWin n (insert p S) := by
  intro hwin
  obtain ⟨u, v, hu0, hvn, w, hpath, hw⟩ := isTakVertWin_iff_exists_isPath.mp hwin
  have h1 := hend v hvn
  have h2 := barrier_walk_le S d hstep w
  have h3 := hstart u hu0
  have h5 := outsideCount_le_one_of_nodup S p hpath.support_nodup hw
  omega

/-- Vertex-cost barrier criterion ruling out a horizontal Tak win after adding one cell `p`. -/
theorem not_isTakHorizWin_insert_of_barrier {n : ℕ} {S : Finset (Fin n × Fin n)}
    (d : Fin n × Fin n → ℕ)
    (hstart : ∀ u : Fin n × Fin n, u.1.val = 0 → d u ≤ if u ∈ S then 0 else 1)
    (hstep : ∀ u v : Fin n × Fin n, (rectGridGraph n n).Adj u v →
      d v ≤ d u + if v ∈ S then 0 else 1)
    (hend : ∀ v : Fin n × Fin n, v.1.val = n - 1 → 2 ≤ d v)
    (p : Fin n × Fin n) : ¬ IsTakHorizWin n (insert p S) := by
  intro hwin
  obtain ⟨u, v, hu0, hvn, w, hpath, hw⟩ := isTakHorizWin_iff_exists_isPath.mp hwin
  have h1 := hend v hvn
  have h2 := barrier_walk_le S d hstep w
  have h3 := hstart u hu0
  have h5 := outsideCount_le_one_of_nodup S p hpath.support_nodup hw
  omega

private lemma ite_prop_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then 0 else 1) = if Q then 0 else 1 :=
  ite_congr (propext h) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma ite_pos_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hc ↦ absurd h hc

private lemma ite_neg_val {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private lemma ite_mem_takSnake {n : ℕ} (u : Fin n × Fin n) :
    (if u ∈ takSnake n then 0 else 1) = if takSnakePred n u.1.val u.2.val then 0 else 1 :=
  ite_prop_congr mem_takSnake_iff

private def snakeBarBand (h x y : ℕ) : ℕ :=
  if x % 6 = 3 then
    if y + 2 < h then 0 else if y + 2 = h then 1 else 2
  else if x % 6 = 2 ∨ x % 6 = 4 then
    if y = 0 then 0 else if y + 1 < h then 1 else 2
  else if x % 6 = 1 ∨ x % 6 = 5 then
    if y ≤ 1 then 1 else 2
  else
    if y = 0 then 1 else 2

private lemma snakeBarBand_of_mod3 {h x y : ℕ} (hx : x % 6 = 3) :
    snakeBarBand h x y = if y + 2 < h then 0 else if y + 2 = h then 1 else 2 := by
  rw [snakeBarBand, ite_pos_val hx]

private lemma snakeBarBand_of_mod24 {h x y : ℕ} (hx : x % 6 = 2 ∨ x % 6 = 4) :
    snakeBarBand h x y = if y = 0 then 0 else if y + 1 < h then 1 else 2 := by
  rw [snakeBarBand, ite_neg_val (by omega), ite_pos_val hx]

private lemma snakeBarBand_of_mod15 {h x y : ℕ} (hx : x % 6 = 1 ∨ x % 6 = 5) :
    snakeBarBand h x y = if y ≤ 1 then 1 else 2 := by
  rw [snakeBarBand, ite_neg_val (by omega), ite_neg_val (by omega), ite_pos_val hx]

private lemma snakeBarBand_of_mod0 {h x y : ℕ} (hx : x % 6 = 0) :
    snakeBarBand h x y = if y = 0 then 1 else 2 := by
  rw [snakeBarBand, ite_neg_val (by omega), ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma snakeBarBand_le_two (h x y : ℕ) : snakeBarBand h x y ≤ 2 := by
  rcases (by omega :
      x % 6 = 0 ∨ (x % 6 = 1 ∨ x % 6 = 5) ∨ (x % 6 = 2 ∨ x % 6 = 4) ∨ x % 6 = 3) with
    hx | hx | hx | hx
  · rw [snakeBarBand_of_mod0 hx]; split_ifs <;> omega
  · rw [snakeBarBand_of_mod15 hx]; split_ifs <;> omega
  · rw [snakeBarBand_of_mod24 hx]; split_ifs <;> omega
  · rw [snakeBarBand_of_mod3 hx]; split_ifs <;> omega

private lemma snakeBarBand_zero {h z : ℕ} (hh : 4 ≤ h) :
    snakeBarBand h z 0 ≤ if takSnakeBand h z 0 then 0 else 1 := by
  rcases (by omega :
      z % 6 = 0 ∨ (z % 6 = 1 ∨ z % 6 = 5) ∨ (z % 6 = 2 ∨ z % 6 = 4) ∨ z % 6 = 3) with
    hz | hz | hz | hz
  · rw [snakeBarBand_of_mod0 hz, ite_prop_congr (takSnakeBand_of_mod0 hz),
      ite_pos_val rfl, ite_neg_val (by omega)]
  · rw [snakeBarBand_of_mod15 hz, ite_prop_congr (takSnakeBand_of_mod15 hz),
      ite_pos_val (by omega), ite_neg_val (by omega)]
  · rw [snakeBarBand_of_mod24 hz, ite_prop_congr (takSnakeBand_of_mod24 hz),
      ite_pos_val rfl, ite_pos_val (.inl rfl)]
  · rw [snakeBarBand_of_mod3 hz, ite_prop_congr (takSnakeBand_of_mod3 hz),
      ite_pos_val (by omega), ite_pos_val (by omega)]

private lemma snakeBarBand_top {h z y : ℕ} (hh : 4 ≤ h) (hy : y + 1 = h) :
    2 ≤ snakeBarBand h z y := by
  rcases (by omega :
      z % 6 = 0 ∨ (z % 6 = 1 ∨ z % 6 = 5) ∨ (z % 6 = 2 ∨ z % 6 = 4) ∨ z % 6 = 3) with
    hz | hz | hz | hz
  · rw [snakeBarBand_of_mod0 hz, ite_neg_val (by omega)]
  · rw [snakeBarBand_of_mod15 hz, ite_neg_val (by omega)]
  · rw [snakeBarBand_of_mod24 hz, ite_neg_val (by omega), ite_neg_val (by omega)]
  · rw [snakeBarBand_of_mod3 hz, ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma snakeBarBand_step {h ux uy vx vy : ℕ} (hh : 4 ≤ h) (huy : uy < h) (hvy : vy < h)
    (hadj : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    snakeBarBand h vx vy ≤ snakeBarBand h ux uy + if takSnakeBand h vx vy then 0 else 1 := by
  rcases hadj with ⟨rfl, huyv⟩ | ⟨rfl, huxv⟩
  · rcases (by omega :
        ux % 6 = 0 ∨ (ux % 6 = 1 ∨ ux % 6 = 5) ∨ (ux % 6 = 2 ∨ ux % 6 = 4) ∨ ux % 6 = 3) with
      hx | hx | hx | hx
    · rw [snakeBarBand_of_mod0 hx, snakeBarBand_of_mod0 hx,
        ite_prop_congr (takSnakeBand_of_mod0 hx)]; split_ifs <;> omega
    · rw [snakeBarBand_of_mod15 hx, snakeBarBand_of_mod15 hx,
        ite_prop_congr (takSnakeBand_of_mod15 hx)]; split_ifs <;> omega
    · rw [snakeBarBand_of_mod24 hx, snakeBarBand_of_mod24 hx,
        ite_prop_congr (takSnakeBand_of_mod24 hx)]; split_ifs <;> omega
    · rw [snakeBarBand_of_mod3 hx, snakeBarBand_of_mod3 hx,
        ite_prop_congr (takSnakeBand_of_mod3 hx)]; split_ifs <;> omega
  · rcases (by omega :
        vx % 6 = 0 ∨ (vx % 6 = 1 ∨ vx % 6 = 5) ∨ (vx % 6 = 2 ∨ vx % 6 = 4) ∨ vx % 6 = 3) with
      hvx | hvx | hvx | hvx <;>
    rcases (by omega :
        ux % 6 = 0 ∨ (ux % 6 = 1 ∨ ux % 6 = 5) ∨ (ux % 6 = 2 ∨ ux % 6 = 4) ∨ ux % 6 = 3) with
      hux | hux | hux | hux
    · omega
    · rw [snakeBarBand_of_mod0 hvx, snakeBarBand_of_mod15 hux,
        ite_prop_congr (takSnakeBand_of_mod0 hvx)]; split_ifs <;> omega
    · omega
    · omega
    · rw [snakeBarBand_of_mod15 hvx, snakeBarBand_of_mod0 hux,
        ite_prop_congr (takSnakeBand_of_mod15 hvx)]; split_ifs <;> omega
    · omega
    · rw [snakeBarBand_of_mod15 hvx, snakeBarBand_of_mod24 hux,
        ite_prop_congr (takSnakeBand_of_mod15 hvx)]; split_ifs <;> omega
    · omega
    · omega
    · rw [snakeBarBand_of_mod24 hvx, snakeBarBand_of_mod15 hux,
        ite_prop_congr (takSnakeBand_of_mod24 hvx)]; split_ifs <;> omega
    · omega
    · rw [snakeBarBand_of_mod24 hvx, snakeBarBand_of_mod3 hux,
        ite_prop_congr (takSnakeBand_of_mod24 hvx)]; split_ifs <;> omega
    · omega
    · omega
    · rw [snakeBarBand_of_mod3 hvx, snakeBarBand_of_mod24 hux,
        ite_prop_congr (takSnakeBand_of_mod3 hvx)]; split_ifs <;> omega
    · omega

private def snakeBarV (n x y : ℕ) : ℕ :=
  match n % 6 with
  | 1 | 4 => snakeBarBand n x y
  | 5 => snakeBarBand n (if x = 0 then 3 else x + 2) y
  | 3 =>
    if y = 0 then if x + 2 < n then 0 else 1
    else if x + 2 = n then if y + 2 ≤ n then 1 else 2
    else if x + 1 = n then 2
    else snakeBarBand (n - 1) (x + 3) (y - 1)
  | 2 =>
    if y = 0 then if x + 2 < n then 0 else 1
    else if y + 1 = n then 2
    else if x = 0 then if y = 1 then 0 else if y = 2 then 1 else 2
    else if x = 1 then if y ≤ 2 then 1 else 2
    else if x + 2 = n then if y + 3 ≤ n then 1 else 2
    else if x + 1 = n then 2
    else snakeBarBand (n - 2) (x + 4) (y - 1)
  | _ =>
    if y = 0 then if x + 2 < n then 0 else 1
    else if y + 1 = n then 2
    else if x + 2 = n then if y + 3 ≤ n then 1 else 2
    else if x + 1 = n then 2
    else snakeBarBand (n - 2) x (y - 1)

private lemma snakeBarV_mod1 {n x y : ℕ} (h : n % 6 = 1) :
    snakeBarV n x y = snakeBarBand n x y := by rw [snakeBarV, h]; rfl
private lemma snakeBarV_mod4 {n x y : ℕ} (h : n % 6 = 4) :
    snakeBarV n x y = snakeBarBand n x y := by rw [snakeBarV, h]; rfl
private lemma snakeBarV_mod5 {n x y : ℕ} (h : n % 6 = 5) :
    snakeBarV n x y = snakeBarBand n (if x = 0 then 3 else x + 2) y := by
  rw [snakeBarV, h]; rfl
private lemma snakeBarV_mod3 {n x y : ℕ} (h : n % 6 = 3) :
    snakeBarV n x y =
      if y = 0 then if x + 2 < n then 0 else 1
      else if x + 2 = n then if y + 2 ≤ n then 1 else 2
      else if x + 1 = n then 2
      else snakeBarBand (n - 1) (x + 3) (y - 1) := by rw [snakeBarV, h]; rfl
private lemma snakeBarV_mod2 {n x y : ℕ} (h : n % 6 = 2) :
    snakeBarV n x y =
      if y = 0 then if x + 2 < n then 0 else 1
      else if y + 1 = n then 2
      else if x = 0 then if y = 1 then 0 else if y = 2 then 1 else 2
      else if x = 1 then if y ≤ 2 then 1 else 2
      else if x + 2 = n then if y + 3 ≤ n then 1 else 2
      else if x + 1 = n then 2
      else snakeBarBand (n - 2) (x + 4) (y - 1) := by rw [snakeBarV, h]; rfl
private lemma snakeBarV_mod0 {n x y : ℕ} (h : n % 6 = 0) :
    snakeBarV n x y =
      if y = 0 then if x + 2 < n then 0 else 1
      else if y + 1 = n then 2
      else if x + 2 = n then if y + 3 ≤ n then 1 else 2
      else if x + 1 = n then 2
      else snakeBarBand (n - 2) x (y - 1) := by rw [snakeBarV, h]; rfl

private lemma snakeBarV_mod3_y0 {n x : ℕ} (hr : n % 6 = 3) :
    snakeBarV n x 0 = if x + 2 < n then 0 else 1 := by rw [snakeBarV_mod3 hr]; simp
private lemma snakeBarV_mod3_xm2 {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : x + 2 = n) :
    snakeBarV n x y = if y + 2 ≤ n then 1 else 2 := by
  rw [snakeBarV_mod3 hr, ite_neg_val hy, ite_pos_val hx]
private lemma snakeBarV_mod3_xm1 {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : x + 1 = n) :
    snakeBarV n x y = 2 := by
  rw [snakeBarV_mod3 hr, ite_neg_val hy, ite_neg_val (by omega), ite_pos_val hx]
private lemma snakeBarV_mod3_mid {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : x + 2 < n) :
    snakeBarV n x y = snakeBarBand (n - 1) (x + 3) (y - 1) := by
  rw [snakeBarV_mod3 hr, ite_neg_val hy, ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma snakeBarV_mod2_y0 {n x : ℕ} (hr : n % 6 = 2) :
    snakeBarV n x 0 = if x + 2 < n then 0 else 1 := by rw [snakeBarV_mod2 hr]; simp
private lemma snakeBarV_mod2_yn {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 = n) :
    snakeBarV n x y = 2 := by rw [snakeBarV_mod2 hr, ite_neg_val hy0, ite_pos_val hyn]
private lemma snakeBarV_mod2_x0 {n y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n) :
    snakeBarV n 0 y = if y = 1 then 0 else if y = 2 then 1 else 2 := by
  rw [snakeBarV_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_pos_val rfl]
private lemma snakeBarV_mod2_x1 {n y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n) :
    snakeBarV n 1 y = if y ≤ 2 then 1 else 2 := by
  rw [snakeBarV_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val one_ne_zero, ite_pos_val rfl]
private lemma snakeBarV_mod2_xm2 {n x y : ℕ} (hr : n % 6 = 2) (hn : 6 ≤ n) (hy0 : y ≠ 0)
    (hyn : y + 1 ≠ n) (hx : x + 2 = n) : snakeBarV n x y = if y + 3 ≤ n then 1 else 2 := by
  rw [snakeBarV_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_neg_val (by omega), ite_pos_val hx]
private lemma snakeBarV_mod2_xm1 {n x y : ℕ} (hr : n % 6 = 2) (hn : 6 ≤ n) (hy0 : y ≠ 0)
    (hyn : y + 1 ≠ n) (hx : x + 1 = n) : snakeBarV n x y = 2 := by
  rw [snakeBarV_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_neg_val (by omega), ite_neg_val (by omega), ite_pos_val hx]
private lemma snakeBarV_mod2_mid {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx0 : 2 ≤ x) (hx1 : x + 2 < n) :
    snakeBarV n x y = snakeBarBand (n - 2) (x + 4) (y - 1) := by
  rw [snakeBarV_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_neg_val (by omega), ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma snakeBarV_mod0_y0 {n x : ℕ} (hr : n % 6 = 0) :
    snakeBarV n x 0 = if x + 2 < n then 0 else 1 := by rw [snakeBarV_mod0 hr]; simp
private lemma snakeBarV_mod0_yn {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 = n) :
    snakeBarV n x y = 2 := by rw [snakeBarV_mod0 hr, ite_neg_val hy0, ite_pos_val hyn]
private lemma snakeBarV_mod0_xm2 {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x + 2 = n) : snakeBarV n x y = if y + 3 ≤ n then 1 else 2 := by
  rw [snakeBarV_mod0 hr, ite_neg_val hy0, ite_neg_val hyn, ite_pos_val hx]
private lemma snakeBarV_mod0_xm1 {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x + 1 = n) : snakeBarV n x y = 2 := by
  rw [snakeBarV_mod0 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega), ite_pos_val hx]
private lemma snakeBarV_mod0_mid {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x + 2 < n) : snakeBarV n x y = snakeBarBand (n - 2) x (y - 1) := by
  rw [snakeBarV_mod0 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_neg_val (by omega)]

private lemma snakeBarV_le_two {n x y : ℕ} (hn : 6 ≤ n) (hx : x < n) : snakeBarV n x y ≤ 2 := by
  rcases (by omega :
      n % 6 = 1 ∨ n % 6 = 4 ∨ n % 6 = 5 ∨ n % 6 = 3 ∨ n % 6 = 2 ∨ n % 6 = 0) with
    hr | hr | hr | hr | hr | hr
  · rw [snakeBarV_mod1 hr]; exact snakeBarBand_le_two _ _ _
  · rw [snakeBarV_mod4 hr]; exact snakeBarBand_le_two _ _ _
  · rw [snakeBarV_mod5 hr]; exact snakeBarBand_le_two _ _ _
  · by_cases hy0 : y = 0
    · subst hy0; rw [snakeBarV_mod3_y0 hr]; split_ifs <;> omega
    · rcases (by omega : x + 2 < n ∨ x + 2 = n ∨ x + 1 = n) with hxm | hxm | hxm
      · rw [snakeBarV_mod3_mid hr hy0 hxm]; exact snakeBarBand_le_two _ _ _
      · rw [snakeBarV_mod3_xm2 hr hy0 hxm]; split_ifs <;> omega
      · rw [snakeBarV_mod3_xm1 hr hy0 hxm]
  · by_cases hy0 : y = 0
    · subst hy0; rw [snakeBarV_mod2_y0 hr]; split_ifs <;> omega
    · by_cases hyn : y + 1 = n
      · rw [snakeBarV_mod2_yn hr hy0 hyn]
      · rcases (by omega : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 2 < n) ∨ x + 2 = n ∨ x + 1 = n) with
          rfl | rfl | ⟨hx0, hx1⟩ | hxm | hxm
        · rw [snakeBarV_mod2_x0 hr hy0 hyn]; split_ifs <;> omega
        · rw [snakeBarV_mod2_x1 hr hy0 hyn]; split_ifs <;> omega
        · rw [snakeBarV_mod2_mid hr hy0 hyn hx0 hx1]; exact snakeBarBand_le_two _ _ _
        · rw [snakeBarV_mod2_xm2 hr hn hy0 hyn hxm]; split_ifs <;> omega
        · rw [snakeBarV_mod2_xm1 hr hn hy0 hyn hxm]
  · by_cases hy0 : y = 0
    · subst hy0; rw [snakeBarV_mod0_y0 hr]; split_ifs <;> omega
    · by_cases hyn : y + 1 = n
      · rw [snakeBarV_mod0_yn hr hy0 hyn]
      · rcases (by omega : x + 2 < n ∨ x + 2 = n ∨ x + 1 = n) with hxm | hxm | hxm
        · rw [snakeBarV_mod0_mid hr hy0 hyn hxm]; exact snakeBarBand_le_two _ _ _
        · rw [snakeBarV_mod0_xm2 hr hy0 hyn hxm]; split_ifs <;> omega
        · rw [snakeBarV_mod0_xm1 hr hy0 hyn hxm]

private lemma takSnakePred_mod5_zero {n y : ℕ} (hr : n % 6 = 5) :
    takSnakePred n 0 y ↔ y + 2 < n := by rw [takSnakePred_mod5 hr, ite_pos_val rfl]
private lemma takSnakePred_mod5_pos {n x y : ℕ} (hr : n % 6 = 5) (hx : x ≠ 0) :
    takSnakePred n x y ↔ takSnakeBand n (x + 2) y := by rw [takSnakePred_mod5 hr, ite_neg_val hx]

private lemma takSnakePred_mod3_y0 {n x : ℕ} (hr : n % 6 = 3) :
    takSnakePred n x 0 ↔ x + 2 < n := by rw [takSnakePred_mod3 hr, ite_pos_val rfl]
private lemma takSnakePred_mod3_hi {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : n ≤ x + 2) :
    takSnakePred n x y ↔ y = x := by rw [takSnakePred_mod3 hr, ite_neg_val hy, ite_pos_val hx]
private lemma takSnakePred_mod3_mid {n x y : ℕ} (hr : n % 6 = 3) (hy : y ≠ 0) (hx : x + 2 < n) :
    takSnakePred n x y ↔ takSnakeBand (n - 1) (x + 3) (y - 1) := by
  rw [takSnakePred_mod3 hr, ite_neg_val hy, ite_neg_val (by omega)]

private lemma takSnakePred_mod2_y0 {n x : ℕ} (hr : n % 6 = 2) :
    takSnakePred n x 0 ↔ x + 2 < n := by rw [takSnakePred_mod2 hr, ite_pos_val rfl]
private lemma takSnakePred_mod2_yn {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 = n) :
    takSnakePred n x y ↔ 2 ≤ x := by rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_pos_val hyn]
private lemma takSnakePred_mod2_low {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x < 2) : takSnakePred n x y ↔ y = x + 1 := by
  rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_pos_val hx]
private lemma takSnakePred_mod2_hi {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx0 : 2 ≤ x) (hx1 : n ≤ x + 2) : takSnakePred n x y ↔ y + 1 = x := by
  rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_pos_val hx1]
private lemma takSnakePred_mod2_mid {n x y : ℕ} (hr : n % 6 = 2) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx0 : 2 ≤ x) (hx1 : x + 2 < n) :
    takSnakePred n x y ↔ takSnakeBand (n - 2) (x + 4) (y - 1) := by
  rw [takSnakePred_mod2 hr, ite_neg_val hy0, ite_neg_val hyn, ite_neg_val (by omega),
    ite_neg_val (by omega)]

private lemma takSnakePred_mod0_edge {n x y : ℕ} (hr : n % 6 = 0) (hy : y = 0 ∨ y + 1 = n) :
    takSnakePred n x y ↔ x + 2 < n := by rw [takSnakePred_mod0 hr, ite_pos_val hy]
private lemma takSnakePred_mod0_hi {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : n ≤ x + 2) : takSnakePred n x y ↔ y + 1 = x := by
  rw [takSnakePred_mod0 hr, ite_neg_val (by omega), ite_pos_val hx]
private lemma takSnakePred_mod0_mid {n x y : ℕ} (hr : n % 6 = 0) (hy0 : y ≠ 0) (hyn : y + 1 ≠ n)
    (hx : x + 2 < n) : takSnakePred n x y ↔ takSnakeBand (n - 2) x (y - 1) := by
  rw [takSnakePred_mod0 hr, ite_neg_val (by omega), ite_neg_val (by omega)]

private lemma snakeBarV_start {n : ℕ} (hn : 6 ≤ n) (u : Fin n × Fin n) (hu : u.2.val = 0) :
    snakeBarV n u.1.val u.2.val ≤ if u ∈ takSnake n then 0 else 1 := by
  rw [ite_mem_takSnake, hu]
  rcases (by omega :
      n % 6 = 1 ∨ n % 6 = 4 ∨ n % 6 = 5 ∨ n % 6 = 3 ∨ n % 6 = 2 ∨ n % 6 = 0) with
    hr | hr | hr | hr | hr | hr
  · rw [snakeBarV_mod1 hr, ite_prop_congr (takSnakePred_mod1 hr)]
    exact snakeBarBand_zero (by omega)
  · rw [snakeBarV_mod4 hr, ite_prop_congr (takSnakePred_mod4 hr)]
    exact snakeBarBand_zero (by omega)
  · rw [snakeBarV_mod5 hr]
    by_cases hx0 : u.1.val = 0
    · rw [hx0, ite_pos_val rfl, snakeBarBand_of_mod3 rfl,
        ite_prop_congr (takSnakePred_mod5_zero hr), ite_pos_val (by omega)]
      exact Nat.zero_le _
    · rw [ite_neg_val hx0, ite_prop_congr (takSnakePred_mod5_pos hr hx0)]
      exact snakeBarBand_zero (by omega)
  · rw [snakeBarV_mod3_y0 hr, ite_prop_congr (takSnakePred_mod3_y0 hr)]
  · rw [snakeBarV_mod2_y0 hr, ite_prop_congr (takSnakePred_mod2_y0 hr)]
  · rw [snakeBarV_mod0_y0 hr, ite_prop_congr (takSnakePred_mod0_edge hr (.inl rfl))]

private lemma snakeBarV_end {n : ℕ} (hn : 6 ≤ n) (v : Fin n × Fin n) (hv : v.2.val = n - 1) :
    2 ≤ snakeBarV n v.1.val v.2.val := by
  have hx := v.1.isLt
  rw [hv]
  rcases (by omega :
      n % 6 = 1 ∨ n % 6 = 4 ∨ n % 6 = 5 ∨ n % 6 = 3 ∨ n % 6 = 2 ∨ n % 6 = 0) with
    hr | hr | hr | hr | hr | hr
  · rw [snakeBarV_mod1 hr]; exact snakeBarBand_top (by omega) (by omega)
  · rw [snakeBarV_mod4 hr]; exact snakeBarBand_top (by omega) (by omega)
  · rw [snakeBarV_mod5 hr]; exact snakeBarBand_top (by omega) (by omega)
  · rcases (by omega : v.1.val + 2 < n ∨ v.1.val + 2 = n ∨ v.1.val + 1 = n) with hxm | hxm | hxm
    · rw [snakeBarV_mod3_mid hr (by omega) hxm]; exact snakeBarBand_top (by omega) (by omega)
    · rw [snakeBarV_mod3_xm2 hr (by omega) hxm]; split_ifs <;> omega
    · rw [snakeBarV_mod3_xm1 hr (by omega) hxm]
  · rw [snakeBarV_mod2_yn hr (by omega) (by omega)]
  · rw [snakeBarV_mod0_yn hr (by omega) (by omega)]

private lemma snakeBarV_step_mod5 {n ux uy vx vy : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 5)
    (huy : uy < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    snakeBarV n vx vy ≤ snakeBarV n ux uy + if takSnakePred n vx vy then 0 else 1 := by
  rw [snakeBarV_mod5 hr, snakeBarV_mod5 hr]
  by_cases h0 : ux = 0 ∨ vx = 0
  · rcases (by omega : (ux = 0 ∧ vx = 0) ∨ (ux = 0 ∧ vx = 1) ∨ (ux = 1 ∧ vx = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [↓reduceIte, ite_prop_congr (takSnakePred_mod5_zero hr),
        snakeBarBand_of_mod3 (h := n) (x := 3) rfl]
      split_ifs <;> omega
    · simp only [one_ne_zero, ↓reduceIte, ite_prop_congr (takSnakePred_mod5_pos hr one_ne_zero),
        ite_prop_congr (takSnakeBand_of_mod3 (x := 3) rfl),
        snakeBarBand_of_mod3 (h := n) (x := 3) rfl]
      split_ifs <;> omega
    · simp only [one_ne_zero, ↓reduceIte, ite_prop_congr (takSnakePred_mod5_zero hr),
        snakeBarBand_of_mod3 (h := n) (x := 3) rfl]
      split_ifs <;> omega
  · rw [ite_neg_val (show vx ≠ 0 by omega), ite_neg_val (show ux ≠ 0 by omega),
      ite_prop_congr (takSnakePred_mod5_pos hr (by omega))]
    exact snakeBarBand_step (by omega) huy hvy (by omega)

private lemma snakeBarV_step_mod3 {n ux uy vx vy : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 3)
    (hux : ux < n) (huy : uy < n) (hvx : vx < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    snakeBarV n vx vy ≤ snakeBarV n ux uy + if takSnakePred n vx vy then 0 else 1 := by
  by_cases hvy0 : vy = 0
  · subst hvy0; rw [snakeBarV_mod3_y0 hr, ite_prop_congr (takSnakePred_mod3_y0 hr)]
    by_cases huy0 : uy = 0
    · subst huy0; rw [snakeBarV_mod3_y0 hr]; split_ifs <;> omega
    · have hvx_eq : vx = ux := by omega
      rw [hvx_eq]; exact Nat.le_add_left _ _
  · by_cases huy0 : uy = 0
    · subst huy0
      have hvy1 : vy = 1 := by omega
      have hvx_eq : vx = ux := by omega
      subst hvy1; rw [hvx_eq, snakeBarV_mod3_y0 hr]
      rcases (by omega : ux + 2 < n ∨ ux + 2 = n ∨ ux + 1 = n) with hxm | hxm | hxm
      · rw [snakeBarV_mod3_mid hr one_ne_zero hxm, ite_pos_val hxm,
          ite_prop_congr (takSnakePred_mod3_mid hr one_ne_zero hxm), Nat.sub_self, Nat.zero_add]
        exact snakeBarBand_zero (by omega)
      · rw [snakeBarV_mod3_xm2 hr one_ne_zero hxm,
          ite_prop_congr (takSnakePred_mod3_hi hr one_ne_zero (by omega))]; split_ifs <;> omega
      · rw [snakeBarV_mod3_xm1 hr one_ne_zero hxm,
          ite_prop_congr (takSnakePred_mod3_hi hr one_ne_zero (by omega))]; split_ifs <;> omega
    · by_cases hhi : n ≤ ux + 2 ∨ n ≤ vx + 2
      · rcases (by omega : vx + 2 < n ∨ vx + 2 = n ∨ vx + 1 = n) with hvxm | hvxm | hvxm <;>
        rcases (by omega : ux + 2 < n ∨ ux + 2 = n ∨ ux + 1 = n) with huxm | huxm | huxm
        · omega
        · have hm3 : (vx + 3) % 6 = 3 := by omega
          rw [snakeBarV_mod3_mid hr hvy0 hvxm, snakeBarBand_of_mod3 hm3,
            snakeBarV_mod3_xm2 hr huy0 huxm, ite_prop_congr (takSnakePred_mod3_mid hr hvy0 hvxm),
            ite_prop_congr (takSnakeBand_of_mod3 hm3)]; split_ifs <;> omega
        · omega
        · have hm3 : (ux + 3) % 6 = 3 := by omega
          rw [snakeBarV_mod3_xm2 hr hvy0 hvxm, snakeBarV_mod3_mid hr huy0 huxm,
            snakeBarBand_of_mod3 hm3,
            ite_prop_congr (takSnakePred_mod3_hi hr hvy0 (by omega))]; split_ifs <;> omega
        · rw [snakeBarV_mod3_xm2 hr hvy0 hvxm, snakeBarV_mod3_xm2 hr huy0 huxm,
            ite_prop_congr (takSnakePred_mod3_hi hr hvy0 (by omega))]; split_ifs <;> omega
        · rw [snakeBarV_mod3_xm2 hr hvy0 hvxm, snakeBarV_mod3_xm1 hr huy0 huxm]; split_ifs <;> omega
        · omega
        · rw [snakeBarV_mod3_xm1 hr hvy0 hvxm, snakeBarV_mod3_xm2 hr huy0 huxm,
            ite_prop_congr (takSnakePred_mod3_hi hr hvy0 (by omega))]; split_ifs <;> omega
        · rw [snakeBarV_mod3_xm1 hr hvy0 hvxm, snakeBarV_mod3_xm1 hr huy0 huxm]; omega
      · rw [snakeBarV_mod3_mid hr hvy0 (by omega), snakeBarV_mod3_mid hr huy0 (by omega),
          ite_prop_congr (takSnakePred_mod3_mid hr hvy0 (by omega))]
        exact snakeBarBand_step (by omega) (by omega) (by omega) (by omega)

private lemma snakeBarV_mod2_at_sub_two {n x : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 2) (_hx : x < n) :
    snakeBarV n x (n - 2) = 2 := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x + 2 < n) ∨ x + 2 = n ∨ x + 1 = n) with
    rfl | rfl | ⟨hx0, hx1⟩ | hxm | hxm
  · rw [snakeBarV_mod2_x0 hr (by omega) (by omega)]; split_ifs <;> omega
  · rw [snakeBarV_mod2_x1 hr (by omega) (by omega)]; split_ifs <;> omega
  · rw [snakeBarV_mod2_mid hr (by omega) (by omega) hx0 hx1]
    have htop := snakeBarBand_top (h := n - 2) (z := x + 4) (y := n - 2 - 1) (by omega) (by omega)
    have hle := snakeBarBand_le_two (n - 2) (x + 4) (n - 2 - 1)
    omega
  · rw [snakeBarV_mod2_xm2 hr hn (by omega) (by omega) hxm]; split_ifs <;> omega
  · rw [snakeBarV_mod2_xm1 hr hn (by omega) (by omega) hxm]

private lemma snakeBarV_step_mod2 {n ux uy vx vy : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 2)
    (hux : ux < n) (huy : uy < n) (hvx : vx < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    snakeBarV n vx vy ≤ snakeBarV n ux uy + if takSnakePred n vx vy then 0 else 1 := by
  by_cases hvy_n : vy + 1 = n
  · rw [snakeBarV_mod2_yn hr (by omega) hvy_n]
    rcases (by omega : uy + 1 = n ∨ uy = n - 2) with huy_n | rfl
    · rw [snakeBarV_mod2_yn hr (by omega) huy_n]; omega
    · rw [snakeBarV_mod2_at_sub_two hn hr hux]; omega
  · by_cases huy_n : uy + 1 = n
    · rw [snakeBarV_mod2_yn hr (by omega) huy_n]
      have hle := snakeBarV_le_two (y := vy) hn hvx
      omega
    · by_cases hvy0 : vy = 0
      · subst hvy0; rw [snakeBarV_mod2_y0 hr, ite_prop_congr (takSnakePred_mod2_y0 hr)]
        by_cases huy0 : uy = 0
        · subst huy0; rw [snakeBarV_mod2_y0 hr]; split_ifs <;> omega
        · have hvx_eq : vx = ux := by omega
          rw [hvx_eq]; exact Nat.le_add_left _ _
      · by_cases huy0 : uy = 0
        · subst huy0
          have hvy1 : vy = 1 := by omega
          have hvx_eq : vx = ux := by omega
          subst hvy1; rw [hvx_eq, snakeBarV_mod2_y0 hr]
          rcases (by omega : ux = 0 ∨ ux = 1 ∨ (2 ≤ ux ∧ ux + 2 < n) ∨ ux + 2 = n ∨ ux + 1 = n)
            with rfl | rfl | ⟨hx0, hx1⟩ | hxm | hxm
          · rw [snakeBarV_mod2_x0 hr one_ne_zero hvy_n,
              ite_prop_congr (takSnakePred_mod2_low hr one_ne_zero hvy_n (by omega))]
            split_ifs <;> omega
          · rw [snakeBarV_mod2_x1 hr one_ne_zero hvy_n,
              ite_prop_congr (takSnakePred_mod2_low hr one_ne_zero hvy_n (by omega))]
            split_ifs <;> omega
          · rw [snakeBarV_mod2_mid hr one_ne_zero hvy_n hx0 hx1, ite_pos_val hx1,
              ite_prop_congr (takSnakePred_mod2_mid hr one_ne_zero hvy_n hx0 hx1),
              Nat.sub_self, Nat.zero_add]
            exact snakeBarBand_zero (by omega)
          · rw [snakeBarV_mod2_xm2 hr hn one_ne_zero hvy_n hxm,
              ite_prop_congr (takSnakePred_mod2_hi hr one_ne_zero hvy_n (by omega) (by omega))]
            split_ifs <;> omega
          · rw [snakeBarV_mod2_xm1 hr hn one_ne_zero hvy_n hxm,
              ite_prop_congr (takSnakePred_mod2_hi hr one_ne_zero hvy_n (by omega) (by omega))]
            split_ifs <;> omega
        · by_cases hx_low : ux < 2 ∨ vx < 2
          · rcases (by omega : vx = 0 ∨ vx = 1 ∨ vx = 2) with rfl | rfl | rfl <;>
            rcases (by omega : ux = 0 ∨ ux = 1 ∨ ux = 2) with rfl | rfl | rfl
            · rw [snakeBarV_mod2_x0 hr hvy0 hvy_n, snakeBarV_mod2_x0 hr huy0 huy_n,
                ite_prop_congr (takSnakePred_mod2_low hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · rw [snakeBarV_mod2_x0 hr hvy0 hvy_n, snakeBarV_mod2_x1 hr huy0 huy_n,
                ite_prop_congr (takSnakePred_mod2_low hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · omega
            · rw [snakeBarV_mod2_x1 hr hvy0 hvy_n, snakeBarV_mod2_x0 hr huy0 huy_n,
                ite_prop_congr (takSnakePred_mod2_low hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · rw [snakeBarV_mod2_x1 hr hvy0 hvy_n, snakeBarV_mod2_x1 hr huy0 huy_n,
                ite_prop_congr (takSnakePred_mod2_low hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · rw [snakeBarV_mod2_x1 hr hvy0 hvy_n,
                snakeBarV_mod2_mid hr huy0 huy_n (by omega) (by omega),
                snakeBarBand_of_mod0 rfl,
                ite_prop_congr (takSnakePred_mod2_low hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · omega
            · rw [snakeBarV_mod2_mid hr hvy0 hvy_n (by omega) (by omega), snakeBarBand_of_mod0 rfl,
                snakeBarV_mod2_x1 hr huy0 huy_n,
                ite_prop_congr (takSnakePred_mod2_mid hr hvy0 hvy_n (by omega) (by omega)),
                ite_prop_congr (takSnakeBand_of_mod0 rfl)]; split_ifs <;> omega
            · omega
          · by_cases hx_hi : n ≤ ux + 2 ∨ n ≤ vx + 2
            · rcases (by omega : (2 ≤ vx ∧ vx + 2 < n) ∨ vx + 2 = n ∨ vx + 1 = n) with
                ⟨hvx0, hvx1⟩ | hvxm | hvxm <;>
              rcases (by omega : (2 ≤ ux ∧ ux + 2 < n) ∨ ux + 2 = n ∨ ux + 1 = n) with
                ⟨hux0, hux1⟩ | huxm | huxm
              · omega
              · have hm3 : (vx + 4) % 6 = 3 := by omega
                rw [snakeBarV_mod2_mid hr hvy0 hvy_n hvx0 hvx1, snakeBarBand_of_mod3 hm3,
                  snakeBarV_mod2_xm2 hr hn huy0 huy_n huxm,
                  ite_prop_congr (takSnakePred_mod2_mid hr hvy0 hvy_n hvx0 hvx1),
                  ite_prop_congr (takSnakeBand_of_mod3 hm3)]; split_ifs <;> omega
              · omega
              · have hm3 : (ux + 4) % 6 = 3 := by omega
                rw [snakeBarV_mod2_xm2 hr hn hvy0 hvy_n hvxm,
                  snakeBarV_mod2_mid hr huy0 huy_n hux0 hux1, snakeBarBand_of_mod3 hm3,
                  ite_prop_congr (takSnakePred_mod2_hi hr hvy0 hvy_n (by omega) (by omega))]
                split_ifs <;> omega
              · rw [snakeBarV_mod2_xm2 hr hn hvy0 hvy_n hvxm,
                  snakeBarV_mod2_xm2 hr hn huy0 huy_n huxm,
                  ite_prop_congr (takSnakePred_mod2_hi hr hvy0 hvy_n (by omega) (by omega))]
                split_ifs <;> omega
              · rw [snakeBarV_mod2_xm2 hr hn hvy0 hvy_n hvxm,
                  snakeBarV_mod2_xm1 hr hn huy0 huy_n huxm]; split_ifs <;> omega
              · omega
              · rw [snakeBarV_mod2_xm1 hr hn hvy0 hvy_n hvxm,
                  snakeBarV_mod2_xm2 hr hn huy0 huy_n huxm,
                  ite_prop_congr (takSnakePred_mod2_hi hr hvy0 hvy_n (by omega) (by omega))]
                split_ifs <;> omega
              · rw [snakeBarV_mod2_xm1 hr hn hvy0 hvy_n hvxm,
                  snakeBarV_mod2_xm1 hr hn huy0 huy_n huxm]; omega
            · rw [snakeBarV_mod2_mid hr hvy0 hvy_n (by omega) (by omega),
                snakeBarV_mod2_mid hr huy0 huy_n (by omega) (by omega),
                ite_prop_congr (takSnakePred_mod2_mid hr hvy0 hvy_n (by omega) (by omega))]
              exact snakeBarBand_step (by omega) (by omega) (by omega) (by omega)

private lemma snakeBarV_mod0_at_sub_two {n x : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 0) (_hx : x < n) :
    snakeBarV n x (n - 2) = 2 := by
  rcases (by omega : x + 2 < n ∨ x + 2 = n ∨ x + 1 = n) with hxm | hxm | hxm
  · rw [snakeBarV_mod0_mid hr (by omega) (by omega) hxm]
    have htop := snakeBarBand_top (h := n - 2) (z := x) (y := n - 2 - 1) (by omega) (by omega)
    have hle := snakeBarBand_le_two (n - 2) x (n - 2 - 1)
    omega
  · rw [snakeBarV_mod0_xm2 hr (by omega) (by omega) hxm]; split_ifs <;> omega
  · rw [snakeBarV_mod0_xm1 hr (by omega) (by omega) hxm]

private lemma snakeBarV_step_mod0 {n ux uy vx vy : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 0)
    (hux : ux < n) (huy : uy < n) (hvx : vx < n) (hvy : vy < n)
    (hstep : (ux = vx ∧ (uy + 1 = vy ∨ vy + 1 = uy)) ∨
      (uy = vy ∧ (ux + 1 = vx ∨ vx + 1 = ux))) :
    snakeBarV n vx vy ≤ snakeBarV n ux uy + if takSnakePred n vx vy then 0 else 1 := by
  by_cases hvy_n : vy + 1 = n
  · rw [snakeBarV_mod0_yn hr (by omega) hvy_n]
    rcases (by omega : uy + 1 = n ∨ uy = n - 2) with huy_n | rfl
    · rw [snakeBarV_mod0_yn hr (by omega) huy_n]; omega
    · rw [snakeBarV_mod0_at_sub_two hn hr hux]; omega
  · by_cases huy_n : uy + 1 = n
    · rw [snakeBarV_mod0_yn hr (by omega) huy_n]
      have hle := snakeBarV_le_two (y := vy) hn hvx
      omega
    · by_cases hvy0 : vy = 0
      · subst hvy0; rw [snakeBarV_mod0_y0 hr,
          ite_prop_congr (takSnakePred_mod0_edge hr (.inl rfl))]
        by_cases huy0 : uy = 0
        · subst huy0; rw [snakeBarV_mod0_y0 hr]; split_ifs <;> omega
        · have hvx_eq : vx = ux := by omega
          rw [hvx_eq]; exact Nat.le_add_left _ _
      · by_cases huy0 : uy = 0
        · subst huy0
          have hvy1 : vy = 1 := by omega
          have hvx_eq : vx = ux := by omega
          subst hvy1; rw [hvx_eq, snakeBarV_mod0_y0 hr]
          rcases (by omega : ux + 2 < n ∨ ux + 2 = n ∨ ux + 1 = n) with hxm | hxm | hxm
          · rw [snakeBarV_mod0_mid hr one_ne_zero hvy_n hxm, ite_pos_val hxm,
              ite_prop_congr (takSnakePred_mod0_mid hr one_ne_zero hvy_n hxm),
              Nat.sub_self, Nat.zero_add]
            exact snakeBarBand_zero (by omega)
          · rw [snakeBarV_mod0_xm2 hr one_ne_zero hvy_n hxm,
              ite_prop_congr (takSnakePred_mod0_hi hr one_ne_zero hvy_n (by omega))]
            split_ifs <;> omega
          · rw [snakeBarV_mod0_xm1 hr one_ne_zero hvy_n hxm,
              ite_prop_congr (takSnakePred_mod0_hi hr one_ne_zero hvy_n (by omega))]
            split_ifs <;> omega
        · by_cases hx_hi : n ≤ ux + 2 ∨ n ≤ vx + 2
          · rcases (by omega : vx + 2 < n ∨ vx + 2 = n ∨ vx + 1 = n) with hvxm | hvxm | hvxm <;>
            rcases (by omega : ux + 2 < n ∨ ux + 2 = n ∨ ux + 1 = n) with huxm | huxm | huxm
            · omega
            · have hm3 : vx % 6 = 3 := by omega
              rw [snakeBarV_mod0_mid hr hvy0 hvy_n hvxm, snakeBarBand_of_mod3 hm3,
                snakeBarV_mod0_xm2 hr huy0 huy_n huxm,
                ite_prop_congr (takSnakePred_mod0_mid hr hvy0 hvy_n hvxm),
                ite_prop_congr (takSnakeBand_of_mod3 hm3)]; split_ifs <;> omega
            · omega
            · have hm3 : ux % 6 = 3 := by omega
              rw [snakeBarV_mod0_xm2 hr hvy0 hvy_n hvxm,
                snakeBarV_mod0_mid hr huy0 huy_n huxm, snakeBarBand_of_mod3 hm3,
                ite_prop_congr (takSnakePred_mod0_hi hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · rw [snakeBarV_mod0_xm2 hr hvy0 hvy_n hvxm, snakeBarV_mod0_xm2 hr huy0 huy_n huxm,
                ite_prop_congr (takSnakePred_mod0_hi hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · rw [snakeBarV_mod0_xm2 hr hvy0 hvy_n hvxm, snakeBarV_mod0_xm1 hr huy0 huy_n huxm]
              split_ifs <;> omega
            · omega
            · rw [snakeBarV_mod0_xm1 hr hvy0 hvy_n hvxm, snakeBarV_mod0_xm2 hr huy0 huy_n huxm,
                ite_prop_congr (takSnakePred_mod0_hi hr hvy0 hvy_n (by omega))]
              split_ifs <;> omega
            · rw [snakeBarV_mod0_xm1 hr hvy0 hvy_n hvxm, snakeBarV_mod0_xm1 hr huy0 huy_n huxm]
              omega
          · rw [snakeBarV_mod0_mid hr hvy0 hvy_n (by omega),
              snakeBarV_mod0_mid hr huy0 huy_n (by omega),
              ite_prop_congr (takSnakePred_mod0_mid hr hvy0 hvy_n (by omega))]
            exact snakeBarBand_step (by omega) (by omega) (by omega) (by omega)

private lemma snakeBarV_step {n : ℕ} (hn : 6 ≤ n) (u v : Fin n × Fin n)
    (hadj : (rectGridGraph n n).Adj u v) :
    snakeBarV n v.1.val v.2.val ≤
      snakeBarV n u.1.val u.2.val + if v ∈ takSnake n then 0 else 1 := by
  have hux := u.1.isLt; have huy := u.2.isLt
  have hvx := v.1.isLt; have hvy := v.2.isLt
  have hstep : (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
    rw [rectGridGraph_adj_iff, Fin.ext_iff, Fin.ext_iff] at hadj; exact hadj
  rw [ite_mem_takSnake]
  rcases (by omega :
      n % 6 = 1 ∨ n % 6 = 4 ∨ n % 6 = 5 ∨ n % 6 = 3 ∨ n % 6 = 2 ∨ n % 6 = 0) with
    hr | hr | hr | hr | hr | hr
  · rw [snakeBarV_mod1 hr, snakeBarV_mod1 hr, ite_prop_congr (takSnakePred_mod1 hr)]
    exact snakeBarBand_step (by omega) huy hvy hstep
  · rw [snakeBarV_mod4 hr, snakeBarV_mod4 hr, ite_prop_congr (takSnakePred_mod4 hr)]
    exact snakeBarBand_step (by omega) huy hvy hstep
  · exact snakeBarV_step_mod5 hn hr huy hvy hstep
  · exact snakeBarV_step_mod3 hn hr hux huy hvx hvy hstep
  · exact snakeBarV_step_mod2 hn hr hux huy hvx hvy hstep
  · exact snakeBarV_step_mod0 hn hr hux huy hvx hvy hstep


/-- Adding any single cell `p` to `takSnake n` (`6 ≤ n`) never creates a vertical Tak win. -/
theorem not_isTakVertWin_insert_takSnake {n : ℕ} (hn : 6 ≤ n) (p : Fin n × Fin n) :
    ¬ IsTakVertWin n (insert p (takSnake n)) :=
  not_isTakVertWin_insert_of_barrier (fun z ↦ snakeBarV n z.1.val z.2.val)
    (snakeBarV_start hn) (snakeBarV_step hn) (snakeBarV_end hn) p

private def snakeBarH2 (n x y : ℕ) : ℕ :=
  if x = 0 ∧ 2 ≤ y then 1
  else if y = 0 ∧ x + 1 = n then 2
  else snakeBarV n x y

private lemma snakeBarH2_start {n : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 2) (u : Fin n × Fin n)
    (hu : u.1.val = 0) :
    snakeBarH2 n u.1.val u.2.val ≤ if u ∈ takSnake n then 0 else 1 := by
  have hy := u.2.isLt
  rw [ite_mem_takSnake, snakeBarH2, hu]
  by_cases hy0 : u.2.val = 0
  · rw [hy0, ite_neg_val (by omega), ite_neg_val (by omega), snakeBarV_mod2_y0 hr,
      ite_prop_congr (takSnakePred_mod2_y0 hr)]
  · by_cases hyn : u.2.val + 1 = n
    · rw [ite_pos_val ⟨rfl, by omega⟩, ite_prop_congr (takSnakePred_mod2_yn hr hy0 hyn)]
      split_ifs <;> omega
    · rw [ite_prop_congr (takSnakePred_mod2_low hr hy0 hyn (by omega))]
      by_cases hy2 : 2 ≤ u.2.val
      · rw [ite_pos_val ⟨rfl, hy2⟩]; split_ifs <;> omega
      · rw [ite_neg_val (by omega), ite_neg_val (by omega), snakeBarV_mod2_x0 hr hy0 hyn]
        split_ifs <;> omega

private lemma snakeBarH2_end {n : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 2) (v : Fin n × Fin n)
    (hv : v.1.val = n - 1) :
    2 ≤ snakeBarH2 n v.1.val v.2.val := by
  have hy := v.2.isLt
  rw [snakeBarH2, hv, ite_neg_val (by omega)]
  by_cases hy0 : v.2.val = 0
  · rw [ite_pos_val ⟨hy0, by omega⟩]
  · rw [ite_neg_val (by omega)]
    by_cases hyn : v.2.val + 1 = n
    · rw [snakeBarV_mod2_yn hr hy0 hyn]
    · rw [snakeBarV_mod2_xm1 hr hn hy0 hyn (by omega)]

private lemma snakeBarH2_eval01 {n x y : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 2)
    (hx : x = 0 ∨ x = 1) (hy : y < n) :
    snakeBarH2 n x y =
      if x = 0 then if y ≤ 1 then 0 else 1
      else if y = 0 then 0 else if y ≤ 2 ∧ y + 1 < n then 1 else 2 := by
  rw [snakeBarH2]
  rcases hx with rfl | rfl
  · by_cases hy0 : y = 0
    · subst hy0; rw [ite_neg_val (by omega), ite_neg_val (by omega), snakeBarV_mod2_y0 hr]
      split_ifs <;> omega
    · by_cases hyn : y + 1 = n
      · rw [ite_pos_val ⟨rfl, by omega⟩]; split_ifs <;> omega
      · by_cases hy2 : 2 ≤ y
        · rw [ite_pos_val ⟨rfl, hy2⟩]; split_ifs <;> omega
        · rw [ite_neg_val (by omega), ite_neg_val (by omega), snakeBarV_mod2_x0 hr hy0 hyn]
          split_ifs <;> omega
  · rw [ite_neg_val (show ¬((1 : ℕ) = 0 ∧ 2 ≤ y) by omega),
      ite_neg_val (show ¬(y = 0 ∧ 1 + 1 = n) by omega), ite_neg_val one_ne_zero]
    by_cases hy0 : y = 0
    · subst hy0; rw [snakeBarV_mod2_y0 hr]; split_ifs <;> omega
    · by_cases hyn : y + 1 = n
      · rw [snakeBarV_mod2_yn hr hy0 hyn]; split_ifs <;> omega
      · rw [snakeBarV_mod2_x1 hr hy0 hyn]; split_ifs <;> omega

private lemma snakeBarH2_step {n : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 2) (u v : Fin n × Fin n)
    (hadj : (rectGridGraph n n).Adj u v) :
    snakeBarH2 n v.1.val v.2.val ≤
      snakeBarH2 n u.1.val u.2.val + if v ∈ takSnake n then 0 else 1 := by
  have hux := u.1.isLt; have huy := u.2.isLt
  have hvx := v.1.isLt; have hvy := v.2.isLt
  have hstep : (u.1.val = v.1.val ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2.val = v.2.val ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
    rw [rectGridGraph_adj_iff, Fin.ext_iff, Fin.ext_iff] at hadj; exact hadj
  have hvs := snakeBarV_step hn u v hadj
  rw [ite_mem_takSnake] at hvs ⊢
  by_cases hleft : u.1.val = 0 ∨ v.1.val = 0
  · rw [snakeBarH2_eval01 hn hr (by omega) hvy, snakeBarH2_eval01 hn hr (by omega) huy]
    by_cases hvy0 : v.2.val = 0
    · rw [ite_prop_congr (show takSnakePred n v.1.val v.2.val ↔ v.1.val + 2 < n by
        rw [hvy0]; exact takSnakePred_mod2_y0 hr)]; split_ifs <;> omega
    · by_cases hvyn : v.2.val + 1 = n
      · rw [ite_prop_congr (takSnakePred_mod2_yn hr hvy0 hvyn)]; split_ifs <;> omega
      · rw [ite_prop_congr (takSnakePred_mod2_low hr hvy0 hvyn (by omega))]
        split_ifs <;> omega
  · by_cases hright : (u.2.val = 0 ∧ u.1.val + 1 = n) ∨ (v.2.val = 0 ∧ v.1.val + 1 = n)
    · rw [snakeBarH2, snakeBarH2,
        ite_neg_val (show ¬(v.1.val = 0 ∧ 2 ≤ v.2.val) by omega),
        ite_neg_val (show ¬(u.1.val = 0 ∧ 2 ≤ u.2.val) by omega)]
      rcases (by omega : (u.2.val = 0 ∧ v.2.val = 0) ∨ (u.2.val = 0 ∧ v.2.val = 1) ∨
          (u.2.val = 1 ∧ v.2.val = 0)) with ⟨hu0, hv0⟩ | ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
      · rw [hu0, hv0, snakeBarV_mod2_y0 hr, snakeBarV_mod2_y0 hr,
          ite_prop_congr (takSnakePred_mod2_y0 hr)]; split_ifs <;> omega
      · have hvx_n : v.1.val + 1 = n := by omega
        have hux_n : u.1.val + 1 = n := by omega
        rw [hu0, hv1, ite_neg_val (by omega), ite_pos_val ⟨rfl, hux_n⟩,
          snakeBarV_mod2_xm1 hr hn one_ne_zero (by omega) hvx_n]; omega
      · have hvx_n : v.1.val + 1 = n := by omega
        have hux_n : u.1.val + 1 = n := by omega
        rw [hv0, hu1, ite_pos_val ⟨rfl, hvx_n⟩, ite_neg_val (by omega),
          snakeBarV_mod2_xm1 hr hn one_ne_zero (by omega) hux_n]; omega
    · rw [snakeBarH2, snakeBarH2,
        ite_neg_val (by omega), ite_neg_val (by omega),
        ite_neg_val (by omega), ite_neg_val (by omega)]
      exact hvs

/-- When `6 ≤ n` and `n % 6 = 2`, adding any single cell `p` to `takSnake n` never creates a
horizontal Tak win. -/
theorem not_isTakHorizWin_insert_takSnake_of_mod_eq_two {n : ℕ} (hn : 6 ≤ n) (hr : n % 6 = 2)
    (p : Fin n × Fin n) : ¬ IsTakHorizWin n (insert p (takSnake n)) :=
  not_isTakHorizWin_insert_of_barrier (fun z ↦ snakeBarH2 n z.1.val z.2.val)
    (snakeBarH2_start hn hr) (snakeBarH2_step hn hr) (snakeBarH2_end hn hr) p

end SnakeBarrier

end Papers.arxiv_2408_01837
