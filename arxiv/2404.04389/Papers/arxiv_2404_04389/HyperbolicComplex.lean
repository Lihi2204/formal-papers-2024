module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2404_04389.TriangleComplex

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# The Hyperbolic 7-Valent Triangle Complex $X_7$

This module constructs the infinite $7$-valent equilateral triangle complex $X_7$ radially by
concentric shells using the blue/yellow vertex substitution (`true ↦ [true, true, false]`,
`false ↦ [true, false]`) and establishes the parent/bridge indexing on concentric shells.

## Main declarations

- `Papers.arxiv_2404_04389.shellStep`, `Papers.arxiv_2404_04389.stepLen`,
  `Papers.arxiv_2404_04389.shellColors`, `Papers.arxiv_2404_04389.shellLen`,
  `Papers.arxiv_2404_04389.shellColor`: concentric shell color lists via the blue/yellow
  substitution, with `7 ≤ shellLen k` and `scoped instance instNeZeroShellLen`.
- `Papers.arxiv_2404_04389.childStart`, `Papers.arxiv_2404_04389.rightBridge`,
  `Papers.arxiv_2404_04389.leftBridge`, `Papers.arxiv_2404_04389.exists_unique_parentOf`:
  child interval start offsets, unique parent indices on shell `k`, and left/right bridge vertices.
- `Papers.arxiv_2404_04389.X7Vertex`, `Papers.arxiv_2404_04389.X7Vertex.radius`,
  `Papers.arxiv_2404_04389.X7Vertex_infinite`: vertex type of $X_7$ indexed by `.center` and
  `.shell k i`, together with infinity of vertices.
- `Papers.arxiv_2404_04389.centerTri`, `Papers.arxiv_2404_04389.bridgeTri`,
  `Papers.arxiv_2404_04389.fanTri1`, `Papers.arxiv_2404_04389.fanTri2`,
  `Papers.arxiv_2404_04389.fanTri3`, `Papers.arxiv_2404_04389.x7Triangles`,
  `Papers.arxiv_2404_04389.X7`: generating triangle families and simplicial complex $X_7$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`), Sections 1–2:

- The infinite $7$-valent triangle complex $X_7$ (`main.tex` lines 67–75): `X7Vertex`,
  `X7Vertex_infinite`, `X7`.
- Blue/yellow substitution on concentric boundary shells (`main.tex` lines 122–137):
  `shellStep`, `shellColors`, `shellColor`, `childStart`, `leftBridge`, `rightBridge`,
  `exists_unique_parentOf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_04389

open Finset Set

/-! ### 1. Shell Substitution and Vertex Indexing -/

/-- The blue/yellow substitution rule for concentric shells of $X_7$: a blue vertex (`true`)
produces two blue and one yellow child (`[true, true, false]`), while a yellow vertex (`false`)
produces one blue and one yellow child (`[true, false]`). -/
def shellStep (b : Bool) : List Bool :=
  if b then [true, true, false] else [true, false]

@[simp, grind =] theorem shellStep_true : shellStep true = [true, true, false] := rfl
@[simp, grind =] theorem shellStep_false : shellStep false = [true, false] := rfl

/-- Number of children in shell `k + 1` owned by a vertex of color `b` in shell `k`: `3` for
blue (`true`) and `2` for yellow (`false`). -/
def stepLen (b : Bool) : ℕ :=
  if b then 3 else 2

@[simp, grind =] theorem stepLen_true : stepLen true = 3 := rfl
@[simp, grind =] theorem stepLen_false : stepLen false = 2 := rfl

@[simp, grind =]
theorem shellStep_length (b : Bool) : (shellStep b).length = stepLen b := by
  cases b <;> rfl

theorem two_le_stepLen (b : Bool) : 2 ≤ stepLen b := by cases b <;> decide
theorem stepLen_le_three (b : Bool) : stepLen b ≤ 3 := by cases b <;> decide

/-- The list of vertex colors (`true` = blue, `false` = yellow) on shell `k` of $X_7$:
shell `0` consists of `7` blue vertices, and shell `k + 1` applies `shellStep` to shell `k`. -/
def shellColors : ℕ → List Bool
  | 0 => List.replicate 7 true
  | k + 1 => (shellColors k).flatMap shellStep

@[simp, grind =] theorem shellColors_zero : shellColors 0 = List.replicate 7 true := rfl
@[simp, grind =]
theorem shellColors_succ (k : ℕ) : shellColors (k + 1) = (shellColors k).flatMap shellStep := rfl

/-- The number of vertices in shell `k` of $X_7$. -/
def shellLen (k : ℕ) : ℕ := (shellColors k).length

theorem shellLen_def (k : ℕ) : shellLen k = (shellColors k).length := rfl
@[simp, grind =] theorem shellLen_zero : shellLen 0 = 7 := rfl

theorem shellLen_succ (k : ℕ) : shellLen (k + 1) = ((shellColors k).map stepLen).sum := by
  simp [shellLen, List.length_flatMap]

private lemma two_mul_length_le_sum_stepLen (l : List Bool) :
    2 * l.length ≤ (l.map stepLen).sum := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hb := two_le_stepLen b
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- Every shell `k + 1` has at least twice as many vertices as shell `k`. -/
theorem two_mul_shellLen_le (k : ℕ) : 2 * shellLen k ≤ shellLen (k + 1) := by
  rw [shellLen_succ, shellLen_def]; exact two_mul_length_le_sum_stepLen (shellColors k)

/-- Every shell of $X_7$ contains at least `7` vertices. -/
theorem seven_le_shellLen (k : ℕ) : 7 ≤ shellLen k := by
  induction k with
  | zero => decide
  | succ k ih => have h2 := two_mul_shellLen_le k; omega

/-- Every shell `k + 1` of $X_7$ contains at least `14` vertices. -/
theorem fourteen_le_shellLen_succ (k : ℕ) : 14 ≤ shellLen (k + 1) := by
  have h7 := seven_le_shellLen k; have h2 := two_mul_shellLen_le k; omega

/-- Scoped `NeZero` instance for `shellLen k`, justified by `7 ≤ shellLen k`. -/
scoped instance instNeZeroShellLen (k : ℕ) : NeZero (shellLen k) :=
  ⟨by have := seven_le_shellLen k; omega⟩

/-- The color (`true` = blue, `false` = yellow) of vertex `i` on shell `k`. -/
def shellColor (k : ℕ) (i : Fin (shellLen k)) : Bool := (shellColors k)[i]

theorem shellColor_def (k : ℕ) (i : Fin (shellLen k)) :
    shellColor k i = (shellColors k)[i] := rfl

@[simp, grind =]
theorem shellColor_zero (i : Fin (shellLen 0)) : shellColor 0 i = true := by
  fin_cases i <;> rfl

/-- Starting index on shell `k + 1` of the child interval owned by vertex `i` of shell `k`. -/
def childStart (k : ℕ) (i : ℕ) : ℕ := (((shellColors k).take i).map stepLen).sum

theorem childStart_def (k : ℕ) (i : ℕ) :
    childStart k i = (((shellColors k).take i).map stepLen).sum := rfl

@[simp, grind =] theorem childStart_zero (k : ℕ) : childStart k 0 = 0 := by simp [childStart]

theorem childStart_succ (k : ℕ) {i : ℕ} (hi : i < shellLen k) :
    childStart k (i + 1) = childStart k i + stepLen (shellColor k ⟨i, hi⟩) := by
  dsimp only [childStart, shellColor]
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]; rfl

theorem childStart_shellLen_eq (k : ℕ) : childStart k (shellLen k) = shellLen (k + 1) := by
  simp [childStart, shellLen_succ, shellLen_def]

theorem childStart_mono (k : ℕ) {a b : ℕ} (hab : a ≤ b) : childStart k a ≤ childStart k b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases hml : m < shellLen k
    · rw [childStart_succ k hml]; omega
    · have h1 : (shellColors k).length ≤ m := Nat.le_of_not_lt hml
      have h2 : (shellColors k).length ≤ m + 1 := by omega
      dsimp only [childStart]; rw [List.take_of_length_le h1, List.take_of_length_le h2]

theorem childStart_add_stepLen_le (k : ℕ) (i : Fin (shellLen k)) :
    childStart k i.1 + stepLen (shellColor k i) ≤ shellLen (k + 1) := by
  rw [← childStart_succ k i.2, ← childStart_shellLen_eq k]; exact childStart_mono k i.2

theorem childStart_lt_shellLen (k : ℕ) (i : Fin (shellLen k)) :
    childStart k i.1 < shellLen (k + 1) := by
  have h1 := childStart_add_stepLen_le k i; have h2 := two_le_stepLen (shellColor k i); omega

theorem childStart_add_one_lt_shellLen (k : ℕ) (i : Fin (shellLen k)) :
    childStart k i.1 + 1 < shellLen (k + 1) := by
  have h1 := childStart_add_stepLen_le k i; have h2 := two_le_stepLen (shellColor k i); omega

theorem childStart_add_two_lt_shellLen (k : ℕ) (i : Fin (shellLen k))
    (hblue : shellColor k i = true) : childStart k i.1 + 2 < shellLen (k + 1) := by
  have h1 := childStart_add_stepLen_le k i; rw [hblue, stepLen_true] at h1; omega

/-- Every vertex `j` on shell `k + 1` belongs to the child interval of a unique parent `i` on
shell `k`. -/
theorem exists_unique_parentOf (k : ℕ) (j : Fin (shellLen (k + 1))) :
    ∃! i : Fin (shellLen k), childStart k i.1 ≤ j.1 ∧ j.1 < childStart k (i.1 + 1) := by
  have hex : ∀ n ≤ shellLen k, j.1 < childStart k n →
      ∃ i : Fin (shellLen k), i.1 < n ∧ childStart k i.1 ≤ j.1 ∧ j.1 < childStart k (i.1 + 1) := by
    intro n
    induction n with
    | zero => intro _ hj0; simp at hj0
    | succ n ih =>
      intro hn hjn
      by_cases hj : j.1 < childStart k n
      · obtain ⟨i, hin, hlo, hhi⟩ := ih (by omega) hj; exact ⟨i, by omega, hlo, hhi⟩
      · exact ⟨⟨n, by omega⟩, Nat.lt_succ_self n, Nat.le_of_not_lt hj, hjn⟩
  obtain ⟨i, _, hlo, hhi⟩ := hex (shellLen k) le_rfl (by simp [childStart_shellLen_eq])
  refine ⟨i, ⟨hlo, hhi⟩, fun i' ⟨hlo', hhi'⟩ ↦ ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · have := childStart_mono k (show i'.1 + 1 ≤ i.1 by omega); omega
  · have := childStart_mono k (show i.1 + 1 ≤ i'.1 by omega); omega

private lemma getElem_flatMap_shellStep (l : List Bool) {i r : ℕ} (hi : i < l.length)
    (hr : r < (shellStep l[i]).length) :
    (l.flatMap shellStep)[((l.take i).map stepLen).sum + r]'(by
      rw [List.length_flatMap]
      have htake : ((l.take (i + 1)).map stepLen).sum =
          ((l.take i).map stepLen).sum + (shellStep l[i]).length := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, shellStep_length]
      have hsplit : (l.map stepLen).sum =
          ((l.take (i + 1)).map stepLen).sum + ((l.drop (i + 1)).map stepLen).sum := by
        conv_lhs => rw [← List.take_append_drop (i + 1) l, List.map_append, List.sum_append]
      have hmap : (l.map fun a ↦ (shellStep a).length).sum = (l.map stepLen).sum := by
        simp [shellStep_length]
      omega) = (shellStep l[i])[r] := by
  induction l generalizing i with
  | nil => cases hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero,
        List.flatMap_cons]
      exact List.getElem_append_left hr
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ,
        List.flatMap_cons]
      have hlen : (shellStep b).length = stepLen b := shellStep_length b
      have hidx : stepLen b + ((bs.take i).map stepLen).sum + r =
          (shellStep b).length + (((bs.take i).map stepLen).sum + r) := by omega
      simp only [hidx]
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      exact ih (Nat.lt_of_succ_lt_succ hi) hr

/-- The rightmost child on shell `k + 1` of vertex `i` on shell `k`. -/
def rightBridge (k : ℕ) (i : Fin (shellLen k)) : Fin (shellLen (k + 1)) :=
  ⟨childStart k i.1 + stepLen (shellColor k i) - 1, by
    have h1 := childStart_add_stepLen_le k i; have h2 := two_le_stepLen (shellColor k i); omega⟩

theorem rightBridge_val (k : ℕ) (i : Fin (shellLen k)) :
    (rightBridge k i).1 = childStart k i.1 + stepLen (shellColor k i) - 1 := rfl

/-- The leftmost child-adjacent vertex on shell `k + 1` shared by `i - 1` and `i`:
`leftBridge k i = rightBridge k (i - 1)`. -/
def leftBridge (k : ℕ) (i : Fin (shellLen k)) : Fin (shellLen (k + 1)) :=
  rightBridge k (i - 1)

theorem leftBridge_def (k : ℕ) (i : Fin (shellLen k)) :
    leftBridge k i = rightBridge k (i - 1) := rfl

private lemma fin_val_add_one_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) :
    (a + 1).1 = (a.1 + 1) % n := by
  have h1 : (1 : Fin n).1 = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt hn
  rw [Fin.val_add, h1]

theorem rightBridge_add_one (k : ℕ) (i : Fin (shellLen k)) :
    rightBridge k i + 1 = ⟨childStart k (i + 1).1, childStart_lt_shellLen k (i + 1)⟩ := by
  ext
  have hlenk := seven_le_shellLen k
  have hlen1 := fourteen_le_shellLen_succ k
  dsimp
  rw [fin_val_add_one_eq (by omega), rightBridge_val]
  have hi1 : (i + 1).1 = (i.1 + 1) % shellLen k := fin_val_add_one_eq (by omega) i
  have h2 := two_le_stepLen (shellColor k i)
  by_cases hilast : i.1 + 1 = shellLen k
  · have hwrapk : (i + 1).1 = 0 := by rw [hi1, hilast, Nat.mod_self]
    have hsucc : childStart k i.1 + stepLen (shellColor k i) = shellLen (k + 1) := by
      rw [← childStart_succ k i.2, hilast, childStart_shellLen_eq]
    have hsum : childStart k i.1 + stepLen (shellColor k i) - 1 + 1 = shellLen (k + 1) := by omega
    rw [hwrapk, childStart_zero, hsum, Nat.mod_self]
  · have hlt : i.1 + 1 < shellLen k := by omega
    have hnowrapk : (i + 1).1 = i.1 + 1 := by rw [hi1, Nat.mod_eq_of_lt hlt]
    have hsucc : childStart k i.1 + stepLen (shellColor k i) = childStart k (i.1 + 1) :=
      (childStart_succ k i.2).symm
    have hlt1 : childStart k (i.1 + 1) < shellLen (k + 1) :=
      childStart_lt_shellLen k ⟨i.1 + 1, hlt⟩
    have hsum : childStart k i.1 + stepLen (shellColor k i) - 1 + 1 =
        childStart k (i.1 + 1) := by omega
    rw [hnowrapk, hsum, Nat.mod_eq_of_lt hlt1]

theorem leftBridge_eq_childStart_sub_one (k : ℕ) (i : Fin (shellLen k)) :
    leftBridge k i = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ - 1 := by
  refine eq_sub_of_add_eq ?_
  rw [leftBridge_def, rightBridge_add_one, sub_add_cancel]

theorem leftBridge_val (k : ℕ) (i : Fin (shellLen k)) :
    (leftBridge k i).1 = (childStart k i.1 + shellLen (k + 1) - 1) % shellLen (k + 1) := by
  have hlen1 := fourteen_le_shellLen_succ k
  have hadd : leftBridge k i + 1 = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ := by
    rw [leftBridge_eq_childStart_sub_one, sub_add_cancel]
  have hval := congrArg Fin.val hadd
  rw [fin_val_add_one_eq (by omega)] at hval
  dsimp at hval
  have hlt := (leftBridge k i).2
  by_cases hwrap : (leftBridge k i).1 + 1 = shellLen (k + 1)
  · have hc0 : childStart k i.1 = 0 := by rw [← hval, hwrap, Nat.mod_self]
    rw [hc0, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt' : (leftBridge k i).1 + 1 < shellLen (k + 1) := by omega
    have hce : childStart k i.1 = (leftBridge k i).1 + 1 := by
      rw [← hval, Nat.mod_eq_of_lt hlt']
    rw [hce]
    have heq : (leftBridge k i).1 + 1 + shellLen (k + 1) - 1 =
        (leftBridge k i).1 + shellLen (k + 1) := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem rightBridge_injective (k : ℕ) : Function.Injective (rightBridge k) := by
  intro i₁ i₂ h
  obtain ⟨_, _, huniq⟩ := exists_unique_parentOf k (rightBridge k i₁)
  have hmem : ∀ i : Fin (shellLen k),
      childStart k i.1 ≤ (rightBridge k i).1 ∧
        (rightBridge k i).1 < childStart k (i.1 + 1) := fun i ↦ by
    simp only [rightBridge_val, childStart_succ k i.2, Fin.eta]
    have := two_le_stepLen (shellColor k i)
    omega
  exact (huniq i₁ (hmem i₁)).trans (huniq i₂ (h ▸ hmem i₂)).symm

theorem leftBridge_injective (k : ℕ) : Function.Injective (leftBridge k) := fun _ _ h ↦
  sub_left_injective (rightBridge_injective k h)

private lemma shellColor_childOffset (k : ℕ) (i : Fin (shellLen k)) {r : ℕ}
    (hr : r < stepLen (shellColor k i)) (hlt : childStart k i.1 + r < shellLen (k + 1)) :
    shellColor (k + 1) ⟨childStart k i.1 + r, hlt⟩ =
      (shellStep (shellColor k i))[r]'(by rw [shellStep_length]; exact hr) := by
  dsimp only [shellColor, childStart, shellColors_succ]
  exact getElem_flatMap_shellStep (shellColors k) i.2 (by rw [shellStep_length]; exact hr)

private lemma shellStep_getElem_zero (b : Bool) (h : 0 < (shellStep b).length) :
    (shellStep b)[0] = true := by cases b <;> rfl

private lemma shellStep_getElem_one (b : Bool) (h : 1 < (shellStep b).length) :
    (shellStep b)[1] = b := by cases b <;> rfl

private lemma shellStep_getElem_last (b : Bool) (h : stepLen b - 1 < (shellStep b).length) :
    (shellStep b)[stepLen b - 1] = false := by cases b <;> rfl

@[simp, grind =]
theorem shellColor_childStart_eq_true (k : ℕ) (i : Fin (shellLen k)) :
    shellColor (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩ = true := by
  have h := shellColor_childOffset k i (r := 0)
    (by have := two_le_stepLen (shellColor k i); omega) (childStart_lt_shellLen k i)
  exact h.trans (shellStep_getElem_zero _ _)

@[simp, grind =]
theorem shellColor_childStart_add_one (k : ℕ) (i : Fin (shellLen k)) :
    shellColor (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ =
      shellColor k i := by
  have h := shellColor_childOffset k i (r := 1)
    (by have := two_le_stepLen (shellColor k i); omega) (childStart_add_one_lt_shellLen k i)
  exact h.trans (shellStep_getElem_one _ _)

theorem shellColor_childStart_add_one_eq_true (k : ℕ) (i : Fin (shellLen k))
    (hblue : shellColor k i = true) :
    shellColor (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ = true := by
  rw [shellColor_childStart_add_one, hblue]

@[simp, grind =]
theorem shellColor_rightBridge_eq_false (k : ℕ) (i : Fin (shellLen k)) :
    shellColor (k + 1) (rightBridge k i) = false := by
  have h2 := two_le_stepLen (shellColor k i)
  have hlt : childStart k i.1 + (stepLen (shellColor k i) - 1) < shellLen (k + 1) := by
    have := (rightBridge k i).2; rw [rightBridge_val] at this; omega
  have heq : rightBridge k i = ⟨childStart k i.1 + (stepLen (shellColor k i) - 1), hlt⟩ := by
    ext; dsimp; rw [rightBridge_val]; omega
  rw [heq, shellColor_childOffset k i (by omega) hlt]
  exact shellStep_getElem_last _ _

@[simp, grind =]
theorem shellColor_leftBridge_eq_false (k : ℕ) (i : Fin (shellLen k)) :
    shellColor (k + 1) (leftBridge k i) = false :=
  shellColor_rightBridge_eq_false k (i - 1)

theorem shellColor_eq_false_iff_exists_rightBridge (k : ℕ) (j : Fin (shellLen (k + 1))) :
    shellColor (k + 1) j = false ↔ ∃ i : Fin (shellLen k), j = rightBridge k i := by
  constructor
  · intro hj
    obtain ⟨i, ⟨hlo, hhi⟩, -⟩ := exists_unique_parentOf k j
    rw [childStart_succ k i.2] at hhi
    cases hc : shellColor k i
    · rw [hc, stepLen_false] at hhi
      rcases (by omega : j.1 = childStart k i.1 ∨ j.1 = childStart k i.1 + 1) with h0 | h1
      · have heq : j = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ := Fin.ext h0
        have ht := shellColor_childStart_eq_true k i; rw [heq, ht] at hj; cases hj
      · refine ⟨i, Fin.ext ?_⟩; rw [rightBridge_val, hc, stepLen_false]; omega
    · rw [hc, stepLen_true] at hhi
      rcases (by omega : j.1 = childStart k i.1 ∨
          j.1 = childStart k i.1 + 1 ∨ j.1 = childStart k i.1 + 2) with h0 | h1 | h2
      · have heq : j = ⟨childStart k i.1, childStart_lt_shellLen k i⟩ := Fin.ext h0
        have ht := shellColor_childStart_eq_true k i; rw [heq, ht] at hj; cases hj
      · have heq : j = ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩ := Fin.ext h1
        have ht := shellColor_childStart_add_one_eq_true k i hc; rw [heq, ht] at hj; cases hj
      · refine ⟨i, Fin.ext ?_⟩; rw [rightBridge_val, hc, stepLen_true]; omega
  · rintro ⟨i, rfl⟩; exact shellColor_rightBridge_eq_false k i

/-! ### 2. Vertex Type `X7Vertex`, Generating Triangles, and Complex `X7` -/

/-- Vertices of the $7$-valent equilateral triangle complex $X_7$, arranged radially as a
`.center` vertex surrounded by concentric shells `.shell k i` (`k : ℕ`, `i : Fin (shellLen k)`).
-/
inductive X7Vertex : Type
  | center : X7Vertex
  | shell (k : ℕ) (i : Fin (shellLen k)) : X7Vertex
  deriving DecidableEq

/-- The radial shell level of a vertex in $X_7$: `0` for `.center` and `k + 1` for
`.shell k i`. -/
def X7Vertex.radius : X7Vertex → ℕ
  | .center => 0
  | .shell k _ => k + 1

@[simp, grind =] theorem X7Vertex.radius_center : X7Vertex.radius .center = 0 := rfl
@[simp, grind =]
theorem X7Vertex.radius_shell (k : ℕ) (i : Fin (shellLen k)) :
    X7Vertex.radius (.shell k i) = k + 1 := rfl

/-- $X_7$ has infinitely many vertices. -/
theorem X7Vertex_infinite : Infinite X7Vertex :=
  Infinite.of_injective (fun k : ℕ ↦ X7Vertex.shell k 0) fun _ _ h ↦
    (X7Vertex.shell.inj h).1

private lemma fin_ne_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n) : a ≠ a + 1 := by
  intro h
  have := congrArg Fin.val h
  rw [fin_val_add_one_eq hn] at this
  by_cases ha : a.1 + 1 = n
  · rw [ha, Nat.mod_self] at this; omega
  · have hlt : a.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at this; omega

private lemma fin_pair_eq_of_succ_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a b : Fin n}
    (h : ({a, a + 1} : Finset (Fin n)) = {b, b + 1}) : a = b := by
  have h1 : a ∈ ({b, b + 1} : Finset (Fin n)) := h ▸ Finset.mem_insert_self a {a + 1}
  have h2 : a + 1 ∈ ({b, b + 1} : Finset (Fin n)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (a + 1))
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl
  · rfl
  · rcases h2 with hba | hbb
    · exfalso
      have hval := congrArg Fin.val hba
      rw [fin_val_add_one_eq (by omega), fin_val_add_one_eq (by omega)] at hval
      by_cases hb1 : b.1 + 1 = n
      · rw [hb1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · have hlt : b.1 + 1 < n := by omega
        rw [Nat.mod_eq_of_lt hlt] at hval
        by_cases hb2 : b.1 + 1 + 1 = n
        · rw [hb2, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    · exfalso
      exact fin_ne_add_one (by omega) (b + 1) hbb.symm

/-- Central triangle `i` around `.center` in $D(1)$: `{.center, .shell 0 i, .shell 0 (i + 1)}`. -/
def centerTri (i : Fin (shellLen 0)) : Finset X7Vertex :=
  {.center, .shell 0 i, .shell 0 (i + 1)}

theorem centerTri_def (i : Fin (shellLen 0)) :
    centerTri i = {.center, .shell 0 i, .shell 0 (i + 1)} := rfl

/-- Bridge triangle connecting the ring edge `{.shell k i, .shell k (i + 1)}` on shell `k` to its
bridge vertex `.shell (k + 1) (rightBridge k i)` on shell `k + 1`. -/
def bridgeTri (k : ℕ) (i : Fin (shellLen k)) : Finset X7Vertex :=
  {.shell k i, .shell k (i + 1), .shell (k + 1) (rightBridge k i)}

theorem bridgeTri_def (k : ℕ) (i : Fin (shellLen k)) :
    bridgeTri k i = {.shell k i, .shell k (i + 1), .shell (k + 1) (rightBridge k i)} := rfl

/-- First fan triangle rooted at `.shell k i`, spanning the left bridge and first child on shell
`k + 1`. -/
def fanTri1 (k : ℕ) (i : Fin (shellLen k)) : Finset X7Vertex :=
  {.shell k i, .shell (k + 1) (leftBridge k i),
    .shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩}

theorem fanTri1_def (k : ℕ) (i : Fin (shellLen k)) :
    fanTri1 k i = {.shell k i, .shell (k + 1) (leftBridge k i),
      .shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩} := rfl

/-- Second fan triangle rooted at `.shell k i`, spanning its first two children on shell
`k + 1`. -/
def fanTri2 (k : ℕ) (i : Fin (shellLen k)) : Finset X7Vertex :=
  {.shell k i, .shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩,
    .shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩}

theorem fanTri2_def (k : ℕ) (i : Fin (shellLen k)) :
    fanTri2 k i = {.shell k i,
      .shell (k + 1) ⟨childStart k i.1, childStart_lt_shellLen k i⟩,
      .shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩} := rfl

/-- Third fan triangle rooted at a blue vertex `.shell k i` (`shellColor k i = true`), spanning its
second and third children on shell `k + 1`. -/
def fanTri3 (k : ℕ) (i : Fin (shellLen k)) (hblue : shellColor k i = true) : Finset X7Vertex :=
  {.shell k i,
    .shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩,
    .shell (k + 1) ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hblue⟩}

theorem fanTri3_def (k : ℕ) (i : Fin (shellLen k)) (hblue : shellColor k i = true) :
    fanTri3 k i hblue = {.shell k i,
      .shell (k + 1) ⟨childStart k i.1 + 1, childStart_add_one_lt_shellLen k i⟩,
      .shell (k + 1) ⟨childStart k i.1 + 2, childStart_add_two_lt_shellLen k i hblue⟩} := rfl

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

theorem centerTri_card (i : Fin (shellLen 0)) : (centerTri i).card = 3 := by
  apply card_triple_of_ne (by simp) (by simp)
  intro h
  exact fin_ne_add_one (by decide) i (eq_of_heq (X7Vertex.shell.inj h).2)

theorem bridgeTri_card (k : ℕ) (i : Fin (shellLen k)) : (bridgeTri k i).card = 3 := by
  apply card_triple_of_ne
  · intro h
    exact fin_ne_add_one (by have := seven_le_shellLen k; omega) i
      (eq_of_heq (X7Vertex.shell.inj h).2)
  · intro h; have := (X7Vertex.shell.inj h).1; omega
  · intro h; have := (X7Vertex.shell.inj h).1; omega

theorem fanTri1_card (k : ℕ) (i : Fin (shellLen k)) : (fanTri1 k i).card = 3 := by
  apply card_triple_of_ne (by simp) (by simp)
  intro h
  have h1 := congrArg (· + 1) (eq_of_heq (X7Vertex.shell.inj h).2)
  rw [leftBridge_eq_childStart_sub_one, sub_add_cancel] at h1
  exact fin_ne_add_one (by have := fourteen_le_shellLen_succ k; omega) _ h1

theorem fanTri2_card (k : ℕ) (i : Fin (shellLen k)) : (fanTri2 k i).card = 3 := by
  apply card_triple_of_ne (by simp) (by simp)
  intro h
  have hinj := congrArg Fin.val (eq_of_heq (X7Vertex.shell.inj h).2)
  dsimp at hinj; omega

theorem fanTri3_card (k : ℕ) (i : Fin (shellLen k)) (hblue : shellColor k i = true) :
    (fanTri3 k i hblue).card = 3 := by
  apply card_triple_of_ne (by simp) (by simp)
  intro h
  have hinj := congrArg Fin.val (eq_of_heq (X7Vertex.shell.inj h).2)
  dsimp at hinj; omega

/-- The generating family of $2$-simplices (triangles) of $X_7$. -/
def x7Triangles : Set (Finset X7Vertex) :=
  {T | (∃ i, T = centerTri i) ∨ (∃ k i, T = bridgeTri k i) ∨
    (∃ k i, T = fanTri1 k i) ∨ (∃ k i, T = fanTri2 k i) ∨
    (∃ k i hblue, T = fanTri3 k i hblue)}

theorem x7Triangles_def :
    x7Triangles = {T | (∃ i, T = centerTri i) ∨ (∃ k i, T = bridgeTri k i) ∨
      (∃ k i, T = fanTri1 k i) ∨ (∃ k i, T = fanTri2 k i) ∨
      (∃ k i hblue, T = fanTri3 k i hblue)} := rfl

@[simp, grind =]
theorem mem_x7Triangles_iff {T : Finset X7Vertex} :
    T ∈ x7Triangles ↔ (∃ i, T = centerTri i) ∨ (∃ k i, T = bridgeTri k i) ∨
      (∃ k i, T = fanTri1 k i) ∨ (∃ k i, T = fanTri2 k i) ∨
      (∃ k i hblue, T = fanTri3 k i hblue) := Iff.rfl

theorem card_eq_three_of_mem_x7Triangles {T : Finset X7Vertex} (hT : T ∈ x7Triangles) :
    T.card = 3 := by
  rcases hT with ⟨i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, rfl⟩ | ⟨k, i, hb, rfl⟩
  · exact centerTri_card i
  · exact bridgeTri_card k i
  · exact fanTri1_card k i
  · exact fanTri2_card k i
  · exact fanTri3_card k i hb

/-- The infinite $7$-valent equilateral triangle complex $X_7$ constructed radially from
`x7Triangles`. -/
def X7 : AbstractSimplicialComplex X7Vertex :=
  simplicialComplexOfTriangles x7Triangles

theorem X7_def : X7 = simplicialComplexOfTriangles x7Triangles := rfl

/-- Characterization of triangles (`2`-simplices) of `X7` as generating triangles `x7Triangles`. -/
theorem mem_triangles_X7_iff {T : Finset X7Vertex} :
    T ∈ triangles X7 ↔ T ∈ x7Triangles := by
  simp only [mem_triangles_iff, X7, mem_simplicialComplexOfTriangles_iff]
  constructor
  · rintro ⟨⟨_, ⟨v, rfl⟩ | ⟨T₀, hT₀, hsub⟩⟩, hc⟩
    · simp at hc
    · have hc0 := card_eq_three_of_mem_x7Triangles hT₀
      rwa [Finset.eq_of_subset_of_card_le hsub (by omega)]
  · intro hT
    have hc := card_eq_three_of_mem_x7Triangles hT
    exact ⟨⟨Finset.card_pos.mp (by omega), Or.inr ⟨T, hT, Finset.Subset.rfl⟩⟩, hc⟩

end Papers.arxiv_2404_04389
