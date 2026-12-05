module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "In How
   Ways Can You Play Stanley Solitaire?", arXiv:2406.15980, https://arxiv.org/abs/2406.15980.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.List.DropRight
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Init

/-!
# Stanley Solitaire: Positions, Legal Moves, Trajectories, Formulas, and Recurrences

This module formalizes the game rules, board normalization, trajectory enumeration, closed-form
expressions, worked examples, and two-pile dynamical programming recurrences from Shalosh B. Ekhad
and Doron Zeilberger, *In How Ways Can You Play Stanley Solitaire?* (`arXiv:2406.15980v1`):

1. **Board positions and zero-trimming** (`main.tex`, lines 62--106): `trimLeft`, `trimRight`,
   `trim`, and `IsNormalizedPosition`.
2. **Legal moves and game dynamics** (`main.tex`, lines 74--106): `rawMoveAt`, `moveAt`,
   `IsLegalMoveAt`, `legalMoveIndices`, and the strict candy-decrease law
   `(moveAt l i).sum + 1 = l.sum`.
3. **Complete game trajectories and play count** (`main.tex`, lines 107--135 and 170):
   `solitaireCount`, `completePlayTraces`, and `length_completePlayTraces`.
4. **Young--Frobenius--MacMahon formula `(YFM)` and three-pile formula** (`main.tex`,
   lines 147--150 and 212--215): `yfmNumerator`, `yfmDenominator`, `yfmFormula`, `yfmFormulaRat`,
   `threePilePoly`, and `threePileFormulaRat`.
5. **Worked examples and two-pile recurrences** (`main.tex`, lines 37, 67--90, 111--135,
   169--184): the 8-pile legal moves, complete play traces for `[2, 1]` and `[2, 2, 1]`, and the
   recurrences for `S([a₁, a₂])`, `S([a₂, a₁])`, and `S([a₁, 0, a₂])`.
-/

public section

namespace Papers.arxiv_2406_15980

open Finset

/-! ### Board Positions and Leading/Trailing Zero Removal -/

/-- Remove all leading zeroes from a list of candy pile sizes (`main.tex`, lines 105--106). -/
@[expose] def trimLeft (l : List ℕ) : List ℕ :=
  l.dropWhile (· == 0)

/-- Defining equation for `trimLeft`. -/
theorem trimLeft_def (l : List ℕ) : trimLeft l = l.dropWhile (· == 0) := rfl

@[simp, grind =]
theorem trimLeft_nil : trimLeft [] = [] := rfl

@[simp, grind =]
theorem trimLeft_cons_zero (l : List ℕ) : trimLeft (0 :: l) = trimLeft l := rfl

@[simp, grind =]
theorem trimLeft_cons_of_ne_zero {a : ℕ} (ha : a ≠ 0) (l : List ℕ) :
    trimLeft (a :: l) = a :: l := by
  simp [trimLeft, ha]

/-- Remove all trailing zeroes from a list of candy pile sizes (`main.tex`, lines 89--90 and
105--106). -/
@[expose] def trimRight (l : List ℕ) : List ℕ :=
  (trimLeft l.reverse).reverse

/-- Defining equation for `trimRight`. -/
theorem trimRight_def (l : List ℕ) : trimRight l = (trimLeft l.reverse).reverse := rfl

@[simp, grind =]
theorem trimRight_nil : trimRight [] = [] := rfl

@[simp, grind =]
theorem trimRight_append_zero (l : List ℕ) : trimRight (l ++ [0]) = trimRight l := by
  simp [trimRight]

/-- Normalize a board position by removing all leading and trailing zeroes (`main.tex`,
lines 89--90 and 105--106). -/
@[expose] def trim (l : List ℕ) : List ℕ :=
  trimRight (trimLeft l)

/-- Defining equation for `trim`. -/
theorem trim_def (l : List ℕ) : trim l = trimRight (trimLeft l) := rfl

@[simp, grind =]
theorem trim_nil : trim [] = [] := rfl

@[simp, grind =]
theorem trim_cons_zero (l : List ℕ) : trim (0 :: l) = trim l := rfl

/-- A board position `[a₁, ..., aₖ]` is normalized if it is empty or its leftmost and rightmost
piles are strictly positive (`main.tex`, lines 94--98 and 105--106). -/
@[expose] def IsNormalizedPosition (l : List ℕ) : Prop :=
  trim l = l

/-- Defining equation for `IsNormalizedPosition`. -/
theorem isNormalizedPosition_iff (l : List ℕ) : IsNormalizedPosition l ↔ trim l = l := Iff.rfl

@[simp, grind =]
theorem sum_trimLeft (l : List ℕ) : (trimLeft l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha; simpa [trimLeft] using ih
    · simp [trimLeft, ha]

@[simp, grind =]
theorem sum_trimRight (l : List ℕ) : (trimRight l).sum = l.sum := by
  rw [trimRight, List.sum_reverse, sum_trimLeft, List.sum_reverse]

@[simp, grind =]
theorem sum_trim (l : List ℕ) : (trim l).sum = l.sum := by
  rw [trim, sum_trimRight, sum_trimLeft]

@[simp, grind =]
theorem trimLeft_idem (l : List ℕ) : trimLeft (trimLeft l) = trimLeft l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha; simpa using ih
    · simp [ha]

@[simp, grind =]
theorem trimRight_idem (l : List ℕ) : trimRight (trimRight l) = trimRight l := by
  simp [trimRight]

private theorem trimLeft_append_of_ne_nil {l : List ℕ} (h : trimLeft l ≠ []) (r : List ℕ) :
    trimLeft (l ++ r) = trimLeft l ++ r := by
  induction l with
  | nil => contradiction
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha
      rw [trimLeft_cons_zero] at h
      simpa using ih h
    · simp [ha]

private theorem trimLeft_append_zero_of_eq_nil {l : List ℕ} (h : trimLeft l = []) :
    trimLeft (l ++ [0]) = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : a = 0
    · subst ha
      rw [trimLeft_cons_zero] at h
      simpa using ih h
    · simp [ha] at h

@[simp, grind =]
theorem trim_append_zero (l : List ℕ) : trim (l ++ [0]) = trim l := by
  by_cases h : trimLeft l = []
  · simp [trim, h, trimLeft_append_zero_of_eq_nil h]
  · simp [trim, trimLeft_append_of_ne_nil h [0]]

private theorem head_trimLeft_ne_zero {l : List ℕ} {x : ℕ} {xs : List ℕ}
    (h : trimLeft l = x :: xs) : x ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hb : b = 0
    · subst hb
      rw [trimLeft_cons_zero] at h
      exact ih h
    · rw [trimLeft_cons_of_ne_zero hb] at h
      obtain ⟨rfl, _⟩ := List.cons.inj h
      exact hb

@[simp, grind =]
theorem trim_idem (l : List ℕ) : trim (trim l) = trim l := by
  rw [trim_def (trim l), trim_def l]
  generalize hm : trimLeft l = m
  cases m with
  | nil => rfl
  | cons x xs =>
    have hx : x ≠ 0 := head_trimLeft_ne_zero hm
    have hne : trimLeft xs.reverse ≠ [] →
        trimLeft (xs.reverse ++ [x]) = trimLeft xs.reverse ++ [x] :=
      fun h ↦ trimLeft_append_of_ne_nil h [x]
    by_cases hxs : trimLeft xs.reverse = []
    · have htr : trimLeft (xs.reverse ++ [x]) = [x] := by
        have h0 : ∀ r : List ℕ, trimLeft r = [] → trimLeft (r ++ [x]) = [x] := by
          intro r hr
          induction r with
          | nil => simp [hx]
          | cons b bs ih =>
            by_cases hb : b = 0
            · subst hb; rw [trimLeft_cons_zero] at hr; simpa using ih hr
            · simp [hb] at hr
        exact h0 xs.reverse hxs
      simp [trimRight, htr, hx]
    · have htr := hne hxs
      have hxs2 : trimLeft (trimLeft xs.reverse) ≠ [] := by rw [trimLeft_idem]; exact hxs
      have htr2 : trimLeft (trimLeft xs.reverse ++ [x]) = trimLeft xs.reverse ++ [x] := by
        simpa using trimLeft_append_of_ne_nil hxs2 [x]
      simp [trimRight, htr, htr2, hx]

theorem isNormalizedPosition_trim (l : List ℕ) : IsNormalizedPosition (trim l) :=
  trim_idem l

private theorem trimLeft_length_le (l : List ℕ) : (trimLeft l).length ≤ l.length :=
  List.length_dropWhile_le _ l

private theorem trim_length_le (l : List ℕ) : (trim l).length ≤ l.length := by
  rw [trim_def, trimRight_def, List.length_reverse]
  exact (trimLeft_length_le _).trans (by rw [List.length_reverse]; exact trimLeft_length_le l)

private theorem trimLeft_eq_self_iff (l : List ℕ) :
    trimLeft l = l ↔ ∀ h : l ≠ [], 0 < l.head h := by
  cases l with
  | nil => simp
  | cons a as =>
    by_cases ha : a = 0
    · subst ha
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hlen := congrArg List.length h
        have hle := trimLeft_length_le as
        rw [trimLeft_cons_zero] at hlen
        simp at hlen
        omega
      · exact absurd (h (List.cons_ne_nil 0 as)) (by simp)
    · simp [ha, Nat.pos_of_ne_zero]

/-- A board position `l` is normalized if and only if, whenever `l` is nonempty, both its first
pile and its last pile are strictly positive (`main.tex`, lines 94--98 and 105--106). -/
theorem isNormalizedPosition_iff_head_last (l : List ℕ) :
    IsNormalizedPosition l ↔ ∀ h : l ≠ [], 0 < l.head h ∧ 0 < l.getLast h := by
  constructor
  · intro hnorm hne
    have hhead : 0 < l.head hne := by
      cases l with
      | nil => contradiction
      | cons a as =>
        by_contra hle
        simp only [List.head_cons] at hle
        have ha : a = 0 := by omega
        subst ha
        have hlen := congrArg List.length hnorm
        rw [trim_cons_zero] at hlen
        have hle' := trim_length_le as
        simp at hlen
        omega
    have htl : trimLeft l = l := (trimLeft_eq_self_iff l).mpr fun _ ↦ hhead
    have hrev : trimLeft l.reverse = l.reverse := by
      have ht := hnorm
      rw [isNormalizedPosition_iff, trim_def, htl, trimRight_def] at ht
      simpa using congrArg List.reverse ht
    have hlast : 0 < l.getLast hne := by
      have hrev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      have hpos := (trimLeft_eq_self_iff l.reverse).mp hrev hrev_ne
      rwa [List.head_reverse] at hpos
    exact ⟨hhead, hlast⟩
  · intro h
    by_cases hne : l = []
    · subst hne; rfl
    · have htl : trimLeft l = l := (trimLeft_eq_self_iff l).mpr fun _ ↦ (h hne).1
      have hrev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
      have hrev : trimLeft l.reverse = l.reverse :=
        (trimLeft_eq_self_iff l.reverse).mpr fun _ ↦ by
          rw [List.head_reverse]
          exact (h hne).2
      rw [IsNormalizedPosition, trim_def, htl, trimRight_def, hrev, List.reverse_reverse]

theorem trim_eq_nil_iff_sum_eq_zero (l : List ℕ) : trim l = [] ↔ l.sum = 0 := by
  constructor
  · intro h
    have hs := sum_trim l
    rw [h, List.sum_nil] at hs
    exact hs.symm
  · intro h
    have htl : trimLeft l = [] := by
      induction l with
      | nil => rfl
      | cons a as ih =>
        simp only [List.sum_cons, Nat.add_eq_zero_iff] at h
        rw [h.1, trimLeft_cons_zero]
        exact ih h.2
    simp [trim, htl]

theorem sum_trim_eq_zero_iff (l : List ℕ) : (trim l).sum = 0 ↔ trim l = [] := by
  rw [sum_trim, trim_eq_nil_iff_sum_eq_zero]

@[simp, grind =]
theorem trim_singleton_of_pos {a : ℕ} (ha : 0 < a) : trim [a] = [a] := by
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp [trim, trimRight, trimLeft, hne]

@[simp, grind =]
theorem trim_pair_of_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : trim [a, b] = [a, b] := by
  have ha' : a ≠ 0 := Nat.ne_of_gt ha
  have hb' : b ≠ 0 := Nat.ne_of_gt hb
  simp [trim, trimRight, trimLeft, ha', hb']

@[simp, grind =]
theorem trim_triple_of_pos {a b c : ℕ} (ha : 0 < a) (hc : 0 < c) :
    trim [a, b, c] = [a, b, c] := by
  have ha' : a ≠ 0 := Nat.ne_of_gt ha
  have hc' : c ≠ 0 := Nat.ne_of_gt hc
  simp [trim, trimRight, trimLeft, ha', hc']

/-! ### Legal Moves and Candy Count Decrease -/

/-- The untrimmed board configuration after performing a move at `0`-based pile index `i`:
exchange `l.getD i 0` with `l.getD (i + 1) 0` and eat one candy from the pile originally at `i`
(`main.tex`, lines 100--105). -/
@[expose] def rawMoveAt (l : List ℕ) (i : ℕ) : List ℕ :=
  l.take i ++ [l.getD (i + 1) 0, l.getD i 0 - 1] ++ l.drop (i + 2)

/-- Defining equation for `rawMoveAt`. -/
theorem rawMoveAt_def (l : List ℕ) (i : ℕ) :
    rawMoveAt l i = l.take i ++ [l.getD (i + 1) 0, l.getD i 0 - 1] ++ l.drop (i + 2) := rfl

/-- The normalized board position resulting from a move at `0`-based pile index `i` (`main.tex`,
lines 100--106). -/
@[expose] def moveAt (l : List ℕ) (i : ℕ) : List ℕ :=
  trim (rawMoveAt l i)

/-- Defining equation for `moveAt`. -/
theorem moveAt_def (l : List ℕ) (i : ℕ) : moveAt l i = trim (rawMoveAt l i) := rfl

/-- A move at `0`-based pile index `i` is legal if `i < l.length` and the left pile `l.getD i 0`
is strictly larger than the adjacent right pile `l.getD (i + 1) 0` (with the implied pile at
`i + 1 = l.length` empty; `main.tex`, lines 74--75 and 100--105). -/
@[expose] def IsLegalMoveAt (l : List ℕ) (i : ℕ) : Prop :=
  i < l.length ∧ l.getD (i + 1) 0 < l.getD i 0

/-- Defining equivalence for `IsLegalMoveAt`. -/
theorem isLegalMoveAt_iff (l : List ℕ) (i : ℕ) :
    IsLegalMoveAt l i ↔ i < l.length ∧ l.getD (i + 1) 0 < l.getD i 0 := Iff.rfl

instance instDecidableIsLegalMoveAt (l : List ℕ) (i : ℕ) : Decidable (IsLegalMoveAt l i) :=
  inferInstanceAs (Decidable (i < l.length ∧ l.getD (i + 1) 0 < l.getD i 0))

/-- For an adjacent pair at `0`-based index `i` with `i + 1 < l.length`, a move at `i` is legal
if and only if `l[i + 1] < l[i]` (`main.tex`, lines 100--105). -/
theorem isLegalMoveAt_lt_iff {l : List ℕ} {i : ℕ} (hi : i + 1 < l.length) :
    IsLegalMoveAt l i ↔ l[i + 1] < l[i] := by
  have hi0 : i < l.length := Nat.lt_of_succ_lt hi
  rw [isLegalMoveAt_iff, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi0, Option.getD_some, Option.getD_some]
  exact and_iff_right hi0

/-- Untrimmed move formula for an interior adjacent pair `i + 1 < l.length` (`main.tex`,
lines 100--105). -/
theorem rawMoveAt_lt {l : List ℕ} {i : ℕ} (hi : i + 1 < l.length) :
    rawMoveAt l i = l.take i ++ [l[i + 1], l[i] - 1] ++ l.drop (i + 2) := by
  have hi0 : i < l.length := Nat.lt_of_succ_lt hi
  rw [rawMoveAt_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi0, Option.getD_some, Option.getD_some]

/-- For any nonempty normalized position `l`, eating from the last pile `l.length - 1` is always a
legal move (`main.tex`, lines 105--106). -/
theorem isLegalMoveAt_last_of_isNormalized {l : List ℕ} (hnorm : IsNormalizedPosition l)
    (hne : l ≠ []) : IsLegalMoveAt l (l.length - 1) := by
  have hpos_len : 0 < l.length := List.length_pos_of_ne_nil hne
  have hi : l.length - 1 < l.length := Nat.sub_lt hpos_len Nat.zero_lt_one
  have hlast_pos : 0 < l[l.length - 1] := by
    rw [← List.getLast_eq_getElem hne]
    exact ((isNormalizedPosition_iff_head_last l).mp hnorm hne).2
  have heq : l.length - 1 + 1 = l.length := Nat.sub_add_cancel hpos_len
  rw [isLegalMoveAt_iff]
  refine ⟨hi, ?_⟩
  rw [heq, List.getD_eq_getElem?_getD, List.getElem?_eq_none le_rfl, Option.getD_none,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hlast_pos

/-- Untrimmed move formula at the last pile `l.length - 1` of a nonempty position `l` (`main.tex`,
lines 105--106). -/
theorem rawMoveAt_last {l : List ℕ} (hne : l ≠ []) :
    rawMoveAt l (l.length - 1) =
      l.dropLast ++ [0, l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne)
        Nat.zero_lt_one) - 1] := by
  have hpos_len : 0 < l.length := List.length_pos_of_ne_nil hne
  have hi : l.length - 1 < l.length := Nat.sub_lt hpos_len Nat.zero_lt_one
  have heq : l.length - 1 + 1 = l.length := Nat.sub_add_cancel hpos_len
  rw [rawMoveAt_def, ← List.dropLast_eq_take, heq, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none le_rfl, Option.getD_none, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some,
    List.drop_eq_nil_of_le (by omega), List.append_nil]

/-- The ordered list of all `0`-based legal move indices from position `l`. -/
@[expose] def legalMoveIndices (l : List ℕ) : List ℕ :=
  (List.range l.length).filter fun i ↦ decide (l.getD (i + 1) 0 < l.getD i 0)

/-- Defining equation for `legalMoveIndices`. -/
theorem legalMoveIndices_def (l : List ℕ) :
    legalMoveIndices l =
      (List.range l.length).filter fun i ↦ decide (l.getD (i + 1) 0 < l.getD i 0) := rfl

@[simp, grind =]
theorem mem_legalMoveIndices_iff (l : List ℕ) (i : ℕ) :
    i ∈ legalMoveIndices l ↔ IsLegalMoveAt l i := by
  simp [legalMoveIndices, IsLegalMoveAt]

@[simp, grind =]
theorem legalMoveIndices_nil : legalMoveIndices [] = [] := rfl

/-- The list of normalized next positions reachable in one legal move from `l`. -/
@[expose] def legalNextPositions (l : List ℕ) : List (List ℕ) :=
  (legalMoveIndices l).map (moveAt l)

/-- Defining equation for `legalNextPositions`. -/
theorem legalNextPositions_def (l : List ℕ) :
    legalNextPositions l = (legalMoveIndices l).map (moveAt l) := rfl

/-- One legal move in Stanley Solitaire eats exactly one candy (`main.tex`, lines 74--75). -/
theorem sum_rawMoveAt_add_one {l : List ℕ} {i : ℕ} (h : IsLegalMoveAt l i) :
    (rawMoveAt l i).sum + 1 = l.sum := by
  rcases h with ⟨hi, hlt⟩
  have hpos : 0 < l.getD i 0 := Nat.zero_lt_of_lt hlt
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero =>
      cases as with
      | nil =>
        simp only [List.getD_cons_zero] at hpos
        simp only [rawMoveAt, List.take, List.getD_cons_succ, List.getD_nil, List.getD_cons_zero,
          List.drop, List.nil_append, List.append_nil, List.sum_cons, List.sum_nil]
        omega
      | cons b bs =>
        simp only [List.getD_cons_zero] at hpos
        simp only [rawMoveAt, List.take, List.getD_cons_succ, List.getD_cons_zero,
          List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append, List.sum_cons]
        omega
    | succ j =>
      have hj : j < as.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getD_cons_succ] at hlt hpos
      have hrec := ih hj hlt hpos
      simp only [rawMoveAt, List.take_succ_cons, List.getD_cons_succ, List.drop_succ_cons,
        List.cons_append, List.sum_cons] at hrec ⊢
      omega

/-- Every legal move strictly decreases the total number of candies on the board by `1`. -/
theorem sum_moveAt_add_one {l : List ℕ} {i : ℕ} (h : IsLegalMoveAt l i) :
    (moveAt l i).sum + 1 = l.sum := by
  rw [moveAt, sum_trim, sum_rawMoveAt_add_one h]

theorem sum_moveAt_lt {l : List ℕ} {i : ℕ} (h : IsLegalMoveAt l i) :
    (moveAt l i).sum < l.sum := by
  have hsum := sum_moveAt_add_one h
  omega

/-! ### Complete Game Trajectories and Stanley Solitaire Play Count `S(l)` -/

/-- Structural auxiliary recursion for `solitaireCount`, fuel-indexed by the exact total candy count
`l.sum`. -/
@[expose] def solitaireCountAux : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, l =>
      let t := trim l
      ((legalMoveIndices t).map fun i ↦ solitaireCountAux fuel (moveAt t i)).sum

/-- The number of ways `S(l)` to legally eat all candies in Stanley Solitaire starting from board
position `l` (`main.tex`, lines 109 and 170). -/
@[expose] def solitaireCount (l : List ℕ) : ℕ :=
  solitaireCountAux l.sum l

/-- Defining equation for `solitaireCount`. -/
theorem solitaireCount_def (l : List ℕ) : solitaireCount l = solitaireCountAux l.sum l := rfl

/-- Structural auxiliary recursion for `completePlayTraces`, fuel-indexed by `l.sum`. -/
@[expose] def completePlayTracesAux : ℕ → List ℕ → List (List (List ℕ))
  | 0, _ => [[[]]]
  | fuel + 1, l =>
      let t := trim l
      (legalMoveIndices t).flatMap fun i ↦
        (completePlayTracesAux fuel (moveAt t i)).map (t :: ·)

/-- All complete legal game trajectories (lists of normalized board positions from `trim l` down to
`[]`) starting from `l` (`main.tex`, lines 114--135). -/
@[expose] def completePlayTraces (l : List ℕ) : List (List (List ℕ)) :=
  completePlayTracesAux l.sum l

/-- Defining equation for `completePlayTraces`. -/
theorem completePlayTraces_def (l : List ℕ) :
    completePlayTraces l = completePlayTracesAux l.sum l := rfl

@[simp, grind =]
theorem solitaireCount_nil : solitaireCount [] = 1 := rfl

@[simp, grind =]
theorem solitaireCount_trim (l : List ℕ) : solitaireCount (trim l) = solitaireCount l := by
  rw [solitaireCount_def, solitaireCount_def, sum_trim]
  cases h : l.sum with
  | zero => rfl
  | succ fuel => simp [solitaireCountAux]

theorem solitaireCount_eq_one_of_sum_eq_zero {l : List ℕ} (h : l.sum = 0) :
    solitaireCount l = 1 := by
  rw [solitaireCount_def, h]; rfl

theorem solitaireCount_eq_sum_of_sum_pos {l : List ℕ} (h : 0 < l.sum) :
    solitaireCount l =
      ((legalMoveIndices (trim l)).map fun i ↦ solitaireCount (moveAt (trim l) i)).sum := by
  rw [solitaireCount_def]
  obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [hfuel, solitaireCountAux]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hsum := sum_moveAt_add_one ((mem_legalMoveIndices_iff (trim l) i).mp hi)
  rw [sum_trim, hfuel] at hsum
  have hfuel_eq : fuel = (moveAt (trim l) i).sum := by omega
  rw [hfuel_eq, ← solitaireCount_def]

theorem solitaireCount_eq_sum_of_isNormalized {l : List ℕ} (hnorm : IsNormalizedPosition l)
    (hne : l ≠ []) :
    solitaireCount l = ((legalMoveIndices l).map fun i ↦ solitaireCount (moveAt l i)).sum := by
  have hpos : 0 < l.sum := by
    by_contra h0
    have hnil := (trim_eq_nil_iff_sum_eq_zero l).mpr (by omega)
    rw [hnorm] at hnil
    exact hne hnil
  rw [solitaireCount_eq_sum_of_sum_pos hpos, hnorm]

private theorem length_completePlayTracesAux (fuel : ℕ) (l : List ℕ) :
    (completePlayTracesAux fuel l).length = solitaireCountAux fuel l := by
  induction fuel generalizing l with
  | zero => rfl
  | succ fuel ih =>
    simp only [completePlayTracesAux, solitaireCountAux, List.length_flatMap, List.length_map, ih]

/-- The number of complete legal game trajectories from `l` to `[]` equals `solitaireCount l`. -/
theorem length_completePlayTraces (l : List ℕ) :
    (completePlayTraces l).length = solitaireCount l :=
  length_completePlayTracesAux l.sum l

@[simp, grind =]
theorem solitaireCount_singleton (a : ℕ) : solitaireCount [a] = 1 := by
  induction a with
  | zero => rfl
  | succ n ih =>
    have hnorm : trim [n + 1] = [n + 1] := trim_singleton_of_pos (Nat.succ_pos n)
    have hpos : 0 < ([n + 1] : List ℕ).sum := by simp
    rw [solitaireCount_eq_sum_of_sum_pos hpos, hnorm]
    have hleg : legalMoveIndices [n + 1] = [0] := by
      simp [legalMoveIndices]
    have hmove : moveAt [n + 1] 0 = trim [n] := by
      simp [moveAt, rawMoveAt, trim_cons_zero]
    simp [hleg, hmove, ih]

/-! ### Young--Frobenius--MacMahon Formula `(YFM)` and Three-Pile Formula -/

/-- Numerator of the Young--Frobenius--MacMahon formula `(YFM)` for a list `[a₁, ..., aₖ]`
(`main.tex`, lines 148--150):
`(a₁ + ... + aₖ)! * ∏_{0 ≤ i < j < k} (aᵢ - aⱼ + j - i)`. -/
@[expose] def yfmNumerator (a : List ℕ) : ℕ :=
  a.sum.factorial *
    ∏ i : Fin a.length, ∏ j ∈ Finset.Ioi i, ((a[i.1] + j.1) - (a[j.1] + i.1))

/-- Defining equation for `yfmNumerator`. -/
theorem yfmNumerator_def (a : List ℕ) :
    yfmNumerator a =
      a.sum.factorial *
        ∏ i : Fin a.length, ∏ j ∈ Finset.Ioi i, ((a[i.1] + j.1) - (a[j.1] + i.1)) := rfl

/-- Denominator of the Young--Frobenius--MacMahon formula `(YFM)` for `[a₁, ..., aₖ]`
(`main.tex`, lines 148--150):
`∏_{0 ≤ i < k} (aᵢ + k - 1 - i)!`. -/
@[expose] def yfmDenominator (a : List ℕ) : ℕ :=
  ∏ i : Fin a.length, (a[i.1] + (a.length - 1 - i.1)).factorial

/-- Defining equation for `yfmDenominator`. -/
theorem yfmDenominator_def (a : List ℕ) :
    yfmDenominator a = ∏ i : Fin a.length, (a[i.1] + (a.length - 1 - i.1)).factorial := rfl

theorem yfmDenominator_pos (a : List ℕ) : 0 < yfmDenominator a := by
  rw [yfmDenominator_def]
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _)

/-- The Young--Frobenius--MacMahon formula `(YFM)` in `ℕ` (`main.tex`, lines 148--150). -/
@[expose] def yfmFormula (a : List ℕ) : ℕ :=
  yfmNumerator a / yfmDenominator a

/-- Defining equation for `yfmFormula`. -/
theorem yfmFormula_def (a : List ℕ) : yfmFormula a = yfmNumerator a / yfmDenominator a := rfl

/-- The Young--Frobenius--MacMahon formula `(YFM)` in `ℚ` (`main.tex`, lines 148--150). -/
@[expose] def yfmFormulaRat (a : List ℕ) : ℚ :=
  (a.sum.factorial : ℚ) /
      (∏ i : Fin a.length, ((a[i.1] + (a.length - 1 - i.1)).factorial : ℚ)) *
    ∏ i : Fin a.length, ∏ j ∈ Finset.Ioi i,
      ((a[i.1] : ℚ) - (a[j.1] : ℚ) + (j.1 : ℚ) - (i.1 : ℚ))

/-- Defining equation for `yfmFormulaRat`. -/
theorem yfmFormulaRat_def (a : List ℕ) :
    yfmFormulaRat a =
      (a.sum.factorial : ℚ) /
          (∏ i : Fin a.length, ((a[i.1] + (a.length - 1 - i.1)).factorial : ℚ)) *
        ∏ i : Fin a.length, ∏ j ∈ Finset.Ioi i,
          ((a[i.1] : ℚ) - (a[j.1] : ℚ) + (j.1 : ℚ) - (i.1 : ℚ)) := rfl

/-- The degree-3 polynomial factor in the three-pile Fact for initial position `[b, c, a]` with
`a ≥ b ≥ c > 0` (`main.tex`, lines 212--215):
`a²b - a²c + ab² - 2abc + ac² - b²c + bc² + a² + 5ab - 6ac + 3b² - 6bc + 3c² + 4a + 6b - 9c + 3`. -/
@[expose] def threePilePoly (a b c : ℤ) : ℤ :=
  a ^ 2 * b - a ^ 2 * c + a * b ^ 2 - 2 * a * b * c + a * c ^ 2 - b ^ 2 * c + b * c ^ 2 +
    a ^ 2 + 5 * a * b - 6 * a * c + 3 * b ^ 2 - 6 * b * c + 3 * c ^ 2 +
    4 * a + 6 * b - 9 * c + 3

/-- Defining equation for `threePilePoly`. -/
theorem threePilePoly_def (a b c : ℤ) :
    threePilePoly a b c =
      a ^ 2 * b - a ^ 2 * c + a * b ^ 2 - 2 * a * b * c + a * c ^ 2 - b ^ 2 * c + b * c ^ 2 +
        a ^ 2 + 5 * a * b - 6 * a * c + 3 * b ^ 2 - 6 * b * c + 3 * c ^ 2 +
        4 * a + 6 * b - 9 * c + 3 := rfl

/-- Exact rational formula for `S([b, c, a])` in the three-pile Fact (`main.tex`,
lines 212--215). -/
@[expose] def threePileFormulaRat (a b c : ℕ) : ℚ :=
  ((a + b + c).factorial : ℚ) /
      (((a + 3).factorial : ℚ) * ((b + 1).factorial : ℚ) * (c.factorial : ℚ)) *
    (threePilePoly a b c : ℚ) * ((a : ℚ) - (b : ℚ) + 2)

/-- Defining equation for `threePileFormulaRat`. -/
theorem threePileFormulaRat_def (a b c : ℕ) :
    threePileFormulaRat a b c =
      ((a + b + c).factorial : ℚ) /
          (((a + 3).factorial : ℚ) * ((b + 1).factorial : ℚ) * (c.factorial : ℚ)) *
        (threePilePoly a b c : ℚ) * ((a : ℚ) - (b : ℚ) + 2) := rfl

/-! ### Worked Examples from `main.tex` (Lines 37, 65--91, 111--135) -/

/-- Dedication Catalan identity (`main.tex`, line 37): `C₅ + 2 C₄ + 2 C₃ = 80`. -/
theorem stanley_birthday_catalan :
    catalan 5 + 2 * catalan 4 + 2 * catalan 3 = 80 := by
  simp only [catalan_eq_centralBinom_div]
  decide

/-- Worked 8-pile example (`main.tex`, lines 65--91): from `[4, 5, 0, 0, 2, 0, 3, 1]`, the four
legal moves are at the 2nd, 5th, 7th, and 8th locations (`0`-based indices `[1, 4, 6, 7]`),
leading to `[4, 0, 4, 0, 2, 0, 3, 1]`, `[4, 5, 0, 0, 0, 1, 3, 1]`, `[4, 5, 0, 0, 2, 0, 1, 2]`, and
`[4, 5, 0, 0, 2, 0, 3]`. -/
theorem example_eight_piles_moves :
    legalMoveIndices [4, 5, 0, 0, 2, 0, 3, 1] = [1, 4, 6, 7] ∧
      legalNextPositions [4, 5, 0, 0, 2, 0, 3, 1] =
        [[4, 0, 4, 0, 2, 0, 3, 1],
         [4, 5, 0, 0, 0, 1, 3, 1],
         [4, 5, 0, 0, 2, 0, 1, 2],
         [4, 5, 0, 0, 2, 0, 3]] := by
  decide

/-- Worked example `[2, 1]` (`main.tex`, lines 111--118): there are exactly `2` ways to play
Stanley Solitaire starting from `[2, 1]`, matching `(YFM)`. -/
theorem example_two_one :
    solitaireCount [2, 1] = 2 ∧
      yfmFormula [2, 1] = 2 ∧
      completePlayTraces [2, 1] =
        [[[2, 1], [1, 1], [1], []],
         [[2, 1], [2], [1], []]] := by
  decide

/-- Worked example `[2, 2, 1]` (`main.tex`, lines 120--135): there are exactly `5` ways to play
Stanley Solitaire starting from `[2, 2, 1]`, given by the five trajectories listed in the paper and
matching `(YFM)`. -/
theorem example_two_two_one :
    solitaireCount [2, 2, 1] = 5 ∧
      yfmFormula [2, 2, 1] = 5 ∧
      completePlayTraces [2, 2, 1] =
        [[[2, 2, 1], [2, 1, 1], [1, 1, 1], [1, 1], [1], []],
         [[2, 2, 1], [2, 1, 1], [2, 1], [1, 1], [1], []],
         [[2, 2, 1], [2, 1, 1], [2, 1], [2], [1], []],
         [[2, 2, 1], [2, 2], [2, 0, 1], [1, 1], [1], []],
         [[2, 2, 1], [2, 2], [2, 0, 1], [2], [1], []]] := by
  decide

/-! ### Two-Pile Dynamical Programming Recurrences (`main.tex`, Lines 169--184) -/

/-- Two-pile dynamical programming recurrence for `a₁ > a₂ > 0` (`main.tex`, lines 169--175):
`S([a₁, a₂]) = S([a₂, a₁ - 1]) + S([a₁, 0, a₂ - 1])`. -/
theorem solitaireCount_two_pile_of_gt {a₁ a₂ : ℕ} (ha₂ : 0 < a₂) (hgt : a₂ < a₁) :
    solitaireCount [a₁, a₂] =
      solitaireCount [a₂, a₁ - 1] + solitaireCount [a₁, 0, a₂ - 1] := by
  have ha₁ : 0 < a₁ := ha₂.trans hgt
  have hnorm : trim [a₁, a₂] = [a₁, a₂] := trim_pair_of_pos ha₁ ha₂
  have hpos : 0 < ([a₁, a₂] : List ℕ).sum := by simp; omega
  rw [solitaireCount_eq_sum_of_sum_pos hpos, hnorm]
  have hleg : legalMoveIndices [a₁, a₂] = [0, 1] := by
    simp [legalMoveIndices, List.range_succ, hgt, ha₂]
  have hm0 : moveAt [a₁, a₂] 0 = trim [a₂, a₁ - 1] := by
    simp [moveAt, rawMoveAt]
  have hm1 : moveAt [a₁, a₂] 1 = trim [a₁, 0, a₂ - 1] := by
    simp [moveAt, rawMoveAt]
  simp [hleg, hm0, hm1, solitaireCount_trim]

/-- Two-pile recurrence when `0 < a₂ ≤ a₁` (`main.tex`, lines 177--180):
`S([a₂, a₁]) = S([a₂, 0, a₁ - 1])`. -/
theorem solitaireCount_two_pile_of_le {a₁ a₂ : ℕ} (ha₂ : 0 < a₂) (hle : a₂ ≤ a₁) :
    solitaireCount [a₂, a₁] = solitaireCount [a₂, 0, a₁ - 1] := by
  have ha₁ : 0 < a₁ := ha₂.trans_le hle
  have hnorm : trim [a₂, a₁] = [a₂, a₁] := trim_pair_of_pos ha₂ ha₁
  have hpos : 0 < ([a₂, a₁] : List ℕ).sum := by simp; omega
  rw [solitaireCount_eq_sum_of_sum_pos hpos, hnorm]
  have hnot : ¬ a₁ < a₂ := not_lt.mpr hle
  have hleg : legalMoveIndices [a₂, a₁] = [1] := by
    simp [legalMoveIndices, List.range_succ, hnot, ha₁]
  have hm1 : moveAt [a₂, a₁] 1 = trim [a₂, 0, a₁ - 1] := by
    simp [moveAt, rawMoveAt]
  simp [hleg, hm1, solitaireCount_trim]

/-- At the boundary `a₁ = a₂ > 0`, the first move `[a₁, a₂] → [a₂, a₁ - 1]` in line 174 of
`main.tex` is illegal because `a₁ > a₂` fails (`main.tex`, lines 170 vs. 174): for `a₁ = a₂ = 1`,
`S([1, 1]) = 1`, whereas `S([1, 0]) + S([1, 0, 0]) = 2`. -/
theorem two_pile_recurrence_eq_counterexample :
    solitaireCount [1, 1] = 1 ∧
      solitaireCount [1, 1 - 1] + solitaireCount [1, 0, 1 - 1] = 2 ∧
      solitaireCount [1, 1] ≠
        solitaireCount [1, 1 - 1] + solitaireCount [1, 0, 1 - 1] := by
  decide

/-- Even restricting to normalized positions (`IsNormalizedPosition`), the two-pile recurrence
`S([a₁, a₂]) = S([a₂, a₁ - 1]) + S([a₁, 0, a₂ - 1])` (`main.tex`, line 174) fails at the boundary
`a₁ = a₂ = 2`, where `[2, 2]`, `[2, 1]`, and `[2, 0, 1]` are all normalized, `S([2, 2]) = 2`, and
`S([2, 1]) + S([2, 0, 1]) = 4`. -/
theorem two_pile_recurrence_eq_counterexample_normalized :
    IsNormalizedPosition [2, 2] ∧
      IsNormalizedPosition [2, 1] ∧
      IsNormalizedPosition [2, 0, 1] ∧
      solitaireCount [2, 2] = 2 ∧
      solitaireCount [2, 1] + solitaireCount [2, 0, 1] = 4 ∧
      solitaireCount [2, 2] ≠ solitaireCount [2, 1] + solitaireCount [2, 0, 1] := by
  simp only [isNormalizedPosition_iff]
  decide

/-- Literal universal negation of the unsharpened `a₁ ≥ a₂ > 0` two-pile recurrence (`main.tex`,
lines 170--175), witnessed at `a₁ = a₂ = 2`. -/
theorem two_pile_recurrence_not_forall_ge :
    ¬ (∀ a₁ a₂ : ℕ, 0 < a₂ → a₂ ≤ a₁ →
      solitaireCount [a₁, a₂] =
        solitaireCount [a₂, a₁ - 1] + solitaireCount [a₁, 0, a₂ - 1]) := by
  intro h
  exact two_pile_recurrence_eq_counterexample_normalized.2.2.2.2.2
    (h 2 2 (by omega) (le_refl 2))

/-- Recurrence for `[a₁, 0, a₂]` with `a₁ > 0` and `a₂ > 0` (`main.tex`, lines 181--184):
`S([a₁, 0, a₂]) = S([a₁ - 1, a₂]) + S([a₁, 0, 0, a₂ - 1])`. -/
theorem solitaireCount_gap_one_of_pos {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    solitaireCount [a₁, 0, a₂] =
      solitaireCount [a₁ - 1, a₂] + solitaireCount [a₁, 0, 0, a₂ - 1] := by
  have hnorm : trim [a₁, 0, a₂] = [a₁, 0, a₂] := trim_triple_of_pos ha₁ ha₂
  have hpos : 0 < ([a₁, 0, a₂] : List ℕ).sum := by simp; omega
  rw [solitaireCount_eq_sum_of_sum_pos hpos, hnorm]
  have hleg : legalMoveIndices [a₁, 0, a₂] = [0, 2] := by
    simp [legalMoveIndices, List.range_succ, ha₁, ha₂]
  have hm0 : moveAt [a₁, 0, a₂] 0 = trim [a₁ - 1, a₂] := by
    simp [moveAt, rawMoveAt, trim_cons_zero]
  have hm2 : moveAt [a₁, 0, a₂] 2 = trim [a₁, 0, 0, a₂ - 1] := by
    simp [moveAt, rawMoveAt]
  simp [hleg, hm0, hm2, solitaireCount_trim]

end Papers.arxiv_2406_15980
