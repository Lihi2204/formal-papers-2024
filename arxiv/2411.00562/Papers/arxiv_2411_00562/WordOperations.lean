module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Garbe, "An alternating colouring
   function on strings", arXiv:2411.00562 (v1), https://arxiv.org/abs/2411.00562. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Data.List.Palindrome
public import Mathlib.Dynamics.SymbolicDynamics.Basic

import Mathlib.Data.Finset.Pairwise

/-!
# Binary String Operations, Alternating Words, and Subshift Bridges

Foundational definitions and algebraic identities for binary strings (`List Bool`, with `false`
representing $\mathbf{0}$ and `true` representing $\mathbf{1}$) and one-sided infinite binary
sequences (`ℕ → Bool`), formalizing the Section 0 notation and infrastructure of Jonathan Garbe,
*An alternating colouring function on strings* (`arXiv:2411.00562v1`).

## Main declarations

* `leftPrefix`, `rightSuffix`, `middleInfix`: proper length-$(n - 1)$ prefix $l(w)$, proper
  length-$(n - 1)$ suffix $r(w)$, and middle length-$(n - 2)$ infix $m(w) = l(r(w))$, together with
  endpoint decompositions and iterated composition identities.
* `wordRev`, `wordComp`: string reversal $R(w)$ and bitwise complement $C(w)$, involutivity,
  injectivity, and palindrome characterizations.
* `leftPrefix_comp_rightSuffix`, `leftPrefix_comp_middleInfix`, `middleInfix_comp_rightSuffix`,
  `wordRev_comp_leftPrefix`, `wordRev_comp_rightSuffix`, `wordRev_comp_middleInfix`,
  `wordComp_comp_leftPrefix`, `wordComp_comp_rightSuffix`, `wordComp_comp_middleInfix`,
  `wordRev_comp_wordComp`: operator commutation relations (function-level and pointwise).
* `allZero`, `allOne`, `IsConstWord`, `IsOddConstWord`, `altZero`, `altOne`,
  `IsPosEvenAltZero`, `IsPosEvenAltOne`: constant strings $\mathbf{0}^n, \mathbf{1}^n$ and
  alternating strings $T^n, CT^n$, piecewise recursions, reversals, palindromicity, pairwise
  distinctness, and decidable predicates.
* `wordSlice`, `extendWord`, `wordsOfLength`, `middleFibre`, `wordPattern`: contiguous finite word
  slices $w_{[a, b)}$, compatibility with `InfiniteWord.infSlice`, finite-length binary word
  `Finset`s and 4-element middle-infix fibres, and the `SymbolicDynamics.FullShift.Pattern`
  occurrence bridge.

## Source correspondence

Corresponds to `chapters/content.tex`, Section 0 (*Notation*):
* Notation (`l`, `r`, `m`, `R`, `C`, `T^n`, `CT^n`), Remark, and Example (lines 3–51):
  `leftPrefix`, `rightSuffix`, `middleInfix`, `wordRev`, `wordComp`, `altZero`, `altOne`, and
  `section0_example`.
* Observation 0.0 (`\label{eq:lrrl}`–`\label{eq:RCCR}`, lines 53–79):
  - `\label{eq:lrrl}`: `leftPrefix_comp_rightSuffix`, `rightSuffix_leftPrefix`.
  - `\label{eq:lmmlrmmr}`: `leftPrefix_comp_middleInfix`, `middleInfix_comp_rightSuffix`,
    `leftPrefix_middleInfix`, `rightSuffix_middleInfix`.
  - `\label{eq:RlrRRrlR}`: `wordRev_comp_leftPrefix`, `wordRev_comp_rightSuffix`,
    `leftPrefix_wordRev`, `rightSuffix_wordRev`.
  - `\label{eq:RmmR}`: `wordRev_comp_middleInfix`, `middleInfix_wordRev`.
  - `\label{eq:CllCCrrC}`: `wordComp_comp_leftPrefix`, `wordComp_comp_rightSuffix`,
    `leftPrefix_wordComp`, `rightSuffix_wordComp`.
  - `\label{eq:CmmC}`: `wordComp_comp_middleInfix`, `middleInfix_wordComp`.
  - `\label{eq:RCCR}`: `wordRev_comp_wordComp`, `wordComp_wordRev`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_00562

/-! ### 1. Prefix, Suffix, and Middle Infix Operators (`l`, `r`, `m`) -/

/-- The prefix operator $l(w)$ on binary strings, dropping the last symbol (`w.dropLast`). -/
def leftPrefix (w : List Bool) : List Bool := w.dropLast
theorem leftPrefix_def (w : List Bool) : leftPrefix w = w.dropLast := rfl
@[simp, grind =] theorem leftPrefix_nil : leftPrefix [] = [] := rfl
@[simp, grind =] theorem leftPrefix_singleton (a : Bool) : leftPrefix [a] = [] := rfl
@[simp, grind =] theorem leftPrefix_concat (w : List Bool) (a : Bool) :
    leftPrefix (w ++ [a]) = w := List.dropLast_concat
@[simp, grind =] theorem leftPrefix_cons_cons (a b : Bool) (w : List Bool) :
    leftPrefix (a :: b :: w) = a :: leftPrefix (b :: w) := rfl

/-- `leftPrefix` commutes with `cons` whenever the tail is nonempty. -/
theorem leftPrefix_cons_of_ne_nil {w : List Bool} (a : Bool) (hw : w ≠ []) :
    leftPrefix (a :: w) = a :: leftPrefix w := List.dropLast_cons_of_ne_nil hw

/-- `leftPrefix` distributes into the right factor of `u ++ v` when `v ≠ []`. -/
theorem leftPrefix_append_of_ne_nil (u : List Bool) {v : List Bool} (hv : v ≠ []) :
    leftPrefix (u ++ v) = u ++ leftPrefix v := List.dropLast_append_of_ne_nil hv

/-- Length of `leftPrefix w` is `w.length - 1`. -/
@[simp, grind =] theorem length_leftPrefix (w : List Bool) :
    (leftPrefix w).length = w.length - 1 := List.length_dropLast

/-- `leftPrefix w` coincides with taking the first `w.length - 1` symbols of `w`. -/
theorem leftPrefix_eq_take (w : List Bool) : leftPrefix w = w.take (w.length - 1) :=
  List.dropLast_eq_take

/-- Appending the last symbol of a nonempty binary string `w` to `leftPrefix w` recovers `w`. -/
theorem eq_leftPrefix_append_getLast {w : List Bool} (hw : w ≠ []) :
    leftPrefix w ++ [w.getLast hw] = w := List.dropLast_append_getLast hw

/-- Indexing into `leftPrefix w` agrees with indexing into `w`. -/
@[simp, grind =] theorem getElem_leftPrefix (w : List Bool) (i : ℕ)
    (hi : i < (leftPrefix w).length) :
    (leftPrefix w)[i] = w[i]'(by rw [length_leftPrefix] at hi; omega) := List.getElem_dropLast hi

/-- `leftPrefix w` is empty if and only if `w` has length at most `1`. -/
theorem leftPrefix_eq_nil_iff {w : List Bool} : leftPrefix w = [] ↔ w.length ≤ 1 := by
  rw [← List.length_eq_zero_iff, length_leftPrefix]; omega

/-- The suffix operator $r(w)$ on binary strings, dropping the first symbol (`w.tail`). -/
def rightSuffix (w : List Bool) : List Bool := w.tail
theorem rightSuffix_def (w : List Bool) : rightSuffix w = w.tail := rfl
@[simp, grind =] theorem rightSuffix_nil : rightSuffix [] = [] := rfl
@[simp, grind =] theorem rightSuffix_cons (a : Bool) (w : List Bool) : rightSuffix (a :: w) = w :=
  rfl
theorem rightSuffix_singleton (a : Bool) : rightSuffix [a] = [] := rfl

/-- Length of `rightSuffix w` is `w.length - 1`. -/
@[simp, grind =] theorem length_rightSuffix (w : List Bool) :
    (rightSuffix w).length = w.length - 1 := List.length_tail

/-- `rightSuffix w` coincides with dropping the first symbol via `List.drop 1`. -/
theorem rightSuffix_eq_drop (w : List Bool) : rightSuffix w = w.drop 1 := List.drop_one.symm

/-- `rightSuffix` acts on the left factor of `u ++ v` when `u ≠ []`. -/
theorem rightSuffix_append_of_ne_nil {u : List Bool} (hu : u ≠ []) (v : List Bool) :
    rightSuffix (u ++ v) = rightSuffix u ++ v := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons _ _ => rfl

/-- Prepending the head of a nonempty binary string `w` to `rightSuffix w` recovers `w`. -/
theorem cons_head_rightSuffix {w : List Bool} (hw : w ≠ []) :
    w.head hw :: rightSuffix w = w := List.cons_head_tail hw

/-- Indexing into `rightSuffix w` shifts the index by `1` in `w`. -/
@[simp, grind =] theorem getElem_rightSuffix (w : List Bool) (i : ℕ)
    (hi : i < (rightSuffix w).length) :
    (rightSuffix w)[i] = w[i + 1]'(by rw [length_rightSuffix] at hi; omega) := by
  simp only [rightSuffix, List.getElem_tail]

/-- `rightSuffix w` is empty if and only if `w` has length at most `1`. -/
theorem rightSuffix_eq_nil_iff {w : List Bool} : rightSuffix w = [] ↔ w.length ≤ 1 := by
  rw [← List.length_eq_zero_iff, length_rightSuffix]; omega

/-- The middle infix operator $m(w) = l(r(w))$ removing both outer symbols of `w`. -/
def middleInfix (w : List Bool) : List Bool := leftPrefix (rightSuffix w)
theorem middleInfix_def (w : List Bool) : middleInfix w = leftPrefix (rightSuffix w) := rfl
@[simp, grind =] theorem middleInfix_nil : middleInfix [] = [] := rfl
@[simp, grind =] theorem middleInfix_singleton (a : Bool) : middleInfix [a] = [] := rfl
@[simp, grind =] theorem middleInfix_pair (a b : Bool) : middleInfix [a, b] = [] := rfl
@[simp, grind =] theorem middleInfix_cons_concat (a b : Bool) (u : List Bool) :
    middleInfix (a :: (u ++ [b])) = u := by simp [middleInfix]
theorem middleInfix_cons (a : Bool) (w : List Bool) : middleInfix (a :: w) = leftPrefix w := rfl
theorem middleInfix_concat (w : List Bool) (b : Bool) :
    middleInfix (w ++ [b]) = rightSuffix w := by
  cases w <;> simp [middleInfix]

/-- Length of `middleInfix w` is `w.length - 2`. -/
@[simp, grind =] theorem length_middleInfix (w : List Bool) :
    (middleInfix w).length = w.length - 2 := by
  rw [middleInfix_def, length_leftPrefix, length_rightSuffix, Nat.sub_sub]

/-- Indexing into `middleInfix w` shifts the index by `1` in `w`. -/
@[simp, grind =] theorem getElem_middleInfix (w : List Bool) (i : ℕ)
    (hi : i < (middleInfix w).length) :
    (middleInfix w)[i] = w[i + 1]'(by rw [length_middleInfix] at hi; omega) := by
  simp only [middleInfix_def, getElem_leftPrefix, getElem_rightSuffix]

/-- For `2 ≤ w.length`, `leftPrefix w` decomposes as `w.head :: middleInfix w`. -/
theorem leftPrefix_eq_head_cons_middleInfix {w : List Bool} (hw : 2 ≤ w.length) :
    leftPrefix w = w.head (List.ne_nil_of_length_pos (by omega)) :: middleInfix w := by
  rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩ <;> [simp at hw; simp at hw; rfl]

/-- For `2 ≤ w.length`, `rightSuffix w` decomposes as `middleInfix w ++ [w.getLast]`. -/
theorem rightSuffix_eq_middleInfix_concat_getLast {w : List Bool} (hw : 2 ≤ w.length) :
    rightSuffix w = middleInfix w ++ [w.getLast (List.ne_nil_of_length_pos (by omega))] := by
  rcases w with _ | ⟨a, u⟩
  · simp at hw
  · have hu : u ≠ [] := List.ne_nil_of_length_pos (by simp at hw; omega)
    rw [List.getLast_cons hu, rightSuffix_cons, middleInfix_cons, eq_leftPrefix_append_getLast hu]

/-- Every binary string `w` of length at least `2` decomposes as `a :: (middleInfix w ++ [b])`,
with `leftPrefix w = a :: middleInfix w` and `rightSuffix w = middleInfix w ++ [b]`. -/
theorem exists_cons_concat_of_two_le {w : List Bool} (hw : 2 ≤ w.length) :
    ∃ a b : Bool, w = a :: (middleInfix w ++ [b]) ∧
      leftPrefix w = a :: middleInfix w ∧ rightSuffix w = middleInfix w ++ [b] := by
  have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨w.head hne, w.getLast hne, ?_, leftPrefix_eq_head_cons_middleInfix hw,
    rightSuffix_eq_middleInfix_concat_getLast hw⟩
  rw [← rightSuffix_eq_middleInfix_concat_getLast hw, cons_head_rightSuffix hne]

/-- A binary string of length at least `2` is uniquely determined by its `leftPrefix` and
`rightSuffix`. -/
theorem eq_of_leftPrefix_eq_of_rightSuffix_eq {u v : List Bool} (hu : 2 ≤ u.length)
    (hl : leftPrefix u = leftPrefix v) (hr : rightSuffix u = rightSuffix v) : u = v := by
  have hv : 2 ≤ v.length := by
    have hlen := congrArg List.length hl
    rw [length_leftPrefix, length_leftPrefix] at hlen; omega
  have hne_u : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne_v : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hhead : u.head hne_u = v.head hne_v := by
    have hl' := hl
    rw [leftPrefix_eq_head_cons_middleInfix hu, leftPrefix_eq_head_cons_middleInfix hv] at hl'
    exact (List.cons.inj hl').1
  rw [← cons_head_rightSuffix hne_u, ← cons_head_rightSuffix hne_v, hhead, hr]

/-- Applying `rightSuffix` after `leftPrefix` yields `middleInfix`. -/
theorem rightSuffix_leftPrefix (w : List Bool) : rightSuffix (leftPrefix w) = middleInfix w := by
  rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩ <;> rfl

/-- Twice-iterated `leftPrefix` reduces word length by `2`. -/
@[grind =] theorem length_leftPrefix_leftPrefix (w : List Bool) :
    (leftPrefix (leftPrefix w)).length = w.length - 2 := by
  rw [length_leftPrefix, length_leftPrefix, Nat.sub_sub]

/-- Twice-iterated `rightSuffix` reduces word length by `2`. -/
@[grind =] theorem length_rightSuffix_rightSuffix (w : List Bool) :
    (rightSuffix (rightSuffix w)).length = w.length - 2 := by
  rw [length_rightSuffix, length_rightSuffix, Nat.sub_sub]

@[simp, grind =] theorem length_iterate_leftPrefix (k : ℕ) (w : List Bool) :
    (leftPrefix^[k] w).length = w.length - k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, length_leftPrefix, Nat.sub_sub, Nat.add_comm]

@[simp, grind =] theorem length_iterate_rightSuffix (k : ℕ) (w : List Bool) :
    (rightSuffix^[k] w).length = w.length - k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, length_rightSuffix, Nat.sub_sub, Nat.add_comm]

@[simp, grind =] theorem length_iterate_middleInfix (k : ℕ) (w : List Bool) :
    (middleInfix^[k] w).length = w.length - 2 * k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, length_middleInfix, Nat.sub_sub]; congr 1; omega

/-- Pointwise commutation of `leftPrefix` and `middleInfix`. -/
theorem leftPrefix_middleInfix (w : List Bool) :
    leftPrefix (middleInfix w) = middleInfix (leftPrefix w) := by
  rw [middleInfix_def, middleInfix_def, rightSuffix_leftPrefix, ← middleInfix_def]

theorem middleInfix_leftPrefix (w : List Bool) :
    middleInfix (leftPrefix w) = leftPrefix (middleInfix w) := (leftPrefix_middleInfix w).symm

/-- Pointwise commutation of `rightSuffix` and `middleInfix`. -/
theorem rightSuffix_middleInfix (w : List Bool) :
    rightSuffix (middleInfix w) = middleInfix (rightSuffix w) := by
  rw [middleInfix_def, rightSuffix_leftPrefix]

theorem middleInfix_rightSuffix (w : List Bool) :
    middleInfix (rightSuffix w) = rightSuffix (middleInfix w) := (rightSuffix_middleInfix w).symm

/-- Iterated relation `(r ∘ l²) w = l(m(w))`. -/
theorem rightSuffix_leftPrefix_leftPrefix (w : List Bool) :
    rightSuffix (leftPrefix (leftPrefix w)) = leftPrefix (middleInfix w) := by
  rw [rightSuffix_leftPrefix, leftPrefix_middleInfix]

/-- Iterated relation `(l ∘ r²) w = r(m(w))`. -/
theorem leftPrefix_rightSuffix_rightSuffix (w : List Bool) :
    leftPrefix (rightSuffix (rightSuffix w)) = rightSuffix (middleInfix w) := by
  rw [← middleInfix_def, rightSuffix_middleInfix]

/-- Iterated relation `(r² ∘ l) w = r(m(w))`. -/
theorem rightSuffix_rightSuffix_leftPrefix (w : List Bool) :
    rightSuffix (rightSuffix (leftPrefix w)) = rightSuffix (middleInfix w) := by
  rw [rightSuffix_leftPrefix]

/-- Iterated relation `(r² ∘ l²) w = m(m(w))`. -/
theorem rightSuffix_rightSuffix_leftPrefix_leftPrefix (w : List Bool) :
    rightSuffix (rightSuffix (leftPrefix (leftPrefix w))) = middleInfix (middleInfix w) := by
  rw [rightSuffix_leftPrefix_leftPrefix, rightSuffix_leftPrefix]

/-- Iterated relation `(l² ∘ r²) w = m(m(w))`. -/
theorem leftPrefix_leftPrefix_rightSuffix_rightSuffix (w : List Bool) :
    leftPrefix (leftPrefix (rightSuffix (rightSuffix w))) = middleInfix (middleInfix w) := by
  rw [leftPrefix_rightSuffix_rightSuffix, ← middleInfix_def]

/-- Iterated 3-step relation `(r ∘ l³) w = l(l(m(w)))`. -/
theorem rightSuffix_leftPrefix_leftPrefix_leftPrefix (w : List Bool) :
    rightSuffix (leftPrefix (leftPrefix (leftPrefix w))) =
      leftPrefix (leftPrefix (middleInfix w)) := by
  rw [rightSuffix_leftPrefix, ← leftPrefix_middleInfix, ← leftPrefix_middleInfix]

/-- Iterated 3-step relation `(l ∘ r³) w = r(r(m(w)))`. -/
theorem leftPrefix_rightSuffix_rightSuffix_rightSuffix (w : List Bool) :
    leftPrefix (rightSuffix (rightSuffix (rightSuffix w))) =
      rightSuffix (rightSuffix (middleInfix w)) := by
  rw [← middleInfix_def, ← rightSuffix_middleInfix, ← rightSuffix_middleInfix]

/-! ### 2. Reversal and Bitwise Complement (`R`, `C`) -/

/-- The string reversal operator $R(w)$ on binary strings. -/
def wordRev (w : List Bool) : List Bool := w.reverse
theorem wordRev_def (w : List Bool) : wordRev w = w.reverse := rfl

@[simp, grind =] theorem wordRev_nil : wordRev [] = [] := rfl
@[simp, grind =] theorem wordRev_cons (a : Bool) (w : List Bool) :
    wordRev (a :: w) = wordRev w ++ [a] := List.reverse_cons
theorem wordRev_singleton (a : Bool) : wordRev [a] = [a] := rfl
@[simp, grind =] theorem wordRev_append (u v : List Bool) :
    wordRev (u ++ v) = wordRev v ++ wordRev u := List.reverse_append
theorem wordRev_concat (w : List Bool) (a : Bool) : wordRev (w ++ [a]) = a :: wordRev w :=
  List.reverse_concat
@[simp, grind =] theorem wordRev_wordRev (w : List Bool) : wordRev (wordRev w) = w :=
  List.reverse_reverse w
@[simp, grind =] theorem length_wordRev (w : List Bool) : (wordRev w).length = w.length :=
  List.length_reverse

theorem wordRev_involutive : Function.Involutive wordRev := wordRev_wordRev
theorem wordRev_injective : Function.Injective wordRev := wordRev_involutive.injective
theorem wordRev_bijective : Function.Bijective wordRev := wordRev_involutive.bijective
@[simp] theorem wordRev_inj {u v : List Bool} : wordRev u = wordRev v ↔ u = v :=
  wordRev_injective.eq_iff
@[simp, grind =] theorem wordRev_eq_nil_iff {w : List Bool} : wordRev w = [] ↔ w = [] :=
  List.reverse_eq_nil_iff

/-- Indexing into `wordRev w` reads `w` from the opposite end. -/
theorem getElem_wordRev (w : List Bool) (i : ℕ) (hi : i < (wordRev w).length) :
    (wordRev w)[i] = w[w.length - 1 - i]'(by rw [length_wordRev] at hi; omega) :=
  List.getElem_reverse hi

/-- A binary string `w` is a palindrome if and only if `wordRev w = w`. -/
theorem palindrome_iff_wordRev_eq {w : List Bool} : w.Palindrome ↔ wordRev w = w :=
  List.Palindrome.iff_reverse_eq

@[simp, grind =] theorem palindrome_wordRev_iff {w : List Bool} :
    (wordRev w).Palindrome ↔ w.Palindrome := by
  rw [palindrome_iff_wordRev_eq, wordRev_wordRev, palindrome_iff_wordRev_eq, eq_comm]

/-- The bitwise complement operator $C(w)$ on binary strings, flipping `false` and `true`. -/
def wordComp (w : List Bool) : List Bool := w.map (!·)
theorem wordComp_def (w : List Bool) : wordComp w = w.map (!·) := rfl
@[simp, grind =] theorem wordComp_nil : wordComp [] = [] := rfl
@[simp, grind =] theorem wordComp_cons (a : Bool) (w : List Bool) :
    wordComp (a :: w) = (!a) :: wordComp w := rfl
theorem wordComp_singleton (a : Bool) : wordComp [a] = [!a] := rfl
@[simp, grind =] theorem wordComp_append (u v : List Bool) :
    wordComp (u ++ v) = wordComp u ++ wordComp v := List.map_append
theorem wordComp_concat (w : List Bool) (a : Bool) : wordComp (w ++ [a]) = wordComp w ++ [!a] := by
  simp
@[simp, grind =] theorem wordComp_wordComp (w : List Bool) : wordComp (wordComp w) = w := by
  simp [wordComp, Function.comp_def]
@[simp, grind =] theorem length_wordComp (w : List Bool) : (wordComp w).length = w.length :=
  List.length_map _

theorem wordComp_involutive : Function.Involutive wordComp := wordComp_wordComp
theorem wordComp_injective : Function.Injective wordComp := wordComp_involutive.injective
theorem wordComp_bijective : Function.Bijective wordComp := wordComp_involutive.bijective
@[simp] theorem wordComp_inj {u v : List Bool} : wordComp u = wordComp v ↔ u = v :=
  wordComp_injective.eq_iff
@[simp, grind =] theorem wordComp_eq_nil_iff {w : List Bool} : wordComp w = [] ↔ w = [] :=
  List.map_eq_nil_iff

/-- Indexing into `wordComp w` negates the `i`-th bit of `w`. -/
@[simp, grind =] theorem getElem_wordComp (w : List Bool) (i : ℕ)
    (hi : i < (wordComp w).length) :
    (wordComp w)[i] = !(w[i]'(by rw [length_wordComp] at hi; exact hi)) := by
  simp only [wordComp, List.getElem_map]

/-- No nonempty binary string equals its own bitwise complement. -/
theorem wordComp_ne_self_of_ne_nil {w : List Bool} (hw : w ≠ []) : wordComp w ≠ w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons _ _ => simp

/-! ### 3. Operator Commutation Identities -/

/-- `leftPrefix` and `rightSuffix` commute under function composition ($l \circ r = r \circ l$). -/
theorem leftPrefix_comp_rightSuffix : leftPrefix ∘ rightSuffix = rightSuffix ∘ leftPrefix := by
  funext w; exact (rightSuffix_leftPrefix w).symm

/-- `leftPrefix` and `middleInfix` commute under function composition ($l \circ m = m \circ l$). -/
theorem leftPrefix_comp_middleInfix : leftPrefix ∘ middleInfix = middleInfix ∘ leftPrefix := by
  funext w; exact leftPrefix_middleInfix w

/-- `rightSuffix` and `middleInfix` commute under function composition ($r \circ m = m \circ r$). -/
theorem rightSuffix_comp_middleInfix : rightSuffix ∘ middleInfix = middleInfix ∘ rightSuffix := by
  funext w; exact rightSuffix_middleInfix w

/-- Symmetric orientation $m \circ r = r \circ m$. -/
theorem middleInfix_comp_rightSuffix : middleInfix ∘ rightSuffix = rightSuffix ∘ middleInfix :=
  rightSuffix_comp_middleInfix.symm

/-- Applying `leftPrefix` to `wordRev w` equals `wordRev (rightSuffix w)`. -/
@[simp, grind =] theorem leftPrefix_wordRev (w : List Bool) :
    leftPrefix (wordRev w) = wordRev (rightSuffix w) := by
  cases w <;> simp

theorem wordRev_rightSuffix (w : List Bool) : wordRev (rightSuffix w) = leftPrefix (wordRev w) :=
  (leftPrefix_wordRev w).symm

/-- Applying `rightSuffix` to `wordRev w` equals `wordRev (leftPrefix w)`. -/
@[simp, grind =] theorem rightSuffix_wordRev (w : List Bool) :
    rightSuffix (wordRev w) = wordRev (leftPrefix w) := by
  symm
  simpa only [wordRev_wordRev] using congrArg wordRev (leftPrefix_wordRev (wordRev w))

theorem wordRev_leftPrefix (w : List Bool) : wordRev (leftPrefix w) = rightSuffix (wordRev w) :=
  (rightSuffix_wordRev w).symm

/-- Composition identity $R \circ l = r \circ R$. -/
theorem wordRev_comp_leftPrefix : wordRev ∘ leftPrefix = rightSuffix ∘ wordRev := by
  funext w; exact wordRev_leftPrefix w

/-- Composition identity $R \circ r = l \circ R$. -/
theorem wordRev_comp_rightSuffix : wordRev ∘ rightSuffix = leftPrefix ∘ wordRev := by
  funext w; exact wordRev_rightSuffix w

/-- Applying `middleInfix` to `wordRev w` equals `wordRev (middleInfix w)`. -/
@[simp, grind =] theorem middleInfix_wordRev (w : List Bool) :
    middleInfix (wordRev w) = wordRev (middleInfix w) := by
  rw [middleInfix_def, rightSuffix_wordRev, leftPrefix_wordRev, rightSuffix_leftPrefix]

theorem wordRev_middleInfix (w : List Bool) : wordRev (middleInfix w) = middleInfix (wordRev w) :=
  (middleInfix_wordRev w).symm

/-- Composition identity $R \circ m = m \circ R$. -/
theorem wordRev_comp_middleInfix : wordRev ∘ middleInfix = middleInfix ∘ wordRev := by
  funext w; exact wordRev_middleInfix w

/-- Applying `leftPrefix` to `wordComp w` equals `wordComp (leftPrefix w)`. -/
@[simp, grind =] theorem leftPrefix_wordComp (w : List Bool) :
    leftPrefix (wordComp w) = wordComp (leftPrefix w) := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b v => rw [wordComp_cons, wordComp_cons, leftPrefix_cons_cons, ← wordComp_cons, ih,
        leftPrefix_cons_cons, wordComp_cons]

theorem wordComp_leftPrefix (w : List Bool) :
    wordComp (leftPrefix w) = leftPrefix (wordComp w) := (leftPrefix_wordComp w).symm

/-- Applying `rightSuffix` to `wordComp w` equals `wordComp (rightSuffix w)`. -/
@[simp, grind =] theorem rightSuffix_wordComp (w : List Bool) :
    rightSuffix (wordComp w) = wordComp (rightSuffix w) := by
  cases w <;> rfl

theorem wordComp_rightSuffix (w : List Bool) :
    wordComp (rightSuffix w) = rightSuffix (wordComp w) := (rightSuffix_wordComp w).symm

/-- Composition identity $C \circ l = l \circ C$. -/
theorem wordComp_comp_leftPrefix : wordComp ∘ leftPrefix = leftPrefix ∘ wordComp := by
  funext w; exact wordComp_leftPrefix w

/-- Composition identity $C \circ r = r \circ C$. -/
theorem wordComp_comp_rightSuffix : wordComp ∘ rightSuffix = rightSuffix ∘ wordComp := by
  funext w; exact wordComp_rightSuffix w

/-- Applying `middleInfix` to `wordComp w` equals `wordComp (middleInfix w)`. -/
@[simp, grind =] theorem middleInfix_wordComp (w : List Bool) :
    middleInfix (wordComp w) = wordComp (middleInfix w) := by
  rw [middleInfix_def, rightSuffix_wordComp, leftPrefix_wordComp, middleInfix_def]

theorem wordComp_middleInfix (w : List Bool) :
    wordComp (middleInfix w) = middleInfix (wordComp w) := (middleInfix_wordComp w).symm

/-- Composition identity $C \circ m = m \circ C$. -/
theorem wordComp_comp_middleInfix : wordComp ∘ middleInfix = middleInfix ∘ wordComp := by
  funext w; exact wordComp_middleInfix w

/-- Pointwise commutation of `wordComp` and `wordRev`. -/
theorem wordComp_wordRev (w : List Bool) : wordComp (wordRev w) = wordRev (wordComp w) :=
  List.map_reverse

theorem wordRev_wordComp (w : List Bool) : wordRev (wordComp w) = wordComp (wordRev w) :=
  (wordComp_wordRev w).symm

/-- Composition identity $R \circ C = C \circ R$. -/
theorem wordRev_comp_wordComp : wordRev ∘ wordComp = wordComp ∘ wordRev := by
  funext w; exact wordRev_wordComp w

/-- Bitwise complement preserves palindromicity in both directions. -/
@[simp, grind =] theorem palindrome_wordComp_iff {w : List Bool} :
    (wordComp w).Palindrome ↔ w.Palindrome := by
  rw [palindrome_iff_wordRev_eq, ← wordComp_wordRev, wordComp_inj, ← palindrome_iff_wordRev_eq]

/-! ### 4. Constant Strings ($\mathbf{0}^n, \mathbf{1}^n$) and Alternating Strings ($T^n, CT^n$) -/

/-- The constant all-zero binary string $\mathbf{0}^n$ (`List.replicate n false`). -/
def allZero (n : ℕ) : List Bool := List.replicate n false
theorem allZero_def (n : ℕ) : allZero n = List.replicate n false := rfl

/-- The constant all-one binary string $\mathbf{1}^n$ (`List.replicate n true`). -/
def allOne (n : ℕ) : List Bool := List.replicate n true
theorem allOne_def (n : ℕ) : allOne n = List.replicate n true := rfl

@[simp, grind =] theorem allZero_zero : allZero 0 = [] := rfl
@[simp, grind =] theorem allOne_zero : allOne 0 = [] := rfl
theorem allZero_succ (n : ℕ) : allZero (n + 1) = false :: allZero n := rfl
theorem allOne_succ (n : ℕ) : allOne (n + 1) = true :: allOne n := rfl

@[simp, grind =] theorem allZero_concat (n : ℕ) : allZero n ++ [false] = allZero (n + 1) := by
  rw [allZero_def, allZero_def, ← List.replicate_one, ← List.replicate_add]

@[simp, grind =] theorem allOne_concat (n : ℕ) : allOne n ++ [true] = allOne (n + 1) := by
  rw [allOne_def, allOne_def, ← List.replicate_one, ← List.replicate_add]

theorem allZero_add (m n : ℕ) : allZero (m + n) = allZero m ++ allZero n :=
  List.replicate_add m n false

theorem allOne_add (m n : ℕ) : allOne (m + n) = allOne m ++ allOne n :=
  List.replicate_add m n true

@[simp, grind =] theorem length_allZero (n : ℕ) : (allZero n).length = n := List.length_replicate
@[simp, grind =] theorem length_allOne (n : ℕ) : (allOne n).length = n := List.length_replicate
@[simp, grind =] theorem getElem_allZero (n i : ℕ) (hi : i < (allZero n).length) :
    (allZero n)[i] = false := List.getElem_replicate hi
@[simp, grind =] theorem getElem_allOne (n i : ℕ) (hi : i < (allOne n).length) :
    (allOne n)[i] = true := List.getElem_replicate hi

@[simp, grind =] theorem wordComp_allZero (n : ℕ) : wordComp (allZero n) = allOne n := by
  simp [wordComp, allZero, allOne]
@[simp, grind =] theorem wordComp_allOne (n : ℕ) : wordComp (allOne n) = allZero n := by
  simp [wordComp, allZero, allOne]
@[simp, grind =] theorem wordRev_allZero (n : ℕ) : wordRev (allZero n) = allZero n :=
  List.reverse_replicate
@[simp, grind =] theorem wordRev_allOne (n : ℕ) : wordRev (allOne n) = allOne n :=
  List.reverse_replicate
@[simp] theorem palindrome_allZero (n : ℕ) : (allZero n).Palindrome :=
  palindrome_iff_wordRev_eq.2 (wordRev_allZero n)
@[simp] theorem palindrome_allOne (n : ℕ) : (allOne n).Palindrome :=
  palindrome_iff_wordRev_eq.2 (wordRev_allOne n)

@[simp, grind =] theorem leftPrefix_allZero (n : ℕ) : leftPrefix (allZero n) = allZero (n - 1) := by
  cases n with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel, ← allZero_concat, leftPrefix_concat]

@[simp, grind =] theorem leftPrefix_allOne (n : ℕ) : leftPrefix (allOne n) = allOne (n - 1) := by
  cases n with
  | zero => rfl
  | succ m => rw [Nat.add_sub_cancel, ← allOne_concat, leftPrefix_concat]

@[simp, grind =] theorem rightSuffix_allZero (n : ℕ) :
    rightSuffix (allZero n) = allZero (n - 1) := by cases n <;> rfl

@[simp, grind =] theorem rightSuffix_allOne (n : ℕ) :
    rightSuffix (allOne n) = allOne (n - 1) := by cases n <;> rfl

@[simp, grind =] theorem middleInfix_allZero (n : ℕ) :
    middleInfix (allZero n) = allZero (n - 2) := by
  rw [middleInfix_def, rightSuffix_allZero, leftPrefix_allZero, Nat.sub_sub]

@[simp, grind =] theorem middleInfix_allOne (n : ℕ) :
    middleInfix (allOne n) = allOne (n - 2) := by
  rw [middleInfix_def, rightSuffix_allOne, leftPrefix_allOne, Nat.sub_sub]

/-- Predicate for constant binary strings $w \in \{\mathbf{0}\}^* \cup \{\mathbf{1}\}^*$. -/
def IsConstWord (w : List Bool) : Prop := w = allZero w.length ∨ w = allOne w.length
theorem isConstWord_def (w : List Bool) :
    IsConstWord w = (w = allZero w.length ∨ w = allOne w.length) := rfl
theorem isConstWord_iff {w : List Bool} :
    IsConstWord w ↔ w = allZero w.length ∨ w = allOne w.length := Iff.rfl
instance instDecidableIsConstWord (w : List Bool) : Decidable (IsConstWord w) :=
  inferInstanceAs (Decidable (_ ∨ _))

@[simp] theorem isConstWord_nil : IsConstWord [] := Or.inl rfl
@[simp] theorem isConstWord_singleton (a : Bool) : IsConstWord [a] := by
  cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
@[simp] theorem isConstWord_allZero (n : ℕ) : IsConstWord (allZero n) := by simp [IsConstWord]
@[simp] theorem isConstWord_allOne (n : ℕ) : IsConstWord (allOne n) := by simp [IsConstWord]

theorem IsConstWord.leftPrefix {w : List Bool} (hw : IsConstWord w) :
    IsConstWord (leftPrefix w) := by
  rcases hw with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, w = allZero n := ⟨w.length, h⟩; simp
  · obtain ⟨n, rfl⟩ : ∃ n, w = allOne n := ⟨w.length, h⟩; simp

theorem IsConstWord.rightSuffix {w : List Bool} (hw : IsConstWord w) :
    IsConstWord (rightSuffix w) := by
  rcases hw with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, w = allZero n := ⟨w.length, h⟩; simp
  · obtain ⟨n, rfl⟩ : ∃ n, w = allOne n := ⟨w.length, h⟩; simp

theorem IsConstWord.middleInfix {w : List Bool} (hw : IsConstWord w) :
    IsConstWord (middleInfix w) := hw.rightSuffix.leftPrefix

@[simp, grind =] theorem isConstWord_wordComp_iff {w : List Bool} :
    IsConstWord (wordComp w) ↔ IsConstWord w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · right; simpa using congrArg wordComp h
    · left; simpa using congrArg wordComp h
  · rcases h with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, w = allZero n := ⟨w.length, h⟩; simp
    · obtain ⟨n, rfl⟩ : ∃ n, w = allOne n := ⟨w.length, h⟩; simp

@[simp, grind =] theorem isConstWord_wordRev_iff {w : List Bool} :
    IsConstWord (wordRev w) ↔ IsConstWord w := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | h
    · left; simpa using congrArg wordRev h
    · right; simpa using congrArg wordRev h
  · rcases h with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, w = allZero n := ⟨w.length, h⟩; simp
    · obtain ⟨n, rfl⟩ : ∃ n, w = allOne n := ⟨w.length, h⟩; simp

theorem IsConstWord.palindrome {w : List Bool} (hw : IsConstWord w) : w.Palindrome := by
  rcases hw with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, w = allZero n := ⟨w.length, h⟩; exact palindrome_allZero n
  · obtain ⟨n, rfl⟩ : ∃ n, w = allOne n := ⟨w.length, h⟩; exact palindrome_allOne n

/-- A binary string satisfies `leftPrefix w = rightSuffix w` if and only if it is constant. -/
theorem leftPrefix_eq_rightSuffix_iff_isConstWord {w : List Bool} :
    leftPrefix w = rightSuffix w ↔ IsConstWord w := by
  refine ⟨fun h ↦ ?_, fun hw ↦ ?_⟩
  · induction w with
    | nil => exact isConstWord_nil
    | cons a u ih =>
      cases u with
      | nil => exact isConstWord_singleton a
      | cons b v =>
        simp only [leftPrefix_cons_cons, rightSuffix_cons, List.cons.injEq] at h
        obtain ⟨rfl, hbv⟩ := h
        rcases ih (by simpa using hbv) with h0 | h1
        · left
          simp only [List.length_cons, allZero_succ] at h0 ⊢
          obtain ⟨rfl, h0'⟩ := List.cons.inj h0
          exact congrArg (false :: ·) (congrArg (false :: ·) h0')
        · right
          simp only [List.length_cons, allOne_succ] at h1 ⊢
          obtain ⟨rfl, h1'⟩ := List.cons.inj h1
          exact congrArg (true :: ·) (congrArg (true :: ·) h1')
  · rcases hw with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, w = allZero n := ⟨w.length, h⟩; simp
    · obtain ⟨n, rfl⟩ : ∃ n, w = allOne n := ⟨w.length, h⟩; simp

/-- Predicate for odd-length constant binary strings. -/
def IsOddConstWord (w : List Bool) : Prop := Odd w.length ∧ IsConstWord w
theorem isOddConstWord_def (w : List Bool) : IsOddConstWord w = (Odd w.length ∧ IsConstWord w) :=
  rfl
theorem isOddConstWord_iff {w : List Bool} : IsOddConstWord w ↔ Odd w.length ∧ IsConstWord w :=
  Iff.rfl
instance instDecidableIsOddConstWord (w : List Bool) : Decidable (IsOddConstWord w) :=
  inferInstanceAs (Decidable (_ ∧ _))

@[simp] theorem not_isOddConstWord_nil : ¬ IsOddConstWord [] := by simp [IsOddConstWord]
@[simp] theorem isOddConstWord_singleton (a : Bool) : IsOddConstWord [a] :=
  ⟨odd_one, isConstWord_singleton a⟩
@[simp, grind =] theorem isOddConstWord_wordComp_iff {w : List Bool} :
    IsOddConstWord (wordComp w) ↔ IsOddConstWord w := by simp [IsOddConstWord]
@[simp, grind =] theorem isOddConstWord_wordRev_iff {w : List Bool} :
    IsOddConstWord (wordRev w) ↔ IsOddConstWord w := by simp [IsOddConstWord]
@[simp, grind =] theorem isOddConstWord_allZero_iff {n : ℕ} :
    IsOddConstWord (allZero n) ↔ Odd n := by simp [IsOddConstWord]
@[simp, grind =] theorem isOddConstWord_allOne_iff {n : ℕ} :
    IsOddConstWord (allOne n) ↔ Odd n := by simp [IsOddConstWord]

/-- The alternating binary string $T^n$ of length `n` starting with `false` ($\mathbf{0}$). -/
def altZero : ℕ → List Bool
  | 0 => []
  | n + 1 => altZero n ++ [decide (Odd n)]

@[simp, grind =] theorem altZero_zero : altZero 0 = [] := rfl
theorem altZero_succ (n : ℕ) : altZero (n + 1) = altZero n ++ [decide (Odd n)] := rfl
theorem altZero_def (n : ℕ) :
    altZero n = if n = 0 then [] else altZero (n - 1) ++ [decide (Odd (n - 1))] := by
  cases n <;> rfl

/-- The alternating binary string $CT^n = C(T^n)$ of length `n` starting with `true`
($\mathbf{1}$). -/
def altOne (n : ℕ) : List Bool := wordComp (altZero n)
theorem altOne_def (n : ℕ) : altOne n = wordComp (altZero n) := rfl
@[simp, grind =] theorem altOne_zero : altOne 0 = [] := rfl
@[simp, grind =] theorem wordComp_altZero (n : ℕ) : wordComp (altZero n) = altOne n := rfl
@[simp, grind =] theorem wordComp_altOne (n : ℕ) : wordComp (altOne n) = altZero n := by
  rw [altOne_def, wordComp_wordComp]

/-- Snoc recursion `altOne (n + 1) = altOne n ++ [decide (Even n)]`. -/
theorem altOne_succ (n : ℕ) : altOne (n + 1) = altOne n ++ [decide (Even n)] := by
  rw [altOne_def, altZero_succ, wordComp_append, wordComp_altZero, wordComp_singleton, ← decide_not]
  simp only [Nat.not_odd_iff_even]

/-- Piecewise formula $T^n = T^{n - 1} \mathbf{0}$ for odd `n`. -/
theorem altZero_of_odd {n : ℕ} (hn : Odd n) : altZero n = altZero (n - 1) ++ [false] := by
  rcases n with _ | m
  · simp at hn
  · have hm : ¬ Odd m := by rw [Nat.odd_iff] at hn ⊢; omega
    simp [altZero_succ, hm]

/-- Piecewise formula $T^n = T^{n - 1} \mathbf{1}$ for positive even `n`. -/
theorem altZero_of_even_pos {n : ℕ} (hn : Even n) (hpos : 0 < n) :
    altZero n = altZero (n - 1) ++ [true] := by
  rcases n with _ | m
  · omega
  · have hm : Odd m := by rw [Nat.even_iff] at hn; rw [Nat.odd_iff]; omega
    simp [altZero_succ, hm]

/-- Piecewise formula $CT^n = CT^{n - 1} \mathbf{1}$ for odd `n`. -/
theorem altOne_of_odd {n : ℕ} (hn : Odd n) : altOne n = altOne (n - 1) ++ [true] := by
  have h := congrArg wordComp (altZero_of_odd hn)
  rwa [wordComp_altZero, wordComp_append, wordComp_altZero, wordComp_singleton] at h

/-- Piecewise formula $CT^n = CT^{n - 1} \mathbf{0}$ for positive even `n`. -/
theorem altOne_of_even_pos {n : ℕ} (hn : Even n) (hpos : 0 < n) :
    altOne n = altOne (n - 1) ++ [false] := by
  have h := congrArg wordComp (altZero_of_even_pos hn hpos)
  rwa [wordComp_altZero, wordComp_append, wordComp_altZero, wordComp_singleton] at h

@[simp, grind =] theorem length_altZero (n : ℕ) : (altZero n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [altZero_succ, ih]

@[simp, grind =] theorem length_altOne (n : ℕ) : (altOne n).length = n := by
  rw [altOne_def, length_wordComp, length_altZero]

/-- The `i`-th bit of `altZero n` is `decide (Odd i)`. -/
@[simp, grind =] theorem getElem_altZero (n i : ℕ) (hi : i < (altZero n).length) :
    (altZero n)[i] = decide (Odd i) := by
  induction n with
  | zero => simp at hi
  | succ m ih =>
    simp only [altZero_succ, List.getElem_append]
    split_ifs with hlt
    · exact ih hlt
    · have hi_eq : i = m := by rw [length_altZero] at hi hlt; omega
      simp [hi_eq]

/-- The `i`-th bit of `altOne n` is `decide (Even i)`. -/
@[simp, grind =] theorem getElem_altOne (n i : ℕ) (hi : i < (altOne n).length) :
    (altOne n)[i] = decide (Even i) := by
  simp only [altOne_def, getElem_wordComp, getElem_altZero, ← decide_not, Nat.not_odd_iff_even]

/-- Front-cons recursion `altZero (n + 1) = false :: altOne n`. -/
theorem altZero_succ_eq_cons (n : ℕ) : altZero (n + 1) = false :: altOne n := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rcases i with _ | j
  · simp [getElem_altZero]
  · rw [getElem_altZero, List.getElem_cons_succ, getElem_altOne]
    simp only [decide_eq_decide, Nat.odd_iff, Nat.even_iff]; omega

/-- Front-cons recursion `altOne (n + 1) = true :: altZero n`. -/
theorem altOne_succ_eq_cons (n : ℕ) : altOne (n + 1) = true :: altZero n := by
  have h := congrArg wordComp (altZero_succ_eq_cons n)
  rwa [wordComp_altZero, wordComp_cons, wordComp_altOne] at h

@[simp, grind =] theorem leftPrefix_altZero (n : ℕ) : leftPrefix (altZero n) = altZero (n - 1) := by
  cases n with
  | zero => rfl
  | succ m => simp [altZero_succ]

@[simp, grind =] theorem leftPrefix_altOne (n : ℕ) : leftPrefix (altOne n) = altOne (n - 1) := by
  rw [altOne_def, leftPrefix_wordComp, leftPrefix_altZero, altOne_def]

@[simp, grind =] theorem rightSuffix_altZero (n : ℕ) :
    rightSuffix (altZero n) = altOne (n - 1) := by
  cases n with
  | zero => rfl
  | succ m => rw [altZero_succ_eq_cons, rightSuffix_cons, Nat.add_sub_cancel]

theorem rightSuffix_altZero_succ (n : ℕ) : rightSuffix (altZero (n + 1)) = altOne n := by simp

@[simp, grind =] theorem rightSuffix_altOne (n : ℕ) :
    rightSuffix (altOne n) = altZero (n - 1) := by
  cases n with
  | zero => rfl
  | succ m => rw [altOne_succ_eq_cons, rightSuffix_cons, Nat.add_sub_cancel]

theorem rightSuffix_altOne_succ (n : ℕ) : rightSuffix (altOne (n + 1)) = altZero n := by simp

@[simp, grind =] theorem middleInfix_altZero (n : ℕ) :
    middleInfix (altZero n) = altOne (n - 2) := by
  rw [middleInfix_def, rightSuffix_altZero, leftPrefix_altOne, Nat.sub_sub]

theorem middleInfix_altZero_add_two (n : ℕ) : middleInfix (altZero (n + 2)) = altOne n := by simp

@[simp, grind =] theorem middleInfix_altOne (n : ℕ) :
    middleInfix (altOne n) = altZero (n - 2) := by
  rw [middleInfix_def, rightSuffix_altOne, leftPrefix_altZero, Nat.sub_sub]

theorem middleInfix_altOne_add_two (n : ℕ) : middleInfix (altOne (n + 2)) = altZero n := by simp

/-- Reversing an even-length `altZero n` gives `altOne n`. -/
theorem wordRev_altZero_of_even {n : ℕ} (hn : Even n) : wordRev (altZero n) = altOne n := by
  obtain ⟨k, rfl⟩ := hn
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_wordRev, length_altZero] at hi₁
  rw [getElem_wordRev, getElem_altZero, getElem_altOne]
  simp only [length_altZero, decide_eq_decide, Nat.odd_iff, Nat.even_iff]; omega

/-- Reversing an odd-length `altZero n` fixes `altZero n`. -/
theorem wordRev_altZero_of_odd {n : ℕ} (hn : Odd n) : wordRev (altZero n) = altZero n := by
  obtain ⟨k, rfl⟩ := hn
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [length_wordRev, length_altZero] at hi₁
  rw [getElem_wordRev, getElem_altZero, getElem_altZero]
  simp only [length_altZero, decide_eq_decide, Nat.odd_iff]; omega

/-- Reversing an even-length `altOne n` gives `altZero n`. -/
theorem wordRev_altOne_of_even {n : ℕ} (hn : Even n) : wordRev (altOne n) = altZero n := by
  rw [altOne_def, wordRev_wordComp, wordRev_altZero_of_even hn, wordComp_altOne]

/-- Reversing an odd-length `altOne n` fixes `altOne n`. -/
theorem wordRev_altOne_of_odd {n : ℕ} (hn : Odd n) : wordRev (altOne n) = altOne n := by
  rw [altOne_def, wordRev_wordComp, wordRev_altZero_of_odd hn, wordComp_altZero]

theorem palindrome_altZero_of_odd {n : ℕ} (hn : Odd n) : (altZero n).Palindrome :=
  palindrome_iff_wordRev_eq.2 (wordRev_altZero_of_odd hn)

theorem palindrome_altOne_of_odd {n : ℕ} (hn : Odd n) : (altOne n).Palindrome :=
  palindrome_iff_wordRev_eq.2 (wordRev_altOne_of_odd hn)

/-- For positive `n`, `altZero n` and `altOne n` are distinct. -/
theorem altZero_ne_altOne_of_pos {n : ℕ} (hpos : 0 < n) : altZero n ≠ altOne n := by
  intro h
  have hget := congrArg (·[0]?) h
  rw [List.getElem?_eq_getElem (by simp [hpos]), List.getElem?_eq_getElem (by simp [hpos]),
    getElem_altZero, getElem_altOne] at hget
  simp at hget

/-- For positive even `n`, `altZero n` is not a palindrome. -/
theorem not_palindrome_altZero_of_even_pos {n : ℕ} (hn : Even n) (hpos : 0 < n) :
    ¬ (altZero n).Palindrome := by
  rw [palindrome_iff_wordRev_eq, wordRev_altZero_of_even hn]
  exact (altZero_ne_altOne_of_pos hpos).symm

/-- For positive even `n`, `altOne n` is not a palindrome. -/
theorem not_palindrome_altOne_of_even_pos {n : ℕ} (hn : Even n) (hpos : 0 < n) :
    ¬ (altOne n).Palindrome := by
  rw [← palindrome_wordComp_iff, wordComp_altOne]
  exact not_palindrome_altZero_of_even_pos hn hpos

/-- Left-prefix step-2 expansion `altZero (n + 2) = [false, true] ++ altZero n`. -/
theorem altZero_add_two_eq_append_left (n : ℕ) : altZero (n + 2) = [false, true] ++ altZero n := by
  rw [altZero_succ_eq_cons, altOne_succ_eq_cons]; rfl

/-- Left-prefix step-2 expansion `altOne (n + 2) = [true, false] ++ altOne n`. -/
theorem altOne_add_two_eq_append_left (n : ℕ) : altOne (n + 2) = [true, false] ++ altOne n := by
  rw [altOne_succ_eq_cons, altZero_succ_eq_cons]; rfl

/-- Right-suffix step-2 expansion `altZero (n + 2) = altZero n ++ [false, true]` when `Even n`. -/
theorem altZero_add_two_of_even {n : ℕ} (hn : Even n) :
    altZero (n + 2) = altZero n ++ [false, true] := by
  have hn1 : Odd (n + 1) := hn.add_one
  have hnot : ¬ Odd n := Nat.not_odd_iff_even.2 hn
  simp [altZero_succ, hn1, hnot]

/-- Right-suffix step-2 expansion `altZero (n + 2) = altZero n ++ [true, false]` when `Odd n`. -/
theorem altZero_add_two_of_odd {n : ℕ} (hn : Odd n) :
    altZero (n + 2) = altZero n ++ [true, false] := by
  have hn1 : ¬ Odd (n + 1) := Nat.not_odd_iff_even.2 hn.add_one
  simp [altZero_succ, hn, hn1]

/-- Right-suffix step-2 expansion `altOne (n + 2) = altOne n ++ [true, false]` when `Even n`. -/
theorem altOne_add_two_of_even {n : ℕ} (hn : Even n) :
    altOne (n + 2) = altOne n ++ [true, false] := by
  have h := congrArg wordComp (altZero_add_two_of_even hn)
  simpa only [wordComp_altZero, wordComp_append, wordComp_cons, wordComp_nil,
    Bool.not_false, Bool.not_true] using h

/-- Right-suffix step-2 expansion `altOne (n + 2) = altOne n ++ [false, true]` when `Odd n`. -/
theorem altOne_add_two_of_odd {n : ℕ} (hn : Odd n) :
    altOne (n + 2) = altOne n ++ [false, true] := by
  have h := congrArg wordComp (altZero_add_two_of_odd hn)
  simpa only [wordComp_altZero, wordComp_append, wordComp_cons, wordComp_nil,
    Bool.not_false, Bool.not_true] using h

theorem allZero_ne_allOne_of_pos {n : ℕ} (hpos : 0 < n) : allZero n ≠ allOne n := by
  intro h; have hget := congrArg (·[0]?) h
  rw [List.getElem?_eq_getElem (by simp [hpos]), List.getElem?_eq_getElem (by simp [hpos]),
    getElem_allZero, getElem_allOne] at hget; simp at hget

theorem allZero_ne_altZero_of_two_le {n : ℕ} (hn : 2 ≤ n) : allZero n ≠ altZero n := by
  intro h; have hget := congrArg (·[1]?) h
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    getElem_allZero, getElem_altZero] at hget; simp at hget

theorem allZero_ne_altOne_of_pos {n : ℕ} (hpos : 0 < n) : allZero n ≠ altOne n := by
  intro h; have hget := congrArg (·[0]?) h
  rw [List.getElem?_eq_getElem (by simp [hpos]), List.getElem?_eq_getElem (by simp [hpos]),
    getElem_allZero, getElem_altOne] at hget; simp at hget

theorem allOne_ne_altZero_of_pos {n : ℕ} (hpos : 0 < n) : allOne n ≠ altZero n := by
  intro h; have hget := congrArg (·[0]?) h
  rw [List.getElem?_eq_getElem (by simp [hpos]), List.getElem?_eq_getElem (by simp [hpos]),
    getElem_allOne, getElem_altZero] at hget; simp at hget

theorem allOne_ne_altOne_of_two_le {n : ℕ} (hn : 2 ≤ n) : allOne n ≠ altOne n := by
  intro h; have hget := congrArg (·[1]?) h
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
    getElem_allOne, getElem_altOne] at hget; simp at hget

theorem not_isConstWord_altZero_of_two_le {n : ℕ} (hn : 2 ≤ n) : ¬ IsConstWord (altZero n) := by
  rintro (h | h)
  · rw [length_altZero] at h; exact allZero_ne_altZero_of_two_le hn h.symm
  · rw [length_altZero] at h; exact allOne_ne_altZero_of_pos (by omega) h.symm

theorem not_isConstWord_altOne_of_two_le {n : ℕ} (hn : 2 ≤ n) : ¬ IsConstWord (altOne n) := by
  rw [← isConstWord_wordComp_iff, wordComp_altOne]
  exact not_isConstWord_altZero_of_two_le hn

/-- Predicate for nonempty even-length alternating strings $w \in \{T\}^{\mathrm{even} > 0}$. -/
def IsPosEvenAltZero (w : List Bool) : Prop := w ≠ [] ∧ Even w.length ∧ w = altZero w.length
theorem isPosEvenAltZero_def (w : List Bool) :
    IsPosEvenAltZero w = (w ≠ [] ∧ Even w.length ∧ w = altZero w.length) := rfl
theorem isPosEvenAltZero_iff {w : List Bool} :
    IsPosEvenAltZero w ↔ w ≠ [] ∧ Even w.length ∧ w = altZero w.length := Iff.rfl
instance instDecidableIsPosEvenAltZero (w : List Bool) : Decidable (IsPosEvenAltZero w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Predicate for nonempty even-length alternating strings $w \in \{CT\}^{\mathrm{even} > 0}$. -/
def IsPosEvenAltOne (w : List Bool) : Prop := w ≠ [] ∧ Even w.length ∧ w = altOne w.length
theorem isPosEvenAltOne_def (w : List Bool) :
    IsPosEvenAltOne w = (w ≠ [] ∧ Even w.length ∧ w = altOne w.length) := rfl
theorem isPosEvenAltOne_iff {w : List Bool} :
    IsPosEvenAltOne w ↔ w ≠ [] ∧ Even w.length ∧ w = altOne w.length := Iff.rfl
instance instDecidableIsPosEvenAltOne (w : List Bool) : Decidable (IsPosEvenAltOne w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

@[simp] theorem not_isPosEvenAltZero_nil : ¬ IsPosEvenAltZero [] := by simp [IsPosEvenAltZero]
@[simp] theorem not_isPosEvenAltOne_nil : ¬ IsPosEvenAltOne [] := by simp [IsPosEvenAltOne]

@[simp, grind =] theorem isPosEvenAltZero_altZero_iff {n : ℕ} :
    IsPosEvenAltZero (altZero n) ↔ 0 < n ∧ Even n := by
  simp [IsPosEvenAltZero, ← List.length_pos_iff]

@[simp, grind =] theorem isPosEvenAltOne_altOne_iff {n : ℕ} :
    IsPosEvenAltOne (altOne n) ↔ 0 < n ∧ Even n := by
  simp [IsPosEvenAltOne, ← List.length_pos_iff]

/-- `IsPosEvenAltZero` and `IsPosEvenAltOne` are mutually exclusive. -/
theorem not_isPosEvenAltZero_and_isPosEvenAltOne (w : List Bool) :
    ¬ (IsPosEvenAltZero w ∧ IsPosEvenAltOne w) := by
  rintro ⟨⟨hwne, _, hw0⟩, ⟨_, _, hw1⟩⟩
  exact altZero_ne_altOne_of_pos (List.length_pos_iff.2 hwne) (hw0.symm.trans hw1)

@[simp, grind =] theorem isPosEvenAltZero_wordComp_iff {w : List Bool} :
    IsPosEvenAltZero (wordComp w) ↔ IsPosEvenAltOne w := by
  refine ⟨fun ⟨hne, hev, h⟩ ↦ ⟨by simpa using hne, by simpa using hev, ?_⟩,
    fun ⟨hne, hev, h⟩ ↦ ⟨by simpa using hne, by simpa using hev, ?_⟩⟩
  · simpa using congrArg wordComp h
  · obtain ⟨n, rfl⟩ : ∃ n, w = altOne n := ⟨w.length, h⟩; simp

@[simp, grind =] theorem isPosEvenAltOne_wordComp_iff {w : List Bool} :
    IsPosEvenAltOne (wordComp w) ↔ IsPosEvenAltZero w := by
  rw [← isPosEvenAltZero_wordComp_iff, wordComp_wordComp]

@[simp, grind =] theorem isPosEvenAltZero_wordRev_iff {w : List Bool} :
    IsPosEvenAltZero (wordRev w) ↔ IsPosEvenAltOne w := by
  refine ⟨fun ⟨hne, hev, h⟩ ↦ ?_, fun ⟨hne, hev, h⟩ ↦ ?_⟩
  · have hev' : Even w.length := by simpa using hev
    refine ⟨by simpa using hne, hev', ?_⟩
    simpa [length_wordRev, wordRev_altZero_of_even hev'] using congrArg wordRev h
  · refine ⟨by simpa using hne, by simpa using hev, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, w = altOne n := ⟨w.length, h⟩
    have hev' : Even n := by simpa using hev
    simp [wordRev_altOne_of_even hev']

@[simp, grind =] theorem isPosEvenAltOne_wordRev_iff {w : List Bool} :
    IsPosEvenAltOne (wordRev w) ↔ IsPosEvenAltZero w := by
  rw [← isPosEvenAltZero_wordRev_iff, wordRev_wordRev]

/-- Concrete evaluations on $\mathbf{0010110}$, $T^7$, and $CT^7$. -/
theorem section0_example :
    leftPrefix [false, false, true, false, true, true, false] =
        [false, false, true, false, true, true] ∧
      rightSuffix [false, false, true, false, true, true, false] =
        [false, true, false, true, true, false] ∧
      middleInfix [false, false, true, false, true, true, false] =
        [false, true, false, true, true] ∧
      wordRev [false, false, true, false, true, true, false] =
        [false, true, true, false, true, false, false] ∧
      wordComp [false, false, true, false, true, true, false] =
        [true, true, false, true, false, false, true] ∧
      altZero 7 = [false, true, false, true, false, true, false] ∧
      altOne 7 = [true, false, true, false, true, false, true] := by decide

/-! ### 5. Contiguous Word Slices, Finite-Length Word Finsets, and Subshift Patterns -/

/-- The contiguous slice $w_{[a, b)}$ of a binary string `w`, defined as `(w.take b).drop a`. -/
def wordSlice (w : List Bool) (a b : ℕ) : List Bool := (w.take b).drop a
theorem wordSlice_def (w : List Bool) (a b : ℕ) : wordSlice w a b = (w.take b).drop a := rfl

@[simp, grind =] theorem length_wordSlice (w : List Bool) (a b : ℕ) :
    (wordSlice w a b).length = min b w.length - a := by simp [wordSlice]

theorem length_wordSlice_of_le {w : List Bool} {a b : ℕ} (hb : b ≤ w.length) :
    (wordSlice w a b).length = b - a := by rw [length_wordSlice, Nat.min_eq_left hb]

@[simp, grind =] theorem getElem_wordSlice (w : List Bool) (a b i : ℕ)
    (hi : i < (wordSlice w a b).length) :
    (wordSlice w a b)[i] = w[a + i]'(by rw [length_wordSlice] at hi; omega) := by simp [wordSlice]

@[simp, grind =] theorem wordSlice_self (w : List Bool) (a : ℕ) : wordSlice w a a = [] := by
  simp [wordSlice]

@[simp, grind =] theorem wordSlice_zero_length (w : List Bool) : wordSlice w 0 w.length = w := by
  simp [wordSlice]

theorem leftPrefix_eq_wordSlice (w : List Bool) :
    leftPrefix w = wordSlice w 0 (w.length - 1) := by simp [wordSlice, leftPrefix_eq_take]

theorem rightSuffix_eq_wordSlice (w : List Bool) :
    rightSuffix w = wordSlice w 1 w.length := by simp [wordSlice, rightSuffix_eq_drop]

theorem middleInfix_eq_wordSlice (w : List Bool) :
    middleInfix w = wordSlice w 1 (w.length - 1) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_middleInfix, getElem_wordSlice]; simp only [Nat.add_comm 1 i]

theorem leftPrefix_wordSlice {w : List Bool} (a : ℕ) {b : ℕ} (hb : b ≤ w.length) :
    leftPrefix (wordSlice w a b) = wordSlice w a (b - 1) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_leftPrefix, getElem_wordSlice, getElem_wordSlice]

@[simp, grind =] theorem rightSuffix_wordSlice (w : List Bool) (a b : ℕ) :
    rightSuffix (wordSlice w a b) = wordSlice w (a + 1) b := by
  rw [rightSuffix_eq_drop, wordSlice_def, wordSlice_def, List.drop_drop]

theorem middleInfix_wordSlice {w : List Bool} (a : ℕ) {b : ℕ} (hb : b ≤ w.length) :
    middleInfix (wordSlice w a b) = wordSlice w (a + 1) (b - 1) := by
  rw [middleInfix_def, rightSuffix_wordSlice, leftPrefix_wordSlice (a + 1) hb]

/-- Nested slicing `wordSlice (wordSlice w a b) c d = wordSlice w (a + c) (min (a + d) b)`. -/
theorem wordSlice_wordSlice_eq_min (w : List Bool) (a b c d : ℕ) :
    wordSlice (wordSlice w a b) c d = wordSlice w (a + c) (min (a + d) b) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_wordSlice, getElem_wordSlice, getElem_wordSlice]
  simp only [Nat.add_assoc]

/-- Nested slicing `wordSlice (wordSlice w a b) c d = wordSlice w (a + c) (a + d)` when
`a + d ≤ b`. -/
theorem wordSlice_wordSlice (w : List Bool) {a b c d : ℕ} (hd : a + d ≤ b) :
    wordSlice (wordSlice w a b) c d = wordSlice w (a + c) (a + d) := by
  rw [wordSlice_wordSlice_eq_min, Nat.min_eq_left hd]

/-- Adjacent slices `wordSlice w a b` and `wordSlice w b c` concatenate to `wordSlice w a c` when
`a ≤ b ≤ c`. -/
theorem wordSlice_append_wordSlice (w : List Bool) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    wordSlice w a b ++ wordSlice w b c = wordSlice w a c := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_append, getElem_wordSlice]
  split_ifs with hlt
  · rw [getElem_wordSlice]
  · rw [getElem_wordSlice]
    rw [length_wordSlice] at hlt
    rw [length_wordSlice] at hi₂
    have hidx : b + (i - (wordSlice w a b).length) = a + i := by
      rw [length_wordSlice]; omega
    simp only [hidx]

/-- Slicing `InfiniteWord.infSlice u 0 N` on `[i, i + m)` with `i + m ≤ N` recovers
`InfiniteWord.infSlice u i m`. -/
theorem wordSlice_infSlice (u : ℕ → Bool) {i m N : ℕ} (h : i + m ≤ N) :
    wordSlice (InfiniteWord.infSlice u 0 N) i (i + m) = InfiniteWord.infSlice u i m := by
  rw [wordSlice_def, InfiniteWord.infSlice_take, Nat.min_eq_left h, InfiniteWord.infSlice_drop,
    Nat.zero_add, Nat.add_sub_cancel_left]

@[simp, grind =] theorem leftPrefix_infSlice (u : ℕ → Bool) (i n : ℕ) :
    leftPrefix (InfiniteWord.infSlice u i (n + 1)) = InfiniteWord.infSlice u i n := by
  rw [leftPrefix_eq_take, InfiniteWord.length_infSlice, Nat.add_sub_cancel,
    InfiniteWord.infSlice_take, Nat.min_eq_left (Nat.le_succ n)]

@[simp, grind =] theorem rightSuffix_infSlice (u : ℕ → Bool) (i n : ℕ) :
    rightSuffix (InfiniteWord.infSlice u i (n + 1)) = InfiniteWord.infSlice u (i + 1) n := by
  rw [rightSuffix_eq_drop, InfiniteWord.infSlice_drop, Nat.add_sub_cancel]

@[simp, grind =] theorem middleInfix_infSlice (u : ℕ → Bool) (i n : ℕ) :
    middleInfix (InfiniteWord.infSlice u i (n + 2)) = InfiniteWord.infSlice u (i + 1) n := by
  rw [middleInfix_def, rightSuffix_infSlice, leftPrefix_infSlice]

/-- Canonical infinite zero-padded extension of a finite binary string `w : List Bool`. -/
def extendWord (w : List Bool) (i : ℕ) : Bool := if h : i < w.length then w[i] else false
theorem extendWord_def (w : List Bool) (i : ℕ) :
    extendWord w i = if h : i < w.length then w[i] else false := rfl

/-- Within `i + n ≤ w.length`, `InfiniteWord.infSlice (extendWord w) i n` equals
`wordSlice w i (i + n)`. -/
theorem infSlice_extendWord (w : List Bool) {i n : ℕ} (h : i + n ≤ w.length) :
    InfiniteWord.infSlice (extendWord w) i n = wordSlice w i (i + n) := by
  refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
  rw [InfiniteWord.getElem_infSlice, getElem_wordSlice, extendWord_def]
  rw [InfiniteWord.length_infSlice] at hj₁
  have hlt : i + j < w.length := by omega
  simp [hlt]

@[simp, grind =] theorem infSlice_extendWord_zero_length (w : List Bool) :
    InfiniteWord.infSlice (extendWord w) 0 w.length = w := by
  rw [infSlice_extendWord w (by omega), Nat.zero_add, wordSlice_zero_length]

/-- Computable `Finset` of all binary strings of length `n`. -/
def wordsOfLength : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (wordsOfLength n).image (false :: ·) ∪ (wordsOfLength n).image (true :: ·)

@[simp, grind =] theorem wordsOfLength_zero : wordsOfLength 0 = {[]} := rfl

/-- Front-cons decomposition of `wordsOfLength (n + 1)`. -/
theorem wordsOfLength_succ_eq_cons_union (n : ℕ) :
    wordsOfLength (n + 1) =
      (wordsOfLength n).image (false :: ·) ∪ (wordsOfLength n).image (true :: ·) := rfl

/-- Membership in `wordsOfLength n` is equivalent to having length `n`. -/
@[simp, grind =] theorem mem_wordsOfLength {n : ℕ} {w : List Bool} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength]
  | succ m ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons a u => cases a <;> simp [wordsOfLength, ih]

/-- There are $2^n$ binary strings of length `n`. -/
@[simp, grind =] theorem card_wordsOfLength (n : ℕ) : (wordsOfLength n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hdisj : Disjoint ((wordsOfLength m).image (false :: ·))
        ((wordsOfLength m).image (true :: ·)) := by
      refine Finset.disjoint_left.2 fun w h0 h1 ↦ ?_
      simp only [Finset.mem_image] at h0 h1
      obtain ⟨u, _, rfl⟩ := h0; obtain ⟨v, _, hv⟩ := h1
      exact Bool.false_ne_true (List.cons.inj hv).1.symm
    rw [wordsOfLength_succ_eq_cons_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih,
      Nat.pow_succ, Nat.mul_two]

/-- Snoc decomposition of `wordsOfLength (n + 1)` into `u ++ [false]` and `u ++ [true]` branches. -/
theorem wordsOfLength_succ_eq_snoc_union (n : ℕ) :
    wordsOfLength (n + 1) =
      (wordsOfLength n).image (· ++ [false]) ∪ (wordsOfLength n).image (· ++ [true]) := by
  ext w
  simp only [Finset.mem_union, Finset.mem_image, mem_wordsOfLength]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hne : w ≠ [] := by intro h; simp [h] at hw
    cases hlast : w.getLast hne
    · exact Or.inl ⟨leftPrefix w, by simp [hw], by rw [← hlast, eq_leftPrefix_append_getLast hne]⟩
    · exact Or.inr ⟨leftPrefix w, by simp [hw], by rw [← hlast, eq_leftPrefix_append_getLast hne]⟩
  · rintro (⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩) <;> simp

/-- The 4-element `Finset` of extensions `{a :: (u ++ [b]) | a, b ∈ Bool}` over `u`. -/
def middleFibre (u : List Bool) : Finset (List Bool) :=
  {false :: (u ++ [false]), false :: (u ++ [true]),
    true :: (u ++ [false]), true :: (u ++ [true])}

theorem middleFibre_def (u : List Bool) :
    middleFibre u = {false :: (u ++ [false]), false :: (u ++ [true]),
      true :: (u ++ [false]), true :: (u ++ [true])} := rfl

@[simp, grind =] theorem mem_middleFibre {w u : List Bool} :
    w ∈ middleFibre u ↔ ∃ a b : Bool, w = a :: (u ++ [b]) := by
  simp only [middleFibre, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨false, false, rfl⟩
    · exact ⟨false, true, rfl⟩
    · exact ⟨true, false, rfl⟩
    · exact ⟨true, true, rfl⟩
  · rintro ⟨a, b, rfl⟩; cases a <;> cases b <;> simp

@[simp, grind =] theorem card_middleFibre (u : List Bool) : (middleFibre u).card = 4 := by
  simp [middleFibre]

/-- Distinct core words `u ≠ v` have disjoint `middleFibre`s. -/
theorem pairwiseDisjoint_middleFibre (s : Finset (List Bool)) :
    (s : Set (List Bool)).PairwiseDisjoint middleFibre := by
  intro u _ v _ huv
  refine Finset.disjoint_left.2 fun w hwu hwv ↦ huv ?_
  obtain ⟨a₁, b₁, rfl⟩ := mem_middleFibre.1 hwu
  obtain ⟨a₂, b₂, hw_eq⟩ := mem_middleFibre.1 hwv
  simpa using congrArg middleInfix hw_eq

/-- Partition of `wordsOfLength (n + 2)` into the 4-element `middleFibre`s over
`u ∈ wordsOfLength n`. -/
theorem wordsOfLength_add_two_biUnion (n : ℕ) :
    wordsOfLength (n + 2) = (wordsOfLength n).biUnion middleFibre := by
  ext w
  simp only [Finset.mem_biUnion, mem_wordsOfLength, mem_middleFibre]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨a, b, hw_eq, _, _⟩ := exists_cons_concat_of_two_le (w := w) (by omega)
    exact ⟨middleInfix w, by simp [hw], a, b, hw_eq⟩
  · rintro ⟨u, rfl, a, b, rfl⟩; simp

/-- Counting words in `wordsOfLength (n + 2)` whose `middleInfix` satisfies `P` multiplies the
length-`n` count by `4`. -/
theorem card_filter_middleInfix_wordsOfLength (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((wordsOfLength (n + 2)).filter fun w ↦ P (middleInfix w)).card =
      4 * ((wordsOfLength n).filter P).card := by
  have hfilter : ((wordsOfLength (n + 2)).filter fun w ↦ P (middleInfix w)) =
      ((wordsOfLength n).filter P).biUnion middleFibre := by
    ext w
    simp only [wordsOfLength_add_two_biUnion, Finset.mem_filter, Finset.mem_biUnion,
      mem_wordsOfLength, mem_middleFibre]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, rfl, a, b, rfl⟩, hP⟩
      rw [middleInfix_cons_concat] at hP; exact ⟨u, ⟨rfl, hP⟩, a, b, rfl⟩
    · rintro ⟨u, ⟨rfl, hP⟩, a, b, rfl⟩
      exact ⟨⟨u, rfl, a, b, rfl⟩, by simpa using hP⟩
  rw [hfilter, Finset.card_biUnion (pairwiseDisjoint_middleFibre _)]
  simp [Nat.mul_comm]

/-- Counting words in `wordsOfLength (n + 1)` whose `rightSuffix` satisfies `P` multiplies the
length-`n` count by `2`. -/
theorem card_filter_rightSuffix_wordsOfLength (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((wordsOfLength (n + 1)).filter fun w ↦ P (rightSuffix w)).card =
      2 * ((wordsOfLength n).filter P).card := by
  let S := (wordsOfLength n).filter P
  have hfilter : ((wordsOfLength (n + 1)).filter fun w ↦ P (rightSuffix w)) =
      S.image (false :: ·) ∪ S.image (true :: ·) := by
    ext w
    simp only [S, wordsOfLength_succ_eq_cons_union, Finset.mem_filter, Finset.mem_union,
      Finset.mem_image, mem_wordsOfLength]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩, hP⟩
      · exact Or.inl ⟨u, ⟨rfl, hP⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨rfl, hP⟩, rfl⟩
    · rintro (⟨u, ⟨rfl, hP⟩, rfl⟩ | ⟨u, ⟨rfl, hP⟩, rfl⟩)
      · exact ⟨Or.inl ⟨u, rfl, rfl⟩, hP⟩
      · exact ⟨Or.inr ⟨u, rfl, rfl⟩, hP⟩
  have hdisj : Disjoint (S.image (false :: ·)) (S.image (true :: ·)) := by
    refine Finset.disjoint_left.2 fun w h0 h1 ↦ ?_
    simp only [Finset.mem_image] at h0 h1
    obtain ⟨u, _, rfl⟩ := h0; obtain ⟨v, _, hv⟩ := h1
    exact Bool.false_ne_true (List.cons.inj hv).1.symm
  rw [hfilter, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), Nat.two_mul]

/-- Counting words in `wordsOfLength (n + 1)` whose `leftPrefix` satisfies `P` multiplies the
length-`n` count by `2`. -/
theorem card_filter_leftPrefix_wordsOfLength (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((wordsOfLength (n + 1)).filter fun w ↦ P (leftPrefix w)).card =
      2 * ((wordsOfLength n).filter P).card := by
  let S := (wordsOfLength n).filter P
  have hfilter : ((wordsOfLength (n + 1)).filter fun w ↦ P (leftPrefix w)) =
      S.image (· ++ [false]) ∪ S.image (· ++ [true]) := by
    ext w
    simp only [S, wordsOfLength_succ_eq_snoc_union, Finset.mem_filter, Finset.mem_union,
      Finset.mem_image, mem_wordsOfLength]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩, hP⟩ <;> rw [leftPrefix_concat] at hP
      · exact Or.inl ⟨u, ⟨rfl, hP⟩, rfl⟩
      · exact Or.inr ⟨u, ⟨rfl, hP⟩, rfl⟩
    · rintro (⟨u, ⟨rfl, hP⟩, rfl⟩ | ⟨u, ⟨rfl, hP⟩, rfl⟩)
      · exact ⟨Or.inl ⟨u, rfl, rfl⟩, by simpa using hP⟩
      · exact ⟨Or.inr ⟨u, rfl, rfl⟩, by simpa using hP⟩
  have hdisj : Disjoint (S.image (· ++ [false])) (S.image (· ++ [true])) := by
    refine Finset.disjoint_left.2 fun w h0 h1 ↦ ?_
    simp only [S, Finset.mem_image, Finset.mem_filter, mem_wordsOfLength] at h0 h1
    obtain ⟨u, _, rfl⟩ := h0; obtain ⟨v, _, heq⟩ := h1
    have htail := List.append_inj_right' heq rfl
    simp at htail
  rw [hfilter, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_inj_left' h rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_inj_left' h rfl), Nat.two_mul]

/-- Filtering `wordsOfLength n` by `P ∘ wordRev` preserves cardinality. -/
theorem card_filter_wordRev_wordsOfLength (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((wordsOfLength n).filter fun w ↦ P (wordRev w)).card =
      ((wordsOfLength n).filter P).card := by
  refine Finset.card_bij (fun w _ ↦ wordRev w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ wordRev_injective h)
    (fun w hw ↦ ⟨wordRev w, ?_, wordRev_wordRev w⟩)
  · simp only [Finset.mem_filter, mem_wordsOfLength] at hw ⊢; exact ⟨by simp [hw.1], hw.2⟩
  · simp only [Finset.mem_filter, mem_wordsOfLength] at hw ⊢
    exact ⟨by simp [hw.1], by simpa using hw.2⟩

/-- Filtering `wordsOfLength n` by `P ∘ wordComp` preserves cardinality. -/
theorem card_filter_wordComp_wordsOfLength (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((wordsOfLength n).filter fun w ↦ P (wordComp w)).card =
      ((wordsOfLength n).filter P).card := by
  refine Finset.card_bij (fun w _ ↦ wordComp w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ wordComp_injective h) (fun w hw ↦ ⟨wordComp w, ?_, wordComp_wordComp w⟩)
  · simp only [Finset.mem_filter, mem_wordsOfLength] at hw ⊢; exact ⟨by simp [hw.1], hw.2⟩
  · simp only [Finset.mem_filter, mem_wordsOfLength] at hw ⊢
    exact ⟨by simp [hw.1], by simpa using hw.2⟩

/-- Canonical `SymbolicDynamics.FullShift.Pattern Bool ℕ` associated with a finite binary string
`w`, supported on `Finset.range w.length`. -/
def wordPattern (w : List Bool) : SymbolicDynamics.FullShift.Pattern Bool ℕ where
  config i := if h : i < w.length then w[i] else false
  support := Finset.range w.length
  condition i hi := by
    rw [Finset.mem_range] at hi
    exact dite_eq_right_iff.2 fun h ↦ (hi h).elim

theorem wordPattern_def (w : List Bool) :
    wordPattern w =
      { config := fun i ↦ if h : i < w.length then w[i] else false
        support := Finset.range w.length
        condition := fun i hi ↦ by
          rw [Finset.mem_range] at hi
          exact dite_eq_right_iff.2 fun h ↦ (hi h).elim } := rfl

@[simp, grind =] theorem wordPattern_support (w : List Bool) :
    (wordPattern w).support = Finset.range w.length := rfl

@[simp, grind =] theorem wordPattern_config_of_lt (w : List Bool) {i : ℕ} (hi : i < w.length) :
    (wordPattern w).config i = w[i] := by simp [wordPattern, hi]

/-- Occurrence of `wordPattern w` in `u : ℕ → Bool` at position `k` is equivalent to
`InfiniteWord.infSlice u k w.length = w`. -/
@[grind =] theorem occursInAt_wordPattern_iff (w : List Bool) (u : ℕ → Bool) (k : ℕ) :
    (wordPattern w).occursInAt u k ↔ InfiniteWord.infSlice u k w.length = w := by
  change (∀ i ∈ (wordPattern w).support, u (k + i) = (wordPattern w).config i) ↔ _
  simp only [wordPattern_support, Finset.mem_range]
  refine ⟨fun h ↦ List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [InfiniteWord.getElem_infSlice, h i hi₂, wordPattern_config_of_lt w hi₂]
  · rw [wordPattern_config_of_lt w hi]
    have hget := congrArg (·[i]?) h
    rw [List.getElem?_eq_getElem (by simp [hi]), List.getElem?_eq_getElem hi,
      InfiniteWord.getElem_infSlice] at hget
    exact Option.some.inj hget

/-- Avoiding `wordPattern '' F` in the full shift `{0, 1}^ℕ` is equivalent to avoiding every finite
word `w ∈ F` among all contiguous slices `InfiniteWord.infSlice u k w.length`. -/
theorem mem_forbidden_image_wordPattern_iff (F : Set (List Bool)) (u : ℕ → Bool) :
    u ∈ SymbolicDynamics.FullShift.forbidden (wordPattern '' F) ↔
      ∀ w ∈ F, ∀ k : ℕ, InfiniteWord.infSlice u k w.length ≠ w := by
  simp [SymbolicDynamics.FullShift.forbidden, occursInAt_wordPattern_iff]

end Papers.arxiv_2411_00562
