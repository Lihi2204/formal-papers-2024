module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eudes Antonio Costa and Ronaldo Antônio Santos, "Reverse Divisors and Magic Numbers",
arXiv:2404.06656 (v1), https://arxiv.org/abs/2404.06656v1 (DOI: 10.2478/rmm-2025-0012).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2404_06656.Codes
public import Papers.arxiv_2404_06656.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring

/-!
# Fibonacci Counting of Borrow Codes and Ball's Magic Numbers

This module formalizes the Fibonacci enumeration of strict borrow codes and Ball's magic numbers
from Section 2 and Subsection 2.1 of Costa and Santos's paper "Reverse Divisors and Magic Numbers"
(`arXiv:2404.06656v1`) under standard Lean axioms.

## Main declarations

- Strict code finset and strict Ball magic set:
  `Papers.arxiv_2404_06656.websterCodeFinset`,
  `Papers.arxiv_2404_06656.mem_websterCodeFinset_iff`,
  `Papers.arxiv_2404_06656.strictBallMagicSet`,
  `Papers.arxiv_2404_06656.mem_strictBallMagicSet_iff`.
- Fibonacci enumeration of strict codes and strict Ball magic numbers:
  `Papers.arxiv_2404_06656.card_websterCodeFinset_even`,
  `Papers.arxiv_2404_06656.card_websterCodeFinset_odd`,
  `Papers.arxiv_2404_06656.card_strictBallMagicSet_even`,
  `Papers.arxiv_2404_06656.card_strictBallMagicSet_odd`.
- Full count of Ball's magic numbers (Theorem `\ref{TMb}` and its even-length companion):
  `Papers.arxiv_2404_06656.ballMagicCount_odd`,
  `Papers.arxiv_2404_06656.ballMagicCount_even`,
  `Papers.arxiv_2404_06656.sum_fib_even_eq`,
  `Papers.arxiv_2404_06656.two_lt_ballMagicCount_odd`.
- Explicit verification of the worked table for lengths `2` through `7`:
  `Papers.arxiv_2404_06656.card_strictBallMagicSet_two_to_seven`,
  `Papers.arxiv_2404_06656.strictBallMagicSet_two`,
  `Papers.arxiv_2404_06656.strictBallMagicSet_three`,
  `Papers.arxiv_2404_06656.strictBallMagicSet_four`,
  `Papers.arxiv_2404_06656.strictBallMagicSet_five`,
  `Papers.arxiv_2404_06656.strictBallMagicSet_six`,
  `Papers.arxiv_2404_06656.table_row_1090089_factorization`,
  `Papers.arxiv_2404_06656.table_row_1099890_code`.

## Source correspondence

- Section 2: strict-code sequence `1, 1, 3, 3, 8, 8, ...` (`card_strictBallMagicSet_two_to_seven`),
  Theorem `\ref{TMb}` (`ballMagicCount_odd`, `sum_fib_even_eq`), and the even-length remark
  (`ballMagicCount_even`).
- Section 2.1: Example table for `n ≤ 6` (`strictBallMagicSet_two`, `strictBallMagicSet_three`,
  `strictBallMagicSet_four`, `strictBallMagicSet_five`, `strictBallMagicSet_six`) and the lower
  bound `2 < B(2n + 1)` for `n > 1` (`two_lt_ballMagicCount_odd`).

## Formalization Notes

- In the Section 2.1 table for `n = 6`, the row for `B = 1099890` prints code `111000` instead of
  `111100` (whereas the truncated code column correctly lists `11110` and `111000` yields
  `1098900`; see `table_row_1099890_code`).
- In the same table for `n = 6`, the row for `B = 1090089` prints factorization `99 × 11101`
  instead of `99 × 11011` (whereas the truncated code and code columns correctly list `11011` and
  `110110`; see `table_row_1090089_factorization`).
-/

public section

namespace Papers.arxiv_2404_06656

/-! ### Part 1: Decidable Webster codes, strict code finset, and strict Ball magic set -/

private def binaryLists : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (binaryLists L).image (fun l ↦ 0 :: l) ∪ (binaryLists L).image (fun l ↦ 1 :: l)

private theorem mem_binaryLists {L : ℕ} {z : List ℕ} :
    z ∈ binaryLists L ↔ z.length = L ∧ ∀ d ∈ z, d = 0 ∨ d = 1 := by
  induction L generalizing z with
  | zero =>
    simp only [binaryLists, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h ↦ absurd h (List.not_mem_nil)⟩
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ L ih =>
    simp only [binaryLists, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨l, ⟨hlen, hbin⟩, rfl⟩ | ⟨l, ⟨hlen, hbin⟩, rfl⟩)
      · refine ⟨by simp [hlen], fun d hd ↦ ?_⟩
        rcases List.mem_cons.mp hd with rfl | hl
        · exact Or.inl rfl
        · exact hbin d hl
      · refine ⟨by simp [hlen], fun d hd ↦ ?_⟩
        rcases List.mem_cons.mp hd with rfl | hl
        · exact Or.inr rfl
        · exact hbin d hl
    · rintro ⟨hlen, hbin⟩
      cases z with
      | nil => simp at hlen
      | cons d l =>
        have hl_len : l.length = L := by simpa using hlen
        have hl_bin : ∀ x ∈ l, x = 0 ∨ x = 1 := fun x hx ↦ hbin x (List.mem_cons_of_mem d hx)
        rcases hbin d List.mem_cons_self with rfl | rfl
        · exact Or.inl ⟨l, ⟨hl_len, hl_bin⟩, rfl⟩
        · exact Or.inr ⟨l, ⟨hl_len, hl_bin⟩, rfl⟩

private def isWebsterCodeB (z : List ℕ) : Bool :=
  decide (2 ≤ z.length) &&
  z.all (fun d ↦ decide (d = 0 ∨ d = 1)) &&
  (z[0]? == some 1) &&
  (z[z.length - 1]? == some 0) &&
  (List.range (z.length - 1)).all (fun i ↦
    (!(z[i + 1]? == some 1 && z[i]? == some 0) || z[z.length - 1 - i - 1]? == some 0) &&
    (!(z[i + 1]? == some 0 && z[i]? == some 1) || z[z.length - 1 - i - 1]? == some 1))

private theorem isWebsterCodeB_eq_true_iff (z : List ℕ) :
    isWebsterCodeB z = true ↔ IsWebsterCode z := by
  rw [isWebsterCode_def, isWebsterCodeB]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨⟨⟨hlen, hbin⟩, h0⟩, hlast⟩, hsym⟩
    refine ⟨hlen, hbin, h0, hlast, ?_, ?_⟩
    · intro i hi h1 h0'
      have h := (hsym i (by omega)).1
      rcases h with (hne | hne) | heq
      · exact absurd h1 hne
      · exact absurd h0' hne
      · exact heq
    · intro i hi h0' h1
      have h := (hsym i (by omega)).2
      rcases h with (hne | hne) | heq
      · exact absurd h0' hne
      · exact absurd h1 hne
      · exact heq
  · rintro ⟨hlen, hbin, h0, hlast, hsym1, hsym2⟩
    refine ⟨⟨⟨⟨hlen, hbin⟩, h0⟩, hlast⟩, fun i hi ↦ ⟨?_, ?_⟩⟩
    · by_cases h1 : z[i + 1]? = some 1
      · by_cases h0' : z[i]? = some 0
        · exact Or.inr (hsym1 i (by omega) h1 h0')
        · exact Or.inl (Or.inr h0')
      · exact Or.inl (Or.inl h1)
    · by_cases h0' : z[i + 1]? = some 0
      · by_cases h1 : z[i]? = some 1
        · exact Or.inr (hsym2 i (by omega) h0' h1)
        · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h0')

/-- The finite set of all borrow code lists of length `L`. -/
def websterCodeFinset (L : ℕ) : Finset (List ℕ) :=
  (binaryLists L).filter (fun z ↦ isWebsterCodeB z = true)

/-- Membership in `websterCodeFinset L` holds if and only if `z` has length `L` and is a borrow
code list. -/
@[simp]
theorem mem_websterCodeFinset_iff {L : ℕ} {z : List ℕ} :
    z ∈ websterCodeFinset L ↔ z.length = L ∧ IsCodeList z := by
  rw [websterCodeFinset, Finset.mem_filter, mem_binaryLists, isWebsterCodeB_eq_true_iff,
    isCodeList_iff_isWebsterCode]
  exact ⟨fun ⟨⟨hlen, _⟩, hw⟩ ↦ ⟨hlen, hw⟩,
    fun ⟨hlen, hw⟩ ↦ ⟨⟨hlen, ((isWebsterCode_def z).mp hw).2.1⟩, hw⟩⟩

/-- The finite set of strict Ball magic numbers of length `L` (those arising from borrow codes of
exact length `L`, without outer zero padding). -/
def strictBallMagicSet (L : ℕ) : Finset ℕ :=
  (websterCodeFinset L).image (fun z ↦ 99 * fromDigitsMSB z.dropLast)

/-- Definitional unfolding of `strictBallMagicSet`. -/
theorem strictBallMagicSet_def (L : ℕ) :
    strictBallMagicSet L =
      (websterCodeFinset L).image (fun z ↦ 99 * fromDigitsMSB z.dropLast) := by rfl

/-- Membership in `strictBallMagicSet L` holds if and only if `B` is `99` times the truncated code
of some borrow code list of length `L`. -/
@[simp]
theorem mem_strictBallMagicSet_iff {L B : ℕ} :
    B ∈ strictBallMagicSet L ↔
      ∃ z, z.length = L ∧ IsCodeList z ∧ 99 * fromDigitsMSB z.dropLast = B := by
  simp only [strictBallMagicSet, Finset.mem_image, mem_websterCodeFinset_iff, and_assoc]

/-! ### Part 2: Pair-automaton Fibonacci counting of even-length borrow codes -/

private def nextPairs : Bool × Bool → Finset (Bool × Bool)
  | (true, false) => {(true, false), (true, true), (false, true)}
  | (false, true) => {(false, true), (false, false), (true, false)}
  | (true, true) => {(true, true), (false, true)}
  | (false, false) => {(false, false), (true, false)}

private theorem mem_nextPairs_iff (p q : Bool × Bool) :
    q ∈ nextPairs p ↔ (p.1 = q.1 ∨ q.2 = p.1) ∧ (p.2 = q.2 ∨ q.2 = p.1) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨a', b'⟩
  cases a <;> cases b <;> cases a' <;> cases b' <;> decide

private theorem card_nextPairs_diff (p : Bool × Bool) :
    ((nextPairs p).filter (fun q ↦ q.1 ≠ q.2)).card = if p.1 ≠ p.2 then 2 else 1 := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

private theorem card_nextPairs_same (p : Bool × Bool) :
    ((nextPairs p).filter (fun q ↦ q.1 = q.2)).card = 1 := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> decide

private def validPaths : ℕ → Finset (List (Bool × Bool))
  | 0 => {[(true, false)]}
  | m + 1 =>
    (validPaths m).biUnion fun l ↦
      match l with
      | [] => ∅
      | p :: _ => (nextPairs p).image (· :: l)

private def isDiffHead : List (Bool × Bool) → Prop
  | p :: _ => p.1 ≠ p.2
  | [] => False

private instance : DecidablePred isDiffHead := fun l ↦
  match l with
  | p :: _ => inferInstanceAs (Decidable (p.1 ≠ p.2))
  | [] => isFalse id

private def diffPaths (m : ℕ) : Finset (List (Bool × Bool)) :=
  (validPaths m).filter isDiffHead

private def samePaths (m : ℕ) : Finset (List (Bool × Bool)) :=
  (validPaths m).filter (fun l ↦ ¬ isDiffHead l)

private theorem length_of_mem_validPaths {m : ℕ} {l : List (Bool × Bool)}
    (hl : l ∈ validPaths m) : l.length = m + 1 := by
  induction m generalizing l with
  | zero =>
    rw [validPaths, Finset.mem_singleton] at hl; subst hl; rfl
  | succ m ih =>
    rw [validPaths, Finset.mem_biUnion] at hl
    rcases hl with ⟨l', hl', hmem⟩
    cases l' with
    | nil => simp at hmem
    | cons p t =>
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨q, _, rfl⟩
      simp [ih hl']

private theorem mem_validPaths_iff {m : ℕ} {l : List (Bool × Bool)} :
    l ∈ validPaths m ↔
      l.length = m + 1 ∧ l[m]? = some (true, false) ∧
        ∀ j, (hj : j + 1 < l.length) → l[j] ∈ nextPairs l[j + 1] := by
  induction m generalizing l with
  | zero =>
    rw [validPaths, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, rfl, fun j hj ↦ by simp at hj⟩
    · rintro ⟨hlen, h0, _⟩
      cases l with
      | nil => simp at hlen
      | cons p t =>
        have ht : t = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst ht
        have hp : p = (true, false) := Option.some.inj (by simpa using h0)
        subst hp; rfl
  | succ m ih =>
    rw [validPaths, Finset.mem_biUnion]
    constructor
    · rintro ⟨l', hl', hmem⟩
      cases l' with
      | nil => simp at hmem
      | cons p t =>
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨q, hq, rfl⟩
        obtain ⟨hlen', hlast', hstep'⟩ := ih.mp hl'
        refine ⟨by simp [hlen'], by simpa using hlast', fun j hj ↦ ?_⟩
        cases j with
        | zero => simpa using hq
        | succ j => exact hstep' j (by simpa using hj)
    · rintro ⟨hlen, hlast, hstep⟩
      cases l with
      | nil => simp at hlen
      | cons q l' =>
        cases l' with
        | nil => simp at hlen
        | cons p t =>
          have hl'_mem : (p :: t) ∈ validPaths m := by
            rw [ih]
            refine ⟨by simpa using hlen, by simpa using hlast, fun j hj ↦ ?_⟩
            exact hstep (j + 1) (by simpa using hj)
          refine ⟨p :: t, hl'_mem, ?_⟩
          rw [Finset.mem_image]
          exact ⟨q, by simpa using hstep 0 (by simp), rfl⟩

private theorem card_diffPaths_samePaths (m : ℕ) :
    (diffPaths m).card = Nat.fib (2 * m + 1) ∧ (samePaths m).card = Nat.fib (2 * m) := by
  induction m with
  | zero =>
    constructor <;> decide
  | succ m ih =>
    have hdisj : Set.PairwiseDisjoint (validPaths m : Set (List (Bool × Bool)))
        (fun l ↦ match l with | [] => ∅ | p :: _ => (nextPairs p).image (· :: l)) := by
      intro l₁ _ l₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      cases l₁ with
      | nil => simp at hx₁
      | cons p₁ t₁ =>
        cases l₂ with
        | nil => simp at hx₂
        | cons p₂ t₂ =>
          rw [Finset.mem_image] at hx₁ hx₂
          rcases hx₁ with ⟨q₁, _, rfl⟩
          rcases hx₂ with ⟨q₂, _, heq⟩
          exact hne (List.cons.inj heq).2.symm
    have hdiff : (diffPaths (m + 1)).card = 2 * (diffPaths m).card + (samePaths m).card := by
      rw [diffPaths, validPaths, Finset.filter_biUnion,
        Finset.card_biUnion (fun l₁ h₁ l₂ h₂ hne ↦
          Finset.disjoint_filter_filter (hdisj h₁ h₂ hne))]
      have hterm : ∀ l ∈ validPaths m,
          ((match l with | [] => ∅ | p :: _ => (nextPairs p).image (· :: l)).filter
            isDiffHead).card = if isDiffHead l then 2 else 1 := by
        intro l hl
        have hlen := length_of_mem_validPaths hl
        cases l with
        | nil => simp at hlen
        | cons p t =>
          have hfilt : ((nextPairs p).image (· :: p :: t)).filter isDiffHead =
              ((nextPairs p).filter (fun q ↦ q.1 ≠ q.2)).image (· :: p :: t) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨q, hq, rfl⟩, hd⟩; exact ⟨q, ⟨hq, hd⟩, rfl⟩
            · rintro ⟨q, ⟨hq, hd⟩, rfl⟩; exact ⟨⟨q, hq, rfl⟩, hd⟩
          rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
            card_nextPairs_diff]
          rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, mul_one, mul_comm _ 2]
      rfl
    have hsame : (samePaths (m + 1)).card = (diffPaths m).card + (samePaths m).card := by
      rw [samePaths, validPaths, Finset.filter_biUnion,
        Finset.card_biUnion (fun l₁ h₁ l₂ h₂ hne ↦
          Finset.disjoint_filter_filter (hdisj h₁ h₂ hne))]
      have hterm : ∀ l ∈ validPaths m,
          ((match l with | [] => ∅ | p :: _ => (nextPairs p).image (· :: l)).filter
            (fun x ↦ ¬ isDiffHead x)).card = 1 := by
        intro l hl
        have hlen := length_of_mem_validPaths hl
        cases l with
        | nil => simp at hlen
        | cons p t =>
          have hfilt : ((nextPairs p).image (· :: p :: t)).filter (fun x ↦ ¬ isDiffHead x) =
              ((nextPairs p).filter (fun q ↦ q.1 = q.2)).image (· :: p :: t) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨q, hq, rfl⟩, hd⟩
              exact ⟨q, ⟨hq, not_not.mp hd⟩, rfl⟩
            · rintro ⟨q, ⟨hq, hd⟩, rfl⟩
              exact ⟨⟨q, hq, rfl⟩, not_not.mpr hd⟩
          rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).1),
            card_nextPairs_same]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
      exact (Finset.card_filter_add_card_filter_not (s := validPaths m) isDiffHead).symm
    have hfib1 : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.fib_add_two]
    have hfib2 : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * (m + 1)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.fib_add_two,
        show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    omega

private theorem card_validPaths (m : ℕ) : (validPaths m).card = Nat.fib (2 * (m + 1)) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := validPaths m) isDiffHead
  obtain ⟨hd, hs⟩ := card_diffPaths_samePaths m
  have hfib : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.fib_add_two]
  rw [← hsum]
  change (diffPaths m).card + (samePaths m).card = Nat.fib (2 * (m + 1))
  omega

private def pathToCode (l : List (Bool × Bool)) : List ℕ :=
  l.reverse.map (fun p ↦ p.1.toNat) ++ l.map (fun p ↦ p.2.toNat)

private theorem length_pathToCode (l : List (Bool × Bool)) :
    (pathToCode l).length = 2 * l.length := by
  simp only [pathToCode, List.length_append, List.length_map, List.length_reverse]; omega

private theorem getElem_pathToCode_lt {l : List (Bool × Bool)} {i : ℕ} (hi : i < l.length) :
    (pathToCode l)[i]'(by rw [length_pathToCode]; omega) =
      (l[l.length - 1 - i]'(by omega)).1.toNat := by
  simp only [pathToCode, List.getElem_append_left (by simp [hi] : i <
      (l.reverse.map (fun p ↦ p.1.toNat)).length), List.getElem_map, List.getElem_reverse]

private theorem getElem_pathToCode_ge {l : List (Bool × Bool)} {k : ℕ}
    (hk1 : l.length ≤ k) (hk2 : k < 2 * l.length) :
    (pathToCode l)[k]'(by rw [length_pathToCode]; omega) =
      (l[k - l.length]'(by omega)).2.toNat := by
  have hnot : ¬ k < (l.reverse.map (fun p ↦ p.1.toNat)).length := by simp; omega
  simp only [pathToCode, List.getElem_append_right (Nat.le_of_not_lt hnot),
    List.length_map, List.length_reverse, List.getElem_map]

private theorem pathToCode_mem_websterCodeFinset {m : ℕ} {l : List (Bool × Bool)}
    (hl : l ∈ validPaths m) : pathToCode l ∈ websterCodeFinset (2 * (m + 1)) := by
  obtain ⟨hlen, hlast, hstep⟩ := mem_validPaths_iff.mp hl
  rw [mem_websterCodeFinset_iff, isCodeList_iff_isWebsterCode, isWebsterCode_def,
    length_pathToCode, hlen]
  have hbin : ∀ d ∈ pathToCode l, d = 0 ∨ d = 1 := by
    intro d hd
    simp only [pathToCode, List.mem_append, List.mem_map] at hd
    rcases hd with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
    · cases p.1 <;> simp
    · cases p.2 <;> simp
  have hlast_val : l[m]'(by omega) = (true, false) := by
    have h := List.getElem?_eq_getElem (by omega : m < l.length)
    rw [hlast] at h; exact Option.some.inj h.symm
  have hget0 : (pathToCode l)[0]? = some 1 := by
    rw [List.getElem?_eq_getElem (by rw [length_pathToCode, hlen]; omega),
      getElem_pathToCode_lt (by omega)]
    have hidx : l.length - 1 - 0 = m := by omega
    simp [hidx, hlast_val]
  have hgetlast : (pathToCode l)[2 * (m + 1) - 1]? = some 0 := by
    rw [List.getElem?_eq_getElem (by rw [length_pathToCode, hlen]; omega),
      getElem_pathToCode_ge (by omega) (by omega)]
    have hidx : 2 * (m + 1) - 1 - l.length = m := by omega
    simp [hidx, hlast_val]
  have hsym : ∀ k, (hk : k + 1 < 2 * (m + 1)) →
      (pathToCode l)[k]'(by rw [length_pathToCode, hlen]; omega) ≠
        (pathToCode l)[k + 1]'(by rw [length_pathToCode, hlen]; omega) →
      (pathToCode l)[2 * (m + 1) - 1 - k - 1]'(by rw [length_pathToCode, hlen]; omega) =
        (pathToCode l)[k]'(by rw [length_pathToCode, hlen]; omega) := by
    intro k hk hne
    by_cases hlt : k < m
    · have hk1 : k < l.length := by omega
      have hk2 : k + 1 < l.length := by omega
      have hsym_ge : l.length ≤ 2 * (m + 1) - 1 - k - 1 := by omega
      have hsym_lt : 2 * (m + 1) - 1 - k - 1 < 2 * l.length := by omega
      rw [getElem_pathToCode_lt hk1, getElem_pathToCode_lt hk2] at hne
      rw [getElem_pathToCode_ge hsym_ge hsym_lt, getElem_pathToCode_lt hk1]
      set j := m - 1 - k
      have hj : j + 1 < l.length := by omega
      have hstep_j := (mem_nextPairs_iff _ _).mp (hstep j hj)
      have hi1 : l.length - 1 - k = j + 1 := by omega
      have hi2 : l.length - 1 - (k + 1) = j := by omega
      have hi3 : 2 * (m + 1) - 1 - k - 1 - l.length = j := by omega
      simp only [hi1, hi2] at hne
      simp only [hi1, hi3]
      have hneq : (l[j + 1]'hj).1 ≠ (l[j]'(by omega)).1 := fun h ↦ hne (congrArg Bool.toNat h)
      rcases hstep_j.1 with heq | heq
      · exact absurd heq hneq
      · exact congrArg Bool.toNat heq
    · by_cases heqm : k = m
      · subst heqm
        congr 1; omega
      · have hk_ge : l.length ≤ k := by omega
        have hk1_ge : l.length ≤ k + 1 := by omega
        have hk_lt : k < 2 * l.length := by omega
        have hk1_lt : k + 1 < 2 * l.length := by omega
        have hsym_lt : 2 * (m + 1) - 1 - k - 1 < l.length := by omega
        rw [getElem_pathToCode_ge hk_ge hk_lt, getElem_pathToCode_ge hk1_ge hk1_lt] at hne
        rw [getElem_pathToCode_lt hsym_lt, getElem_pathToCode_ge hk_ge hk_lt]
        set j := k - l.length
        have hj : j + 1 < l.length := by omega
        have hstep_j := (mem_nextPairs_iff _ _).mp (hstep j hj)
        have hi1 : k - l.length = j := by omega
        have hi2 : k + 1 - l.length = j + 1 := by omega
        have hi3 : l.length - 1 - (2 * (m + 1) - 1 - k - 1) = j + 1 := by omega
        simp only [hi1, hi2] at hne
        simp only [hi1, hi3]
        have hneq : (l[j + 1]'hj).2 ≠ (l[j]'(by omega)).2 :=
          fun h ↦ hne (congrArg Bool.toNat h.symm)
        rcases hstep_j.2 with heq | heq
        · exact absurd heq hneq
        · exact congrArg Bool.toNat heq.symm
  refine ⟨rfl, by omega, hbin, hget0, hgetlast, ?_, ?_⟩
  · intro i hi h1 h0
    have hi' : i + 1 < 2 * (m + 1) := by omega
    rw [List.getElem?_eq_getElem (by rw [length_pathToCode, hlen]; omega)] at h1 h0 ⊢
    have h1' := Option.some.inj h1
    have h0' := Option.some.inj h0
    rw [hsym i hi' (by omega), h0']
  · intro i hi h0 h1
    have hi' : i + 1 < 2 * (m + 1) := by omega
    rw [List.getElem?_eq_getElem (by rw [length_pathToCode, hlen]; omega)] at h0 h1 ⊢
    have h0' := Option.some.inj h0
    have h1' := Option.some.inj h1
    rw [hsym i hi' (by omega), h1']

private theorem pathToCode_inj {m : ℕ} {l₁ l₂ : List (Bool × Bool)}
    (hl₁ : l₁ ∈ validPaths m) (hl₂ : l₂ ∈ validPaths m)
    (heq : pathToCode l₁ = pathToCode l₂) : l₁ = l₂ := by
  have hlen₁ := length_of_mem_validPaths hl₁
  have hlen₂ := length_of_mem_validPaths hl₂
  refine List.ext_getElem (by omega) fun j hj₁ hj₂ ↦ ?_
  have h1 : (pathToCode l₁)[l₁.length - 1 - j]'(by rw [length_pathToCode]; omega) =
      (pathToCode l₂)[l₂.length - 1 - j]'(by rw [length_pathToCode]; omega) := by
    simp only [heq, hlen₁, hlen₂]
  rw [getElem_pathToCode_lt (by omega), getElem_pathToCode_lt (by omega)] at h1
  have hsub₁ : l₁.length - 1 - (l₁.length - 1 - j) = j := by omega
  have hsub₂ : l₂.length - 1 - (l₂.length - 1 - j) = j := by omega
  simp only [hsub₁, hsub₂] at h1
  have h2 : (pathToCode l₁)[l₁.length + j]'(by rw [length_pathToCode]; omega) =
      (pathToCode l₂)[l₂.length + j]'(by rw [length_pathToCode]; omega) := by
    simp only [heq, hlen₁, hlen₂]
  rw [getElem_pathToCode_ge (by omega) (by omega),
    getElem_pathToCode_ge (by omega) (by omega)] at h2
  simp only [Nat.add_sub_cancel_left] at h2
  have hf : (l₁[j]'hj₁).1 = (l₂[j]'hj₂).1 := by
    cases h1a : (l₁[j]'hj₁).1 <;> cases h2a : (l₂[j]'hj₂).1 <;> simp [h1a, h2a] at h1 ⊢
  have hs : (l₁[j]'hj₁).2 = (l₂[j]'hj₂).2 := by
    cases h1b : (l₁[j]'hj₁).2 <;> cases h2b : (l₂[j]'hj₂).2 <;> simp [h1b, h2b] at h2 ⊢
  exact Prod.ext hf hs

private def codeToPath (n : ℕ) (z : List ℕ) : List (Bool × Bool) :=
  List.ofFn fun i : Fin n ↦ (decide (z[n - 1 - i.val]? = some 1),
    decide (z[n + i.val]? = some 1))

private theorem pathToCode_surj {m : ℕ} {z : List ℕ}
    (hz : z ∈ websterCodeFinset (2 * (m + 1))) :
    ∃ l ∈ validPaths m, pathToCode l = z := by
  obtain ⟨hlen, hcode⟩ := mem_websterCodeFinset_iff.mp hz
  obtain ⟨_, hbin, h0, hlast, hsym1, hsym2⟩ := (isWebsterCode_def z).mp hcode.isWebsterCode
  let l := codeToPath (m + 1) z
  have hl_len : l.length = m + 1 := by simp [l, codeToPath]
  have hget_bin : ∀ k (hk : k < z.length), z[k] = 0 ∨ z[k] = 1 := fun k hk ↦
    hbin _ (List.getElem_mem hk)
  have hget_bool : ∀ k (hk : k < z.length), (decide (z[k]? = some 1)).toNat = z[k] := by
    intro k hk
    rw [List.getElem?_eq_getElem hk]
    rcases hget_bin k hk with h | h <;> simp [h]
  have hl_mem : l ∈ validPaths m := by
    rw [mem_validPaths_iff]
    refine ⟨hl_len, ?_, ?_⟩
    · have hm : m < l.length := by omega
      rw [List.getElem?_eq_getElem hm]
      simp only [l, codeToPath, List.getElem_ofFn]
      have hidx0 : m + 1 - 1 - m = 0 := by omega
      have hidx1 : m + 1 + m = 2 * (m + 1) - 1 := by omega
      rw [hidx0, hidx1, ← hlen, h0, hlast]
      decide
    · intro j hj
      rw [mem_nextPairs_iff]
      simp only [l, codeToPath, List.getElem_ofFn]
      set a := z[m - 1 - j]'(by omega)
      set a' := z[m - j]'(by omega)
      set b := z[m + 2 + j]'(by omega)
      set b' := z[m + 1 + j]'(by omega)
      have ha : a = 0 ∨ a = 1 := hget_bin _ (by omega)
      have ha' : a' = 0 ∨ a' = 1 := hget_bin _ (by omega)
      have hb : b = 0 ∨ b = 1 := hget_bin _ (by omega)
      have hb' : b' = 0 ∨ b' = 1 := hget_bin _ (by omega)
      have hL : a ≠ a' → b' = a := by
        intro hne
        have hi : (m - 1 - j) + 1 < z.length := by omega
        have hidx1 : (m - 1 - j) + 1 = m - j := by omega
        have hidx2 : z.length - 1 - (m - 1 - j) - 1 = m + 1 + j := by omega
        rcases ha with ha0 | ha1 <;> rcases ha' with ha'0 | ha'1
        · omega
        · have h := hsym1 (m - 1 - j) hi
            (by rw [hidx1, List.getElem?_eq_getElem (by omega)]; exact congrArg some ha'1)
            (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some ha0)
          rw [hidx2, List.getElem?_eq_getElem (by omega)] at h
          exact (Option.some.inj h).trans ha0.symm
        · have h := hsym2 (m - 1 - j) hi
            (by rw [hidx1, List.getElem?_eq_getElem (by omega)]; exact congrArg some ha'0)
            (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some ha1)
          rw [hidx2, List.getElem?_eq_getElem (by omega)] at h
          exact (Option.some.inj h).trans ha1.symm
        · omega
      have hR : b ≠ b' → b' = a := by
        intro hne
        have hi : (m + 1 + j) + 1 < z.length := by omega
        have hidx1 : (m + 1 + j) + 1 = m + 2 + j := by omega
        have hidx2 : z.length - 1 - (m + 1 + j) - 1 = m - 1 - j := by omega
        rcases hb' with hb'0 | hb'1 <;> rcases hb with hb0 | hb1
        · omega
        · have h := hsym1 (m + 1 + j) hi
            (by rw [hidx1, List.getElem?_eq_getElem (by omega)]; exact congrArg some hb1)
            (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hb'0)
          rw [hidx2, List.getElem?_eq_getElem (by omega)] at h
          exact hb'0.trans (Option.some.inj h).symm
        · have h := hsym2 (m + 1 + j) hi
            (by rw [hidx1, List.getElem?_eq_getElem (by omega)]; exact congrArg some hb0)
            (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hb'1)
          rw [hidx2, List.getElem?_eq_getElem (by omega)] at h
          exact hb'1.trans (Option.some.inj h).symm
        · omega
      have ha_eq : z[m + 1 - 1 - (j + 1)]? = some a := by
        rw [show m + 1 - 1 - (j + 1) = m - 1 - j by omega, List.getElem?_eq_getElem (by omega)]
      have ha'_eq : z[m + 1 - 1 - j]? = some a' := by
        rw [show m + 1 - 1 - j = m - j by omega, List.getElem?_eq_getElem (by omega)]
      have hb_eq : z[m + 1 + (j + 1)]? = some b := by
        rw [show m + 1 + (j + 1) = m + 2 + j by omega, List.getElem?_eq_getElem (by omega)]
      have hb'_eq : z[m + 1 + j]? = some b' := by
        rw [List.getElem?_eq_getElem (by omega)]
      rw [ha_eq, ha'_eq, hb_eq, hb'_eq]
      rcases ha with ha0 | ha1 <;> rcases ha' with ha'0 | ha'1 <;>
        rcases hb with hb0 | hb1 <;> rcases hb' with hb'0 | hb'1 <;>
        simp_all
  refine ⟨l, hl_mem, ?_⟩
  have hget_l : ∀ i (hi : i < l.length),
      l[i] = (decide (z[m + 1 - 1 - i]? = some 1), decide (z[m + 1 + i]? = some 1)) := by
    intro i hi
    cases i with
    | zero => simp [l, codeToPath]
    | succ j => simp only [l, codeToPath, List.getElem_ofFn, Nat.add_sub_cancel]
  refine List.ext_getElem (by rw [length_pathToCode, hl_len, hlen]) fun k hk1 hk2 ↦ ?_
  by_cases hlt : k < m + 1
  · rw [getElem_pathToCode_lt (by omega), hget_l]
    have hidx : m + 1 - 1 - (l.length - 1 - k) = k := by omega
    rw [hidx]
    exact hget_bool k hk2
  · rw [getElem_pathToCode_ge (by omega) (by omega), hget_l]
    have hidx : m + 1 + (k - l.length) = k := by omega
    rw [hidx]
    exact hget_bool k hk2

/-- The number of borrow code lists of even length `2 * n` (`n ≥ 1`) equals the Fibonacci number
`Nat.fib (2 * n)`. -/
theorem card_websterCodeFinset_even {n : ℕ} (hn : 1 ≤ n) :
    (websterCodeFinset (2 * n)).card = Nat.fib (2 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← card_validPaths m]
  exact (Finset.card_bij (fun l _ ↦ pathToCode l) (fun _ hl ↦ pathToCode_mem_websterCodeFinset hl)
    (fun _ hl₁ _ hl₂ h ↦ pathToCode_inj hl₁ hl₂ h)
    (fun _ hz ↦ let ⟨l, hl, heq⟩ := pathToCode_surj hz; ⟨l, hl, heq⟩)).symm

/-! ### Part 3: Center-duplication bijection for odd-length borrow codes -/

private def dupCenter (n : ℕ) (z : List ℕ) : List ℕ :=
  z.take n ++ [z.getD (n - 1) 0] ++ z.drop n

private def delCenter (n : ℕ) (w : List ℕ) : List ℕ :=
  w.take n ++ w.drop (n + 1)

private theorem length_dupCenter {n : ℕ} {z : List ℕ} (hz : z.length = 2 * n) :
    (dupCenter n z).length = 2 * n + 1 := by
  simp only [dupCenter, List.length_append, List.length_take, List.length_cons, List.length_nil,
    List.length_drop, hz]; omega

private theorem length_delCenter {n : ℕ} {w : List ℕ} (hw : w.length = 2 * n + 1) :
    (delCenter n w).length = 2 * n := by
  simp only [delCenter, List.length_append, List.length_take, List.length_drop, hw]; omega

private theorem getElem_dupCenter_lt {n : ℕ} {z : List ℕ} (hz : z.length = 2 * n) {k : ℕ}
    (hk : k < n) :
    (dupCenter n z)[k]'(by rw [length_dupCenter hz]; omega) = z[k]'(by omega) := by
  have h1 : k < (z.take n ++ [z.getD (n - 1) 0]).length := by simp [hz]; omega
  have h2 : k < (z.take n).length := by simp [hz]; omega
  simp only [dupCenter, List.getElem_append_left h1, List.getElem_append_left h2,
    List.getElem_take]

private theorem getElem_dupCenter_eq {n : ℕ} (hn : 1 ≤ n) {z : List ℕ} (hz : z.length = 2 * n) :
    (dupCenter n z)[n]'(by rw [length_dupCenter hz]; omega) = z[n - 1]'(by omega) := by
  have h1 : n < (z.take n ++ [z.getD (n - 1) 0]).length := by simp [hz]; omega
  have h2 : (z.take n).length ≤ n := by simp [hz]
  simp only [dupCenter, List.getElem_append_left h1, List.getElem_append_right h2]
  simp [hz, min_eq_left (by omega : n ≤ 2 * n), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : n - 1 < z.length)]

private theorem getElem_dupCenter_gt {n : ℕ} {z : List ℕ} (hz : z.length = 2 * n) {k : ℕ}
    (hk1 : n + 1 ≤ k) (hk2 : k < 2 * n + 1) :
    (dupCenter n z)[k]'(by rw [length_dupCenter hz]; omega) = z[k - 1]'(by omega) := by
  have h1 : (z.take n ++ [z.getD (n - 1) 0]).length ≤ k := by simp [hz]; omega
  simp only [dupCenter, List.getElem_append_right h1, List.length_append, List.length_take,
    List.length_singleton, hz, min_eq_left (by omega : n ≤ 2 * n), List.getElem_drop]
  congr 1; omega

private theorem getElem_delCenter_lt {n : ℕ} {w : List ℕ} (hw : w.length = 2 * n + 1) {k : ℕ}
    (hk : k < n) :
    (delCenter n w)[k]'(by rw [length_delCenter hw]; omega) = w[k]'(by omega) := by
  have h1 : k < (w.take n).length := by simp [hw]; omega
  simp only [delCenter, List.getElem_append_left h1, List.getElem_take]

private theorem getElem_delCenter_ge {n : ℕ} {w : List ℕ} (hw : w.length = 2 * n + 1) {k : ℕ}
    (hk1 : n ≤ k) (hk2 : k < 2 * n) :
    (delCenter n w)[k]'(by rw [length_delCenter hw]; omega) = w[k + 1]'(by omega) := by
  have h1 : (w.take n).length ≤ k := by simp [hw]; omega
  simp only [delCenter, List.getElem_append_right h1, List.length_take, hw,
    min_eq_left (by omega : n ≤ 2 * n + 1), List.getElem_drop]
  congr 1; omega

private theorem delCenter_dupCenter {n : ℕ} {z : List ℕ} (hz : z.length = 2 * n) :
    delCenter n (dupCenter n z) = z := by
  refine List.ext_getElem (by rw [length_delCenter (length_dupCenter hz), hz]) fun k hk1 hk2 ↦ ?_
  by_cases hlt : k < n
  · rw [getElem_delCenter_lt (length_dupCenter hz) hlt, getElem_dupCenter_lt hz hlt]
  · rw [getElem_delCenter_ge (length_dupCenter hz) (by omega) (by omega),
      getElem_dupCenter_gt hz (by omega) (by omega)]
    congr 1

private theorem dupCenter_delCenter {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hw : w ∈ websterCodeFinset (2 * n + 1)) : dupCenter n (delCenter n w) = w := by
  obtain ⟨hlen, hcode⟩ := mem_websterCodeFinset_iff.mp hw
  have hcent := hcode.center_eq hlen hn
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hcent
  have hcent_val : w[n]'(by omega) = w[n - 1]'(by omega) := Option.some.inj hcent
  refine List.ext_getElem (by rw [length_dupCenter (length_delCenter hlen), hlen])
    fun k hk1 hk2 ↦ ?_
  by_cases hlt : k < n
  · rw [getElem_dupCenter_lt (length_delCenter hlen) hlt, getElem_delCenter_lt hlen hlt]
  · by_cases heq : k = n
    · subst heq
      rw [getElem_dupCenter_eq hn (length_delCenter hlen),
        getElem_delCenter_lt hlen (by omega), hcent_val]
    · rw [getElem_dupCenter_gt (length_delCenter hlen) (by omega) (by omega),
        getElem_delCenter_ge hlen (by omega) (by omega)]
      congr 1; omega

private theorem dupCenter_mem_websterCodeFinset {n : ℕ} (hn : 1 ≤ n) {z : List ℕ}
    (hz : z ∈ websterCodeFinset (2 * n)) : dupCenter n z ∈ websterCodeFinset (2 * n + 1) := by
  obtain ⟨hlen, hcode⟩ := mem_websterCodeFinset_iff.mp hz
  obtain ⟨_, hbin, h0, hlast, hsym1, hsym2⟩ := (isWebsterCode_def z).mp hcode.isWebsterCode
  have hlen_w : (dupCenter n z).length = 2 * n + 1 := length_dupCenter hlen
  have hz_sym : ∀ k, (hk : k + 1 < 2 * n) →
      z[k]'(by omega) ≠ z[k + 1]'(by omega) →
      z[2 * n - 1 - k - 1]'(by omega) = z[k]'(by omega) := by
    intro k hk hne
    have hbk := hbin _ (List.getElem_mem (by omega : k < z.length))
    have hbk1 := hbin _ (List.getElem_mem (by omega : k + 1 < z.length))
    rcases hbk with hk0 | hk1 <;> rcases hbk1 with hk10 | hk11
    · omega
    · have h := hsym1 k (by omega)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk11)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk0)
      rw [hlen, List.getElem?_eq_getElem (by omega)] at h
      exact (Option.some.inj h).trans hk0.symm
    · have h := hsym2 k (by omega)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk10)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk1)
      rw [hlen, List.getElem?_eq_getElem (by omega)] at h
      exact (Option.some.inj h).trans hk1.symm
    · omega
  have hw_sym : ∀ k, (hk : k + 1 < 2 * n + 1) →
      (dupCenter n z)[k]'(by omega) ≠ (dupCenter n z)[k + 1]'(by omega) →
      (dupCenter n z)[2 * n - k - 1]'(by omega) = (dupCenter n z)[k]'(by omega) := by
    intro k hk hne
    by_cases h1 : k < n - 1
    · rw [getElem_dupCenter_lt hlen (by omega), getElem_dupCenter_lt hlen (by omega)] at hne
      rw [getElem_dupCenter_gt hlen (by omega) (by omega), getElem_dupCenter_lt hlen (by omega)]
      simpa [show 2 * n - k - 1 - 1 = 2 * n - 1 - k - 1 by omega] using hz_sym k (by omega) hne
    · by_cases h2 : k = n - 1
      · subst h2
        rw [getElem_dupCenter_lt hlen (by omega)] at hne
        have hk1 : n - 1 + 1 = n := by omega
        simp only [hk1, getElem_dupCenter_eq hn hlen] at hne
        exact absurd rfl hne
      · by_cases h3 : k = n
        · subst h3
          rw [getElem_dupCenter_lt hlen (by omega), getElem_dupCenter_eq hn hlen]
          congr 1; omega
        · rw [getElem_dupCenter_gt hlen (by omega) (by omega),
            getElem_dupCenter_gt hlen (by omega) (by omega)] at hne
          rw [getElem_dupCenter_lt hlen (by omega),
            getElem_dupCenter_gt hlen (by omega) (by omega)]
          have hne' : z[k - 1]'(by omega) ≠ z[(k - 1) + 1]'(by omega) := by
            simpa [show (k - 1) + 1 = k + 1 - 1 by omega] using hne
          simpa [show 2 * n - 1 - (k - 1) - 1 = 2 * n - k - 1 by omega] using
            hz_sym (k - 1) (by omega) hne'
  rw [mem_websterCodeFinset_iff, isCodeList_iff_isWebsterCode, isWebsterCode_def, hlen_w]
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    by_cases h1 : k < n
    · rw [getElem_dupCenter_lt hlen h1]; exact hbin _ (List.getElem_mem (by omega))
    · by_cases h2 : k = n
      · subst h2; rw [getElem_dupCenter_eq hn hlen]; exact hbin _ (List.getElem_mem (by omega))
      · rw [getElem_dupCenter_gt hlen (by omega) (by omega)]
        exact hbin _ (List.getElem_mem (by omega))
  · rw [List.getElem?_eq_getElem (by omega), getElem_dupCenter_lt hlen (by omega),
      ← List.getElem?_eq_getElem (by omega), h0]
  · rw [show 2 * n + 1 - 1 = 2 * n by omega, List.getElem?_eq_getElem (by omega),
      getElem_dupCenter_gt hlen (by omega) (by omega),
      ← List.getElem?_eq_getElem (by omega), ← hlen, hlast]
  · intro i hi h1 h0'
    rw [List.getElem?_eq_getElem (by omega)] at h1 h0' ⊢
    have h1' := Option.some.inj h1
    have h0'' := Option.some.inj h0'
    have hget : (dupCenter n z)[2 * n + 1 - 1 - i - 1]'(by omega) =
        (dupCenter n z)[2 * n - i - 1]'(by omega) := by congr 1
    exact congrArg some (hget.trans ((hw_sym i hi (by omega)).trans h0''))
  · intro i hi h0' h1
    rw [List.getElem?_eq_getElem (by omega)] at h0' h1 ⊢
    have h0'' := Option.some.inj h0'
    have h1' := Option.some.inj h1
    have hget : (dupCenter n z)[2 * n + 1 - 1 - i - 1]'(by omega) =
        (dupCenter n z)[2 * n - i - 1]'(by omega) := by congr 1
    exact congrArg some (hget.trans ((hw_sym i hi (by omega)).trans h1'))

private theorem delCenter_mem_websterCodeFinset {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hw : w ∈ websterCodeFinset (2 * n + 1)) : delCenter n w ∈ websterCodeFinset (2 * n) := by
  obtain ⟨hlen, hcode⟩ := mem_websterCodeFinset_iff.mp hw
  obtain ⟨_, hbin, h0, hlast, hsym1, hsym2⟩ := (isWebsterCode_def w).mp hcode.isWebsterCode
  have hlen_z : (delCenter n w).length = 2 * n := length_delCenter hlen
  have hw_sym : ∀ k, (hk : k + 1 < 2 * n + 1) →
      w[k]'(by omega) ≠ w[k + 1]'(by omega) →
      w[2 * n - k - 1]'(by omega) = w[k]'(by omega) := by
    intro k hk hne
    have hbk := hbin _ (List.getElem_mem (by omega : k < w.length))
    have hbk1 := hbin _ (List.getElem_mem (by omega : k + 1 < w.length))
    rcases hbk with hk0 | hk1 <;> rcases hbk1 with hk10 | hk11
    · omega
    · have h := hsym1 k (by omega)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk11)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk0)
      rw [hlen, show 2 * n + 1 - 1 - k - 1 = 2 * n - k - 1 by omega,
        List.getElem?_eq_getElem (by omega)] at h
      exact (Option.some.inj h).trans hk0.symm
    · have h := hsym2 k (by omega)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk10)
        (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk1)
      rw [hlen, show 2 * n + 1 - 1 - k - 1 = 2 * n - k - 1 by omega,
        List.getElem?_eq_getElem (by omega)] at h
      exact (Option.some.inj h).trans hk1.symm
    · omega
  have hz_sym : ∀ k, (hk : k + 1 < 2 * n) →
      (delCenter n w)[k]'(by omega) ≠ (delCenter n w)[k + 1]'(by omega) →
      (delCenter n w)[2 * n - 1 - k - 1]'(by omega) = (delCenter n w)[k]'(by omega) := by
    intro k hk hne
    by_cases h1 : k < n - 1
    · rw [getElem_delCenter_lt hlen (by omega), getElem_delCenter_lt hlen (by omega)] at hne
      rw [getElem_delCenter_ge hlen (by omega) (by omega), getElem_delCenter_lt hlen (by omega)]
      simpa [show 2 * n - 1 - k - 1 + 1 = 2 * n - k - 1 by omega] using hw_sym k (by omega) hne
    · by_cases h2 : k = n - 1
      · subst h2; congr 1; omega
      · rw [getElem_delCenter_ge hlen (by omega) (by omega),
          getElem_delCenter_ge hlen (by omega) (by omega)] at hne
        rw [getElem_delCenter_lt hlen (by omega),
          getElem_delCenter_ge hlen (by omega) (by omega)]
        simpa [show 2 * n - (k + 1) - 1 = 2 * n - 1 - k - 1 by omega] using
          hw_sym (k + 1) (by omega) hne
  rw [mem_websterCodeFinset_iff, isCodeList_iff_isWebsterCode, isWebsterCode_def, hlen_z]
  refine ⟨rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    by_cases h1 : k < n
    · rw [getElem_delCenter_lt hlen h1]; exact hbin _ (List.getElem_mem (by omega))
    · rw [getElem_delCenter_ge hlen (by omega) (by omega)]
      exact hbin _ (List.getElem_mem (by omega))
  · rw [List.getElem?_eq_getElem (by omega), getElem_delCenter_lt hlen (by omega),
      ← List.getElem?_eq_getElem (by omega), h0]
  · rw [List.getElem?_eq_getElem (by omega),
      getElem_delCenter_ge hlen (by omega) (by omega)]
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    rw [← hlast]
    congr 2; omega
  · intro i hi h1 h0'
    rw [List.getElem?_eq_getElem (by omega)] at h1 h0' ⊢
    have h1' := Option.some.inj h1
    have h0'' := Option.some.inj h0'
    rw [hz_sym i hi (by omega), h0'']
  · intro i hi h0' h1
    rw [List.getElem?_eq_getElem (by omega)] at h0' h1 ⊢
    have h0'' := Option.some.inj h0'
    have h1' := Option.some.inj h1
    rw [hz_sym i hi (by omega), h1']

/-- The number of borrow code lists of odd length `2 * n + 1` (`n ≥ 1`) equals the Fibonacci number
`Nat.fib (2 * n)`. -/
theorem card_websterCodeFinset_odd {n : ℕ} (hn : 1 ≤ n) :
    (websterCodeFinset (2 * n + 1)).card = Nat.fib (2 * n) := by
  rw [← card_websterCodeFinset_even hn]
  refine (Finset.card_bij (fun z _ ↦ dupCenter n z)
    (fun _ hz ↦ dupCenter_mem_websterCodeFinset hn hz) ?_ ?_).symm
  · intro z₁ hz₁ z₂ hz₂ heq
    have hlen₁ := (mem_websterCodeFinset_iff.mp hz₁).1
    have hlen₂ := (mem_websterCodeFinset_iff.mp hz₂).1
    have := congrArg (delCenter n) heq
    rwa [delCenter_dupCenter hlen₁, delCenter_dupCenter hlen₂] at this
  · intro w hw
    exact ⟨delCenter n w, delCenter_mem_websterCodeFinset hn hw, dupCenter_delCenter hn hw⟩

/-! ### Part 4: Uniqueness of code-padding representation and full Ball magic count -/

private theorem dropLast_hasDigits_of_isCodeList {c : List ℕ} (hc : IsCodeList c) :
    HasDigits (c.length - 1) (fromDigitsMSB c.dropLast) := by
  obtain ⟨hlen, hbin, h0, _, _, _⟩ := (isWebsterCode_def c).mp hc.isWebsterCode
  have hdl_len : c.dropLast.length = c.length - 1 := List.length_dropLast
  have hdl_ne : c.dropLast ≠ [] := by intro h; rw [h] at hdl_len; simp at hdl_len; omega
  cases hdl : c.dropLast with
  | nil => exact absurd hdl hdl_ne
  | cons d t =>
    have hlen_t : t.length + 1 = c.length - 1 := by rw [← List.length_cons, ← hdl, hdl_len]
    have hd_eq : d = 1 := by
      have hget : c.dropLast[0]? = c[0]? := by
        rw [List.getElem?_eq_getElem (by rw [hdl_len]; omega),
          List.getElem?_eq_getElem (by omega), List.getElem_dropLast]
      rw [hdl, h0] at hget
      exact Option.some.inj (by simpa using hget)
    have ht_lt : ∀ x ∈ t, x < 10 := by
      intro x hx
      have hmem : x ∈ c.dropLast := by rw [hdl]; exact List.mem_cons_of_mem d hx
      rcases hbin x (List.dropLast_subset c hmem) with rfl | rfl <;> decide
    subst hd_eq
    rw [← hlen_t]
    exact hasDigits_fromDigitsMSB_cons (by decide) (by decide) ht_lt

private theorem codeList_eq_dropLast_append_zero {c : List ℕ} (hc : IsCodeList c) :
    c = c.dropLast ++ [0] := by
  obtain ⟨hlen, _, _, hlast, _, _⟩ := (isWebsterCode_def c).mp hc.isWebsterCode
  have hne : c ≠ [] := by intro h; subst h; simp at hlen
  have hlast_val : c.getLast hne = 0 := by
    rw [List.getLast_eq_getElem]
    have h := List.getElem?_eq_getElem (by omega : c.length - 1 < c.length)
    rw [hlast] at h
    exact Option.some.inj h.symm
  rw [← hlast_val, List.dropLast_append_getLast hne]

private theorem codeList_pad_inj {L j₁ j₂ : ℕ} {c₁ c₂ : List ℕ}
    (hc₁ : IsCodeList c₁) (hc₂ : IsCodeList c₂)
    (hL₁ : c₁.length + 2 * j₁ = L) (hL₂ : c₂.length + 2 * j₂ = L)
    (heq : 99 * (10 ^ j₁ * fromDigitsMSB c₁.dropLast) =
      99 * (10 ^ j₂ * fromDigitsMSB c₂.dropLast)) : j₁ = j₂ ∧ c₁ = c₂ := by
  have hmul : 10 ^ j₁ * fromDigitsMSB c₁.dropLast = 10 ^ j₂ * fromDigitsMSB c₂.dropLast :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 99) heq
  have hdig₁ := dropLast_hasDigits_of_isCodeList hc₁
  have hdig₂ := dropLast_hasDigits_of_isCodeList hc₂
  have hlen₁ := ((isWebsterCode_def c₁).mp hc₁.isWebsterCode).1
  have hlen₂ := ((isWebsterCode_def c₂).mp hc₂.isWebsterCode).1
  have hlo₁ : 10 ^ (L - j₁ - 2) ≤ 10 ^ j₁ * fromDigitsMSB c₁.dropLast := by
    rw [show L - j₁ - 2 = j₁ + (c₁.length - 1 - 1) by omega, pow_add]
    exact Nat.mul_le_mul_left _ hdig₁.pow_le
  have hhi₁ : 10 ^ j₁ * fromDigitsMSB c₁.dropLast < 10 ^ (L - j₁ - 1) := by
    rw [show L - j₁ - 1 = j₁ + (c₁.length - 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hdig₁.lt_pow (pow_pos (by decide : 0 < 10) j₁)
  have hlo₂ : 10 ^ (L - j₂ - 2) ≤ 10 ^ j₂ * fromDigitsMSB c₂.dropLast := by
    rw [show L - j₂ - 2 = j₂ + (c₂.length - 1 - 1) by omega, pow_add]
    exact Nat.mul_le_mul_left _ hdig₂.pow_le
  have hhi₂ : 10 ^ j₂ * fromDigitsMSB c₂.dropLast < 10 ^ (L - j₂ - 1) := by
    rw [show L - j₂ - 1 = j₂ + (c₂.length - 1) by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_left hdig₂.lt_pow (pow_pos (by decide : 0 < 10) j₂)
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 10 ^ (L - j₂ - 1) ≤ 10 ^ (L - j₁ - 2) :=
        Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
      omega
    · have hpow : 10 ^ (L - j₁ - 1) ≤ 10 ^ (L - j₂ - 2) :=
        Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
      omega
  subst hj
  have hfrom : fromDigitsMSB c₁.dropLast = fromDigitsMSB c₂.dropLast :=
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 10) j₁) hmul
  have hclen : c₁.length = c₂.length := by omega
  have hbin₁ := ((isWebsterCode_def c₁).mp hc₁.isWebsterCode).2.1
  have hbin₂ := ((isWebsterCode_def c₂).mp hc₂.isWebsterCode).2.1
  have hlt₁ : ∀ d ∈ c₁.dropLast, d < 10 := fun d hd ↦ by
    rcases hbin₁ d (List.dropLast_subset c₁ hd) with rfl | rfl <;> decide
  have hlt₂ : ∀ d ∈ c₂.dropLast, d < 10 := fun d hd ↦ by
    rcases hbin₂ d (List.dropLast_subset c₂ hd) with rfl | rfl <;> decide
  have hdl_eq : c₁.dropLast = c₂.dropLast := by
    refine List.ext_getElem (by simp [hclen]) fun i hi₁ hi₂ ↦ ?_
    have hdl_len₁ : c₁.dropLast.length = c₁.length - 1 := List.length_dropLast
    have hdl_len₂ : c₂.dropLast.length = c₂.length - 1 := List.length_dropLast
    have hd := congrArg (fun x ↦ digit x (c₁.dropLast.length - 1 - i)) hfrom
    rw [digit_fromDigitsMSB hlt₁ (by omega),
      digit_fromDigitsMSB hlt₂ (by omega)] at hd
    have hsub₁ : c₁.dropLast.length - 1 - (c₁.dropLast.length - 1 - i) = i := by omega
    have hsub₂ : c₂.dropLast.length - 1 - (c₁.dropLast.length - 1 - i) = i := by omega
    simpa only [hsub₁, hsub₂] using hd
  refine ⟨rfl, ?_⟩
  rw [codeList_eq_dropLast_append_zero hc₁, codeList_eq_dropLast_append_zero hc₂, hdl_eq]

private theorem card_strictBallMagicSet_eq_card_websterCodeFinset (L : ℕ) :
    (strictBallMagicSet L).card = (websterCodeFinset L).card := by
  rw [strictBallMagicSet_def]
  refine Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ heq ↦ ?_
  obtain ⟨hlen₁, hcode₁⟩ := mem_websterCodeFinset_iff.mp hc₁
  obtain ⟨hlen₂, hcode₂⟩ := mem_websterCodeFinset_iff.mp hc₂
  have heq' : 99 * (10 ^ 0 * fromDigitsMSB c₁.dropLast) =
      99 * (10 ^ 0 * fromDigitsMSB c₂.dropLast) := by simpa using heq
  exact (codeList_pad_inj hcode₁ hcode₂ (by omega) (by omega) heq').2

/-- The number of strict Ball magic numbers of even length `2 * n` (`n ≥ 1`) equals
`Nat.fib (2 * n)`. -/
theorem card_strictBallMagicSet_even {n : ℕ} (hn : 1 ≤ n) :
    (strictBallMagicSet (2 * n)).card = Nat.fib (2 * n) := by
  rw [card_strictBallMagicSet_eq_card_websterCodeFinset, card_websterCodeFinset_even hn]

/-- The number of strict Ball magic numbers of odd length `2 * n + 1` (`n ≥ 1`) equals
`Nat.fib (2 * n)`. -/
theorem card_strictBallMagicSet_odd {n : ℕ} (hn : 1 ≤ n) :
    (strictBallMagicSet (2 * n + 1)).card = Nat.fib (2 * n) := by
  rw [card_strictBallMagicSet_eq_card_websterCodeFinset, card_websterCodeFinset_odd hn]

/-- The number of Ball magic numbers generated by `(2 * n + 1)`-digit numbers (`n ≥ 1`) equals
`∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k)`. -/
theorem ballMagicCount_odd {n : ℕ} (hn : 1 ≤ n) :
    ballMagicCount (2 * n + 1) = ∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k) := by
  rw [ballMagicCount_def]
  have hset : ballMagicSet (2 * n + 1) =
      (Finset.Icc 1 n).biUnion fun k ↦
        (strictBallMagicSet (2 * k + 1)).image (fun B ↦ 10 ^ (n - k) * B) := by
    ext B
    simp only [mem_ballMagicSet_iff (by omega : 2 ≤ 2 * n + 1),
      isBallMagicOfLen_iff_exists_codeList, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, mem_strictBallMagicSet_iff]
    constructor
    · rintro ⟨j, c, hc, hlen, rfl⟩
      have hclen := ((isWebsterCode_def c).mp hc.isWebsterCode).1
      have hodd : c.length % 2 = 1 := by omega
      set k := c.length / 2
      have hk_ge : 1 ≤ k := by omega
      have hk_le : k ≤ n := by omega
      have hck : c.length = 2 * k + 1 := by omega
      have hj : j = n - k := by omega
      refine ⟨k, ⟨hk_ge, hk_le⟩, 99 * fromDigitsMSB c.dropLast, ⟨c, hck, hc, rfl⟩, ?_⟩
      rw [hj]; ring
    · rintro ⟨k, ⟨_, hk_le⟩, _, ⟨c, hck, hc, rfl⟩, rfl⟩
      exact ⟨n - k, c, hc, by omega, by ring⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
      (fun k ↦ (strictBallMagicSet (2 * k + 1)).image (fun B ↦ 10 ^ (n - k) * B)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    rw [Finset.mem_image] at hB₁ hB₂
    rcases hB₁ with ⟨_, hmem₁, rfl⟩
    rcases hB₂ with ⟨_, hmem₂, heq⟩
    rcases mem_strictBallMagicSet_iff.mp hmem₁ with ⟨c₁, hlen₁, hc₁, rfl⟩
    rcases mem_strictBallMagicSet_iff.mp hmem₂ with ⟨c₂, hlen₂, hc₂, rfl⟩
    have heq' : 99 * (10 ^ (n - k₁) * fromDigitsMSB c₁.dropLast) =
        99 * (10 ^ (n - k₂) * fromDigitsMSB c₂.dropLast) := by
      have : 10 ^ (n - k₁) * (99 * fromDigitsMSB c₁.dropLast) =
          10 ^ (n - k₂) * (99 * fromDigitsMSB c₂.dropLast) := heq.symm
      linarith
    have hj := (codeList_pad_inj hc₁ hc₂ (L := 2 * n + 1) (by omega) (by omega) heq').1
    omega
  rw [hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 10) (n - k)) h),
    card_strictBallMagicSet_odd hk1]

/-- The number of Ball magic numbers generated by `(2 * n)`-digit numbers (`n ≥ 1`) equals
`∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k)`. -/
theorem ballMagicCount_even {n : ℕ} (hn : 1 ≤ n) :
    ballMagicCount (2 * n) = ∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k) := by
  rw [ballMagicCount_def]
  have hset : ballMagicSet (2 * n) =
      (Finset.Icc 1 n).biUnion fun k ↦
        (strictBallMagicSet (2 * k)).image (fun B ↦ 10 ^ (n - k) * B) := by
    ext B
    simp only [mem_ballMagicSet_iff (by omega : 2 ≤ 2 * n),
      isBallMagicOfLen_iff_exists_codeList, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, mem_strictBallMagicSet_iff]
    constructor
    · rintro ⟨j, c, hc, hlen, rfl⟩
      have hclen := ((isWebsterCode_def c).mp hc.isWebsterCode).1
      set k := c.length / 2
      have hk_ge : 1 ≤ k := by omega
      have hk_le : k ≤ n := by omega
      have hck : c.length = 2 * k := by omega
      have hj : j = n - k := by omega
      refine ⟨k, ⟨hk_ge, hk_le⟩, 99 * fromDigitsMSB c.dropLast, ⟨c, hck, hc, rfl⟩, ?_⟩
      rw [hj]; ring
    · rintro ⟨k, ⟨_, hk_le⟩, _, ⟨c, hck, hc, rfl⟩, rfl⟩
      exact ⟨n - k, c, hc, by omega, by ring⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ)
      (fun k ↦ (strictBallMagicSet (2 * k)).image (fun B ↦ 10 ^ (n - k) * B)) := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    rw [Finset.mem_image] at hB₁ hB₂
    rcases hB₁ with ⟨_, hmem₁, rfl⟩
    rcases hB₂ with ⟨_, hmem₂, heq⟩
    rcases mem_strictBallMagicSet_iff.mp hmem₁ with ⟨c₁, hlen₁, hc₁, rfl⟩
    rcases mem_strictBallMagicSet_iff.mp hmem₂ with ⟨c₂, hlen₂, hc₂, rfl⟩
    have heq' : 99 * (10 ^ (n - k₁) * fromDigitsMSB c₁.dropLast) =
        99 * (10 ^ (n - k₂) * fromDigitsMSB c₂.dropLast) := by
      have : 10 ^ (n - k₁) * (99 * fromDigitsMSB c₁.dropLast) =
          10 ^ (n - k₂) * (99 * fromDigitsMSB c₂.dropLast) := heq.symm
      linarith
    have hj := (codeList_pad_inj hc₁ hc₂ (L := 2 * n) (by omega) (by omega) heq').1
    omega
  rw [hset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Finset.card_image_of_injective _ (fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 10) (n - k)) h),
    card_strictBallMagicSet_even hk1]

private theorem one_le_fib_of_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Nat.fib m := by
  have h1 : 1 ≤ Nat.fib 1 := by decide
  exact le_trans h1 (Nat.fib_mono hm)

/-- Closed form for the sum of even-indexed Fibonacci numbers:
`∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k) = Nat.fib (2 * n + 1) - 1`. -/
theorem sum_fib_even_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Nat.fib (2 * k) = Nat.fib (2 * n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ih]
    have hpos : 1 ≤ Nat.fib (2 * n + 1) := one_le_fib_of_pos (by omega)
    have hfib : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * (n + 1)) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two,
        show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    omega

/-- For every `n > 1`, there are strictly more than `2` Ball magic numbers of length `2 * n + 1`. -/
theorem two_lt_ballMagicCount_odd {n : ℕ} (hn : 1 < n) :
    2 < ballMagicCount (2 * n + 1) := by
  rw [ballMagicCount_odd (by omega), sum_fib_even_eq]
  have hmono : Nat.fib 5 ≤ Nat.fib (2 * n + 1) := Nat.fib_mono (by omega)
  have h5 : Nat.fib 5 = 5 := by decide
  omega

/-! ### Part 5: Explicit verification of the table for lengths `2` through `7` -/

/-- The strict Ball magic counts for lengths `2, 3, 4, 5, 6, 7` equal `1, 1, 3, 3, 8, 8`. -/
theorem card_strictBallMagicSet_two_to_seven :
    (strictBallMagicSet 2).card = 1 ∧ (strictBallMagicSet 3).card = 1 ∧
    (strictBallMagicSet 4).card = 3 ∧ (strictBallMagicSet 5).card = 3 ∧
    (strictBallMagicSet 6).card = 8 ∧ (strictBallMagicSet 7).card = 8 := by
  have hfib2 : Nat.fib 2 = 1 := by decide
  have hfib4 : Nat.fib 4 = 3 := by decide
  have hfib6 : Nat.fib 6 = 8 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hfib2] using card_strictBallMagicSet_even (n := 1) le_rfl
  · simpa [hfib2] using card_strictBallMagicSet_odd (n := 1) le_rfl
  · simpa [hfib4] using card_strictBallMagicSet_even (n := 2) (by decide)
  · simpa [hfib4] using card_strictBallMagicSet_odd (n := 2) (by decide)
  · simpa [hfib6] using card_strictBallMagicSet_even (n := 3) (by decide)
  · simpa [hfib6] using card_strictBallMagicSet_odd (n := 3) (by decide)

private theorem mem_strictBallMagicSet_of_isWebsterCodeB {L B : ℕ} (z : List ℕ)
    (hlen : z.length = L) (hw : isWebsterCodeB z = true)
    (hB : 99 * Nat.ofDigits 10 z.dropLast.reverse = B) : B ∈ strictBallMagicSet L := by
  rw [mem_strictBallMagicSet_iff]
  refine ⟨z, hlen, (isCodeList_iff_isWebsterCode z).mpr ((isWebsterCodeB_eq_true_iff z).mp hw), ?_⟩
  rw [fromDigitsMSB_def]
  exact hB

/-- Explicit strict Ball magic set for length `2`: `{99}` (code `10`). -/
theorem strictBallMagicSet_two : strictBallMagicSet 2 = {99} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · rw [Finset.singleton_subset_iff]
    exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 0] rfl (by decide) (by decide)
  · rw [card_strictBallMagicSet_two_to_seven.1]; simp

/-- Explicit strict Ball magic set for length `3`: `{1089}` (code `110`). -/
theorem strictBallMagicSet_three : strictBallMagicSet 3 = {1089} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · rw [Finset.singleton_subset_iff]
    exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 0] rfl (by decide) (by decide)
  · rw [card_strictBallMagicSet_two_to_seven.2.1]; simp

/-- Explicit strict Ball magic set for length `4`: `{9999, 10890, 10989}`. -/
theorem strictBallMagicSet_four : strictBallMagicSet 4 = {9999, 10890, 10989} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 0, 1, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 0, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 1, 0] rfl (by decide) (by decide)
  · rw [card_strictBallMagicSet_two_to_seven.2.2.1]; decide

/-- Explicit strict Ball magic set for length `5`: `{99099, 109890, 109989}`. -/
theorem strictBallMagicSet_five : strictBallMagicSet 5 = {99099, 109890, 109989} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 0, 0, 1, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 1, 0, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 1, 1, 0] rfl (by decide) (by decide)
  · rw [card_strictBallMagicSet_two_to_seven.2.2.2.1]; decide

/-- Explicit strict Ball magic set for length `6`, matching all `8` entries of the length-`6`
table. -/
theorem strictBallMagicSet_six :
    strictBallMagicSet 6 =
      {990099, 991089, 999999, 1089990, 1090089, 1098900, 1099890, 1099989} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 0, 0, 0, 1, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 0, 0, 1, 1, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 0, 1, 0, 1, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 0, 1, 0, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 0, 1, 1, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 1, 0, 0, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 1, 1, 0, 0] rfl (by decide) (by decide)
    · exact mem_strictBallMagicSet_of_isWebsterCodeB [1, 1, 1, 1, 1, 0] rfl (by decide) (by decide)
  · rw [card_strictBallMagicSet_two_to_seven.2.2.2.2.1]; decide

/-- Exact factorization for the length-`6` magic number `1090089` (code `[1, 1, 0, 1, 1, 0]`):
`1090089 = 99 * 11011`, whereas `99 * 11101 ≠ 1090089`. -/
theorem table_row_1090089_factorization :
    [1, 1, 0, 1, 1, 0] ∈ websterCodeFinset 6 ∧
    fromDigitsMSB [1, 1, 0, 1, 1, 0].dropLast = 11011 ∧
    1090089 = 99 * 11011 ∧
    99 * 11101 ≠ 1090089 := by
  rw [fromDigitsMSB_def]
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [mem_websterCodeFinset_iff, isCodeList_iff_isWebsterCode, ← isWebsterCodeB_eq_true_iff]
  exact ⟨rfl, by decide⟩

/-- Exact code for the length-`6` magic number `1099890`: `[1, 1, 1, 1, 0, 0]` (truncated code
`11110`), whereas `[1, 1, 1, 0, 0, 0]` yields `1098900`. -/
theorem table_row_1099890_code :
    [1, 1, 1, 1, 0, 0] ∈ websterCodeFinset 6 ∧
    fromDigitsMSB [1, 1, 1, 1, 0, 0].dropLast = 11110 ∧
    99 * fromDigitsMSB [1, 1, 1, 1, 0, 0].dropLast = 1099890 ∧
    99 * fromDigitsMSB [1, 1, 1, 0, 0, 0].dropLast = 1098900 := by
  simp only [fromDigitsMSB_def]
  refine ⟨?_, by decide, by decide, by decide⟩
  rw [mem_websterCodeFinset_iff, isCodeList_iff_isWebsterCode, ← isWebsterCodeB_eq_true_iff]
  exact ⟨rfl, by decide⟩

end Papers.arxiv_2404_06656
