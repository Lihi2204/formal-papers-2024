module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunseo Choi, Katelyn Gan, "Ungar Games on
   the Young-Fibonacci and the Shifted Staircase Lattices", arXiv:2406.10927,
   https://arxiv.org/abs/2406.10927. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10927.ShiftedStaircaseMoves
public import Mathlib.Order.TypeTags

import Mathlib.Algebra.Ring.Parity

/-!
# Maximal `0`/`1`-Blocks, `H(s)`, and Good vs. Bad Binary Strings

This module formalizes maximal `0`-blocks and `1`-blocks (`IsBitBlock`, `IsZeroBlock`,
`IsOneBlock`), the largest bad descent index `H(s) ∈ ℕ ∪ {∞}` (`badIndex`), and the predicates
`IsGoodBinary` (`H(s) = ∞`) and `IsBadBinary` (`H(s) ≠ ∞`) from Section 4 of Yunseo Choi and
Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the Shifted Staircase Lattices"*
(`arXiv:2406.10927v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».IsBitBlock`, `Papers.«arxiv-2406.10927».IsZeroBlock`,
  `Papers.«arxiv-2406.10927».IsOneBlock`: maximal 1-indexed contiguous runs `[p, q]` of `0`s or
  `1`s in a binary string `s : List Bool`, with concrete verification on `110001`.
- `Papers.«arxiv-2406.10927».badDescentSet`, `Papers.«arxiv-2406.10927».badIndex`,
  `Papers.«arxiv-2406.10927».IsGoodBinary`, `Papers.«arxiv-2406.10927».IsBadBinary`: the set of
  indices `i ∈ F(s)` ending an odd-length `1`-block followed by an odd-length `0`-block, its
  maximum `H(s) : WithTop ℕ`, and good/bad binary strings (`H(11010) = 4`, `H(110100) = ⊤`).
- `Papers.«arxiv-2406.10927».isGoodBinary_iff_forall_blocks`,
  `Papers.«arxiv-2406.10927».isGoodBinary_cons_false_iff`,
  `Papers.«arxiv-2406.10927».isGoodBinary_cons_true_true_iff`,
  `Papers.«arxiv-2406.10927».isGoodBinary_append_true_iff`,
  `Papers.«arxiv-2406.10927».isGoodBinary_append_false_false_iff`: block-pair characterization and
  prefix/suffix structural recursion laws for `IsGoodBinary`.

## Source correspondence

- `bjourdoc.tex`, Section 1 (`\label{main2}`, lines 133–139) and
  Section 4 (`\label{proof2}`, line 301): `0`-blocks, `1`-blocks, `110001` example, `H(s)`, good
  and bad binary strings, and examples `H(11010) = 4` and `H(110100) = ∞`.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-- `IsBitBlock b s p q` states that the 1-indexed interval `[p, q]` is a maximal substring of `b`s
in `s : List Bool`. -/
def IsBitBlock (b : Bool) (s : List Bool) (p q : ℕ) : Prop :=
  1 ≤ p ∧ p ≤ q ∧ q ≤ s.length ∧
    (∀ k, p ≤ k → k ≤ q → s[k - 1]? = some b) ∧
    (p = 1 ∨ s[p - 2]? ≠ some b) ∧
    (q = s.length ∨ s[q]? ≠ some b)

/-- Definitional unfolding of `IsBitBlock`. -/
lemma isBitBlock_def (b : Bool) (s : List Bool) (p q : ℕ) :
    IsBitBlock b s p q =
      (1 ≤ p ∧ p ≤ q ∧ q ≤ s.length ∧
        (∀ k, p ≤ k → k ≤ q → s[k - 1]? = some b) ∧
        (p = 1 ∨ s[p - 2]? ≠ some b) ∧
        (q = s.length ∨ s[q]? ≠ some b)) := rfl

/-- A `0`-block (`false`-block) `[p, q]` in `s : List Bool`. -/
abbrev IsZeroBlock (s : List Bool) (p q : ℕ) : Prop := IsBitBlock false s p q

/-- A `1`-block (`true`-block) `[p, q]` in `s : List Bool`. -/
abbrev IsOneBlock (s : List Bool) (p q : ℕ) : Prop := IsBitBlock true s p q

/-- Decidability of `IsBitBlock b s p q`. -/
instance instDecidableIsBitBlock (b : Bool) (s : List Bool) (p q : ℕ) :
    Decidable (IsBitBlock b s p q) := by
  rw [isBitBlock_def]
  have hquant : (∀ k, p ≤ k → k ≤ q → s[k - 1]? = some b) ↔
      ∀ k ∈ Finset.Icc p q, s[k - 1]? = some b := by
    simp [Finset.mem_Icc]
  exact decidable_of_iff
    (1 ≤ p ∧ p ≤ q ∧ q ≤ s.length ∧
      (∀ k ∈ Finset.Icc p q, s[k - 1]? = some b) ∧
      (p = 1 ∨ s[p - 2]? ≠ some b) ∧
      (q = s.length ∨ s[q]? ≠ some b))
    (by rw [← hquant])

/-- Benchmark check on `110001`: its `1`-blocks are `(1, 2)` and `(6, 6)` and its unique `0`-block
is `(3, 5)`. -/
theorem bitBlocks_example_110001 :
    let s := [true, true, false, false, false, true]
    ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter fun x ↦ IsOneBlock s x.1 x.2) = {(1, 2), (6, 6)} ∧
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter fun x ↦ IsZeroBlock s x.1 x.2) = {(3, 5)} := by
  decide

/-- If `[p, i]` is a `1`-block and `[i + 1, q]` is a `0`-block in `s`, then `i ∈ descentSet s`. -/
theorem mem_descentSet_of_oneBlock_zeroBlock {s : List Bool} {p i q : ℕ}
    (h1 : IsOneBlock s p i) (h0 : IsZeroBlock s (i + 1) q) : i ∈ descentSet s := by
  rcases h1 with ⟨hp1, hpi, _, hall1, -, -⟩
  rcases h0 with ⟨_, hiq, hqs, hall0, -, -⟩
  rw [mem_descentSet_iff]
  refine ⟨⟨hp1.trans hpi, by omega⟩, .inl ⟨by omega, hall1 i hpi le_rfl, ?_⟩⟩
  simpa using hall0 (i + 1) le_rfl hiq

/-- The finite set of indices `i ∈ descentSet s` such that `s_i` is the rightmost `1` of an
odd-length `1`-block `[p, i]` followed by an odd-length `0`-block `[i + 1, q]` in `s`. -/
def badDescentSet (s : List Bool) : Finset ℕ :=
  (descentSet s).filter fun i ↦
    ∃ p ∈ Finset.Icc 1 i, ∃ q ∈ Finset.Icc (i + 1) s.length,
      IsOneBlock s p i ∧ Odd (i + 1 - p) ∧ IsZeroBlock s (i + 1) q ∧ Odd (q - i)

/-- Membership characterization for `badDescentSet s`. -/
@[simp]
theorem mem_badDescentSet_iff {s : List Bool} {i : ℕ} :
    i ∈ badDescentSet s ↔
      ∃ p q : ℕ, IsOneBlock s p i ∧ Odd (i + 1 - p) ∧ IsZeroBlock s (i + 1) q ∧ Odd (q - i) := by
  simp only [badDescentSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨-, p, -, q, -, h1, ho1, h0, ho0⟩
    exact ⟨p, q, h1, ho1, h0, ho0⟩
  · rintro ⟨p, q, h1, ho1, h0, ho0⟩
    exact ⟨mem_descentSet_of_oneBlock_zeroBlock h1 h0, p, ⟨h1.1, h1.2.1⟩, q,
      ⟨h0.2.1, h0.2.2.1⟩, h1, ho1, h0, ho0⟩

/-- The paper's index `H(s) ∈ ℕ ∪ {∞}` (`WithTop ℕ`): the largest `i ∈ F(s)` ending an odd-length
`1`-block followed by an odd-length `0`-block in `s`, or `⊤` (`∞`) if none exists. -/
def badIndex (s : List Bool) : WithTop ℕ :=
  if h : (badDescentSet s).Nonempty then ↑((badDescentSet s).max' h) else ⊤

/-- Definitional unfolding of `badIndex`. -/
lemma badIndex_def (s : List Bool) :
    badIndex s = if h : (badDescentSet s).Nonempty then ↑((badDescentSet s).max' h) else ⊤ := rfl

/-- A binary string `s` is **good** if `H(s) = ∞` (`badIndex s = ⊤`). -/
def IsGoodBinary (s : List Bool) : Prop := badIndex s = ⊤

/-- A binary string `s` is **bad** if `H(s) ≠ ∞` (`badIndex s ≠ ⊤`). -/
def IsBadBinary (s : List Bool) : Prop := badIndex s ≠ ⊤

/-- Definitional unfolding of `IsGoodBinary`. -/
lemma isGoodBinary_def (s : List Bool) : IsGoodBinary s = (badIndex s = ⊤) := rfl

/-- Definitional unfolding of `IsBadBinary`. -/
lemma isBadBinary_def (s : List Bool) : IsBadBinary s = (badIndex s ≠ ⊤) := rfl

/-- `IsBadBinary s` holds iff `¬ IsGoodBinary s`. -/
@[simp, grind =]
theorem isBadBinary_iff_not_isGoodBinary {s : List Bool} :
    IsBadBinary s ↔ ¬ IsGoodBinary s := .rfl

/-- Decidability of `IsGoodBinary s`. -/
instance instDecidableIsGoodBinary (s : List Bool) : Decidable (IsGoodBinary s) :=
  inferInstanceAs (Decidable (badIndex s = ⊤))

/-- Decidability of `IsBadBinary s`. -/
instance instDecidableIsBadBinary (s : List Bool) : Decidable (IsBadBinary s) :=
  inferInstanceAs (Decidable (badIndex s ≠ ⊤))

/-- `IsGoodBinary s` holds iff `badDescentSet s = ∅`. -/
theorem isGoodBinary_iff_badDescentSet_eq_empty {s : List Bool} :
    IsGoodBinary s ↔ badDescentSet s = ∅ := by
  rw [isGoodBinary_def, badIndex_def]
  split_ifs with h
  · simp [h.ne_empty]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Block-pair characterization of `IsGoodBinary s`: `s` has no odd-length `1`-block immediately
followed by an odd-length `0`-block. -/
theorem isGoodBinary_iff_forall_blocks {s : List Bool} :
    IsGoodBinary s ↔
      ∀ p i q : ℕ, IsOneBlock s p i → IsZeroBlock s (i + 1) q →
        ¬ (Odd (i + 1 - p) ∧ Odd (q - i)) := by
  rw [isGoodBinary_iff_badDescentSet_eq_empty, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_badDescentSet_iff]
  constructor
  · intro h p i q h1 h0 ⟨ho1, ho0⟩
    exact h i ⟨p, q, h1, ho1, h0, ho0⟩
  · intro h i ⟨p, q, h1, ho1, h0, ho0⟩
    exact h p i q h1 h0 ⟨ho1, ho0⟩

/-- Benchmark check: `H(11010) = 4` and `11010` is bad. -/
theorem badIndex_example_11010 :
    badIndex [true, true, false, true, false] = (4 : WithTop ℕ) ∧
      IsBadBinary [true, true, false, true, false] := by
  decide

/-- Benchmark check: `H(110100) = ∞` and `110100` is good. -/
theorem badIndex_example_110100 :
    badIndex [true, true, false, true, false, false] = ⊤ ∧
      IsGoodBinary [true, true, false, true, false, false] := by
  decide

@[simp] theorem isGoodBinary_nil : IsGoodBinary [] := by decide
@[simp] theorem isGoodBinary_singleton (b : Bool) : IsGoodBinary [b] := by cases b <;> decide
@[simp] theorem not_isGoodBinary_true_false : ¬ IsGoodBinary [true, false] := by decide

private lemma getElem?_cons_shift {b : Bool} {s : List Bool} {k : ℕ} (hk : 2 ≤ k) :
    (b :: s)[k - 1]? = s[k - 2]? := by
  conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
  exact List.getElem?_cons_succ ..

private lemma isOneBlock_cons_false_iff {s : List Bool} {p i : ℕ} :
    IsOneBlock (false :: s) p i ↔ 2 ≤ p ∧ IsOneBlock s (p - 1) (i - 1) := by
  constructor
  · rintro ⟨hp1, hpi, his, hall, hleft, hright⟩
    have hp2 : 2 ≤ p := by
      rcases eq_or_ne p 1 with rfl | hne
      · have h := hall 1 le_rfl hpi; simp at h
      · omega
    refine ⟨hp2, by omega, by omega, by simp at his; omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · have h := hall (k + 1) (by omega) (by omega)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simpa using h
    · rcases eq_or_ne p 2 with rfl | hp3
      · exact .inl rfl
      · right
        rcases hleft with rfl | hne
        · omega
        · rwa [show p - 2 = (p - 1 - 2) + 1 by omega, List.getElem?_cons_succ] at hne
    · rcases hright with hlen | hne
      · simp at hlen; exact .inl (by omega)
      · right; rwa [show i = (i - 1) + 1 by omega, List.getElem?_cons_succ] at hne
  · rintro ⟨hp2, hp1, hpi, his, hall, hleft, hright⟩
    refine ⟨by omega, by omega, by simp; omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · rw [getElem?_cons_shift (by omega)]
      simpa [show k - 2 = (k - 1) - 1 by omega] using hall (k - 1) (by omega) (by omega)
    · right
      rcases eq_or_ne p 2 with rfl | hp3
      · simp
      · rcases hleft with h1 | hne
        · omega
        · rwa [show p - 2 = (p - 1 - 2) + 1 by omega, List.getElem?_cons_succ]
    · rcases hright with hlen | hne
      · exact .inl (by simp; omega)
      · right; rwa [show i = (i - 1) + 1 by omega, List.getElem?_cons_succ]

private lemma isZeroBlock_cons_false_succ_iff {s : List Bool} {i q : ℕ} (hi : 2 ≤ i) :
    IsZeroBlock (false :: s) (i + 1) q ↔ IsZeroBlock s i (q - 1) := by
  constructor
  · rintro ⟨_, hiq, hqs, hall, hleft, hright⟩
    refine ⟨by omega, by omega, by simp at hqs; omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · have h := hall (k + 1) (by omega) (by omega)
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simpa using h
    · rcases hleft with h1 | hne
      · omega
      · right; rwa [show i + 1 - 2 = (i - 2) + 1 by omega, List.getElem?_cons_succ] at hne
    · rcases hright with hlen | hne
      · simp at hlen; exact .inl (by omega)
      · right; rwa [show q = (q - 1) + 1 by omega, List.getElem?_cons_succ] at hne
  · rintro ⟨_, hiq, hqs, hall, hleft, hright⟩
    refine ⟨by omega, by omega, by simp; omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
    · rw [getElem?_cons_shift (by omega)]
      simpa [show k - 2 = (k - 1) - 1 by omega] using hall (k - 1) (by omega) (by omega)
    · right
      rcases hleft with rfl | hne
      · omega
      · rwa [show i + 1 - 2 = (i - 2) + 1 by omega, List.getElem?_cons_succ]
    · rcases hright with hlen | hne
      · exact .inl (by simp; omega)
      · right; rwa [show q = (q - 1) + 1 by omega, List.getElem?_cons_succ]

/-- Prepending `0` (`false`) preserves and reflects `IsGoodBinary`. -/
@[simp]
theorem isGoodBinary_cons_false_iff {s : List Bool} :
    IsGoodBinary (false :: s) ↔ IsGoodBinary s := by
  rw [isGoodBinary_iff_forall_blocks, isGoodBinary_iff_forall_blocks]
  constructor
  · intro h p i q h1 h0
    have hp1 := h1.1
    have hpi := h1.2.1
    have hiq := h0.2.1
    have h1' : IsOneBlock (false :: s) (p + 1) (i + 1) :=
      isOneBlock_cons_false_iff.mpr ⟨by omega, by simpa using h1⟩
    have h0' : IsZeroBlock (false :: s) (i + 2) (q + 1) :=
      (isZeroBlock_cons_false_succ_iff (i := i + 1) (q := q + 1) (by omega)).mpr
        (by simpa using h0)
    simpa [show i + 1 + 1 - (p + 1) = i + 1 - p by omega,
      show q + 1 - (i + 1) = q - i by omega] using h (p + 1) (i + 1) (q + 1) h1' h0'
  · intro h p i q h1 h0
    obtain ⟨hp2, h1'⟩ := isOneBlock_cons_false_iff.mp h1
    have hpi := h1.2.1
    have hiq := h0.2.1
    have h0' : IsZeroBlock s (i - 1 + 1) (q - 1) := by
      rw [show i - 1 + 1 = i by omega]
      exact (isZeroBlock_cons_false_succ_iff (by omega)).mp h0
    simpa [show (i - 1) + 1 - (p - 1) = i + 1 - p by omega,
      show q - 1 - (i - 1) = q - i by omega] using h (p - 1) (i - 1) (q - 1) h1' h0'

/-- Appending `1` (`true`) preserves and reflects `IsGoodBinary`. -/
@[simp]
theorem isGoodBinary_append_true_iff {s : List Bool} :
    IsGoodBinary (s ++ [true]) ↔ IsGoodBinary s := by
  rw [isGoodBinary_iff_forall_blocks, isGoodBinary_iff_forall_blocks]
  constructor
  · intro h p i q h1 h0
    have hqs : q ≤ s.length := h0.2.2.1
    have hpi : p ≤ i := h1.2.1
    have hiq : i + 1 ≤ q := h0.2.1
    have h0i : s[i]? = some false := h0.2.2.2.1 (i + 1) le_rfl hiq
    have h1' : IsOneBlock (s ++ [true]) p i := by
      refine ⟨h1.1, hpi, by simp; omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact h1.2.2.2.1 k hk1 hk2
      · rcases h1.2.2.2.2.1 with rfl | hne
        · exact .inl rfl
        · right; rwa [List.getElem?_append_left (by omega)]
      · right; rw [List.getElem?_append_left (by omega), h0i]; decide
    have h0' : IsZeroBlock (s ++ [true]) (i + 1) q := by
      refine ⟨h0.1, hiq, by simp; omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact h0.2.2.2.1 k hk1 hk2
      · right
        rw [List.getElem?_append_left (by omega)]
        simpa [show i + 1 - 2 = i - 1 by omega] using
          (show s[i - 1]? ≠ some false by rw [h1.2.2.2.1 i hpi le_rfl]; decide)
      · right
        rcases eq_or_lt_of_le hqs with rfl | hlt
        · simp
        · rw [List.getElem?_append_left hlt]
          exact h0.2.2.2.2.2.resolve_left hlt.ne
    exact h p i q h1' h0'
  · intro h p i q h1 h0
    have hpi : p ≤ i := h1.2.1
    have hiq : i + 1 ≤ q := h0.2.1
    have hq_lt : q ≤ s.length := by
      by_contra hgt
      have hqe : q = s.length + 1 := by have := h0.2.2.1; simp at this; omega
      have hget : (s ++ [true])[s.length]? = some false :=
        h0.2.2.2.1 (s.length + 1) (by omega) (by omega)
      simp at hget
    have h1' : IsOneBlock s p i := by
      refine ⟨h1.1, hpi, by omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
      · have hg := h1.2.2.2.1 k hk1 hk2
        rwa [List.getElem?_append_left (by omega)] at hg
      · rcases h1.2.2.2.2.1 with rfl | hne
        · exact .inl rfl
        · right; rwa [List.getElem?_append_left (by omega)] at hne
      · right
        have hg : (s ++ [true])[i]? = some false := h0.2.2.2.1 (i + 1) le_rfl hiq
        rw [List.getElem?_append_left (by omega)] at hg
        rw [hg]; decide
    have h0' : IsZeroBlock s (i + 1) q := by
      refine ⟨h0.1, hiq, hq_lt, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
      · have hg := h0.2.2.2.1 k hk1 hk2
        rwa [List.getElem?_append_left (by omega)] at hg
      · right
        have hg := h1'.2.2.2.1 i hpi le_rfl
        rw [show i + 1 - 2 = i - 1 by omega, hg]; decide
      · rcases eq_or_lt_of_le hq_lt with rfl | hlt
        · exact .inl rfl
        · right
          have hne := h0.2.2.2.2.2.resolve_left (by simp; omega)
          rwa [List.getElem?_append_left hlt] at hne
    exact h p i q h1' h0'

/-- Prepending `11` (`true :: true`) preserves and reflects `IsGoodBinary`. -/
@[simp]
theorem isGoodBinary_cons_true_true_iff {s : List Bool} :
    IsGoodBinary (true :: true :: s) ↔ IsGoodBinary s := by
  rw [isGoodBinary_iff_forall_blocks, isGoodBinary_iff_forall_blocks]
  constructor
  · intro h p i q h1 h0
    have hp1 := h1.1
    have hpi := h1.2.1
    have hiq := h0.2.1
    have h0i : s[i]? = some false := h0.2.2.2.1 (i + 1) le_rfl hiq
    have h1i : s[i - 1]? = some true := h1.2.2.2.1 i hpi le_rfl
    rcases eq_or_lt_of_le hp1 with rfl | hp2
    · have h1' : IsOneBlock (true :: true :: s) 1 (i + 2) := by
        refine ⟨le_rfl, by omega, by simp; have := h1.2.2.1; omega, fun k _ hk2 ↦ ?_, .inl rfl, ?_⟩
        · rcases k with _ | _ | _ | k
          · omega
          · rfl
          · rfl
          · simpa using h1.2.2.2.1 (k + 1) (by omega) (by omega)
        · right; simpa using (show s[i]? ≠ some true by rw [h0i]; decide)
      have h0' : IsZeroBlock (true :: true :: s) (i + 3) (q + 2) := by
        refine ⟨by omega, by omega, by simp; have := h0.2.2.1; omega, fun k hk1 hk2 ↦ ?_,
          .inr ?_, ?_⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
          simpa using h0.2.2.2.1 (m + 1) (by omega) (by omega)
        · rw [show i + 3 - 2 = (i - 1) + 2 by omega]
          simpa using (show s[i - 1]? ≠ some false by rw [h1i]; decide)
        · rcases h0.2.2.2.2.2 with hlen | hne
          · exact .inl (by simp; omega)
          · right; simpa using hne
      intro ⟨ho1, ho0⟩
      refine h 1 (i + 2) (q + 2) h1' h0' ⟨?_, by simpa [show q + 2 - (i + 2) = q - i by omega]⟩
      obtain ⟨m, hm⟩ := ho1
      exact ⟨m + 1, by omega⟩
    · have h1' : IsOneBlock (true :: true :: s) (p + 2) (i + 2) := by
        refine ⟨by omega, by omega, by simp; have := h1.2.2.1; omega, fun k hk1 hk2 ↦ ?_,
          .inr ?_, ?_⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
          simpa using h1.2.2.2.1 (m + 1) (by omega) (by omega)
        · rw [show p + 2 - 2 = (p - 2) + 2 by omega]
          simpa using h1.2.2.2.2.1.resolve_left (by omega)
        · right; simpa using (show s[i]? ≠ some true by rw [h0i]; decide)
      have h0' : IsZeroBlock (true :: true :: s) (i + 3) (q + 2) := by
        refine ⟨by omega, by omega, by simp; have := h0.2.2.1; omega, fun k hk1 hk2 ↦ ?_,
          .inr ?_, ?_⟩
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
          simpa using h0.2.2.2.1 (m + 1) (by omega) (by omega)
        · rw [show i + 3 - 2 = (i - 1) + 2 by omega]
          simpa using (show s[i - 1]? ≠ some false by rw [h1i]; decide)
        · rcases h0.2.2.2.2.2 with hlen | hne
          · exact .inl (by simp; omega)
          · right; simpa using hne
      simpa [show i + 2 + 1 - (p + 2) = i + 1 - p by omega,
        show q + 2 - (i + 2) = q - i by omega] using h (p + 2) (i + 2) (q + 2) h1' h0'
  · intro h p i q h1 h0
    have hp1 := h1.1
    have hpi := h1.2.1
    have hiq := h0.2.1
    have hi2 : 2 ≤ i := by
      rcases eq_or_ne i 1 with rfl | hne
      · have hg := h0.2.2.2.1 2 le_rfl hiq; simp at hg
      · omega
    rcases eq_or_lt_of_le hp1 with rfl | hp_gt1
    · rcases eq_or_lt_of_le hi2 with rfl | hi_gt2
      · intro ⟨ho1, _⟩; exact absurd ho1 (by decide)
      · have h1' : IsOneBlock s 1 (i - 2) := by
          refine ⟨le_rfl, by omega, by have := h1.2.2.1; simp at this; omega, fun k hk1 hk2 ↦ ?_,
            .inl rfl, ?_⟩
          · have hg := h1.2.2.2.1 (k + 2) (by omega) (by omega)
            simpa [show k + 2 - 1 = (k - 1) + 2 by omega] using hg
          · right
            have hg : (true :: true :: s)[i]? = some false := h0.2.2.2.1 (i + 1) le_rfl hiq
            rw [show i = (i - 2) + 2 by omega] at hg
            have hg' : s[i - 2]? = some false := by simpa using hg
            rw [hg']; decide
        have h0' : IsZeroBlock s (i - 2 + 1) (q - 2) := by
          refine ⟨by omega, by omega, by have := h0.2.2.1; simp at this; omega, fun k hk1 hk2 ↦ ?_,
            .inr ?_, ?_⟩
          · have hg := h0.2.2.2.1 (k + 2) (by omega) (by omega)
            simpa [show k + 2 - 1 = (k - 1) + 2 by omega] using hg
          · have hg := h1'.2.2.2.1 (i - 2) (by omega) le_rfl
            rw [show i - 2 + 1 - 2 = i - 2 - 1 by omega, hg]; decide
          · rcases h0.2.2.2.2.2 with hlen | hne
            · simp at hlen; exact .inl (by omega)
            · right
              rw [show q = (q - 2) + 2 by omega] at hne
              simpa using hne
        intro ⟨ho1, ho0⟩
        refine h 1 (i - 2) (q - 2) h1' h0' ⟨?_, by simpa [show q - 2 - (i - 2) = q - i by omega]⟩
        obtain ⟨m, hm⟩ := ho1
        rcases m with _ | m
        · omega
        · exact ⟨m, by omega⟩
    · have hp3 : 3 ≤ p := by
        rcases eq_or_ne p 2 with rfl | hne
        · exfalso; exact (h1.2.2.2.2.1.resolve_left (by decide)) rfl
        · omega
      have h1' : IsOneBlock s (p - 2) (i - 2) := by
        refine ⟨by omega, by omega, by have := h1.2.2.1; simp at this; omega, fun k hk1 hk2 ↦ ?_,
          ?_, ?_⟩
        · have hg := h1.2.2.2.1 (k + 2) (by omega) (by omega)
          simpa [show k + 2 - 1 = (k - 1) + 2 by omega] using hg
        · rcases eq_or_ne p 3 with rfl | hp4
          · exfalso; exact (h1.2.2.2.2.1.resolve_left (by decide)) rfl
          · right
            have hne := h1.2.2.2.2.1.resolve_left (by omega)
            rw [show p - 2 = (p - 4) + 2 by omega] at hne
            rw [show p - 2 - 2 = p - 4 by omega]
            simpa using hne
        · right
          have hg : (true :: true :: s)[i]? = some false := h0.2.2.2.1 (i + 1) le_rfl hiq
          rw [show i = (i - 2) + 2 by omega] at hg
          have hg' : s[i - 2]? = some false := by simpa using hg
          rw [hg']; decide
      have h0' : IsZeroBlock s (i - 2 + 1) (q - 2) := by
        refine ⟨by omega, by omega, by have := h0.2.2.1; simp at this; omega, fun k hk1 hk2 ↦ ?_,
          .inr ?_, ?_⟩
        · have hg := h0.2.2.2.1 (k + 2) (by omega) (by omega)
          simpa [show k + 2 - 1 = (k - 1) + 2 by omega] using hg
        · have hg := h1'.2.2.2.1 (i - 2) (by omega) le_rfl
          rw [show i - 2 + 1 - 2 = i - 2 - 1 by omega, hg]; decide
        · rcases h0.2.2.2.2.2 with hlen | hne
          · simp at hlen; exact .inl (by omega)
          · right
            rw [show q = (q - 2) + 2 by omega] at hne
            simpa using hne
      simpa [show (i - 2) + 1 - (p - 2) = i + 1 - p by omega,
        show q - 2 - (i - 2) = q - i by omega] using h (p - 2) (i - 2) (q - 2) h1' h0'

/-- Appending `00` (`[false, false]`) preserves and reflects `IsGoodBinary`. -/
@[simp]
theorem isGoodBinary_append_false_false_iff {s : List Bool} :
    IsGoodBinary (s ++ [false, false]) ↔ IsGoodBinary s := by
  rw [isGoodBinary_iff_forall_blocks, isGoodBinary_iff_forall_blocks]
  constructor
  · intro h p i q h1 h0
    have hqs : q ≤ s.length := h0.2.2.1
    have hpi : p ≤ i := h1.2.1
    have hiq : i + 1 ≤ q := h0.2.1
    have h0i : s[i]? = some false := h0.2.2.2.1 (i + 1) le_rfl hiq
    have h1' : IsOneBlock (s ++ [false, false]) p i := by
      refine ⟨h1.1, hpi, by simp; omega, fun k hk1 hk2 ↦ ?_, ?_, .inr ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact h1.2.2.2.1 k hk1 hk2
      · rcases h1.2.2.2.2.1 with rfl | hne
        · exact .inl rfl
        · right; rwa [List.getElem?_append_left (by omega)]
      · rw [List.getElem?_append_left (by omega), h0i]; decide
    rcases eq_or_lt_of_le hqs with rfl | hlt
    · have h0' : IsZeroBlock (s ++ [false, false]) (i + 1) (s.length + 2) := by
        refine ⟨h0.1, by omega, by simp, fun k hk1 hk2 ↦ ?_, .inr ?_, .inl (by simp)⟩
        · rcases le_or_gt k s.length with hkle | hkgt
          · rw [List.getElem?_append_left (by omega)]; exact h0.2.2.2.1 k hk1 hkle
          · obtain rfl | rfl : k = s.length + 1 ∨ k = s.length + 2 := by omega
            · simp
            · rw [List.getElem?_append_right (by omega)]; simp
        · rw [List.getElem?_append_left (by omega)]
          simpa [show i + 1 - 2 = i - 1 by omega] using
            (show s[i - 1]? ≠ some false by rw [h1.2.2.2.1 i hpi le_rfl]; decide)
      intro ⟨ho1, ho0⟩
      refine h p i (s.length + 2) h1' h0' ⟨ho1, ?_⟩
      obtain ⟨m, hm⟩ := ho0
      exact ⟨m + 1, by omega⟩
    · have h0' : IsZeroBlock (s ++ [false, false]) (i + 1) q := by
        refine ⟨h0.1, hiq, by simp; omega, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
        · rw [List.getElem?_append_left (by omega)]; exact h0.2.2.2.1 k hk1 hk2
        · rw [List.getElem?_append_left (by omega)]
          simpa [show i + 1 - 2 = i - 1 by omega] using
            (show s[i - 1]? ≠ some false by rw [h1.2.2.2.1 i hpi le_rfl]; decide)
        · rw [List.getElem?_append_left hlt]; exact h0.2.2.2.2.2.resolve_left hlt.ne
      exact h p i q h1' h0'
  · intro h p i q h1 h0
    have hp1 : 1 ≤ p := h1.1
    have hpi : p ≤ i := h1.2.1
    have hiq : i + 1 ≤ q := h0.2.1
    have his : i ≤ s.length := by
      by_contra hgt
      have hge : s.length + 1 ≤ i := by omega
      have hlen : i ≤ s.length + 2 := by have := h1.2.2.1; simp at this; omega
      have hg := h1.2.2.2.1 i hpi le_rfl
      rw [List.getElem?_append_right (by omega)] at hg
      obtain rfl | rfl : i = s.length + 1 ∨ i = s.length + 2 := by omega
      · simp at hg
      · simp at hg
    have h1' : IsOneBlock s p i := by
      refine ⟨hp1, hpi, his, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩
      · have hg := h1.2.2.2.1 k hk1 hk2
        rwa [List.getElem?_append_left (by omega)] at hg
      · rcases h1.2.2.2.2.1 with rfl | hne
        · exact .inl rfl
        · right; rwa [List.getElem?_append_left (by omega)] at hne
      · rcases eq_or_lt_of_le his with rfl | hilt
        · exact .inl rfl
        · right
          have hg : (s ++ [false, false])[i]? = some false := h0.2.2.2.1 (i + 1) le_rfl hiq
          rw [List.getElem?_append_left (by omega)] at hg
          rw [hg]; decide
    rcases le_or_gt q s.length with hqle | hqgt
    · have hlt : q < s.length := by
        rcases eq_or_lt_of_le hqle with rfl | hlt
        · exfalso
          have hne := h0.2.2.2.2.2.resolve_left (by simp)
          simp at hne
        · exact hlt
      have h0' : IsZeroBlock s (i + 1) q := by
        refine ⟨h0.1, hiq, hqle, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
        · have hg := h0.2.2.2.1 k hk1 hk2
          rwa [List.getElem?_append_left (by omega)] at hg
        · have hg := h1'.2.2.2.1 i hpi le_rfl
          rw [show i + 1 - 2 = i - 1 by omega, hg]; decide
        · have hne := h0.2.2.2.2.2.resolve_left (by simp; omega)
          rwa [List.getElem?_append_left hlt] at hne
      exact h p i q h1' h0'
    · have hqe : q = s.length + 2 := by
        have hlen : q ≤ s.length + 2 := by have := h0.2.2.1; simp at this; omega
        rcases eq_or_ne q (s.length + 1) with rfl | hne
        · exfalso
          have hne' := h0.2.2.2.2.2.resolve_left (by simp)
          rw [List.getElem?_append_right (by omega)] at hne'
          simp at hne'
        · omega
      subst hqe
      rcases eq_or_lt_of_le his with rfl | hilt
      · intro ⟨_, ho0⟩
        rw [show s.length + 2 - s.length = 2 by omega] at ho0
        exact absurd ho0 (by decide)
      · have h0' : IsZeroBlock s (i + 1) s.length := by
          refine ⟨h0.1, by omega, le_rfl, fun k hk1 hk2 ↦ ?_, .inr ?_, .inl rfl⟩
          · have hg := h0.2.2.2.1 k hk1 (by omega)
            rwa [List.getElem?_append_left (by omega)] at hg
          · have hg := h1'.2.2.2.1 i hpi le_rfl
            rw [show i + 1 - 2 = i - 1 by omega, hg]; decide
        intro ⟨ho1, ho0⟩
        refine h p i s.length h1' h0' ⟨ho1, ?_⟩
        obtain ⟨m, hm⟩ := ho0
        rcases m with _ | m
        · omega
        · exact ⟨m, by omega⟩

end Papers.arxiv_2406_10927
