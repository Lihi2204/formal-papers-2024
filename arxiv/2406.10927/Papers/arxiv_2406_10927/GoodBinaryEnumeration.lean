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

public import Papers.arxiv_2406_10927.BinaryBlocks
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Ring.Parity

/-!
# OEIS A061279 Enumeration of Good Binary Words

This module formalizes the OEIS A061279 recurrence sequence (`oeisA061279`) and proves via a
4-state suffix partition that the number of good binary strings of length `m` (`IsGoodBinary`)
equals `oeisA061279 m`, providing the combinatorial enumeration underlying the shifted-staircase
Eeta-win count in Yunseo Choi and Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the
Shifted Staircase Lattices"* (`arXiv:2406.10927v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».oeisA061279`, `Papers.«arxiv-2406.10927».oeisA061279_initial_values`:
  the OEIS A061279 sequence `a(0) = 1`, `a(1) = 2`, `a(2) = 3`,
  `a(m + 3) = 2 a(m + 1) + 2 a(m)`, verified on `m = 0, …, 8`.
- `Papers.«arxiv-2406.10927».binaryWordsFinset`,
  `Papers.«arxiv-2406.10927».mem_binaryWordsFinset_iff`: explicit finset of all binary strings of
  length `m`.
- `Papers.«arxiv-2406.10927».card_filter_isGoodBinary_binaryWordsFinset`,
  `Papers.«arxiv-2406.10927».ncard_goodBinaryWord`: exact enumeration showing that length-`m` good
  binary strings have cardinality `oeisA061279 m`.

## Source correspondence

- `bjourdoc.tex`, Section 1 (`\label{corollary2}`, lines 141–145)
  and Section 4 (`\label{proof2}`, lines 301, 395): good binary strings and OEIS A061279
  enumeration.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-! ### OEIS A061279 sequence -/

/-- The OEIS A061279 sequence counting good binary strings of length `m` (equivalently, Eeta wins
in `J(\mathrm{SS}_{m+1})`): `1, 2, 3, 6, 10, 18, 32, 56, 100, …`, satisfying
`a(m + 3) = 2 a(m + 1) + 2 a(m)`. -/
def oeisA061279 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | m + 3 => 2 * oeisA061279 (m + 1) + 2 * oeisA061279 m

/-- Initial value `oeisA061279 0 = 1`. -/
@[simp, grind =]
theorem oeisA061279_zero : oeisA061279 0 = 1 := rfl

/-- Initial value `oeisA061279 1 = 2`. -/
@[simp, grind =]
theorem oeisA061279_one : oeisA061279 1 = 2 := rfl

/-- Initial value `oeisA061279 2 = 3`. -/
@[simp, grind =]
theorem oeisA061279_two : oeisA061279 2 = 3 := rfl

/-- Three-term linear recurrence
`oeisA061279 (m + 3) = 2 * oeisA061279 (m + 1) + 2 * oeisA061279 m`. -/
@[simp, grind =]
theorem oeisA061279_add_three (m : ℕ) :
    oeisA061279 (m + 3) = 2 * oeisA061279 (m + 1) + 2 * oeisA061279 m := rfl

/-- Concrete verification of the initial terms `oeisA061279 0 .. oeisA061279 8`. -/
theorem oeisA061279_initial_values :
    (List.range 9).map oeisA061279 = [1, 2, 3, 6, 10, 18, 32, 56, 100] := by
  decide

/-! ### Four-state suffix partition of binary strings -/

private lemma isOneBlock_iff {s : List Bool} {p q : ℕ} :
    IsOneBlock s p q ↔
      1 ≤ p ∧ p ≤ q ∧ q ≤ s.length ∧
        (∀ k, p ≤ k → k ≤ q → s[k - 1]? = some true) ∧
        (p = 1 ∨ s[p - 2]? ≠ some true) ∧
        (q = s.length ∨ s[q]? ≠ some true) :=
  eq_iff_iff.mp (isBitBlock_def true s p q)

private lemma isZeroBlock_iff {s : List Bool} {p q : ℕ} :
    IsZeroBlock s p q ↔
      1 ≤ p ∧ p ≤ q ∧ q ≤ s.length ∧
        (∀ k, p ≤ k → k ≤ q → s[k - 1]? = some false) ∧
        (p = 1 ∨ s[p - 2]? ≠ some false) ∧
        (q = s.length ∨ s[q]? ≠ some false) :=
  eq_iff_iff.mp (isBitBlock_def false s p q)

private lemma exists_isOneBlock_end {s : List Bool} (hlast : s[s.length - 1]? = some true) :
    ∃ p₀, IsOneBlock s p₀ s.length := by
  have hlen : 1 ≤ s.length := by
    rcases s with _ | ⟨b, s'⟩
    · simp at hlast
    · simp
  let S := (Finset.Icc 1 s.length).filter fun p ↦
    ∀ k ∈ Finset.Icc p s.length, s[k - 1]? = some true
  have hmem_len : s.length ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hlen, le_rfl⟩, fun k ⟨hk1, hk2⟩ ↦ ?_⟩
    obtain rfl : k = s.length := by omega
    exact hlast
  let p₀ := S.min' ⟨s.length, hmem_len⟩
  have hp₀ : p₀ ∈ S := Finset.min'_mem S ⟨s.length, hmem_len⟩
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp₀
  refine ⟨p₀, ?_⟩
  rw [isOneBlock_iff]
  refine ⟨hp₀.1.1, hp₀.1.2, le_rfl, fun k hk1 hk2 ↦ hp₀.2 k ⟨hk1, hk2⟩, ?_, .inl rfl⟩
  rcases eq_or_ne p₀ 1 with h1 | hne
  · exact .inl h1
  · right
    intro hprev
    have hmem_pred : p₀ - 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun k ⟨hk1, hk2⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le hk1 with rfl | hgt
      · simpa [show p₀ - 1 - 1 = p₀ - 2 by omega] using hprev
      · exact hp₀.2 k ⟨by omega, hk2⟩
    have hmin := Finset.min'_le S (p₀ - 1) hmem_pred
    change p₀ ≤ p₀ - 1 at hmin
    omega

private lemma isOneBlock_end_unique {t : List Bool} {p₁ p₂ : ℕ}
    (h₁ : IsOneBlock t p₁ t.length) (h₂ : IsOneBlock t p₂ t.length) : p₁ = p₂ := by
  rw [isOneBlock_iff] at h₁ h₂
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exfalso
    have hne := h₂.2.2.2.2.1.resolve_left (by omega)
    have ht : t[p₂ - 2]? = some true := by
      simpa [show p₂ - 1 - 1 = p₂ - 2 by omega] using h₁.2.2.2.1 (p₂ - 1) (by omega) (by omega)
    exact hne ht
  · rfl
  · exfalso
    have hne := h₁.2.2.2.2.1.resolve_left (by omega)
    have ht : t[p₁ - 2]? = some true := by
      simpa [show p₁ - 1 - 1 = p₁ - 2 by omega] using h₂.2.2.2.1 (p₁ - 1) (by omega) (by omega)
    exact hne ht

private lemma isOneBlock_append_true_end {s : List Bool} {p₀ : ℕ}
    (h1 : IsOneBlock s p₀ s.length) :
    IsOneBlock (s ++ [true]) p₀ (s ++ [true]).length := by
  rw [isOneBlock_iff] at h1 ⊢
  rcases h1 with ⟨hp1, hps, _, hall, hleft, -⟩
  refine ⟨hp1, by simp; omega, le_rfl, fun k hk1 hk2 ↦ ?_, ?_, .inl rfl⟩
  · simp at hk2
    rcases le_or_gt k s.length with hkle | hkgt
    · rw [List.getElem?_append_left (by omega)]
      exact hall k hk1 hkle
    · obtain rfl : k = s.length + 1 := by omega
      simp
  · rcases hleft with rfl | hne
    · exact .inl rfl
    · right
      rwa [List.getElem?_append_left (by omega)]

private lemma isGoodBinary_append_false_iff_of_oneBlock_end {t : List Bool} {p₀ : ℕ}
    (ht : IsGoodBinary t) (h1₀ : IsOneBlock t p₀ t.length) :
    IsGoodBinary (t ++ [false]) ↔ ¬ Odd (t.length + 1 - p₀) := by
  have h1₀' := h1₀
  rw [isOneBlock_iff] at h1₀'
  rcases h1₀' with ⟨hp₀1, hp₀t, _, hall₀, hleft₀, -⟩
  have ht_last : t[t.length - 1]? = some true := hall₀ t.length hp₀t le_rfl
  constructor
  · intro hg
    have h1_ext : IsOneBlock (t ++ [false]) p₀ t.length := by
      rw [isOneBlock_iff]
      refine ⟨hp₀1, hp₀t, by simp, fun k hk1 hk2 ↦ ?_, ?_, .inr ?_⟩
      · rw [List.getElem?_append_left (by omega)]
        exact hall₀ k hk1 hk2
      · rcases hleft₀ with rfl | hne
        · exact .inl rfl
        · right; rwa [List.getElem?_append_left (by omega)]
      · simp
    have h0_ext : IsZeroBlock (t ++ [false]) (t.length + 1) (t.length + 1) := by
      rw [isZeroBlock_iff]
      refine ⟨by omega, le_rfl, by simp, fun k hk1 hk2 ↦ ?_, .inr ?_, .inl (by simp)⟩
      · obtain rfl : k = t.length + 1 := by omega
        simp
      · rw [show t.length + 1 - 2 = t.length - 1 by omega,
          List.getElem?_append_left (by omega), ht_last]
        decide
    intro hodd
    exact (isGoodBinary_iff_forall_blocks.mp hg) p₀ t.length (t.length + 1) h1_ext h0_ext
      ⟨hodd, ⟨0, by omega⟩⟩
  · intro heven
    rw [isGoodBinary_iff_forall_blocks]
    intro p i q h1 h0
    rw [isOneBlock_iff] at h1
    rw [isZeroBlock_iff] at h0
    rcases h1 with ⟨hp1, hpi, _, hall1, hleft1, -⟩
    rcases h0 with ⟨hi1, hiq, hqt, hall0, -, hright0⟩
    rcases lt_or_ge q t.length with hqlt | hqge
    · have h1_t : IsOneBlock t p i := by
        rw [isOneBlock_iff]
        refine ⟨hp1, hpi, by omega, fun k hk1 hk2 ↦ ?_, ?_, .inr ?_⟩
        · have hg := hall1 k hk1 hk2
          rwa [List.getElem?_append_left (by omega)] at hg
        · rcases hleft1 with rfl | hne
          · exact .inl rfl
          · right; rwa [List.getElem?_append_left (by omega)] at hne
        · have hg := hall0 (i + 1) le_rfl hiq
          rw [List.getElem?_append_left (by omega), Nat.add_sub_cancel_right] at hg
          rw [hg]; decide
      have h0_t : IsZeroBlock t (i + 1) q := by
        rw [isZeroBlock_iff]
        refine ⟨hi1, hiq, by omega, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
        · have hg := hall0 k hk1 hk2
          rwa [List.getElem?_append_left (by omega)] at hg
        · have hg := hall1 i hpi le_rfl
          rw [List.getElem?_append_left (by omega)] at hg
          rw [show i + 1 - 2 = i - 1 by omega, hg]; decide
        · have hne := hright0.resolve_left (by simp; omega)
          rwa [List.getElem?_append_left hqlt] at hne
      exact (isGoodBinary_iff_forall_blocks.mp ht) p i q h1_t h0_t
    · have hqe : q = t.length + 1 := by
        simp at hqt
        rcases eq_or_lt_of_le hqge with rfl | hgt
        · exfalso
          have hne := hright0.resolve_left (by simp)
          simp at hne
        · omega
      subst hqe
      have hie : i = t.length := by
        by_contra hne
        have hilt : i < t.length := by omega
        have hg := hall0 t.length (by omega) (by omega)
        rw [List.getElem?_append_left (by omega), ht_last] at hg
        cases hg
      subst hie
      have h1_t : IsOneBlock t p t.length := by
        rw [isOneBlock_iff]
        refine ⟨hp1, hpi, le_rfl, fun k hk1 hk2 ↦ ?_, ?_, .inl rfl⟩
        · have hg := hall1 k hk1 hk2
          rwa [List.getElem?_append_left (by omega)] at hg
        · rcases hleft1 with rfl | hne
          · exact .inl rfl
          · right; rwa [List.getElem?_append_left (by omega)] at hne
      obtain rfl : p = p₀ := isOneBlock_end_unique h1_t h1₀
      rintro ⟨ho1, -⟩
      exact heven ho1

private lemma not_isGoodBinary_append_false_of_last_true {s : List Bool}
    (hlast : s[s.length - 1]? = some true) (hbad : ¬ IsGoodBinary s) :
    ¬ IsGoodBinary (s ++ [false]) := by
  intro hgood
  apply hbad
  rw [isGoodBinary_iff_forall_blocks]
  intro p i q h1 h0
  rw [isOneBlock_iff] at h1
  rw [isZeroBlock_iff] at h0
  rcases h1 with ⟨hp1, hpi, _, hall1, hleft1, -⟩
  rcases h0 with ⟨hi1, hiq, hqs, hall0, -, hright0⟩
  have hqlt : q < s.length := by
    rcases eq_or_lt_of_le hqs with rfl | hlt
    · exfalso
      have hg := hall0 s.length hiq le_rfl
      rw [hlast] at hg
      cases hg
    · exact hlt
  have h1' : IsOneBlock (s ++ [false]) p i := by
    rw [isOneBlock_iff]
    refine ⟨hp1, hpi, by simp; omega, fun k hk1 hk2 ↦ ?_, ?_, .inr ?_⟩
    · rw [List.getElem?_append_left (by omega)]
      exact hall1 k hk1 hk2
    · rcases hleft1 with rfl | hne
      · exact .inl rfl
      · right; rwa [List.getElem?_append_left (by omega)]
    · have hg : s[i]? = some false := by simpa using hall0 (i + 1) le_rfl hiq
      rw [List.getElem?_append_left (by omega), hg]
      decide
  have h0' : IsZeroBlock (s ++ [false]) (i + 1) q := by
    rw [isZeroBlock_iff]
    refine ⟨hi1, hiq, by simp; omega, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
    · rw [List.getElem?_append_left (by omega)]
      exact hall0 k hk1 hk2
    · rw [show i + 1 - 2 = i - 1 by omega, List.getElem?_append_left (by omega),
        hall1 i hpi le_rfl]
      decide
    · rw [List.getElem?_append_left hqlt]
      exact hright0.resolve_left hqlt.ne
  exact (isGoodBinary_iff_forall_blocks.mp hgood) p i q h1' h0'

private lemma isGoodBinary_append_true_false_iff_of_isGoodBinary {s : List Bool}
    (hs : IsGoodBinary s) :
    IsGoodBinary (s ++ [true, false]) ↔
      ¬ IsGoodBinary (s ++ [false]) ∧ s[s.length - 1]? = some true := by
  rcases eq_or_ne s [] with rfl | hs_ne
  · simp
  · have hlen : 1 ≤ s.length := Nat.one_le_iff_ne_zero.mpr (List.length_eq_zero_iff.not.mpr hs_ne)
    obtain ⟨b, hb⟩ : ∃ b, s[s.length - 1]? = some b :=
      ⟨s[s.length - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    cases b
    · simp only [hb, Option.some.injEq, Bool.false_eq_true, and_false, iff_false]
      intro hg
      have h1 : IsOneBlock (s ++ [true, false]) (s.length + 1) (s.length + 1) := by
        rw [isOneBlock_iff]
        refine ⟨by omega, le_rfl, by simp, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
        · obtain rfl : k = s.length + 1 := by omega
          simp
        · rw [show s.length + 1 - 2 = s.length - 1 by omega,
            List.getElem?_append_left (by omega), hb]
          decide
        · rw [List.getElem?_append_right (by omega)]
          simp
      have h0 : IsZeroBlock (s ++ [true, false]) (s.length + 2) (s.length + 2) := by
        rw [isZeroBlock_iff]
        refine ⟨by omega, le_rfl, by simp, fun k hk1 hk2 ↦ ?_, .inr ?_, .inl (by simp)⟩
        · obtain rfl : k = s.length + 2 := by omega
          rw [List.getElem?_append_right (by omega)]
          simp
        · simp
      exact (isGoodBinary_iff_forall_blocks.mp hg) (s.length + 1) (s.length + 1) (s.length + 2)
        h1 h0 ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
    · simp only [hb, and_true]
      obtain ⟨p₀, hp₀⟩ := exists_isOneBlock_end hb
      have hp₀_le : p₀ ≤ s.length := (isOneBlock_iff.mp hp₀).2.1
      have hst : s ++ [true, false] = (s ++ [true]) ++ [false] := by simp
      rw [hst,
        isGoodBinary_append_false_iff_of_oneBlock_end (isGoodBinary_append_true_iff.mpr hs)
          (isOneBlock_append_true_end hp₀),
        isGoodBinary_append_false_iff_of_oneBlock_end hs hp₀]
      simp only [List.length_append, List.length_singleton, not_not,
        show s.length + 1 + 1 - p₀ = (s.length + 1 - p₀) + 1 by omega, Nat.odd_add_one, not_not]

private def stateS (s : List Bool) : Prop :=
  IsGoodBinary s ∧ IsGoodBinary (s ++ [false])

private def stateO1 (s : List Bool) : Prop :=
  IsGoodBinary s ∧ ¬ IsGoodBinary (s ++ [false]) ∧ s[s.length - 1]? = some true

private def stateG0 (s : List Bool) : Prop :=
  IsGoodBinary s ∧ ¬ IsGoodBinary (s ++ [false]) ∧ s[s.length - 1]? = some false

private def stateB1 (s : List Bool) : Prop :=
  ¬ IsGoodBinary s ∧ IsGoodBinary (s ++ [false])

private instance instDecidableStateS (s : List Bool) : Decidable (stateS s) :=
  inferInstanceAs (Decidable (IsGoodBinary s ∧ IsGoodBinary (s ++ [false])))

private instance instDecidableStateO1 (s : List Bool) : Decidable (stateO1 s) :=
  inferInstanceAs (Decidable
    (IsGoodBinary s ∧ ¬ IsGoodBinary (s ++ [false]) ∧ s[s.length - 1]? = some true))

private instance instDecidableStateG0 (s : List Bool) : Decidable (stateG0 s) :=
  inferInstanceAs (Decidable
    (IsGoodBinary s ∧ ¬ IsGoodBinary (s ++ [false]) ∧ s[s.length - 1]? = some false))

private instance instDecidableStateB1 (s : List Bool) : Decidable (stateB1 s) :=
  inferInstanceAs (Decidable (¬ IsGoodBinary s ∧ IsGoodBinary (s ++ [false])))

private lemma isGoodBinary_iff_states {s : List Bool} :
    IsGoodBinary s ↔ stateS s ∨ stateO1 s ∨ stateG0 s := by
  constructor
  · intro hs
    by_cases hsf : IsGoodBinary (s ++ [false])
    · exact .inl ⟨hs, hsf⟩
    · rcases eq_or_ne s [] with rfl | hs_ne
      · exact absurd (isGoodBinary_singleton false) hsf
      · have hlen : 1 ≤ s.length :=
          Nat.one_le_iff_ne_zero.mpr (List.length_eq_zero_iff.not.mpr hs_ne)
        obtain ⟨b, hb⟩ : ∃ b, s[s.length - 1]? = some b :=
          ⟨s[s.length - 1]'(by omega), List.getElem?_eq_getElem (by omega)⟩
        cases b
        · exact .inr (.inr ⟨hs, hsf, hb⟩)
        · exact .inr (.inl ⟨hs, hsf, hb⟩)
  · rintro (h | h | h) <;> exact h.1

private lemma not_stateS_and_stateO1 (s : List Bool) : ¬ (stateS s ∧ stateO1 s) :=
  fun ⟨h₁, h₂⟩ ↦ h₂.2.1 h₁.2

private lemma not_stateS_and_stateG0 (s : List Bool) : ¬ (stateS s ∧ stateG0 s) :=
  fun ⟨h₁, h₂⟩ ↦ h₂.2.1 h₁.2

private lemma not_stateO1_and_stateG0 (s : List Bool) : ¬ (stateO1 s ∧ stateG0 s) := by
  rintro ⟨⟨-, -, h₁⟩, ⟨-, -, h₂⟩⟩
  rw [h₁] at h₂
  cases h₂

private lemma stateS_append_false_iff (s : List Bool) :
    stateS (s ++ [false]) ↔ stateS s := by
  simp only [stateS, List.append_assoc, List.cons_append, List.nil_append,
    isGoodBinary_append_false_false_iff, and_comm]

private lemma stateS_append_true_iff (s : List Bool) :
    stateS (s ++ [true]) ↔ stateO1 s := by
  simp only [stateS, stateO1, List.append_assoc, List.cons_append, List.nil_append,
    isGoodBinary_append_true_iff]
  exact and_congr_right fun hs ↦ isGoodBinary_append_true_false_iff_of_isGoodBinary hs

private lemma stateO1_append_false_iff (s : List Bool) :
    stateO1 (s ++ [false]) ↔ False := by
  simp [stateO1]

private lemma stateO1_append_true_iff (s : List Bool) :
    stateO1 (s ++ [true]) ↔ stateS s ∨ stateG0 s := by
  simp only [stateO1, List.append_assoc, List.cons_append, List.nil_append,
    isGoodBinary_append_true_iff, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, and_true]
  constructor
  · rintro ⟨hs, hntf⟩
    rw [isGoodBinary_append_true_false_iff_of_isGoodBinary hs] at hntf
    rcases isGoodBinary_iff_states.mp hs with hS | hO1 | hG0
    · exact .inl hS
    · exact absurd ⟨hO1.2.1, hO1.2.2⟩ hntf
    · exact .inr hG0
  · rintro (hS | hG0)
    · refine ⟨hS.1, ?_⟩
      rw [isGoodBinary_append_true_false_iff_of_isGoodBinary hS.1]
      exact fun ⟨hn, _⟩ ↦ hn hS.2
    · refine ⟨hG0.1, ?_⟩
      rw [isGoodBinary_append_true_false_iff_of_isGoodBinary hG0.1]
      rintro ⟨-, ht⟩
      rw [hG0.2.2] at ht
      cases ht

private lemma stateB1_append_false_iff (s : List Bool) :
    stateB1 (s ++ [false]) ↔ stateO1 s ∨ stateG0 s := by
  simp only [stateB1, List.append_assoc, List.cons_append, List.nil_append,
    isGoodBinary_append_false_false_iff]
  constructor
  · rintro ⟨hsf, hs⟩
    rcases isGoodBinary_iff_states.mp hs with hS | hO1 | hG0
    · exact absurd hS.2 hsf
    · exact .inl hO1
    · exact .inr hG0
  · rintro (hO1 | hG0)
    · exact ⟨hO1.2.1, hO1.1⟩
    · exact ⟨hG0.2.1, hG0.1⟩

private lemma stateB1_append_true_iff (s : List Bool) :
    stateB1 (s ++ [true]) ↔ False := by
  simp only [stateB1, List.append_assoc, List.cons_append, List.nil_append,
    isGoodBinary_append_true_iff, iff_false]
  rintro ⟨hns, htf⟩
  have hbad_t : ¬ IsGoodBinary (s ++ [true]) := by
    rwa [isGoodBinary_append_true_iff]
  have hlast_t : (s ++ [true])[(s ++ [true]).length - 1]? = some true := by simp
  exact not_isGoodBinary_append_false_of_last_true hlast_t hbad_t (by simpa using htf)

private lemma stateG0_append_false_iff (s : List Bool) :
    stateG0 (s ++ [false]) ↔ stateB1 s := by
  simp only [stateG0, stateB1, List.append_assoc, List.cons_append, List.nil_append,
    isGoodBinary_append_false_false_iff, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, and_true]
  exact and_comm

private lemma stateG0_append_true_iff (s : List Bool) :
    stateG0 (s ++ [true]) ↔ False := by
  simp [stateG0]

/-! ### Finset enumeration of length-`m` good binary words -/

/-- Explicit finset of all binary strings `s : List Bool` of length `m`. -/
def binaryWordsFinset : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 =>
    (binaryWordsFinset m).image (· ++ [false]) ∪ (binaryWordsFinset m).image (· ++ [true])

/-- Base case `binaryWordsFinset 0 = {[]}`. -/
@[simp, grind =]
theorem binaryWordsFinset_zero : binaryWordsFinset 0 = {[]} := rfl

/-- Step equation for `binaryWordsFinset (m + 1)`. -/
@[simp, grind =]
theorem binaryWordsFinset_succ (m : ℕ) :
    binaryWordsFinset (m + 1) =
      (binaryWordsFinset m).image (· ++ [false]) ∪ (binaryWordsFinset m).image (· ++ [true]) :=
  rfl

private lemma append_singleton_injective (b : Bool) :
    Function.Injective (fun s : List Bool ↦ s ++ [b]) :=
  fun _ _ h ↦ by simpa using h

private lemma disjoint_image_append_false_true (S : Finset (List Bool)) :
    Disjoint (S.image (· ++ [false])) (S.image (· ++ [true])) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx₀ hx₁
  obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.mp hx₀
  obtain ⟨s₁, -, h₁⟩ := Finset.mem_image.mp hx₁
  have hrev := congrArg List.reverse h₁
  simp at hrev

/-- A binary string `s` belongs to `binaryWordsFinset m` if and only if `s.length = m`. -/
@[simp, grind =]
theorem mem_binaryWordsFinset_iff {m : ℕ} {s : List Bool} :
    s ∈ binaryWordsFinset m ↔ s.length = m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    rw [binaryWordsFinset_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [ih.mp ht]
    · intro hlen
      have hs_ne : s ≠ [] := by intro h; simp [h] at hlen
      have hsnoc : s.dropLast ++ [s.getLast hs_ne] = s := List.dropLast_append_getLast hs_ne
      have hdl : s.dropLast ∈ binaryWordsFinset m := by
        rw [ih, List.length_dropLast, hlen, Nat.add_sub_cancel]
      cases hb : s.getLast hs_ne
      · exact .inl ⟨s.dropLast, hdl, by rwa [hb] at hsnoc⟩
      · exact .inr ⟨s.dropLast, hdl, by rwa [hb] at hsnoc⟩

private lemma card_filter_or_of_disjoint (S : Finset (List Bool)) (p q : List Bool → Prop)
    [DecidablePred p] [DecidablePred q] (hdisj : ∀ x, ¬ (p x ∧ q x)) :
    (S.filter fun x ↦ p x ∨ q x).card = (S.filter p).card + (S.filter q).card := by
  have heq : (S.filter fun x ↦ p x ∨ q x) = S.filter p ∪ S.filter q := by
    ext x; simp [and_or_left]
  have hd : Disjoint (S.filter p) (S.filter q) :=
    Finset.disjoint_left.mpr fun x hxp hxq ↦
      hdisj x ⟨(Finset.mem_filter.mp hxp).2, (Finset.mem_filter.mp hxq).2⟩
  rw [heq, Finset.card_union_of_disjoint hd]

private lemma card_filter_binaryWordsFinset_succ (m : ℕ)
    (p q₀ q₁ : List Bool → Prop) [DecidablePred p] [DecidablePred q₀] [DecidablePred q₁]
    (h₀ : ∀ s, p (s ++ [false]) ↔ q₀ s) (h₁ : ∀ s, p (s ++ [true]) ↔ q₁ s) :
    ((binaryWordsFinset (m + 1)).filter p).card =
      ((binaryWordsFinset m).filter q₀).card + ((binaryWordsFinset m).filter q₁).card := by
  let A := (binaryWordsFinset m).image (· ++ [false])
  let B := (binaryWordsFinset m).image (· ++ [true])
  have hdisj : Disjoint (A.filter p) (B.filter p) :=
    (disjoint_image_append_false_true (binaryWordsFinset m)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hA : A.filter p = ((binaryWordsFinset m).filter q₀).image (· ++ [false]) := by
    ext x
    simp only [A, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hpx⟩
      exact ⟨s, ⟨hs, (h₀ s).mp hpx⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hqs⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, (h₀ s).mpr hqs⟩
  have hB : B.filter p = ((binaryWordsFinset m).filter q₁).image (· ++ [true]) := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hpx⟩
      exact ⟨s, ⟨hs, (h₁ s).mp hpx⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hqs⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, (h₁ s).mpr hqs⟩
  rw [binaryWordsFinset_succ, Finset.filter_union, Finset.card_union_of_disjoint hdisj, hA, hB,
    Finset.card_image_of_injective _ (append_singleton_injective false),
    Finset.card_image_of_injective _ (append_singleton_injective true)]

private def cS (m : ℕ) : ℕ := ((binaryWordsFinset m).filter stateS).card
private def cO1 (m : ℕ) : ℕ := ((binaryWordsFinset m).filter stateO1).card
private def cG0 (m : ℕ) : ℕ := ((binaryWordsFinset m).filter stateG0).card
private def cB1 (m : ℕ) : ℕ := ((binaryWordsFinset m).filter stateB1).card

private lemma card_good_eq_sum_states (m : ℕ) :
    ((binaryWordsFinset m).filter IsGoodBinary).card = cS m + cO1 m + cG0 m := by
  have hcongr : (binaryWordsFinset m).filter IsGoodBinary =
      (binaryWordsFinset m).filter fun s ↦ (stateS s ∨ stateO1 s) ∨ stateG0 s := by
    ext s
    simp only [Finset.mem_filter, isGoodBinary_iff_states, or_assoc]
  rw [hcongr,
    card_filter_or_of_disjoint _ (fun s ↦ stateS s ∨ stateO1 s) stateG0 (by
      rintro s ⟨hSO | hSO, hG⟩
      · exact not_stateS_and_stateG0 s ⟨hSO, hG⟩
      · exact not_stateO1_and_stateG0 s ⟨hSO, hG⟩),
    card_filter_or_of_disjoint _ stateS stateO1 not_stateS_and_stateO1]
  rfl

private lemma cS_zero : cS 0 = 1 := by decide
private lemma cO1_zero : cO1 0 = 0 := by decide
private lemma cG0_zero : cG0 0 = 0 := by decide
private lemma cB1_zero : cB1 0 = 0 := by decide

private lemma cS_succ (m : ℕ) : cS (m + 1) = cS m + cO1 m :=
  card_filter_binaryWordsFinset_succ m stateS stateS stateO1
    stateS_append_false_iff stateS_append_true_iff

private lemma cO1_succ (m : ℕ) : cO1 (m + 1) = cS m + cG0 m := by
  rw [cO1, card_filter_binaryWordsFinset_succ m stateO1 (fun _ ↦ False)
    (fun s ↦ stateS s ∨ stateG0 s) stateO1_append_false_iff stateO1_append_true_iff]
  simp only [Finset.filter_false, Finset.card_empty, zero_add]
  exact card_filter_or_of_disjoint _ stateS stateG0 not_stateS_and_stateG0

private lemma cB1_succ (m : ℕ) : cB1 (m + 1) = cO1 m + cG0 m := by
  rw [cB1, card_filter_binaryWordsFinset_succ m stateB1 (fun s ↦ stateO1 s ∨ stateG0 s)
    (fun _ ↦ False) stateB1_append_false_iff stateB1_append_true_iff]
  simp only [Finset.filter_false, Finset.card_empty, add_zero]
  exact card_filter_or_of_disjoint _ stateO1 stateG0 not_stateO1_and_stateG0

private lemma cG0_succ (m : ℕ) : cG0 (m + 1) = cB1 m := by
  rw [cG0, card_filter_binaryWordsFinset_succ m stateG0 stateB1 (fun _ ↦ False)
    stateG0_append_false_iff stateG0_append_true_iff]
  simp [cB1]

/-- The number of good binary strings in `binaryWordsFinset m` equals `oeisA061279 m`. -/
theorem card_filter_isGoodBinary_binaryWordsFinset (m : ℕ) :
    ((binaryWordsFinset m).filter IsGoodBinary).card = oeisA061279 m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | _ | m
    · rw [card_good_eq_sum_states, cS_zero, cO1_zero, cG0_zero, oeisA061279_zero]
    · rw [card_good_eq_sum_states, cS_succ, cO1_succ, cG0_succ,
        cS_zero, cO1_zero, cG0_zero, cB1_zero, oeisA061279_one]
    · simp only [card_good_eq_sum_states, cS_succ, cO1_succ, cG0_succ, cB1_succ,
        cS_zero, cO1_zero, cG0_zero, cB1_zero]
      rfl
    · have hrec : ((binaryWordsFinset (m + 3)).filter IsGoodBinary).card =
          2 * ((binaryWordsFinset (m + 1)).filter IsGoodBinary).card +
            2 * ((binaryWordsFinset m).filter IsGoodBinary).card := by
        simp only [card_good_eq_sum_states, cS_succ, cO1_succ, cG0_succ, cB1_succ]
        omega
      rw [hrec, oeisA061279_add_three, ih (m + 1) (by omega), ih m (by omega)]

/-- The cardinality `Set.ncard` of length-`m` good binary words
`{w : BinaryWord m | IsGoodBinary w.1}` equals `oeisA061279 m`. -/
theorem ncard_goodBinaryWord (m : ℕ) :
    {w : BinaryWord m | IsGoodBinary w.1}.ncard = oeisA061279 m := by
  let F := (binaryWordsFinset m).filter IsGoodBinary
  let e : {w : BinaryWord m | IsGoodBinary w.1} ≃ {s : List Bool // s ∈ (F : Set (List Bool))} :=
    { toFun := fun w ↦
        ⟨w.1.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨mem_binaryWordsFinset_iff.mpr w.1.2, w.2⟩)⟩
      invFun := fun s ↦
        ⟨⟨s.1, mem_binaryWordsFinset_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp s.2)).1⟩,
          (Finset.mem_filter.mp (Finset.mem_coe.mp s.2)).2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_coe_set_eq (F : Set (List Bool)),
    Set.ncard_coe_finset, card_filter_isGoodBinary_binaryWordsFinset]

end Papers.arxiv_2406_10927
