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

import Mathlib.Algebra.Ring.Parity

/-!
# Goodifying Binary Moves and Badness of Nonempty Interior Moves

This module formalizes the suffix preservation APIs for `descentSet` (`F(s)`) and `binaryMove`
(`G(s, A)`), the recursive move-set construction `goodifySet` (`I(s)`) sending any binary string
`s` to a good binary string `G(s, I(s))`, and the badness of `G(s, T)_{1:|s|-1}` for every
nonempty interior move set `T ⊆ F(s)` (`|s| - 1 ∉ T`) when `s_{|s|} = 0` and `s_{1:|s|-1}` is
good, from Section 4 of Yunseo Choi and Katelyn Gan, *"Ungar Games on the Young-Fibonacci and the
Shifted Staircase Lattices"* (`arXiv:2406.10927v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2406.10927».subset_descentSet_append_of_length_notMem`,
  `Papers.«arxiv-2406.10927».binaryMove_append_of_length_notMem`,
  `Papers.«arxiv-2406.10927».binaryMove_append_true_false_insert`,
  `Papers.«arxiv-2406.10927».binaryMove_append_true_insert`,
  `Papers.«arxiv-2406.10927».isGoodBinary_append_false_of_not_append_true_false`: suffix stability
  and right-endpoint move formulas for `descentSet`, `binaryMove`, and `IsGoodBinary`.
- `Papers.«arxiv-2406.10927».goodifySet`,
  `Papers.«arxiv-2406.10927».goodifySet_subset_descentSet`,
  `Papers.«arxiv-2406.10927».length_notMem_goodifySet`,
  `Papers.«arxiv-2406.10927».pred_length_notMem_goodifySet_of_append_false_false`,
  `Papers.«arxiv-2406.10927».goodifySet_append_true`,
  `Papers.«arxiv-2406.10927».isGoodBinary_binaryMove_goodifySet`,
  `Papers.«arxiv-2406.10927».exists_subset_descentSet_isGoodBinary`: the recursive subset
  `I(s) ⊆ F(s)` and proof that `G(s, I(s))` is good for every binary string `s`.
- `Papers.«arxiv-2406.10927».not_isGoodBinary_binaryMove_of_nonempty`,
  `Papers.«arxiv-2406.10927».not_isGoodBinary_dropLast_binaryMove`,
  `Papers.«arxiv-2406.10927».badIndex_counterexample_eight`: proof that every nonempty interior
  simultaneous move on a good prefix yields a bad prefix, together with the concrete length-`8`
  counterexample to the intermediate `H(t_{1:|s|-1}) ∈ {\max(T) + 1, \max(T) - 1}` formula.

## Source correspondence

- `bjourdoc.tex`, Section 4 (`\label{lemma2}`, lines 363–383, and
  proof of `\label{main2}`, line 390): recursive construction of `I(s) ⊆ F(s)` with `G(s, I(s))`
  good, and badness of `t_{1:|s|-1}` for `t = G(s, T)` when `s_{|s|} = 0`, `s_{1:|s|-1}` is good,
  `T ⊆ F(s)` is nonempty, and `|s| - 1 ∉ T`.

## Formalization notes

In the proof of `\label{main2}` (`bjourdoc.tex`, line 390, `arXiv:2406.10927v1`), when
`s_{1:|s|-1}` is good, `s_{|s|} = 0`, `T ⊆ F(s)` is nonempty, and `|s| - 1 ∉ T`, the intermediate
claim that `t = G(s, T)` satisfies either `H(t_{1:|s|-1}) = \max(T) + 1` or
`H(t_{1:|s|-1}) = \max(T) - 1` need not hold when an earlier index in `T` extends the `1`-block
ending at `\max(T) - 1` to even length (`badIndex_counterexample_eight`: for `s = 11011010` and
`T = {2, 5} ⊆ F(s)` with `\max(T) = 5` and `7 ∉ T`, `s_{1:7} = 1101101` is good and the
`0`-block `[6, 6]` after `5` has odd length `1` in both `s` and `s_{1:7}`, while
`t_{1:7} = 1011011` has `H(t_{1:7}) = 1`, neither `6` nor `4`). The needed conclusion that
`t_{1:|s|-1}` is bad (`H(t_{1:|s|-1}) ≠ ∞`) holds universally via the minimum-index cascade
argument formalized in `not_isGoodBinary_binaryMove_of_nonempty` and
`not_isGoodBinary_dropLast_binaryMove`.
-/

@[expose] public section

namespace Papers.arxiv_2406_10927

/-! ### Suffix API for `descentSet`, `binaryMove`, and `IsGoodBinary` -/

private lemma lt_length_of_mem_of_subset_descentSet {v : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet v) (hlen : v.length ∉ A) {i : ℕ} (hi : i ∈ A) :
    1 ≤ i ∧ i < v.length := by
  have hb := (mem_descentSet_iff.mp (hA hi)).1
  have hne : i ≠ v.length := fun heq ↦ hlen (heq ▸ hi)
  omega

/-- If `A ⊆ descentSet v` and `v.length ∉ A`, then `A ⊆ descentSet (v ++ r)` for any suffix `r`. -/
theorem subset_descentSet_append_of_length_notMem {v r : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet v) (hlen : v.length ∉ A) :
    A ⊆ descentSet (v ++ r) := fun i hi ↦ by
  obtain ⟨hi1, hilt⟩ := lt_length_of_mem_of_subset_descentSet hA hlen hi
  have ht := getElem?_true_of_mem_descentSet (hA hi)
  have hf := getElem?_false_of_mem_descentSet_of_lt (hA hi) hilt
  rw [mem_descentSet_iff]
  refine ⟨⟨hi1, by simp; omega⟩, .inl ⟨by simp; omega, ?_, ?_⟩⟩
  · rwa [List.getElem?_append_left (by omega)]
  · rwa [List.getElem?_append_left hilt]

/-- If `A ⊆ descentSet v` and `v.length ∉ A`, then `binaryMove (v ++ r) A = binaryMove v A ++ r`. -/
theorem binaryMove_append_of_length_notMem {v r : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet v) (hlen : v.length ∉ A) :
    binaryMove (v ++ r) A = binaryMove v A ++ r := by
  refine List.ext_getElem (by simp) fun idx hlt1 hlt2 ↦ ?_
  have hlt_vr : idx < (v ++ r).length := by simpa using hlt1
  have hL := getElem?_binaryMove (v ++ r) A hlt_vr
  rw [List.getElem?_eq_getElem hlt1] at hL
  rcases lt_or_ge idx v.length with hlt_v | hge_v
  · have hR := getElem?_binaryMove v A hlt_v
    have hbm_lt : idx < (binaryMove v A).length := by simpa using hlt_v
    rw [List.getElem?_eq_getElem hbm_lt] at hR
    rw [List.getElem_append_left hbm_lt, Option.some.inj hL, Option.some.inj hR,
      List.getElem?_append_left hlt_v]
  · have hnot1 : idx + 1 ∉ A := fun ha ↦ by
      have := (lt_length_of_mem_of_subset_descentSet hA hlen ha).2; omega
    have hnot0 : idx ∉ A := fun ha ↦ by
      have := (lt_length_of_mem_of_subset_descentSet hA hlen ha).2; omega
    have hbm_ge : (binaryMove v A).length ≤ idx := by simpa using hge_v
    rw [List.getElem_append_right hbm_ge, Option.some.inj hL]
    simp only [hnot1, hnot0, and_false, ↓reduceIte, length_binaryMove]
    rw [List.getElem?_append_right hge_v, List.getElem?_eq_getElem (by simp at hlt_vr; omega),
      Option.getD_some]

private lemma length_succ_notMem_descentSet_append_false (v : List Bool) :
    v.length + 1 ∉ descentSet (v ++ [false]) := fun h ↦ by
  have ht := getElem?_true_of_mem_descentSet h
  simp at ht

private lemma subset_descentSet_of_append_false {v : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet (v ++ [false])) (hlen : v.length ∉ A) :
    A ⊆ descentSet v := fun i hi ↦ by
  have hi_desc := hA hi
  have hne1 : i ≠ v.length + 1 := fun heq ↦
    length_succ_notMem_descentSet_append_false v (heq ▸ hi_desc)
  have hne0 : i ≠ v.length := fun heq ↦ hlen (heq ▸ hi)
  have hb := (mem_descentSet_iff.mp hi_desc).1
  have hilt : i < v.length := by simp at hb; omega
  have ht := getElem?_true_of_mem_descentSet hi_desc
  have hf := getElem?_false_of_mem_descentSet_of_lt hi_desc (by simp; omega)
  rw [List.getElem?_append_left (by omega)] at ht
  rw [List.getElem?_append_left hilt] at hf
  exact mem_descentSet_iff.mpr ⟨⟨hb.1, by omega⟩, .inl ⟨by omega, ht, hf⟩⟩

private lemma insert_subset_descentSet_append_true_false {v : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet (v ++ [false])) (hlen : v.length ∉ A) :
    insert (v.length + 1) A ⊆ descentSet (v ++ [true, false]) := by
  refine Finset.insert_subset_iff.mpr
    ⟨?_, subset_descentSet_append_of_length_notMem (subset_descentSet_of_append_false hA hlen) hlen⟩
  rw [mem_descentSet_iff]
  refine ⟨⟨by omega, by simp⟩, .inl ⟨by simp, by simp, ?_⟩⟩
  rw [List.getElem?_append_right (by omega)]; simp

/-- Right-endpoint move formula on `v ++ [true, false]` when inserting `v.length + 1`. -/
theorem binaryMove_append_true_false_insert {v : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet (v ++ [false])) (hlen : v.length ∉ A) :
    binaryMove (v ++ [true, false]) (insert (v.length + 1) A) =
      binaryMove (v ++ [false]) A ++ [true] := by
  have hlen1 : v.length + 1 ∉ A := fun ha ↦
    length_succ_notMem_descentSet_append_false v (hA ha)
  have hlt_of_mem : ∀ {a : ℕ}, a ∈ A → a < v.length := fun {a} ha ↦ by
    have hb := (mem_descentSet_iff.mp (hA ha)).1
    have hne0 : a ≠ v.length := fun heq ↦ hlen (heq ▸ ha)
    have hne1 : a ≠ v.length + 1 := fun heq ↦ hlen1 (heq ▸ ha)
    simp at hb; omega
  refine List.ext_getElem (by simp) fun idx hlt1 hlt2 ↦ ?_
  have hlt_lhs : idx < (v ++ [true, false]).length := by simpa using hlt1
  have hL := getElem?_binaryMove (v ++ [true, false]) (insert (v.length + 1) A) hlt_lhs
  rw [List.getElem?_eq_getElem hlt1] at hL
  rcases lt_trichotomy idx v.length with hlt_v | rfl | hgt_v
  · have hlt_vf : idx < (v ++ [false]).length := by simp; omega
    have hbm_lt : idx < (binaryMove (v ++ [false]) A).length := by simpa using hlt_vf
    have hR := getElem?_binaryMove (v ++ [false]) A hlt_vf
    rw [List.getElem?_eq_getElem hbm_lt] at hR
    rw [List.getElem_append_left hbm_lt, Option.some.inj hL, Option.some.inj hR]
    have hne1 : idx + 1 ≠ v.length + 1 := by omega
    have hne0 : idx ≠ v.length + 1 := by omega
    simp only [Finset.mem_insert, hne1, hne0, false_or, List.getElem?_append_left hlt_v]
  · have hlt_vf : v.length < (v ++ [false]).length := by simp
    have hbm_lt : v.length < (binaryMove (v ++ [false]) A).length := by simp
    have hR := getElem?_binaryMove (v ++ [false]) A hlt_vf
    rw [List.getElem?_eq_getElem hbm_lt] at hR
    rw [List.getElem_append_left hbm_lt, Option.some.inj hL, Option.some.inj hR]
    simp [hlen1, hlen]
  · have hidx_eq : idx = v.length + 1 := by simp at hlt_lhs; omega
    subst hidx_eq
    have hbm_le : (binaryMove (v ++ [false]) A).length ≤ v.length + 1 := by simp
    rw [List.getElem_append_right hbm_le, Option.some.inj hL]
    have hnot2 : v.length + 1 + 1 ∉ insert (v.length + 1) A := by
      simp only [Finset.mem_insert]
      rintro (heq | ha)
      · omega
      · have := hlt_of_mem ha; omega
    simp [hnot2]

/-- Inserting `u.length + 1` into `A ⊆ descentSet u` (with `u.length ∉ A`) yields a subset of
`descentSet (u ++ [true])` and turns the trailing `true` into `false`. -/
theorem binaryMove_append_true_insert {u : List Bool} {A : Finset ℕ}
    (hA : A ⊆ descentSet u) (hlen : u.length ∉ A) :
    insert (u.length + 1) A ⊆ descentSet (u ++ [true]) ∧
      binaryMove (u ++ [true]) (insert (u.length + 1) A) = binaryMove u A ++ [false] := by
  refine ⟨Finset.insert_subset_iff.mpr ⟨?_, subset_descentSet_append_of_length_notMem hA hlen⟩,
    ?_⟩
  · rw [mem_descentSet_iff]
    exact ⟨⟨by omega, by simp⟩, .inr ⟨by simp, by simp⟩⟩
  · refine List.ext_getElem (by simp) fun idx hlt1 hlt2 ↦ ?_
    have hlt_ut : idx < (u ++ [true]).length := by simpa using hlt1
    have hL := getElem?_binaryMove (u ++ [true]) (insert (u.length + 1) A) hlt_ut
    rw [List.getElem?_eq_getElem hlt1] at hL
    rcases lt_or_ge idx u.length with hlt_u | hge_u
    · have hbm_lt : idx < (binaryMove u A).length := by simpa using hlt_u
      have hR := getElem?_binaryMove u A hlt_u
      rw [List.getElem?_eq_getElem hbm_lt] at hR
      rw [List.getElem_append_left hbm_lt, Option.some.inj hL, Option.some.inj hR]
      have hne1 : idx + 1 ≠ u.length + 1 := by omega
      have hne0 : idx ≠ u.length + 1 := by omega
      simp only [Finset.mem_insert, hne1, hne0, false_or, List.getElem?_append_left hlt_u]
    · have hidx_eq : idx = u.length := by simp at hlt_ut; omega
      subst hidx_eq
      have hbm_le : (binaryMove u A).length ≤ u.length := by simp
      rw [List.getElem_append_right hbm_le, Option.some.inj hL]
      simp

private lemma exists_isBitBlock_of_left (b : Bool) {s : List Bool} {p : ℕ}
    (hp1 : 1 ≤ p) (hps : p ≤ s.length) (hget : s[p - 1]? = some b)
    (hleft : p = 1 ∨ s[p - 2]? ≠ some b) :
    ∃ q, IsBitBlock b s p q := by
  let P := (Finset.Icc p s.length).filter fun q ↦ ∀ k, p ≤ k → k ≤ q → s[k - 1]? = some b
  have hpP : p ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hps⟩, fun k hk1 hk2 ↦ by rw [show k = p by omega]; exact hget⟩
  let q := P.max' ⟨p, hpP⟩
  have hqP := Finset.mem_filter.mp (P.max'_mem ⟨p, hpP⟩)
  have hqIcc := Finset.mem_Icc.mp hqP.1
  refine ⟨q, hp1, hqIcc.1, hqIcc.2, hqP.2, hleft, ?_⟩
  rcases eq_or_lt_of_le hqIcc.2 with hqeq | hlt
  · exact .inl hqeq
  · refine .inr fun hqb ↦ ?_
    have hq1P : q + 1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      fun k hk1 hk2 ↦ by
        rcases eq_or_lt_of_le hk2 with rfl | hklt
        · simpa using hqb
        · exact hqP.2 k hk1 (by omega)⟩
    have := P.le_max' (q + 1) hq1P
    omega

private lemma exists_isBitBlock_of_right (b : Bool) {s : List Bool} {q : ℕ}
    (hq1 : 1 ≤ q) (hqs : q ≤ s.length) (hget : s[q - 1]? = some b)
    (hright : q = s.length ∨ s[q]? ≠ some b) :
    ∃ p, IsBitBlock b s p q := by
  let P := (Finset.Icc 1 q).filter fun p ↦ ∀ k, p ≤ k → k ≤ q → s[k - 1]? = some b
  have hqP : q ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hq1, le_rfl⟩, fun k hk1 hk2 ↦ by rw [show k = q by omega]; exact hget⟩
  let p := P.min' ⟨q, hqP⟩
  have hpP := Finset.mem_filter.mp (P.min'_mem ⟨q, hqP⟩)
  have hpIcc := Finset.mem_Icc.mp hpP.1
  refine ⟨p, hpIcc.1, hpIcc.2, hqs, hpP.2, ?_, hright⟩
  rcases eq_or_lt_of_le hpIcc.1 with hpeq | hgt
  · exact .inl hpeq.symm
  · refine .inr fun hpb ↦ ?_
    have hp1P : p - 1 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      fun k hk1 hk2 ↦ by
        rcases eq_or_lt_of_le hk1 with rfl | hkgt
        · simpa [show p - 1 - 1 = p - 2 by omega] using hpb
        · exact hpP.2 k (by omega) hk2⟩
    have := P.min'_le (p - 1) hp1P
    omega

private lemma blocks_prefix_of_lt_length {t r : List Bool} (hlast : t[t.length - 1]? = some true)
    {p i q : ℕ} (hi : i < t.length) (h1 : IsOneBlock (t ++ r) p i)
    (h0 : IsZeroBlock (t ++ r) (i + 1) q) :
    IsOneBlock t p i ∧ IsZeroBlock t (i + 1) q := by
  have hpi := h1.2.1
  have hiq := h0.2.1
  have hqlt : q < t.length := by
    by_contra hge
    have hg := h0.2.2.2.1 t.length (by omega) (by omega)
    rw [List.getElem?_append_left (by omega)] at hg
    rw [hlast] at hg; cases hg
  have h0i : t[i]? = some false := by
    simpa [List.getElem?_append_left hi] using h0.2.2.2.1 (i + 1) le_rfl hiq
  have h1i : t[i - 1]? = some true := by
    have hg := h1.2.2.2.1 i hpi le_rfl
    rwa [List.getElem?_append_left (by omega)] at hg
  refine ⟨⟨h1.1, hpi, by omega, fun k hk1 hk2 ↦ ?_, ?_, .inr (by rw [h0i]; decide)⟩,
    ⟨h0.1, hiq, by omega, fun k hk1 hk2 ↦ ?_, ?_, ?_⟩⟩
  · have hg := h1.2.2.2.1 k hk1 hk2
    rwa [List.getElem?_append_left (by omega)] at hg
  · rcases h1.2.2.2.2.1 with rfl | hne
    · exact .inl rfl
    · right; rwa [List.getElem?_append_left (by omega)] at hne
  · have hg := h0.2.2.2.1 k hk1 hk2
    rwa [List.getElem?_append_left (by omega)] at hg
  · right; rw [show i + 1 - 2 = i - 1 by omega, h1i]; decide
  · right
    have hne := h0.2.2.2.2.2.resolve_left (by simp; omega)
    rwa [List.getElem?_append_left hqlt] at hne

private lemma eq_left_of_isOneBlock_append {t r : List Bool} {p₀ p i : ℕ}
    (hp₀ : IsOneBlock t p₀ t.length) (hi1 : t.length ≤ i) (hi2 : i ≤ t.length + 1)
    (h1 : IsOneBlock (t ++ r) p i) : p = p₀ := by
  have := hp₀.1; have := hp₀.2.1; have := h1.1; have := h1.2.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hg := h1.2.2.2.1 (p₀ - 1) (by omega) (by omega)
    rw [List.getElem?_append_left (by omega)] at hg
    exact (hp₀.2.2.2.2.1.resolve_left (by omega))
      (by simpa [show p₀ - 1 - 1 = p₀ - 2 by omega] using hg)
  · have hg := hp₀.2.2.2.1 (p - 1) (by omega) (by omega)
    have hg' : (t ++ r)[p - 2]? = some true := by
      rw [List.getElem?_append_left (by omega)]
      simpa [show p - 1 - 1 = p - 2 by omega] using hg
    exact (h1.2.2.2.2.1.resolve_left (by omega)) hg'

/-- If `t` is good and ends in `true`, and `t ++ [true, false]` is not good, then `t ++ [false]` is
good (since the rightmost `1`-block of `t` must have even length). -/
theorem isGoodBinary_append_false_of_not_append_true_false {t : List Bool}
    (ht : IsGoodBinary t) (hlast : t[t.length - 1]? = some true)
    (hbad : ¬ IsGoodBinary (t ++ [true, false])) :
    IsGoodBinary (t ++ [false]) := by
  have htlen : 1 ≤ t.length := by
    rcases t with _ | ⟨_, _⟩
    · simp at hlast
    · simp
  obtain ⟨p₀, hp₀⟩ := exists_isBitBlock_of_right true htlen le_rfl hlast (.inl rfl)
  have hnot_odd : ¬ Odd (t.length + 1 - p₀) := fun hodd ↦ hbad <| by
    rw [isGoodBinary_iff_forall_blocks]
    intro p i q h1 h0
    have hi_le : i ≤ t.length + 1 := by
      have := h0.2.1; have := h0.2.2.1; simp at this; omega
    rcases lt_or_ge i t.length with hilt | hige
    · obtain ⟨h1t, h0t⟩ := blocks_prefix_of_lt_length hlast hilt h1 h0
      exact isGoodBinary_iff_forall_blocks.mp ht p i q h1t h0t
    · rcases eq_or_lt_of_le hige with rfl | higt
      · have hg := h0.2.2.2.1 (t.length + 1) le_rfl h0.2.1
        simp at hg
      · have hi_eq : i = t.length + 1 := by omega
        subst hi_eq
        have hp_eq : p = p₀ := eq_left_of_isOneBlock_append hp₀ (by omega) le_rfl h1
        subst hp_eq
        rintro ⟨ho1, -⟩
        obtain ⟨m, hm⟩ := hodd
        obtain ⟨k, hk⟩ := ho1
        omega
  rw [isGoodBinary_iff_forall_blocks]
  intro p i q h1 h0
  have hi_le : i ≤ t.length := by
    have := h0.2.1; have := h0.2.2.1; simp at this; omega
  rcases lt_or_eq_of_le hi_le with hilt | rfl
  · obtain ⟨h1t, h0t⟩ := blocks_prefix_of_lt_length hlast hilt h1 h0
    exact isGoodBinary_iff_forall_blocks.mp ht p i q h1t h0t
  · have hp_eq : p = p₀ := eq_left_of_isOneBlock_append hp₀ le_rfl (by omega) h1
    subst hp_eq
    exact fun ⟨ho1, _⟩ ↦ hnot_odd ho1

/-! ### Recursive construction `goodifySet` (`I(s)`) and `\label{lemma2}` -/

/-- The recursively constructed descent subset `I(s) ⊆ descentSet s` such that
`binaryMove s (goodifySet s)` is good (`H(G(s, I(s))) = ∞`). -/
def goodifySet (s : List Bool) : Finset ℕ :=
  if s.length ≤ 2 then
    if s = [true, false] then {1} else ∅
  else
    if s[s.length - 1]? = some true then
      goodifySet s.dropLast
    else if s[s.length - 2]? = some false then
      goodifySet s.dropLast.dropLast
    else if IsGoodBinary (binaryMove s.dropLast (goodifySet s.dropLast) ++ [false]) then
      goodifySet s.dropLast
    else if s[s.length - 3]? = some false then
      insert (s.length - 1) (goodifySet (s.dropLast.dropLast ++ [false]))
    else
      insert (s.length - 1) (goodifySet s.dropLast.dropLast)
termination_by s.length
decreasing_by
  all_goals simp only [List.length_dropLast, List.length_append, List.length_singleton]; omega

private lemma goodifySet_of_length_le_two {s : List Bool} (hs : s.length ≤ 2) :
    goodifySet s = if s = [true, false] then {1} else ∅ := by
  rw [goodifySet]; simp [hs]

/-- Appending `true` (`1`) leaves `goodifySet` unchanged (`I(w1) = I(w)`). -/
@[simp]
theorem goodifySet_append_true (w : List Bool) :
    goodifySet (w ++ [true]) = goodifySet w := by
  rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
  · rw [goodifySet_of_length_le_two (by simp), goodifySet_of_length_le_two (by simp)]; decide
  · cases a <;>
      (rw [goodifySet_of_length_le_two (by simp), goodifySet_of_length_le_two (by simp)]; decide)
  · conv_lhs => rw [goodifySet]
    have hlen : ¬ (a :: b :: u ++ [true]).length ≤ 2 := by simp
    have hlast : (a :: b :: u ++ [true])[(a :: b :: u ++ [true]).length - 1]? = some true := by
      simp
    simp only [hlen, ↓reduceIte, hlast, List.dropLast_concat]

/-- Appending `[false, false]` (`00`) leaves `goodifySet` unchanged (`I(v00) = I(v)`). -/
@[simp]
theorem goodifySet_append_false_false (v : List Bool) :
    goodifySet (v ++ [false, false]) = goodifySet v := by
  rcases v with _ | ⟨a, u⟩
  · rw [goodifySet_of_length_le_two (by simp), goodifySet_of_length_le_two (by simp)]; decide
  · conv_lhs => rw [goodifySet]
    have hlen : ¬ (a :: u ++ [false, false]).length ≤ 2 := by simp
    have h1 : (a :: u ++ [false, false])[(a :: u ++ [false, false]).length - 1]? = some false := by
      rw [show a :: u ++ [false, false] = (a :: u ++ [false]) ++ [false] by simp]; simp
    have h2 : (a :: u ++ [false, false])[(a :: u ++ [false, false]).length - 2]? = some false := by
      simp
    have hdl : (a :: u ++ [false, false]).dropLast.dropLast = a :: u := by
      rw [show a :: u ++ [false, false] = (a :: u ++ [false]) ++ [false] by simp,
        List.dropLast_concat, List.dropLast_concat]
    simp only [hlen, h1, h2, ↓reduceIte, Option.some.injEq, Bool.false_eq_true, hdl]

private lemma exists_append_three_of_three_le_length {s : List Bool} (hs : 3 ≤ s.length) :
    ∃ u₀ : List Bool, ∃ b₀ b₁ b₂ : Bool, s = u₀ ++ [b₀, b₁, b₂] := by
  have hs0 : s ≠ [] := by intro h; simp [h] at hs
  have hs1 : s.dropLast ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
  have hs2 : s.dropLast.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  refine ⟨s.dropLast.dropLast.dropLast,
    s.dropLast.dropLast.getLast hs2, s.dropLast.getLast hs1, s.getLast hs0, ?_⟩
  have h0 := List.dropLast_append_getLast hs0
  have h1 := List.dropLast_append_getLast hs1
  have h2 := List.dropLast_append_getLast hs2
  conv_lhs => rw [← h0, ← h1, ← h2]
  simp

private lemma goodifySet_spec (s : List Bool) :
    goodifySet s ⊆ descentSet s ∧
      s.length ∉ goodifySet s ∧
      IsGoodBinary (binaryMove s (goodifySet s)) := by
  suffices h : ∀ n (s : List Bool), s.length = n →
      goodifySet s ⊆ descentSet s ∧
        s.length ∉ goodifySet s ∧
        IsGoodBinary (binaryMove s (goodifySet s)) from h s.length s rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s rfl
    rcases le_or_gt s.length 2 with hle2 | hgt2
    · rcases s with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rw [goodifySet_of_length_le_two (by simp)]; decide
      · cases a <;> (rw [goodifySet_of_length_le_two (by simp)]; decide)
      · cases a <;> cases b <;> (rw [goodifySet_of_length_le_two (by simp)]; decide)
      · simp at hle2
    · obtain ⟨u₀, b₀, b₁, b₂, rfl⟩ := exists_append_three_of_three_le_length hgt2
      cases b₂
      · cases b₁
        · let v := u₀ ++ [b₀]
          have hs_eq : u₀ ++ [b₀, false, false] = v ++ [false, false] := by simp [v]
          rw [hs_eq, goodifySet_append_false_false]
          obtain ⟨hsub_v, hlen_v, hgood_v⟩ := ih v.length (by simp [v]) v rfl
          refine ⟨subset_descentSet_append_of_length_notMem hsub_v hlen_v, fun hmem ↦ ?_, ?_⟩
          · have hb := (mem_descentSet_iff.mp (hsub_v hmem)).1
            simp at hmem hb
          · rw [binaryMove_append_of_length_notMem hsub_v hlen_v,
              isGoodBinary_append_false_false_iff]
            exact hgood_v
        · let v := u₀ ++ [b₀]
          let w := v ++ [true]
          have hdl1 : (u₀ ++ [b₀, true, false]).dropLast = w := by
            rw [show u₀ ++ [b₀, true, false] = w ++ [false] by simp [w, v], List.dropLast_concat]
          have hdl2 : w.dropLast = v := by
            rw [show w = v ++ [true] from rfl, List.dropLast_concat]
          have hs_vw : u₀ ++ [b₀, true, false] = v ++ [true, false] := by simp [v]
          obtain ⟨hsub_w, hlen_w, hgood_w⟩ := ih w.length (by simp [w, v]) w rfl
          by_cases hgood_wf : IsGoodBinary (binaryMove w (goodifySet w) ++ [false])
          · have hgs : goodifySet (u₀ ++ [b₀, true, false]) = goodifySet w := by
              conv_lhs => rw [goodifySet]
              simp [hdl1, hgood_wf]
            rw [hgs, show u₀ ++ [b₀, true, false] = w ++ [false] by simp [w, v]]
            refine ⟨subset_descentSet_append_of_length_notMem hsub_w hlen_w, fun hmem ↦ ?_, ?_⟩
            · have hb := (mem_descentSet_iff.mp (hsub_w hmem)).1
              simp at hmem hb
            · rwa [binaryMove_append_of_length_notMem hsub_w hlen_w]
          · have hs_unfold : goodifySet (u₀ ++ [b₀, true, false]) =
                if b₀ = false then insert (v.length + 1) (goodifySet (v ++ [false]))
                else insert (v.length + 1) (goodifySet v) := by
              conv_lhs => rw [goodifySet]
              have hs_len : ¬ (u₀ ++ [b₀, true, false]).length ≤ 2 := by simp
              have hs1 : (u₀ ++ [b₀, true, false])[(u₀ ++ [b₀, true, false]).length - 1]? =
                  some false := by
                rw [show u₀ ++ [b₀, true, false] = (u₀ ++ [b₀, true]) ++ [false] by simp]; simp
              have hs2 : (u₀ ++ [b₀, true, false])[(u₀ ++ [b₀, true, false]).length - 2]? =
                  some true := by
                rw [show u₀ ++ [b₀, true, false] = (u₀ ++ [b₀]) ++ [true, false] by simp]
                rw [List.getElem?_append_right (by simp)]; simp
              have hs3 : (u₀ ++ [b₀, true, false])[(u₀ ++ [b₀, true, false]).length - 3]? =
                  some b₀ := by simp
              have hsl : (u₀ ++ [b₀, true, false]).length - 1 = v.length + 1 := by simp [v]
              rw [hs1, hs2, hs3, hsl, hdl1, hdl2]
              simp only [hs_len, hgood_wf, ↓reduceIte, Option.some.injEq, Bool.false_eq_true,
                Bool.true_eq_false]
            cases b₀
            · simp only [↓reduceIte] at hs_unfold
              rw [hs_unfold, hs_vw]
              obtain ⟨hsub_vf, _, hgood_vf⟩ :=
                ih (v ++ [false]).length (by simp [v]) (v ++ [false]) rfl
              have hlen_vf : v.length ∉ goodifySet (v ++ [false]) := by
                have heq_vf : v ++ [false] = u₀ ++ [false, false] := by simp [v]
                rw [heq_vf, goodifySet_append_false_false]
                obtain ⟨hsub_u₀, -, -⟩ := ih u₀.length (by simp) u₀ rfl
                intro hmem
                have hb := (mem_descentSet_iff.mp (hsub_u₀ hmem)).1
                have hvlen : v.length = u₀.length + 1 := by simp [v]
                omega
              refine ⟨insert_subset_descentSet_append_true_false hsub_vf hlen_vf, fun hmem ↦ ?_,
                ?_⟩
              · rcases Finset.mem_insert.mp hmem with heq | ha
                · simp at heq
                · have hb := (mem_descentSet_iff.mp (hsub_vf ha)).1; simp at ha hb
              · rw [binaryMove_append_true_false_insert hsub_vf hlen_vf,
                  isGoodBinary_append_true_iff]
                exact hgood_vf
            · simp only [Bool.true_eq_false, ↓reduceIte] at hs_unfold
              rw [hs_unfold, hs_vw]
              obtain ⟨hsub_v, hlen_v, hgood_v⟩ := ih v.length (by simp [v]) v rfl
              have hsub_vf : goodifySet v ⊆ descentSet (v ++ [false]) :=
                subset_descentSet_append_of_length_notMem hsub_v hlen_v
              have hbm_w : binaryMove w (goodifySet w) = binaryMove v (goodifySet v) ++ [true] := by
                rw [goodifySet_append_true v]
                exact binaryMove_append_of_length_notMem hsub_v hlen_v
              have hpred_notMem : u₀.length ∉ goodifySet v := fun ha ↦ by
                have hf := getElem?_false_of_mem_descentSet_of_lt (hsub_v ha) (by simp [v])
                simp [v] at hf
              let t := binaryMove v (goodifySet v)
              have ht_last : t[t.length - 1]? = some true := by
                have hg := getElem?_binaryMove v (goodifySet v) (by simp [v] : u₀.length < v.length)
                have hv_len : v.length = u₀.length + 1 := by simp [v]
                have hlen_v' : u₀.length + 1 ∉ goodifySet v := hv_len ▸ hlen_v
                have ht_len : t.length - 1 = u₀.length := by simp [t, hv_len]
                have hv_get : v[u₀.length]? = some true := by simp [v]
                rw [ht_len, hg]
                simp only [hlen_v', hpred_notMem, and_false, ↓reduceIte, hv_get, Option.getD_some]
              have hbad_tf : ¬ IsGoodBinary (t ++ [true, false]) := fun hg ↦
                hgood_wf (by rw [hbm_w]; simpa [t] using hg)
              have hgood_tf0 : IsGoodBinary (t ++ [false]) :=
                isGoodBinary_append_false_of_not_append_true_false hgood_v ht_last hbad_tf
              refine ⟨insert_subset_descentSet_append_true_false hsub_vf hlen_v, fun hmem ↦ ?_,
                ?_⟩
              · rcases Finset.mem_insert.mp hmem with heq | ha
                · simp at heq
                · have hb := (mem_descentSet_iff.mp (hsub_v ha)).1; simp at ha hb
              · rw [binaryMove_append_true_false_insert hsub_vf hlen_v,
                  binaryMove_append_of_length_notMem hsub_v hlen_v, isGoodBinary_append_true_iff]
                exact hgood_tf0
      · -- b₂ = true: s = w ++ [true] where w = u₀ ++ [b₀, b₁]
        let w := u₀ ++ [b₀, b₁]
        have hs_eq : u₀ ++ [b₀, b₁, true] = w ++ [true] := by simp [w]
        rw [hs_eq, goodifySet_append_true]
        obtain ⟨hsub_w, hlen_w, hgood_w⟩ := ih w.length (by simp [w]) w rfl
        refine ⟨subset_descentSet_append_of_length_notMem hsub_w hlen_w, fun hmem ↦ ?_, ?_⟩
        · have hb := (mem_descentSet_iff.mp (hsub_w hmem)).1
          simp at hmem hb
        · rw [binaryMove_append_of_length_notMem hsub_w hlen_w, isGoodBinary_append_true_iff]
          exact hgood_w

/-- `goodifySet s` is always a subset of `descentSet s` (`I(s) ⊆ F(s)`). -/
theorem goodifySet_subset_descentSet (s : List Bool) :
    goodifySet s ⊆ descentSet s :=
  (goodifySet_spec s).1

/-- The final index `s.length` never belongs to `goodifySet s` (`|s| ∉ I(s)`). -/
theorem length_notMem_goodifySet (s : List Bool) :
    s.length ∉ goodifySet s :=
  (goodifySet_spec s).2.1

/-- If `s = v ++ [false, false]` ends in `00`, then `|s| - 1 ∉ goodifySet s`. -/
theorem pred_length_notMem_goodifySet_of_append_false_false (v : List Bool) :
    (v ++ [false, false]).length - 1 ∉ goodifySet (v ++ [false, false]) := by
  rw [goodifySet_append_false_false]
  intro hmem
  have hb := (mem_descentSet_iff.mp (goodifySet_subset_descentSet v hmem)).1
  simp at hb

/-- Applying `binaryMove` with `goodifySet s` always produces a good binary string
(`G(s, I(s))` is good). -/
theorem isGoodBinary_binaryMove_goodifySet (s : List Bool) :
    IsGoodBinary (binaryMove s (goodifySet s)) :=
  (goodifySet_spec s).2.2

/-- For every binary string `s`, there exists a subset `I ⊆ descentSet s` such that
`binaryMove s I` is good. -/
theorem exists_subset_descentSet_isGoodBinary (s : List Bool) :
    ∃ I ⊆ descentSet s, IsGoodBinary (binaryMove s I) :=
  ⟨goodifySet s, goodifySet_subset_descentSet s, isGoodBinary_binaryMove_goodifySet s⟩

/-! ### Badness of nonempty interior moves (`\label{main2}` proof) and counterexample -/

private lemma getElem?_binaryMove_of_mem {u : List Bool} {T : Finset ℕ} {k : ℕ}
    (hk1 : 1 ≤ k) (hku : k ≤ u.length) (hkT : k ∈ T) :
    (binaryMove u T)[k - 1]? = some false := by
  have hg := getElem?_binaryMove u T (idx := k - 1) (by omega)
  simpa [show k - 1 + 1 = k by omega, hkT] using hg

private lemma getElem?_binaryMove_of_pred_mem {u : List Bool} {T : Finset ℕ}
    (hT : T ⊆ descentSet u) {k : ℕ} (hk2 : 2 ≤ k) (hku : k ≤ u.length) (hpred : k - 1 ∈ T) :
    (binaryMove u T)[k - 1]? = some true := by
  have hknot : k ∉ T := fun hkT ↦ by
    have hsucc := not_mem_descentSet_succ (hT hpred)
    rw [show k - 1 + 1 = k by omega] at hsucc
    exact hsucc (hT hkT)
  have hg := getElem?_binaryMove u T (idx := k - 1) (by omega)
  simpa [show k - 1 + 1 = k by omega, hknot, hpred, show 1 ≤ k - 1 by omega] using hg

private lemma getElem?_binaryMove_of_notMem {u : List Bool} {T : Finset ℕ} {k : ℕ}
    (hk1 : 1 ≤ k) (hku : k ≤ u.length) (hk : k ∉ T) (hpred : k - 1 ∉ T) :
    (binaryMove u T)[k - 1]? = u[k - 1]? := by
  have hlt : k - 1 < u.length := by omega
  have hg := getElem?_binaryMove u T hlt
  rw [List.getElem?_eq_getElem hlt] at hg ⊢
  simpa [show k - 1 + 1 = k by omega, hk, hpred] using hg

/-- If `u` is a good binary string and `T ⊆ descentSet u` is nonempty with `u.length ∉ T`, then
`binaryMove u T` is not good (`H(G(u, T)) ≠ ∞`). -/
theorem not_isGoodBinary_binaryMove_of_nonempty {u : List Bool} {T : Finset ℕ}
    (hu : IsGoodBinary u) (hT : T ⊆ descentSet u) (hne : T.Nonempty) (hlen : u.length ∉ T) :
    ¬ IsGoodBinary (binaryMove u T) := by
  classical
  have hT_bounds : ∀ {x : ℕ}, x ∈ T → 1 ≤ x ∧ x < u.length :=
    fun hx ↦ lt_length_of_mem_of_subset_descentSet hT hlen hx
  let t := binaryMove u T
  let m := T.max' hne
  have hmT : m ∈ T := T.max'_mem hne
  obtain ⟨hm1, hmlt⟩ := hT_bounds hmT
  have hum_true : u[m - 1]? = some true := getElem?_true_of_mem_descentSet (hT hmT)
  have hum_false : u[m]? = some false := getElem?_false_of_mem_descentSet_of_lt (hT hmT) hmlt
  have hgt_notMem : ∀ {x : ℕ}, m < x → x ∉ T := fun {x} hmx hxT ↦ by
    have := T.le_max' x hxT; omega
  obtain ⟨qm, hqm⟩ := exists_isBitBlock_of_left false (s := u) (p := m + 1) (by omega) (by omega)
    (by simpa using hum_false) (.inr (by rw [show m + 1 - 2 = m - 1 by omega, hum_true]; decide))
  have hqm_bounds : m + 1 ≤ qm ∧ qm ≤ u.length := by
    rw [isBitBlock_def] at hqm; exact ⟨hqm.2.1, hqm.2.2.1⟩
  by_cases hodd_m : Odd (qm - m)
  · let S := T.filter fun j ↦
      ∃ q ∈ Finset.Icc (j + 1) u.length, IsZeroBlock u (j + 1) q ∧ Odd (q - j)
    have hmS : m ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨hmT, qm, hqm_bounds, hqm, hodd_m⟩
    let j₀ := S.min' ⟨m, hmS⟩
    have hj₀S : j₀ ∈ T ∧
        ∃ q ∈ Finset.Icc (j₀ + 1) u.length, IsZeroBlock u (j₀ + 1) q ∧ Odd (q - j₀) := by
      have hmem : j₀ ∈ S := S.min'_mem ⟨m, hmS⟩
      simpa only [S, Finset.mem_filter] using hmem
    have hj₀T : j₀ ∈ T := hj₀S.1
    obtain ⟨hj₀1, hj₀lt⟩ := hT_bounds hj₀T
    obtain ⟨q₀, _, hq₀, ho0⟩ := hj₀S.2
    have huj₀_true : u[j₀ - 1]? = some true := getElem?_true_of_mem_descentSet (hT hj₀T)
    have huj₀_false : u[j₀]? = some false :=
      getElem?_false_of_mem_descentSet_of_lt (hT hj₀T) hj₀lt
    obtain ⟨p₀, hp₀⟩ := exists_isBitBlock_of_right true (s := u) hj₀1 (by omega) huj₀_true
      (.inr (by rw [huj₀_false]; decide))
    have hnot_odd1 : ¬ Odd (j₀ + 1 - p₀) := fun ho1 ↦
      isGoodBinary_iff_forall_blocks.mp hu p₀ j₀ q₀ hp₀ hq₀ ⟨ho1, ho0⟩
    rw [isBitBlock_def] at hp₀
    have hp₀1 : 1 ≤ p₀ := hp₀.1
    have hp₀_le : p₀ ≤ j₀ := hp₀.2.1
    obtain ⟨r1, hr1⟩ := Nat.not_odd_iff_even.mp hnot_odd1
    have hp₀_lt : p₀ ≤ j₀ - 1 := by omega
    have hodd_p₀ : Odd (j₀ - p₀) := ⟨r1 - 1, by omega⟩
    have hrange_notMem : ∀ {r : ℕ}, p₀ ≤ r → r ≤ j₀ - 1 → r ∉ T := fun {r} hr1' hr2' hrT ↦ by
      have hrf := getElem?_false_of_mem_descentSet_of_lt (hT hrT) (by omega)
      have hrt := hp₀.2.2.2.1 (r + 1) (by omega) (by omega)
      simp [hrf] at hrt
    have hp₀_pred_notMem : p₀ - 1 ∉ T := fun hrT ↦ by
      rcases eq_or_lt_of_le hp₀1 with rfl | hp₀2
      · have := (hT_bounds hrT).1; omega
      · have hrt := getElem?_true_of_mem_descentSet (hT hrT)
        exact (hp₀.2.2.2.2.1.resolve_left (by omega))
          (by simpa [show p₀ - 1 - 1 = p₀ - 2 by omega] using hrt)
    have hp₀_sub2_notMem : p₀ - 2 ∉ T := fun hrT ↦ by
      have hr1' := (hT_bounds hrT).1
      have hp₀3 : 3 ≤ p₀ := by omega
      have hrt := getElem?_true_of_mem_descentSet (hT hrT)
      have hrf := getElem?_false_of_mem_descentSet_of_lt (hT hrT) (by omega)
      have hup₀ : u[p₀ - 1]? = some true := hp₀.2.2.2.1 p₀ le_rfl hp₀_le
      have h0_single : IsZeroBlock u (p₀ - 2 + 1) (p₀ - 1) := by
        refine ⟨by omega, by omega, by omega, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
        · obtain rfl : k = p₀ - 1 := by omega
          simpa [show p₀ - 1 - 1 = p₀ - 2 by omega] using hrf
        · rw [show p₀ - 2 + 1 - 2 = p₀ - 2 - 1 by omega, hrt]; decide
        · rw [hup₀]; decide
      have hmemS : p₀ - 2 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨hrT, p₀ - 1, ⟨by omega, by omega⟩, h0_single,
          by rw [show p₀ - 1 - (p₀ - 2) = 1 by omega]; decide⟩
      have := S.min'_le (p₀ - 2) hmemS
      omega
    have h1_t : IsOneBlock t p₀ (j₀ - 1) := by
      refine ⟨hp₀1, hp₀_lt, by simp [t]; omega, fun k hk1 hk2 ↦ ?_, ?_, .inr ?_⟩
      · have hknot : k ∉ T := hrange_notMem hk1 hk2
        have hprednot : k - 1 ∉ T := by
          rcases eq_or_lt_of_le hk1 with rfl | hkgt
          · exact hp₀_pred_notMem
          · exact hrange_notMem (by omega) (by omega)
        rw [getElem?_binaryMove_of_notMem (by omega) (by omega) hknot hprednot]
        exact hp₀.2.2.2.1 k hk1 (by omega)
      · rcases eq_or_lt_of_le hp₀1 with rfl | hp₀2
        · exact .inl rfl
        · right
          rw [show p₀ - 2 = (p₀ - 1) - 1 by omega,
            getElem?_binaryMove_of_notMem (k := p₀ - 1) (by omega) (by omega)
              hp₀_pred_notMem
              (by simpa [show p₀ - 1 - 1 = p₀ - 2 by omega] using hp₀_sub2_notMem)]
          simpa [show p₀ - 1 - 1 = p₀ - 2 by omega] using hp₀.2.2.2.2.1.resolve_left (by omega)
      · rw [getElem?_binaryMove_of_mem hj₀1 (by omega) hj₀T]; decide
    have h0_t : IsZeroBlock t (j₀ - 1 + 1) j₀ := by
      have hj₀_eq : j₀ - 1 + 1 = j₀ := by omega
      rw [hj₀_eq]
      refine ⟨hj₀1, le_rfl, by simp [t]; omega, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
      · obtain rfl : k = j₀ := by omega
        exact getElem?_binaryMove_of_mem hj₀1 (by omega) hj₀T
      · have ht_prev : t[j₀ - 2]? = some true := by
          simpa [show j₀ - 1 - 1 = j₀ - 2 by omega] using h1_t.2.2.2.1 (j₀ - 1) hp₀_lt le_rfl
        rw [ht_prev]; decide
      · have ht_next : t[j₀]? = some true := by
          simpa using getElem?_binaryMove_of_pred_mem hT (k := j₀ + 1) (by omega) (by omega)
            (by simpa using hj₀T)
        rw [ht_next]; decide
    intro hgood_t
    exact isGoodBinary_iff_forall_blocks.mp hgood_t p₀ (j₀ - 1) j₀ h1_t h0_t
      ⟨by simpa [show j₀ - 1 + 1 - p₀ = j₀ - p₀ by omega] using hodd_p₀,
        by rw [show j₀ - (j₀ - 1) = 1 by omega]; decide⟩
  · obtain ⟨r0, hr0⟩ := Nat.not_odd_iff_even.mp hodd_m
    have hqm_ge : m + 2 ≤ qm := by omega
    have hodd_qm : Odd (qm - (m + 1)) := ⟨r0 - 1, by omega⟩
    rw [isBitBlock_def] at hqm
    have h1_t : IsOneBlock t (m + 1) (m + 1) := by
      refine ⟨by omega, le_rfl, by simp [t]; omega, fun k hk1 hk2 ↦ ?_, .inr ?_, .inr ?_⟩
      · obtain rfl : k = m + 1 := by omega
        exact getElem?_binaryMove_of_pred_mem hT (by omega) (by omega) (by simpa using hmT)
      · rw [show m + 1 - 2 = m - 1 by omega, getElem?_binaryMove_of_mem hm1 (by omega) hmT]
        decide
      · rw [show m + 1 = (m + 2) - 1 by omega,
          getElem?_binaryMove_of_notMem (k := m + 2) (by omega) (by omega)
            (hgt_notMem (by omega)) (hgt_notMem (by omega)),
          hqm.2.2.2.1 (m + 2) (by omega) hqm_ge]
        decide
    have h0_t : IsZeroBlock t (m + 2) qm := by
      refine ⟨by omega, hqm_ge, by simp [t]; omega, fun k hk1 hk2 ↦ ?_, .inr ?_, ?_⟩
      · rw [getElem?_binaryMove_of_notMem (by omega) (by omega)
          (hgt_notMem (by omega)) (hgt_notMem (by omega))]
        exact hqm.2.2.2.1 k (by omega) hk2
      · have ht_m : t[m]? = some true := by
          simpa using getElem?_binaryMove_of_pred_mem hT (k := m + 1) (by omega) (by omega)
            (by simpa using hmT)
        rw [show m + 2 - 2 = m by omega, ht_m]; decide
      · rcases eq_or_lt_of_le hqm.2.2.1 with rfl | hqmlt
        · exact .inl (by simp [t])
        · right
          rw [show qm = (qm + 1) - 1 by omega,
            getElem?_binaryMove_of_notMem (k := qm + 1) (by omega) (by omega)
              (hgt_notMem (by omega)) (hgt_notMem (by omega))]
          simpa using hqm.2.2.2.2.2.resolve_left hqmlt.ne
    intro hgood_t
    exact isGoodBinary_iff_forall_blocks.mp hgood_t (m + 1) (m + 1) qm h1_t h0_t
      ⟨⟨0, by omega⟩, hodd_qm⟩

/-- Suffix form of interior-move badness: for `s = u ++ [false]` with `IsGoodBinary u` and nonempty
`T ⊆ descentSet (u ++ [false])` satisfying `u.length ∉ T`, the prefix
`binarySubword (binaryMove (u ++ [false]) T) 1 u.length` (`t_{1:|s|-1}`) is not good. -/
theorem not_isGoodBinary_dropLast_binaryMove {u : List Bool} {T : Finset ℕ}
    (hu : IsGoodBinary u) (hT : T ⊆ descentSet (u ++ [false])) (hne : T.Nonempty)
    (hlen : u.length ∉ T) :
    ¬ IsGoodBinary (binarySubword (binaryMove (u ++ [false]) T) 1 u.length) := by
  have hTu : T ⊆ descentSet u := subset_descentSet_of_append_false hT hlen
  rw [binaryMove_append_of_length_notMem hTu hlen]
  have hsub : binarySubword (binaryMove u T ++ [false]) 1 u.length = binaryMove u T := by
    simpa [List.dropLast_concat] using binarySubword_one_pred_length (binaryMove u T ++ [false])
  rw [hsub]
  exact not_isGoodBinary_binaryMove_of_nonempty hu hTu hne hlen

/-- Concrete length-`8` counterexample (`s = 11011010`, `T = {2, 5}`) showing that under all local
hypotheses (`T ⊆ descentSet s`, `7 ∉ T`, `s_{1:7}` good, `\max(T) = 5`, and `[6, 6]` is an
odd-length `0`-block in both `s` and `s_{1:7}`), `t_{1:7} = 1011011` of `t = G(s, T)` has
`badIndex t_{1:7} = 1`, equal to neither `\max(T) + 1 = 6` nor `\max(T) - 1 = 4`, while still
satisfying `IsBadBinary t_{1:7}`. -/
theorem badIndex_counterexample_eight :
    let s : List Bool := [true, true, false, true, true, false, true, false]
    let T : Finset ℕ := {2, 5}
    let hne : T.Nonempty := ⟨2, by decide⟩
    T ⊆ descentSet s ∧
      7 ∉ T ∧
      IsGoodBinary (binarySubword s 1 7) ∧
      T.max' hne = 5 ∧
      IsZeroBlock s 6 6 ∧
      IsZeroBlock (binarySubword s 1 7) 6 6 ∧
      badIndex (binarySubword (binaryMove s T) 1 7) = (1 : WithTop ℕ) ∧
      badIndex (binarySubword (binaryMove s T) 1 7) ≠ (6 : WithTop ℕ) ∧
      badIndex (binarySubword (binaryMove s T) 1 7) ≠ (4 : WithTop ℕ) ∧
      IsBadBinary (binarySubword (binaryMove s T) 1 7) := by
  decide

end Papers.arxiv_2406_10927
