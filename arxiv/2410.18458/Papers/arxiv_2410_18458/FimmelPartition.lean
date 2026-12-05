module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "On maximal almost balanced non-overlapping codes and non-overlapping codes with restricted
   run-lengths", arXiv:2410.18458 (v1), https://arxiv.org/abs/2410.18458v1, DOI:
   https://doi.org/10.1007/s40314-024-03055-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18458.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fimmel–Stanovnik Partition Construction $\mathcal{M}_{q,n}$

Formalizes the recursive partition family $\mathcal{M}_{q,n}$ from Section 2
(`\label{construction:fimmel}`, and `\label{proposition:unique_index}`)
of Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping
codes and non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), originally
introduced in Stanovnik, Moškon, and Mraz (2024).

## Main declarations

- `Papers.arxiv_2410_18458.FimmelPartition`:
  recursive family of partitions $(L_i, R_i)$ for $1 \le i < n$ over finite alphabet `α`.
- `Papers.arxiv_2410_18458.FimmelPartition.left`,
  `Papers.arxiv_2410_18458.FimmelPartition.right`,
  `Papers.arxiv_2410_18458.FimmelPartition.levelUnion`,
  `Papers.arxiv_2410_18458.FimmelPartition.code`:
  the prefix/suffix sets $L_i, R_i$, level unions $\bigcup_{j=1}^{i-1} L_j R_{i-j}$, and the
  resulting code $C = \bigcup_{i=1}^{n-1} L_i R_{n-i}$.
- `Papers.arxiv_2410_18458.FimmelPartition.allWords` (`X` in `\label{proposition:z}`),
  `Papers.arxiv_2410_18458.FimmelPartition.no_proper_prefix_eq_proper_suffix`
  (`Proposition 2` / `\label{proposition:z}`),
  `Papers.arxiv_2410_18458.FimmelPartition.code_isNonOverlapping`
  (`Construction 3` / `\label{construction:fimmel}`),
  `Papers.arxiv_2410_18458.FimmelPartition.unique_index`
  (`Proposition 3` / `\label{proposition:unique_index}`),
  `Papers.arxiv_2410_18458.FimmelPartition.unique_split`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:preliminaries}`, L148–L169):
- `\label{construction:fimmel}` — `FimmelPartition`, `FimmelPartition.code`,
  `FimmelPartition.code_isNonOverlapping`.
- `\label{proposition:z}` — `FimmelPartition.allWords`,
  `FimmelPartition.no_proper_prefix_eq_proper_suffix`.
- `\label{proposition:unique_index}` — `FimmelPartition.unique_index`,
  `FimmelPartition.unique_split`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

section Fimmel

/-- Recursive partition data defining a code in `\mathcal{M}_{q,n}`: `(left i, right i)` partitions
the alphabet `α` (encoded as singleton lists) when `i = 1`, and partitions
`⋃_{j=1}^{i-1} left j ++ right (i - j)` when `2 ≤ i < n`. For `i = 0` or `i ≥ n`,
`left i = right i = ∅`. -/
@[ext]
structure FimmelPartition (α : Type*) [Fintype α] [DecidableEq α] (n : ℕ) where
  /-- Left part `L_i` at length `i` (nonempty for `i = 1`, empty outside `[1, n-1]`). -/
  left : ℕ → Finset (List α)
  /-- Right part `R_i` at length `i` (nonempty for `i = 1`, empty outside `[1, n-1]`). -/
  right : ℕ → Finset (List α)
  /-- `L_1` is nonempty. -/
  left_one_nonempty : (left 1).Nonempty
  /-- `R_1` is nonempty. -/
  right_one_nonempty : (right 1).Nonempty
  /-- `(L_1, R_1)` is disjoint. -/
  disjoint_one : Disjoint (left 1) (right 1)
  /-- `L_1 ∪ R_1` equals all length-1 words over `α`. -/
  union_one : left 1 ∪ right 1 = List.wordsOfLength α 1
  /-- For `2 ≤ i < n`, `(L_i, R_i)` is disjoint. -/
  disjoint_step : ∀ {i : ℕ}, 2 ≤ i → i < n → Disjoint (left i) (right i)
  /-- For `2 ≤ i < n`, `L_i ∪ R_i = ⋃_{j=1}^{i-1} L_j R_{i-j}`. -/
  union_step : ∀ {i : ℕ}, 2 ≤ i → i < n →
    left i ∪ right i = (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (left j) (right (i - j))
  /-- Outside `[1, n-1]`, both `L_i` and `R_i` are empty. -/
  outside_empty : ∀ {i : ℕ}, (i = 0 ∨ n ≤ i) → left i = ∅ ∧ right i = ∅

namespace FimmelPartition

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (P : FimmelPartition α n)

/-- Union of concatenations `⋃_{j=1}^{i-1} L_j R_{i-j}` at length `i`. -/
def levelUnion (i : ℕ) : Finset (List α) :=
  (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (P.left j) (P.right (i - j))

lemma levelUnion_def (i : ℕ) :
    P.levelUnion i =
      (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordMul (P.left j) (P.right (i - j)) := by rfl

@[simp, grind =] lemma mem_levelUnion_iff {i : ℕ} {w : List α} :
    w ∈ P.levelUnion i ↔ ∃ j ∈ Finset.Icc 1 (i - 1), w ∈ wordMul (P.left j) (P.right (i - j)) := by
  rw [levelUnion_def, Finset.mem_biUnion]

/-- The non-overlapping code `C = ⋃_{i=1}^{n-1} L_i R_{n-i}` generated by `P`. -/
def code : Finset (List α) := P.levelUnion n

lemma code_def : P.code = P.levelUnion n := by rfl

@[simp, grind =] lemma mem_code_iff {w : List α} :
    w ∈ P.code ↔ ∃ i ∈ Finset.Icc 1 (n - 1), w ∈ wordMul (P.left i) (P.right (n - i)) := by
  rw [code_def, mem_levelUnion_iff]

/-- The combined set `X = (⋃_{i=1}^{n-1} (L_i ∪ R_i)) ∪ C` of all intermediate partition words and
codewords of `P`. -/
def allWords : Finset (List α) :=
  (Finset.Icc 1 (n - 1)).biUnion (fun i ↦ P.left i ∪ P.right i) ∪ P.code

lemma allWords_def :
    P.allWords = (Finset.Icc 1 (n - 1)).biUnion (fun i ↦ P.left i ∪ P.right i) ∪ P.code := by rfl

lemma mem_allWords_iff {w : List α} :
    w ∈ P.allWords ↔ (∃ i ∈ Finset.Icc 1 (n - 1), w ∈ P.left i ∨ w ∈ P.right i) ∨ w ∈ P.code := by
  simp [allWords_def]

/-- Every word in `P.left i ∪ P.right i` has exact length `i`. -/
lemma length_of_mem_left_or_right {i : ℕ} {w : List α} (hw : w ∈ P.left i ∪ P.right i) :
    w.length = i := by
  induction i using Nat.strongRecOn generalizing w with
  | ind i ih =>
    by_cases hi0 : i = 0 ∨ n ≤ i
    · have hem := P.outside_empty hi0
      simp [hem.1, hem.2] at hw
    · push Not at hi0
      rcases hi0 with ⟨hi_pos, hi_lt⟩
      by_cases hi1 : i = 1
      · subst hi1
        rw [P.union_one, List.mem_wordsOfLength] at hw
        exact hw
      · have hi2 : 2 ≤ i := by omega
        rw [P.union_step hi2 hi_lt, Finset.mem_biUnion] at hw
        rcases hw with ⟨j, hj, hmul⟩
        rw [Finset.mem_Icc] at hj
        rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
        have hlen_u : u.length = j := ih j (by omega) (Finset.mem_union_left _ hu)
        have hlen_v : v.length = i - j := ih (i - j) (by omega) (Finset.mem_union_right _ hv)
        simp only [List.length_append, hlen_u, hlen_v]
        omega

lemma length_of_mem_left {i : ℕ} {w : List α} (hw : w ∈ P.left i) : w.length = i :=
  P.length_of_mem_left_or_right (Finset.mem_union_left _ hw)

lemma length_of_mem_right {i : ℕ} {w : List α} (hw : w ∈ P.right i) : w.length = i :=
  P.length_of_mem_left_or_right (Finset.mem_union_right _ hw)

lemma length_of_mem_levelUnion {i : ℕ} {w : List α} (hw : w ∈ P.levelUnion i) :
    w.length = i := by
  rcases P.mem_levelUnion_iff.mp hw with ⟨j, hj, hmul⟩
  rw [Finset.mem_Icc] at hj
  rcases mem_wordMul.mp hmul with ⟨u, hu, v, hv, rfl⟩
  rw [List.length_append, P.length_of_mem_left hu, P.length_of_mem_right hv]
  omega

lemma length_of_mem_code {w : List α} (hw : w ∈ P.code) : w.length = n :=
  P.length_of_mem_levelUnion hw

lemma disjoint_left_right (i : ℕ) : Disjoint (P.left i) (P.right i) := by
  by_cases hi0 : i = 0 ∨ n ≤ i
  · rw [(P.outside_empty hi0).1]; exact Finset.disjoint_empty_left _
  · push Not at hi0
    by_cases hi1 : i = 1
    · subst hi1; exact P.disjoint_one
    · exact P.disjoint_step (by omega) hi0.2

/-- Structural disjointness of `L_i` and `R_i` for words: no word is in both `L_i` and `R_j`. -/
lemma not_mem_left_and_right {i j : ℕ} {w : List α} (hl : w ∈ P.left i) (hr : w ∈ P.right j) :
    False := by
  have hi : w.length = i := P.length_of_mem_left hl
  have hj : w.length = j := P.length_of_mem_right hr
  subst hi hj
  exact Finset.disjoint_left.mp (P.disjoint_left_right w.length) hl hr

/-- Every word in `P.allWords` of length `≥ 2` decomposes as `u₁ ++ u₂` with `u₁ ∈ P.left a`
and `u₂ ∈ P.right b` for some `1 ≤ a`, `1 ≤ b`. -/
private lemma prefix_mem_allWords_decomp {u : List α} (hu : u ∈ P.allWords) (hu2 : 2 ≤ u.length) :
    ∃ a b : ℕ, ∃ u₁ u₂ : List α,
      1 ≤ a ∧ 1 ≤ b ∧ u₁ ∈ P.left a ∧ u₂ ∈ P.right b ∧ u₁ ++ u₂ = u := by
  rw [mem_allWords_iff] at hu
  rcases hu with ⟨i, hi, hu_lr⟩ | hu_c
  · rw [Finset.mem_Icc] at hi
    have hi2 : 2 ≤ i := by
      have hlen : u.length = i := P.length_of_mem_left_or_right (by
        rcases hu_lr with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h)
      omega
    have hmem : u ∈ P.left i ∪ P.right i := by
      rcases hu_lr with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    rw [P.union_step hi2 (by omega), Finset.mem_biUnion] at hmem
    rcases hmem with ⟨j, hj, hmul⟩
    rw [Finset.mem_Icc] at hj
    rcases mem_wordMul.mp hmul with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨j, i - j, u₁, u₂, hj.1, by omega, hu₁, hu₂, rfl⟩
  · rcases P.mem_code_iff.mp hu_c with ⟨i, hi, hmul⟩
    rw [Finset.mem_Icc] at hi
    rcases mem_wordMul.mp hmul with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨i, n - i, u₁, u₂, hi.1, by omega, hu₁, hu₂, rfl⟩

private lemma left_mem_allWords {a : ℕ} {w : List α} (hw : w ∈ P.left a) :
    w ∈ P.allWords := by
  by_cases ha0 : a = 0 ∨ n ≤ a
  · rw [(P.outside_empty ha0).1] at hw; simp at hw
  · push Not at ha0
    exact (P.mem_allWords_iff).mpr (Or.inl ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inl hw⟩)

private lemma right_mem_allWords {b : ℕ} {w : List α} (hw : w ∈ P.right b) :
    w ∈ P.allWords := by
  by_cases hb0 : b = 0 ∨ n ≤ b
  · rw [(P.outside_empty hb0).2] at hw; simp at hw
  · push Not at hb0
    exact (P.mem_allWords_iff).mpr (Or.inl ⟨b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr hw⟩)

omit [Fintype α] [DecidableEq α] in
private lemma eq_of_append_eq_of_length_eq {x y a b : List α} (h : x ++ y = a ++ b)
    (hlen : x.length = a.length) : x = a ∧ y = b := by
  have hx : x = a := by
    have h1 := congrArg (List.take x.length) h
    rw [List.take_left, hlen, List.take_left] at h1
    exact h1
  subst hx
  exact ⟨rfl, List.append_cancel_left h⟩

/-- For `X = (⋃_{i=1}^{n-1} (L_i ∪ R_i)) ∪ C`, no nonempty proper prefix of a word in `X` occurs
as a proper suffix of any word in `X`. -/
theorem no_proper_prefix_eq_proper_suffix :
    ∀ p u v : List α,
      u ∈ P.allWords → v ∈ P.allWords →
      p ≠ [] → p.length < u.length → p.length < v.length →
      p <+: u → p <:+ v → False := by
  intro p u v hu hv hp_ne hpu hpv hpref hsuff
  suffices h : ∀ kp : ℕ, ∀ m : ℕ, ∀ p u v : List α,
      p.length = kp → u.length + v.length = m →
      u ∈ P.allWords → v ∈ P.allWords →
      p ≠ [] → p.length < u.length → p.length < v.length →
      p <+: u → p <:+ v → False from
    h p.length (u.length + v.length) p u v rfl rfl hu hv hp_ne hpu hpv hpref hsuff
  clear p u v hu hv hp_ne hpu hpv hpref hsuff
  intro kp
  induction kp using Nat.strongRecOn with
  | ind kp ih_p =>
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih_m =>
      intro p u v rfl rfl hu hv hp_ne hpu hpv hpref hsuff
      have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
      have hu2 : 2 ≤ u.length := by omega
      have hv2 : 2 ≤ v.length := by omega
      obtain ⟨a, b, u₁, u₂, _, _, hu₁, hu₂, rfl⟩ := P.prefix_mem_allWords_decomp hu hu2
      obtain ⟨c, d, v₁, v₂, _, _, hv₁, hv₂, rfl⟩ := P.prefix_mem_allWords_decomp hv hv2
      have hu₁_len : 0 < u₁.length := by
        rw [P.length_of_mem_left hu₁]; assumption
      have hu₂_len : 0 < u₂.length := by
        rw [P.length_of_mem_right hu₂]; assumption
      have hv₁_len : 0 < v₁.length := by
        rw [P.length_of_mem_left hv₁]; assumption
      have hv₂_len : 0 < v₂.length := by
        rw [P.length_of_mem_right hv₂]; assumption
      simp only [List.length_append] at hpu hpv
      -- Prefix reduction on `u = u₁ ++ u₂`:
      rcases lt_trichotomy p.length u₁.length with hlt_u | heq_u | hgt_u
      · -- Case 1: `p` is a proper prefix of `u₁ ∈ allWords`
        have hp_u₁ : p <+: u₁ := by
          obtain ⟨r, hr⟩ := hpref
          have h1 : (u₁ ++ u₂).take p.length = p := by rw [← hr, List.take_left]
          rw [List.take_append_of_le_length hlt_u.le] at h1
          exact h1 ▸ List.take_prefix p.length u₁
        exact ih_m (u₁.length + (v₁ ++ v₂).length) (by simp only [List.length_append]; omega)
          p u₁ (v₁ ++ v₂) rfl rfl (P.left_mem_allWords hu₁) hv hp_ne hlt_u
          (by simp only [List.length_append]; omega) hp_u₁ hsuff
      · -- Check suffix reduction on `v = v₁ ++ v₂`:
        rcases lt_trichotomy p.length v₂.length with hlt_v | heq_v | hgt_v
        · -- Case 1': `p` is a proper suffix of `v₂ ∈ allWords`
          have hp_v₂ : p <:+ v₂ := by
            obtain ⟨l, hl⟩ := hsuff
            have hl_len : l.length = (v₁ ++ v₂).length - p.length := by
              have hlen_hl := congrArg List.length hl
              simp only [List.length_append] at hlen_hl ⊢
              omega
            have h1 : (v₁ ++ v₂).drop l.length = p := by
              rw [← hl, List.drop_left]
            have hdrop_eq : (v₁ ++ v₂).length - p.length = v₁.length + (v₂.length - p.length) := by
              simp only [List.length_append]; omega
            rw [hl_len, hdrop_eq, ← List.drop_drop, List.drop_left] at h1
            exact h1 ▸ List.drop_suffix (v₂.length - p.length) v₂
          exact ih_m ((u₁ ++ u₂).length + v₂.length) (by simp only [List.length_append]; omega)
            p (u₁ ++ u₂) v₂ rfl rfl hu (P.right_mem_allWords hv₂) hp_ne
            (by simp only [List.length_append]; omega) hlt_v hpref hp_v₂
        · -- Case 2 × Case 2': `p = u₁ ∈ L_a` and `p = v₂ ∈ R_d`
          have hpu₁ : p = u₁ := by
            obtain ⟨r, hr⟩ := hpref
            have := congrArg (List.take p.length) hr
            rw [List.take_left, List.take_append_of_le_length heq_u.le,
              List.take_of_length_le heq_u.ge] at this
            exact this
          have hpv₂ : p = v₂ := by
            obtain ⟨l, hl⟩ := hsuff
            have hl_len : l.length = v₁.length := by
              have hlen_hl := congrArg List.length hl
              simp only [List.length_append] at hlen_hl
              omega
            exact (eq_of_append_eq_of_length_eq hl hl_len).2
          exact P.not_mem_left_and_right (hpu₁ ▸ hu₁) (hpv₂ ▸ hv₂)
        · -- Case 2 × Case 3': `p = u₁ ∈ L_a` and `p = r ++ v₂` with `r` proper suffix of `v₁ ∈ L_c`
          have hpu₁ : u₁ = p := by
            obtain ⟨t, ht⟩ := hpref
            have := congrArg (List.take p.length) ht
            rw [List.take_left, List.take_append_of_le_length heq_u.le,
              List.take_of_length_le heq_u.ge] at this
            exact this.symm
          obtain ⟨l, hl⟩ := hsuff
          have hlen_hl := congrArg List.length hl
          simp only [List.length_append] at hlen_hl
          have hl_lt : l.length < v₁.length := by omega
          have hl_pos : 0 < l.length := by omega
          let r := v₁.drop l.length
          have hr_v₁ : r <:+ v₁ := List.drop_suffix l.length v₁
          have hr_len : r.length = p.length - v₂.length := by simp only [r, List.length_drop]; omega
          have hr_len_v₁ : r.length = v₁.length - l.length := List.length_drop
          have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hrv₂ : r ++ v₂ = p := by
            have h2 := congrArg (List.drop l.length) hl
            rw [List.drop_left, List.drop_append_of_le_length hl_lt.le] at h2
            exact h2.symm
          have hu₁_2 : 2 ≤ u₁.length := by omega
          obtain ⟨e, f, x, y, _, _, hx, hy, hxy⟩ :=
            P.prefix_mem_allWords_decomp (P.left_mem_allWords hu₁) hu₁_2
          have hx_pos : 0 < x.length := by rw [P.length_of_mem_left hx]; assumption
          have hy_pos : 0 < y.length := by rw [P.length_of_mem_right hy]; assumption
          have hxy_rv : x ++ y = r ++ v₂ := hxy.trans (hpu₁.trans hrv₂.symm)
          have hlen_xy_rv := congrArg List.length hxy_rv
          simp only [List.length_append] at hlen_xy_rv
          rcases lt_trichotomy y.length v₂.length with hy_lt | hy_eq | hy_gt
          · -- `r` proper prefix of `x ∈ L_e` and proper suffix of `v₁ ∈ L_c` (`|r| < |p|`)
            have hx_gt : r.length < x.length := by omega
            have hr_pref_x : r <+: x := by
              have h1 := congrArg (List.take r.length) hxy_rv
              rw [List.take_append_of_le_length hx_gt.le, List.take_left] at h1
              exact h1 ▸ List.take_prefix r.length x
            exact ih_p r.length (by omega) (x.length + v₁.length) r x v₁ rfl rfl
              (P.left_mem_allWords hx) (P.left_mem_allWords hv₁)
              hr_ne hx_gt (by rw [hr_len_v₁]; omega) hr_pref_x hr_v₁
          · -- `x = r`: proper prefix of `u₁ ∈ L_a` and proper suffix of `v₁ ∈ L_c` (`|x| < |p|`)
            have hxr : x = r := (eq_of_append_eq_of_length_eq hxy_rv (by omega)).1
            have hx_pref : x <+: u₁ := hxy ▸ List.prefix_append x y
            have hx_suff : x <:+ v₁ := hxr ▸ hr_v₁
            have hlen_xy := congrArg List.length hxy
            simp only [List.length_append] at hlen_xy
            have hx_lt_u₁ : x.length < u₁.length := by omega
            have hx_lt_v₁ : x.length < v₁.length := by rw [hxr, hr_len_v₁]; omega
            exact ih_p x.length (by omega) (u₁.length + v₁.length) x u₁ v₁ rfl rfl
              (P.left_mem_allWords hu₁) (P.left_mem_allWords hv₁)
              (List.ne_nil_of_length_pos hx_pos) hx_lt_u₁ hx_lt_v₁ hx_pref hx_suff
          · -- `y = mid ++ v₂`, `x ++ mid = r`: `mid` proper prefix of `y`, proper suffix of `v₁`
            let mid := y.take (y.length - v₂.length)
            have hmid_len : mid.length = y.length - v₂.length :=
              List.length_take_of_le (Nat.sub_le _ _)
            have hmid_pos : 0 < mid.length := by omega
            have hmid_lt_y : mid.length < y.length := by omega
            have hmid_pref_y : mid <+: y := List.take_prefix _ y
            have hlen_xy := congrArg List.length hxy
            simp only [List.length_append] at hlen_xy
            have hmid_suff_v₁ : mid <:+ v₁ := by
              have hxmid : x ++ mid = r := by
                have h1 := congrArg (List.take r.length) hxy_rv
                have hr_len_eq : r.length = x.length + (y.length - v₂.length) := by omega
                rw [List.take_left, hr_len_eq, List.take_append,
                  List.take_of_length_le (Nat.le_add_right _ _)] at h1
                simpa [mid] using h1
              exact (hxmid ▸ List.suffix_append x mid).trans hr_v₁
            have hmid_lt_v₁ : mid.length < v₁.length := by omega
            exact ih_p mid.length (by omega) (y.length + v₁.length) mid y v₁ rfl rfl
              (P.right_mem_allWords hy) (P.left_mem_allWords hv₁)
              (List.ne_nil_of_length_pos hmid_pos) hmid_lt_y hmid_lt_v₁ hmid_pref_y hmid_suff_v₁
      · -- Case 3: `p = u₁ ++ q` where `q` is a nonempty proper prefix of `u₂ ∈ R_b`
        have ⟨r_tail, hr_tail⟩ := hpref
        have hlen_u₁_lt : u₁.length < p.length := hgt_u
        let q := p.drop u₁.length
        have hq_len : q.length = p.length - u₁.length := List.length_drop
        have hq_pos : 0 < q.length := by omega
        have hq_ne : q ≠ [] := List.ne_nil_of_length_pos hq_pos
        have hq_lt_u₂ : q.length < u₂.length := by
          have hlen_rt := congrArg List.length hr_tail
          simp only [List.length_append] at hlen_rt ⊢
          rw [hq_len]
          omega
        have hu₁q : u₁ ++ q = p := by
          have h1 : p.take u₁.length = u₁ := by
            have := congrArg (List.take u₁.length) hr_tail
            rw [List.take_append_of_le_length hlen_u₁_lt.le, List.take_left] at this
            exact this
          simpa [q, h1] using List.take_append_drop u₁.length p
        have hq_pref_u₂ : q <+: u₂ := by
          have h1 := congrArg (List.drop u₁.length) hr_tail
          rw [List.drop_append_of_le_length hlen_u₁_lt.le, List.drop_left] at h1
          exact ⟨r_tail, h1⟩
        rcases lt_trichotomy p.length v₂.length with hlt_v | heq_v | hgt_v
        · -- Case 3 × Case 1': `p` is a proper suffix of `v₂ ∈ R_d`
          have hp_v₂ : p <:+ v₂ := by
            obtain ⟨l, hl⟩ := hsuff
            have hl_len : l.length = (v₁ ++ v₂).length - p.length := by
              have hlen_hl := congrArg List.length hl
              simp only [List.length_append] at hlen_hl ⊢
              omega
            have h1 : (v₁ ++ v₂).drop l.length = p := by
              rw [← hl, List.drop_left]
            have hdrop_eq : (v₁ ++ v₂).length - p.length = v₁.length + (v₂.length - p.length) := by
              simp only [List.length_append]; omega
            rw [hl_len, hdrop_eq, ← List.drop_drop, List.drop_left] at h1
            exact h1 ▸ List.drop_suffix (v₂.length - p.length) v₂
          exact ih_m ((u₁ ++ u₂).length + v₂.length) (by simp only [List.length_append]; omega)
            p (u₁ ++ u₂) v₂ rfl rfl hu (P.right_mem_allWords hv₂) hp_ne
            (by simp only [List.length_append]; omega) hlt_v hpref hp_v₂
        · -- Case 3 × Case 2': `p = v₂ ∈ R_d` and `p = u₁ ++ q`
          have hpv₂ : v₂ = p := by
            obtain ⟨l, hl⟩ := hsuff
            have hl_len : l.length = v₁.length := by
              have hlen_hl := congrArg List.length hl
              simp only [List.length_append] at hlen_hl
              omega
            exact (eq_of_append_eq_of_length_eq hl hl_len).2.symm
          have hv₂_2 : 2 ≤ v₂.length := by omega
          obtain ⟨e, f, x', y', _, _, hx', hy', hxy'⟩ :=
            P.prefix_mem_allWords_decomp (P.right_mem_allWords hv₂) hv₂_2
          have hx'_pos : 0 < x'.length := by rw [P.length_of_mem_left hx']; assumption
          have hy'_pos : 0 < y'.length := by rw [P.length_of_mem_right hy']; assumption
          have huq_xy : u₁ ++ q = x' ++ y' := hu₁q.trans (hpv₂.symm.trans hxy'.symm)
          rcases lt_trichotomy u₁.length x'.length with hu_lt | hu_eq | hu_gt
          · -- `x' = u₁ ++ mid`, `mid ++ y' = q`: `mid` proper prefix of `u₂`, proper suffix of `x'`
            let mid := x'.drop u₁.length
            have hmid_len : mid.length = x'.length - u₁.length := List.length_drop
            have hmid_pos : 0 < mid.length := by omega
            have hmid_lt_x' : mid.length < x'.length := by omega
            have hmid_suff_x' : mid <:+ x' := List.drop_suffix u₁.length x'
            have hmid_pref_u₂ : mid <+: u₂ := by
              have hmid_eq : q.take mid.length = mid := by
                have hdrop := congrArg (List.drop u₁.length) huq_xy
                rw [List.drop_left, List.drop_append_of_le_length hu_lt.le] at hdrop
                have h2 := congrArg (List.take mid.length) hdrop
                rw [List.take_left] at h2
                exact h2
              exact (hmid_eq ▸ List.take_prefix mid.length q).trans hq_pref_u₂
            have hlen_xy := congrArg List.length huq_xy
            simp only [List.length_append] at hlen_xy
            have hmid_lt_u₂ : mid.length < u₂.length := by omega
            exact ih_p mid.length (by omega) (u₂.length + x'.length) mid u₂ x' rfl rfl
              (P.right_mem_allWords hu₂) (P.left_mem_allWords hx')
              (List.ne_nil_of_length_pos hmid_pos) hmid_lt_u₂ hmid_lt_x' hmid_pref_u₂ hmid_suff_x'
          · -- `q = y'`: `q` is proper prefix of `u₂` and proper suffix of `v₂`
            have hqy' : q = y' := (eq_of_append_eq_of_length_eq huq_xy hu_eq).2
            have hq_suff_v₂ : q <:+ v₂ := hxy' ▸ hqy' ▸ List.suffix_append x' y'
            have hq_lt_v₂ : q.length < v₂.length := by
              have := congrArg List.length hxy'; simp only [List.length_append] at this; omega
            exact ih_p q.length (by omega) (u₂.length + v₂.length) q u₂ v₂ rfl rfl
              (P.right_mem_allWords hu₂) (P.right_mem_allWords hv₂) hq_ne hq_lt_u₂ hq_lt_v₂
              hq_pref_u₂ hq_suff_v₂
          · -- `q` proper suffix of `y'` (and `v₂`), proper prefix of `u₂` (`|q| < |p|`)
            have hlen_xy := congrArg List.length huq_xy
            simp only [List.length_append] at hlen_xy
            have hq_lt_y' : q.length < y'.length := by omega
            have hq_suff_y' : q <:+ y' := by
              have hdrop := congrArg (List.drop u₁.length) huq_xy
              have hlen_sum : x'.length + (u₁.length - x'.length) = u₁.length := by omega
              rw [List.drop_left] at hdrop
              conv_rhs at hdrop => rw [← hlen_sum]
              rw [← List.drop_drop, List.drop_left] at hdrop
              rw [hdrop]
              exact List.drop_suffix (u₁.length - x'.length) y'
            exact ih_p q.length (by omega) (u₂.length + y'.length) q u₂ y' rfl rfl
              (P.right_mem_allWords hu₂) (P.right_mem_allWords hy') hq_ne hq_lt_u₂ hq_lt_y'
              hq_pref_u₂ hq_suff_y'
        · -- Case 3 × Case 3': `p = u₁ ++ q` and `p = r ++ v₂`
          obtain ⟨l, hl⟩ := hsuff
          have hlen_hl := congrArg List.length hl
          simp only [List.length_append] at hlen_hl
          have hl_lt : l.length < v₁.length := by omega
          have hl_pos : 0 < l.length := by omega
          let r := v₁.drop l.length
          have hr_v₁ : r <:+ v₁ := List.drop_suffix l.length v₁
          have hr_len : r.length = p.length - v₂.length := by simp only [r, List.length_drop]; omega
          have hr_len_v₁ : r.length = v₁.length - l.length := List.length_drop
          have hrv₂ : r ++ v₂ = p := by
            have h2 := congrArg (List.drop l.length) hl
            rw [List.drop_left, List.drop_append_of_le_length hl_lt.le] at h2
            exact h2.symm
          have huq_rv : u₁ ++ q = r ++ v₂ := hu₁q.trans hrv₂.symm
          rcases lt_trichotomy u₁.length r.length with hur | hur | hur
          · -- `r = u₁ ++ mid`, `mid ++ v₂ = q`: `mid` proper prefix of `u₂`, proper suffix of `v₁`
            let mid := r.drop u₁.length
            have hmid_len : mid.length = r.length - u₁.length := List.length_drop
            have hmid_pos : 0 < mid.length := by omega
            have hmid_suff_v₁ : mid <:+ v₁ := (List.drop_suffix u₁.length r).trans hr_v₁
            have hmid_pref_u₂ : mid <+: u₂ := by
              have hdrop := congrArg (List.drop u₁.length) huq_rv
              rw [List.drop_left, List.drop_append_of_le_length hur.le] at hdrop
              exact List.IsPrefix.trans ⟨v₂, hdrop.symm⟩ hq_pref_u₂
            have hlen_rv := congrArg List.length huq_rv
            simp only [List.length_append] at hlen_rv
            have hmid_lt_u₂ : mid.length < u₂.length := by omega
            have hmid_lt_v₁ : mid.length < v₁.length := by omega
            exact ih_p mid.length (by omega) (u₂.length + v₁.length) mid u₂ v₁ rfl rfl
              (P.right_mem_allWords hu₂) (P.left_mem_allWords hv₁)
              (List.ne_nil_of_length_pos hmid_pos) hmid_lt_u₂ hmid_lt_v₁ hmid_pref_u₂ hmid_suff_v₁
          · -- `u₁ = r`: proper prefix of `u₁ ++ u₂` and proper suffix of `v₁` (`|u₁| < |p|`)
            have hu₁r : u₁ = r := (eq_of_append_eq_of_length_eq huq_rv hur).1
            have hu₁_pref : u₁ <+: u₁ ++ u₂ := List.prefix_append u₁ u₂
            have hu₁_suff : u₁ <:+ v₁ := hu₁r ▸ hr_v₁
            have hu₁_lt_u : u₁.length < (u₁ ++ u₂).length := by
              simp only [List.length_append]; omega
            have hu₁_lt_v₁ : u₁.length < v₁.length := by rw [hu₁r, hr_len_v₁]; omega
            exact ih_p u₁.length (by omega) ((u₁ ++ u₂).length + v₁.length) u₁ (u₁ ++ u₂) v₁ rfl rfl
              hu (P.left_mem_allWords hv₁) (List.ne_nil_of_length_pos hu₁_len)
              hu₁_lt_u hu₁_lt_v₁ hu₁_pref hu₁_suff
          · -- `u₁ = r ++ mid`, `mid ++ q = v₂`: `q` proper prefix of `u₂`, proper suffix of `v₂`
            have hlen_rv := congrArg List.length huq_rv
            simp only [List.length_append] at hlen_rv
            have hq_lt_v₂ : q.length < v₂.length := by omega
            have hq_suff_v₂ : q <:+ v₂ := by
              have hdrop := congrArg (List.drop u₁.length) huq_rv
              have hlen_sum : r.length + (u₁.length - r.length) = u₁.length := by omega
              rw [List.drop_left] at hdrop
              conv_rhs at hdrop => rw [← hlen_sum]
              rw [← List.drop_drop, List.drop_left] at hdrop
              rw [hdrop]
              exact List.drop_suffix (u₁.length - r.length) v₂
            exact ih_p q.length (by omega) (u₂.length + v₂.length) q u₂ v₂ rfl rfl
              (P.right_mem_allWords hu₂) (P.right_mem_allWords hv₂) hq_ne hq_lt_u₂ hq_lt_v₂
              hq_pref_u₂ hq_suff_v₂

/-- Every code `P.code` generated by a `FimmelPartition` is non-overlapping of block length `n`. -/
theorem code_isNonOverlapping : IsNonOverlapping n P.code := by
  rw [isNonOverlapping_iff]
  refine ⟨fun w hw ↦ P.length_of_mem_code hw, fun u hu v hv p hp_ne hp_lt hp_pref hp_suff ↦ ?_⟩
  have hu_all : u ∈ P.allWords := P.mem_allWords_iff.mpr (Or.inr hu)
  have hv_all : v ∈ P.allWords := P.mem_allWords_iff.mpr (Or.inr hv)
  have hv_lt : p.length < v.length := by
    rw [P.length_of_mem_code hu] at hp_lt
    rw [P.length_of_mem_code hv]
    exact hp_lt
  exact P.no_proper_prefix_eq_proper_suffix p u v hu_all hv_all hp_ne hp_lt hv_lt hp_pref hp_suff

/-- At every level `k`, any word `w ∈ P.levelUnion k` (and in particular any `w ∈ P.code`)
decomposes uniquely as `u ++ v` with `u ∈ P.left i` and `v ∈ P.right (k - i)` for a unique index
`i ∈ [1, k - 1]`. -/
theorem unique_levelSplit {k : ℕ} {i j : ℕ} (hi : i ∈ Finset.Icc 1 (k - 1))
    (hj : j ∈ Finset.Icc 1 (k - 1)) {u₁ v₁ u₂ v₂ : List α}
    (hu₁ : u₁ ∈ P.left i) (hv₁ : v₁ ∈ P.right (k - i))
    (hu₂ : u₂ ∈ P.left j) (hv₂ : v₂ ∈ P.right (k - j))
    (heq : u₁ ++ v₁ = u₂ ++ v₂) : i = j ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hu₁_len : u₁.length = i := P.length_of_mem_left hu₁
  have hv₁_len : v₁.length = k - i := P.length_of_mem_right hv₁
  have hu₂_len : u₂.length = j := P.length_of_mem_left hu₂
  have hv₂_len : v₂.length = k - j := P.length_of_mem_right hv₂
  rw [Finset.mem_Icc] at hi hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · -- `i < j`: then `u₂ = u₁ ++ mid` (`mid ≠ []`) and `mid ++ v₂ = v₁`, so `mid` is a proper
    -- prefix of `v₁ ∈ allWords` and a proper suffix of `u₂ ∈ allWords`!
    exfalso
    let mid := u₂.drop i
    have hmid_len : mid.length = j - i := by simp only [mid, List.length_drop, hu₂_len]
    have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmid_lt_v₁ : mid.length < v₁.length := by omega
    have hmid_lt_u₂ : mid.length < u₂.length := by omega
    have hmid_suff : mid <:+ u₂ := List.drop_suffix i u₂
    have hmid_pref : mid <+: v₁ := by
      have hdrop := congrArg (List.drop i) heq
      rw [← hu₁_len, List.drop_left, hu₁_len, List.drop_append_of_le_length (by omega)] at hdrop
      exact ⟨v₂, hdrop.symm⟩
    exact P.no_proper_prefix_eq_proper_suffix mid v₁ u₂
      (P.right_mem_allWords hv₁) (P.left_mem_allWords hu₂)
      hmid_ne hmid_lt_v₁ hmid_lt_u₂ hmid_pref hmid_suff
  · obtain ⟨rfl, rfl⟩ := eq_of_append_eq_of_length_eq heq (by omega)
    exact ⟨rfl, rfl, rfl⟩
  · -- `j < i`: symmetric
    exfalso
    let mid := u₁.drop j
    have hmid_len : mid.length = i - j := by simp only [mid, List.length_drop, hu₁_len]
    have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmid_lt_v₂ : mid.length < v₂.length := by omega
    have hmid_lt_u₁ : mid.length < u₁.length := by omega
    have hmid_suff : mid <:+ u₁ := List.drop_suffix j u₁
    have hmid_pref : mid <+: v₂ := by
      have hdrop := congrArg (List.drop j) heq.symm
      rw [← hu₂_len, List.drop_left, hu₂_len, List.drop_append_of_le_length (by omega)] at hdrop
      exact ⟨v₁, hdrop.symm⟩
    exact P.no_proper_prefix_eq_proper_suffix mid v₂ u₁
      (P.right_mem_allWords hv₂) (P.left_mem_allWords hu₁)
      hmid_ne hmid_lt_v₂ hmid_lt_u₁ hmid_pref hmid_suff

/-- For every word `w ∈ P.code`, there is a unique index `i ∈ [1, n - 1]` such that
`w ∈ wordMul (P.left i) (P.right (n - i))`. -/
theorem unique_index {w : List α} (hw : w ∈ P.code) :
    ∃! i : ℕ, i ∈ Finset.Icc 1 (n - 1) ∧ w ∈ wordMul (P.left i) (P.right (n - i)) := by
  rcases P.mem_code_iff.mp hw with ⟨i, hi, hmul⟩
  refine ⟨i, ⟨hi, hmul⟩, fun j ⟨hj, hmulj⟩ ↦ ?_⟩
  rcases mem_wordMul.mp hmul with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
  rcases mem_wordMul.mp hmulj with ⟨u₂, hu₂, v₂, hv₂, heq⟩
  exact (P.unique_levelSplit hj hi hu₂ hv₂ hu₁ hv₁ heq).1

lemma card_levelUnion {k : ℕ} :
    (P.levelUnion k).card =
      ∑ j ∈ Finset.Icc 1 (k - 1), (P.left j).card * (P.right (k - j)).card := by
  rw [levelUnion_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    refine card_wordMul_of_injOn fun u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ heq ↦ ?_
    have hsp := P.unique_levelSplit hj hj hu₁ hv₁ hu₂ hv₂ heq
    exact ⟨hsp.2.1, hsp.2.2⟩
  · intro i hi j hj hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rcases mem_wordMul.mp hwi with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases mem_wordMul.mp hwj with ⟨u₂, hu₂, v₂, hv₂, heq⟩
    exact hij (P.unique_levelSplit hi hj hu₁ hv₁ hu₂ hv₂ heq.symm).1

/-- Exact cardinality of `P.code`: `|C| = ∑_{i=1}^{n-1} |L_i| |R_{n-i}|`. -/
theorem card_code :
    P.code.card = ∑ i ∈ Finset.Icc 1 (n - 1), (P.left i).card * (P.right (n - i)).card :=
  P.card_levelUnion

lemma card_left_add_card_right_step {i : ℕ} (hi2 : 2 ≤ i) (hin : i < n) :
    (P.left i).card + (P.right i).card =
      ∑ j ∈ Finset.Icc 1 (i - 1), (P.left j).card * (P.right (i - j)).card := by
  rw [← Finset.card_union_of_disjoint (P.disjoint_left_right i), P.union_step hi2 hin,
    ← levelUnion_def, P.card_levelUnion]

end FimmelPartition

end Fimmel

end Papers.arxiv_2410_18458
