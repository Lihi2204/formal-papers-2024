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

import PaperLib.Combinatorics.Enumerative.UpperLatticePath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bilotta–Pergola–Pinzani Dyck-Path Non-Overlapping Codes

Formalizes the binary balanced and almost-balanced maximal non-overlapping code constructions
based on Dyck paths due to Bilotta, Pergola, and Pinzani from Section 2.2 of Lidija Stanovnik,
Miha Moškon, and Miha Mraz, *"On maximal almost balanced non-overlapping codes and
non-overlapping codes with restricted run-lengths"* (`arXiv:2410.18458v1`), under standard Lean
axioms:

1. **Binary Dyck word characterizations and closure properties**: prefix-dominance and count
   characterization `mem_dyckBoolWords_iff_counts`, concatenation, nesting, prefix/suffix
   completions, and unique `(i, a, b)` decomposition of `a ++ [true] ++ b ++ [false]`.
2. **Odd-length Dyck-path codes** (`bilottaOdd`): `D_{2m+1} = {1a : a ∈ D_{2m}}`, cardinality
   `catalan m`, `(2(2m+1))⁻¹`-balance, non-overlapping property, and maximality for `1 ≤ m`.
3. **Even-length Dyck-path codes** (`bilottaEven`): `D_{2m+2}` decomposed into pairwise disjoint
   slices `bilottaEvenSlice m i` minus `bilottaEvenExcluded m` for odd `m`, polarity-balance,
   exact Catalan convolution size, non-overlapping property, and maximality for all `m : ℕ`.

## Main declarations

- `Papers.arxiv_2410_18458.mem_dyckBoolWords_iff_counts`,
  `Papers.arxiv_2410_18458.nest_mem_dyckBoolWords`,
  `Papers.arxiv_2410_18458.dyck_append_true_append_false_inj`: binary Dyck word API reused by
  run-restricted Dyck constructions.
- `Papers.arxiv_2410_18458.bilottaOdd`, `Papers.arxiv_2410_18458.card_bilottaOdd`,
  `Papers.arxiv_2410_18458.bilottaOdd_isEpsBalanced`,
  `Papers.arxiv_2410_18458.bilottaOdd_isNonOverlapping`,
  `Papers.arxiv_2410_18458.bilottaOdd_isMaximal`.
- `Papers.arxiv_2410_18458.bilottaEven`, `Papers.arxiv_2410_18458.bilottaEvenSlice`,
  `Papers.arxiv_2410_18458.bilottaEvenExcluded`,
  `Papers.arxiv_2410_18458.bilottaEven_eq_sdiff`,
  `Papers.arxiv_2410_18458.disjoint_bilottaEvenSlice`,
  `Papers.arxiv_2410_18458.card_bilottaEven`, `Papers.arxiv_2410_18458.card_bilottaEven_even`,
  `Papers.arxiv_2410_18458.card_bilottaEven_odd`,
  `Papers.arxiv_2410_18458.bilottaEven_isPolarityBalanced`,
  `Papers.arxiv_2410_18458.bilottaEven_isNonOverlapping`,
  `Papers.arxiv_2410_18458.bilottaEven_isMaximal`.

## Source correspondence

Corresponds to `main.tex` (Section 2.2, L99–L123):
- Size display and balance properties (L99–L106) — `card_bilottaOdd`, `bilottaOdd_isEpsBalanced`,
  `card_bilottaEven`, `card_bilottaEven_even`, `card_bilottaEven_odd`,
  `bilottaEven_isPolarityBalanced`.
- Construction 1 (`\label{construction:bilotta}`, L108–L123) — `bilottaOdd`,
  `bilottaOdd_isNonOverlapping`, `bilottaOdd_isMaximal`, `bilottaEven`,
  `bilottaEven_isNonOverlapping`, `bilottaEven_isMaximal`.

## Formalization Notes

In the displayed size summary on L103–L104 of `main.tex`
(`arXiv:2410.18458v1`), the summation ranges are written `i ∈ [m/2]` and `i ∈ [(m+1)/2]`, where
L72 defines `[k] = {1, ..., k}`. Construction 1 on L115 and L119 explicitly unions over
`i ∈ [0, n/2]` and `i ∈ [0, (n+1)/2]`, including the `i = 0` slice `{1b0 : b ∈ D_{2m}}` of size
`C_0 C_m = C_m` (`card_bilottaEven_zero` shows `|D_2| = 1`, whereas summing over `Icc 1 0` gives
`0`). Theorems `card_bilottaEven`, `card_bilottaEven_even`, and `card_bilottaEven_odd` sum over
`Finset.Icc 0 (m / 2)` and `Finset.Icc 0 ((m + 1) / 2)` matching Construction 1 (and Proposition
13 on L545–L546).
-/

public section

namespace Papers.arxiv_2410_18458

open Finset

/-! ### Binary count, Dyck completion, and prefix excess helpers -/

private lemma count_false_replicate_true (n : ℕ) :
    (List.replicate n true).count false = 0 := by rw [List.count_replicate]; simp

private lemma count_false_cons_true (w : List Bool) :
    (true :: w).count false = w.count false := List.count_cons_of_ne (by decide)

private lemma count_true_add_count_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp <;> omega

private lemma count_U_map_ofUpperBool (w : List Bool) :
    (w.map DyckStep.ofUpperBool).count .U = w.count true := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [DyckStep.ofUpperBool_true, DyckStep.ofUpperBool_false, ih]

private lemma count_D_map_ofUpperBool (w : List Bool) :
    (w.map DyckStep.ofUpperBool).count .D = w.count false := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [DyckStep.ofUpperBool_true, DyckStep.ofUpperBool_false, ih]

/-- Characterization of `dyckBoolWords m` by `true`/`false` counts and prefix dominance. -/
theorem mem_dyckBoolWords_iff_counts {m : ℕ} {w : List Bool} :
    w ∈ dyckBoolWords m ↔
      w.count true = m ∧ w.count false = m ∧
        ∀ i : ℕ, (w.take i).count false ≤ (w.take i).count true := by
  refine ⟨fun hw ↦ ⟨count_true_of_mem_dyckBoolWords hw, count_false_of_mem_dyckBoolWords hw,
    count_take_false_le_true_of_mem_dyckBoolWords hw⟩, ?_⟩
  rintro ⟨ht, hf, hpref⟩
  rw [mem_dyckBoolWords_iff]
  refine ⟨{ toList := w.map DyckStep.ofUpperBool
            count_U_eq_count_D := by
              rw [count_U_map_ofUpperBool, count_D_map_ofUpperBool, ht, hf]
            count_D_le_count_U := fun i ↦ by
              rw [← List.map_take, count_D_map_ofUpperBool, count_U_map_ofUpperBool]
              exact hpref i }, ?_, ?_⟩
  · change (w.map DyckStep.ofUpperBool).count .U = m
    rw [count_U_map_ofUpperBool, ht]
  · change (w.map DyckStep.ofUpperBool).map DyckStep.toUpperBool = w
    rw [List.map_map]
    simp [show DyckStep.toUpperBool ∘ DyckStep.ofUpperBool = id from
      funext DyckStep.toUpperBool_ofUpperBool]

private lemma count_drop_true_le_false_of_mem_dyckBoolWords {m : ℕ} {w : List Bool}
    (hw : w ∈ dyckBoolWords m) (i : ℕ) :
    (w.drop i).count true ≤ (w.drop i).count false := by
  have ht := count_true_of_mem_dyckBoolWords hw
  have hf := count_false_of_mem_dyckBoolWords hw
  have hpref := count_take_false_le_true_of_mem_dyckBoolWords hw i
  have ht_sp := congrArg (List.count true) (List.take_append_drop i w)
  have hf_sp := congrArg (List.count false) (List.take_append_drop i w)
  simp only [List.count_append] at ht_sp hf_sp; omega

/-- The empty word is the unique binary Dyck word of semilength `0`. -/
lemma nil_mem_dyckBoolWords : ([] : List Bool) ∈ dyckBoolWords 0 := by
  rw [mem_dyckBoolWords_iff_counts]; simp

/-- The single-block word `true^m ++ false^m` belongs to `dyckBoolWords m`. -/
lemma replicate_append_mem_dyckBoolWords (m : ℕ) :
    List.replicate m true ++ List.replicate m false ∈ dyckBoolWords m := by
  rw [mem_dyckBoolWords_iff_counts]
  refine ⟨by simp [List.count_replicate], by simp [List.count_replicate], fun i ↦ ?_⟩
  rw [List.take_append]
  by_cases hi : i ≤ m
  · simp [show i - m = 0 by omega, List.count_replicate]
  · simp only [List.take_replicate, show min i m = m by omega, List.count_append,
      List.count_replicate_self, count_false_replicate_true, zero_add]; omega

/-- Concatenating binary Dyck words of semilengths `i` and `j` yields a binary Dyck word of
semilength `i + j`. -/
lemma append_mem_dyckBoolWords {i j : ℕ} {a b : List Bool}
    (ha : a ∈ dyckBoolWords i) (hb : b ∈ dyckBoolWords j) :
    a ++ b ∈ dyckBoolWords (i + j) := by
  rw [mem_dyckBoolWords_iff_counts] at ha hb ⊢
  rcases ha with ⟨hta, hfa, hpa⟩; rcases hb with ⟨htb, hfb, hpb⟩
  refine ⟨by simp [hta, htb], by simp [hfa, hfb], fun k ↦ ?_⟩
  rw [List.take_append, List.count_append, List.count_append]
  have := hpa k; have := hpb (k - a.length); omega

/-- Wrapping a binary Dyck word `a` of semilength `m` as `[true] ++ a ++ [false]` yields a
binary Dyck word of semilength `m + 1`. -/
lemma nest_mem_dyckBoolWords {m : ℕ} {a : List Bool}
    (ha : a ∈ dyckBoolWords m) :
    [true] ++ a ++ [false] ∈ dyckBoolWords (m + 1) := by
  have hal := length_of_mem_dyckBoolWords ha
  rw [mem_dyckBoolWords_iff_counts] at ha ⊢
  rcases ha with ⟨hta, hfa, hpa⟩
  refine ⟨by simp [hta], by simp [hfa], fun k ↦ ?_⟩
  rcases k with _ | k
  · simp
  · change ((true :: (a ++ [false])).take (k + 1)).count false ≤
      ((true :: (a ++ [false])).take (k + 1)).count true
    rw [List.take_succ_cons, count_false_cons_true, List.count_cons_self]
    by_cases hk : k ≤ 2 * m
    · rw [List.take_append_of_le_length (by omega)]; have := hpa k; omega
    · rw [List.take_of_length_le (by simp [hal]; omega)]; simp [hta, hfa]

private lemma dyck_prefix_completion {m : ℕ} {s : List Bool}
    (ht : s.count true ≤ m)
    (hpref : ∀ i : ℕ, (s.take i).count false ≤ (s.take i).count true) :
    ∃ a ∈ dyckBoolWords m, s <+: a := by
  have hf_le_t : s.count false ≤ s.count true := by simpa using hpref s.length
  let tr := m - s.count true
  let fr := m - s.count false
  let a := s ++ List.replicate tr true ++ List.replicate fr false
  refine ⟨a, ?_, ⟨List.replicate tr true ++ List.replicate fr false, by simp [a]⟩⟩
  rw [mem_dyckBoolWords_iff_counts]
  have hta : a.count true = m := by simp [a, List.count_replicate]; omega
  have hfa : a.count false = m := by simp [a, List.count_replicate]; omega
  refine ⟨hta, hfa, fun i ↦ ?_⟩
  by_cases hi1 : i ≤ s.length
  · have htake : a.take i = s.take i := by
      simp only [a, List.append_assoc]; exact List.take_append_of_le_length hi1
    rw [htake]; exact hpref i
  · by_cases hi2 : i ≤ s.length + tr
    · have htake : a.take i = s ++ List.replicate (i - s.length) true := by
        rw [show a.take i = (s ++ List.replicate tr true).take i from
          List.take_append_of_le_length (by simp; omega), List.take_append,
          List.take_of_length_le (by omega), List.take_replicate, min_eq_left (by omega)]
      rw [htake]; simp [List.count_replicate]; omega
    · have h1 : s ++ List.replicate tr true <+: a.take i := by
        have htake : (a.take i).take (s.length + tr) = s ++ List.replicate tr true := by
          rw [List.take_take, min_eq_left (by omega),
            show a.take (s.length + tr) = (s ++ List.replicate tr true).take (s.length + tr) from
              List.take_append_of_le_length (by simp),
            List.take_of_length_le (by simp)]
        exact htake ▸ List.take_prefix _ _
      rcases h1 with ⟨r, hr⟩
      have htr_ge : m ≤ (a.take i).count true := by rw [← hr]; simp; omega
      have hfl_sp := congrArg (List.count false) (List.take_append_drop i a)
      simp only [List.count_append] at hfl_sp; omega

private lemma dyck_suffix_completion {m : ℕ} {p : List Bool}
    (hf : p.count false ≤ m)
    (hsuff : ∀ i : ℕ, (p.drop i).count true ≤ (p.drop i).count false) :
    ∃ a ∈ dyckBoolWords m, p <:+ a := by
  have ht_le_f : p.count true ≤ p.count false := by simpa using hsuff 0
  let tr := m - p.count true
  let fr := m - p.count false
  let a := List.replicate tr true ++ List.replicate fr false ++ p
  refine ⟨a, ?_, ⟨List.replicate tr true ++ List.replicate fr false, rfl⟩⟩
  rw [mem_dyckBoolWords_iff_counts]
  have hta : a.count true = m := by simp [a, List.count_replicate]; omega
  have hfa : a.count false = m := by simp [a, List.count_replicate]; omega
  refine ⟨hta, hfa, fun i ↦ ?_⟩
  by_cases hi1 : i ≤ tr
  · have htake : a.take i = List.replicate i true := by
      simp only [a, List.append_assoc]
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate, min_eq_left hi1]
    rw [htake]; simp [List.count_replicate]
  · have ht_sp := congrArg (List.count true) (List.take_append_drop i a)
    have hf_sp := congrArg (List.count false) (List.take_append_drop i a)
    simp only [List.count_append, hta, hfa] at ht_sp hf_sp
    suffices hdrop : (a.drop i).count true ≤ (a.drop i).count false by omega
    by_cases hi2 : i ≤ tr + fr
    · have hdrop_eq : a.drop i = List.replicate (tr + fr - i) false ++ p := by
        simp only [a]
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_append,
          List.length_replicate, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
          List.drop_replicate]
        congr 2; omega
      rw [hdrop_eq]; simp [List.count_replicate]; omega
    · have hdrop_eq : a.drop i = p.drop (i - (tr + fr)) := by
        simp only [a]
        rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]; simp
      rw [hdrop_eq]; exact hsuff _

private def wordExcess (w : List Bool) (i : ℕ) : ℤ :=
  ((w.take i).count true : ℤ) - ((w.take i).count false : ℤ)

private lemma wordExcess_zero (w : List Bool) : wordExcess w 0 = 0 := by simp [wordExcess]

private lemma wordExcess_length (w : List Bool) :
    wordExcess w w.length = (w.count true : ℤ) - (w.count false : ℤ) := by simp [wordExcess]

private lemma wordExcess_succ_of_lt {w : List Bool} {i : ℕ} (hi : i < w.length) :
    wordExcess w (i + 1) = wordExcess w i + if w[i] then 1 else -1 := by
  simp only [wordExcess, List.take_succ_eq_append_getElem hi, List.count_append,
    List.count_singleton]
  cases w[i] <;> simp <;> ring

private lemma count_take_sum_of_le {w : List Bool} {i : ℕ} (hi : i ≤ w.length) :
    (w.take i).count true + (w.take i).count false = i := by
  rw [count_true_add_count_false, List.length_take_of_le hi]

private lemma dyck_suffix_of_wordExcess_zero {m k : ℕ} {w : List Bool}
    (hk_len : k ≤ w.length) (hk2m : k ≤ 2 * m)
    (hk0 : wordExcess w k = 0) (hmin : ∀ j ≤ k, 0 ≤ wordExcess w j) :
    ∃ a ∈ dyckBoolWords m, w.take k <:+ a := by
  have hp_sum := count_take_sum_of_le hk_len
  have hp_f : (w.take k).count false ≤ m := by simp only [wordExcess] at hk0; omega
  refine dyck_suffix_completion hp_f fun j ↦ ?_
  by_cases hjk : j ≤ k
  · have hsp_t := congrArg (List.count true) (List.take_append_drop j (w.take k))
    have hsp_f := congrArg (List.count false) (List.take_append_drop j (w.take k))
    simp only [List.count_append, List.take_take, min_eq_left hjk] at hsp_t hsp_f
    have hj_ge := hmin j hjk
    simp only [wordExcess] at hj_ge hk0
    omega
  · rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; simp

private lemma wordExcess_first_hit {w : List Bool} {B : ℕ} {c : ℤ}
    (hc_lo : -1 ≤ c) (hc_hi : c ≤ 0) (hB : B ≤ w.length) (h1 : wordExcess w 1 = 1)
    (hex : ∃ t, 1 ≤ t ∧ t ≤ B ∧ wordExcess w t ≤ c) :
    ∃ k, 2 ≤ k ∧ k ≤ B ∧ wordExcess w (k - 1) = c + 1 ∧ wordExcess w k = c ∧
      w.take k = w.take (k - 1) ++ [false] ∧ ∀ j ≤ k - 1, 0 ≤ wordExcess w j := by
  let S := (Finset.Icc 1 B).filter fun t ↦ wordExcess w t ≤ c
  have hS : S.Nonempty := by
    rcases hex with ⟨t, ht1, htB, htc⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, htB⟩, htc⟩⟩
  let k := S.min' hS
  have hkS : k ∈ S := Finset.min'_mem S hS
  rw [Finset.mem_filter, Finset.mem_Icc] at hkS
  rcases hkS with ⟨⟨_, hkB⟩, hle_c⟩
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk_eq : k = 1 := by omega
    rw [hk_eq, h1] at hle_c; omega
  have habove : ∀ j, 1 ≤ j → j ≤ k - 1 → c + 1 ≤ wordExcess w j := fun j hj1 hjk ↦ by
    by_contra hle
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, by omega⟩
    have := Finset.min'_le S j hjS; omega
  have hnonneg : ∀ j ≤ k - 1, 0 ≤ wordExcess w j := fun j hj ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [wordExcess_zero]
    · have := habove j hjpos hj; omega
  have hprev : c + 1 ≤ wordExcess w (k - 1) := habove (k - 1) (by omega) le_rfl
  have hlt_len : k - 1 < w.length := by omega
  have hstep := wordExcess_succ_of_lt hlt_len
  have hsub : k - 1 + 1 = k := by omega
  rw [hsub] at hstep
  have hfalse : w[k - 1]'hlt_len = false := by
    rcases Bool.dichotomy (w[k - 1]'hlt_len) with hf | ht
    · exact hf
    · rw [ht] at hstep; simp at hstep; omega
  rw [hfalse] at hstep; simp at hstep
  have htake : w.take k = w.take (k - 1) ++ [false] := by
    conv_lhs => rw [← hsub]
    rw [List.take_succ_eq_append_getElem hlt_len, hfalse]
  exact ⟨k, hk2, hkB, by omega, by omega, htake, hnonneg⟩

private lemma exists_dyck_prefix_of_wordExcess_ge_two {m : ℕ} {w : List Bool}
    (hlen_lo : 1 ≤ w.length) (hlen_hi : w.length ≤ 2 * m + 2)
    (hend : 2 ≤ wordExcess w w.length) :
    ∃ r, 1 ≤ r ∧ r < w.length ∧ ∃ s', w.drop r = true :: s' ∧
      ∃ a ∈ dyckBoolWords m, s' <+: a := by
  let L : ℤ := wordExcess w w.length - 1
  let S : Finset ℕ := (Finset.Icc 0 (w.length - 1)).filter fun r ↦ wordExcess w r ≤ L
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by rw [wordExcess_zero]; omega⟩
  let r := S.max' ⟨0, h0S⟩
  have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at hrS
  rcases hrS with ⟨⟨_, hr_hi⟩, hr_le⟩
  have hr_lt : r < w.length := by omega
  have hafter : ∀ t, r < t → t ≤ w.length → L + 1 ≤ wordExcess w t := fun t hrt htw ↦ by
    rcases eq_or_lt_of_le htw with rfl | hltw
    · omega
    · by_contra hle
      have htS : t ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
      have := Finset.le_max' S t htS; omega
  have hr1_ge : L + 1 ≤ wordExcess w (r + 1) := hafter (r + 1) (by omega) (by omega)
  have hstep := wordExcess_succ_of_lt hr_lt
  have htrue : w[r]'hr_lt = true := by
    rcases Bool.dichotomy (w[r]'hr_lt) with hf | ht
    · rw [hf] at hstep; simp at hstep; omega
    · exact ht
  rw [htrue] at hstep; simp only [↓reduceIte] at hstep
  have hr_eq : wordExcess w r = L := by omega
  have hr_pos : 1 ≤ r := by
    by_contra hr0; have hr_z : r = 0 := by omega
    rw [hr_z, wordExcess_zero] at hr_eq; omega
  let s' := w.drop (r + 1)
  have hs' : w.drop r = true :: s' := by rw [← List.cons_getElem_drop_succ (h := hr_lt), htrue]
  have hs_len : s'.length + 1 = w.length - r := by
    have := congrArg List.length hs'; simpa [List.length_drop] using this.symm
  have hsp_t := congrArg (List.count true) (List.take_append_drop r w)
  have hsp_f := congrArg (List.count false) (List.take_append_drop r w)
  simp only [List.count_append, hs', List.count_cons_self, count_false_cons_true] at hsp_t hsp_f
  have hw_ex := wordExcess_length w
  have hs'_diff : (s'.count true : ℤ) = (s'.count false : ℤ) := by
    simp only [wordExcess] at hr_eq; have : L + 1 = wordExcess w w.length := by omega
    omega
  have hs'_sum := count_true_add_count_false s'
  have hs'_pref : ∀ j : ℕ, (s'.take j).count false ≤ (s'.take j).count true := fun j ↦ by
    by_cases hj : j ≤ s'.length
    · have hr1_len : r + 1 + j ≤ w.length := by omega
      have hsp1 := List.take_append_drop (r + 1) (w.take (r + 1 + j))
      rw [List.take_take, min_eq_left (by omega), List.drop_take,
        show r + 1 + j - (r + 1) = j by omega] at hsp1
      have ht1 := congrArg (List.count true) hsp1
      have hf1 := congrArg (List.count false) hsp1
      simp only [List.count_append] at ht1 hf1
      have hge := hafter (r + 1 + j) (by omega) hr1_len
      simp only [wordExcess] at hstep hge hr_eq
      change (s'.take j).count false ≤ (s'.take j).count true
      have : (w.drop (r + 1)).take j = s'.take j := rfl
      rw [this] at ht1 hf1; omega
    · rw [List.take_of_length_le (by omega)]; omega
  obtain ⟨a, ha, hpref⟩ := dyck_prefix_completion (m := m) (by omega) hs'_pref
  exact ⟨r, hr_pos, hr_lt, s', hs', a, ha, hpref⟩

/-! ### Odd-length Dyck-path code -/

/-- Odd-length Dyck-path code of block length `2 * m + 1`, obtained by prepending `true` to
every balanced binary Dyck word of semilength `m`. -/
def bilottaOdd (m : ℕ) : Finset (List Bool) :=
  (dyckBoolWords m).image (true :: ·)

lemma bilottaOdd_def (m : ℕ) :
    bilottaOdd m = (dyckBoolWords m).image (true :: ·) := by rfl

@[simp, grind =] lemma mem_bilottaOdd_iff {m : ℕ} {w : List Bool} :
    w ∈ bilottaOdd m ↔ ∃ a ∈ dyckBoolWords m, true :: a = w := by
  rw [bilottaOdd_def, Finset.mem_image]

/-- Every codeword in `bilottaOdd m` has length `2 * m + 1`. -/
lemma length_of_mem_bilottaOdd {m : ℕ} {w : List Bool} (hw : w ∈ bilottaOdd m) :
    w.length = 2 * m + 1 := by
  rcases mem_bilottaOdd_iff.mp hw with ⟨a, ha, rfl⟩
  simp [length_of_mem_dyckBoolWords ha]

/-- Every codeword in `bilottaOdd m` contains `m + 1` positive symbols (`true`). -/
lemma posCount_of_mem_bilottaOdd {m : ℕ} {w : List Bool} (hw : w ∈ bilottaOdd m) :
    posCount ({true} : Finset Bool) w = m + 1 := by
  rcases mem_bilottaOdd_iff.mp hw with ⟨a, ha, rfl⟩
  rw [posCount_bool_singleton_true, List.count_cons_self, count_true_of_mem_dyckBoolWords ha]

/-- Every codeword in `bilottaOdd m` is `(2 * (2 * m + 1))⁻¹`-balanced relative to `{true}`. -/
theorem bilottaOdd_isEpsBalanced {m : ℕ} {w : List Bool} (hw : w ∈ bilottaOdd m) :
    IsEpsBalanced ({true} : Finset Bool) (1 / (2 * ((2 * m + 1 : ℕ) : ℝ))) w := by
  rw [isEpsBalanced_def, length_of_mem_bilottaOdd hw, posCount_of_mem_bilottaOdd hw]
  set n : ℕ := 2 * m + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < 2 * m + 1 by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hn_eq : (n : ℝ) = 2 * (m : ℝ) + 1 := by push_cast [n]; ring
  have hlo_val : (0.5 - 1 / (2 * (n : ℝ))) * (n : ℝ) = (m : ℝ) := by
    field_simp; rw [hn_eq]; ring
  have hhi_val : (0.5 + 1 / (2 * (n : ℝ))) * (n : ℝ) = (m : ℝ) + 1 := by
    field_simp; rw [hn_eq]; ring
  refine ⟨?_, ?_⟩
  · rw [epsMinPos_le_iff_le, hlo_val]; push_cast; linarith
  · rw [le_epsMaxPos_iff_le (by rw [hhi_val]; positivity), hhi_val]; push_cast; linarith

/-- The cardinality of `bilottaOdd m` equals the `m`th Catalan number `catalan m`. -/
theorem card_bilottaOdd (m : ℕ) : (bilottaOdd m).card = catalan m := by
  rw [bilottaOdd_def, Finset.card_image_of_injective _ (List.cons_injective (a := true)),
    card_dyckBoolWords]

/-- `bilottaOdd m` is nonempty for every `m : ℕ`. -/
theorem bilottaOdd_nonempty (m : ℕ) : (bilottaOdd m).Nonempty :=
  ⟨_, mem_bilottaOdd_iff.mpr ⟨_, replicate_append_mem_dyckBoolWords m, rfl⟩⟩

/-- `bilottaOdd m` is a non-overlapping code of block length `2 * m + 1`. -/
theorem bilottaOdd_isNonOverlapping (m : ℕ) :
    IsNonOverlapping (2 * m + 1) (bilottaOdd m) := by
  rw [isNonOverlapping_iff_take_ne_drop]
  refine ⟨fun w hw ↦ length_of_mem_bilottaOdd hw, fun u hu v hv k hk heq ↦ ?_⟩
  rw [Finset.mem_Ico] at hk
  rcases mem_bilottaOdd_iff.mp hu with ⟨a, ha, rfl⟩
  rcases mem_bilottaOdd_iff.mp hv with ⟨b, hb, rfl⟩
  have hk_pred : (true :: a).take k = true :: a.take (k - 1) := by
    rcases k with _ | k'; · omega
    · rfl
  have hdrop_eq : (true :: b).drop (2 * m + 1 - k) = b.drop (2 * m - k) := by
    rw [show 2 * m + 1 - k = (2 * m - k) + 1 by omega, List.drop_succ_cons]
  rw [hk_pred, hdrop_eq] at heq
  have ht_eq := congrArg (List.count true) heq
  have hf_eq := congrArg (List.count false) heq
  simp only [List.count_cons_self, count_false_cons_true] at ht_eq hf_eq
  have := count_take_false_le_true_of_mem_dyckBoolWords ha (k - 1)
  have := count_drop_true_le_false_of_mem_dyckBoolWords hb (2 * m - k)
  omega

/-- For `1 ≤ m`, `bilottaOdd m` is a maximal non-overlapping code of block length `2 * m + 1`. -/
theorem bilottaOdd_isMaximal {m : ℕ} (hm : 1 ≤ m) :
    IsMaximalIn (IsNonOverlapping (2 * m + 1)) (bilottaOdd m) := by
  rw [isMaximalIn_iff_not_insert (fun hsub hD ↦ hD.subset hsub)]
  refine ⟨bilottaOdd_isNonOverlapping m, fun w hw_not hins ↦ ?_⟩
  rw [isNonOverlapping_iff] at hins
  rcases hins with ⟨hins_len, hins_no⟩
  have hw_len : w.length = 2 * m + 1 := hins_len w (Finset.mem_insert_self _ _)
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases Bool.dichotomy (w.head hw_ne) with hhead_f | hhead_t
  · obtain ⟨a, ha, l, hl⟩ := dyck_suffix_completion (m := m) (p := [false]) (by simp; omega)
      (fun i ↦ by rcases i with _ | _ <;> simp)
    have hu : true :: a ∈ insert w (bilottaOdd m) :=
      Finset.mem_insert_of_mem (mem_bilottaOdd_iff.mpr ⟨a, ha, rfl⟩)
    have hpref : [false] <+: w := ⟨w.tail, by rw [← hhead_f]; exact List.cons_head_tail hw_ne⟩
    exact hins_no w (Finset.mem_insert_self _ _) (true :: a) hu [false]
      (by simp) (by simp [hw_len]; omega) hpref ⟨true :: l, by simp [hl]⟩
  · have h1 : wordExcess w 1 = 1 := by
      have htake1 : w.take 1 = [true] := by
        rcases w with _ | ⟨b, tl⟩; · contradiction
        · simp at hhead_t; simp [hhead_t]
      simp [wordExcess, htake1]
    by_cases hex : ∃ t, 1 ≤ t ∧ t ≤ 2 * m ∧ wordExcess w t ≤ 0
    · obtain ⟨k, hk2, hk2m, _, hk0, _, hmin_pred⟩ :=
        wordExcess_first_hit (c := 0) (by omega) le_rfl (by omega) h1 hex
      have hmin : ∀ j ≤ k, 0 ≤ wordExcess w j := fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hjlt; · omega
        · exact hmin_pred j (by omega)
      obtain ⟨a, ha, l, hl⟩ := dyck_suffix_of_wordExcess_zero (by omega) hk2m hk0 hmin
      have hu : true :: a ∈ insert w (bilottaOdd m) :=
        Finset.mem_insert_of_mem (mem_bilottaOdd_iff.mpr ⟨a, ha, rfl⟩)
      exact hins_no w (Finset.mem_insert_self _ _) (true :: a) hu (w.take k)
        (List.ne_nil_of_length_pos (by rw [List.length_take_of_le (by omega)]; omega))
        (by rw [List.length_take_of_le (by omega)]; omega)
        (List.take_prefix k w) ⟨true :: l, by simp [hl]⟩
    · push Not at hex
      by_cases hend : wordExcess w w.length ≤ 1
      · have h2m_pos : 1 ≤ wordExcess w (2 * m) := hex (2 * m) (by omega) le_rfl
        have hlt_2m : 2 * m < w.length := by omega
        have hstep := wordExcess_succ_of_lt hlt_2m
        rw [← hw_len] at hstep
        have hsum_full := count_true_add_count_false w
        have hend_ge0 : 0 ≤ wordExcess w w.length := by
          rcases Bool.dichotomy (w[2 * m]'hlt_2m) with hf | ht
          · rw [hf] at hstep; simp at hstep; omega
          · rw [ht] at hstep; simp at hstep; omega
        have hend_eq : wordExcess w w.length = 1 := by
          rw [wordExcess_length] at hend hend_ge0 ⊢; omega
        have ht_w : w.count true = m + 1 := by rw [wordExcess_length] at hend_eq; omega
        have hf_w : w.count false = m := by omega
        rcases w with _ | ⟨b, a⟩; · simp at hw_len
        · simp only [List.head_cons] at hhead_t; subst hhead_t
          simp only [List.count_cons_self, count_false_cons_true,
            List.length_cons] at ht_w hf_w hw_len
          have ha_dyck : a ∈ dyckBoolWords m := by
            rw [mem_dyckBoolWords_iff_counts]
            refine ⟨by omega, by omega, fun i ↦ ?_⟩
            by_cases hi : i < 2 * m
            · have hpos := hex (i + 1) (by omega) (by omega)
              simp only [wordExcess, List.take_succ_cons, List.count_cons_self,
                count_false_cons_true] at hpos; omega
            · rw [List.take_of_length_le (by omega)]; omega
          exact hw_not (mem_bilottaOdd_iff.mpr ⟨a, ha_dyck, rfl⟩)
      · obtain ⟨r, hr1, _, s', hs', a, ha, q, hq⟩ :=
          exists_dyck_prefix_of_wordExcess_ge_two (m := m) (w := w)
            (by omega) (by omega) (by linarith)
        have hu : true :: a ∈ insert w (bilottaOdd m) :=
          Finset.mem_insert_of_mem (mem_bilottaOdd_iff.mpr ⟨a, ha, rfl⟩)
        have hs_len : (true :: s').length = w.length - r := by rw [← hs', List.length_drop]
        have ha_len := length_of_mem_dyckBoolWords ha
        exact hins_no (true :: a) hu w (Finset.mem_insert_self _ _) (true :: s')
          (by simp) (by simp only [List.length_cons] at hs_len ⊢; omega)
          ⟨q, by simp [hq]⟩ (hs' ▸ List.drop_suffix r w)

/-- For `1 ≤ m`, `bilottaOdd m` is maximal in `nonOverlappingCodes Bool (2 * m + 1)`. -/
theorem bilottaOdd_isMaximal_nonOverlappingCodes {m : ℕ} (hm : 1 ≤ m) :
    IsMaximalIn (· ∈ nonOverlappingCodes Bool (2 * m + 1)) (bilottaOdd m) := by
  have h := bilottaOdd_isMaximal hm
  rw [isMaximalIn_def] at h ⊢
  exact ⟨mem_nonOverlappingCodes_iff.mpr h.1,
    fun D hD hsub ↦ h.2 D (mem_nonOverlappingCodes_iff.mp hD) hsub⟩

/-! ### Even-length Dyck-path code -/

/-- Even-length Dyck-path code of block length `2 * m + 2`, formed from Dyck-pair slices
`a ++ [true] ++ b ++ [false]` over `i ∈ [0, m/2]` (`m` even) or `i ∈ [0, (m+1)/2]` minus
`[true] ++ a' ++ [false, true] ++ b' ++ [false]` (`m` odd). -/
def bilottaEven (m : ℕ) : Finset (List Bool) :=
  ((Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)).biUnion fun i ↦
    ((dyckBoolWords i ×ˢ dyckBoolWords (m - i)).image fun p ↦
      p.1 ++ [true] ++ p.2 ++ [false])) \
  (if Odd m then
    ((dyckBoolWords ((m - 1) / 2) ×ˢ dyckBoolWords ((m - 1) / 2)).image fun p ↦
      [true] ++ p.1 ++ [false, true] ++ p.2 ++ [false])
   else ∅)

lemma bilottaEven_def (m : ℕ) :
    bilottaEven m =
      ((Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)).biUnion fun i ↦
        ((dyckBoolWords i ×ˢ dyckBoolWords (m - i)).image fun p ↦
          p.1 ++ [true] ++ p.2 ++ [false])) \
      (if Odd m then
        ((dyckBoolWords ((m - 1) / 2) ×ˢ dyckBoolWords ((m - 1) / 2)).image fun p ↦
          [true] ++ p.1 ++ [false, true] ++ p.2 ++ [false])
       else ∅) := by rfl

/-- The `i`th Dyck-pair slice `{a ++ [true] ++ b ++ [false] | a ∈ D_{2i}, b ∈ D_{2(m-i)}}` of
block length `2 * m + 2`. -/
def bilottaEvenSlice (m i : ℕ) : Finset (List Bool) :=
  (dyckBoolWords i ×ˢ dyckBoolWords (m - i)).image fun p ↦ p.1 ++ [true] ++ p.2 ++ [false]

lemma bilottaEvenSlice_def (m i : ℕ) :
    bilottaEvenSlice m i =
      (dyckBoolWords i ×ˢ dyckBoolWords (m - i)).image fun p ↦
        p.1 ++ [true] ++ p.2 ++ [false] := by rfl

@[simp, grind =] lemma mem_bilottaEvenSlice_iff {m i : ℕ} {w : List Bool} :
    w ∈ bilottaEvenSlice m i ↔
      ∃ a ∈ dyckBoolWords i, ∃ b ∈ dyckBoolWords (m - i),
        a ++ [true] ++ b ++ [false] = w := by
  simp only [bilottaEvenSlice_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, heq⟩ ↦ ⟨a, ha, b, hb, heq⟩,
    fun ⟨a, ha, b, hb, heq⟩ ↦ ⟨a, b, ⟨ha, hb⟩, heq⟩⟩

/-- Excluded middle-slice subset `{1a'01b'0 | a', b' ∈ D_{m-1}}` removed from `bilottaEven m`
when `m` is odd (and empty when `m` is even). -/
def bilottaEvenExcluded (m : ℕ) : Finset (List Bool) :=
  if Odd m then
    (dyckBoolWords ((m - 1) / 2) ×ˢ dyckBoolWords ((m - 1) / 2)).image fun p ↦
      [true] ++ p.1 ++ [false, true] ++ p.2 ++ [false]
  else ∅

lemma bilottaEvenExcluded_def (m : ℕ) :
    bilottaEvenExcluded m =
      if Odd m then
        (dyckBoolWords ((m - 1) / 2) ×ˢ dyckBoolWords ((m - 1) / 2)).image fun p ↦
          [true] ++ p.1 ++ [false, true] ++ p.2 ++ [false]
      else ∅ := by rfl

lemma mem_bilottaEvenExcluded_iff {m : ℕ} {w : List Bool} :
    w ∈ bilottaEvenExcluded m ↔
      Odd m ∧ ∃ a' ∈ dyckBoolWords ((m - 1) / 2), ∃ b' ∈ dyckBoolWords ((m - 1) / 2),
        [true] ++ a' ++ [false, true] ++ b' ++ [false] = w := by
  rw [bilottaEvenExcluded_def]
  split_ifs with hm
  · simp only [hm, true_and, Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨a', b', ⟨ha', hb'⟩, heq⟩ ↦ ⟨a', ha', b', hb', heq⟩,
      fun ⟨a', ha', b', hb', heq⟩ ↦ ⟨a', b', ⟨ha', hb'⟩, heq⟩⟩
  · simp [hm]

/-- Decomposition of `bilottaEven m` as the union of slices `bilottaEvenSlice m i` minus
`bilottaEvenExcluded m`. -/
lemma bilottaEven_eq_sdiff (m : ℕ) :
    bilottaEven m =
      (Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)).biUnion (bilottaEvenSlice m) \
        bilottaEvenExcluded m := by rfl

private lemma index_le_of_mem_bilottaBound {m i : ℕ}
    (hi : i ∈ Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)) :
    i ≤ m := by
  rw [Finset.mem_Icc] at hi
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte] at hi; omega
  · simp only [hm, ↓reduceIte] at hi
    rcases Nat.not_even_iff_odd.mp hm with ⟨r, rfl⟩; omega

private lemma wordExcess_bilottaSlice {m i : ℕ} (hi : i ≤ m) {a b : List Bool}
    (ha : a ∈ dyckBoolWords i) (hb : b ∈ dyckBoolWords (m - i)) :
    let w := a ++ [true] ++ b ++ [false]
    w.length = 2 * m + 2 ∧ w.count true = m + 1 ∧ w.count false = m + 1 ∧
      wordExcess w (2 * i) = 0 ∧ (∀ k ≤ 2 * m + 2, 0 ≤ wordExcess w k) ∧
      ∀ k, 2 * i + 1 ≤ k → k ≤ 2 * m + 1 → 1 ≤ wordExcess w k := by
  intro w
  have hal := length_of_mem_dyckBoolWords ha
  have hbl := length_of_mem_dyckBoolWords hb
  have hta := count_true_of_mem_dyckBoolWords ha
  have hfa := count_false_of_mem_dyckBoolWords ha
  have htb := count_true_of_mem_dyckBoolWords hb
  have hfb := count_false_of_mem_dyckBoolWords hb
  have hw_len : w.length = 2 * m + 2 := by simp [w, hal, hbl]; omega
  have hw_t : w.count true = m + 1 := by simp [w, hta, htb]; omega
  have hw_f : w.count false = m + 1 := by simp [w, hfa, hfb]; omega
  have hex_2i : wordExcess w (2 * i) = 0 := by
    have htake : w.take (2 * i) = a := by
      simp only [w, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    simp [wordExcess, htake, hta, hfa]
  have hex_pos : ∀ k, 2 * i + 1 ≤ k → k ≤ 2 * m + 1 → 1 ≤ wordExcess w k := fun k hk1 hk2 ↦ by
    have htake : w.take k = (a ++ [true]) ++ b.take (k - (2 * i + 1)) := by
      rw [show w.take k = (a ++ [true] ++ b).take k from
        List.take_append_of_le_length (by simp [hal, hbl]; omega), List.take_append,
        List.take_of_length_le (by simp [hal]; omega)]
      simp [hal]
    have ht_tk : (w.take k).count true = i + 1 + (b.take (k - (2 * i + 1))).count true := by
      rw [htake]; simp [hta]; omega
    have hf_tk : (w.take k).count false = i + (b.take (k - (2 * i + 1))).count false := by
      rw [htake]; simp [hfa]
    simp only [wordExcess, ht_tk, hf_tk]
    have := count_take_false_le_true_of_mem_dyckBoolWords hb (k - (2 * i + 1)); omega
  refine ⟨hw_len, hw_t, hw_f, hex_2i, fun k hk ↦ ?_, hex_pos⟩
  by_cases hk1 : k ≤ 2 * i
  · have htake : w.take k = a.take k := by
      simp only [w, List.append_assoc]; exact List.take_append_of_le_length (by omega)
    simp only [wordExcess, htake]
    have := count_take_false_le_true_of_mem_dyckBoolWords ha k; omega
  · by_cases hk2 : k ≤ 2 * m + 1
    · have := hex_pos k (by omega) hk2; omega
    · rw [show k = w.length by omega, wordExcess_length, hw_t, hw_f]; omega

/-- Uniqueness of the Dyck decomposition `a ++ [true] ++ b ++ [false]` across all slice indices
`i ≤ m`: both the semilength index `i` and the factors `(a, b)` are uniquely determined. -/
theorem dyck_append_true_append_false_inj {m i₁ i₂ : ℕ} (hi₁ : i₁ ≤ m) (hi₂ : i₂ ≤ m)
    {a₁ b₁ a₂ b₂ : List Bool}
    (ha₁ : a₁ ∈ dyckBoolWords i₁) (hb₁ : b₁ ∈ dyckBoolWords (m - i₁))
    (ha₂ : a₂ ∈ dyckBoolWords i₂) (hb₂ : b₂ ∈ dyckBoolWords (m - i₂))
    (heq : a₁ ++ [true] ++ b₁ ++ [false] = a₂ ++ [true] ++ b₂ ++ [false]) :
    i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨_, _, _, hz₁, _, hpos₁⟩ := wordExcess_bilottaSlice hi₁ ha₁ hb₁
  obtain ⟨_, _, _, hz₂, _, hpos₂⟩ := wordExcess_bilottaSlice hi₂ ha₂ hb₂
  have hi_eq : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := hpos₁ (2 * i₂) (by omega) (by omega); rw [heq] at this; omega
    · rfl
    · have := hpos₂ (2 * i₁) (by omega) (by omega); rw [← heq] at this; omega
  subst hi_eq
  have h1 : a₁ ++ ([true] ++ b₁) = a₂ ++ ([true] ++ b₂) := by
    simpa only [List.append_assoc] using List.append_cancel_right heq
  obtain ⟨rfl, h2⟩ := List.append_inj h1
    ((length_of_mem_dyckBoolWords ha₁).trans (length_of_mem_dyckBoolWords ha₂).symm)
  exact ⟨rfl, rfl, List.append_cancel_left h2⟩

/-- Distinct slice indices `i₁ ≠ i₂` (`i₁, i₂ ≤ m`) determine disjoint slices
`bilottaEvenSlice m i₁` and `bilottaEvenSlice m i₂`. -/
theorem disjoint_bilottaEvenSlice {m i₁ i₂ : ℕ}
    (hi₁ : i₁ ≤ m) (hi₂ : i₂ ≤ m) (hne : i₁ ≠ i₂) :
    Disjoint (bilottaEvenSlice m i₁) (bilottaEvenSlice m i₂) := by
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
  rcases mem_bilottaEvenSlice_iff.mp hw₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_bilottaEvenSlice_iff.mp hw₂ with ⟨a₂, ha₂, b₂, hb₂, heq⟩
  exact hne (dyck_append_true_append_false_inj hi₁ hi₂ ha₁ hb₁ ha₂ hb₂ heq.symm).1

private lemma card_bilottaEvenSlice {m i : ℕ} (hi : i ≤ m) :
    (bilottaEvenSlice m i).card = catalan i * catalan (m - i) := by
  rw [bilottaEvenSlice_def, Finset.card_image_of_injOn, Finset.card_product,
    card_dyckBoolWords, card_dyckBoolWords]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  obtain ⟨_, rfl, rfl⟩ := dyck_append_true_append_false_inj hi hi h₁.1 h₁.2 h₂.1 h₂.2 heq
  rfl

/-- For odd `m`, `bilottaEvenExcluded m` is contained in the middle slice
`bilottaEvenSlice m ((m + 1) / 2)`. -/
theorem bilottaEvenExcluded_subset_slice_odd {m : ℕ} (hm : Odd m) :
    bilottaEvenExcluded m ⊆ bilottaEvenSlice m ((m + 1) / 2) := by
  intro w hw
  rcases (mem_bilottaEvenExcluded_iff.mp hw).2 with ⟨a', ha', b', hb', rfl⟩
  have hr_succ : (m - 1) / 2 + 1 = (m + 1) / 2 := by rcases hm with ⟨r, rfl⟩; omega
  have hr_sub : m - (m + 1) / 2 = (m - 1) / 2 := by rcases hm with ⟨r, rfl⟩; omega
  exact mem_bilottaEvenSlice_iff.mpr
    ⟨[true] ++ a' ++ [false], hr_succ ▸ nest_mem_dyckBoolWords ha',
      b', hr_sub.symm ▸ hb', by simp [List.append_assoc]⟩

private lemma card_bilottaEvenExcluded_of_odd {m : ℕ} (hm : Odd m) :
    (bilottaEvenExcluded m).card = catalan ((m - 1) / 2) ^ 2 := by
  rw [bilottaEvenExcluded_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]
  rw [Finset.card_image_of_injOn, Finset.card_product, card_dyckBoolWords, sq]
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  dsimp only at heq
  have h1 : [true] ++ (a₁ ++ ([false, true] ++ b₁)) =
      [true] ++ (a₂ ++ ([false, true] ++ b₂)) := by
    simpa only [List.append_assoc] using List.append_cancel_right heq
  obtain ⟨rfl, h2⟩ := List.append_inj (List.append_cancel_left h1)
    ((length_of_mem_dyckBoolWords h₁.1).trans (length_of_mem_dyckBoolWords h₂.1).symm)
  rw [List.append_cancel_left h2]

private lemma slice_zero_subset_bilottaEven (m : ℕ) :
    bilottaEvenSlice m 0 ⊆ bilottaEven m := by
  intro w hw
  rw [bilottaEven_eq_sdiff, Finset.mem_sdiff]
  refine ⟨Finset.mem_biUnion.mpr ⟨0, by simp, hw⟩, ?_⟩
  by_cases hm : Odd m
  · intro hex
    have hsub := bilottaEvenExcluded_subset_slice_odd hm hex
    have hne : (0 : ℕ) ≠ (m + 1) / 2 := by rcases hm with ⟨r, rfl⟩; omega
    have hdisj := disjoint_bilottaEvenSlice (Nat.zero_le m)
      (by rcases hm with ⟨r, rfl⟩; omega) hne
    exact Finset.disjoint_left.mp hdisj hw hsub
  · simp [bilottaEvenExcluded_def, hm]

/-- Every codeword in `bilottaEven m` has length `2 * m + 2`. -/
lemma length_of_mem_bilottaEven {m : ℕ} {w : List Bool} (hw : w ∈ bilottaEven m) :
    w.length = 2 * m + 2 := by
  rw [bilottaEven_eq_sdiff, Finset.mem_sdiff, Finset.mem_biUnion] at hw
  rcases hw.1 with ⟨i, hi_mem, hwi⟩
  rcases mem_bilottaEvenSlice_iff.mp hwi with ⟨a, ha, b, hb, rfl⟩
  exact (wordExcess_bilottaSlice (index_le_of_mem_bilottaBound hi_mem) ha hb).1

/-- Every codeword in `bilottaEven m` contains `m + 1` positive symbols (`true`). -/
lemma posCount_of_mem_bilottaEven {m : ℕ} {w : List Bool} (hw : w ∈ bilottaEven m) :
    posCount ({true} : Finset Bool) w = m + 1 := by
  rw [bilottaEven_eq_sdiff, Finset.mem_sdiff, Finset.mem_biUnion] at hw
  rcases hw.1 with ⟨i, hi_mem, hwi⟩
  rcases mem_bilottaEvenSlice_iff.mp hwi with ⟨a, ha, b, hb, rfl⟩
  rw [posCount_bool_singleton_true]
  exact (wordExcess_bilottaSlice (index_le_of_mem_bilottaBound hi_mem) ha hb).2.1

/-- Every codeword in `bilottaEven m` is polarity-balanced (`0`-balanced) relative to `{true}`. -/
theorem bilottaEven_isPolarityBalanced {m : ℕ} {w : List Bool} (hw : w ∈ bilottaEven m) :
    IsPolarityBalanced ({true} : Finset Bool) w := by
  have hlen := length_of_mem_bilottaEven hw
  rw [isPolarityBalanced_iff_even ⟨m + 1, by omega⟩, posCount_of_mem_bilottaEven hw, hlen]
  omega

/-- Exact cardinality of `bilottaEven m`, summing `catalan i * catalan (m - i)` over
`i ∈ Finset.Icc 0 (m / 2)` when `m` is even and over `i ∈ Finset.Icc 0 ((m + 1) / 2)` minus
`catalan ((m - 1) / 2) ^ 2` when `m` is odd. -/
theorem card_bilottaEven (m : ℕ) :
    (bilottaEven m).card =
      if Even m then
        ∑ i ∈ Finset.Icc 0 (m / 2), catalan i * catalan (m - i)
      else
        (∑ i ∈ Finset.Icc 0 ((m + 1) / 2), catalan i * catalan (m - i)) -
          catalan ((m - 1) / 2) ^ 2 := by
  rw [bilottaEven_eq_sdiff]
  let U := Finset.Icc 0 (if Even m then m / 2 else (m + 1) / 2)
  have hbiUnion_card :
      (U.biUnion (bilottaEvenSlice m)).card = ∑ i ∈ U, catalan i * catalan (m - i) := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i hi ↦
        card_bilottaEvenSlice (index_le_of_mem_bilottaBound hi)
    · exact fun _ hi₁ _ hi₂ hne ↦ disjoint_bilottaEvenSlice
        (index_le_of_mem_bilottaBound hi₁) (index_le_of_mem_bilottaBound hi₂) hne
  by_cases hm : Even m
  · rw [show bilottaEvenExcluded m = ∅ by
        simp [bilottaEvenExcluded_def, Nat.not_odd_iff_even.mpr hm],
      Finset.sdiff_empty, hbiUnion_card]
    simp [U, hm]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
    have hsub : bilottaEvenExcluded m ⊆ U.biUnion (bilottaEvenSlice m) :=
      (bilottaEvenExcluded_subset_slice_odd hodd).trans
        (Finset.subset_biUnion_of_mem (bilottaEvenSlice m) (by simp [U, hm]))
    rw [Finset.card_sdiff_of_subset hsub, hbiUnion_card, card_bilottaEvenExcluded_of_odd hodd]
    simp [U, hm]

/-- For even `m`, `(bilottaEven m).card` equals
`∑ i ∈ Finset.Icc 0 (m / 2), catalan i * catalan (m - i)`. -/
theorem card_bilottaEven_even {m : ℕ} (hm : Even m) :
    (bilottaEven m).card = ∑ i ∈ Finset.Icc 0 (m / 2), catalan i * catalan (m - i) := by
  rw [card_bilottaEven, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- For odd `m`, `(bilottaEven m).card` equals
`(∑ i ∈ Finset.Icc 0 ((m + 1) / 2), catalan i * catalan (m - i)) - catalan ((m - 1) / 2) ^ 2`. -/
theorem card_bilottaEven_odd {m : ℕ} (hm : Odd m) :
    (bilottaEven m).card =
      (∑ i ∈ Finset.Icc 0 ((m + 1) / 2), catalan i * catalan (m - i)) -
        catalan ((m - 1) / 2) ^ 2 := by
  rw [card_bilottaEven, ite_eq_right_iff.mpr fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hm)]

/-- At `m = 0` (block length `2`), `bilottaEven 0 = {[true, false]}` has cardinality `1`
(whereas summing `catalan i * catalan (0 - i)` over `Finset.Icc 1 (0 / 2)` yields `0`). -/
theorem card_bilottaEven_zero : (bilottaEven 0).card = 1 := by
  rw [card_bilottaEven_even Even.zero]; simp

/-- `bilottaEven m` is nonempty for every `m : ℕ`. -/
theorem bilottaEven_nonempty (m : ℕ) : (bilottaEven m).Nonempty := by
  refine ⟨[true] ++ (List.replicate m true ++ List.replicate m false) ++ [false],
    slice_zero_subset_bilottaEven m ?_⟩
  rw [mem_bilottaEvenSlice_iff, Nat.sub_zero]
  exact ⟨[], nil_mem_dyckBoolWords, _, replicate_append_mem_dyckBoolWords m, rfl⟩

/-- `bilottaEven m` is a non-overlapping code of block length `2 * m + 2`. -/
theorem bilottaEven_isNonOverlapping (m : ℕ) :
    IsNonOverlapping (2 * m + 2) (bilottaEven m) := by
  rw [isNonOverlapping_iff_take_ne_drop]
  refine ⟨fun w hw ↦ length_of_mem_bilottaEven hw, fun u hu v hv k hk heq ↦ ?_⟩
  rw [Finset.mem_Ico] at hk
  rw [bilottaEven_eq_sdiff, Finset.mem_sdiff, Finset.mem_biUnion] at hu hv
  rcases hu with ⟨⟨i₁, hi₁_mem, hu_sl⟩, hu_not_ex⟩
  rcases hv with ⟨⟨i₂, hi₂_mem, hv_sl⟩, _⟩
  have hi₁ := index_le_of_mem_bilottaBound hi₁_mem
  have hi₂ := index_le_of_mem_bilottaBound hi₂_mem
  rcases mem_bilottaEvenSlice_iff.mp hu_sl with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_bilottaEvenSlice_iff.mp hv_sl with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  obtain ⟨_, _, _, _, hu_nonneg, hu_pos⟩ := wordExcess_bilottaSlice hi₁ ha₁ hb₁
  obtain ⟨_, hv_t, hv_f, _, hv_nonneg, hv_pos⟩ := wordExcess_bilottaSlice hi₂ ha₂ hb₂
  set u := a₁ ++ [true] ++ b₁ ++ [false]
  set v := a₂ ++ [true] ++ b₂ ++ [false]
  set s := 2 * m + 2 - k
  have hv_sp_t := congrArg (List.count true) (List.take_append_drop s v)
  have hv_sp_f := congrArg (List.count false) (List.take_append_drop s v)
  simp only [List.count_append, hv_t, hv_f] at hv_sp_t hv_sp_f
  have htake_eq_t := congrArg (List.count true) heq
  have htake_eq_f := congrArg (List.count false) heq
  have hu_ge0 : 0 ≤ wordExcess u k := hu_nonneg k (by omega)
  have hv_ge0 : 0 ≤ wordExcess v s := hv_nonneg s (by omega)
  have hu_zero : wordExcess u k = 0 := by simp only [wordExcess] at hu_ge0 hv_ge0 ⊢; omega
  have hv_zero : wordExcess v s = 0 := by
    simp only [wordExcess] at hu_ge0 hv_ge0 hu_zero ⊢; omega
  have hk_le : k ≤ 2 * i₁ := by by_contra hgt; have := hu_pos k (by omega) (by omega); omega
  have hs_le : s ≤ 2 * i₂ := by by_contra hgt; have := hv_pos s (by omega) (by omega); omega
  rw [Finset.mem_Icc] at hi₁_mem hi₂_mem
  by_cases hm : Even m
  · simp only [hm, ↓reduceIte] at hi₁_mem hi₂_mem; omega
  · simp only [hm, ↓reduceIte] at hi₁_mem hi₂_mem
    rcases Nat.not_even_iff_odd.mp hm with ⟨r, rfl⟩
    rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega] at hi₁_mem hi₂_mem
    have hi₁_eq : i₁ = r + 1 := by omega
    have hi₂_eq : i₂ = r + 1 := by omega
    have hk_eq : k = 2 * (r + 1) := by omega
    have hs_eq : s = 2 * (r + 1) := by omega
    subst hi₁_eq hi₂_eq
    have hal₁ := length_of_mem_dyckBoolWords ha₁
    have hal₂ := length_of_mem_dyckBoolWords ha₂
    have hu_take : u.take (2 * (r + 1)) = a₁ := by
      simp only [u, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hv_drop : v.drop (2 * (r + 1)) = [true] ++ b₂ ++ [false] := by
      simp only [v, List.append_assoc]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
      simp [show 2 * (r + 1) - a₂.length = 0 by omega]
    rw [hk_eq, hs_eq, hu_take, hv_drop] at heq
    apply hu_not_ex
    rw [mem_bilottaEvenExcluded_iff]
    rw [show (2 * r + 1 - 1) / 2 = r by omega]
    rw [show 2 * r + 1 - (r + 1) = r by omega] at hb₁ hb₂
    exact ⟨⟨r, rfl⟩, b₂, hb₂, b₁, hb₁, by simp [u, heq, List.append_assoc]⟩

private lemma dyckBoolWords_succ_last_zero_decomp {m : ℕ} {w : List Bool}
    (hw : w ∈ dyckBoolWords (m + 1)) :
    ∃ i ≤ m, ∃ a ∈ dyckBoolWords i, ∃ b ∈ dyckBoolWords (m - i),
      w = a ++ [true] ++ b ++ [false] := by
  have hw_len := length_of_mem_dyckBoolWords hw
  rw [mem_dyckBoolWords_iff_counts] at hw
  rcases hw with ⟨ht_w, hf_w, hpref_w⟩
  let S : Finset ℕ := (Finset.Icc 0 (2 * m + 1)).filter fun t ↦ wordExcess w t = 0
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, wordExcess_zero w⟩
  let t₀ := S.max' ⟨0, h0S⟩
  have ht₀S : t₀ ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at ht₀S
  rcases ht₀S with ⟨⟨_, ht₀_hi⟩, ht₀_zero⟩
  have ht₀_sum := count_take_sum_of_le (w := w) (i := t₀) (by omega)
  let i := t₀ / 2
  have hi_le : i ≤ m := by omega
  have ht₀_eq : t₀ = 2 * i := by simp only [wordExcess] at ht₀_zero; omega
  have hafter_pos : ∀ t, 2 * i < t → t ≤ 2 * m + 1 → 1 ≤ wordExcess w t := fun t hlt hle ↦ by
    have hge0 : 0 ≤ wordExcess w t := by simp only [wordExcess]; have := hpref_w t; omega
    have hne0 : wordExcess w t ≠ 0 := fun hz ↦ by
      have := Finset.le_max' S t
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩, hz⟩)
      omega
    omega
  let a := w.take (2 * i)
  have ha_mem : a ∈ dyckBoolWords i := by
    rw [mem_dyckBoolWords_iff_counts]
    simp only [wordExcess, ht₀_eq] at ht₀_zero
    rw [ht₀_eq] at ht₀_sum
    refine ⟨by change (w.take (2 * i)).count true = i; omega,
      by change (w.take (2 * i)).count false = i; omega, fun k ↦ ?_⟩
    rw [List.take_take]; exact hpref_w _
  have h2i_lt : 2 * i < w.length := by omega
  have htrue_2i : w[2 * i]'h2i_lt = true := by
    have hpos1 := hafter_pos (2 * i + 1) (by omega) (by omega)
    have hst := wordExcess_succ_of_lt h2i_lt
    rw [ht₀_eq] at ht₀_zero; rw [ht₀_zero] at hst
    rcases Bool.dichotomy (w[2 * i]'h2i_lt) with hf | ht
    · rw [hf] at hst; simp at hst; omega
    · exact ht
  have hlast_lt : 2 * m + 1 < w.length := by omega
  have hfalse_last : w[2 * m + 1]'hlast_lt = false := by
    have hpos_last := hafter_pos (2 * m + 1) (by omega) le_rfl
    have hst := wordExcess_succ_of_lt hlast_lt
    rw [show 2 * m + 1 + 1 = w.length by omega, wordExcess_length, ht_w, hf_w] at hst
    rcases Bool.dichotomy (w[2 * m + 1]'hlast_lt) with hf | ht
    · exact hf
    · rw [ht] at hst; simp at hst; omega
  let b := (w.drop (2 * i + 1)).take (2 * (m - i))
  have hw_decomp : w = a ++ [true] ++ b ++ [false] := by
    have h1 : w = w.take (2 * m + 1) ++ [false] := by
      conv_lhs => rw [← List.take_length (l := w), show w.length = 2 * m + 1 + 1 by omega,
        List.take_succ_eq_append_getElem hlast_lt, hfalse_last]
    have h2 : w.take (2 * m + 1) = w.take (2 * i + 1) ++ b := by
      have hsp := List.take_append_drop (2 * i + 1) (w.take (2 * m + 1))
      rw [List.take_take, min_eq_left (by omega), List.drop_take,
        show 2 * m + 1 - (2 * i + 1) = 2 * (m - i) by omega] at hsp
      exact hsp.symm
    have h3 : w.take (2 * i + 1) = a ++ [true] := by
      rw [List.take_succ_eq_append_getElem h2i_lt, htrue_2i]
    rw [h1, h2, h3]
  have hb_mem : b ∈ dyckBoolWords (m - i) := by
    rw [mem_dyckBoolWords_iff_counts]
    have hta := count_true_of_mem_dyckBoolWords ha_mem
    have hfa := count_false_of_mem_dyckBoolWords ha_mem
    have htb : b.count true = m - i := by
      have h := congrArg (List.count true) hw_decomp; simp [ht_w, hta] at h; omega
    have hfb : b.count false = m - i := by
      have h := congrArg (List.count false) hw_decomp; simp [hf_w, hfa] at h; omega
    have hb_len : b.length = 2 * (m - i) := by
      simp [b, List.length_take, List.length_drop, hw_len]; omega
    have hal : a.length = 2 * i := length_of_mem_dyckBoolWords ha_mem
    refine ⟨htb, hfb, fun k ↦ ?_⟩
    by_cases hk : k ≤ 2 * (m - i)
    · have htake_w : w.take (2 * i + 1 + k) = (a ++ [true]) ++ b.take k := by
        rw [hw_decomp, show (a ++ [true] ++ b ++ [false]).take (2 * i + 1 + k) =
          (a ++ [true] ++ b).take (2 * i + 1 + k) from
          List.take_append_of_le_length (by simp [hal, hb_len]; omega), List.take_append,
          List.take_of_length_le (by simp [hal])]
        simp [hal]
      have ht_tk : (w.take (2 * i + 1 + k)).count true = i + 1 + (b.take k).count true := by
        rw [htake_w]; simp [hta]; omega
      have hf_tk : (w.take (2 * i + 1 + k)).count false = i + (b.take k).count false := by
        rw [htake_w]; simp [hfa]
      have hpos := hafter_pos (2 * i + 1 + k) (by omega) (by omega)
      simp only [wordExcess, ht_tk, hf_tk] at hpos; omega
    · rw [List.take_of_length_le (by omega)]; omega
  exact ⟨i, hi_le, a, ha_mem, b, hb_mem, hw_decomp⟩

/-- For every `m : ℕ`, `bilottaEven m` is a maximal non-overlapping code of block length
`2 * m + 2`. -/
theorem bilottaEven_isMaximal (m : ℕ) :
    IsMaximalIn (IsNonOverlapping (2 * m + 2)) (bilottaEven m) := by
  rw [isMaximalIn_iff_not_insert (fun hsub hD ↦ hD.subset hsub)]
  refine ⟨bilottaEven_isNonOverlapping m, fun w hw_not hins ↦ ?_⟩
  rw [isNonOverlapping_iff] at hins
  rcases hins with ⟨hins_len, hins_no⟩
  have hw_len : w.length = 2 * m + 2 := hins_len w (Finset.mem_insert_self _ _)
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmem_wrap : ∀ {x : List Bool}, x ∈ dyckBoolWords m →
      [true] ++ x ++ [false] ∈ insert w (bilottaEven m) := fun {x} hx ↦ by
    refine Finset.mem_insert_of_mem (slice_zero_subset_bilottaEven m ?_)
    rw [mem_bilottaEvenSlice_iff, Nat.sub_zero]
    exact ⟨[], nil_mem_dyckBoolWords, x, hx, rfl⟩
  let d₀ := List.replicate m true ++ List.replicate m false
  have hu₀_mem := hmem_wrap (replicate_append_mem_dyckBoolWords m)
  have hw_head : w.head hw_ne = true := by
    rcases Bool.dichotomy (w.head hw_ne) with hf | ht
    · exfalso
      have hpref : [false] <+: w := ⟨w.tail, by rw [← hf]; exact List.cons_head_tail hw_ne⟩
      exact hins_no w (Finset.mem_insert_self _ _) _ hu₀_mem [false]
        (by simp) (by simp [hw_len]) hpref ⟨[true] ++ d₀, rfl⟩
    · exact ht
  have hw_last : w.getLast hw_ne = false := by
    rcases Bool.dichotomy (w.getLast hw_ne) with hf | ht
    · exact hf
    · exfalso
      have hsuff : [true] <:+ w :=
        ⟨w.dropLast, by rw [← ht]; exact List.dropLast_append_getLast hw_ne⟩
      exact hins_no _ hu₀_mem w (Finset.mem_insert_self _ _) [true]
        (by simp) (by simp) ⟨d₀ ++ [false], rfl⟩ hsuff
  have h1 : wordExcess w 1 = 1 := by
    have htake1 : w.take 1 = [true] := by
      rcases w with _ | ⟨b, tl⟩; · contradiction
      · simp at hw_head; simp [hw_head]
    simp [wordExcess, htake1]
  by_cases hex_neg : ∃ t, 1 ≤ t ∧ t ≤ 2 * m + 1 ∧ wordExcess w t ≤ -1
  · obtain ⟨k, hk2, hk_hi, hk_prev, _, htake_k, hnonneg⟩ :=
      wordExcess_first_hit (c := -1) le_rfl (by omega) (by omega) h1 hex_neg
    obtain ⟨b, hb, l, hl⟩ := dyck_suffix_of_wordExcess_zero (m := m) (k := k - 1)
      (by omega) (by omega) (by omega) hnonneg
    exact hins_no w (Finset.mem_insert_self _ _) _ (hmem_wrap hb) (w.take k)
      (List.ne_nil_of_length_pos (by rw [List.length_take_of_le (by omega)]; omega))
      (by rw [List.length_take_of_le (by omega)]; omega)
      (List.take_prefix k w) (htake_k ▸ ⟨[true] ++ l, by simp [← hl, List.append_assoc]⟩)
  · push Not at hex_neg
    have hnonneg_2m1 : ∀ t ≤ 2 * m + 1, 0 ≤ wordExcess w t := fun t ht ↦ by
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simp [wordExcess_zero]
      · have := hex_neg t htpos ht; omega
    have hlast_idx : 2 * m + 1 < w.length := by omega
    have hlast_get : w[2 * m + 1]'hlast_idx = false := by
      have hge := List.getLast_eq_getElem hw_ne
      simp only [show w.length - 1 = 2 * m + 1 by omega] at hge
      rw [← hge, hw_last]
    have hstep_end := wordExcess_succ_of_lt hlast_idx
    rw [show 2 * m + 1 + 1 = w.length by omega, hlast_get] at hstep_end
    simp only [Bool.false_eq_true, ↓reduceIte] at hstep_end
    have hend_ge_neg1 : -1 ≤ wordExcess w w.length := by
      have := hnonneg_2m1 (2 * m + 1) le_rfl; omega
    have hsum_full := count_true_add_count_false w
    by_cases hend_ge2 : 2 ≤ wordExcess w w.length
    · obtain ⟨r, hr1, _, s', hs', b, hb, q, hq⟩ :=
        exists_dyck_prefix_of_wordExcess_ge_two (m := m) (w := w) (by omega) (by omega) hend_ge2
      let u := [true] ++ b ++ [false]
      have hu_len : u.length = 2 * m + 2 := by simp [u, length_of_mem_dyckBoolWords hb]
      have hs_len : (true :: s').length = w.length - r := by rw [← hs', List.length_drop]
      exact hins_no u (hmem_wrap hb) w (Finset.mem_insert_self _ _) (true :: s')
        (by simp) (by omega) ⟨q ++ [false], by simp [u, ← hq, List.append_assoc]⟩
        (hs' ▸ List.drop_suffix r w)
    · have hend_zero : wordExcess w w.length = 0 := by
        rw [wordExcess_length] at hend_ge_neg1 hend_ge2 ⊢; omega
      have hw_dyck : w ∈ dyckBoolWords (m + 1) := by
        rw [mem_dyckBoolWords_iff_counts]; rw [wordExcess_length] at hend_zero
        refine ⟨by omega, by omega, fun k ↦ ?_⟩
        by_cases hk : k ≤ 2 * m + 1
        · have := hnonneg_2m1 k hk; simp only [wordExcess] at this; omega
        · rw [List.take_of_length_le (by omega)]; omega
      obtain ⟨i, hi_le, a, ha, b, hb, hw_eq⟩ := dyckBoolWords_succ_last_zero_decomp hw_dyck
      let ub := if Even m then m / 2 else (m + 1) / 2
      by_cases hi_ub : i ≤ ub
      · have hw_ex : w ∈ bilottaEvenExcluded m := by
          by_contra hnot_ex; apply hw_not
          rw [bilottaEven_eq_sdiff, Finset.mem_sdiff]
          exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hi_ub⟩,
            mem_bilottaEvenSlice_iff.mpr ⟨a, ha, b, hb, hw_eq.symm⟩⟩, hnot_ex⟩
        obtain ⟨hodd, a', ha', b', hb', hw_ex_eq⟩ := mem_bilottaEvenExcluded_iff.mp hw_ex
        rcases hodd with ⟨r, rfl⟩
        have hr_div : (2 * r + 1 - 1) / 2 = r := by omega
        rw [hr_div] at ha' hb'
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have ha'_nil := List.eq_nil_of_length_eq_zero (length_of_mem_dyckBoolWords ha')
          have hb'_nil := List.eq_nil_of_length_eq_zero (length_of_mem_dyckBoolWords hb')
          subst ha'_nil hb'_nil
          have hw_tf : w = [true, false, true, false] := by simpa using hw_ex_eq.symm
          subst hw_tf
          exact hins_no _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_self _ _)
            [true, false] (by simp) (by simp) ⟨[true, false], rfl⟩ ⟨[true, false], rfl⟩
        · have htf : [true, false] ∈ dyckBoolWords 1 := by
            simpa using replicate_append_mem_dyckBoolWords 1
          let a_u := [true, false] ++ a'
          have ha_u : a_u ∈ dyckBoolWords (r + 1) := by
            have := append_mem_dyckBoolWords htf ha'; rwa [Nat.add_comm] at this
          let u := a_u ++ [true] ++ a' ++ [false]
          have hu_in_slice : u ∈ bilottaEvenSlice (2 * r + 1) (r + 1) := by
            rw [mem_bilottaEvenSlice_iff, show 2 * r + 1 - (r + 1) = r by omega]
            exact ⟨a_u, ha_u, a', ha', rfl⟩
          have hu_not_ex : u ∉ bilottaEvenExcluded (2 * r + 1) := by
            rw [mem_bilottaEvenExcluded_iff, hr_div]
            rintro ⟨_, c', hc', d', _, heq_u⟩
            have hcl := length_of_mem_dyckBoolWords hc'
            have htake2 := congrArg (List.take 2) heq_u
            have hc_ne : c' ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hc_head_t : c'.head hc_ne = true := by
              have h1_c := count_take_false_le_true_of_mem_dyckBoolWords hc' 1
              rcases c' with _ | ⟨b_c, _⟩; · contradiction
              · cases b_c <;> simp at h1_c ⊢
            have hlhs :
                ([true] ++ c' ++ [false, true] ++ d' ++ [false]).take 2 = [true, true] := by
              rcases c' with _ | ⟨b_c, _⟩; · contradiction
              · simp only [List.head_cons] at hc_head_t; subst hc_head_t; rfl
            have hrhs : u.take 2 = [true, false] := rfl
            rw [hlhs, hrhs] at htake2; simp at htake2
          have hu_mem : u ∈ insert w (bilottaEven (2 * r + 1)) := by
            refine Finset.mem_insert_of_mem ?_
            rw [bilottaEven_eq_sdiff, Finset.mem_sdiff]
            refine ⟨Finset.mem_biUnion.mpr ⟨r + 1, ?_, hu_in_slice⟩, hu_not_ex⟩
            simp only [Nat.not_even_iff_odd.mpr ⟨r, rfl⟩, ↓reduceIte, Finset.mem_Icc]; omega
          let p := [true] ++ a' ++ [false]
          have hal' := length_of_mem_dyckBoolWords ha'
          exact hins_no w (Finset.mem_insert_self _ _) u hu_mem p
            (by simp [p]) (by simp [p, hal', hw_len])
            (hw_ex_eq ▸ ⟨[true] ++ b' ++ [false], by simp [p, List.append_assoc]⟩)
            ⟨a_u, by simp [u, p, List.append_assoc]⟩
      · have hi_pos : 1 ≤ i := by omega
        let j := m - i + 1
        have hj_le_m : j ≤ m := by omega
        have hj_ub : j ≤ ub := by
          by_cases hm : Even m
          · simp only [ub, hm, ↓reduceIte] at hi_ub ⊢
            rcases hm with ⟨r, rfl⟩; omega
          · simp only [ub, hm, ↓reduceIte] at hi_ub ⊢
            rcases Nat.not_even_iff_odd.mp hm with ⟨r, rfl⟩; omega
        let a_u := [true] ++ b ++ [false]
        have ha_u : a_u ∈ dyckBoolWords j := nest_mem_dyckBoolWords hb
        let b_u := List.replicate (m - j) true ++ List.replicate (m - j) false
        have hb_u : b_u ∈ dyckBoolWords (m - j) := replicate_append_mem_dyckBoolWords (m - j)
        let u := a_u ++ [true] ++ b_u ++ [false]
        have hu_in_slice : u ∈ bilottaEvenSlice m j :=
          mem_bilottaEvenSlice_iff.mpr ⟨a_u, ha_u, b_u, hb_u, rfl⟩
        have hu_not_ex : u ∉ bilottaEvenExcluded m := by
          by_cases hm_odd : Odd m
          · intro hex
            have hsub := bilottaEvenExcluded_subset_slice_odd hm_odd hex
            have hne : j ≠ (m + 1) / 2 := by
              simp only [ub, Nat.not_even_iff_odd.mpr hm_odd, ↓reduceIte] at hi_ub
              rcases hm_odd with ⟨r, rfl⟩; omega
            have hm1_le : (m + 1) / 2 ≤ m := by rcases hm_odd with ⟨r, rfl⟩; omega
            exact Finset.disjoint_left.mp (disjoint_bilottaEvenSlice hj_le_m hm1_le hne)
              hu_in_slice hsub
          · simp [bilottaEvenExcluded_def, hm_odd]
        have hu_mem : u ∈ insert w (bilottaEven m) := by
          refine Finset.mem_insert_of_mem ?_
          rw [bilottaEven_eq_sdiff, Finset.mem_sdiff]
          exact ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj_ub⟩,
            hu_in_slice⟩, hu_not_ex⟩
        exact hins_no u hu_mem w (Finset.mem_insert_self _ _) a_u
          (by simp [a_u]) (by simp [u])
          ⟨[true] ++ b_u ++ [false], by simp [u, List.append_assoc]⟩
          (hw_eq ▸ ⟨a, by simp [a_u, List.append_assoc]⟩)

/-- For every `m : ℕ`, `bilottaEven m` is maximal in `nonOverlappingCodes Bool (2 * m + 2)`. -/
theorem bilottaEven_isMaximal_nonOverlappingCodes (m : ℕ) :
    IsMaximalIn (· ∈ nonOverlappingCodes Bool (2 * m + 2)) (bilottaEven m) := by
  have h := bilottaEven_isMaximal m
  rw [isMaximalIn_def] at h ⊢
  exact ⟨mem_nonOverlappingCodes_iff.mpr h.1,
    fun D hD hsub ↦ h.2 D (mem_nonOverlappingCodes_iff.mp hD) hsub⟩

end Papers.arxiv_2410_18458
