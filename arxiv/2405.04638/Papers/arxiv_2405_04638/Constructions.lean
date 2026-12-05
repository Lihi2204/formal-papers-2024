module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Huczynska, Jonathan Jedwab, Laura
   Johnson, "Additive triples in groups of odd prime order", arXiv:2405.04638,
   https://arxiv.org/abs/2405.04638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04638.Defs
public import Papers.arxiv_2405_04638.Multisets

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Achieving the Spectrum Constructively

Formalizes the extremal sum computation and ball-shifting construction proving Theorem 4.1
(`thm:construction`) of Sophie Huczynska, Jonathan Jedwab, and Laura Johnson,
*Additive triples in groups of odd prime order* (`arXiv:2405.04638`).

## Main declarations

- `Papers.arxiv_2405_04638.smallestSubmultiset_urnMultiset_sum`: evaluates the minimum
  `s`-element submultiset sum of `urnMultiset p t` as `tripleLower p s t`.
- `Papers.arxiv_2405_04638.largestSubmultiset_urnMultiset_sum`: evaluates the maximum
  `s`-element submultiset sum of `urnMultiset p t` as `tripleUpper p s t`.
- `Papers.arxiv_2405_04638.exists_finset_addTripleCount_eq_of_mem_Icc`: Theorem 4.1, realizing
  every `r ∈ [f(s, t), g(s, t)]` with `B = {0, 1, ..., t - 1}` for any odd integer `p`.

## Source correspondence

Corresponds to `HucyznskaJedwabJohnson.tex`:
- Section 4 (table of `r₁`, `r₂`, lines 475–499 & 506–542): `smallestSubmultiset_urnMultiset_sum`,
  `largestSubmultiset_urnMultiset_sum`
- Section 4 (`thm:construction`, lines 500–504): `exists_finset_addTripleCount_eq_of_mem_Icc`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04638

open Finset

section ConstructionTheorem

private lemma urnMultiset_sort_of_two_mul_le {p t : ℕ} (h2t : 2 * t ≤ p - 1) :
    (urnMultiset p t).sort (· ≤ ·) =
      List.replicate (p - 2 * t + 1) 0 ++ (ladderMultiset t).sort (· ≤ ·) := by
  have hrep : urnMultiset p t =
      ↑((List.replicate (p - 2 * t + 1) 0 ++ (ladderMultiset t).sort (· ≤ ·) : List ℕ)) := by
    rw [← Multiset.coe_add, Multiset.coe_replicate, Multiset.sort_eq, urnMultiset_def,
      ladderMultiset_def]
    simp only [h2t, ↓reduceIte]
    abel
  rw [hrep, Multiset.coe_sort]
  refine List.mergeSort_eq_self _ ?_
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
    (ladderMultiset t).pairwise_sort (· ≤ ·), ?_⟩
  intro a ha b _
  rw [(List.mem_replicate.mp ha).2]
  exact Nat.zero_le b

private lemma sum_map_add_const (M : Multiset ℕ) (c : ℕ) :
    (M.map (· + c)).sum = M.sum + M.card * c := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih]
    ring

private lemma smallestSubmultiset_urnMultiset_sum_small {p s t : ℕ} (hs1 : 1 ≤ s)
    (ht1 : 1 ≤ t) (h2t : 2 * t ≤ p - 1) (hsp : s ≤ p - 1) :
    (smallestSubmultiset (urnMultiset p t) s).sum = tripleLower p s t := by
  rw [smallestSubmultiset_def, urnMultiset_sort_of_two_mul_le h2t, Multiset.sum_coe]
  by_cases hs : s ≤ p - 2 * t + 1
  · rw [List.take_append_of_le_length (by simpa using hs), List.take_replicate,
      List.sum_replicate, smul_zero, tripleLower_of_le (by omega)]
  · have hn1 : 1 ≤ s - (p - 2 * t + 1) := by omega
    have hnu : s - (p - 2 * t + 1) ≤ 2 * t - 1 := by omega
    have hlen : (List.replicate (p - 2 * t + 1) 0).length ≤ s := by
      simpa using (show p - 2 * t + 1 ≤ s by omega)
    rw [List.take_append, List.take_of_length_le hlen, List.sum_append,
      List.sum_replicate, smul_zero, zero_add, List.length_replicate]
    have hlad := (ladderMultiset_sum_identities hn1 hnu).1
    rw [smallestSubmultiset_def, Multiset.sum_coe] at hlad
    rw [hlad, tripleLower_of_mid (by omega) (by omega)]
    have heq : s - (p - 2 * t + 1) + 1 = s + 2 * t - p := by omega
    rw [heq]

private lemma largestSubmultiset_urnMultiset_sum_small {p s t : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (ht1 : 1 ≤ t) (h2t : 2 * t ≤ p - 1) :
    (largestSubmultiset (urnMultiset p t) s).sum = tripleUpper p s t := by
  have hcard : Multiset.card (urnMultiset p t) = p := card_urnMultiset hp ht1 (by omega)
  rw [largestSubmultiset_def, hcard, urnMultiset_sort_of_two_mul_le h2t, Multiset.sum_coe]
  by_cases hs : s ≤ 2 * t - 1
  · have hge_len : (List.replicate (p - 2 * t + 1) 0).length ≤ p - s := by
      simpa using (show p - 2 * t + 1 ≤ p - s by omega)
    rw [List.drop_append, List.drop_of_length_le hge_len, List.nil_append, List.length_replicate]
    have hcard_lad : Multiset.card (ladderMultiset t) = 2 * t - 1 := by
      rw [← Multiset.length_sort (r := (· ≤ ·)), ladderMultiset_sort ht1, List.length_map,
        List.length_range]
    have hdrop_eq : p - s - (p - 2 * t + 1) = Multiset.card (ladderMultiset t) - s := by
      rw [hcard_lad]; omega
    rw [hdrop_eq]
    have hlad := (ladderMultiset_sum_identities hs1 hs).2
    rw [largestSubmultiset_def, Multiset.sum_coe] at hlad
    rw [hlad, tripleUpper_of_mid (by omega) (by omega)]
  · have hle_len : p - s ≤ (List.replicate (p - 2 * t + 1) 0).length := by
      simpa using (show p - s ≤ p - 2 * t + 1 by omega)
    rw [List.drop_append_of_le_length hle_len, List.sum_append, List.drop_replicate,
      List.sum_replicate, smul_zero, zero_add]
    have htot : ((ladderMultiset t).sort (· ≤ ·)).sum = t ^ 2 := by
      have h1 := (ladderMultiset_sum_identities (n := 2 * t - 1) (u := t) (by omega) le_rfl).1
      rw [smallestSubmultiset_def, Multiset.sum_coe, ladderMultiset_sort ht1,
        ← List.map_take, List.take_range, min_eq_left le_rfl] at h1
      rw [ladderMultiset_sort ht1, h1]
      have h2t1 : (2 * t - 1 + 1) ^ 2 = 4 * t ^ 2 := by
        have : 2 * t - 1 + 1 = 2 * t := by omega
        rw [this]; ring
      rw [h2t1]
      omega
    rw [htot, tripleUpper_of_le (by omega)]

/-- Evaluates the sum `r₁` of the `s` smallest elements of `urnMultiset p t` as `f(s, t)`. -/
lemma smallestSubmultiset_urnMultiset_sum {p s t : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    (smallestSubmultiset (urnMultiset p t) s).sum = tripleLower p s t := by
  by_cases h2t : 2 * t ≤ p - 1
  · exact smallestSubmultiset_urnMultiset_sum_small hs1 ht1 h2t hsp
  · have h2t_ge : p + 1 ≤ 2 * t := by
      obtain ⟨k, rfl⟩ := hp
      omega
    have hshift := urnMultiset_shift htp h2t_ge
    set t' := p - t
    set c := 2 * t - p
    have hsort_shift : ∀ (M : Multiset ℕ),
        (M.map (· + c)).sort (· ≤ ·) = (M.sort (· ≤ ·)).map (· + c) := fun M ↦ by
      symm
      exact Multiset.map_sort (· + c) M (· ≤ ·) (· ≤ ·)
        (fun _ _ _ _ ↦ Nat.add_le_add_iff_right.symm)
    have hsum_shift : smallestSubmultiset (urnMultiset p t) s =
        (smallestSubmultiset (urnMultiset p t') s).map (· + c) := by
      rw [smallestSubmultiset_def, hshift, hsort_shift, ← List.map_take, ← Multiset.map_coe,
        ← smallestSubmultiset_def]
    have hcard_small : Multiset.card (smallestSubmultiset (urnMultiset p t') s) = s := by
      refine card_smallestSubmultiset ?_
      rw [card_urnMultiset hp (by omega) (by omega)]
      omega
    have hih : (smallestSubmultiset (urnMultiset p t') s).sum = tripleLower p s t' :=
      smallestSubmultiset_urnMultiset_sum_small hs1 (by omega) (by omega) hsp
    rw [hsum_shift, sum_map_add_const, hcard_small, hih]
    by_cases hs : s ≤ c + 1
    · have hlow' : tripleLower p s t' = 0 := tripleLower_of_le (by omega)
      have hlow : tripleLower p s t = s * c := tripleLower_of_ge hp hs1 (by omega)
      rw [hlow', hlow, zero_add]
    · have hlow' : tripleLower p s t' = (s + 2 * t' - p) ^ 2 / 4 :=
        tripleLower_of_mid (by omega) (by omega)
      have hlow : tripleLower p s t = (s + 2 * t - p) ^ 2 / 4 :=
        tripleLower_of_mid (by omega) (by omega)
      rw [hlow', hlow]
      have hd1' : s + 2 * t' - p = s - c := by omega
      have hd2' : s + 2 * t - p = (s - c) + 2 * c := by omega
      rw [hd1', hd2']
      have hsq' : ((s - c) + 2 * c) ^ 2 = (s - c) ^ 2 + 4 * (s * c) := by
        zify [show c ≤ s by omega]
        ring
      rw [hsq']
      omega

/-- Evaluates the sum `r₂` of the `s` largest elements of `urnMultiset p t` as `g(s, t)`. -/
lemma largestSubmultiset_urnMultiset_sum {p s t : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    (largestSubmultiset (urnMultiset p t) s).sum = tripleUpper p s t := by
  by_cases h2t : 2 * t ≤ p - 1
  · exact largestSubmultiset_urnMultiset_sum_small hp hs1 hsp ht1 h2t
  · have h2t_ge : p + 1 ≤ 2 * t := by
      obtain ⟨k, rfl⟩ := hp
      omega
    have hshift := urnMultiset_shift htp h2t_ge
    set t' := p - t
    set c := 2 * t - p
    have hsort_shift : ∀ (M : Multiset ℕ),
        (M.map (· + c)).sort (· ≤ ·) = (M.sort (· ≤ ·)).map (· + c) := fun M ↦ by
      symm
      exact Multiset.map_sort (· + c) M (· ≤ ·) (· ≤ ·)
        (fun _ _ _ _ ↦ Nat.add_le_add_iff_right.symm)
    have hcard_eq : Multiset.card (urnMultiset p t) = Multiset.card (urnMultiset p t') := by
      rw [hshift, Multiset.card_map]
    have hsum_shift : largestSubmultiset (urnMultiset p t) s =
        (largestSubmultiset (urnMultiset p t') s).map (· + c) := by
      rw [largestSubmultiset_def, hcard_eq, hshift, hsort_shift, ← List.map_drop,
        ← Multiset.map_coe, ← largestSubmultiset_def]
    have hcard_large : Multiset.card (largestSubmultiset (urnMultiset p t') s) = s := by
      refine card_largestSubmultiset ?_
      rw [card_urnMultiset hp (by omega) (by omega)]
      omega
    have hih : (largestSubmultiset (urnMultiset p t') s).sum = tripleUpper p s t' :=
      largestSubmultiset_urnMultiset_sum_small hp hs1 hsp (by omega) (by omega)
    rw [hsum_shift, sum_map_add_const, hcard_large, hih]
    by_cases hs : s ≤ 2 * t' - 1
    · have hupp' : tripleUpper p s t' = (s * (4 * t' - s) + 3) / 4 :=
        tripleUpper_of_mid (by omega) (by omega)
      have hupp : tripleUpper p s t = (s * (4 * t - s) + 3) / 4 :=
        tripleUpper_of_mid (by omega) (by omega)
      rw [hupp', hupp]
      have hid : s * (4 * t - s) + 3 = s * (4 * t' - s) + 3 + 4 * (s * c) := by
        zify [show s ≤ 4 * t' by omega, show s ≤ 4 * t by omega]
        have hc : (c : ℤ) = 2 * t - p := by omega
        have ht' : (t' : ℤ) = p - t := by omega
        rw [hc, ht']
        ring
      rw [hid]
      omega
    · have hupp' : tripleUpper p s t' = t' ^ 2 := tripleUpper_of_le (by omega)
      have hupp : tripleUpper p s t = s * c + t' ^ 2 := tripleUpper_of_ge hs1 hsp (by omega)
      rw [hupp', hupp]
      omega

private lemma mem_sum_replicate_iff (s : Finset ℕ) (y : ℕ) :
    y ∈ (∑ k ∈ s, Multiset.replicate 2 k) ↔ y ∈ s := by
  induction s using Finset.induction with
  | empty => simp
  | insert z s hz ih =>
    rw [Finset.sum_insert hz, Multiset.mem_add, ih, Multiset.mem_replicate, Finset.mem_insert]
    simp

private lemma urnMultiset_bounds {p t : ℕ} (hp : Odd p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    let lo := if 2 * t ≤ p - 1 then 0 else 2 * t - p
    (∀ x ∈ urnMultiset p t, lo ≤ x ∧ x ≤ t) ∧
      (∀ x, lo ≤ x → x ≤ t → x ∈ urnMultiset p t) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, rfl⟩ := hp
    omega
  dsimp only
  by_cases h2t : 2 * t ≤ p - 1
  · rw [urnMultiset_def]
    simp only [h2t, ↓reduceIte]
    have hpos : p - 2 * t + 1 ≠ 0 := by omega
    simp only [Multiset.mem_add, Multiset.mem_replicate, ne_eq, hpos, not_false_eq_true,
      true_and, mem_sum_replicate_iff, Finset.mem_Ico, Multiset.mem_singleton]
    constructor
    · rintro ((h0 | ⟨h1, ht⟩) | ht) <;> omega
    · intro x _ hx
      by_cases hx0 : x = 0
      · exact Or.inl (Or.inl hx0)
      · by_cases hxt : x = t
        · exact Or.inr hxt
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)
  · rw [urnMultiset_def]
    simp only [h2t, ↓reduceIte]
    have hpos : 2 * t - p + 1 ≠ 0 := by omega
    simp only [Multiset.mem_add, Multiset.mem_replicate, ne_eq, hpos, not_false_eq_true,
      true_and, mem_sum_replicate_iff, Finset.mem_Ico, Multiset.mem_singleton]
    constructor
    · rintro ((h0 | ⟨h1, ht⟩) | ht) <;> omega
    · intro x hlo hx
      by_cases hxlo : x = 2 * t - p
      · exact Or.inl (Or.inl hxlo)
      · by_cases hxt : x = t
        · exact Or.inr hxt
        · exact Or.inl (Or.inr ⟨by omega, by omega⟩)

private lemma multiset_sum_le_card_mul (s : Multiset ℕ) (k : ℕ) (hs : ∀ x ∈ s, x ≤ k) :
    s.sum ≤ s.card * k := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha : a ≤ k := hs a (Multiset.mem_cons_self _ _)
    have hs' : s.sum ≤ s.card * k := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma card_mul_le_multiset_sum (s : Multiset ℕ) (k : ℕ) (hs : ∀ x ∈ s, k ≤ x) :
    s.card * k ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    have ha : k ≤ a := hs a (Multiset.mem_cons_self _ _)
    have hs' : s.card * k ≤ s.sum := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma exists_shift_step_of_lt_sum {M N₀ N₁ : Multiset ℕ} {lo hi : ℕ}
    (hM_mem : ∀ x, lo ≤ x → x ≤ hi → x ∈ M)
    (hM_bd : ∀ x ∈ M, lo ≤ x ∧ x ≤ hi)
    (hN₀ : N₀ ≤ M) (hN₁ : N₁ ≤ M) (hcard : N₀.card = N₁.card) (hsum : N₀.sum < N₁.sum) :
    ∃ N' ≤ M, N'.card = N₀.card ∧ N'.sum = N₀.sum + 1 := by
  have hex : ∃ x ∈ N₀, ∃ y ∈ M - N₀, x < y := by
    by_contra hnone
    push Not at hnone
    have hle_diff : ∀ x ∈ N₀ - N₁, ∀ y ∈ N₁ - N₀, y ≤ x := fun x hx y hy ↦ by
      have hxN₀ : x ∈ N₀ := Multiset.mem_of_le tsub_le_self hx
      have hy_count : Multiset.count y N₀ < Multiset.count y M := by
        have hc1 := Multiset.count_le_of_le y hN₁
        have hy_diff : 0 < Multiset.count y (N₁ - N₀) := Multiset.count_pos.mpr hy
        rw [Multiset.count_sub] at hy_diff
        omega
      have hy_sub : y ∈ M - N₀ := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
      exact hnone x hxN₀ y hy_sub
    have hcard_diff : (N₀ - N₁).card = (N₁ - N₀).card := by
      have h1 : (N₀ - N₁).card + (N₀ ∩ N₁).card = N₀.card := by
        rw [← Multiset.card_add, Multiset.sub_add_inter]
      have h2 : (N₁ - N₀).card + (N₀ ∩ N₁).card = N₁.card := by
        rw [← Multiset.card_add, Multiset.inter_comm, Multiset.sub_add_inter]
      omega
    have hsum_le : (N₁ - N₀).sum ≤ (N₀ - N₁).sum := by
      rcases eq_or_ne (N₀ - N₁) 0 with h0 | hne
      · have h0' : (N₁ - N₀).card = 0 := by rw [← hcard_diff, h0, Multiset.card_zero]
        rw [h0, Multiset.card_eq_zero.mp h0']
      · obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hne
        have hfin : (N₀ - N₁).toFinset.Nonempty := ⟨w, Multiset.mem_toFinset.mpr hw⟩
        set x₀ := (N₀ - N₁).toFinset.min' hfin
        have hx₀_mem : x₀ ∈ N₀ - N₁ := Multiset.mem_toFinset.mp (Finset.min'_mem _ hfin)
        have h1 : (N₁ - N₀).sum ≤ (N₁ - N₀).card * x₀ :=
          multiset_sum_le_card_mul (N₁ - N₀) x₀ fun y hy ↦ hle_diff x₀ hx₀_mem y hy
        have h2 : (N₀ - N₁).card * x₀ ≤ (N₀ - N₁).sum :=
          card_mul_le_multiset_sum (N₀ - N₁) x₀ fun x hx ↦
            Finset.min'_le _ x (Multiset.mem_toFinset.mpr hx)
        rw [hcard_diff] at h2
        exact h1.trans h2
    have hsum_eq1 : (N₀ - N₁).sum + (N₀ ∩ N₁).sum = N₀.sum := by
      rw [← Multiset.sum_add, Multiset.sub_add_inter]
    have hsum_eq2 : (N₁ - N₀).sum + (N₀ ∩ N₁).sum = N₁.sum := by
      rw [← Multiset.sum_add, Multiset.inter_comm, Multiset.sub_add_inter]
    omega
  obtain ⟨x, hxN₀, y, hy_diff, hxy⟩ := hex
  have hx_bd : lo ≤ x ∧ x ≤ hi := hM_bd x (Multiset.mem_of_le hN₀ hxN₀)
  have hy_bd : lo ≤ y ∧ y ≤ hi := hM_bd y (Multiset.mem_of_le tsub_le_self hy_diff)
  have hS : (Finset.Ioc x y).filter (fun z ↦ z ∈ M - N₀) |>.Nonempty :=
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hxy, le_rfl⟩, hy_diff⟩⟩
  set z := ((Finset.Ioc x y).filter fun z ↦ z ∈ M - N₀).min' hS
  have hz_mem : z ∈ (Finset.Ioc x y).filter fun z ↦ z ∈ M - N₀ := Finset.min'_mem _ hS
  have hxz : x < z := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz_mem).1).1
  have hzy : z ≤ y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hz_mem).1).2
  have hz_diff : z ∈ M - N₀ := (Finset.mem_filter.mp hz_mem).2
  have hz1_mem_N₀ : z - 1 ∈ N₀ := by
    by_cases hzx : z - 1 = x
    · exact hzx ▸ hxN₀
    · have hx_lt : x < z - 1 := by omega
      have hnot : z - 1 ∉ M - N₀ := fun hmem ↦ by
        have hle : z ≤ z - 1 := Finset.min'_le _ (z - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hx_lt, by omega⟩, hmem⟩)
        omega
      have hz1_M : z - 1 ∈ M := hM_mem (z - 1) (by omega) (by omega)
      have hcM : 0 < Multiset.count (z - 1) M := Multiset.count_pos.mpr hz1_M
      have hcSub : Multiset.count (z - 1) (M - N₀) = 0 := Multiset.count_eq_zero.mpr hnot
      rw [Multiset.count_sub] at hcSub
      exact Multiset.count_pos.mp (by omega)
  refine ⟨z ::ₘ N₀.erase (z - 1), ?_, ?_, ?_⟩
  · rw [Multiset.le_iff_count]
    intro w
    by_cases hwz : w = z
    · subst hwz
      have hcz : 0 < Multiset.count z (M - N₀) := Multiset.count_pos.mpr hz_diff
      rw [Multiset.count_sub] at hcz
      have hne : z ≠ z - 1 := by omega
      rw [Multiset.count_cons_self, Multiset.count_erase_of_ne hne]
      omega
    · rw [Multiset.count_cons_of_ne hwz]
      exact (Multiset.count_le_of_le w (Multiset.erase_le _ _)).trans
        (Multiset.count_le_of_le w hN₀)
  · have hcard_erase := congrArg Multiset.card (Multiset.cons_erase hz1_mem_N₀)
    rw [Multiset.card_cons] at hcard_erase
    rw [Multiset.card_cons]
    exact hcard_erase
  · have hsum_erase : (N₀.erase (z - 1)).sum + (z - 1) = N₀.sum := by
      have hcons := Multiset.cons_erase hz1_mem_N₀
      have := congrArg Multiset.sum hcons
      rw [Multiset.sum_cons] at this
      omega
    rw [Multiset.sum_cons]
    omega

/-- **Theorem 4.1 (`thm:construction`)**: for an odd integer `p`, `1 ≤ s, t ≤ p - 1`,
`B = {0, 1, ..., t - 1}`, and any integer `r ∈ [f(s, t), g(s, t)]`, there is a subset
`A ⊆ ZMod p` of cardinality `s` with `r(A, B, B) = r`. -/
theorem exists_finset_addTripleCount_eq_of_mem_Icc {p s t r : ℕ} (hp : Odd p)
    (hs1 : 1 ≤ s) (hsp : s ≤ p - 1) (ht1 : 1 ≤ t) (htp : t ≤ p - 1)
    (hr1 : tripleLower p s t ≤ r) (hr2 : r ≤ tripleUpper p s t) :
    ∃ A : Finset (ZMod p), #A = s ∧
      addTripleCount A (zmodInterval p 0 t) (zmodInterval p 0 t) = r := by
  rw [addTripleCount_zmodInterval_iff_submultiset hp ht1 htp]
  set M := urnMultiset p t
  have hcardM : M.card = p := card_urnMultiset hp ht1 htp
  set N₀ := smallestSubmultiset M s
  set N₁ := largestSubmultiset M s
  have hN₀_le : N₀ ≤ M := smallestSubmultiset_le M s
  have hN₁_le : N₁ ≤ M := largestSubmultiset_le M s
  have hN₀_card : N₀.card = s := card_smallestSubmultiset (by omega)
  have hN₁_card : N₁.card = s := card_largestSubmultiset (by omega)
  have hN₀_sum : N₀.sum = tripleLower p s t :=
    smallestSubmultiset_urnMultiset_sum hp hs1 hsp ht1 htp
  have hN₁_sum : N₁.sum = tripleUpper p s t :=
    largestSubmultiset_urnMultiset_sum hp hs1 hsp ht1 htp
  obtain ⟨hbd, hmem⟩ := urnMultiset_bounds hp ht1 htp
  have hivt : ∀ d : ℕ, d ≤ N₁.sum - N₀.sum → N₀.sum + d ≤ N₁.sum →
      ∃ N ≤ M, N.card = s ∧ N.sum = N₀.sum + d := by
    intro d
    induction d with
    | zero =>
      intro _ _
      exact ⟨N₀, hN₀_le, hN₀_card, rfl⟩
    | succ d ih =>
      intro hd1 hd2
      obtain ⟨N, hN_le, hN_card, hN_sum⟩ := ih (by omega) (by omega)
      have hlt : N.sum < N₁.sum := by omega
      obtain ⟨N', hN'_le, hN'_card, hN'_sum⟩ :=
        exists_shift_step_of_lt_sum hmem hbd hN_le hN₁_le (by omega) hlt
      exact ⟨N', hN'_le, by omega, by omega⟩
  obtain ⟨N, hN_le, hN_card, hN_sum⟩ := hivt (r - N₀.sum) (by omega) (by omega)
  exact ⟨N, hN_le, hN_card, by omega⟩

end ConstructionTheorem

end Papers.arxiv_2405_04638
