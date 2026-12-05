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

public import Mathlib.Data.Multiset.Sort
public import Papers.arxiv_2405_04638.Defs
public import Papers.arxiv_2405_04638.Preliminaries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balls-and-Urns Multiset, Ladder Sum Identities, and Multiset Equivalence

Formalizes Figure 1, Lemma 4.2 (`lem:multiset`), and Lemma 4.3 (`lem:sum-identities`) of
Sophie Huczynska, Jonathan Jedwab, and Laura Johnson,
*Additive triples in groups of odd prime order* (`arXiv:2405.04638`).

## Main declarations

- `Papers.arxiv_2405_04638.urnMultiset`: the balls-and-urns multiset `M` of cardinality `p`
  depicted in Figure 1 for `2t ≤ p - 1` and `2t ≥ p + 1`.
- `Papers.arxiv_2405_04638.ladderMultiset`, `Papers.arxiv_2405_04638.smallestSubmultiset`,
  `Papers.arxiv_2405_04638.largestSubmultiset`: the ladder multiset `{1, 1, ..., u - 1, u - 1, u}`
  and canonical `n`-element extreme submultisets.
- `Papers.arxiv_2405_04638.ladderMultiset_sum_identities`: Lemma 4.3, sums of the `n` smallest
  and `n` largest elements of `{1, 1, ..., u - 1, u - 1, u}`.
- `Papers.arxiv_2405_04638.card_vadd_zmodInterval_inter`,
  `Papers.arxiv_2405_04638.map_card_vadd_zmodInterval_inter`,
  `Papers.arxiv_2405_04638.addTripleCount_zmodInterval_iff_submultiset`: Claim (`eqn:a-a`) and
  Lemma 4.2, characterizing realizable values `r(A, B, B) = r` for `B = {0, 1, ..., t - 1}` as
  `s`-element submultiset sums of `M`.

## Source correspondence

Corresponds to `HucyznskaJedwabJohnson.tex`:
- Section 4 (`fig:M`): `urnMultiset`, `card_urnMultiset`, `map_card_vadd_zmodInterval_inter`
- Section 4 (`lem:multiset`, `eqn:a-a`): `card_vadd_zmodInterval_inter`,
  `addTripleCount_zmodInterval_iff_submultiset`
- Section 4 (`lem:sum-identities`): `ladderMultiset_sum_identities`,
  `sum_smallestSubmultiset_le`, `sum_le_largestSubmultiset`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_04638

open Finset
open scoped Pointwise

section MultisetDefs

/-- The balls-and-urns multiset `M` of Figure 1: for `2t ≤ p - 1`, `p - 2t + 1` copies of `0`,
two copies each of `1, ..., t - 1`, and one copy of `t`; for `2t ≥ p + 1`, `2t - p + 1` copies of
`2t - p`, two copies each of `2t - p + 1, ..., t - 1`, and one copy of `t`. -/
def urnMultiset (p t : ℕ) : Multiset ℕ :=
  if 2 * t ≤ p - 1 then
    Multiset.replicate (p - 2 * t + 1) 0 +
      (∑ k ∈ Finset.Ico 1 t, Multiset.replicate 2 k) + {t}
  else
    Multiset.replicate (2 * t - p + 1) (2 * t - p) +
      (∑ k ∈ Finset.Ico (2 * t - p + 1) t, Multiset.replicate 2 k) + {t}

lemma urnMultiset_def (p t : ℕ) :
    urnMultiset p t =
      if 2 * t ≤ p - 1 then
        Multiset.replicate (p - 2 * t + 1) 0 +
          (∑ k ∈ Finset.Ico 1 t, Multiset.replicate 2 k) + {t}
      else
        Multiset.replicate (2 * t - p + 1) (2 * t - p) +
          (∑ k ∈ Finset.Ico (2 * t - p + 1) t, Multiset.replicate 2 k) + {t} := by
  rfl

/-- The ladder multiset `{1, 1, 2, 2, ..., u - 1, u - 1} ∪ {u}`. -/
def ladderMultiset (u : ℕ) : Multiset ℕ :=
  (∑ k ∈ Finset.Ico 1 u, Multiset.replicate 2 k) + {u}

lemma ladderMultiset_def (u : ℕ) :
    ladderMultiset u = (∑ k ∈ Finset.Ico 1 u, Multiset.replicate 2 k) + {u} := by
  rfl

/-- The multiset of the `n` smallest elements of `M : Multiset ℕ`. -/
def smallestSubmultiset (M : Multiset ℕ) (n : ℕ) : Multiset ℕ :=
  ↑((M.sort (· ≤ ·)).take n)

lemma smallestSubmultiset_def (M : Multiset ℕ) (n : ℕ) :
    smallestSubmultiset M n = ↑((M.sort (· ≤ ·)).take n) := by
  rfl

/-- The multiset of the `n` largest elements of `M : Multiset ℕ`. -/
def largestSubmultiset (M : Multiset ℕ) (n : ℕ) : Multiset ℕ :=
  ↑((M.sort (· ≤ ·)).drop (Multiset.card M - n))

lemma largestSubmultiset_def (M : Multiset ℕ) (n : ℕ) :
    largestSubmultiset M n = ↑((M.sort (· ≤ ·)).drop (Multiset.card M - n)) := by
  rfl

lemma smallestSubmultiset_le (M : Multiset ℕ) (n : ℕ) : smallestSubmultiset M n ≤ M := by
  rw [smallestSubmultiset_def]
  have hsub : List.Sublist ((M.sort (· ≤ ·)).take n) (M.sort (· ≤ ·)) := List.take_sublist n _
  have hle : (↑((M.sort (· ≤ ·)).take n) : Multiset ℕ) ≤ ↑(M.sort (· ≤ ·)) :=
    Multiset.coe_le.mpr hsub.subperm
  simpa [Multiset.sort_eq] using hle

lemma largestSubmultiset_le (M : Multiset ℕ) (n : ℕ) : largestSubmultiset M n ≤ M := by
  rw [largestSubmultiset_def]
  have hsub : List.Sublist ((M.sort (· ≤ ·)).drop (Multiset.card M - n)) (M.sort (· ≤ ·)) :=
    List.drop_sublist _ _
  have hle : (↑((M.sort (· ≤ ·)).drop (Multiset.card M - n)) : Multiset ℕ) ≤
      ↑(M.sort (· ≤ ·)) := Multiset.coe_le.mpr hsub.subperm
  simpa [Multiset.sort_eq] using hle

lemma card_smallestSubmultiset {M : Multiset ℕ} {n : ℕ} (hn : n ≤ Multiset.card M) :
    Multiset.card (smallestSubmultiset M n) = n := by
  rw [smallestSubmultiset_def, Multiset.coe_card, List.length_take, Multiset.length_sort]
  exact min_eq_left hn

lemma card_largestSubmultiset {M : Multiset ℕ} {n : ℕ} (hn : n ≤ Multiset.card M) :
    Multiset.card (largestSubmultiset M n) = n := by
  rw [largestSubmultiset_def, Multiset.coe_card, List.length_drop, Multiset.length_sort]
  omega

private lemma list_sum_take_cons_le :
    ∀ {k : ℕ} {a : ℕ} {L : List ℕ},
      (a :: L).Pairwise (· ≤ ·) → k ≤ L.length →
        ((a :: L).take k).sum ≤ (L.take k).sum
  | 0, _, _, _, _ => by simp
  | _ + 1, _, [], _, hk => by simp at hk
  | k + 1, a, b :: L', hp, hk => by
    simp only [List.take_succ_cons, List.sum_cons]
    have hab : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbL : (b :: L').Pairwise (· ≤ ·) := (List.pairwise_cons.mp hp).2
    have hih := list_sum_take_cons_le (k := k) hbL (by simpa using Nat.le_of_succ_le_succ hk)
    omega

private lemma list_sum_take_le_of_sublist {L B : List ℕ}
    (hL : L.Pairwise (· ≤ ·)) (hsub : List.Sublist B L) :
    (L.take B.length).sum ≤ B.sum := by
  induction hsub with
  | slnil => simp
  | cons _ h ih =>
    have hL' : _ := (List.pairwise_cons.mp hL).2
    have htake := list_sum_take_cons_le hL h.length_le
    exact htake.trans (ih hL')
  | cons_cons _ h ih =>
    simp only [List.length_cons, List.take_succ_cons, List.sum_cons]
    have hih := ih (List.pairwise_cons.mp hL).2
    omega

lemma sum_smallestSubmultiset_le {M N : Multiset ℕ} (hN : N ≤ M) :
    (smallestSubmultiset M (Multiset.card N)).sum ≤ N.sum := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep N
  have hl' : (↑l : Multiset ℕ) = N := hl
  rw [← hl', smallestSubmultiset_def, Multiset.sum_coe, Multiset.sum_coe]
  have hsub : l.Subperm (M.sort (· ≤ ·)) := by
    rw [← Multiset.coe_le, Multiset.sort_eq, hl']
    exact hN
  obtain ⟨B, hperm, hsubl⟩ := hsub
  have hsum : l.sum = B.sum := hperm.sum_eq.symm
  have hlen : (↑l : Multiset ℕ).card = B.length := by
    rw [Multiset.coe_card]
    exact hperm.length_eq.symm
  rw [hlen, hsum]
  exact list_sum_take_le_of_sublist (M.pairwise_sort (· ≤ ·)) hsubl

lemma sum_le_largestSubmultiset {M N : Multiset ℕ} (hN : N ≤ M) :
    N.sum ≤ (largestSubmultiset M (Multiset.card N)).sum := by
  have hcompl_card : Multiset.card (M - N) = Multiset.card M - Multiset.card N :=
    Multiset.card_sub hN
  have hmin := sum_smallestSubmultiset_le (tsub_le_self : M - N ≤ M)
  rw [hcompl_card] at hmin
  have hsplit : smallestSubmultiset M (Multiset.card M - Multiset.card N) +
      largestSubmultiset M (Multiset.card N) = M := by
    rw [smallestSubmultiset_def, largestSubmultiset_def, Multiset.coe_add,
      List.take_append_drop, Multiset.sort_eq]
  have hsum_split : (smallestSubmultiset M (Multiset.card M - Multiset.card N)).sum +
      (largestSubmultiset M (Multiset.card N)).sum = M.sum := by
    rw [← Multiset.sum_add, hsplit]
  have hsum_MN : (M - N).sum + N.sum = M.sum := by
    rw [← Multiset.sum_add, tsub_add_cancel_of_le hN]
  omega

end MultisetDefs

section LadderSumIdentities

lemma card_urnMultiset {p t : ℕ} (hp : Odd p) (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    Multiset.card (urnMultiset p t) = p := by
  rw [urnMultiset_def]
  have hp3 : 3 ≤ p := by
    obtain ⟨k, rfl⟩ := hp
    omega
  by_cases h2t : 2 * t ≤ p - 1
  · simp [h2t]
    omega
  · simp [h2t]
    omega

private lemma map_sum_replicate {s : Finset ℕ} (f : ℕ → ℕ) :
    (∑ k ∈ s, Multiset.replicate 2 k).map f = ∑ k ∈ s, Multiset.replicate 2 (f k) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Multiset.map_add, ih, Multiset.map_replicate,
      Finset.sum_insert hx]

lemma urnMultiset_shift {p t : ℕ} (htp : t ≤ p - 1) (h2t : p + 1 ≤ 2 * t) :
    urnMultiset p t = (urnMultiset p (p - t)).map (· + (2 * t - p)) := by
  have h2t' : 2 * (p - t) ≤ p - 1 := by omega
  have h2t_not : ¬ (2 * t ≤ p - 1) := by omega
  rw [urnMultiset_def, urnMultiset_def]
  simp only [h2t_not, h2t', ↓reduceIte, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_singleton, map_sum_replicate]
  have h0 : 0 + (2 * t - p) = 2 * t - p := zero_add _
  have hc : p - 2 * (p - t) + 1 = 2 * t - p + 1 := by omega
  have ht : p - t + (2 * t - p) = t := by omega
  rw [h0, hc, ht]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
  symm
  refine Finset.sum_bij (fun k _ ↦ k + (2 * t - p)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk ⊢
    omega
  · intro k₁ _ k₂ _ hk
    omega
  · intro m hm
    rw [Finset.mem_Ico] at hm
    exact ⟨m - (2 * t - p), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private lemma ladderMultiset_eq_range_map {u : ℕ} (hu : 1 ≤ u) :
    ladderMultiset u = ↑((List.range (2 * u - 1)).map fun i ↦ i / 2 + 1) := by
  induction u, hu using Nat.le_induction with
  | base =>
    simp [ladderMultiset_def]
  | succ u hu ih =>
    have hico : Finset.Ico 1 (u + 1) = insert u (Finset.Ico 1 u) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [ladderMultiset_def, hico, Finset.sum_insert Finset.right_notMem_Ico,
      add_comm (Multiset.replicate 2 u)]
    have hpred : ladderMultiset u = (∑ k ∈ Finset.Ico 1 u, Multiset.replicate 2 k) + {u} :=
      ladderMultiset_def u
    have hsplit : (∑ k ∈ Finset.Ico 1 u, Multiset.replicate 2 k) + Multiset.replicate 2 u +
        {u + 1} = ladderMultiset u + ({u} + {u + 1}) := by
      rw [hpred]
      have hrep : Multiset.replicate 2 u = ({u} : Multiset ℕ) + {u} := by
        simp [Multiset.replicate_succ]
      rw [hrep]
      abel
    rw [hsplit, ih]
    have hlen : 2 * (u + 1) - 1 = (2 * u - 1) + 2 := by omega
    rw [hlen, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.map_singleton, List.map_singleton, ← Multiset.coe_add, ← Multiset.coe_add]
    have h1 : (2 * u - 1) / 2 + 1 = u := by omega
    have h2 : (2 * u - 1 + 1) / 2 + 1 = u + 1 := by omega
    rw [h1, h2, ← add_assoc]
    rfl

private lemma pairwise_range_map_ladder (n : ℕ) :
    ((List.range n).map fun i ↦ i / 2 + 1).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun {a b} hab ↦ by omega

private lemma list_sum_ladder_take (n : ℕ) :
    ((List.range n).map fun i ↦ i / 2 + 1).sum = (n + 1) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · set q := n / 2
      have hn : n = 2 * q := by omega
      have h1 : (2 * q + 1) ^ 2 / 4 = q * (q + 1) := by
        have hsq : (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 := by ring
        omega
      have h2 : (2 * q + 1 + 1) ^ 2 / 4 = (q + 1) ^ 2 := by
        have hsq : (2 * q + 1 + 1) ^ 2 = 4 * ((q + 1) ^ 2) := by ring
        omega
      rw [hn, h1, h2]
      ring
    · set q := n / 2
      have hn : n = 2 * q + 1 := by omega
      have h1 : (2 * q + 1 + 1) ^ 2 / 4 = (q + 1) ^ 2 := by
        have hsq : (2 * q + 1 + 1) ^ 2 = 4 * ((q + 1) ^ 2) := by ring
        omega
      have h2 : (2 * q + 1 + 1 + 1) ^ 2 / 4 = (q + 1) * (q + 2) := by
        have hsq : (2 * q + 1 + 1 + 1) ^ 2 = 4 * ((q + 1) * (q + 2)) + 1 := by ring
        omega
      rw [hn, h1, h2]
      ring

lemma ladderMultiset_sort {u : ℕ} (hu : 1 ≤ u) :
    (ladderMultiset u).sort (· ≤ ·) = (List.range (2 * u - 1)).map fun i ↦ i / 2 + 1 := by
  rw [ladderMultiset_eq_range_map hu, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (pairwise_range_map_ladder _)

/-- **Lemma 4.3 (`lem:sum-identities`)**: for `1 ≤ n ≤ 2u - 1`, the sum of the `n` smallest
elements of `{1, 1, ..., u - 1, u - 1, u}` is `⌊(n + 1)^2 / 4⌋`, and the sum of the `n` largest
elements is `⌈n(4u - n) / 4⌉`. -/
theorem ladderMultiset_sum_identities {n u : ℕ} (hn1 : 1 ≤ n) (hnu : n ≤ 2 * u - 1) :
    (smallestSubmultiset (ladderMultiset u) n).sum = (n + 1) ^ 2 / 4 ∧
      (largestSubmultiset (ladderMultiset u) n).sum = (n * (4 * u - n) + 3) / 4 := by
  have hu : 1 ≤ u := by omega
  have hcard : Multiset.card (ladderMultiset u) = 2 * u - 1 := by
    rw [ladderMultiset_eq_range_map hu, Multiset.coe_card, List.length_map, List.length_range]
  have hsmall : (smallestSubmultiset (ladderMultiset u) n).sum = (n + 1) ^ 2 / 4 := by
    rw [smallestSubmultiset_def, ladderMultiset_sort hu, Multiset.sum_coe, ← List.map_take,
      List.take_range, min_eq_left hnu, list_sum_ladder_take]
  refine ⟨hsmall, ?_⟩
  rw [largestSubmultiset_def, ladderMultiset_sort hu, Multiset.sum_coe, hcard]
  set m := 2 * u - 1 - n
  have htot : ((List.range (2 * u - 1)).map fun i ↦ i / 2 + 1).sum = u ^ 2 := by
    rw [list_sum_ladder_take]
    have h2u : (2 * u - 1 + 1) ^ 2 = 4 * u ^ 2 := by
      have : 2 * u - 1 + 1 = 2 * u := by omega
      rw [this]; ring
    rw [h2u]
    omega
  have htake : (((List.range (2 * u - 1)).map fun i ↦ i / 2 + 1).take m).sum =
      (m + 1) ^ 2 / 4 := by
    rw [← List.map_take, List.take_range, min_eq_left (by omega), list_sum_ladder_take]
  have hdrop : (((List.range (2 * u - 1)).map fun i ↦ i / 2 + 1).take m).sum +
      (((List.range (2 * u - 1)).map fun i ↦ i / 2 + 1).drop m).sum = u ^ 2 := by
    rw [← List.sum_append, List.take_append_drop, htot]
  rw [htake] at hdrop
  have hm1 : m + 1 = 2 * u - n := by omega
  rw [hm1] at hdrop
  have h4n : n ≤ 4 * u := by omega
  have hpoly : 4 * u ^ 2 = (2 * u - n) ^ 2 + n * (4 * u - n) := by
    zify [show n ≤ 2 * u by omega, h4n]
    ring
  have hmod : (2 * u - n) ^ 2 % 4 = 0 ∨ (2 * u - n) ^ 2 % 4 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (2 * u - n) with h | h
    · left
      set q := (2 * u - n) / 2
      have hq : 2 * u - n = 2 * q := by omega
      rw [hq, show (2 * q) ^ 2 = 4 * (q * q) by ring]
      omega
    · right
      set q := (2 * u - n) / 2
      have hq : 2 * u - n = 2 * q + 1 := by omega
      rw [hq, show (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 by ring]
      omega
  rcases hmod with h | h <;> omega

end LadderSumIdentities

section MultisetLemma

private lemma card_vadd_zmodInterval_inter_aux {p t a : ℕ} (hp : Odd p)
    (ht1 : 1 ≤ t) (htp : t ≤ p - 1) (ha : a ≤ (p - 1) / 2) :
    #(((a : ZMod p) +ᵥ zmodInterval p 0 t) ∩ zmodInterval p 0 t) =
      if 2 * t ≤ p - 1 then t - a else max (t - a) (2 * t - p) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, rfl⟩ := hp
    omega
  have : NeZero p := ⟨by omega⟩
  have hchar : ((a : ZMod p) +ᵥ zmodInterval p 0 t) ∩ zmodInterval p 0 t =
      ((Finset.range t).filter fun i ↦ (a + i) % p < t).image
        (fun i ↦ ((a + i : ℕ) : ZMod p)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_vadd_finset, vadd_eq_add, mem_zmodInterval_iff,
      zero_add, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨y, ⟨i, hi, rfl⟩, rfl⟩, ⟨j, hj, hji⟩⟩
      refine ⟨i, ⟨hi, ?_⟩, by push_cast; rfl⟩
      have hme : (a + i) % p = j % p := by
        have hcast : ((a + i : ℕ) : ZMod p) = (j : ZMod p) := by
          push_cast; exact hji.symm
        exact (ZMod.natCast_eq_natCast_iff (a + i) j p).mp hcast
      rw [Nat.mod_eq_of_lt (hj.trans (by omega))] at hme
      omega
    · rintro ⟨i, ⟨hi, hmod⟩, rfl⟩
      refine ⟨⟨(i : ZMod p), ⟨i, hi, rfl⟩, by push_cast; rfl⟩, (a + i) % p, hmod, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff ((a + i) % p) (a + i) p).mpr (Nat.mod_modEq (a + i) p)
  have himg_inj : Set.InjOn (fun i : ℕ ↦ ((a + i : ℕ) : ZMod p))
      ↑((Finset.range t).filter fun i ↦ (a + i) % p < t) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    have hme : a + i ≡ a + j [MOD p] := (ZMod.natCast_eq_natCast_iff (a + i) (a + j) p).mp hij
    have hme' : i ≡ j [MOD p] := hme.add_left_cancel' a
    change i % p = j % p at hme'
    rwa [Nat.mod_eq_of_lt (hi.1.trans (by omega)),
      Nat.mod_eq_of_lt (hj.1.trans (by omega))] at hme'
  rw [hchar, Finset.card_image_of_injOn himg_inj]
  by_cases h2t : 2 * t ≤ p - 1
  · simp only [h2t, ↓reduceIte]
    have hfilt : (Finset.range t).filter (fun i ↦ (a + i) % p < t) = Finset.range (t - a) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have hsmall : ∀ i < t, a + i < p := by intro i hi; omega
      constructor
      · rintro ⟨hi, hmod⟩
        rw [Nat.mod_eq_of_lt (hsmall i hi)] at hmod
        omega
      · intro hi
        have hi' : i < t := by omega
        refine ⟨hi', ?_⟩
        rw [Nat.mod_eq_of_lt (hsmall i hi')]
        omega
    rw [hfilt, Finset.card_range]
  · simp only [h2t, ↓reduceIte]
    have h2t_ge : p + 1 ≤ 2 * t := by
      obtain ⟨m, rfl⟩ := hp
      omega
    have ha_lt_t : a < t := by omega
    by_cases hat : a + t ≤ p
    · have hmax : max (t - a) (2 * t - p) = t - a := max_eq_left (by omega)
      rw [hmax]
      have hfilt : (Finset.range t).filter (fun i ↦ (a + i) % p < t) = Finset.range (t - a) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        have hsmall : ∀ i < t, a + i < p := by intro i hi; omega
        constructor
        · rintro ⟨hi, hmod⟩
          rw [Nat.mod_eq_of_lt (hsmall i hi)] at hmod
          omega
        · intro hi
          have hi' : i < t := by omega
          refine ⟨hi', ?_⟩
          rw [Nat.mod_eq_of_lt (hsmall i hi')]
          omega
      rw [hfilt, Finset.card_range]
    · have hat_gt : p + 1 ≤ a + t := by omega
      have hmax : max (t - a) (2 * t - p) = 2 * t - p := max_eq_right (by omega)
      rw [hmax]
      have hfilt : (Finset.range t).filter (fun i ↦ (a + i) % p < t) =
          Finset.range (t - a) ∪ Finset.Ico (p - a) t := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        constructor
        · rintro ⟨hi, hmod⟩
          by_cases hlt : a + i < p
          · rw [Nat.mod_eq_of_lt hlt] at hmod
            left; omega
          · right; omega
        · rintro (hi | ⟨hpa, hi⟩)
          · have hi' : i < t := by omega
            refine ⟨hi', ?_⟩
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          · refine ⟨hi, ?_⟩
            have hmod : (a + i) % p = a + i - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            omega
      have hdisj : Disjoint (Finset.range (t - a)) (Finset.Ico (p - a) t) := by
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        rw [Finset.mem_range] at hi₁
        rw [Finset.mem_Ico] at hi₂
        omega
      rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_range, Nat.card_Ico]
      omega

/-- **Claim (`eqn:a-a`)**: for odd `p`, `1 ≤ t ≤ p - 1`, `B = {0, ..., t - 1}`, and
`0 ≤ a ≤ (p - 1) / 2`, `|(a + B) ∩ B| = |(-a + B) ∩ B|` equals `max(0, t - a)` when
`2t ≤ p - 1` and `max(t - a, 2t - p)` when `2t ≥ p + 1`. -/
theorem card_vadd_zmodInterval_inter {p t a : ℕ} (hp : Odd p)
    (ht1 : 1 ≤ t) (htp : t ≤ p - 1) (ha : a ≤ (p - 1) / 2) :
    #((-(a : ZMod p) +ᵥ zmodInterval p 0 t) ∩ zmodInterval p 0 t) =
        #(((a : ZMod p) +ᵥ zmodInterval p 0 t) ∩ zmodInterval p 0 t) ∧
      #(((a : ZMod p) +ᵥ zmodInterval p 0 t) ∩ zmodInterval p 0 t) =
        if 2 * t ≤ p - 1 then t - a else max (t - a) (2 * t - p) := by
  let B := zmodInterval p 0 t
  have hsymm : #((-(a : ZMod p) +ᵥ B) ∩ B) = #(((a : ZMod p) +ᵥ B) ∩ B) := by
    refine Finset.card_nbij' (fun x ↦ (a : ZMod p) + x) (fun x ↦ -(a : ZMod p) + x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset] at hx
      obtain ⟨⟨b, hbB, hxb⟩, hxB⟩ := hx
      rw [vadd_eq_add] at hxb
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset]
      refine ⟨⟨x, hxB, rfl⟩, ?_⟩
      have heq : (a : ZMod p) + x = b := by rw [← hxb]; abel
      dsimp only
      rw [heq]
      exact hbB
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset] at hx
      obtain ⟨⟨b, hbB, hxb⟩, hxB⟩ := hx
      rw [vadd_eq_add] at hxb
      rw [Finset.mem_coe, Finset.mem_inter, Finset.mem_vadd_finset]
      refine ⟨⟨x, hxB, rfl⟩, ?_⟩
      have heq : -(a : ZMod p) + x = b := by rw [← hxb]; abel
      dsimp only
      rw [heq]
      exact hbB
    · intro x _; dsimp only; exact neg_add_cancel_left (a : ZMod p) x
    · intro x _; dsimp only; exact add_neg_cancel_left (a : ZMod p) x
  exact ⟨hsymm, card_vadd_zmodInterval_inter_aux hp ht1 htp ha⟩

private lemma zmod_univ_val_map_symm {p : ℕ} [NeZero p] (hp : Odd p) (hp3 : 3 ≤ p)
    (g : ZMod p → ℕ)
    (hg : ∀ a : ℕ, 1 ≤ a → a ≤ (p - 1) / 2 → g (-(a : ZMod p)) = g (a : ZMod p)) :
    (Finset.univ : Finset (ZMod p)).val.map g =
      {g 0} + ∑ a ∈ Finset.Icc 1 ((p - 1) / 2), Multiset.replicate 2 (g (a : ZMod p)) := by
  set k := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by
    obtain ⟨m, rfl⟩ := hp
    omega
  let toFun : Option (Fin k × Bool) → ZMod p
    | none => 0
    | some (i, true) => ((i.1 + 1 : ℕ) : ZMod p)
    | some (i, false) => -((i.1 + 1 : ℕ) : ZMod p)
  have hinj : Function.Injective toFun := by
    rintro (x | ⟨i, bx⟩) (y | ⟨j, by_⟩) hxy
    · rfl
    · cases by_
      · have hneg : ((j.1 + 1 : ℕ) : ZMod p) = 0 := by
          dsimp only [toFun] at hxy
          exact neg_eq_zero.mp hxy.symm
        have hval := congrArg ZMod.val hneg
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · have hpos : ((j.1 + 1 : ℕ) : ZMod p) = 0 := hxy.symm
        have hval := congrArg ZMod.val hpos
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · cases bx
      · have hneg : ((i.1 + 1 : ℕ) : ZMod p) = 0 := by
          dsimp only [toFun] at hxy
          exact neg_eq_zero.mp hxy
        have hval := congrArg ZMod.val hneg
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · have hpos : ((i.1 + 1 : ℕ) : ZMod p) = 0 := hxy
        have hval := congrArg ZMod.val hpos
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · have hi : i.1 < k := i.2
      have hj : j.1 < k := j.2
      cases bx <;> cases by_
      · have hneg : ((i.1 + 1 : ℕ) : ZMod p) = ((j.1 + 1 : ℕ) : ZMod p) := neg_inj.mp hxy
        have hme : i.1 + 1 ≡ j.1 + 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp hneg
        change (i.1 + 1) % p = (j.1 + 1) % p at hme
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme
        exact congrArg (fun z ↦ some (z, false)) (Fin.ext (by omega))
      · have hzero : ((j.1 + 1 + (i.1 + 1) : ℕ) : ZMod p) = 0 := by
          dsimp only [toFun] at hxy
          push_cast at hxy ⊢
          exact eq_neg_iff_add_eq_zero.mp hxy.symm
        have hval := congrArg ZMod.val hzero
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · have hzero : ((i.1 + 1 + (j.1 + 1) : ℕ) : ZMod p) = 0 := by
          dsimp only [toFun] at hxy
          push_cast at hxy ⊢
          exact eq_neg_iff_add_eq_zero.mp hxy
        have hval := congrArg ZMod.val hzero
        rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · have hme : i.1 + 1 ≡ j.1 + 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).mp hxy
        change (i.1 + 1) % p = (j.1 + 1) % p at hme
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hme
        exact congrArg (fun z ↦ some (z, true)) (Fin.ext (by omega))
  have hcard : Fintype.card (Option (Fin k × Bool)) = Fintype.card (ZMod p) := by
    simp [ZMod.card, hp_eq, mul_comm]
  let e : Option (Fin k × Bool) ≃ ZMod p :=
    Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, hcard⟩)
  have huniv_zmod : (Finset.univ : Finset (ZMod p)) = Finset.univ.map e.toEmbedding := by
    ext z
    simp
  have huniv_opt : (Finset.univ : Finset (Option (Fin k × Bool))) =
      insert none
        (Finset.image (fun i : Fin k ↦ some (i, true)) Finset.univ ∪
          Finset.image (fun i : Fin k ↦ some (i, false)) Finset.univ) := by
    ext x
    rcases x with _ | ⟨i, b⟩
    · simp
    · cases b <;> simp
  have hdisj1 : none ∉
      Finset.image (fun i : Fin k ↦ some (i, true)) Finset.univ ∪
        Finset.image (fun i : Fin k ↦ some (i, false)) Finset.univ := by
    simp
  have hdisj2 : Disjoint (Finset.image (fun i : Fin k ↦ some (i, true)) Finset.univ)
      (Finset.image (fun i : Fin k ↦ some (i, false)) Finset.univ) := by
    rw [Finset.disjoint_left]
    simp
  rw [huniv_zmod, Finset.map_val, Multiset.map_map, huniv_opt,
    Finset.insert_val_of_notMem hdisj1]
  have hval_union : (Finset.image (fun i : Fin k ↦ some (i, true)) Finset.univ ∪
      Finset.image (fun i : Fin k ↦ some (i, false)) Finset.univ).val =
      (Finset.image (fun i : Fin k ↦ some (i, true)) Finset.univ).val +
        (Finset.image (fun i : Fin k ↦ some (i, false)) Finset.univ).val := by
    rw [← Finset.disjUnion_eq_union _ _ hdisj2, Finset.disjUnion_val]
  have himgT : (Finset.image (fun i : Fin k ↦ some (i, true)) Finset.univ).val =
      (Finset.univ : Finset (Fin k)).val.map fun i ↦ some (i, true) := by
    have hinjT : Function.Injective (fun i : Fin k ↦ some (i, true)) := fun _ _ h ↦ by
      cases h; rfl
    have : Finset.image (fun i : Fin k ↦ some (i, true)) Finset.univ =
        Finset.univ.map ⟨fun i : Fin k ↦ some (i, true), hinjT⟩ := by
      ext; simp
    rw [this, Finset.map_val]
    rfl
  have himgF : (Finset.image (fun i : Fin k ↦ some (i, false)) Finset.univ).val =
      (Finset.univ : Finset (Fin k)).val.map fun i ↦ some (i, false) := by
    have hinjF : Function.Injective (fun i : Fin k ↦ some (i, false)) := fun _ _ h ↦ by
      cases h; rfl
    have : Finset.image (fun i : Fin k ↦ some (i, false)) Finset.univ =
        Finset.univ.map ⟨fun i : Fin k ↦ some (i, false), hinjF⟩ := by
      ext; simp
    rw [this, Finset.map_val]
    rfl
  rw [hval_union, Multiset.map_cons, Multiset.map_add, himgT, himgF, Multiset.map_map,
    Multiset.map_map]
  have hgT :
      (Finset.univ : Finset (Fin k)).val.map ((g ∘ ⇑e.toEmbedding) ∘ fun i ↦ some (i, true)) =
        (Finset.Icc (1 : ℕ) k).val.map fun a : ℕ ↦ g (a : ZMod p) := by
    have hinj_i : Function.Injective (fun i : Fin k ↦ i.1 + 1) := by
      intro i j hij
      dsimp only at hij
      exact Fin.ext (by omega)
    have hfin : Finset.Icc (1 : ℕ) k = Finset.univ.map ⟨fun i : Fin k ↦ i.1 + 1, hinj_i⟩ := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
        true_and]
      constructor
      · rintro ⟨ha1, hak⟩
        exact ⟨⟨a - 1, by omega⟩, by dsimp only; omega⟩
      · rintro ⟨i, rfl⟩
        exact ⟨by omega, i.2⟩
    rw [hfin, Finset.map_val, Multiset.map_map]
    rfl
  have hgF :
      (Finset.univ : Finset (Fin k)).val.map ((g ∘ ⇑e.toEmbedding) ∘ fun i ↦ some (i, false)) =
        (Finset.Icc (1 : ℕ) k).val.map fun a : ℕ ↦ g (a : ZMod p) := by
    have hfun : ((g ∘ ⇑e.toEmbedding) ∘ fun i : Fin k ↦ some (i, false)) =
        fun i : Fin k ↦ g (((i.1 + 1 : ℕ) : ZMod p)) := by
      ext i
      dsimp only [Function.comp_apply, Equiv.coe_toEmbedding, e, Equiv.coe_fn_mk, toFun]
      exact hg (i.1 + 1) (by omega) i.2
    rw [hfun]
    exact hgT
  rw [hgT, hgF]
  have he0 : (g ∘ ⇑e.toEmbedding) none = g 0 := rfl
  rw [← Multiset.singleton_add, he0]
  congr 1
  induction Finset.Icc (1 : ℕ) k using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.insert_val_of_notMem ha, Multiset.map_cons, Finset.sum_insert ha]
    have hrep2 : Multiset.replicate 2 (g (a : ZMod p)) =
        {g (a : ZMod p)} + {g (a : ZMod p)} := by
      simp [Multiset.replicate_succ]
    rw [← Multiset.singleton_add (g (a : ZMod p)), hrep2, ← ih]
    abel

/-- As `x` ranges over `ZMod p`, the intersection sizes `|(x + B) ∩ B|` with `B = {0, ..., t - 1}`
form the multiset `urnMultiset p t` of Figure 1. -/
theorem map_card_vadd_zmodInterval_inter {p t : ℕ} [NeZero p] (hp : Odd p)
    (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    (Finset.univ : Finset (ZMod p)).val.map
        (fun x ↦ #((x +ᵥ zmodInterval p 0 t) ∩ zmodInterval p 0 t)) =
      urnMultiset p t := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, rfl⟩ := hp
    omega
  let B := zmodInterval p 0 t
  let g : ZMod p → ℕ := fun x ↦ #((x +ᵥ B) ∩ B)
  have hsymm : ∀ a : ℕ, 1 ≤ a → a ≤ (p - 1) / 2 → g (-(a : ZMod p)) = g (a : ZMod p) :=
    fun a _ ha ↦ (card_vadd_zmodInterval_inter (a := a) hp ht1 htp ha).1
  rw [zmod_univ_val_map_symm hp hp3 g hsymm]
  have hg0 : g 0 = t := by
    have h0 := (card_vadd_zmodInterval_inter (a := 0) hp ht1 htp (Nat.zero_le _)).2
    rw [Nat.cast_zero] at h0
    change g 0 = _ at h0
    rw [h0]
    split_ifs <;> omega
  rw [hg0, urnMultiset_def]
  by_cases h2t : 2 * t ≤ p - 1
  · simp only [h2t, ↓reduceIte]
    have hsplit : Finset.Icc 1 ((p - 1) / 2) = Finset.Ico 1 t ∪ Finset.Icc t ((p - 1) / 2) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 t) (Finset.Icc t ((p - 1) / 2)) := by
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      rw [Finset.mem_Ico] at h₁
      rw [Finset.mem_Icc] at h₂
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst : ∑ a ∈ Finset.Ico 1 t, Multiset.replicate 2 (g (a : ZMod p)) =
        ∑ a ∈ Finset.Ico 1 t, Multiset.replicate 2 (t - a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Ico] at ha
      have hval := (card_vadd_zmodInterval_inter (a := a) hp ht1 htp (by omega)).2
      change g (a : ZMod p) = _ at hval
      rw [hval]
      simp [h2t]
    have hfirst_bij : ∑ a ∈ Finset.Ico 1 t, Multiset.replicate 2 (t - a) =
        ∑ k ∈ Finset.Ico 1 t, Multiset.replicate 2 k := by
      refine Finset.sum_bij (fun a _ ↦ t - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Ico] at ha₁ ha₂; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨t - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsecond : ∑ a ∈ Finset.Icc t ((p - 1) / 2), Multiset.replicate 2 (g (a : ZMod p)) =
        Multiset.replicate (p - 2 * t + 1) 0 := by
      have hconst : ∀ a ∈ Finset.Icc t ((p - 1) / 2),
          Multiset.replicate 2 (g (a : ZMod p)) = Multiset.replicate 2 0 := fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        have hval := (card_vadd_zmodInterval_inter (a := a) hp ht1 htp ha.2).2
        change g (a : ZMod p) = _ at hval
        rw [hval]
        simp [h2t, show t - a = 0 by omega]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc]
      have hcnt : ((p - 1) / 2 + 1 - t) * 2 = p - 2 * t + 1 := by
        obtain ⟨m, rfl⟩ := hp
        omega
      rw [Multiset.nsmul_replicate, hcnt]
    rw [hfirst, hfirst_bij, hsecond]
    abel
  · simp only [h2t, ↓reduceIte]
    have h2t_ge : p + 1 ≤ 2 * t := by
      obtain ⟨m, rfl⟩ := hp
      omega
    have hsplit : Finset.Icc 1 ((p - 1) / 2) =
        Finset.Ico 1 (p - t) ∪ Finset.Icc (p - t) ((p - 1) / 2) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 (p - t)) (Finset.Icc (p - t) ((p - 1) / 2)) := by
      rw [Finset.disjoint_left]
      intro a h₁ h₂
      rw [Finset.mem_Ico] at h₁
      rw [Finset.mem_Icc] at h₂
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hfirst : ∑ a ∈ Finset.Ico 1 (p - t), Multiset.replicate 2 (g (a : ZMod p)) =
        ∑ a ∈ Finset.Ico 1 (p - t), Multiset.replicate 2 (t - a) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.mem_Ico] at ha
      have hval := (card_vadd_zmodInterval_inter (a := a) hp ht1 htp (by omega)).2
      change g (a : ZMod p) = _ at hval
      rw [hval]
      simp [h2t, max_eq_left (by omega : 2 * t - p ≤ t - a)]
    have hfirst_bij : ∑ a ∈ Finset.Ico 1 (p - t), Multiset.replicate 2 (t - a) =
        ∑ k ∈ Finset.Ico (2 * t - p + 1) t, Multiset.replicate 2 k := by
      refine Finset.sum_bij (fun a _ ↦ t - a) ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Ico] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Ico] at ha₁ ha₂; omega
      · intro k hk
        rw [Finset.mem_Ico] at hk
        exact ⟨t - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsecond : ∑ a ∈ Finset.Icc (p - t) ((p - 1) / 2), Multiset.replicate 2 (g (a : ZMod p)) =
        Multiset.replicate (2 * t - p + 1) (2 * t - p) := by
      have hconst : ∀ a ∈ Finset.Icc (p - t) ((p - 1) / 2),
          Multiset.replicate 2 (g (a : ZMod p)) = Multiset.replicate 2 (2 * t - p) := fun a ha ↦ by
        rw [Finset.mem_Icc] at ha
        have hval := (card_vadd_zmodInterval_inter (a := a) hp ht1 htp ha.2).2
        change g (a : ZMod p) = _ at hval
        rw [hval]
        simp [h2t, max_eq_right (by omega : t - a ≤ 2 * t - p)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc]
      have hcnt : ((p - 1) / 2 + 1 - (p - t)) * 2 = 2 * t - p + 1 := by
        obtain ⟨m, rfl⟩ := hp
        omega
      rw [Multiset.nsmul_replicate, hcnt]
    rw [hfirst, hfirst_bij, hsecond]
    abel

private lemma exists_submultiset_map_eq {α β : Type*} :
    ∀ {m : Multiset α} {f : α → β} {n : Multiset β},
      n ≤ m.map f → ∃ s ≤ m, s.map f = n := by
  classical
  intro m
  induction m using Multiset.induction_on with
  | empty =>
    intro f n hn
    simp only [Multiset.map_zero, Multiset.le_zero] at hn
    exact ⟨0, le_rfl, by simp [hn]⟩
  | cons a m ih =>
    intro f n hn
    rw [Multiset.map_cons] at hn
    by_cases hmem : f a ∈ n
    · have hsub : n.erase (f a) ≤ m.map f := by
        have hle := Multiset.erase_le_erase (f a) hn
        rwa [Multiset.erase_cons_head] at hle
      obtain ⟨s, hs, hmap⟩ := ih hsub
      refine ⟨a ::ₘ s, Multiset.cons_le_cons a hs, ?_⟩
      rw [Multiset.map_cons, hmap, Multiset.cons_erase hmem]
    · have hsub : n ≤ m.map f := by
        rw [Multiset.le_iff_count] at hn ⊢
        intro b
        have hb := hn b
        by_cases hba : b = f a
        · subst hba
          simp [Multiset.count_eq_zero.mpr hmem]
        · rwa [Multiset.count_cons_of_ne hba] at hb
      obtain ⟨s, hs, hmap⟩ := ih hsub
      exact ⟨s, hs.trans (Multiset.le_cons_self _ _), hmap⟩

/-- **Lemma 4.2 (`lem:multiset`)**: for odd `p`, `1 ≤ t ≤ p - 1`, `B = {0, ..., t - 1}`, and any
`s, r : ℕ` (generalizing the paper's `1 ≤ s ≤ p - 1`), there is a subset `A ⊆ ZMod p` of
cardinality `s` with `r(A, B, B) = r` if and only if `urnMultiset p t` contains a submultiset of
cardinality `s` summing to `r`. -/
theorem addTripleCount_zmodInterval_iff_submultiset {p s t r : ℕ} (hp : Odd p)
    (ht1 : 1 ≤ t) (htp : t ≤ p - 1) :
    (∃ A : Finset (ZMod p), #A = s ∧
        addTripleCount A (zmodInterval p 0 t) (zmodInterval p 0 t) = r) ↔
      (∃ N : Multiset ℕ, N ≤ urnMultiset p t ∧ Multiset.card N = s ∧ N.sum = r) := by
  have hp_pos : 0 < p := by omega
  have : NeZero p := ⟨hp_pos.ne'⟩
  let B := zmodInterval p 0 t
  let g : ZMod p → ℕ := fun x ↦ #((x +ᵥ B) ∩ B)
  have hmap : (Finset.univ : Finset (ZMod p)).val.map g = urnMultiset p t :=
    map_card_vadd_zmodInterval_inter hp ht1 htp
  constructor
  · rintro ⟨A, hA_card, hr⟩
    refine ⟨A.val.map g, ?_, ?_, ?_⟩
    · rw [← hmap]
      exact Multiset.map_le_map (Finset.val_le_iff_val_subset.mpr (Finset.subset_univ A))
    · simp [hA_card]
    · rw [← hr, addTripleCount_eq_sum_card_vadd_inter]
      rfl
  · rintro ⟨N, hN_le, hN_card, hN_sum⟩
    rw [← hmap] at hN_le
    obtain ⟨S, hS_le, hS_map⟩ := exists_submultiset_map_eq hN_le
    have hS_nodup : S.Nodup := Multiset.nodup_of_le hS_le (Finset.univ : Finset (ZMod p)).nodup
    refine ⟨⟨S, hS_nodup⟩, ?_, ?_⟩
    · have hc := congrArg Multiset.card hS_map
      simpa [Multiset.card_map, hN_card] using hc
    · rw [addTripleCount_eq_sum_card_vadd_inter]
      change (S.map g).sum = r
      rw [hS_map, hN_sum]

end MultisetLemma

end Papers.arxiv_2405_04638
