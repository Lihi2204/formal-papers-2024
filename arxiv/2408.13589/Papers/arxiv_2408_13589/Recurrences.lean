module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia,
   "$s$-Modular, $s$-congruent and $s$-duplicate partitions", arXiv:2408.13589v3,
   https://arxiv.org/abs/2408.13589v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2408_13589.Defs
public import Papers.arxiv_2408_13589.GeneratingFunctions

import PaperLib.Combinatorics.Overpartition.GeneratingSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Recurrence Relations and Length-Refined Generating Functions

Recurrence relations and length-refined generating functions for $s$-modular, $s$-congruent, and
$s$-duplicate partitions from Section 2 of `arXiv:2408.13589` (Nadji--Moussa, 2024),
proved under standard Lean axioms.

## Main declarations

* `sModularCountLen_recurrence`: recurrence for $M_s(n, k)$ by multiplicity of `1` (Theorem 6).
* `sCongruentCountLen_eq_sum_least_add_gt`, `sCongruentCountLeastZ_add_sum_eq`,
  `sCongruentCountLeastZ_eq_sub`, `sCongruentCountLeastZ_one`, `sCongruentCountGtZ_eq`:
  least-part dissection and recurrence for $C_s(n, k)$ and $C_s^\ell(n, k)$ (Theorem 7).
* `sDuplicateCountLen_recurrence`, `sDuplicateCountLen_four_recurrence`,
  `sDuplicateCountLen_eight_recurrence`, `sDuplicateCountLen_eight_paper_typo_counterexample`:
  recurrence for $D_s(n, k)$ via `smallDistinctSubsets` (Theorem 8) and its `s = 4`, `s = 8`
  specializations (noting the printed `D_8(n - 4k, k - 1)` typo in `paper.tex:934`).
* `sCongruentSeries_four_mul_signedTriangularSeries`, `sCongruentCount_four_eq_sum_triangular`:
  product identity for `C_4(n)` and Euler-style triangular recurrence (Theorem 9).
* `sDuplicateLenSeries`, `sDuplicateLenSeries_four_two_mul`, `sDuplicateLenSeries_four_two_eq`:
  rational generating function for $D_4(n, 2)$ (Theorem 11).
* `sDuplicateCountLen_four_one`, `sDuplicateCountLen_four_two_init`,
  `sDuplicateCountLen_four_two_recurrence`: initial values and period-`4` recurrence for
  $D_4(n, 2)$ (Corollary 1).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.13589`, `CC BY 4.0`):
Theorems 6--9 (`paper.tex:690-1019`), Theorem 11 (`paper.tex:1154-1169`), Corollary 1
(`paper.tex:1171-1187`), and Example 5 (`paper.tex:928-942`).
-/

public section

open PowerSeries (X expand pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2408_13589

/-! ### Private Multiset and Partition Helpers -/

private def mkPart {n : ℕ} (M : Multiset ℕ) (hpos : ∀ a ∈ M, 0 < a) (hsum : M.sum = n) :
    Nat.Partition n where
  parts := M; parts_pos ha := hpos _ ha; parts_sum := hsum

@[simp]
private theorem mkPart_parts {n : ℕ} (M : Multiset ℕ) (hpos : ∀ a ∈ M, 0 < a) (hsum : M.sum = n) :
    (mkPart M hpos hsum).parts = M := rfl

private theorem multiset_map_sub_sum {M : Multiset ℕ} {m : ℕ} (hge : ∀ a ∈ M, m ≤ a) :
    (M.map (· - m)).sum + m * M.card = M.sum := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have ha : m ≤ a := hge a (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ s, m ≤ x := fun x hx ↦ hge x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have := ih hs; rw [mul_add_one]; omega

private theorem multiset_map_add_sum (M : Multiset ℕ) (m : ℕ) :
    (M.map (· + m)).sum = M.sum + m * M.card := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]; ring

private theorem multiset_const_mul_le_sum {M : Multiset ℕ} {m : ℕ} (hge : ∀ a ∈ M, m ≤ a) :
    m * M.card ≤ M.sum := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have ha := hge a (Multiset.mem_cons_self _ _)
    have hs := ih fun x hx ↦ hge x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.sum_cons]; nlinarith

private theorem multiset_map_sub_count {M : Multiset ℕ} {m : ℕ} (hgt : ∀ a ∈ M, m < a)
    {b : ℕ} (hb : 0 < b) : (M.map (· - m)).count b = M.count (b + m) := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    have ha : m < a := hgt a (Multiset.mem_cons_self _ _)
    have ih' := ih (fun x hx ↦ hgt x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.count_cons, ih']
    have hiff : b = a - m ↔ b + m = a := by omega
    by_cases h1 : b = a - m
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

private theorem multiset_map_add_count (M : Multiset ℕ) (m b : ℕ) :
    (M.map (· + m)).count (b + m) = M.count b := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]
    by_cases h : b = a <;> simp [h]

private theorem multiset_filter_lt_add_ge (M : Multiset ℕ) (m : ℕ) :
    M.filter (· < m) + M.filter (m ≤ ·) = M := by
  induction M using Multiset.induction with
  | empty => simp
  | @cons a s ih =>
    by_cases ha : a < m
    · rw [Multiset.filter_cons_of_pos (p := (· < m)) s ha,
        Multiset.filter_cons_of_neg (p := (m ≤ ·)) s (not_le.mpr ha), Multiset.cons_add, ih]
    · rw [Multiset.filter_cons_of_neg (p := (· < m)) s ha,
        Multiset.filter_cons_of_pos (p := (m ≤ ·)) s (not_lt.mp ha), Multiset.add_cons, ih]

private theorem multiset_filter_eq_replicate (M : Multiset ℕ) (m : ℕ) :
    M.filter (· = m) = Multiset.replicate (M.count m) m := by
  ext x; rw [Multiset.count_filter, Multiset.count_replicate]
  by_cases hx : x = m
  · simp [hx]
  · simp [hx, Ne.symm hx]

private theorem multiset_min'_mem_le {M : Multiset ℕ} (hne : M ≠ 0) :
    ∃ l ∈ M, ∀ a ∈ M, l ≤ a := by
  have hne' : M.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hne
  refine ⟨M.toFinset.min' hne', Multiset.mem_toFinset.mp (Finset.min'_mem _ hne'), fun a ha ↦ ?_⟩
  exact Finset.min'_le _ a (Multiset.mem_toFinset.mpr ha)

/-! ### Theorem 6: Recurrence for `M_s(n, k)` -/

section Theorem6

private theorem card_sModularPartitionsLen_fiber {s n k l : ℕ}
    (hkn : k ≤ n) (hl : l ≤ k) (hlm : l % s = 0 ∨ l % s = 1) :
    ((sModularPartitionsLen s n k).filter fun p ↦ p.parts.count 1 = l).card =
      sModularCountLen s (n - k) (k - l) := by
  rw [sModularCountLen_def]
  refine Finset.card_bij
    (fun p hp ↦
      let hp' := (Finset.mem_filter.mp hp).1
      let hcard := (mem_sModularPartitionsLen.mp hp').2
      let hcnt1 := (Finset.mem_filter.mp hp).2
      let Mgt := p.parts.filter (1 < ·)
      have hsplit : Multiset.replicate l 1 + Mgt = p.parts := by
        have := multiset_filter_lt_add_ge p.parts 2
        have hf1 : p.parts.filter (· < 2) = Multiset.replicate l 1 := by
          rw [show (p.parts.filter (· < 2)) = p.parts.filter (· = 1) by
            refine Multiset.filter_congr fun a ha ↦ ?_
            have := p.parts_pos ha; omega, multiset_filter_eq_replicate, hcnt1]
        have hf2 : p.parts.filter (2 ≤ ·) = Mgt :=
          Multiset.filter_congr fun a _ ↦ Nat.lt_iff_add_one_le.symm
        rwa [hf1, hf2] at this
      have hcard_gt : Mgt.card = k - l := by
        have := congrArg Multiset.card hsplit
        simp only [Multiset.card_add, Multiset.card_replicate, hcard] at this; omega
      have hsum_gt : Mgt.sum = n - l := by
        have := congrArg Multiset.sum hsplit
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
          p.parts_sum] at this; omega
      mkPart (Mgt.map (· - 1))
        (fun b hb ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
          have := (Multiset.mem_filter.mp ha).2; omega)
        (by
          have hs1 := multiset_map_sub_sum (M := Mgt) (m := 1)
            (fun a ha ↦ le_of_lt (Multiset.mem_filter.mp ha).2)
          rw [one_mul, hcard_gt, hsum_gt] at hs1; omega))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, mem_sModularPartitionsLen] at hp
    rcases hp with ⟨⟨hmod, hcard⟩, hcnt1⟩
    rw [mem_sModularPartitionsLen, mkPart_parts, Multiset.card_map]
    refine ⟨?_, ?_⟩
    · rw [isSModular_iff_forall]; dsimp only; rw [mkPart_parts]; intro b
      rcases eq_or_ne b 0 with rfl | hb0
      · left; rw [Multiset.count_eq_zero.mpr (fun h ↦ by
          obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.mp h
          have := (Multiset.mem_filter.mp ha).2; omega), Nat.zero_mod]
      · have hcnt : ((p.parts.filter (1 < ·)).map (· - 1)).count b = p.parts.count (b + 1) := by
          rw [multiset_map_sub_count (fun a ha ↦ (Multiset.mem_filter.mp ha).2)
            (Nat.pos_of_ne_zero hb0), Multiset.count_filter_of_pos (by omega)]
        rw [hcnt]; exact isSModular_iff_forall.mp hmod (b + 1)
    · have hsplit : Multiset.replicate l 1 + p.parts.filter (1 < ·) = p.parts := by
        have := multiset_filter_lt_add_ge p.parts 2
        have hf1 : p.parts.filter (· < 2) = Multiset.replicate l 1 := by
          rw [show p.parts.filter (· < 2) = p.parts.filter (· = 1) from
            Multiset.filter_congr fun a ha ↦ by have := p.parts_pos ha; omega,
            multiset_filter_eq_replicate, hcnt1]
        have hf2 : p.parts.filter (2 ≤ ·) = p.parts.filter (1 < ·) :=
          Multiset.filter_congr fun a _ ↦ Nat.lt_iff_add_one_le.symm
        rwa [hf1, hf2] at this
      have := congrArg Multiset.card hsplit
      simp only [Multiset.card_add, Multiset.card_replicate, hcard] at this; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have hc1 := (Finset.mem_filter.mp hp₁).2
    have hc2 := (Finset.mem_filter.mp hp₂).2
    have hparts := congrArg Nat.Partition.parts heq
    simp only [mkPart_parts] at hparts
    refine Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun b ↦ ?_)
    rcases b with _ | b
    · exact hc1.trans hc2.symm
    · have h1 := multiset_map_sub_count (M := p₁.parts.filter (1 < ·)) (m := 1)
        (fun a ha ↦ (Multiset.mem_filter.mp ha).2) (Nat.succ_pos b)
      have h2 := multiset_map_sub_count (M := p₂.parts.filter (1 < ·)) (m := 1)
        (fun a ha ↦ (Multiset.mem_filter.mp ha).2) (Nat.succ_pos b)
      have hc := congrArg (fun M : Multiset ℕ ↦ M.count (b + 1)) hparts
      rw [h1, h2, Multiset.count_filter_of_pos (by omega),
        Multiset.count_filter_of_pos (by omega)] at hc
      exact hc
  · intro q hq
    rw [mem_sModularPartitionsLen] at hq; rcases hq with ⟨hmod, hcard⟩
    let M : Multiset ℕ := q.parts.map (· + 1) + Multiset.replicate l 1
    have hpos : ∀ a ∈ M, 0 < a := fun a ha ↦ by
      rcases Multiset.mem_add.mp ha with h1 | h1
      · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp h1; omega
      · rw [(Multiset.mem_replicate.mp h1).2]; decide
    have hsum : M.sum = n := by
      simp only [M, Multiset.sum_add, multiset_map_add_sum, Multiset.sum_replicate, smul_eq_mul,
        one_mul, mul_one, q.parts_sum, hcard]; omega
    let p : Nat.Partition n := mkPart M hpos hsum
    have hcnt1 : p.parts.count 1 = l := by
      have hc0 : (q.parts.map (· + 1)).count 1 = 0 := Multiset.count_eq_zero.mpr fun h ↦ by
        obtain ⟨b, hb, hb1⟩ := Multiset.mem_map.mp h; have := q.parts_pos hb; omega
      simp [p, M, hc0]
    have hp : p ∈ (sModularPartitionsLen s n k).filter fun p ↦ p.parts.count 1 = l := by
      simp only [Finset.mem_filter, mem_sModularPartitionsLen, hcnt1, and_true]
      refine ⟨?_, by simp [p, M, hcard]; omega⟩
      rw [isSModular_iff_forall]; intro a
      rcases eq_or_ne a 0 with rfl | ha0
      · left; simp [Nat.Partition.count_parts_zero]
      · rcases eq_or_ne a 1 with rfl | ha1
        · rwa [hcnt1]
        · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          have hb0 : b ≠ 0 := by omega
          simp only [p, mkPart_parts, M, Multiset.count_add, multiset_map_add_count,
            Multiset.count_replicate, ite_eq_right (by omega : 1 ≠ b + 1), add_zero]
          exact isSModular_iff_forall.mp hmod b
    refine ⟨p, hp, Nat.Partition.ext (Nat.Partition.parts_eq_of_count_succ fun b ↦ ?_)⟩
    rw [mkPart_parts]
    have h1 : p.parts.filter (1 < ·) = q.parts.map (· + 1) := by
      simp only [p, mkPart_parts, M, Multiset.filter_add]
      rw [Multiset.filter_eq_self.mpr (fun a ha ↦ by
        obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp ha; have := q.parts_pos hc; omega),
        Multiset.filter_eq_nil.mpr (fun a ha ↦ by rw [(Multiset.mem_replicate.mp ha).2]; decide),
        add_zero]
    rw [h1, Multiset.map_map]
    simp

/-- **Theorem 6** (`paper.tex:690`): for every `s ≥ 2` and positive integers `n, k ≥ 1`,
`M_s(n, k) = ∑_{l=0, l ≡ 0, 1 mod s}^k M_s(n - k, k - l)`. -/
theorem sModularCountLen_recurrence {s n k : ℕ} (_hs : 2 ≤ s) (_hn : 1 ≤ n) (_hk : 1 ≤ k) :
    sModularCountLen s n k =
      ∑ l ∈ (Finset.range (k + 1)).filter (fun l ↦ l % s = 0 ∨ l % s = 1),
        sModularCountLenZ s ((n : ℤ) - k) ((k : ℤ) - l) := by
  by_cases hnk : n < k
  · have hemp : sModularPartitionsLen s n k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have := Nat.Partition.card_parts_le p
      rw [mem_sModularPartitionsLen] at hp; omega
    rw [sModularCountLen_def, hemp, Finset.card_empty]
    symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
    exact sModularCountLenZ_eq_zero_of_neg_left (by omega)
  · have hkn : k ≤ n := not_lt.mp hnk
    rw [sModularCountLen_def]
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := sModularPartitionsLen s n k)
      (t := (Finset.range (k + 1)).filter (fun l ↦ l % s = 0 ∨ l % s = 1))
      (f := fun p ↦ p.parts.count 1)
      (fun p hp ↦ by
        rw [Finset.mem_coe, mem_sModularPartitionsLen] at hp
        dsimp only
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.lt_succ_of_le (hp.2 ▸ Multiset.count_le_card 1 p.parts), ?_⟩
        exact isSModular_iff_forall.mp hp.1 1)
    rw [hfib]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    have hmod := (Finset.mem_filter.mp hl).2
    have hl_le : l ≤ k := Nat.lt_succ_iff.mp hlt
    rw [show ((n : ℤ) - k) = ((n - k : ℕ) : ℤ) by omega,
      show ((k : ℤ) - l) = ((k - l : ℕ) : ℤ) by omega,
      sModularCountLenZ_natCast]
    exact card_sModularPartitionsLen_fiber hkn hl_le hmod

end Theorem6

/-! ### Theorem 7: Least-Part Dissection and Recurrence for `C_s(n, k)` -/

section Theorem7

/-- **Theorem 7** (`paper.tex:780`, `\eqref{dissection}`): for `Even s`, `4 ≤ s`, and `n, k ≥ 1`,
`C_s(n, k) = ∑_{l ∈ N(s)} C_s^l(n, k) + C_s^{s+1}(n, k)`. -/
theorem sCongruentCountLen_eq_sum_least_add_gt {s n k : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    (_hn : 1 ≤ n) (hk : 1 ≤ k) :
    sCongruentCountLen s n k =
      (∑ l ∈ congruentMinParts s, sCongruentCountLeastZ s l n k) + sCongruentCountGtZ s n k := by
  simp only [sCongruentCountLeastZ_natCast, sCongruentCountGtZ_natCast, sCongruentCountLen_def]
  have hdisj_least : (congruentMinParts s : Set ℕ).PairwiseDisjoint
      (fun l ↦ sCongruentPartitionsLeast s l n k) := fun l₁ _ l₂ _ hne ↦ by
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [mem_sCongruentPartitionsLeast] at hp₁ hp₂
    exact hne (le_antisymm (hp₁.2.2.2 l₂ hp₂.2.2.1) (hp₂.2.2.2 l₁ hp₁.2.2.1))
  have hdisj_gt : Disjoint
      ((congruentMinParts s).biUnion fun l ↦ sCongruentPartitionsLeast s l n k)
      (sCongruentPartitionsGt s n k) := by
    rw [Finset.disjoint_left]; intro p hp₁ hp₂
    obtain ⟨l, hl, hpl⟩ := Finset.mem_biUnion.mp hp₁
    have hlt :=
      (mem_sCongruentPartitionsGt.mp hp₂).2.2 l (mem_sCongruentPartitionsLeast.mp hpl).2.2.1
    rcases mem_congruentMinParts.mp hl with ⟨h1, _⟩ | rfl <;> omega
  have hunion : sCongruentPartitionsLen s n k =
      ((congruentMinParts s).biUnion fun l ↦ sCongruentPartitionsLeast s l n k) ∪
        sCongruentPartitionsGt s n k := by
    ext p; simp only [Finset.mem_union, Finset.mem_biUnion, mem_sCongruentPartitionsLen,
      mem_sCongruentPartitionsLeast, mem_sCongruentPartitionsGt]
    constructor
    · rintro ⟨hc, hcard⟩
      have hne : p.parts ≠ 0 := fun h ↦ by simp [h] at hcard; omega
      obtain ⟨m, hm_mem, hm_le⟩ := multiset_min'_mem_le hne
      by_cases hms : m ≤ s
      · left; refine ⟨m, mem_congruentMinParts.mpr ?_, hc, hcard, hm_mem, hm_le⟩
        rcases eq_or_lt_of_le hms with rfl | hlt
        · exact Or.inr rfl
        · left; refine ⟨hlt, ?_⟩
          rcases (isSCongruent_iff_odd_or_dvd hs (by omega)).mp hc m hm_mem with ho | hd
          · exact ho
          · exact absurd (Nat.le_of_dvd (p.parts_pos hm_mem) hd) (not_le.mpr hlt)
      · right; exact ⟨hc, hcard, fun a ha ↦ lt_of_lt_of_le (not_le.mp hms) (hm_le a ha)⟩
    · rintro (⟨l, _, hc, hcard, _⟩ | ⟨hc, hcard, _⟩) <;> exact ⟨hc, hcard⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj_gt, Finset.card_biUnion hdisj_least]

/-- **Theorem 7** (`paper.tex:780`, additive form): for `Even s`, `4 ≤ s`, `n, k ≥ 1`, and
`l ∈ N(s)`, `C_s^l(n, k) + ∑_{i ∈ N'(l)} C_s^i(n - l, k - 1) = C_s(n - l, k - 1)`. -/
theorem sCongruentCountLeastZ_add_sum_eq {s l n k : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    (_hn : 1 ≤ n) (hk : 1 ≤ k) (hl : l ∈ congruentMinParts s) :
    sCongruentCountLeastZ s l n k +
        ∑ i ∈ congruentOddLT l, sCongruentCountLeastZ s i ((n : ℤ) - l) ((k : ℤ) - 1) =
      sCongruentCountLenZ s ((n : ℤ) - l) ((k : ℤ) - 1) := by
  have hl_pos : 0 < l := by
    rcases mem_congruentMinParts.mp hl with ⟨_, ho⟩ | rfl
    · exact ho.pos
    · omega
  have hl_le : l ≤ s := by rcases mem_congruentMinParts.mp hl with ⟨h1, _⟩ | rfl <;> omega
  have hl_cong : Odd l ∨ s ∣ l := by
    rcases mem_congruentMinParts.mp hl with ⟨_, ho⟩ | rfl
    · exact Or.inl ho
    · exact Or.inr dvd_rfl
  by_cases hnl : n < l
  · have hemp : sCongruentPartitionsLeast s l n k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have := Multiset.single_le_sum (α := ℕ) (fun _ _ ↦ Nat.zero_le _) l
        (mem_sCongruentPartitionsLeast.mp hp).2.2.1
      rw [p.parts_sum] at this; omega
    rw [sCongruentCountLeastZ_natCast, hemp, Finset.card_empty,
      sCongruentCountLenZ_eq_zero_of_neg_left (by omega),
      Finset.sum_eq_zero fun i _ ↦ sCongruentCountLeastZ_eq_zero_of_neg_left (by omega)]
    rfl
  · have hln : l ≤ n := not_lt.mp hnl
    rw [show ((n : ℤ) - l) = ((n - l : ℕ) : ℤ) by omega,
      show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega]
    simp only [sCongruentCountLeastZ_natCast, sCongruentCountLenZ_natCast]
    let K : Finset (Nat.Partition (n - l)) :=
      (sCongruentPartitionsLen s (n - l) (k - 1)).filter fun q ↦ ∀ a ∈ q.parts, l ≤ a
    have hK_card : (sCongruentPartitionsLeast s l n k).card = K.card := by
      refine Finset.card_bij
        (fun p hp ↦
          let hp' := mem_sCongruentPartitionsLeast.mp hp
          mkPart (p.parts.erase l) (fun a ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha))
            (by
              have hs_sum := congrArg Multiset.sum (Multiset.cons_erase hp'.2.2.1)
              rw [Multiset.sum_cons, p.parts_sum] at hs_sum; omega))
        ?_ ?_ ?_
      · intro p hp
        have hp' := mem_sCongruentPartitionsLeast.mp hp
        simp only [K, Finset.mem_filter, mem_sCongruentPartitionsLen, mkPart_parts,
          Multiset.card_erase_of_mem hp'.2.2.1, hp'.2.1]
        refine ⟨⟨(isSCongruent_iff_odd_or_dvd hs (by omega)).mpr fun a ha ↦
            (isSCongruent_iff_odd_or_dvd hs (by omega)).mp hp'.1 a
              (Multiset.mem_of_mem_erase ha), rfl⟩,
          fun a ha ↦ hp'.2.2.2 a (Multiset.mem_of_mem_erase ha)⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (mem_sCongruentPartitionsLeast.mp hp₁).2.2.1
        have h2 := (mem_sCongruentPartitionsLeast.mp hp₂).2.2.1
        have hparts := congrArg Nat.Partition.parts heq; simp only [mkPart_parts] at hparts
        exact Nat.Partition.ext (by
          rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts])
      · intro q hq
        simp only [K, Finset.mem_filter, mem_sCongruentPartitionsLen] at hq
        let p : Nat.Partition n := mkPart (l ::ₘ q.parts)
          (fun a ha ↦ by
            rcases Multiset.mem_cons.mp ha with rfl | h
            · exact hl_pos
            · exact q.parts_pos h)
          (by simp [q.parts_sum]; omega)
        refine ⟨p, mem_sCongruentPartitionsLeast.mpr ⟨?_, ?_, ?_, ?_⟩, Nat.Partition.ext ?_⟩
        · rw [isSCongruent_iff_odd_or_dvd hs (by omega)]; intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | h
          · exact hl_cong
          · exact (isSCongruent_iff_odd_or_dvd hs (by omega)).mp hq.1.1 a h
        · simp [p, hq.1.2]; omega
        · simp [p]
        · intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | h
          · exact le_rfl
          · exact hq.2 a h
        · simp [p]
    have hdisj : (congruentOddLT l : Set ℕ).PairwiseDisjoint
        (fun i ↦ sCongruentPartitionsLeast s i (n - l) (k - 1)) := fun i₁ _ i₂ _ hne ↦ by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro q hq1 hq2
      exact hne (le_antisymm ((mem_sCongruentPartitionsLeast.mp hq1).2.2.2 i₂
        (mem_sCongruentPartitionsLeast.mp hq2).2.2.1)
        ((mem_sCongruentPartitionsLeast.mp hq2).2.2.2 i₁
          (mem_sCongruentPartitionsLeast.mp hq1).2.2.1))
    have hdisj_K : Disjoint K
        ((congruentOddLT l).biUnion fun i ↦ sCongruentPartitionsLeast s i (n - l) (k - 1)) := by
      rw [Finset.disjoint_left]; intro q hq1 hq2
      obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hq2
      have h1 := (Finset.mem_filter.mp hq1).2 i (mem_sCongruentPartitionsLeast.mp hqi).2.2.1
      have h2 := (mem_congruentOddLT.mp hi).1
      omega
    have hunion : sCongruentPartitionsLen s (n - l) (k - 1) =
        K ∪ (congruentOddLT l).biUnion fun i ↦ sCongruentPartitionsLeast s i (n - l) (k - 1) := by
      ext q; simp only [Finset.mem_union, Finset.mem_biUnion, K, Finset.mem_filter,
        mem_sCongruentPartitionsLen, mem_sCongruentPartitionsLeast, mem_congruentOddLT]
      constructor
      · rintro ⟨hc, hcard⟩
        by_cases hall : ∀ a ∈ q.parts, l ≤ a
        · exact Or.inl ⟨⟨hc, hcard⟩, hall⟩
        · right; have hne : q.parts ≠ 0 := fun h ↦ hall fun a ha ↦ by simp [h] at ha
          obtain ⟨m, hm_mem, hm_le⟩ := multiset_min'_mem_le hne
          have hml : m < l := by
            push Not at hall; obtain ⟨a, ha, hal⟩ := hall; exact lt_of_le_of_lt (hm_le a ha) hal
          have ho : Odd m := by
            rcases (isSCongruent_iff_odd_or_dvd hs (by omega)).mp hc m hm_mem with ho | hd
            · exact ho
            · exact absurd (Nat.le_of_dvd (q.parts_pos hm_mem) hd)
                (not_le.mpr (lt_of_lt_of_le hml hl_le))
          exact ⟨m, ⟨hml, ho⟩, hc, hcard, hm_mem, hm_le⟩
      · rintro (⟨h1, _⟩ | ⟨_, _, hc, hcard, _⟩)
        · exact h1
        · exact ⟨hc, hcard⟩
    rw [sCongruentCountLen_def, hunion, Finset.card_union_of_disjoint hdisj_K,
      Finset.card_biUnion hdisj, hK_card]

/-- **Theorem 7** (`paper.tex:780`, subtraction form):
`C_s^l(n, k) = C_s(n - l, k - 1) - ∑_{i ∈ N'(l)} C_s^i(n - l, k - 1)`. -/
theorem sCongruentCountLeastZ_eq_sub {s l n k : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : l ∈ congruentMinParts s) :
    sCongruentCountLeastZ s l n k =
      sCongruentCountLenZ s ((n : ℤ) - l) ((k : ℤ) - 1) -
        ∑ i ∈ congruentOddLT l, sCongruentCountLeastZ s i ((n : ℤ) - l) ((k : ℤ) - 1) := by
  have := sCongruentCountLeastZ_add_sum_eq hs hs4 hn hk hl; omega

/-- Base case `C_s^1(n, k) = C_s(n - 1, k - 1)` from `paper.tex:778`. -/
theorem sCongruentCountLeastZ_one {s n k : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    sCongruentCountLeastZ s 1 n k = sCongruentCountLenZ s ((n : ℤ) - 1) ((k : ℤ) - 1) := by
  have h1 : 1 ∈ congruentMinParts s := mem_congruentMinParts.mpr (Or.inl ⟨by omega, odd_one⟩)
  have h := sCongruentCountLeastZ_add_sum_eq hs hs4 hn hk h1
  have hemp : congruentOddLT 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro i hi
    rw [mem_congruentOddLT] at hi; have := hi.2.pos; omega
  rwa [hemp, Finset.sum_empty, add_zero] at h

/-- **Theorem 7** (`paper.tex:780`): `C_s^{s+1}(n, k) = C_s(n - s * k, k)`. -/
theorem sCongruentCountGtZ_eq {s n k : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    (_hn : 1 ≤ n) (_hk : 1 ≤ k) :
    sCongruentCountGtZ s n k = sCongruentCountLenZ s ((n : ℤ) - s * k) k := by
  have hodd_add : ∀ a : ℕ, Odd (a + s) ↔ Odd a := fun a ↦ by
    obtain ⟨m, rfl⟩ := hs
    simp only [Nat.odd_iff]; omega
  have hdvd_add : ∀ a : ℕ, s ∣ (a + s) ↔ s ∣ a := fun a ↦ Nat.dvd_add_self_right
  by_cases hsk : n < s * k
  · have hemp : sCongruentPartitionsGt s n k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have hp' := mem_sCongruentPartitionsGt.mp hp
      have hsum : s * k ≤ p.parts.sum := by
        calc s * k = s * p.parts.card := by rw [hp'.2.1]
          _ ≤ p.parts.sum := multiset_const_mul_le_sum fun a ha ↦ le_of_lt (hp'.2.2 a ha)
      rw [p.parts_sum] at hsum; omega
    rw [sCongruentCountGtZ_natCast, hemp, Finset.card_empty,
      sCongruentCountLenZ_eq_zero_of_neg_left (by omega)]
  · have hskn : s * k ≤ n := not_lt.mp hsk
    rw [show ((n : ℤ) - s * k) = ((n - s * k : ℕ) : ℤ) by omega,
      sCongruentCountGtZ_natCast, sCongruentCountLenZ_natCast, sCongruentCountLen_def]
    refine Finset.card_bij
      (fun p hp ↦
        let hp' := mem_sCongruentPartitionsGt.mp hp
        mkPart (p.parts.map (· - s))
          (fun b hb ↦ by
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb; have := hp'.2.2 a ha; omega)
          (by
            have hs1 := multiset_map_sub_sum (M := p.parts) (m := s)
              fun a ha ↦ le_of_lt (hp'.2.2 a ha)
            rw [hp'.2.1, p.parts_sum] at hs1; omega))
      ?_ ?_ ?_
    · intro p hp
      have hp' := mem_sCongruentPartitionsGt.mp hp
      rw [mem_sCongruentPartitionsLen, mkPart_parts, Multiset.card_map,
        isSCongruent_iff_odd_or_dvd hs (by omega)]
      refine ⟨fun b hb ↦ ?_, hp'.2.1⟩
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
      have hsa := hp'.2.2 a ha
      rw [← hodd_add (a - s), ← hdvd_add (a - s), Nat.sub_add_cancel (le_of_lt hsa)]
      exact (isSCongruent_iff_odd_or_dvd hs (by omega)).mp hp'.1 a ha
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (mem_sCongruentPartitionsGt.mp hp₁).2.2
      have h2 := (mem_sCongruentPartitionsGt.mp hp₂).2.2
      have hparts := congrArg Nat.Partition.parts heq; simp only [mkPart_parts] at hparts
      refine Nat.Partition.ext ?_
      have hmap : ∀ (p : Nat.Partition n), (∀ a ∈ p.parts, s < a) →
          (p.parts.map (· - s)).map (· + s) = p.parts := fun p hp ↦ by
        rw [Multiset.map_map]
        exact (Multiset.map_congr rfl fun a ha ↦
          Nat.sub_add_cancel (le_of_lt (hp a ha))).trans (Multiset.map_id' _)
      rw [← hmap p₁ h1, ← hmap p₂ h2, hparts]
    · intro q hq
      have hq' := mem_sCongruentPartitionsLen.mp hq
      let p : Nat.Partition n := mkPart (q.parts.map (· + s))
        (fun a ha ↦ by obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; omega)
        (by rw [multiset_map_add_sum, q.parts_sum, hq'.2]; omega)
      have hp_gt : ∀ a ∈ p.parts, s < a := fun a ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp (by simpa [p] using ha)
        have := q.parts_pos hb; omega
      have hp_mem : p ∈ sCongruentPartitionsGt s n k := by
        rw [mem_sCongruentPartitionsGt, isSCongruent_iff_odd_or_dvd hs (by omega)]
        refine ⟨fun a ha ↦ ?_, by simp [p, hq'.2], hp_gt⟩
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp (by simpa [p] using ha)
        rw [hodd_add, hdvd_add]
        exact (isSCongruent_iff_odd_or_dvd hs (by omega)).mp hq'.1 b hb
      refine ⟨p, hp_mem, Nat.Partition.ext ?_⟩
      simp only [p, mkPart_parts, Multiset.map_map]
      exact (Multiset.map_congr rfl fun b _ ↦ by dsimp; omega).trans (Multiset.map_id' _)

end Theorem7

/-! ### Theorem 8: Recurrence for `D_s(n, k)` -/

section Theorem8

private theorem card_sDuplicate_eq_half {s n k : ℕ} (hs4 : 4 ≤ s) (_hn : 1 ≤ n) (hk : 1 ≤ k) :
    ((sDuplicatePartitionsLen s n k).filter fun p ↦ s / 2 ∈ p.parts).card =
      sDuplicateCountLenZ s ((n : ℤ) - (s / 2 : ℕ)) ((k : ℤ) - 1) := by
  let m := s / 2; have hm : 2 ≤ m := by omega
  by_cases hnm : n < m
  · have hemp : ((sDuplicatePartitionsLen s n k).filter fun p ↦ m ∈ p.parts) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have hmem := (Finset.mem_filter.mp hp).2
      have := Multiset.single_le_sum (α := ℕ) (fun _ _ ↦ Nat.zero_le _) m hmem
      rw [p.parts_sum] at this; omega
    rw [hemp, Finset.card_empty, sDuplicateCountLenZ_eq_zero_of_neg_left (by omega)]
  · have hmn : m ≤ n := not_lt.mp hnm
    rw [show ((n : ℤ) - (m : ℕ)) = ((n - m : ℕ) : ℤ) by omega,
      show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
      sDuplicateCountLenZ_natCast, sDuplicateCountLen_def]
    refine Finset.card_bij
      (fun p hp ↦
        let hmem := (Finset.mem_filter.mp hp).2
        mkPart (p.parts.erase m) (fun a ha ↦ p.parts_pos (Multiset.mem_of_mem_erase ha))
          (by have hs_sum := congrArg Multiset.sum (Multiset.cons_erase hmem)
              rw [Multiset.sum_cons, p.parts_sum] at hs_sum
              change m + (p.parts.erase m).sum = n at hs_sum
              omega))
      ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_sDuplicatePartitionsLen] at hp
      rw [mem_sDuplicatePartitionsLen, mkPart_parts, Multiset.card_erase_of_mem hp.2, hp.1.2,
        isSDuplicate_iff_count_le_one]
      refine ⟨fun a ha hnd ↦ ?_, rfl⟩
      exact le_trans (Multiset.count_le_of_le a (Multiset.erase_le _ _))
        ((isSDuplicate_iff_count_le_one s).mp hp.1.1 a (Multiset.mem_of_mem_erase ha) hnd)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      have hparts := congrArg Nat.Partition.parts heq; simp only [mkPart_parts] at hparts
      exact Nat.Partition.ext (by rw [← Multiset.cons_erase h1, ← Multiset.cons_erase h2, hparts])
    · intro q hq
      rw [mem_sDuplicatePartitionsLen] at hq
      let p : Nat.Partition n := mkPart (m ::ₘ q.parts)
        (fun a ha ↦ by
          rcases Multiset.mem_cons.mp ha with rfl | h
          · omega
          · exact q.parts_pos h)
        (by simp [q.parts_sum]; omega)
      have hp_mem : p ∈ (sDuplicatePartitionsLen s n k).filter fun p ↦ m ∈ p.parts := by
        simp only [Finset.mem_filter, mem_sDuplicatePartitionsLen]
        refine ⟨⟨?_, by simp [p, hq.2]; omega⟩, by simp [p]⟩
        rw [isSDuplicate_iff_count_le_one]; intro a ha hnd
        rcases Multiset.mem_cons.mp (by simpa [p] using ha) with rfl | haq
        · exact absurd (dvd_refl m) hnd
        · rw [mkPart_parts, Multiset.count_cons_of_ne (fun h ↦ hnd (by change m ∣ a; simp [h]))]
          exact (isSDuplicate_iff_count_le_one s).mp hq.1 a haq hnd
      refine ⟨p, hp_mem, Nat.Partition.ext (by simp [p])⟩

private theorem card_sDuplicate_eq_subset {s n k : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    {α : Finset ℕ} (hα : α ∈ smallDistinctSubsets s) :
    ((sDuplicatePartitionsLen s n k).filter fun p ↦
        s / 2 ∉ p.parts ∧ p.parts.filter (· < s / 2) = α.val).card =
      sDuplicateCountLenZ s ((n : ℤ) - ((s : ℤ) * ((k : ℤ) - α.card)) / 2 - α.sum id)
        ((k : ℤ) - α.card) := by
  let m := s / 2
  have h2m : s = 2 * m := by obtain ⟨r, rfl⟩ := hs; omega
  have hsub : α ⊆ Finset.Ico 1 m :=
    Finset.mem_powerset.mp (by simpa [smallDistinctSubsets_def] using hα)
  have hm_lt : ∀ a ∈ α.val, 0 < a ∧ a < m := fun a ha ↦ by
    have := Finset.mem_Ico.mp (hsub (Finset.mem_coe.mp ha)); omega
  have hsum_α : α.val.sum = α.sum id := by rw [Finset.sum_eq_multiset_sum, Multiset.map_id]
  by_cases hka : k < α.card
  · have hemp : ((sDuplicatePartitionsLen s n k).filter fun p ↦
        m ∉ p.parts ∧ p.parts.filter (· < m) = α.val) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
      have h1 := (mem_sDuplicatePartitionsLen.mp (Finset.mem_filter.mp hp).1).2
      have h2 := (Finset.mem_filter.mp hp).2.2
      have hle : (p.parts.filter (· < m)).card ≤ p.parts.card :=
        Multiset.card_le_card (Multiset.filter_le _ _)
      rw [h2, Finset.card_val, h1] at hle; omega
    rw [hemp, Finset.card_empty, sDuplicateCountLenZ_eq_zero_of_neg_right (by omega)]
  · have hak : α.card ≤ k := not_lt.mp hka
    have hdiv : ((s : ℤ) * ((k : ℤ) - α.card)) / 2 = ((m * (k - α.card) : ℕ) : ℤ) := by
      rw [h2m]; push_cast
      rw [show (2 : ℤ) * m * ((k : ℤ) - α.card) = 2 * (m * ((k : ℤ) - α.card)) by ring,
        Int.mul_ediv_cancel_left _ (by decide),
        show ((k : ℤ) - α.card) = ((k - α.card : ℕ) : ℤ) by omega]
    rw [hdiv]
    by_cases hsum_lt : n < m * (k - α.card) + α.sum id
    · have hemp : ((sDuplicatePartitionsLen s n k).filter fun p ↦
          m ∉ p.parts ∧ p.parts.filter (· < m) = α.val) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp', _, hflt⟩
        have hcard := (mem_sDuplicatePartitionsLen.mp hp').2
        have hsplit := multiset_filter_lt_add_ge p.parts m
        have hcard_ge : (p.parts.filter (m ≤ ·)).card = k - α.card := by
          have := congrArg Multiset.card hsplit
          rw [Multiset.card_add, hflt, Finset.card_val, hcard] at this; omega
        have hsum_ge : m * (k - α.card) ≤ (p.parts.filter (m ≤ ·)).sum := by
          calc m * (k - α.card) = m * (p.parts.filter (m ≤ ·)).card := by rw [hcard_ge]
            _ ≤ (p.parts.filter (m ≤ ·)).sum :=
              multiset_const_mul_le_sum fun a ha ↦ (Multiset.mem_filter.mp ha).2
        have := congrArg Multiset.sum hsplit
        rw [Multiset.sum_add, hflt, hsum_α, p.parts_sum] at this; omega
      rw [hemp, Finset.card_empty, sDuplicateCountLenZ_eq_zero_of_neg_left (by omega)]
    · have hle : m * (k - α.card) + α.sum id ≤ n := not_lt.mp hsum_lt
      rw [show ((n : ℤ) - ((m * (k - α.card) : ℕ) : ℤ) - (α.sum id : ℕ)) =
          ((n - m * (k - α.card) - α.sum id : ℕ) : ℤ) by omega,
        show ((k : ℤ) - α.card) = ((k - α.card : ℕ) : ℤ) by omega,
        sDuplicateCountLenZ_natCast, sDuplicateCountLen_def]
      have hdvd_add : ∀ a : ℕ, m ∣ (a + m) ↔ m ∣ a := fun a ↦ Nat.dvd_add_self_right
      refine Finset.card_bij
        (fun p hp ↦
          let hp' := mem_sDuplicatePartitionsLen.mp (Finset.mem_filter.mp hp).1
          let hnm := (Finset.mem_filter.mp hp).2.1
          let hflt := (Finset.mem_filter.mp hp).2.2
          let Mgt := p.parts.filter (m < ·)
          have hsplit : p.parts.filter (· < m) + Mgt = p.parts := by
            have := multiset_filter_lt_add_ge p.parts m
            rwa [show p.parts.filter (m ≤ ·) = Mgt from Multiset.filter_congr fun a ha ↦
              ⟨fun h ↦ lt_of_le_of_ne h (fun he ↦ hnm (by change m ∈ p.parts; rwa [he])),
                le_of_lt⟩] at this
          have hcard_gt : Mgt.card = k - α.card := by
            have := congrArg Multiset.card hsplit
            rw [Multiset.card_add, hflt, Finset.card_val, hp'.2] at this; omega
          have hsum_gt : Mgt.sum = n - α.sum id := by
            have := congrArg Multiset.sum hsplit
            rw [Multiset.sum_add, hflt, hsum_α, p.parts_sum] at this; omega
          mkPart (Mgt.map (· - m))
            (fun b hb ↦ by
              obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
              have := (Multiset.mem_filter.mp ha).2; omega)
            (by
              have hs1 := multiset_map_sub_sum (M := Mgt) (m := m) fun a ha ↦
                le_of_lt (Multiset.mem_filter.mp ha).2
              rw [hcard_gt, hsum_gt] at hs1; omega))
        ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp', hnm, hflt⟩
        rcases mem_sDuplicatePartitionsLen.mp hp' with ⟨hdup, hcard⟩
        have hsplit : p.parts.filter (· < m) + p.parts.filter (m < ·) = p.parts := by
          have := multiset_filter_lt_add_ge p.parts m
          rwa [show p.parts.filter (m ≤ ·) = p.parts.filter (m < ·) from
            Multiset.filter_congr fun a ha ↦
              ⟨fun h ↦ lt_of_le_of_ne h (fun he ↦ hnm (by change m ∈ p.parts; rwa [he])),
                le_of_lt⟩] at this
        have hcard_gt : (p.parts.filter (m < ·)).card = k - α.card := by
          have := congrArg Multiset.card hsplit
          rw [Multiset.card_add, hflt, Finset.card_val, hcard] at this; omega
        rw [mem_sDuplicatePartitionsLen, mkPart_parts, Multiset.card_map,
          isSDuplicate_iff_count_le_one]
        refine ⟨fun b hb hnd ↦ ?_, hcard_gt⟩
        dsimp only at hb ⊢; rw [mkPart_parts] at hb ⊢
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
        have hma : m < a := (Multiset.mem_filter.mp ha).2
        have hposb : 0 < a - m := by omega
        rw [multiset_map_sub_count (fun x hx ↦ (Multiset.mem_filter.mp hx).2) hposb,
          Nat.sub_add_cancel (le_of_lt hma), Multiset.count_filter_of_pos hma]
        refine (isSDuplicate_iff_count_le_one s).mp hdup a (Multiset.mem_filter.mp ha).1 ?_
        intro hdvd; apply hnd; change m ∣ a - m
        rw [← hdvd_add (a - m), Nat.sub_add_cancel (le_of_lt hma)]; exact hdvd
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_filter.mp hp₁ with ⟨_, hnm₁, hflt₁⟩
        rcases Finset.mem_filter.mp hp₂ with ⟨_, hnm₂, hflt₂⟩
        have hparts := congrArg Nat.Partition.parts heq; simp only [mkPart_parts] at hparts
        have hgt_eq : p₁.parts.filter (m < ·) = p₂.parts.filter (m < ·) := by
          have hback : ∀ M : Multiset ℕ, (∀ a ∈ M, m < a) →
              (M.map (· - m)).map (· + m) = M := fun M hM ↦ by
            rw [Multiset.map_map]
            exact (Multiset.map_congr rfl fun a ha ↦
              Nat.sub_add_cancel (le_of_lt (hM a ha))).trans (Multiset.map_id' _)
          calc p₁.parts.filter (m < ·)
              = ((p₁.parts.filter (m < ·)).map (· - m)).map (· + m) :=
                (hback _ fun a ha ↦ (Multiset.mem_filter.mp ha).2).symm
            _ = ((p₂.parts.filter (m < ·)).map (· - m)).map (· + m) := by rw [hparts]
            _ = p₂.parts.filter (m < ·) :=
                hback _ fun a ha ↦ (Multiset.mem_filter.mp ha).2
        have hsp : ∀ (p : Nat.Partition n), m ∉ p.parts →
            p.parts.filter (· < m) + p.parts.filter (m < ·) = p.parts := fun p hnm ↦ by
          have := multiset_filter_lt_add_ge p.parts m
          rwa [show p.parts.filter (m ≤ ·) = p.parts.filter (m < ·) from
            Multiset.filter_congr fun a ha ↦
              ⟨fun h ↦ lt_of_le_of_ne h (fun he ↦ hnm (he ▸ ha)), le_of_lt⟩] at this
        exact Nat.Partition.ext (by rw [← hsp p₁ hnm₁, ← hsp p₂ hnm₂, hflt₁, hflt₂, hgt_eq])
      · intro q hq
        rcases mem_sDuplicatePartitionsLen.mp hq with ⟨hdup, hcard⟩
        let M : Multiset ℕ := q.parts.map (· + m) + α.val
        have hpos : ∀ a ∈ M, 0 < a := fun a ha ↦ by
          rcases Multiset.mem_add.mp ha with h1 | h1
          · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp h1; have := q.parts_pos hb; omega
          · exact (hm_lt a h1).1
        have hsum : M.sum = n := by
          simp only [M, Multiset.sum_add, multiset_map_add_sum, hsum_α, q.parts_sum, hcard]; omega
        let p := mkPart M hpos hsum
        have hnm : m ∉ p.parts := fun h ↦ by
          rcases Multiset.mem_add.mp (h : m ∈ q.parts.map (· + m) + α.val) with h1 | h1
          · obtain ⟨b, hb, hbm⟩ := Multiset.mem_map.mp h1; have := q.parts_pos hb; omega
          · exact (hm_lt m h1).2.false
        have hflt : p.parts.filter (· < m) = α.val := by
          simp only [p, mkPart_parts, M, Multiset.filter_add]
          rw [Multiset.filter_eq_nil.mpr (fun a ha ↦ by
            obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; omega), zero_add,
            Multiset.filter_eq_self.mpr (fun a ha ↦ (hm_lt a ha).2)]
        have hp_mem : p ∈ (sDuplicatePartitionsLen s n k).filter fun p ↦
            m ∉ p.parts ∧ p.parts.filter (· < m) = α.val := by
          simp only [Finset.mem_filter, mem_sDuplicatePartitionsLen]
          refine ⟨⟨?_, by simp [p, M, hcard]; omega⟩, hnm, hflt⟩
          rw [isSDuplicate_iff_count_le_one]; intro a ha hnd
          rcases Multiset.mem_add.mp (ha : a ∈ q.parts.map (· + m) + α.val) with h1 | h1
          · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp h1
            have hna : b + m ∉ α.val := fun h' ↦ by have := (hm_lt _ h').2; omega
            dsimp only [p, M]
            rw [mkPart_parts, Multiset.count_add, multiset_map_add_count,
              Multiset.count_eq_zero.mpr hna, add_zero]
            exact (isSDuplicate_iff_count_le_one s).mp hdup b hb
              (fun hm' ↦ hnd ((hdvd_add b).mpr hm'))
          · have hma := (hm_lt a h1).2
            have haq : a ∉ q.parts.map (· + m) := fun h' ↦ by
              obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp h'; omega
            dsimp only [p, M]
            rw [mkPart_parts, Multiset.count_add, Multiset.count_eq_zero.mpr haq, zero_add]
            exact Multiset.nodup_iff_count_le_one.mp α.nodup a
        refine ⟨p, hp_mem, Nat.Partition.ext ?_⟩
        have hgt : p.parts.filter (m < ·) = q.parts.map (· + m) := by
          simp only [p, mkPart_parts, M, Multiset.filter_add]
          rw [Multiset.filter_eq_self.mpr (fun a ha ↦ by
            obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; have := q.parts_pos hb; omega),
            Multiset.filter_eq_nil.mpr (fun a ha ↦ not_lt.mpr (le_of_lt (hm_lt a ha).2)),
            add_zero]
        rw [mkPart_parts, hgt, Multiset.map_map]; simp

/-- **Theorem 8** (`paper.tex:892`): for `Even s`, `4 ≤ s`, and `n, k ≥ 1`,
`D_s(n, k) = D_s(n - s/2, k - 1) + ∑_{α ∈ A(s)} D_s(n - s(k - |α|)/2 - |α|, k - |α|)`. -/
theorem sDuplicateCountLen_recurrence {s n k : ℕ} (hs : Even s) (hs4 : 4 ≤ s)
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    sDuplicateCountLen s n k =
      sDuplicateCountLenZ s ((n : ℤ) - (s / 2 : ℕ)) ((k : ℤ) - 1) +
        ∑ α ∈ smallDistinctSubsets s,
          sDuplicateCountLenZ s ((n : ℤ) - ((s : ℤ) * ((k : ℤ) - α.card)) / 2 - α.sum id)
            ((k : ℤ) - α.card) := by
  let m := s / 2
  let D_eq := (sDuplicatePartitionsLen s n k).filter fun p ↦ m ∈ p.parts
  let D_sub : Finset ℕ → Finset (Nat.Partition n) := fun α ↦
    (sDuplicatePartitionsLen s n k).filter fun p ↦ m ∉ p.parts ∧ p.parts.filter (· < m) = α.val
  have hdisj_sub : (smallDistinctSubsets s : Set (Finset ℕ)).PairwiseDisjoint D_sub := by
    intro α₁ _ α₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2.2
    have h2 := (Finset.mem_filter.mp hp2).2.2
    exact hne (Finset.val_inj.mp (h1.symm.trans h2))
  have hdisj_eq : Disjoint D_eq ((smallDistinctSubsets s).biUnion D_sub) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    obtain ⟨α, _, hpα⟩ := Finset.mem_biUnion.mp hp2
    exact (Finset.mem_filter.mp hpα).2.1 (Finset.mem_filter.mp hp1).2
  have hunion : sDuplicatePartitionsLen s n k =
      D_eq ∪ (smallDistinctSubsets s).biUnion D_sub := by
    ext p; simp only [Finset.mem_union, Finset.mem_biUnion, D_eq, D_sub, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hm : m ∈ p.parts
      · exact Or.inl ⟨hp, hm⟩
      · right
        have hnodup : (p.parts.filter (· < m)).Nodup :=
          Multiset.nodup_iff_count_le_one.mpr fun a ↦ by
            rw [Multiset.count_filter]; split_ifs with ha
            · by_cases ham : a ∈ p.parts
              · refine (isSDuplicate_iff_count_le_one s).mp (mem_sDuplicatePartitionsLen.mp hp).1
                  a ham ?_
                have hpa := p.parts_pos ham; exact Nat.not_dvd_of_pos_of_lt hpa ha
              · simp [Multiset.count_eq_zero.mpr ham]
            · simp
        let α : Finset ℕ := ⟨p.parts.filter (· < m), hnodup⟩
        have hα : α ∈ smallDistinctSubsets s := by
          rw [smallDistinctSubsets_def, Finset.mem_powerset]; intro a ha
          have ha' := Multiset.mem_filter.mp ha
          exact Finset.mem_Ico.mpr ⟨p.parts_pos ha'.1, ha'.2⟩
        exact ⟨α, hα, hp, hm, rfl⟩
    · rintro (⟨hp, _⟩ | ⟨_, _, hp, _⟩) <;> exact hp
  rw [sDuplicateCountLen_def, hunion, Finset.card_union_of_disjoint hdisj_eq,
    Finset.card_biUnion hdisj_sub, card_sDuplicate_eq_half hs4 hn hk]
  congr 1; exact Finset.sum_congr rfl fun α hα ↦ card_sDuplicate_eq_subset hs hs4 hα

/-- Example 5 specialization (`\eqref{4duprec}`, `paper.tex:930`) at `s = 4`:
`D_4(n, k) = D_4(n - 2, k - 1) + D_4(n - 2k, k) + D_4(n - 2(k - 1) - 1, k - 1)`. -/
theorem sDuplicateCountLen_four_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    sDuplicateCountLen 4 n k =
      sDuplicateCountLenZ 4 ((n : ℤ) - 2) ((k : ℤ) - 1) +
        sDuplicateCountLenZ 4 ((n : ℤ) - 2 * k) k +
        sDuplicateCountLenZ 4 ((n : ℤ) - 2 * ((k : ℤ) - 1) - 1) ((k : ℤ) - 1) := by
  have hrec := sDuplicateCountLen_recurrence (by decide : Even 4) (by decide : 4 ≤ 4) hn hk
  have hsub : smallDistinctSubsets 4 = {∅, {1}} := by decide
  rw [hsub, Finset.sum_pair (by decide : (∅ : Finset ℕ) ≠ {1})] at hrec
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero, Finset.sum_empty, Finset.card_singleton,
    Nat.cast_one, Nat.cast_ofNat, Finset.sum_singleton, id_eq] at hrec
  rw [show ((4 : ℤ) * k) / 2 = 2 * k by omega,
    show ((4 : ℤ) * ((k : ℤ) - 1)) / 2 = 2 * ((k : ℤ) - 1) by omega] at hrec
  norm_num at hrec
  linarith

/-- Example 5 specialization (`paper.tex:932-941`) at `s = 8`: corrected first term
`D_8(n - 4, k - 1)` plus the 8 subset terms over `A(8)` (`paper.tex:934` prints `n - 4k` as a
typographical error). -/
theorem sDuplicateCountLen_eight_recurrence {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    sDuplicateCountLen 8 n k =
      sDuplicateCountLenZ 8 ((n : ℤ) - 4) ((k : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * k) k +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * ((k : ℤ) - 1) - 1) ((k : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * ((k : ℤ) - 1) - 2) ((k : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * ((k : ℤ) - 1) - 3) ((k : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * ((k : ℤ) - 2) - 3) ((k : ℤ) - 2) +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * ((k : ℤ) - 2) - 4) ((k : ℤ) - 2) +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * ((k : ℤ) - 2) - 5) ((k : ℤ) - 2) +
        sDuplicateCountLenZ 8 ((n : ℤ) - 4 * ((k : ℤ) - 3) - 6) ((k : ℤ) - 3) := by
  have hrec := sDuplicateCountLen_recurrence (by decide : Even 8) (by decide : 4 ≤ 8) hn hk
  have hsub : smallDistinctSubsets 8 =
      {∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} := by decide
  rw [hsub] at hrec
  repeat rw [Finset.sum_insert (by decide)] at hrec
  rw [Finset.sum_singleton] at hrec
  simp only [Finset.card_empty, Finset.card_singleton, Finset.sum_empty, Finset.sum_singleton,
    id_eq, show ({1, 2} : Finset ℕ).card = 2 by decide,
    show ({1, 3} : Finset ℕ).card = 2 by decide,
    show ({2, 3} : Finset ℕ).card = 2 by decide,
    show ({1, 2, 3} : Finset ℕ).card = 3 by decide,
    show ∑ x ∈ ({1, 2, 3} : Finset ℕ), x = 6 by decide,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at hrec
  have hmul : ∀ z : ℤ, (8 : ℤ) * z / 2 = 4 * z := fun z ↦ by omega
  simp only [hmul] at hrec
  norm_num at hrec
  linarith

private theorem sDuplicateCountLen_eight_five_two : sDuplicateCountLen 8 5 2 = 2 := by
  rw [sDuplicateCountLen_def]
  have himg : (sDuplicatePartitionsLen 8 5 2).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4, 1], [3, 2]} := by
    ext w; simp only [Finset.mem_image, mem_sDuplicatePartitionsLen, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, ⟨hdup, hcard⟩, rfl⟩
      rcases Nat.Partition.sort_parts_five p with h | h | h | h | h | h | h
      · exfalso; have := congrArg List.length h; simp [hcard] at this
      · exact Or.inl h
      · exact Or.inr h
      all_goals (exfalso; have := congrArg List.length h; simp [hcard] at this)
    · rintro (rfl | rfl)
      · refine ⟨mkPart ↑([4, 1] : List ℕ) (by decide) (by decide), ⟨?_, by decide⟩, ?_⟩
        · rw [isSDuplicate_iff]; intro a ha hlt
          rcases (by simpa using ha : a = 4 ∨ a = 1) with rfl | rfl
          · decide
          · exfalso; revert hlt; decide
        · rw [mkPart_parts, Multiset.coe_sort, List.mergeSort_eq_self _ (by simp)]
      · refine ⟨mkPart ↑([3, 2] : List ℕ) (by decide) (by decide), ⟨?_, by decide⟩, ?_⟩
        · rw [isSDuplicate_iff]; intro a ha hlt
          rcases (by simpa using ha : a = 3 ∨ a = 2) with rfl | rfl <;>
            (exfalso; revert hlt; decide)
        · rw [mkPart_parts, Multiset.coe_sort, List.mergeSort_eq_self _ (by simp)]
  rw [← Finset.card_image_of_injective _ (Nat.Partition.sort_parts_injective (n := 5)), himg]
  decide

private theorem sDuplicateCountLen_eight_zero_zero : sDuplicateCountLen 8 0 0 = 1 :=
  sDuplicateCountLen_zero_zero 8

/-- Discrepancy witness (`paper.tex:934`): replacing the true first term
`D_8(n - 4, k - 1)` by the printed `D_8(n - 4k, k - 1)` fails at `(n, k) = (5, 2)` (`2 ≠ 1`). -/
theorem sDuplicateCountLen_eight_paper_typo_counterexample :
    sDuplicateCountLen 8 5 2 ≠
      sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * 2) ((2 : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * 2) 2 +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * ((2 : ℤ) - 1) - 1) ((2 : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * ((2 : ℤ) - 1) - 2) ((2 : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * ((2 : ℤ) - 1) - 3) ((2 : ℤ) - 1) +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * ((2 : ℤ) - 2) - 3) ((2 : ℤ) - 2) +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * ((2 : ℤ) - 2) - 4) ((2 : ℤ) - 2) +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * ((2 : ℤ) - 2) - 5) ((2 : ℤ) - 2) +
        sDuplicateCountLenZ 8 ((5 : ℤ) - 4 * ((2 : ℤ) - 3) - 6) ((2 : ℤ) - 3) := by
  have hz01 : sDuplicateCountLen 8 0 1 = 0 := by
    rw [sDuplicateCountLen_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; have := Nat.Partition.card_parts_le p
    rw [mem_sDuplicatePartitionsLen] at hp; omega
  have h10 : sDuplicateCountLen 8 1 0 = 0 := by
    rw [sDuplicateCountLen_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; have := (mem_sDuplicatePartitionsLen.mp hp).2
    have h0 : p.parts = 0 := Multiset.card_eq_zero.mp this
    have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
  have h20 : sDuplicateCountLen 8 2 0 = 0 := by
    rw [sDuplicateCountLen_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; have := (mem_sDuplicatePartitionsLen.mp hp).2
    have h0 : p.parts = 0 := Multiset.card_eq_zero.mp this
    have := p.parts_sum; rw [h0, Multiset.sum_zero] at this; omega
  rw [sDuplicateCountLen_eight_five_two]
  norm_num [sDuplicateCountLenZ_eq_zero_of_neg_left, sDuplicateCountLenZ_eq_zero_of_neg_right,
    sDuplicateCountLenZ_def, hz01, h10, h20, sDuplicateCountLen_eight_zero_zero]

end Theorem8

/-! ### Theorem 9: Triangular Recurrence for `C_4(n)` -/

section Theorem9

/-- **Theorem 9** (`paper.tex:975`, generating-function identity): over any commutative ring `R`,
`(\sum C_4(n) X^n) * \psi(-X) = 1`, where `signedTriangularSeries R` is `\psi(-X)`. -/
theorem sCongruentSeries_four_mul_signedTriangularSeries (R : Type*) [CommRing R] :
    sCongruentSeries R 4 * PowerSeries.signedTriangularSeries R = 1 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  calc (sCongruentSeries R 4 * PowerSeries.signedTriangularSeries R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = (Nat.Partition.podSeries R * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          PowerSeries.signedTriangularSeries R := by
            rw [sCongruentSeries_four_eq_podSeries]; ring
    _ = Nat.Partition.oddDistinctsSeries R *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
            rw [Nat.Partition.podSeries_mul_expand_two_pentagonalSeries,
              PowerSeries.signedTriangularSeries_eq_tprod_odd_mul_expand_four]
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1)))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
            rw [Nat.Partition.oddDistinctsSeries_eq_tprod, mul_assoc]
    _ = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (4 * n + 2))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
            rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd]
    _ = 1 * expand 2 (NeZero.ne 2) (pentagonalSeries R) := by
            rw [PowerSeries.tprod_one_sub_four_add_two_mul_expand_four, one_mul]

/-- **Theorem 9** (`paper.tex:975`, recurrence): for every `n ≥ 1`,
`C_4(n) = ∑_{k ≥ 1} (-1)^{k(k+1)/2 + 1} C_4(n - k(k+1)/2)`. -/
theorem sCongruentCount_four_eq_sum_triangular {n : ℕ} (hn : 1 ≤ n) :
    (sCongruentCount 4 n : ℤ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k * (k + 1) / 2 ≤ n),
        (-1 : ℤ) ^ (k * (k + 1) / 2 + 1) *
          (sCongruentCountZ 4 ((n : ℤ) - (k * (k + 1) / 2 : ℕ)) : ℤ) := by
  let tri : ℕ → ℕ := fun k ↦ k * (k + 1) / 2
  have htri_strict : StrictMono tri := strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
    change k * (k + 1) / 2 < (k + 1) * (k + 1 + 1) / 2; nlinarith
  have hk_le_tri : ∀ k : ℕ, k ≤ tri k := fun k ↦ by
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    change k ≤ k * (k + 1) / 2; rcases k with _ | _ <;> [simp; nlinarith]
  have hc := congrArg (PowerSeries.coeff n) (sCongruentSeries_four_mul_signedTriangularSeries ℤ)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ (sCongruentSeries ℤ 4).coeff x * (PowerSeries.signedTriangularSeries ℤ).coeff y),
    PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0), Finset.sum_range_succ] at hc
  simp only [Nat.sub_self, coeff_sCongruentSeries] at hc
  have h0 : (PowerSeries.signedTriangularSeries ℤ).coeff 0 = 1 := by simp
  rw [h0, mul_one] at hc
  have hrew : ∑ x ∈ Finset.range n,
        (sCongruentCount 4 x : ℤ) * (PowerSeries.signedTriangularSeries ℤ).coeff (n - x) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ tri k ≤ n),
        (sCongruentCount 4 (n - tri k) : ℤ) * (-1 : ℤ) ^ (tri k) := by
    let T := (Finset.Icc 1 n).filter (fun k ↦ tri k ≤ n)
    have himg : Finset.image (fun k ↦ n - tri k) T ⊆ Finset.range n := by
      intro x hx; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have htk_pos : 1 ≤ tri k := le_trans hk1 (hk_le_tri k)
      have htk_le : tri k ≤ n := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset himg fun x hx hnotin ↦ ?_,
      Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq ↦ by
        have htk₁ : tri k₁ ≤ n := (Finset.mem_filter.mp hk₁).2
        have htk₂ : tri k₂ ≤ n := (Finset.mem_filter.mp hk₂).2
        exact htri_strict.injective (by omega))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have htk_le : tri k ≤ n := (Finset.mem_filter.mp hk).2
      rw [show n - (n - tri k) = tri k by omega,
        PowerSeries.coeff_signedTriangularSeries_tri,
        Int.negOnePow_ceilHalf_eq_negOnePow_tri, Int.coe_negOnePow, Int.natAbs_natCast,
        neg_one_pow_eq_pow_mod_two]
    · have hx_lt : x < n := Finset.mem_range.mp hx
      have hno : ∀ k : ℕ, k * (k + 1) / 2 ≠ n - x := fun k heq ↦ by
        have hk1 : 1 ≤ k := by
          rcases k with _ | _
          · simp at heq; omega
          · omega
        change tri k = n - x at heq
        have hkn : k ≤ n := (hk_le_tri k).trans (by omega)
        exact hnotin (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hk1, hkn⟩, by omega⟩, by omega⟩)
      rw [PowerSeries.coeff_signedTriangularSeries_eq_zero ℤ hno, mul_zero]
  rw [hrew] at hc
  have hneg : (sCongruentCount 4 n : ℤ) =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ tri k ≤ n),
        -( (sCongruentCount 4 (n - tri k) : ℤ) * (-1 : ℤ) ^ (tri k) ) := by
    rw [Finset.sum_neg_distrib]; omega
  rw [hneg]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have htk : tri k ≤ n := (Finset.mem_filter.mp hk).2
  rw [show ((n : ℤ) - (tri k : ℕ)) = ((n - tri k : ℕ) : ℤ) by omega, sCongruentCountZ_natCast,
    pow_succ', neg_one_mul]; ring

end Theorem9

/-! ### Theorem 11 and Corollary 1: Generating Function and Recurrence for `D_4(n, 2)` -/

section Theorem11AndCorollary1

/-- Ordinary generating series `\sum_{n \ge 0} D_s(n, k) X^n \in R\llbracket X \rrbracket` of
`s`-duplicate partitions of `n` into `k` parts. -/
@[expose] noncomputable def sDuplicateLenSeries (R : Type*) [Semiring R] (s k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sDuplicateCountLen s n k : R)

theorem sDuplicateLenSeries_def (R : Type*) [Semiring R] (s k : ℕ) :
    sDuplicateLenSeries R s k = PowerSeries.mk fun n ↦ (sDuplicateCountLen s n k : R) := rfl

@[simp, grind =]
theorem coeff_sDuplicateLenSeries (R : Type*) [Semiring R] (s k n : ℕ) :
    (sDuplicateLenSeries R s k).coeff n = (sDuplicateCountLen s n k : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem map_sDuplicateLenSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (s k : ℕ) :
    PowerSeries.map f (sDuplicateLenSeries R s k) = sDuplicateLenSeries S s k :=
  PowerSeries.ext fun _ ↦ by simp

/-- **Corollary 1** (part 1, `paper.tex:1186`): `D_4(n, 1) = 1` for every `n ≥ 1`. -/
theorem sDuplicateCountLen_four_one {n : ℕ} (hn : 1 ≤ n) : sDuplicateCountLen 4 n 1 = 1 := by
  rw [sDuplicateCountLen_def,
    show sDuplicatePartitionsLen 4 n 1 = {Nat.Partition.indiscrete n} by
      ext p; simp only [mem_sDuplicatePartitionsLen, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hc⟩
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc
        have hasum : a = n := by simpa [ha] using p.parts_sum
        exact Nat.Partition.ext (by rw [ha, hasum, Nat.Partition.indiscrete_parts (by omega)])
      · rintro rfl
        rw [isSDuplicate_iff, Nat.Partition.indiscrete_parts (by omega)]
        refine ⟨fun a ha hlt ↦ ?_, by simp⟩
        rw [Multiset.mem_singleton] at ha; subst ha
        simp at hlt,
    Finset.card_singleton]

private theorem sDuplicateCountLen_zero_of_lt {s n k : ℕ} (h : n < k) :
    sDuplicateCountLen s n k = 0 := by
  rw [sDuplicateCountLen_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := Nat.Partition.card_parts_le p
  rw [mem_sDuplicatePartitionsLen] at hp; omega

private theorem sDuplicateCountLen_four_zero_one : sDuplicateCountLen 4 0 1 = 0 :=
  sDuplicateCountLen_zero_of_lt (by decide)

/-- **Corollary 1** (part 2, `paper.tex:1171`): initial values of `D_4(n, 2)` for `0 ≤ n ≤ 6`. -/
theorem sDuplicateCountLen_four_two_init :
    sDuplicateCountLen 4 0 2 = 0 ∧ sDuplicateCountLen 4 1 2 = 0 ∧
      sDuplicateCountLen 4 2 2 = 0 ∧ sDuplicateCountLen 4 3 2 = 1 ∧
      sDuplicateCountLen 4 4 2 = 2 ∧ sDuplicateCountLen 4 5 2 = 2 ∧
      sDuplicateCountLen 4 6 2 = 2 := by
  have h0 : sDuplicateCountLen 4 0 2 = 0 := sDuplicateCountLen_zero_of_lt (by decide)
  have h1 : sDuplicateCountLen 4 1 2 = 0 := sDuplicateCountLen_zero_of_lt (by decide)
  have h2 : sDuplicateCountLen 4 2 2 = 0 := by
    have hr := sDuplicateCountLen_four_recurrence (n := 2) (k := 2) (by decide) (by decide)
    norm_num [sDuplicateCountLenZ_def, sDuplicateCountLen_four_zero_one] at hr; exact hr
  have h3 : sDuplicateCountLen 4 3 2 = 1 := by
    have hr := sDuplicateCountLen_four_recurrence (n := 3) (k := 2) (by decide) (by decide)
    norm_num [sDuplicateCountLenZ_def, sDuplicateCountLen_four_zero_one,
      sDuplicateCountLen_four_one (n := 1) (by decide)] at hr
    exact hr
  have h4 : sDuplicateCountLen 4 4 2 = 2 := by
    have hr := sDuplicateCountLen_four_recurrence (n := 4) (k := 2) (by decide) (by decide)
    norm_num [sDuplicateCountLenZ_def, h0, sDuplicateCountLen_four_one (n := 1) (by decide),
      sDuplicateCountLen_four_one (n := 2) (by decide)] at hr; exact hr
  have h5 : sDuplicateCountLen 4 5 2 = 2 := by
    have hr := sDuplicateCountLen_four_recurrence (n := 5) (k := 2) (by decide) (by decide)
    norm_num [sDuplicateCountLenZ_def, h1, sDuplicateCountLen_four_one (n := 2) (by decide),
      sDuplicateCountLen_four_one (n := 3) (by decide)] at hr; exact hr
  have h6 : sDuplicateCountLen 4 6 2 = 2 := by
    have hr := sDuplicateCountLen_four_recurrence (n := 6) (k := 2) (by decide) (by decide)
    norm_num [sDuplicateCountLenZ_def, h2, sDuplicateCountLen_four_one (n := 3) (by decide),
      sDuplicateCountLen_four_one (n := 4) (by decide)] at hr; exact hr
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- **Corollary 1** (part 3, `paper.tex:1171`): for every `n ≥ 7`,
`D_4(n, 2) = D_4(n - 4, 2) + 2`. -/
theorem sDuplicateCountLen_four_two_recurrence {n : ℕ} (hn : 7 ≤ n) :
    sDuplicateCountLen 4 n 2 = sDuplicateCountLen 4 (n - 4) 2 + 2 := by
  have hr := sDuplicateCountLen_four_recurrence (n := n) (k := 2) (by omega) (by decide)
  rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega,
    show ((n : ℤ) - 2 * ((2 : ℕ) : ℤ)) = ((n - 4 : ℕ) : ℤ) by omega,
    show ((n : ℤ) - 2 * (((2 : ℕ) : ℤ) - 1) - 1) = ((n - 3 : ℕ) : ℤ) by omega,
    show (((2 : ℕ) : ℤ) - 1) = ((1 : ℕ) : ℤ) by decide] at hr
  simp only [sDuplicateCountLenZ_natCast] at hr
  rw [sDuplicateCountLen_four_one (by omega), sDuplicateCountLen_four_one (by omega)] at hr
  omega

/-- **Theorem 11** (`paper.tex:1154`, polynomial denominator-free form):
`(\sum_{n \ge 0} D_4(n, 2) X^n) (1 - X^2)^2 (1 - X^4) = 2 X^4 (1 - X^2) + X^3 (1 - X^4)`. -/
theorem sDuplicateLenSeries_four_two_mul (R : Type*) [CommRing R] :
    sDuplicateLenSeries R 4 2 * (1 - X ^ 2) ^ 2 * (1 - X ^ 4) =
      2 * X ^ 4 * (1 - X ^ 2) + X ^ 3 * (1 - X ^ 4) := by
  have hZ : sDuplicateLenSeries ℤ 4 2 * (1 - X ^ 2) ^ 2 * (1 - X ^ 4) =
      2 * X ^ 4 * (1 - X ^ 2) + X ^ 3 * (1 - X ^ 4) := by
    let g : ℤ⟦X⟧ := sDuplicateLenSeries ℤ 4 2 * (1 - X ^ 4)
    have hcoeff_sub : ∀ (f : ℤ⟦X⟧) (m n : ℕ), (f * (1 - X ^ m)).coeff n =
        f.coeff n - if m ≤ n then f.coeff (n - m) else 0 := fun f m n ↦ by
      rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
    have hg_val : ∀ n : ℕ, g.coeff n =
        if n < 3 then 0 else if n = 3 then 1 else 2 := fun n ↦ by
      dsimp only [g]; rw [hcoeff_sub, coeff_sDuplicateLenSeries]
      obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := sDuplicateCountLen_four_two_init
      by_cases h7 : 7 ≤ n
      · have hrec := sDuplicateCountLen_four_two_recurrence h7
        rw [ite_eq_left (by omega : 4 ≤ n), coeff_sDuplicateLenSeries,
          ite_eq_right (by omega : ¬ n < 3), ite_eq_right (by omega : ¬ n = 3)]
        omega
      · have hlt7 : n < 7 := Nat.lt_of_not_le h7
        interval_cases n
        · simp [h0]
        · simp [h1]
        · simp [h2]
        · simp [h3]
        · simp [h4, h0]
        · simp [h5, h1]
        · simp [h6, h2]
    have hg_mul : g * (1 - X ^ 2) = X ^ 3 + (X ^ 4 + X ^ 4) + X ^ 5 := by
      ext n; rw [hcoeff_sub, hg_val, hg_val]
      simp only [map_add, PowerSeries.coeff_X_pow]
      by_cases h6 : 6 ≤ n
      · rw [ite_eq_left (by omega : 2 ≤ n), ite_eq_right (by omega : ¬ n < 3),
          ite_eq_right (by omega : ¬ n = 3), ite_eq_right (by omega : ¬ n - 2 < 3),
          ite_eq_right (by omega : ¬ n - 2 = 3), ite_eq_right (by omega : ¬ n = 3),
          ite_eq_right (by omega : ¬ n = 4), ite_eq_right (by omega : ¬ n = 5)]
        ring
      · have hlt6 : n < 6 := Nat.lt_of_not_le h6
        interval_cases n <;> decide
    calc sDuplicateLenSeries ℤ 4 2 * (1 - X ^ 2) ^ 2 * (1 - X ^ 4)
        = (g * (1 - X ^ 2)) * (1 - X ^ 2) := by dsimp [g]; ring
      _ = (X ^ 3 + (X ^ 4 + X ^ 4) + X ^ 5) * (1 - X ^ 2) := by rw [hg_mul]
      _ = 2 * X ^ 4 * (1 - X ^ 2) + X ^ 3 * (1 - X ^ 4) := by ring
  have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
  simpa [map_sDuplicateLenSeries, map_ofNat] using hm

/-- **Theorem 11** (`paper.tex:1154`, rational generating function):
`\sum_{n \ge 0} D_4(n, 2) X^n = 2 X^4 / ((1 - X^2)(1 - X^4)) + X^3 / (1 - X^2)^2`. -/
theorem sDuplicateLenSeries_four_two_eq (R : Type*) [CommRing R] :
    sDuplicateLenSeries R 4 2 =
      2 * X ^ 4 * Ring.inverse ((1 - X ^ 2) * (1 - X ^ 4)) +
        X ^ 3 * Ring.inverse ((1 - X ^ 2) ^ 2) := by
  have hu2 : IsUnit (1 - (X : R⟦X⟧) ^ 2) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu4 : IsUnit (1 - (X : R⟦X⟧) ^ 4) := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu : IsUnit ((1 - (X : R⟦X⟧) ^ 2) ^ 2 * (1 - X ^ 4)) := (hu2.pow 2).mul hu4
  refine hu.mul_right_cancel ?_
  rw [← mul_assoc, sDuplicateLenSeries_four_two_mul]
  have hc1 : ((1 - (X : R⟦X⟧) ^ 2) * (1 - X ^ 4)) *
      Ring.inverse ((1 - X ^ 2) * (1 - X ^ 4)) = 1 :=
    Ring.mul_inverse_cancel _ (hu2.mul hu4)
  have hc2 : (1 - (X : R⟦X⟧) ^ 2) ^ 2 * Ring.inverse ((1 - X ^ 2) ^ 2) = 1 :=
    Ring.mul_inverse_cancel _ (hu2.pow 2)
  calc 2 * (X : R⟦X⟧) ^ 4 * (1 - X ^ 2) + X ^ 3 * (1 - X ^ 4)
      = 2 * X ^ 4 * 1 * (1 - X ^ 2) + X ^ 3 * 1 * (1 - X ^ 4) := by ring
    _ = 2 * X ^ 4 * (((1 - X ^ 2) * (1 - X ^ 4)) * Ring.inverse ((1 - X ^ 2) * (1 - X ^ 4))) *
          (1 - X ^ 2) +
        X ^ 3 * ((1 - X ^ 2) ^ 2 * Ring.inverse ((1 - X ^ 2) ^ 2)) * (1 - X ^ 4) := by
          rw [hc1, hc2]
    _ = (2 * X ^ 4 * Ring.inverse ((1 - X ^ 2) * (1 - X ^ 4)) +
          X ^ 3 * Ring.inverse ((1 - X ^ 2) ^ 2)) * ((1 - X ^ 2) ^ 2 * (1 - X ^ 4)) := by ring

end Theorem11AndCorollary1

end Papers.arxiv_2408_13589

end
