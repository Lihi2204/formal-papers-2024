module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "On new minimal excludants of overpartitions
related to some $q$-series of Ramanujan", arXiv:2409.06121v2, https://arxiv.org/abs/2409.06121.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Overpartition.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Prefix Multisets and Overline-Free Prefix Recurrences for Overpartitions

Combinatorial prefix multisets and deletion recurrences supporting the generating-function proofs
for `\overline{M}(q)`, `\overline{M}_o(q)`, `\widetilde{M}(q)`, `\widetilde{M}_o(q)`,
`\overline{M}(z, q)`, and `\overline{M}_o(z, q)` in `arXiv:2409.06121v2`:

1. Prefix multisets `prefixIco k` (`1 + 2 + \cdots + (k - 1)`, sum `k * (k - 1) / 2`) and
   `oddPrefix k` (`1 + 3 + \cdots + (2k - 1)`, sum `k ^ 2`).
2. Prefix-restricted overpartition sets `noOverlinePrefix k n` and counts
   `noOverlinePrefixCount k n`, with deletion recurrence
   `P_k(n) = P_{k+1}(n) + P_{k+1}(n - (k + 1))` and single-part removal identity.
3. Odd prefix-restricted overpartition sets `noOddOverlinePrefix k n` and counts
   `noOddOverlinePrefixCount k n`, with deletion recurrence
   `Q_k(n) = Q_{k+1}(n) + Q_{k+1}(n - (2k + 1))` and single-part removal identity.
4. Small evaluations at `n ≤ 3` (including `oddOverpartitionCount_three`).

## Main declarations

- Prefix multisets: `prefixIco`, `oddPrefix`.
- Prefix-restricted overpartitions: `noOverlinePrefix`, `noOverlinePrefixCount`,
  `noOverlinePrefixCount_eq_add`, `card_filter_noOverlinePrefix_notMem`.
- Prefix-restricted odd overpartitions: `noOddOverlinePrefix`, `noOddOverlinePrefixCount`,
  `noOddOverlinePrefixCount_eq_add`, `card_filter_noOddOverlinePrefix_notMem`.
- Small evaluations and bounds: `oddOverpartitionCount_three`,
  `noOverlinePrefixCount_le_overpartitionCount`,
  `noOddOverlinePrefixCount_le_oddOverpartitionCount`.

## Source correspondence

Combinatorial building blocks for the Sections 3.1--3.5 recurrences in `arXiv:2409.06121v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06121

open Nat.Partition

/-! ### Private Multiset Deletion Helpers -/

private theorem singleton_le_of_mem {a : ℕ} {s : Multiset ℕ} (ha : a ∈ s) :
    ({a} : Multiset ℕ) ≤ s :=
  Multiset.singleton_le.mpr ha

private theorem sub_singleton_sum {a n : ℕ} {p : Nat.Partition n} (ha : a ∈ p.parts) :
    (p.parts - ({a} : Multiset ℕ)).sum = n - a := by
  have hle := singleton_le_of_mem ha
  have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
  rw [Multiset.sum_add, Multiset.sum_singleton, p.parts_sum] at hsum
  omega

private theorem mem_sub_singleton_of_ne {a b : ℕ} {s : Multiset ℕ} (hb : b ∈ s) (hne : b ≠ a) :
    b ∈ s - ({a} : Multiset ℕ) := by
  rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_singleton]
  have h1 : 1 ≤ s.count b := Multiset.one_le_count_iff_mem.mpr hb
  simp [hne]; omega

/-! ### Prefix Multisets -/

section PrefixMultisets

/-- The multiset of integers `{1, 2, ..., k - 1}` (`Finset.Ico 1 k`). -/
@[expose] def prefixIco (k : ℕ) : Multiset ℕ := (Finset.Ico 1 k).val

theorem prefixIco_def (k : ℕ) : prefixIco k = (Finset.Ico 1 k).val := rfl

@[simp, grind =]
theorem prefixIco_zero : prefixIco 0 = 0 := by
  simp [prefixIco_def]

@[simp, grind =]
theorem prefixIco_one : prefixIco 1 = 0 := by
  simp [prefixIco_def]

@[simp, grind =]
theorem mem_prefixIco {k j : ℕ} : j ∈ prefixIco k ↔ 1 ≤ j ∧ j < k := by
  simp [prefixIco_def]

/-- Every element of `prefixIco k` is strictly positive. -/
theorem pos_of_mem_prefixIco {k j : ℕ} (hj : j ∈ prefixIco k) : 0 < j :=
  (mem_prefixIco.mp hj).1

/-- `prefixIco k` has no duplicate elements. -/
theorem nodup_prefixIco (k : ℕ) : (prefixIco k).Nodup :=
  (Finset.Ico 1 k).nodup

@[simp, grind =]
theorem count_prefixIco {k j : ℕ} :
    (prefixIco k).count j = if 1 ≤ j ∧ j < k then 1 else 0 := by
  by_cases hj : 1 ≤ j ∧ j < k
  · simp [Multiset.count_eq_one_of_mem (nodup_prefixIco k) (mem_prefixIco.mpr hj), hj]
  · simp [hj]

/-- Sum of `prefixIco k`: `∑ j ∈ Ico 1 k, j = k * (k - 1) / 2`. -/
private theorem finset_val_sum_eq (s : Finset ℕ) : s.val.sum = ∑ j ∈ s, j := by
  rw [Finset.sum_eq_multiset_sum]; simp

@[simp, grind =]
theorem sum_prefixIco (k : ℕ) : (prefixIco k).sum = k * (k - 1) / 2 := by
  rw [prefixIco_def, finset_val_sum_eq]
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), ih]
      simp only [Nat.add_sub_cancel]
      have h1 : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (by rw [mul_comm]; exact Nat.even_mul_succ_self k))
      have h2 : 2 * ((k + 2) * (k + 1) / 2) = (k + 2) * (k + 1) :=
        Nat.mul_div_cancel'
          (even_iff_two_dvd.mp (by rw [mul_comm]; exact Nat.even_mul_succ_self (k + 1)))
      exact Nat.eq_of_mul_eq_mul_left two_pos (by rw [mul_add, h1, h2]; ring)

/-- The multiset of the first `k` odd positive integers `{1, 3, ..., 2k - 1}`. -/
@[expose] def oddPrefix (k : ℕ) : Multiset ℕ :=
  ((Finset.range k).image (fun i ↦ 2 * i + 1)).val

theorem oddPrefix_def (k : ℕ) :
    oddPrefix k = ((Finset.range k).image (fun i ↦ 2 * i + 1)).val := rfl

@[simp, grind =]
theorem oddPrefix_zero : oddPrefix 0 = 0 := by
  simp [oddPrefix_def]

@[simp, grind =]
theorem mem_oddPrefix {k j : ℕ} : j ∈ oddPrefix k ↔ Odd j ∧ j < 2 * k := by
  rw [oddPrefix_def]
  simp only [Finset.mem_val, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, by omega⟩
  · rintro ⟨⟨i, rfl⟩, hi⟩
    exact ⟨i, by omega, rfl⟩

/-- Every element of `oddPrefix k` is strictly positive. -/
theorem pos_of_mem_oddPrefix {k j : ℕ} (hj : j ∈ oddPrefix k) : 0 < j := by
  obtain ⟨i, rfl⟩ := (mem_oddPrefix.mp hj).1; omega

/-- Every element of `oddPrefix k` is odd. -/
theorem odd_of_mem_oddPrefix {k j : ℕ} (hj : j ∈ oddPrefix k) : Odd j :=
  (mem_oddPrefix.mp hj).1

/-- `oddPrefix k` has no duplicate elements. -/
theorem nodup_oddPrefix (k : ℕ) : (oddPrefix k).Nodup :=
  ((Finset.range k).image (fun i ↦ 2 * i + 1)).nodup

@[simp, grind =]
theorem count_oddPrefix {k j : ℕ} :
    (oddPrefix k).count j = if Odd j ∧ j < 2 * k then 1 else 0 := by
  by_cases hj : Odd j ∧ j < 2 * k
  · simp [Multiset.count_eq_one_of_mem (nodup_oddPrefix k) (mem_oddPrefix.mpr hj), hj]
  · simp [hj]

/-- Sum of `oddPrefix k`: `∑ i ∈ range k, (2 * i + 1) = k ^ 2`. -/
@[simp, grind =]
theorem sum_oddPrefix (k : ℕ) : (oddPrefix k).sum = k ^ 2 := by
  rw [oddPrefix_def, finset_val_sum_eq, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

end PrefixMultisets

/-! ### Overline-Free Prefix Overpartitions (`P_k(n)`) -/

section OverlinePrefix

/-- Overpartitions of `n` in which no positive integer `≤ k` is overlined (`∀ j ∈ x.2, k < j`). -/
@[expose] def noOverlinePrefix (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter (fun x ↦ ∀ j ∈ x.2, k < j)

theorem noOverlinePrefix_def (k n : ℕ) :
    noOverlinePrefix k n = (overpartitions n).filter (fun x ↦ ∀ j ∈ x.2, k < j) := rfl

@[simp, grind =]
theorem mem_noOverlinePrefix {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ noOverlinePrefix k n ↔ IsOverpartition x.1 x.2 ∧ ∀ j ∈ x.2, k < j := by
  simp [noOverlinePrefix_def]

@[simp, grind =]
theorem noOverlinePrefix_zero (n : ℕ) : noOverlinePrefix 0 n = overpartitions n := by
  ext x
  simp only [mem_noOverlinePrefix, mem_overpartitions, and_iff_left_iff_imp]
  intro hx j hj
  exact x.1.parts_pos (Multiset.mem_toFinset.mp (hx hj))

/-- The counting function `P_k(n) = #(noOverlinePrefix k n)`. -/
@[expose] def noOverlinePrefixCount (k n : ℕ) : ℕ := (noOverlinePrefix k n).card

theorem noOverlinePrefixCount_def (k n : ℕ) :
    noOverlinePrefixCount k n = (noOverlinePrefix k n).card := rfl

@[simp, grind =]
theorem noOverlinePrefixCount_zero (n : ℕ) : noOverlinePrefixCount 0 n = overpartitionCount n := by
  rw [noOverlinePrefixCount_def, noOverlinePrefix_zero, overpartitionCount_def]

@[simp, grind =]
theorem noOverlinePrefixCount_zero_right (k : ℕ) : noOverlinePrefixCount k 0 = 1 := by
  rw [noOverlinePrefixCount_def]
  have hmap : noOverlinePrefix k 0 = {(default, ∅)} := by
    ext ⟨p, S⟩
    have hp0 : (default : Nat.Partition 0).parts = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
        have h1 := (default : Nat.Partition 0).parts_pos ha
        have h2 := le_of_mem_parts ha
        omega
    rw [Finset.mem_singleton, Prod.mk.injEq, mem_noOverlinePrefix, isOverpartition_iff,
      Subsingleton.elim p default, hp0, Multiset.toFinset_zero, Finset.subset_empty]
    simp only [true_and]
    exact ⟨fun ⟨hS, _⟩ ↦ hS, fun hS ↦ ⟨hS, fun j hj ↦ by simp [hS] at hj⟩⟩
  rw [hmap, Finset.card_singleton]

/-- Upper bound `noOverlinePrefixCount k n ≤ overpartitionCount n`. -/
theorem noOverlinePrefixCount_le_overpartitionCount (k n : ℕ) :
    noOverlinePrefixCount k n ≤ overpartitionCount n := by
  rw [noOverlinePrefixCount_def, overpartitionCount_def, noOverlinePrefix_def]
  exact Finset.card_filter_le _ _

/-- Deletion recurrence for overline-free prefix overpartitions:
`P_k(n) = P_{k+1}(n) + P_{k+1}(n - (k + 1))` (with `0` for `n < k + 1`). -/
theorem noOverlinePrefixCount_eq_add (k n : ℕ) :
    noOverlinePrefixCount k n =
      noOverlinePrefixCount (k + 1) n +
        if k + 1 ≤ n then noOverlinePrefixCount (k + 1) (n - (k + 1)) else 0 := by
  simp only [noOverlinePrefixCount_def]
  rw [← Finset.card_filter_add_card_filter_not
    (s := noOverlinePrefix k n) (p := fun x ↦ k + 1 ∉ x.2)]
  congr 1
  · congr 1
    ext x
    simp only [Finset.mem_filter, mem_noOverlinePrefix]
    refine ⟨fun ⟨⟨hx, hlt⟩, hnot⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨hx, fun j hj ↦ ?_⟩, ?_⟩⟩
    · have hj' := hlt j hj
      have hne : j ≠ k + 1 := fun he ↦ hnot (he ▸ hj)
      omega
    · have hj' := hlt j hj; omega
    · intro hmem; have := hlt (k + 1) hmem; omega
  · by_cases hk : k + 1 ≤ n
    · rw [ite_eq_left hk]
      refine Finset.card_bij
        (fun x hx ↦
          let hx' := (Finset.mem_filter.mp hx).1
          let hk_mem := not_not.mp (Finset.mem_filter.mp hx).2
          have hIs := (mem_noOverlinePrefix.mp hx').1
          have hk_parts : k + 1 ∈ x.1.parts := Multiset.mem_toFinset.mp (hIs hk_mem)
          (⟨x.1.parts - {k + 1},
            fun ha ↦ x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha),
            sub_singleton_sum hk_parts⟩,
           x.2.erase (k + 1))) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not] at hx
        rcases hx with ⟨⟨hIs, hlt⟩, hk_mem⟩
        refine mem_noOverlinePrefix.mpr ⟨fun a ha ↦ ?_, fun j hj ↦ ?_⟩
        · rw [Finset.mem_erase] at ha
          exact Multiset.mem_toFinset.mpr
            (mem_sub_singleton_of_ne (Multiset.mem_toFinset.mp (hIs ha.2)) ha.1)
        · rw [Finset.mem_erase] at hj
          have hj' := hlt j hj.2
          omega
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not] at hx hy
        have hpx : k + 1 ∈ x.1.parts := Multiset.mem_toFinset.mp (hx.1.1 hx.2)
        have hpy : k + 1 ∈ y.1.parts := Multiset.mem_toFinset.mp (hy.1.1 hy.2)
        have h1 : x.1.parts - ({k + 1} : Multiset ℕ) = y.1.parts - ({k + 1} : Multiset ℕ) :=
          congrArg (fun z ↦ z.1.parts) hxy
        have h2 : x.2.erase (k + 1) = y.2.erase (k + 1) := (Prod.mk.inj hxy).2
        refine Prod.ext (Nat.Partition.ext ?_) ?_
        · calc x.1.parts = (x.1.parts - ({k + 1} : Multiset ℕ)) + ({k + 1} : Multiset ℕ) :=
              (Multiset.sub_add_cancel (singleton_le_of_mem hpx)).symm
            _ = (y.1.parts - ({k + 1} : Multiset ℕ)) + ({k + 1} : Multiset ℕ) := by rw [h1]
            _ = y.1.parts := Multiset.sub_add_cancel (singleton_le_of_mem hpy)
        · calc x.2 = insert (k + 1) (x.2.erase (k + 1)) := (Finset.insert_erase hx.2).symm
            _ = insert (k + 1) (y.2.erase (k + 1)) := by rw [h2]
            _ = y.2 := Finset.insert_erase hy.2
      · intro y hy
        obtain ⟨hIs, hlt⟩ := mem_noOverlinePrefix.mp hy
        let p : Nat.Partition n :=
          ⟨y.1.parts + ({k + 1} : Multiset ℕ),
            fun ha ↦ by
              rcases Multiset.mem_add.mp ha with ha | ha
              · exact y.1.parts_pos ha
              · rw [Multiset.mem_singleton] at ha; omega,
            by rw [Multiset.sum_add, Multiset.sum_singleton, y.1.parts_sum]; omega⟩
        refine ⟨(p, insert (k + 1) y.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not, Finset.mem_insert,
            true_or, and_true]
          refine ⟨fun a ha ↦ ?_, fun j hj ↦ ?_⟩
          · rw [Finset.mem_insert] at ha
            rcases ha with rfl | ha
            · exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr (by simp)))
            · exact Multiset.mem_toFinset.mpr
                (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hIs ha))))
          · rcases hj with rfl | hj
            · omega
            · have := hlt j hj; omega
        · have hk_not : k + 1 ∉ y.2 := fun hmem ↦ by have := hlt (k + 1) hmem; omega
          refine Prod.ext (Nat.Partition.ext ?_) ?_
          · exact Multiset.add_sub_cancel_right
          · exact Finset.erase_insert hk_not
    · rw [ite_eq_right hk, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not] at hx
      have hle := le_of_mem_parts (Multiset.mem_toFinset.mp (hx.1.1 hx.2))
      omega

/-- Single-part deletion identity on `noOverlinePrefix k n` (`1 ≤ k`): removing one copy of `k`
from `p.parts` identifies `{x ∈ noOverlinePrefix k n | k ∈ x.1.parts}` with
`noOverlinePrefix k (n - k)`. -/
theorem card_filter_noOverlinePrefix_notMem {k n : ℕ} (hk1 : 1 ≤ k) :
    ((noOverlinePrefix k n).filter (fun x ↦ k ∉ x.1.parts)).card +
        (if k ≤ n then noOverlinePrefixCount k (n - k) else 0) =
      noOverlinePrefixCount k n := by
  simp only [noOverlinePrefixCount_def]
  rw [← Finset.card_filter_add_card_filter_not
    (s := noOverlinePrefix k n) (p := fun x ↦ k ∉ x.1.parts)]
  congr 1
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn]
    symm
    refine Finset.card_bij
      (fun x hx ↦
        let hk_mem : k ∈ x.1.parts := not_not.mp (Finset.mem_filter.mp hx).2
        (⟨x.1.parts - {k},
          fun ha ↦ x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha),
          sub_singleton_sum hk_mem⟩,
         x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not] at hx
      rcases hx with ⟨⟨hIs, hlt⟩, hk_mem⟩
      refine mem_noOverlinePrefix.mpr ⟨fun a ha ↦ ?_, hlt⟩
      have hne : a ≠ k := fun he ↦ by have := hlt a ha; omega
      exact Multiset.mem_toFinset.mpr
        (mem_sub_singleton_of_ne (Multiset.mem_toFinset.mp (hIs ha)) hne)
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not] at hx hy
      have h1 : x.1.parts - ({k} : Multiset ℕ) = y.1.parts - ({k} : Multiset ℕ) :=
        congrArg (fun z ↦ z.1.parts) hxy
      have h2 : x.2 = y.2 := (Prod.mk.inj hxy).2
      refine Prod.ext (Nat.Partition.ext ?_) h2
      calc x.1.parts = (x.1.parts - ({k} : Multiset ℕ)) + ({k} : Multiset ℕ) :=
            (Multiset.sub_add_cancel (singleton_le_of_mem hx.2)).symm
        _ = (y.1.parts - ({k} : Multiset ℕ)) + ({k} : Multiset ℕ) := by rw [h1]
        _ = y.1.parts := Multiset.sub_add_cancel (singleton_le_of_mem hy.2)
    · intro y hy
      obtain ⟨hIs, hlt⟩ := mem_noOverlinePrefix.mp hy
      let p : Nat.Partition n :=
        ⟨y.1.parts + ({k} : Multiset ℕ),
          fun ha ↦ by
            rcases Multiset.mem_add.mp ha with ha | ha
            · exact y.1.parts_pos ha
            · rw [Multiset.mem_singleton] at ha; omega,
          by rw [Multiset.sum_add, Multiset.sum_singleton, y.1.parts_sum]; omega⟩
      refine ⟨(p, y.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not]
        refine ⟨⟨fun a ha ↦ Multiset.mem_toFinset.mpr
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hIs ha)))), hlt⟩, ?_⟩
        exact Multiset.mem_add.mpr (Or.inr (by simp))
      · refine Prod.ext (Nat.Partition.ext ?_) rfl
        exact Multiset.add_sub_cancel_right
  · rw [ite_eq_right hkn, eq_comm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter, mem_noOverlinePrefix, not_not] at hx
    exact hkn (le_of_mem_parts hx.2)

end OverlinePrefix

/-! ### Odd Overline-Free Prefix Overpartitions (`Q_k(n)`) -/

section OddOverlinePrefix

/-- Odd overpartitions of `n` in which no integer `≤ 2 * k` is overlined (`∀ j ∈ x.2, 2 * k < j`).
-/
@[expose] def noOddOverlinePrefix (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (oddOverpartitions n).filter (fun x ↦ ∀ j ∈ x.2, 2 * k < j)

theorem noOddOverlinePrefix_def (k n : ℕ) :
    noOddOverlinePrefix k n = (oddOverpartitions n).filter (fun x ↦ ∀ j ∈ x.2, 2 * k < j) := rfl

@[simp, grind =]
theorem mem_noOddOverlinePrefix {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ noOddOverlinePrefix k n ↔ IsOddOverpartition x.1 x.2 ∧ ∀ j ∈ x.2, 2 * k < j := by
  simp [noOddOverlinePrefix_def]

@[simp, grind =]
theorem noOddOverlinePrefix_zero (n : ℕ) : noOddOverlinePrefix 0 n = oddOverpartitions n := by
  ext x
  simp only [mem_noOddOverlinePrefix, mem_oddOverpartitions, and_iff_left_iff_imp]
  intro hx j hj
  exact x.1.parts_pos (Multiset.mem_toFinset.mp ((isOddOverpartition_iff.mp hx).2 hj))

/-- The counting function `Q_k(n) = #(noOddOverlinePrefix k n)`. -/
@[expose] def noOddOverlinePrefixCount (k n : ℕ) : ℕ := (noOddOverlinePrefix k n).card

theorem noOddOverlinePrefixCount_def (k n : ℕ) :
    noOddOverlinePrefixCount k n = (noOddOverlinePrefix k n).card := rfl

@[simp, grind =]
theorem noOddOverlinePrefixCount_zero (n : ℕ) :
    noOddOverlinePrefixCount 0 n = oddOverpartitionCount n := by
  rw [noOddOverlinePrefixCount_def, noOddOverlinePrefix_zero, oddOverpartitionCount_def]

@[simp, grind =]
theorem noOddOverlinePrefixCount_zero_right (k : ℕ) : noOddOverlinePrefixCount k 0 = 1 := by
  rw [noOddOverlinePrefixCount_def]
  have hmap : noOddOverlinePrefix k 0 = {(default, ∅)} := by
    ext ⟨p, S⟩
    have hp0 : (default : Nat.Partition 0).parts = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun a ha ↦ by
        have h1 := (default : Nat.Partition 0).parts_pos ha
        have h2 := le_of_mem_parts ha
        omega
    have hmem : (default : Nat.Partition 0) ∈ odds 0 := by simp [odds, restricted]
    rw [Finset.mem_singleton, Prod.mk.injEq, mem_noOddOverlinePrefix,
      isOddOverpartition_iff, Subsingleton.elim p default, hp0, Multiset.toFinset_zero,
      Finset.subset_empty]
    simp only [hmem, true_and]
    exact ⟨fun ⟨hS, _⟩ ↦ hS, fun hS ↦ ⟨hS, fun j hj ↦ by simp [hS] at hj⟩⟩
  rw [hmap, Finset.card_singleton]

/-- Upper bound `noOddOverlinePrefixCount k n ≤ oddOverpartitionCount n`. -/
theorem noOddOverlinePrefixCount_le_oddOverpartitionCount (k n : ℕ) :
    noOddOverlinePrefixCount k n ≤ oddOverpartitionCount n := by
  rw [noOddOverlinePrefixCount_def, oddOverpartitionCount_def, noOddOverlinePrefix_def]
  exact Finset.card_filter_le _ _

/-- Deletion recurrence for odd overline-free prefix overpartitions:
`Q_k(n) = Q_{k+1}(n) + Q_{k+1}(n - (2k + 1))` (with `0` for `n < 2k + 1`). -/
theorem noOddOverlinePrefixCount_eq_add (k n : ℕ) :
    noOddOverlinePrefixCount k n =
      noOddOverlinePrefixCount (k + 1) n +
        if 2 * k + 1 ≤ n then noOddOverlinePrefixCount (k + 1) (n - (2 * k + 1)) else 0 := by
  simp only [noOddOverlinePrefixCount_def]
  rw [← Finset.card_filter_add_card_filter_not
    (s := noOddOverlinePrefix k n) (p := fun x ↦ 2 * k + 1 ∉ x.2)]
  congr 1
  · congr 1
    ext x
    simp only [Finset.mem_filter, mem_noOddOverlinePrefix, isOddOverpartition_iff]
    refine ⟨fun ⟨⟨⟨ho, hS⟩, hlt⟩, hnot⟩ ↦ ⟨⟨ho, hS⟩, fun j hj ↦ ?_⟩,
      fun ⟨⟨ho, hS⟩, hlt⟩ ↦ ⟨⟨⟨ho, hS⟩, fun j hj ↦ ?_⟩, ?_⟩⟩
    · have hj_lt := hlt j hj
      have hne : j ≠ 2 * k + 1 := fun he ↦ hnot (he ▸ hj)
      have hj_odd : ¬ Even j := by
        simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at ho
        exact ho j (Multiset.mem_toFinset.mp (hS hj))
      have hne2 : j ≠ 2 * k + 2 := fun he ↦ hj_odd ⟨k + 1, by omega⟩
      omega
    · have := hlt j hj; omega
    · intro hmem; have := hlt (2 * k + 1) hmem; omega
  · by_cases hk : 2 * k + 1 ≤ n
    · rw [ite_eq_left hk]
      refine Finset.card_bij
        (fun x hx ↦
          let hx' := (Finset.mem_filter.mp hx).1
          let hk_mem := not_not.mp (Finset.mem_filter.mp hx).2
          have hIs := (isOddOverpartition_iff.mp (mem_noOddOverlinePrefix.mp hx').1).2
          have hk_parts : 2 * k + 1 ∈ x.1.parts := Multiset.mem_toFinset.mp (hIs hk_mem)
          (⟨x.1.parts - {2 * k + 1},
            fun ha ↦ x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha),
            sub_singleton_sum hk_parts⟩,
           x.2.erase (2 * k + 1))) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not,
          isOddOverpartition_iff] at hx
        rcases hx with ⟨⟨⟨ho, hS⟩, hlt⟩, hk_mem⟩
        refine mem_noOddOverlinePrefix.mpr ⟨isOddOverpartition_iff.mpr ⟨?_, fun a ha ↦ ?_⟩,
          fun j hj ↦ ?_⟩
        · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
          exact fun a ha ↦ ho a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
        · rw [Finset.mem_erase] at ha
          exact Multiset.mem_toFinset.mpr
            (mem_sub_singleton_of_ne (Multiset.mem_toFinset.mp (hS ha.2)) ha.1)
        · rw [Finset.mem_erase] at hj
          have hj_lt := hlt j hj.2
          have hj_odd : ¬ Even j := by
            simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at ho
            exact ho j (Multiset.mem_toFinset.mp (hS hj.2))
          have hne2 : j ≠ 2 * k + 2 := fun he ↦ hj_odd ⟨k + 1, by omega⟩
          omega
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not,
          isOddOverpartition_iff] at hx hy
        have hpx : 2 * k + 1 ∈ x.1.parts := Multiset.mem_toFinset.mp (hx.1.1.2 hx.2)
        have hpy : 2 * k + 1 ∈ y.1.parts := Multiset.mem_toFinset.mp (hy.1.1.2 hy.2)
        have h1 : x.1.parts - ({2 * k + 1} : Multiset ℕ) =
            y.1.parts - ({2 * k + 1} : Multiset ℕ) := congrArg (fun z ↦ z.1.parts) hxy
        have h2 : x.2.erase (2 * k + 1) = y.2.erase (2 * k + 1) := (Prod.mk.inj hxy).2
        refine Prod.ext (Nat.Partition.ext ?_) ?_
        · calc x.1.parts = (x.1.parts - ({2 * k + 1} : Multiset ℕ)) + ({2 * k + 1} : Multiset ℕ) :=
              (Multiset.sub_add_cancel (singleton_le_of_mem hpx)).symm
            _ = (y.1.parts - ({2 * k + 1} : Multiset ℕ)) + ({2 * k + 1} : Multiset ℕ) := by rw [h1]
            _ = y.1.parts := Multiset.sub_add_cancel (singleton_le_of_mem hpy)
        · calc x.2 = insert (2 * k + 1) (x.2.erase (2 * k + 1)) := (Finset.insert_erase hx.2).symm
            _ = insert (2 * k + 1) (y.2.erase (2 * k + 1)) := by rw [h2]
            _ = y.2 := Finset.insert_erase hy.2
      · intro y hy
        obtain ⟨hOdd, hlt⟩ := mem_noOddOverlinePrefix.mp hy
        obtain ⟨ho, hS⟩ := isOddOverpartition_iff.mp hOdd
        let p : Nat.Partition n :=
          ⟨y.1.parts + ({2 * k + 1} : Multiset ℕ),
            fun ha ↦ by
              rcases Multiset.mem_add.mp ha with ha | ha
              · exact y.1.parts_pos ha
              · rw [Multiset.mem_singleton] at ha; omega,
            by rw [Multiset.sum_add, Multiset.sum_singleton, y.1.parts_sum]; omega⟩
        refine ⟨(p, insert (2 * k + 1) y.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not, Finset.mem_insert,
            true_or, and_true, isOddOverpartition_iff]
          refine ⟨⟨?_, fun a ha ↦ ?_⟩, fun j hj ↦ ?_⟩
          · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
            intro a ha
            rcases Multiset.mem_add.mp ha with ha | ha
            · exact ho a ha
            · rw [Multiset.mem_singleton] at ha; subst ha; simp
          · rw [Finset.mem_insert] at ha
            rcases ha with rfl | ha
            · exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr (by simp)))
            · exact Multiset.mem_toFinset.mpr
                (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hS ha))))
          · rcases hj with rfl | hj
            · omega
            · have := hlt j hj; omega
        · have hk_not : 2 * k + 1 ∉ y.2 := fun hmem ↦ by have := hlt (2 * k + 1) hmem; omega
          refine Prod.ext (Nat.Partition.ext ?_) ?_
          · exact Multiset.add_sub_cancel_right
          · exact Finset.erase_insert hk_not
    · rw [ite_eq_right hk, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not, isOddOverpartition_iff] at hx
      have hle := le_of_mem_parts (Multiset.mem_toFinset.mp (hx.1.1.2 hx.2))
      omega

/-- Single-part deletion identity on `noOddOverlinePrefix (k + 1) n`: removing one copy of
`2 * k + 1` from `p.parts` identifies `{x ∈ noOddOverlinePrefix (k + 1) n | 2 * k + 1 ∈ x.1.parts}`
with `noOddOverlinePrefix (k + 1) (n - (2 * k + 1))`. -/
theorem card_filter_noOddOverlinePrefix_notMem (k n : ℕ) :
    ((noOddOverlinePrefix (k + 1) n).filter (fun x ↦ 2 * k + 1 ∉ x.1.parts)).card +
        (if 2 * k + 1 ≤ n then noOddOverlinePrefixCount (k + 1) (n - (2 * k + 1)) else 0) =
      noOddOverlinePrefixCount (k + 1) n := by
  simp only [noOddOverlinePrefixCount_def]
  rw [← Finset.card_filter_add_card_filter_not
    (s := noOddOverlinePrefix (k + 1) n) (p := fun x ↦ 2 * k + 1 ∉ x.1.parts)]
  congr 1
  by_cases hkn : 2 * k + 1 ≤ n
  · rw [ite_eq_left hkn]
    symm
    refine Finset.card_bij
      (fun x hx ↦
        let hk_mem : 2 * k + 1 ∈ x.1.parts := not_not.mp (Finset.mem_filter.mp hx).2
        (⟨x.1.parts - {2 * k + 1},
          fun ha ↦ x.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha),
          sub_singleton_sum hk_mem⟩,
         x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not,
        isOddOverpartition_iff] at hx
      rcases hx with ⟨⟨⟨ho, hS⟩, hlt⟩, hk_mem⟩
      refine mem_noOddOverlinePrefix.mpr ⟨isOddOverpartition_iff.mpr ⟨?_, fun a ha ↦ ?_⟩, hlt⟩
      · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
        exact fun a ha ↦ ho a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)
      · have hne : a ≠ 2 * k + 1 := fun he ↦ by have := hlt a ha; omega
        exact Multiset.mem_toFinset.mpr
          (mem_sub_singleton_of_ne (Multiset.mem_toFinset.mp (hS ha)) hne)
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not] at hx hy
      have h1 : x.1.parts - ({2 * k + 1} : Multiset ℕ) =
          y.1.parts - ({2 * k + 1} : Multiset ℕ) := congrArg (fun z ↦ z.1.parts) hxy
      have h2 : x.2 = y.2 := (Prod.mk.inj hxy).2
      refine Prod.ext (Nat.Partition.ext ?_) h2
      calc x.1.parts = (x.1.parts - ({2 * k + 1} : Multiset ℕ)) + ({2 * k + 1} : Multiset ℕ) :=
            (Multiset.sub_add_cancel (singleton_le_of_mem hx.2)).symm
        _ = (y.1.parts - ({2 * k + 1} : Multiset ℕ)) + ({2 * k + 1} : Multiset ℕ) := by rw [h1]
        _ = y.1.parts := Multiset.sub_add_cancel (singleton_le_of_mem hy.2)
    · intro y hy
      obtain ⟨hOdd, hlt⟩ := mem_noOddOverlinePrefix.mp hy
      obtain ⟨ho, hS⟩ := isOddOverpartition_iff.mp hOdd
      let p : Nat.Partition n :=
        ⟨y.1.parts + ({2 * k + 1} : Multiset ℕ),
          fun ha ↦ by
            rcases Multiset.mem_add.mp ha with ha | ha
            · exact y.1.parts_pos ha
            · rw [Multiset.mem_singleton] at ha; omega,
          by rw [Multiset.sum_add, Multiset.sum_singleton, y.1.parts_sum]; omega⟩
      refine ⟨(p, y.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not, isOddOverpartition_iff]
        refine ⟨⟨⟨?_, fun a ha ↦ Multiset.mem_toFinset.mpr
            (Multiset.mem_add.mpr (Or.inl (Multiset.mem_toFinset.mp (hS ha))))⟩, hlt⟩, ?_⟩
        · simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
          intro a ha
          rcases Multiset.mem_add.mp ha with ha | ha
          · exact ho a ha
          · rw [Multiset.mem_singleton] at ha; subst ha; simp
        · exact Multiset.mem_add.mpr (Or.inr (by simp))
      · refine Prod.ext (Nat.Partition.ext ?_) rfl
        exact Multiset.add_sub_cancel_right
  · rw [ite_eq_right hkn, eq_comm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter, mem_noOddOverlinePrefix, not_not] at hx
    exact hkn (le_of_mem_parts hx.2)

end OddOverlinePrefix

/-! ### Small Exact Evaluations (`n ≤ 3`) -/

section SmallEvaluations

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sum_two_pow_eq_sum_image_sort {n : ℕ} (s : Finset (Nat.Partition n)) :
    ∑ p ∈ s, 2 ^ p.parts.toFinset.card =
      ∑ w ∈ s.image (fun p ↦ p.parts.sort (· ≥ ·)), 2 ^ w.toFinset.card := by
  rw [Finset.sum_image fun a _ b _ h ↦ sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a; simp [Multiset.mem_sort]
  rw [hfin]

/-- Exact evaluation `\overline{p}_o(3) = 4`. -/
theorem oddOverpartitionCount_three : oddOverpartitionCount 3 = 4 := by
  rw [oddOverpartitionCount_eq_sum_two_pow, sum_two_pow_eq_sum_image_sort]
  have himg : (odds 3).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[3], [1, 1, 1]} := by
    ext w
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
      have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
      have hodd : ∀ x ∈ p.parts.sort (· ≥ ·), ¬ Even x := fun x hx ↦ hp x (by simpa using hx)
      have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := sum_sort_parts p
      generalize p.parts.sort (· ≥ ·) = l at hs hpos hodd hsum ⊢
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
      · simp at hsum
      · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; simp
      · simp only [List.sum_cons, List.sum_nil, add_zero, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq, Nat.not_even_iff_odd] at hsum hodd
        obtain ⟨m, rfl⟩ := hodd.1
        obtain ⟨n, rfl⟩ := hodd.2
        omega
      · right
        simp only [List.sum_cons, List.sum_nil, add_zero, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq_or_imp, forall_eq] at hpos hsum
        simp only [List.cons.injEq, and_true]
        omega
      · simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp] at hpos hsum
        omega
    · rintro (rfl | rfl)
      · exact ⟨⟨↑[3], by simp, rfl⟩, by simp [odds, restricted, Nat.odd_iff],
          sort_coe_of_pairwise (by decide)⟩
      · exact ⟨⟨↑[1, 1, 1], by simp, rfl⟩, by simp [odds, restricted, Nat.odd_iff],
          sort_coe_of_pairwise (by decide)⟩
  rw [himg]; decide

end SmallEvaluations

end Papers.arxiv_2409_06121
