module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews and Mohamed El Bachraoui,
   "Identities involving partitions with distinct even parts and $4$-regular partitions",
   arXiv:2410.02738 (v1), https://arxiv.org/abs/2410.02738v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Restricted Partitions with Distinct Even Parts

Combinatorial definitions, disjoint decompositions, largest-part fiber decompositions, and
concrete enumerative benchmarks for the three restricted partition families with distinct even
parts introduced by Andrews and El Bachraoui (`arXiv:2410.02738v1`, Section 2):

- `\mathrm{DE1}(n)` (`Nat.Partition.de1Count`): partitions of `n` in which no even part is
  repeated and the largest part is odd.
- `\mathrm{DE2}(n)` (`Nat.Partition.de2Count`): partitions of `n` in which no even part is
  repeated and the largest part is odd and appears at least twice.
- `\mathrm{DE3}(n)` (`Nat.Partition.de3Count`): partitions of `n` in which no even part is
  repeated and the largest part is odd and appears with multiplicity one.

Because the empty partition of `0` has no largest part, all three predicates are false on
`Nat.Partition 0`, yielding `\mathrm{DE1}(0) = \mathrm{DE2}(0) = \mathrm{DE3}(0) = 0`. Splitting
according to whether the unique largest part has multiplicity at least `2` or multiplicity `1`
partitions `de1Parts n` into `de2Parts n` and `de3Parts n`, while grouping by the largest odd part
`2 * k + 1` decomposes `de1Count n` and `de2Count n` into fibers isomorphic to upper-bounded
`evenDistinctParts` sets of `n - (2 * k + 1)` and `n - (4 * k + 2)`.

## Main declarations

- `Nat.Partition.IsDE1`, `Nat.Partition.de1Parts`, `Nat.Partition.de1Count`
- `Nat.Partition.IsDE2`, `Nat.Partition.de2Parts`, `Nat.Partition.de2Count`
- `Nat.Partition.IsDE3`, `Nat.Partition.de3Parts`, `Nat.Partition.de3Count`
- `Nat.Partition.disjoint_de2Parts_de3Parts`, `Nat.Partition.de1Parts_eq_union`,
  `Nat.Partition.de1Count_eq_add`
- `Nat.Partition.de1MaxFiber`, `Nat.Partition.de2MaxFiber`,
  `Nat.Partition.card_de1MaxFiber`, `Nat.Partition.card_de2MaxFiber`,
  `Nat.Partition.de1Count_eq_sum_de1MaxFiber`, `Nat.Partition.de2Count_eq_sum_de2MaxFiber`
- `Nat.Partition.de1Count_seven`, `Nat.Partition.de1Count_eight`,
  `Nat.Partition.card_fourRegular_eight`, `Nat.Partition.de2Count_seven`,
  `Nat.Partition.de2Count_ten`, `Nat.Partition.card_fourRegularGtOne_ten`,
  `Nat.Partition.de3Count_seven`, `Nat.Partition.de3Count_ten`

## Source correspondence

Source file: `main.tex` (`arXiv:2410.02738v1`,
`\label{sec results}`):

- `\label{DE1}`: `IsDE1`, `de1Parts`, `de1Count`, `de1MaxFiber`, `card_de1MaxFiber`,
  `de1Count_eq_sum_de1MaxFiber`.
- Concrete examples after `\label{cor main-1}`: `de1Count_seven`, `de1Count_eight`,
  `card_fourRegular_eight`.
- `\label{DE2}`: `IsDE2`, `de2Parts`, `de2Count`, `de2MaxFiber`, `card_de2MaxFiber`,
  `de2Count_eq_sum_de2MaxFiber`.
- Concrete examples after `\label{cor main-2}`: `de2Count_seven`, `de2Count_ten`,
  `card_fourRegularGtOne_ten`.
- `\label{DE3}`: `IsDE3`, `de3Parts`, `de3Count`, `disjoint_de2Parts_de3Parts`,
  `de1Parts_eq_union`, `de1Count_eq_add`.
- Concrete examples after `\label{cor main-3}`: `de3Count_seven`, `de3Count_ten`.
-/

public section

namespace Papers.arxiv_2410_02738

open _root_.Nat (Partition)
open _root_.Nat.Partition

namespace Nat.Partition

/-! ### Private Sorted-Part Enumeration Helper for Small Concrete Counts -/

/-- Nonincreasing lists of positive integers bounded above by `b` and summing to `n`, computed
by structural recursion on `fuel` (exact whenever `n + b ≤ fuel`). -/
private def partLists : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, b + 1 =>
    partLists fuel (n + 1) b ++
      if b ≤ n then (partLists fuel (n - b) (b + 1)).map ((b + 1) :: ·) else []

private lemma mem_partLists {fuel n b : ℕ} (hfuel : n + b ≤ fuel) {l : List ℕ} :
    l ∈ partLists fuel n b ↔
      l.Pairwise (· ≥ ·) ∧ (∀ a ∈ l, 0 < a ∧ a ≤ b) ∧ l.sum = n := by
  induction fuel generalizing n b l with
  | zero =>
    rcases n with _ | n
    · simp only [partLists, List.mem_singleton]
      refine ⟨fun h ↦ h ▸ by simp, fun ⟨_, hbnd, hsum⟩ ↦ ?_⟩
      rcases l with _ | ⟨a, xs⟩
      · rfl
      · have hpos := (hbnd a List.mem_cons_self).1
        simp only [List.sum_cons] at hsum
        omega
    · omega
  | succ fuel ih =>
    rcases n with _ | n
    · simp only [partLists, List.mem_singleton]
      refine ⟨fun h ↦ h ▸ by simp, fun ⟨_, hbnd, hsum⟩ ↦ ?_⟩
      rcases l with _ | ⟨a, xs⟩
      · rfl
      · have hpos := (hbnd a List.mem_cons_self).1
        simp only [List.sum_cons] at hsum
        omega
    · rcases b with _ | b
      · simp only [partLists, List.not_mem_nil, false_iff, not_and]
        intro _ hbnd hsum
        rcases l with _ | ⟨a, xs⟩
        · simp at hsum
        · have := hbnd a List.mem_cons_self
          omega
      · have hf1 : (n + 1) + b ≤ fuel := by omega
        have hf2 : (n - b) + (b + 1) ≤ fuel := by omega
        simp only [partLists, List.mem_append]
        constructor
        · rintro (h1 | h2)
          · obtain ⟨hpw, hbnd, hsum⟩ := (ih hf1).mp h1
            exact ⟨hpw, fun a ha ↦ ⟨(hbnd a ha).1, (hbnd a ha).2.trans (Nat.le_succ b)⟩, hsum⟩
          · split_ifs at h2 with hbn
            · obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp h2
              obtain ⟨hpw, hbnd, hsum⟩ := (ih hf2).mp hxs
              refine ⟨List.pairwise_cons.mpr ⟨fun a ha ↦ (hbnd a ha).2, hpw⟩, ?_, ?_⟩
              · intro a ha
                rcases List.mem_cons.mp ha with rfl | ha
                · omega
                · exact hbnd a ha
              · simp only [List.sum_cons, hsum]
                omega
            · simp at h2
        · rintro ⟨hpw, hbnd, hsum⟩
          rcases l with _ | ⟨x, xs⟩
          · simp at hsum
          · obtain ⟨hx_ge, hxs_pw⟩ := List.pairwise_cons.mp hpw
            have hx_bnd := hbnd x List.mem_cons_self
            by_cases hxb : x ≤ b
            · refine Or.inl ((ih hf1).mpr ⟨hpw, fun a ha ↦ ?_, hsum⟩)
              rcases List.mem_cons.mp ha with rfl | ha
              · exact ⟨hx_bnd.1, hxb⟩
              · exact ⟨(hbnd a (List.mem_cons_of_mem x ha)).1, (hx_ge a ha).trans hxb⟩
            · have hx_eq : x = b + 1 := by omega
              subst hx_eq
              simp only [List.sum_cons] at hsum
              have hbn : b ≤ n := by omega
              refine Or.inr ?_
              split_ifs
              exact List.mem_map.mpr
                ⟨xs, (ih hf2).mpr ⟨hxs_pw,
                  fun a ha ↦ hbnd a (List.mem_cons_of_mem (b + 1) ha), by omega⟩, rfl⟩

private lemma nodup_partLists {fuel n b : ℕ} (hfuel : n + b ≤ fuel) :
    (partLists fuel n b).Nodup := by
  induction fuel generalizing n b with
  | zero =>
    rcases n with _ | n
    · simp [partLists]
    · omega
  | succ fuel ih =>
    rcases n with _ | n
    · simp [partLists]
    · rcases b with _ | b
      · simp [partLists]
      · have hf1 : (n + 1) + b ≤ fuel := by omega
        have hf2 : (n - b) + (b + 1) ≤ fuel := by omega
        simp only [partLists]
        refine (ih hf1).append ?_ ?_
        · split_ifs
          · exact (ih hf2).map (List.cons_injective (a := b + 1))
          · simp
        · intro l hl1 hl2
          split_ifs at hl2 with hbn
          · obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hl2
            have hbnd := (((mem_partLists hf1).mp hl1).2.1 (b + 1) List.mem_cons_self).2
            omega
          · simp at hl2

private lemma card_filter_eq_countP_partLists (n : ℕ) (Q : Nat.Partition n → Prop)
    [DecidablePred Q] (P : List ℕ → Bool)
    (hQP : ∀ p : Nat.Partition n, Q p ↔ P (p.parts.sort (· ≥ ·)) = true) :
    (Finset.univ.filter Q).card = (partLists (2 * n) n n).countP P := by
  have hfuel : n + n ≤ 2 * n := by omega
  rw [← Finset.card_image_of_injective _ (sort_parts_injective (n := n))]
  have himg :
      (Finset.univ.filter Q).image (fun p ↦ p.parts.sort (· ≥ ·)) =
        ((partLists (2 * n) n n).filter P).toFinset := by
    ext l
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, mem_partLists hfuel]
    constructor
    · rintro ⟨p, hQp, rfl⟩
      refine ⟨⟨Multiset.pairwise_sort _ _, fun a ha ↦ ?_, sum_sort_parts p⟩, (hQP p).mp hQp⟩
      have ha' : a ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).mp ha
      exact ⟨p.parts_pos ha', le_of_mem_parts ha'⟩
    · rintro ⟨⟨hpw, hbnd, hsum⟩, hPl⟩
      let p : Nat.Partition n :=
        ⟨↑l, fun ha ↦ (hbnd _ (Multiset.mem_coe.mp ha)).1, (Multiset.sum_coe l).trans hsum⟩
      have hsort : p.parts.sort (· ≥ ·) = l :=
        List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
          (Multiset.pairwise_sort _ _) hpw
          (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))
      exact ⟨p, (hQP p).mpr (hsort.symm ▸ hPl), hsort⟩
  rw [himg, List.toFinset_card_of_nodup ((nodup_partLists hfuel).filter P),
    List.countP_eq_length_filter]

private def isEvenDistinctSortedBool (l : List ℕ) : Bool :=
  l.all fun a ↦ !(a % 2 == 0) || decide (l.count a ≤ 1)

private lemma isEvenDistinctSortedBool_eq_true {n : ℕ} (p : Nat.Partition n) :
    isEvenDistinctSortedBool (p.parts.sort (· ≥ ·)) = true ↔ IsEvenDistinctPart p := by
  rw [isEvenDistinctPart_iff]
  simp only [isEvenDistinctSortedBool, List.all_eq_true, Multiset.mem_sort,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq,
    Nat.even_iff]
  refine forall₂_congr fun a _ ↦ ?_
  have hcnt : (p.parts.sort (· ≥ ·)).count a = p.parts.count a := by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  rw [hcnt]
  tauto

/-! ### Predicates, Finsets, and Counting Functions (`DE1`, `DE2`, `DE3`) -/

/-- A partition `p` satisfies `IsDE1` if no even part is repeated and its largest part is odd. -/
@[expose] def IsDE1 {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsEvenDistinctPart p ∧ ∃ m ∈ p.parts, Odd m ∧ ∀ a ∈ p.parts, a ≤ m

theorem IsDE1_def {n : ℕ} (p : Nat.Partition n) :
    IsDE1 p ↔ IsEvenDistinctPart p ∧ ∃ m ∈ p.parts, Odd m ∧ ∀ a ∈ p.parts, a ≤ m := Iff.rfl

@[simp, grind =]
theorem isDE1_iff {n : ℕ} {p : Nat.Partition n} :
    IsDE1 p ↔ IsEvenDistinctPart p ∧ ∃ m ∈ p.parts, Odd m ∧ ∀ a ∈ p.parts, a ≤ m := Iff.rfl

/-- Decidability of `Nat.Partition.IsDE1`. -/
instance instDecidableIsDE1 {n : ℕ} (p : Nat.Partition n) : Decidable (IsDE1 p) :=
  decidable_of_iff
    (IsEvenDistinctPart p ∧ ∃ m ∈ p.parts.toFinset, m % 2 = 1 ∧ ∀ a ∈ p.parts, a ≤ m)
    (by simp only [IsDE1_def, Multiset.mem_toFinset, Nat.odd_iff])

/-- The finite set of partitions of `n` in which no even part is repeated and the largest part
is odd. -/
@[expose] def de1Parts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsDE1

theorem de1Parts_def (n : ℕ) : de1Parts n = Finset.univ.filter IsDE1 := rfl

@[simp, grind =]
theorem mem_de1Parts {n : ℕ} {p : Nat.Partition n} : p ∈ de1Parts n ↔ IsDE1 p := by
  rw [de1Parts_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The counting function `\mathrm{DE1}(n)` of partitions of `n` in which no even part is
repeated and the largest part is odd. -/
@[expose] def de1Count (n : ℕ) : ℕ := (de1Parts n).card

theorem de1Count_def (n : ℕ) : de1Count n = (de1Parts n).card := rfl

private lemma de1Count_eq_countP (n : ℕ) :
    de1Count n =
      (partLists (2 * n) n n).countP fun l ↦
        isEvenDistinctSortedBool l &&
          l.any fun m ↦ (m % 2 == 1) && l.all (· ≤ m) := by
  rw [de1Count_def, de1Parts_def]
  refine card_filter_eq_countP_partLists n IsDE1 _ fun p ↦ ?_
  simp only [Bool.and_eq_true, isEvenDistinctSortedBool_eq_true, List.any_eq_true,
    List.all_eq_true, Multiset.mem_sort, beq_iff_eq, decide_eq_true_eq, ← Nat.odd_iff, IsDE1_def]

/-- The empty partition of `0` has no largest part, so `\mathrm{DE1}(0) = 0`. -/
@[simp]
theorem de1Count_zero : de1Count 0 = 0 := by
  rw [de1Count_eq_countP]; decide

/-- Evaluation `\mathrm{DE1}(1) = 1`, witnessed by the unique partition `[1]`. -/
@[simp]
theorem de1Count_one : de1Count 1 = 1 := by
  rw [de1Count_eq_countP]; decide

/-- A partition `p` satisfies `IsDE2` if no even part is repeated and its largest part is odd and
appears at least twice. -/
@[expose] def IsDE2 {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsEvenDistinctPart p ∧ ∃ m ∈ p.parts, Odd m ∧ (∀ a ∈ p.parts, a ≤ m) ∧ 2 ≤ p.parts.count m

theorem IsDE2_def {n : ℕ} (p : Nat.Partition n) :
    IsDE2 p ↔
      IsEvenDistinctPart p ∧
        ∃ m ∈ p.parts, Odd m ∧ (∀ a ∈ p.parts, a ≤ m) ∧ 2 ≤ p.parts.count m := Iff.rfl

@[simp, grind =]
theorem isDE2_iff {n : ℕ} {p : Nat.Partition n} :
    IsDE2 p ↔
      IsEvenDistinctPart p ∧
        ∃ m ∈ p.parts, Odd m ∧ (∀ a ∈ p.parts, a ≤ m) ∧ 2 ≤ p.parts.count m := Iff.rfl

/-- Decidability of `Nat.Partition.IsDE2`. -/
instance instDecidableIsDE2 {n : ℕ} (p : Nat.Partition n) : Decidable (IsDE2 p) :=
  decidable_of_iff
    (IsEvenDistinctPart p ∧
      ∃ m ∈ p.parts.toFinset, m % 2 = 1 ∧ (∀ a ∈ p.parts, a ≤ m) ∧ 2 ≤ p.parts.count m)
    (by simp only [IsDE2_def, Multiset.mem_toFinset, Nat.odd_iff])

/-- The finite set of partitions of `n` in which no even part is repeated and the largest part is
odd and appears at least twice. -/
@[expose] def de2Parts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsDE2

theorem de2Parts_def (n : ℕ) : de2Parts n = Finset.univ.filter IsDE2 := rfl

@[simp, grind =]
theorem mem_de2Parts {n : ℕ} {p : Nat.Partition n} : p ∈ de2Parts n ↔ IsDE2 p := by
  rw [de2Parts_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The counting function `\mathrm{DE2}(n)` of partitions of `n` in which no even part is
repeated and the largest part is odd and appears at least twice. -/
@[expose] def de2Count (n : ℕ) : ℕ := (de2Parts n).card

theorem de2Count_def (n : ℕ) : de2Count n = (de2Parts n).card := rfl

private lemma de2Count_eq_countP (n : ℕ) :
    de2Count n =
      (partLists (2 * n) n n).countP fun l ↦
        isEvenDistinctSortedBool l &&
          l.any fun m ↦ ((m % 2 == 1) && l.all (· ≤ m)) && decide (2 ≤ l.count m) := by
  rw [de2Count_def, de2Parts_def]
  refine card_filter_eq_countP_partLists n IsDE2 _ fun p ↦ ?_
  simp only [Bool.and_eq_true, isEvenDistinctSortedBool_eq_true, List.any_eq_true,
    List.all_eq_true, Multiset.mem_sort, beq_iff_eq, decide_eq_true_eq, ← Nat.odd_iff, IsDE2_def]
  refine and_congr_right' (exists_congr fun m ↦ and_congr_right' ?_)
  have hcnt : (p.parts.sort (· ≥ ·)).count m = p.parts.count m := by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  rw [hcnt, and_assoc]

/-- The empty partition of `0` has no largest part, so `\mathrm{DE2}(0) = 0`. -/
@[simp]
theorem de2Count_zero : de2Count 0 = 0 := by
  rw [de2Count_eq_countP]; decide

/-- Evaluation `\mathrm{DE2}(1) = 0`, since the unique partition `[1]` has multiplicity `1`. -/
@[simp]
theorem de2Count_one : de2Count 1 = 0 := by
  rw [de2Count_eq_countP]; decide

/-- Evaluation `\mathrm{DE2}(2) = 1`, witnessed by `[1, 1]`. -/
@[simp]
theorem de2Count_two : de2Count 2 = 1 := by
  rw [de2Count_eq_countP]; decide

/-- A partition `p` satisfies `IsDE3` if no even part is repeated and its largest part is odd and
appears with multiplicity `1`. -/
@[expose] def IsDE3 {n : ℕ} (p : Nat.Partition n) : Prop :=
  IsEvenDistinctPart p ∧ ∃ m ∈ p.parts, Odd m ∧ (∀ a ∈ p.parts, a ≤ m) ∧ p.parts.count m = 1

theorem IsDE3_def {n : ℕ} (p : Nat.Partition n) :
    IsDE3 p ↔
      IsEvenDistinctPart p ∧
        ∃ m ∈ p.parts, Odd m ∧ (∀ a ∈ p.parts, a ≤ m) ∧ p.parts.count m = 1 := Iff.rfl

@[simp, grind =]
theorem isDE3_iff {n : ℕ} {p : Nat.Partition n} :
    IsDE3 p ↔
      IsEvenDistinctPart p ∧
        ∃ m ∈ p.parts, Odd m ∧ (∀ a ∈ p.parts, a ≤ m) ∧ p.parts.count m = 1 := Iff.rfl

/-- Decidability of `Nat.Partition.IsDE3`. -/
instance instDecidableIsDE3 {n : ℕ} (p : Nat.Partition n) : Decidable (IsDE3 p) :=
  decidable_of_iff
    (IsEvenDistinctPart p ∧
      ∃ m ∈ p.parts.toFinset, m % 2 = 1 ∧ (∀ a ∈ p.parts, a ≤ m) ∧ p.parts.count m = 1)
    (by simp only [IsDE3_def, Multiset.mem_toFinset, Nat.odd_iff])

/-- The finite set of partitions of `n` in which no even part is repeated and the largest part is
odd and appears with multiplicity `1`. -/
@[expose] def de3Parts (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter IsDE3

theorem de3Parts_def (n : ℕ) : de3Parts n = Finset.univ.filter IsDE3 := rfl

@[simp, grind =]
theorem mem_de3Parts {n : ℕ} {p : Nat.Partition n} : p ∈ de3Parts n ↔ IsDE3 p := by
  rw [de3Parts_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

/-- The counting function `\mathrm{DE3}(n)` of partitions of `n` in which no even part is
repeated and the largest part is odd and appears with multiplicity `1`. -/
@[expose] def de3Count (n : ℕ) : ℕ := (de3Parts n).card

theorem de3Count_def (n : ℕ) : de3Count n = (de3Parts n).card := rfl

private lemma de3Count_eq_countP (n : ℕ) :
    de3Count n =
      (partLists (2 * n) n n).countP fun l ↦
        isEvenDistinctSortedBool l &&
          l.any fun m ↦ ((m % 2 == 1) && l.all (· ≤ m)) && (l.count m == 1) := by
  rw [de3Count_def, de3Parts_def]
  refine card_filter_eq_countP_partLists n IsDE3 _ fun p ↦ ?_
  simp only [Bool.and_eq_true, isEvenDistinctSortedBool_eq_true, List.any_eq_true,
    List.all_eq_true, Multiset.mem_sort, beq_iff_eq, decide_eq_true_eq, ← Nat.odd_iff, IsDE3_def]
  refine and_congr_right' (exists_congr fun m ↦ and_congr_right' ?_)
  have hcnt : (p.parts.sort (· ≥ ·)).count m = p.parts.count m := by
    rw [← Multiset.coe_count, Multiset.sort_eq]
  rw [hcnt, and_assoc]

/-- The empty partition of `0` has no largest part, so `\mathrm{DE3}(0) = 0`. -/
@[simp]
theorem de3Count_zero : de3Count 0 = 0 := by
  rw [de3Count_eq_countP]; decide

/-- Evaluation `\mathrm{DE3}(1) = 1`, witnessed by `[1]`. -/
@[simp]
theorem de3Count_one : de3Count 1 = 1 := by
  rw [de3Count_eq_countP]; decide

/-- Evaluation `\mathrm{DE3}(2) = 0`, since neither `[2]` nor `[1, 1]` lies in `de3Parts 2`. -/
@[simp]
theorem de3Count_two : de3Count 2 = 0 := by
  rw [de3Count_eq_countP]; decide

/-! ### Disjoint Decomposition (`DE1 = DE2 ⊔ DE3`) -/

/-- The sets `de2Parts n` and `de3Parts n` are disjoint because a partition has at most one
largest part, whose multiplicity cannot simultaneously be at least `2` and equal to `1`. -/
theorem disjoint_de2Parts_de3Parts (n : ℕ) : Disjoint (de2Parts n) (de3Parts n) := by
  rw [Finset.disjoint_left]
  intro p hp2 hp3
  obtain ⟨_, m₁, hm₁, _, hmax₁, hcnt₁⟩ := (isDE2_iff.mp (mem_de2Parts.mp hp2))
  obtain ⟨_, m₂, hm₂, _, hmax₂, hcnt₂⟩ := (isDE3_iff.mp (mem_de3Parts.mp hp3))
  have hm_eq : m₁ = m₂ := le_antisymm (hmax₂ m₁ hm₁) (hmax₁ m₂ hm₂)
  subst hm_eq
  omega

/-- Every partition in `de1Parts n` belongs either to `de2Parts n` or to `de3Parts n` according
to whether its largest odd part has multiplicity at least `2` or multiplicity `1`. -/
theorem de1Parts_eq_union (n : ℕ) : de1Parts n = de2Parts n ∪ de3Parts n := by
  ext p
  simp only [mem_de1Parts, Finset.mem_union, mem_de2Parts, mem_de3Parts,
    IsDE1_def, IsDE2_def, IsDE3_def]
  constructor
  · rintro ⟨hed, m, hm, hodd, hmax⟩
    have hpos : 0 < p.parts.count m := Multiset.count_pos.mpr hm
    by_cases h2 : 2 ≤ p.parts.count m
    · exact Or.inl ⟨hed, m, hm, hodd, hmax, h2⟩
    · exact Or.inr ⟨hed, m, hm, hodd, hmax, by omega⟩
  · rintro (⟨hed, m, hm, hodd, hmax, _⟩ | ⟨hed, m, hm, hodd, hmax, _⟩) <;>
      exact ⟨hed, m, hm, hodd, hmax⟩

/-- Additive decomposition `\mathrm{DE1}(n) = \mathrm{DE2}(n) + \mathrm{DE3}(n)`. -/
theorem de1Count_eq_add (n : ℕ) : de1Count n = de2Count n + de3Count n := by
  rw [de1Count_def, de2Count_def, de3Count_def, de1Parts_eq_union,
    Finset.card_union_of_disjoint (disjoint_de2Parts_de3Parts n)]

/-! ### Fiber Decomposition by Largest Odd Part `2 * k + 1` -/

/-- The fiber of `evenDistinctParts n` consisting of partitions whose largest part is
`2 * k + 1`. -/
@[expose] def de1MaxFiber (k n : ℕ) : Finset (Nat.Partition n) :=
  (evenDistinctParts n).filter fun p ↦ 2 * k + 1 ∈ p.parts ∧ ∀ a ∈ p.parts, a ≤ 2 * k + 1

theorem de1MaxFiber_def (k n : ℕ) :
    de1MaxFiber k n =
      (evenDistinctParts n).filter fun p ↦ 2 * k + 1 ∈ p.parts ∧ ∀ a ∈ p.parts, a ≤ 2 * k + 1 :=
  rfl

@[simp, grind =]
theorem mem_de1MaxFiber {k n : ℕ} {p : Nat.Partition n} :
    p ∈ de1MaxFiber k n ↔
      IsEvenDistinctPart p ∧ 2 * k + 1 ∈ p.parts ∧ ∀ a ∈ p.parts, a ≤ 2 * k + 1 := by
  rw [de1MaxFiber_def, Finset.mem_filter, mem_evenDistinctParts]

/-- The fiber of `evenDistinctParts n` consisting of partitions whose largest part is `2 * k + 1`
and appears at least twice. -/
@[expose] def de2MaxFiber (k n : ℕ) : Finset (Nat.Partition n) :=
  (evenDistinctParts n).filter fun p ↦
    2 * k + 1 ∈ p.parts ∧ (∀ a ∈ p.parts, a ≤ 2 * k + 1) ∧ 2 ≤ p.parts.count (2 * k + 1)

theorem de2MaxFiber_def (k n : ℕ) :
    de2MaxFiber k n =
      (evenDistinctParts n).filter fun p ↦
        2 * k + 1 ∈ p.parts ∧ (∀ a ∈ p.parts, a ≤ 2 * k + 1) ∧ 2 ≤ p.parts.count (2 * k + 1) :=
  rfl

@[simp, grind =]
theorem mem_de2MaxFiber {k n : ℕ} {p : Nat.Partition n} :
    p ∈ de2MaxFiber k n ↔
      IsEvenDistinctPart p ∧
        2 * k + 1 ∈ p.parts ∧ (∀ a ∈ p.parts, a ≤ 2 * k + 1) ∧ 2 ≤ p.parts.count (2 * k + 1) := by
  rw [de2MaxFiber_def, Finset.mem_filter, mem_evenDistinctParts]

/-- Erasing `c` copies of the odd part `2 * k + 1` bijects partitions in `evenDistinctParts n`
bounded above by `2 * k + 1` with multiplicity at least `c` at `2 * k + 1` onto partitions in
`evenDistinctParts (n - m)` bounded above by `2 * k + 1`, where `m = c * (2 * k + 1)`. -/
private lemma card_evenDistinctParts_filter_count (c m k n : ℕ) (hm : m = c * (2 * k + 1)) :
    ((evenDistinctParts n).filter fun p ↦
        (∀ a ∈ p.parts, a ≤ 2 * k + 1) ∧ c ≤ p.parts.count (2 * k + 1)).card =
      if m ≤ n then
        ((evenDistinctParts (n - m)).filter fun p ↦
          ∀ a ∈ p.parts, a ≤ 2 * k + 1).card
      else 0 := by
  subst hm
  let t : Multiset ℕ := Multiset.replicate c (2 * k + 1)
  have ht_sum : t.sum = c * (2 * k + 1) := by
    simp only [t, Multiset.sum_replicate, smul_eq_mul]
  split_ifs with hle
  · refine Finset.card_bij
      (fun p hp ↦
        have hc : t ≤ p.parts :=
          Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp).2.2
        ⟨p.parts - t,
          fun ha ↦ p.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha),
          by
            have hsum : (p.parts - t).sum + t.sum = n := by
              rw [← Multiset.sum_add, Multiset.sub_add_cancel hc, p.parts_sum]
            omega⟩)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨hed, hmax, _⟩ := Finset.mem_filter.mp hp
      rw [mem_evenDistinctParts, isEvenDistinctPart_iff] at hed
      rw [Finset.mem_filter, mem_evenDistinctParts, isEvenDistinctPart_iff]
      refine ⟨fun a ha hev ↦ ?_,
        fun a ha ↦ hmax a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha)⟩
      exact (Multiset.count_le_of_le a (Multiset.sub_le_self _ _)).trans
        (hed a (Multiset.mem_of_le (Multiset.sub_le_self _ _) ha) hev)
    · have hc₁ : t ≤ p₁.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp₁).2.2
      have hc₂ : t ≤ p₂.parts :=
        Multiset.le_count_iff_replicate_le.mp (Finset.mem_filter.mp hp₂).2.2
      have hparts : p₁.parts - t = p₂.parts - t := congrArg Partition.parts heq
      ext1
      rw [← Multiset.sub_add_cancel hc₁, hparts, Multiset.sub_add_cancel hc₂]
    · obtain ⟨hq_ed, hq_max⟩ := Finset.mem_filter.mp hq
      rw [mem_evenDistinctParts, isEvenDistinctPart_iff] at hq_ed
      let p : Nat.Partition n :=
        ⟨q.parts + t,
          fun ha ↦ by
            rcases Multiset.mem_add.mp ha with ha | ha
            · exact q.parts_pos ha
            · have := Multiset.eq_of_mem_replicate ha; omega,
          by rw [Multiset.sum_add, q.parts_sum, ht_sum, Nat.sub_add_cancel hle]⟩
      have hp_mem :
          p ∈ (evenDistinctParts n).filter fun p ↦
            (∀ a ∈ p.parts, a ≤ 2 * k + 1) ∧ c ≤ p.parts.count (2 * k + 1) := by
        rw [Finset.mem_filter, mem_evenDistinctParts, isEvenDistinctPart_iff]
        refine ⟨fun a ha hev ↦ ?_, ⟨fun a ha ↦ ?_, ?_⟩⟩
        · have hne : a ≠ 2 * k + 1 := by obtain ⟨r, rfl⟩ := hev; omega
          have hnot_t : a ∉ t := fun ht ↦ hne (Multiset.eq_of_mem_replicate ht)
          have ha_q : a ∈ q.parts :=
            (Multiset.mem_add.mp ha).resolve_right hnot_t
          change (q.parts + t).count a ≤ 1
          rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot_t, add_zero]
          exact hq_ed a ha_q hev
        · rcases Multiset.mem_add.mp ha with ha | ha
          · exact hq_max a ha
          · have := Multiset.eq_of_mem_replicate ha; omega
        · change c ≤ (q.parts + t).count (2 * k + 1)
          rw [Multiset.count_add, Multiset.count_replicate_self]
          omega
      exact ⟨p, hp_mem, Partition.ext Multiset.add_sub_cancel_right⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨_, hc⟩
    have ht_le : t ≤ p.parts := Multiset.le_count_iff_replicate_le.mp hc
    have hsum : (p.parts - t).sum + t.sum = n := by
      rw [← Multiset.sum_add, Multiset.sub_add_cancel ht_le, p.parts_sum]
    omega

/-- Cardinality of `de1MaxFiber k n`: erasing one copy of `2 * k + 1` identifies the fiber with
partitions in `evenDistinctParts (n - (2 * k + 1))` whose parts are at most `2 * k + 1`. -/
theorem card_de1MaxFiber (k n : ℕ) :
    (de1MaxFiber k n).card =
      if 2 * k + 1 ≤ n then
        ((evenDistinctParts (n - (2 * k + 1))).filter
          (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k + 1)).card
      else 0 := by
  have hfib :
      de1MaxFiber k n =
        (evenDistinctParts n).filter fun p ↦
          (∀ a ∈ p.parts, a ≤ 2 * k + 1) ∧ 1 ≤ p.parts.count (2 * k + 1) := by
    ext p
    simp only [mem_de1MaxFiber, Finset.mem_filter, mem_evenDistinctParts,
      Multiset.one_le_count_iff_mem]
    tauto
  rw [hfib]
  exact card_evenDistinctParts_filter_count 1 (2 * k + 1) k n (by omega)

/-- Cardinality of `de2MaxFiber k n`: erasing two copies of `2 * k + 1` identifies the fiber with
partitions in `evenDistinctParts (n - (4 * k + 2))` whose parts are at most `2 * k + 1`. -/
theorem card_de2MaxFiber (k n : ℕ) :
    (de2MaxFiber k n).card =
      if 4 * k + 2 ≤ n then
        ((evenDistinctParts (n - (4 * k + 2))).filter
          (fun p ↦ ∀ a ∈ p.parts, a ≤ 2 * k + 1)).card
      else 0 := by
  have hfib :
      de2MaxFiber k n =
        (evenDistinctParts n).filter fun p ↦
          (∀ a ∈ p.parts, a ≤ 2 * k + 1) ∧ 2 ≤ p.parts.count (2 * k + 1) := by
    ext p
    simp only [mem_de2MaxFiber, Finset.mem_filter, mem_evenDistinctParts, ← Multiset.count_pos]
    constructor
    · rintro ⟨hed, _, hmax, h2⟩; exact ⟨hed, hmax, h2⟩
    · rintro ⟨hed, hmax, h2⟩; exact ⟨hed, by omega, hmax, h2⟩
  rw [hfib]
  exact card_evenDistinctParts_filter_count 2 (4 * k + 2) k n (by omega)

private lemma pairwiseDisjoint_de1MaxFiber (n : ℕ) :
    Set.PairwiseDisjoint (Finset.range n : Set ℕ) (fun k ↦ de1MaxFiber k n) := by
  intro k₁ _ k₂ _ hk
  rw [Function.onFun, Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨_, hm₁, hmax₁⟩ := mem_de1MaxFiber.mp hp₁
  obtain ⟨_, hm₂, hmax₂⟩ := mem_de1MaxFiber.mp hp₂
  have h1 := hmax₂ (2 * k₁ + 1) hm₁
  have h2 := hmax₁ (2 * k₂ + 1) hm₂
  omega

/-- Fiber sum decomposition of `\mathrm{DE1}(n)` indexed by the largest odd part `2 * k + 1`. -/
theorem de1Count_eq_sum_de1MaxFiber (n : ℕ) :
    de1Count n = ∑ k ∈ Finset.range n, (de1MaxFiber k n).card := by
  have hunion : de1Parts n = (Finset.range n).biUnion (fun k ↦ de1MaxFiber k n) := by
    ext p
    simp only [mem_de1Parts, IsDE1_def, Finset.mem_biUnion, Finset.mem_range, mem_de1MaxFiber]
    constructor
    · rintro ⟨hed, m, hm, ⟨k, rfl⟩, hmax⟩
      have hle : 2 * k + 1 ≤ n := le_of_mem_parts hm
      exact ⟨k, by omega, hed, hm, hmax⟩
    · rintro ⟨k, _, hed, hm, hmax⟩
      exact ⟨hed, 2 * k + 1, hm, ⟨k, rfl⟩, hmax⟩
  rw [de1Count_def, hunion, Finset.card_biUnion (pairwiseDisjoint_de1MaxFiber n)]

/-- Fiber sum decomposition of `\mathrm{DE2}(n)` indexed by the largest odd part `2 * k + 1`. -/
theorem de2Count_eq_sum_de2MaxFiber (n : ℕ) :
    de2Count n = ∑ k ∈ Finset.range n, (de2MaxFiber k n).card := by
  have hdisj : Set.PairwiseDisjoint (Finset.range n : Set ℕ) (fun k ↦ de2MaxFiber k n) :=
    (pairwiseDisjoint_de1MaxFiber n).mono fun k ↦ by
      intro p hp
      obtain ⟨hed, hm, hmax, _⟩ := mem_de2MaxFiber.mp hp
      exact mem_de1MaxFiber.mpr ⟨hed, hm, hmax⟩
  have hunion : de2Parts n = (Finset.range n).biUnion (fun k ↦ de2MaxFiber k n) := by
    ext p
    simp only [mem_de2Parts, IsDE2_def, Finset.mem_biUnion, Finset.mem_range, mem_de2MaxFiber]
    constructor
    · rintro ⟨hed, m, hm, ⟨k, rfl⟩, hmax, h2⟩
      have hle : 2 * k + 1 ≤ n := le_of_mem_parts hm
      exact ⟨k, by omega, hed, hm, hmax, h2⟩
    · rintro ⟨k, _, hed, hm, hmax, h2⟩
      exact ⟨hed, 2 * k + 1, hm, ⟨k, rfl⟩, hmax, h2⟩
  rw [de2Count_def, hunion, Finset.card_biUnion hdisj]

/-! ### Concrete Section 2 Benchmark Evaluations -/

private lemma card_restricted_eq_countP (n : ℕ) (r : ℕ → Prop) [DecidablePred r] :
    (restricted n r).card =
      (partLists (2 * n) n n).countP (fun l ↦ l.all fun i ↦ decide (r i)) := by
  rw [restricted]
  refine card_filter_eq_countP_partLists n _ _ fun p ↦ ?_
  simp only [List.all_eq_true, Multiset.mem_sort, decide_eq_true_eq]

/-- Concrete evaluation `\mathrm{DE1}(7) = 7`. -/
theorem de1Count_seven : de1Count 7 = 7 := by
  rw [de1Count_eq_countP]; decide

/-- Concrete evaluation `\mathrm{DE1}(8) = 9`. -/
theorem de1Count_eight : de1Count 8 = 9 := by
  rw [de1Count_eq_countP]; decide

/-- There are `16` partitions of `8` into parts not divisible by `4` (`4`-regular partitions). -/
theorem card_fourRegular_eight : (restricted 8 (¬ 4 ∣ ·)).card = 16 := by
  rw [card_restricted_eq_countP]; decide

/-- Concrete evaluation `\mathrm{DE2}(7) = 2`. -/
theorem de2Count_seven : de2Count 7 = 2 := by
  rw [de2Count_eq_countP]; decide

/-- Concrete evaluation `\mathrm{DE2}(10) = 5`. -/
theorem de2Count_ten : de2Count 10 = 5 := by
  rw [de2Count_eq_countP]; decide

/-- There are `7` partitions of `10` into parts strictly greater than `1` and not divisible
by `4`. -/
theorem card_fourRegularGtOne_ten : (restricted 10 (fun i ↦ 1 < i ∧ ¬ 4 ∣ i)).card = 7 := by
  rw [card_restricted_eq_countP]; decide

/-- Concrete evaluation `\mathrm{DE3}(7) = 5`. -/
theorem de3Count_seven : de3Count 7 = 5 := by
  rw [de3Count_eq_countP]; decide

/-- Concrete evaluation `\mathrm{DE3}(10) = 11`. -/
theorem de3Count_ten : de3Count 10 = 11 := by
  rw [de3Count_eq_countP]; decide

end Nat.Partition

end Papers.arxiv_2410_02738
