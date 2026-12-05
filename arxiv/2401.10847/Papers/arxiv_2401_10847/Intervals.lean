module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Calbet, Andrea Freschi, "The
   Asymptotic Behaviour of $sat(n,\mathcal{F})$", arXiv:2401.10847,
   https://arxiv.org/abs/2401.10847, DOI: https://doi.org/10.37236/13055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.OrdConnectedLinear
import Mathlib.Tactic.IntervalCases

/-!
# Unions of Intervals and Set Differences

This module formalizes intervals in a linear order (modeled via Mathlib's `Set.OrdConnected`),
finite unions of at most `k` intervals (`IsUnionOfAtMostIntervals`), the set-difference bound for
unions of intervals, and structural properties of order-connected subsets and finite interval
unions in `ℕ` and `ℤ`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_10847.IsUnionOfAtMostIntervals`: predicate asserting that a subset of a
  linear order is the union of at most `k` order-connected sets (`Set.OrdConnected`).
- `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_def`,
  `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_iff`: definitional and rewriting API.
- `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_sdiff_of_ordConnected`: subtracting an
  order-connected set from a union of at most `c` intervals yields a union of at most `c + 1`
  intervals.
- `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_sdiff`: subtracting a union of at most `b`
  intervals from a union of at most `a` intervals yields a union of at most `a + b` intervals.
- `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_nat_iff_int`,
  `Papers.arxiv_2401_10847.ordConnected_nat_eq_Icc_of_finite_nonempty`,
  `Papers.arxiv_2401_10847.ordConnected_nat_infinite_iff`,
  `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_nat_finite_or_eventually`,
  `Papers.arxiv_2401_10847.ordConnected_nat_of_subset_pair`: structural lemmas for intervals
  in `ℕ` and `ℤ`.

## Source correspondence

- `main.tex`, lines 259–271 (`\label{intervalsetdiff}`,
  `arXiv:2401.10847`): `Papers.arxiv_2401_10847.IsUnionOfAtMostIntervals`,
  `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_sdiff_of_ordConnected`, and
  `Papers.arxiv_2401_10847.isUnionOfAtMostIntervals_sdiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10847

open Set

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- A subset `S` of a linear order is a union of at most `k` intervals (order-connected sets) if
there exist `m ≤ k` and `m` order-connected sets whose union is `S`. -/
def IsUnionOfAtMostIntervals (k : ℕ) (S : Set α) : Prop :=
  ∃ m ≤ k, ∃ I : Fin m → Set α, (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i

/-- Definitional unfolding of `IsUnionOfAtMostIntervals`. -/
theorem isUnionOfAtMostIntervals_def (k : ℕ) (S : Set α) :
    IsUnionOfAtMostIntervals k S =
      (∃ m ≤ k, ∃ I : Fin m → Set α, (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i) :=
  rfl

/-- Characterization of `IsUnionOfAtMostIntervals k S` as an exact `Fin k`-indexed union of
order-connected sets (padding with `∅` when fewer than `k` intervals are needed). -/
@[grind =]
theorem isUnionOfAtMostIntervals_iff {k : ℕ} {S : Set α} :
    IsUnionOfAtMostIntervals k S ↔
      ∃ I : Fin k → Set α, (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i := by
  constructor
  · rintro ⟨m, hmk, I, hI, rfl⟩
    refine ⟨fun i ↦ if h : i.val < m then I ⟨i.val, h⟩ else ∅, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with h
      · exact hI ⟨i.val, h⟩
      · exact ordConnected_empty
    · ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hmk⟩, ?_⟩
        simp [i.isLt, hi]
      · rintro ⟨i, hi⟩
        split_ifs at hi with h
        · exact ⟨⟨i.val, h⟩, hi⟩
        · exact False.elim hi
  · rintro ⟨I, hI, rfl⟩
    exact ⟨k, le_rfl, I, hI, rfl⟩

/-- Monotonicity of `IsUnionOfAtMostIntervals` in the upper bound `k`. -/
theorem IsUnionOfAtMostIntervals.mono {k₁ k₂ : ℕ} {S : Set α}
    (hS : IsUnionOfAtMostIntervals k₁ S) (hk : k₁ ≤ k₂) :
    IsUnionOfAtMostIntervals k₂ S := by
  rcases hS with ⟨m, hm, I, hI, rfl⟩
  exact ⟨m, hm.trans hk, I, hI, rfl⟩

/-- The empty set is a union of at most `k` intervals for every `k : ℕ`. -/
theorem isUnionOfAtMostIntervals_empty (k : ℕ) :
    IsUnionOfAtMostIntervals k (∅ : Set α) := by
  refine ⟨0, Nat.zero_le k, Fin.elim0, fun i ↦ i.elim0, ?_⟩
  simp

/-- A set is a union of at most `0` intervals if and only if it is empty. -/
@[simp, grind =]
theorem isUnionOfAtMostIntervals_zero_iff {S : Set α} :
    IsUnionOfAtMostIntervals 0 S ↔ S = ∅ := by
  constructor
  · rintro ⟨m, hm, I, -, rfl⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    simp
  · rintro rfl
    exact isUnionOfAtMostIntervals_empty 0

/-- Every order-connected set is a union of at most `1` interval. -/
theorem isUnionOfAtMostIntervals_of_ordConnected {S : Set α} (hS : S.OrdConnected) :
    IsUnionOfAtMostIntervals 1 S := by
  refine ⟨1, le_rfl, fun _ ↦ S, fun _ ↦ hS, ?_⟩
  ext x
  simp

/-- A set is a union of at most `1` interval if and only if it is order-connected. -/
@[simp, grind =]
theorem isUnionOfAtMostIntervals_one_iff {S : Set α} :
    IsUnionOfAtMostIntervals 1 S ↔ S.OrdConnected := by
  constructor
  · rintro ⟨m, hm, I, hI, rfl⟩
    interval_cases m
    · simpa using ordConnected_empty
    · have hEq : (⋃ i : Fin 1, I i) = I 0 := by
        ext x
        simp [Fin.exists_fin_one]
      rw [hEq]
      exact hI 0
  · exact isUnionOfAtMostIntervals_of_ordConnected

/-- The union of a union of at most `k₁` intervals and a union of at most `k₂` intervals is a union
of at most `k₁ + k₂` intervals. -/
theorem IsUnionOfAtMostIntervals.union {k₁ k₂ : ℕ} {S₁ S₂ : Set α}
    (h₁ : IsUnionOfAtMostIntervals k₁ S₁) (h₂ : IsUnionOfAtMostIntervals k₂ S₂) :
    IsUnionOfAtMostIntervals (k₁ + k₂) (S₁ ∪ S₂) := by
  rcases h₁ with ⟨m₁, hm₁, I₁, hI₁, rfl⟩
  rcases h₂ with ⟨m₂, hm₂, I₂, hI₂, rfl⟩
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, Fin.append I₁ I₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa using hI₁ j
    · simpa using hI₂ j
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd m₂ i, by simpa using hi⟩
      · exact ⟨Fin.natAdd m₁ j, by simpa using hj⟩
    · rintro ⟨i, hi⟩
      refine Fin.addCases (fun j hj ↦ Or.inl ⟨j, by simpa using hj⟩)
        (fun j hj ↦ Or.inr ⟨j, by simpa using hj⟩) i hi

/-- A finite `Finset`-indexed union of sets, each a union of at most `k i` intervals, is a union of
at most `∑ i ∈ s, k i` intervals. -/
theorem isUnionOfAtMostIntervals_biUnion_finset {ι : Type*} (s : Finset ι)
    (k : ι → ℕ) (S : ι → Set α)
    (hS : ∀ i ∈ s, IsUnionOfAtMostIntervals (k i) (S i)) :
    IsUnionOfAtMostIntervals (∑ i ∈ s, k i) (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (hS a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

/-- A finite `Set`-indexed union of sets, each a union of at most `k` intervals, is a union of at
most `s.ncard * k` intervals. -/
theorem isUnionOfAtMostIntervals_biUnion {ι : Type*} {s : Set ι} (hs : s.Finite)
    (k : ℕ) (S : ι → Set α)
    (hS : ∀ i ∈ s, IsUnionOfAtMostIntervals k (S i)) :
    IsUnionOfAtMostIntervals (s.ncard * k) (⋃ i ∈ s, S i) := by
  have h1 := isUnionOfAtMostIntervals_biUnion_finset hs.toFinset (fun _ ↦ k) S
    (fun i hi ↦ hS i (hs.mem_toFinset.mp hi))
  rw [Finset.sum_const, Nat.nsmul_eq_mul, ← Set.ncard_eq_toFinset_card s hs] at h1
  have hEq : (⋃ i ∈ hs.toFinset, S i) = ⋃ i ∈ s, S i := by
    ext x
    simp [hs.mem_toFinset]
  rwa [hEq] at h1

/-- A finite set of cardinality at most `k` is a union of at most `k` singleton intervals. -/
theorem isUnionOfAtMostIntervals_of_finite_card_le {S : Set α} {k : ℕ}
    (hfin : S.Finite) (hcard : hfin.toFinset.card ≤ k) :
    IsUnionOfAtMostIntervals k S := by
  have h1 := isUnionOfAtMostIntervals_biUnion_finset hfin.toFinset
    (fun _ ↦ 1) (fun x ↦ ({x} : Set α))
    (fun x _ ↦ isUnionOfAtMostIntervals_of_ordConnected ordConnected_singleton)
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h1
  have hEq : (⋃ x ∈ hfin.toFinset, ({x} : Set α)) = S := by
    ext y
    simp [hfin.mem_toFinset]
  rw [hEq] at h1
  exact h1.mono hcard

/-- A finite set with `S.ncard ≤ k` is a union of at most `k` singleton intervals. -/
theorem isUnionOfAtMostIntervals_of_ncard_le {S : Set α} {k : ℕ}
    (hfin : S.Finite) (hcard : S.ncard ≤ k) :
    IsUnionOfAtMostIntervals k S := by
  rw [Set.ncard_eq_toFinset_card S hfin] at hcard
  exact isUnionOfAtMostIntervals_of_finite_card_le hfin hcard

/-- If two order-connected sets in a linear order intersect, then their union is order-connected. -/
private lemma ordConnected_union_of_inter_nonempty {I J : Set α}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIJ : (I ∩ J).Nonempty) :
    (I ∪ J).OrdConnected := by
  obtain ⟨w, hwI, hwJ⟩ := hIJ
  rw [ordConnected_iff]
  intro x hx y hy hxy z hz
  rcases hx with hxI | hxJ <;> rcases hy with hyI | hyJ
  · exact Or.inl (hI.out hxI hyI hz)
  · rcases le_total z w with hzw | hwz
    · exact Or.inl (hI.out hxI hwI ⟨hz.1, hzw⟩)
    · exact Or.inr (hJ.out hwJ hyJ ⟨hwz, hz.2⟩)
  · rcases le_total z w with hzw | hwz
    · exact Or.inr (hJ.out hxJ hwJ ⟨hz.1, hzw⟩)
    · exact Or.inl (hI.out hwI hyI ⟨hwz, hz.2⟩)
  · exact Or.inr (hJ.out hxJ hyJ hz)

/-- Subtracting an order-connected set `D` from an order-connected set `I` produces an
order-connected set whenever `D` is not a subset of `I`. -/
private lemma ordConnected_sdiff_of_not_subset {I D : Set α}
    (hI : I.OrdConnected) (hD : D.OrdConnected) (hnot : ¬ D ⊆ I) :
    (I \ D).OrdConnected := by
  obtain ⟨w, hwD, hwI⟩ := Set.not_subset.mp hnot
  rw [ordConnected_iff]
  intro x hx y hy hxy z hz
  refine ⟨hI.out hx.1 hy.1 hz, fun hzD ↦ ?_⟩
  rcases le_total w z with hwz | hzw
  · rcases le_total x w with hxw | hwx
    · exact hwI (hI.out hx.1 hy.1 ⟨hxw, hwz.trans hz.2⟩)
    · exact hx.2 (hD.out hwD hzD ⟨hwx, hz.1⟩)
  · rcases le_total w y with hwy | hyw
    · exact hwI (hI.out hx.1 hy.1 ⟨hz.1.trans hzw, hwy⟩)
    · exact hy.2 (hD.out hzD hwD ⟨hz.2, hyw⟩)

/-- Subtracting an order-connected set `D` from an order-connected set `I` yields a union of at
most `2` intervals. -/
private lemma isUnionOfAtMostIntervals_two_sdiff_of_ordConnected {I D : Set α}
    (hI : I.OrdConnected) (hD : D.OrdConnected) :
    IsUnionOfAtMostIntervals 2 (I \ D) := by
  by_cases hDne : D.Nonempty
  · obtain ⟨w, hwD⟩ := hDne
    have hL : ((I \ D) ∩ Iio w).OrdConnected := by
      rw [ordConnected_iff]
      intro x hx y hy hxy z hz
      refine ⟨⟨hI.out hx.1.1 hy.1.1 hz, fun hzD ↦ ?_⟩, lt_of_le_of_lt hz.2 hy.2⟩
      exact hy.1.2 (hD.out hzD hwD ⟨hz.2, hy.2.le⟩)
    have hR : ((I \ D) ∩ Ioi w).OrdConnected := by
      rw [ordConnected_iff]
      intro x hx y hy hxy z hz
      refine ⟨⟨hI.out hx.1.1 hy.1.1 hz, fun hzD ↦ ?_⟩, lt_of_lt_of_le hx.2 hz.1⟩
      exact hx.1.2 (hD.out hwD hzD ⟨hx.2.le, hz.1⟩)
    have hEq : I \ D = ((I \ D) ∩ Iio w) ∪ ((I \ D) ∩ Ioi w) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
      constructor
      · intro hx
        rcases lt_trichotomy x w with hxw | rfl | hwx
        · exact Or.inl ⟨hx, hxw⟩
        · exact False.elim (hx.2 hwD)
        · exact Or.inr ⟨hx, hwx⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hEq]
    exact (isUnionOfAtMostIntervals_of_ordConnected hL).union
      (isUnionOfAtMostIntervals_of_ordConnected hR)
  · rw [not_nonempty_iff_eq_empty.mp hDne, sdiff_empty]
    exact (isUnionOfAtMostIntervals_of_ordConnected hI).mono (by omega)

/-- Removing a single index from a family of `m` sets where two distinct indices are merged
into one reduces the number of sets to `m - 1`. -/
private lemma exists_smaller_of_intersecting {m : ℕ} {I : Fin m → Set α}
    (hI : ∀ i, (I i).OrdConnected) {p q : Fin m} (hpq : p ≠ q)
    (hinter : (I p ∩ I q).Nonempty) :
    ∃ (I' : Fin (m - 1) → Set α), (∀ i, (I' i).OrdConnected) ∧ (⋃ i, I i) = ⋃ i, I' i := by
  classical
  have hm : 0 < m := Fin.pos p
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let J : Fin (n + 1) → Set α := fun i ↦ if i = p then I p ∪ I q else I i
  refine ⟨fun k ↦ J (q.succAbove k), ?_, ?_⟩
  · intro k
    dsimp [J]
    split_ifs with h
    · exact ordConnected_union_of_inter_nonempty (hI p) (hI q) hinter
    · exact hI _
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hiq : i = q
      · subst hiq
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hpq
        refine ⟨k, ?_⟩
        rw [hk]
        simp only [J, ↓reduceIte]
        exact Or.inr hi
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hiq
        refine ⟨k, ?_⟩
        rw [hk]
        dsimp [J]
        split_ifs with hip
        · subst hip
          exact Or.inl hi
        · exact hi
    · rintro ⟨k, hk⟩
      dsimp [J] at hk
      split_ifs at hk with h
      · rcases hk with hp | hq
        · exact ⟨p, hp⟩
        · exact ⟨q, hq⟩
      · exact ⟨q.succAbove k, hk⟩

/-- Any union of at most `c` intervals can be written as a union of `d ≤ c` pairwise disjoint
intervals. -/
private lemma exists_pairwiseDisjoint_intervals {c : ℕ} {C : Set α}
    (hC : IsUnionOfAtMostIntervals c C) :
    ∃ d ≤ c, ∃ I : Fin d → Set α,
      (∀ i, (I i).OrdConnected) ∧ Pairwise (Function.onFun Disjoint I) ∧ C = ⋃ i, I i := by
  classical
  have hex : ∃ d, ∃ (I : Fin d → Set α), (∀ i, (I i).OrdConnected) ∧ C = ⋃ i, I i := by
    rcases hC with ⟨m, -, I, hI, hEq⟩
    exact ⟨m, I, hI, hEq⟩
  let d := Nat.find hex
  have hd_spec : ∃ (I : Fin d → Set α), (∀ i, (I i).OrdConnected) ∧ C = ⋃ i, I i :=
    Nat.find_spec hex
  have hd_le : d ≤ c := by
    rcases hC with ⟨m, hmc, I, hI, hEq⟩
    exact le_trans (Nat.find_min' hex ⟨I, hI, hEq⟩) hmc
  obtain ⟨I, hI, hEq⟩ := hd_spec
  refine ⟨d, hd_le, I, hI, ?_, hEq⟩
  intro p q hpq
  dsimp only [Function.onFun]
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hinter : (I p ∩ I q).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨I', hI', hEq'⟩ := exists_smaller_of_intersecting hI hpq hinter
  have hd_pos : 0 < d := Fin.pos p
  have hlt : d - 1 < d := Nat.sub_lt hd_pos Nat.one_pos
  exact Nat.find_min hex hlt ⟨I', hI', hEq.trans hEq'⟩

/-- Subtracting a single order-connected set `D` from a union of at most `c` intervals yields a
union of at most `c + 1` intervals. -/
theorem isUnionOfAtMostIntervals_sdiff_of_ordConnected {c : ℕ} {C D : Set α}
    (hC : IsUnionOfAtMostIntervals c C) (hD : D.OrdConnected) :
    IsUnionOfAtMostIntervals (c + 1) (C \ D) := by
  classical
  by_cases hDne : D.Nonempty
  · obtain ⟨d, hdc, I, hI, hdisj, rfl⟩ := exists_pairwiseDisjoint_intervals hC
    have hdiff : (⋃ i, I i) \ D = ⋃ i ∈ (Finset.univ : Finset (Fin d)), (I i \ D) := by
      ext x
      simp
    rw [hdiff]
    let k : Fin d → ℕ := fun i ↦ if D ⊆ I i then 2 else 1
    have hpieces : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        IsUnionOfAtMostIntervals (k i) (I i \ D) := by
      intro i _
      dsimp [k]
      split_ifs with hsub
      · exact isUnionOfAtMostIntervals_two_sdiff_of_ordConnected (hI i) hD
      · exact isUnionOfAtMostIntervals_of_ordConnected
          (ordConnected_sdiff_of_not_subset (hI i) hD hsub)
    have hunion := isUnionOfAtMostIntervals_biUnion_finset Finset.univ k (fun i ↦ I i \ D) hpieces
    refine hunion.mono ?_
    have hcard_sub : (Finset.univ.filter (fun i : Fin d ↦ D ⊆ I i)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      by_contra hij
      obtain ⟨w, hwD⟩ := hDne
      exact Set.disjoint_left.mp (hdisj hij) (hi.2 hwD) (hj.2 hwD)
    have hsum : ∑ i : Fin d, k i = d + (Finset.univ.filter (fun i : Fin d ↦ D ⊆ I i)).card := by
      have hsplit : ∀ i : Fin d, k i = 1 + if D ⊆ I i then 1 else 0 := by
        intro i
        dsimp [k]
        split_ifs <;> rfl
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Nat.nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, Nat.nsmul_eq_mul, mul_one]
    omega
  · rw [not_nonempty_iff_eq_empty.mp hDne, sdiff_empty]
    exact hC.mono (Nat.le_succ c)

/-- If `A` is a union of at most `a` intervals and `B` is a union of at most `b` intervals, then
`A \ B` is a union of at most `a + b` intervals. -/
theorem isUnionOfAtMostIntervals_sdiff {a b : ℕ} {A B : Set α}
    (hA : IsUnionOfAtMostIntervals a A) (hB : IsUnionOfAtMostIntervals b B) :
    IsUnionOfAtMostIntervals (a + b) (A \ B) := by
  rcases hB with ⟨m, hmb, J, hJ, rfl⟩
  suffices h : ∀ (n : ℕ) (K : Fin n → Set α), (∀ i, (K i).OrdConnected) →
      IsUnionOfAtMostIntervals (a + n) (A \ ⋃ i, K i) from
    (h m J hJ).mono (Nat.add_le_add_left hmb a)
  intro n
  induction n with
  | zero =>
    intro K _
    have hEq : A \ ⋃ i : Fin 0, K i = A := by simp
    rw [hEq, Nat.add_zero]
    exact hA
  | succ n ih =>
    intro K hK
    have hEq : A \ ⋃ i : Fin (n + 1), K i =
        (A \ ⋃ i : Fin n, K i.castSucc) \ K (Fin.last n) := by
      ext x
      simp only [mem_sdiff, mem_iUnion, not_exists]
      constructor
      · rintro ⟨hxA, hnot⟩
        exact ⟨⟨hxA, fun i ↦ hnot i.castSucc⟩, hnot (Fin.last n)⟩
      · rintro ⟨⟨hxA, hnot⟩, hlast⟩
        refine ⟨hxA, fun i ↦ ?_⟩
        refine Fin.lastCases hlast hnot i
    rw [hEq, ← Nat.add_assoc]
    exact isUnionOfAtMostIntervals_sdiff_of_ordConnected
      (ih (fun i ↦ K i.castSucc) (fun i ↦ hK i.castSucc)) (hK (Fin.last n))

end LinearOrder

section ShiftsAndNatInt

/-- Translating an order-connected set of natural numbers by `+ c` preserves order-connectedness. -/
private lemma ordConnected_image_add_left_nat {S : Set ℕ} (hS : S.OrdConnected) (c : ℕ) :
    ((c + ·) '' S).OrdConnected := by
  rw [ordConnected_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ z hz
  have hxz : c + x ≤ z := hz.1
  have hzy : z ≤ c + y := hz.2
  refine ⟨z - c, hS.out hx hy ⟨by omega, by omega⟩, by dsimp only; omega⟩

/-- Translating a union of at most `k` intervals in `ℕ` by `(c + ·)` yields a union of at most `k`
intervals. -/
theorem IsUnionOfAtMostIntervals.image_add_left_nat {k : ℕ} {S : Set ℕ}
    (hS : IsUnionOfAtMostIntervals k S) (c : ℕ) :
    IsUnionOfAtMostIntervals k ((c + ·) '' S) := by
  rcases hS with ⟨m, hmk, I, hI, rfl⟩
  refine ⟨m, hmk, fun i ↦ (c + ·) '' I i, fun i ↦ ordConnected_image_add_left_nat (hI i) c, ?_⟩
  rw [Set.image_iUnion]

/-- Translating a union of at most `k` intervals in `ℕ` by `(· + c)` yields a union of at most `k`
intervals. -/
theorem IsUnionOfAtMostIntervals.image_add_right_nat {k : ℕ} {S : Set ℕ}
    (hS : IsUnionOfAtMostIntervals k S) (c : ℕ) :
    IsUnionOfAtMostIntervals k ((· + c) '' S) := by
  have hEq : (· + c) '' S = (c + ·) '' S := by
    ext x
    simp [add_comm]
  rw [hEq]
  exact hS.image_add_left_nat c

/-- Translating an order-connected set of integers by `(c + ·)` preserves order-connectedness. -/
private lemma ordConnected_image_add_left_int {S : Set ℤ} (hS : S.OrdConnected) (c : ℤ) :
    ((c + ·) '' S).OrdConnected := by
  rw [ordConnected_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ z hz
  have hxz : c + x ≤ z := hz.1
  have hzy : z ≤ c + y := hz.2
  refine ⟨z - c, hS.out hx hy ⟨by omega, by omega⟩, by dsimp only; omega⟩

/-- Translating a union of at most `k` intervals in `ℤ` by `(c + ·)` yields a union of at most `k`
intervals. -/
theorem IsUnionOfAtMostIntervals.image_add_left_int {k : ℕ} {S : Set ℤ}
    (hS : IsUnionOfAtMostIntervals k S) (c : ℤ) :
    IsUnionOfAtMostIntervals k ((c + ·) '' S) := by
  rcases hS with ⟨m, hmk, I, hI, rfl⟩
  refine ⟨m, hmk, fun i ↦ (c + ·) '' I i, fun i ↦ ordConnected_image_add_left_int (hI i) c, ?_⟩
  rw [Set.image_iUnion]

/-- Translating a union of at most `k` intervals in `ℤ` by `(· + c)` yields a union of at most `k`
intervals. -/
theorem IsUnionOfAtMostIntervals.image_add_right_int {k : ℕ} {S : Set ℤ}
    (hS : IsUnionOfAtMostIntervals k S) (c : ℤ) :
    IsUnionOfAtMostIntervals k ((· + c) '' S) := by
  have hEq : (· + c) '' S = (c + ·) '' S := by
    ext x
    simp [add_comm]
  rw [hEq]
  exact hS.image_add_left_int c

/-- A subset `S : Set ℕ` is order-connected if and only if its image `(Nat.cast '' S : Set ℤ)` in
`ℤ` is order-connected. -/
private lemma ordConnected_nat_iff_int {S : Set ℕ} :
    S.OrdConnected ↔ ((Nat.cast : ℕ → ℤ) '' S).OrdConnected := by
  constructor
  · intro hS
    rw [ordConnected_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy z hz
    have hz0 : 0 ≤ z := le_trans (Int.natCast_nonneg x) hz.1
    refine ⟨z.toNat, hS.out hx hy ⟨?_, ?_⟩, Int.toNat_of_nonneg hz0⟩
    · have := hz.1
      omega
    · have := hz.2
      omega
  · intro hZ
    rw [ordConnected_iff]
    intro x hx y hy hxy z hz
    have hmem : (z : ℤ) ∈ (Nat.cast : ℕ → ℤ) '' S :=
      hZ.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨Int.ofNat_le.mpr hz.1, Int.ofNat_le.mpr hz.2⟩
    rcases hmem with ⟨w, hw, hzw⟩
    exact Nat.cast_injective hzw ▸ hw

/-- A subset `S : Set ℕ` is a union of at most `k` intervals in `ℕ` if and only if its image
`(Nat.cast '' S : Set ℤ)` is a union of at most `k` intervals in `ℤ`. -/
theorem isUnionOfAtMostIntervals_nat_iff_int {k : ℕ} {S : Set ℕ} :
    IsUnionOfAtMostIntervals k S ↔
      IsUnionOfAtMostIntervals k ((Nat.cast : ℕ → ℤ) '' S) := by
  constructor
  · rintro ⟨m, hmk, I, hI, rfl⟩
    refine ⟨m, hmk, fun i ↦ (Nat.cast : ℕ → ℤ) '' I i,
      fun i ↦ ordConnected_nat_iff_int.mp (hI i), ?_⟩
    rw [Set.image_iUnion]
  · rintro ⟨m, hmk, I, hI, hEq⟩
    refine ⟨m, hmk, fun i ↦ (Nat.cast : ℕ → ℤ) ⁻¹' I i,
      fun i ↦ (hI i).preimage_mono Nat.mono_cast, ?_⟩
    ext n
    simp only [mem_iUnion, mem_preimage]
    have hiff : n ∈ S ↔ (n : ℤ) ∈ (Nat.cast : ℕ → ℤ) '' S := by
      simp
    rw [hiff, hEq, mem_iUnion]

/-- Every nonempty finite order-connected subset of `ℕ` is a closed interval `Set.Icc a b` for
some `a ≤ b`. -/
theorem ordConnected_nat_eq_Icc_of_finite_nonempty {I : Set ℕ}
    (hI : I.OrdConnected) (hfin : I.Finite) (hne : I.Nonempty) :
    ∃ a b : ℕ, a ≤ b ∧ I = Set.Icc a b := by
  have hbdd : BddAbove I := hfin.bddAbove
  have hEq : I = Set.Icc (sInf I) (sSup I) :=
    (hne.ordConnected_iff_of_bdd (OrderBot.bddBelow I) hbdd).mp hI
  refine ⟨sInf I, sSup I, ?_, hEq⟩
  exact csInf_le_csSup hne (OrderBot.bddBelow I) hbdd

/-- An order-connected subset `I : Set ℕ` is infinite if and only if it contains a ray `Set.Ici a`
for some `a : ℕ`. -/
theorem ordConnected_nat_infinite_iff {I : Set ℕ} (hI : I.OrdConnected) :
    I.Infinite ↔ ∃ a : ℕ, Set.Ici a ⊆ I := by
  constructor
  · intro hinf
    have hne : I.Nonempty := hinf.nonempty
    obtain ⟨a, ha⟩ := hne
    refine ⟨a, fun n hn ↦ ?_⟩
    have hunbdd : ¬ BddAbove I := fun hbdd ↦ hinf ((OrderBot.bddBelow I).finite_of_bddAbove hbdd)
    rw [not_bddAbove_iff] at hunbdd
    obtain ⟨b, hbI, hnb⟩ := hunbdd n
    exact hI.out ha hbI ⟨hn, hnb.le⟩
  · rintro ⟨a, ha⟩
    exact (Set.Ici_infinite a).mono ha

/-- Every union of at most `k` intervals in `ℕ` is either finite or contains all sufficiently large
natural numbers. -/
theorem isUnionOfAtMostIntervals_nat_finite_or_eventually {k : ℕ} {S : Set ℕ}
    (hS : IsUnionOfAtMostIntervals k S) :
    S.Finite ∨ ∃ N : ℕ, ∀ n ≥ N, n ∈ S := by
  rcases hS with ⟨m, -, I, hI, rfl⟩
  by_cases hall : ∀ i : Fin m, (I i).Finite
  · exact Or.inl (Set.finite_iUnion hall)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    obtain ⟨N, hN⟩ := (ordConnected_nat_infinite_iff (hI i)).mp hi
    exact Or.inr ⟨N, fun n hn ↦ Set.mem_iUnion.mpr ⟨i, hN hn⟩⟩

/-- Every subset of `({0, 1} : Set ℕ)` is order-connected. -/
theorem ordConnected_nat_of_subset_pair {S : Set ℕ} (hS : S ⊆ ({0, 1} : Set ℕ)) :
    S.OrdConnected := by
  rw [ordConnected_iff]
  intro x hx y hy hxy z hz
  have hx' := hS hx
  have hy' := hS hy
  simp only [mem_insert_iff, mem_singleton_iff] at hx' hy'
  have hxz : x ≤ z := hz.1
  have hzy : z ≤ y := hz.2
  have hcases : z = x ∨ z = y := by omega
  rcases hcases with rfl | rfl
  · exact hx
  · exact hy

end ShiftsAndNatInt

section Witnesses

/-- The two-point set `({0, 2} : Set ℕ)` is a union of at most `2` intervals. -/
theorem isUnionOfAtMostIntervals_two_pair_zero_two :
    IsUnionOfAtMostIntervals 2 ({0, 2} : Set ℕ) := by
  have h : ({0, 2} : Set ℕ) = ({0} : Set ℕ) ∪ ({2} : Set ℕ) := by
    ext x
    simp [or_comm]
  rw [h]
  exact (isUnionOfAtMostIntervals_of_ordConnected ordConnected_singleton).union
    (isUnionOfAtMostIntervals_of_ordConnected ordConnected_singleton)

/-- The two-point set `({0, 2} : Set ℕ)` is not a union of at most `1` interval. -/
theorem not_isUnionOfAtMostIntervals_one_pair_zero_two :
    ¬ IsUnionOfAtMostIntervals 1 ({0, 2} : Set ℕ) := by
  rw [isUnionOfAtMostIntervals_one_iff]
  intro h
  have h0 : (0 : ℕ) ∈ ({0, 2} : Set ℕ) := by simp
  have h2 : (2 : ℕ) ∈ ({0, 2} : Set ℕ) := by simp
  have h1 : (1 : ℕ) ∈ ({0, 2} : Set ℕ) :=
    h.out h0 h2 ⟨by omega, by omega⟩
  simp at h1

/-- Sharpness witness for `isUnionOfAtMostIntervals_sdiff`: subtracting `{1}` from `Set.Icc 0 2`
yields `{0, 2}`, which is a union of at most `2 = 1 + 1` intervals and not of `1` interval. -/
theorem sdiff_Icc_zero_two_singleton_one_witness :
    IsUnionOfAtMostIntervals 2 (Set.Icc (0 : ℕ) 2 \ {1}) ∧
      ¬ IsUnionOfAtMostIntervals 1 (Set.Icc (0 : ℕ) 2 \ {1}) := by
  have hEq : Set.Icc (0 : ℕ) 2 \ {1} = ({0, 2} : Set ℕ) := by
    ext x
    simp only [mem_sdiff, mem_Icc, mem_singleton_iff, mem_insert_iff]
    omega
  rw [hEq]
  exact ⟨isUnionOfAtMostIntervals_two_pair_zero_two,
    not_isUnionOfAtMostIntervals_one_pair_zero_two⟩

end Witnesses

end Papers.arxiv_2401_10847
