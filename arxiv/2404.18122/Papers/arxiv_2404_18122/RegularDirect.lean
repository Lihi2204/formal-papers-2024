module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ashley Clayton, Catherine Reilly, and Nik Ruškuc, "A characterisation of semigroups with only
countably many subdirect products with Z", arXiv:2404.18122 (v1, 2024-04-28),
https://arxiv.org/abs/2404.18122. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Semigroup.FiniteStructure
public import PaperLib.GroupTheory.Semigroup.Subdirect
public import PaperLib.NumberTheory.NumericalSemigroup.IntSubsemigroup

import Mathlib.Order.Int.LeastGreatest

/-!
# Subdirect Products with $\mathbb{Z}$ for Regular Semigroups

This module formalizes the direct implication for finite regular semigroups: every subdirect
product of `Multiplicative ℤ × S` is finitely generated (`IsMulFG`) when `S` is finite and
regular, and consequently `Multiplicative ℤ × S` has only countably many subdirect products.
It also develops the reusable generalization to arbitrary subsemigroups of `Multiplicative ℤ × S`
when `S` is a finite union of groups (`Semigroup.IsUnionOfGroups S`).

## Main declarations

- `Papers.arxiv_2404_18122.fiber`, `Papers.arxiv_2404_18122.fiber_def`,
  `Papers.arxiv_2404_18122.mem_fiber_iff`,
  `Papers.arxiv_2404_18122.fiber_nonempty_of_isSubdirectProduct`,
  `Papers.arxiv_2404_18122.add_mem_fiber_of_mul_eq`,
  `Papers.arxiv_2404_18122.fiber_add_subset_of_mul_eq`,
  `Papers.arxiv_2404_18122.eq_biUnion_fiber_prod_singleton`,
  `Papers.arxiv_2404_18122.fiberAddSubsemigroup`,
  `Papers.arxiv_2404_18122.fiberAddSubsemigroup_def`,
  `Papers.arxiv_2404_18122.mem_fiberAddSubsemigroup_iff`: fiber decomposition of
  subsemigroups of `Multiplicative ℤ × S` and additive subsemigroup structure at idempotents.
- `Papers.arxiv_2404_18122.fiber_addSubsemigroup_classification_of_nonempty`,
  `Papers.arxiv_2404_18122.fiber_addSubsemigroup_classification`,
  `Papers.arxiv_2404_18122.fiber_four_cases_of_nonempty`,
  `Papers.arxiv_2404_18122.fiber_four_cases_of_isSubdirectProduct`,
  `Papers.arxiv_2404_18122.isAddFG_fiberAddSubsemigroup`: four-way classification and finite
  generation of idempotent fibers.
- `Papers.arxiv_2404_18122.fiberPairCase`,
  `Papers.arxiv_2404_18122.fiberPairCase_def`,
  `Papers.arxiv_2404_18122.exists_fiberPairCase_of_mul_eq`,
  `Papers.arxiv_2404_18122.exists_fiber_cases_of_isSemigroupInverse`,
  `Papers.arxiv_2404_18122.exists_fiber_four_cases_of_isSemigroupInverse`,
  `Papers.arxiv_2404_18122.finite_fiber_sdiff_add_fiber_of_fiberPairCase`,
  `Papers.arxiv_2404_18122.exists_finite_fiber_sdiff_add_fiber_of_mul_eq`,
  `Papers.arxiv_2404_18122.finite_fiber_sdiff_add_fiber`: paired fiber classification for
  regular elements and cofiniteness of `fiber T x \ (r + fiber T (x * y))`.
- `Papers.arxiv_2404_18122.exists_finset_fiber_subset_closure_of_mul_eq`,
  `Papers.arxiv_2404_18122.exists_finset_fiber_subset_closure`,
  `Papers.arxiv_2404_18122.isMulFG_of_forall_exists_finset_fiber_subset_closure`,
  `Papers.arxiv_2404_18122.isMulFG_of_isSubdirectProduct_of_isRegular`,
  `Papers.arxiv_2404_18122.countable_setOf_isSubdirectProduct_of_isRegular`: finite generation
  and countability of subdirect products in `Multiplicative ℤ × S` for finite regular `S`.
- `Papers.arxiv_2404_18122.isMulFG_of_isUnionOfGroups`,
  `Papers.arxiv_2404_18122.countable_subsemigroup_of_isUnionOfGroups`: finite generation and
  countability of all subsemigroups of `Multiplicative ℤ × S` for a finite union of groups `S`.
- `Papers.arxiv_2404_18122.paritySubdirect`,
  `Papers.arxiv_2404_18122.isSubdirectProduct_paritySubdirect`,
  `Papers.arxiv_2404_18122.paritySubdirect_ne_top`,
  `Papers.arxiv_2404_18122.isMulFG_paritySubdirect`,
  `Papers.arxiv_2404_18122.fiber_paritySubdirect_one_eq`,
  `Papers.arxiv_2404_18122.fiber_paritySubdirect_one_case`,
  `Papers.arxiv_2404_18122.countable_setOf_isSubdirectProduct_multiplicative_zmod_two`,
  `Papers.arxiv_2404_18122.countable_subsemigroup_multiplicative_zmod_two`,
  `Papers.arxiv_2404_18122.nonnegEvenSub`,
  `Papers.arxiv_2404_18122.isMulFG_nonnegEvenSub`,
  `Papers.arxiv_2404_18122.zeroOneBandSubdirect`,
  `Papers.arxiv_2404_18122.isSubdirectProduct_zeroOneBandSubdirect`,
  `Papers.arxiv_2404_18122.isMulFG_zeroOneBandSubdirect`: concrete witnesses on
  `Multiplicative (ZMod 2)` and `WithZero Unit`.

## Source correspondence

- `main.tex` (`arXiv:2404.18122v1`):
  - Section `\label{sec:Sreg}`: `fiber`, `fiberAddSubsemigroup`, `fiberPairCase`
  - Lemma `\label{la:Te}`: `fiber_addSubsemigroup_classification`,
    `fiber_four_cases_of_isSubdirectProduct`, `isAddFG_fiberAddSubsemigroup`
  - Lemma `\label{la:Tx}`: `exists_fiber_cases_of_isSemigroupInverse`,
    `exists_fiber_four_cases_of_isSemigroupInverse`
  - Lemma `\label{la:finF}`: `finite_fiber_sdiff_add_fiber`
  - Lemma `\label{la:finA}`: `exists_finset_fiber_subset_closure`
  - Theorem `\label{th:fg}`: `isMulFG_of_isSubdirectProduct_of_isRegular`
  - Corollary `\label{co:1imp2}`: `countable_setOf_isSubdirectProduct_of_isRegular`
  - Reusable helper for Corollary `\label{co:subs}`: `isMulFG_of_isUnionOfGroups`,
    `countable_subsemigroup_of_isUnionOfGroups`
-/

@[expose] public section

namespace AddSubsemigroup

/-- The four mutually exclusive classification predicates for nonempty additive subsemigroups of
`ℤ`: `0` for `{0}`, `1` for `dℤ` (`d > 0`), `2` for cofinite subsemigroups of `dℕ` (`d > 0`),
and `3` for cofinite subsemigroups of `-dℕ` (`d > 0`). -/
def intClassificationCase (A : AddSubsemigroup ℤ) : Fin 4 → Prop
  | 0 => (A : Set ℤ) = {0}
  | 1 => ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) = Set.range (fun n : ℤ ↦ (d : ℤ) * n)
  | 2 => ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
      (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ (A : Set ℤ)).Finite
  | 3 => ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
      (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ (A : Set ℤ)).Finite

private theorem intClassificationCase_zero (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 0 ↔ (A : Set ℤ) = {0} :=
  Iff.rfl

private theorem intClassificationCase_one (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 1 ↔
      ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) = Set.range (fun n : ℤ ↦ (d : ℤ) * n) :=
  Iff.rfl

private theorem intClassificationCase_two (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 2 ↔
      ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ (A : Set ℤ)).Finite :=
  Iff.rfl

private theorem intClassificationCase_three (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 3 ↔
      ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
        (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ (A : Set ℤ)).Finite :=
  Iff.rfl

private theorem exists_mem_ne_zero_of_cofinite_range {A : AddSubsemigroup ℤ} {f : ℕ → ℤ}
    (hf : Function.Injective f) (hfin : (Set.range f \ (A : Set ℤ)).Finite) :
    ∃ x ∈ A, x ∈ Set.range f ∧ x ≠ 0 := by
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf
  have hS : ((Set.range f \ (A : Set ℤ)) ∪ {0}).Finite := hfin.union (Set.finite_singleton 0)
  obtain ⟨x, hx⟩ := (hinf.sdiff hS).nonempty
  rw [Set.mem_sdiff, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, not_or] at hx
  refine ⟨x, ?_, hx.1, hx.2.2⟩
  by_contra hxA
  exact hx.2.1 ⟨hx.1, hxA⟩

private theorem int_nonneg_exists_cofinite_range {A : AddSubsemigroup ℤ}
    (hpos : ∃ a ∈ A, 0 < a) (hnonneg : ∀ x ∈ A, 0 ≤ x) :
    ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
      (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ (A : Set ℤ)).Finite := by
  let ofNatHom : ℕ →ₙ+ ℤ := ⟨Nat.cast, Nat.cast_add⟩
  let A_nat : AddSubsemigroup ℕ := A.comap ofNatHom
  have hpos_nat : ∃ a ∈ A_nat, 0 < a := by
    rcases hpos with ⟨a, ha, ha0⟩
    refine ⟨a.toNat, ?_, Int.lt_toNat.mpr ha0⟩
    change (a.toNat : ℤ) ∈ A
    rwa [Int.toNat_of_nonneg ha0.le]
  obtain ⟨hd, hsub, hfin⟩ := nat_cofinite_in_setGcd_mul hpos_nat
  refine ⟨Nat.setGcd (A_nat : Set ℕ), hd, ?_, ?_⟩
  · intro x hx
    have hx0 : 0 ≤ x := hnonneg x hx
    have hxnat : x.toNat ∈ A_nat := by
      change (x.toNat : ℤ) ∈ A
      rwa [Int.toNat_of_nonneg hx0]
    obtain ⟨n, hn⟩ := hsub hxnat
    refine ⟨n, ?_⟩
    rw [← Int.toNat_of_nonneg hx0, ← hn, Nat.cast_mul]
  · refine (hfin.image Nat.cast).subset ?_
    rintro x ⟨⟨n, rfl⟩, hxA⟩
    refine ⟨Nat.setGcd (A_nat : Set ℕ) * n, ⟨⟨n, rfl⟩, ?_⟩, by push_cast; rfl⟩
    intro hmem
    change ((Nat.setGcd (A_nat : Set ℕ) * n : ℕ) : ℤ) ∈ A at hmem
    push_cast at hmem
    exact hxA hmem

private theorem int_nonpos_exists_cofinite_range {A : AddSubsemigroup ℤ}
    (hneg : ∃ b ∈ A, b < 0) (hnonpos : ∀ x ∈ A, x ≤ 0) :
    ∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
      (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ (A : Set ℤ)).Finite := by
  let negHom : ℤ →ₙ+ ℤ := ⟨Neg.neg, neg_add⟩
  let B : AddSubsemigroup ℤ := A.comap negHom
  have hposB : ∃ a ∈ B, 0 < a := by
    rcases hneg with ⟨b, hb, hb0⟩
    exact ⟨-b, by simpa [B, negHom] using hb, neg_pos.mpr hb0⟩
  have hnonnegB : ∀ y ∈ B, 0 ≤ y := by
    intro y hy
    have hy' : -y ∈ A := hy
    linarith [hnonpos (-y) hy']
  obtain ⟨d, hd, hsub, hfin⟩ := int_nonneg_exists_cofinite_range hposB hnonnegB
  refine ⟨d, hd, ?_, ?_⟩
  · intro x hx
    have hxB : -x ∈ B := by simpa [B, negHom] using hx
    obtain ⟨n, hn⟩ := hsub hxB
    exact ⟨n, by linarith⟩
  · refine (hfin.image Neg.neg).subset ?_
    rintro x ⟨⟨n, rfl⟩, hxA⟩
    refine ⟨(d : ℤ) * n, ⟨⟨n, rfl⟩, ?_⟩, rfl⟩
    intro hmem
    have hmem' : -((d : ℤ) * n) ∈ A := hmem
    exact hxA hmem'

private theorem intClassificationCase_zero_iff (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 0 ↔ (A : Set ℤ).Nonempty ∧ ∀ x ∈ A, x = 0 := by
  rw [intClassificationCase_zero]
  constructor
  · intro hA
    refine ⟨⟨0, by rw [hA]; exact Set.mem_singleton 0⟩, fun x hx ↦ ?_⟩
    rw [← SetLike.mem_coe, hA, Set.mem_singleton_iff] at hx
    exact hx
  · rintro ⟨⟨a, ha⟩, hzero⟩
    ext x
    constructor
    · intro hx
      exact Set.mem_singleton_iff.mpr (hzero x hx)
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hzero a ha ▸ ha

private theorem intClassificationCase_one_iff (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 1 ↔ (∃ a ∈ A, 0 < a) ∧ (∃ b ∈ A, b < 0) := by
  rw [intClassificationCase_one]
  constructor
  · rintro ⟨d, hd, hA⟩
    have hpos : (d : ℤ) ∈ A := by
      rw [← SetLike.mem_coe, hA]
      exact ⟨1, by ring⟩
    have hneg : -(d : ℤ) ∈ A := by
      rw [← SetLike.mem_coe, hA]
      exact ⟨-1, by ring⟩
    exact ⟨⟨d, hpos, by omega⟩, ⟨-(d : ℤ), hneg, by omega⟩⟩
  · rintro ⟨⟨a, ha, ha0⟩, ⟨b, hb, hb0⟩⟩
    exact eq_range_int_mul_of_pos_of_neg ha ha0 hb hb0

private theorem intClassificationCase_two_iff (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 2 ↔ (∃ a ∈ A, 0 < a) ∧ (∀ x ∈ A, 0 ≤ x) := by
  rw [intClassificationCase_two]
  constructor
  · rintro ⟨d, hd, hsub, hfin⟩
    have hinj : Function.Injective (fun n : ℕ ↦ (d : ℤ) * n) := by
      intro m n hmn
      have hd0 : (d : ℤ) ≠ 0 := by omega
      exact Int.natCast_inj.mp (mul_left_cancel₀ hd0 hmn)
    obtain ⟨a, haA, ⟨n, rfl⟩, hane⟩ := exists_mem_ne_zero_of_cofinite_range hinj hfin
    refine ⟨⟨(d : ℤ) * n, haA, ?_⟩, fun x hx ↦ ?_⟩
    · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hane (by simp [h])
      positivity
    · obtain ⟨k, rfl⟩ := hsub hx
      positivity
  · rintro ⟨hpos, hnonneg⟩
    exact int_nonneg_exists_cofinite_range hpos hnonneg

private theorem intClassificationCase_three_iff (A : AddSubsemigroup ℤ) :
    A.intClassificationCase 3 ↔ (∀ x ∈ A, x ≤ 0) ∧ (∃ b ∈ A, b < 0) := by
  rw [intClassificationCase_three]
  constructor
  · rintro ⟨d, hd, hsub, hfin⟩
    have hinj : Function.Injective (fun n : ℕ ↦ -((d : ℤ) * n)) := by
      intro m n hmn
      have hd0 : (d : ℤ) ≠ 0 := by omega
      exact Int.natCast_inj.mp (mul_left_cancel₀ hd0 (neg_inj.mp hmn))
    obtain ⟨b, hbA, ⟨n, rfl⟩, hbne⟩ := exists_mem_ne_zero_of_cofinite_range hinj hfin
    refine ⟨fun x hx ↦ ?_, ⟨-((d : ℤ) * n), hbA, ?_⟩⟩
    · obtain ⟨k, rfl⟩ := hsub hx
      have hnonneg : 0 ≤ (d : ℤ) * k := by positivity
      dsimp only
      omega
    · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h ↦ hbne (by simp [h])
      have hpos_dn : 0 < (d : ℤ) * n := by positivity
      omega
  · rintro ⟨hnonpos, hneg⟩
    exact int_nonpos_exists_cofinite_range hneg hnonpos

private theorem int_four_cases (A : AddSubsemigroup ℤ) (hA : (A : Set ℤ).Nonempty) :
    (A : Set ℤ) = {0} ∨
      (∃ d : ℕ, 0 < d ∧ (A : Set ℤ) = Set.range (fun n : ℤ ↦ (d : ℤ) * n)) ∨
      (∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ (A : Set ℤ)).Finite) ∨
      (∃ d : ℕ, 0 < d ∧ (A : Set ℤ) ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
        (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ (A : Set ℤ)).Finite) := by
  by_cases hpos : ∃ a ∈ A, 0 < a <;> by_cases hneg : ∃ b ∈ A, b < 0
  · exact Or.inr (Or.inl ((intClassificationCase_one_iff A).mpr ⟨hpos, hneg⟩))
  · push Not at hneg
    exact Or.inr (Or.inr (Or.inl ((intClassificationCase_two_iff A).mpr ⟨hpos, hneg⟩)))
  · push Not at hpos
    exact Or.inr (Or.inr (Or.inr ((intClassificationCase_three_iff A).mpr ⟨hpos, hneg⟩)))
  · push Not at hpos hneg
    have hzero : ∀ x ∈ A, x = 0 := fun x hx ↦ le_antisymm (hpos x hx) (hneg x hx)
    exact Or.inl ((intClassificationCase_zero_iff A).mpr ⟨hA, hzero⟩)

private theorem int_classification_ne_of_lt {A : AddSubsemigroup ℤ} {i j : Fin 4}
    (hi : A.intClassificationCase i) (hj : A.intClassificationCase j) (hij : i < j) : False := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · change A.intClassificationCase 0 at hi; change A.intClassificationCase 1 at hj
    rw [intClassificationCase_zero_iff] at hi; rw [intClassificationCase_one_iff] at hj
    obtain ⟨⟨a, ha, ha0⟩, _⟩ := hj; have := hi.2 a ha; omega
  · change A.intClassificationCase 0 at hi; change A.intClassificationCase 2 at hj
    rw [intClassificationCase_zero_iff] at hi; rw [intClassificationCase_two_iff] at hj
    obtain ⟨⟨a, ha, ha0⟩, _⟩ := hj; have := hi.2 a ha; omega
  · change A.intClassificationCase 0 at hi; change A.intClassificationCase 3 at hj
    rw [intClassificationCase_zero_iff] at hi; rw [intClassificationCase_three_iff] at hj
    obtain ⟨_, ⟨b, hb, hb0⟩⟩ := hj; have := hi.2 b hb; omega
  · change A.intClassificationCase 1 at hi; change A.intClassificationCase 2 at hj
    rw [intClassificationCase_one_iff] at hi; rw [intClassificationCase_two_iff] at hj
    obtain ⟨_, ⟨b, hb, hb0⟩⟩ := hi; have := hj.2 b hb; omega
  · change A.intClassificationCase 1 at hi; change A.intClassificationCase 3 at hj
    rw [intClassificationCase_one_iff] at hi; rw [intClassificationCase_three_iff] at hj
    obtain ⟨⟨a, ha, ha0⟩, _⟩ := hi; have := hj.1 a ha; omega
  · change A.intClassificationCase 2 at hi; change A.intClassificationCase 3 at hj
    rw [intClassificationCase_two_iff] at hi; rw [intClassificationCase_three_iff] at hj
    obtain ⟨⟨a, ha, ha0⟩, _⟩ := hi; have := hj.1 a ha; omega

private theorem int_classification_unique {A : AddSubsemigroup ℤ} {i j : Fin 4}
    (hi : A.intClassificationCase i) (hj : A.intClassificationCase j) : i = j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact False.elim (int_classification_ne_of_lt hi hj hij)
  · rfl
  · exact False.elim (int_classification_ne_of_lt hj hi hij)

private theorem int_classification (A : AddSubsemigroup ℤ) (hA : (A : Set ℤ).Nonempty) :
    ∃! i : Fin 4, A.intClassificationCase i := by
  have hcases : ∃ i : Fin 4, A.intClassificationCase i := by
    rcases int_four_cases A hA with h0 | h1 | h2 | h3
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
  rcases hcases with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj ↦ int_classification_unique hj hi⟩

private theorem isAddFG_int_of_nonneg {A : AddSubsemigroup ℤ} (hnonneg : ∀ x ∈ A, 0 ≤ x) :
    IsAddFG A := by
  let ofNatHom : ℕ →ₙ+ ℤ := ⟨Nat.cast, Nat.cast_add⟩
  let A_nat : AddSubsemigroup ℕ := A.comap ofNatHom
  have hfg : IsAddFG A_nat := isAddFG_nat A_nat
  have hmap : A_nat.map ofNatHom = A := by
    ext x
    simp only [mem_map, ofNatHom]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact hn
    · intro hx
      refine ⟨x.toNat, ?_, Int.toNat_of_nonneg (hnonneg x hx)⟩
      change (x.toNat : ℤ) ∈ A
      rwa [Int.toNat_of_nonneg (hnonneg x hx)]
  rw [← hmap]
  infer_instance

private theorem isAddFG_int (A : AddSubsemigroup ℤ) : IsAddFG A := by
  by_cases hpos : ∃ a ∈ A, 0 < a <;> by_cases hneg : ∃ b ∈ A, b < 0
  · obtain ⟨a, ha, ha0⟩ := hpos
    obtain ⟨b, hb, hb0⟩ := hneg
    obtain ⟨d, _, hA⟩ := eq_range_int_mul_of_pos_of_neg ha ha0 hb hb0
    rw [isAddFG_iff]
    refine ⟨{(d : ℤ), -(d : ℤ)}, ?_⟩
    apply SetLike.coe_injective
    rw [Finset.coe_insert, Finset.coe_singleton, closure_pos_neg_eq_range_int_mul, hA]
  · push Not at hneg
    exact isAddFG_int_of_nonneg hneg
  · push Not at hpos
    let negHom : ℤ →ₙ+ ℤ := ⟨Neg.neg, neg_add⟩
    let B : AddSubsemigroup ℤ := A.comap negHom
    have hB : IsAddFG B := isAddFG_int_of_nonneg fun x hx ↦ by
      have hx' : -x ∈ A := hx
      linarith [hpos (-x) hx']
    have hmap : B.map negHom = A := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : -y ∈ A := hy
        exact hy'
      · intro hx
        refine ⟨-x, ?_, neg_neg x⟩
        change -(-x) ∈ A
        rwa [neg_neg]
    rw [← hmap]
    infer_instance
  · push Not at hpos hneg
    exact isAddFG_int_of_nonneg hneg

end AddSubsemigroup

namespace Papers.arxiv_2404_18122

/-! ### 1. Fibers of Subsemigroups of `Multiplicative ℤ × S` -/

section Fibers

variable {S : Type*} [Mul S]

/-- The integer fiber `T_x = {n ∈ ℤ | (ofAdd n, x) ∈ T}` above an element `x : S`. -/
def fiber (T : Subsemigroup (Multiplicative ℤ × S)) (x : S) : Set ℤ :=
  {n : ℤ | (Multiplicative.ofAdd n, x) ∈ T}

/-- Definitional unfolding of `Papers.arxiv_2404_18122.fiber`. -/
lemma fiber_def (T : Subsemigroup (Multiplicative ℤ × S)) (x : S) :
    fiber T x = {n : ℤ | (Multiplicative.ofAdd n, x) ∈ T} := rfl

/-- Membership characterization for `Papers.arxiv_2404_18122.fiber`. -/
@[simp, grind =]
theorem mem_fiber_iff {T : Subsemigroup (Multiplicative ℤ × S)} {x : S} {n : ℤ} :
    n ∈ fiber T x ↔ (Multiplicative.ofAdd n, x) ∈ T := Iff.rfl

/-- Every fiber of a subdirect product in `Multiplicative ℤ × S` is nonempty. -/
theorem fiber_nonempty_of_isSubdirectProduct {T : Subsemigroup (Multiplicative ℤ × S)}
    (hT : T.IsSubdirectProduct) (x : S) : (fiber T x).Nonempty := by
  obtain ⟨g, hg⟩ := hT.exists_fst x
  refine ⟨Multiplicative.toAdd g, ?_⟩
  simpa only [mem_fiber_iff, ofAdd_toAdd] using hg

/-- Multiplication in `S` induces addition of fiber elements: if `a * b = c`, `m ∈ fiber T a`,
and `n ∈ fiber T b`, then `m + n ∈ fiber T c`. -/
theorem add_mem_fiber_of_mul_eq {T : Subsemigroup (Multiplicative ℤ × S)} {a b c : S}
    (h : a * b = c) {m n : ℤ} (hm : m ∈ fiber T a) (hn : n ∈ fiber T b) :
    m + n ∈ fiber T c := by
  rw [mem_fiber_iff] at hm hn ⊢
  have hmul := T.mul_mem hm hn
  simpa only [Prod.mk_mul_mk, ← ofAdd_add, h] using hmul

open scoped Pointwise in
/-- Setwise fiber addition under multiplication in `S`: if `a * b = c`, then
`fiber T a + fiber T b ⊆ fiber T c`. -/
theorem fiber_add_subset_of_mul_eq (T : Subsemigroup (Multiplicative ℤ × S)) {a b c : S}
    (h : a * b = c) : fiber T a + fiber T b ⊆ fiber T c := by
  rintro k ⟨m, hm, n, hn, rfl⟩
  exact add_mem_fiber_of_mul_eq h hm hn

/-- Every subsemigroup `T ≤ Multiplicative ℤ × S` decomposes as the union of its fiber slices
`(Multiplicative.ofAdd ·, x) '' fiber T x`. -/
theorem eq_biUnion_fiber_prod_singleton (T : Subsemigroup (Multiplicative ℤ × S)) :
    (T : Set (Multiplicative ℤ × S)) =
      ⋃ x : S, (fun n : ℤ ↦ (Multiplicative.ofAdd n, x)) '' fiber T x := by
  ext ⟨g, x⟩
  simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_image, mem_fiber_iff]
  constructor
  · intro hx
    exact ⟨x, Multiplicative.toAdd g, by simpa only [ofAdd_toAdd] using hx,
      Prod.ext (ofAdd_toAdd g) rfl⟩
  · rintro ⟨y, n, hn, hgn⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hgn
    exact hn

/-- The fiber `fiber T e` at an idempotent `e : S`, viewed as an `AddSubsemigroup ℤ`. -/
def fiberAddSubsemigroup (T : Subsemigroup (Multiplicative ℤ × S)) (e : S)
    (he : IsIdempotentElem e) : AddSubsemigroup ℤ where
  carrier := fiber T e
  add_mem' hm hn := add_mem_fiber_of_mul_eq he.eq hm hn

/-- Definitional unfolding of `Papers.arxiv_2404_18122.fiberAddSubsemigroup`. -/
lemma fiberAddSubsemigroup_def (T : Subsemigroup (Multiplicative ℤ × S)) (e : S)
    (he : IsIdempotentElem e) :
    (fiberAddSubsemigroup T e he : Set ℤ) = fiber T e := rfl

/-- Membership characterization for `Papers.arxiv_2404_18122.fiberAddSubsemigroup`. -/
@[simp, grind =]
theorem mem_fiberAddSubsemigroup_iff {T : Subsemigroup (Multiplicative ℤ × S)} {e : S}
    {he : IsIdempotentElem e} {n : ℤ} :
    n ∈ fiberAddSubsemigroup T e he ↔ n ∈ fiber T e := Iff.rfl

end Fibers

/-! ### 2. Classification and Finite Generation of Idempotent Fibers -/

section IdempotentFibers

variable {S : Type*} [Mul S]

/-- Any nonempty idempotent fiber `fiberAddSubsemigroup T e he` satisfies precisely one of the
four integer subsemigroup classification cases. -/
theorem fiber_addSubsemigroup_classification_of_nonempty
    {T : Subsemigroup (Multiplicative ℤ × S)} {e : S} (he : IsIdempotentElem e)
    (hne : (fiber T e).Nonempty) :
    ∃! i : Fin 4, (fiberAddSubsemigroup T e he).intClassificationCase i :=
  AddSubsemigroup.int_classification (fiberAddSubsemigroup T e he)
    (by rwa [fiberAddSubsemigroup_def])

/-- Explicit four-way disjunction for any nonempty idempotent fiber `fiber T e`. -/
theorem fiber_four_cases_of_nonempty {T : Subsemigroup (Multiplicative ℤ × S)} {e : S}
    (he : IsIdempotentElem e) (hne : (fiber T e).Nonempty) :
    fiber T e = {0} ∨
      (∃ d : ℕ, 0 < d ∧ fiber T e = Set.range (fun n : ℤ ↦ (d : ℤ) * n)) ∨
      (∃ d : ℕ, 0 < d ∧ fiber T e ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ fiber T e).Finite) ∨
      (∃ d : ℕ, 0 < d ∧ fiber T e ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
        (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ fiber T e).Finite) := by
  simpa only [fiberAddSubsemigroup_def] using
    AddSubsemigroup.int_four_cases (fiberAddSubsemigroup T e he)
      (by rwa [fiberAddSubsemigroup_def])

/-- For a subdirect product `T` and idempotent `e : S`, `fiberAddSubsemigroup T e he` satisfies
precisely one of the four mutually exclusive integer subsemigroup classification cases. -/
theorem fiber_addSubsemigroup_classification {T : Subsemigroup (Multiplicative ℤ × S)}
    (hT : T.IsSubdirectProduct) {e : S} (he : IsIdempotentElem e) :
    ∃! i : Fin 4, (fiberAddSubsemigroup T e he).intClassificationCase i :=
  fiber_addSubsemigroup_classification_of_nonempty he (fiber_nonempty_of_isSubdirectProduct hT e)

/-- Explicit four-way disjunction for the idempotent fiber `fiber T e` of a subdirect product. -/
theorem fiber_four_cases_of_isSubdirectProduct {T : Subsemigroup (Multiplicative ℤ × S)}
    (hT : T.IsSubdirectProduct) {e : S} (he : IsIdempotentElem e) :
    fiber T e = {0} ∨
      (∃ d : ℕ, 0 < d ∧ fiber T e = Set.range (fun n : ℤ ↦ (d : ℤ) * n)) ∨
      (∃ d : ℕ, 0 < d ∧ fiber T e ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ fiber T e).Finite) ∨
      (∃ d : ℕ, 0 < d ∧ fiber T e ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
        (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ fiber T e).Finite) :=
  fiber_four_cases_of_nonempty he (fiber_nonempty_of_isSubdirectProduct hT e)

/-- Every idempotent fiber `fiberAddSubsemigroup T e he` is finitely generated. -/
theorem isAddFG_fiberAddSubsemigroup (T : Subsemigroup (Multiplicative ℤ × S)) (e : S)
    (he : IsIdempotentElem e) : IsAddFG (fiberAddSubsemigroup T e he) :=
  AddSubsemigroup.isAddFG_int (fiberAddSubsemigroup T e he)

end IdempotentFibers

/-! ### 3. Paired Fiber Classification and Cofiniteness -/

section PairedFibers

section MulBase

variable {S : Type*} [Mul S]

/-- The four mutually exclusive paired classification alternatives for `(fiber T e, fiber T x)`
anchored at `r : ℤ`. -/
def fiberPairCase (T : Subsemigroup (Multiplicative ℤ × S)) (e x : S) (r : ℤ) : Fin 4 → Prop
  | 0 => fiber T e = {0} ∧ fiber T x = {r}
  | 1 => ∃ d : ℕ, 0 < d ∧
      fiber T e = Set.range (fun n : ℤ ↦ (d : ℤ) * n) ∧
      fiber T x = Set.range (fun n : ℤ ↦ r + (d : ℤ) * n)
  | 2 => ∃ d : ℕ, 0 < d ∧
      fiber T e ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
      (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ fiber T e).Finite ∧
      fiber T x ⊆ Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) ∧
      (Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) \ fiber T x).Finite
  | 3 => ∃ d : ℕ, 0 < d ∧
      fiber T e ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
      (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ fiber T e).Finite ∧
      fiber T x ⊆ Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) ∧
      (Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) \ fiber T x).Finite

/-- Definitional unfolding of `Papers.arxiv_2404_18122.fiberPairCase`. -/
theorem fiberPairCase_def (T : Subsemigroup (Multiplicative ℤ × S)) (e x : S) (r : ℤ)
    (i : Fin 4) :
    fiberPairCase T e x r i ↔
      match i with
      | 0 => fiber T e = {0} ∧ fiber T x = {r}
      | 1 => ∃ d : ℕ, 0 < d ∧
          fiber T e = Set.range (fun n : ℤ ↦ (d : ℤ) * n) ∧
          fiber T x = Set.range (fun n : ℤ ↦ r + (d : ℤ) * n)
      | 2 => ∃ d : ℕ, 0 < d ∧
          fiber T e ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
          (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ fiber T e).Finite ∧
          fiber T x ⊆ Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) ∧
          (Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) \ fiber T x).Finite
      | 3 => ∃ d : ℕ, 0 < d ∧
          fiber T e ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
          (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ fiber T e).Finite ∧
          fiber T x ⊆ Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) ∧
          (Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) \ fiber T x).Finite := by
  fin_cases i <;> rfl

/-- Evaluation of `Papers.arxiv_2404_18122.fiberPairCase` at `0`. -/
@[simp, grind =]
theorem fiberPairCase_zero (T : Subsemigroup (Multiplicative ℤ × S)) (e x : S) (r : ℤ) :
    fiberPairCase T e x r 0 ↔ fiber T e = {0} ∧ fiber T x = {r} := Iff.rfl

/-- Evaluation of `Papers.arxiv_2404_18122.fiberPairCase` at `1`. -/
@[simp, grind =]
theorem fiberPairCase_one (T : Subsemigroup (Multiplicative ℤ × S)) (e x : S) (r : ℤ) :
    fiberPairCase T e x r 1 ↔
      ∃ d : ℕ, 0 < d ∧
        fiber T e = Set.range (fun n : ℤ ↦ (d : ℤ) * n) ∧
        fiber T x = Set.range (fun n : ℤ ↦ r + (d : ℤ) * n) := Iff.rfl

/-- Evaluation of `Papers.arxiv_2404_18122.fiberPairCase` at `2`. -/
@[simp, grind =]
theorem fiberPairCase_two (T : Subsemigroup (Multiplicative ℤ × S)) (e x : S) (r : ℤ) :
    fiberPairCase T e x r 2 ↔
      ∃ d : ℕ, 0 < d ∧
        fiber T e ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ fiber T e).Finite ∧
        fiber T x ⊆ Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) \ fiber T x).Finite := Iff.rfl

/-- Evaluation of `Papers.arxiv_2404_18122.fiberPairCase` at `3`. -/
@[simp, grind =]
theorem fiberPairCase_three (T : Subsemigroup (Multiplicative ℤ × S)) (e x : S) (r : ℤ) :
    fiberPairCase T e x r 3 ↔
      ∃ d : ℕ, 0 < d ∧
        fiber T e ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
        (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ fiber T e).Finite ∧
        fiber T x ⊆ Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) \ fiber T x).Finite := Iff.rfl

/-- Any paired case for `(fiber T e, fiber T x)` projects to the matching
`AddSubsemigroup.intClassificationCase` on `fiberAddSubsemigroup T e he`. -/
theorem fiberPairCase.intClassificationCase {T : Subsemigroup (Multiplicative ℤ × S)}
    {e x : S} {r : ℤ} {i : Fin 4} (h : fiberPairCase T e x r i) (he : IsIdempotentElem e) :
    (fiberAddSubsemigroup T e he).intClassificationCase i := by
  fin_cases i
  · change (fiberAddSubsemigroup T e he).intClassificationCase 0
    rw [AddSubsemigroup.intClassificationCase_zero, fiberAddSubsemigroup_def]
    exact ((fiberPairCase_zero T e x r).mp h).1
  · change (fiberAddSubsemigroup T e he).intClassificationCase 1
    rw [AddSubsemigroup.intClassificationCase_one, fiberAddSubsemigroup_def]
    obtain ⟨d, hd, hfe, _⟩ := (fiberPairCase_one T e x r).mp h
    exact ⟨d, hd, hfe⟩
  · change (fiberAddSubsemigroup T e he).intClassificationCase 2
    rw [AddSubsemigroup.intClassificationCase_two, fiberAddSubsemigroup_def]
    obtain ⟨d, hd, hsub, hfin, _⟩ := (fiberPairCase_two T e x r).mp h
    exact ⟨d, hd, hsub, hfin⟩
  · change (fiberAddSubsemigroup T e he).intClassificationCase 3
    rw [AddSubsemigroup.intClassificationCase_three, fiberAddSubsemigroup_def]
    obtain ⟨d, hd, hsub, hfin, _⟩ := (fiberPairCase_three T e x r).mp h
    exact ⟨d, hd, hsub, hfin⟩

/-- The four paired classification cases are pairwise mutually exclusive whenever `e` is
idempotent. -/
theorem fiberPairCase_unique {T : Subsemigroup (Multiplicative ℤ × S)} {e x : S}
    {r₁ r₂ : ℤ} {i j : Fin 4} (he : IsIdempotentElem e)
    (hi : fiberPairCase T e x r₁ i) (hj : fiberPairCase T e x r₂ j) : i = j :=
  AddSubsemigroup.int_classification_unique
    (hi.intClassificationCase he) (hj.intClassificationCase he)

/-- General paired fiber classification assuming only `e * e = e`, `e * x = x`, `x * y = e`, and
nonemptiness of the fibers at `x`, `y`, and `e`. -/
theorem exists_fiberPairCase_of_mul_eq {T : Subsemigroup (Multiplicative ℤ × S)} {x y e : S}
    (he : IsIdempotentElem e) (hex : e * x = x) (hxy : x * y = e)
    (hx : (fiber T x).Nonempty) (hy : (fiber T y).Nonempty) (he_ne : (fiber T e).Nonempty) :
    ∃ r ∈ fiber T x, ∃! i : Fin 4, fiberPairCase T e x r i := by
  obtain ⟨s, hs⟩ := hy
  have hshift_x : ∀ r ∈ fiber T x, ∀ t ∈ fiber T e, r + t ∈ fiber T x := by
    intro r hr t ht
    rw [add_comm]
    exact add_mem_fiber_of_mul_eq hex ht hr
  have hshift_e : ∀ u ∈ fiber T x, s + u ∈ fiber T e := by
    intro u hu
    rw [add_comm]
    exact add_mem_fiber_of_mul_eq hxy hu hs
  rcases fiber_four_cases_of_nonempty he he_ne with h0 | ⟨d, hd, hfe⟩ | ⟨d, hd, hsub, hfin⟩ |
      ⟨d, hd, hsub, hfin⟩
  · obtain ⟨r, hr⟩ := hx
    have hcase0 : fiberPairCase T e x r 0 := by
      refine (fiberPairCase_zero T e x r).mpr ⟨h0, ?_⟩
      ext u
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ hr⟩
      have hsu : s + u ∈ fiber T e := hshift_e u hu
      have hsr : s + r ∈ fiber T e := hshift_e r hr
      rw [h0, Set.mem_singleton_iff] at hsu hsr
      omega
    exact ⟨r, hr, 0, hcase0, fun j hj ↦ fiberPairCase_unique he hj hcase0⟩
  · obtain ⟨r, hr⟩ := hx
    have hcase1 : fiberPairCase T e x r 1 := by
      refine (fiberPairCase_one T e x r).mpr ⟨d, hd, hfe, ?_⟩
      ext u
      constructor
      · intro hu
        have hsu : s + u ∈ Set.range (fun n : ℤ ↦ (d : ℤ) * n) := hfe ▸ hshift_e u hu
        have hsr : s + r ∈ Set.range (fun n : ℤ ↦ (d : ℤ) * n) := hfe ▸ hshift_e r hr
        obtain ⟨k₁, hk₁⟩ := hsu
        obtain ⟨k₂, hk₂⟩ := hsr
        refine ⟨k₁ - k₂, ?_⟩
        dsimp only at hk₁ hk₂ ⊢
        linarith
      · rintro ⟨n, rfl⟩
        have hdn : (d : ℤ) * n ∈ fiber T e := by
          rw [hfe]
          exact ⟨n, rfl⟩
        exact hshift_x r hr ((d : ℤ) * n) hdn
    exact ⟨r, hr, 1, hcase1, fun j hj ↦ fiberPairCase_unique he hj hcase1⟩
  · have hbdd : ∃ b : ℤ, ∀ u ∈ fiber T x, b ≤ u := by
      refine ⟨-s, fun u hu ↦ ?_⟩
      obtain ⟨n, hn⟩ := hsub (hshift_e u hu)
      dsimp only at hn
      have hnn : 0 ≤ (d : ℤ) * (n : ℤ) := by positivity
      linarith
    obtain ⟨r, hr, hr_min⟩ := Int.exists_least_of_bdd hbdd hx
    have hcase2 : fiberPairCase T e x r 2 := by
      refine (fiberPairCase_two T e x r).mpr ⟨d, hd, hsub, hfin, ?_, ?_⟩
      · intro u hu
        have hsu := hsub (hshift_e u hu)
        have hsr := hsub (hshift_e r hr)
        obtain ⟨k₁, hk₁⟩ := hsu
        obtain ⟨k₂, hk₂⟩ := hsr
        dsimp only at hk₁ hk₂
        have hle_z : (d : ℤ) * (k₂ : ℤ) ≤ (d : ℤ) * (k₁ : ℤ) := by
          linarith [hr_min u hu]
        have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
        have hk_le : k₂ ≤ k₁ := Int.ofNat_le.mp (le_of_mul_le_mul_left hle_z hd_pos)
        refine ⟨k₁ - k₂, ?_⟩
        dsimp only
        rw [Nat.cast_sub hk_le]
        linarith
      · refine (hfin.image (r + ·)).subset ?_
        rintro z ⟨⟨n, rfl⟩, hz⟩
        refine ⟨(d : ℤ) * (n : ℤ), ⟨⟨n, rfl⟩, fun hmem ↦ hz (hshift_x r hr _ hmem)⟩, rfl⟩
    exact ⟨r, hr, 2, hcase2, fun j hj ↦ fiberPairCase_unique he hj hcase2⟩
  · have hbdd : ∃ b : ℤ, ∀ u ∈ fiber T x, u ≤ b := by
      refine ⟨-s, fun u hu ↦ ?_⟩
      obtain ⟨n, hn⟩ := hsub (hshift_e u hu)
      dsimp only at hn
      have hnn : 0 ≤ (d : ℤ) * (n : ℤ) := by positivity
      linarith
    obtain ⟨r, hr, hr_max⟩ := Int.exists_greatest_of_bdd hbdd hx
    have hcase3 : fiberPairCase T e x r 3 := by
      refine (fiberPairCase_three T e x r).mpr ⟨d, hd, hsub, hfin, ?_, ?_⟩
      · intro u hu
        have hsu := hsub (hshift_e u hu)
        have hsr := hsub (hshift_e r hr)
        obtain ⟨k₁, hk₁⟩ := hsu
        obtain ⟨k₂, hk₂⟩ := hsr
        dsimp only at hk₁ hk₂
        have hle_z : (d : ℤ) * (k₂ : ℤ) ≤ (d : ℤ) * (k₁ : ℤ) := by
          linarith [hr_max u hu]
        have hd_pos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
        have hk_le : k₂ ≤ k₁ := Int.ofNat_le.mp (le_of_mul_le_mul_left hle_z hd_pos)
        refine ⟨k₁ - k₂, ?_⟩
        dsimp only
        rw [Nat.cast_sub hk_le]
        linarith
      · refine (hfin.image (r + ·)).subset ?_
        rintro z ⟨⟨n, rfl⟩, hz⟩
        refine ⟨-((d : ℤ) * (n : ℤ)), ⟨⟨n, rfl⟩, fun hmem ↦ hz (hshift_x r hr _ hmem)⟩, ?_⟩
        dsimp only
        ring
    exact ⟨r, hr, 3, hcase3, fun j hj ↦ fiberPairCase_unique he hj hcase3⟩

/-- If `(fiber T e, fiber T x)` satisfies `fiberPairCase T e x r i`, then the complement
`fiber T x \ ((r + ·) '' fiber T e)` is finite. -/
theorem finite_fiber_sdiff_add_fiber_of_fiberPairCase {T : Subsemigroup (Multiplicative ℤ × S)}
    {e x : S} {r : ℤ} {i : Fin 4} (h : fiberPairCase T e x r i) :
    (fiber T x \ ((r + ·) '' fiber T e)).Finite := by
  fin_cases i <;> dsimp only at h
  · obtain ⟨_, hfx⟩ := (fiberPairCase_zero T e x r).mp h
    rw [hfx]
    exact (Set.finite_singleton r).sdiff
  · obtain ⟨d, _, hfe, hfx⟩ := (fiberPairCase_one T e x r).mp h
    have hempty : fiber T x \ ((r + ·) '' fiber T e) = ∅ := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and,
        not_exists]
      intro hz
      rw [hfx] at hz
      obtain ⟨n, rfl⟩ := hz
      intro hno
      have hdn : (d : ℤ) * n ∈ fiber T e := by
        rw [hfe]
        exact ⟨n, rfl⟩
      exact hno ((d : ℤ) * n) hdn rfl
    rw [hempty]
    exact Set.finite_empty
  · obtain ⟨d, _, _, hfin, hsub_x, _⟩ := (fiberPairCase_two T e x r).mp h
    refine (hfin.image (r + ·)).subset ?_
    rintro z ⟨hzx, hz_not⟩
    obtain ⟨n, rfl⟩ := hsub_x hzx
    refine ⟨(d : ℤ) * (n : ℤ), ⟨⟨n, rfl⟩, fun hmem ↦ hz_not ⟨_, hmem, rfl⟩⟩, rfl⟩
  · obtain ⟨d, _, _, hfin, hsub_x, _⟩ := (fiberPairCase_three T e x r).mp h
    refine (hfin.image (r + ·)).subset ?_
    rintro z ⟨hzx, hz_not⟩
    obtain ⟨n, rfl⟩ := hsub_x hzx
    refine ⟨-((d : ℤ) * (n : ℤ)), ⟨⟨n, rfl⟩, fun hmem ↦ hz_not ⟨_, hmem, rfl⟩⟩, ?_⟩
    dsimp only
    ring

/-- General cofiniteness of `fiber T x \ ((r + ·) '' fiber T e)` assuming `e * e = e`, `e * x = x`,
`x * y = e`, and nonemptiness of the fibers at `x`, `y`, and `e`. -/
theorem exists_finite_fiber_sdiff_add_fiber_of_mul_eq
    {T : Subsemigroup (Multiplicative ℤ × S)} {x y e : S}
    (he : IsIdempotentElem e) (hex : e * x = x) (hxy : x * y = e)
    (hx : (fiber T x).Nonempty) (hy : (fiber T y).Nonempty) (he_ne : (fiber T e).Nonempty) :
    ∃ r ∈ fiber T x, (fiber T x \ ((r + ·) '' fiber T e)).Finite := by
  obtain ⟨r, hr, i, hi, _⟩ := exists_fiberPairCase_of_mul_eq he hex hxy hx hy he_ne
  exact ⟨r, hr, finite_fiber_sdiff_add_fiber_of_fiberPairCase hi⟩

end MulBase

section SemigroupPairs

variable {S : Type*} [Semigroup S]

/-- For a subdirect product `T ≤ Multiplicative ℤ × S` and semigroup inverse `y` of `x` with
`e := x * y`, there exists `r ∈ fiber T x` such that precisely one of the four paired
classification alternatives holds for `(fiber T e, fiber T x)`. -/
theorem exists_fiber_cases_of_isSemigroupInverse {T : Subsemigroup (Multiplicative ℤ × S)}
    (hT : T.IsSubdirectProduct) {x y : S} (hy : IsSemigroupInverse x y) :
    ∃ r ∈ fiber T x, ∃! i : Fin 4, fiberPairCase T (x * y) x r i :=
  exists_fiberPairCase_of_mul_eq hy.mul_right_idempotent hy.isInnerInverse_left.eq rfl
    (fiber_nonempty_of_isSubdirectProduct hT x)
    (fiber_nonempty_of_isSubdirectProduct hT y)
    (fiber_nonempty_of_isSubdirectProduct hT (x * y))

/-- Explicit four-way paired disjunction for `(fiber T (x * y), fiber T x)` when `y` is a
semigroup inverse of `x`. -/
theorem exists_fiber_four_cases_of_isSemigroupInverse {T : Subsemigroup (Multiplicative ℤ × S)}
    (hT : T.IsSubdirectProduct) {x y : S} (hy : IsSemigroupInverse x y) :
    ∃ r ∈ fiber T x,
      (fiber T (x * y) = {0} ∧ fiber T x = {r}) ∨
      (∃ d : ℕ, 0 < d ∧
        fiber T (x * y) = Set.range (fun n : ℤ ↦ (d : ℤ) * n) ∧
        fiber T x = (fun n : ℤ ↦ r + (d : ℤ) * n) '' Set.univ) ∨
      (∃ d : ℕ, 0 < d ∧
        fiber T (x * y) ⊆ Set.range (fun n : ℕ ↦ (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ (d : ℤ) * n) \ fiber T (x * y)).Finite ∧
        fiber T x ⊆ Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ r + (d : ℤ) * n) \ fiber T x).Finite) ∨
      (∃ d : ℕ, 0 < d ∧
        fiber T (x * y) ⊆ Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) ∧
        (Set.range (fun n : ℕ ↦ -((d : ℤ) * n)) \ fiber T (x * y)).Finite ∧
        fiber T x ⊆ Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) ∧
        (Set.range (fun n : ℕ ↦ r - (d : ℤ) * n) \ fiber T x).Finite) := by
  obtain ⟨r, hr, i, hi, _⟩ := exists_fiber_cases_of_isSemigroupInverse hT hy
  refine ⟨r, hr, ?_⟩
  fin_cases i <;> dsimp only at hi
  · exact Or.inl ((fiberPairCase_zero T (x * y) x r).mp hi)
  · obtain ⟨d, hd, hfe, hfx⟩ := (fiberPairCase_one T (x * y) x r).mp hi
    exact Or.inr (Or.inl ⟨d, hd, hfe, by rwa [Set.image_univ]⟩)
  · exact Or.inr (Or.inr (Or.inl ((fiberPairCase_two T (x * y) x r).mp hi)))
  · exact Or.inr (Or.inr (Or.inr ((fiberPairCase_three T (x * y) x r).mp hi)))

/-- For a subdirect product `T` and semigroup inverse `y` of `x`, there exists `r ∈ fiber T x`
such that `fiber T x \ ((r + ·) '' fiber T (x * y))` is finite. -/
theorem finite_fiber_sdiff_add_fiber {T : Subsemigroup (Multiplicative ℤ × S)}
    (hT : T.IsSubdirectProduct) {x y : S} (hy : IsSemigroupInverse x y) :
    ∃ r ∈ fiber T x, (fiber T x \ ((r + ·) '' fiber T (x * y))).Finite :=
  exists_finite_fiber_sdiff_add_fiber_of_mul_eq
    hy.mul_right_idempotent hy.isInnerInverse_left.eq rfl
    (fiber_nonempty_of_isSubdirectProduct hT x)
    (fiber_nonempty_of_isSubdirectProduct hT y)
    (fiber_nonempty_of_isSubdirectProduct hT (x * y))

end SemigroupPairs

end PairedFibers

/-! ### 4. Finite Generation and Countability of Subdirect Products for Finite Regular `S` -/

section RegularDirect

/-- General single-fiber finite coverage: if `e * e = e`, `e * x = x`, `x * y = e`, and the fibers
of `T` at `x`, `y`, `e` are all nonempty, then `(Multiplicative.ofAdd ·, x) '' fiber T x` lies in
the closure of a finite subset `A ⊆ T`. -/
theorem exists_finset_fiber_subset_closure_of_mul_eq {S : Type*} [Mul S]
    {T : Subsemigroup (Multiplicative ℤ × S)} {x y e : S}
    (he : IsIdempotentElem e) (hex : e * x = x) (hxy : x * y = e)
    (hx : (fiber T x).Nonempty) (hy : (fiber T y).Nonempty) (he_ne : (fiber T e).Nonempty) :
    ∃ A : Finset (Multiplicative ℤ × S),
      (A : Set (Multiplicative ℤ × S)) ⊆ T ∧
        (fun n : ℤ ↦ (Multiplicative.ofAdd n, x)) '' fiber T x ⊆
          Subsemigroup.closure (A : Set (Multiplicative ℤ × S)) := by
  classical
  have hfg : IsAddFG (fiberAddSubsemigroup T e he) := isAddFG_fiberAddSubsemigroup T e he
  obtain ⟨B, hB⟩ := AddSubsemigroup.isAddFG_iff.mp hfg
  let Be : Finset (Multiplicative ℤ × S) := B.image (fun n : ℤ ↦ (Multiplicative.ofAdd n, e))
  have hBe_sub : (Be : Set (Multiplicative ℤ × S)) ⊆ T := by
    rintro p hp
    rw [Finset.coe_image, Set.mem_image] at hp
    obtain ⟨n, hnB, rfl⟩ := hp
    have hn_mem : n ∈ fiberAddSubsemigroup T e he := hB ▸ AddSubsemigroup.subset_closure hnB
    exact mem_fiber_iff.mp (mem_fiberAddSubsemigroup_iff.mp hn_mem)
  have hBe_cov : (fun n : ℤ ↦ (Multiplicative.ofAdd n, e)) '' fiber T e ⊆
      Subsemigroup.closure (Be : Set (Multiplicative ℤ × S)) := by
    rintro _ ⟨n, hn, rfl⟩
    have hn_cl : n ∈ AddSubsemigroup.closure (B : Set ℤ) := by
      rw [hB]
      exact mem_fiberAddSubsemigroup_iff.mpr hn
    clear hn
    induction hn_cl using AddSubsemigroup.closure_induction with
    | mem z hz =>
      exact Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz))
    | add a b _ _ ha hb =>
      have hmul : (Multiplicative.ofAdd (a + b), e) =
          (Multiplicative.ofAdd a, e) * (Multiplicative.ofAdd b, e) :=
        Prod.ext (ofAdd_add a b) he.eq.symm
      dsimp only
      rw [hmul]
      exact Subsemigroup.mul_mem _ ha hb
  obtain ⟨r, hr, hF⟩ := exists_finite_fiber_sdiff_add_fiber_of_mul_eq he hex hxy hx hy he_ne
  let F : Finset ℤ := hF.toFinset
  let Fx : Finset (Multiplicative ℤ × S) := F.image (fun n : ℤ ↦ (Multiplicative.ofAdd n, x))
  let A : Finset (Multiplicative ℤ × S) := insert (Multiplicative.ofAdd r, x) (Fx ∪ Be)
  refine ⟨A, ?_, ?_⟩
  · intro p hp
    rw [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_union, Set.mem_union] at hp
    rcases hp with rfl | hpFx | hpBe
    · exact mem_fiber_iff.mp hr
    · rw [Finset.coe_image, Set.mem_image] at hpFx
      obtain ⟨n, hnF, rfl⟩ := hpFx
      have hn_diff : n ∈ fiber T x \ ((r + ·) '' fiber T e) := hF.mem_toFinset.mp hnF
      exact mem_fiber_iff.mp hn_diff.1
    · exact hBe_sub hpBe
  · rintro _ ⟨n, hn, rfl⟩
    dsimp only
    by_cases hshift : n ∈ (r + ·) '' fiber T e
    · obtain ⟨t, ht, htn⟩ := hshift
      dsimp only at htn
      have hBe_le : (Be : Set (Multiplicative ℤ × S)) ⊆ (A : Set (Multiplicative ℤ × S)) :=
        fun p hp ↦ Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_coe.mp hp)))
      have ht_cl : (Multiplicative.ofAdd t, e) ∈
          Subsemigroup.closure (A : Set (Multiplicative ℤ × S)) :=
        Subsemigroup.closure_mono hBe_le (hBe_cov ⟨t, ht, rfl⟩)
      have hr_cl : (Multiplicative.ofAdd r, x) ∈
          Subsemigroup.closure (A : Set (Multiplicative ℤ × S)) :=
        Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have hprod : (Multiplicative.ofAdd n, x) =
          (Multiplicative.ofAdd t, e) * (Multiplicative.ofAdd r, x) := by
        rw [Prod.mk_mul_mk, hex, ← ofAdd_add, add_comm, htn]
      rw [hprod]
      exact Subsemigroup.mul_mem _ ht_cl hr_cl
    · have hnF : n ∈ F := hF.mem_toFinset.mpr ⟨hn, hshift⟩
      exact Subsemigroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hnF))))

/-- For a regular semigroup `S` and a subdirect product `T ≤ Multiplicative ℤ × S`, every slice
`(Multiplicative.ofAdd ·, x) '' fiber T x` is contained in the subsemigroup generated by a finite
subset `A ⊆ T`. -/
theorem exists_finset_fiber_subset_closure {S : Type*} [Semigroup S] (hS : Semigroup.IsRegular S)
    {T : Subsemigroup (Multiplicative ℤ × S)} (hT : T.IsSubdirectProduct) (x : S) :
    ∃ A : Finset (Multiplicative ℤ × S),
      (A : Set (Multiplicative ℤ × S)) ⊆ T ∧
        (fun n : ℤ ↦ (Multiplicative.ofAdd n, x)) '' fiber T x ⊆
          Subsemigroup.closure (A : Set (Multiplicative ℤ × S)) := by
  obtain ⟨y, hy⟩ := isVonNeumannRegularElem_iff_exists_isSemigroupInverse.mp
    ((Semigroup.isRegular_iff.mp hS) x)
  exact exists_finset_fiber_subset_closure_of_mul_eq
    hy.mul_right_idempotent hy.isInnerInverse_left.eq rfl
    (fiber_nonempty_of_isSubdirectProduct hT x)
    (fiber_nonempty_of_isSubdirectProduct hT y)
    (fiber_nonempty_of_isSubdirectProduct hT (x * y))

/-- If `S` is finite and every `x`-slice of `T ≤ Multiplicative ℤ × S` is contained in the closure
of some finite subset of `T`, then `T` is finitely generated. -/
theorem isMulFG_of_forall_exists_finset_fiber_subset_closure {S : Type*} [Mul S] [Finite S]
    (T : Subsemigroup (Multiplicative ℤ × S))
    (hcov : ∀ x : S, ∃ A : Finset (Multiplicative ℤ × S),
      (A : Set (Multiplicative ℤ × S)) ⊆ T ∧
        (fun n : ℤ ↦ (Multiplicative.ofAdd n, x)) '' fiber T x ⊆
          Subsemigroup.closure (A : Set (Multiplicative ℤ × S))) :
    IsMulFG T := by
  classical
  choose A hA_sub hA_cov using hcov
  let Sfin : Finset S := (Set.finite_univ (α := S)).toFinset
  let Aall : Finset (Multiplicative ℤ × S) := Sfin.biUnion A
  rw [Subsemigroup.isMulFG_iff]
  refine ⟨Aall, le_antisymm ?_ ?_⟩
  · rw [Subsemigroup.closure_le]
    intro p hp
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp
    obtain ⟨x, _, hpAx⟩ := hp
    exact hA_sub x hpAx
  · intro p hp
    have hmem : p ∈ ⋃ x : S, (fun n : ℤ ↦ (Multiplicative.ofAdd n, x)) '' fiber T x := by
      rw [← eq_biUnion_fiber_prod_singleton T]
      exact hp
    rw [Set.mem_iUnion] at hmem
    obtain ⟨x, hpx⟩ := hmem
    have hx_fin : x ∈ Sfin := (Set.finite_univ (α := S)).mem_toFinset.mpr (Set.mem_univ x)
    have hle : Subsemigroup.closure (A x : Set (Multiplicative ℤ × S)) ≤
        Subsemigroup.closure (Aall : Set (Multiplicative ℤ × S)) :=
      Subsemigroup.closure_mono fun q hq ↦
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hx_fin, Finset.mem_coe.mp hq⟩)
    exact hle (hA_cov x hpx)

/-- If `S` is a finite regular semigroup, then every subdirect product in `Multiplicative ℤ × S`
is finitely generated. -/
theorem isMulFG_of_isSubdirectProduct_of_isRegular {S : Type*} [Semigroup S] [Finite S]
    (hS : Semigroup.IsRegular S) {T : Subsemigroup (Multiplicative ℤ × S)}
    (hT : T.IsSubdirectProduct) : IsMulFG T :=
  isMulFG_of_forall_exists_finset_fiber_subset_closure T
    (exists_finset_fiber_subset_closure hS hT)

/-- If `S` is a finite regular semigroup, then `Multiplicative ℤ × S` contains only countably many
subdirect products. -/
theorem countable_setOf_isSubdirectProduct_of_isRegular {S : Type*} [Semigroup S] [Finite S]
    (hS : Semigroup.IsRegular S) :
    ({T : Subsemigroup (Multiplicative ℤ × S) | T.IsSubdirectProduct}).Countable := by
  have hcntZ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  have hcnt : Countable (Multiplicative ℤ × S) := inferInstance
  exact Subsemigroup.countable_of_forall_isMulFG fun _ hT ↦
    isMulFG_of_isSubdirectProduct_of_isRegular hS hT

end RegularDirect

/-! ### 5. Finite Unions of Groups: Every Subsemigroup Is Finitely Generated -/

section UnionOfGroups

private lemma ppow_ofAdd_mk_mem {S : Type*} [Semigroup S]
    (U : Subsemigroup (Multiplicative ℤ × S)) {a : ℤ} {x : S}
    (ha : (Multiplicative.ofAdd a, x) ∈ U) (n : ℕ+) :
    ((n : ℕ) : ℤ) * a ∈ fiber U (Semigroup.ppow x n) := by
  induction n using PNat.recOn with
  | one =>
    simpa only [PNat.one_coe, Nat.cast_one, one_mul, Semigroup.ppow_one, mem_fiber_iff] using ha
  | succ k ih =>
    rw [Semigroup.ppow_succ]
    have hmul : ((k : ℕ) : ℤ) * a + a ∈ fiber U (Semigroup.ppow x k * x) :=
      add_mem_fiber_of_mul_eq rfl ih (mem_fiber_iff.mpr ha)
    have hcast : (((k + 1 : ℕ+) : ℕ) : ℤ) * a = ((k : ℕ) : ℤ) * a + a := by
      rw [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
      ring
    rwa [hcast]

/-- If `S` is a finite union of groups (`Semigroup.IsUnionOfGroups S`), then every subsemigroup
of `Multiplicative ℤ × S` is finitely generated. -/
theorem isMulFG_of_isUnionOfGroups {S : Type*} [Semigroup S] [Finite S]
    (hS : Semigroup.IsUnionOfGroups S) (U : Subsemigroup (Multiplicative ℤ × S)) :
    IsMulFG U := by
  refine isMulFG_of_forall_exists_finset_fiber_subset_closure U fun x ↦ ?_
  by_cases hx : (fiber U x).Nonempty
  · obtain ⟨a, ha⟩ := hx
    have hmem_sub : Semigroup.MemSubgroup x := (Semigroup.isUnionOfGroups_iff.mp hS) x
    obtain ⟨r, hr⟩ :=
      (Semigroup.memSubgroup_iff_exists_ppow_succ_eq_of_isPeriodic
        (Semigroup.IsPeriodic.of_finite S) x).mp hmem_sub
    let e : S := Semigroup.ppow x r
    have hr1 : Semigroup.ppow x 1 = Semigroup.ppow x (1 + r) :=
      (Semigroup.ppow_one x).trans hr.symm
    have he : IsIdempotentElem e := by
      simpa only [one_mul, e] using Semigroup.isIdempotentElem_ppow_mul hr1
    have hex : e * x = x := calc
      e * x = Semigroup.ppow x r * Semigroup.ppow x 1 := by rw [Semigroup.ppow_one]
      _ = Semigroup.ppow x (r + 1) := (Semigroup.ppow_add x r 1).symm
      _ = Semigroup.ppow x (1 + r) := by rw [add_comm]
      _ = x := hr
    have hr_pos := r.pos
    let k : ℕ+ := ⟨2 * (r : ℕ) - 1, by omega⟩
    let y : S := Semigroup.ppow x k
    have hxy : x * y = e := by
      have hk_eq : 1 + k = r + r := PNat.eq (by
        rw [PNat.add_coe, PNat.add_coe, PNat.one_coe]
        change 1 + (2 * (r : ℕ) - 1) = (r : ℕ) + (r : ℕ)
        omega)
      calc
        x * y = Semigroup.ppow x 1 * Semigroup.ppow x k := by rw [Semigroup.ppow_one]
        _ = Semigroup.ppow x (1 + k) := (Semigroup.ppow_add x 1 k).symm
        _ = Semigroup.ppow x (r + r) := by rw [hk_eq]
        _ = e * e := Semigroup.ppow_add x r r
        _ = e := he.eq
    have he_ne : (fiber U e).Nonempty :=
      ⟨((r : ℕ) : ℤ) * a, ppow_ofAdd_mk_mem U ha r⟩
    have hy_ne : (fiber U y).Nonempty :=
      ⟨((k : ℕ) : ℤ) * a, ppow_ofAdd_mk_mem U ha k⟩
    exact exists_finset_fiber_subset_closure_of_mul_eq he hex hxy ⟨a, ha⟩ hy_ne he_ne
  · rw [Set.not_nonempty_iff_eq_empty] at hx
    refine ⟨∅, by simp, ?_⟩
    rw [hx, Set.image_empty]
    exact Set.empty_subset _

/-- If `S` is a finite union of groups (`Semigroup.IsUnionOfGroups S`), then `Multiplicative ℤ × S`
contains only countably many subsemigroups. -/
theorem countable_subsemigroup_of_isUnionOfGroups {S : Type*} [Semigroup S] [Finite S]
    (hS : Semigroup.IsUnionOfGroups S) :
    Countable (Subsemigroup (Multiplicative ℤ × S)) := by
  have hcntZ : Countable (Multiplicative ℤ) := Countable.of_equiv ℤ Multiplicative.ofAdd
  have hcnt : Countable (Multiplicative ℤ × S) := inferInstance
  have huniv : (Set.univ : Set (Subsemigroup (Multiplicative ℤ × S))).Countable :=
    Subsemigroup.countable_of_forall_isMulFG fun U _ ↦ isMulFG_of_isUnionOfGroups hS U
  exact Set.countable_univ_iff.mp huniv

end UnionOfGroups

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Proper subdirect product of `Multiplicative ℤ × Multiplicative (ZMod 2)` consisting of
pairs whose integer and mod-`2` coordinates agree modulo `2`. -/
def paritySubdirect : Subsemigroup (Multiplicative ℤ × Multiplicative (ZMod 2)) where
  carrier := {p | ((Multiplicative.toAdd p.1 : ℤ) : ZMod 2) = Multiplicative.toAdd p.2}
  mul_mem' {a b} ha hb := by
    change ((Multiplicative.toAdd (a.1 * b.1) : ℤ) : ZMod 2) = Multiplicative.toAdd (a.2 * b.2)
    rw [toAdd_mul, toAdd_mul, Int.cast_add, ha, hb]

/-- `paritySubdirect` is a subdirect product of `Multiplicative ℤ × Multiplicative (ZMod 2)`. -/
theorem isSubdirectProduct_paritySubdirect : paritySubdirect.IsSubdirectProduct := by
  rw [Subsemigroup.isSubdirectProduct_iff_forall_exists]
  refine ⟨fun g ↦ ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : ZMod 2), ?_⟩,
    fun s ↦ ⟨Multiplicative.ofAdd ((Multiplicative.toAdd s).val : ℤ), ?_⟩⟩
  · change ((Multiplicative.toAdd g : ℤ) : ZMod 2) =
      Multiplicative.toAdd
        (Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : ZMod 2))
    rw [toAdd_ofAdd]
  · change ((Multiplicative.toAdd
        (Multiplicative.ofAdd ((Multiplicative.toAdd s).val : ℤ)) : ℤ) : ZMod 2) =
      Multiplicative.toAdd s
    rw [toAdd_ofAdd, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- `paritySubdirect` is a proper subsemigroup of `Multiplicative ℤ × Multiplicative (ZMod 2)`. -/
theorem paritySubdirect_ne_top : paritySubdirect ≠ ⊤ := by
  intro h
  have hmem : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative (ZMod 2))) ∈
      paritySubdirect := h ▸ Subsemigroup.mem_top _
  have heq : ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) : ℤ) : ZMod 2) =
      Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) := hmem
  rw [toAdd_ofAdd, toAdd_one, Int.cast_one] at heq
  exact one_ne_zero heq

/-- By finite generation for finite regular semigroups, `paritySubdirect` is finitely
generated. -/
theorem isMulFG_paritySubdirect : IsMulFG paritySubdirect :=
  isMulFG_of_isSubdirectProduct_of_isRegular
    (Semigroup.Group.isRegular (Multiplicative (ZMod 2))) isSubdirectProduct_paritySubdirect

/-- The `1`-fiber of `paritySubdirect` is `2ℤ`, placing it in classification case `1`. -/
theorem fiber_paritySubdirect_one_eq :
    fiber paritySubdirect (1 : Multiplicative (ZMod 2)) = Set.range (fun n : ℤ ↦ (2 : ℤ) * n) := by
  ext n
  rw [mem_fiber_iff]
  change ((Multiplicative.toAdd (Multiplicative.ofAdd n) : ℤ) : ZMod 2) =
      Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) ↔
    n ∈ Set.range (fun k : ℤ ↦ (2 : ℤ) * k)
  rw [toAdd_ofAdd, toAdd_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, rfl⟩

/-- The `1`-fiber of `paritySubdirect` belongs to integer classification case `1` (`dℤ`). -/
theorem fiber_paritySubdirect_one_case :
    (fiberAddSubsemigroup paritySubdirect (1 : Multiplicative (ZMod 2))
      (one_mul 1)).intClassificationCase 1 :=
  (AddSubsemigroup.intClassificationCase_one _).mpr ⟨2, by decide, fiber_paritySubdirect_one_eq⟩

/-- `Multiplicative ℤ × Multiplicative (ZMod 2)` has only countably many subdirect products. -/
theorem countable_setOf_isSubdirectProduct_multiplicative_zmod_two :
    ({T : Subsemigroup (Multiplicative ℤ × Multiplicative (ZMod 2)) |
      T.IsSubdirectProduct}).Countable :=
  countable_setOf_isSubdirectProduct_of_isRegular
    (Semigroup.Group.isRegular (Multiplicative (ZMod 2)))

/-- `Multiplicative ℤ × Multiplicative (ZMod 2)` has only countably many subsemigroups. -/
theorem countable_subsemigroup_multiplicative_zmod_two :
    Countable (Subsemigroup (Multiplicative ℤ × Multiplicative (ZMod 2))) :=
  countable_subsemigroup_of_isUnionOfGroups Semigroup.isUnionOfGroups_multiplicative_zmod_two

/-- Non-subdirect proper subsemigroup of `Multiplicative ℤ × Multiplicative (ZMod 2)` supported on
the identity slice with nonnegative even integers, illustrating `isMulFG_of_isUnionOfGroups`. -/
def nonnegEvenSub : Subsemigroup (Multiplicative ℤ × Multiplicative (ZMod 2)) where
  carrier := {p | 0 ≤ Multiplicative.toAdd p.1 ∧ Even (Multiplicative.toAdd p.1) ∧ p.2 = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Prod.fst_mul, toAdd_mul]
      exact Int.add_nonneg ha.1 hb.1
    · rw [Prod.fst_mul, toAdd_mul]
      exact ha.2.1.add hb.2.1
    · rw [Prod.snd_mul, ha.2.2, hb.2.2, mul_one]

/-- `nonnegEvenSub` is finitely generated via `isMulFG_of_isUnionOfGroups`. -/
theorem isMulFG_nonnegEvenSub : IsMulFG nonnegEvenSub :=
  isMulFG_of_isUnionOfGroups
    (Semigroup.isUnionOfGroups_multiplicative_zmod_two) nonnegEvenSub

/-- Proper subdirect product of `Multiplicative ℤ × WithZero Unit` equal to
`({0} × {1}) ∪ (ℤ × {0})`, witnessing `isMulFG_of_isSubdirectProduct_of_isRegular` and case `0`
on a non-group finite regular monoid. -/
def zeroOneBandSubdirect : Subsemigroup (Multiplicative ℤ × WithZero Unit) where
  carrier := {p | p.2 = 0 ∨ (p.1 = 1 ∧ p.2 = 1)}
  mul_mem' {a b} ha hb := by
    rcases ha with ha0 | ⟨ha1, ha2⟩ <;> rcases hb with hb0 | ⟨hb1, hb2⟩
    · exact Or.inl (by simp [ha0])
    · exact Or.inl (by simp [ha0])
    · exact Or.inl (by simp [hb0])
    · exact Or.inr ⟨by simp [ha1, hb1], by simp [ha2, hb2]⟩

/-- `zeroOneBandSubdirect` is a proper subdirect product of `Multiplicative ℤ × WithZero Unit`. -/
theorem isSubdirectProduct_zeroOneBandSubdirect :
    zeroOneBandSubdirect.IsSubdirectProduct ∧ zeroOneBandSubdirect ≠ ⊤ := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Subsemigroup.isSubdirectProduct_iff_forall_exists]
    refine ⟨fun g ↦ ⟨0, Or.inl rfl⟩, fun s ↦ ?_⟩
    cases s with
    | zero => exact ⟨1, Or.inl rfl⟩
    | coe _ => exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · have hmem : (Multiplicative.ofAdd (1 : ℤ), (1 : WithZero Unit)) ∈ zeroOneBandSubdirect :=
      h ▸ Subsemigroup.mem_top _
    rcases hmem with h0 | ⟨h1, _⟩
    · exact one_ne_zero h0
    · exact one_ne_zero (Multiplicative.ofAdd.injective h1)

/-- `zeroOneBandSubdirect` is finitely generated, and its `1`-fiber is `{0}` (case `0`). -/
theorem isMulFG_zeroOneBandSubdirect :
    IsMulFG zeroOneBandSubdirect ∧ fiber zeroOneBandSubdirect (1 : WithZero Unit) = {0} := by
  have hfin : Finite (WithZero Unit) :=
    Finite.of_surjective (fun b : Bool ↦ if b then (0 : WithZero Unit) else 1) fun s ↦ by
      cases s with
      | zero => exact ⟨true, rfl⟩
      | coe u => exact ⟨false, rfl⟩
  have hreg : Semigroup.IsRegular (WithZero Unit) := fun s ↦ by
    cases s with
    | zero => exact ⟨0, by simp [isInnerInverse_iff]⟩
    | coe u =>
      have hu : (↑u : WithZero Unit) = 1 := congrArg WithZero.coe (Subsingleton.elim u 1)
      rw [hu]
      exact ⟨1, by simp [isInnerInverse_iff]⟩
  refine ⟨isMulFG_of_isSubdirectProduct_of_isRegular hreg
    isSubdirectProduct_zeroOneBandSubdirect.1, ?_⟩
  ext n
  rw [mem_fiber_iff, Set.mem_singleton_iff]
  change (1 : WithZero Unit) = 0 ∨ (Multiplicative.ofAdd n = 1 ∧ (1 : WithZero Unit) = 1) ↔
    n = 0
  simp only [one_ne_zero, and_true, false_or]
  exact ⟨fun h ↦ Multiplicative.ofAdd.injective h, fun h ↦ h ▸ rfl⟩

end Witnesses

end Papers.arxiv_2404_18122
