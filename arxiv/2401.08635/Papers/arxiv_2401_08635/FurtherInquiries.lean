module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic van der Zypen, "Knuth's
   non-associative "group" on ${\mathcal P}(\mathbb{N})$", arXiv:2401.08635 (v1),
   https://arxiv.org/abs/2401.08635v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08635.Basic
public import Papers.arxiv_2401_08635.Inverse
public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.Extension
public import PaperLib.Algebra.Loop.InnerMapping
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Order.Zorn

/-!
# Knuth's Non-Associative Operation on $\mathcal{P}(\mathbb{N})$: Further Inquiries

This module formalizes Section 5 ("Further inquiries") of Dominic van der Zypen's preprint
*"Knuth's non-associative 'group' on $\mathcal{P}(\mathbb{N})$"* (`arXiv:2401.08635v1`),
resolving the open questions raised in Sections 5.1 and 5.2 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_08635.knuthAdd_left_cancel`,
  `Papers.arxiv_2401_08635.knuthAdd_right_cancel`,
  `Papers.arxiv_2401_08635.eq_knuthInv_of_knuthAdd_eq_empty`, and
  `Papers.arxiv_2401_08635.existsUnique_knuthAdd_eq_empty`: cancellation laws and uniqueness of
  inverses under `knuthAdd`.
* `Papers.arxiv_2401_08635.knuthDiv`, `Papers.arxiv_2401_08635.knuthAdd_knuthDiv`,
  `Papers.arxiv_2401_08635.knuthDiv_knuthAdd_self`,
  `Papers.arxiv_2401_08635.knuthDiv_knuthAdd`, and
  `Papers.arxiv_2401_08635.existsUnique_knuthAdd_eq`: explicit recursive construction of the
  unique solution `X` to `knuthAdd A X = B`.
* `Papers.arxiv_2401_08635.ScopedLoop.instLoopSetNat`,
  `Papers.arxiv_2401_08635.ScopedLoop.loop_isCommutative`,
  `Papers.arxiv_2401_08635.ScopedLoop.loop_hasTwoSidedInverses`,
  `Papers.arxiv_2401_08635.ScopedLoop.loop_rightInv_eq`, and
  `Papers.arxiv_2401_08635.ScopedLoop.loop_not_mul_assoc`: scoped commutative loop structure on
  `Set ℕ` with two-sided inverses given by `knuthInv`.
* `Papers.arxiv_2401_08635.knuthAdd_self` and
  `Papers.arxiv_2401_08635.not_knuthAdd_assoc_four_of_nonempty`: failure of four-fold
  associativity `(A ⊕ₖ A) ⊕ₖ (A ⊕ₖ A) ≠ A ⊕ₖ (A ⊕ₖ (A ⊕ₖ A))` for every nonempty `A : Set ℕ`.
* `Papers.arxiv_2401_08635.IsKnuthAssociativeSubset`,
  `Papers.arxiv_2401_08635.IsKnuthSubgroup`,
  `Papers.arxiv_2401_08635.subset_singleton_empty_of_isKnuthAssociativeSubset`,
  `Papers.arxiv_2401_08635.eq_singleton_empty_of_isKnuthSubgroup`,
  `Papers.arxiv_2401_08635.exists_maximal_isKnuthSubgroup`, and
  `Papers.arxiv_2401_08635.exists_maximal_isKnuthAssociativeSubset`: every associative subset
  closed under `knuthAdd` is contained in `{∅}`, `{∅}` is the unique subgroup of
  `(Set ℕ, knuthAdd)`, and Zorn's Lemma yields maximal subgroups and maximal associative
  subsets containing any given one.
* `Papers.arxiv_2401_08635.IsKnuthGroupEquiv`,
  `Papers.arxiv_2401_08635.subsingleton_of_isKnuthGroupEquiv`,
  `Papers.arxiv_2401_08635.exists_isKnuthGroupEquiv_punit`,
  `Papers.arxiv_2401_08635.IsMaximalKnuthSubgroup`,
  `Papers.arxiv_2401_08635.cardinal_mk_eq_one_of_isMaximalKnuthSubgroup`,
  `Papers.arxiv_2401_08635.cardinal_mk_eq_of_isMaximalKnuthSubgroup`,
  `Papers.arxiv_2401_08635.IsMaximalKnuthAssociativeSubset`, and
  `Papers.arxiv_2401_08635.cardinal_mk_eq_of_isMaximalKnuthAssociativeSubset`: only the
  trivial Abelian group embeds into `(Set ℕ, knuthAdd)`, `{∅}` is the unique maximal subgroup
  and unique maximal associative subset, and every maximal subgroup or associative subset has
  cardinality `1`.

## Source correspondence

* **Section 5.1 (Uniqueness of solutions to $A \oplus X = B$)**: `knuthAdd_left_cancel`,
  `knuthAdd_right_cancel`, `eq_knuthInv_of_knuthAdd_eq_empty`, `existsUnique_knuthAdd_eq_empty`,
  `knuthDiv`, `knuthAdd_knuthDiv`, `knuthDiv_knuthAdd_self`, `knuthDiv_knuthAdd`,
  `knuthDiv_eq_iff`, `knuthDiv_empty`, `existsUnique_knuthAdd_eq`, and `ScopedLoop`.
* **Section 5.2 (Associative substructures of $(\mathcal{P}(\mathbb{N}), \oplus)$)**:
  `knuthAdd_self`, `not_knuthAdd_assoc_four_of_nonempty`, `IsKnuthAssociativeSubset`,
  `IsKnuthSubgroup`, `subset_singleton_empty_of_isKnuthAssociativeSubset`,
  `eq_singleton_empty_of_isKnuthSubgroup`, `isKnuthSubgroup_iff_eq_singleton_empty`,
  `exists_maximal_isKnuthSubgroup`, `exists_maximal_isKnuthAssociativeSubset`,
  `IsMaximalKnuthSubgroup`, `IsKnuthGroupEquiv`, `subsingleton_of_isKnuthGroupEquiv`,
  `exists_isKnuthGroupEquiv_punit`, `cardinal_mk_eq_one_of_isMaximalKnuthSubgroup`,
  `cardinal_mk_eq_of_isMaximalKnuthSubgroup`, `IsMaximalKnuthAssociativeSubset`,
  `eq_singleton_empty_of_isMaximalKnuthAssociativeSubset`, and
  `cardinal_mk_eq_of_isMaximalKnuthAssociativeSubset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08635

/-! ### Section 5.1: Cancellation, Unique Solvability, and Loop Structure -/

private theorem xor_cancel_left {p q r : Prop} (h : Xor p q ↔ Xor p r) : q ↔ r := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all [Xor]

private theorem xor_cancel_right {p q r : Prop} (h : Xor p r ↔ Xor q r) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp_all [Xor]

private theorem xor_self_xor (p q : Prop) : Xor p (Xor p q) ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [Xor, hp, hq]

private theorem xor_xor_self (p q : Prop) : Xor (Xor p q) q ↔ p := by
  by_cases hp : p <;> by_cases hq : q <;> simp [Xor, hp, hq]

private theorem xor_add_div (a b c : Prop) :
    Xor (Xor a (Xor (Xor a b) c)) c ↔ b := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [Xor, ha, hb, hc]

/-- Left cancellation for `knuthAdd`: if `knuthAdd A X = knuthAdd A Y`, then `X = Y`. -/
theorem knuthAdd_left_cancel {A X Y : Set ℕ} (h : knuthAdd A X = knuthAdd A Y) : X = Y := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : n ∈ knuthAdd A X ↔ n ∈ knuthAdd A Y := by rw [h]
    rcases n with _ | m
    · rw [zero_mem_knuthAdd, zero_mem_knuthAdd] at hn
      exact xor_cancel_left hn
    · have hm : m ∈ X ↔ m ∈ Y := ih m (Nat.lt_succ_self m)
      rw [succ_mem_knuthAdd, succ_mem_knuthAdd, hm] at hn
      exact xor_cancel_left (xor_cancel_right hn)

/-- Right cancellation for `knuthAdd`: if `knuthAdd X B = knuthAdd Y B`, then `X = Y`. -/
theorem knuthAdd_right_cancel {X Y B : Set ℕ} (h : knuthAdd X B = knuthAdd Y B) : X = Y := by
  rw [knuthAdd_comm X B, knuthAdd_comm Y B] at h
  exact knuthAdd_left_cancel h

/-- Every right inverse of `A` under `knuthAdd` coincides with `knuthInv A`. -/
theorem eq_knuthInv_of_knuthAdd_eq_empty {A X : Set ℕ} (h : knuthAdd A X = ∅) :
    X = knuthInv A :=
  knuthAdd_left_cancel (h.trans (knuthAdd_knuthInv A).symm)

/-- For every `A : Set ℕ`, there is a unique `X : Set ℕ` such that `knuthAdd A X = ∅`. -/
theorem existsUnique_knuthAdd_eq_empty (A : Set ℕ) : ∃! X : Set ℕ, knuthAdd A X = ∅ :=
  ⟨knuthInv A, knuthAdd_knuthInv A, fun _ h => eq_knuthInv_of_knuthAdd_eq_empty h⟩

/-- Explicit solution `knuthDiv A B` to `knuthAdd A X = B`, defined recursively on `ℕ` so that
`0 ∈ knuthDiv A B ↔ Xor (0 ∈ A) (0 ∈ B)` and
`n + 1 ∈ knuthDiv A B ↔ Xor (Xor (n + 1 ∈ A) (n + 1 ∈ B)) (n ∈ A ∧ n ∈ knuthDiv A B)`. -/
def knuthDiv (A B : Set ℕ) : Set ℕ :=
  {n : ℕ | Nat.rec (motive := fun _ => Prop)
    (Xor (0 ∈ A) (0 ∈ B))
    (fun k ih => Xor (Xor (k + 1 ∈ A) (k + 1 ∈ B)) (k ∈ A ∧ ih))
    n}

/-- Membership of `0` in `knuthDiv A B`. -/
@[simp, grind =]
theorem zero_mem_knuthDiv (A B : Set ℕ) :
    0 ∈ knuthDiv A B ↔ Xor (0 ∈ A) (0 ∈ B) :=
  Iff.rfl

/-- Recursive membership characterization of `n + 1` in `knuthDiv A B`. -/
@[simp, grind =]
theorem succ_mem_knuthDiv (A B : Set ℕ) (n : ℕ) :
    n + 1 ∈ knuthDiv A B ↔
      Xor (Xor (n + 1 ∈ A) (n + 1 ∈ B)) (n ∈ A ∧ n ∈ knuthDiv A B) :=
  Iff.rfl

/-- `knuthDiv A B` solves `knuthAdd A X = B`. -/
theorem knuthAdd_knuthDiv (A B : Set ℕ) : knuthAdd A (knuthDiv A B) = B := by
  ext n
  rcases n with _ | m
  · rw [zero_mem_knuthAdd, zero_mem_knuthDiv, xor_self_xor]
  · rw [succ_mem_knuthAdd, succ_mem_knuthDiv, xor_add_div]

/-- Left division `knuthDiv A` cancels left addition `knuthAdd A`. -/
theorem knuthDiv_knuthAdd_self (A B : Set ℕ) : knuthDiv A (knuthAdd A B) = B :=
  knuthAdd_left_cancel (knuthAdd_knuthDiv A (knuthAdd A B))

/-- Commuted division identity: `knuthAdd (knuthDiv A B) A = B`. -/
theorem knuthDiv_knuthAdd (A B : Set ℕ) : knuthAdd (knuthDiv A B) A = B := by
  rw [knuthAdd_comm, knuthAdd_knuthDiv]

/-- Characterization of equality with `knuthDiv A B`:
`knuthDiv A B = X ↔ knuthAdd A X = B`. -/
theorem knuthDiv_eq_iff {A B X : Set ℕ} : knuthDiv A B = X ↔ knuthAdd A X = B :=
  ⟨fun h => by rw [← h, knuthAdd_knuthDiv], fun h => by rw [← h, knuthDiv_knuthAdd_self]⟩

/-- Dividing `∅` by `A` recovers the explicit inverse `knuthInv A`. -/
theorem knuthDiv_empty (A : Set ℕ) : knuthDiv A ∅ = knuthInv A :=
  knuthDiv_eq_iff.mpr (knuthAdd_knuthInv A)

/-- For all `A, B : Set ℕ`, there is a unique `X : Set ℕ` such that `knuthAdd A X = B`. -/
theorem existsUnique_knuthAdd_eq (A B : Set ℕ) : ∃! X : Set ℕ, knuthAdd A X = B :=
  ⟨knuthDiv A B, knuthAdd_knuthDiv A B, fun _ h => (knuthDiv_eq_iff.mpr h).symm⟩

namespace ScopedLoop

/-- Scoped `Loop` instance on `Set ℕ` with multiplication `knuthAdd`, identity `∅`, left
division `knuthDiv`, and right division `fun A B => knuthDiv B A`. -/
@[instance_reducible]
scoped instance instLoopSetNat : Loop (Set ℕ) where
  mul := knuthAdd
  one := ∅
  one_mul := empty_knuthAdd
  mul_one := knuthAdd_empty
  ldiv := knuthDiv
  rdiv A B := knuthDiv B A
  mul_ldiv_cancel := knuthAdd_knuthDiv
  ldiv_mul_cancel := knuthDiv_knuthAdd_self
  rdiv_mul_cancel A B := knuthDiv_knuthAdd B A
  mul_rdiv_cancel A B := by
    change knuthDiv B (knuthAdd A B) = A
    rw [knuthAdd_comm A B, knuthDiv_knuthAdd_self]

/-- `(Set ℕ, knuthAdd)` is a commutative loop. -/
theorem loop_isCommutative : Loop.IsCommutative (Set ℕ) :=
  knuthAdd_comm

/-- `(Set ℕ, knuthAdd)` has two-sided loop inverses. -/
theorem loop_hasTwoSidedInverses : Loop.HasTwoSidedInverses (Set ℕ) :=
  fun _ => rfl

/-- In the loop `(Set ℕ, knuthAdd)`, the right loop inverse of `A` equals `knuthInv A`. -/
theorem loop_rightInv_eq (A : Set ℕ) : Loop.rightInv A = knuthInv A :=
  knuthDiv_empty A

/-- The loop `(Set ℕ, knuthAdd)` is not associative. -/
theorem loop_not_mul_assoc : ¬ ∀ A B C : Set ℕ, (A * B) * C = A * (B * C) :=
  not_knuthAdd_assoc

end ScopedLoop

/-! ### Section 5.2: Associative Substructures, Zorn's Lemma, and Abelian Subgroups -/

open scoped symmDiff

/-- Adding any set `A : Set ℕ` to itself under `knuthAdd` yields `shiftOne A`. -/
theorem knuthAdd_self (A : Set ℕ) : knuthAdd A A = shiftOne A := by
  simp [knuthAdd_def]

/-- Four-fold associativity fails for every nonempty `A : Set ℕ`:
`(A ⊕ₖ A) ⊕ₖ (A ⊕ₖ A) ≠ A ⊕ₖ (A ⊕ₖ (A ⊕ₖ A))`. -/
theorem not_knuthAdd_assoc_four_of_nonempty {A : Set ℕ} (hA : A.Nonempty) :
    knuthAdd (knuthAdd A A) (knuthAdd A A) ≠ knuthAdd A (knuthAdd A (knuthAdd A A)) := by
  set m := WellFounded.min Nat.lt_wfRel.wf A hA
  have hm_mem : m ∈ A := WellFounded.min_mem Nat.lt_wfRel.wf A hA
  have hm_notMem_shift : m ∉ shiftOne A := by
    rw [mem_shiftOne]
    rintro ⟨a, ha, ham⟩
    have hlt : a < m := by
      rw [← ham]
      exact Nat.lt_succ_self a
    exact WellFounded.not_lt_min Nat.lt_wfRel.wf A ha hlt
  have hm1 : m + 1 ∈ knuthAdd A (shiftOne A) ↔ m + 1 ∉ A := by
    rw [succ_mem_knuthAdd, succ_mem_shiftOne]
    by_cases h1 : m + 1 ∈ A <;> simp [Xor, h1, hm_mem, hm_notMem_shift]
  have hm2 : m + 2 ∈ knuthAdd A (shiftOne A) ↔ m + 2 ∈ A := by
    rw [succ_mem_knuthAdd, succ_mem_shiftOne, succ_mem_shiftOne]
    by_cases h1 : m + 1 ∈ A <;> by_cases h2 : m + 2 ∈ A <;> simp [Xor, h1, h2, hm_mem]
  have hL : m + 2 ∈ knuthAdd (knuthAdd A A) (knuthAdd A A) := by
    rw [knuthAdd_self, knuthAdd_self, succ_mem_shiftOne, succ_mem_shiftOne]
    exact hm_mem
  have hR : m + 2 ∉ knuthAdd A (knuthAdd A (knuthAdd A A)) := by
    rw [knuthAdd_self, succ_mem_knuthAdd, hm1, hm2]
    by_cases h1 : m + 1 ∈ A <;> by_cases h2 : m + 2 ∈ A <;> simp [Xor, h1, h2]
  intro heq
  exact hR (heq ▸ hL)

/-- A subset `H : Set (Set ℕ)` is an associative subset under `knuthAdd` if it is closed under
`knuthAdd` and `knuthAdd` is associative on triples in `H`. -/
def IsKnuthAssociativeSubset (H : Set (Set ℕ)) : Prop :=
  (∀ A ∈ H, ∀ B ∈ H, knuthAdd A B ∈ H) ∧
    (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, knuthAdd (knuthAdd A B) C = knuthAdd A (knuthAdd B C))

/-- Definitional unfolding of `IsKnuthAssociativeSubset`. -/
theorem isKnuthAssociativeSubset_def (H : Set (Set ℕ)) :
    IsKnuthAssociativeSubset H =
      ((∀ A ∈ H, ∀ B ∈ H, knuthAdd A B ∈ H) ∧
        (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, knuthAdd (knuthAdd A B) C = knuthAdd A (knuthAdd B C))) :=
  rfl

/-- Characterization of `IsKnuthAssociativeSubset`. -/
@[simp, grind =]
theorem isKnuthAssociativeSubset_iff (H : Set (Set ℕ)) :
    IsKnuthAssociativeSubset H ↔
      (∀ A ∈ H, ∀ B ∈ H, knuthAdd A B ∈ H) ∧
        (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, knuthAdd (knuthAdd A B) C = knuthAdd A (knuthAdd B C)) :=
  Iff.rfl

/-- A subset `H : Set (Set ℕ)` is a subgroup under `knuthAdd` if it contains `∅`, is closed under
`knuthAdd` and `knuthInv`, and satisfies associativity on triples in `H`. -/
def IsKnuthSubgroup (H : Set (Set ℕ)) : Prop :=
  ∅ ∈ H ∧ (∀ A ∈ H, ∀ B ∈ H, knuthAdd A B ∈ H) ∧ (∀ A ∈ H, knuthInv A ∈ H) ∧
    (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, knuthAdd (knuthAdd A B) C = knuthAdd A (knuthAdd B C))

/-- Definitional unfolding of `IsKnuthSubgroup`. -/
theorem isKnuthSubgroup_def (H : Set (Set ℕ)) :
    IsKnuthSubgroup H =
      (∅ ∈ H ∧ (∀ A ∈ H, ∀ B ∈ H, knuthAdd A B ∈ H) ∧ (∀ A ∈ H, knuthInv A ∈ H) ∧
        (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, knuthAdd (knuthAdd A B) C = knuthAdd A (knuthAdd B C))) :=
  rfl

/-- Characterization of `IsKnuthSubgroup`. -/
@[simp, grind =]
theorem isKnuthSubgroup_iff (H : Set (Set ℕ)) :
    IsKnuthSubgroup H ↔
      ∅ ∈ H ∧ (∀ A ∈ H, ∀ B ∈ H, knuthAdd A B ∈ H) ∧ (∀ A ∈ H, knuthInv A ∈ H) ∧
        (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, knuthAdd (knuthAdd A B) C = knuthAdd A (knuthAdd B C)) :=
  Iff.rfl

/-- Every subgroup under `knuthAdd` is an associative subset under `knuthAdd`. -/
theorem IsKnuthSubgroup.toIsKnuthAssociativeSubset {H : Set (Set ℕ)} (hH : IsKnuthSubgroup H) :
    IsKnuthAssociativeSubset H :=
  ⟨hH.2.1, hH.2.2.2⟩

/-- The trivial singleton `{∅}` is a subgroup under `knuthAdd`. -/
theorem isKnuthSubgroup_singleton_empty : IsKnuthSubgroup ({∅} : Set (Set ℕ)) := by
  refine ⟨Set.mem_singleton ∅, ?_, ?_, ?_⟩
  · rintro A rfl B rfl
    simp [knuthAdd_empty]
  · rintro A rfl
    simp [knuthInv_empty]
  · rintro A rfl B rfl C rfl
    simp [knuthAdd_empty]

/-- Every associative subset `H` under `knuthAdd` is contained in `{∅}`. -/
theorem subset_singleton_empty_of_isKnuthAssociativeSubset {H : Set (Set ℕ)}
    (hH : IsKnuthAssociativeSubset H) : H ⊆ {∅} := by
  intro A hAH
  rw [Set.mem_singleton_iff]
  rcases Set.eq_empty_or_nonempty A with rfl | hA
  · rfl
  · have hAA : knuthAdd A A ∈ H := hH.1 A hAH A hAH
    have hassoc :
        knuthAdd (knuthAdd A A) (knuthAdd A A) = knuthAdd A (knuthAdd A (knuthAdd A A)) :=
      hH.2 A hAH A hAH (knuthAdd A A) hAA
    exact absurd hassoc (not_knuthAdd_assoc_four_of_nonempty hA)

/-- Every subgroup `H` under `knuthAdd` equals `{∅}`. -/
theorem eq_singleton_empty_of_isKnuthSubgroup {H : Set (Set ℕ)} (hH : IsKnuthSubgroup H) :
    H = {∅} :=
  Set.Subset.antisymm
    (subset_singleton_empty_of_isKnuthAssociativeSubset hH.toIsKnuthAssociativeSubset)
    (Set.singleton_subset_iff.mpr hH.1)

/-- `H` is a subgroup under `knuthAdd` if and only if `H = {∅}`. -/
theorem isKnuthSubgroup_iff_eq_singleton_empty (H : Set (Set ℕ)) :
    IsKnuthSubgroup H ↔ H = {∅} :=
  ⟨eq_singleton_empty_of_isKnuthSubgroup, fun h => h ▸ isKnuthSubgroup_singleton_empty⟩

private theorem sUnion_isKnuthAssociativeSubset_of_chain {c : Set (Set (Set ℕ))}
    (hc_sub : ∀ K ∈ c, IsKnuthAssociativeSubset K) (hc_chain : IsChain (· ⊆ ·) c) :
    IsKnuthAssociativeSubset (⋃₀ c) := by
  refine ⟨?_, ?_⟩
  · rintro A ⟨K₁, hK₁, hA⟩ B ⟨K₂, hK₂, hB⟩
    rcases hc_chain.total hK₁ hK₂ with h12 | h21
    · exact Set.subset_sUnion_of_mem hK₂ ((hc_sub K₂ hK₂).1 A (h12 hA) B hB)
    · exact Set.subset_sUnion_of_mem hK₁ ((hc_sub K₁ hK₁).1 A hA B (h21 hB))
  · rintro A ⟨K₁, hK₁, hA⟩ B ⟨K₂, hK₂, hB⟩ C ⟨K₃, hK₃, hC⟩
    obtain ⟨K₁₂, hK₁₂, hA₁₂, hB₁₂⟩ : ∃ K ∈ c, A ∈ K ∧ B ∈ K := by
      rcases hc_chain.total hK₁ hK₂ with h12 | h21
      · exact ⟨K₂, hK₂, h12 hA, hB⟩
      · exact ⟨K₁, hK₁, hA, h21 hB⟩
    rcases hc_chain.total hK₁₂ hK₃ with h123 | h312
    · exact (hc_sub K₃ hK₃).2 A (h123 hA₁₂) B (h123 hB₁₂) C hC
    · exact (hc_sub K₁₂ hK₁₂).2 A hA₁₂ B hB₁₂ C (h312 hC)

/-- By Zorn's Lemma, every subgroup `H₀` under `knuthAdd` is contained in a maximal subgroup. -/
theorem exists_maximal_isKnuthSubgroup {H₀ : Set (Set ℕ)} (hH₀ : IsKnuthSubgroup H₀) :
    ∃ M : Set (Set ℕ), H₀ ⊆ M ∧ IsKnuthSubgroup M ∧
      ∀ K : Set (Set ℕ), IsKnuthSubgroup K → M ⊆ K → K = M := by
  obtain ⟨M, hHM, hmax⟩ := zorn_subset_nonempty {K : Set (Set ℕ) | IsKnuthSubgroup K}
    (fun c hc_sub hc_chain hc_ne => by
      refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun K hK => Set.subset_sUnion_of_mem hK⟩
      · obtain ⟨K, hK⟩ := hc_ne
        exact Set.subset_sUnion_of_mem hK (hc_sub hK).1
      · exact (sUnion_isKnuthAssociativeSubset_of_chain
          (fun K hK => (hc_sub hK).toIsKnuthAssociativeSubset) hc_chain).1
      · rintro A ⟨K, hK, hA⟩
        exact Set.subset_sUnion_of_mem hK ((hc_sub hK).2.2.1 A hA)
      · exact (sUnion_isKnuthAssociativeSubset_of_chain
          (fun K hK => (hc_sub hK).toIsKnuthAssociativeSubset) hc_chain).2)
    H₀ hH₀
  exact ⟨M, hHM, hmax.prop, fun K hK hMK => (hmax.eq_of_le hK hMK).symm⟩

/-- By Zorn's Lemma, every associative subset `H₀` under `knuthAdd` is contained in a maximal
associative subset. -/
theorem exists_maximal_isKnuthAssociativeSubset {H₀ : Set (Set ℕ)}
    (hH₀ : IsKnuthAssociativeSubset H₀) :
    ∃ M : Set (Set ℕ), H₀ ⊆ M ∧ IsKnuthAssociativeSubset M ∧
      ∀ K : Set (Set ℕ), IsKnuthAssociativeSubset K → M ⊆ K → K = M := by
  obtain ⟨M, hHM, hmax⟩ := zorn_subset_nonempty {K : Set (Set ℕ) | IsKnuthAssociativeSubset K}
    (fun c hc_sub hc_chain _ =>
      ⟨⋃₀ c, sUnion_isKnuthAssociativeSubset_of_chain hc_sub hc_chain,
        fun K hK => Set.subset_sUnion_of_mem hK⟩)
    H₀ hH₀
  exact ⟨M, hHM, hmax.prop, fun K hK hMK => (hmax.eq_of_le hK hMK).symm⟩

/-- `M : Set (Set ℕ)` is a maximal subgroup under `knuthAdd` if it is a subgroup and equals any
subgroup containing it. -/
def IsMaximalKnuthSubgroup (M : Set (Set ℕ)) : Prop :=
  IsKnuthSubgroup M ∧ ∀ K : Set (Set ℕ), IsKnuthSubgroup K → M ⊆ K → K = M

/-- Definitional unfolding of `IsMaximalKnuthSubgroup`. -/
theorem isMaximalKnuthSubgroup_def (M : Set (Set ℕ)) :
    IsMaximalKnuthSubgroup M =
      (IsKnuthSubgroup M ∧ ∀ K : Set (Set ℕ), IsKnuthSubgroup K → M ⊆ K → K = M) :=
  rfl

/-- Characterization of `IsMaximalKnuthSubgroup`. -/
@[simp, grind =]
theorem isMaximalKnuthSubgroup_iff (M : Set (Set ℕ)) :
    IsMaximalKnuthSubgroup M ↔
      IsKnuthSubgroup M ∧ ∀ K : Set (Set ℕ), IsKnuthSubgroup K → M ⊆ K → K = M :=
  Iff.rfl

/-- Every maximal subgroup under `knuthAdd` equals `{∅}`. -/
theorem eq_singleton_empty_of_isMaximalKnuthSubgroup {M : Set (Set ℕ)}
    (hM : IsMaximalKnuthSubgroup M) : M = {∅} :=
  eq_singleton_empty_of_isKnuthSubgroup hM.1

/-- An equivalence `e : G ≃ H` from an additive commutative group `G` onto `H : Set (Set ℕ)` is
a Knuth group isomorphism if `(e (x + y) : Set ℕ) = knuthAdd (e x) (e y)` for all `x, y : G`. -/
def IsKnuthGroupEquiv {G : Type*} [AddCommGroup G] (H : Set (Set ℕ)) (e : G ≃ H) : Prop :=
  ∀ x y : G, (e (x + y) : Set ℕ) = knuthAdd (e x) (e y)

/-- Definitional unfolding of `IsKnuthGroupEquiv`. -/
theorem isKnuthGroupEquiv_def {G : Type*} [AddCommGroup G] (H : Set (Set ℕ)) (e : G ≃ H) :
    IsKnuthGroupEquiv H e = (∀ x y : G, (e (x + y) : Set ℕ) = knuthAdd (e x) (e y)) :=
  rfl

/-- Characterization of `IsKnuthGroupEquiv`. -/
@[simp, grind =]
theorem isKnuthGroupEquiv_iff {G : Type*} [AddCommGroup G] (H : Set (Set ℕ)) (e : G ≃ H) :
    IsKnuthGroupEquiv H e ↔ ∀ x y : G, (e (x + y) : Set ℕ) = knuthAdd (e x) (e y) :=
  Iff.rfl

/-- Any additive commutative group isomorphic to an associative subset `H` under `knuthAdd`
must be a subsingleton (the trivial one-element group). -/
theorem subsingleton_of_isKnuthGroupEquiv {G : Type*} [AddCommGroup G] {H : Set (Set ℕ)}
    (hH : IsKnuthAssociativeSubset H) {e : G ≃ H} (he : IsKnuthGroupEquiv H e) :
    Subsingleton G := by
  have h0_self : knuthAdd (e 0 : Set ℕ) (e 0) = (e 0 : Set ℕ) := by
    have h0 := (he 0 0).symm
    rwa [add_zero] at h0
  have h0 : (e 0 : Set ℕ) = ∅ := eq_empty_of_knuthAdd_eq_self h0_self
  have hsub := subset_singleton_empty_of_isKnuthAssociativeSubset hH
  refine subsingleton_of_forall_eq 0 (fun x => e.injective (Subtype.ext ?_))
  have hx : (e x : Set ℕ) = ∅ := Set.mem_singleton_iff.mp (hsub (e x).2)
  exact hx.trans h0.symm

/-- The trivial additive commutative group `PUnit` admits a Knuth group isomorphism onto
`{∅}`. -/
theorem exists_isKnuthGroupEquiv_punit :
    ∃ e : PUnit ≃ ({∅} : Set (Set ℕ)), IsKnuthGroupEquiv {∅} e := by
  refine ⟨{
    toFun := fun _ => ⟨∅, Set.mem_singleton ∅⟩
    invFun := fun _ => PUnit.unit
    left_inv := fun _ => rfl
    right_inv := fun x => Subtype.ext (Set.mem_singleton_iff.mp x.2).symm
  }, fun _ _ => ?_⟩
  change ∅ = knuthAdd ∅ ∅
  rw [knuthAdd_empty]

/-- Every maximal subgroup under `knuthAdd` has cardinality `1`. -/
theorem cardinal_mk_eq_one_of_isMaximalKnuthSubgroup {M : Set (Set ℕ)}
    (hM : IsMaximalKnuthSubgroup M) : Cardinal.mk M = 1 := by
  rw [eq_singleton_empty_of_isMaximalKnuthSubgroup hM]
  exact Cardinal.mk_singleton ∅

/-- Every two maximal subgroups under `knuthAdd` have the same cardinality. -/
theorem cardinal_mk_eq_of_isMaximalKnuthSubgroup {M₁ M₂ : Set (Set ℕ)}
    (h₁ : IsMaximalKnuthSubgroup M₁) (h₂ : IsMaximalKnuthSubgroup M₂) :
    Cardinal.mk M₁ = Cardinal.mk M₂ := by
  rw [cardinal_mk_eq_one_of_isMaximalKnuthSubgroup h₁,
    cardinal_mk_eq_one_of_isMaximalKnuthSubgroup h₂]

/-- `M : Set (Set ℕ)` is a maximal associative subset under `knuthAdd` if it is an associative
subset and equals any associative subset containing it. -/
def IsMaximalKnuthAssociativeSubset (M : Set (Set ℕ)) : Prop :=
  IsKnuthAssociativeSubset M ∧
    ∀ K : Set (Set ℕ), IsKnuthAssociativeSubset K → M ⊆ K → K = M

/-- Definitional unfolding of `IsMaximalKnuthAssociativeSubset`. -/
theorem isMaximalKnuthAssociativeSubset_def (M : Set (Set ℕ)) :
    IsMaximalKnuthAssociativeSubset M =
      (IsKnuthAssociativeSubset M ∧
        ∀ K : Set (Set ℕ), IsKnuthAssociativeSubset K → M ⊆ K → K = M) :=
  rfl

/-- Characterization of `IsMaximalKnuthAssociativeSubset`. -/
@[simp, grind =]
theorem isMaximalKnuthAssociativeSubset_iff (M : Set (Set ℕ)) :
    IsMaximalKnuthAssociativeSubset M ↔
      IsKnuthAssociativeSubset M ∧
        ∀ K : Set (Set ℕ), IsKnuthAssociativeSubset K → M ⊆ K → K = M :=
  Iff.rfl

/-- Even without requiring `∅ ∈ M`, the unique maximal associative subset under `knuthAdd` is
`{∅}`. -/
theorem eq_singleton_empty_of_isMaximalKnuthAssociativeSubset {M : Set (Set ℕ)}
    (hM : IsMaximalKnuthAssociativeSubset M) : M = {∅} :=
  (hM.2 {∅} isKnuthSubgroup_singleton_empty.toIsKnuthAssociativeSubset
    (subset_singleton_empty_of_isKnuthAssociativeSubset hM.1)).symm

/-- Every maximal associative subset under `knuthAdd` has cardinality `1`. -/
theorem cardinal_mk_eq_one_of_isMaximalKnuthAssociativeSubset {M : Set (Set ℕ)}
    (hM : IsMaximalKnuthAssociativeSubset M) : Cardinal.mk M = 1 := by
  rw [eq_singleton_empty_of_isMaximalKnuthAssociativeSubset hM]
  exact Cardinal.mk_singleton ∅

/-- Every two maximal associative subsets under `knuthAdd` have the same cardinality. -/
theorem cardinal_mk_eq_of_isMaximalKnuthAssociativeSubset {M₁ M₂ : Set (Set ℕ)}
    (h₁ : IsMaximalKnuthAssociativeSubset M₁) (h₂ : IsMaximalKnuthAssociativeSubset M₂) :
    Cardinal.mk M₁ = Cardinal.mk M₂ := by
  rw [cardinal_mk_eq_one_of_isMaximalKnuthAssociativeSubset h₁,
    cardinal_mk_eq_one_of_isMaximalKnuthAssociativeSubset h₂]

end Papers.arxiv_2401_08635
