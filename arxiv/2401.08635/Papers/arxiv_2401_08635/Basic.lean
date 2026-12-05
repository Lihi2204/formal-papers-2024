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

public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.WellFounded

import Mathlib.Data.Nat.Bitwise

/-!
# Knuth's Non-Associative Operation on $\mathcal{P}(\mathbb{N})$: Basic Theory

This module formalizes the foundational sections of Dominic van der Zypen's preprint
*"Knuth's non-associative 'group' on $\mathcal{P}(\mathbb{N})$"* (`arXiv:2401.08635v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_08635.nat_add_eq_xor_add_and_shiftLeft`: Knuth's bitwise identity
  `a + b = (a ^^^ b) + ((a &&& b) <<< 1)` on natural numbers.
* `Papers.arxiv_2401_08635.shiftOne`: the unit right-shift `A + 1 = {a + 1 | a ∈ A}` on
  `Set ℕ` (simulating left-shift on infinite bit-strings), with membership and singleton lemmas.
* `Papers.arxiv_2401_08635.knuthAdd` (scoped infix `⊕ₖ`): Knuth's binary operation
  `A ⊕ₖ B = symmDiff (symmDiff A B) (shiftOne (A ∩ B))`, with membership characterizations at
  `0` and successors `n + 1`.
* `Papers.arxiv_2401_08635.knuthAdd_comm`, `empty_knuthAdd`, `knuthAdd_empty`,
  `eq_empty_of_knuthAdd_eq_self`, `knuthAdd_assoc_witness`, and `not_knuthAdd_assoc`:
  commutativity, neutrality (and uniqueness of the neutral element), and non-associativity.
* `Papers.arxiv_2401_08635.symmDiff_eq_empty_iff`, `knuthAdd_eq_empty_iff`,
  `knuthAdd_singleton_inv`, `knuthAdd_example_345`, `mem_of_isLeast_of_knuthAdd_eq_empty`, and
  `min_mem_of_knuthAdd_eq_empty`: the symmetric-difference criterion for `A ⊕ₖ A' = ∅`,
  worked inverse examples, and necessity of `min A ∈ A'` for nonempty `A`.

## Source correspondence

* **Section 1 (Introduction)**: `nat_add_eq_xor_add_and_shiftLeft`.
* **Section 2 (The binary operation $\oplus$ on $\mathcal{P}(\mathbb{N})$)**:
  `shiftOne` and `knuthAdd` with their elementwise API.
* **Section 3 (Basic properties of $\oplus$)**:
  - Section 3.1 (Commutativity): `knuthAdd_comm`.
  - Section 3.2 (Neutral element): `empty_knuthAdd`, `knuthAdd_empty`,
    `eq_empty_of_knuthAdd_eq_self`.
  - Section 3.3 (Non-associativity): `knuthAdd_singleton_zero_self`,
    `knuthAdd_singleton_one_self`, `knuthAdd_singleton_zero_one`, `knuthAdd_singleton_zero_pair`,
    `knuthAdd_assoc_witness`, `not_knuthAdd_assoc`.
* **Section 4 (Inverse elements in $\oplus$, preliminaries)**:
  - Basic observation on symmetric difference: `symmDiff_eq_empty_iff`, `knuthAdd_eq_empty_iff`.
  - Worked inverse examples: `knuthAdd_singleton_inv`, `knuthAdd_example_345`.
  - Necessity of the minimum element belonging to the inverse:
    `mem_of_isLeast_of_knuthAdd_eq_empty`, `min_mem_of_knuthAdd_eq_empty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08635

open scoped symmDiff

/-! ### Section 1: Bitwise Addition Identity -/

private theorem bit_add_bit (a : Bool) (m : ℕ) (b : Bool) (n : ℕ) :
    Nat.bit a m + Nat.bit b n =
      Nat.bit (bne a b) (m + n) + (Nat.bit (a && b) 0 <<< 1) := by
  cases a <;> cases b <;> simp [Nat.bit, Nat.shiftLeft_eq] <;> omega

/-- Knuth's bitwise addition identity: for all natural numbers `a` and `b`,
`a + b = (a ^^^ b) + ((a &&& b) <<< 1)`. -/
theorem nat_add_eq_xor_add_and_shiftLeft (a b : ℕ) :
    a + b = (a ^^^ b) + ((a &&& b) <<< 1) := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit a m ihm =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit b n _ =>
      rw [Nat.xor_bit, Nat.land_bit, bit_add_bit, ihm n]
      cases a <;> cases b <;> simp [Nat.bit, Nat.shiftLeft_eq] <;> omega

/-! ### Section 2: Shift and Knuth Addition on `Set ℕ` -/

/-- The unit shift `A + 1 = {a + 1 | a ∈ A}` on subsets of `ℕ`, simulating left-shift on
infinite binary sequences. -/
def shiftOne (A : Set ℕ) : Set ℕ := (· + 1) '' A

/-- Definitional unfolding of `shiftOne`. -/
theorem shiftOne_def (A : Set ℕ) : shiftOne A = (· + 1) '' A := rfl

/-- Membership characterization for `shiftOne`. -/
@[simp, grind =]
theorem mem_shiftOne (A : Set ℕ) (n : ℕ) : n ∈ shiftOne A ↔ ∃ a ∈ A, a + 1 = n := Iff.rfl

/-- `0` never belongs to `shiftOne A`. -/
@[grind .]
theorem zero_notMem_shiftOne (A : Set ℕ) : 0 ∉ shiftOne A := by
  rintro ⟨a, -, ha⟩
  exact Nat.succ_ne_zero a ha

/-- A successor `n + 1` belongs to `shiftOne A` if and only if `n ∈ A`. -/
@[grind =]
theorem succ_mem_shiftOne (A : Set ℕ) (n : ℕ) : n + 1 ∈ shiftOne A ↔ n ∈ A := by
  simp [mem_shiftOne]

/-- The unit shift of the empty set is empty. -/
@[simp]
theorem shiftOne_empty : shiftOne ∅ = ∅ := by
  ext n
  simp

/-- The unit shift of a singleton `{a}` is `{a + 1}`. -/
@[simp]
theorem shiftOne_singleton (a : ℕ) : shiftOne {a} = {a + 1} := by
  ext n
  simp [eq_comm]

/-- Knuth's non-associative binary operation on subsets of `ℕ`, defined by
`A ⊕ₖ B = (A ∆ B) ∆ ((A ∩ B) + 1)`. -/
def knuthAdd (A B : Set ℕ) : Set ℕ := symmDiff (symmDiff A B) (shiftOne (A ∩ B))

/-- Scoped infix notation `⊕ₖ` for `knuthAdd`. -/
scoped infixl:65 " ⊕ₖ " => knuthAdd

/-- Definitional unfolding of `knuthAdd`. -/
theorem knuthAdd_def (A B : Set ℕ) :
    knuthAdd A B = symmDiff (symmDiff A B) (shiftOne (A ∩ B)) := rfl

/-- Elementwise membership characterization of `knuthAdd A B` via exclusive-or. -/
theorem mem_knuthAdd_iff (A B : Set ℕ) (n : ℕ) :
    n ∈ knuthAdd A B ↔ Xor (Xor (n ∈ A) (n ∈ B)) (n ∈ shiftOne (A ∩ B)) :=
  Iff.rfl

/-- Membership of `0` in `knuthAdd A B` reduces to exclusive-or of membership in `A` and `B`. -/
@[simp, grind =]
theorem zero_mem_knuthAdd (A B : Set ℕ) :
    0 ∈ knuthAdd A B ↔ Xor (0 ∈ A) (0 ∈ B) := by
  rw [mem_knuthAdd_iff]
  simp [Xor]

/-- Membership of `n + 1` in `knuthAdd A B` accounts for carry propagation from `n ∈ A ∩ B`. -/
@[simp, grind =]
theorem succ_mem_knuthAdd (A B : Set ℕ) (n : ℕ) :
    n + 1 ∈ knuthAdd A B ↔ Xor (Xor (n + 1 ∈ A) (n + 1 ∈ B)) (n ∈ A ∧ n ∈ B) := by
  rw [mem_knuthAdd_iff, succ_mem_shiftOne, Set.mem_inter_iff]

/-! ### Section 3: Basic Properties of `knuthAdd` -/

/-- `knuthAdd` is commutative. -/
theorem knuthAdd_comm (A B : Set ℕ) : knuthAdd A B = knuthAdd B A := by
  rw [knuthAdd_def, knuthAdd_def, symmDiff_comm A B, Set.inter_comm A B]

/-- The empty set is a left neutral element for `knuthAdd`. -/
theorem empty_knuthAdd (A : Set ℕ) : knuthAdd ∅ A = A := by
  simp [knuthAdd_def]

/-- The empty set is a right neutral element for `knuthAdd`. -/
theorem knuthAdd_empty (A : Set ℕ) : knuthAdd A ∅ = A := by
  rw [knuthAdd_comm, empty_knuthAdd]

/-- The empty set is the unique neutral element for `knuthAdd`: if `knuthAdd E A = A`,
then `E = ∅`. -/
theorem eq_empty_of_knuthAdd_eq_self {E A : Set ℕ} (h : knuthAdd E A = A) : E = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : n ∈ knuthAdd E A ↔ n ∈ A := by rw [h]
    rcases n with _ | m
    · rw [zero_mem_knuthAdd] at hn
      grind
    · have hm : m ∉ E := ih m (Nat.lt_succ_self m)
      rw [succ_mem_knuthAdd] at hn
      grind

/-- Worked example: `{0} ⊕ₖ {0} = {1}`. -/
theorem knuthAdd_singleton_zero_self : knuthAdd ({0} : Set ℕ) {0} = {1} := by
  simp [knuthAdd_def]

/-- Worked example: `{1} ⊕ₖ {1} = {2}`. -/
theorem knuthAdd_singleton_one_self : knuthAdd ({1} : Set ℕ) {1} = {2} := by
  simp [knuthAdd_def]

/-- Worked example: `{0} ⊕ₖ {1} = {0, 1}`. -/
theorem knuthAdd_singleton_zero_one : knuthAdd ({0} : Set ℕ) {1} = {0, 1} := by
  ext n
  rcases n with _ | m
  · simp [Xor]
  · simp [Xor]
    omega

/-- Worked example: `{0} ⊕ₖ {0, 1} = ∅`. -/
theorem knuthAdd_singleton_zero_pair : knuthAdd ({0} : Set ℕ) {0, 1} = ∅ := by
  ext n
  rcases n with _ | m
  · simp [Xor]
  · simp [Xor]
    omega

/-- Explicit non-associativity witness: `({0} ⊕ₖ {0}) ⊕ₖ {1} = {2}` while
`{0} ⊕ₖ ({0} ⊕ₖ {1}) = ∅`. -/
theorem knuthAdd_assoc_witness :
    knuthAdd (knuthAdd ({0} : Set ℕ) {0}) {1} = {2} ∧
      knuthAdd ({0} : Set ℕ) (knuthAdd {0} {1}) = ∅ := by
  rw [knuthAdd_singleton_zero_self, knuthAdd_singleton_one_self,
    knuthAdd_singleton_zero_one, knuthAdd_singleton_zero_pair]
  exact ⟨rfl, rfl⟩

/-- `knuthAdd` is not associative on `Set ℕ`. -/
theorem not_knuthAdd_assoc :
    ¬ ∀ A B C : Set ℕ, knuthAdd (knuthAdd A B) C = knuthAdd A (knuthAdd B C) := by
  intro hassoc
  obtain ⟨hL, hR⟩ := knuthAdd_assoc_witness
  have heq : ({2} : Set ℕ) = ∅ := hL.symm.trans ((hassoc {0} {0} {1}).trans hR)
  have hmem : (2 : ℕ) ∈ (∅ : Set ℕ) := heq ▸ Set.mem_singleton 2
  exact Set.notMem_empty 2 hmem

/-! ### Section 4: Inverse Preliminaries -/

/-- Two sets have empty symmetric difference if and only if they are equal. -/
theorem symmDiff_eq_empty_iff {α : Type*} (X Y : Set α) : symmDiff X Y = ∅ ↔ X = Y :=
  Set.symmDiff_eq_empty

/-- `knuthAdd A A' = ∅` if and only if `symmDiff A A' = shiftOne (A ∩ A')`. -/
theorem knuthAdd_eq_empty_iff (A A' : Set ℕ) :
    knuthAdd A A' = ∅ ↔ symmDiff A A' = shiftOne (A ∩ A') := by
  rw [knuthAdd_def, symmDiff_eq_empty_iff]

/-- Every singleton `{n}` has `{n, n + 1}` as an inverse under `knuthAdd`. -/
theorem knuthAdd_singleton_inv (n : ℕ) : knuthAdd ({n} : Set ℕ) {n, n + 1} = ∅ := by
  ext k
  rcases k with _ | m
  · simp [Xor]
  · simp [Xor]
    omega

/-- Worked inverse example: `{3, 4, 5} ⊕ₖ {3, 5, 6} = ∅`. -/
theorem knuthAdd_example_345 : knuthAdd ({3, 4, 5} : Set ℕ) {3, 5, 6} = ∅ := by
  ext k
  rcases k with _ | m
  · simp [Xor]
  · simp [Xor]
    omega

/-- If `m` is the least element of `A` and `knuthAdd A A' = ∅`, then `m ∈ A'`. -/
theorem mem_of_isLeast_of_knuthAdd_eq_empty {A A' : Set ℕ} {m : ℕ}
    (hm : IsLeast A m) (h : knuthAdd A A' = ∅) : m ∈ A' := by
  by_contra hmA'
  have hsd : m ∈ symmDiff A A' := Set.mem_symmDiff.mpr (Or.inl ⟨hm.1, hmA'⟩)
  rw [(knuthAdd_eq_empty_iff A A').mp h, mem_shiftOne] at hsd
  obtain ⟨a, ⟨ha, -⟩, ham⟩ := hsd
  have hle : m ≤ a := hm.2 ha
  omega

/-- For any nonempty `A : Set ℕ` with `knuthAdd A A' = ∅`, the minimum element of `A`
belongs to `A'`. -/
theorem min_mem_of_knuthAdd_eq_empty {A A' : Set ℕ} (hA : A.Nonempty)
    (h : knuthAdd A A' = ∅) : WellFounded.min Nat.lt_wfRel.wf A hA ∈ A' := by
  refine mem_of_isLeast_of_knuthAdd_eq_empty ?_ h
  exact ⟨WellFounded.min_mem Nat.lt_wfRel.wf A hA,
    fun x hx => Nat.not_lt.mp (WellFounded.not_lt_min Nat.lt_wfRel.wf A hx)⟩

end Papers.arxiv_2401_08635
