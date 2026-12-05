module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "A
   characterization of permutability of 2-uniform tolerances on posets", arXiv:2402.09496,
   https://arxiv.org/abs/2402.09496. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09496.FiniteTolerances
public import Papers.arxiv_2402_09496.MainTheorem
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Set.Finite.Basic

/-!
# Example 3 (Figure 3): Non-Permuting and Non-Amicable 2-Uniform Tolerances on a 6-Element Poset

This module formalizes Section 4, Example 3 (Figure 3) of Ivan Chajda and Helmut Länger,
*"A characterization of permutability of 2-uniform tolerances on posets"* (`arXiv:2402.09496`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_09496.Example3Poset`,
  `Papers.arxiv_2402_09496.example3Poset_covBy_iff`,
  `Papers.arxiv_2402_09496.example3Poset_not_lattice`: the 6-element non-lattice poset of
  Figure 3.
- `Papers.arxiv_2402_09496.example3T`, `Papers.arxiv_2402_09496.example3S`,
  `Papers.arxiv_2402_09496.example3T_apply`, `Papers.arxiv_2402_09496.example3S_apply`,
  `Papers.arxiv_2402_09496.example3T_isTwoUniform`,
  `Papers.arxiv_2402_09496.example3S_isTwoUniform`: the two `2`-uniform tolerances `T` and `S`.
- `Papers.arxiv_2402_09496.example3_comp_ab`,
  `Papers.arxiv_2402_09496.example3_not_rev_comp_ab`,
  `Papers.arxiv_2402_09496.example3_not_permutes`,
  `Papers.arxiv_2402_09496.example3_not_amicableCond5`,
  `Papers.arxiv_2402_09496.example3_not_amicable`: explicit witness `(a, b) ∈ (T ∘ S) \ (S ∘ T)`
  and failure of `AmicableCond5` (and hence `Amicable`).

## Source correspondence

- `arXiv:2402.09496`, Section 4, Example 3 and Figure 3 -> `Example3Poset`, `example3T`,
  `example3S`, `example3_not_permutes`, `example3_not_amicable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_09496

open Order

/-- Six-element poset from Section 4, Example 3 (Figure 3) of `arXiv:2402.09496`. -/
inductive Example3Poset
  | zero | a | b | c | d | one
  deriving DecidableEq

/-- Finite enumeration of `Example3Poset`. -/
instance : Fintype Example3Poset where
  elems := ⟨([Example3Poset.zero, .a, .b, .c, .d, .one] : List Example3Poset), by decide⟩
  complete x := by cases x <;> decide

/-- Partial order on `Example3Poset` matching the Hasse diagram of Figure 3. -/
instance : PartialOrder Example3Poset where
  le x y := (match x, y with
    | .zero, _ => true
    | .a, .a | .a, .c | .a, .d | .a, .one => true
    | .b, .b | .b, .c | .b, .d | .b, .one => true
    | .c, .c | .c, .one => true
    | .d, .d | .d, .one => true
    | .one, .one => true
    | _, _ => false) = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidable order relation on `Example3Poset`. -/
instance : DecidableLE Example3Poset :=
  fun _ _ ↦ Bool.decEq _ true

/-- Decidable strict order relation on `Example3Poset`. -/
instance : DecidableLT Example3Poset :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private def example3Elems : List Example3Poset :=
  [.zero, .a, .b, .c, .d, .one]

private lemma mem_example3Elems (x : Example3Poset) : x ∈ example3Elems := by
  cases x <;> decide

/-- Covering relations of `Example3Poset` matching Figure 3. -/
theorem example3Poset_covBy_iff (x y : Example3Poset) :
    x ⋖ y ↔
      (x = .zero ∧ y = .a) ∨ (x = .zero ∧ y = .b) ∨
      (x = .a ∧ y = .c) ∨ (x = .a ∧ y = .d) ∨
      (x = .b ∧ y = .c) ∨ (x = .b ∧ y = .d) ∨
      (x = .c ∧ y = .one) ∨ (x = .d ∧ y = .one) := by
  revert x y
  simp only [covBy_iff_list example3Elems mem_example3Elems]
  rw [forall₂_iff_list_all example3Elems mem_example3Elems]
  decide

/-- `Example3Poset` is not a lattice: `a` and `b` have no least upper bound. -/
theorem example3Poset_not_lattice :
    ¬ ∃ w : Example3Poset, IsLUB {Example3Poset.a, Example3Poset.b} w := by
  simp only [isLUB_pair_iff_list example3Elems mem_example3Elems,
    exists_iff_list_any example3Elems mem_example3Elems]
  decide

private def example3Lub : Example3Poset → Example3Poset → Option Example3Poset :=
  computeLub example3Elems

private lemma example3Lub_spec (x z w : Example3Poset) :
    IsLUB {x, z} w ↔ example3Lub x z = some w :=
  isLUB_iff_computeLub_eq_some example3Elems mem_example3Elems x z w

private def example3Glb : Example3Poset → Example3Poset → Option Example3Poset :=
  computeGlb example3Elems

private lemma example3Glb_spec (x z w : Example3Poset) :
    IsGLB {x, z} w ↔ example3Glb x z = some w :=
  isGLB_iff_computeGlb_eq_some example3Elems mem_example3Elems x z w

private def example3TRelb (x y : Example3Poset) : Bool :=
  inPair .zero .a x y || inPair .b .d x y || inPair .c .one x y

private def example3SRelb (x y : Example3Poset) : Bool :=
  inPair .zero .b x y || inPair .a .c x y || inPair .d .one x y

private lemma example3T_rel_iff (x y : Example3Poset) :
    (((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .c ∨ x = .one) ∧ (y = .c ∨ y = .one))) ↔ example3TRelb x y = true := by
  revert x y
  rw [forall₂_iff_list_all example3Elems mem_example3Elems]
  decide

private lemma example3S_rel_iff (x y : Example3Poset) :
    (((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .d ∨ x = .one) ∧ (y = .d ∨ y = .one))) ↔ example3SRelb x y = true := by
  revert x y
  rw [forall₂_iff_list_all example3Elems mem_example3Elems]
  decide

private lemma example3T_valid :
    IsToleranceRel (fun x y : Example3Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .c ∨ x = .one) ∧ (y = .c ∨ y = .one))) :=
  toleranceOfBool_valid example3Elems mem_example3Elems _ example3TRelb example3T_rel_iff
    (by decide) (by decide) example3Lub example3Lub_spec example3Glb example3Glb_spec
    computeChainWit computePairWit (by decide) (by decide) (by decide) (by decide)

private lemma example3S_valid :
    IsToleranceRel (fun x y : Example3Poset ↦
      ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .d ∨ x = .one) ∧ (y = .d ∨ y = .one))) :=
  toleranceOfBool_valid example3Elems mem_example3Elems _ example3SRelb example3S_rel_iff
    (by decide) (by decide) example3Lub example3Lub_spec example3Glb example3Glb_spec
    computeChainWit computePairWit (by decide) (by decide) (by decide) (by decide)

/-- Tolerance `T = {0, a}^2 ∪ {b, d}^2 ∪ {c, 1}^2` on `Example3Poset`. -/
def example3T : Tolerance Example3Poset :=
  Tolerance.mk
    (fun x y : Example3Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .c ∨ x = .one) ∧ (y = .c ∨ y = .one)))
    (by exact example3T_valid.1)
    (by exact example3T_valid.2.1)
    (by exact example3T_valid.2.2.1)
    (by exact example3T_valid.2.2.2.1)
    (by exact example3T_valid.2.2.2.2.1)
    (by exact example3T_valid.2.2.2.2.2)

/-- Tolerance `S = {0, b}^2 ∪ {a, c}^2 ∪ {d, 1}^2` on `Example3Poset`. -/
def example3S : Tolerance Example3Poset :=
  Tolerance.mk
    (fun x y : Example3Poset ↦
      ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .d ∨ x = .one) ∧ (y = .d ∨ y = .one)))
    (by exact example3S_valid.1)
    (by exact example3S_valid.2.1)
    (by exact example3S_valid.2.2.1)
    (by exact example3S_valid.2.2.2.1)
    (by exact example3S_valid.2.2.2.2.1)
    (by exact example3S_valid.2.2.2.2.2)

/-- Evaluation of `example3T`. -/
@[simp, grind =]
theorem example3T_apply (x y : Example3Poset) :
    example3T x y ↔
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .c ∨ x = .one) ∧ (y = .c ∨ y = .one)) :=
  Iff.rfl

/-- Evaluation of `example3S`. -/
@[simp, grind =]
theorem example3S_apply (x y : Example3Poset) :
    example3S x y ↔
      ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .d ∨ x = .one) ∧ (y = .d ∨ y = .one)) :=
  Iff.rfl

private instance instDecidableRelExample3T :
    DecidableRel (fun x y : Example3Poset ↦ example3T x y) :=
  fun x y ↦ inferInstanceAs (Decidable (
    ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
    ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
    ((x = .c ∨ x = .one) ∧ (y = .c ∨ y = .one))))

private instance instDecidableRelExample3S :
    DecidableRel (fun x y : Example3Poset ↦ example3S x y) :=
  fun x y ↦ inferInstanceAs (Decidable (
    ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
    ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
    ((x = .d ∨ x = .one) ∧ (y = .d ∨ y = .one))))

/-- `example3T` is a `2`-uniform tolerance on `Example3Poset`. -/
theorem example3T_isTwoUniform : example3T.IsTwoUniform :=
  isTwoUniformOfBlocks example3Elems mem_example3Elems example3T example3TRelb example3T_rel_iff
    .zero [(.zero, .a), (.b, .d), (.c, .one)] (by decide)

/-- `example3S` is a `2`-uniform tolerance on `Example3Poset`. -/
theorem example3S_isTwoUniform : example3S.IsTwoUniform :=
  isTwoUniformOfBlocks example3Elems mem_example3Elems example3S example3SRelb example3S_rel_iff
    .zero [(.zero, .b), (.a, .c), (.d, .one)] (by decide)

/-- `(a, b)` belongs to `example3T ∘ example3S` via `0`. -/
theorem example3_comp_ab : Relation.Comp example3T example3S .a .b :=
  ⟨.zero, by decide, by decide⟩

/-- `(a, b)` does not belong to `example3S ∘ example3T`. -/
theorem example3_not_rev_comp_ab : ¬ Relation.Comp example3S example3T .a .b := by
  simp only [Relation.Comp, exists_iff_list_any example3Elems mem_example3Elems]
  decide

/-- `example3T` and `example3S` do not permute on `Example3Poset`. -/
theorem example3_not_permutes : ¬ Permute example3T example3S :=
  fun h ↦ example3_not_rev_comp_ab (h ▸ example3_comp_ab)

/-- `0` is a lower `example3T`-neighbor of `a` and a lower `example3S`-neighbor of `b`, while
`a` and `b` have no common upper `(example3S, example3T)`-neighbor, refuting `AmicableCond5`. -/
theorem example3_not_amicableCond5 : ¬ AmicableCond5 example3T example3S := by
  intro h5
  have ha0 : example3T.IsLowerNeighbor .zero .a := by
    rw [Tolerance.isLowerNeighbor_iff, covBy_iff_list example3Elems mem_example3Elems]
    decide
  have hb0 : example3S.IsLowerNeighbor .zero .b := by
    rw [Tolerance.isLowerNeighbor_iff, covBy_iff_list example3Elems mem_example3Elems]
    decide
  obtain ⟨u, hua, hub⟩ := h5 .a .b (by decide) ⟨.zero, ha0, hb0⟩
  have hnot : ¬ ∃ u : Example3Poset,
      (Example3Poset.a ⋖ u ∧ example3S .a u) ∧ (Example3Poset.b ⋖ u ∧ example3T .b u) := by
    simp only [covBy_iff_list example3Elems mem_example3Elems,
      exists_iff_list_any example3Elems mem_example3Elems]
    decide
  exact hnot ⟨u, hua, hub⟩

/-- `example3T` and `example3S` are not amicable on `Example3Poset`. -/
theorem example3_not_amicable : ¬ Amicable example3T example3S :=
  fun h ↦ example3_not_amicableCond5 h.cond5

end Papers.arxiv_2402_09496
