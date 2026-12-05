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
# Example 1 (Figure 1): Permuting and Amicable 2-Uniform Tolerances on a 9-Element Poset

This module formalizes Section 4, Example 1 (Figure 1) of Ivan Chajda and Helmut Länger,
*"A characterization of permutability of 2-uniform tolerances on posets"* (`arXiv:2402.09496`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_09496.Example1Poset`,
  `Papers.arxiv_2402_09496.example1Poset_covBy_iff`,
  `Papers.arxiv_2402_09496.example1Poset_not_lattice`: the 9-element non-lattice poset of
  Figure 1.
- `Papers.arxiv_2402_09496.example1T`, `Papers.arxiv_2402_09496.example1S`,
  `Papers.arxiv_2402_09496.example1T_apply`, `Papers.arxiv_2402_09496.example1S_apply`,
  `Papers.arxiv_2402_09496.example1T_isTwoUniform`,
  `Papers.arxiv_2402_09496.example1S_isTwoUniform`: the two `2`-uniform tolerances `T` and `S`.
- `Papers.arxiv_2402_09496.example1_comp_eq`, `Papers.arxiv_2402_09496.example1_permutes`,
  `Papers.arxiv_2402_09496.example1_amicable`: explicit relational composition `T ∘ S = S ∘ T`,
  permutability, and amicability.

## Source correspondence

- `arXiv:2402.09496`, Section 4, Example 1 and Figure 1 -> `Example1Poset`, `example1T`,
  `example1S`, `example1_comp_eq`, `example1_permutes`, `example1_amicable`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_09496

open Order

/-- Nine-element poset from Section 4, Example 1 (Figure 1) of `arXiv:2402.09496`. -/
inductive Example1Poset
  | zero | a | b | c | d | e | f | g | one
  deriving DecidableEq

/-- Finite enumeration of `Example1Poset`. -/
instance : Fintype Example1Poset where
  elems := ⟨([Example1Poset.zero, .a, .b, .c, .d, .e, .f, .g, .one] : List Example1Poset),
    by decide⟩
  complete x := by cases x <;> decide

/-- Partial order on `Example1Poset` matching the Hasse diagram of Figure 1. -/
instance : PartialOrder Example1Poset where
  le x y := (match x, y with
    | .zero, _ => true
    | .a, .zero => false
    | .a, _ => true
    | .b, .zero | .b, .a => false
    | .b, _ => true
    | .c, .zero | .c, .a | .c, .b => false
    | .c, _ => true
    | .d, .d | .d, .f | .d, .g | .d, .one => true
    | .e, .e | .e, .f | .e, .g | .e, .one => true
    | .f, .f | .f, .one => true
    | .g, .g | .g, .one => true
    | .one, .one => true
    | _, _ => false) = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidable order relation on `Example1Poset`. -/
instance : DecidableLE Example1Poset :=
  fun _ _ ↦ Bool.decEq _ true

/-- Decidable strict order relation on `Example1Poset`. -/
instance : DecidableLT Example1Poset :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private def example1Elems : List Example1Poset :=
  [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

private lemma mem_example1Elems (x : Example1Poset) : x ∈ example1Elems := by
  cases x <;> decide

/-- Covering relations of `Example1Poset` matching Figure 1. -/
theorem example1Poset_covBy_iff (x y : Example1Poset) :
    x ⋖ y ↔
      (x = .zero ∧ y = .a) ∨ (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .c) ∨
      (x = .c ∧ y = .d) ∨ (x = .c ∧ y = .e) ∨
      (x = .d ∧ y = .f) ∨ (x = .d ∧ y = .g) ∨
      (x = .e ∧ y = .f) ∨ (x = .e ∧ y = .g) ∨
      (x = .f ∧ y = .one) ∨ (x = .g ∧ y = .one) := by
  revert x y
  simp only [covBy_iff_list example1Elems mem_example1Elems]
  rw [forall₂_iff_list_all example1Elems mem_example1Elems]
  decide

/-- `Example1Poset` is not a lattice: `d` and `e` have no least upper bound. -/
theorem example1Poset_not_lattice :
    ¬ ∃ w : Example1Poset, IsLUB {Example1Poset.d, Example1Poset.e} w := by
  simp only [isLUB_pair_iff_list example1Elems mem_example1Elems,
    exists_iff_list_any example1Elems mem_example1Elems]
  decide

private def example1Lub : Example1Poset → Example1Poset → Option Example1Poset :=
  computeLub example1Elems

private lemma example1Lub_spec (x z w : Example1Poset) :
    IsLUB {x, z} w ↔ example1Lub x z = some w :=
  isLUB_iff_computeLub_eq_some example1Elems mem_example1Elems x z w

private def example1Glb : Example1Poset → Example1Poset → Option Example1Poset :=
  computeGlb example1Elems

private lemma example1Glb_spec (x z w : Example1Poset) :
    IsGLB {x, z} w ↔ example1Glb x z = some w :=
  isGLB_iff_computeGlb_eq_some example1Elems mem_example1Elems x z w

private def example1TRelb (x y : Example1Poset) : Bool :=
  inPair .zero .a x y || inPair .a .b x y || inPair .c .e x y ||
    inPair .d .g x y || inPair .f .one x y

private def example1SRelb (x y : Example1Poset) : Bool :=
  inPair .zero .a x y || inPair .a .b x y || inPair .c .e x y ||
    inPair .d .f x y || inPair .g .one x y

private lemma example1T_rel_iff (x y : Example1Poset) :
    (((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .g) ∧ (y = .d ∨ y = .g)) ∨
      ((x = .f ∨ x = .one) ∧ (y = .f ∨ y = .one))) ↔ example1TRelb x y = true := by
  revert x y
  rw [forall₂_iff_list_all example1Elems mem_example1Elems]
  decide

private lemma example1S_rel_iff (x y : Example1Poset) :
    (((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .f) ∧ (y = .d ∨ y = .f)) ∨
      ((x = .g ∨ x = .one) ∧ (y = .g ∨ y = .one))) ↔ example1SRelb x y = true := by
  revert x y
  rw [forall₂_iff_list_all example1Elems mem_example1Elems]
  decide

private lemma example1T_valid :
    IsToleranceRel (fun x y : Example1Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .g) ∧ (y = .d ∨ y = .g)) ∨
      ((x = .f ∨ x = .one) ∧ (y = .f ∨ y = .one))) :=
  toleranceOfBool_valid example1Elems mem_example1Elems _ example1TRelb example1T_rel_iff
    (by decide) (by decide) example1Lub example1Lub_spec example1Glb example1Glb_spec
    computeChainWit computePairWit (by decide) (by decide) (by decide) (by decide)

private lemma example1S_valid :
    IsToleranceRel (fun x y : Example1Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .f) ∧ (y = .d ∨ y = .f)) ∨
      ((x = .g ∨ x = .one) ∧ (y = .g ∨ y = .one))) :=
  toleranceOfBool_valid example1Elems mem_example1Elems _ example1SRelb example1S_rel_iff
    (by decide) (by decide) example1Lub example1Lub_spec example1Glb example1Glb_spec
    computeChainWit computePairWit (by decide) (by decide) (by decide) (by decide)

/-- Tolerance `T = {0, a}^2 ∪ {a, b}^2 ∪ {c, e}^2 ∪ {d, g}^2 ∪ {f, 1}^2` on `Example1Poset`. -/
def example1T : Tolerance Example1Poset :=
  Tolerance.mk
    (fun x y : Example1Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .g) ∧ (y = .d ∨ y = .g)) ∨
      ((x = .f ∨ x = .one) ∧ (y = .f ∨ y = .one)))
    (by exact example1T_valid.1)
    (by exact example1T_valid.2.1)
    (by exact example1T_valid.2.2.1)
    (by exact example1T_valid.2.2.2.1)
    (by exact example1T_valid.2.2.2.2.1)
    (by exact example1T_valid.2.2.2.2.2)

/-- Tolerance `S = {0, a}^2 ∪ {a, b}^2 ∪ {c, e}^2 ∪ {d, f}^2 ∪ {g, 1}^2` on `Example1Poset`. -/
def example1S : Tolerance Example1Poset :=
  Tolerance.mk
    (fun x y : Example1Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .f) ∧ (y = .d ∨ y = .f)) ∨
      ((x = .g ∨ x = .one) ∧ (y = .g ∨ y = .one)))
    (by exact example1S_valid.1)
    (by exact example1S_valid.2.1)
    (by exact example1S_valid.2.2.1)
    (by exact example1S_valid.2.2.2.1)
    (by exact example1S_valid.2.2.2.2.1)
    (by exact example1S_valid.2.2.2.2.2)

/-- Evaluation of `example1T`. -/
@[simp, grind =]
theorem example1T_apply (x y : Example1Poset) :
    example1T x y ↔
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .g) ∧ (y = .d ∨ y = .g)) ∨
      ((x = .f ∨ x = .one) ∧ (y = .f ∨ y = .one)) :=
  Iff.rfl

/-- Evaluation of `example1S`. -/
@[simp, grind =]
theorem example1S_apply (x y : Example1Poset) :
    example1S x y ↔
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .d ∨ x = .f) ∧ (y = .d ∨ y = .f)) ∨
      ((x = .g ∨ x = .one) ∧ (y = .g ∨ y = .one)) :=
  Iff.rfl

private instance instDecidableRelExample1T :
    DecidableRel (fun x y : Example1Poset ↦ example1T x y) :=
  fun x y ↦ inferInstanceAs (Decidable (
    ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
    ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
    ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
    ((x = .d ∨ x = .g) ∧ (y = .d ∨ y = .g)) ∨
    ((x = .f ∨ x = .one) ∧ (y = .f ∨ y = .one))))

private instance instDecidableRelExample1S :
    DecidableRel (fun x y : Example1Poset ↦ example1S x y) :=
  fun x y ↦ inferInstanceAs (Decidable (
    ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
    ((x = .a ∨ x = .b) ∧ (y = .a ∨ y = .b)) ∨
    ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
    ((x = .d ∨ x = .f) ∧ (y = .d ∨ y = .f)) ∨
    ((x = .g ∨ x = .one) ∧ (y = .g ∨ y = .one))))

/-- `example1T` is a `2`-uniform tolerance on `Example1Poset`. -/
theorem example1T_isTwoUniform : example1T.IsTwoUniform :=
  isTwoUniformOfBlocks example1Elems mem_example1Elems example1T example1TRelb example1T_rel_iff
    .zero [(.zero, .a), (.a, .b), (.c, .e), (.d, .g), (.f, .one)] (by decide)

/-- `example1S` is a `2`-uniform tolerance on `Example1Poset`. -/
theorem example1S_isTwoUniform : example1S.IsTwoUniform :=
  isTwoUniformOfBlocks example1Elems mem_example1Elems example1S example1SRelb example1S_rel_iff
    .zero [(.zero, .a), (.a, .b), (.c, .e), (.d, .f), (.g, .one)] (by decide)

/-- Explicit relational compositions `example1T ∘ example1S` and `example1S ∘ example1T`. -/
theorem example1_comp_eq :
    Relation.Comp example1T example1S =
      (fun x y : Example1Poset ↦ example1T x y ∨ example1S x y ∨
        (x = .zero ∧ y = .b) ∨ (x = .b ∧ y = .zero) ∨ (x = .d ∧ y = .one) ∨
        (x = .f ∧ y = .g) ∨ (x = .g ∧ y = .f) ∨ (x = .one ∧ y = .d)) ∧
    Relation.Comp example1S example1T =
      (fun x y : Example1Poset ↦ example1T x y ∨ example1S x y ∨
        (x = .zero ∧ y = .b) ∨ (x = .b ∧ y = .zero) ∨ (x = .d ∧ y = .one) ∨
        (x = .f ∧ y = .g) ∨ (x = .g ∧ y = .f) ∨ (x = .one ∧ y = .d)) := by
  have hTS : ∀ x y : Example1Poset, Relation.Comp example1T example1S x y ↔
      example1T x y ∨ example1S x y ∨
        (x = .zero ∧ y = .b) ∨ (x = .b ∧ y = .zero) ∨ (x = .d ∧ y = .one) ∨
        (x = .f ∧ y = .g) ∨ (x = .g ∧ y = .f) ∨ (x = .one ∧ y = .d) := by
    simp only [Relation.Comp, exists_iff_list_any example1Elems mem_example1Elems]
    rw [forall₂_iff_list_all example1Elems mem_example1Elems]
    decide
  have hST : ∀ x y : Example1Poset, Relation.Comp example1S example1T x y ↔
      example1T x y ∨ example1S x y ∨
        (x = .zero ∧ y = .b) ∨ (x = .b ∧ y = .zero) ∨ (x = .d ∧ y = .one) ∨
        (x = .f ∧ y = .g) ∨ (x = .g ∧ y = .f) ∨ (x = .one ∧ y = .d) := by
    simp only [Relation.Comp, exists_iff_list_any example1Elems mem_example1Elems]
    rw [forall₂_iff_list_all example1Elems mem_example1Elems]
    decide
  exact ⟨funext fun x ↦ funext fun y ↦ propext (hTS x y),
    funext fun x ↦ funext fun y ↦ propext (hST x y)⟩

/-- `example1T` and `example1S` permute on `Example1Poset`. -/
theorem example1_permutes : Permute example1T example1S :=
  example1_comp_eq.1.trans example1_comp_eq.2.symm

/-- `example1T` and `example1S` are amicable on `Example1Poset`. -/
theorem example1_amicable : Amicable example1T example1S :=
  (permutes_iff_amicable (fun C _ ↦ Set.toFinite C)
    example1T_isTwoUniform example1S_isTwoUniform).mp example1_permutes

end Papers.arxiv_2402_09496
