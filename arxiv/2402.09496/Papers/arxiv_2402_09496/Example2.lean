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
# Example 2 (Figure 2): Permuting and Amicable 2-Uniform Tolerances on a 12-Element Poset

This module formalizes Section 4, Example 2 (Figure 2) of Ivan Chajda and Helmut Länger,
*"A characterization of permutability of 2-uniform tolerances on posets"* (`arXiv:2402.09496`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2402_09496.Example2Poset`,
  `Papers.arxiv_2402_09496.example2Poset_covBy_iff`,
  `Papers.arxiv_2402_09496.example2Poset_lub_ab`,
  `Papers.arxiv_2402_09496.example2Poset_not_lattice`,
  `Papers.arxiv_2402_09496.example2Poset_not_glb_ij`: the 12-element non-lattice poset of
  Figure 2.
- `Papers.arxiv_2402_09496.example2T`, `Papers.arxiv_2402_09496.example2S`,
  `Papers.arxiv_2402_09496.example2T_apply`, `Papers.arxiv_2402_09496.example2S_apply`,
  `Papers.arxiv_2402_09496.example2T_isTwoUniform`,
  `Papers.arxiv_2402_09496.example2S_isTwoUniform`: the two `2`-uniform tolerances `T` and `S`.
- `Papers.arxiv_2402_09496.example2_comp_eq`, `Papers.arxiv_2402_09496.example2_permutes`,
  `Papers.arxiv_2402_09496.example2_amicable`: explicit relational composition `T ∘ S = S ∘ T`,
  permutability, and amicability.

## Source correspondence

- `arXiv:2402.09496`, Section 4, Example 2 and Figure 2 -> `Example2Poset`, `example2T`,
  `example2S`, `example2_comp_eq`, `example2_permutes`, `example2_amicable` (note that in
  Figure 2, `{a, b}` has least upper bound `d` because `b ≰ c`, while `{g, h}` lacks a least
  upper bound and `{i, j}` lacks a greatest lower bound).

## Formalization notes

- In Section 4, Example 2 of `arXiv:2402.09496`, the final summand in the displayed formula for
  `T` is printed as `{i, 1}` rather than `{i, 1}^2`. By reflexivity of `T` and the displayed
  composition `T ∘ S`, `{i, 1}^2` is intended and is used in `example2T`.
-/

@[expose] public section

namespace Papers.arxiv_2402_09496

open Order

/-- Twelve-element poset from Section 4, Example 2 (Figure 2) of `arXiv:2402.09496`. -/
inductive Example2Poset
  | zero | a | b | c | d | e | f | g | h | i | j | one
  deriving DecidableEq

/-- Finite enumeration of `Example2Poset`. -/
instance : Fintype Example2Poset where
  elems := ⟨([Example2Poset.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .one] :
    List Example2Poset), by decide⟩
  complete x := by cases x <;> decide

private def example2Elems : List Example2Poset :=
  [.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .one]

private lemma mem_example2Elems (x : Example2Poset) : x ∈ example2Elems := by
  cases x <;> decide

/-- Boolean order relation on `Example2Poset` matching Figure 2. -/
def example2LeB : Example2Poset → Example2Poset → Bool
  | .zero, _ => true
  | .a, .zero | .a, .b => false
  | .a, _ => true
  | .b, .zero | .b, .a | .b, .c => false
  | .b, _ => true
  | .c, .zero | .c, .a | .c, .b | .c, .d => false
  | .c, _ => true
  | .d, .zero | .d, .a | .d, .b | .d, .c => false
  | .d, _ => true
  | .e, .zero | .e, .a | .e, .b | .e, .c | .e, .d => false
  | .e, _ => true
  | .f, .f | .f, .g | .f, .h | .f, .i | .f, .j | .f, .one => true
  | .g, .g | .g, .i | .g, .j | .g, .one => true
  | .h, .h | .h, .i | .h, .j | .h, .one => true
  | .i, .i | .i, .one => true
  | .j, .j | .j, .one => true
  | .one, .one => true
  | _, _ => false

/-- Partial order on `Example2Poset` matching the Hasse diagram of Figure 2. -/
instance : PartialOrder Example2Poset where
  le x y := example2LeB x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z hxy hyz := by
    have h : (example2Elems.all fun u ↦ example2Elems.all fun v ↦ example2Elems.all fun w ↦
        !(example2LeB u v && example2LeB v w) || example2LeB u w) = true := by decide
    have huv := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp h x (mem_example2Elems x)) y (mem_example2Elems y)) z
      (mem_example2Elems z)
    change example2LeB x y = true at hxy
    change example2LeB y z = true at hyz
    change example2LeB x z = true
    rw [hxy, hyz] at huv
    exact huv
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidable order relation on `Example2Poset`. -/
instance : DecidableLE Example2Poset :=
  fun _ _ ↦ Bool.decEq _ true

/-- Decidable strict order relation on `Example2Poset`. -/
instance : DecidableLT Example2Poset :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Covering relations of `Example2Poset` matching Figure 2. -/
theorem example2Poset_covBy_iff (x y : Example2Poset) :
    x ⋖ y ↔
      (x = .zero ∧ y = .a) ∨ (x = .zero ∧ y = .b) ∨
      (x = .a ∧ y = .c) ∨ (x = .a ∧ y = .d) ∨ (x = .b ∧ y = .d) ∨
      (x = .c ∧ y = .e) ∨ (x = .d ∧ y = .e) ∨ (x = .e ∧ y = .f) ∨
      (x = .f ∧ y = .g) ∨ (x = .f ∧ y = .h) ∨
      (x = .g ∧ y = .i) ∨ (x = .g ∧ y = .j) ∨
      (x = .h ∧ y = .i) ∨ (x = .h ∧ y = .j) ∨
      (x = .i ∧ y = .one) ∨ (x = .j ∧ y = .one) := by
  revert x y
  simp only [covBy_iff_list example2Elems mem_example2Elems]
  rw [forall₂_iff_list_all example2Elems mem_example2Elems]
  decide

/-- In `Example2Poset`, `d` is the least upper bound of `{a, b}` (since `b ≰ c`). -/
theorem example2Poset_lub_ab :
    IsLUB {Example2Poset.a, Example2Poset.b} Example2Poset.d := by
  simp only [isLUB_pair_iff_list example2Elems mem_example2Elems]
  decide

/-- `Example2Poset` is not a lattice: `g` and `h` have no least upper bound. -/
theorem example2Poset_not_lattice :
    ¬ ∃ w : Example2Poset, IsLUB {Example2Poset.g, Example2Poset.h} w := by
  simp only [isLUB_pair_iff_list example2Elems mem_example2Elems,
    exists_iff_list_any example2Elems mem_example2Elems]
  decide

/-- Dually, `i` and `j` have no greatest lower bound in `Example2Poset`. -/
theorem example2Poset_not_glb_ij :
    ¬ ∃ w : Example2Poset, IsGLB {Example2Poset.i, Example2Poset.j} w := by
  simp only [isGLB_pair_iff_list example2Elems mem_example2Elems,
    exists_iff_list_any example2Elems mem_example2Elems]
  decide

private def example2Lub : Example2Poset → Example2Poset → Option Example2Poset :=
  computeLub example2Elems

private lemma example2Lub_spec (x z w : Example2Poset) :
    IsLUB {x, z} w ↔ example2Lub x z = some w :=
  isLUB_iff_computeLub_eq_some example2Elems mem_example2Elems x z w

private def example2Glb : Example2Poset → Example2Poset → Option Example2Poset :=
  computeGlb example2Elems

private lemma example2Glb_spec (x z w : Example2Poset) :
    IsGLB {x, z} w ↔ example2Glb x z = some w :=
  isGLB_iff_computeGlb_eq_some example2Elems mem_example2Elems x z w

private def example2TRelb (x y : Example2Poset) : Bool :=
  inPair .zero .a x y || inPair .a .c x y || inPair .b .d x y || inPair .d .e x y ||
    inPair .f .h x y || inPair .g .j x y || inPair .i .one x y

private def example2SRelb (x y : Example2Poset) : Bool :=
  inPair .zero .b x y || inPair .a .d x y || inPair .c .e x y ||
    inPair .f .g x y || inPair .h .j x y || inPair .i .one x y

private lemma example2T_rel_iff (x y : Example2Poset) :
    (((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .d ∨ x = .e) ∧ (y = .d ∨ y = .e)) ∨
      ((x = .f ∨ x = .h) ∧ (y = .f ∨ y = .h)) ∨
      ((x = .g ∨ x = .j) ∧ (y = .g ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one))) ↔ example2TRelb x y = true := by
  revert x y
  rw [forall₂_iff_list_all example2Elems mem_example2Elems]
  decide

private lemma example2S_rel_iff (x y : Example2Poset) :
    (((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .d) ∧ (y = .a ∨ y = .d)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .f ∨ x = .g) ∧ (y = .f ∨ y = .g)) ∨
      ((x = .h ∨ x = .j) ∧ (y = .h ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one))) ↔ example2SRelb x y = true := by
  revert x y
  rw [forall₂_iff_list_all example2Elems mem_example2Elems]
  decide

private lemma example2T_valid :
    IsToleranceRel (fun x y : Example2Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .d ∨ x = .e) ∧ (y = .d ∨ y = .e)) ∨
      ((x = .f ∨ x = .h) ∧ (y = .f ∨ y = .h)) ∨
      ((x = .g ∨ x = .j) ∧ (y = .g ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one))) :=
  toleranceOfBool_valid example2Elems mem_example2Elems _ example2TRelb example2T_rel_iff
    (by decide) (by decide) example2Lub example2Lub_spec example2Glb example2Glb_spec
    computeChainWit computePairWit (by decide) (by decide) (by decide) (by decide)

private lemma example2S_valid :
    IsToleranceRel (fun x y : Example2Poset ↦
      ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .d) ∧ (y = .a ∨ y = .d)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .f ∨ x = .g) ∧ (y = .f ∨ y = .g)) ∨
      ((x = .h ∨ x = .j) ∧ (y = .h ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one))) :=
  toleranceOfBool_valid example2Elems mem_example2Elems _ example2SRelb example2S_rel_iff
    (by decide) (by decide) example2Lub example2Lub_spec example2Glb example2Glb_spec
    computeChainWit computePairWit (by decide) (by decide) (by decide) (by decide)

/-- Tolerance `T = {0, a}^2 ∪ {a, c}^2 ∪ {b, d}^2 ∪ {d, e}^2 ∪ {f, h}^2 ∪ {g, j}^2 ∪ {i, 1}^2`
on `Example2Poset`. -/
def example2T : Tolerance Example2Poset :=
  Tolerance.mk
    (fun x y : Example2Poset ↦
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .d ∨ x = .e) ∧ (y = .d ∨ y = .e)) ∨
      ((x = .f ∨ x = .h) ∧ (y = .f ∨ y = .h)) ∨
      ((x = .g ∨ x = .j) ∧ (y = .g ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one)))
    (by exact example2T_valid.1)
    (by exact example2T_valid.2.1)
    (by exact example2T_valid.2.2.1)
    (by exact example2T_valid.2.2.2.1)
    (by exact example2T_valid.2.2.2.2.1)
    (by exact example2T_valid.2.2.2.2.2)

/-- Tolerance `S = {0, b}^2 ∪ {a, d}^2 ∪ {c, e}^2 ∪ {f, g}^2 ∪ {h, j}^2 ∪ {i, 1}^2`
on `Example2Poset`. -/
def example2S : Tolerance Example2Poset :=
  Tolerance.mk
    (fun x y : Example2Poset ↦
      ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .d) ∧ (y = .a ∨ y = .d)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .f ∨ x = .g) ∧ (y = .f ∨ y = .g)) ∨
      ((x = .h ∨ x = .j) ∧ (y = .h ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one)))
    (by exact example2S_valid.1)
    (by exact example2S_valid.2.1)
    (by exact example2S_valid.2.2.1)
    (by exact example2S_valid.2.2.2.1)
    (by exact example2S_valid.2.2.2.2.1)
    (by exact example2S_valid.2.2.2.2.2)

/-- Evaluation of `example2T`. -/
@[simp, grind =]
theorem example2T_apply (x y : Example2Poset) :
    example2T x y ↔
      ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
      ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
      ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
      ((x = .d ∨ x = .e) ∧ (y = .d ∨ y = .e)) ∨
      ((x = .f ∨ x = .h) ∧ (y = .f ∨ y = .h)) ∨
      ((x = .g ∨ x = .j) ∧ (y = .g ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one)) :=
  Iff.rfl

/-- Evaluation of `example2S`. -/
@[simp, grind =]
theorem example2S_apply (x y : Example2Poset) :
    example2S x y ↔
      ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
      ((x = .a ∨ x = .d) ∧ (y = .a ∨ y = .d)) ∨
      ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
      ((x = .f ∨ x = .g) ∧ (y = .f ∨ y = .g)) ∨
      ((x = .h ∨ x = .j) ∧ (y = .h ∨ y = .j)) ∨
      ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one)) :=
  Iff.rfl

private instance instDecidableRelExample2T :
    DecidableRel (fun x y : Example2Poset ↦ example2T x y) :=
  fun x y ↦ inferInstanceAs (Decidable (
    ((x = .zero ∨ x = .a) ∧ (y = .zero ∨ y = .a)) ∨
    ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
    ((x = .b ∨ x = .d) ∧ (y = .b ∨ y = .d)) ∨
    ((x = .d ∨ x = .e) ∧ (y = .d ∨ y = .e)) ∨
    ((x = .f ∨ x = .h) ∧ (y = .f ∨ y = .h)) ∨
    ((x = .g ∨ x = .j) ∧ (y = .g ∨ y = .j)) ∨
    ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one))))

private instance instDecidableRelExample2S :
    DecidableRel (fun x y : Example2Poset ↦ example2S x y) :=
  fun x y ↦ inferInstanceAs (Decidable (
    ((x = .zero ∨ x = .b) ∧ (y = .zero ∨ y = .b)) ∨
    ((x = .a ∨ x = .d) ∧ (y = .a ∨ y = .d)) ∨
    ((x = .c ∨ x = .e) ∧ (y = .c ∨ y = .e)) ∨
    ((x = .f ∨ x = .g) ∧ (y = .f ∨ y = .g)) ∨
    ((x = .h ∨ x = .j) ∧ (y = .h ∨ y = .j)) ∨
    ((x = .i ∨ x = .one) ∧ (y = .i ∨ y = .one))))

/-- `example2T` is a `2`-uniform tolerance on `Example2Poset`. -/
theorem example2T_isTwoUniform : example2T.IsTwoUniform :=
  isTwoUniformOfBlocks example2Elems mem_example2Elems example2T example2TRelb example2T_rel_iff
    .zero [(.zero, .a), (.a, .c), (.b, .d), (.d, .e), (.f, .h), (.g, .j), (.i, .one)] (by decide)

/-- `example2S` is a `2`-uniform tolerance on `Example2Poset`. -/
theorem example2S_isTwoUniform : example2S.IsTwoUniform :=
  isTwoUniformOfBlocks example2Elems mem_example2Elems example2S example2SRelb example2S_rel_iff
    .zero [(.zero, .b), (.a, .d), (.c, .e), (.f, .g), (.h, .j), (.i, .one)] (by decide)

/-- Explicit relational compositions `example2T ∘ example2S` and `example2S ∘ example2T`. -/
theorem example2_comp_eq :
    Relation.Comp example2T example2S =
      (fun x y : Example2Poset ↦ example2T x y ∨ example2S x y ∨
        (x = .zero ∧ y = .d) ∨ (x = .a ∧ y = .b) ∨ (x = .a ∧ y = .e) ∨
        (x = .b ∧ y = .a) ∨ (x = .c ∧ y = .d) ∨ (x = .d ∧ y = .zero) ∨
        (x = .d ∧ y = .c) ∨ (x = .e ∧ y = .a) ∨ (x = .f ∧ y = .j) ∨
        (x = .g ∧ y = .h) ∨ (x = .h ∧ y = .g) ∨ (x = .j ∧ y = .f)) ∧
    Relation.Comp example2S example2T =
      (fun x y : Example2Poset ↦ example2T x y ∨ example2S x y ∨
        (x = .zero ∧ y = .d) ∨ (x = .a ∧ y = .b) ∨ (x = .a ∧ y = .e) ∨
        (x = .b ∧ y = .a) ∨ (x = .c ∧ y = .d) ∨ (x = .d ∧ y = .zero) ∨
        (x = .d ∧ y = .c) ∨ (x = .e ∧ y = .a) ∨ (x = .f ∧ y = .j) ∨
        (x = .g ∧ y = .h) ∨ (x = .h ∧ y = .g) ∨ (x = .j ∧ y = .f)) := by
  have hTS : ∀ x y : Example2Poset, Relation.Comp example2T example2S x y ↔
      example2T x y ∨ example2S x y ∨
        (x = .zero ∧ y = .d) ∨ (x = .a ∧ y = .b) ∨ (x = .a ∧ y = .e) ∨
        (x = .b ∧ y = .a) ∨ (x = .c ∧ y = .d) ∨ (x = .d ∧ y = .zero) ∨
        (x = .d ∧ y = .c) ∨ (x = .e ∧ y = .a) ∨ (x = .f ∧ y = .j) ∨
        (x = .g ∧ y = .h) ∨ (x = .h ∧ y = .g) ∨ (x = .j ∧ y = .f) := by
    simp only [Relation.Comp, exists_iff_list_any example2Elems mem_example2Elems]
    rw [forall₂_iff_list_all example2Elems mem_example2Elems]
    decide
  have hST : ∀ x y : Example2Poset, Relation.Comp example2S example2T x y ↔
      example2T x y ∨ example2S x y ∨
        (x = .zero ∧ y = .d) ∨ (x = .a ∧ y = .b) ∨ (x = .a ∧ y = .e) ∨
        (x = .b ∧ y = .a) ∨ (x = .c ∧ y = .d) ∨ (x = .d ∧ y = .zero) ∨
        (x = .d ∧ y = .c) ∨ (x = .e ∧ y = .a) ∨ (x = .f ∧ y = .j) ∨
        (x = .g ∧ y = .h) ∨ (x = .h ∧ y = .g) ∨ (x = .j ∧ y = .f) := by
    simp only [Relation.Comp, exists_iff_list_any example2Elems mem_example2Elems]
    rw [forall₂_iff_list_all example2Elems mem_example2Elems]
    decide
  exact ⟨funext fun x ↦ funext fun y ↦ propext (hTS x y),
    funext fun x ↦ funext fun y ↦ propext (hST x y)⟩

/-- `example2T` and `example2S` permute on `Example2Poset`. -/
theorem example2_permutes : Permute example2T example2S :=
  example2_comp_eq.1.trans example2_comp_eq.2.symm

/-- `example2T` and `example2S` are amicable on `Example2Poset`. -/
theorem example2_amicable : Amicable example2T example2S :=
  (permutes_iff_amicable (fun C _ ↦ Set.toFinite C)
    example2T_isTwoUniform example2S_isTwoUniform).mp example2_permutes

end Papers.arxiv_2402_09496
