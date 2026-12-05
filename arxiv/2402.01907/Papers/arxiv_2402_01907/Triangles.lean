module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekalign Regasa Ashale, Girum Aklilu Abebe,
   Kolluru Venkateswarlu, "Geometry of Autometrized Lattice Ordered Monoids", arXiv:2402.01907
   (v1, 2024-02-02), https://arxiv.org/abs/2402.01907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Order.Nat
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.SetNotation
public import Papers.arxiv_2402_01907.Defs

/-!
# Triangles, Subgeometries, Fixity, Chains, and the Ptolemaic Property in AL-Monoids

This module formalizes the triangle geometry, subgeometry theory, chain characterizations, and
Ptolemaic inequalities of Section 3 (`\section{Result}`, lines 189–246, 253–258, and 309–320) of
Tekalign Regasa Ashale, Girum Aklilu Abebe, and Kolluru Venkateswarlu, *Geometry of Autometrized
Lattice Ordered Monoids* (`arXiv:2402.01907v1`), under standard Lean axioms.

All declarations live strictly inside `namespace Papers.arxiv_2402_01907`.

## Main declarations

* `Papers.arxiv_2402_01907.IsSubgeometry`: subsets `S : Set A` closed under the autometric
  operation `⋆`, together with closure under intersections and the containment of `0` in every
  nonempty subgeometry.
* `Papers.arxiv_2402_01907.IsTriangle`, `Papers.arxiv_2402_01907.HasFixity`,
  `Papers.arxiv_2402_01907.IsEquilateralTriangle`,
  `Papers.arxiv_2402_01907.IsIsoscelesTriangle`, and
  `Papers.arxiv_2402_01907.SidesAddEqSup`: predicates for non-degenerate triangles, fixity,
  equilateral and isosceles triangles, and triangles whose pairwise side sums coincide with their
  joins, with full dihedral permutation APIs.
* `Papers.arxiv_2402_01907.hasFixity_iff_sup_eq_and_inf_eq_zero`,
  `Papers.arxiv_2402_01907.IsTriangle.hasFixity_iff_hasFixity_autometric_and_isSubgeometry`, and
  `Papers.arxiv_2402_01907.hasFixity_tfae`: three-way characterization of triangles with fixity in
  any `ALMonoid`, accompanied by the concrete non-degenerate witness `((1, 0), (0, 1), (1, 1))` in
  `ℤ × ℤ`.
* `Papers.arxiv_2402_01907.eq_of_autometric_eq_of_autometric_eq`,
  `Papers.arxiv_2402_01907.not_isEquilateralTriangle`, and
  `Papers.arxiv_2402_01907.not_exists_isEquilateralTriangle`: non-existence of equilateral
  triangles in any `ALMonoid`.
* `Papers.arxiv_2402_01907.isChain_univ_iff_not_exists_hasFixity` and
  `Papers.arxiv_2402_01907.total_le_iff_not_exists_hasFixity`: an `ALMonoid` is a chain if and
  only if it admits no triangle with fixity.
* `Papers.arxiv_2402_01907.isChain_univ_of_forall_isIsoscelesTriangle`,
  `Papers.arxiv_2402_01907.total_le_of_forall_isIsoscelesTriangle`,
  `Papers.arxiv_2402_01907.isIsoscelesTriangle_godelChain`, and
  `Papers.arxiv_2402_01907.sidesAddEqSup_godelChain`: every `ALMonoid` in which all triangles are
  isosceles is a chain, together with the converse non-vacuity witness on `GodelChain L` showing
  that every triangle in a Gödel / Brouwerian chain is isosceles and satisfies `SidesAddEqSup`.
* `Papers.arxiv_2402_01907.IsPtolemaic`,
  `Papers.arxiv_2402_01907.LatticeAutometrizedAlgebra.isPtolemaic`, and
  `Papers.arxiv_2402_01907.ALMonoid.isPtolemaic`: Ptolemaic property with meet as multiplication
  for every lattice-ordered autometrized algebra and every `ALMonoid`.

## Source correspondence

* `main.tex`, lines 189–191 (Definition 3.1): `IsSubgeometry` and
  closure lemmas.
* `main.tex`, line 192: `IsTriangle`.
* `main.tex`, lines 193–217 (Theorem 3.2): `HasFixity`,
  `hasFixity_iff_sup_eq_and_inf_eq_zero`,
  `IsTriangle.hasFixity_iff_hasFixity_autometric_and_isSubgeometry`,
  `IsTriangle.hasFixity_iff_isTriangle_hasFixity_autometric_and_isSubgeometry`, and
  `hasFixity_tfae`. Note that the parenthetical remark `(where x * y = |x - y|)` at the end of item
  `iii` on line 198 is an editorial carryover from Swamy's commutative $\ell$-group formulation;
  the theorem and proof on lines 200–215 work natively with the `ALMonoid` autometric `⋆`.
* `main.tex`, lines 219–229 (Theorem 3.3): `IsEquilateralTriangle`,
  `eq_of_autometric_eq_of_autometric_eq`, `not_isEquilateralTriangle`, and
  `not_exists_isEquilateralTriangle`.
* `main.tex`, lines 230–239 (Theorem 3.4):
  `hasFixity_triangle_of_incomparable`, `isChain_univ_iff_not_exists_hasFixity`, and
  `total_le_iff_not_exists_hasFixity`.
* `main.tex`, lines 241–246 (Theorem 3.5): `IsIsoscelesTriangle`,
  `not_isIsoscelesTriangle_sup_inf_left_of_incomparable`,
  `isChain_univ_of_forall_isIsoscelesTriangle`, and `total_le_of_forall_isIsoscelesTriangle`.
* `main.tex`, lines 253–258 (side-sum hypothesis of Lemma 3.8):
  `SidesAddEqSup`, `sidesAddEqSup_godelChain`, and `isIsoscelesTriangle_godelChain`.
* `main.tex`, lines 309–320 (Definition 3.18 and Theorem 3.19):
  `IsPtolemaic`, `LatticeAutometrizedAlgebra.isPtolemaic`, and `ALMonoid.isPtolemaic`.

## Formalization Notes

* In `main.tex`, lines 309–314 (Definition 3.18), the third displayed
  Ptolemaic inequality on line 312 is typeset as
  `(a \ast d) \wedge (b \ast c) \le (a \ast c) \wedge c \wedge d \ast b + a \ast b \wedge c \ast d`
  (with a duplicated `\wedge c`, alongside a missing closing parenthesis at the end of the first
  displayed line). Taken literally with `\wedge c`, the inequality does not hold in the `ALMonoid`
  `ℤ`, even for nonnegative elements `(a, b, c, d) = (2, 2, 0, 3)` or pairwise distinct nonnegative
  elements `(a, b, c, d) = (1, 2, 0, 4)` (see `not_forall_ptolemaic_extra_inf_nonneg` and
  `not_forall_ptolemaic_extra_inf_distinct_nonneg`). `IsPtolemaic` formalizes the intended
  symmetric third Ptolemaic inequality
  `(a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d))` used in the proof on lines
  317–319.
-/

@[expose] public section

namespace Papers.arxiv_2402_01907

/-! ### Subgeometries -/

/-- A subset `S` of a type equipped with an autometric operation `⋆` is a subgeometry if `S` is
closed under `⋆`. -/
def IsSubgeometry {A : Type*} [HasAutometric A] (S : Set A) : Prop :=
  ∀ ⦃a : A⦄, a ∈ S → ∀ ⦃b : A⦄, b ∈ S → a ⋆ b ∈ S

/-- Definitional unfolding of `IsSubgeometry`. -/
theorem isSubgeometry_def {A : Type*} [HasAutometric A] (S : Set A) :
    IsSubgeometry S = ∀ ⦃a : A⦄, a ∈ S → ∀ ⦃b : A⦄, b ∈ S → a ⋆ b ∈ S := rfl

/-- Membership characterization of `IsSubgeometry`. -/
@[simp, grind =]
theorem isSubgeometry_iff {A : Type*} [HasAutometric A] {S : Set A} :
    IsSubgeometry S ↔ ∀ ⦃a : A⦄, a ∈ S → ∀ ⦃b : A⦄, b ∈ S → a ⋆ b ∈ S := Iff.rfl

/-- Closure of a subgeometry under the autometric operation `⋆`. -/
theorem IsSubgeometry.autometric_mem {A : Type*} [HasAutometric A] {S : Set A}
    (hS : IsSubgeometry S) {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⋆ b ∈ S :=
  hS ha hb

/-- The empty set is a subgeometry. -/
theorem isSubgeometry_empty {A : Type*} [HasAutometric A] : IsSubgeometry (∅ : Set A) := by
  intro _ ha
  exact False.elim ha

/-- The whole carrier `Set.univ` is a subgeometry. -/
theorem isSubgeometry_univ {A : Type*} [HasAutometric A] : IsSubgeometry (Set.univ : Set A) :=
  fun _ _ _ _ => trivial

/-- Binary intersections of subgeometries are subgeometries. -/
theorem IsSubgeometry.inter {A : Type*} [HasAutometric A] {S T : Set A}
    (hS : IsSubgeometry S) (hT : IsSubgeometry T) : IsSubgeometry (S ∩ T) :=
  fun _ ha _ hb => ⟨hS ha.1 hb.1, hT ha.2 hb.2⟩

/-- Arbitrary intersections `⋂₀ ℱ` of families of subgeometries are subgeometries. -/
theorem IsSubgeometry.sInter {A : Type*} [HasAutometric A] {ℱ : Set (Set A)}
    (hℱ : ∀ S ∈ ℱ, IsSubgeometry S) : IsSubgeometry (⋂₀ ℱ) :=
  fun _ ha _ hb S hS => hℱ S hS (ha S hS) (hb S hS)

/-- Indexed intersections `⋂ i, S i` of subgeometries are subgeometries. -/
theorem IsSubgeometry.iInter {ι : Sort*} {A : Type*} [HasAutometric A] {S : ι → Set A}
    (hS : ∀ i, IsSubgeometry (S i)) : IsSubgeometry (⋂ i, S i) := by
  intro a ha b hb
  rw [Set.mem_iInter] at ha hb ⊢
  exact fun i => hS i (ha i) (hb i)

/-- In any autometrized algebra (and hence any `ALMonoid`), `{0}` is a subgeometry. -/
theorem isSubgeometry_singleton_zero {A : Type*} [AutometrizedAlgebra A] :
    IsSubgeometry ({(0 : A)} : Set A) := by
  intro a ha b hb
  rw [Set.mem_singleton_iff] at ha hb ⊢
  rw [ha, hb]
  exact AutometrizedAlgebra.autometric_self 0

/-- Every nonempty subgeometry of an autometrized algebra (and hence of an `ALMonoid`) contains
`0`. -/
theorem zero_mem_of_isSubgeometry_nonempty {A : Type*} [AutometrizedAlgebra A] {S : Set A}
    (hS : IsSubgeometry S) (hne : S.Nonempty) : (0 : A) ∈ S := by
  rcases hne with ⟨a, ha⟩
  rw [← AutometrizedAlgebra.autometric_self a]
  exact hS ha ha

/-! ### Triangles, fixity, equilateral and isosceles predicates, and side-join sums -/

/-- Three elements `a, b, c` form a triangle if they are pairwise distinct. -/
def IsTriangle {A : Type*} (a b c : A) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a

/-- Definitional unfolding of `IsTriangle`. -/
theorem isTriangle_def {A : Type*} (a b c : A) :
    IsTriangle a b c = (a ≠ b ∧ b ≠ c ∧ c ≠ a) := rfl

/-- Pairwise-distinctness characterization of `IsTriangle`. -/
@[simp, grind =]
theorem isTriangle_iff {A : Type*} {a b c : A} :
    IsTriangle a b c ↔ a ≠ b ∧ b ≠ c ∧ c ≠ a := Iff.rfl

namespace IsTriangle

/-- First and second vertices of a triangle are distinct. -/
theorem ne_left_mid {A : Type*} {a b c : A} (h : IsTriangle a b c) : a ≠ b := h.1

/-- Second and third vertices of a triangle are distinct. -/
theorem ne_mid_right {A : Type*} {a b c : A} (h : IsTriangle a b c) : b ≠ c := h.2.1

/-- Third and first vertices of a triangle are distinct. -/
theorem ne_right_left {A : Type*} {a b c : A} (h : IsTriangle a b c) : c ≠ a := h.2.2

/-- First and third vertices of a triangle are distinct. -/
theorem ne_left_right {A : Type*} {a b c : A} (h : IsTriangle a b c) : a ≠ c := h.2.2.symm

/-- Cyclic rotation `(a, b, c) ↦ (b, c, a)` preserves `IsTriangle`. -/
theorem rotate {A : Type*} {a b c : A} (h : IsTriangle a b c) : IsTriangle b c a :=
  ⟨h.2.1, h.2.2, h.1⟩

/-- Inverse cyclic rotation `(a, b, c) ↦ (c, a, b)` preserves `IsTriangle`. -/
theorem rotate_twice {A : Type*} {a b c : A} (h : IsTriangle a b c) : IsTriangle c a b :=
  h.rotate.rotate

/-- Swapping the first two vertices `(a, b, c) ↦ (b, a, c)` preserves `IsTriangle`. -/
theorem swap_left {A : Type*} {a b c : A} (h : IsTriangle a b c) : IsTriangle b a c :=
  ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩

/-- Swapping the last two vertices `(a, b, c) ↦ (a, c, b)` preserves `IsTriangle`. -/
theorem swap_right {A : Type*} {a b c : A} (h : IsTriangle a b c) : IsTriangle a c b :=
  ⟨h.2.2.symm, h.2.1.symm, h.1.symm⟩

/-- Reversing the order of vertices `(a, b, c) ↦ (c, b, a)` preserves `IsTriangle`. -/
theorem swap_outer {A : Type*} {a b c : A} (h : IsTriangle a b c) : IsTriangle c b a :=
  ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩

end IsTriangle

/-- A triple `(a, b, c)` has fixity if each vertex equals the autometric distance between the other
two: `a ⋆ b = c`, `b ⋆ c = a`, and `c ⋆ a = b`. -/
def HasFixity {A : Type*} [HasAutometric A] (a b c : A) : Prop :=
  a ⋆ b = c ∧ b ⋆ c = a ∧ c ⋆ a = b

/-- Definitional unfolding of `HasFixity`. -/
theorem hasFixity_def {A : Type*} [HasAutometric A] (a b c : A) :
    HasFixity a b c = (a ⋆ b = c ∧ b ⋆ c = a ∧ c ⋆ a = b) := rfl

/-- Equational characterization of `HasFixity`. -/
@[simp, grind =]
theorem hasFixity_iff {A : Type*} [HasAutometric A] {a b c : A} :
    HasFixity a b c ↔ a ⋆ b = c ∧ b ⋆ c = a ∧ c ⋆ a = b := Iff.rfl

namespace HasFixity

/-- Cyclic rotation `(a, b, c) ↦ (b, c, a)` preserves `HasFixity`. -/
theorem rotate {A : Type*} [HasAutometric A] {a b c : A} (h : HasFixity a b c) :
    HasFixity b c a :=
  ⟨h.2.1, h.2.2, h.1⟩

/-- Inverse cyclic rotation `(a, b, c) ↦ (c, a, b)` preserves `HasFixity`. -/
theorem rotate_twice {A : Type*} [HasAutometric A] {a b c : A} (h : HasFixity a b c) :
    HasFixity c a b :=
  h.rotate.rotate

/-- Swapping the first two arguments preserves `HasFixity` in any autometrized algebra. -/
theorem swap_left {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : HasFixity a b c) :
    HasFixity b a c :=
  ⟨(AutometrizedAlgebra.autometric_comm b a).trans h.1,
    (AutometrizedAlgebra.autometric_comm a c).trans h.2.2,
    (AutometrizedAlgebra.autometric_comm c b).trans h.2.1⟩

/-- Swapping the last two arguments preserves `HasFixity` in any autometrized algebra. -/
theorem swap_right {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : HasFixity a b c) :
    HasFixity a c b :=
  h.rotate.swap_left.rotate_twice

/-- Reversing the arguments `(a, b, c) ↦ (c, b, a)` preserves `HasFixity` in any autometrized
algebra. -/
theorem swap_outer {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : HasFixity a b c) :
    HasFixity c b a :=
  h.swap_left.rotate_twice

/-- First element of a triple with fixity in an autometrized algebra is nonnegative. -/
theorem nonneg_left {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : HasFixity a b c) :
    0 ≤ a :=
  h.2.1 ▸ AutometrizedAlgebra.autometric_nonneg b c

/-- Second element of a triple with fixity in an autometrized algebra is nonnegative. -/
theorem nonneg_mid {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : HasFixity a b c) :
    0 ≤ b :=
  h.2.2 ▸ AutometrizedAlgebra.autometric_nonneg c a

/-- Third element of a triple with fixity in an autometrized algebra is nonnegative. -/
theorem nonneg_right {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : HasFixity a b c) :
    0 ≤ c :=
  h.1 ▸ AutometrizedAlgebra.autometric_nonneg a b

/-- First vertex of a triangle with fixity in a lattice-ordered autometrized algebra is strictly
positive. -/
theorem pos_left {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : HasFixity a b c) (htri : IsTriangle a b c) : 0 < a :=
  lt_of_le_of_ne h.nonneg_left fun h0 =>
    htri.2.1 (AutometrizedAlgebra.eq_of_autometric_eq_zero (h.2.1.trans h0.symm))

/-- Second vertex of a triangle with fixity in a lattice-ordered autometrized algebra is strictly
positive. -/
theorem pos_mid {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : HasFixity a b c) (htri : IsTriangle a b c) : 0 < b :=
  h.rotate.pos_left htri.rotate

/-- Third vertex of a triangle with fixity in a lattice-ordered autometrized algebra is strictly
positive. -/
theorem pos_right {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : HasFixity a b c) (htri : IsTriangle a b c) : 0 < c :=
  h.rotate_twice.pos_left htri.rotate_twice

end HasFixity

/-- Three elements `a, b, c` form an equilateral triangle if they are pairwise distinct and all
three autometric side lengths coincide: `a ⋆ b = b ⋆ c = c ⋆ a`. -/
def IsEquilateralTriangle {A : Type*} [HasAutometric A] (a b c : A) : Prop :=
  IsTriangle a b c ∧ a ⋆ b = b ⋆ c ∧ b ⋆ c = c ⋆ a

/-- Definitional unfolding of `IsEquilateralTriangle`. -/
theorem isEquilateralTriangle_def {A : Type*} [HasAutometric A] (a b c : A) :
    IsEquilateralTriangle a b c = (IsTriangle a b c ∧ a ⋆ b = b ⋆ c ∧ b ⋆ c = c ⋆ a) := rfl

/-- Characterization of `IsEquilateralTriangle`. -/
@[simp, grind =]
theorem isEquilateralTriangle_iff {A : Type*} [HasAutometric A] {a b c : A} :
    IsEquilateralTriangle a b c ↔ IsTriangle a b c ∧ a ⋆ b = b ⋆ c ∧ b ⋆ c = c ⋆ a := Iff.rfl

/-- An equilateral triangle is a triangle. -/
theorem IsEquilateralTriangle.isTriangle {A : Type*} [HasAutometric A] {a b c : A}
    (h : IsEquilateralTriangle a b c) : IsTriangle a b c :=
  h.1

/-- Cyclic rotation `(a, b, c) ↦ (b, c, a)` preserves `IsEquilateralTriangle`. -/
theorem IsEquilateralTriangle.rotate {A : Type*} [HasAutometric A] {a b c : A}
    (h : IsEquilateralTriangle a b c) : IsEquilateralTriangle b c a :=
  ⟨h.1.rotate, h.2.2, (h.2.1.trans h.2.2).symm⟩

/-- Three elements `a, b, c` form an isosceles triangle if they are pairwise distinct and at least
two of the autometric side lengths `a ⋆ b`, `b ⋆ c`, `c ⋆ a` are equal. -/
def IsIsoscelesTriangle {A : Type*} [HasAutometric A] (a b c : A) : Prop :=
  IsTriangle a b c ∧ (a ⋆ b = b ⋆ c ∨ b ⋆ c = c ⋆ a ∨ c ⋆ a = a ⋆ b)

/-- Definitional unfolding of `IsIsoscelesTriangle`. -/
theorem isIsoscelesTriangle_def {A : Type*} [HasAutometric A] (a b c : A) :
    IsIsoscelesTriangle a b c =
      (IsTriangle a b c ∧ (a ⋆ b = b ⋆ c ∨ b ⋆ c = c ⋆ a ∨ c ⋆ a = a ⋆ b)) := rfl

/-- Characterization of `IsIsoscelesTriangle`. -/
@[simp, grind =]
theorem isIsoscelesTriangle_iff {A : Type*} [HasAutometric A] {a b c : A} :
    IsIsoscelesTriangle a b c ↔
      IsTriangle a b c ∧ (a ⋆ b = b ⋆ c ∨ b ⋆ c = c ⋆ a ∨ c ⋆ a = a ⋆ b) := Iff.rfl

/-- Every equilateral triangle is isosceles. -/
theorem IsEquilateralTriangle.isIsoscelesTriangle {A : Type*} [HasAutometric A] {a b c : A}
    (h : IsEquilateralTriangle a b c) : IsIsoscelesTriangle a b c :=
  ⟨h.1, Or.inl h.2.1⟩

namespace IsIsoscelesTriangle

/-- An isosceles triangle is a triangle. -/
theorem isTriangle {A : Type*} [HasAutometric A] {a b c : A} (h : IsIsoscelesTriangle a b c) :
    IsTriangle a b c :=
  h.1

/-- Cyclic rotation `(a, b, c) ↦ (b, c, a)` preserves `IsIsoscelesTriangle`. -/
theorem rotate {A : Type*} [HasAutometric A] {a b c : A} (h : IsIsoscelesTriangle a b c) :
    IsIsoscelesTriangle b c a := by
  refine ⟨h.1.rotate, ?_⟩
  rcases h.2 with h1 | h2 | h3
  · exact Or.inr (Or.inr h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)

/-- Inverse cyclic rotation `(a, b, c) ↦ (c, a, b)` preserves `IsIsoscelesTriangle`. -/
theorem rotate_twice {A : Type*} [HasAutometric A] {a b c : A} (h : IsIsoscelesTriangle a b c) :
    IsIsoscelesTriangle c a b :=
  h.rotate.rotate

/-- Swapping the first two vertices preserves `IsIsoscelesTriangle` in any autometrized algebra. -/
theorem swap_left {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : IsIsoscelesTriangle a b c) :
    IsIsoscelesTriangle b a c := by
  refine ⟨h.1.swap_left, ?_⟩
  have hab : b ⋆ a = a ⋆ b := AutometrizedAlgebra.autometric_comm b a
  have hac : a ⋆ c = c ⋆ a := AutometrizedAlgebra.autometric_comm a c
  have hcb : c ⋆ b = b ⋆ c := AutometrizedAlgebra.autometric_comm c b
  rw [hab, hac, hcb]
  rcases h.2 with h1 | h2 | h3
  · exact Or.inr (Or.inr h1.symm)
  · exact Or.inr (Or.inl h2.symm)
  · exact Or.inl h3.symm

/-- Swapping the last two vertices preserves `IsIsoscelesTriangle` in any autometrized algebra. -/
theorem swap_right {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : IsIsoscelesTriangle a b c) :
    IsIsoscelesTriangle a c b :=
  h.rotate.swap_left.rotate_twice

/-- Reversing the order of vertices preserves `IsIsoscelesTriangle` in any autometrized algebra. -/
theorem swap_outer {A : Type*} [AutometrizedAlgebra A] {a b c : A} (h : IsIsoscelesTriangle a b c) :
    IsIsoscelesTriangle c b a :=
  h.swap_left.rotate_twice

end IsIsoscelesTriangle

/-- Predicate asserting that for three points `a, b, c`, the sum of any two of the autometric side
lengths `a ⋆ b`, `a ⋆ c`, `b ⋆ c` equals their binary join. -/
def SidesAddEqSup {A : Type*} [Add A] [Max A] [HasAutometric A] (a b c : A) : Prop :=
  (a ⋆ b) + (a ⋆ c) = (a ⋆ b) ⊔ (a ⋆ c) ∧
    (a ⋆ b) + (b ⋆ c) = (a ⋆ b) ⊔ (b ⋆ c) ∧
    (a ⋆ c) + (b ⋆ c) = (a ⋆ c) ⊔ (b ⋆ c)

/-- Definitional unfolding of `SidesAddEqSup`. -/
theorem sidesAddEqSup_def {A : Type*} [Add A] [Max A] [HasAutometric A] (a b c : A) :
    SidesAddEqSup a b c =
      ((a ⋆ b) + (a ⋆ c) = (a ⋆ b) ⊔ (a ⋆ c) ∧
        (a ⋆ b) + (b ⋆ c) = (a ⋆ b) ⊔ (b ⋆ c) ∧
        (a ⋆ c) + (b ⋆ c) = (a ⋆ c) ⊔ (b ⋆ c)) := rfl

/-- Equational characterization of `SidesAddEqSup`. -/
@[simp, grind =]
theorem sidesAddEqSup_iff {A : Type*} [Add A] [Max A] [HasAutometric A] {a b c : A} :
    SidesAddEqSup a b c ↔
      (a ⋆ b) + (a ⋆ c) = (a ⋆ b) ⊔ (a ⋆ c) ∧
        (a ⋆ b) + (b ⋆ c) = (a ⋆ b) ⊔ (b ⋆ c) ∧
        (a ⋆ c) + (b ⋆ c) = (a ⋆ c) ⊔ (b ⋆ c) := Iff.rfl

namespace SidesAddEqSup

/-- Swapping the first two vertices preserves `SidesAddEqSup` in any lattice-ordered autometrized
algebra. -/
theorem swap_left {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : SidesAddEqSup a b c) : SidesAddEqSup b a c := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [LatticeAutometrizedAlgebra.autometric_comm b a] using h.2.1
  · simpa only [LatticeAutometrizedAlgebra.autometric_comm b a] using h.1
  · rw [add_comm, sup_comm]
    exact h.2.2

/-- Cyclic rotation `(a, b, c) ↦ (b, c, a)` preserves `SidesAddEqSup` in any lattice-ordered
autometrized algebra. -/
theorem rotate {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : SidesAddEqSup a b c) : SidesAddEqSup b c a := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LatticeAutometrizedAlgebra.autometric_comm b a, add_comm, sup_comm]
    exact h.2.1
  · rw [LatticeAutometrizedAlgebra.autometric_comm c a, add_comm, sup_comm]
    exact h.2.2
  · rw [LatticeAutometrizedAlgebra.autometric_comm b a,
      LatticeAutometrizedAlgebra.autometric_comm c a]
    exact h.1

/-- Inverse cyclic rotation `(a, b, c) ↦ (c, a, b)` preserves `SidesAddEqSup`. -/
theorem rotate_twice {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : SidesAddEqSup a b c) : SidesAddEqSup c a b :=
  h.rotate.rotate

/-- Swapping the last two vertices `(a, b, c) ↦ (a, c, b)` preserves `SidesAddEqSup`. -/
theorem swap_right {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : SidesAddEqSup a b c) : SidesAddEqSup a c b :=
  h.rotate.swap_left.rotate_twice

/-- Reversing the order of vertices `(a, b, c) ↦ (c, b, a)` preserves `SidesAddEqSup`. -/
theorem swap_outer {A : Type*} [LatticeAutometrizedAlgebra A] {a b c : A}
    (h : SidesAddEqSup a b c) : SidesAddEqSup c b a :=
  h.swap_left.rotate_twice

end SidesAddEqSup

/-! ### Three-way characterization of triangles with fixity -/

private theorem HasFixity.right_le_sup {A : Type*} [ALMonoid A] {a b c : A}
    (h : HasFixity a b c) : c ≤ a ⊔ b := by
  have hab_nonneg : 0 ≤ a ⊓ b := le_inf h.nonneg_left h.nonneg_mid
  calc
    c ≤ c + (a ⊓ b) := le_add_of_nonneg_right hab_nonneg
    _ = (a ⋆ b) + (a ⊓ b) := by rw [h.1]
    _ = a ⊔ b := (ALMonoid.sup_eq_autometric_add_inf a b).symm

private theorem HasFixity.inf_le_autometric_sup {A : Type*} [ALMonoid A] {a b c : A}
    (h : HasFixity a b c) (hab_ac : a ⊔ b = a ⊔ c) : a ⊓ c ≤ b ⋆ (a ⊔ b) := by
  have ha_le : a ≤ (b ⋆ (a ⊔ b)) + (c ⋆ (a ⊔ c)) := by
    calc
      a = b ⋆ c := h.2.1.symm
      _ ≤ (b ⋆ (a ⊔ b)) + ((a ⊔ b) ⋆ c) := ALMonoid.autometric_triangle b (a ⊔ b) c
      _ = (b ⋆ (a ⊔ b)) + (c ⋆ (a ⊔ c)) :=
        congrArg ((b ⋆ (a ⊔ b)) + ·)
          (by rw [hab_ac, ALMonoid.autometric_comm (a ⊔ c) c])
  have hc_le : c ≤ (b ⋆ (a ⊔ b)) + (a ⋆ (a ⊔ c)) := by
    calc
      c = b ⋆ a := by rw [ALMonoid.autometric_comm, h.1]
      _ ≤ (b ⋆ (a ⊔ b)) + ((a ⊔ b) ⋆ a) := ALMonoid.autometric_triangle b (a ⊔ b) a
      _ = (b ⋆ (a ⊔ b)) + (a ⋆ (a ⊔ c)) :=
        congrArg ((b ⋆ (a ⊔ b)) + ·)
          (by rw [hab_ac, ALMonoid.autometric_comm (a ⊔ c) a])
  calc
    a ⊓ c ≤ ((b ⋆ (a ⊔ b)) + (c ⋆ (a ⊔ c))) ⊓ ((b ⋆ (a ⊔ b)) + (a ⋆ (a ⊔ c))) :=
      inf_le_inf ha_le hc_le
    _ = (b ⋆ (a ⊔ b)) + ((c ⋆ (a ⊔ c)) ⊓ (a ⋆ (a ⊔ c))) := (ALMonoid.add_inf _ _ _).symm
    _ = (b ⋆ (a ⊔ b)) + 0 := by rw [inf_comm, ALMonoid.autometric_sup_inf_eq_zero]
    _ = b ⋆ (a ⊔ b) := add_zero _

private theorem autometric_eq_of_sup_eq_of_inf_eq_zero {A : Type*} [ALMonoid A] {a b c : A}
    (hsup₁ : a ⊔ b = b ⊔ c) (hsup₂ : b ⊔ c = c ⊔ a) (hinf : a ⊓ b ⊓ c = 0) : a ⋆ b = c := by
  have ha0 : 0 ≤ a := hinf ▸ (inf_le_left.trans inf_le_left)
  have hb0 : 0 ≤ b := hinf ▸ (inf_le_left.trans inf_le_right)
  have hc0 : 0 ≤ c := hinf ▸ inf_le_right
  have hab_ac : a ⊔ b = a ⊔ c := by rw [hsup₁, hsup₂, sup_comm]
  refine le_antisymm ?_ ?_
  · have h1 : (a ⊔ b) ⋆ b ≤ c := by
      calc
        (a ⊔ b) ⋆ b = (b ⊔ c) ⋆ (b ⊔ 0) := by rw [hsup₁, sup_eq_left.mpr hb0]
        _ ≤ c ⋆ 0 := ALMonoid.isContraction_sup_left b c 0
        _ = c := ALMonoid.autometric_zero_of_nonneg hc0
    have h2 : a ⋆ (a ⊔ b) ≤ c := by
      calc
        a ⋆ (a ⊔ b) = (a ⊔ c) ⋆ (a ⊔ 0) := by
          rw [ALMonoid.autometric_comm, hab_ac, sup_eq_left.mpr ha0]
        _ ≤ c ⋆ 0 := ALMonoid.isContraction_sup_left a c 0
        _ = c := ALMonoid.autometric_zero_of_nonneg hc0
    have hub₁ : a ⋆ b ≤ c + (a ⋆ (a ⊔ b)) := by
      calc
        a ⋆ b = (a ⋆ (a ⊔ b)) + ((a ⊔ b) ⋆ b) := ALMonoid.autometric_eq_autometric_sup_add a b
        _ ≤ (a ⋆ (a ⊔ b)) + c := add_le_add_right h1 _
        _ = c + (a ⋆ (a ⊔ b)) := add_comm _ _
    have hub₂ : a ⋆ b ≤ c + (b ⋆ (a ⊔ b)) := by
      calc
        a ⋆ b = (a ⋆ (a ⊔ b)) + (b ⋆ (a ⊔ b)) := by
          rw [ALMonoid.autometric_eq_autometric_sup_add a b, ALMonoid.autometric_comm (a ⊔ b) b]
        _ ≤ c + (b ⋆ (a ⊔ b)) := add_le_add_left h2 _
    calc
      a ⋆ b ≤ (c + (a ⋆ (a ⊔ b))) ⊓ (c + (b ⋆ (a ⊔ b))) := le_inf hub₁ hub₂
      _ = c + ((a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b))) := (ALMonoid.add_inf c _ _).symm
      _ = c + 0 := by rw [ALMonoid.autometric_sup_inf_eq_zero]
      _ = c := add_zero c
  · have hc_inf : c ⊓ (a ⊓ b) = 0 := by rw [inf_comm c (a ⊓ b), hinf]
    calc
      c = c ⋆ 0 := (ALMonoid.autometric_zero_of_nonneg hc0).symm
      _ = (c ⊓ (a ⊔ c)) ⋆ (c ⊓ (a ⊓ b)) := by rw [inf_eq_left.mpr le_sup_right, hc_inf]
      _ ≤ (a ⊔ c) ⋆ (a ⊓ b) := ALMonoid.isContraction_inf_left c (a ⊔ c) (a ⊓ b)
      _ = (a ⊔ b) ⋆ (a ⊓ b) := by rw [← hab_ac]
      _ = a ⋆ b := (ALMonoid.autometric_eq_sup_autometric_inf a b).symm

/-- Lattice characterization of fixity in any `ALMonoid`: a triple `(a, b, c)` (not assumed
distinct) has fixity if and only if `a ⊔ b = b ⊔ c = c ⊔ a` and `a ⊓ b ⊓ c = 0`. -/
theorem hasFixity_iff_sup_eq_and_inf_eq_zero {A : Type*} [ALMonoid A] {a b c : A} :
    HasFixity a b c ↔ a ⊔ b = b ⊔ c ∧ b ⊔ c = c ⊔ a ∧ a ⊓ b ⊓ c = 0 := by
  constructor
  · intro h
    have hc_le : c ≤ a ⊔ b := h.right_le_sup
    have ha_le : a ≤ b ⊔ c := h.rotate.right_le_sup
    have hb_le : b ≤ c ⊔ a := h.rotate_twice.right_le_sup
    have hsup₁ : a ⊔ b = b ⊔ c :=
      le_antisymm (sup_le ha_le le_sup_left) (sup_le le_sup_right hc_le)
    have hsup₂ : b ⊔ c = c ⊔ a :=
      le_antisymm (sup_le hb_le le_sup_left) (sup_le le_sup_right ha_le)
    have hab_ac : a ⊔ b = a ⊔ c := by rw [hsup₁, hsup₂, sup_comm]
    have hba_bc : b ⊔ a = b ⊔ c := by rw [sup_comm, hsup₁]
    have hac : a ⊓ c ≤ b ⋆ (a ⊔ b) := h.inf_le_autometric_sup hab_ac
    have hbc : b ⊓ c ≤ a ⋆ (a ⊔ b) := by
      simpa only [sup_comm b a] using h.swap_left.inf_le_autometric_sup hba_bc
    have hinf_le : a ⊓ b ⊓ c ≤ 0 := by
      calc
        a ⊓ b ⊓ c ≤ (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) :=
          le_inf ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans hbc)
            ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hac)
        _ = 0 := ALMonoid.autometric_sup_inf_eq_zero a b
    refine ⟨hsup₁, hsup₂, le_antisymm hinf_le ?_⟩
    exact le_inf (le_inf h.nonneg_left h.nonneg_mid) h.nonneg_right
  · rintro ⟨hsup₁, hsup₂, hinf⟩
    have hsup₃ : c ⊔ a = a ⊔ b := (hsup₁.trans hsup₂).symm
    have hinf_bca : b ⊓ c ⊓ a = 0 := by
      calc
        b ⊓ c ⊓ a = a ⊓ b ⊓ c := by ac_rfl
        _ = 0 := hinf
    have hinf_cab : c ⊓ a ⊓ b = 0 := by
      calc
        c ⊓ a ⊓ b = a ⊓ b ⊓ c := by ac_rfl
        _ = 0 := hinf
    exact ⟨autometric_eq_of_sup_eq_of_inf_eq_zero hsup₁ hsup₂ hinf,
      autometric_eq_of_sup_eq_of_inf_eq_zero hsup₂ hsup₃ hinf_bca,
      autometric_eq_of_sup_eq_of_inf_eq_zero hsup₃ hsup₁ hinf_cab⟩

/-- If `(a, b, c)` is a triangle in an autometrized algebra and `(a ⋆ b, b ⋆ c, c ⋆ a)` has fixity,
then the three side lengths `a ⋆ b`, `b ⋆ c`, `c ⋆ a` automatically form a triangle. -/
theorem IsTriangle.autometric_of_hasFixity {A : Type*} [AutometrizedAlgebra A] {a b c : A}
    (htri : IsTriangle a b c) (hfix : HasFixity (a ⋆ b) (b ⋆ c) (c ⋆ a)) :
    IsTriangle (a ⋆ b) (b ⋆ c) (c ⋆ a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h0 : c ⋆ a = 0 := by
      rw [← hfix.1, heq, AutometrizedAlgebra.autometric_self]
    exact htri.2.2 (AutometrizedAlgebra.eq_of_autometric_eq_zero h0)
  · intro heq
    have h0 : a ⋆ b = 0 := by
      rw [← hfix.2.1, heq, AutometrizedAlgebra.autometric_self]
    exact htri.1 (AutometrizedAlgebra.eq_of_autometric_eq_zero h0)
  · intro heq
    have h0 : b ⋆ c = 0 := by
      rw [← hfix.2.2, heq, AutometrizedAlgebra.autometric_self]
    exact htri.2.1 (AutometrizedAlgebra.eq_of_autometric_eq_zero h0)

/-- If `(a, b, c)` has fixity in an `ALMonoid`, then `{0, a, b, c}` is a subgeometry. -/
theorem HasFixity.isSubgeometry_insert_zero {A : Type*} [ALMonoid A] {a b c : A}
    (h : HasFixity a b c) : IsSubgeometry ({0, a, b, c} : Set A) := by
  intro x hx y hy
  have ha0 : 0 ≤ a := h.nonneg_left
  have hb0 : 0 ≤ b := h.nonneg_mid
  have hc0 : 0 ≤ c := h.nonneg_right
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy]
  · left; exact ALMonoid.autometric_self 0
  · right; left; exact ALMonoid.zero_autometric_of_nonneg ha0
  · right; right; left; exact ALMonoid.zero_autometric_of_nonneg hb0
  · right; right; right; exact ALMonoid.zero_autometric_of_nonneg hc0
  · right; left; exact ALMonoid.autometric_zero_of_nonneg ha0
  · left; exact ALMonoid.autometric_self a
  · right; right; right; exact h.1
  · right; right; left; rw [ALMonoid.autometric_comm, h.2.2]
  · right; right; left; exact ALMonoid.autometric_zero_of_nonneg hb0
  · right; right; right; rw [ALMonoid.autometric_comm, h.1]
  · left; exact ALMonoid.autometric_self b
  · right; left; exact h.2.1
  · right; right; right; exact ALMonoid.autometric_zero_of_nonneg hc0
  · right; right; left; exact h.2.2
  · right; left; rw [ALMonoid.autometric_comm, h.2.1]
  · left; exact ALMonoid.autometric_self c

/-- Subgeometry characterization of fixity for a triangle `(a, b, c)` in an `ALMonoid`: `(a, b, c)`
has fixity if and only if `(a ⋆ b, b ⋆ c, c ⋆ a)` has fixity and `{0, a, b, c}` is a subgeometry. -/
theorem IsTriangle.hasFixity_iff_hasFixity_autometric_and_isSubgeometry
    {A : Type*} [ALMonoid A] {a b c : A} (htri : IsTriangle a b c) :
    HasFixity a b c ↔
      HasFixity (a ⋆ b) (b ⋆ c) (c ⋆ a) ∧ IsSubgeometry ({0, a, b, c} : Set A) := by
  constructor
  · intro h
    refine ⟨?_, h.isSubgeometry_insert_zero⟩
    rw [h.1, h.2.1, h.2.2]
    exact h.rotate_twice
  · rintro ⟨hfix_sides, hsub⟩
    set x := a ⋆ b
    set y := b ⋆ c
    set z := c ⋆ a
    have htri_sides : IsTriangle x y z := htri.autometric_of_hasFixity hfix_sides
    have ha_mem : a ∈ ({0, a, b, c} : Set A) := by simp
    have hb_mem : b ∈ ({0, a, b, c} : Set A) := by simp
    have hc_mem : c ∈ ({0, a, b, c} : Set A) := by simp
    have hx0 : x ≠ 0 := fun h0 => htri.1 (ALMonoid.eq_of_autometric_eq_zero h0)
    have hy0 : y ≠ 0 := fun h0 => htri.2.1 (ALMonoid.eq_of_autometric_eq_zero h0)
    have hz0 : z ≠ 0 := fun h0 => htri.2.2 (ALMonoid.eq_of_autometric_eq_zero h0)
    have hx_abc : x = a ∨ x = b ∨ x = c := by
      have hm := hsub ha_mem hb_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm.resolve_left hx0
    have hy_abc : y = a ∨ y = b ∨ y = c := by
      have hm := hsub hb_mem hc_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm.resolve_left hy0
    have hz_abc : z = a ∨ z = b ∨ z = c := by
      have hm := hsub hc_mem ha_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm.resolve_left hz0
    rcases hx_abc with hx | hx | hx
    · have hy_bc : y = b ∨ y = c := by
        rcases hy_abc with hy | hy | hy
        · exact absurd (hx.trans hy.symm) htri_sides.1
        · exact Or.inl hy
        · exact Or.inr hy
      have hz_bc : z = b ∨ z = c := by
        rcases hz_abc with hz | hz | hz
        · exact absurd (hz.trans hx.symm) htri_sides.2.2
        · exact Or.inl hz
        · exact Or.inr hz
      rcases hy_bc with hy | hy <;> rcases hz_bc with hz | hz
      · exact absurd (hy.trans hz.symm) htri_sides.2.1
      · have hca : c = a := by
          calc
            c = z := hz.symm
            _ = x ⋆ y := hfix_sides.1.symm
            _ = a ⋆ b := by rw [hx, hy]
            _ = a := hx
        exact absurd hca htri.2.2
      · have hca : c = a := by
          calc
            c = y := hy.symm
            _ = z ⋆ x := hfix_sides.2.2.symm
            _ = b ⋆ a := by rw [hz, hx]
            _ = a ⋆ b := ALMonoid.autometric_comm b a
            _ = a := hx
        exact absurd hca htri.2.2
      · exact absurd (hy.trans hz.symm) htri_sides.2.1
    · have hy_ac : y = a ∨ y = c := by
        rcases hy_abc with hy | hy | hy
        · exact Or.inl hy
        · exact absurd (hx.trans hy.symm) htri_sides.1
        · exact Or.inr hy
      have hz_ac : z = a ∨ z = c := by
        rcases hz_abc with hz | hz | hz
        · exact Or.inl hz
        · exact absurd (hz.trans hx.symm) htri_sides.2.2
        · exact Or.inr hz
      rcases hy_ac with hy | hy <;> rcases hz_ac with hz | hz
      · exact absurd (hy.trans hz.symm) htri_sides.2.1
      · have hbc : b = c := by
          calc
            b = x := hx.symm
            _ = y ⋆ z := hfix_sides.2.1.symm
            _ = a ⋆ c := by rw [hy, hz]
            _ = c ⋆ a := ALMonoid.autometric_comm a c
            _ = c := hz
        exact absurd hbc htri.2.1
      · have hca : c = a := by
          calc
            c = y := hy.symm
            _ = b ⋆ c := rfl
            _ = x ⋆ y := by rw [hx, hy]
            _ = z := hfix_sides.1
            _ = a := hz
        exact absurd hca htri.2.2
      · exact absurd (hy.trans hz.symm) htri_sides.2.1
    · have hy_ab : y = a ∨ y = b := by
        rcases hy_abc with hy | hy | hy
        · exact Or.inl hy
        · exact Or.inr hy
        · exact absurd (hx.trans hy.symm) htri_sides.1
      have hz_ab : z = a ∨ z = b := by
        rcases hz_abc with hz | hz | hz
        · exact Or.inl hz
        · exact Or.inr hz
        · exact absurd (hz.trans hx.symm) htri_sides.2.2
      rcases hy_ab with hy | hy <;> rcases hz_ab with hz | hz
      · exact absurd (hy.trans hz.symm) htri_sides.2.1
      · exact ⟨hx, hy, hz⟩
      · have hab : a = b := by
          calc
            a = z := hz.symm
            _ = x ⋆ y := hfix_sides.1.symm
            _ = c ⋆ b := by rw [hx, hy]
            _ = b ⋆ c := ALMonoid.autometric_comm c b
            _ = b := hy
        exact absurd hab htri.1
      · exact absurd (hy.trans hz.symm) htri_sides.2.1

/-- Variant of `IsTriangle.hasFixity_iff_hasFixity_autometric_and_isSubgeometry` bundling the
triangle property of the side triple `(a ⋆ b, b ⋆ c, c ⋆ a)`. -/
theorem IsTriangle.hasFixity_iff_isTriangle_hasFixity_autometric_and_isSubgeometry
    {A : Type*} [ALMonoid A] {a b c : A} (htri : IsTriangle a b c) :
    HasFixity a b c ↔
      (IsTriangle (a ⋆ b) (b ⋆ c) (c ⋆ a) ∧ HasFixity (a ⋆ b) (b ⋆ c) (c ⋆ a)) ∧
        IsSubgeometry ({0, a, b, c} : Set A) := by
  rw [htri.hasFixity_iff_hasFixity_autometric_and_isSubgeometry]
  exact ⟨fun ⟨hfix, hsub⟩ => ⟨⟨htri.autometric_of_hasFixity hfix, hfix⟩, hsub⟩,
    fun ⟨⟨_, hfix⟩, hsub⟩ => ⟨hfix, hsub⟩⟩

/-- Three-way equivalence (`List.TFAE`) characterizing triangles with fixity in any `ALMonoid`:
1. `(a, b, c)` has fixity;
2. `a ⊔ b = b ⊔ c = c ⊔ a` and `a ⊓ b ⊓ c = 0`;
3. `(a ⋆ b, b ⋆ c, c ⋆ a)` is a triangle with fixity and `{0, a, b, c}` is a subgeometry. -/
theorem hasFixity_tfae {A : Type*} [ALMonoid A] {a b c : A} (htri : IsTriangle a b c) :
    List.TFAE
      [HasFixity a b c,
        a ⊔ b = b ⊔ c ∧ b ⊔ c = c ⊔ a ∧ a ⊓ b ⊓ c = 0,
        (IsTriangle (a ⋆ b) (b ⋆ c) (c ⋆ a) ∧ HasFixity (a ⋆ b) (b ⋆ c) (c ⋆ a)) ∧
          IsSubgeometry ({0, a, b, c} : Set A)] := by
  refine List.tfae_of_forall (b := HasFixity a b c) ?_
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact hasFixity_iff_sup_eq_and_inf_eq_zero.symm
  · exact htri.hasFixity_iff_isTriangle_hasFixity_autometric_and_isSubgeometry.symm

/-- The three points `(1, 0)`, `(0, 1)`, `(1, 1)` in the product `ALMonoid` `ℤ × ℤ` form a
non-degenerate triangle. -/
theorem isTriangle_intProd_witness :
    IsTriangle ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) ((1 : ℤ), (1 : ℤ)) := by
  rw [isTriangle_iff]
  decide

/-- The triangle `((1, 0), (0, 1), (1, 1))` in `ℤ × ℤ` satisfies `HasFixity`. -/
theorem hasFixity_intProd_witness :
    HasFixity ((1 : ℤ), (0 : ℤ)) ((0 : ℤ), (1 : ℤ)) ((1 : ℤ), (1 : ℤ)) := by
  rw [hasFixity_iff]
  simp only [prod_autometric_mk, int_autometric_eq]
  decide

/-- Concrete intended-domain non-vacuity witness in `ℤ × ℤ` simultaneously inhabiting `IsTriangle`
and all three equivalent fixity characterizations of `hasFixity_tfae`. -/
theorem intProd_triangle_fixity_witness :
    let p : ℤ × ℤ := (1, 0)
    let q : ℤ × ℤ := (0, 1)
    let r : ℤ × ℤ := (1, 1)
    IsTriangle p q r ∧
      HasFixity p q r ∧
      (p ⊔ q = q ⊔ r ∧ q ⊔ r = r ⊔ p ∧ p ⊓ q ⊓ r = 0) ∧
      ((IsTriangle (p ⋆ q) (q ⋆ r) (r ⋆ p) ∧ HasFixity (p ⋆ q) (q ⋆ r) (r ⋆ p)) ∧
        IsSubgeometry ({0, p, q, r} : Set (ℤ × ℤ))) := by
  dsimp only
  have htri := isTriangle_intProd_witness
  have hfix := hasFixity_intProd_witness
  exact ⟨htri, hfix, hasFixity_iff_sup_eq_and_inf_eq_zero.mp hfix,
    htri.hasFixity_iff_isTriangle_hasFixity_autometric_and_isSubgeometry.mp hfix⟩

/-! ### Non-existence of equilateral triangles in `ALMonoid`s -/

private theorem le_sup_of_autometric_eq {A : Type*} [ALMonoid A] {a b c : A}
    (hca : c ⋆ a = a ⋆ b) (hbc : b ⋆ c = a ⋆ b) : c ≤ a ⊔ b := by
  have h1 : c ≤ (a ⋆ b) + a := by
    calc
      c ≤ a + (c ⋆ a) := ALMonoid.le_add_autometric a c
      _ = (a ⋆ b) + a := by rw [hca, add_comm]
  have h2 : c ≤ (a ⋆ b) + b := by
    calc
      c ≤ b + (c ⋆ b) := ALMonoid.le_add_autometric b c
      _ = (a ⋆ b) + b := by rw [ALMonoid.autometric_comm c b, hbc, add_comm]
  calc
    c ≤ ((a ⋆ b) + a) ⊓ ((a ⋆ b) + b) := le_inf h1 h2
    _ = (a ⋆ b) + (a ⊓ b) := (ALMonoid.add_inf (a ⋆ b) a b).symm
    _ = a ⊔ b := (ALMonoid.sup_eq_autometric_add_inf a b).symm

private theorem autometric_le_sup_autometric_of_eq {A : Type*} [ALMonoid A] {a b c : A}
    (hab_bc : a ⋆ b = b ⋆ c) (hab_ac : a ⊔ b = a ⊔ c) : a ⋆ b ≤ b ⋆ (a ⊔ b) := by
  have h1 : a ⋆ b ≤ (b ⋆ (a ⊔ b)) + (a ⋆ (a ⊔ c)) := by
    calc
      a ⋆ b ≤ (a ⋆ (a ⊔ c)) + ((a ⊔ c) ⋆ b) := ALMonoid.autometric_triangle a (a ⊔ c) b
      _ = (b ⋆ (a ⊔ b)) + (a ⋆ (a ⊔ c)) := by
        rw [← hab_ac, ALMonoid.autometric_comm (a ⊔ b) b, add_comm]
  have h2 : a ⋆ b ≤ (b ⋆ (a ⊔ b)) + (c ⋆ (a ⊔ c)) := by
    calc
      a ⋆ b = b ⋆ c := hab_bc
      _ ≤ (b ⋆ (a ⊔ b)) + ((a ⊔ b) ⋆ c) := ALMonoid.autometric_triangle b (a ⊔ b) c
      _ = (b ⋆ (a ⊔ b)) + (c ⋆ (a ⊔ c)) := by
        rw [hab_ac, ALMonoid.autometric_comm (a ⊔ c) c]
  calc
    a ⋆ b ≤ ((b ⋆ (a ⊔ b)) + (a ⋆ (a ⊔ c))) ⊓ ((b ⋆ (a ⊔ b)) + (c ⋆ (a ⊔ c))) := le_inf h1 h2
    _ = (b ⋆ (a ⊔ b)) + ((a ⋆ (a ⊔ c)) ⊓ (c ⋆ (a ⊔ c))) := (ALMonoid.add_inf _ _ _).symm
    _ = (b ⋆ (a ⊔ b)) + 0 := by rw [ALMonoid.autometric_sup_inf_eq_zero]
    _ = b ⋆ (a ⊔ b) := add_zero _

/-- In any `ALMonoid`, if `a ⋆ b = b ⋆ c` and `b ⋆ c = c ⋆ a`, then all three points coincide:
`a = b` and `b = c`. -/
theorem eq_of_autometric_eq_of_autometric_eq {A : Type*} [ALMonoid A] {a b c : A}
    (h₁ : a ⋆ b = b ⋆ c) (h₂ : b ⋆ c = c ⋆ a) : a = b ∧ b = c := by
  have h₃ : c ⋆ a = a ⋆ b := (h₁.trans h₂).symm
  have hc_le : c ≤ a ⊔ b := le_sup_of_autometric_eq h₃ h₁.symm
  have ha_le : a ≤ b ⊔ c := le_sup_of_autometric_eq h₁ h₂.symm
  have hb_le : b ≤ c ⊔ a := le_sup_of_autometric_eq h₂ h₃.symm
  have hsup₁ : a ⊔ b = b ⊔ c :=
    le_antisymm (sup_le ha_le le_sup_left) (sup_le le_sup_right hc_le)
  have hsup₂ : b ⊔ c = c ⊔ a :=
    le_antisymm (sup_le hb_le le_sup_left) (sup_le le_sup_right ha_le)
  have hab_ac : a ⊔ b = a ⊔ c := by rw [hsup₁, hsup₂, sup_comm]
  have hba_bc : b ⊔ a = b ⊔ c := by rw [sup_comm, hsup₁]
  have hba_ac : b ⋆ a = a ⋆ c := by
    rw [ALMonoid.autometric_comm b a, ALMonoid.autometric_comm a c, ← h₃]
  have hub_b : a ⋆ b ≤ b ⋆ (a ⊔ b) := autometric_le_sup_autometric_of_eq h₁ hab_ac
  have hub_a : a ⋆ b ≤ a ⋆ (a ⊔ b) := by
    calc
      a ⋆ b = b ⋆ a := ALMonoid.autometric_comm a b
      _ ≤ a ⋆ (b ⊔ a) := autometric_le_sup_autometric_of_eq hba_ac hba_bc
      _ = a ⋆ (a ⊔ b) := by rw [sup_comm b a]
  have hab_zero : a ⋆ b = 0 := by
    refine le_antisymm ?_ (ALMonoid.autometric_nonneg a b)
    calc
      a ⋆ b ≤ (a ⋆ (a ⊔ b)) ⊓ (b ⋆ (a ⊔ b)) := le_inf hub_a hub_b
      _ = 0 := ALMonoid.autometric_sup_inf_eq_zero a b
  have hbc_zero : b ⋆ c = 0 := h₁.symm.trans hab_zero
  exact ⟨ALMonoid.eq_of_autometric_eq_zero hab_zero, ALMonoid.eq_of_autometric_eq_zero hbc_zero⟩

/-- No three elements of an `ALMonoid` form an equilateral triangle. -/
theorem not_isEquilateralTriangle {A : Type*} [ALMonoid A] (a b c : A) :
    ¬ IsEquilateralTriangle a b c :=
  fun ⟨htri, h₁, h₂⟩ => htri.1 (eq_of_autometric_eq_of_autometric_eq h₁ h₂).1

/-- Existential form: there do not exist equilateral triangles in any `ALMonoid`. -/
theorem not_exists_isEquilateralTriangle (A : Type*) [ALMonoid A] :
    ¬ ∃ a b c : A, IsEquilateralTriangle a b c :=
  fun ⟨a, b, c, h⟩ => not_isEquilateralTriangle a b c h

/-! ### Chain characterization via absence of triangles with fixity -/

/-- On any preordered type `A`, `Set.univ` is a chain under `≤` if and only if `≤` is total. -/
theorem isChain_univ_iff_total_le (A : Type*) [Preorder A] :
    IsChain (· ≤ ·) (Set.univ : Set A) ↔ Std.Total (· ≤ · : A → A → Prop) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · exact Or.inl hab.le
    · exact h trivial trivial hab
  · intro h a _ b _ _
    exact h.total a b

/-- Every pair of incomparable elements `a, b` in an `ALMonoid` generates an explicit triangle
`(a ⋆ (a ⊔ b), b ⋆ (a ⊔ b), a ⋆ b)` with fixity. -/
theorem hasFixity_triangle_of_incomparable {A : Type*} [ALMonoid A] {a b : A}
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) :
    IsTriangle (a ⋆ (a ⊔ b)) (b ⋆ (a ⊔ b)) (a ⋆ b) ∧
      HasFixity (a ⋆ (a ⊔ b)) (b ⋆ (a ⊔ b)) (a ⋆ b) := by
  set x := a ⋆ (a ⊔ b)
  set y := b ⋆ (a ⊔ b)
  set z := a ⋆ b
  have hx_ne : x ≠ 0 := by
    intro h0
    have heq : a = a ⊔ b := ALMonoid.eq_of_autometric_eq_zero h0
    exact hba (le_sup_right.trans heq.symm.le)
  have hy_ne : y ≠ 0 := by
    intro h0
    have heq : b = a ⊔ b := ALMonoid.eq_of_autometric_eq_zero h0
    exact hab (le_sup_left.trans heq.symm.le)
  have hxy_inf : x ⊓ y = 0 := ALMonoid.autometric_sup_inf_eq_zero a b
  have hxy_sup : x ⊔ y = z := by
    calc
      x ⊔ y = x + y := IsCommLatticeMonoid.sup_eq_add_of_inf_eq_zero hxy_inf
      _ = (a ⋆ (a ⊔ b)) + ((a ⊔ b) ⋆ b) :=
        congrArg (x + ·) (ALMonoid.autometric_comm b (a ⊔ b))
      _ = z := (ALMonoid.autometric_eq_autometric_sup_add a b).symm
  have hx_le_z : x ≤ z := le_sup_left.trans hxy_sup.le
  have hy_le_z : y ≤ z := le_sup_right.trans hxy_sup.le
  have hyz_sup : y ⊔ z = z := sup_eq_right.mpr hy_le_z
  have hzx_sup : z ⊔ x = z := sup_eq_left.mpr hx_le_z
  have hxyz_inf : x ⊓ y ⊓ z = 0 := by
    rw [hxy_inf, inf_eq_left.mpr (ALMonoid.autometric_nonneg a b)]
  have hfix : HasFixity x y z :=
    hasFixity_iff_sup_eq_and_inf_eq_zero.mpr
      ⟨hxy_sup.trans hyz_sup.symm, hyz_sup.trans hzx_sup.symm, hxyz_inf⟩
  refine ⟨⟨?_, ?_, ?_⟩, hfix⟩
  · intro heq
    apply hy_ne
    calc
      y = y ⊓ y := (inf_idem y).symm
      _ = x ⊓ y := by rw [heq]
      _ = 0 := hxy_inf
  · intro heq
    apply hx_ne
    rw [← hfix.2.1, heq, ALMonoid.autometric_self]
  · intro heq
    apply hy_ne
    rw [← hfix.2.2, heq, ALMonoid.autometric_self]

/-- An `ALMonoid` has a total order `≤` if and only if it has no triangle with fixity. -/
theorem total_le_iff_not_exists_hasFixity (A : Type*) [ALMonoid A] :
    Std.Total (· ≤ · : A → A → Prop) ↔ ¬ ∃ a b c : A, IsTriangle a b c ∧ HasFixity a b c := by
  constructor
  · rintro htot ⟨a, b, c, htri, hfix⟩
    rcases hasFixity_iff_sup_eq_and_inf_eq_zero.mp hfix with ⟨hsup₁, hsup₂, _⟩
    rcases htot.total a b with hab | hba
    · have hca_eq_b : c ⊔ a = b := by
        rw [← hsup₂, ← hsup₁, sup_eq_right.mpr hab]
      rcases htot.total c a with hca | hac
      · exact htri.1 ((sup_eq_right.mpr hca).symm.trans hca_eq_b)
      · exact htri.2.1.symm ((sup_eq_left.mpr hac).symm.trans hca_eq_b)
    · have hbc_eq_a : b ⊔ c = a := by
        rw [← hsup₁, sup_eq_left.mpr hba]
      rcases htot.total b c with hbc | hcb
      · exact htri.2.2 ((sup_eq_right.mpr hbc).symm.trans hbc_eq_a)
      · exact htri.1.symm ((sup_eq_left.mpr hcb).symm.trans hbc_eq_a)
  · intro hno
    refine ⟨fun a b => ?_⟩
    by_contra hinc
    push Not at hinc
    obtain ⟨htri, hfix⟩ := hasFixity_triangle_of_incomparable hinc.1 hinc.2
    exact hno ⟨_, _, _, htri, hfix⟩

/-- An `ALMonoid` `A` is a chain (`IsChain (· ≤ ·) Set.univ`) if and only if it is free of triangles
with fixity. -/
theorem isChain_univ_iff_not_exists_hasFixity (A : Type*) [ALMonoid A] :
    IsChain (· ≤ ·) (Set.univ : Set A) ↔ ¬ ∃ a b c : A, IsTriangle a b c ∧ HasFixity a b c :=
  (isChain_univ_iff_total_le A).trans (total_le_iff_not_exists_hasFixity A)

/-! ### All-triangles-isosceles implies chain, and Gödel chain witnesses -/

/-- For any incomparable elements `a, b` of an `ALMonoid`, the triple `(a ⊔ b, a ⊓ b, a)` is a
triangle that is not isosceles. -/
theorem not_isIsoscelesTriangle_sup_inf_left_of_incomparable {A : Type*} [ALMonoid A] {a b : A}
    (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) :
    IsTriangle (a ⊔ b) (a ⊓ b) a ∧ ¬ IsIsoscelesTriangle (a ⊔ b) (a ⊓ b) a := by
  have htri : IsTriangle (a ⊔ b) (a ⊓ b) a := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      exact hab (le_sup_left.trans (heq.trans_le inf_le_right))
    · intro heq
      exact hab (inf_eq_left.mp heq)
    · intro heq
      exact hba (le_sup_right.trans heq.symm.le)
  refine ⟨htri, ?_⟩
  rintro ⟨_, h1 | h2 | h3⟩
  · have hsup_eq_a : a ⊔ b = a := by
      calc
        a ⊔ b = (a ⋆ b) + (a ⊓ b) := ALMonoid.sup_eq_autometric_add_inf a b
        _ = ((a ⊔ b) ⋆ (a ⊓ b)) + (a ⊓ b) := by rw [ALMonoid.autometric_eq_sup_autometric_inf]
        _ = (a ⋆ (a ⊓ b)) + (a ⊓ b) := by rw [h1, ALMonoid.autometric_comm]
        _ = a := ALMonoid.autometric_inf_add_inf a b
    exact hba (le_sup_right.trans hsup_eq_a.le)
  · have hb_inf : b ⋆ (b ⊓ a) = a ⋆ (a ⊓ b) := by
      calc
        b ⋆ (b ⊓ a) = (b ⊔ a) ⋆ a := ALMonoid.autometric_inf_eq_sup_autometric b a
        _ = a ⋆ (a ⊔ b) := by rw [sup_comm b a, ALMonoid.autometric_comm]
        _ = (a ⊓ b) ⋆ a := h2.symm
        _ = a ⋆ (a ⊓ b) := ALMonoid.autometric_comm _ _
    have hb_eq_a : b = a := by
      calc
        b = (b ⋆ (b ⊓ a)) + (b ⊓ a) := (ALMonoid.autometric_inf_add_inf b a).symm
        _ = (a ⋆ (a ⊓ b)) + (a ⊓ b) := by rw [hb_inf, inf_comm b a]
        _ = a := ALMonoid.autometric_inf_add_inf a b
    exact hba hb_eq_a.le
  · have hb_inf : (a ⊔ b) ⋆ (a ⊓ b) = b ⋆ (b ⊓ a) := by
      calc
        (a ⊔ b) ⋆ (a ⊓ b) = a ⋆ (a ⊔ b) := h3.symm
        _ = (b ⊔ a) ⋆ a := by rw [sup_comm a b, ALMonoid.autometric_comm]
        _ = b ⋆ (b ⊓ a) := (ALMonoid.autometric_inf_eq_sup_autometric b a).symm
    have hsup_eq_b : a ⊔ b = b := by
      calc
        a ⊔ b = (a ⋆ b) + (a ⊓ b) := ALMonoid.sup_eq_autometric_add_inf a b
        _ = ((a ⊔ b) ⋆ (a ⊓ b)) + (a ⊓ b) := by rw [ALMonoid.autometric_eq_sup_autometric_inf]
        _ = (b ⋆ (b ⊓ a)) + (b ⊓ a) := by rw [hb_inf, inf_comm a b]
        _ = b := ALMonoid.autometric_inf_add_inf b a
    exact hab (le_sup_left.trans hsup_eq_b.le)

/-- If every triangle in an `ALMonoid` `A` is isosceles, then `≤` on `A` is total. -/
theorem total_le_of_forall_isIsoscelesTriangle {A : Type*} [ALMonoid A]
    (h : ∀ a b c : A, IsTriangle a b c → IsIsoscelesTriangle a b c) :
    Std.Total (· ≤ · : A → A → Prop) := by
  refine ⟨fun a b => ?_⟩
  by_contra hinc
  push Not at hinc
  obtain ⟨htri, hnot⟩ := not_isIsoscelesTriangle_sup_inf_left_of_incomparable hinc.1 hinc.2
  exact hnot (h _ _ _ htri)

/-- If every triangle in an `ALMonoid` `A` is isosceles, then `A` is a chain. -/
theorem isChain_univ_of_forall_isIsoscelesTriangle {A : Type*} [ALMonoid A]
    (h : ∀ a b c : A, IsTriangle a b c → IsIsoscelesTriangle a b c) :
    IsChain (· ≤ ·) (Set.univ : Set A) :=
  (isChain_univ_iff_total_le A).mpr (total_le_of_forall_isIsoscelesTriangle h)

/-- In any Gödel / Brouwerian chain `GodelChain L`, the sum of any two autometric side lengths of
any three points equals their binary join. -/
theorem sidesAddEqSup_godelChain {L : Type*} [LinearOrder L] [OrderBot L]
    (a b c : GodelChain L) : SidesAddEqSup a b c :=
  ⟨rfl, rfl, rfl⟩

/-- Every triangle in a Gödel / Brouwerian chain `GodelChain L` is isosceles. -/
theorem isIsoscelesTriangle_godelChain {L : Type*} [LinearOrder L] [OrderBot L]
    {a b c : GodelChain L} (htri : IsTriangle a b c) : IsIsoscelesTriangle a b c := by
  refine ⟨htri, ?_⟩
  rw [GodelChain.autometric_eq_sup_of_ne htri.1, GodelChain.autometric_eq_sup_of_ne htri.2.1,
    GodelChain.autometric_eq_sup_of_ne htri.2.2]
  rcases le_total a b with hab | hba
  · rcases le_total c b with hcb | hbc
    · left
      rw [sup_eq_right.mpr hab, sup_eq_left.mpr hcb]
    · right; left
      rw [sup_eq_right.mpr hbc, sup_eq_left.mpr (hab.trans hbc)]
  · rcases le_total c a with hca | hac
    · right; right
      rw [sup_eq_right.mpr hca, sup_eq_left.mpr hba]
    · right; left
      rw [sup_eq_right.mpr (hba.trans hac), sup_eq_left.mpr hac]

/-- Non-vacuity witness on the infinite Gödel chain `GodelChain ℕ`: `(ofGodel 0, ofGodel 1,
ofGodel 2)` is a non-degenerate isosceles triangle satisfying `SidesAddEqSup`, and every triangle in
`GodelChain ℕ` is isosceles with `SidesAddEqSup`. -/
theorem godelChain_nat_isosceles_witness :
    IsTriangle (GodelChain.ofGodel 0) (GodelChain.ofGodel 1) (GodelChain.ofGodel 2) ∧
      IsIsoscelesTriangle (GodelChain.ofGodel 0) (GodelChain.ofGodel 1) (GodelChain.ofGodel 2) ∧
      SidesAddEqSup (GodelChain.ofGodel 0) (GodelChain.ofGodel 1) (GodelChain.ofGodel 2) ∧
      (∀ a b c : GodelChain ℕ,
        IsTriangle a b c → IsIsoscelesTriangle a b c ∧ SidesAddEqSup a b c) := by
  have htri : IsTriangle (GodelChain.ofGodel 0) (GodelChain.ofGodel 1) (GodelChain.ofGodel 2) := by
    rw [isTriangle_iff]
    decide
  exact ⟨htri, isIsoscelesTriangle_godelChain htri, sidesAddEqSup_godelChain _ _ _,
    fun a b c h => ⟨isIsoscelesTriangle_godelChain h, sidesAddEqSup_godelChain a b c⟩⟩

/-! ### Ptolemaic autometrized lattice-ordered monoids -/

/-- A carrier `A` equipped with `+`, `⊓`, `≤`, and `⋆` is Ptolemaic (with binary meet `⊓` playing
the role of product) if all three four-point Ptolemy inequalities hold for all `a, b, c, d : A`. -/
def IsPtolemaic (A : Type*) [Add A] [Min A] [LE A] [HasAutometric A] : Prop :=
  ∀ a b c d : A,
    (a ⋆ b) ⊓ (c ⋆ d) ≤ ((a ⋆ c) ⊓ (b ⋆ d)) + ((a ⋆ d) ⊓ (b ⋆ c)) ∧
      (a ⋆ c) ⊓ (b ⋆ d) ≤ ((a ⋆ b) ⊓ (c ⋆ d)) + ((a ⋆ d) ⊓ (c ⋆ b)) ∧
      (a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d))

/-- Definitional unfolding of `IsPtolemaic`. -/
theorem isPtolemaic_def (A : Type*) [Add A] [Min A] [LE A] [HasAutometric A] :
    IsPtolemaic A =
      ∀ a b c d : A,
        (a ⋆ b) ⊓ (c ⋆ d) ≤ ((a ⋆ c) ⊓ (b ⋆ d)) + ((a ⋆ d) ⊓ (b ⋆ c)) ∧
          (a ⋆ c) ⊓ (b ⋆ d) ≤ ((a ⋆ b) ⊓ (c ⋆ d)) + ((a ⋆ d) ⊓ (c ⋆ b)) ∧
          (a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d)) := rfl

/-- Universal characterization of `IsPtolemaic`. -/
@[simp, grind =]
theorem isPtolemaic_iff {A : Type*} [Add A] [Min A] [LE A] [HasAutometric A] :
    IsPtolemaic A ↔
      ∀ a b c d : A,
        (a ⋆ b) ⊓ (c ⋆ d) ≤ ((a ⋆ c) ⊓ (b ⋆ d)) + ((a ⋆ d) ⊓ (b ⋆ c)) ∧
          (a ⋆ c) ⊓ (b ⋆ d) ≤ ((a ⋆ b) ⊓ (c ⋆ d)) + ((a ⋆ d) ⊓ (c ⋆ b)) ∧
          (a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d)) := Iff.rfl

/-- Whenever `⋆` is symmetric, `IsPtolemaic A` is equivalent to the single four-point inequality
`(a ⋆ b) ⊓ (c ⋆ d) ≤ ((a ⋆ c) ⊓ (b ⋆ d)) + ((a ⋆ d) ⊓ (b ⋆ c))` for all `a, b, c, d : A`. -/
theorem isPtolemaic_iff_forall_single_of_comm {A : Type*} [Add A] [Min A] [LE A] [HasAutometric A]
    (hcomm : ∀ x y : A, x ⋆ y = y ⋆ x) :
    IsPtolemaic A ↔
      ∀ a b c d : A, (a ⋆ b) ⊓ (c ⋆ d) ≤ ((a ⋆ c) ⊓ (b ⋆ d)) + ((a ⋆ d) ⊓ (b ⋆ c)) := by
  constructor
  · exact fun h a b c d => (h a b c d).1
  · intro h a b c d
    refine ⟨h a b c d, h a c b d, ?_⟩
    simpa only [hcomm c b, hcomm d c] using h a d c b

/-- Single-inequality characterization of `IsPtolemaic` in any autometrized algebra equipped with a
meet operation. -/
theorem AutometrizedAlgebra.isPtolemaic_iff {A : Type*} [Min A] [AutometrizedAlgebra A] :
    IsPtolemaic A ↔
      ∀ a b c d : A, (a ⋆ b) ⊓ (c ⋆ d) ≤ ((a ⋆ c) ⊓ (b ⋆ d)) + ((a ⋆ d) ⊓ (b ⋆ c)) :=
  isPtolemaic_iff_forall_single_of_comm AutometrizedAlgebra.autometric_comm

/-- Every lattice-ordered autometrized algebra is Ptolemaic with `⊓` as multiplication. -/
theorem LatticeAutometrizedAlgebra.isPtolemaic (A : Type*) [LatticeAutometrizedAlgebra A] :
    IsPtolemaic A := by
  rw [AutometrizedAlgebra.isPtolemaic_iff]
  intro a b c d
  rw [IsCommLatticeMonoid.inf_add, LatticeAutometrizedAlgebra.add_inf,
    LatticeAutometrizedAlgebra.add_inf]
  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
  · calc
      (a ⋆ b) ⊓ (c ⋆ d) ≤ c ⋆ d := inf_le_right
      _ ≤ (c ⋆ a) + (a ⋆ d) := LatticeAutometrizedAlgebra.autometric_triangle c d a
      _ = (a ⋆ c) + (a ⋆ d) := by rw [LatticeAutometrizedAlgebra.autometric_comm c a]
  · calc
      (a ⋆ b) ⊓ (c ⋆ d) ≤ a ⋆ b := inf_le_left
      _ ≤ (a ⋆ c) + (c ⋆ b) := LatticeAutometrizedAlgebra.autometric_triangle a b c
      _ = (a ⋆ c) + (b ⋆ c) := by rw [LatticeAutometrizedAlgebra.autometric_comm c b]
  · calc
      (a ⋆ b) ⊓ (c ⋆ d) ≤ a ⋆ b := inf_le_left
      _ ≤ (a ⋆ d) + (d ⋆ b) := LatticeAutometrizedAlgebra.autometric_triangle a b d
      _ = (b ⋆ d) + (a ⋆ d) := by rw [LatticeAutometrizedAlgebra.autometric_comm d b, add_comm]
  · calc
      (a ⋆ b) ⊓ (c ⋆ d) ≤ c ⋆ d := inf_le_right
      _ ≤ (c ⋆ b) + (b ⋆ d) := LatticeAutometrizedAlgebra.autometric_triangle c d b
      _ = (b ⋆ d) + (b ⋆ c) := by rw [LatticeAutometrizedAlgebra.autometric_comm c b, add_comm]

/-- Every `ALMonoid` is Ptolemaic with `⊓` as multiplication. -/
theorem ALMonoid.isPtolemaic (A : Type*) [ALMonoid A] : IsPtolemaic A :=
  LatticeAutometrizedAlgebra.isPtolemaic A

/-- Counterexample in the `ALMonoid` `ℤ` showing that the modified inequality
`(a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ c ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d))` (with an extra `⊓ c` factor)
fails on nonnegative integers `(a, b, c, d) = (2, 2, 0, 3)`. -/
theorem not_forall_ptolemaic_extra_inf_nonneg :
    ¬ ∀ a b c d : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      (a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ c ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d)) := by
  intro h
  have hbad := h 2 2 0 3 (by decide) (by decide) (by decide) (by decide)
  simp only [int_autometric_eq] at hbad
  revert hbad
  decide

/-- Counterexample in the `ALMonoid` `ℤ` showing that the modified inequality
`(a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ c ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d))` also fails on four pairwise
distinct nonnegative integers `(a, b, c, d) = (1, 2, 0, 4)`. -/
theorem not_forall_ptolemaic_extra_inf_distinct_nonneg :
    ¬ ∀ a b c d : ℤ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      [a, b, c, d].Nodup →
      (a ⋆ d) ⊓ (b ⋆ c) ≤ ((a ⋆ c) ⊓ c ⊓ (d ⋆ b)) + ((a ⋆ b) ⊓ (c ⋆ d)) := by
  intro h
  have hbad := h 1 2 0 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [int_autometric_eq] at hbad
  revert hbad
  decide

end Papers.arxiv_2402_01907
