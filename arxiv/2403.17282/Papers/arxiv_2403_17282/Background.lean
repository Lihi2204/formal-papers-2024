module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Gould, Tim Stokes, "D-inverse
   constellations", arXiv:2403.17282, https://arxiv.org/abs/2403.17282. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.PartialBinaryAlgebra.OrderedGroupoid

/-!
# Partial Binary Algebras, Object-Free Categories, and Ordered Groupoids

Algebraic and order-theoretic background for object-free categories, object-free groupoids,
ordered categories with restrictions, and ordered groupoids under left-to-right composition
(`x ∘ y` means "first `x`, then `y`") following Gould and Stokes (`arXiv:2403.17282`, Section 2),
formalized in Lean with standard Lean axioms. The general textbook theory is promoted to
`PaperLib.Algebra.Group.PartialBinaryAlgebra.OrderedGroupoid` (`namespace PartialBinaryAlgebra`)
and recalled in `namespace Papers.arxiv_2403_17282`.

## Main declarations
`PartialComp`, `IsRightIdentity`, `IsLeftIdentity`, `IsTwoSidedIdentity`, `rightIdentities`,
`leftIdentities`, `twoSidedIdentities`, `IsPartialIdempotent`, `partialIdempotents`,
`ObjFreeCategory`, `ObjFreeCategory.dom`, `ObjFreeCategory.ran`, `ObjFreeCategory.identities`,
`ObjFreeCategory.rightIdentities_eq_identities`, `IsObjFreeFunctor`, `ObjFreeFunctor`,
`ObjFreeCategory.ofMonoid`, `ObjFreeCategory.toMonoidOfSubsingletonIdentities`, `ObjFreeGroupoid`,
`ObjFreeGroupoid.ofGroup`, `ObjFreeGroupoid.toGroupOfSubsingletonIdentities`,
`ObjFreeGroupoid.equivPartialGroupoid`, `OrderedCatWithRestrictions`,
`OrderedCatWithRestrictions.restrict`, `IsOrdCatFunctor`, `OrdCatFunctor`, `OrderedGroupoid`,
`OrderedGroupoid.toOrderedCatWithRestrictions`, `OrderedGroupoid.corestrict`,
`OrderedGroupoid.isOrderedGroupoid_equivPartialGroupoid_iff`,
`OrderedGroupoid.equivPartialGroupoidOrdered`, `pairOrderedGroupoid`, `posetOrderedGroupoid`,
`exists_nontrivial_orderedGroupoid_witnesses`.

## Source correspondence
`invconst_resub.tex`, Section 2,
object-free categories, ordered categories with restrictions, and ordered groupoids.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17282

universe u v w

/-! ### 1. Partial Binary Algebras -/

section PartialBinaryAlgebras
variable {C : Type u} (mul? : C → C → Option C)

/-- Composability predicate for a partial binary operation `mul? : C → C → Option C`. -/
public abbrev PartialComp (x y : C) : Prop :=
  PartialBinaryAlgebra.PartialComp mul? x y
/-- Definitional unfolding of `PartialComp`. -/
theorem partialComp_def (x y : C) : PartialComp mul? x y = ((mul? x y).isSome = true) :=
  PartialBinaryAlgebra.partialComp_def mul? x y
/-- `PartialComp mul? x y` holds iff `(mul? x y).isSome`. -/
theorem partialComp_iff {x y : C} : PartialComp mul? x y ↔ (mul? x y).isSome :=
  PartialBinaryAlgebra.partialComp_iff mul?
/-- `PartialComp mul? x y` holds iff `mul? x y = some z` for some `z`. -/
theorem partialComp_iff_exists {x y : C} : PartialComp mul? x y ↔ ∃ z, mul? x y = some z :=
  PartialBinaryAlgebra.partialComp_iff_exists mul?

/-- Right identity element for `mul?`: whenever `x · e` is defined, it equals `x`. -/
public abbrev IsRightIdentity (e : C) : Prop :=
  PartialBinaryAlgebra.IsRightIdentity mul? e
/-- Definitional unfolding of `IsRightIdentity`. -/
theorem isRightIdentity_def (e : C) :
    IsRightIdentity mul? e = (∀ x : C, (mul? x e).isSome → mul? x e = some x) :=
  PartialBinaryAlgebra.isRightIdentity_def mul? e
/-- Characterization of `IsRightIdentity`. -/
theorem isRightIdentity_iff {e : C} :
    IsRightIdentity mul? e ↔ ∀ x : C, (mul? x e).isSome → mul? x e = some x :=
  PartialBinaryAlgebra.isRightIdentity_iff mul?

/-- Left identity element for `mul?`: whenever `e · x` is defined, it equals `x`. -/
public abbrev IsLeftIdentity (e : C) : Prop :=
  PartialBinaryAlgebra.IsLeftIdentity mul? e
/-- Definitional unfolding of `IsLeftIdentity`. -/
theorem isLeftIdentity_def (e : C) :
    IsLeftIdentity mul? e = (∀ x : C, (mul? e x).isSome → mul? e x = some x) :=
  PartialBinaryAlgebra.isLeftIdentity_def mul? e
/-- Characterization of `IsLeftIdentity`. -/
theorem isLeftIdentity_iff {e : C} :
    IsLeftIdentity mul? e ↔ ∀ x : C, (mul? e x).isSome → mul? e x = some x :=
  PartialBinaryAlgebra.isLeftIdentity_iff mul?

/-- Two-sided identity element for `mul?`: both a left identity and a right identity. -/
public abbrev IsTwoSidedIdentity (e : C) : Prop :=
  PartialBinaryAlgebra.IsTwoSidedIdentity mul? e
/-- Definitional unfolding of `IsTwoSidedIdentity`. -/
theorem isTwoSidedIdentity_def (e : C) :
    IsTwoSidedIdentity mul? e = (IsLeftIdentity mul? e ∧ IsRightIdentity mul? e) :=
  PartialBinaryAlgebra.isTwoSidedIdentity_def mul? e
/-- Characterization of `IsTwoSidedIdentity`. -/
theorem isTwoSidedIdentity_iff {e : C} :
    IsTwoSidedIdentity mul? e ↔ IsLeftIdentity mul? e ∧ IsRightIdentity mul? e :=
  PartialBinaryAlgebra.isTwoSidedIdentity_iff mul?

/-- The set $\mathrm{RI}(\mathcal{C})$ of right identities of `mul?`. -/
public abbrev rightIdentities : Set C :=
  PartialBinaryAlgebra.rightIdentities mul?
/-- Definitional unfolding of `rightIdentities`. -/
theorem rightIdentities_def : rightIdentities mul? = {e : C | IsRightIdentity mul? e} :=
  PartialBinaryAlgebra.rightIdentities_def mul?
/-- Membership characterization for `rightIdentities`. -/
theorem mem_rightIdentities_iff {e : C} : e ∈ rightIdentities mul? ↔ IsRightIdentity mul? e :=
  PartialBinaryAlgebra.mem_rightIdentities_iff mul?

/-- The set of left identities of `mul?`. -/
public abbrev leftIdentities : Set C :=
  PartialBinaryAlgebra.leftIdentities mul?
/-- Definitional unfolding of `leftIdentities`. -/
theorem leftIdentities_def : leftIdentities mul? = {e : C | IsLeftIdentity mul? e} :=
  PartialBinaryAlgebra.leftIdentities_def mul?
/-- Membership characterization for `leftIdentities`. -/
theorem mem_leftIdentities_iff {e : C} : e ∈ leftIdentities mul? ↔ IsLeftIdentity mul? e :=
  PartialBinaryAlgebra.mem_leftIdentities_iff mul?

/-- The set of two-sided identities of `mul?`. -/
public abbrev twoSidedIdentities : Set C :=
  PartialBinaryAlgebra.twoSidedIdentities mul?
/-- Definitional unfolding of `twoSidedIdentities`. -/
theorem twoSidedIdentities_def : twoSidedIdentities mul? = {e : C | IsTwoSidedIdentity mul? e} :=
  PartialBinaryAlgebra.twoSidedIdentities_def mul?
/-- Membership characterization for `twoSidedIdentities`. -/
theorem mem_twoSidedIdentities_iff {e : C} :
    e ∈ twoSidedIdentities mul? ↔ IsTwoSidedIdentity mul? e :=
  PartialBinaryAlgebra.mem_twoSidedIdentities_iff mul?
/-- Two-sided identities form the intersection of left and right identities. -/
theorem twoSidedIdentities_eq_inter :
    twoSidedIdentities mul? = leftIdentities mul? ∩ rightIdentities mul? :=
  PartialBinaryAlgebra.twoSidedIdentities_eq_inter mul?

/-- Partial idempotent for `mul?`: an element `e` such that `e · e` exists and equals `e`. -/
public abbrev IsPartialIdempotent (e : C) : Prop :=
  PartialBinaryAlgebra.IsPartialIdempotent mul? e
/-- Definitional unfolding of `IsPartialIdempotent`. -/
theorem isPartialIdempotent_def (e : C) : IsPartialIdempotent mul? e = (mul? e e = some e) :=
  PartialBinaryAlgebra.isPartialIdempotent_def mul? e
/-- Characterization of `IsPartialIdempotent`. -/
theorem isPartialIdempotent_iff {e : C} : IsPartialIdempotent mul? e ↔ mul? e e = some e :=
  PartialBinaryAlgebra.isPartialIdempotent_iff mul?

/-- The set $E(\mathcal{C})$ of idempotent elements for `mul?`. -/
public abbrev partialIdempotents : Set C :=
  PartialBinaryAlgebra.partialIdempotents mul?
/-- Definitional unfolding of `partialIdempotents`. -/
theorem partialIdempotents_def : partialIdempotents mul? = {e : C | IsPartialIdempotent mul? e} :=
  PartialBinaryAlgebra.partialIdempotents_def mul?
/-- Membership characterization for `partialIdempotents`. -/
theorem mem_partialIdempotents_iff {e : C} :
    e ∈ partialIdempotents mul? ↔ IsPartialIdempotent mul? e :=
  PartialBinaryAlgebra.mem_partialIdempotents_iff mul?

end PartialBinaryAlgebras

/-! ### 2. Object-Free Categories and Groupoids -/

/-- An object-free category on `C`, equipped with a left-to-right partial composition `comp?`
satisfying associativity `(Cat1)`, chain composability `(Cat2)`, and left/right identity existence
`(Cat3)`. -/
public abbrev ObjFreeCategory := PartialBinaryAlgebra.ObjFreeCategory
/-- Constructor for `ObjFreeCategory`. -/
public abbrev ObjFreeCategory.mk := @PartialBinaryAlgebra.ObjFreeCategory.mk
/-- Extensionality for `ObjFreeCategory`. -/
public abbrev ObjFreeCategory.ext := @PartialBinaryAlgebra.ObjFreeCategory.ext

namespace ObjFreeCategory
section Basic
variable {C : Type u} (𝒞 : ObjFreeCategory C)

/-- Composability predicate `𝒞.Comp x y` asserting that `x ∘ y` is defined. -/
public abbrev Comp (x y : C) : Prop :=
  PartialBinaryAlgebra.ObjFreeCategory.Comp 𝒞 x y
/-- Definitional unfolding of `ObjFreeCategory.Comp`. -/
theorem comp_def (x y : C) : 𝒞.Comp x y = ((𝒞.comp? x y).isSome = true) :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_def 𝒞 x y
/-- `𝒞.Comp x y` holds iff `(𝒞.comp? x y).isSome`. -/
theorem comp_iff_isSome {x y : C} : 𝒞.Comp x y ↔ (𝒞.comp? x y).isSome :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_iff_isSome 𝒞
/-- `𝒞.Comp x y` holds iff `𝒞.comp? x y = some z` for some `z`. -/
theorem comp_iff_exists {x y : C} : 𝒞.Comp x y ↔ ∃ z, 𝒞.comp? x y = some z :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_iff_exists 𝒞

/-- Totalized composition `x ∘ y` on composable pairs in `𝒞`. -/
public abbrev comp (x y : C) (h : 𝒞.Comp x y) : C :=
  PartialBinaryAlgebra.ObjFreeCategory.comp 𝒞 x y h
/-- Definitional unfolding of `ObjFreeCategory.comp`. -/
theorem comp_val_def (x y : C) (h : 𝒞.Comp x y) : 𝒞.comp x y h = (𝒞.comp? x y).get h :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_val_def 𝒞 x y h
/-- Partial composition on a composable pair returns `some (𝒞.comp x y h)`. -/
theorem comp?_eq_some {x y : C} (h : 𝒞.Comp x y) : 𝒞.comp? x y = some (𝒞.comp x y h) :=
  PartialBinaryAlgebra.ObjFreeCategory.comp?_eq_some 𝒞 h
/-- Characterization of `𝒞.comp? x y = some z` in terms of `𝒞.Comp` and `𝒞.comp`. -/
theorem comp?_eq_some_iff {x y z : C} : 𝒞.comp? x y = some z ↔ ∃ h, 𝒞.comp x y h = z :=
  PartialBinaryAlgebra.ObjFreeCategory.comp?_eq_some_iff 𝒞
/-- Partial composition returns `none` iff the pair is not composable. -/
theorem comp?_eq_none_iff {x y : C} : 𝒞.comp? x y = none ↔ ¬ 𝒞.Comp x y :=
  PartialBinaryAlgebra.ObjFreeCategory.comp?_eq_none_iff 𝒞
/-- Extract `𝒞.comp x y h = z` from `𝒞.comp? x y = some z`. -/
theorem comp_eq_of_comp?_eq_some {x y z : C} (hz : 𝒞.comp? x y = some z)
    (h : 𝒞.Comp x y := by simp [Comp, hz]) : 𝒞.comp x y h = z :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_eq_of_comp?_eq_some 𝒞 hz h
/-- Equivalence between `𝒞.comp x y h = z` and `𝒞.comp? x y = some z`. -/
theorem comp_eq_iff {x y z : C} (h : 𝒞.Comp x y) : 𝒞.comp x y h = z ↔ 𝒞.comp? x y = some z :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_eq_iff 𝒞 h
/-- Right-associated composability `x ∘ (y ∘ z)` from pairwise composability. -/
theorem comp_comp_right {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp x (𝒞.comp y z hyz) :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_comp_right 𝒞 hxy hyz
/-- Left-associated composability `(x ∘ y) ∘ z` from pairwise composability. -/
theorem comp_comp_left {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.Comp (𝒞.comp x y hxy) z :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_comp_left 𝒞 hxy hyz

/-- Associativity of totalized composition on composable triples. -/
theorem comp_assoc_val {x y z : C} (hxy : 𝒞.Comp x y) (hyz : 𝒞.Comp y z) :
    𝒞.comp x (𝒞.comp y z hyz) (𝒞.comp_comp_right hxy hyz) =
      𝒞.comp (𝒞.comp x y hxy) z (𝒞.comp_comp_left hxy hyz) :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_assoc_val 𝒞 hxy hyz

/-- Identity predicate on `𝒞`: two-sided identity for `𝒞.comp?`. -/
public abbrev IsIdentity (e : C) : Prop :=
  PartialBinaryAlgebra.ObjFreeCategory.IsIdentity 𝒞 e
/-- Definitional unfolding of `ObjFreeCategory.IsIdentity`. -/
theorem isIdentity_def (e : C) : 𝒞.IsIdentity e = IsTwoSidedIdentity 𝒞.comp? e :=
  PartialBinaryAlgebra.ObjFreeCategory.isIdentity_def 𝒞 e
/-- Characterization of `ObjFreeCategory.IsIdentity`. -/
theorem isIdentity_iff {e : C} :
    𝒞.IsIdentity e ↔ IsLeftIdentity 𝒞.comp? e ∧ IsRightIdentity 𝒞.comp? e :=
  PartialBinaryAlgebra.ObjFreeCategory.isIdentity_iff 𝒞

/-- The set $D(\mathcal{C})$ of identity elements of `𝒞`. -/
public abbrev identities : Set C :=
  PartialBinaryAlgebra.ObjFreeCategory.identities 𝒞
/-- Definitional unfolding of `ObjFreeCategory.identities`. -/
theorem identities_def : 𝒞.identities = {e : C | 𝒞.IsIdentity e} :=
  PartialBinaryAlgebra.ObjFreeCategory.identities_def 𝒞
/-- Membership characterization for `ObjFreeCategory.identities`. -/
theorem mem_identities_iff {e : C} : e ∈ 𝒞.identities ↔ 𝒞.IsIdentity e :=
  PartialBinaryAlgebra.ObjFreeCategory.mem_identities_iff 𝒞

/-- Left unit law `e ∘ x = x` for a composable identity `e`. -/
theorem comp_left_of_isIdentity {e x : C} (he : 𝒞.IsIdentity e) (hex : 𝒞.Comp e x) :
    𝒞.comp e x hex = x :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_left_of_isIdentity 𝒞 he hex
/-- Right unit law `x ∘ e = x` for a composable identity `e`. -/
theorem comp_right_of_isIdentity {e x : C} (he : 𝒞.IsIdentity e) (hxe : 𝒞.Comp x e) :
    𝒞.comp x e hxe = x :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_right_of_isIdentity 𝒞 he hxe

/-- Any composable pair of two-sided identities must be equal. -/
theorem eq_of_isIdentity_comp {e f : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f)
    (hef : 𝒞.Comp e f) : e = f :=
  PartialBinaryAlgebra.ObjFreeCategory.eq_of_isIdentity_comp 𝒞 he hf hef

/-- Uniqueness of the left identity (domain) of `x`. -/
theorem existsUnique_dom (x : C) : ∃! e : C, 𝒞.IsIdentity e ∧ 𝒞.Comp e x :=
  PartialBinaryAlgebra.ObjFreeCategory.existsUnique_dom 𝒞 x

/-- Uniqueness of the right identity (range) of `x`. -/
theorem existsUnique_ran (x : C) : ∃! f : C, 𝒞.IsIdentity f ∧ 𝒞.Comp x f :=
  PartialBinaryAlgebra.ObjFreeCategory.existsUnique_ran 𝒞 x

/-- Unique domain identity $D(x)$ satisfying $D(x) \circ x = x$. -/
public noncomputable abbrev dom (x : C) : C :=
  PartialBinaryAlgebra.ObjFreeCategory.dom 𝒞 x
/-- Unique range identity $R(x)$ satisfying $x \circ R(x) = x$. -/
public noncomputable abbrev ran (x : C) : C :=
  PartialBinaryAlgebra.ObjFreeCategory.ran 𝒞 x
/-- `𝒞.dom x` is an identity element. -/
theorem isIdentity_dom (x : C) : 𝒞.IsIdentity (𝒞.dom x) :=
  PartialBinaryAlgebra.ObjFreeCategory.isIdentity_dom 𝒞 x
/-- `𝒞.ran x` is an identity element. -/
theorem isIdentity_ran (x : C) : 𝒞.IsIdentity (𝒞.ran x) :=
  PartialBinaryAlgebra.ObjFreeCategory.isIdentity_ran 𝒞 x
/-- `𝒞.dom x` is left-composable with `x`. -/
theorem comp_dom_self (x : C) : 𝒞.Comp (𝒞.dom x) x :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_dom_self 𝒞 x
/-- `𝒞.ran x` is right-composable with `x`. -/
theorem comp_self_ran (x : C) : 𝒞.Comp x (𝒞.ran x) :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_self_ran 𝒞 x
/-- Partial left unit law `𝒞.comp? (𝒞.dom x) x = some x`. -/
theorem comp?_dom_self (x : C) : 𝒞.comp? (𝒞.dom x) x = some x :=
  PartialBinaryAlgebra.ObjFreeCategory.comp?_dom_self 𝒞 x
/-- Partial right unit law `𝒞.comp? x (𝒞.ran x) = some x`. -/
theorem comp?_self_ran (x : C) : 𝒞.comp? x (𝒞.ran x) = some x :=
  PartialBinaryAlgebra.ObjFreeCategory.comp?_self_ran 𝒞 x
/-- Totalized left unit law `𝒞.comp (𝒞.dom x) x h = x`. -/
theorem comp_dom_self_val (x : C) (h : 𝒞.Comp (𝒞.dom x) x := 𝒞.comp_dom_self x) :
    𝒞.comp (𝒞.dom x) x h = x :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_dom_self_val 𝒞 x h
/-- Totalized right unit law `𝒞.comp x (𝒞.ran x) h = x`. -/
theorem comp_self_ran_val (x : C) (h : 𝒞.Comp x (𝒞.ran x) := 𝒞.comp_self_ran x) :
    𝒞.comp x (𝒞.ran x) h = x :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_self_ran_val 𝒞 x h
/-- Uniqueness of `dom`: any identity `e` with `e ∘ x` defined equals `dom x`. -/
theorem dom_unique {x e : C} (he : 𝒞.IsIdentity e) (hex : 𝒞.Comp e x) : e = 𝒞.dom x :=
  PartialBinaryAlgebra.ObjFreeCategory.dom_unique 𝒞 he hex
/-- Uniqueness of `ran`: any identity `f` with `x ∘ f` defined equals `ran x`. -/
theorem ran_unique {x f : C} (hf : 𝒞.IsIdentity f) (hxf : 𝒞.Comp x f) : f = 𝒞.ran x :=
  PartialBinaryAlgebra.ObjFreeCategory.ran_unique 𝒞 hf hxf
/-- Every identity element `e` satisfies `dom e = e`. -/
theorem dom_eq_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.dom e = e :=
  PartialBinaryAlgebra.ObjFreeCategory.dom_eq_of_isIdentity 𝒞 he
/-- Every identity element `e` satisfies `ran e = e`. -/
theorem ran_eq_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.ran e = e :=
  PartialBinaryAlgebra.ObjFreeCategory.ran_eq_of_isIdentity 𝒞 he
/-- Every identity element is idempotent (`e ∘ e = e`). -/
theorem comp?_self_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.comp? e e = some e :=
  PartialBinaryAlgebra.ObjFreeCategory.comp?_self_of_isIdentity 𝒞 he
/-- Every identity element is a partial idempotent for `𝒞.comp?`. -/
theorem isPartialIdempotent_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) :
    IsPartialIdempotent 𝒞.comp? e :=
  PartialBinaryAlgebra.ObjFreeCategory.isPartialIdempotent_of_isIdentity 𝒞 he
/-- Every identity element is composable with itself. -/
theorem comp_self_of_isIdentity {e : C} (he : 𝒞.IsIdentity e) : 𝒞.Comp e e :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_self_of_isIdentity 𝒞 he
/-- Idempotence of `dom`: `D(D(x)) = D(x)`. -/
theorem dom_dom (x : C) : 𝒞.dom (𝒞.dom x) = 𝒞.dom x :=
  PartialBinaryAlgebra.ObjFreeCategory.dom_dom 𝒞 x
/-- Idempotence of `ran`: `R(R(x)) = R(x)`. -/
theorem ran_ran (x : C) : 𝒞.ran (𝒞.ran x) = 𝒞.ran x :=
  PartialBinaryAlgebra.ObjFreeCategory.ran_ran 𝒞 x
/-- Compatibility of `dom` and `ran`: `D(R(x)) = R(x)`. -/
theorem dom_ran (x : C) : 𝒞.dom (𝒞.ran x) = 𝒞.ran x :=
  PartialBinaryAlgebra.ObjFreeCategory.dom_ran 𝒞 x
/-- Compatibility of `ran` and `dom`: `R(D(x)) = D(x)`. -/
theorem ran_dom (x : C) : 𝒞.ran (𝒞.dom x) = 𝒞.dom x :=
  PartialBinaryAlgebra.ObjFreeCategory.ran_dom 𝒞 x

/-- The set of identities equals `Set.range 𝒞.dom`. -/
theorem identities_eq_range_dom : 𝒞.identities = Set.range 𝒞.dom :=
  PartialBinaryAlgebra.ObjFreeCategory.identities_eq_range_dom 𝒞

/-- The set of identities equals `Set.range 𝒞.ran`. -/
theorem identities_eq_range_ran : 𝒞.identities = Set.range 𝒞.ran :=
  PartialBinaryAlgebra.ObjFreeCategory.identities_eq_range_ran 𝒞

/-- Every right identity in an object-free category is automatically a two-sided identity. -/
theorem isIdentity_of_isRightIdentity {e : C} (he : IsRightIdentity 𝒞.comp? e) :
    𝒞.IsIdentity e :=
  PartialBinaryAlgebra.ObjFreeCategory.isIdentity_of_isRightIdentity 𝒞 he

/-- Every left identity in an object-free category is automatically a two-sided identity. -/
theorem isIdentity_of_isLeftIdentity {e : C} (he : IsLeftIdentity 𝒞.comp? e) : 𝒞.IsIdentity e :=
  PartialBinaryAlgebra.ObjFreeCategory.isIdentity_of_isLeftIdentity 𝒞 he

/-- In an object-free category, $\mathrm{RI}(\mathcal{C}) = D(\mathcal{C})$. -/
theorem rightIdentities_eq_identities : rightIdentities 𝒞.comp? = 𝒞.identities :=
  PartialBinaryAlgebra.ObjFreeCategory.rightIdentities_eq_identities 𝒞

/-- In an object-free category, the set of left identities also equals $D(\mathcal{C})$. -/
theorem leftIdentities_eq_identities : leftIdentities 𝒞.comp? = 𝒞.identities :=
  PartialBinaryAlgebra.ObjFreeCategory.leftIdentities_eq_identities 𝒞

/-- Composability criterion: `x ∘ y` exists if and only if `R(x) = D(y)`. -/
theorem comp_iff_ran_eq_dom {x y : C} : 𝒞.Comp x y ↔ 𝒞.ran x = 𝒞.dom y :=
  PartialBinaryAlgebra.ObjFreeCategory.comp_iff_ran_eq_dom 𝒞

/-- Domain of a composite: $D(x \circ y) = D(x)$. -/
theorem dom_comp {x y : C} (hxy : 𝒞.Comp x y) : 𝒞.dom (𝒞.comp x y hxy) = 𝒞.dom x :=
  PartialBinaryAlgebra.ObjFreeCategory.dom_comp 𝒞 hxy

/-- Range of a composite: $R(x \circ y) = R(y)$. -/
theorem ran_comp {x y : C} (hxy : 𝒞.Comp x y) : 𝒞.ran (𝒞.comp x y hxy) = 𝒞.ran y :=
  PartialBinaryAlgebra.ObjFreeCategory.ran_comp 𝒞 hxy

end Basic
end ObjFreeCategory

/-! #### Functors and Monoid Correspondence -/

section ObjFreeFunctors
variable {C : Type u} {D : Type v} {E : Type w}

/-- Predicate for a functor `ρ : C → D` between object-free categories: preserves `dom`, `ran`,
and composable products. -/
public abbrev IsObjFreeFunctor (𝒞 : ObjFreeCategory C) (𝒟 : ObjFreeCategory D) (ρ : C → D) : Prop :=
  PartialBinaryAlgebra.IsObjFreeFunctor 𝒞 𝒟 ρ
/-- Definitional unfolding of `IsObjFreeFunctor`. -/
theorem isObjFreeFunctor_def (𝒞 : ObjFreeCategory C) (𝒟 : ObjFreeCategory D) (ρ : C → D) :
    IsObjFreeFunctor 𝒞 𝒟 ρ =
      ((∀ x : C, ρ (𝒞.dom x) = 𝒟.dom (ρ x)) ∧
        (∀ x : C, ρ (𝒞.ran x) = 𝒟.ran (ρ x)) ∧
        (∀ ⦃x y : C⦄, 𝒞.Comp x y → 𝒟.comp? (ρ x) (ρ y) = (𝒞.comp? x y).map ρ)) :=
  PartialBinaryAlgebra.isObjFreeFunctor_def 𝒞 𝒟 ρ
/-- Characterization of `IsObjFreeFunctor`. -/
theorem isObjFreeFunctor_iff {𝒞 : ObjFreeCategory C} {𝒟 : ObjFreeCategory D} {ρ : C → D} :
    IsObjFreeFunctor 𝒞 𝒟 ρ ↔
      (∀ x : C, ρ (𝒞.dom x) = 𝒟.dom (ρ x)) ∧
      (∀ x : C, ρ (𝒞.ran x) = 𝒟.ran (ρ x)) ∧
      (∀ ⦃x y : C⦄, 𝒞.Comp x y → 𝒟.comp? (ρ x) (ρ y) = (𝒞.comp? x y).map ρ) :=
  PartialBinaryAlgebra.isObjFreeFunctor_iff

namespace IsObjFreeFunctor
variable {𝒞 : ObjFreeCategory C} {𝒟 : ObjFreeCategory D} {ℰ : ObjFreeCategory E} {ρ : C → D}
/-- An object-free functor preserves `dom`. -/
theorem map_dom (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) (x : C) : ρ (𝒞.dom x) = 𝒟.dom (ρ x) :=
  PartialBinaryAlgebra.IsObjFreeFunctor.map_dom hρ x
/-- An object-free functor preserves `ran`. -/
theorem map_ran (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) (x : C) : ρ (𝒞.ran x) = 𝒟.ran (ρ x) :=
  PartialBinaryAlgebra.IsObjFreeFunctor.map_ran hρ x
/-- An object-free functor preserves partial composition on composable pairs. -/
theorem map_comp? (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {x y : C} (hxy : 𝒞.Comp x y) :
    𝒟.comp? (ρ x) (ρ y) = (𝒞.comp? x y).map ρ :=
  PartialBinaryAlgebra.IsObjFreeFunctor.map_comp? hρ hxy
/-- An object-free functor preserves composability. -/
theorem comp_map (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {x y : C} (hxy : 𝒞.Comp x y) :
    𝒟.Comp (ρ x) (ρ y) :=
  PartialBinaryAlgebra.IsObjFreeFunctor.comp_map hρ hxy
/-- An object-free functor preserves totalized composition. -/
theorem map_comp (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {x y : C} (hxy : 𝒞.Comp x y) :
    ρ (𝒞.comp x y hxy) = 𝒟.comp (ρ x) (ρ y) (hρ.comp_map hxy) :=
  PartialBinaryAlgebra.IsObjFreeFunctor.map_comp hρ hxy
/-- An object-free functor maps identities to identities. -/
theorem map_isIdentity (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) {e : C} (he : 𝒞.IsIdentity e) :
    𝒟.IsIdentity (ρ e) :=
  PartialBinaryAlgebra.IsObjFreeFunctor.map_isIdentity hρ he
/-- The identity map is an object-free functor. -/
theorem id (𝒞 : ObjFreeCategory C) : IsObjFreeFunctor 𝒞 𝒞 _root_.id :=
  PartialBinaryAlgebra.IsObjFreeFunctor.id 𝒞
/-- Composition of object-free functors is an object-free functor. -/
theorem comp {σ : D → E} (hσ : IsObjFreeFunctor 𝒟 ℰ σ) (hρ : IsObjFreeFunctor 𝒞 𝒟 ρ) :
    IsObjFreeFunctor 𝒞 ℰ (σ ∘ ρ) :=
  PartialBinaryAlgebra.IsObjFreeFunctor.comp hσ hρ
end IsObjFreeFunctor

/-- Bundled functor between object-free categories. -/
public abbrev ObjFreeFunctor (𝒞 : ObjFreeCategory C) (𝒟 : ObjFreeCategory D) :=
  PartialBinaryAlgebra.ObjFreeFunctor 𝒞 𝒟
/-- Constructor for `ObjFreeFunctor`. -/
public abbrev ObjFreeFunctor.mk := @PartialBinaryAlgebra.ObjFreeFunctor.mk
/-- Extensionality for `ObjFreeFunctor`. -/
public abbrev ObjFreeFunctor.ext := @PartialBinaryAlgebra.ObjFreeFunctor.ext
/-- `FunLike` instance for bundled object-free functors. -/
public abbrev instFunLikeObjFreeFunctor := @PartialBinaryAlgebra.instFunLikeObjFreeFunctor

namespace ObjFreeFunctor
variable {𝒞 : ObjFreeCategory C} {𝒟 : ObjFreeCategory D} {ℰ : ObjFreeCategory E}
/-- Coercion of a constructed `ObjFreeFunctor` evaluates to its underlying function. -/
theorem coe_mk (f : C → D) (hf : IsObjFreeFunctor 𝒞 𝒟 f) :
    ((⟨f, hf⟩ : ObjFreeFunctor 𝒞 𝒟) : C → D) = f :=
  PartialBinaryAlgebra.ObjFreeFunctor.coe_mk f hf
/-- Extract `IsObjFreeFunctor` from a bundled `ObjFreeFunctor`. -/
theorem isObjFreeFunctor (F : ObjFreeFunctor 𝒞 𝒟) : IsObjFreeFunctor 𝒞 𝒟 F :=
  PartialBinaryAlgebra.ObjFreeFunctor.isObjFreeFunctor F
/-- Bundled object-free functors preserve `dom`. -/
theorem map_dom (F : ObjFreeFunctor 𝒞 𝒟) (x : C) :
    F (𝒞.dom x) = 𝒟.dom (F x) :=
  PartialBinaryAlgebra.ObjFreeFunctor.map_dom F x
/-- Bundled object-free functors preserve `ran`. -/
theorem map_ran (F : ObjFreeFunctor 𝒞 𝒟) (x : C) :
    F (𝒞.ran x) = 𝒟.ran (F x) :=
  PartialBinaryAlgebra.ObjFreeFunctor.map_ran F x
/-- Identity functor on an object-free category. -/
public abbrev id (𝒞 : ObjFreeCategory C) : ObjFreeFunctor 𝒞 𝒞 :=
  PartialBinaryAlgebra.ObjFreeFunctor.id 𝒞
/-- Composition of bundled object-free functors. -/
public abbrev comp (G : ObjFreeFunctor 𝒟 ℰ) (F : ObjFreeFunctor 𝒞 𝒟) : ObjFreeFunctor 𝒞 ℰ :=
  PartialBinaryAlgebra.ObjFreeFunctor.comp G F
/-- Application of the identity `ObjFreeFunctor`. -/
theorem id_apply (𝒞 : ObjFreeCategory C) (x : C) :
    ObjFreeFunctor.id 𝒞 x = x :=
  PartialBinaryAlgebra.ObjFreeFunctor.id_apply 𝒞 x
/-- Application of a composed `ObjFreeFunctor`. -/
theorem comp_apply (G : ObjFreeFunctor 𝒟 ℰ) (F : ObjFreeFunctor 𝒞 𝒟) (x : C) :
    G.comp F x = G (F x) :=
  PartialBinaryAlgebra.ObjFreeFunctor.comp_apply G F x
end ObjFreeFunctor
end ObjFreeFunctors

namespace ObjFreeCategory
section MonoidCorrespondence

/-- Every monoid `M` forms an object-free category in which all products are defined and `1` is the
single identity. -/
public abbrev ofMonoid (M : Type u) [Monoid M] : ObjFreeCategory M :=
  PartialBinaryAlgebra.ObjFreeCategory.ofMonoid M

/-- Partial composition in `ofMonoid M` is `some (x * y)`. -/
theorem ofMonoid_comp? (M : Type u) [Monoid M] (x y : M) :
    (ofMonoid M).comp? x y = some (x * y) :=
  PartialBinaryAlgebra.ObjFreeCategory.ofMonoid_comp? M x y
/-- Every pair is composable in `ofMonoid M`. -/
theorem ofMonoid_comp (M : Type u) [Monoid M] (x y : M) : (ofMonoid M).Comp x y :=
  PartialBinaryAlgebra.ObjFreeCategory.ofMonoid_comp M x y
/-- The domain of every element in `ofMonoid M` is `1`. -/
theorem ofMonoid_dom (M : Type u) [Monoid M] (x : M) : (ofMonoid M).dom x = 1 :=
  PartialBinaryAlgebra.ObjFreeCategory.ofMonoid_dom M x
/-- The range of every element in `ofMonoid M` is `1`. -/
theorem ofMonoid_ran (M : Type u) [Monoid M] (x : M) : (ofMonoid M).ran x = 1 :=
  PartialBinaryAlgebra.ObjFreeCategory.ofMonoid_ran M x
/-- The identity set of `ofMonoid M` is `{1}`. -/
theorem ofMonoid_identities (M : Type u) [Monoid M] :
    (ofMonoid M).identities = ({1} : Set M) :=
  PartialBinaryAlgebra.ObjFreeCategory.ofMonoid_identities M

/-- An object-free category has at most one identity iff all products are defined. -/
theorem subsingleton_identities_iff_forall_comp {C : Type u} (𝒞 : ObjFreeCategory C) :
    𝒞.identities.Subsingleton ↔ ∀ x y : C, 𝒞.Comp x y :=
  PartialBinaryAlgebra.ObjFreeCategory.subsingleton_identities_iff_forall_comp 𝒞

/-- A nonempty object-free category with at most one identity carries a canonical `Monoid`
structure whose multiplication is totalized category composition. -/
public noncomputable abbrev toMonoidOfSubsingletonIdentities {C : Type u} (𝒞 : ObjFreeCategory C)
    [Nonempty C] (hsub : 𝒞.identities.Subsingleton) : Monoid C :=
  PartialBinaryAlgebra.ObjFreeCategory.toMonoidOfSubsingletonIdentities 𝒞 hsub

end MonoidCorrespondence
end ObjFreeCategory

/-! #### Object-Free Groupoids and Equivalence with `CategoryTheory.PartialGroupoid` -/

/-- An object-free groupoid on `Q`: an object-free category equipped with an inversion unary
operation `inv` (`s'`) satisfying $s \circ s' = D(s)$ and $s' \circ s = R(s)$. -/
public abbrev ObjFreeGroupoid := PartialBinaryAlgebra.ObjFreeGroupoid
/-- Constructor for `ObjFreeGroupoid`. -/
public abbrev ObjFreeGroupoid.mk := @PartialBinaryAlgebra.ObjFreeGroupoid.mk
/-- Extensionality for `ObjFreeGroupoid`. -/
public abbrev ObjFreeGroupoid.ext := @PartialBinaryAlgebra.ObjFreeGroupoid.ext
/-- Underlying object-free category of an object-free groupoid. -/
public abbrev ObjFreeGroupoid.toObjFreeCategory {Q : Type u} (𝒬 : ObjFreeGroupoid Q) :
    ObjFreeCategory Q :=
  PartialBinaryAlgebra.ObjFreeGroupoid.toObjFreeCategory 𝒬

namespace ObjFreeGroupoid
section Basic
variable {Q : Type u} (𝒬 : ObjFreeGroupoid Q)

/-- Every element `s` is composable with `𝒬.inv s`. -/
theorem comp_self_inv (s : Q) : 𝒬.Comp s (𝒬.inv s) :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp_self_inv 𝒬 s
/-- `𝒬.inv s` is composable with `s`. -/
theorem comp_inv_self (s : Q) : 𝒬.Comp (𝒬.inv s) s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp_inv_self 𝒬 s
/-- Totalized right inverse law `s ∘ s' = D(s)`. -/
theorem comp_self_inv_val (s : Q) (h : 𝒬.Comp s (𝒬.inv s) := 𝒬.comp_self_inv s) :
    𝒬.comp s (𝒬.inv s) h = 𝒬.dom s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp_self_inv_val 𝒬 s h
/-- Totalized left inverse law `s' ∘ s = R(s)`. -/
theorem comp_inv_self_val (s : Q) (h : 𝒬.Comp (𝒬.inv s) s := 𝒬.comp_inv_self s) :
    𝒬.comp (𝒬.inv s) s h = 𝒬.ran s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp_inv_self_val 𝒬 s h

/-- Left inverse cancellation: `s' ∘ (s ∘ t) = t` whenever `s ∘ t` is defined. -/
theorem comp?_inv_comp_left {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.comp? (𝒬.inv s) (𝒬.comp s t hst) = some t :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp?_inv_comp_left 𝒬 hst

/-- Right inverse cancellation: `(s ∘ t) ∘ t' = s` whenever `s ∘ t` is defined. -/
theorem comp?_comp_inv_right {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.comp? (𝒬.comp s t hst) (𝒬.inv t) = some s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp?_comp_inv_right 𝒬 hst

/-- Left cancellation in an object-free groupoid. -/
theorem comp_left_cancel {s t₁ t₂ : Q} (h₁ : 𝒬.Comp s t₁) (h₂ : 𝒬.Comp s t₂)
    (heq : 𝒬.comp s t₁ h₁ = 𝒬.comp s t₂ h₂) : t₁ = t₂ :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp_left_cancel 𝒬 h₁ h₂ heq

/-- Right cancellation in an object-free groupoid. -/
theorem comp_right_cancel {s₁ s₂ t : Q} (h₁ : 𝒬.Comp s₁ t) (h₂ : 𝒬.Comp s₂ t)
    (heq : 𝒬.comp s₁ t h₁ = 𝒬.comp s₂ t h₂) : s₁ = s₂ :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp_right_cancel 𝒬 h₁ h₂ heq

/-- Uniqueness of inverse from right inverse equation `s ∘ t = D(s)`. -/
theorem inv_eq_of_comp?_eq_dom {s t : Q} (h : 𝒬.comp? s t = some (𝒬.dom s)) : t = 𝒬.inv s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.inv_eq_of_comp?_eq_dom 𝒬 h

/-- Uniqueness of inverse from left inverse equation `t ∘ s = R(s)`. -/
theorem inv_eq_of_comp?_eq_ran {s t : Q} (h : 𝒬.comp? t s = some (𝒬.ran s)) : t = 𝒬.inv s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.inv_eq_of_comp?_eq_ran 𝒬 h

/-- Every element in an object-free groupoid has a unique inverse. -/
theorem existsUnique_inv (s : Q) :
    ∃! t : Q, 𝒬.comp? s t = some (𝒬.dom s) ∧ 𝒬.comp? t s = some (𝒬.ran s) :=
  PartialBinaryAlgebra.ObjFreeGroupoid.existsUnique_inv 𝒬 s

/-- Two object-free groupoids with the same underlying partial composition are equal. -/
theorem ext_comp? {𝒬₁ 𝒬₂ : ObjFreeGroupoid Q} (h : 𝒬₁.comp? = 𝒬₂.comp?) : 𝒬₁ = 𝒬₂ :=
  PartialBinaryAlgebra.ObjFreeGroupoid.ext_comp? h

/-- Inversion is involutive: $(s')' = s$. -/
theorem inv_inv (s : Q) : 𝒬.inv (𝒬.inv s) = s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.inv_inv 𝒬 s

/-- Domain of an inverse: $D(s') = R(s)$. -/
theorem dom_inv (s : Q) : 𝒬.dom (𝒬.inv s) = 𝒬.ran s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.dom_inv 𝒬 s

/-- Range of an inverse: $R(s') = D(s)$. -/
theorem ran_inv (s : Q) : 𝒬.ran (𝒬.inv s) = 𝒬.dom s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.ran_inv 𝒬 s

/-- Every identity element is its own inverse. -/
theorem inv_eq_of_isIdentity {e : Q} (he : 𝒬.IsIdentity e) : 𝒬.inv e = e :=
  PartialBinaryAlgebra.ObjFreeGroupoid.inv_eq_of_isIdentity 𝒬 he

/-- Inverses `t'` and `s'` are composable iff `s` and `t` are composable. -/
theorem comp_inv_iff {s t : Q} : 𝒬.Comp (𝒬.inv t) (𝒬.inv s) ↔ 𝒬.Comp s t :=
  PartialBinaryAlgebra.ObjFreeGroupoid.comp_inv_iff 𝒬

/-- Anti-multiplicativity of inversion: $(s \circ t)' = t' \circ s'$. -/
theorem inv_comp {s t : Q} (hst : 𝒬.Comp s t) :
    𝒬.inv (𝒬.comp s t hst) = 𝒬.comp (𝒬.inv t) (𝒬.inv s) (𝒬.comp_inv_iff.mpr hst) :=
  PartialBinaryAlgebra.ObjFreeGroupoid.inv_comp 𝒬 hst

/-- Any functor between object-free groupoids automatically preserves inverses. -/
theorem map_inv_of_isObjFreeFunctor {Q' : Type v} {𝒬' : ObjFreeGroupoid Q'} {ρ : Q → Q'}
    (hρ : IsObjFreeFunctor 𝒬.toObjFreeCategory 𝒬'.toObjFreeCategory ρ) (s : Q) :
    ρ (𝒬.inv s) = 𝒬'.inv (ρ s) :=
  PartialBinaryAlgebra.ObjFreeGroupoid.map_inv_of_isObjFreeFunctor 𝒬 hρ s

/-- Every group `G` forms an object-free groupoid with single identity `1`. -/
public abbrev ofGroup (G : Type u) [Group G] : ObjFreeGroupoid G :=
  PartialBinaryAlgebra.ObjFreeGroupoid.ofGroup G

/-- Partial composition in `ofGroup G` is `some (g * h)`. -/
theorem ofGroup_comp? (G : Type u) [Group G] (g h : G) :
    (ofGroup G).comp? g h = some (g * h) :=
  PartialBinaryAlgebra.ObjFreeGroupoid.ofGroup_comp? G g h
/-- Inversion in `ofGroup G` is `g⁻¹`. -/
theorem ofGroup_inv (G : Type u) [Group G] (g : G) :
    (ofGroup G).inv g = g⁻¹ :=
  PartialBinaryAlgebra.ObjFreeGroupoid.ofGroup_inv G g

/-- A nonempty object-free groupoid with at most one identity carries a canonical `Group`
structure. -/
public noncomputable abbrev toGroupOfSubsingletonIdentities (𝒬 : ObjFreeGroupoid Q) [Nonempty Q]
    (hsub : 𝒬.identities.Subsingleton) : Group Q :=
  PartialBinaryAlgebra.ObjFreeGroupoid.toGroupOfSubsingletonIdentities 𝒬 hsub

/-- Convert an `ObjFreeGroupoid` (left-to-right composition) to a Lawson
`CategoryTheory.PartialGroupoid` (right-to-left composition `mul? x y = comp? y x`). -/
public abbrev toPartialGroupoid (𝒬 : ObjFreeGroupoid Q) : CategoryTheory.PartialGroupoid Q :=
  PartialBinaryAlgebra.ObjFreeGroupoid.toPartialGroupoid 𝒬

/-- Convert a `CategoryTheory.PartialGroupoid` to an `ObjFreeGroupoid` via opposite
multiplication `comp? x y = mul? y x`. -/
public noncomputable abbrev ofPartialGroupoid (𝒢 : CategoryTheory.PartialGroupoid Q)
    : ObjFreeGroupoid Q :=
  PartialBinaryAlgebra.ObjFreeGroupoid.ofPartialGroupoid 𝒢

/-- Canonical equivalence between left-to-right `ObjFreeGroupoid Q` and right-to-left
`CategoryTheory.PartialGroupoid Q`. -/
public noncomputable abbrev equivPartialGroupoid :
    ObjFreeGroupoid Q ≃ CategoryTheory.PartialGroupoid Q :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid

/-- Partial multiplication in `equivPartialGroupoid 𝒬` is opposite partial composition. -/
theorem equivPartialGroupoid_mul? (𝒬 : ObjFreeGroupoid Q) (x y : Q) :
    (equivPartialGroupoid 𝒬).mul? x y = 𝒬.comp? y x :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_mul? 𝒬 x y
/-- Partial composition in `equivPartialGroupoid.symm 𝒢` is opposite partial multiplication. -/
theorem equivPartialGroupoid_symm_comp? (𝒢 : CategoryTheory.PartialGroupoid Q)
    (x y : Q) : (equivPartialGroupoid.symm 𝒢).comp? x y = 𝒢.mul? y x :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_symm_comp? 𝒢 x y
/-- Composability in `equivPartialGroupoid 𝒬` reverses argument order. -/
theorem equivPartialGroupoid_comp_iff (𝒬 : ObjFreeGroupoid Q) (x y : Q) :
    (equivPartialGroupoid 𝒬).Comp x y ↔ 𝒬.Comp y x :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_comp_iff 𝒬 x y
/-- Totalized multiplication in `equivPartialGroupoid 𝒬` is opposite totalized composition. -/
theorem equivPartialGroupoid_mul (𝒬 : ObjFreeGroupoid Q) {x y : Q}
    (h : (equivPartialGroupoid 𝒬).Comp x y) :
    (equivPartialGroupoid 𝒬).mul x y h = 𝒬.comp y x h :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_mul 𝒬 h
/-- Identity elements coincide across `equivPartialGroupoid`. -/
theorem equivPartialGroupoid_isIdentity_iff (𝒬 : ObjFreeGroupoid Q) (e : Q) :
    (equivPartialGroupoid 𝒬).IsIdentity e ↔ 𝒬.IsIdentity e :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_isIdentity_iff 𝒬 e
/-- `dom` is preserved by `equivPartialGroupoid`. -/
theorem equivPartialGroupoid_dom (𝒬 : ObjFreeGroupoid Q) (s : Q) :
    (equivPartialGroupoid 𝒬).dom s = 𝒬.dom s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_dom 𝒬 s
/-- `ran` is preserved by `equivPartialGroupoid`. -/
theorem equivPartialGroupoid_ran (𝒬 : ObjFreeGroupoid Q) (s : Q) :
    (equivPartialGroupoid 𝒬).ran s = 𝒬.ran s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_ran 𝒬 s
/-- Inversion is preserved by `equivPartialGroupoid`. -/
theorem equivPartialGroupoid_inv (𝒬 : ObjFreeGroupoid Q) (s : Q) :
    (equivPartialGroupoid 𝒬).inv s = 𝒬.inv s :=
  PartialBinaryAlgebra.ObjFreeGroupoid.equivPartialGroupoid_inv 𝒬 s

end Basic
end ObjFreeGroupoid

/-! ### 3. Ordered Categories with Restrictions and Ordered Groupoids -/

/-- An ordered category with restrictions on `C`, extending `ObjFreeCategory C` and `PartialOrder C`
with monotonicity of `dom`/`ran` `(OC2)`, monotonicity of composition `(OC3)`, triviality of `≤` on
hom-sets `(OC4)`, and unique left restrictions `(OC8(i))`. -/
public abbrev OrderedCatWithRestrictions := PartialBinaryAlgebra.OrderedCatWithRestrictions
/-- Constructor for `OrderedCatWithRestrictions`. -/
public abbrev OrderedCatWithRestrictions.mk := @PartialBinaryAlgebra.OrderedCatWithRestrictions.mk
/-- Extensionality for `OrderedCatWithRestrictions`. -/
public abbrev OrderedCatWithRestrictions.ext := @PartialBinaryAlgebra.OrderedCatWithRestrictions.ext

namespace OrderedCatWithRestrictions
section Basic
variable {C : Type u} (𝒞 : OrderedCatWithRestrictions C)

/-- Unique left restriction $e \mid x$ of `x` to an identity `e ≤ D(x)`. -/
public noncomputable abbrev restrict (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) : C :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict 𝒞 e x he hle

/-- `e | x ≤ x`. -/
theorem restrict_le (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) :
    𝒞.le (𝒞.restrict e x he hle) x :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict_le 𝒞 e x he hle

/-- `D(e | x) = e`. -/
theorem dom_restrict (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) :
    𝒞.dom (𝒞.restrict e x he hle) = e :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.dom_restrict 𝒞 e x he hle

/-- Uniqueness of left restriction: if `y ≤ x` and `D(y) = e`, then `y = e | x`. -/
theorem restrict_unique {e x y : C} (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x))
    (hyx : 𝒞.le y x) (hyd : 𝒞.dom y = e) : y = 𝒞.restrict e x he hle :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict_unique 𝒞 he hle hyx hyd

/-- Every `x ≤ y` is the restriction of `y` to `D(x)`: $x = D(x) \mid y$. -/
theorem eq_restrict_of_le {x y : C} (hxy : 𝒞.le x y) :
    x = 𝒞.restrict (𝒞.dom x) y (𝒞.isIdentity_dom x) (𝒞.dom_mono hxy) :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.eq_restrict_of_le 𝒞 hxy

/-- Restricting an identity `f` to `e ≤ D(f)` yields `e`. -/
theorem restrict_of_isIdentity {e f : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f)
    (hle : 𝒞.le e (𝒞.dom f)) : 𝒞.restrict e f he hle = e :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict_of_isIdentity 𝒞 he hf hle

/-- Restricting `x` to its own domain yields `x`: $D(x) \mid x = x$. -/
theorem restrict_dom (x : C) :
    𝒞.restrict (𝒞.dom x) x (𝒞.isIdentity_dom x) (𝒞.le_refl _) = x :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict_dom 𝒞 x

/-- Iterated restriction collapses: $e \mid (f \mid x) = e \mid x$. -/
theorem restrict_restrict {e f x : C} (he : 𝒞.IsIdentity e) (hf : 𝒞.IsIdentity f)
    (hfx : 𝒞.le f (𝒞.dom x)) (hef : 𝒞.le e f) :
    𝒞.restrict e (𝒞.restrict f x hf hfx) he (by rw [𝒞.dom_restrict]; exact hef) =
      𝒞.restrict e x he (𝒞.le_trans _ _ _ hef hfx) :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict_restrict 𝒞 he hf hfx hef

/-- Restriction is monotone in both arguments. -/
theorem restrict_mono {e₁ e₂ x₁ x₂ : C} (he₁ : 𝒞.IsIdentity e₁) (he₂ : 𝒞.IsIdentity e₂)
    (h₁ : 𝒞.le e₁ (𝒞.dom x₁)) (h₂ : 𝒞.le e₂ (𝒞.dom x₂)) (he : 𝒞.le e₁ e₂) (hx : 𝒞.le x₁ x₂) :
    𝒞.le (𝒞.restrict e₁ x₁ he₁ h₁) (𝒞.restrict e₂ x₂ he₂ h₂) :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict_mono 𝒞 he₁ he₂ h₁ h₂ he hx

/-- Restriction of a composite: $e \mid (x \circ y) = (e \mid x) \circ (R(e \mid x) \mid y)$. -/
theorem restrict_comp {e x y : C} (hxy : 𝒞.Comp x y) (he : 𝒞.IsIdentity e)
    (hle : 𝒞.le e (𝒞.dom (𝒞.comp x y hxy))) :
    let x' := 𝒞.restrict e x he (by simpa only [𝒞.dom_comp hxy] using hle)
    let y' := 𝒞.restrict (𝒞.ran x') y (𝒞.isIdentity_ran x')
      (𝒞.le_trans _ _ _ (𝒞.ran_mono (𝒞.restrict_le e x he _))
        (by rw [𝒞.comp_iff_ran_eq_dom.mp hxy]; exact 𝒞.le_refl _))
    𝒞.restrict e (𝒞.comp x y hxy) he hle =
      𝒞.comp x' y' (𝒞.comp_iff_ran_eq_dom.mpr (𝒞.dom_restrict (𝒞.ran x') y _ _).symm) :=
  PartialBinaryAlgebra.OrderedCatWithRestrictions.restrict_comp 𝒞 hxy he hle

end Basic
end OrderedCatWithRestrictions

/-! #### Order-Preserving Functors -/

section OrdCatFunctors
variable {C : Type u} {D : Type v} {E : Type w}

/-- Predicate for an order-preserving functor between ordered categories with restrictions. -/
public abbrev IsOrdCatFunctor (𝒞 : OrderedCatWithRestrictions C) (𝒟 : OrderedCatWithRestrictions D)
    (ρ : C → D) : Prop :=
  PartialBinaryAlgebra.IsOrdCatFunctor 𝒞 𝒟 ρ
/-- Definitional unfolding of `IsOrdCatFunctor`. -/
theorem isOrdCatFunctor_def (𝒞 : OrderedCatWithRestrictions C) (𝒟 : OrderedCatWithRestrictions D)
    (ρ : C → D) :
    IsOrdCatFunctor 𝒞 𝒟 ρ =
      (IsObjFreeFunctor 𝒞.toObjFreeCategory 𝒟.toObjFreeCategory ρ ∧
        ∀ ⦃x y : C⦄, 𝒞.le x y → 𝒟.le (ρ x) (ρ y)) :=
  PartialBinaryAlgebra.isOrdCatFunctor_def 𝒞 𝒟 ρ
/-- Characterization of `IsOrdCatFunctor`. -/
theorem isOrdCatFunctor_iff {𝒞 : OrderedCatWithRestrictions C} {𝒟 : OrderedCatWithRestrictions D}
    {ρ : C → D} :
    IsOrdCatFunctor 𝒞 𝒟 ρ ↔
      IsObjFreeFunctor 𝒞.toObjFreeCategory 𝒟.toObjFreeCategory ρ ∧
      ∀ ⦃x y : C⦄, 𝒞.le x y → 𝒟.le (ρ x) (ρ y) :=
  PartialBinaryAlgebra.isOrdCatFunctor_iff

/-- An order-preserving functor commutes with left restrictions. -/
theorem IsOrdCatFunctor.map_restrict {𝒞 : OrderedCatWithRestrictions C}
    {𝒟 : OrderedCatWithRestrictions D} {ρ : C → D} (hρ : IsOrdCatFunctor 𝒞 𝒟 ρ)
    (e x : C) (he : 𝒞.IsIdentity e) (hle : 𝒞.le e (𝒞.dom x)) :
    ρ (𝒞.restrict e x he hle) =
      𝒟.restrict (ρ e) (ρ x) (hρ.1.map_isIdentity he) (hρ.1.map_dom x ▸ hρ.2 hle) :=
  PartialBinaryAlgebra.IsOrdCatFunctor.map_restrict hρ e x he hle

/-- Bundled order-preserving functor between ordered categories with restrictions. -/
public abbrev OrdCatFunctor (𝒞 : OrderedCatWithRestrictions C)
    (𝒟 : OrderedCatWithRestrictions D) :=
  PartialBinaryAlgebra.OrdCatFunctor 𝒞 𝒟
/-- Constructor for `OrdCatFunctor`. -/
public abbrev OrdCatFunctor.mk := @PartialBinaryAlgebra.OrdCatFunctor.mk
/-- Extensionality for `OrdCatFunctor`. -/
public abbrev OrdCatFunctor.ext := @PartialBinaryAlgebra.OrdCatFunctor.ext
/-- `FunLike` instance for bundled order-preserving functors. -/
public abbrev instFunLikeOrdCatFunctor := @PartialBinaryAlgebra.instFunLikeOrdCatFunctor

namespace OrdCatFunctor
variable {𝒞 : OrderedCatWithRestrictions C} {𝒟 : OrderedCatWithRestrictions D}
variable {ℰ : OrderedCatWithRestrictions E}
/-- Extract `IsOrdCatFunctor` from a bundled `OrdCatFunctor`. -/
theorem isOrdCatFunctor (F : OrdCatFunctor 𝒞 𝒟) : IsOrdCatFunctor 𝒞 𝒟 F :=
  PartialBinaryAlgebra.OrdCatFunctor.isOrdCatFunctor F
/-- Identity order-preserving functor. -/
public abbrev id (𝒞 : OrderedCatWithRestrictions C) : OrdCatFunctor 𝒞 𝒞 :=
  PartialBinaryAlgebra.OrdCatFunctor.id 𝒞
/-- Composition of bundled order-preserving functors. -/
public abbrev comp (G : OrdCatFunctor 𝒟 ℰ) (F : OrdCatFunctor 𝒞 𝒟) : OrdCatFunctor 𝒞 ℰ :=
  PartialBinaryAlgebra.OrdCatFunctor.comp G F
/-- Application of the identity `OrdCatFunctor`. -/
theorem id_apply (𝒞 : OrderedCatWithRestrictions C) (x : C) :
    (OrdCatFunctor.id 𝒞 : C → C) x = x :=
  PartialBinaryAlgebra.OrdCatFunctor.id_apply 𝒞 x
/-- Application of a composed `OrdCatFunctor`. -/
theorem comp_apply (G : OrdCatFunctor 𝒟 ℰ) (F : OrdCatFunctor 𝒞 𝒟) (x : C) :
    G.comp F x = G (F x) :=
  PartialBinaryAlgebra.OrdCatFunctor.comp_apply G F x
end OrdCatFunctor
end OrdCatFunctors

/-! #### Ordered Groupoids and Bridge to `CategoryTheory.PartialGroupoid.IsOrderedGroupoid` -/

/-- An ordered groupoid on `Q` (axioms `(OG1)–(OG3)`), extending `ObjFreeGroupoid Q` and
`PartialOrder Q` with monotone inversion, monotone composition, and unique left restrictions. -/
public abbrev OrderedGroupoid := PartialBinaryAlgebra.OrderedGroupoid
/-- Constructor for `OrderedGroupoid`. -/
public abbrev OrderedGroupoid.mk := @PartialBinaryAlgebra.OrderedGroupoid.mk
/-- Extensionality for `OrderedGroupoid`. -/
public abbrev OrderedGroupoid.ext := @PartialBinaryAlgebra.OrderedGroupoid.ext
/-- Underlying object-free groupoid of an ordered groupoid. -/
public abbrev OrderedGroupoid.toObjFreeGroupoid {Q : Type u} (𝒢 : OrderedGroupoid Q) :
    ObjFreeGroupoid Q :=
  PartialBinaryAlgebra.OrderedGroupoid.toObjFreeGroupoid 𝒢

namespace OrderedGroupoid
section Basic
variable {Q : Type u} (𝒢 : OrderedGroupoid Q)

/-- Automatic domain monotonicity `(OC2)` in an ordered groupoid: `x ≤ y → D(x) ≤ D(y)`. -/
theorem dom_mono {x y : Q} (h : 𝒢.le x y) : 𝒢.le (𝒢.dom x) (𝒢.dom y) :=
  PartialBinaryAlgebra.OrderedGroupoid.dom_mono 𝒢 h

/-- Automatic range monotonicity `(OC2)` in an ordered groupoid: `x ≤ y → R(x) ≤ R(y)`. -/
theorem ran_mono {x y : Q} (h : 𝒢.le x y) : 𝒢.le (𝒢.ran x) (𝒢.ran y) :=
  PartialBinaryAlgebra.OrderedGroupoid.ran_mono 𝒢 h

/-- Automatic hom-set triviality `(OC4)` in an ordered groupoid: if `D(x) = D(y)` and `x ≤ y`,
then `x = y`. -/
theorem eq_of_dom_le {x y : Q} (hd : 𝒢.dom x = 𝒢.dom y) (hxy : 𝒢.le x y) : x = y :=
  PartialBinaryAlgebra.OrderedGroupoid.eq_of_dom_le 𝒢 hd hxy

/-- Every ordered groupoid is canonically an ordered category with restrictions. -/
public abbrev toOrderedCatWithRestrictions (𝒢 : OrderedGroupoid Q) : OrderedCatWithRestrictions Q :=
  PartialBinaryAlgebra.OrderedGroupoid.toOrderedCatWithRestrictions 𝒢

/-- Left restriction $e \mid s$ in an ordered groupoid. -/
public noncomputable abbrev restrict (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) : Q :=
  PartialBinaryAlgebra.OrderedGroupoid.restrict 𝒢 e s he hle
/-- Definitional unfolding of `OrderedGroupoid.restrict`. -/
theorem restrict_def (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) :
    𝒢.restrict e s he hle = 𝒢.toOrderedCatWithRestrictions.restrict e s he hle :=
  PartialBinaryAlgebra.OrderedGroupoid.restrict_def 𝒢 e s he hle
/-- `𝒢.restrict e s he hle ≤ s`. -/
theorem restrict_le (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) :
    𝒢.le (𝒢.restrict e s he hle) s :=
  PartialBinaryAlgebra.OrderedGroupoid.restrict_le 𝒢 e s he hle
/-- Domain of left restriction: `D(e | s) = e`. -/
theorem dom_restrict (e s : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s)) :
    𝒢.dom (𝒢.restrict e s he hle) = e :=
  PartialBinaryAlgebra.OrderedGroupoid.dom_restrict 𝒢 e s he hle
/-- Uniqueness of left restriction in an ordered groupoid. -/
theorem restrict_unique {e s y : Q} (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.dom s))
    (hys : 𝒢.le y s) (hyd : 𝒢.dom y = e) : y = 𝒢.restrict e s he hle :=
  PartialBinaryAlgebra.OrderedGroupoid.restrict_unique 𝒢 he hle hys hyd

/-- Corestriction $s \mid e := (e \mid s')'$ in an ordered groupoid for `e ∈ D(Q)` with
`e ≤ R(s)`. -/
public noncomputable abbrev corestrict (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s))
    : Q :=
  PartialBinaryAlgebra.OrderedGroupoid.corestrict 𝒢 s e he hle
/-- Definitional unfolding of `OrderedGroupoid.corestrict`. -/
theorem corestrict_def (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s)) :
    𝒢.corestrict s e he hle =
      𝒢.inv (𝒢.restrict e (𝒢.inv s) he (by rw [𝒢.dom_inv]; exact hle)) :=
  PartialBinaryAlgebra.OrderedGroupoid.corestrict_def 𝒢 s e he hle
/-- `𝒢.corestrict s e he hle ≤ s`. -/
theorem corestrict_le (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s)) :
    𝒢.le (𝒢.corestrict s e he hle) s :=
  PartialBinaryAlgebra.OrderedGroupoid.corestrict_le 𝒢 s e he hle
/-- Range of corestriction: `R(s | e) = e`. -/
theorem ran_corestrict (s e : Q) (he : 𝒢.IsIdentity e)
    (hle : 𝒢.le e (𝒢.ran s)) : 𝒢.ran (𝒢.corestrict s e he hle) = e :=
  PartialBinaryAlgebra.OrderedGroupoid.ran_corestrict 𝒢 s e he hle
/-- Uniqueness of corestriction in an ordered groupoid. -/
theorem corestrict_unique {s e y : Q} (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s))
    (hys : 𝒢.le y s) (hyr : 𝒢.ran y = e) : y = 𝒢.corestrict s e he hle :=
  PartialBinaryAlgebra.OrderedGroupoid.corestrict_unique 𝒢 he hle hys hyr

/-- Unique corestriction characterization dual to `(OG3)`: for `e ∈ D(Q)` with `e ≤ R(s)`,
`corestrict s e` is the unique element `y ≤ s` with `R(y) = e`. -/
theorem existsUnique_corestrict (s e : Q) (he : 𝒢.IsIdentity e) (hle : 𝒢.le e (𝒢.ran s)) :
    ∃! y : Q, 𝒢.le y s ∧ 𝒢.ran y = e :=
  PartialBinaryAlgebra.OrderedGroupoid.existsUnique_corestrict 𝒢 s e he hle

/-- Bridge theorem: an `ObjFreeGroupoid Q` with `[PartialOrder Q]` satisfies `(OG1)–(OG3)` if and
only if its opposite `CategoryTheory.PartialGroupoid Q` satisfies
`CategoryTheory.PartialGroupoid.IsOrderedGroupoid`. -/
theorem isOrderedGroupoid_equivPartialGroupoid_iff (𝒬 : ObjFreeGroupoid Q) [PartialOrder Q] :
    (ObjFreeGroupoid.equivPartialGroupoid 𝒬).IsOrderedGroupoid ↔
      (∀ ⦃x y : Q⦄, x ≤ y → 𝒬.inv x ≤ 𝒬.inv y) ∧
      (∀ ⦃x₁ x₂ y₁ y₂ : Q⦄ (h₁ : 𝒬.Comp x₁ y₁) (h₂ : 𝒬.Comp x₂ y₂),
        x₁ ≤ x₂ → y₁ ≤ y₂ → 𝒬.comp x₁ y₁ h₁ ≤ 𝒬.comp x₂ y₂ h₂) ∧
      (∀ (e x : Q), 𝒬.IsIdentity e → e ≤ 𝒬.dom x → ∃! y : Q, y ≤ x ∧ 𝒬.dom y = e) :=
  PartialBinaryAlgebra.OrderedGroupoid.isOrderedGroupoid_equivPartialGroupoid_iff 𝒬

/-- Every `OrderedGroupoid Q` induces `CategoryTheory.PartialGroupoid.IsOrderedGroupoid` on
`ObjFreeGroupoid.equivPartialGroupoid 𝒢.toObjFreeGroupoid`. -/
theorem isOrderedGroupoid_equivPartialGroupoid :
    @CategoryTheory.PartialGroupoid.IsOrderedGroupoid Q
      (ObjFreeGroupoid.equivPartialGroupoid 𝒢.toObjFreeGroupoid) 𝒢.toPartialOrder :=
  PartialBinaryAlgebra.OrderedGroupoid.isOrderedGroupoid_equivPartialGroupoid 𝒢

/-- Construct an `OrderedGroupoid Q` from a `CategoryTheory.PartialGroupoid Q` satisfying
`IsOrderedGroupoid`. -/
public noncomputable abbrev ofPartialGroupoidIsOrdered {𝒢 : CategoryTheory.PartialGroupoid Q}
    [PartialOrder Q] (hOG : 𝒢.IsOrderedGroupoid) : OrderedGroupoid Q :=
  PartialBinaryAlgebra.OrderedGroupoid.ofPartialGroupoidIsOrdered hOG

/-- Canonical equivalence between bundled `OrderedGroupoid Q` and pairs of a `[PartialOrder Q]`
with a `CategoryTheory.PartialGroupoid Q` satisfying `IsOrderedGroupoid`. -/
public noncomputable abbrev equivPartialGroupoidOrdered :
    OrderedGroupoid Q ≃
      Σ (po : PartialOrder Q),
        {𝒢 : CategoryTheory.PartialGroupoid Q //
          @CategoryTheory.PartialGroupoid.IsOrderedGroupoid Q 𝒢 po} :=
  PartialBinaryAlgebra.OrderedGroupoid.equivPartialGroupoidOrdered

end Basic
end OrderedGroupoid

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The pair ordered groupoid on `X × X` equipped with the discrete partial order `Eq`, partial
composition `(x₁, x₂) ∘ (y₁, y₂) = some (x₁, y₂)` when `x₂ = y₁`, and inversion
`(x₁, x₂)' = (x₂, x₁)`. -/
public abbrev pairOrderedGroupoid (X : Type u) [DecidableEq X] : OrderedGroupoid (X × X) :=
  PartialBinaryAlgebra.pairOrderedGroupoid X

/-- The poset ordered groupoid on a partial order `P` with partial composition
`a ∘ b = some a` when `a = b` (and `none` otherwise), trivial inversion `a' = a`, and the
given partial order on `P`. -/
public abbrev posetOrderedGroupoid (P : Type u) [PartialOrder P] [DecidableEq P]
    : OrderedGroupoid P :=
  PartialBinaryAlgebra.posetOrderedGroupoid P

/-- Non-vacuity witness theorem establishing that `OrderedGroupoid` admits both a nontrivial
multi-identity groupoid (`pairOrderedGroupoid Bool`) with non-identity morphisms and a
nontrivial non-discrete ordered groupoid (`posetOrderedGroupoid Bool`). -/
theorem exists_nontrivial_orderedGroupoid_witnesses :
    (∃ (G : Type) (𝒢 : OrderedGroupoid G), ∃ e₁ e₂ s : G,
      𝒢.IsIdentity e₁ ∧ 𝒢.IsIdentity e₂ ∧ e₁ ≠ e₂ ∧ ¬ 𝒢.IsIdentity s) ∧
    (∃ (P : Type) (𝒬 : OrderedGroupoid P), ∃ x y : P, 𝒬.le x y ∧ x ≠ y) :=
  PartialBinaryAlgebra.exists_nontrivial_orderedGroupoid_witnesses

end NonVacuityWitnesses

end Papers.arxiv_2403_17282
