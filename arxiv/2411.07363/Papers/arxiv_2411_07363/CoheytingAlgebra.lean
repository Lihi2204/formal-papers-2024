module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safal Raman Aryal, "Intuitionistic logic,
   dual intuitionistic logic, and modality", arXiv:2411.07363 (v1),
   https://arxiv.org/abs/2411.07363. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Order.Category.HeytAlg
public import Mathlib.Order.Heyting.Boundary
public import Mathlib.Order.Ideal
public import Mathlib.Topology.Sets.Closeds

import Mathlib.Order.Fin.Basic

/-!
# Section 3: Dual Intuitionistic Logic and Co-Heyting Algebras

Formalizes Section 3 (*Dual intuitionistic logic*) of Safal Raman Aryal, *Intuitionistic logic,
dual intuitionistic logic, and modality*, arXiv:2411.07363v1, under standard Lean axioms:
implicational characterizations of lattice operations, order-dual co-Heyting algebras and
homomorphism duality, the category `CoheytAlg` and its equivalence with `HeytAlg`, closed sets
`TopologicalSpace.Closeds X` as a co-Heyting algebra, co-Heyting negation and the dual De Morgan
law, the Reyes–Zolfaghari co-Heyting boundary calculus, Tarskian consequence relations and
paraconsistent dual-intuitionistic semantics, the Boolean characterization via vanishing
boundaries, and dual order-ideal quotients of co-Heyting algebras.

## Main declarations

- `isGreatest_himp_eq_top_inf`, `isLeast_himp_eq_top_sup`: implicational characterizations of
  binary meet and join in a Heyting algebra.
- `ofDual_toDual_inf`, `ofDual_toDual_sup`, `toDual_sdiff_le_iff`, `ofDual_toDual_sdiff`,
  `ofDual_hnot_toDual`, `orderDual_sdiff_ne_himp_bool`: order-dual co-Heyting operations and
  the `Bool` counterexample to unflipped co-implication.
- `heytingHomOrderDualEquiv`, `IsHeytingMap`, `IsCoheytingMap`,
  `isHeytingMap_iff_isCoheytingMap_orderDual`: bundled and unbundled homomorphism duality.
- `CoheytAlg`, `heytToCoheytFunctor`, `coheytToHeytFunctor`, `heytAlgEquivCoheytAlg`,
  `heytAlgOpEquivCoheytAlgOp`, `fin3ToBoolCoheytingHom`, `isEmpty_heytAlgOpEquivCoheytAlg`:
  the concrete category of co-Heyting algebras, covariant and opposite categorical equivalences,
  and non-existence of a contravariant equivalence `HeytAlg.{0}ᵒᵖ ≌ CoheytAlg.{0}`.
- `closeds_sdiff_eq_closure`, `coe_closeds_sdiff`, `closedsComplCoheytingHom`,
  `coe_closeds_hnot`, `coheyting_hnot_inf`, `closure_compl_inter`,
  `exists_coheyting_hnot_sup_ne_inf`: closed-set co-Heyting subtraction, negation, dual De Morgan
  law, and failure of the disjunctive De Morgan law.
- `coe_closeds_boundary`, `coe_closeds_boundary_eq_frontier`, `fin3_boundary_one_ne_bot`,
  `exists_closeds_boundary_ne_bot`, `coheyting_sup_hnot_eq_top`, `closeds_union_closure_compl`:
  topological boundary formula, algebraic and topological paraconsistency witnesses, and the
  co-Heyting law of excluded middle.
- `IsConsequenceRel`, `isConsequenceRel_iff_tarskian`, `IsSubstitutionInvariant`,
  `IsPermInvariant`, `isConsequenceRel_intProvable`, `DualIntFormula`, `DualIntFormula.eval`,
  `DualIntEntails`, `isConsequenceRel_dualIntEntails`, `dualIntEntails_excluded_middle`,
  `not_dualIntEntails_paraconsistent_bot`, `not_dualIntEntails_paraconsistent_var`: Tarskian
  consequence relations, substitution invariance, and paraconsistent dual-intuitionistic
  propositional semantics.
- `coheyting_boundary_inf`, `coheyting_boundary_sup_eq`, `coheyting_boundary_idem_of_eq`,
  `coheyting_boundary_idem`, `coheyting_eq_hnot_hnot_sup_boundary`,
  `booleanAlgebraOfBoundaryEqBot`, `isBooleanCoheyting_iff_forall_boundary_eq_bot`,
  `exists_booleanAlgebra_iff_forall_boundary_eq_bot`,
  `closeds_forall_boundary_eq_bot_iff_forall_isClopen`: Reyes–Zolfaghari boundary identities and
  Boolean / clopen characterizations.
- `coheytingIdealSetoid`, `CoheytingIdealQuotient`, `coheytingIdealMk`,
  `coheytingIdealMk_surjective`, `coheytingIdealMk_eq_bot_iff`: congruence quotients of a
  co-Heyting algebra by an order ideal collapsing the ideal onto `⊥`.

## Source correspondence

- Definition 3.0.1 (lines 575–580): `isGreatest_himp_eq_top_inf`, `isLeast_himp_eq_top_sup`.
- Proposition 3.0.1 (lines 591–616): `ofDual_toDual_inf`, `ofDual_toDual_sup`,
  `toDual_sdiff_le_iff`, `ofDual_toDual_sdiff`, `ofDual_hnot_toDual`,
  `orderDual_sdiff_ne_himp_bool`.
- Proposition 3.0.2 (lines 619–637): `heytingHomOrderDualEquiv`, `IsHeytingMap`,
  `IsCoheytingMap`, `isHeytingMap_iff_isCoheytingMap_orderDual`.
- Proposition 3.0.3 and commutative-triangle reversal (lines 639–676): `CoheytAlg`,
  `heytToCoheytFunctor`, `coheytToHeytFunctor`, `heytAlgEquivCoheytAlg`,
  `heytAlgOpEquivCoheytAlgOp`, `heytToCoheytFunctor_op_comp_comm`, `fin3ToBoolCoheytingHom`,
  `isEmpty_heytAlgOpEquivCoheytAlg`.
- Proposition 3.0.4 (lines 692–716): `closeds_sdiff_eq_closure`, `coe_closeds_sdiff`,
  `closedsComplCoheytingHom`.
- Definition 3.0.2 (lines 732–745): `coheyting_hnot_eq_top_sdiff`, `coheyting_hnot_le_iff`,
  `coheyting_hnot_hnot_le`, `coe_closeds_hnot`.
- Proposition 3.0.5 and line 747 remark (lines 746–759): `coheyting_hnot_inf`,
  `closure_compl_inter`, `exists_coheyting_hnot_sup_ne_inf`.
- Definition 3.0.3 and Proposition 3.0.6 (lines 763–781): `coheyting_boundary_def`,
  `coe_closeds_boundary`, `coe_closeds_boundary_eq_frontier`, `fin3_boundary_one_ne_bot`,
  `exists_closeds_boundary_ne_bot`.
- Proposition 3.0.7 (lines 784–796): `coheyting_sup_hnot_eq_top`, `closeds_union_closure_compl`.
- Definition 3.0.4 and dual consequence discussion (lines 804–856): `IsConsequenceRel`,
  `isConsequenceRel_iff_tarskian`, `IsSubstitutionInvariant`, `IsPermInvariant`,
  `isConsequenceRel_intProvable`, `DualIntFormula`, `DualIntEntails`,
  `isConsequenceRel_dualIntEntails`, `dualIntEntails_excluded_middle`,
  `not_dualIntEntails_paraconsistent_bot`, `not_dualIntEntails_paraconsistent_var`.
- Proposition 3.0.8 (lines 863–916): `coheyting_boundary_inf`, `coheyting_boundary_sup_eq`,
  `coheyting_boundary_idem_of_eq`, `coheyting_boundary_idem`,
  `coheyting_eq_hnot_hnot_sup_boundary`.
- Proposition 3.0.9 and topological clopen remark (lines 924–942):
  `booleanAlgebraOfBoundaryEqBot`, `isBooleanCoheyting_iff_forall_boundary_eq_bot`,
  `exists_booleanAlgebra_iff_forall_boundary_eq_bot`,
  `closeds_forall_boundary_eq_bot_iff_forall_isClopen`.
- Dual ideal quotients (dualizing Section 1 Definition 1.0.15 / Proposition 1.0.5, lines 309–335):
  `coheytingIdealSetoid`, `CoheytingIdealQuotient`, `coheytingIdealMk`,
  `coheytingIdealMk_surjective`, `coheytingIdealMk_eq_bot_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2411_07363

open CategoryTheory Opposite Order OrderDual Set TopologicalSpace
open scoped Heyting

universe u v w

/-! ### Implicational Meet/Join Characterizations and Order-Dual Co-Heyting Algebras -/

section OrderDualDuality

/-- In any Heyting algebra, the meet `a ⊓ b` is the greatest element `x` satisfying `x ⇨ a = ⊤`
and `x ⇨ b = ⊤`. -/
theorem isGreatest_himp_eq_top_inf {H : Type u} [HeytingAlgebra H] (a b : H) :
    IsGreatest {x : H | x ⇨ a = ⊤ ∧ x ⇨ b = ⊤} (a ⊓ b) := by
  refine ⟨⟨himp_eq_top_iff.mpr inf_le_left, himp_eq_top_iff.mpr inf_le_right⟩, ?_⟩
  rintro x ⟨hxa, hxb⟩
  exact le_inf (himp_eq_top_iff.mp hxa) (himp_eq_top_iff.mp hxb)

/-- In any Heyting algebra, the join `a ⊔ b` is the least element `x` satisfying `a ⇨ x = ⊤`
and `b ⇨ x = ⊤`. -/
theorem isLeast_himp_eq_top_sup {H : Type u} [HeytingAlgebra H] (a b : H) :
    IsLeast {x : H | a ⇨ x = ⊤ ∧ b ⇨ x = ⊤} (a ⊔ b) := by
  refine ⟨⟨himp_eq_top_iff.mpr le_sup_left, himp_eq_top_iff.mpr le_sup_right⟩, ?_⟩
  rintro x ⟨hax, hbx⟩
  exact sup_le (himp_eq_top_iff.mp hax) (himp_eq_top_iff.mp hbx)

/-- In the order dual `Hᵒᵈ` of a Heyting algebra `H`, binary meet corresponds to binary join in
`H`. -/
@[simp, grind =]
theorem ofDual_toDual_inf {H : Type u} [HeytingAlgebra H] (a b : H) :
    ofDual (toDual a ⊓ toDual b) = a ⊔ b := rfl

/-- In the order dual `Hᵒᵈ` of a Heyting algebra `H`, binary join corresponds to binary meet in
`H`. -/
@[simp, grind =]
theorem ofDual_toDual_sup {H : Type u} [HeytingAlgebra H] (a b : H) :
    ofDual (toDual a ⊔ toDual b) = a ⊓ b := rfl

/-- Residuation law for co-Heyting subtraction on the order dual `Hᵒᵈ` of a Heyting algebra `H`. -/
@[simp, grind =]
theorem toDual_sdiff_le_iff {H : Type u} [HeytingAlgebra H] (a b z : H) :
    toDual a \ toDual b ≤ toDual z ↔ toDual a ≤ toDual b ⊔ toDual z := sdiff_le_iff

/-- In the order dual `Hᵒᵈ` of a Heyting algebra `H`, co-Heyting subtraction `toDual a \ toDual b`
equals the reversed Heyting implication `b ⇨ a`. -/
@[simp, grind =]
theorem ofDual_toDual_sdiff {H : Type u} [HeytingAlgebra H] (a b : H) :
    ofDual (toDual a \ toDual b) = b ⇨ a := rfl

/-- In the order dual `Hᵒᵈ` of a Heyting algebra `H`, co-Heyting negation `￢toDual a` equals the
Heyting pseudocomplement `aᶜ`. -/
@[simp, grind =]
theorem ofDual_hnot_toDual {H : Type u} [HeytingAlgebra H] (a : H) :
    ofDual (￢toDual a) = aᶜ := rfl

/-- Counterexample on `Bool` showing that order-dual co-Heyting subtraction `toDual a \ toDual b`
does not equal the unflipped Heyting implication `a ⇨ b` at `a = true, b = false`. -/
theorem orderDual_sdiff_ne_himp_bool :
    ofDual (toDual true \ toDual false) ≠ (true ⇨ false) := by decide

/-- Order-dual equivalence between Heyting algebra homomorphisms `L → K` and co-Heyting algebra
homomorphisms `Lᵒᵈ → Kᵒᵈ` acting identically on underlying elements. -/
def heytingHomOrderDualEquiv (L : Type u) (K : Type v) [HeytingAlgebra L] [HeytingAlgebra K] :
    HeytingHom L K ≃ CoheytingHom Lᵒᵈ Kᵒᵈ where
  toFun φ :=
    { toFun := toDual ∘ φ ∘ ofDual
      map_sup' a b := congrArg toDual (map_inf φ (ofDual a) (ofDual b))
      map_inf' a b := congrArg toDual (map_sup φ (ofDual a) (ofDual b))
      map_top' := congrArg toDual (map_bot φ)
      map_sdiff' a b := congrArg toDual (map_himp φ (ofDual b) (ofDual a)) }
  invFun ψ :=
    { toFun := ofDual ∘ ψ ∘ toDual
      map_sup' a b := congrArg ofDual (map_inf ψ (toDual a) (toDual b))
      map_inf' a b := congrArg ofDual (map_sup ψ (toDual a) (toDual b))
      map_bot' := congrArg ofDual (map_top ψ)
      map_himp' a b := congrArg ofDual (map_sdiff ψ (toDual b) (toDual a)) }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Evaluation of `heytingHomOrderDualEquiv` on an element of `Lᵒᵈ`. -/
@[simp, grind =]
theorem heytingHomOrderDualEquiv_apply {L : Type u} {K : Type v} [HeytingAlgebra L]
    [HeytingAlgebra K] (φ : HeytingHom L K) (a : Lᵒᵈ) :
    heytingHomOrderDualEquiv L K φ a = toDual (φ (ofDual a)) := rfl

/-- Evaluation of `(heytingHomOrderDualEquiv L K).symm` on an element of `L`. -/
@[simp, grind =]
theorem heytingHomOrderDualEquiv_symm_apply {L : Type u} {K : Type v} [HeytingAlgebra L]
    [HeytingAlgebra K] (ψ : CoheytingHom Lᵒᵈ Kᵒᵈ) (a : L) :
    (heytingHomOrderDualEquiv L K).symm ψ a = ofDual (ψ (toDual a)) := rfl

/-- Unbundled predicate asserting that `f : L → K` preserves `⊔`, `⊓`, `⊥`, and `⇨`. -/
def IsHeytingMap {L : Type u} {K : Type v} [HeytingAlgebra L] [HeytingAlgebra K] (f : L → K) :
    Prop :=
  (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧ (∀ a b, f (a ⊓ b) = f a ⊓ f b) ∧
    f ⊥ = ⊥ ∧ ∀ a b, f (a ⇨ b) = f a ⇨ f b

/-- Definitional unfolding of `IsHeytingMap`. -/
theorem isHeytingMap_def {L : Type u} {K : Type v} [HeytingAlgebra L] [HeytingAlgebra K]
    (f : L → K) :
    IsHeytingMap f = ((∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧ (∀ a b, f (a ⊓ b) = f a ⊓ f b) ∧
      f ⊥ = ⊥ ∧ ∀ a b, f (a ⇨ b) = f a ⇨ f b) := rfl

/-- Characterization of `IsHeytingMap` in terms of preservation of `⊔`, `⊓`, `⊥`, and `⇨`. -/
@[simp, grind =]
theorem isHeytingMap_iff {L : Type u} {K : Type v} [HeytingAlgebra L] [HeytingAlgebra K]
    {f : L → K} :
    IsHeytingMap f ↔ (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧ (∀ a b, f (a ⊓ b) = f a ⊓ f b) ∧
      f ⊥ = ⊥ ∧ ∀ a b, f (a ⇨ b) = f a ⇨ f b := Iff.rfl

/-- Unbundled predicate asserting that `g : L → K` between co-Heyting algebras preserves `⊔`,
`⊓`, `⊤`, and `\`. -/
def IsCoheytingMap {L : Type u} {K : Type v} [CoheytingAlgebra L] [CoheytingAlgebra K]
    (g : L → K) : Prop :=
  (∀ a b, g (a ⊔ b) = g a ⊔ g b) ∧ (∀ a b, g (a ⊓ b) = g a ⊓ g b) ∧
    g ⊤ = ⊤ ∧ ∀ a b, g (a \ b) = g a \ g b

/-- Definitional unfolding of `IsCoheytingMap`. -/
theorem isCoheytingMap_def {L : Type u} {K : Type v} [CoheytingAlgebra L] [CoheytingAlgebra K]
    (g : L → K) :
    IsCoheytingMap g = ((∀ a b, g (a ⊔ b) = g a ⊔ g b) ∧ (∀ a b, g (a ⊓ b) = g a ⊓ g b) ∧
      g ⊤ = ⊤ ∧ ∀ a b, g (a \ b) = g a \ g b) := rfl

/-- Characterization of `IsCoheytingMap` in terms of preservation of `⊔`, `⊓`, `⊤`, and `\`. -/
@[simp, grind =]
theorem isCoheytingMap_iff {L : Type u} {K : Type v} [CoheytingAlgebra L] [CoheytingAlgebra K]
    {g : L → K} :
    IsCoheytingMap g ↔ (∀ a b, g (a ⊔ b) = g a ⊔ g b) ∧ (∀ a b, g (a ⊓ b) = g a ⊓ g b) ∧
      g ⊤ = ⊤ ∧ ∀ a b, g (a \ b) = g a \ g b := Iff.rfl

/-- A map `f : L → K` between Heyting algebras preserves Heyting operations if and only if
`toDual ∘ f ∘ ofDual : Lᵒᵈ → Kᵒᵈ` preserves co-Heyting operations. -/
theorem isHeytingMap_iff_isCoheytingMap_orderDual {L : Type u} {K : Type v} [HeytingAlgebra L]
    [HeytingAlgebra K] (f : L → K) :
    IsHeytingMap f ↔ IsCoheytingMap (toDual ∘ f ∘ ofDual : Lᵒᵈ → Kᵒᵈ) :=
  ⟨fun ⟨hs, hi, hb, hh⟩ ↦
    ⟨fun a b ↦ congrArg toDual (hi (ofDual a) (ofDual b)),
      fun a b ↦ congrArg toDual (hs (ofDual a) (ofDual b)),
      congrArg toDual hb, fun a b ↦ congrArg toDual (hh (ofDual b) (ofDual a))⟩,
   fun ⟨hs, hi, ht, hd⟩ ↦
    ⟨fun a b ↦ congrArg ofDual (hi (toDual a) (toDual b)),
      fun a b ↦ congrArg ofDual (hs (toDual a) (toDual b)),
      congrArg ofDual ht, fun a b ↦ congrArg ofDual (hd (toDual b) (toDual a))⟩⟩

end OrderDualDuality

/-! ### The Category `CoheytAlg` and Categorical Duality with `HeytAlg` -/

/-- Bundled category object of co-Heyting algebras in universe `u`. -/
structure CoheytAlg : Type (u + 1) where
  /-- Underlying carrier type of the co-Heyting algebra. -/
  carrier : Type u
  /-- Co-Heyting algebra structure on `carrier`. -/
  [str : CoheytingAlgebra carrier]

namespace CoheytAlg

/-- Coercion from `CoheytAlg` to its underlying carrier type. -/
instance instCoeSort : CoeSort CoheytAlg.{u} (Type u) := ⟨CoheytAlg.carrier⟩

attribute [coe] CoheytAlg.carrier

/-- Co-Heyting algebra instance on the carrier of a `CoheytAlg`. -/
instance instCoheytingAlgebra (X : CoheytAlg.{u}) : CoheytingAlgebra X.carrier := X.str

/-- Bundle a type equipped with a `CoheytingAlgebra` instance as an object of `CoheytAlg`. -/
abbrev of (X : Type u) [CoheytingAlgebra X] : CoheytAlg.{u} := ⟨X⟩

/-- Carrier of `CoheytAlg.of X` is definitionally `X`. -/
theorem coe_of (X : Type u) [CoheytingAlgebra X] : (of X : Type u) = X := rfl

/-- Bundled morphism type between objects of `CoheytAlg`. -/
@[ext]
structure Hom (X Y : CoheytAlg.{u}) where
  /-- Internal constructor wrapping a `CoheytingHom`. -/
  mk ::
  /-- Underlying co-Heyting algebra homomorphism. -/
  hom' : CoheytingHom X Y

/-- Category structure on `CoheytAlg.{u}` with `CoheytingHom` morphisms. -/
instance instCategory : Category CoheytAlg.{u} where
  Hom X Y := Hom X Y
  id X := ⟨CoheytingHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `CoheytAlg.{u}` over `CoheytingHom`. -/
instance instConcreteCategory : ConcreteCategory CoheytAlg.{u} (CoheytingHom · ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Extract the underlying `CoheytingHom` from a morphism in `CoheytAlg`. -/
abbrev Hom.hom {X Y : CoheytAlg.{u}} (f : Hom X Y) : CoheytingHom X Y :=
  ConcreteCategory.hom (C := CoheytAlg.{u}) f

/-- Bundle a `CoheytingHom` as a morphism in `CoheytAlg`. -/
abbrev ofHom {X Y : Type u} [CoheytingAlgebra X] [CoheytingAlgebra Y] (f : CoheytingHom X Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := CoheytAlg.{u}) f

/-- Underlying `CoheytingHom` of the identity morphism in `CoheytAlg`. -/
@[simp, grind =]
theorem hom_id {X : CoheytAlg.{u}} : (𝟙 X : X ⟶ X).hom = CoheytingHom.id X := rfl

/-- Underlying `CoheytingHom` of a composite morphism in `CoheytAlg`. -/
@[simp, grind =]
theorem hom_comp {X Y Z : CoheytAlg.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

/-- Underlying `CoheytingHom` of `CoheytAlg.ofHom f` is `f`. -/
@[simp, grind =]
theorem hom_ofHom {X Y : Type u} [CoheytingAlgebra X] [CoheytingAlgebra Y]
    (f : CoheytingHom X Y) : (ofHom f).hom = f := rfl

/-- Re-bundling `(f : X ⟶ Y).hom` via `CoheytAlg.ofHom` recovers `f`. -/
@[simp, grind =]
theorem ofHom_hom {X Y : CoheytAlg.{u}} (f : X ⟶ Y) : ofHom f.hom = f := rfl

/-- `CoheytAlg.ofHom` preserves identity morphisms. -/
@[simp, grind =]
theorem ofHom_id {X : Type u} [CoheytingAlgebra X] : ofHom (CoheytingHom.id X) = 𝟙 (of X) := rfl

/-- `CoheytAlg.ofHom` reverses composition argument order to categorical diagram order. -/
@[simp, grind =]
theorem ofHom_comp {X Y Z : Type u} [CoheytingAlgebra X] [CoheytingAlgebra Y] [CoheytingAlgebra Z]
    (f : CoheytingHom X Y) (g : CoheytingHom Y Z) :
    ofHom (g.comp f) = ofHom f ≫ ofHom g := rfl

/-- Pointwise evaluation of `CoheytAlg.ofHom f`. -/
@[simp, grind =]
theorem ofHom_apply {X Y : Type u} [CoheytingAlgebra X] [CoheytingAlgebra Y]
    (f : CoheytingHom X Y) (x : X) : (ofHom f) x = f x := rfl

/-- Pointwise evaluation of the identity morphism in `CoheytAlg`. -/
@[simp, grind =]
theorem id_apply (X : CoheytAlg.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

/-- Pointwise evaluation of morphism composition in `CoheytAlg`. -/
@[simp, grind =]
theorem comp_apply {X Y Z : CoheytAlg.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Pointwise extensionality for morphisms in `CoheytAlg`. -/
@[ext]
theorem ext {X Y : CoheytAlg.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-- `CoheytAlg` is inhabited by the terminal one-element co-Heyting algebra `PUnit`. -/
instance instInhabited : Inhabited CoheytAlg.{u} := ⟨of PUnit⟩

/-- Construct an isomorphism in `CoheytAlg` from an order isomorphism. -/
def isoOfOrderIso {X Y : CoheytAlg.{u}} (e : X ≃o Y) : X ≅ Y where
  hom := ofHom e
  inv := ofHom e.symm
  hom_inv_id := Hom.ext (CoheytingHom.ext fun x ↦ e.symm_apply_apply x)
  inv_hom_id := Hom.ext (CoheytingHom.ext fun y ↦ e.apply_symm_apply y)

end CoheytAlg

section CategoricalEquivalence

/-- Covariant functor `HeytAlg.{u} ⥤ CoheytAlg.{u}` sending each Heyting algebra `X` to its order
dual `Xᵒᵈ` and each Heyting homomorphism `f : X ⟶ Y` to `toDual ∘ f ∘ ofDual`. -/
def heytToCoheytFunctor : HeytAlg.{u} ⥤ CoheytAlg.{u} where
  obj X := CoheytAlg.of X.carrierᵒᵈ
  map {X Y} f := CoheytAlg.ofHom (heytingHomOrderDualEquiv X.carrier Y.carrier f.hom)
  map_id _ := CoheytAlg.Hom.ext (CoheytingHom.ext fun _ ↦ rfl)
  map_comp _ _ := CoheytAlg.Hom.ext (CoheytingHom.ext fun _ ↦ rfl)

/-- Covariant functor `CoheytAlg.{u} ⥤ HeytAlg.{u}` sending each co-Heyting algebra `Y` to its
order dual `Yᵒᵈ` and each co-Heyting homomorphism `g : X ⟶ Y` to `toDual ∘ g ∘ ofDual`. -/
def coheytToHeytFunctor : CoheytAlg.{u} ⥤ HeytAlg.{u} where
  obj Y := HeytAlg.of Y.carrierᵒᵈ
  map g :=
    HeytAlg.ofHom
      { toFun := toDual ∘ g.hom ∘ ofDual
        map_sup' a b := congrArg toDual (map_inf g.hom (ofDual a) (ofDual b))
        map_inf' a b := congrArg toDual (map_sup g.hom (ofDual a) (ofDual b))
        map_bot' := congrArg toDual (map_top g.hom)
        map_himp' a b := congrArg toDual (map_sdiff g.hom (ofDual b) (ofDual a)) }
  map_id _ := HeytAlg.Hom.ext (HeytingHom.ext fun _ ↦ rfl)
  map_comp _ _ := HeytAlg.Hom.ext (HeytingHom.ext fun _ ↦ rfl)

/-- Double-dual isomorphism `X ≅ HeytAlg.of X.carrierᵒᵈᵒᵈ` in `HeytAlg`. -/
def heytDoubleDualIso (X : HeytAlg.{u}) : X ≅ HeytAlg.of X.carrierᵒᵈᵒᵈ where
  hom := ConcreteCategory.ofHom (C := HeytAlg.{u})
    { toFun := fun x ↦ toDual (toDual x)
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_bot' := rfl
      map_himp' := fun _ _ ↦ rfl }
  inv := ConcreteCategory.ofHom (C := HeytAlg.{u})
    { toFun := fun x ↦ ofDual (ofDual x)
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_bot' := rfl
      map_himp' := fun _ _ ↦ rfl }
  hom_inv_id := HeytAlg.Hom.ext (HeytingHom.ext fun _ ↦ rfl)
  inv_hom_id := HeytAlg.Hom.ext (HeytingHom.ext fun _ ↦ rfl)

/-- Double-dual isomorphism `CoheytAlg.of Y.carrierᵒᵈᵒᵈ ≅ Y` in `CoheytAlg`. -/
def coheytDoubleDualIso (Y : CoheytAlg.{u}) : CoheytAlg.of Y.carrierᵒᵈᵒᵈ ≅ Y where
  hom := ConcreteCategory.ofHom (C := CoheytAlg.{u})
    { toFun := fun y ↦ ofDual (ofDual y)
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_sdiff' := fun _ _ ↦ rfl }
  inv := ConcreteCategory.ofHom (C := CoheytAlg.{u})
    { toFun := fun y ↦ toDual (toDual y)
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_sdiff' := fun _ _ ↦ rfl }
  hom_inv_id := CoheytAlg.Hom.ext (CoheytingHom.ext fun _ ↦ rfl)
  inv_hom_id := CoheytAlg.Hom.ext (CoheytingHom.ext fun _ ↦ rfl)

/-- Covariant equivalence of categories `HeytAlg.{u} ≌ CoheytAlg.{u}` induced by order-dualizing
carriers while keeping underlying homomorphism functions unchanged. -/
def heytAlgEquivCoheytAlg : HeytAlg.{u} ≌ CoheytAlg.{u} where
  functor := heytToCoheytFunctor.{u}
  inverse := coheytToHeytFunctor.{u}
  unitIso := NatIso.ofComponents heytDoubleDualIso
    (fun _ ↦ HeytAlg.Hom.ext (HeytingHom.ext fun _ ↦ rfl))
  counitIso := NatIso.ofComponents coheytDoubleDualIso
    (fun _ ↦ CoheytAlg.Hom.ext (CoheytingHom.ext fun _ ↦ rfl))
  functor_unitIso_comp _ := CoheytAlg.Hom.ext (CoheytingHom.ext fun _ ↦ rfl)

/-- Opposite equivalence of categories `HeytAlg.{u}ᵒᵖ ≌ CoheytAlg.{u}ᵒᵖ` induced by
`heytAlgEquivCoheytAlg`. -/
def heytAlgOpEquivCoheytAlgOp : HeytAlg.{u}ᵒᵖ ≌ CoheytAlg.{u}ᵒᵖ :=
  heytAlgEquivCoheytAlg.{u}.op

/-- Reversal of a commuting triangle `f ≫ g = h` in `HeytAlg` under the opposite functor
`heytToCoheytFunctor.op : HeytAlgᵒᵖ ⥤ CoheytAlgᵒᵖ`: the reversed arrows compose in opposite
order to `h.op`. -/
theorem heytToCoheytFunctor_op_comp_comm {A B C : HeytAlg.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : A ⟶ C) (hcomm : f ≫ g = h) :
    heytToCoheytFunctor.op.map g.op ≫ heytToCoheytFunctor.op.map f.op =
      heytToCoheytFunctor.op.map h.op := by
  rw [← Functor.map_comp, ← op_comp, hcomm]

/-- Explicit co-Heyting algebra homomorphism `Fin 3 → Bool` sending `0, 1 ↦ false` and
`2 ↦ true`. -/
def fin3ToBoolCoheytingHom : CoheytingHom (Fin 3) Bool where
  toFun x := decide (x = 2)
  map_sup' a b := by fin_cases a <;> fin_cases b <;> decide
  map_inf' a b := by fin_cases a <;> fin_cases b <;> decide
  map_top' := by decide
  map_sdiff' a b := by fin_cases a <;> fin_cases b <;> decide

/-- Pointwise evaluation of `fin3ToBoolCoheytingHom`. -/
@[simp, grind =]
theorem fin3ToBoolCoheytingHom_apply (x : Fin 3) :
    fin3ToBoolCoheytingHom x = decide (x = 2) := rfl

/-- `fin3ToBoolCoheytingHom` is not injective since `0` and `1` both map to `false`. -/
theorem not_injective_fin3ToBoolCoheytingHom :
    ¬Function.Injective fin3ToBoolCoheytingHom := by
  intro hinj
  have h01 : (0 : Fin 3) = 1 :=
    hinj (by decide : fin3ToBoolCoheytingHom 0 = fin3ToBoolCoheytingHom 1)
  exact (by decide : (0 : Fin 3) ≠ 1) h01

private theorem subsingleton_of_heytingHom_punit {Y : Type u} [HeytingAlgebra Y]
    (f : HeytingHom PUnit Y) : Subsingleton Y :=
  subsingleton_of_bot_eq_top <| (map_bot f).symm.trans (map_top f)

@[instance_reducible]
private def uniqueFromOpPUnit (X : HeytAlg.{0}ᵒᵖ) : Unique (op (HeytAlg.of PUnit) ⟶ X) where
  default :=
    Quiver.Hom.op (X := X.unop) (Y := HeytAlg.of PUnit)
      (ConcreteCategory.ofHom (C := HeytAlg.{0})
        { toFun := fun _ ↦ PUnit.unit
          map_sup' := fun _ _ ↦ rfl
          map_inf' := fun _ _ ↦ rfl
          map_bot' := rfl
          map_himp' := fun _ _ ↦ rfl })
  uniq _ :=
    Quiver.Hom.unop_inj <| HeytAlg.Hom.ext <| HeytingHom.ext fun _ ↦ Subsingleton.elim _ _

private theorem isIso_to_opPUnit {X : HeytAlg.{0}ᵒᵖ} (f : X ⟶ op (HeytAlg.of PUnit)) :
    IsIso f := by
  have hsub : Subsingleton X.unop.carrier := subsingleton_of_heytingHom_punit f.unop.hom
  let g : op (HeytAlg.of PUnit) ⟶ X := (uniqueFromOpPUnit X).default
  refine ⟨⟨g, ?_, (uniqueFromOpPUnit (op (HeytAlg.of PUnit))).uniq _⟩⟩
  exact Quiver.Hom.unop_inj <| HeytAlg.Hom.ext <| HeytingHom.ext fun _ ↦ hsub.elim _ _

@[instance_reducible]
private def uniqueFromBoolCoheyt (Y : CoheytAlg.{0}) : Unique (CoheytAlg.of Bool ⟶ Y) where
  default :=
    CoheytAlg.ofHom
      { toFun := fun b ↦ cond b ⊤ ⊥
        map_sup' := fun a b ↦ by cases a <;> cases b <;> simp
        map_inf' := fun a b ↦ by cases a <;> cases b <;> simp
        map_top' := rfl
        map_sdiff' := fun a b ↦ by
          cases a <;> cases b <;>
            simp [show (true \ false : Bool) = true by decide,
              show (false \ true : Bool) = false by decide] }
  uniq g := by
    apply CoheytAlg.Hom.ext
    ext b
    cases b
    · exact map_bot g.hom
    · exact map_top g.hom

/-- There is no equivalence of categories between `HeytAlg.{0}ᵒᵖ` and `CoheytAlg.{0}`: the unique
initial object `op (HeytAlg.of PUnit)` of `HeytAlg.{0}ᵒᵖ` forces every incoming morphism to be an
isomorphism, whereas the initial object `CoheytAlg.of Bool` of `CoheytAlg.{0}` admits the
non-isomorphism `fin3ToBoolCoheytingHom : Fin 3 → Bool`. -/
theorem isEmpty_heytAlgOpEquivCoheytAlg : IsEmpty (HeytAlg.{0}ᵒᵖ ≌ CoheytAlg.{0}) := by
  refine ⟨fun E ↦ ?_⟩
  let I₀ : HeytAlg.{0}ᵒᵖ := op (HeytAlg.of PUnit)
  have hUniqueEI₀ : ∀ Y : CoheytAlg.{0}, Nonempty (Unique (E.functor.obj I₀ ⟶ Y)) := fun Y ↦ by
    let eqv : (E.functor.obj I₀ ⟶ Y) ≃ (I₀ ⟶ E.inverse.obj Y) :=
      E.toAdjunction.homEquiv I₀ Y
    let uI : Unique (I₀ ⟶ E.inverse.obj Y) := uniqueFromOpPUnit (E.inverse.obj Y)
    exact ⟨@Equiv.unique _ _ uI eqv⟩
  let uEE : Unique (E.functor.obj I₀ ⟶ E.functor.obj I₀) := (hUniqueEI₀ _).some
  let uEB : Unique (E.functor.obj I₀ ⟶ CoheytAlg.of Bool) := (hUniqueEI₀ _).some
  let uBE : Unique (CoheytAlg.of Bool ⟶ E.functor.obj I₀) := uniqueFromBoolCoheyt _
  let uBB : Unique (CoheytAlg.of Bool ⟶ CoheytAlg.of Bool) := uniqueFromBoolCoheyt _
  let isoBool : CoheytAlg.of Bool ≅ E.functor.obj I₀ :=
    { hom := uBE.default
      inv := uEB.default
      hom_inv_id := (uBB.uniq _).trans (uBB.uniq _).symm
      inv_hom_id := (uEE.uniq _).trans (uEE.uniq _).symm }
  let φ : CoheytAlg.of (Fin 3) ⟶ CoheytAlg.of Bool := CoheytAlg.ofHom fin3ToBoolCoheytingHom
  let ψ : CoheytAlg.of (Fin 3) ⟶ E.functor.obj I₀ := φ ≫ isoBool.hom
  let θ : E.inverse.obj (CoheytAlg.of (Fin 3)) ⟶ I₀ :=
    E.inverse.map ψ ≫ E.unitInv.app I₀
  have hθIso : IsIso θ := isIso_to_opPUnit θ
  have hψIso : IsIso ψ := by
    let r : E.functor.obj I₀ ⟶ E.functor.obj I₀ :=
      E.counitInv.app (E.functor.obj I₀) ≫ E.functor.map (E.unitInv.app I₀)
    have hNat : E.counitInv.app (CoheytAlg.of (Fin 3)) ≫ E.functor.map (E.inverse.map ψ) =
        ψ ≫ E.counitInv.app (E.functor.obj I₀) := (E.counitInv.naturality ψ).symm
    have hEq : E.counitInv.app (CoheytAlg.of (Fin 3)) ≫ E.functor.map θ = ψ ≫ r := by
      dsimp [θ, r]
      rw [Functor.map_comp, ← Category.assoc, hNat, Category.assoc]
    have _ : IsIso θ := hθIso
    have hIsoLHS : IsIso (E.counitInv.app (CoheytAlg.of (Fin 3)) ≫ E.functor.map θ) :=
      IsIso.comp_isIso
    have _ : IsIso r := IsIso.comp_isIso
    have _ : IsIso (ψ ≫ r) := hEq ▸ hIsoLHS
    exact IsIso.of_isIso_comp_right ψ r
  have hφIso : IsIso φ := by
    have _ : IsIso ψ := hψIso
    have _ : IsIso isoBool.inv := Iso.isIso_inv isoBool
    have hφeq : φ = ψ ≫ isoBool.inv := by simp [ψ]
    rw [hφeq]
    exact IsIso.comp_isIso
  have _ : IsIso φ := hφIso
  have hinj : Function.Injective fin3ToBoolCoheytingHom := by
    intro a b hab
    have hval : (inv φ).hom (φ.hom a) = (inv φ).hom (φ.hom b) := congrArg (inv φ).hom hab
    have hid : φ ≫ inv φ = 𝟙 (CoheytAlg.of (Fin 3)) := IsIso.hom_inv_id φ
    have ha : (inv φ).hom (φ.hom a) = a := congrArg (fun k ↦ k.hom a) hid
    have hb : (inv φ).hom (φ.hom b) = b := congrArg (fun k ↦ k.hom b) hid
    exact ha.symm.trans (hval.trans hb)
  exact not_injective_fin3ToBoolCoheytingHom hinj

end CategoricalEquivalence

/-! ### Closed Subsets as a Co-Heyting Algebra, Negation, De Morgan, Boundary, and LEM -/

section ClosedsAndCoheytingCalculus

/-- In the co-Heyting algebra `Closeds X` of closed subsets of a topological space `X`, co-Heyting
subtraction `A \ B` is the topological closure of `A ∩ Bᶜ`. -/
theorem closeds_sdiff_eq_closure {X : Type u} [TopologicalSpace X] (A B : Closeds X) :
    A \ B = Closeds.closure ((A : Set X) ∩ (B : Set X)ᶜ) := by
  apply le_antisymm
  · rw [sdiff_le_iff]
    intro x hx
    by_cases hxB : x ∈ (B : Set X)
    · exact Or.inl hxB
    · exact Or.inr (subset_closure ⟨hx, hxB⟩)
  · rw [Closeds.closure_le]
    rintro x ⟨hxA, hxB⟩
    have hle : A ≤ B ⊔ A \ B := le_sup_sdiff
    exact (hle hxA).resolve_left hxB

/-- Underlying set of the co-Heyting difference `A \ B` in `Closeds X` is `closure (A ∩ Bᶜ)`. -/
@[grind =]
theorem coe_closeds_sdiff {X : Type u} [TopologicalSpace X] (A B : Closeds X) :
    ((A \ B : Closeds X) : Set X) = closure ((A : Set X) ∩ (B : Set X)ᶜ) := by
  rw [closeds_sdiff_eq_closure, Closeds.coe_closure]

/-- The complement order isomorphism `Closeds.complOrderIso X : Closeds X ≃o (Opens X)ᵒᵈ` viewed as
a bundled co-Heyting algebra homomorphism. -/
def closedsComplCoheytingHom (X : Type u) [TopologicalSpace X] :
    CoheytingHom (Closeds X) (Opens X)ᵒᵈ :=
  Closeds.complOrderIso X

/-- Pointwise evaluation of `closedsComplCoheytingHom X`. -/
@[simp, grind =]
theorem closedsComplCoheytingHom_apply {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    closedsComplCoheytingHom X A = Closeds.complOrderIso X A := rfl

/-- Co-Heyting negation `￢a` in any co-Heyting algebra equals `⊤ \ a`. -/
theorem coheyting_hnot_eq_top_sdiff {H : Type u} [CoheytingAlgebra H] (a : H) :
    ￢a = ⊤ \ a := (top_sdiff' a).symm

/-- Adjoint characterization of co-Heyting negation: `￢a ≤ x` if and only if `a ⊔ x = ⊤`. -/
theorem coheyting_hnot_le_iff {H : Type u} [CoheytingAlgebra H] (a x : H) :
    ￢a ≤ x ↔ a ⊔ x = ⊤ := by
  rw [← top_sdiff', sdiff_le_iff, top_le_iff]

/-- Double co-Heyting negation is deflationary: `￢￢a ≤ a`. -/
theorem coheyting_hnot_hnot_le {H : Type u} [CoheytingAlgebra H] (a : H) :
    ￢￢a ≤ a := hnot_hnot_le

/-- In `Closeds X`, co-Heyting negation `￢A` has carrier `closure (Aᶜ)`. -/
@[grind =]
theorem coe_closeds_hnot {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    ((￢A : Closeds X) : Set X) = closure ((A : Set X)ᶜ) := by
  rw [← top_sdiff', coe_closeds_sdiff, Closeds.coe_top, univ_inter]

/-- Dual De Morgan law in any co-Heyting algebra: `￢(a ⊓ b) = ￢a ⊔ ￢b`. -/
theorem coheyting_hnot_inf {H : Type u} [CoheytingAlgebra H] (a b : H) :
    ￢(a ⊓ b) = ￢a ⊔ ￢b := hnot_inf_distrib a b

/-- Set-level topological dual De Morgan identity `closure ((s ∩ t)ᶜ) = closure sᶜ ∪ closure tᶜ`. -/
theorem closure_compl_inter {X : Type u} [TopologicalSpace X] (s t : Set X) :
    closure ((s ∩ t)ᶜ) = closure sᶜ ∪ closure tᶜ := by
  rw [compl_inter, closure_union]

private inductive ThreePt : Type
  | a : ThreePt
  | b : ThreePt
  | c : ThreePt
  deriving DecidableEq

private instance instTopologicalSpaceThreePt : TopologicalSpace ThreePt where
  IsOpen U := U = ∅ ∨ U = {.a} ∨ U = {.c} ∨ U = {.a, .c} ∨ U = Set.univ
  isOpen_univ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  isOpen_inter := by
    have hac : ({ThreePt.a} : Set ThreePt) ∩ {.c} = ∅ := by ext x; cases x <;> simp
    have hca : ({ThreePt.c} : Set ThreePt) ∩ {.a} = ∅ := by ext x; cases x <;> simp
    rintro U V (rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl) <;>
      simp [hac, hca]
  isOpen_sUnion := by
    intro S hS
    by_cases hUniv : Set.univ ∈ S
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem hUniv)))))
    have hsub : ⋃₀ S ⊆ ({.a, .c} : Set ThreePt) := by
      intro x hx
      rcases Set.mem_sUnion.mp hx with ⟨U, hUS, hxU⟩
      rcases hS U hUS with rfl | rfl | rfl | rfl | rfl
      · exact False.elim hxU
      · simp at hxU; simp [hxU]
      · simp at hxU; simp [hxU]
      · exact hxU
      · exact False.elim (hUniv hUS)
    by_cases ha : ThreePt.a ∈ ⋃₀ S
    · by_cases hc : ThreePt.c ∈ ⋃₀ S
      · right; right; right; left
        exact Set.Subset.antisymm hsub fun x hx ↦ by rcases hx with rfl | rfl <;> assumption
      · right; left
        refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
        · rcases hsub hx with rfl | rfl; exacts [rfl, False.elim (hc hx)]
        · rwa [Set.mem_singleton_iff.mp hx]
    · by_cases hc : ThreePt.c ∈ ⋃₀ S
      · right; right; left
        refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
        · rcases hsub hx with rfl | rfl; exacts [False.elim (ha hx), rfl]
        · rwa [Set.mem_singleton_iff.mp hx]
      · left; ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx; rcases hsub hx with rfl | rfl; exacts [ha hx, hc hx]

private theorem isClosed_threePt_ab : IsClosed ({.a, .b} : Set ThreePt) := by
  rw [← isOpen_compl_iff]
  refine Or.inr (Or.inr (Or.inl ?_))
  ext x; cases x <;> simp

private theorem isClosed_threePt_bc : IsClosed ({.b, .c} : Set ThreePt) := by
  rw [← isOpen_compl_iff]
  refine Or.inr (Or.inl ?_)
  ext x; cases x <;> simp

/-- There exists a finite co-Heyting algebra and elements `a, b` for which the disjunctive De
Morgan identity fails (`￢(a ⊔ b) ≠ ￢a ⊓ ￢b`). -/
theorem exists_coheyting_hnot_sup_ne_inf :
    ∃ (H : Type) (_ : CoheytingAlgebra H) (a b : H), ￢(a ⊔ b) ≠ ￢a ⊓ ￢b := by
  let A : Closeds ThreePt := ⟨{.a, .b}, isClosed_threePt_ab⟩
  let B : Closeds ThreePt := ⟨{.b, .c}, isClosed_threePt_bc⟩
  refine ⟨Closeds ThreePt, inferInstance, A, B, fun h ↦ ?_⟩
  have hA : (A : Set ThreePt) = {.a, .b} := rfl
  have hB : (B : Set ThreePt) = {.b, .c} := rfl
  have hmem : ThreePt.b ∈ ((￢(A ⊔ B) : Closeds ThreePt) : Set ThreePt) ↔
      ThreePt.b ∈ ((￢A ⊓ ￢B : Closeds ThreePt) : Set ThreePt) := by rw [h]
  have hL : ThreePt.b ∉ ((￢(A ⊔ B) : Closeds ThreePt) : Set ThreePt) := by
    rw [coe_closeds_hnot, Closeds.coe_sup, hA, hB]
    have hunion : ({ThreePt.a, .b} : Set ThreePt) ∪ {.b, .c} = Set.univ := by
      ext x; cases x <;> simp
    rw [hunion, compl_univ, closure_empty]
    exact Set.notMem_empty _
  have hR1 : ThreePt.b ∈ closure ((A : Set ThreePt)ᶜ) := by
    rw [hA, mem_closure_iff]
    rintro U (rfl | rfl | rfl | rfl | rfl) hbU
    · exact False.elim hbU
    · simp at hbU
    · simp at hbU
    · simp at hbU
    · exact ⟨.c, trivial, by simp⟩
  have hR2 : ThreePt.b ∈ closure ((B : Set ThreePt)ᶜ) := by
    rw [hB, mem_closure_iff]
    rintro U (rfl | rfl | rfl | rfl | rfl) hbU
    · exact False.elim hbU
    · simp at hbU
    · simp at hbU
    · simp at hbU
    · exact ⟨.a, trivial, by simp⟩
  have hR : ThreePt.b ∈ ((￢A ⊓ ￢B : Closeds ThreePt) : Set ThreePt) := by
    rw [Closeds.coe_inf, coe_closeds_hnot, coe_closeds_hnot]
    exact ⟨hR1, hR2⟩
  exact hL (hmem.mpr hR)

/-- Definitional unfolding of the co-Heyting boundary operator `∂ a = a ⊓ ￢a`. -/
theorem coheyting_boundary_def {H : Type u} [CoheytingAlgebra H] (a : H) :
    ∂ a = a ⊓ ￢a := rfl

/-- In `Closeds X`, the co-Heyting boundary `∂ A` has carrier `(A : Set X) ∩ closure (Aᶜ)`. -/
@[grind =]
theorem coe_closeds_boundary {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    ((∂ A : Closeds X) : Set X) = (A : Set X) ∩ closure ((A : Set X)ᶜ) := by
  rw [Coheyting.boundary, Closeds.coe_inf, coe_closeds_hnot]

/-- In `Closeds X`, the carrier of the co-Heyting boundary `∂ A` coincides with the topological
frontier `frontier (A : Set X)`. -/
theorem coe_closeds_boundary_eq_frontier {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    ((∂ A : Closeds X) : Set X) = frontier (A : Set X) := by
  rw [coe_closeds_boundary, frontier_eq_closure_inter_closure, A.isClosed.closure_eq]

/-- Algebraic paraconsistency witness on `Fin 3`: `∂ (1 : Fin 3) = 1 ≠ ⊥`. -/
theorem fin3_boundary_one_ne_bot : ∂ (1 : Fin 3) ≠ ⊥ := by
  have hb : ∂ (1 : Fin 3) = 1 := by change (1 : Fin 3) ⊓ ￢(1 : Fin 3) = 1; decide
  rw [hb]; decide

/-- Topological paraconsistency witness: there exists a 3-point topological space `X` and a closed
subset `A : Closeds X` whose co-Heyting boundary `∂ A` is non-empty (`∂ A ≠ ⊥`). -/
theorem exists_closeds_boundary_ne_bot :
    ∃ (X : Type) (_ : TopologicalSpace X) (A : Closeds X), ∂ A ≠ ⊥ := by
  let A : Closeds ThreePt := ⟨{.a, .b}, isClosed_threePt_ab⟩
  refine ⟨ThreePt, instTopologicalSpaceThreePt, A, ?_⟩
  have hA : (A : Set ThreePt) = {.a, .b} := rfl
  rw [← Closeds.coe_nonempty, coe_closeds_boundary, hA]
  refine ⟨.b, by simp, ?_⟩
  rw [mem_closure_iff]
  rintro U (rfl | rfl | rfl | rfl | rfl) hbU
  · exact False.elim hbU
  · simp at hbU
  · simp at hbU
  · simp at hbU
  · exact ⟨.c, trivial, by simp⟩

/-- Law of Excluded Middle in any co-Heyting algebra: `a ⊔ ￢a = ⊤`. -/
theorem coheyting_sup_hnot_eq_top {H : Type u} [CoheytingAlgebra H] (a : H) :
    a ⊔ ￢a = ⊤ := sup_hnot_self a

/-- Topological Law of Excluded Middle for closed sets: `A ∪ closure (Aᶜ) = Set.univ`. -/
theorem closeds_union_closure_compl {X : Type u} [TopologicalSpace X] (A : Closeds X) :
    (A : Set X) ∪ closure ((A : Set X)ᶜ) = Set.univ := by
  rw [← coe_closeds_hnot, ← Closeds.coe_sup, coheyting_sup_hnot_eq_top, Closeds.coe_top]

end ClosedsAndCoheytingCalculus

/-! ### Consequence Relations and Paraconsistent Dual-Intuitionistic Semantics -/

section ConsequenceRelations

/-- Abstract consequence relation predicate on `Set A → A → Prop` matching the three axioms of
reflexivity (`x ∈ X → r X x`), membership weakening (`x ∈ X → X ⊆ Y → r Y x`), and cut
(`(∀ y ∈ Y, r X y) → r Y x → r X x`). -/
def IsConsequenceRel {A : Type u} (r : Set A → A → Prop) : Prop :=
  (∀ X x, x ∈ X → r X x) ∧ (∀ X Y x, x ∈ X → X ⊆ Y → r Y x) ∧
    (∀ X Y x, (∀ y ∈ Y, r X y) → r Y x → r X x)

/-- Definitional unfolding of `IsConsequenceRel`. -/
theorem isConsequenceRel_def {A : Type u} (r : Set A → A → Prop) :
    IsConsequenceRel r = ((∀ X x, x ∈ X → r X x) ∧ (∀ X Y x, x ∈ X → X ⊆ Y → r Y x) ∧
      (∀ X Y x, (∀ y ∈ Y, r X y) → r Y x → r X x)) := rfl

/-- Full monotonicity (`r X x → X ⊆ Y → r Y x`) follows from reflexivity and cut in any
`IsConsequenceRel`. -/
theorem IsConsequenceRel.mono {A : Type u} {r : Set A → A → Prop} (hr : IsConsequenceRel r)
    {X Y : Set A} {x : A} (hXx : r X x) (hXY : X ⊆ Y) : r Y x :=
  hr.2.2 Y X x (fun y hy ↦ hr.1 Y y (hXY hy)) hXx

/-- Equivalence between `IsConsequenceRel` and the standard Tarskian axioms of reflexivity, full
monotonicity, and cut. -/
@[simp, grind =]
theorem isConsequenceRel_iff_tarskian {A : Type u} {r : Set A → A → Prop} :
    IsConsequenceRel r ↔ (∀ X x, x ∈ X → r X x) ∧ (∀ X Y x, r X x → X ⊆ Y → r Y x) ∧
      (∀ X Y x, (∀ y ∈ Y, r X y) → r Y x → r X x) :=
  ⟨fun hr ↦ ⟨hr.1, fun _ _ _ hXx hXY ↦ hr.mono hXx hXY, hr.2.2⟩,
    fun ⟨hrefl, hmono, hcut⟩ ↦
      ⟨hrefl, fun X Y x hx hXY ↦ hmono X Y x (hrefl X x hx) hXY, hcut⟩⟩

/-- Substitution invariance of a consequence relation `r` with respect to a family `EndSet` of
endomorphisms `A → A`. -/
def IsSubstitutionInvariant {A : Type u} (EndSet : Set (A → A)) (r : Set A → A → Prop) : Prop :=
  ∀ σ ∈ EndSet, ∀ X x, r X x → r (σ '' X) (σ x)

/-- Definitional unfolding of `IsSubstitutionInvariant`. -/
theorem isSubstitutionInvariant_def {A : Type u} (EndSet : Set (A → A)) (r : Set A → A → Prop) :
    IsSubstitutionInvariant EndSet r = ∀ σ ∈ EndSet, ∀ X x, r X x → r (σ '' X) (σ x) := rfl

/-- Bilateral permutation invariance of a consequence relation along a set of bijections `PermSet`
on `A`. -/
def IsPermInvariant {A : Type u} (PermSet : Set (A ≃ A)) (r : Set A → A → Prop) : Prop :=
  ∀ e ∈ PermSet, ∀ X x, r X x ↔ r (e '' X) (e x)

/-- Definitional unfolding of `IsPermInvariant`. -/
theorem isPermInvariant_def {A : Type u} (PermSet : Set (A ≃ A)) (r : Set A → A → Prop) :
    IsPermInvariant PermSet r = ∀ e ∈ PermSet, ∀ X x, r X x ↔ r (e '' X) (e x) := rfl

/-- Intuitionistic Hilbert provability `IntProvable` is a Tarskian consequence relation. -/
theorem isConsequenceRel_intProvable (P : Type u) :
    IsConsequenceRel (@IntProvable P) :=
  isConsequenceRel_iff_tarskian.mpr
    ⟨fun _ _ hx ↦ .hyp hx, fun _ _ _ h hXY ↦ h.mono hXY,
      fun _ _ _ hXY hYx ↦ hYx.of_forall_provable hXY⟩

/-- Intuitionistic Hilbert provability `IntProvable` is substitution-invariant under all syntactic
formula substitutions `IntFormula.bind σ`. -/
theorem isSubstitutionInvariant_intProvable (P : Type u) :
    IsSubstitutionInvariant {f : IntFormula P → IntFormula P | ∃ σ, f = IntFormula.bind σ}
      (@IntProvable P) := by
  rintro _ ⟨σ, rfl⟩ _ _ h; exact h.bind σ

/-- Intuitionistic Hilbert provability `IntProvable` is bilaterally invariant under all variable
permutations `IntFormula.mapEquiv e`. -/
theorem isPermInvariant_intProvable (P : Type u) :
    IsPermInvariant {E : IntFormula P ≃ IntFormula P | ∃ e : P ≃ P, E = IntFormula.mapEquiv e}
      (@IntProvable P) := by
  rintro _ ⟨e, rfl⟩ X x
  refine ⟨fun h ↦ h.map e, fun h ↦ ?_⟩
  have h' : IntProvable (IntFormula.map e.symm '' (IntFormula.map e '' X))
      ((x.map e).map e.symm) := h.map e.symm
  have himg : IntFormula.map e.symm '' (IntFormula.map e '' X) = X := by
    ext θ; simp [Set.mem_image, ← IntFormula.map_comp]
  have hx : (x.map e).map e.symm = x := by
    rw [← IntFormula.map_comp, e.symm_comp_self, IntFormula.map_id]
  rwa [himg, hx] at h'

/-- Dual-intuitionistic propositional formulas over `P : Type u` with primitives `var`, `top`,
`bot`, `and`, `or`, and co-implication `coimp` (`φ ← ψ`). -/
inductive DualIntFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : DualIntFormula P
  /-- Syntactic verum `⊤`. -/
  | top : DualIntFormula P
  /-- Syntactic falsum `⊥`. -/
  | bot : DualIntFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : DualIntFormula P) : DualIntFormula P
  /-- Binary disjunction `φ ∨ ψ`. -/
  | or (φ ψ : DualIntFormula P) : DualIntFormula P
  /-- Co-Heyting subtraction / co-implication `φ ← ψ`. -/
  | coimp (φ ψ : DualIntFormula P) : DualIntFormula P
  deriving DecidableEq

namespace DualIntFormula

/-- Syntactic co-Heyting negation `~φ := ⊤ ← φ`. -/
def hnot {P : Type u} (φ : DualIntFormula P) : DualIntFormula P := coimp top φ

/-- Definitional unfolding of `DualIntFormula.hnot`. -/
@[grind =]
theorem hnot_def {P : Type u} (φ : DualIntFormula P) : φ.hnot = coimp top φ := rfl

/-- Syntactic co-Heyting boundary `∂φ := φ ∧ ~φ`. -/
def boundary {P : Type u} (φ : DualIntFormula P) : DualIntFormula P := and φ φ.hnot

/-- Definitional unfolding of `DualIntFormula.boundary`. -/
@[grind =]
theorem boundary_def {P : Type u} (φ : DualIntFormula P) : φ.boundary = and φ φ.hnot := rfl

/-- Simultaneous substitution on `DualIntFormula`. -/
def bind {P : Type u} {Q : Type v} (σ : P → DualIntFormula Q) :
    DualIntFormula P → DualIntFormula Q
  | var p => σ p | top => top | bot => bot
  | and φ ψ => and (φ.bind σ) (ψ.bind σ)
  | or φ ψ => or (φ.bind σ) (ψ.bind σ)
  | coimp φ ψ => coimp (φ.bind σ) (ψ.bind σ)

/-- Variable renaming on `DualIntFormula` along `f : P → Q`. -/
def map {P : Type u} {Q : Type v} (f : P → Q) : DualIntFormula P → DualIntFormula Q
  | var p => var (f p) | top => top | bot => bot
  | and φ ψ => and (φ.map f) (ψ.map f)
  | or φ ψ => or (φ.map f) (ψ.map f)
  | coimp φ ψ => coimp (φ.map f) (ψ.map f)

/-- Variable renaming along `id` is the identity on `DualIntFormula`. -/
@[simp, grind =]
theorem map_id {P : Type u} (φ : DualIntFormula P) : φ.map id = φ := by
  induction φ <;> simp [map, *]

/-- Variable renaming commutes with function composition on `DualIntFormula`. -/
@[simp, grind =]
theorem map_comp {P : Type u} {Q : Type v} {R : Type w} (g : Q → R) (f : P → Q)
    (φ : DualIntFormula P) : φ.map (g ∘ f) = (φ.map f).map g := by
  induction φ <;> simp [map, *]

/-- Formula bijection `DualIntFormula P ≃ DualIntFormula Q` induced by a variable bijection
`e : P ≃ Q`. -/
def mapEquiv {P : Type u} {Q : Type v} (e : P ≃ Q) : DualIntFormula P ≃ DualIntFormula Q where
  toFun := map e
  invFun := map e.symm
  left_inv φ := by rw [← map_comp, e.symm_comp_self, map_id]
  right_inv ψ := by rw [← map_comp, e.self_comp_symm, map_id]

/-- Evaluation of a dual-intuitionistic formula `φ : DualIntFormula P` in any co-Heyting algebra
`H` under valuation `V : P → H`. -/
def eval {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H) : DualIntFormula P → H
  | var p => V p | top => ⊤ | bot => ⊥
  | and φ ψ => φ.eval V ⊓ ψ.eval V
  | or φ ψ => φ.eval V ⊔ ψ.eval V
  | coimp φ ψ => φ.eval V \ ψ.eval V

/-- Evaluation of an atomic variable `var p` returns `V p`. -/
@[simp, grind =]
theorem eval_var {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H) (p : P) :
    (var p).eval V = V p := rfl

/-- Evaluation of `top` returns `⊤`. -/
@[simp, grind =]
theorem eval_top {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H) :
    (top : DualIntFormula P).eval V = ⊤ := rfl

/-- Evaluation of `bot` returns `⊥`. -/
@[simp, grind =]
theorem eval_bot {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H) :
    (bot : DualIntFormula P).eval V = ⊥ := rfl

/-- Evaluation of `and φ ψ` returns `φ.eval V ⊓ ψ.eval V`. -/
@[simp, grind =]
theorem eval_and {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H)
    (φ ψ : DualIntFormula P) : (and φ ψ).eval V = φ.eval V ⊓ ψ.eval V := rfl

/-- Evaluation of `or φ ψ` returns `φ.eval V ⊔ ψ.eval V`. -/
@[simp, grind =]
theorem eval_or {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H)
    (φ ψ : DualIntFormula P) : (or φ ψ).eval V = φ.eval V ⊔ ψ.eval V := rfl

/-- Evaluation of `coimp φ ψ` returns `φ.eval V \ ψ.eval V`. -/
@[simp, grind =]
theorem eval_coimp {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H)
    (φ ψ : DualIntFormula P) : (coimp φ ψ).eval V = φ.eval V \ ψ.eval V := rfl

/-- Evaluation of `φ.hnot` returns co-Heyting negation `￢(φ.eval V)`. -/
@[simp, grind =]
theorem eval_hnot {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H)
    (φ : DualIntFormula P) : φ.hnot.eval V = ￢(φ.eval V) := by
  rw [hnot_def, eval_coimp, eval_top, top_sdiff']

/-- Evaluation of `φ.boundary` returns the co-Heyting boundary `∂ (φ.eval V)`. -/
@[simp, grind =]
theorem eval_boundary {P : Type u} {H : Type w} [CoheytingAlgebra H] (V : P → H)
    (φ : DualIntFormula P) : φ.boundary.eval V = ∂ (φ.eval V) := by
  rw [boundary_def, eval_and, eval_hnot, Coheyting.boundary]

/-- Evaluation commutes with simultaneous substitution `bind`. -/
@[simp, grind =]
theorem eval_bind {P : Type u} {Q : Type v} {H : Type w} [CoheytingAlgebra H]
    (σ : P → DualIntFormula Q) (W : Q → H) (φ : DualIntFormula P) :
    (φ.bind σ).eval W = φ.eval (fun p ↦ (σ p).eval W) := by
  induction φ <;> simp [bind, *]

/-- Evaluation commutes with variable renaming `map`. -/
@[simp, grind =]
theorem eval_map {P : Type u} {Q : Type v} {H : Type w} [CoheytingAlgebra H]
    (f : P → Q) (W : Q → H) (φ : DualIntFormula P) :
    (φ.map f).eval W = φ.eval (W ∘ f) := by
  induction φ <;> simp [map, *]

end DualIntFormula

/-- Semantic co-Heyting consequence `DualIntEntails Γ φ`: in every co-Heyting algebra `H : Type u`
and valuation `V : P → H`, every lower bound `c : H` of the affirmed premises `Γ` is also below
`φ.eval V` (capturing non-refutability preservation across co-Heyting models). -/
def DualIntEntails {P : Type u} (Γ : Set (DualIntFormula P)) (φ : DualIntFormula P) : Prop :=
  ∀ (H : Type u) [CoheytingAlgebra H] (V : P → H) (c : H),
    (∀ γ ∈ Γ, c ≤ γ.eval V) → c ≤ φ.eval V

/-- Definitional unfolding of `DualIntEntails`. -/
theorem dualIntEntails_def {P : Type u} (Γ : Set (DualIntFormula P)) (φ : DualIntFormula P) :
    DualIntEntails Γ φ = ∀ (H : Type u) [CoheytingAlgebra H] (V : P → H) (c : H),
      (∀ γ ∈ Γ, c ≤ γ.eval V) → c ≤ φ.eval V := rfl

/-- `DualIntEntails` is a Tarskian consequence relation. -/
theorem isConsequenceRel_dualIntEntails (P : Type u) :
    IsConsequenceRel (@DualIntEntails P) :=
  isConsequenceRel_iff_tarskian.mpr
    ⟨fun _ _ hx _ _ _ _ hΓ ↦ hΓ _ hx,
      fun _ _ _ h hXY H _ V c hY ↦ h H V c fun γ hγ ↦ hY γ (hXY hγ),
      fun _ _ _ hXY hYx H _ V c hX ↦ hYx H V c fun y hy ↦ hXY y hy H V c hX⟩

/-- `DualIntEntails` is substitution-invariant under all syntactic substitutions
`DualIntFormula.bind σ`. -/
theorem isSubstitutionInvariant_dualIntEntails (P : Type u) :
    IsSubstitutionInvariant
      {f : DualIntFormula P → DualIntFormula P | ∃ σ, f = DualIntFormula.bind σ}
      (@DualIntEntails P) := by
  rintro _ ⟨σ, rfl⟩ Γ φ h H _ V c hΓ
  rw [DualIntFormula.eval_bind]
  refine h H (fun p ↦ (σ p).eval V) c fun γ hγ ↦ ?_
  simpa [DualIntFormula.eval_bind] using hΓ (γ.bind σ) (Set.mem_image_of_mem _ hγ)

/-- `DualIntEntails` is bilaterally invariant under all variable permutations
`DualIntFormula.mapEquiv e`. -/
theorem isPermInvariant_dualIntEntails (P : Type u) :
    IsPermInvariant
      {E : DualIntFormula P ≃ DualIntFormula P | ∃ e : P ≃ P, E = DualIntFormula.mapEquiv e}
      (@DualIntEntails P) := by
  rintro _ ⟨e, rfl⟩ Γ φ
  refine ⟨fun h H _ V c hΓ ↦ ?_, fun h H _ V c hΓ ↦ ?_⟩
  · change c ≤ (φ.map e).eval V
    rw [DualIntFormula.eval_map]
    refine h H (V ∘ e) c fun γ hγ ↦ ?_
    simpa [DualIntFormula.mapEquiv, DualIntFormula.eval_map] using
      hΓ _ (Set.mem_image_of_mem _ hγ)
  · have hEq : φ = (φ.map e).map e.symm := by
      rw [← DualIntFormula.map_comp, e.symm_comp_self, DualIntFormula.map_id]
    rw [hEq, DualIntFormula.eval_map]
    refine h H (V ∘ e.symm) c fun ψ hψ ↦ ?_
    rcases hψ with ⟨γ, hγ, rfl⟩
    change c ≤ (γ.map e).eval (V ∘ e.symm)
    rw [DualIntFormula.eval_map]
    have hve : (V ∘ e.symm) ∘ e = V := by ext; simp
    rw [hve]; exact hΓ γ hγ

/-- Excluded middle `φ ∨ ~φ` holds tautologically from `∅` under `DualIntEntails`. -/
theorem dualIntEntails_excluded_middle {P : Type u} (φ : DualIntFormula P) :
    DualIntEntails ∅ (φ.or φ.hnot) := by
  intro H _ V c _
  rw [DualIntFormula.eval_or, DualIntFormula.eval_hnot, sup_hnot_self]
  exact le_top

/-- Paraconsistency of `DualIntEntails`: affirming both `p` and `~p` in `{var p, (var p).hnot}`
entails both `var p` and `(var p).hnot` yet does not explode to `bot`. -/
theorem not_dualIntEntails_paraconsistent_bot {P : Type u} (p : P) :
    DualIntEntails {DualIntFormula.var p, (DualIntFormula.var p).hnot} (DualIntFormula.var p) ∧
      DualIntEntails {DualIntFormula.var p, (DualIntFormula.var p).hnot}
        (DualIntFormula.var p).hnot ∧
      ¬DualIntEntails {DualIntFormula.var p, (DualIntFormula.var p).hnot} DualIntFormula.bot := by
  have hrel := isConsequenceRel_dualIntEntails P
  refine ⟨hrel.1 _ _ (Set.mem_insert _ _),
    hrel.1 _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), fun hexp ↦ ?_⟩
  let H : Type u := ULift.{u} (Fin 3)
  let e : H ≃ Fin 3 := Equiv.ulift
  let instH : CoheytingAlgebra H := e.coheytingAlgebra
  let V : P → H := fun _ ↦ ULift.up 1
  have hle : ∀ γ ∈ ({DualIntFormula.var p, (DualIntFormula.var p).hnot} : Set (DualIntFormula P)),
      @LE.le H instH.toLE (ULift.up (1 : Fin 3)) (@DualIntFormula.eval P H instH V γ) := by
    intro γ hγ
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · exact @le_rfl H instH.toPreorder _
    · rw [Set.mem_singleton_iff.mp hγ']
      have hev : @DualIntFormula.eval P H instH V (DualIntFormula.var p).hnot =
          ULift.up (￢(1 : Fin 3)) := rfl
      rw [hev]; change (1 : Fin 3) ≤ ￢(1 : Fin 3); decide
  exact (by decide : ¬((1 : Fin 3) ≤ 0)) (@hexp H instH V (ULift.up 1) hle)

/-- Non-explosion of `DualIntEntails` to an independent propositional variable `q ≠ p`. -/
theorem not_dualIntEntails_paraconsistent_var {P : Type u} {p q : P} (hpq : p ≠ q) :
    ¬DualIntEntails {DualIntFormula.var p, (DualIntFormula.var p).hnot}
      (DualIntFormula.var q) := by
  classical
  intro hexp
  let H : Type u := ULift.{u} (Fin 3)
  let e : H ≃ Fin 3 := Equiv.ulift
  let instH : CoheytingAlgebra H := e.coheytingAlgebra
  let V : P → H := fun r ↦ if r = p then ULift.up 1 else ULift.up 0
  have hVp : V p = ULift.up 1 := by simp [V]
  have hVq : V q = ULift.up 0 := by simp [V, hpq.symm]
  have hle : ∀ γ ∈ ({DualIntFormula.var p, (DualIntFormula.var p).hnot} : Set (DualIntFormula P)),
      @LE.le H instH.toLE (ULift.up (1 : Fin 3)) (@DualIntFormula.eval P H instH V γ) := by
    intro γ hγ
    rcases Set.mem_insert_iff.mp hγ with rfl | hγ'
    · change (1 : Fin 3) ≤ (V p).down; rw [hVp]
    · rw [Set.mem_singleton_iff.mp hγ']
      have hev : @DualIntFormula.eval P H instH V (DualIntFormula.var p).hnot =
          @HNot.hnot H instH.toHNot (V p) :=
        @DualIntFormula.eval_hnot P H instH V (DualIntFormula.var p)
      rw [hev, hVp]; change (1 : Fin 3) ≤ ￢(1 : Fin 3); decide
  have hq := @hexp H instH V (ULift.up 1) hle
  change (1 : Fin 3) ≤ (V q).down at hq
  rw [hVq] at hq
  exact (by decide : ¬((1 : Fin 3) ≤ 0)) hq

end ConsequenceRelations

/-! ### Reyes–Zolfaghari Co-Heyting Boundary Calculus and Boolean Characterization -/

section BoundaryAndBoolean

/-- Leibniz rule for the co-Heyting boundary operator:
`∂ (a ⊓ b) = (∂ a ⊓ b) ⊔ (a ⊓ ∂ b)`. -/
theorem coheyting_boundary_inf {H : Type u} [CoheytingAlgebra H] (a b : H) :
    ∂ (a ⊓ b) = (∂ a ⊓ b) ⊔ (a ⊓ ∂ b) := Coheyting.boundary_inf a b

/-- Mayer–Vietoris join-meet identity for the co-Heyting boundary operator:
`∂ a ⊔ ∂ b = ∂ (a ⊔ b) ⊔ ∂ (a ⊓ b)`. -/
theorem coheyting_boundary_sup_eq {H : Type u} [CoheytingAlgebra H] (a b : H) :
    ∂ a ⊔ ∂ b = ∂ (a ⊔ b) ⊔ ∂ (a ⊓ b) := (Coheyting.boundary_sup_sup_boundary_inf a b).symm

/-- Conditional idempotence of the co-Heyting boundary operator: if `x = ∂ a`, then `∂ x = x`. -/
theorem coheyting_boundary_idem_of_eq {H : Type u} [CoheytingAlgebra H] {a x : H} (hx : x = ∂ a) :
    ∂ x = x := by rw [hx, Coheyting.boundary_boundary]

/-- Idempotence of the co-Heyting boundary operator: `∂ (∂ a) = ∂ a`. -/
@[grind =]
theorem coheyting_boundary_idem {H : Type u} [CoheytingAlgebra H] (a : H) :
    ∂ (∂ a) = ∂ a := Coheyting.boundary_boundary a

/-- Boundary decomposition in any co-Heyting algebra: `a = ￢￢a ⊔ ∂ a`. -/
theorem coheyting_eq_hnot_hnot_sup_boundary {H : Type u} [CoheytingAlgebra H] (a : H) :
    a = ￢￢a ⊔ ∂ a := (Coheyting.hnot_hnot_sup_boundary a).symm

/-- Construct a `BooleanAlgebra` structure on a co-Heyting algebra `H` whose co-Heyting boundary
vanishes identically (`∀ a : H, ∂ a = ⊥`), sharing the existing distributive lattice, bounds,
co-Heyting subtraction `sdiff`, and negation `compl := (￢ ·)`. -/
@[instance_reducible]
def booleanAlgebraOfBoundaryEqBot {H : Type u} [CoheytingAlgebra H] (h : ∀ a : H, ∂ a = ⊥) :
    BooleanAlgebra H where
  __ := (inferInstance : DistribLattice H)
  __ := (inferInstance : BoundedOrder H)
  compl a := ￢a
  sdiff := (· \ ·)
  himp a b := b ⊔ ￢a
  inf_compl_le_bot a := (h a).le
  top_le_sup_compl a := (sup_hnot_self a).ge
  sdiff_eq a b := by
    apply le_antisymm sdiff_le_inf_hnot
    have heq : a \ b ⊔ a ⊓ b = a := by
      refine le_antisymm (sup_le sdiff_le inf_le_left) ?_
      have h1 : a = a ⊓ (b ⊔ a \ b) := (inf_eq_left.mpr le_sup_sdiff).symm
      have h2 : a ⊓ (b ⊔ a \ b) = a ⊓ b ⊔ a ⊓ (a \ b) := inf_sup_left a b (a \ b)
      have h3 : a ⊓ b ⊔ a ⊓ (a \ b) = a \ b ⊔ a ⊓ b := by rw [inf_sdiff_right, sup_comm]
      exact (h1.trans (h2.trans h3)).le
    calc
      a ⊓ ￢b = (a \ b ⊔ a ⊓ b) ⊓ ￢b := by rw [heq]
      _ = (a \ b) ⊓ ￢b ⊔ a ⊓ (b ⊓ ￢b) := by rw [inf_sup_right, inf_assoc]
      _ = (a \ b) ⊓ ￢b := by rw [Coheyting.inf_hnot_self, h b, inf_bot_eq, sup_bot_eq]
      _ ≤ a \ b := inf_le_left
  himp_eq _ _ := rfl

/-- In `booleanAlgebraOfBoundaryEqBot h`, Boolean complement coincides with co-Heyting negation. -/
@[simp]
theorem compl_booleanAlgebraOfBoundaryEqBot {H : Type u} [CoheytingAlgebra H]
    (h : ∀ a : H, ∂ a = ⊥) (a : H) :
    @Compl.compl H (booleanAlgebraOfBoundaryEqBot h).toCompl a = ￢a := rfl

/-- Noncontradiction `∀ a : H, a ⊓ ￢a = ⊥` in a co-Heyting algebra is equivalent to vanishing of
all co-Heyting boundaries `∀ a : H, ∂ a = ⊥`. -/
@[simp]
theorem isBooleanCoheyting_iff_forall_boundary_eq_bot {H : Type u} [CoheytingAlgebra H] :
    (∀ a : H, a ⊓ ￢a = ⊥) ↔ ∀ a : H, ∂ a = ⊥ := Iff.rfl

/-- A co-Heyting algebra `H` admits a `BooleanAlgebra` structure with the same underlying
`DistribLattice` if and only if `∂ a = ⊥` for every `a : H`. -/
theorem exists_booleanAlgebra_iff_forall_boundary_eq_bot (H : Type u) [inst : CoheytingAlgebra H] :
    (∃ B : BooleanAlgebra H, B.toDistribLattice = inst.toDistribLattice) ↔ ∀ a : H, ∂ a = ⊥ := by
  refine ⟨fun ⟨B, hlat⟩ a ↦ ?_, fun h ↦ ⟨booleanAlgebraOfBoundaryEqBot h, rfl⟩⟩
  rcases B with @⟨dlB, ⟨complB⟩, _, _, ⟨tB⟩, ⟨bB⟩, inf_compl_le_bot, top_le_sup_compl,
    le_top_B, bot_le_B, _, _⟩
  dsimp only at hlat inf_compl_le_bot top_le_sup_compl le_top_B bot_le_B
  subst hlat
  have htop : tB = ⊤ := le_antisymm le_top (le_top_B ⊤)
  have hbot : bB = ⊥ := le_antisymm (bot_le_B ⊥) bot_le
  have hsup_ac : a ⊔ complB a = ⊤ := le_antisymm le_top (htop ▸ top_le_sup_compl a)
  have hinf_ac : a ⊓ complB a ≤ ⊥ := hbot ▸ inf_compl_le_bot a
  have hhnot_le : ￢a ≤ complB a := (coheyting_hnot_le_iff a (complB a)).mpr hsup_ac
  exact le_bot_iff.mp ((inf_le_inf_left a hhnot_le).trans hinf_ac)

/-- Topological characterization of vanishing co-Heyting boundaries in `Closeds X`: all closed
subsets have empty boundary if and only if every closed subset of `X` is clopen. -/
theorem closeds_forall_boundary_eq_bot_iff_forall_isClopen (X : Type u) [TopologicalSpace X] :
    (∀ A : Closeds X, ∂ A = ⊥) ↔ ∀ s : Set X, IsClosed s → IsClopen s := by
  refine ⟨fun h s hs ↦ ?_, fun h A ↦ ?_⟩
  · rw [isClopen_iff_frontier_eq_empty]
    have hA := h ⟨s, hs⟩
    rwa [← Closeds.coe_eq_empty, coe_closeds_boundary_eq_frontier] at hA
  · rw [← Closeds.coe_eq_empty, coe_closeds_boundary_eq_frontier]
    exact (h A A.isClosed).frontier_eq

end BoundaryAndBoolean

/-! ### Dual Ideal Quotients of Co-Heyting Algebras -/

section IdealQuotient

private theorem sdiff_sup_sdiff_le {H : Type u} [CoheytingAlgebra H] (a b c d : H) :
    (a ⊔ b) \ (c ⊔ d) ≤ (a \ c) ⊔ (b \ d) := by
  rw [sup_sdiff]
  exact sup_le_sup (sdiff_le_sdiff_left le_sup_left) (sdiff_le_sdiff_left le_sup_right)

private theorem sdiff_inf_sdiff_le {H : Type u} [CoheytingAlgebra H] (a b c d : H) :
    (a ⊓ b) \ (c ⊓ d) ≤ (a \ c) ⊔ (b \ d) := by
  rw [sdiff_inf]
  exact sup_le_sup (sdiff_le_sdiff_right inf_le_left) (sdiff_le_sdiff_right inf_le_right)

private theorem sdiff_sdiff_sdiff_le {H : Type u} [CoheytingAlgebra H] (a b c d : H) :
    (a \ b) \ (c \ d) ≤ (a \ c) ⊔ (d \ b) := by
  rw [sdiff_le_iff, sdiff_le_iff]
  calc
    a ≤ c ⊔ (a \ c) := le_sup_sdiff
    _ ≤ (d ⊔ (c \ d)) ⊔ (a \ c) := sup_le_sup_right le_sup_sdiff _
    _ ≤ ((b ⊔ (d \ b)) ⊔ (c \ d)) ⊔ (a \ c) :=
      sup_le_sup_right (sup_le_sup_right le_sup_sdiff _) _
    _ = b ⊔ ((c \ d) ⊔ ((a \ c) ⊔ (d \ b))) := by ac_rfl

/-- Congruence `Setoid` on a co-Heyting algebra `H` induced by an order ideal `I : Order.Ideal H`:
two elements `x, y : H` are equivalent when their symmetric co-Heyting difference
`(x \ y) ⊔ (y \ x)` belongs to `I`. -/
def coheytingIdealSetoid {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H) : Setoid H where
  r x y := (x \ y) ⊔ (y \ x) ∈ I
  iseqv :=
    { refl _ := by simp [I.bot_mem]
      symm h := by rwa [sup_comm]
      trans {x y z} hxy hyz := by
        rw [Order.Ideal.sup_mem_iff] at hxy hyz ⊢
        exact ⟨I.lower (sdiff_triangle x y z) (I.sup_mem hxy.1 hyz.1),
          I.lower (sdiff_triangle z y x) (I.sup_mem hyz.2 hxy.2)⟩ }

/-- Relation of `coheytingIdealSetoid I` unfolds to `(x \ y) ⊔ (y \ x) ∈ I`. -/
@[simp]
theorem coheytingIdealSetoid_rel {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H) (x y : H) :
    coheytingIdealSetoid I x y ↔ (x \ y) ⊔ (y \ x) ∈ I := Iff.rfl

/-- Quotient of a co-Heyting algebra `H` by an order ideal `I : Order.Ideal H`. -/
abbrev CoheytingIdealQuotient {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H) : Type u :=
  Quotient (coheytingIdealSetoid I)

namespace CoheytingIdealQuotient

variable {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H)

/-- Compatibility of binary join `⊔` with `coheytingIdealSetoid I`. -/
theorem sup_congr {a₁ a₂ b₁ b₂ : H} (ha : coheytingIdealSetoid I a₁ a₂)
    (hb : coheytingIdealSetoid I b₁ b₂) :
    coheytingIdealSetoid I (a₁ ⊔ b₁) (a₂ ⊔ b₂) := by
  change (a₁ \ a₂) ⊔ (a₂ \ a₁) ∈ I at ha
  change (b₁ \ b₂) ⊔ (b₂ \ b₁) ∈ I at hb
  change ((a₁ ⊔ b₁) \ (a₂ ⊔ b₂)) ⊔ ((a₂ ⊔ b₂) \ (a₁ ⊔ b₁)) ∈ I
  rw [Order.Ideal.sup_mem_iff] at ha hb ⊢
  exact ⟨I.lower (sdiff_sup_sdiff_le a₁ b₁ a₂ b₂) (I.sup_mem ha.1 hb.1),
    I.lower (sdiff_sup_sdiff_le a₂ b₂ a₁ b₁) (I.sup_mem ha.2 hb.2)⟩

/-- Compatibility of binary meet `⊓` with `coheytingIdealSetoid I`. -/
theorem inf_congr {a₁ a₂ b₁ b₂ : H} (ha : coheytingIdealSetoid I a₁ a₂)
    (hb : coheytingIdealSetoid I b₁ b₂) :
    coheytingIdealSetoid I (a₁ ⊓ b₁) (a₂ ⊓ b₂) := by
  change (a₁ \ a₂) ⊔ (a₂ \ a₁) ∈ I at ha
  change (b₁ \ b₂) ⊔ (b₂ \ b₁) ∈ I at hb
  change ((a₁ ⊓ b₁) \ (a₂ ⊓ b₂)) ⊔ ((a₂ ⊓ b₂) \ (a₁ ⊓ b₁)) ∈ I
  rw [Order.Ideal.sup_mem_iff] at ha hb ⊢
  exact ⟨I.lower (sdiff_inf_sdiff_le a₁ b₁ a₂ b₂) (I.sup_mem ha.1 hb.1),
    I.lower (sdiff_inf_sdiff_le a₂ b₂ a₁ b₁) (I.sup_mem ha.2 hb.2)⟩

/-- Compatibility of co-Heyting subtraction `\` with `coheytingIdealSetoid I`. -/
theorem sdiff_congr {a₁ a₂ b₁ b₂ : H} (ha : coheytingIdealSetoid I a₁ a₂)
    (hb : coheytingIdealSetoid I b₁ b₂) :
    coheytingIdealSetoid I (a₁ \ b₁) (a₂ \ b₂) := by
  change (a₁ \ a₂) ⊔ (a₂ \ a₁) ∈ I at ha
  change (b₁ \ b₂) ⊔ (b₂ \ b₁) ∈ I at hb
  change ((a₁ \ b₁) \ (a₂ \ b₂)) ⊔ ((a₂ \ b₂) \ (a₁ \ b₁)) ∈ I
  rw [Order.Ideal.sup_mem_iff] at ha hb ⊢
  exact ⟨I.lower (sdiff_sdiff_sdiff_le a₁ b₁ a₂ b₂) (I.sup_mem ha.1 hb.2),
    I.lower (sdiff_sdiff_sdiff_le a₂ b₂ a₁ b₁) (I.sup_mem ha.2 hb.1)⟩

/-- Constructive `CoheytingAlgebra` structure on `CoheytingIdealQuotient I`. -/
instance instCoheytingAlgebra : CoheytingAlgebra (CoheytingIdealQuotient I) where
  sup := Quotient.map₂ (sa := coheytingIdealSetoid I) (sb := coheytingIdealSetoid I)
    (sc := coheytingIdealSetoid I) (· ⊔ ·) fun _ _ ha _ _ hb ↦ sup_congr I ha hb
  inf := Quotient.map₂ (sa := coheytingIdealSetoid I) (sb := coheytingIdealSetoid I)
    (sc := coheytingIdealSetoid I) (· ⊓ ·) fun _ _ ha _ _ hb ↦ inf_congr I ha hb
  sdiff := Quotient.map₂ (sa := coheytingIdealSetoid I) (sb := coheytingIdealSetoid I)
    (sc := coheytingIdealSetoid I) (· \ ·) fun _ _ ha _ _ hb ↦ sdiff_congr I ha hb
  hnot q := Quotient.map₂ (sa := coheytingIdealSetoid I) (sb := coheytingIdealSetoid I)
    (sc := coheytingIdealSetoid I) (· \ ·)
    (fun _ _ ha _ _ hb ↦ sdiff_congr I ha hb)
    (Quotient.mk (coheytingIdealSetoid I) ⊤) q
  top := Quotient.mk (coheytingIdealSetoid I) ⊤
  bot := Quotient.mk (coheytingIdealSetoid I) ⊥
  le := Quotient.lift₂ (s₁ := coheytingIdealSetoid I) (s₂ := coheytingIdealSetoid I)
    (fun a b ↦ a \ b ∈ I) fun a₁ b₁ a₂ b₂ ha hb ↦ propext <| by
      change (a₁ \ a₂) ⊔ (a₂ \ a₁) ∈ I at ha
      change (b₁ \ b₂) ⊔ (b₂ \ b₁) ∈ I at hb
      rw [Order.Ideal.sup_mem_iff] at ha hb
      exact ⟨fun h ↦ I.lower (sdiff_triangle a₂ a₁ b₂)
          (I.sup_mem ha.2 (I.lower (sdiff_triangle a₁ b₁ b₂) (I.sup_mem h hb.1))),
        fun h ↦ I.lower (sdiff_triangle a₁ a₂ b₁)
          (I.sup_mem ha.1 (I.lower (sdiff_triangle a₂ b₂ b₁) (I.sup_mem h hb.2)))⟩
  le_refl := Quotient.ind fun a ↦ by change a \ a ∈ I; simp [I.bot_mem]
  le_trans q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    induction q₃ using Quotient.ind with | _ c =>
    exact fun hab hbc ↦ I.lower (sdiff_triangle a b c) (I.sup_mem hab hbc)
  le_antisymm q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    exact fun hab hba ↦ Quotient.sound (I.sup_mem hab hba)
  le_sup_left q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    change a \ (a ⊔ b) ∈ I; rw [sdiff_eq_bot_iff.mpr le_sup_left]; exact I.bot_mem
  le_sup_right q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    change b \ (a ⊔ b) ∈ I; rw [sdiff_eq_bot_iff.mpr le_sup_right]; exact I.bot_mem
  sup_le q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    induction q₃ using Quotient.ind with | _ c =>
    intro hac hbc; change (a ⊔ b) \ c ∈ I; rw [sup_sdiff]; exact I.sup_mem hac hbc
  inf_le_left q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    change (a ⊓ b) \ a ∈ I; rw [sdiff_eq_bot_iff.mpr inf_le_left]; exact I.bot_mem
  inf_le_right q₁ q₂ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    change (a ⊓ b) \ b ∈ I; rw [sdiff_eq_bot_iff.mpr inf_le_right]; exact I.bot_mem
  le_inf q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ c =>
    induction q₂ using Quotient.ind with | _ a =>
    induction q₃ using Quotient.ind with | _ b =>
    intro hca hcb; change c \ (a ⊓ b) ∈ I; rw [sdiff_inf]; exact I.sup_mem hca hcb
  le_top := Quotient.ind fun a ↦ by change a \ ⊤ ∈ I; simp [I.bot_mem]
  bot_le := Quotient.ind fun a ↦ by change ⊥ \ a ∈ I; simp [I.bot_mem]
  sdiff_le_iff q₁ q₂ q₃ := by
    induction q₁ using Quotient.ind with | _ a =>
    induction q₂ using Quotient.ind with | _ b =>
    induction q₃ using Quotient.ind with | _ c =>
    change (a \ b) \ c ∈ I ↔ a \ (b ⊔ c) ∈ I
    rw [_root_.sdiff_sdiff]
  top_sdiff _ := rfl

end CoheytingIdealQuotient

/-- Canonical quotient co-Heyting homomorphism `H → CoheytingIdealQuotient I`. -/
def coheytingIdealMk {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H) :
    CoheytingHom H (CoheytingIdealQuotient I) where
  toFun := Quotient.mk (coheytingIdealSetoid I)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sdiff' _ _ := rfl

/-- `coheytingIdealMk I` is surjective onto `CoheytingIdealQuotient I`. -/
theorem coheytingIdealMk_surjective {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H) :
    Function.Surjective (coheytingIdealMk I) :=
  Quotient.mk_surjective

/-- Order characterization on `CoheytingIdealQuotient I`: `coheytingIdealMk I x ≤
coheytingIdealMk I y` holds if and only if `x \ y ∈ I`. -/
@[simp, grind =]
theorem coheytingIdealMk_le_iff {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H) (x y : H) :
    coheytingIdealMk I x ≤ coheytingIdealMk I y ↔ x \ y ∈ I := Iff.rfl

/-- Collapsing property of the ideal quotient: `coheytingIdealMk I x = ⊥` holds if and only if
`x ∈ I`. -/
@[simp, grind =]
theorem coheytingIdealMk_eq_bot_iff {H : Type u} [CoheytingAlgebra H] (I : Order.Ideal H)
    (x : H) : coheytingIdealMk I x = ⊥ ↔ x ∈ I := by
  rw [← le_bot_iff, ← map_bot (coheytingIdealMk I), coheytingIdealMk_le_iff, sdiff_bot]

end IdealQuotient

end Papers.arxiv_2411_07363
