module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Papers.arxiv_2411_15979.PreKleeneAlgebra

/-!
# Commutable Sets, Trace Monoids, Biproducts, and Trace Prefix Decomposition

Foundational theory of commutable sets (`CommSet`), the category `CommSetCat`, trace monoids
(`TraceMonoid`), biproducts of commutable sets (`CommSet.oplus`, `CommSet.double`), the trace
product isomorphism `𝒮(X ⊕ Y) ≃* 𝒮X × 𝒮Y`, and common-prefix mismatch decomposition on trace
monoids, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15979.IsCommutingRel`, `Papers.arxiv_2411_15979.CommSet`,
  `Papers.arxiv_2411_15979.CommHom`, `Papers.arxiv_2411_15979.CommSubset`,
  `Papers.arxiv_2411_15979.CommSetCat`: commutable sets, discrete and commutative constructions,
  commutable subsets, category `CommSetCat`, and adjunctions `discreteCommAdj` and
  `commutativeCommAdj`.
* `Papers.arxiv_2411_15979.TraceMonoid`: trace monoid `𝒮X` presented by adjacent commuting
  swaps, universal `lift`, `wordLength`, bounded-length finiteness over finite alphabets, discrete
  isomorphism `traceMonoidDiscreteEquiv`, subset retraction `traceMonoid_map_incl_injective`, and
  adjunction `traceMonoidAdj`.
* `Papers.arxiv_2411_15979.CommSet.oplus`, `Papers.arxiv_2411_15979.CommSet.double`,
  `Papers.arxiv_2411_15979.traceMonoidOplusEquiv`, `Papers.arxiv_2411_15979.diagS`: biproduct
  `X ⊕ Y`, isomorphism `𝒮(X ⊕ Y) ≃* 𝒮X × 𝒮Y`, and diagonal trace embedding.
* `Papers.arxiv_2411_15979.IsTracePrefix`,
  `Papers.arxiv_2411_15979.exists_common_prefix_mismatch`: prefix relation on `TraceMonoid X`
  and mismatch decomposition for incomparable traces.

## Source correspondence

* `arXiv:2411.15979v1`, Section 2.1 (`\label{def:comm}`, `main.tex` lines 361–500):
  `IsCommutingRel`, `CommSet`, `CommHom`,
  `CommSubset`, `CommSetCat`, `discreteCommAdj`, `commutativeCommAdj`, `TraceMonoid`,
  `traceMonoidAdj`, `TraceMonoid.of_injective`, `projSubset`, `traceMonoid_map_incl_injective`.
* `arXiv:2411.15979v1`, Section 3 (`main.tex` lines 679–720): `CommSet.oplus`, `CommSet.double`,
  `inlS`, `inrS`, `projLeftS`, `projRightS`, `traceMonoidOplusEquiv`, `diagS`.
* `arXiv:2411.15979v1`, Section 5.2 (`\label{def:prefix-free}`,
  `main.tex` lines 1471–1486): `IsTracePrefix`, `exists_common_prefix_mismatch`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15979

open CategoryTheory

universe u v w

/-! ### Commuting Relations, Commutable Sets, and the Category `CommSetCat` -/

/-- A binary relation on `α` is a commuting relation if it is reflexive and symmetric. -/
def IsCommutingRel {α : Type u} (r : α → α → Prop) : Prop :=
  (∀ x : α, r x x) ∧ (∀ ⦃x y : α⦄, r x y → r y x)

/-- Definitional unfolding of `IsCommutingRel`. -/
theorem isCommutingRel_def {α : Type u} (r : α → α → Prop) :
    IsCommutingRel r = ((∀ x : α, r x x) ∧ (∀ ⦃x y : α⦄, r x y → r y x)) := by rfl

@[grind =]
theorem isCommutingRel_iff {α : Type u} {r : α → α → Prop} :
    IsCommutingRel r ↔ (∀ x : α, r x x) ∧ (∀ ⦃x y : α⦄, r x y → r y x) := Iff.rfl

/-- A commutable set is a carrier type endowed with an independence graph (`SimpleGraph`),
inducing a reflexive symmetric commuting relation (`x = y ∨ indepGraph.Adj x y`). -/
structure CommSet : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Irreflexive symmetric independence graph of distinct commuting elements. -/
  indepGraph : SimpleGraph carrier

/-- Coercion from a `CommSet` to its underlying carrier type. -/
instance instCoeSortCommSet : CoeSort CommSet.{u} (Type u) := ⟨CommSet.carrier⟩

namespace CommSet

/-- Reflexive symmetric commuting relation induced by `X.indepGraph`. -/
@[expose] def comm (X : CommSet.{u}) (x y : X.carrier) : Prop :=
  x = y ∨ X.indepGraph.Adj x y

/-- Reflexivity of `CommSet.comm`. -/
theorem comm_refl (X : CommSet.{u}) (x : X.carrier) : X.comm x x :=
  Or.inl rfl

/-- Symmetry of `CommSet.comm`. -/
theorem comm_symm (X : CommSet.{u}) {x y : X.carrier} (h : X.comm x y) : X.comm y x :=
  h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr (X.indepGraph.symm.symm _ _ hadj))

/-- The commuting relation of any `CommSet` satisfies `IsCommutingRel`. -/
theorem isCommutingRel_comm (X : CommSet.{u}) : IsCommutingRel X.comm :=
  ⟨X.comm_refl, fun _ _ h ↦ X.comm_symm h⟩

/-- A commutable set is commutative if all pairs of elements commute. -/
def IsCommutative (X : CommSet.{u}) : Prop := ∀ x y : X, X.comm x y

theorem isCommutative_def (X : CommSet.{u}) : X.IsCommutative = ∀ x y : X, X.comm x y := by rfl

@[grind =]
theorem isCommutative_iff {X : CommSet.{u}} : X.IsCommutative ↔ ∀ x y : X, X.comm x y := Iff.rfl

/-- A commutable set is discrete if its commuting relation coincides with equality. -/
def IsDiscrete (X : CommSet.{u}) : Prop := ∀ x y : X, X.comm x y ↔ x = y

theorem isDiscrete_def (X : CommSet.{u}) : X.IsDiscrete = ∀ x y : X, X.comm x y ↔ x = y := by rfl

@[grind =]
theorem isDiscrete_iff {X : CommSet.{u}} :
    X.IsDiscrete ↔ ∀ x y : X, X.comm x y ↔ x = y := Iff.rfl

/-- Discrete commutable set on a type `α` with equality as commuting relation. -/
@[expose] def discrete (α : Type u) : CommSet.{u} where
  carrier := α
  indepGraph :=
    { Adj := fun _ _ ↦ False
      symm := ⟨fun _ _ h ↦ h⟩
      loopless := ⟨fun _ h ↦ h⟩ }

@[simp]
theorem discrete_comm_iff {α : Type u} {x y : discrete α} :
    (discrete α).comm x y ↔ x = y :=
  ⟨fun h ↦ h.elim id False.elim, Or.inl⟩

/-- `CommSet.discrete α` is discrete. -/
theorem isDiscrete_discrete (α : Type u) : (discrete α).IsDiscrete :=
  fun _ _ ↦ discrete_comm_iff

/-- Commutative commutable set on a type `α` with the total commuting relation. -/
@[expose] def commutative (α : Type u) : CommSet.{u} where
  carrier := α
  indepGraph :=
    { Adj := fun x y ↦ x ≠ y
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h rfl⟩ }

@[simp]
theorem commutative_comm {α : Type u} (x y : commutative α) :
    (commutative α).comm x y :=
  Classical.em (x = y)

/-- `CommSet.commutative α` is commutative. -/
theorem isCommutative_commutative (α : Type u) : (commutative α).IsCommutative :=
  fun x y ↦ commutative_comm x y

end CommSet

/-- Underlying commutable set of a monoid `M`, where `x` and `y` commute iff `x * y = y * x`. -/
@[expose] def monoidToCommSet (M : Type u) [Monoid M] : CommSet.{u} where
  carrier := M
  indepGraph :=
    { Adj := fun x y ↦ x ≠ y ∧ x * y = y * x
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }

@[simp]
theorem monoidToCommSet_comm_iff {M : Type u} [Monoid M] {x y : M} :
    (monoidToCommSet M).comm x y ↔ x * y = y * x := by
  constructor
  · rintro (rfl | h)
    · rfl
    · exact h.2
  · intro h
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr ⟨hxy, h⟩

/-- Morphism of commutable sets: a function preserving the commuting relation. -/
@[ext]
structure CommHom (X : CommSet.{u}) (Y : CommSet.{v}) where
  /-- Underlying function on carriers. -/
  toFun : X.carrier → Y.carrier
  /-- Preservation of the commuting relation. -/
  map_comm' : ∀ {x₁ x₂ : X.carrier}, X.comm x₁ x₂ → Y.comm (toFun x₁) (toFun x₂)

namespace CommHom

/-- `FunLike` instance on `CommHom`. -/
instance instFunLike {X : CommSet.{u}} {Y : CommSet.{v}} :
    FunLike (CommHom X Y) X.carrier Y.carrier where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem toFun_eq_coe {X : CommSet.{u}} {Y : CommSet.{v}} (f : CommHom X Y) :
    f.toFun = (f : X.carrier → Y.carrier) := rfl

@[simp]
theorem coe_mk {X : CommSet.{u}} {Y : CommSet.{v}} (f : X.carrier → Y.carrier)
    (hf : ∀ {x₁ x₂ : X.carrier}, X.comm x₁ x₂ → Y.comm (f x₁) (f x₂)) :
    ((⟨f, hf⟩ : CommHom X Y) : X.carrier → Y.carrier) = f := rfl

/-- Preservation of `comm` under a `CommHom`. -/
theorem map_comm {X : CommSet.{u}} {Y : CommSet.{v}} (f : CommHom X Y) {x₁ x₂ : X.carrier}
    (h : X.comm x₁ x₂) : Y.comm (f x₁) (f x₂) := f.map_comm' h

/-- Identity morphism on a commutable set. -/
protected def id (X : CommSet.{u}) : CommHom X X := ⟨fun x ↦ x, fun h ↦ h⟩

@[simp]
theorem id_apply {X : CommSet.{u}} (x : X.carrier) : CommHom.id X x = x := by rfl

/-- Composition of morphisms of commutable sets. -/
def comp {X : CommSet.{u}} {Y : CommSet.{v}} {Z : CommSet.{w}}
    (g : CommHom Y Z) (f : CommHom X Y) : CommHom X Z :=
  ⟨fun x ↦ g (f x), fun h ↦ g.map_comm (f.map_comm h)⟩

@[simp]
theorem comp_apply {X : CommSet.{u}} {Y : CommSet.{v}} {Z : CommSet.{w}}
    (g : CommHom Y Z) (f : CommHom X Y) (x : X.carrier) : g.comp f x = g (f x) := by rfl

@[simp]
theorem id_comp {X : CommSet.{u}} {Y : CommSet.{v}} (f : CommHom X Y) :
    (CommHom.id Y).comp f = f := by ext; rfl

@[simp]
theorem comp_id {X : CommSet.{u}} {Y : CommSet.{v}} (f : CommHom X Y) :
    f.comp (CommHom.id X) = f := by ext; rfl

/-- Associativity of composition of `CommHom`s. -/
theorem comp_assoc {W : CommSet} {X : CommSet} {Y : CommSet} {Z : CommSet}
    (h : CommHom Y Z) (g : CommHom X Y) (f : CommHom W X) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

/-- Every monoid homomorphism induces a `CommHom` between `monoidToCommSet`s. -/
def ofMonoidHom {M : Type u} {N : Type v} [Monoid M] [Monoid N] (f : M →* N) :
    CommHom (monoidToCommSet M) (monoidToCommSet N) where
  toFun (x : M) := f x
  map_comm' {x₁ x₂ : M} h := by
    have hm : x₁ * x₂ = x₂ * x₁ := monoidToCommSet_comm_iff.mp h
    exact monoidToCommSet_comm_iff.mpr
      ((f.map_mul x₁ x₂).symm.trans ((congrArg f hm).trans (f.map_mul x₂ x₁)))

@[simp]
theorem ofMonoidHom_apply {M : Type u} {N : Type v} [Monoid M] [Monoid N]
    (f : M →* N) (m : M) : ofMonoidHom f m = f m := by rfl

end CommHom

/-- Induced commutable set structure on a subset `S : Set X` of a commutable set `X`. -/
@[expose] def CommSubset (X : CommSet.{u}) (S : Set X) : CommSet.{u} where
  carrier := ↥S
  indepGraph :=
    { Adj := fun a b ↦ X.indepGraph.Adj a.1 b.1
      symm := ⟨fun _ _ h ↦ X.indepGraph.symm.symm _ _ h⟩
      loopless := ⟨fun a h ↦ X.indepGraph.loopless.irrefl a.1 h⟩ }

@[simp]
theorem CommSubset.comm_iff {X : CommSet.{u}} {S : Set X} {a b : CommSubset X S} :
    (CommSubset X S).comm a b ↔ X.comm a.1 b.1 :=
  ⟨fun h ↦ h.imp (congrArg Subtype.val) id, fun h ↦ h.imp Subtype.ext id⟩

/-- Canonical inclusion `CommHom` from `CommSubset X S` into `X`. -/
def CommSubset.incl (X : CommSet.{u}) (S : Set X) : CommHom (CommSubset X S) X :=
  ⟨Subtype.val, fun h ↦ CommSubset.comm_iff.mp h⟩

@[simp]
theorem CommSubset.incl_apply {X : CommSet.{u}} {S : Set X} (a : ↥S) :
    CommSubset.incl X S a = a.1 := by rfl

/-- Bundled category `Comm` of commutable sets in universe `u`. -/
structure CommSetCat : Type (u + 1) where
  /-- Construct a bundled `CommSetCat` object from a `CommSet`. -/
  of ::
  /-- Underlying `CommSet`. -/
  toCommSet : CommSet.{u}

/-- Coercion from `CommSetCat` to its underlying carrier type. -/
instance instCoeSortCommSetCat : CoeSort CommSetCat.{u} (Type u) :=
  ⟨fun X ↦ X.toCommSet.carrier⟩

/-- Category structure on `CommSetCat` with `CommHom` morphisms. -/
instance instCategoryCommSetCat : Category CommSetCat.{u} where
  Hom X Y := CommHom X.toCommSet Y.toCommSet
  id X := CommHom.id X.toCommSet
  comp f g := g.comp f

@[simp]
theorem CommSetCat.id_apply (X : CommSetCat.{u}) (x : X) : (𝟙 X : X ⟶ X).toFun x = x := by rfl

@[simp]
theorem CommSetCat.comp_apply {X Y Z : CommSetCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := by rfl

/-- Forgetful functor from `CommSetCat` to `Type u`. -/
def forgetComm : CommSetCat.{u} ⥤ Type u where
  obj X := X.toCommSet.carrier
  map f := TypeCat.ofHom f.toFun

/-- Left adjoint functor endowing a set with the discrete commuting relation. -/
def discreteCommFunctor : Type u ⥤ CommSetCat.{u} where
  obj α := CommSetCat.of (CommSet.discrete α)
  map f := ⟨f, fun h ↦ CommSet.discrete_comm_iff.mpr (congrArg f (CommSet.discrete_comm_iff.mp h))⟩

/-- Right adjoint functor endowing a set with the total commuting relation. -/
def commutativeCommFunctor : Type u ⥤ CommSetCat.{u} where
  obj α := CommSetCat.of (CommSet.commutative α)
  map f := ⟨f, fun _ ↦ CommSet.commutative_comm _ _⟩

/-- Adjunction `discreteCommFunctor ⊣ forgetComm` between sets and commutable sets. -/
def discreteCommAdj : discreteCommFunctor.{u} ⊣ forgetComm.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y ↦
        { toFun := fun f ↦ TypeCat.ofHom f.toFun
          invFun := fun g ↦
            ⟨g, fun h ↦ CommSet.discrete_comm_iff.mp h ▸ Y.toCommSet.comm_refl _⟩
          left_inv := fun _ ↦ CommHom.ext rfl
          right_inv := fun _ ↦ by ext; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ CommHom.ext rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext; rfl }

/-- Adjunction `forgetComm ⊣ commutativeCommFunctor` between commutable sets and sets. -/
def commutativeCommAdj : forgetComm.{u} ⊣ commutativeCommFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ ⟨f, fun _ ↦ CommSet.commutative_comm _ _⟩
          invFun := fun g ↦ TypeCat.ofHom g.toFun
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ CommHom.ext rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by ext; rfl
      homEquiv_naturality_right := fun _ _ ↦ CommHom.ext rfl }

/-! ### Trace Monoid `𝒮X` -/

/-- Defining swap relation on `FreeMonoid X` equating `x * y` and `y * x` whenever `X.comm x y`. -/
inductive TraceStepRel (X : CommSet.{u}) : FreeMonoid X → FreeMonoid X → Prop
  /-- Adjacent swap of commuting generators. -/
  | swap {x y : X} : X.comm x y →
      TraceStepRel X (FreeMonoid.of x * FreeMonoid.of y) (FreeMonoid.of y * FreeMonoid.of x)

/-- The trace monoid `𝒮X` of strings over `X` modulo swaps of commuting generators. -/
@[expose] def TraceMonoid (X : CommSet.{u}) : Type u := PresentedMonoid (TraceStepRel X)

namespace TraceMonoid

/-- Multiplicative monoid structure on `TraceMonoid X`. -/
instance instMonoid (X : CommSet.{u}) : Monoid (TraceMonoid X) :=
  inferInstanceAs (Monoid (PresentedMonoid (TraceStepRel X)))

/-- Quotient monoid homomorphism from `FreeMonoid X` onto `TraceMonoid X`. -/
def mk (X : CommSet.{u}) : FreeMonoid X →* TraceMonoid X := PresentedMonoid.mk (TraceStepRel X)

/-- `TraceMonoid.mk X` is surjective. -/
theorem mk_surjective {X : CommSet.{u}} : Function.Surjective (mk X) :=
  PresentedMonoid.surjective_mk

/-- Quotient induction principle for `TraceMonoid X`. -/
@[elab_as_elim]
theorem induction_on {X : CommSet.{u}} {P : TraceMonoid X → Prop} (s : TraceMonoid X)
    (h : ∀ w : FreeMonoid X, P (mk X w)) : P s := PresentedMonoid.inductionOn s h

/-- Canonical generator map `X → TraceMonoid X`. -/
def of {X : CommSet.{u}} (x : X) : TraceMonoid X := PresentedMonoid.of (TraceStepRel X) x

@[simp]
theorem mk_of {X : CommSet.{u}} (x : X) : mk X (FreeMonoid.of x) = of x := by rfl

/-- Commuting elements of `X` map to commuting generators of `TraceMonoid X`. -/
theorem of_comm {X : CommSet.{u}} {x y : X} (h : X.comm x y) : of x * of y = of y * of x :=
  PresentedMonoid.mk_eq_mk_of_rel (TraceStepRel.swap h)

/-- Canonical `CommHom` from `X` into `monoidToCommSet (TraceMonoid X)`. -/
def ofHom {X : CommSet.{u}} : CommHom X (monoidToCommSet (TraceMonoid X)) :=
  ⟨of, fun hxy ↦ monoidToCommSet_comm_iff.mpr (of_comm hxy)⟩

@[simp]
theorem ofHom_apply {X : CommSet.{u}} (x : X) : ofHom x = of x := by rfl

/-- Universal property of `TraceMonoid X`: lift a `CommHom` into a monoid `M` to a monoid
homomorphism `TraceMonoid X →* M`. -/
def lift {X : CommSet.{u}} {M : Type v} [Monoid M] (f : CommHom X (monoidToCommSet M)) :
    TraceMonoid X →* M :=
  PresentedMonoid.lift (M := M) f.toFun fun _ _ hrel ↦ by
    cases hrel with | swap hxy =>
      simp only [map_mul]
      exact monoidToCommSet_comm_iff.mp (f.map_comm hxy)

@[simp]
theorem lift_of {X : CommSet.{u}} {M : Type v} [Monoid M]
    (f : CommHom X (monoidToCommSet M)) (x : X) : lift f (of x) = f x := by rfl

@[simp]
theorem lift_mk {X : CommSet.{u}} {M : Type v} [Monoid M]
    (f : CommHom X (monoidToCommSet M)) (w : FreeMonoid X) :
    lift f (mk X w) = FreeMonoid.lift (M := M) f.toFun w := by rfl

/-- Two monoid homomorphisms out of `TraceMonoid X` are equal iff they agree on generators. -/
@[ext]
theorem hom_ext {X : CommSet.{u}} {M : Type v} [Monoid M]
    {φ ψ : TraceMonoid X →* M} (h : ∀ x : X, φ (of x) = ψ (of x)) : φ = ψ :=
  PresentedMonoid.ext (TraceStepRel X) h

/-- Functorial action of `CommHom` on trace monoids. -/
def map {X : CommSet.{u}} {Y : CommSet.{v}} (f : CommHom X Y) :
    TraceMonoid X →* TraceMonoid Y := lift (ofHom.comp f)

@[simp]
theorem map_of {X : CommSet.{u}} {Y : CommSet.{v}} (f : CommHom X Y) (x : X) :
    map f (of x) = of (f x) := by rfl

@[simp]
theorem map_id (X : CommSet.{u}) : map (CommHom.id X) = MonoidHom.id (TraceMonoid X) := by
  ext; rfl

/-- Composition law for `TraceMonoid.map`. -/
theorem map_comp {X : CommSet.{u}} {Y : CommSet.{v}} {Z : CommSet.{w}}
    (g : CommHom Y Z) (f : CommHom X Y) : map (g.comp f) = (map g).comp (map f) := by
  ext x; simp

/-- Multiplicative length homomorphism `TraceMonoid X →* Multiplicative ℕ`. -/
def lengthHom {X : CommSet.{u}} : TraceMonoid X →* Multiplicative ℕ :=
  lift ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℕ),
    fun _ ↦ monoidToCommSet_comm_iff.mpr (mul_comm _ _)⟩

/-- Word length of a trace in `TraceMonoid X` (invariant under commuting swaps). -/
def wordLength {X : CommSet.{u}} (s : TraceMonoid X) : ℕ := (lengthHom s).toAdd

@[simp]
theorem wordLength_one {X : CommSet.{u}} : wordLength (1 : TraceMonoid X) = 0 := by
  change (lengthHom (1 : TraceMonoid X)).toAdd = 0; rw [map_one]; rfl

@[simp]
theorem wordLength_of {X : CommSet.{u}} (x : X) : wordLength (of x) = 1 := by rfl

@[simp]
theorem wordLength_mul {X : CommSet.{u}} (s t : TraceMonoid X) :
    wordLength (s * t) = wordLength s + wordLength t := by
  change (lengthHom (s * t)).toAdd = (lengthHom s).toAdd + (lengthHom t).toAdd
  rw [map_mul, toAdd_mul]

@[simp]
theorem wordLength_pow {X : CommSet.{u}} (s : TraceMonoid X) (n : ℕ) :
    wordLength (s ^ n) = n * wordLength s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', wordLength_mul, ih, Nat.succ_mul, Nat.add_comm]

@[simp]
theorem wordLength_map {X : CommSet.{u}} {Y : CommSet.{v}}
    (f : CommHom X Y) (s : TraceMonoid X) : wordLength (map f s) = wordLength s :=
  congrArg Multiplicative.toAdd (DFunLike.congr_fun (by ext; rfl : lengthHom.comp (map f) = _) s)

/-- `wordLength` of the quotient class of `w : FreeMonoid X` equals `(FreeMonoid.toList w).length`.
-/
theorem wordLength_mk {X : CommSet.{u}} (w : FreeMonoid X) :
    wordLength (mk X w) = (FreeMonoid.toList w).length := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact wordLength_one
  | of_mul x w ih =>
      rw [map_mul, mk_of, wordLength_mul, wordLength_of, ih, FreeMonoid.toList_mul,
        FreeMonoid.toList_of, List.singleton_append, List.length_cons]
      omega

/-- A trace has word length `0` if and only if it is the empty trace `1`. -/
@[simp]
theorem wordLength_eq_zero_iff {X : CommSet.{u}} {s : TraceMonoid X} :
    wordLength s = 0 ↔ s = 1 := by
  induction s using induction_on with | h w =>
  refine ⟨fun hw ↦ ?_, fun hs ↦ hs ▸ wordLength_one⟩
  rw [wordLength_mk, List.length_eq_zero_iff] at hw
  have hw1 : w = 1 := by rw [← FreeMonoid.ofList_toList w, hw, FreeMonoid.ofList_nil]
  rw [hw1, map_one]

/-- Every non-unit trace `s ≠ 1` generates an infinite set of powers `{s ^ n | n : ℕ}`. -/
theorem infinite_range_pow_of_ne_one {X : CommSet.{u}} {s : TraceMonoid X} (hs : s ≠ 1) :
    (Set.range fun n : ℕ ↦ s ^ n).Infinite := by
  have hpos : 0 < wordLength s :=
    Nat.pos_of_ne_zero (fun h0 ↦ hs (wordLength_eq_zero_iff.mp h0))
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  have hlen : m * wordLength s = n * wordLength s := by
    simpa [wordLength_pow] using congrArg wordLength hmn
  exact Nat.eq_of_mul_eq_mul_right hpos hlen

/-- Over a finite commutable set `X`, the set of traces of exact length `k` is finite. -/
theorem finite_setOf_wordLength_eq {X : CommSet.{u}} [hfin : Finite X] (k : ℕ) :
    {s : TraceMonoid X | wordLength s = k}.Finite := by
  cases nonempty_fintype X.carrier
  let g : (Fin k → X.carrier) → TraceMonoid X := fun v ↦ mk X (FreeMonoid.ofList (List.ofFn v))
  refine (Set.finite_range g).subset fun s hs ↦ ?_
  obtain ⟨w, rfl⟩ := mk_surjective s
  have hlen : (FreeMonoid.toList w).length = k := (wordLength_mk w).symm.trans hs
  let v : Fin k → X.carrier := fun i ↦ (FreeMonoid.toList w)[i.1]'(by omega)
  refine ⟨v, ?_⟩
  have hfn : List.ofFn v = FreeMonoid.toList w := by
    refine List.ext_getElem (by simp [hlen]) fun idx hidx₁ hidx₂ ↦ ?_
    simp [v]
  dsimp only [g]; rw [hfn, FreeMonoid.ofList_toList]

/-- Over a finite commutable set `X`, the set of traces of length `< k` is finite. -/
theorem finite_setOf_wordLength_lt {X : CommSet.{u}} [Finite X] (k : ℕ) :
    {s : TraceMonoid X | wordLength s < k}.Finite :=
  ((Set.finite_lt_nat k).biUnion fun i _ ↦ finite_setOf_wordLength_eq i).subset
    fun _ hs ↦ Set.mem_biUnion hs rfl

/-- Every non-empty trace decomposes as `of x * t` for some generator `x : X`. -/
theorem exists_of_mul_of_ne_one {X : CommSet.{u}} {s : TraceMonoid X} (hs : s ≠ 1) :
    ∃ (x : X) (t : TraceMonoid X), s = of x * t := by
  obtain ⟨w, rfl⟩ := mk_surjective s
  induction w using FreeMonoid.inductionOn' with
  | one => exact (hs (map_one (mk X))).elim
  | of_mul x w _ => exact ⟨x, mk X w, by rw [map_mul, mk_of]⟩

/-- The canonical embedding `TraceMonoid.of : X → TraceMonoid X` is injective. -/
theorem of_injective {X : CommSet.{u}} : Function.Injective (of (X := X)) := by
  intro x y hxy
  classical
  let testX : CommHom X (monoidToCommSet Bool) :=
    ⟨fun z ↦ decide (z = x), fun _ ↦ monoidToCommSet_comm_iff.mpr (Bool.and_comm _ _)⟩
  have h : lift testX (of x) = lift testX (of y) := congrArg (lift testX) hxy
  change decide (x = x) = decide (y = x) at h
  rw [decide_eq_true rfl] at h
  exact (of_decide_eq_true h.symm).symm

end TraceMonoid

/-- Over a discrete commutable set `X`, `TraceMonoid X` is isomorphic to `FreeMonoid X`. -/
def traceMonoidDiscreteEquiv {X : CommSet.{u}} (hX : X.IsDiscrete) :
    TraceMonoid X ≃* FreeMonoid X :=
  MonoidHom.toMulEquiv
    (TraceMonoid.lift ⟨FreeMonoid.of, fun {x y} hxy ↦
      monoidToCommSet_comm_iff.mpr (by rw [(hX x y).mp hxy])⟩)
    (FreeMonoid.lift TraceMonoid.of) (by ext x; rfl) (FreeMonoid.hom_eq fun _ ↦ rfl)

/-- Trace monoid functor `𝒮 : CommSetCat ⥤ MonCat`. -/
@[expose] def traceMonoidFunctor : CommSetCat.{u} ⥤ MonCat.{u} where
  obj X := MonCat.of (TraceMonoid X.toCommSet)
  map f := MonCat.ofHom (TraceMonoid.map f)
  map_id X := MonCat.hom_ext (TraceMonoid.map_id X.toCommSet)
  map_comp f g := MonCat.hom_ext (TraceMonoid.map_comp g f)

/-- Right adjoint functor viewing a monoid as a commutable set via `monoidToCommSet`. -/
@[expose] def monoidToCommFunctor : MonCat.{u} ⥤ CommSetCat.{u} where
  obj M := CommSetCat.of (monoidToCommSet M)
  map f := CommHom.ofMonoidHom f.hom

/-- Adjunction `traceMonoidFunctor ⊣ monoidToCommFunctor` (`𝒮 ⊣ forget`). -/
def traceMonoidAdj : traceMonoidFunctor.{u} ⊣ monoidToCommFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ (CommHom.ofMonoidHom f.hom).comp TraceMonoid.ofHom
          invFun := fun g ↦ MonCat.ofHom (TraceMonoid.lift g)
          left_inv := fun _ ↦ MonCat.hom_ext (TraceMonoid.hom_ext fun _ ↦ rfl)
          right_inv := fun _ ↦ CommHom.ext rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ MonCat.hom_ext (TraceMonoid.hom_ext fun _ ↦ rfl)
      homEquiv_naturality_right := fun _ _ ↦ CommHom.ext rfl }

/-- Retraction `CommHom` projecting `X` onto `TraceMonoid (CommSubset X S)` by mapping elements
outside `S` to `1`. -/
noncomputable def projSubset (X : CommSet.{u}) (S : Set X) :
    CommHom X (monoidToCommSet (TraceMonoid (CommSubset X S))) where
  toFun x :=
    let _ := Classical.propDecidable (x ∈ S)
    if hx : x ∈ S then TraceMonoid.of (X := CommSubset X S) ⟨x, hx⟩
    else (1 : TraceMonoid (CommSubset X S))
  map_comm' {x y} hxy := by
    classical
    refine monoidToCommSet_comm_iff.mpr ?_
    change (if hx : x ∈ S then TraceMonoid.of (X := CommSubset X S) ⟨x, hx⟩ else 1) *
        (if hy : y ∈ S then TraceMonoid.of (X := CommSubset X S) ⟨y, hy⟩ else 1) =
      (if hy : y ∈ S then TraceMonoid.of (X := CommSubset X S) ⟨y, hy⟩ else 1) *
        (if hx : x ∈ S then TraceMonoid.of (X := CommSubset X S) ⟨x, hx⟩ else 1)
    split_ifs with hx hy
    · exact TraceMonoid.of_comm (X := CommSubset X S) (CommSubset.comm_iff.mpr hxy)
    all_goals simp

@[simp]
theorem projSubset_incl {X : CommSet.{u}} {S : Set X} (a : CommSubset X S) :
    projSubset X S (CommSubset.incl X S a) = TraceMonoid.of (X := CommSubset X S) a := by
  classical
  change (if ha : a.1 ∈ S then TraceMonoid.of (X := CommSubset X S) ⟨a.1, ha⟩ else 1) =
    TraceMonoid.of (X := CommSubset X S) a
  split_ifs with ha
  · rfl
  · exact (ha a.2).elim

/-- For any commutable subset `S : Set X`, `TraceMonoid (CommSubset X S) →* TraceMonoid X` is
injective. -/
theorem traceMonoid_map_incl_injective (X : CommSet.{u}) (S : Set X) :
    Function.Injective (TraceMonoid.map (CommSubset.incl X S)) := by
  have hret : (TraceMonoid.lift (projSubset X S)).comp (TraceMonoid.map (CommSubset.incl X S)) =
      MonoidHom.id _ := by
    ext a
    change TraceMonoid.lift (projSubset X S)
      (TraceMonoid.map (CommSubset.incl X S) (TraceMonoid.of (X := CommSubset X S) a)) =
      TraceMonoid.of (X := CommSubset X S) a
    rw [TraceMonoid.map_of, TraceMonoid.lift_of]
    exact projSubset_incl a
  exact Function.LeftInverse.injective fun s ↦ DFunLike.congr_fun hret s

/-! ### Biproduct `X ⊕ Y`, Trace Product Isomorphism, and Diagonal Trace Embedding -/

/-- Independence graph on `X ⊕ Y` where left and right elements are always adjacent. -/
@[expose] def oplusIndepGraph (X : CommSet.{u}) (Y : CommSet.{v}) :
    SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x₁, .inl x₂ => X.indepGraph.Adj x₁ x₂
    | .inr y₁, .inr y₂ => Y.indepGraph.Adj y₁ y₂
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact X.indepGraph.symm.symm _ _ h
    · trivial
    · trivial
    · exact Y.indepGraph.symm.symm _ _ h⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact X.indepGraph.loopless.irrefl _ h
    · exact Y.indepGraph.loopless.irrefl _ h⟩

/-- Biproduct `X ⊕ Y` of two commutable sets `X` and `Y`. -/
@[expose] def CommSet.oplus (X : CommSet.{u}) (Y : CommSet.{v}) : CommSet.{max u v} where
  carrier := X ⊕ Y
  indepGraph := oplusIndepGraph X Y

@[simp]
theorem CommSet.oplus_comm_inl_inl {X : CommSet.{u}} {Y : CommSet.{v}} {x₁ x₂ : X} :
    (X.oplus Y).comm (.inl x₁) (.inl x₂) ↔ X.comm x₁ x₂ := by
  simp [CommSet.comm, CommSet.oplus, oplusIndepGraph]

@[simp]
theorem CommSet.oplus_comm_inr_inr {X : CommSet.{u}} {Y : CommSet.{v}} {y₁ y₂ : Y} :
    (X.oplus Y).comm (.inr y₁) (.inr y₂) ↔ Y.comm y₁ y₂ := by
  simp [CommSet.comm, CommSet.oplus, oplusIndepGraph]

@[simp]
theorem CommSet.oplus_comm_inl_inr {X : CommSet.{u}} {Y : CommSet.{v}} (x : X) (y : Y) :
    (X.oplus Y).comm (.inl x) (.inr y) := Or.inr trivial

@[simp]
theorem CommSet.oplus_comm_inr_inl {X : CommSet.{u}} {Y : CommSet.{v}} (y : Y) (x : X) :
    (X.oplus Y).comm (.inr y) (.inl x) := Or.inr trivial

/-- Doubled commutable set `X ⊕ X`. -/
abbrev CommSet.double (X : CommSet.{u}) : CommSet.{u} := X.oplus X

/-- Canonical left injection `CommHom X (X.oplus Y)`. -/
def inlHom {X : CommSet.{u}} {Y : CommSet.{v}} : CommHom X (X.oplus Y) :=
  ⟨Sum.inl, fun h ↦ CommSet.oplus_comm_inl_inl.mpr h⟩

/-- Canonical right injection `CommHom Y (X.oplus Y)`. -/
def inrHom {X : CommSet.{u}} {Y : CommSet.{v}} : CommHom Y (X.oplus Y) :=
  ⟨Sum.inr, fun h ↦ CommSet.oplus_comm_inr_inr.mpr h⟩

@[simp]
theorem inlHom_apply {X : CommSet.{u}} {Y : CommSet.{v}} (x : X) :
    inlHom (Y := Y) x = Sum.inl x := by rfl

@[simp]
theorem inrHom_apply {X : CommSet.{u}} {Y : CommSet.{v}} (y : Y) :
    inrHom (X := X) y = Sum.inr y := by rfl

/-- Left trace injection `TraceMonoid X →* TraceMonoid (X.oplus Y)`. -/
def inlS {X : CommSet.{u}} {Y : CommSet.{v}} : TraceMonoid X →* TraceMonoid (X.oplus Y) :=
  TraceMonoid.map inlHom

/-- Right trace injection `TraceMonoid Y →* TraceMonoid (X.oplus Y)`. -/
def inrS {X : CommSet.{u}} {Y : CommSet.{v}} : TraceMonoid Y →* TraceMonoid (X.oplus Y) :=
  TraceMonoid.map inrHom

@[simp]
theorem inlS_of {X : CommSet.{u}} {Y : CommSet.{v}} (x : X) :
    inlS (TraceMonoid.of x) = TraceMonoid.of (Sum.inl x : X.oplus Y) := by rfl

@[simp]
theorem inrS_of {X : CommSet.{u}} {Y : CommSet.{v}} (y : Y) :
    inrS (TraceMonoid.of y) = TraceMonoid.of (Sum.inr y : X.oplus Y) := by rfl

@[simp]
theorem wordLength_inlS {X : CommSet.{u}} {Y : CommSet.{v}} (s : TraceMonoid X) :
    TraceMonoid.wordLength (inlS (Y := Y) s) = TraceMonoid.wordLength s :=
  TraceMonoid.wordLength_map inlHom s

@[simp]
theorem wordLength_inrS {X : CommSet.{u}} {Y : CommSet.{v}} (t : TraceMonoid Y) :
    TraceMonoid.wordLength (inrS (X := X) t) = TraceMonoid.wordLength t :=
  TraceMonoid.wordLength_map inrHom t

/-- Every left trace `inlS s` commutes with every right trace `inrS t` in
`TraceMonoid (X.oplus Y)`. -/
theorem inlS_mul_inrS_comm {X : CommSet.{u}} {Y : CommSet.{v}}
    (s : TraceMonoid X) (t : TraceMonoid Y) : inlS s * inrS t = inrS t * inlS s := by
  have hgen : ∀ (x : X) (t' : TraceMonoid Y),
      inlS (TraceMonoid.of x) * inrS t' = inrS t' * inlS (TraceMonoid.of x) := by
    intro x t'; induction t' using TraceMonoid.induction_on with | h w =>
    induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul y w ih =>
        simp only [TraceMonoid.mk_of, map_mul, inlS_of, inrS_of] at ih ⊢
        have hxy : (X.oplus Y).comm (.inl x) (.inr y) := CommSet.oplus_comm_inl_inr x y
        rw [← mul_assoc, TraceMonoid.of_comm hxy, mul_assoc, ih, mul_assoc]
  induction s using TraceMonoid.induction_on with | h v =>
  induction v using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x v ih =>
      simp only [TraceMonoid.mk_of, map_mul]
      rw [mul_assoc, ih, ← mul_assoc, hgen x t, mul_assoc]

/-- Left generator projection `CommHom (X.oplus Y) (monoidToCommSet (TraceMonoid X))`. -/
def projLeftComm {X : CommSet.{u}} {Y : CommSet.{v}} :
    CommHom (X.oplus Y) (monoidToCommSet (TraceMonoid X)) where
  toFun | .inl x => TraceMonoid.of x | .inr _ => (1 : TraceMonoid X)
  map_comm' {a b} h := by
    refine monoidToCommSet_comm_iff.mpr ?_
    cases a <;> cases b
    · exact TraceMonoid.of_comm (CommSet.oplus_comm_inl_inl.mp h)
    · exact (mul_one _).trans (one_mul _).symm
    · exact (one_mul _).trans (mul_one _).symm
    · exact (one_mul (1 : TraceMonoid X)).trans (mul_one (1 : TraceMonoid X)).symm

@[simp]
theorem projLeftComm_inl {X : CommSet.{u}} {Y : CommSet.{v}} (x : X) :
    projLeftComm (Y := Y) (Sum.inl x) = TraceMonoid.of x := by rfl

@[simp]
theorem projLeftComm_inr {X : CommSet.{u}} {Y : CommSet.{v}} (y : Y) :
    projLeftComm (X := X) (Sum.inr y) = (1 : TraceMonoid X) := by rfl

/-- Right generator projection `CommHom (X.oplus Y) (monoidToCommSet (TraceMonoid Y))`. -/
def projRightComm {X : CommSet.{u}} {Y : CommSet.{v}} :
    CommHom (X.oplus Y) (monoidToCommSet (TraceMonoid Y)) where
  toFun | .inl _ => (1 : TraceMonoid Y) | .inr y => TraceMonoid.of y
  map_comm' {a b} h := by
    refine monoidToCommSet_comm_iff.mpr ?_
    cases a <;> cases b
    · exact (one_mul (1 : TraceMonoid Y)).trans (mul_one (1 : TraceMonoid Y)).symm
    · exact (one_mul _).trans (mul_one _).symm
    · exact (mul_one _).trans (one_mul _).symm
    · exact TraceMonoid.of_comm (CommSet.oplus_comm_inr_inr.mp h)

@[simp]
theorem projRightComm_inl {X : CommSet.{u}} {Y : CommSet.{v}} (x : X) :
    projRightComm (Y := Y) (Sum.inl x) = (1 : TraceMonoid Y) := by rfl

@[simp]
theorem projRightComm_inr {X : CommSet.{u}} {Y : CommSet.{v}} (y : Y) :
    projRightComm (X := X) (Sum.inr y) = TraceMonoid.of y := by rfl

/-- Left trace projection `π_l : TraceMonoid (X.oplus Y) →* TraceMonoid X`. -/
def projLeftS {X : CommSet.{u}} {Y : CommSet.{v}} :
    TraceMonoid (X.oplus Y) →* TraceMonoid X := TraceMonoid.lift projLeftComm

/-- Right trace projection `π_r : TraceMonoid (X.oplus Y) →* TraceMonoid Y`. -/
def projRightS {X : CommSet.{u}} {Y : CommSet.{v}} :
    TraceMonoid (X.oplus Y) →* TraceMonoid Y := TraceMonoid.lift projRightComm

@[simp]
theorem projLeftS_of_inl {X : CommSet.{u}} {Y : CommSet.{v}} (x : X) :
    projLeftS (TraceMonoid.of (Sum.inl x : X.oplus Y)) = TraceMonoid.of x := by rfl

@[simp]
theorem projLeftS_of_inr {X : CommSet.{u}} {Y : CommSet.{v}} (y : Y) :
    projLeftS (TraceMonoid.of (Sum.inr y : X.oplus Y)) = (1 : TraceMonoid X) := by rfl

@[simp]
theorem projRightS_of_inl {X : CommSet.{u}} {Y : CommSet.{v}} (x : X) :
    projRightS (TraceMonoid.of (Sum.inl x : X.oplus Y)) = (1 : TraceMonoid Y) := by rfl

@[simp]
theorem projRightS_of_inr {X : CommSet.{u}} {Y : CommSet.{v}} (y : Y) :
    projRightS (TraceMonoid.of (Sum.inr y : X.oplus Y)) = TraceMonoid.of y := by rfl

@[simp]
theorem projLeftS_inlS {X : CommSet.{u}} {Y : CommSet.{v}} (s : TraceMonoid X) :
    projLeftS (inlS s : TraceMonoid (X.oplus Y)) = s :=
  DFunLike.congr_fun (by ext x; rfl : projLeftS.comp (inlS (Y := Y)) = MonoidHom.id _) s

@[simp]
theorem projLeftS_inrS {X : CommSet.{u}} {Y : CommSet.{v}} (t : TraceMonoid Y) :
    projLeftS (inrS t : TraceMonoid (X.oplus Y)) = 1 :=
  DFunLike.congr_fun (by ext y; simp : projLeftS.comp (inrS (X := X)) = 1) t

@[simp]
theorem projRightS_inlS {X : CommSet.{u}} {Y : CommSet.{v}} (s : TraceMonoid X) :
    projRightS (inlS s : TraceMonoid (X.oplus Y)) = 1 :=
  DFunLike.congr_fun (by ext x; simp : projRightS.comp (inlS (Y := Y)) = 1) s

@[simp]
theorem projRightS_inrS {X : CommSet.{u}} {Y : CommSet.{v}} (t : TraceMonoid Y) :
    projRightS (inrS t : TraceMonoid (X.oplus Y)) = t :=
  DFunLike.congr_fun (by ext y; rfl : projRightS.comp (inrS (X := X)) = MonoidHom.id _) t

/-- Every trace over `X ⊕ Y` has length equal to the sum of its left and right projection
lengths. -/
theorem wordLength_eq_add_proj {X : CommSet.{u}} {Y : CommSet.{v}}
    (s : TraceMonoid (X.oplus Y)) :
    TraceMonoid.wordLength s =
      TraceMonoid.wordLength (projLeftS s) + TraceMonoid.wordLength (projRightS s) := by
  induction s using TraceMonoid.induction_on with | h w =>
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a w ih =>
      rw [map_mul, TraceMonoid.mk_of, TraceMonoid.wordLength_mul, TraceMonoid.wordLength_of,
        map_mul, map_mul, TraceMonoid.wordLength_mul, TraceMonoid.wordLength_mul, ih]
      cases a with
      | inl x =>
          rw [projLeftS_of_inl, projRightS_of_inl, TraceMonoid.wordLength_of,
            TraceMonoid.wordLength_one]
          omega
      | inr y =>
          rw [projLeftS_of_inr, projRightS_of_inr, TraceMonoid.wordLength_one,
            TraceMonoid.wordLength_of]
          omega

/-- Monoid homomorphism `TraceMonoid X × TraceMonoid Y →* TraceMonoid (X.oplus Y)` sending
`(s₁, s₂) ↦ inlS s₁ * inrS s₂`. -/
def oplusCombineHom {X : CommSet.{u}} {Y : CommSet.{v}} :
    TraceMonoid X × TraceMonoid Y →* TraceMonoid (X.oplus Y) where
  toFun p := inlS p.1 * inrS p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc (inlS p.1), ← mul_assoc (inlS q.1), inlS_mul_inrS_comm, mul_assoc (inrS p.2),
      ← mul_assoc (inlS p.1)]

/-- Decomposition identity `(π_l s)_l (π_r s)_r = s` in `TraceMonoid (X.oplus Y)`. -/
@[simp]
theorem inlS_projLeftS_mul_inrS_projRightS {X : CommSet.{u}} {Y : CommSet.{v}}
    (s : TraceMonoid (X.oplus Y)) : inlS (projLeftS s) * inrS (projRightS s) = s := by
  have h : oplusCombineHom.comp (MonoidHom.prod projLeftS projRightS) =
      MonoidHom.id (TraceMonoid (X.oplus Y)) := by
    ext a; cases a <;> simp [oplusCombineHom]
  exact DFunLike.congr_fun h s

/-- Canonical monoid isomorphism `𝒮(X ⊕ Y) ≃* 𝒮X × 𝒮Y`. -/
def traceMonoidOplusEquiv (X : CommSet.{u}) (Y : CommSet.{v}) :
    TraceMonoid (X.oplus Y) ≃* TraceMonoid X × TraceMonoid Y :=
  MonoidHom.toMulEquiv
    (MonoidHom.prod projLeftS projRightS) oplusCombineHom
    (by ext a; cases a <;> simp [oplusCombineHom])
    (MonoidHom.ext fun ⟨_, _⟩ ↦ by simp [oplusCombineHom])

@[simp]
theorem traceMonoidOplusEquiv_apply {X : CommSet.{u}} {Y : CommSet.{v}}
    (s : TraceMonoid (X.oplus Y)) :
    traceMonoidOplusEquiv X Y s = (projLeftS s, projRightS s) := by rfl

@[simp]
theorem traceMonoidOplusEquiv_symm_apply {X : CommSet.{u}} {Y : CommSet.{v}}
    (p : TraceMonoid X × TraceMonoid Y) :
    (traceMonoidOplusEquiv X Y).symm p = inlS p.1 * inrS p.2 := by rfl

/-- Diagonal generator `CommHom X (monoidToCommSet (TraceMonoid X.double))` sending `x ↦ x_l x_r`.
-/
def diagComm {X : CommSet.{u}} : CommHom X (monoidToCommSet (TraceMonoid X.double)) where
  toFun x := inlS (TraceMonoid.of x) * inrS (TraceMonoid.of x)
  map_comm' {x y} hxy := by
    refine monoidToCommSet_comm_iff.mpr ?_
    calc
      inlS (TraceMonoid.of x) * inrS (TraceMonoid.of x) *
          (inlS (TraceMonoid.of y) * inrS (TraceMonoid.of y))
        = (inlS (TraceMonoid.of x) * inlS (TraceMonoid.of y)) *
            (inrS (TraceMonoid.of x) * inrS (TraceMonoid.of y)) := by
            rw [mul_assoc (inlS (TraceMonoid.of x)), ← mul_assoc (inrS (TraceMonoid.of x)),
              ← inlS_mul_inrS_comm, mul_assoc (inlS (TraceMonoid.of y)), ← mul_assoc]
      _ = (inlS (TraceMonoid.of y) * inlS (TraceMonoid.of x)) *
            (inrS (TraceMonoid.of y) * inrS (TraceMonoid.of x)) := by
            rw [← map_mul, ← map_mul, TraceMonoid.of_comm hxy, map_mul, map_mul]
      _ = inlS (TraceMonoid.of y) * inrS (TraceMonoid.of y) *
            (inlS (TraceMonoid.of x) * inrS (TraceMonoid.of x)) := by
            rw [mul_assoc (inlS (TraceMonoid.of y)), ← mul_assoc (inlS (TraceMonoid.of x)),
              inlS_mul_inrS_comm, mul_assoc (inrS (TraceMonoid.of y)), ← mul_assoc]

@[simp]
theorem diagComm_apply {X : CommSet.{u}} (x : X) :
    diagComm x = inlS (TraceMonoid.of x) * inrS (TraceMonoid.of x) := by rfl

/-- Diagonal trace homomorphism `TraceMonoid X →* TraceMonoid X.double` sending `s ↦ s_l s_r`. -/
def diagS {X : CommSet.{u}} : TraceMonoid X →* TraceMonoid X.double := TraceMonoid.lift diagComm

/-- For every trace `s`, `diagS s = inlS s * inrS s`. -/
@[simp]
theorem diagS_eq_inlS_mul_inrS {X : CommSet.{u}} (s : TraceMonoid X) :
    diagS s = inlS s * inrS s :=
  DFunLike.congr_fun (by ext x; rfl :
    (@diagS X) = oplusCombineHom.comp (MonoidHom.prod (.id _) (.id _))) s

theorem projLeftS_diagS {X : CommSet.{u}} (s : TraceMonoid X) :
    projLeftS (diagS s) = s := by simp [diagS_eq_inlS_mul_inrS]

theorem projRightS_diagS {X : CommSet.{u}} (s : TraceMonoid X) :
    projRightS (diagS s) = s := by simp [diagS_eq_inlS_mul_inrS]

/-! ### Prefix Relation and Mismatch Decomposition on `TraceMonoid X` -/

/-- A trace `s₁` is a prefix of `s₂` in `TraceMonoid X` if `s₁ * t = s₂` for some `t`. -/
def IsTracePrefix {X : CommSet.{u}} (s₁ s₂ : TraceMonoid X) : Prop :=
  ∃ t : TraceMonoid X, s₁ * t = s₂

theorem isTracePrefix_def {X : CommSet.{u}} (s₁ s₂ : TraceMonoid X) :
    IsTracePrefix s₁ s₂ = ∃ t : TraceMonoid X, s₁ * t = s₂ := by rfl

@[grind =]
theorem isTracePrefix_iff {X : CommSet.{u}} {s₁ s₂ : TraceMonoid X} :
    IsTracePrefix s₁ s₂ ↔ ∃ t : TraceMonoid X, s₁ * t = s₂ := Iff.rfl

/-- Reflexivity of `IsTracePrefix`. -/
theorem IsTracePrefix.refl {X : CommSet.{u}} (s : TraceMonoid X) : IsTracePrefix s s :=
  ⟨1, mul_one s⟩

/-- Transitivity of `IsTracePrefix`. -/
theorem IsTracePrefix.trans {X : CommSet.{u}} {s₁ s₂ s₃ : TraceMonoid X}
    (h₁₂ : IsTracePrefix s₁ s₂) (h₂₃ : IsTracePrefix s₂ s₃) : IsTracePrefix s₁ s₃ := by
  obtain ⟨t₁, rfl⟩ := h₁₂
  obtain ⟨t₂, rfl⟩ := h₂₃
  exact ⟨t₁ * t₂, (mul_assoc _ _ _).symm⟩

/-- The empty trace `1` is a prefix of every trace. -/
theorem one_isTracePrefix {X : CommSet.{u}} (s : TraceMonoid X) : IsTracePrefix 1 s :=
  ⟨s, one_mul s⟩

/-- Word length is monotone under `IsTracePrefix`. -/
theorem IsTracePrefix.wordLength_le {X : CommSet.{u}} {s₁ s₂ : TraceMonoid X}
    (h : IsTracePrefix s₁ s₂) : TraceMonoid.wordLength s₁ ≤ TraceMonoid.wordLength s₂ := by
  obtain ⟨t, rfl⟩ := h
  rw [TraceMonoid.wordLength_mul]
  omega

/-- If neither of `s, s' : TraceMonoid X` is a prefix of the other, then `s` and `s'` share a
common prefix `s₀` with `wordLength s₀ < wordLength s` followed immediately by distinct symbols
`x ≠ x'`. -/
theorem exists_common_prefix_mismatch {X : CommSet.{u}} {s s' : TraceMonoid X}
    (h₁ : ¬ IsTracePrefix s s') (h₂ : ¬ IsTracePrefix s' s) :
    ∃ (s₀ s₁ s₁' : TraceMonoid X) (x x' : X),
      x ≠ x' ∧ TraceMonoid.wordLength s₀ < TraceMonoid.wordLength s ∧
        s = s₀ * TraceMonoid.of x * s₁ ∧ s' = s₀ * TraceMonoid.of x' * s₁' := by
  generalize hn : TraceMonoid.wordLength s = n
  induction n generalizing s s' with
  | zero => exact (h₁ (TraceMonoid.wordLength_eq_zero_iff.mp hn ▸ one_isTracePrefix s')).elim
  | succ k ih =>
      have hs1 : s ≠ 1 := fun h0 ↦ by simp [h0] at hn
      have hs'1 : s' ≠ 1 := fun h0 ↦ h₂ (h0 ▸ one_isTracePrefix s)
      obtain ⟨x, t, rfl⟩ := TraceMonoid.exists_of_mul_of_ne_one hs1
      have hkt : TraceMonoid.wordLength t = k := by
        rw [TraceMonoid.wordLength_mul, TraceMonoid.wordLength_of] at hn; omega
      by_cases hsame : ∃ t' : TraceMonoid X, s' = TraceMonoid.of x * t'
      · obtain ⟨t', rfl⟩ := hsame
        have h₁' : ¬ IsTracePrefix t t' := fun ⟨u, hu⟩ ↦ h₁ ⟨u, by rw [mul_assoc, hu]⟩
        have h₂' : ¬ IsTracePrefix t' t := fun ⟨u, hu⟩ ↦ h₂ ⟨u, by rw [mul_assoc, hu]⟩
        obtain ⟨t₀, t₁, t₁', y, y', hy, hlen, rfl, rfl⟩ := ih h₁' h₂' hkt
        refine ⟨TraceMonoid.of x * t₀, t₁, t₁', y, y', hy, ?_,
          by simp [mul_assoc], by simp [mul_assoc]⟩
        simp only [TraceMonoid.wordLength_mul, TraceMonoid.wordLength_of]
        omega
      · obtain ⟨x', t₁', rfl⟩ := TraceMonoid.exists_of_mul_of_ne_one hs'1
        have hxx' : x ≠ x' := fun h ↦ hsame ⟨t₁', h ▸ rfl⟩
        exact ⟨1, t, t₁', x, x', hxx', by simp, by simp, by simp⟩

end Papers.arxiv_2411_15979
