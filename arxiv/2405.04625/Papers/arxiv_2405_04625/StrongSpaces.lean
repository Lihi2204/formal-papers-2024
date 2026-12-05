module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04625.Implications
public import Papers.arxiv_2405_04625.IrreducibleMaps
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Strong Spaces, Weakly Boolean Spaces, and Preservation Under Irreducible Maps

This module formalizes strong spaces, strong space maps, the category `StrongSpaceCat` over
`TopCat`, the characterization of weakly Boolean strong spaces via open cores and locally
indiscrete complements, and the equivalence between open/closed implications and preservation under
open- and closed-irreducible maps and embeddings (`arXiv:2405.04625v1`) under standard Lean axioms.

## Main declarations

- **Strong spaces, morphisms, and `StrongSpaceCat`**:
  - `Topology.IsStrongSpaceMap`, `Topology.IsStrongSpaceMap.id`, `Topology.IsStrongSpaceMap.comp`,
    `Topology.IsStrongSpaceMap.toStrongAlgebraHom`: unbundled strong space maps and induced
    contravariant strong algebra homomorphisms.
  - `StrongSpaceCat`, `StrongSpaceCat.Hom`, `StrongSpaceCat.forgetToTop`: category of strong
    spaces and forgetful functor to `TopCat`.
  - `StrongSpaceCat.trivial`, `StrongSpaceCat.boolean`: trivial and Boolean strong space
    constructors.
- **Weakly Boolean spaces and cores**:
  - `TopologicalSpace.Opens.wbiOfCore`, `TopologicalSpace.Opens.isWeaklyBoolean_wbiOfCore`,
    `TopologicalSpace.Opens.isLocallyIndiscrete_compl_neg_top`,
    `TopologicalSpace.Opens.coe_imp_eq_of_isWeaklyBoolean`,
    `TopologicalSpace.Opens.eq_wbiOfCore_neg_top`: forward and converse characterizations of
    weakly Boolean implications on `Opens X` via open cores with locally indiscrete complements.
  - `StrongSpaceCat.core`, `StrongSpaceCat.IsWeaklyBooleanSpace`, `StrongSpaceCat.wbsOfCore`,
    `StrongSpaceCat.wbsOfLocallyIndiscrete`: cores, weakly Boolean spaces, uniqueness by core,
    and strong-map criterion `Topology.isStrongSpaceMap_iff_comap_neg_top_eq`.
  - `TopologicalSpace.Opens.wbiOfClosedDiscrete`,
    `TopologicalSpace.Opens.isClosed_and_discreteTopology_compl_neg_top_of_t0Space`,
    `TopologicalSpace.Opens.wbiOfFiniteCompl`: closed discrete, `T₀`, and Hausdorff finite-set
    weakly Boolean implications.
- **Preservation under open- and closed-irreducible maps**:
  - `TopologicalSpace.Opens.IsOpenLocalizable`, `TopologicalSpace.Opens.IsClosedLocalizable`:
    open and closed localizability predicates for implications on `Opens Y`.
  - `TopologicalSpace.Opens.isOpen_isStrongSpaceMap_transfer`,
    `TopologicalSpace.Opens.open_preservation_tfae`: five-way equivalence characterizing open
    implications via preservation under open-irreducible maps, open embeddings, and open
    localizability.
  - `TopologicalSpace.Opens.isClosed_isStrongSpaceMap_transfer`,
    `TopologicalSpace.Opens.closed_preservation_tfae`: five-way equivalence characterizing closed
    implications via preservation under closed-irreducible maps, closed embeddings, and closed
    localizability.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2405.04625v1`):

- Section 1, Definition 1.1 (`\label{DefImplication}`, lines 75–77): `Topology.IsStrongSpaceMap`,
  `Topology.IsStrongSpaceMap.toStrongAlgebraHom`, `StrongSpaceCat`, `StrongSpaceCat.Hom`,
  `StrongSpaceCat.forgetToTop`.
- Section 3.1, Corollary 3.16 (`\label{TheCor}`, lines 285–291):
  `TopologicalSpace.Opens.wbiOfCore`, `TopologicalSpace.Opens.isWeaklyBoolean_wbiOfCore`,
  `TopologicalSpace.Opens.isLocallyIndiscrete_compl_neg_top`,
  `TopologicalSpace.Opens.coe_imp_eq_of_isWeaklyBoolean`,
  `TopologicalSpace.Opens.eq_wbiOfCore_neg_top`.
- Section 3.1, Remark 3.17 (`\label{TheRem}`, lines 293–295): `StrongSpaceCat.core`,
  `StrongSpaceCat.IsWeaklyBooleanSpace`, `StrongSpaceCat.wbsOfCore`,
  `StrongSpaceCat.wbsOfLocallyIndiscrete`, `StrongSpaceCat.trivial`, `StrongSpaceCat.boolean`,
  `StrongSpaceCat.eq_iff_core_eq_of_space_eq`, `Topology.isStrongSpaceMap_iff_comap_neg_top_eq`,
  `StrongSpaceCat.isStrongSpaceMap_iff_comap_core_eq`.
- Section 3.1, Example 3.18 (`\label{ExamOfHaus}`, lines 298–300):
  `TopologicalSpace.Opens.wbiOfClosedDiscrete`,
  `TopologicalSpace.Opens.isClosed_and_discreteTopology_compl_neg_top_of_t0Space`,
  `TopologicalSpace.Opens.eq_wbiOfClosedDiscrete_of_t0Space`,
  `TopologicalSpace.Opens.wbiOfFiniteCompl`.
- Section 3.2, Theorem 3.23 (`\label{PreservationUnderEmbedding}`, lines 330–373):
  `TopologicalSpace.Opens.IsOpenLocalizable`, `TopologicalSpace.Opens.IsClosedLocalizable`,
  `TopologicalSpace.Opens.isOpen_isStrongSpaceMap_transfer`,
  `TopologicalSpace.Opens.open_preservation_tfae`,
  `TopologicalSpace.Opens.isClosed_isStrongSpaceMap_transfer`,
  `TopologicalSpace.Opens.closed_preservation_tfae`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04625

open CategoryTheory _root_.TopologicalSpace _root_.Topology
open Papers.arxiv_2405_04625.TopologicalSpace Papers.arxiv_2405_04625.Topology

/-! ### Strong Space Maps -/

namespace Topology

/-- A continuous map `f : C(X, Y)` between strong spaces `(X, SX)` and `(Y, SY)` is a *strong
space map* if its inverse image `TopologicalSpace.Opens.comap f` preserves the implication. -/
def IsStrongSpaceMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (SX : Order.StrongAlgebra (TopologicalSpace.Opens X))
    (SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)) (f : C(X, Y)) : Prop :=
  ∀ U V : TopologicalSpace.Opens Y,
    TopologicalSpace.Opens.comap f (SY.imp U V) =
      SX.imp (TopologicalSpace.Opens.comap f U) (TopologicalSpace.Opens.comap f V)

/-- Definitional equality for `Topology.IsStrongSpaceMap`. -/
theorem isStrongSpaceMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (SX : Order.StrongAlgebra (TopologicalSpace.Opens X))
    (SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)) (f : C(X, Y)) :
    IsStrongSpaceMap SX SY f = (∀ U V : TopologicalSpace.Opens Y,
      TopologicalSpace.Opens.comap f (SY.imp U V) =
        SX.imp (TopologicalSpace.Opens.comap f U) (TopologicalSpace.Opens.comap f V)) := rfl

@[simp, grind =]
theorem isStrongSpaceMap_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {SX : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    {SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)} {f : C(X, Y)} :
    IsStrongSpaceMap SX SY f ↔ ∀ U V : TopologicalSpace.Opens Y,
      TopologicalSpace.Opens.comap f (SY.imp U V) =
        SX.imp (TopologicalSpace.Opens.comap f U) (TopologicalSpace.Opens.comap f V) := Iff.rfl

namespace IsStrongSpaceMap

/-- The identity continuous map on `X` is a strong space map from `(X, SX)` to itself. -/
protected theorem id {X : Type*} [TopologicalSpace X]
    (SX : Order.StrongAlgebra (TopologicalSpace.Opens X)) :
    IsStrongSpaceMap SX SX (ContinuousMap.id X) := by
  intro U V
  simp

/-- The composition of two strong space maps is a strong space map. -/
protected theorem comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {SX : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    {SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)}
    {SZ : Order.StrongAlgebra (TopologicalSpace.Opens Z)}
    {g : C(Y, Z)} {f : C(X, Y)}
    (hg : IsStrongSpaceMap SY SZ g) (hf : IsStrongSpaceMap SX SY f) :
    IsStrongSpaceMap SX SZ (g.comp f) := by
  intro U V
  rw [← TopologicalSpace.Opens.comap_comap, hg U V, hf,
    TopologicalSpace.Opens.comap_comap, TopologicalSpace.Opens.comap_comap]

/-- The contravariant strong algebra homomorphism `SY → SX` induced by `Opens.comap f` along a
strong space map `f : C(X, Y)`. -/
def toStrongAlgebraHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {SX : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    {SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)} {f : C(X, Y)}
    (hf : IsStrongSpaceMap SX SY f) : Order.StrongAlgebraHom SY SX where
  toBoundedLatticeHom :=
    { toFun := TopologicalSpace.Opens.comap f
      map_sup' := map_sup (TopologicalSpace.Opens.comap f)
      map_inf' := map_inf (TopologicalSpace.Opens.comap f)
      map_top' := map_top (TopologicalSpace.Opens.comap f)
      map_bot' := map_bot (TopologicalSpace.Opens.comap f) }
  map_imp' := hf

/-- Underlying function of `IsStrongSpaceMap.toStrongAlgebraHom`. -/
theorem coe_toStrongAlgebraHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {SX : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    {SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)} {f : C(X, Y)}
    (hf : IsStrongSpaceMap SX SY f) :
    ⇑hf.toStrongAlgebraHom = TopologicalSpace.Opens.comap f := rfl

@[simp, grind =]
theorem toStrongAlgebraHom_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {SX : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    {SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)} {f : C(X, Y)}
    (hf : IsStrongSpaceMap SX SY f) (U : TopologicalSpace.Opens Y) :
    hf.toStrongAlgebraHom U = TopologicalSpace.Opens.comap f U := rfl

/-- A strong space map commutes with implication-induced negation under `Opens.comap`. -/
theorem comap_neg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {SX : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    {SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)} {f : C(X, Y)}
    (hf : IsStrongSpaceMap SX SY f) (U : TopologicalSpace.Opens Y) :
    TopologicalSpace.Opens.comap f (SY.neg U) = SX.neg (TopologicalSpace.Opens.comap f U) :=
  hf.toStrongAlgebraHom.map_neg U

end IsStrongSpaceMap

end Topology

/-! ### The Category `StrongSpaceCat` -/

universe u v

/-- The category of strong spaces `(X, →)`, consisting of a topological space `X : TopCat.{u}` and
a strong algebra structure on its lattice of open sets `TopologicalSpace.Opens X`. -/
@[ext]
structure StrongSpaceCat where
  /-- The underlying topological space in `TopCat`. -/
  space : TopCat.{u}
  /-- The implication structure on `TopologicalSpace.Opens space`. -/
  alg : Order.StrongAlgebra (TopologicalSpace.Opens space)

namespace StrongSpaceCat

/-- A morphism of strong spaces is a morphism in `TopCat` whose underlying continuous map is a
strong space map. -/
@[ext]
structure Hom (A B : StrongSpaceCat.{u}) where
  /-- The underlying continuous map in `TopCat`. -/
  base : A.space ⟶ B.space
  /-- Proof that `base` preserves the implication under inverse image. -/
  isStrong : Topology.IsStrongSpaceMap A.alg B.alg base.hom

/-- Category instance on `StrongSpaceCat`. -/
instance instCategory : CategoryTheory.Category StrongSpaceCat.{u} where
  Hom A B := Hom A B
  id A :=
    { base := 𝟙 A.space
      isStrong := by
        rw [TopCat.hom_id]
        exact Topology.IsStrongSpaceMap.id A.alg }
  comp f g :=
    { base := f.base ≫ g.base
      isStrong := by
        rw [TopCat.hom_comp]
        exact g.isStrong.comp f.isStrong }

@[ext]
theorem hom_ext {A B : StrongSpaceCat.{u}} {f g : A ⟶ B} (h : f.base = g.base) : f = g :=
  Hom.ext h

@[simp]
theorem id_base (A : StrongSpaceCat.{u}) : (𝟙 A : A ⟶ A).base = 𝟙 A.space := rfl

@[simp]
theorem comp_base {A B C : StrongSpaceCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).base = f.base ≫ g.base := rfl

/-- The forgetful functor from `StrongSpaceCat` to `TopCat`. -/
def forgetToTop : StrongSpaceCat.{u} ⥤ TopCat.{u} where
  obj A := A.space
  map f := f.base

@[simp]
theorem forgetToTop_obj (A : StrongSpaceCat.{u}) : forgetToTop.obj A = A.space := rfl

@[simp]
theorem forgetToTop_map {A B : StrongSpaceCat.{u}} (f : A ⟶ B) :
    forgetToTop.map f = f.base := rfl

/-- `StrongSpaceCat.forgetToTop` is faithful. -/
instance instFaithfulForgetToTop : forgetToTop.Faithful where
  map_injective h := hom_ext h

/-- The trivial strong space `(X, →_t)` over `X : TopCat`. -/
def trivial (X : TopCat.{u}) : StrongSpaceCat.{u} where
  space := X
  alg := Order.StrongAlgebra.trivial (TopologicalSpace.Opens X)

/-- Definitional equality for the underlying space of `StrongSpaceCat.trivial`. -/
theorem trivial_space (X : TopCat.{u}) : (trivial X).space = X := rfl

/-- Definitional equality for the strong algebra of `StrongSpaceCat.trivial`. -/
theorem trivial_alg (X : TopCat.{u}) :
    (trivial X).alg = Order.StrongAlgebra.trivial (TopologicalSpace.Opens X) := rfl

@[simp, grind =]
theorem trivial_imp (X : TopCat.{u}) (U V : TopologicalSpace.Opens (trivial X).space) :
    (trivial X).alg.imp U V = ⊤ := rfl

@[simp, grind =]
theorem trivial_neg (X : TopCat.{u}) (U : TopologicalSpace.Opens (trivial X).space) :
    (trivial X).alg.neg U = ⊤ := rfl

/-- The canonical strong space morphism `trivial X ⟶ trivial Y` induced by `f : X ⟶ Y` in
`TopCat`. -/
def trivialHom {X Y : TopCat.{u}} (f : X ⟶ Y) : trivial X ⟶ trivial Y where
  base := f
  isStrong U V := by simp

@[simp]
theorem trivialHom_base {X Y : TopCat.{u}} (f : X ⟶ Y) : (trivialHom f).base = f := rfl

/-- The functor `TopCat ⥤ StrongSpaceCat` equipping every topological space with the trivial
implication. -/
def trivialFunctor : TopCat.{u} ⥤ StrongSpaceCat.{u} where
  obj := trivial
  map := trivialHom

@[simp]
theorem trivialFunctor_obj (X : TopCat.{u}) : trivialFunctor.obj X = trivial X := rfl

@[simp]
theorem trivialFunctor_map {X Y : TopCat.{u}} (f : X ⟶ Y) :
    trivialFunctor.map f = trivialHom f := rfl

/-- The Boolean strong space `(X, →_b)` over a locally indiscrete space `X : TopCat`, using the
Boolean algebra structure on `TopologicalSpace.Opens X`. -/
def boolean (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X] : StrongSpaceCat.{u} where
  space := X
  alg := @Order.StrongAlgebra.ofBoolean (TopologicalSpace.Opens X)
    (TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete X)

/-- Definitional equality for the underlying space of `StrongSpaceCat.boolean`. -/
theorem boolean_space (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X] :
    (boolean X).space = X := rfl

/-- Definitional equality for the strong algebra of `StrongSpaceCat.boolean`. -/
theorem boolean_alg (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X] :
    (boolean X).alg = @Order.StrongAlgebra.ofBoolean (TopologicalSpace.Opens X)
      (TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete X) := rfl

@[simp, grind =]
theorem boolean_imp (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X]
    (U V : TopologicalSpace.Opens (boolean X).space) :
    (boolean X).alg.imp U V = Uᶜ ⊔ V := by
  let _ : BooleanAlgebra (TopologicalSpace.Opens (boolean X).space) :=
    TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete X
  exact Order.StrongAlgebra.ofBoolean_imp U V

/-- Underlying set of the Boolean implication in `StrongSpaceCat.boolean X`. -/
@[grind =]
theorem coe_boolean_imp (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X]
    (U V : TopologicalSpace.Opens (boolean X).space) :
    ((boolean X).alg.imp U V : Set (boolean X).space) = (U : Set (boolean X).space)ᶜ ∪ V := by
  let _ : TopologicalSpace.IsLocallyIndiscrete (boolean X).space := ‹_›
  rw [boolean_imp, TopologicalSpace.Opens.coe_sup,
    TopologicalSpace.Opens.coe_compl_of_isLocallyIndiscrete]

@[simp, grind =]
theorem boolean_neg (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X]
    (U : TopologicalSpace.Opens (boolean X).space) :
    (boolean X).alg.neg U = Uᶜ := by
  let _ : BooleanAlgebra (TopologicalSpace.Opens (boolean X).space) :=
    TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete X
  exact Order.StrongAlgebra.ofBoolean_neg U

/-- Underlying set of the Boolean negation in `StrongSpaceCat.boolean X`. -/
@[grind =]
theorem coe_boolean_neg (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X]
    (U : TopologicalSpace.Opens (boolean X).space) :
    ((boolean X).alg.neg U : Set (boolean X).space) = (U : Set (boolean X).space)ᶜ := by
  let _ : TopologicalSpace.IsLocallyIndiscrete (boolean X).space := ‹_›
  rw [boolean_neg, TopologicalSpace.Opens.coe_compl_of_isLocallyIndiscrete]

end StrongSpaceCat

/-! ### Subsection 3.1: Weakly Boolean Spaces and Cores -/

namespace TopologicalSpace.Opens

section CoreCharacterization

variable {X : Type*} [TopologicalSpace X]

/-- For an open core `M` with locally indiscrete complement and any open sets `U, V`, the set
`Uᶜ ∪ V ∪ M` is open. -/
theorem isOpen_compl_union_of_isLocallyIndiscrete_compl (M : Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) (U V : Opens X) :
    IsOpen ((U : Set X)ᶜ ∪ V ∪ M) := by
  have hUC : IsOpen ((U : Set X)ᶜ ∪ M) :=
    (TopologicalSpace.forall_isOpen_isOpen_compl_union_iff_isLocallyIndiscrete_compl
      M.isOpen).mpr hM (U : Set X) U.isOpen
  simpa [Set.union_assoc, Set.union_comm (V : Set X) (M : Set X)] using hUC.union V.isOpen

/-- The weakly Boolean strong algebra on `TopologicalSpace.Opens X` induced by an open core `M`
whose complement `↥((M : Set X)ᶜ)` is locally indiscrete, defined by `U → V = Uᶜ ∪ V ∪ M`. -/
def wbiOfCore (M : Opens X) (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    Order.StrongAlgebra (Opens X) where
  imp U V := ⟨(U : Set X)ᶜ ∪ V ∪ M, isOpen_compl_union_of_isLocallyIndiscrete_compl M hM U V⟩
  isImplication := by
    refine Order.isImplication_iff_eq_top_of_le_and_trans.mpr ⟨fun U V hUV ↦ ?_, fun U V W ↦ ?_⟩
    · apply Opens.ext
      ext x
      simp only [Opens.coe_mk, Opens.coe_top, Set.mem_univ, iff_true, Set.mem_union,
        Set.mem_compl_iff]
      by_cases hx : x ∈ (U : Set X)
      · exact Or.inl (Or.inr (hUV hx))
      · exact Or.inl (Or.inl hx)
    · intro x ⟨hxUV, hxVW⟩
      simp only [Opens.coe_mk, Set.mem_union, Set.mem_compl_iff] at hxUV hxVW ⊢
      rcases hxUV with (hxU | hxV) | hxM
      · exact Or.inl (Or.inl hxU)
      · rcases hxVW with (hxV' | hxW) | hxM
        · exact False.elim (hxV' hxV)
        · exact Or.inl (Or.inr hxW)
        · exact Or.inr hxM
      · exact Or.inr hxM

/-- Definitional equality for `TopologicalSpace.Opens.wbiOfCore`. -/
theorem wbiOfCore_def (M : Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    wbiOfCore M hM =
      { imp := fun U V ↦
          ⟨(U : Set X)ᶜ ∪ V ∪ M, isOpen_compl_union_of_isLocallyIndiscrete_compl M hM U V⟩
        isImplication := (wbiOfCore M hM).isImplication } := rfl

@[simp, grind =]
theorem coe_wbiOfCore_imp (M : Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) (U V : Opens X) :
    ((wbiOfCore M hM).imp U V : Set X) = (U : Set X)ᶜ ∪ V ∪ M := rfl

@[simp, grind =]
theorem wbiOfCore_neg (M : Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) (U : Opens X) :
    ((wbiOfCore M hM).neg U : Set X) = (U : Set X)ᶜ ∪ M := by
  rw [Order.StrongAlgebra.neg_apply, coe_wbiOfCore_imp, Opens.coe_bot, Set.union_empty]

@[simp, grind =]
theorem wbiOfCore_neg_top (M : Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    (wbiOfCore M hM).neg ⊤ = M := by
  ext x
  simp

/-- Every implication `TopologicalSpace.Opens.wbiOfCore M hM` is weakly Boolean. -/
@[simp]
theorem isWeaklyBoolean_wbiOfCore (M : Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    (wbiOfCore M hM).IsWeaklyBoolean := by
  rw [Order.StrongAlgebra.isWeaklyBoolean_iff, Order.StrongAlgebra.isOpen_iff_le_imp_inf,
    Order.StrongAlgebra.isClosed_iff_imp_sup_sup_eq_top]
  refine ⟨fun A B x hxA ↦ ?_, fun A B ↦ Opens.ext ?_⟩
  · rw [← SetLike.mem_coe, coe_wbiOfCore_imp]
    by_cases hxB : x ∈ (B : Set X)
    · exact Or.inl (Or.inr ⟨hxA, hxB⟩)
    · exact Or.inl (Or.inl hxB)
  · ext x
    simp only [Opens.coe_sup, coe_wbiOfCore_imp, Set.mem_union, Set.mem_compl_iff, not_or,
      Opens.coe_top, Set.mem_univ, iff_true]
    by_cases hxA : x ∈ (A : Set X)
    · exact Or.inl (Or.inl (Or.inr hxA))
    · by_cases hxB : x ∈ (B : Set X)
      · exact Or.inr hxB
      · exact Or.inl (Or.inl (Or.inl ⟨hxA, hxB⟩))

/-- In any weakly Boolean strong algebra `S` on `Opens X`, the underlying set of `S.neg U` is
`(U : Set X)ᶜ ∪ S.neg ⊤`. -/
theorem coe_neg_eq_of_isWeaklyBoolean {S : Order.StrongAlgebra (Opens X)}
    (hS : S.IsWeaklyBoolean) (U : Opens X) :
    (S.neg U : Set X) = (U : Set X)ᶜ ∪ S.neg ⊤ := by
  obtain ⟨hinf, hsup⟩ := Set.Icc.isCompl_iff.mp (S.isCompl_icc_neg hS U)
  dsimp only at hinf hsup
  have hinfS : ((U : Set X) ∪ (S.neg ⊤ : Set X)) ∩ (S.neg U : Set X) = (S.neg ⊤ : Set X) := by
    simpa [Opens.coe_sup, Opens.coe_inf] using congrArg SetLike.coe hinf
  have hsupS : ((U : Set X) ∪ (S.neg ⊤ : Set X)) ∪ (S.neg U : Set X) = Set.univ := by
    simpa [Opens.coe_sup, Opens.coe_top] using congrArg SetLike.coe hsup
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_cases hxU : x ∈ (U : Set X)
    · have hmem : x ∈ ((U : Set X) ∪ (S.neg ⊤ : Set X)) ∩ (S.neg U : Set X) :=
        ⟨Or.inl hxU, hx⟩
      rw [hinfS] at hmem
      exact Or.inr hmem
    · exact Or.inl hxU
  · rcases hx with hxU | hxM
    · have huniv : x ∈ ((U : Set X) ∪ (S.neg ⊤ : Set X)) ∪ (S.neg U : Set X) := by
        rw [hsupS]; trivial
      rcases huniv with (hxU' | hxM) | hxN
      · exact False.elim (hxU hxU')
      · exact S.neg_top_le_neg U hxM
      · exact hxN
    · exact S.neg_top_le_neg U hxM

/-- For any weakly Boolean strong algebra `S` on `Opens X`, the complement `(S.neg ⊤ : Set X)ᶜ` of
its core is locally indiscrete. -/
theorem isLocallyIndiscrete_compl_neg_top {S : Order.StrongAlgebra (Opens X)}
    (hS : S.IsWeaklyBoolean) :
    TopologicalSpace.IsLocallyIndiscrete ↥((S.neg ⊤ : Set X)ᶜ) := by
  rw [← TopologicalSpace.forall_isOpen_isOpen_compl_union_iff_isLocallyIndiscrete_compl
    (S.neg ⊤).isOpen]
  intro U hU
  have heq : Uᶜ ∪ (S.neg ⊤ : Set X) = (S.neg ⟨U, hU⟩ : Set X) :=
    (coe_neg_eq_of_isWeaklyBoolean hS ⟨U, hU⟩).symm
  exact heq ▸ (S.neg ⟨U, hU⟩).isOpen

/-- In any weakly Boolean strong algebra `S` on `Opens X`, the implication has underlying set
`(U : Set X)ᶜ ∪ V ∪ S.neg ⊤`. -/
theorem coe_imp_eq_of_isWeaklyBoolean {S : Order.StrongAlgebra (Opens X)}
    (hS : S.IsWeaklyBoolean) (U V : Opens X) :
    (S.imp U V : Set X) = (U : Set X)ᶜ ∪ V ∪ S.neg ⊤ := by
  rw [S.imp_eq_neg_sup hS U V, Opens.coe_sup, coe_neg_eq_of_isWeaklyBoolean hS U]
  exact Set.union_right_comm _ _ _

/-- Every weakly Boolean strong algebra `S` on `Opens X` equals `wbiOfCore` applied to its core
`S.neg ⊤`. -/
theorem eq_wbiOfCore_neg_top {S : Order.StrongAlgebra (Opens X)} (hS : S.IsWeaklyBoolean) :
    S = wbiOfCore (S.neg ⊤) (isLocallyIndiscrete_compl_neg_top hS) := by
  ext U V x
  rw [coe_imp_eq_of_isWeaklyBoolean hS U V, coe_wbiOfCore_imp]

end CoreCharacterization

section Examples

variable {X : Type*} [TopologicalSpace X]

/-- The complement of `⟨Nᶜ, hN.isOpen_compl⟩` in `Opens X` is locally indiscrete whenever `N` is a
closed discrete subspace. -/
theorem isLocallyIndiscrete_compl_of_discrete {N : Set X} (hN : IsClosed N)
    (hDisc : DiscreteTopology ↥N) :
    TopologicalSpace.IsLocallyIndiscrete ↥((⟨Nᶜ, hN.isOpen_compl⟩ : Opens X) : Set X)ᶜ := by
  rw [Opens.coe_mk, compl_compl]
  exact TopologicalSpace.instIsLocallyIndiscreteOfDiscreteTopology

/-- A closed discrete subspace `N : Set X` induces a weakly Boolean implication on `Opens X` with
core `⟨Nᶜ, hN.isOpen_compl⟩`. -/
def wbiOfClosedDiscrete {N : Set X} (hN : IsClosed N) (hDisc : DiscreteTopology ↥N) :
    Order.StrongAlgebra (Opens X) :=
  wbiOfCore ⟨Nᶜ, hN.isOpen_compl⟩ (isLocallyIndiscrete_compl_of_discrete hN hDisc)

/-- Definitional equality for `TopologicalSpace.Opens.wbiOfClosedDiscrete`. -/
theorem wbiOfClosedDiscrete_def {N : Set X} (hN : IsClosed N) (hDisc : DiscreteTopology ↥N) :
    wbiOfClosedDiscrete hN hDisc =
      wbiOfCore ⟨Nᶜ, hN.isOpen_compl⟩ (isLocallyIndiscrete_compl_of_discrete hN hDisc) := rfl

@[simp, grind =]
theorem coe_wbiOfClosedDiscrete_imp {N : Set X} (hN : IsClosed N) (hDisc : DiscreteTopology ↥N)
    (U V : Opens X) :
    ((wbiOfClosedDiscrete hN hDisc).imp U V : Set X) = (U : Set X)ᶜ ∪ V ∪ Nᶜ := rfl

@[simp, grind =]
theorem wbiOfClosedDiscrete_neg {N : Set X} (hN : IsClosed N) (hDisc : DiscreteTopology ↥N)
    (U : Opens X) :
    ((wbiOfClosedDiscrete hN hDisc).neg U : Set X) = (U : Set X)ᶜ ∪ Nᶜ := by
  rw [wbiOfClosedDiscrete, wbiOfCore_neg]
  rfl

@[simp, grind =]
theorem wbiOfClosedDiscrete_neg_top {N : Set X} (hN : IsClosed N) (hDisc : DiscreteTopology ↥N) :
    (wbiOfClosedDiscrete hN hDisc).neg ⊤ = ⟨Nᶜ, hN.isOpen_compl⟩ := by
  rw [wbiOfClosedDiscrete, wbiOfCore_neg_top]

/-- Every implication `TopologicalSpace.Opens.wbiOfClosedDiscrete hN hDisc` is weakly Boolean. -/
@[simp]
theorem isWeaklyBoolean_wbiOfClosedDiscrete {N : Set X} (hN : IsClosed N)
    (hDisc : DiscreteTopology ↥N) :
    (wbiOfClosedDiscrete hN hDisc).IsWeaklyBoolean :=
  isWeaklyBoolean_wbiOfCore _ _

/-- In a `T₀` space `X`, the complement `(S.neg ⊤ : Set X)ᶜ` of the core of any weakly Boolean
strong algebra `S` on `Opens X` is closed and discrete. -/
theorem isClosed_and_discreteTopology_compl_neg_top_of_t0Space [T0Space X]
    {S : Order.StrongAlgebra (Opens X)} (hS : S.IsWeaklyBoolean) :
    IsClosed ((S.neg ⊤ : Set X)ᶜ) ∧ DiscreteTopology ↥((S.neg ⊤ : Set X)ᶜ) := by
  have _ : TopologicalSpace.IsLocallyIndiscrete ↥((S.neg ⊤ : Set X)ᶜ) :=
    isLocallyIndiscrete_compl_neg_top hS
  exact ⟨(S.neg ⊤).isOpen.isClosed_compl,
    TopologicalSpace.discreteTopology_of_isLocallyIndiscrete_t0Space _⟩

/-- In a `T₀` space `X`, every weakly Boolean strong algebra `S` on `Opens X` equals
`wbiOfClosedDiscrete` for the closed discrete subspace `(S.neg ⊤ : Set X)ᶜ`. -/
theorem eq_wbiOfClosedDiscrete_of_t0Space [T0Space X]
    {S : Order.StrongAlgebra (Opens X)} (hS : S.IsWeaklyBoolean) :
    S = wbiOfClosedDiscrete
      (isClosed_and_discreteTopology_compl_neg_top_of_t0Space hS).1
      (isClosed_and_discreteTopology_compl_neg_top_of_t0Space hS).2 := by
  ext U V x
  rw [coe_imp_eq_of_isWeaklyBoolean hS U V, coe_wbiOfClosedDiscrete_imp, compl_compl]

/-- In a `T₀` space `X`, every weakly Boolean strong algebra on `Opens X` arises from a closed
discrete subspace `N : Set X`. -/
theorem exists_eq_wbiOfClosedDiscrete_of_t0Space [T0Space X]
    {S : Order.StrongAlgebra (Opens X)} (hS : S.IsWeaklyBoolean) :
    ∃ (N : Set X) (hN : IsClosed N) (hDisc : DiscreteTopology ↥N),
      S = wbiOfClosedDiscrete hN hDisc :=
  ⟨(S.neg ⊤ : Set X)ᶜ, (isClosed_and_discreteTopology_compl_neg_top_of_t0Space hS).1,
    (isClosed_and_discreteTopology_compl_neg_top_of_t0Space hS).2,
    eq_wbiOfClosedDiscrete_of_t0Space hS⟩

/-- In a Hausdorff space `X`, any finite subset `N : Set X` induces a weakly Boolean implication
`U ↦ V ↦ Uᶜ ∪ V ∪ Nᶜ` on `Opens X` with core `⟨Nᶜ, ...⟩` and core complement `N`. -/
def wbiOfFiniteCompl [T2Space X] {N : Set X} (hN : N.Finite) :
    Order.StrongAlgebra (Opens X) :=
  wbiOfClosedDiscrete
    (TopologicalSpace.isClosed_and_discreteTopology_and_isLocallyIndiscrete_of_finite hN).1
    (TopologicalSpace.isClosed_and_discreteTopology_and_isLocallyIndiscrete_of_finite hN).2.1

/-- Definitional equality for `TopologicalSpace.Opens.wbiOfFiniteCompl`. -/
theorem wbiOfFiniteCompl_def [T2Space X] {N : Set X} (hN : N.Finite) :
    wbiOfFiniteCompl hN = wbiOfClosedDiscrete
      (TopologicalSpace.isClosed_and_discreteTopology_and_isLocallyIndiscrete_of_finite hN).1
      (TopologicalSpace.isClosed_and_discreteTopology_and_isLocallyIndiscrete_of_finite hN).2.1 :=
  rfl

@[simp, grind =]
theorem coe_wbiOfFiniteCompl_imp [T2Space X] {N : Set X} (hN : N.Finite) (U V : Opens X) :
    ((wbiOfFiniteCompl hN).imp U V : Set X) = (U : Set X)ᶜ ∪ V ∪ Nᶜ := rfl

@[simp, grind =]
theorem wbiOfFiniteCompl_neg [T2Space X] {N : Set X} (hN : N.Finite) (U : Opens X) :
    ((wbiOfFiniteCompl hN).neg U : Set X) = (U : Set X)ᶜ ∪ Nᶜ := by
  rw [wbiOfFiniteCompl, wbiOfClosedDiscrete_neg]

@[simp, grind =]
theorem wbiOfFiniteCompl_neg_top [T2Space X] {N : Set X} (hN : N.Finite) :
    (wbiOfFiniteCompl hN).neg ⊤ = ⟨Nᶜ, hN.isClosed.isOpen_compl⟩ := by
  rw [wbiOfFiniteCompl, wbiOfClosedDiscrete_neg_top]

/-- The complement of the core of `TopologicalSpace.Opens.wbiOfFiniteCompl hN` is `N`. -/
theorem compl_coe_wbiOfFiniteCompl_neg_top [T2Space X] {N : Set X} (hN : N.Finite) :
    ((wbiOfFiniteCompl hN).neg ⊤ : Set X)ᶜ = N := by
  rw [wbiOfFiniteCompl_neg_top, Opens.coe_mk, compl_compl]

/-- Every implication `TopologicalSpace.Opens.wbiOfFiniteCompl hN` is weakly Boolean. -/
@[simp]
theorem isWeaklyBoolean_wbiOfFiniteCompl [T2Space X] {N : Set X} (hN : N.Finite) :
    (wbiOfFiniteCompl hN).IsWeaklyBoolean :=
  isWeaklyBoolean_wbiOfClosedDiscrete _ _

end Examples

end TopologicalSpace.Opens

namespace StrongSpaceCat

/-- The *core* of a strong space `A` is the open set `A.alg.neg ⊤ : TopologicalSpace.Opens A.space`.
-/
def core (A : StrongSpaceCat.{u}) : TopologicalSpace.Opens A.space := A.alg.neg ⊤

/-- Definitional equality for `StrongSpaceCat.core`. -/
theorem core_def (A : StrongSpaceCat.{u}) : core A = A.alg.neg ⊤ := rfl

@[simp, grind =]
theorem core_trivial (X : TopCat.{u}) : (trivial X).core = ⊤ := rfl

@[simp, grind =]
theorem core_boolean (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X] :
    (boolean X).core = ⊥ := by
  rw [core_def, boolean_neg, compl_top]

/-- A strong space `A` is a *weakly Boolean space* (WBS) if its implication is weakly Boolean. -/
def IsWeaklyBooleanSpace (A : StrongSpaceCat.{u}) : Prop := A.alg.IsWeaklyBoolean

/-- Definitional equality for `StrongSpaceCat.IsWeaklyBooleanSpace`. -/
theorem isWeaklyBooleanSpace_def (A : StrongSpaceCat.{u}) :
    IsWeaklyBooleanSpace A = A.alg.IsWeaklyBoolean := rfl

@[simp, grind =]
theorem isWeaklyBooleanSpace_iff {A : StrongSpaceCat.{u}} :
    IsWeaklyBooleanSpace A ↔ A.alg.IsWeaklyBoolean := Iff.rfl

/-- `StrongSpaceCat.trivial X` is a weakly Boolean space. -/
theorem isWeaklyBooleanSpace_trivial (X : TopCat.{u}) : (trivial X).IsWeaklyBooleanSpace := by
  rw [isWeaklyBooleanSpace_iff, trivial_alg]
  exact Order.StrongAlgebra.isWeaklyBoolean_trivial _

/-- `StrongSpaceCat.boolean X` is a weakly Boolean space. -/
theorem isWeaklyBooleanSpace_boolean (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X] :
    (boolean X).IsWeaklyBooleanSpace := by
  rw [isWeaklyBooleanSpace_iff, boolean_alg]
  let _ : BooleanAlgebra (TopologicalSpace.Opens X) :=
    TopologicalSpace.Opens.booleanAlgebraOfLocallyIndiscrete X
  exact Order.StrongAlgebra.isWeaklyBoolean_ofBoolean (TopologicalSpace.Opens X)

/-- The weakly Boolean space over `X : TopCat` determined by an open core `M` with locally
indiscrete complement `↥((M : Set X)ᶜ)`. -/
def wbsOfCore (X : TopCat.{u}) (M : TopologicalSpace.Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) : StrongSpaceCat.{u} where
  space := X
  alg := TopologicalSpace.Opens.wbiOfCore M hM

/-- Definitional equality for `StrongSpaceCat.wbsOfCore`. -/
theorem wbsOfCore_def (X : TopCat.{u}) (M : TopologicalSpace.Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    wbsOfCore X M hM = ⟨X, TopologicalSpace.Opens.wbiOfCore M hM⟩ := rfl

/-- Underlying space of `StrongSpaceCat.wbsOfCore`. -/
theorem wbsOfCore_space (X : TopCat.{u}) (M : TopologicalSpace.Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    (wbsOfCore X M hM).space = X := rfl

@[simp, grind =]
theorem core_wbsOfCore (X : TopCat.{u}) (M : TopologicalSpace.Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    (wbsOfCore X M hM).core = M :=
  TopologicalSpace.Opens.wbiOfCore_neg_top M hM

/-- `StrongSpaceCat.wbsOfCore X M hM` is a weakly Boolean space. -/
theorem isWeaklyBooleanSpace_wbsOfCore (X : TopCat.{u}) (M : TopologicalSpace.Opens X)
    (hM : TopologicalSpace.IsLocallyIndiscrete ↥((M : Set X)ᶜ)) :
    (wbsOfCore X M hM).IsWeaklyBooleanSpace :=
  TopologicalSpace.Opens.isWeaklyBoolean_wbiOfCore M hM

/-- Every weakly Boolean space `A` equals `StrongSpaceCat.wbsOfCore` applied to its space and
core. -/
theorem eq_wbsOfCore_of_isWeaklyBooleanSpace {A : StrongSpaceCat.{u}}
    (hA : A.IsWeaklyBooleanSpace) :
    A = wbsOfCore A.space A.core (TopologicalSpace.Opens.isLocallyIndiscrete_compl_neg_top hA) := by
  obtain ⟨X, SA⟩ := A
  dsimp only [wbsOfCore, core]
  congr 1
  exact TopologicalSpace.Opens.eq_wbiOfCore_neg_top hA

/-- Two weakly Boolean spaces with equal underlying `TopCat` objects and transported cores are
equal. -/
theorem eq_of_isWeaklyBooleanSpace_of_core_eq {A B : StrongSpaceCat.{u}}
    (hA : A.IsWeaklyBooleanSpace) (hB : B.IsWeaklyBooleanSpace)
    (hsp : A.space = B.space) (hcore : hsp ▸ A.core = B.core) : A = B := by
  obtain ⟨X, SA⟩ := A
  obtain ⟨Y, SB⟩ := B
  dsimp only at hsp
  subst hsp
  dsimp only at hcore
  congr 1
  exact Order.StrongAlgebra.eq_of_isWeaklyBoolean_of_neg_top_eq hA hB hcore

/-- Two weakly Boolean spaces with the same underlying `TopCat` object are equal if and only if
their cores are equal. -/
theorem eq_iff_core_eq_of_space_eq {A B : StrongSpaceCat.{u}}
    (hA : A.IsWeaklyBooleanSpace) (hB : B.IsWeaklyBooleanSpace) (hsp : A.space = B.space) :
    A = B ↔ hsp ▸ A.core = B.core := by
  refine ⟨fun h ↦ ?_, eq_of_isWeaklyBooleanSpace_of_core_eq hA hB hsp⟩
  subst h
  rfl

/-- Two weakly Boolean spaces over the same space `X : TopCat` are equal if and only if their cores
are equal. -/
theorem mk_eq_mk_iff_core_eq {X : TopCat.{u}}
    {SA SB : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    (hA : SA.IsWeaklyBoolean) (hB : SB.IsWeaklyBoolean) :
    (⟨X, SA⟩ : StrongSpaceCat.{u}) = ⟨X, SB⟩ ↔
      (⟨X, SA⟩ : StrongSpaceCat.{u}).core = (⟨X, SB⟩ : StrongSpaceCat.{u}).core := by
  refine ⟨fun h ↦ ?_, fun hcore ↦ ?_⟩
  · have halg : SA = SB := eq_of_heq (StrongSpaceCat.mk.inj h).2
    rw [halg]
  · congr 1
    exact Order.StrongAlgebra.eq_of_isWeaklyBoolean_of_neg_top_eq hA hB hcore

/-- If a weakly Boolean space `A` has empty core `⊥`, then its underlying topological space is
locally indiscrete. -/
theorem isLocallyIndiscrete_of_core_eq_bot {A : StrongSpaceCat.{u}}
    (hA : A.IsWeaklyBooleanSpace) (hcore : A.core = ⊥) :
    TopologicalSpace.IsLocallyIndiscrete A.space := by
  have hsub : TopologicalSpace.IsLocallyIndiscrete ↥((A.core : Set A.space)ᶜ) :=
    TopologicalSpace.Opens.isLocallyIndiscrete_compl_neg_top hA
  have huniv : ((A.core : Set A.space)ᶜ) = Set.univ := by
    rw [hcore, TopologicalSpace.Opens.coe_bot, Set.compl_empty]
  have _ : TopologicalSpace.IsLocallyIndiscrete ↥(Set.univ : Set A.space) := huniv ▸ hsub
  rw [TopologicalSpace.isLocallyIndiscrete_iff_forall_isClosed_isOpen]
  intro K hK
  have hpre : IsOpen (((↑) : ↥(Set.univ : Set A.space) → A.space) ⁻¹' K) :=
    TopologicalSpace.IsLocallyIndiscrete.isOpen_of_isClosed (hK.preimage continuous_subtype_val)
  obtain ⟨U, hU, hUK⟩ := isOpen_induced_iff.mp hpre
  have heq : U = K := Set.ext fun x ↦ by
    simpa using congrArg (fun S ↦ (⟨x, Set.mem_univ x⟩ : ↥(Set.univ : Set A.space)) ∈ S) hUK
  exact heq ▸ hU

/-- A weakly Boolean space over a locally indiscrete space `X` with core `⊥` equals
`StrongSpaceCat.boolean X`. -/
theorem eq_boolean_of_core_eq_bot {A : StrongSpaceCat.{u}} (hA : A.IsWeaklyBooleanSpace)
    [TopologicalSpace.IsLocallyIndiscrete A.space] (hcore : A.core = ⊥) :
    A = boolean A.space :=
  eq_of_isWeaklyBooleanSpace_of_core_eq hA (isWeaklyBooleanSpace_boolean A.space) rfl
    (hcore.trans (core_boolean A.space).symm)

/-- A weakly Boolean space with core `⊤` equals `StrongSpaceCat.trivial A.space`. -/
theorem eq_trivial_of_core_eq_top {A : StrongSpaceCat.{u}} (hA : A.IsWeaklyBooleanSpace)
    (hcore : A.core = ⊤) : A = trivial A.space :=
  eq_of_isWeaklyBooleanSpace_of_core_eq hA (isWeaklyBooleanSpace_trivial A.space) rfl
    (hcore.trans (core_trivial A.space).symm)

/-- Over a locally indiscrete space `X : TopCat`, every open subset `N` defines a weakly Boolean
space with core `N`. -/
def wbsOfLocallyIndiscrete (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X]
    (N : TopologicalSpace.Opens X) : StrongSpaceCat.{u} :=
  wbsOfCore X N (TopologicalSpace.instIsLocallyIndiscreteSubtype (N : Set X)ᶜ)

/-- Definitional equality for `StrongSpaceCat.wbsOfLocallyIndiscrete`. -/
theorem wbsOfLocallyIndiscrete_def (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X]
    (N : TopologicalSpace.Opens X) :
    wbsOfLocallyIndiscrete X N =
      wbsOfCore X N (TopologicalSpace.instIsLocallyIndiscreteSubtype (N : Set X)ᶜ) := rfl

@[simp, grind =]
theorem core_wbsOfLocallyIndiscrete (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X]
    (N : TopologicalSpace.Opens X) : (wbsOfLocallyIndiscrete X N).core = N :=
  core_wbsOfCore X N _

/-- `StrongSpaceCat.wbsOfLocallyIndiscrete X N` is a weakly Boolean space. -/
theorem isWeaklyBooleanSpace_wbsOfLocallyIndiscrete (X : TopCat.{u})
    [TopologicalSpace.IsLocallyIndiscrete X] (N : TopologicalSpace.Opens X) :
    (wbsOfLocallyIndiscrete X N).IsWeaklyBooleanSpace :=
  isWeaklyBooleanSpace_wbsOfCore X N _

@[simp]
theorem wbsOfLocallyIndiscrete_bot (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X] :
    wbsOfLocallyIndiscrete X ⊥ = boolean X :=
  eq_of_isWeaklyBooleanSpace_of_core_eq (isWeaklyBooleanSpace_wbsOfLocallyIndiscrete X ⊥)
    (isWeaklyBooleanSpace_boolean X) rfl
    ((core_wbsOfLocallyIndiscrete X ⊥).trans (core_boolean X).symm)

@[simp]
theorem wbsOfLocallyIndiscrete_top (X : TopCat.{u}) [TopologicalSpace.IsLocallyIndiscrete X] :
    wbsOfLocallyIndiscrete X ⊤ = trivial X :=
  eq_trivial_of_core_eq_top (isWeaklyBooleanSpace_wbsOfLocallyIndiscrete X ⊤)
    (core_wbsOfLocallyIndiscrete X ⊤)

end StrongSpaceCat

namespace Topology

/-- A continuous map `f : C(X, Y)` between weakly Boolean strong spaces `(X, SX)` and `(Y, SY)` is
a strong space map if and only if `Opens.comap f (SY.neg ⊤) = SX.neg ⊤`. -/
theorem isStrongSpaceMap_iff_comap_neg_top_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {SX : Order.StrongAlgebra (TopologicalSpace.Opens X)}
    {SY : Order.StrongAlgebra (TopologicalSpace.Opens Y)}
    (hSX : SX.IsWeaklyBoolean) (hSY : SY.IsWeaklyBoolean) (f : C(X, Y)) :
    IsStrongSpaceMap SX SY f ↔
      TopologicalSpace.Opens.comap f (SY.neg ⊤) = SX.neg ⊤ := by
  refine ⟨fun hf ↦ ?_, fun hcore U V ↦ ?_⟩
  · simpa using hf.comap_neg ⊤
  · apply TopologicalSpace.Opens.ext
    have hcoreSet : f ⁻¹' (SY.neg ⊤ : Set Y) = (SX.neg ⊤ : Set X) :=
      congrArg SetLike.coe hcore
    rw [TopologicalSpace.Opens.coe_comap,
      TopologicalSpace.Opens.coe_imp_eq_of_isWeaklyBoolean hSY U V,
      TopologicalSpace.Opens.coe_imp_eq_of_isWeaklyBoolean hSX,
      Set.preimage_union, Set.preimage_union, Set.preimage_compl, hcoreSet,
      TopologicalSpace.Opens.coe_comap, TopologicalSpace.Opens.coe_comap]

end Topology

namespace StrongSpaceCat

/-- A morphism `f : A.space ⟶ B.space` in `TopCat` between weakly Boolean spaces `A` and `B`
defines a strong space map if and only if `Opens.comap f.hom B.core = A.core`. -/
theorem isStrongSpaceMap_iff_comap_core_eq {A B : StrongSpaceCat.{u}}
    (hA : A.IsWeaklyBooleanSpace) (hB : B.IsWeaklyBooleanSpace) (f : A.space ⟶ B.space) :
    Topology.IsStrongSpaceMap A.alg B.alg f.hom ↔
      TopologicalSpace.Opens.comap f.hom B.core = A.core :=
  Topology.isStrongSpaceMap_iff_comap_neg_top_eq hA hB f.hom

/-- Any morphism `f : A ⟶ B` between weakly Boolean spaces preserves cores under preimage. -/
theorem Hom.comap_core {A B : StrongSpaceCat.{u}} (hA : A.IsWeaklyBooleanSpace)
    (hB : B.IsWeaklyBooleanSpace) (f : A ⟶ B) :
    TopologicalSpace.Opens.comap f.base.hom B.core = A.core :=
  (isStrongSpaceMap_iff_comap_core_eq hA hB f.base).mp f.isStrong

/-- Construct a morphism `A ⟶ B` in `StrongSpaceCat` between weakly Boolean spaces from a
continuous map `f : A.space ⟶ B.space` satisfying `Opens.comap f.hom B.core = A.core`. -/
def Hom.ofComapCore {A B : StrongSpaceCat.{u}} (hA : A.IsWeaklyBooleanSpace)
    (hB : B.IsWeaklyBooleanSpace) (f : A.space ⟶ B.space)
    (hf : TopologicalSpace.Opens.comap f.hom B.core = A.core) : A ⟶ B where
  base := f
  isStrong := (isStrongSpaceMap_iff_comap_core_eq hA hB f).mpr hf

@[simp]
theorem Hom.ofComapCore_base {A B : StrongSpaceCat.{u}} (hA : A.IsWeaklyBooleanSpace)
    (hB : B.IsWeaklyBooleanSpace) (f : A.space ⟶ B.space)
    (hf : TopologicalSpace.Opens.comap f.hom B.core = A.core) :
    (Hom.ofComapCore hA hB f hf).base = f := rfl

/-- Any continuous map `f : X ⟶ Y` between locally indiscrete spaces induces a strong space
morphism `boolean X ⟶ boolean Y`. -/
def booleanHom {X Y : TopCat.{u}} [TopologicalSpace.IsLocallyIndiscrete X]
    [TopologicalSpace.IsLocallyIndiscrete Y] (f : X ⟶ Y) : boolean X ⟶ boolean Y :=
  Hom.ofComapCore (isWeaklyBooleanSpace_boolean X) (isWeaklyBooleanSpace_boolean Y) f
    (by
      have hx : (boolean X).core = ⊥ := core_boolean X
      have hy : (boolean Y).core = ⊥ := core_boolean Y
      rw [hx, hy]
      exact map_bot _)

@[simp]
theorem booleanHom_base {X Y : TopCat.{u}} [TopologicalSpace.IsLocallyIndiscrete X]
    [TopologicalSpace.IsLocallyIndiscrete Y] (f : X ⟶ Y) : (booleanHom f).base = f := rfl

/-- Any continuous map `f : X ⟶ Y` between locally indiscrete spaces pulls back a weakly Boolean
space `wbsOfLocallyIndiscrete Y N` to `wbsOfLocallyIndiscrete X (Opens.comap f.hom N)`. -/
def wbsOfLocallyIndiscreteHom {X Y : TopCat.{u}} [TopologicalSpace.IsLocallyIndiscrete X]
    [TopologicalSpace.IsLocallyIndiscrete Y] (f : X ⟶ Y) (N : TopologicalSpace.Opens Y) :
    wbsOfLocallyIndiscrete X (TopologicalSpace.Opens.comap f.hom N) ⟶
      wbsOfLocallyIndiscrete Y N :=
  Hom.ofComapCore (isWeaklyBooleanSpace_wbsOfLocallyIndiscrete X _)
    (isWeaklyBooleanSpace_wbsOfLocallyIndiscrete Y N) f
    (by
      have hx : (wbsOfLocallyIndiscrete X (TopologicalSpace.Opens.comap f.hom N)).core =
          TopologicalSpace.Opens.comap f.hom N :=
        core_wbsOfLocallyIndiscrete X _
      have hy : (wbsOfLocallyIndiscrete Y N).core = N := core_wbsOfLocallyIndiscrete Y N
      rw [hx, hy]
      rfl)

@[simp]
theorem wbsOfLocallyIndiscreteHom_base {X Y : TopCat.{u}} [TopologicalSpace.IsLocallyIndiscrete X]
    [TopologicalSpace.IsLocallyIndiscrete Y] (f : X ⟶ Y) (N : TopologicalSpace.Opens Y) :
    (wbsOfLocallyIndiscreteHom f N).base = f := rfl

end StrongSpaceCat

/-! ### Subsection 3.2: Preservation Under Open- and Closed-Irreducible Maps -/

namespace TopologicalSpace.Opens

section Localizable

variable {Y : Type*} [TopologicalSpace Y]

/-- A strong algebra `SY` on `Opens Y` is *open localizable* if `SY.imp U₁ V₁` and
`SY.imp U₂ V₂` agree on any open subset `Z ⊆ Y` whenever `U₁, U₂` and `V₁, V₂` agree on `Z`. -/
def IsOpenLocalizable (SY : Order.StrongAlgebra (Opens Y)) : Prop :=
  ∀ (Z : Set Y), IsOpen Z → ∀ U₁ V₁ U₂ V₂ : Opens Y,
    (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z → (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z →
      (SY.imp U₁ V₁ : Set Y) ∩ Z = (SY.imp U₂ V₂ : Set Y) ∩ Z

/-- Definitional equality for `TopologicalSpace.Opens.IsOpenLocalizable`. -/
theorem isOpenLocalizable_def (SY : Order.StrongAlgebra (Opens Y)) :
    IsOpenLocalizable SY = (∀ (Z : Set Y), IsOpen Z → ∀ U₁ V₁ U₂ V₂ : Opens Y,
      (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z → (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z →
        (SY.imp U₁ V₁ : Set Y) ∩ Z = (SY.imp U₂ V₂ : Set Y) ∩ Z) := rfl

@[grind =]
theorem isOpenLocalizable_iff {SY : Order.StrongAlgebra (Opens Y)} :
    IsOpenLocalizable SY ↔ ∀ (Z : Set Y), IsOpen Z → ∀ U₁ V₁ U₂ V₂ : Opens Y,
      (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z → (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z →
        (SY.imp U₁ V₁ : Set Y) ∩ Z = (SY.imp U₂ V₂ : Set Y) ∩ Z := Iff.rfl

/-- A strong algebra `SY` on `Opens Y` is *closed localizable* if `SY.imp U₁ V₁` and
`SY.imp U₂ V₂` agree on any closed subset `Z ⊆ Y` whenever `U₁, U₂` and `V₁, V₂` agree on `Z`. -/
def IsClosedLocalizable (SY : Order.StrongAlgebra (Opens Y)) : Prop :=
  ∀ (Z : Set Y), IsClosed Z → ∀ U₁ V₁ U₂ V₂ : Opens Y,
    (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z → (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z →
      (SY.imp U₁ V₁ : Set Y) ∩ Z = (SY.imp U₂ V₂ : Set Y) ∩ Z

/-- Definitional equality for `TopologicalSpace.Opens.IsClosedLocalizable`. -/
theorem isClosedLocalizable_def (SY : Order.StrongAlgebra (Opens Y)) :
    IsClosedLocalizable SY = (∀ (Z : Set Y), IsClosed Z → ∀ U₁ V₁ U₂ V₂ : Opens Y,
      (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z → (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z →
        (SY.imp U₁ V₁ : Set Y) ∩ Z = (SY.imp U₂ V₂ : Set Y) ∩ Z) := rfl

@[grind =]
theorem isClosedLocalizable_iff {SY : Order.StrongAlgebra (Opens Y)} :
    IsClosedLocalizable SY ↔ ∀ (Z : Set Y), IsClosed Z → ∀ U₁ V₁ U₂ V₂ : Opens Y,
      (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z → (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z →
        (SY.imp U₁ V₁ : Set Y) ∩ Z = (SY.imp U₂ V₂ : Set Y) ∩ Z := Iff.rfl

end Localizable

section PreservationHelpers

private lemma inter_subtype_eq_of_isStrongSpaceMap {Y : Type u} [TopologicalSpace Y]
    {SY : Order.StrongAlgebra (Opens Y)} {Z : Set Y}
    (hcont : Continuous (Subtype.val : ↥Z → Y))
    {SX : Order.StrongAlgebra (Opens ↥Z)}
    (hmap : Topology.IsStrongSpaceMap SX SY ⟨Subtype.val, hcont⟩)
    {U₁ V₁ U₂ V₂ : Opens Y}
    (hU : (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z)
    (hV : (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z) :
    (SY.imp U₁ V₁ : Set Y) ∩ Z = (SY.imp U₂ V₂ : Set Y) ∩ Z := by
  let j : C(↥Z, Y) := ⟨Subtype.val, hcont⟩
  have hcomap : ∀ A B : Opens Y,
      (A : Set Y) ∩ Z = (B : Set Y) ∩ Z → Opens.comap j A = Opens.comap j B := by
    intro A B hAB
    apply Opens.ext
    ext z
    have hz : z.1 ∈ (A : Set Y) ∩ Z ↔ z.1 ∈ (B : Set Y) ∩ Z := by rw [hAB]
    simpa [j, z.2] using hz
  have hImp : Opens.comap j (SY.imp U₁ V₁) = Opens.comap j (SY.imp U₂ V₂) := by
    rw [hmap U₁ V₁, hmap U₂ V₂, hcomap U₁ U₂ hU, hcomap V₁ V₂ hV]
  ext y
  refine ⟨fun ⟨hy, hyZ⟩ ↦ ⟨?_, hyZ⟩, fun ⟨hy, hyZ⟩ ↦ ⟨?_, hyZ⟩⟩
  · have hmem : (⟨y, hyZ⟩ : ↥Z) ∈ Opens.comap j (SY.imp U₁ V₁) := hy
    rw [hImp] at hmem
    exact hmem
  · have hmem : (⟨y, hyZ⟩ : ↥Z) ∈ Opens.comap j (SY.imp U₂ V₂) := hy
    rw [← hImp] at hmem
    exact hmem

private lemma inter_range_eq_of_comap_eq {X : Type v} {Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {A B : Opens Y}
    (h : Opens.comap f A = Opens.comap f B) :
    (A : Set Y) ∩ (f '' Set.univ) = (B : Set Y) ∩ (f '' Set.univ) := by
  have hpre : f ⁻¹' (A : Set Y) = f ⁻¹' (B : Set Y) := congrArg SetLike.coe h
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨hyA, x, -, rfl⟩
    exact ⟨(Set.ext_iff.mp hpre x).mp hyA, x, Set.mem_univ x, rfl⟩
  · rintro ⟨hyB, x, -, rfl⟩
    exact ⟨(Set.ext_iff.mp hpre x).mpr hyB, x, Set.mem_univ x, rfl⟩

private lemma comap_eq_of_inter_range_eq {X : Type v} {Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {A B : Opens Y}
    (h : (A : Set Y) ∩ (f '' Set.univ) = (B : Set Y) ∩ (f '' Set.univ)) :
    Opens.comap f A = Opens.comap f B := by
  apply Opens.ext
  ext x
  have hx : f x ∈ (A : Set Y) ∩ (f '' Set.univ) ↔ f x ∈ (B : Set Y) ∩ (f '' Set.univ) := by
    rw [h]
  simpa using hx

end PreservationHelpers

section OpenPreservation

private lemma inter_subset_imp_of_isOpen {Y : Type*} [TopologicalSpace Y]
    {SY : Order.StrongAlgebra (Opens Y)} (hSY : SY.IsOpen) {Z : Set Y} (hZ : IsOpen Z)
    {U₁ V₁ U₂ V₂ : Opens Y}
    (hU : (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z)
    (hV : (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z) :
    (SY.imp U₁ V₁ : Set Y) ∩ Z ⊆ (SY.imp U₂ V₂ : Set Y) ∩ Z := by
  let W : Opens Y := ⟨Z, hZ⟩
  have hle₁ : W ≤ SY.imp U₂ U₁ := hSY W U₂ U₁ fun y ⟨hyZ, hyU₂⟩ ↦ by
    have hy : y ∈ (U₂ : Set Y) ∩ Z := ⟨hyU₂, hyZ⟩
    exact (hU ▸ hy).1
  have hle₂ : W ≤ SY.imp V₁ V₂ := hSY W V₁ V₂ fun y ⟨hyZ, hyV₁⟩ ↦ by
    have hy : y ∈ (V₁ : Set Y) ∩ Z := ⟨hyV₁, hyZ⟩
    exact (hV ▸ hy).1
  intro y ⟨hy₁, hyZ⟩
  refine ⟨?_, hyZ⟩
  have hstep1 : y ∈ (SY.imp U₂ U₁ ⊓ SY.imp U₁ V₁ : Opens Y) := ⟨hle₁ hyZ, hy₁⟩
  exact SY.imp_trans U₂ V₁ V₂ ⟨SY.imp_trans U₂ U₁ V₁ hstep1, hle₂ hyZ⟩

private lemma isOpenLocalizable_of_isOpen {Y : Type*} [TopologicalSpace Y]
    {SY : Order.StrongAlgebra (Opens Y)} (hSY : SY.IsOpen) : IsOpenLocalizable SY :=
  fun _ hZ _ _ _ _ hU hV ↦ Set.Subset.antisymm
    (inter_subset_imp_of_isOpen hSY hZ hU hV)
    (inter_subset_imp_of_isOpen hSY hZ hU.symm hV.symm)

/-- Forward preservation theorem for open implications along open-irreducible maps (universe
polymorphic): if `SY` is open, then every open-irreducible map `f : X → Y` lifts `SY` to an open
implication `SX` on `Opens X` making `⟨f, hf.continuous⟩` a strong space map. -/
theorem isOpen_isStrongSpaceMap_transfer {Y : Type u} [TopologicalSpace Y]
    {SY : Order.StrongAlgebra (Opens Y)} (hSY : SY.IsOpen) :
    ∀ {X : Type v} [TopologicalSpace X] {f : X → Y} (hf : Topology.IsOpenIrreducibleMap f),
      ∃ SX : Order.StrongAlgebra (Opens X),
        SX.IsOpen ∧ Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩ := by
  intro X _ f hf
  let fcont : C(X, Y) := ⟨f, hf.continuous⟩
  let SX : Order.StrongAlgebra (Opens X) :=
    SY.transfer (IsOpenMap.opensShriek hf.isOpenMap) (Opens.comap fcont) (map_top _) (map_inf _)
  refine ⟨SX, ?_, fun U V ↦ ?_⟩
  · exact SY.isOpen_transfer_of_galoisConnection hSY (map_top _) (map_inf _)
      (IsOpenMap.galoisConnection_opensShriek_comap hf.continuous hf.isOpenMap)
      ((IsOpenMap.isOpenIrreducibleMap_iff_opensShriek_map_inf hf.continuous hf.isOpenMap).mp hf)
  · rw [Order.StrongAlgebra.transfer_imp]
    apply comap_eq_of_inter_range_eq
    refine isOpenLocalizable_of_isOpen hSY (f '' Set.univ) (hf.isOpenMap _ isOpen_univ)
      U V (IsOpenMap.opensShriek hf.isOpenMap (Opens.comap fcont U))
      (IsOpenMap.opensShriek hf.isOpenMap (Opens.comap fcont V)) ?_ ?_
    · exact inter_range_eq_of_comap_eq
        (IsOpenMap.comap_opensShriek_comap hf.continuous hf.isOpenMap U).symm
    · exact inter_range_eq_of_comap_eq
        (IsOpenMap.comap_opensShriek_comap hf.continuous hf.isOpenMap V).symm

/-- Five-way equivalence characterizing open implications on `Opens Y`: `SY.IsOpen` is equivalent
to open localizability and to pullback preservation along open embeddings or open-irreducible
maps. -/
theorem open_preservation_tfae (Y : Type u) [TopologicalSpace Y]
    (SY : Order.StrongAlgebra (Opens Y)) :
    List.TFAE
      [ ∀ (X : Type u) [TopologicalSpace X] (f : X → Y) (hf : Topology.IsOpenIrreducibleMap f),
          ∃ SX : Order.StrongAlgebra (Opens X),
            SX.IsOpen ∧ Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩
      , ∀ (X : Type u) [TopologicalSpace X] (f : X → Y) (hf : Topology.IsOpenIrreducibleMap f),
          ∃ SX : Order.StrongAlgebra (Opens X),
            Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩
      , ∀ (X : Type u) [TopologicalSpace X] (f : X → Y) (hf : _root_.Topology.IsOpenEmbedding f),
          ∃ SX : Order.StrongAlgebra (Opens X),
            Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩
      , IsOpenLocalizable SY
      , SY.IsOpen ] := by
  tfae_have 1 → 2 := fun h X _ f hf ↦ let ⟨SX, _, hmap⟩ := h X f hf; ⟨SX, hmap⟩
  tfae_have 2 → 3 := fun h X _ f hf ↦
    h X f (Topology.IsOpenEmbedding.isOpenIrreducibleMap hf)
  tfae_have 3 → 4 := by
    intro h Z hZ U₁ V₁ U₂ V₂ hU hV
    obtain ⟨SX, hmap⟩ := h (↥Z) Subtype.val hZ.isOpenEmbedding_subtypeVal
    exact inter_subtype_eq_of_isStrongSpaceMap hZ.isOpenEmbedding_subtypeVal.continuous hmap hU hV
  tfae_have 4 → 5 := by
    intro hloc
    rw [Order.StrongAlgebra.isOpen_iff_le_imp_inf]
    intro A B
    have heq := hloc (A : Set Y) A.isOpen B (A ⊓ B) B B rfl (by
      ext y
      simp only [Opens.coe_inf, Set.mem_inter_iff]
      exact ⟨fun ⟨⟨_, hyB⟩, hyA⟩ ↦ ⟨hyB, hyA⟩, fun ⟨hyB, hyA⟩ ↦ ⟨⟨hyA, hyB⟩, hyA⟩⟩)
    rw [SY.imp_self B, Opens.coe_top, Set.univ_inter] at heq
    intro y hyA
    have hy : y ∈ (SY.imp B (A ⊓ B) : Set Y) ∩ (A : Set Y) := heq.symm ▸ hyA
    exact hy.1
  tfae_have 5 → 1 := fun hSY X _ f hf ↦ isOpen_isStrongSpaceMap_transfer hSY hf
  tfae_finish

end OpenPreservation

section ClosedPreservation

private lemma inter_subset_imp_of_isClosed {Y : Type*} [TopologicalSpace Y]
    {SY : Order.StrongAlgebra (Opens Y)} (hSY : SY.IsClosed) {Z : Set Y} (hZ : IsClosed Z)
    {U₁ V₁ U₂ V₂ : Opens Y}
    (hU : (U₁ : Set Y) ∩ Z = (U₂ : Set Y) ∩ Z)
    (hV : (V₁ : Set Y) ∩ Z = (V₂ : Set Y) ∩ Z) :
    (SY.imp U₁ V₁ : Set Y) ∩ Z ⊆ (SY.imp U₂ V₂ : Set Y) ∩ Z := by
  let W : Opens Y := ⟨Zᶜ, hZ.isOpen_compl⟩
  have htop₁ : SY.imp U₂ U₁ ⊔ W = ⊤ := hSY U₂ U₁ W fun y hyU₂ ↦ by
    by_cases hyZ : y ∈ Z
    · exact Or.inl (hU ▸ show y ∈ (U₂ : Set Y) ∩ Z from ⟨hyU₂, hyZ⟩).1
    · exact Or.inr hyZ
  have htop₂ : SY.imp V₁ V₂ ⊔ W = ⊤ := hSY V₁ V₂ W fun y hyV₁ ↦ by
    by_cases hyZ : y ∈ Z
    · exact Or.inl (hV ▸ show y ∈ (V₁ : Set Y) ∩ Z from ⟨hyV₁, hyZ⟩).1
    · exact Or.inr hyZ
  intro y ⟨hy₁, hyZ⟩
  refine ⟨?_, hyZ⟩
  rcases show y ∈ SY.imp U₂ U₁ ⊔ W from htop₁.symm ▸ trivial with hyA | hyW
  · rcases show y ∈ SY.imp V₁ V₂ ⊔ W from htop₂.symm ▸ trivial with hyB | hyW
    · exact SY.imp_trans U₂ V₁ V₂ ⟨SY.imp_trans U₂ U₁ V₁ ⟨hyA, hy₁⟩, hyB⟩
    · exact False.elim (hyW hyZ)
  · exact False.elim (hyW hyZ)

private lemma isClosedLocalizable_of_isClosed {Y : Type*} [TopologicalSpace Y]
    {SY : Order.StrongAlgebra (Opens Y)} (hSY : SY.IsClosed) : IsClosedLocalizable SY :=
  fun _ hZ _ _ _ _ hU hV ↦ Set.Subset.antisymm
    (inter_subset_imp_of_isClosed hSY hZ hU hV)
    (inter_subset_imp_of_isClosed hSY hZ hU.symm hV.symm)

/-- Forward preservation theorem for closed implications along closed-irreducible maps (universe
polymorphic): if `SY` is closed, then every closed-irreducible map `f : X → Y` lifts `SY` to a
closed implication `SX` on `Opens X` making `⟨f, hf.continuous⟩` a strong space map. -/
theorem isClosed_isStrongSpaceMap_transfer {Y : Type u} [TopologicalSpace Y]
    {SY : Order.StrongAlgebra (Opens Y)} (hSY : SY.IsClosed) :
    ∀ {X : Type v} [TopologicalSpace X] {f : X → Y} (hf : Topology.IsClosedIrreducibleMap f),
      ∃ SX : Order.StrongAlgebra (Opens X),
        SX.IsClosed ∧ Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩ := by
  intro X _ f hf
  let fcont : C(X, Y) := ⟨f, hf.continuous⟩
  let SX : Order.StrongAlgebra (Opens X) :=
    SY.transfer (IsClosedMap.opensStar hf.isClosedMap) (Opens.comap fcont) (map_top _) (map_inf _)
  refine ⟨SX, ?_, fun U V ↦ ?_⟩
  · exact SY.isClosed_transfer_of_galoisConnection hSY (map_top _) (map_inf _)
      (IsClosedMap.galoisConnection_comap_opensStar hf.continuous hf.isClosedMap)
      ((IsClosedMap.isClosedIrreducibleMap_iff_opensStar_map_sup hf.continuous hf.isClosedMap).mp
        hf)
  · rw [Order.StrongAlgebra.transfer_imp]
    apply comap_eq_of_inter_range_eq
    refine isClosedLocalizable_of_isClosed hSY (f '' Set.univ) (hf.isClosedMap _ isClosed_univ)
      U V (IsClosedMap.opensStar hf.isClosedMap (Opens.comap fcont U))
      (IsClosedMap.opensStar hf.isClosedMap (Opens.comap fcont V)) ?_ ?_
    · exact inter_range_eq_of_comap_eq
        (IsClosedMap.comap_opensStar_comap hf.continuous hf.isClosedMap U).symm
    · exact inter_range_eq_of_comap_eq
        (IsClosedMap.comap_opensStar_comap hf.continuous hf.isClosedMap V).symm

/-- Five-way equivalence characterizing closed implications on `Opens Y`: `SY.IsClosed` is
equivalent to closed localizability and to pullback preservation along closed embeddings or
closed-irreducible maps. -/
theorem closed_preservation_tfae (Y : Type u) [TopologicalSpace Y]
    (SY : Order.StrongAlgebra (Opens Y)) :
    List.TFAE
      [ ∀ (X : Type u) [TopologicalSpace X] (f : X → Y) (hf : Topology.IsClosedIrreducibleMap f),
          ∃ SX : Order.StrongAlgebra (Opens X),
            SX.IsClosed ∧ Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩
      , ∀ (X : Type u) [TopologicalSpace X] (f : X → Y) (hf : Topology.IsClosedIrreducibleMap f),
          ∃ SX : Order.StrongAlgebra (Opens X),
            Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩
      , ∀ (X : Type u) [TopologicalSpace X] (f : X → Y) (hf : _root_.Topology.IsClosedEmbedding f),
          ∃ SX : Order.StrongAlgebra (Opens X),
            Topology.IsStrongSpaceMap SX SY ⟨f, hf.continuous⟩
      , IsClosedLocalizable SY
      , SY.IsClosed ] := by
  tfae_have 1 → 2 := fun h X _ f hf ↦ let ⟨SX, _, hmap⟩ := h X f hf; ⟨SX, hmap⟩
  tfae_have 2 → 3 := fun h X _ f hf ↦
    h X f (Topology.IsClosedEmbedding.isClosedIrreducibleMap hf)
  tfae_have 3 → 4 := by
    intro h Z hZ U₁ V₁ U₂ V₂ hU hV
    obtain ⟨SX, hmap⟩ := h (↥Z) Subtype.val hZ.isClosedEmbedding_subtypeVal
    exact inter_subtype_eq_of_isStrongSpaceMap hZ.isClosedEmbedding_subtypeVal.continuous hmap hU hV
  tfae_have 4 → 5 := by
    intro hloc
    rw [Order.StrongAlgebra.isClosed_iff_imp_sup_sup_eq_top]
    intro A B
    have heq := hloc ((B : Set Y)ᶜ) B.isOpen.isClosed_compl (A ⊔ B) A A A
      (by
        ext y
        simp only [Opens.coe_sup, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
        tauto)
      rfl
    rw [SY.imp_self A, Opens.coe_top, Set.univ_inter] at heq
    apply Opens.ext
    ext y
    simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]
    by_cases hyB : y ∈ (B : Set Y)
    · exact Or.inr hyB
    · have hy : y ∈ (SY.imp (A ⊔ B) A : Set Y) ∩ (B : Set Y)ᶜ := heq.symm ▸ hyB
      exact Or.inl hy.1
  tfae_have 5 → 1 := fun hSY X _ f hf ↦ isClosed_isStrongSpaceMap_transfer hSY hf
  tfae_finish

end ClosedPreservation

end TopologicalSpace.Opens

end Papers.arxiv_2405_04625
