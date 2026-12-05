module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Alvarez Avendaño, Breitner
   Ocampo, Pedro Rizzo, "El Teorema de Gelfand Naimark desde una perspectiva Categ\'orica The
   Gelfand--Naimark Theorem from a Categorical Perspective", arXiv:2409.15681,
   https://arxiv.org/abs/2409.15681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Topology.Category.CompHaus.Basic

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Categorical Gelfand--Naimark Theorem

This module formalizes the categorical Gelfand--Naimark duality between compact Hausdorff
topological spaces and commutative unital complex $C^*$-algebras under standard Lean axioms.

We define the category `CommCStarAlg` of commutative unital complex $C^*$-algebras and unital
$*$-algebra homomorphisms, characterize the isomorphisms in both `CompHaus` and `CommCStarAlg`
(showing that isomorphisms in `CommCStarAlg` are isometric unital $*$-isomorphisms), construct
the contravariant spectrum functor `specFunctor` and continuous-function functor
`continuousMapFunctor`, establish the natural isomorphisms implementing the Gelfand transform and
point-evaluation homeomorphism, and assemble the equivalence `CompHausᵒᵖ ≌ CommCStarAlg` together
with the representation corollary and concrete witnesses on `Circle` and `Fin 2 → ℂ`.

## Main declarations

* `CommCStarAlg`, `CommCStarAlg.of`: the category of commutative unital complex $C^*$-algebras
  and unital $*$-homomorphisms.
* `compHausIsoEquivHomeomorph`, `commCStarAlgIsoEquivStarAlgEquiv`, `commCStarAlg_iso_isometry`,
  `commCStarAlgIsoEquivIsometricStarAlgEquiv`: characterizations of isomorphisms in `CompHaus`
  and `CommCStarAlg`.
* `specFunctor`, `continuousMapFunctor`: the dual functors between `CommCStarAlg` and
  `CompHausᵒᵖ`.
* `gelfandTransformNatIso`, `evalHomeoNatIso`, `evalHomeoOpNatIso`: the natural isomorphisms
  realizing the Gelfand transform and point evaluation.
* `gelfandNaimarkEquivalence`: the categorical equivalence `CompHausᵒᵖ ≌ CommCStarAlg`.
* `exists_compHaus_commCStarAlg_iso`, `exists_compHaus_starAlgEquiv_continuousMap`: representation
  of every commutative unital $C^*$-algebra as $C(X, \mathbb{C})$ for a compact Hausdorff space
  $X$.

## Source correspondence

* `main.tex` Section 5 (`\label{TGN}`, lines 697--896):
  `\label{def-functor}` (`specFunctor`, `continuousMapFunctor`),
  Remark on isomorphisms (`compHausIsoEquivHomeomorph`, `commCStarAlgIsoEquivStarAlgEquiv`,
  `commCStarAlg_iso_isometry`, `commCStarAlgIsoEquivIsometricStarAlgEquiv`),
  `\label{GGN}` (`gelfandTransformNatIso`, `evalHomeoNatIso`, `evalHomeoOpNatIso`,
  `gelfandNaimarkEquivalence`, `exists_compHaus_commCStarAlg_iso`,
  `exists_compHaus_starAlgEquiv_continuousMap`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_15681

open CategoryTheory Opposite WeakDual

universe u

noncomputable section

/-- The category of commutative unital complex $C^*$-algebras, whose objects are types `Carrier`
equipped with a `CommCStarAlgebra` instance and whose morphisms are unital $*$-algebra
homomorphisms over $\mathbb{C}$. -/
structure CommCStarAlg : Type (u + 1) where
  /-- The underlying carrier type of the commutative unital $C^*$-algebra. -/
  Carrier : Type u
  [commCStarAlgebra : CommCStarAlgebra Carrier]

attribute [instance] CommCStarAlg.commCStarAlgebra

namespace CommCStarAlg

/-- View an object of `CommCStarAlg` as its underlying carrier type. -/
instance : CoeSort CommCStarAlg.{u} (Type u) :=
  ⟨CommCStarAlg.Carrier⟩

/-- Construct an object of `CommCStarAlg` from a type equipped with `CommCStarAlgebra`. -/
abbrev of (A : Type u) [CommCStarAlgebra A] : CommCStarAlg.{u} :=
  ⟨A⟩

/-- Coercing `CommCStarAlg.of A` to a type recovers `A` definitionally. -/
@[simp]
lemma coe_of (A : Type u) [CommCStarAlgebra A] : (of A : Type u) = A :=
  rfl

/-- Default inhabitant of `CommCStarAlg`, given by continuous complex functions on the default
compact Hausdorff space. -/
instance : Inhabited CommCStarAlg.{u} :=
  ⟨of C((default : CompHaus.{u}), ℂ)⟩

/-- Category structure on `CommCStarAlg` with unital $*$-algebra homomorphisms over `ℂ` as
morphisms. -/
instance : Category.{u, u + 1} CommCStarAlg.{u} where
  Hom A B := A →⋆ₐ[ℂ] B
  id A := StarAlgHom.id ℂ A
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Coerce morphisms in `CommCStarAlg` to functions between the underlying $C^*$-algebras. -/
instance {A B : CommCStarAlg.{u}} : CoeFun (A ⟶ B) (fun _ => A → B) :=
  ⟨fun (f : A →⋆ₐ[ℂ] B) => (f : A → B)⟩

/-- Extensionality for morphisms in `CommCStarAlg`. -/
@[ext]
lemma hom_ext {A B : CommCStarAlg.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  StarAlgHom.ext h

/-- Applying the identity morphism in `CommCStarAlg` leaves every element unchanged. -/
@[simp]
lemma id_apply (A : CommCStarAlg.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a :=
  rfl

/-- Applying a composite morphism `f ≫ g` in `CommCStarAlg` applies `f` followed by `g`. -/
@[simp]
lemma comp_apply {A B C : CommCStarAlg.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) :=
  rfl

/-- Applying the inverse then forward map of an isomorphism in `CommCStarAlg` yields the
original element. -/
@[simp]
lemma iso_hom_inv_apply {A B : CommCStarAlg.{u}} (f : A ≅ B) (b : B) :
    f.hom (f.inv b) = b := by
  change (f.inv ≫ f.hom) b = b
  simp

/-- Applying the forward then inverse map of an isomorphism in `CommCStarAlg` yields the
original element. -/
@[simp]
lemma iso_inv_hom_apply {A B : CommCStarAlg.{u}} (f : A ≅ B) (a : A) :
    f.inv (f.hom a) = a := by
  change (f.hom ≫ f.inv) a = a
  simp

end CommCStarAlg

/-- Isomorphisms in `CompHaus` correspond canonically to homeomorphisms between the underlying
compact Hausdorff spaces. -/
def compHausIsoEquivHomeomorph {X Y : CompHaus.{u}} : (X ≅ Y) ≃ (X ≃ₜ Y) :=
  CompHausLike.isoEquivHomeo

/-- Applying `compHausIsoEquivHomeomorph` yields `CompHausLike.homeoOfIso`. -/
@[simp]
theorem compHausIsoEquivHomeomorph_apply {X Y : CompHaus.{u}} (f : X ≅ Y) :
    compHausIsoEquivHomeomorph f = CompHausLike.homeoOfIso f :=
  rfl

/-- Applying `compHausIsoEquivHomeomorph.symm` yields `CompHausLike.isoOfHomeo`. -/
@[simp]
theorem compHausIsoEquivHomeomorph_symm_apply {X Y : CompHaus.{u}} (e : X ≃ₜ Y) :
    compHausIsoEquivHomeomorph.symm e = CompHausLike.isoOfHomeo e :=
  rfl

/-- Isomorphisms in `CommCStarAlg` correspond canonically to unital $*$-algebra isomorphisms. -/
def commCStarAlgIsoEquivStarAlgEquiv {A B : CommCStarAlg.{u}} :
    (A ≅ B) ≃ (A ≃⋆ₐ[ℂ] B) where
  toFun f := StarAlgEquiv.ofStarAlgHom f.hom f.inv f.hom_inv_id f.inv_hom_id
  invFun e :=
    { hom := e.toStarAlgHom
      inv := e.symm.toStarAlgHom
      hom_inv_id := StarAlgHom.ext fun x => e.symm_apply_apply x
      inv_hom_id := StarAlgHom.ext fun x => e.apply_symm_apply x }
  left_inv f := by ext x; rfl
  right_inv e := by ext x; rfl

/-- Applying `commCStarAlgIsoEquivStarAlgEquiv f` evaluates via `f.hom`. -/
@[simp]
theorem commCStarAlgIsoEquivStarAlgEquiv_apply {A B : CommCStarAlg.{u}} (f : A ≅ B) (a : A) :
    commCStarAlgIsoEquivStarAlgEquiv f a = f.hom a :=
  rfl

/-- Applying the inverse of `commCStarAlgIsoEquivStarAlgEquiv f` evaluates via `f.inv`. -/
@[simp]
theorem commCStarAlgIsoEquivStarAlgEquiv_symm_apply_fun {A B : CommCStarAlg.{u}}
    (f : A ≅ B) (b : B) :
    (commCStarAlgIsoEquivStarAlgEquiv f).symm b = f.inv b :=
  rfl

/-- The forward morphism of `commCStarAlgIsoEquivStarAlgEquiv.symm e` is `e.toStarAlgHom`. -/
@[simp]
theorem commCStarAlgIsoEquivStarAlgEquiv_symm_hom {A B : CommCStarAlg.{u}} (e : A ≃⋆ₐ[ℂ] B) :
    (commCStarAlgIsoEquivStarAlgEquiv.symm e).hom = e.toStarAlgHom :=
  rfl

/-- The inverse morphism of `commCStarAlgIsoEquivStarAlgEquiv.symm e` is `e.symm.toStarAlgHom`. -/
@[simp]
theorem commCStarAlgIsoEquivStarAlgEquiv_symm_inv {A B : CommCStarAlg.{u}} (e : A ≃⋆ₐ[ℂ] B) :
    (commCStarAlgIsoEquivStarAlgEquiv.symm e).inv = e.symm.toStarAlgHom :=
  rfl

/-- Every isomorphism in `CommCStarAlg` is an isometry. -/
theorem commCStarAlg_iso_isometry {A B : CommCStarAlg.{u}} (f : A ≅ B) :
    Isometry f.hom := by
  refine NonUnitalStarAlgHom.isometry (F := A →⋆ₐ[ℂ] B) f.hom ?_
  intro x y hxy
  have h := congrArg (fun z => f.inv z) hxy
  simpa using h

/-- Isomorphisms in `CommCStarAlg` are equivalently isometric unital $*$-algebra isomorphisms. -/
def commCStarAlgIsoEquivIsometricStarAlgEquiv {A B : CommCStarAlg.{u}} :
    (A ≅ B) ≃ {e : A ≃⋆ₐ[ℂ] B // Isometry e} where
  toFun f := ⟨commCStarAlgIsoEquivStarAlgEquiv f, commCStarAlg_iso_isometry f⟩
  invFun e := commCStarAlgIsoEquivStarAlgEquiv.symm e.1
  left_inv f := commCStarAlgIsoEquivStarAlgEquiv.left_inv f
  right_inv e := Subtype.ext (commCStarAlgIsoEquivStarAlgEquiv.right_inv e.1)

/-- The underlying $*$-isomorphism of `commCStarAlgIsoEquivIsometricStarAlgEquiv f` is
`commCStarAlgIsoEquivStarAlgEquiv f`. -/
@[simp]
theorem commCStarAlgIsoEquivIsometricStarAlgEquiv_apply {A B : CommCStarAlg.{u}} (f : A ≅ B) :
    (commCStarAlgIsoEquivIsometricStarAlgEquiv f).1 = commCStarAlgIsoEquivStarAlgEquiv f :=
  rfl

/-- Applying `commCStarAlgIsoEquivIsometricStarAlgEquiv.symm` forgets the isometry proof. -/
@[simp]
theorem commCStarAlgIsoEquivIsometricStarAlgEquiv_symm_apply {A B : CommCStarAlg.{u}}
    (e : {e : A ≃⋆ₐ[ℂ] B // Isometry e}) :
    commCStarAlgIsoEquivIsometricStarAlgEquiv.symm e =
      commCStarAlgIsoEquivStarAlgEquiv.symm e.1 :=
  rfl

/-- The spectrum functor from `CommCStarAlg` to `CompHausᵒᵖ`, sending a commutative unital
complex $C^*$-algebra `A` to its character space `WeakDual.characterSpace ℂ A` and a unital
$*$-homomorphism `φ` to precomposition with `φ`. -/
def specFunctor : CommCStarAlg.{u} ⥤ CompHaus.{u}ᵒᵖ where
  obj A := Opposite.op (CompHaus.of (WeakDual.characterSpace ℂ A))
  map φ := (CompHausLike.ofHom _ (WeakDual.CharacterSpace.compContinuousMap φ)).op
  map_id A := by
    apply Quiver.Hom.unop_inj
    change CompHausLike.ofHom _ (WeakDual.CharacterSpace.compContinuousMap (StarAlgHom.id ℂ A)) =
      𝟙 (CompHaus.of (WeakDual.characterSpace ℂ A))
    rw [WeakDual.CharacterSpace.compContinuousMap_id]
    rfl
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    change CompHausLike.ofHom _ (WeakDual.CharacterSpace.compContinuousMap (g.comp f)) =
      CompHausLike.ofHom _ (WeakDual.CharacterSpace.compContinuousMap g) ≫
        CompHausLike.ofHom _ (WeakDual.CharacterSpace.compContinuousMap f)
    rw [WeakDual.CharacterSpace.compContinuousMap_comp, CompHausLike.ofHom_comp]

/-- Action of `specFunctor` on objects. -/
@[simp]
theorem specFunctor_obj (A : CommCStarAlg.{u}) :
    specFunctor.obj A = Opposite.op (CompHaus.of (WeakDual.characterSpace ℂ A)) :=
  rfl

/-- Action of `specFunctor` on morphisms. -/
@[simp]
theorem specFunctor_map {A B : CommCStarAlg.{u}} (φ : A ⟶ B) :
    specFunctor.map φ = (CompHausLike.ofHom _ (WeakDual.CharacterSpace.compContinuousMap φ)).op :=
  rfl

/-- The continuous-function functor from `CompHausᵒᵖ` to `CommCStarAlg`, sending a compact
Hausdorff space `X` to the commutative unital $C^*$-algebra `C(X, ℂ)` and a continuous map `f`
to precomposition with `f`. -/
def continuousMapFunctor : CompHaus.{u}ᵒᵖ ⥤ CommCStarAlg.{u} where
  obj X := CommCStarAlg.of C(X.unop, ℂ)
  map f := ContinuousMap.compStarAlgHom' ℂ ℂ f.unop.hom.hom
  map_id _ := StarAlgHom.ext fun _ => rfl
  map_comp _ _ := StarAlgHom.ext fun _ => rfl

/-- Action of `continuousMapFunctor` on objects. -/
@[simp]
theorem continuousMapFunctor_obj (X : CompHaus.{u}ᵒᵖ) :
    continuousMapFunctor.obj X = CommCStarAlg.of C(X.unop, ℂ) :=
  rfl

/-- Action of `continuousMapFunctor` on morphisms. -/
@[simp]
theorem continuousMapFunctor_map {X Y : CompHaus.{u}ᵒᵖ} (f : X ⟶ Y) :
    continuousMapFunctor.map f = ContinuousMap.compStarAlgHom' ℂ ℂ f.unop.hom.hom :=
  rfl

/-- The Gelfand transform as a natural isomorphism from the identity functor on `CommCStarAlg`
to `specFunctor ⋙ continuousMapFunctor`. -/
def gelfandTransformNatIso :
    𝟭 CommCStarAlg.{u} ≅ specFunctor ⋙ continuousMapFunctor :=
  NatIso.ofComponents
    (fun A =>
      { hom := (gelfandStarTransform A).toStarAlgHom
        inv := (gelfandStarTransform A).symm.toStarAlgHom
        hom_inv_id := StarAlgHom.ext fun a =>
          (gelfandStarTransform A).symm_apply_apply a
        inv_hom_id := StarAlgHom.ext fun f =>
          (gelfandStarTransform A).apply_symm_apply f })
    (fun φ =>
      StarAlgHom.ext fun a =>
        congrArg (fun k => k a) (gelfandStarTransform_naturality φ))

/-- Forward component of `gelfandTransformNatIso` at `A`. -/
@[simp]
theorem gelfandTransformNatIso_hom_app (A : CommCStarAlg.{u}) :
    gelfandTransformNatIso.hom.app A = (gelfandStarTransform A).toStarAlgHom :=
  rfl

/-- Inverse component of `gelfandTransformNatIso` at `A`. -/
@[simp]
theorem gelfandTransformNatIso_inv_app (A : CommCStarAlg.{u}) :
    gelfandTransformNatIso.inv.app A = (gelfandStarTransform A).symm.toStarAlgHom :=
  rfl

/-- Point evaluation as a natural isomorphism in `CompHaus` between the identity functor and the
double-dual functor `continuousMapFunctor.rightOp ⋙ specFunctor.leftOp`. -/
def evalHomeoNatIso :
    𝟭 CompHaus.{u} ≅ continuousMapFunctor.rightOp ⋙ specFunctor.leftOp :=
  NatIso.ofComponents
    (fun X => CompHausLike.isoOfHomeo (WeakDual.CharacterSpace.homeoEval X ℂ))
    (fun f => by
      ext x
      exact DFunLike.congr_fun
        (WeakDual.CharacterSpace.homeoEval_naturality (𝕜 := ℂ) f.hom.hom) x)

/-- Forward component of `evalHomeoNatIso` at `X`. -/
@[simp]
theorem evalHomeoNatIso_hom_app (X : CompHaus.{u}) :
    evalHomeoNatIso.hom.app X =
      (CompHausLike.isoOfHomeo (WeakDual.CharacterSpace.homeoEval X ℂ)).hom :=
  rfl

/-- Inverse component of `evalHomeoNatIso` at `X`. -/
@[simp]
theorem evalHomeoNatIso_inv_app (X : CompHaus.{u}) :
    evalHomeoNatIso.inv.app X =
      (CompHausLike.isoOfHomeo (WeakDual.CharacterSpace.homeoEval X ℂ)).inv :=
  rfl

/-- Point evaluation as a natural isomorphism in `CompHausᵒᵖ` from
`continuousMapFunctor ⋙ specFunctor` to the identity functor. -/
def evalHomeoOpNatIso :
    continuousMapFunctor ⋙ specFunctor ≅ 𝟭 CompHaus.{u}ᵒᵖ :=
  NatIso.ofComponents
    (fun X => (CompHausLike.isoOfHomeo (WeakDual.CharacterSpace.homeoEval X.unop ℂ)).op)
    (fun f => by
      apply Quiver.Hom.unop_inj
      ext y
      exact (DFunLike.congr_fun
        (WeakDual.CharacterSpace.homeoEval_naturality (𝕜 := ℂ) f.unop.hom.hom) y).symm)

/-- Forward component of `evalHomeoOpNatIso` at `X`. -/
@[simp]
theorem evalHomeoOpNatIso_hom_app (X : CompHaus.{u}ᵒᵖ) :
    evalHomeoOpNatIso.hom.app X =
      (CompHausLike.isoOfHomeo (WeakDual.CharacterSpace.homeoEval X.unop ℂ)).hom.op :=
  rfl

/-- Inverse component of `evalHomeoOpNatIso` at `X`. -/
@[simp]
theorem evalHomeoOpNatIso_inv_app (X : CompHaus.{u}ᵒᵖ) :
    evalHomeoOpNatIso.inv.app X =
      (CompHausLike.isoOfHomeo (WeakDual.CharacterSpace.homeoEval X.unop ℂ)).inv.op :=
  rfl

/-- The categorical Gelfand--Naimark equivalence between `CompHausᵒᵖ` and `CommCStarAlg`. -/
def gelfandNaimarkEquivalence : CategoryTheory.Equivalence CompHaus.{u}ᵒᵖ CommCStarAlg.{u} where
  functor := continuousMapFunctor
  inverse := specFunctor
  unitIso := evalHomeoOpNatIso.symm
  counitIso := gelfandTransformNatIso.symm
  functor_unitIso_comp X := by
    ext f
    apply (gelfandStarTransform C(X.unop, ℂ)).injective
    let g : C(WeakDual.characterSpace ℂ C(X.unop, ℂ), ℂ) :=
      continuousMapFunctor.map (evalHomeoOpNatIso.inv.app X) f
    have h1 : (gelfandStarTransform C(X.unop, ℂ))
        ((gelfandStarTransform C(X.unop, ℂ)).symm g) = g :=
      (gelfandStarTransform C(X.unop, ℂ)).apply_symm_apply g
    have h2 : g = (gelfandStarTransform C(X.unop, ℂ)) f := by
      ext φ
      have hev : WeakDual.CharacterSpace.homeoEval X.unop ℂ
          ((WeakDual.CharacterSpace.homeoEval X.unop ℂ).symm φ) = φ :=
        (WeakDual.CharacterSpace.homeoEval X.unop ℂ).apply_symm_apply φ
      exact congrArg (fun ψ : WeakDual.characterSpace ℂ C(X.unop, ℂ) => ψ f) hev
    exact h1.trans h2

/-- The forward functor of `gelfandNaimarkEquivalence` is `continuousMapFunctor`. -/
@[simp]
theorem gelfandNaimarkEquivalence_functor :
    gelfandNaimarkEquivalence.{u}.functor = continuousMapFunctor.{u} :=
  rfl

/-- The inverse functor of `gelfandNaimarkEquivalence` is `specFunctor`. -/
@[simp]
theorem gelfandNaimarkEquivalence_inverse :
    gelfandNaimarkEquivalence.{u}.inverse = specFunctor.{u} :=
  rfl

/-- The unit isomorphism of `gelfandNaimarkEquivalence` is `evalHomeoOpNatIso.symm`. -/
@[simp]
theorem gelfandNaimarkEquivalence_unitIso :
    gelfandNaimarkEquivalence.{u}.unitIso = evalHomeoOpNatIso.{u}.symm :=
  rfl

/-- The counit isomorphism of `gelfandNaimarkEquivalence` is `gelfandTransformNatIso.symm`. -/
@[simp]
theorem gelfandNaimarkEquivalence_counitIso :
    gelfandNaimarkEquivalence.{u}.counitIso = gelfandTransformNatIso.{u}.symm :=
  rfl

/-- Every object of `CommCStarAlg` is isomorphic in `CommCStarAlg` to `CommCStarAlg.of C(X, ℂ)`
for some compact Hausdorff space `X`. -/
theorem exists_compHaus_commCStarAlg_iso (A : CommCStarAlg.{u}) :
    ∃ X : CompHaus.{u}, Nonempty (A ≅ CommCStarAlg.of C(X, ℂ)) :=
  ⟨(specFunctor.obj A).unop, ⟨(gelfandNaimarkEquivalence.counitIso.app A).symm⟩⟩

/-- Every commutative unital complex $C^*$-algebra `A` is isometrically $*$-isomorphic to
`C(X, ℂ)` for some compact Hausdorff space `X`. -/
theorem exists_compHaus_starAlgEquiv_continuousMap (A : Type u) [CommCStarAlgebra A] :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (e : A ≃⋆ₐ[ℂ] C(X, ℂ)), Isometry e := by
  let B := CommCStarAlg.of A
  let X : CompHaus.{u} := (specFunctor.obj B).unop
  let iso : B ≅ CommCStarAlg.of C(X, ℂ) :=
    (gelfandNaimarkEquivalence.counitIso.app B).symm
  exact ⟨X, inferInstance, inferInstance, inferInstance,
    commCStarAlgIsoEquivStarAlgEquiv iso, commCStarAlg_iso_isometry iso⟩

/-- Non-degenerate witness on the unit circle `Circle` and its continuous function algebra
`C(Circle, ℂ)`: the point-evaluation unit separates distinct points of `Circle`, the Gelfand
counit at `C(Circle, ℂ)` is an isometric $*$-isomorphism, and `C(Circle, ℂ)` admits a compact
Hausdorff realization. -/
theorem circle_gelfandNaimark_witness :
    (evalHomeoNatIso.hom.app (CompHaus.of Circle) (1 : Circle) ≠
      evalHomeoNatIso.hom.app (CompHaus.of Circle) (Circle.exp Real.pi)) ∧
    Isometry (gelfandNaimarkEquivalence.counitIso.app (CommCStarAlg.of C(Circle, ℂ))).hom ∧
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (e : C(Circle, ℂ) ≃⋆ₐ[ℂ] C(X, ℂ)), Isometry e) := by
  refine ⟨?_, commCStarAlg_iso_isometry
      (gelfandNaimarkEquivalence.counitIso.app (CommCStarAlg.of C(Circle, ℂ))),
    exists_compHaus_starAlgEquiv_continuousMap C(Circle, ℂ)⟩
  intro h
  have hinj : Function.Injective (WeakDual.CharacterSpace.homeoEval Circle ℂ) :=
    (WeakDual.CharacterSpace.homeoEval Circle ℂ).injective
  exact Circle.exp_pi_ne_one (hinj h).symm

/-- Non-degenerate finite-dimensional witness on `Fin 2 → ℂ`: the Gelfand transform natural
isomorphism is an isometry separating the two coordinate projections. -/
theorem fin2_gelfandNaimark_witness :
    Isometry (gelfandTransformNatIso.hom.app (CommCStarAlg.of (Fin 2 → ℂ))) ∧
    (gelfandTransformNatIso.hom.app (CommCStarAlg.of (Fin 2 → ℂ))
        (fun i => if i = 0 then 1 else 0) ≠
      gelfandTransformNatIso.hom.app (CommCStarAlg.of (Fin 2 → ℂ)) 0) := by
  refine ⟨commCStarAlg_iso_isometry
      (gelfandTransformNatIso.app (CommCStarAlg.of (Fin 2 → ℂ))), ?_⟩
  intro h
  have hinj :
      Function.Injective (gelfandTransformNatIso.hom.app (CommCStarAlg.of (Fin 2 → ℂ))) :=
    (commCStarAlg_iso_isometry
      (gelfandTransformNatIso.app (CommCStarAlg.of (Fin 2 → ℂ)))).injective
  have h0 : (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0) = 0 := hinj h
  have h00 : (1 : ℂ) = 0 := by
    simpa using congrFun h0 0
  exact one_ne_zero h00

end

end Papers.arxiv_2409_15681
