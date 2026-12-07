module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dagur Asgeirsson, "A formal
   characterization of discrete condensed objects", arXiv:2410.17847 (v3),
   https://arxiv.org/abs/2410.17847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Condensed.Discrete.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Condensed.Discrete.LocallyConstant
public import Mathlib.Topology.Category.CompHausLike.SigmaComparison
public import Mathlib.Topology.FiberPartition

/-!
# Locally Constant Sheaf Adjunction and Characterization via Locally Constant Maps

This module formalizes the adjunction between the locally constant sheaf functor and the
underlying-set functor on coherent sheaves over `CompHausLike.{u} P`, together with its
specializations to condensed sets and light condensed sets, following `arXiv:2410.17847v3`.

From the explicit unit, fiber-partition counit, naturality proofs, and triangle identities, we
obtain the natural isomorphism between the locally constant functor and the constant sheaf
functor, deduce full faithfulness of both functors from invertibility of the unit, and prove that
a (light) condensed set is discrete if and only if it lies in the essential image of the locally
constant functor. All results hold under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.17847».compHausLikeUnit`, `Papers.«arxiv-2410.17847».compHausLikeUnitIso`,
  `Papers.«arxiv-2410.17847».condensedSetUnit`, `Papers.«arxiv-2410.17847».condensedSetUnitIso`,
  `Papers.«arxiv-2410.17847».lightCondSetUnit`, `Papers.«arxiv-2410.17847».lightCondSetUnitIso`:
  the unit natural transformation sending an element to the constant locally constant map on the
  one-point space, and its natural isomorphism structure.
* `Papers.«arxiv-2410.17847».fiberSpace`, `Papers.«arxiv-2410.17847».fiberSigmaIncl`,
  `Papers.«arxiv-2410.17847».fiberSigmaIso`, `Papers.«arxiv-2410.17847».counitFiberTuple`,
  `Papers.«arxiv-2410.17847».counitComponent`,
  `Papers.«arxiv-2410.17847».condensedSetCounitComponent`,
  `Papers.«arxiv-2410.17847».lightCondSetCounitComponent`:
  the fiber partition decomposition of a locally constant map and the components of the counit.
* `Papers.«arxiv-2410.17847».presheaf_ext_fiber`,
  `Papers.«arxiv-2410.17847».condensedSet_presheaf_ext`,
  `Papers.«arxiv-2410.17847».lightCondSet_presheaf_ext`,
  `Papers.«arxiv-2410.17847».map_fiberSigmaIncl_counitComponent`:
  fiberwise extensionality for finite-product-preserving presheaves and fiberwise evaluation of
  `counitComponent`.
* `Papers.«arxiv-2410.17847».counitComponent_natural_S`,
  `Papers.«arxiv-2410.17847».counitPresheafHom`,
  `Papers.«arxiv-2410.17847».condensedSetCounitNaturalS`,
  `Papers.«arxiv-2410.17847».lightCondSetCounitNaturalS`:
  naturality of the counit in the test space `S`.
* `Papers.«arxiv-2410.17847».counitPresheafHom_natural_X`,
  `Papers.«arxiv-2410.17847».compHausLikeCounit`,
  `Papers.«arxiv-2410.17847».condensedSetCounit`,
  `Papers.«arxiv-2410.17847».lightCondSetCounit`:
  naturality of the counit in the sheaf `X`.
* `Papers.«arxiv-2410.17847».compHausLike_left_triangle`,
  `Papers.«arxiv-2410.17847».compHausLike_right_triangle`,
  `Papers.«arxiv-2410.17847».condensedSet_left_triangle`,
  `Papers.«arxiv-2410.17847».condensedSet_right_triangle`:
  left and right triangle identities for the unit and counit.
* `Papers.«arxiv-2410.17847».compHausLikeLocallyConstantAdj`,
  `Papers.«arxiv-2410.17847».condensedSetLocallyConstantAdj`,
  `Papers.«arxiv-2410.17847».lightCondSetLocallyConstantAdj`:
  the locally constant adjunctions and bridge theorems identifying their units and counits with
  the Mathlib adjunctions.
* `Papers.«arxiv-2410.17847».condensedSetLocallyConstantIsoDiscrete`,
  `Papers.«arxiv-2410.17847».lightCondSetLocallyConstantIsoDiscrete`,
  `Papers.«arxiv-2410.17847».condensedSetLocallyConstant_fullyFaithful`,
  `Papers.«arxiv-2410.17847».condensedSetDiscrete_fullyFaithful`:
  natural isomorphism with the constant sheaf functor and full faithfulness of both functors.
* `Papers.«arxiv-2410.17847».isDiscrete_condensedSet_iff_essImage_locallyConstant`,
  `Papers.«arxiv-2410.17847».isDiscrete_condensedSet_iff_exists_iso_locallyConstant`,
  `Papers.«arxiv-2410.17847».isDiscrete_lightCondSet_iff_essImage_locallyConstant`,
  `Papers.«arxiv-2410.17847».isDiscrete_lightCondSet_iff_exists_iso_locallyConstant`:
  characterization of discrete (light) condensed sets as the essential image of the locally
  constant functor.

## Source correspondence

* `\label{sec:size}` (`2b-size.tex:44-50`): common `CompHausLike.{u} P` site generality unifying
  `CondensedSet.{u}` and `LightCondSet.{u}`.
* `\label{sec:functors}`, `\label{thm:A2}` (`4-functors.tex:1-22`):
  `isDiscrete_condensedSet_iff_essImage_locallyConstant`,
  `isDiscrete_condensedSet_iff_exists_iso_locallyConstant`,
  `isDiscrete_lightCondSet_iff_essImage_locallyConstant`,
  `isDiscrete_lightCondSet_iff_exists_iso_locallyConstant`.
* `\label{const:unit}` (`4-functors.tex:28-34`):
  `compHausLikeUnit`, `compHausLikeUnitIso`, `condensedSetUnit`, `condensedSetUnitIso`,
  `lightCondSetUnit`, `lightCondSetUnitIso`.
* `\label{const:counit}` (`4-functors.tex:36-46`):
  `fiberSpace`, `fiberSigmaIncl`, `fiberSigmaIso`, `counitFiberTuple`, `counitComponent`,
  `condensedSetCounitComponent`, `lightCondSetCounitComponent`.
* `\label{sec:counit_naturality}`, `\label{lemma:presheaf_ext}` (`4-functors.tex:48-77`):
  `presheaf_ext_fiber`, `condensedSet_presheaf_ext`, `lightCondSet_presheaf_ext`,
  `map_fiberSigmaIncl_counitComponent`.
* `\label{lemma:counit_natural_S}` (`4-functors.tex:79-127`):
  `counitComponent_natural_S`, `counitPresheafHom`, `condensedSet_counitComponent_natural_S`,
  `condensedSetCounitNaturalS`, `lightCondSetCounitNaturalS`.
* `\label{lemma:counit_natural_X}` (`4-functors.tex:129-200`):
  `counitPresheafHom_natural_X`, `compHausLikeCounit`, `condensedSet_counit_natural_X`,
  `condensedSetCounit`, `lightCondSetCounit`.
* `\label{lemma:left_triangle}` (`4-functors.tex:205-233`):
  `compHausLike_left_triangle`, `condensedSet_left_triangle`, `lightCondSet_left_triangle`.
* `\label{lemma:right_triangle}` and unlabelled remark (`4-functors.tex:235-251`):
  `compHausLike_right_triangle`, `condensedSet_right_triangle`, `lightCondSet_right_triangle`.
* `\label{const:adjunction}` (`4-functors.tex:254-260`):
  `compHausLikeLocallyConstantAdj`, `condensedSetLocallyConstantAdj`,
  `lightCondSetLocallyConstantAdj`.
* `\label{const:L_iso_D}` (`4-functors.tex:262-268`):
  `condensedSetLocallyConstantIsoDiscrete`, `lightCondSetLocallyConstantIsoDiscrete`.
* Unlabelled proposition on full faithfulness (`4-functors.tex:270-275`):
  `compHausLikeLocallyConstant_fullyFaithful`, `condensedSetLocallyConstant_fullyFaithful`,
  `condensedSetDiscrete_fullyFaithful`, `lightCondSetLocallyConstant_fullyFaithful`,
  `lightCondSetDiscrete_fullyFaithful`.
* `\label{subsec:generality}` (`4-functors.tex:277-293`): `[∀ S p, HasProp P (Subtype p)]` and
  `[HasExplicitFiniteCoproducts.{u} P]` hypotheses throughout the `CompHausLike.{u} P`
  development.
-/

public section

universe u w

namespace Papers.arxiv_2410_17847

open CategoryTheory Limits LocallyConstant CompHausLike TopologicalSpace.Fiber Opposite
open Function (Fiber)

/-! ### Unit of the locally constant adjunction -/

section Unit

variable (P : TopCat.{u} → Prop)
  [HasExplicitFiniteCoproducts.{0} P] [HasExplicitPullbacks.{u} P] [HasProp P PUnit.{u + 1}]
  (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)

/-- The unit natural transformation from the identity functor on `Type (max u w)` to the
composite of the locally constant sheaf functor on `CompHausLike.{u} P` with evaluation at the
one-point space, sending each element `x` to the constant locally constant map with value `x`. -/
@[expose] def compHausLikeUnit :
    have := CompHausLike.preregular hs
    𝟭 (Type (max u w)) ⟶
      CompHausLike.LocallyConstant.functor.{u, w} P hs ⋙
        (sheafSections (coherentTopology (CompHausLike.{u} P)) (Type (max u w))).obj
          (op (CompHausLike.of P PUnit.{u + 1})) :=
  let _ := CompHausLike.preregular hs
  { app X := TypeCat.ofHom fun x ↦ LocallyConstant.const (CompHausLike.of P PUnit.{u + 1}) x
    naturality X Y g := by
      ext x
      have h := CompHausLike.LocallyConstant.functor_map_hom_app.{u, w} P hs g
        (op (CompHausLike.of P PUnit.{u + 1}))
      change LocallyConstant.const (CompHausLike.of P PUnit.{u + 1}) (g x) =
        (((CompHausLike.LocallyConstant.functor.{u, w} P hs).map g).hom.app
          (op (CompHausLike.of P PUnit.{u + 1})))
          (LocallyConstant.const (CompHausLike.of P PUnit.{u + 1}) x)
      rw [h]
      apply LocallyConstant.ext
      intro _
      rfl }

/-- Explicit natural transformation formula for `compHausLikeUnit`. -/
theorem compHausLikeUnit_def (X : Type (max u w)) :
    (compHausLikeUnit.{u, w} P hs).app X =
      TypeCat.ofHom fun x ↦ LocallyConstant.const (CompHausLike.of P PUnit.{u + 1}) x :=
  rfl

/-- Applying `compHausLikeUnit` at `X` sends `x` to the constant locally constant map at `x`. -/
theorem compHausLikeUnit_app_apply (X : Type (max u w)) (x : X) :
    (compHausLikeUnit.{u, w} P hs).app X x =
      LocallyConstant.const (CompHausLike.of P PUnit.{u + 1}) x :=
  rfl

/-- The natural isomorphism refining `compHausLikeUnit`, with inverse given by evaluating a
locally constant map on `CompHausLike.of P PUnit.{u + 1}` at `PUnit.unit`. -/
@[expose] noncomputable def compHausLikeUnitIso :
    have := CompHausLike.preregular hs
    𝟭 (Type (max u w)) ≅
      CompHausLike.LocallyConstant.functor.{u, w} P hs ⋙
        (sheafSections (coherentTopology (CompHausLike.{u} P)) (Type (max u w))).obj
          (op (CompHausLike.of P PUnit.{u + 1})) :=
  let _ := CompHausLike.preregular hs
  { hom := compHausLikeUnit.{u, w} P hs
    inv :=
      { app X := TypeCat.ofHom
          (fun (f : LocallyConstant (CompHausLike.of P PUnit.{u + 1}) X) ↦ f PUnit.unit)
        naturality X Y g := by
          ext f
          let f' : LocallyConstant (CompHausLike.of P PUnit.{u + 1}) X := f
          have h := CompHausLike.LocallyConstant.functor_map_hom_app.{u, w} P hs g
            (op (CompHausLike.of P PUnit.{u + 1}))
          have hf := ConcreteCategory.congr_hom h f'
          exact congrArg
            (fun (k : LocallyConstant (CompHausLike.of P PUnit.{u + 1}) Y) ↦ k PUnit.unit) hf }
    hom_inv_id := by
      ext X x
      rfl
    inv_hom_id := by
      ext X f
      let f' : LocallyConstant (CompHausLike.of P PUnit.{u + 1}) X := f
      change LocallyConstant.const (CompHausLike.of P PUnit.{u + 1}) (f' PUnit.unit) = f'
      apply LocallyConstant.ext
      intro p
      rcases p with ⟨⟩
      rfl }

/-- Defining equation for `compHausLikeUnitIso` in terms of its forward morphism. -/
theorem compHausLikeUnitIso_def :
    (compHausLikeUnitIso.{u, w} P hs).hom = compHausLikeUnit.{u, w} P hs :=
  rfl

/-- The forward direction of `compHausLikeUnitIso` is `compHausLikeUnit`. -/
@[simp]
theorem compHausLikeUnitIso_hom :
    (compHausLikeUnitIso.{u, w} P hs).hom = compHausLikeUnit.{u, w} P hs :=
  rfl

/-- The inverse of `compHausLikeUnitIso` evaluates a locally constant map at `PUnit.unit`. -/
theorem compHausLikeUnitIso_inv_app_apply (X : Type (max u w))
    (f : LocallyConstant (CompHausLike.of P PUnit.{u + 1}) X) :
    (compHausLikeUnitIso.{u, w} P hs).inv.app X f = f PUnit.unit :=
  rfl

end Unit

/-- The unit natural transformation `𝟭 (Type (u + 1)) ⟶ L ⋙ U` for condensed sets, sending each
element `x` to the constant locally constant map on the one-point compact Hausdorff space. -/
@[expose] def condensedSetUnit :
    𝟭 (Type (u + 1)) ⟶
      CondensedSet.LocallyConstant.functor.{u} ⋙ Condensed.underlying (Type (u + 1)) :=
  compHausLikeUnit.{u, u + 1} (fun _ ↦ True)
    (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)

/-- Defining formula for `condensedSetUnit` as a specialization of `compHausLikeUnit`. -/
theorem condensedSetUnit_def :
    condensedSetUnit.{u} =
      compHausLikeUnit.{u, u + 1} (fun _ ↦ True)
        (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp) :=
  rfl

/-- Applying `condensedSetUnit` sends `x` to the constant locally constant map at `x`. -/
theorem condensedSetUnit_app_apply (X : Type (u + 1)) (x : X) :
    condensedSetUnit.{u}.app X x =
      LocallyConstant.const (CompHausLike.of (fun _ ↦ True) PUnit.{u + 1}) x :=
  rfl

/-- The natural isomorphism `𝟭 (Type (u + 1)) ≅ L ⋙ U` refining `condensedSetUnit`. -/
@[expose] noncomputable def condensedSetUnitIso :
    𝟭 (Type (u + 1)) ≅
      CondensedSet.LocallyConstant.functor.{u} ⋙ Condensed.underlying (Type (u + 1)) :=
  compHausLikeUnitIso.{u, u + 1} (fun _ ↦ True)
    (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)

/-- Defining formula for `condensedSetUnitIso` as a specialization of `compHausLikeUnitIso`. -/
theorem condensedSetUnitIso_def :
    condensedSetUnitIso.{u} =
      compHausLikeUnitIso.{u, u + 1} (fun _ ↦ True)
        (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp) :=
  rfl

/-- The forward direction of `condensedSetUnitIso` is `condensedSetUnit`. -/
@[simp]
theorem condensedSetUnitIso_hom :
    condensedSetUnitIso.{u}.hom = condensedSetUnit.{u} :=
  rfl

/-- The inverse of `condensedSetUnitIso` evaluates a locally constant map at `PUnit.unit`. -/
theorem condensedSetUnitIso_inv_app_apply (X : Type (u + 1))
    (f : LocallyConstant (CompHausLike.of (fun _ ↦ True) PUnit.{u + 1}) X) :
    condensedSetUnitIso.{u}.inv.app X f = f PUnit.unit :=
  rfl

/-- The unit natural transformation `𝟭 (Type u) ⟶ L ⋙ U` for light condensed sets. -/
@[expose] def lightCondSetUnit :
    𝟭 (Type u) ⟶
      LightCondSet.LocallyConstant.functor.{u} ⋙ LightCondensed.underlying (Type u) :=
  compHausLikeUnit.{u, u} (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
    (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp)

/-- Defining formula for `lightCondSetUnit` as a specialization of `compHausLikeUnit`. -/
theorem lightCondSetUnit_def :
    lightCondSetUnit.{u} =
      compHausLikeUnit.{u, u} (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
        (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp) :=
  rfl

/-- Applying `lightCondSetUnit` sends `x` to the constant locally constant map at `x`. -/
theorem lightCondSetUnit_app_apply (X : Type u) (x : X) :
    lightCondSetUnit.{u}.app X x =
      LocallyConstant.const
        (CompHausLike.of (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
          PUnit.{u + 1}) x :=
  rfl

/-- The natural isomorphism `𝟭 (Type u) ≅ L ⋙ U` refining `lightCondSetUnit`. -/
@[expose] noncomputable def lightCondSetUnitIso :
    𝟭 (Type u) ≅
      LightCondSet.LocallyConstant.functor.{u} ⋙ LightCondensed.underlying (Type u) :=
  compHausLikeUnitIso.{u, u} (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
    (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp)

/-- Defining formula for `lightCondSetUnitIso` as a specialization of `compHausLikeUnitIso`. -/
theorem lightCondSetUnitIso_def :
    lightCondSetUnitIso.{u} =
      compHausLikeUnitIso.{u, u} (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
        (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp) :=
  rfl

/-- The forward direction of `lightCondSetUnitIso` is `lightCondSetUnit`. -/
@[simp]
theorem lightCondSetUnitIso_hom :
    lightCondSetUnitIso.{u}.hom = lightCondSetUnit.{u} :=
  rfl

/-- The inverse of `lightCondSetUnitIso` evaluates a locally constant map at `PUnit.unit`. -/
theorem lightCondSetUnitIso_inv_app_apply (X : Type u)
    (f : LocallyConstant
      (CompHausLike.of (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
        PUnit.{u + 1}) X) :
    lightCondSetUnitIso.{u}.inv.app X f = f PUnit.unit :=
  rfl

/-! ### Fiber decomposition and components of the counit -/

section CounitComponents

variable {P : TopCat.{u} → Prop}
  [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]

/-- A fiber `a : Fiber f` of a locally constant map `f : S → Z` viewed as an object of
`CompHausLike.{u} P` via the closedness (hence compactness) of fibers of locally constant maps. -/
@[expose] def fiberSpace {S : CompHausLike.{u} P} {Z : Type (max u w)}
    (f : LocallyConstant S Z) (a : Fiber f) : CompHausLike.{u} P :=
  CompHausLike.of P a.val

/-- Defining equation for `fiberSpace`. -/
theorem fiberSpace_def {S : CompHausLike.{u} P} {Z : Type (max u w)}
    (f : LocallyConstant S Z) (a : Fiber f) :
    fiberSpace f a = CompHausLike.of P a.val :=
  rfl

/-- The canonical subspace inclusion morphism `fiberSpace f a ⟶ S` in `CompHausLike.{u} P`. -/
@[expose] def fiberSigmaIncl {S : CompHausLike.{u} P} {Z : Type (max u w)}
    (f : LocallyConstant S Z) (a : Fiber f) : fiberSpace f a ⟶ S :=
  CompHausLike.ofHom P (TopologicalSpace.Fiber.sigmaIncl f a)

/-- Defining equation for `fiberSigmaIncl`. -/
theorem fiberSigmaIncl_def {S : CompHausLike.{u} P} {Z : Type (max u w)}
    (f : LocallyConstant S Z) (a : Fiber f) :
    fiberSigmaIncl f a = CompHausLike.ofHom P (TopologicalSpace.Fiber.sigmaIncl f a) :=
  rfl

/-- Evaluating `fiberSigmaIncl` on an element returns its underlying point in `S`. -/
@[simp]
theorem fiberSigmaIncl_apply {S : CompHausLike.{u} P} {Z : Type (max u w)}
    (f : LocallyConstant S Z) (a : Fiber f) (x : fiberSpace f a) :
    fiberSigmaIncl f a x = x.val :=
  rfl

/-- The canonical isomorphism in `CompHausLike.{u} P` from the explicit finite coproduct of the
fibers of a locally constant map `f : S → Z` onto `S`. -/
@[expose] noncomputable def fiberSigmaIso [HasExplicitFiniteCoproducts.{u} P]
    {S : CompHausLike.{u} P} {Z : Type (max u w)} (f : LocallyConstant S Z) :
    finiteCoproduct (fiberSpace f) ≅ S :=
  CompHausLike.isoOfBijective (CompHausLike.ofHom P (TopologicalSpace.Fiber.sigmaIsoHom f))
    ⟨TopologicalSpace.Fiber.sigmaIsoHom_inj f, TopologicalSpace.Fiber.sigmaIsoHom_surj f⟩

/-- Defining equation for `fiberSigmaIso`. -/
theorem fiberSigmaIso_def [HasExplicitFiniteCoproducts.{u} P]
    {S : CompHausLike.{u} P} {Z : Type (max u w)} (f : LocallyConstant S Z) :
    fiberSigmaIso f =
      CompHausLike.isoOfBijective (CompHausLike.ofHom P (TopologicalSpace.Fiber.sigmaIsoHom f))
        ⟨TopologicalSpace.Fiber.sigmaIsoHom_inj f, TopologicalSpace.Fiber.sigmaIsoHom_surj f⟩ :=
  rfl

/-- The forward morphism of `fiberSigmaIso` projects a pair `⟨a, x⟩` to `x.val : S`. -/
@[simp]
theorem fiberSigmaIso_hom_apply [HasExplicitFiniteCoproducts.{u} P]
    {S : CompHausLike.{u} P} {Z : Type (max u w)} (f : LocallyConstant S Z)
    (p : finiteCoproduct (fiberSpace f)) :
    (fiberSigmaIso f).hom p = p.2.val :=
  rfl

/-- Given a locally constant map `f : S → Y(*)`, `counitFiberTuple f` assigns to each fiber
`a : Fiber f` the section in `Y(fiberSpace f a)` obtained by pulling back the constant value
`a.image ∈ Y(*)` along the unique morphism `fiberSpace f a ⟶ *`. -/
@[expose] noncomputable def counitFiberTuple [HasProp P PUnit.{u + 1}]
    {S : CompHausLike.{u} P} {Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)}
    (f : LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1})))) :
    ∀ a : Fiber f, Y.obj (op (fiberSpace f a)) :=
  fun a ↦ Y.map (CompHausLike.isTerminalPUnit.from (fiberSpace f a)).op a.image

/-- Defining equation for `counitFiberTuple`. -/
theorem counitFiberTuple_def [HasProp P PUnit.{u + 1}]
    {S : CompHausLike.{u} P} {Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)}
    (f : LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1})))) :
    counitFiberTuple f =
      fun a ↦ Y.map (CompHausLike.isTerminalPUnit.from (fiberSpace f a)).op a.image :=
  rfl

/-- Evaluating `counitFiberTuple` at a fiber `a` pulls back `a.image` along the terminal map. -/
@[simp]
theorem counitFiberTuple_apply [HasProp P PUnit.{u + 1}]
    {S : CompHausLike.{u} P} {Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)}
    (f : LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1})))) (a : Fiber f) :
    counitFiberTuple f a =
      Y.map (CompHausLike.isTerminalPUnit.from (fiberSpace f a)).op a.image :=
  rfl

/-- The component morphism `LocallyConstant S Y(*) ⟶ Y(S)` of the counit for a
finite-product-preserving presheaf `Y` on `CompHausLike.{u} P`, transporting `counitFiberTuple f`
across the product-coproduct comparison `CompHausLike.sigmaComparison` and `fiberSigmaIso`. -/
@[expose] noncomputable def counitComponent [HasExplicitFiniteCoproducts.{u} P]
    [HasProp P PUnit.{u + 1}] (S : CompHausLike.{u} P)
    (Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)) [PreservesFiniteProducts Y] :
    LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1}))) ⟶ Y.obj (op S) :=
  TypeCat.ofHom fun f ↦
    (inv (CompHausLike.sigmaComparison Y (fun a ↦ (fiberSpace f a).1)) ≫
      (Y.mapIso (fiberSigmaIso f).op).inv) (counitFiberTuple f)

/-- Defining equation for `counitComponent`. -/
theorem counitComponent_def [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    (S : CompHausLike.{u} P) (Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w))
    [PreservesFiniteProducts Y] :
    counitComponent S Y =
      TypeCat.ofHom fun f ↦
        (inv (CompHausLike.sigmaComparison Y (fun a ↦ (fiberSpace f a).1)) ≫
          (Y.mapIso (fiberSigmaIso f).op).inv) (counitFiberTuple f) :=
  rfl

/-- Explicit pointwise formula for `counitComponent S Y f`. -/
theorem counitComponent_apply [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    (S : CompHausLike.{u} P) (Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w))
    [PreservesFiniteProducts Y]
    (f : LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1})))) :
    counitComponent S Y f =
      (inv (CompHausLike.sigmaComparison Y (fun a ↦ (fiberSpace f a).1)) ≫
        (Y.mapIso (fiberSigmaIso f).op).inv) (counitFiberTuple f) :=
  rfl

end CounitComponents

/-- Specialization of `counitComponent` to a condensed set `X` and compact Hausdorff space `S`. -/
@[expose] noncomputable def condensedSetCounitComponent (X : CondensedSet.{u}) (S : CompHaus.{u}) :
    LocallyConstant S ((Condensed.underlying (Type (u + 1))).obj X) ⟶ X.obj.obj (op S) :=
  counitComponent.{u, u + 1} S X.obj

/-- Defining equation for `condensedSetCounitComponent`. -/
theorem condensedSetCounitComponent_def (X : CondensedSet.{u}) (S : CompHaus.{u}) :
    condensedSetCounitComponent X S = counitComponent.{u, u + 1} S X.obj :=
  rfl

/-- Pointwise agreement of `condensedSetCounitComponent` with `counitComponent`. -/
@[simp]
theorem condensedSetCounitComponent_apply (X : CondensedSet.{u}) (S : CompHaus.{u})
    (f : LocallyConstant S ((Condensed.underlying (Type (u + 1))).obj X)) :
    condensedSetCounitComponent X S f = counitComponent.{u, u + 1} S X.obj f :=
  rfl

/-- Specialization of `counitComponent` to a light condensed set `X` and light profinite set
`S`. -/
@[expose] noncomputable def lightCondSetCounitComponent (X : LightCondSet.{u})
    (S : LightProfinite.{u}) :
    LocallyConstant S ((LightCondensed.underlying (Type u)).obj X) ⟶ X.obj.obj (op S) :=
  counitComponent.{u, u} S X.obj

/-- Defining equation for `lightCondSetCounitComponent`. -/
theorem lightCondSetCounitComponent_def (X : LightCondSet.{u}) (S : LightProfinite.{u}) :
    lightCondSetCounitComponent X S = counitComponent.{u, u} S X.obj :=
  rfl

/-- Pointwise agreement of `lightCondSetCounitComponent` with `counitComponent`. -/
@[simp]
theorem lightCondSetCounitComponent_apply (X : LightCondSet.{u}) (S : LightProfinite.{u})
    (f : LocallyConstant S ((LightCondensed.underlying (Type u)).obj X)) :
    lightCondSetCounitComponent X S f = counitComponent.{u, u} S X.obj f :=
  rfl

/-! ### Fiberwise presheaf extensionality and counit projection -/

section PresheafExt

variable {P : TopCat.{u} → Prop}
  [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]

private theorem sigmaComparison_comp_fiberSigmaIso [HasExplicitFiniteCoproducts.{u} P]
    {S : CompHausLike.{u} P} {Z : Type (max u w)} (f : LocallyConstant S Z) (a : Fiber f)
    (X : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)) :
    (X.mapIso (fiberSigmaIso f).op).hom ≫
      CompHausLike.sigmaComparison X (fun b ↦ (fiberSpace f b).1) ≫
      TypeCat.ofHom (fun g ↦ g a) = X.map (fiberSigmaIncl f a).op := by
  ext x
  simp only [Functor.mapIso_hom, Iso.op_hom, CompHausLike.sigmaComparison,
    TypeCat.Fun.toFun_apply, comp_apply, ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk,
    ← X.map_comp_apply]
  rfl

/-- Two sections `x, y ∈ X(S)` of a finite-product-preserving presheaf `X` on `CompHausLike.{u} P`
are equal whenever they have equal restrictions along `fiberSigmaIncl f a : fiberSpace f a ⟶ S`
for every fiber `a : Fiber f` of a locally constant map `f : S → Y(*)`. -/
theorem presheaf_ext_fiber [HasProp P PUnit.{u + 1}]
    {S : CompHausLike.{u} P} {Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)}
    (f : LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1}))))
    (X : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)) [PreservesFiniteProducts X]
    (x y : X.obj (op S)) [HasExplicitFiniteCoproducts.{u} P]
    (h : ∀ a : Fiber f, X.map (fiberSigmaIncl f a).op x = X.map (fiberSigmaIncl f a).op y) :
    x = y := by
  apply injective_of_mono (X.mapIso (fiberSigmaIso f).op).hom
  apply injective_of_mono (CompHausLike.sigmaComparison X (fun a ↦ (fiberSpace f a).1))
  ext a
  have ha := h a
  rw [← sigmaComparison_comp_fiberSigmaIso f a X] at ha
  exact ha

/-- Restricting `counitComponent S Y f` to a fiber `a : Fiber f` along `fiberSigmaIncl f a`
recovers the prescribed section `counitFiberTuple f a`. -/
@[simp]
theorem map_fiberSigmaIncl_counitComponent
    [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    {S : CompHausLike.{u} P} {Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)}
    [PreservesFiniteProducts Y]
    (f : LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1})))) (a : Fiber f) :
    Y.map (fiberSigmaIncl f a).op (counitComponent S Y f) = counitFiberTuple f a := by
  rw [← sigmaComparison_comp_fiberSigmaIso f a Y]
  simp only [counitComponent_apply, Functor.mapIso_hom, Functor.mapIso_inv, Iso.op_hom,
    Iso.op_inv, comp_apply, ConcreteCategory.hom_ofHom,
    ← Y.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id, Functor.map_id_apply]
  exact congrFun
    (Iso.inv_hom_id_apply (asIso (CompHausLike.sigmaComparison Y (fun b ↦ (fiberSpace f b).1)))
      (counitFiberTuple f)) a

end PresheafExt

/-- Specialization of fiberwise presheaf extensionality to condensed sets `X, Y : CondensedSet.{u}`
and a locally constant map `f : S → Y(*)`. -/
theorem condensedSet_presheaf_ext (X Y : CondensedSet.{u}) (S : CompHaus.{u})
    (f : LocallyConstant S ((Condensed.underlying.{u} (Type (u + 1))).obj Y))
    (x y : X.obj.obj (op S))
    (h : ∀ a : Fiber f, X.obj.map (fiberSigmaIncl.{u, u + 1} f a).op x =
      X.obj.map (fiberSigmaIncl.{u, u + 1} f a).op y) :
    x = y :=
  presheaf_ext_fiber.{u, u + 1} f X.obj x y h

/-- Specialization of fiberwise presheaf extensionality to light condensed sets
`X, Y : LightCondSet.{u}` and a locally constant map `f : S → Y(*)`. -/
theorem lightCondSet_presheaf_ext (X Y : LightCondSet.{u}) (S : LightProfinite.{u})
    (f : LocallyConstant S ((LightCondensed.underlying.{u} (Type u)).obj Y))
    (x y : X.obj.obj (op S))
    (h : ∀ a : Fiber f, X.obj.map (fiberSigmaIncl.{u, u} f a).op x =
      X.obj.map (fiberSigmaIncl.{u, u} f a).op y) :
    x = y :=
  presheaf_ext_fiber.{u, u} f X.obj x y h

/-! ### Naturality of the counit in the space `S` -/

section NaturalityS

variable {P : TopCat.{u} → Prop}
  [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]

/-- Auxiliary restriction of `g : T ⟶ S` from a fiber `a` of `f ∘ g` into the corresponding
fiber of `f` containing `g(a.preimage)`. -/
private noncomputable def fiberComapHom {S T : CompHausLike.{u} P} {Z : Type (max u w)}
    (f : LocallyConstant S Z) (g : T ⟶ S) (a : Fiber (f.comap g.hom.hom)) :
    fiberSpace (f.comap g.hom.hom) a ⟶ fiberSpace f (Function.Fiber.mk f (g a.preimage)) :=
  CompHausLike.ofHom P
    { toFun x := ⟨g x.val, by
        rw [Function.Fiber.mem_iff_eq_image, Function.Fiber.mk_image]
        have hx : (f.comap g.hom.hom) x.val = a.image :=
          Function.Fiber.map_eq_image (f.comap g.hom.hom) a x
        have hp : (f.comap g.hom.hom) a.preimage = a.image :=
          Function.Fiber.map_preimage_eq_image (f.comap g.hom.hom) a
        change f (g x.val) = a.image at hx
        change f (g a.preimage) = a.image at hp
        exact hx.trans hp.symm⟩
      continuous_toFun := by fun_prop }

private theorem fiberSigmaIncl_comap_comp {S T : CompHausLike.{u} P} {Z : Type (max u w)}
    (f : LocallyConstant S Z) (g : T ⟶ S) (a : Fiber (f.comap g.hom.hom)) :
    fiberSigmaIncl (f.comap g.hom.hom) a ≫ g =
      fiberComapHom f g a ≫ fiberSigmaIncl f (Function.Fiber.mk f (g a.preimage)) := by
  ext x
  rfl

/-- Naturality of `counitComponent` in the space `S : CompHausLike.{u} P`: pulling back
`counitComponent S Y f` along `g : T ⟶ S` agrees with `counitComponent T Y (f.comap g.hom.hom)`. -/
theorem counitComponent_natural_S
    [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    {S T : CompHausLike.{u} P} (g : T ⟶ S)
    (Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)) [PreservesFiniteProducts Y]
    (f : LocallyConstant S (Y.obj (op (CompHausLike.of P PUnit.{u + 1})))) :
    Y.map g.op (counitComponent S Y f) = counitComponent T Y (f.comap g.hom.hom) := by
  apply presheaf_ext_fiber (f.comap g.hom.hom) Y
  intro a
  rw [map_fiberSigmaIncl_counitComponent, ← Y.map_comp_apply, ← op_comp,
    fiberSigmaIncl_comap_comp, op_comp, Y.map_comp_apply, map_fiberSigmaIncl_counitComponent,
    counitFiberTuple_apply, counitFiberTuple_apply, ← Y.map_comp_apply, ← op_comp,
    IsTerminal.comp_from]
  apply congrArg (Y.map (CompHausLike.isTerminalPUnit.from _).op)
  rw [Function.Fiber.mk_image]
  have hp : (f.comap g.hom.hom) a.preimage = a.image :=
    Function.Fiber.map_preimage_eq_image (f.comap g.hom.hom) a
  exact hp

/-- The presheaf morphism `(LocallyConstant · Y(*)) ⟶ Y` on `CompHausLike.{u} P` assembling
`counitComponent` across all spaces `S`. -/
@[expose] noncomputable def counitPresheafHom
    [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    (Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)) [PreservesFiniteProducts Y] :
    CompHausLike.LocallyConstant.functorToPresheaves.obj
      (Y.obj (op (CompHausLike.of P PUnit.{u + 1}))) ⟶ Y where
  app S := counitComponent S.unop Y
  naturality _ _ g := by
    ext f
    exact (counitComponent_natural_S g.unop Y f).symm

/-- Defining equation for `counitPresheafHom` on components. -/
theorem counitPresheafHom_def
    [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    (Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)) [PreservesFiniteProducts Y]
    (S : (CompHausLike.{u} P)ᵒᵖ) :
    (counitPresheafHom Y).app S = counitComponent S.unop Y :=
  rfl

/-- Componentwise evaluation of `counitPresheafHom` at `op S` is `counitComponent S Y`. -/
@[simp]
theorem counitPresheafHom_app
    [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    (Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)) [PreservesFiniteProducts Y]
    (S : CompHausLike.{u} P) :
    (counitPresheafHom Y).app (op S) = counitComponent S Y :=
  rfl

end NaturalityS

/-- Naturality of `condensedSetCounitComponent` in the compact Hausdorff space `S`. -/
theorem condensedSet_counitComponent_natural_S (X : CondensedSet.{u})
    {S T : CompHaus.{u}} (g : T ⟶ S)
    (f : LocallyConstant S ((Condensed.underlying (Type (u + 1))).obj X)) :
    X.obj.map g.op (condensedSetCounitComponent X S f) =
      condensedSetCounitComponent X T (f.comap g.hom.hom) :=
  counitComponent_natural_S.{u, u + 1} g X.obj f

/-- Specialization of `counitPresheafHom` to the underlying presheaf of a condensed set `X`. -/
@[expose] noncomputable def condensedSetCounitNaturalS (X : CondensedSet.{u}) :
    CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj
      ((Condensed.underlying.{u} (Type (u + 1))).obj X) ⟶ X.obj :=
  counitPresheafHom.{u, u + 1} X.obj

/-- Defining equation for `condensedSetCounitNaturalS`. -/
theorem condensedSetCounitNaturalS_def (X : CondensedSet.{u}) :
    condensedSetCounitNaturalS X = counitPresheafHom.{u, u + 1} X.obj :=
  rfl

/-- Componentwise evaluation of `condensedSetCounitNaturalS` at `op S`. -/
@[simp]
theorem condensedSetCounitNaturalS_app (X : CondensedSet.{u}) (S : CompHaus.{u}) :
    (condensedSetCounitNaturalS X).app (op S) = condensedSetCounitComponent X S :=
  rfl

/-- Specialization of `counitPresheafHom` to the underlying presheaf of a light condensed set
`X`. -/
@[expose] noncomputable def lightCondSetCounitNaturalS (X : LightCondSet.{u}) :
    CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj
      ((LightCondensed.underlying.{u} (Type u)).obj X) ⟶ X.obj :=
  counitPresheafHom.{u, u} X.obj

/-- Defining equation for `lightCondSetCounitNaturalS`. -/
theorem lightCondSetCounitNaturalS_def (X : LightCondSet.{u}) :
    lightCondSetCounitNaturalS X = counitPresheafHom.{u, u} X.obj :=
  rfl

/-- Componentwise evaluation of `lightCondSetCounitNaturalS` at `op S`. -/
@[simp]
theorem lightCondSetCounitNaturalS_app (X : LightCondSet.{u}) (S : LightProfinite.{u}) :
    (lightCondSetCounitNaturalS X).app (op S) = lightCondSetCounitComponent X S :=
  rfl

/-! ### Naturality of the counit in the sheaf `X` -/

/-- Auxiliary inclusion from an iterated fiber `b` of `f ∘ ι_a` into the fiber of `f` containing
`(b.preimage).val`. -/
private noncomputable def fiberIteratedIncl {P : TopCat.{u} → Prop}
    [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]
    {S : CompHausLike.{u} P} {Z W : Type (max u w)}
    (f : LocallyConstant S Z) (h : Z → W) (a : Fiber (f.map h))
    (b : Fiber (f.comap (fiberSigmaIncl (f.map h) a).hom.hom)) :
    fiberSpace (f.comap (fiberSigmaIncl (f.map h) a).hom.hom) b ⟶
      fiberSpace f (Function.Fiber.mk f b.preimage.val) :=
  CompHausLike.ofHom P
    { toFun x := ⟨x.val.val, by
        rw [Function.Fiber.mem_iff_eq_image, Function.Fiber.mk_image]
        have hx : (f.comap (fiberSigmaIncl (f.map h) a).hom.hom) x.val = b.image :=
          Function.Fiber.map_eq_image _ b x
        have hp : (f.comap (fiberSigmaIncl (f.map h) a).hom.hom) b.preimage = b.image :=
          Function.Fiber.map_preimage_eq_image _ b
        change f x.val.val = b.image at hx
        change f b.preimage.val = b.image at hp
        exact hx.trans hp.symm⟩
      continuous_toFun := by fun_prop }

private theorem fiberSigmaIncl_iterated_comp {P : TopCat.{u} → Prop}
    [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]
    {S : CompHausLike.{u} P} {Z W : Type (max u w)}
    (f : LocallyConstant S Z) (h : Z → W) (a : Fiber (f.map h))
    (b : Fiber (f.comap (fiberSigmaIncl (f.map h) a).hom.hom)) :
    fiberSigmaIncl (f.comap (fiberSigmaIncl (f.map h) a).hom.hom) b ≫
        fiberSigmaIncl (f.map h) a =
      fiberIteratedIncl f h a b ≫ fiberSigmaIncl f (Function.Fiber.mk f b.preimage.val) := by
  ext x
  rfl

/-- Naturality of `counitPresheafHom` with respect to morphisms `g : X ⟶ Y` of finite-product-
preserving presheaves on `CompHausLike.{u} P`, proved by applying `presheaf_ext_fiber` first to
`f.map (g.app (op *))` and then to `f.comap (fiberSigmaIncl _ a).hom.hom`. -/
theorem counitPresheafHom_natural_X {P : TopCat.{u} → Prop}
    [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]
    [HasExplicitFiniteCoproducts.{u} P] [HasProp P PUnit.{u + 1}]
    {X Y : (CompHausLike.{u} P)ᵒᵖ ⥤ Type (max u w)}
    [PreservesFiniteProducts X] [PreservesFiniteProducts Y]
    (g : X ⟶ Y) (S : CompHausLike.{u} P)
    (f : LocallyConstant S (X.obj (op (CompHausLike.of P PUnit.{u + 1})))) :
    g.app (op S) (counitComponent S X f) =
      counitComponent S Y (f.map (g.app (op (CompHausLike.of P PUnit.{u + 1})))) := by
  let pt : CompHausLike.{u} P := CompHausLike.of P PUnit.{u + 1}
  let gPt : X.obj (op pt) → Y.obj (op pt) := fun z ↦ g.app (op pt) z
  apply presheaf_ext_fiber (f.map gPt) Y
  intro a
  rw [map_fiberSigmaIncl_counitComponent, counitFiberTuple_apply]
  apply presheaf_ext_fiber (f.comap (fiberSigmaIncl (f.map gPt) a).hom.hom) Y
  intro b
  rw [← Y.map_comp_apply, ← op_comp, ← Y.map_comp_apply, ← op_comp, IsTerminal.comp_from]
  have hnat₁ := ConcreteCategory.congr_hom
    (g.naturality
      (fiberSigmaIncl (f.comap (fiberSigmaIncl (f.map gPt) a).hom.hom) b ≫
        fiberSigmaIncl (f.map gPt) a).op)
    (counitComponent S X f)
  simp only [comp_apply] at hnat₁
  rw [← hnat₁, fiberSigmaIncl_iterated_comp, op_comp, X.map_comp_apply,
    map_fiberSigmaIncl_counitComponent, counitFiberTuple_apply, ← X.map_comp_apply, ← op_comp,
    IsTerminal.comp_from]
  have hnat₂ := ConcreteCategory.congr_hom
    (g.naturality
      (CompHausLike.isTerminalPUnit.from
        (fiberSpace (f.comap (fiberSigmaIncl (f.map gPt) a).hom.hom) b)).op)
    (Function.Fiber.mk f b.preimage.val).image
  simp only [comp_apply] at hnat₂
  refine hnat₂.trans ?_
  apply congrArg (Y.map (CompHausLike.isTerminalPUnit.from _).op)
  rw [Function.Fiber.mk_image]
  have ha : (f.map gPt) b.preimage.val = a.image :=
    Function.Fiber.map_eq_image (f.map gPt) a b.preimage
  simpa only [LocallyConstant.map_apply, Function.comp_apply, gPt] using ha

section NaturalityX

variable (P : TopCat.{u} → Prop)
  [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]
  [HasExplicitFiniteCoproducts.{0} P] [HasExplicitFiniteCoproducts.{u} P]
  [HasExplicitPullbacks.{u} P] [HasProp P PUnit.{u + 1}]

/-- The counit natural transformation `U ⋙ L ⟶ 𝟭 _` for coherent sheaves on `CompHausLike.{u} P`,
assembling `counitPresheafHom` and `counitPresheafHom_natural_X`. -/
@[expose] noncomputable def compHausLikeCounit
    (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f) :
    have := CompHausLike.preregular hs
    (sheafSections (coherentTopology (CompHausLike.{u} P)) (Type (max u w))).obj
        (op (CompHausLike.of P PUnit.{u + 1})) ⋙
      CompHausLike.LocallyConstant.functor.{u, w} P hs ⟶
        𝟭 (Sheaf (coherentTopology (CompHausLike.{u} P)) (Type (max u w))) :=
  let _ := CompHausLike.preregular hs
  { app X := ObjectProperty.homMk (counitPresheafHom X.obj)
    naturality X Y g := by
      apply InducedCategory.hom_ext
      ext S f
      let f' : LocallyConstant S.unop (X.obj.obj (op (CompHausLike.of P PUnit.{u + 1}))) := f
      have hmap := CompHausLike.LocallyConstant.functor_map_hom_app.{u, w} P hs
        (g.hom.app (op (CompHausLike.of P PUnit.{u + 1}))) S
      change counitComponent S.unop Y.obj
          (((CompHausLike.LocallyConstant.functor.{u, w} P hs).map
            (g.hom.app (op (CompHausLike.of P PUnit.{u + 1})))).hom.app S f') =
        g.hom.app S (counitComponent S.unop X.obj f')
      rw [hmap]
      simp only [ConcreteCategory.hom_ofHom, TypeCat.Fun.coe_mk]
      exact (counitPresheafHom_natural_X g.hom S.unop f').symm }

/-- Defining equation for the underlying presheaf morphism of `compHausLikeCounit`. -/
theorem compHausLikeCounit_def
    (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)
    (X : have := CompHausLike.preregular hs
      Sheaf (coherentTopology (CompHausLike.{u} P)) (Type (max u w))) :
    have := CompHausLike.preregular hs
    ((compHausLikeCounit.{u, w} P hs).app X).hom = counitPresheafHom X.obj :=
  rfl

/-- Underlying presheaf morphism of `compHausLikeCounit` at a sheaf `X`. -/
@[simp]
theorem compHausLikeCounit_app_hom
    (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)
    (X : have := CompHausLike.preregular hs
      Sheaf (coherentTopology (CompHausLike.{u} P)) (Type (max u w))) :
    have := CompHausLike.preregular hs
    ((compHausLikeCounit.{u, w} P hs).app X).hom = counitPresheafHom X.obj :=
  rfl

end NaturalityX

/-- Naturality of `condensedSetCounitComponent` in the condensed set `X`. -/
theorem condensedSet_counit_natural_X {X Y : CondensedSet.{u}} (g : X ⟶ Y) (S : CompHaus.{u})
    (f : LocallyConstant S ((Condensed.underlying (Type (u + 1))).obj X)) :
    g.hom.app (op S) (condensedSetCounitComponent X S f) =
      condensedSetCounitComponent Y S (f.map ((Condensed.underlying (Type (u + 1))).map g)) :=
  counitPresheafHom_natural_X.{u, u + 1} g.hom S f

/-- The counit natural transformation `U ⋙ L ⟶ 𝟭 CondensedSet.{u}` for condensed sets. -/
@[expose] noncomputable def condensedSetCounit :
    Condensed.underlying (Type (u + 1)) ⋙ CondensedSet.LocallyConstant.functor.{u} ⟶
      𝟭 CondensedSet.{u} :=
  compHausLikeCounit.{u, u + 1} (fun _ ↦ True)
    (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)

/-- Defining equation for `condensedSetCounit` as a specialization of `compHausLikeCounit`. -/
theorem condensedSetCounit_def :
    condensedSetCounit.{u} =
      compHausLikeCounit.{u, u + 1} (fun _ ↦ True)
        (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp) :=
  rfl

/-- Underlying presheaf morphism of `condensedSetCounit` at a condensed set `X`. -/
@[simp]
theorem condensedSetCounit_app_hom (X : CondensedSet.{u}) :
    (condensedSetCounit.{u}.app X).hom = condensedSetCounitNaturalS X :=
  rfl

/-- The counit natural transformation `U ⋙ L ⟶ 𝟭 LightCondSet.{u}` for light condensed sets. -/
@[expose] noncomputable def lightCondSetCounit :
    LightCondensed.underlying (Type u) ⋙ LightCondSet.LocallyConstant.functor.{u} ⟶
      𝟭 LightCondSet.{u} :=
  compHausLikeCounit.{u, u} (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
    (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp)

/-- Defining equation for `lightCondSetCounit` as a specialization of `compHausLikeCounit`. -/
theorem lightCondSetCounit_def :
    lightCondSetCounit.{u} =
      compHausLikeCounit.{u, u} (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
        (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp) :=
  rfl

/-- Underlying presheaf morphism of `lightCondSetCounit` at a light condensed set `X`. -/
@[simp]
theorem lightCondSetCounit_app_hom (X : LightCondSet.{u}) :
    (lightCondSetCounit.{u}.app X).hom = lightCondSetCounitNaturalS X :=
  rfl

/-! ### Triangle identities -/

section Triangles

variable (P : TopCat.{u} → Prop)
  [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]
  [HasExplicitFiniteCoproducts.{0} P] [HasExplicitFiniteCoproducts.{u} P]
  [HasExplicitPullbacks.{u} P] [HasProp P PUnit.{u + 1}]
  (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)

/-- Left triangle identity `L(η_X) ≫ ε_{L(X)} = 𝟙_{L(X)}` for `compHausLikeUnit` and
`compHausLikeCounit`, proved by applying `presheaf_ext_fiber` to `f.map (η_X)`. -/
theorem compHausLike_left_triangle (X : Type (max u w)) :
    have := CompHausLike.preregular hs
    (CompHausLike.LocallyConstant.functor.{u, w} P hs).map ((compHausLikeUnit.{u, w} P hs).app X) ≫
      (compHausLikeCounit.{u, w} P hs).app
        ((CompHausLike.LocallyConstant.functor.{u, w} P hs).obj X) =
      𝟙 ((CompHausLike.LocallyConstant.functor.{u, w} P hs).obj X) := by
  let _ := CompHausLike.preregular hs
  apply InducedCategory.hom_ext
  ext S f
  have hmap := CompHausLike.LocallyConstant.functor_map_hom_app.{u, w} P hs
    ((compHausLikeUnit.{u, w} P hs).app X) S
  let LX := ((CompHausLike.LocallyConstant.functor.{u, w} P hs).obj X).obj
  let fη : LocallyConstant S.unop (LX.obj (op (CompHausLike.of P PUnit.{u + 1}))) :=
    f.map ((compHausLikeUnit.{u, w} P hs).app X)
  change counitComponent S.unop LX
    (((CompHausLike.LocallyConstant.functor.{u, w} P hs).map
      ((compHausLikeUnit.{u, w} P hs).app X)).hom.app S f) = f
  rw [hmap]
  change counitComponent S.unop LX fη = f
  apply presheaf_ext_fiber fη LX
  intro a
  rw [map_fiberSigmaIncl_counitComponent, counitFiberTuple_apply]
  have hmap₁ := CompHausLike.LocallyConstant.functor_obj_obj_map.{u, w} P hs X
    (CompHausLike.isTerminalPUnit.from (fiberSpace fη a)).op
  have hmap₂ := CompHausLike.LocallyConstant.functor_obj_obj_map.{u, w} P hs X
    (fiberSigmaIncl fη a).op
  change LX.map _ a.image = LX.map _ f
  rw [hmap₁, hmap₂]
  apply LocallyConstant.ext
  intro s
  let img : LocallyConstant (CompHausLike.of P PUnit.{u + 1}) X := a.image
  let f' : LocallyConstant S.unop X := f
  have hs_img : fη s.val = img := Function.Fiber.map_eq_image fη a s
  change img PUnit.unit = f' s.val
  rw [← hs_img]
  rfl

/-- Right triangle identity `η_{U(X)} ≫ U(ε_X) = 𝟙_{U(X)}` for `compHausLikeUnit` and
`compHausLikeCounit`, proved by applying `presheaf_ext_fiber` on the one-point space to
`η_{U(X)}(x)`. -/
theorem compHausLike_right_triangle
    (X : have := CompHausLike.preregular hs
      Sheaf (coherentTopology (CompHausLike.{u} P)) (Type (max u w))) :
    have := CompHausLike.preregular hs
    let U := (sheafSections (coherentTopology (CompHausLike.{u} P)) (Type (max u w))).obj
      (op (CompHausLike.of P PUnit.{u + 1}))
    (compHausLikeUnit.{u, w} P hs).app (U.obj X) ≫
      U.map ((compHausLikeCounit.{u, w} P hs).app X) = 𝟙 (U.obj X) := by
  let _ := CompHausLike.preregular hs
  intro U
  ext x
  let pt : CompHausLike.{u} P := CompHausLike.of P PUnit.{u + 1}
  let c : LocallyConstant pt (X.obj.obj (op pt)) := (compHausLikeUnit.{u, w} P hs).app _ x
  change counitComponent pt X.obj c = x
  apply presheaf_ext_fiber c X.obj
  intro a
  rw [map_fiberSigmaIncl_counitComponent, counitFiberTuple_apply]
  have hterm : CompHausLike.isTerminalPUnit.from (fiberSpace c a) = fiberSigmaIncl c a :=
    CompHausLike.isTerminalPUnit.hom_ext _ _
  have himg : a.image = x := by
    have hp := Function.Fiber.map_preimage_eq_image c a
    rw [← hp]
    rfl
  rw [hterm, himg]

end Triangles

/-- Left triangle identity `L(η_X) ≫ ε_{L(X)} = 𝟙_{L(X)}` for condensed sets. -/
theorem condensedSet_left_triangle (X : Type (u + 1)) :
    CondensedSet.LocallyConstant.functor.{u}.map (condensedSetUnit.{u}.app X) ≫
      condensedSetCounit.{u}.app (CondensedSet.LocallyConstant.functor.{u}.obj X) =
      𝟙 (CondensedSet.LocallyConstant.functor.{u}.obj X) :=
  compHausLike_left_triangle.{u, u + 1} (fun _ ↦ True)
    (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp) X

/-- Right triangle identity `η_{U(X)} ≫ U(ε_X) = 𝟙_{U(X)}` for condensed sets. -/
theorem condensedSet_right_triangle (X : CondensedSet.{u}) :
    condensedSetUnit.{u}.app ((Condensed.underlying (Type (u + 1))).obj X) ≫
      (Condensed.underlying (Type (u + 1))).map (condensedSetCounit.{u}.app X) =
      𝟙 ((Condensed.underlying (Type (u + 1))).obj X) :=
  compHausLike_right_triangle.{u, u + 1} (fun _ ↦ True)
    (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp) X

/-- Left triangle identity `L(η_X) ≫ ε_{L(X)} = 𝟙_{L(X)}` for light condensed sets. -/
theorem lightCondSet_left_triangle (X : Type u) :
    LightCondSet.LocallyConstant.functor.{u}.map (lightCondSetUnit.{u}.app X) ≫
      lightCondSetCounit.{u}.app (LightCondSet.LocallyConstant.functor.{u}.obj X) =
      𝟙 (LightCondSet.LocallyConstant.functor.{u}.obj X) :=
  compHausLike_left_triangle.{u, u}
    (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
    (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp) X

/-- Right triangle identity `η_{U(X)} ≫ U(ε_X) = 𝟙_{U(X)}` for light condensed sets. -/
theorem lightCondSet_right_triangle (X : LightCondSet.{u}) :
    lightCondSetUnit.{u}.app ((LightCondensed.underlying (Type u)).obj X) ≫
      (LightCondensed.underlying (Type u)).map (lightCondSetCounit.{u}.app X) =
      𝟙 ((LightCondensed.underlying (Type u)).obj X) :=
  compHausLike_right_triangle.{u, u}
    (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
    (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp) X

/-! ### Adjunction, uniqueness of adjoints, full faithfulness, and essential image -/

section Adjunction

variable (P : TopCat.{u} → Prop)
  [∀ (S : CompHausLike.{u} P) (p : S → Prop), HasProp P (Subtype p)]
  [HasExplicitFiniteCoproducts.{0} P] [HasExplicitFiniteCoproducts.{u} P]
  [HasExplicitPullbacks.{u} P] [HasProp P PUnit.{u + 1}]
  (hs : ∀ ⦃X Y : CompHausLike.{u} P⦄ (f : X ⟶ Y), EffectiveEpi f → Function.Surjective f)

/-- The adjunction `L ⊣ U` between `CompHausLike.LocallyConstant.functor P hs` and evaluation at
the one-point space, assembled directly from `compHausLikeUnit`, `compHausLikeCounit`,
`compHausLike_left_triangle`, and `compHausLike_right_triangle`. -/
@[expose] noncomputable def compHausLikeLocallyConstantAdj :
    have := CompHausLike.preregular hs
    CompHausLike.LocallyConstant.functor.{u, w} P hs ⊣
      (sheafSections (coherentTopology (CompHausLike.{u} P)) (Type (max u w))).obj
        (op (CompHausLike.of P PUnit.{u + 1})) :=
  let _ := CompHausLike.preregular hs
  { unit := compHausLikeUnit.{u, w} P hs
    counit := compHausLikeCounit.{u, w} P hs
    left_triangle_components := compHausLike_left_triangle.{u, w} P hs
    right_triangle_components := compHausLike_right_triangle.{u, w} P hs }

/-- Defining equation for the unit and counit of `compHausLikeLocallyConstantAdj`. -/
theorem compHausLikeLocallyConstantAdj_def :
    have := CompHausLike.preregular hs
    (compHausLikeLocallyConstantAdj.{u, w} P hs).unit = compHausLikeUnit.{u, w} P hs ∧
      (compHausLikeLocallyConstantAdj.{u, w} P hs).counit = compHausLikeCounit.{u, w} P hs :=
  ⟨rfl, rfl⟩

/-- The unit of `compHausLikeLocallyConstantAdj` is `compHausLikeUnit`. -/
theorem compHausLikeLocallyConstantAdj_unit :
    have := CompHausLike.preregular hs
    (compHausLikeLocallyConstantAdj.{u, w} P hs).unit = compHausLikeUnit.{u, w} P hs :=
  rfl

/-- The counit of `compHausLikeLocallyConstantAdj` is `compHausLikeCounit`. -/
theorem compHausLikeLocallyConstantAdj_counit :
    have := CompHausLike.preregular hs
    (compHausLikeLocallyConstantAdj.{u, w} P hs).counit = compHausLikeCounit.{u, w} P hs :=
  rfl

private theorem counit_eq_of_unit_eq {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj₁ adj₂ : F ⊣ G) (hunit : adj₁.unit = adj₂.unit) :
    adj₁.counit = adj₂.counit := by
  ext X
  apply (adj₁.homEquiv (G.obj X) X).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, adj₁.right_triangle_components, hunit,
    adj₂.right_triangle_components]

/-- Agreement of the unit of `compHausLikeLocallyConstantAdj` with Mathlib's
`CompHausLike.LocallyConstant.adjunction`. -/
theorem compHausLikeLocallyConstantAdj_unit_eq :
    have := CompHausLike.preregular hs
    (compHausLikeLocallyConstantAdj.{u, w} P hs).unit =
      (CompHausLike.LocallyConstant.adjunction.{u, w} P hs).unit := by
  let _ := CompHausLike.preregular hs
  ext X x
  rfl

/-- Agreement of the counit of `compHausLikeLocallyConstantAdj` with Mathlib's
`CompHausLike.LocallyConstant.adjunction`, deduced from `compHausLikeLocallyConstantAdj_unit_eq`
by uniqueness of the counit for a fixed unit. -/
theorem compHausLikeLocallyConstantAdj_counit_eq :
    have := CompHausLike.preregular hs
    (compHausLikeLocallyConstantAdj.{u, w} P hs).counit =
      (CompHausLike.LocallyConstant.adjunction.{u, w} P hs).counit := by
  let _ := CompHausLike.preregular hs
  exact counit_eq_of_unit_eq _ _ (compHausLikeLocallyConstantAdj_unit_eq.{u, w} P hs)

/-- Full faithfulness of `CompHausLike.LocallyConstant.functor P hs`, deduced from invertibility
of `compHausLikeUnit` via `compHausLikeUnitIso`. -/
@[expose] noncomputable def compHausLikeLocallyConstant_fullyFaithful :
    have := CompHausLike.preregular hs
    (CompHausLike.LocallyConstant.functor.{u, w} P hs).FullyFaithful := by
  let _ := CompHausLike.preregular hs
  have : IsIso (compHausLikeLocallyConstantAdj.{u, w} P hs).unit :=
    ⟨⟨(compHausLikeUnitIso.{u, w} P hs).inv,
      (compHausLikeUnitIso.{u, w} P hs).hom_inv_id,
      (compHausLikeUnitIso.{u, w} P hs).inv_hom_id⟩⟩
  exact (compHausLikeLocallyConstantAdj.{u, w} P hs).fullyFaithfulLOfIsIsoUnit

/-- Defining equation for `compHausLikeLocallyConstant_fullyFaithful`. -/
theorem compHausLikeLocallyConstant_fullyFaithful_def :
    have := CompHausLike.preregular hs
    compHausLikeLocallyConstant_fullyFaithful.{u, w} P hs =
      @Adjunction.fullyFaithfulLOfIsIsoUnit _ _ _ _ _ _
        (compHausLikeLocallyConstantAdj.{u, w} P hs)
        ⟨⟨(compHausLikeUnitIso.{u, w} P hs).inv,
          (compHausLikeUnitIso.{u, w} P hs).hom_inv_id,
          (compHausLikeUnitIso.{u, w} P hs).inv_hom_id⟩⟩ :=
  rfl

end Adjunction

/-- The adjunction `CondensedSet.LocallyConstant.functor ⊣ Condensed.underlying (Type (u + 1))`
assembled directly from `condensedSetUnit`, `condensedSetCounit`, `condensedSet_left_triangle`,
and `condensedSet_right_triangle`. -/
@[expose] noncomputable def condensedSetLocallyConstantAdj :
    CondensedSet.LocallyConstant.functor.{u} ⊣ Condensed.underlying (Type (u + 1)) where
  unit := condensedSetUnit.{u}
  counit := condensedSetCounit.{u}
  left_triangle_components := condensedSet_left_triangle.{u}
  right_triangle_components := condensedSet_right_triangle.{u}

/-- Defining equation for the unit and counit of `condensedSetLocallyConstantAdj`. -/
theorem condensedSetLocallyConstantAdj_def :
    condensedSetLocallyConstantAdj.{u}.unit = condensedSetUnit.{u} ∧
      condensedSetLocallyConstantAdj.{u}.counit = condensedSetCounit.{u} :=
  ⟨rfl, rfl⟩

/-- The unit of `condensedSetLocallyConstantAdj` is `condensedSetUnit`. -/
@[simp]
theorem condensedSetLocallyConstantAdj_unit :
    condensedSetLocallyConstantAdj.{u}.unit = condensedSetUnit.{u} :=
  rfl

/-- The counit of `condensedSetLocallyConstantAdj` is `condensedSetCounit`. -/
@[simp]
theorem condensedSetLocallyConstantAdj_counit :
    condensedSetLocallyConstantAdj.{u}.counit = condensedSetCounit.{u} :=
  rfl

/-- Agreement of the unit of `condensedSetLocallyConstantAdj` with Mathlib's
`CondensedSet.LocallyConstant.adjunction`. -/
theorem condensedSetLocallyConstantAdj_unit_eq :
    condensedSetLocallyConstantAdj.{u}.unit = CondensedSet.LocallyConstant.adjunction.{u}.unit :=
  compHausLikeLocallyConstantAdj_unit_eq.{u, u + 1} (fun _ ↦ True)
    (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)

/-- Agreement of the counit of `condensedSetLocallyConstantAdj` with Mathlib's
`CondensedSet.LocallyConstant.adjunction`. -/
theorem condensedSetLocallyConstantAdj_counit_eq :
    condensedSetLocallyConstantAdj.{u}.counit =
      CondensedSet.LocallyConstant.adjunction.{u}.counit :=
  compHausLikeLocallyConstantAdj_counit_eq.{u, u + 1} (fun _ ↦ True)
    (fun _ _ _ ↦ ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)

/-- The adjunction `LightCondSet.LocallyConstant.functor ⊣ LightCondensed.underlying (Type u)`
assembled directly from `lightCondSetUnit`, `lightCondSetCounit`, `lightCondSet_left_triangle`,
and `lightCondSet_right_triangle`. -/
@[expose] noncomputable def lightCondSetLocallyConstantAdj :
    LightCondSet.LocallyConstant.functor.{u} ⊣ LightCondensed.underlying (Type u) where
  unit := lightCondSetUnit.{u}
  counit := lightCondSetCounit.{u}
  left_triangle_components := lightCondSet_left_triangle.{u}
  right_triangle_components := lightCondSet_right_triangle.{u}

/-- Defining equation for the unit and counit of `lightCondSetLocallyConstantAdj`. -/
theorem lightCondSetLocallyConstantAdj_def :
    lightCondSetLocallyConstantAdj.{u}.unit = lightCondSetUnit.{u} ∧
      lightCondSetLocallyConstantAdj.{u}.counit = lightCondSetCounit.{u} :=
  ⟨rfl, rfl⟩

/-- The unit of `lightCondSetLocallyConstantAdj` is `lightCondSetUnit`. -/
@[simp]
theorem lightCondSetLocallyConstantAdj_unit :
    lightCondSetLocallyConstantAdj.{u}.unit = lightCondSetUnit.{u} :=
  rfl

/-- The counit of `lightCondSetLocallyConstantAdj` is `lightCondSetCounit`. -/
@[simp]
theorem lightCondSetLocallyConstantAdj_counit :
    lightCondSetLocallyConstantAdj.{u}.counit = lightCondSetCounit.{u} :=
  rfl

/-- Agreement of the unit of `lightCondSetLocallyConstantAdj` with Mathlib's
`LightCondSet.LocallyConstant.adjunction`. -/
theorem lightCondSetLocallyConstantAdj_unit_eq :
    lightCondSetLocallyConstantAdj.{u}.unit = LightCondSet.LocallyConstant.adjunction.{u}.unit :=
  compHausLikeLocallyConstantAdj_unit_eq.{u, u}
    (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
    (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp)

/-- Agreement of the counit of `lightCondSetLocallyConstantAdj` with Mathlib's
`LightCondSet.LocallyConstant.adjunction`. -/
theorem lightCondSetLocallyConstantAdj_counit_eq :
    lightCondSetLocallyConstantAdj.{u}.counit =
      LightCondSet.LocallyConstant.adjunction.{u}.counit :=
  compHausLikeLocallyConstantAdj_counit_eq.{u, u}
    (fun X ↦ TotallyDisconnectedSpace X ∧ SecondCountableTopology X)
    (fun _ _ _ ↦ (LightProfinite.effectiveEpi_iff_surjective _).mp)

/-- Natural isomorphism `CondensedSet.LocallyConstant.functor ≅ Condensed.discrete (Type (u + 1))`
obtained by uniqueness of left adjoints to `Condensed.underlying (Type (u + 1))`. -/
@[expose] noncomputable def condensedSetLocallyConstantIsoDiscrete :
    CondensedSet.LocallyConstant.functor.{u} ≅ Condensed.discrete (Type (u + 1)) :=
  condensedSetLocallyConstantAdj.{u}.leftAdjointUniq
    (Condensed.discreteUnderlyingAdj (Type (u + 1)))

/-- Defining equation for `condensedSetLocallyConstantIsoDiscrete`. -/
theorem condensedSetLocallyConstantIsoDiscrete_def :
    condensedSetLocallyConstantIsoDiscrete.{u} =
      condensedSetLocallyConstantAdj.{u}.leftAdjointUniq
        (Condensed.discreteUnderlyingAdj (Type (u + 1))) :=
  rfl

/-- Natural isomorphism
`LightCondSet.LocallyConstant.functor ≅ LightCondensed.discrete (Type u)` obtained by uniqueness
of left adjoints to `LightCondensed.underlying (Type u)`. -/
@[expose] noncomputable def lightCondSetLocallyConstantIsoDiscrete :
    LightCondSet.LocallyConstant.functor.{u} ≅ LightCondensed.discrete (Type u) :=
  lightCondSetLocallyConstantAdj.{u}.leftAdjointUniq
    (LightCondensed.discreteUnderlyingAdj (Type u))

/-- Defining equation for `lightCondSetLocallyConstantIsoDiscrete`. -/
theorem lightCondSetLocallyConstantIsoDiscrete_def :
    lightCondSetLocallyConstantIsoDiscrete.{u} =
      lightCondSetLocallyConstantAdj.{u}.leftAdjointUniq
        (LightCondensed.discreteUnderlyingAdj (Type u)) :=
  rfl

/-- Full faithfulness of `CondensedSet.LocallyConstant.functor`, proved from the natural
isomorphism `condensedSetUnitIso` on the unit of `condensedSetLocallyConstantAdj`. -/
@[expose] noncomputable def condensedSetLocallyConstant_fullyFaithful :
    CondensedSet.LocallyConstant.functor.{u}.FullyFaithful :=
  have : IsIso condensedSetLocallyConstantAdj.{u}.unit :=
    ⟨⟨condensedSetUnitIso.{u}.inv,
      condensedSetUnitIso.{u}.hom_inv_id,
      condensedSetUnitIso.{u}.inv_hom_id⟩⟩
  condensedSetLocallyConstantAdj.{u}.fullyFaithfulLOfIsIsoUnit

/-- Defining equation for `condensedSetLocallyConstant_fullyFaithful`. -/
theorem condensedSetLocallyConstant_fullyFaithful_def :
    condensedSetLocallyConstant_fullyFaithful.{u} =
      @Adjunction.fullyFaithfulLOfIsIsoUnit _ _ _ _ _ _
        condensedSetLocallyConstantAdj.{u}
        ⟨⟨condensedSetUnitIso.{u}.inv,
          condensedSetUnitIso.{u}.hom_inv_id,
          condensedSetUnitIso.{u}.inv_hom_id⟩⟩ :=
  rfl

/-- Fullness of `CondensedSet.LocallyConstant.functor` deduced from
`condensedSetLocallyConstant_fullyFaithful`. -/
theorem condensedSetLocallyConstant_full : CondensedSet.LocallyConstant.functor.{u}.Full :=
  condensedSetLocallyConstant_fullyFaithful.{u}.full

/-- Faithfulness of `CondensedSet.LocallyConstant.functor` deduced from
`condensedSetLocallyConstant_fullyFaithful`. -/
theorem condensedSetLocallyConstant_faithful : CondensedSet.LocallyConstant.functor.{u}.Faithful :=
  condensedSetLocallyConstant_fullyFaithful.{u}.faithful

/-- Full faithfulness of the constant condensed set functor `Condensed.discrete (Type (u + 1))`,
transported from `condensedSetLocallyConstant_fullyFaithful` along
`condensedSetLocallyConstantIsoDiscrete`. -/
@[expose] noncomputable def condensedSetDiscrete_fullyFaithful :
    (Condensed.discrete (Type (u + 1))).FullyFaithful :=
  condensedSetLocallyConstant_fullyFaithful.{u}.ofIso condensedSetLocallyConstantIsoDiscrete.{u}

/-- Defining equation for `condensedSetDiscrete_fullyFaithful`. -/
theorem condensedSetDiscrete_fullyFaithful_def :
    condensedSetDiscrete_fullyFaithful.{u} =
      condensedSetLocallyConstant_fullyFaithful.{u}.ofIso
        condensedSetLocallyConstantIsoDiscrete.{u} :=
  rfl

/-- Fullness of `Condensed.discrete (Type (u + 1))` deduced from
`condensedSetDiscrete_fullyFaithful`. -/
theorem condensedSetDiscrete_full : (Condensed.discrete (Type (u + 1))).Full :=
  condensedSetDiscrete_fullyFaithful.{u}.full

/-- Faithfulness of `Condensed.discrete (Type (u + 1))` deduced from
`condensedSetDiscrete_fullyFaithful`. -/
theorem condensedSetDiscrete_faithful : (Condensed.discrete (Type (u + 1))).Faithful :=
  condensedSetDiscrete_fullyFaithful.{u}.faithful

/-- Full faithfulness of `LightCondSet.LocallyConstant.functor`, proved from the natural
isomorphism `lightCondSetUnitIso` on the unit of `lightCondSetLocallyConstantAdj`. -/
@[expose] noncomputable def lightCondSetLocallyConstant_fullyFaithful :
    LightCondSet.LocallyConstant.functor.{u}.FullyFaithful :=
  have : IsIso lightCondSetLocallyConstantAdj.{u}.unit :=
    ⟨⟨lightCondSetUnitIso.{u}.inv,
      lightCondSetUnitIso.{u}.hom_inv_id,
      lightCondSetUnitIso.{u}.inv_hom_id⟩⟩
  lightCondSetLocallyConstantAdj.{u}.fullyFaithfulLOfIsIsoUnit

/-- Defining equation for `lightCondSetLocallyConstant_fullyFaithful`. -/
theorem lightCondSetLocallyConstant_fullyFaithful_def :
    lightCondSetLocallyConstant_fullyFaithful.{u} =
      @Adjunction.fullyFaithfulLOfIsIsoUnit _ _ _ _ _ _
        lightCondSetLocallyConstantAdj.{u}
        ⟨⟨lightCondSetUnitIso.{u}.inv,
          lightCondSetUnitIso.{u}.hom_inv_id,
          lightCondSetUnitIso.{u}.inv_hom_id⟩⟩ :=
  rfl

/-- Fullness of `LightCondSet.LocallyConstant.functor` deduced from
`lightCondSetLocallyConstant_fullyFaithful`. -/
theorem lightCondSetLocallyConstant_full : LightCondSet.LocallyConstant.functor.{u}.Full :=
  lightCondSetLocallyConstant_fullyFaithful.{u}.full

/-- Faithfulness of `LightCondSet.LocallyConstant.functor` deduced from
`lightCondSetLocallyConstant_fullyFaithful`. -/
theorem lightCondSetLocallyConstant_faithful :
    LightCondSet.LocallyConstant.functor.{u}.Faithful :=
  lightCondSetLocallyConstant_fullyFaithful.{u}.faithful

/-- Full faithfulness of the constant light condensed set functor
`LightCondensed.discrete (Type u)`, transported from `lightCondSetLocallyConstant_fullyFaithful`
along `lightCondSetLocallyConstantIsoDiscrete`. -/
@[expose] noncomputable def lightCondSetDiscrete_fullyFaithful :
    (LightCondensed.discrete (Type u)).FullyFaithful :=
  lightCondSetLocallyConstant_fullyFaithful.{u}.ofIso lightCondSetLocallyConstantIsoDiscrete.{u}

/-- Defining equation for `lightCondSetDiscrete_fullyFaithful`. -/
theorem lightCondSetDiscrete_fullyFaithful_def :
    lightCondSetDiscrete_fullyFaithful.{u} =
      lightCondSetLocallyConstant_fullyFaithful.{u}.ofIso
        lightCondSetLocallyConstantIsoDiscrete.{u} :=
  rfl

/-- Fullness of `LightCondensed.discrete (Type u)` deduced from
`lightCondSetDiscrete_fullyFaithful`. -/
theorem lightCondSetDiscrete_full : (LightCondensed.discrete (Type u)).Full :=
  lightCondSetDiscrete_fullyFaithful.{u}.full

/-- Faithfulness of `LightCondensed.discrete (Type u)` deduced from
`lightCondSetDiscrete_fullyFaithful`. -/
theorem lightCondSetDiscrete_faithful : (LightCondensed.discrete (Type u)).Faithful :=
  lightCondSetDiscrete_fullyFaithful.{u}.faithful

/-- A condensed set `X` is discrete if and only if it lies in the essential image of
`CondensedSet.LocallyConstant.functor`. -/
theorem isDiscrete_condensedSet_iff_essImage_locallyConstant (X : CondensedSet.{u}) :
    X.IsDiscrete ↔ CondensedSet.LocallyConstant.functor.{u}.essImage X := by
  have hess :
      CondensedSet.LocallyConstant.functor.{u}.essImage X ↔
        (Condensed.discrete (Type (u + 1))).essImage X := by
    rw [Functor.essImage_eq_of_natIso condensedSetLocallyConstantIsoDiscrete.{u}]
  exact ⟨fun ⟨h⟩ ↦ hess.mpr h, fun h ↦ ⟨hess.mp h⟩⟩

/-- A condensed set `X` is discrete if and only if there exists a set `X' : Type (u + 1)` and an
isomorphism `X ≅ CondensedSet.LocallyConstant.functor.obj X'`. -/
theorem isDiscrete_condensedSet_iff_exists_iso_locallyConstant (X : CondensedSet.{u}) :
    X.IsDiscrete ↔
      ∃ X' : Type (u + 1), Nonempty (X ≅ CondensedSet.LocallyConstant.functor.{u}.obj X') := by
  rw [isDiscrete_condensedSet_iff_essImage_locallyConstant]
  exact ⟨fun ⟨X', ⟨i⟩⟩ ↦ ⟨X', ⟨i.symm⟩⟩, fun ⟨X', ⟨i⟩⟩ ↦ ⟨X', ⟨i.symm⟩⟩⟩

/-- A light condensed set `X` is discrete if and only if it lies in the essential image of
`LightCondSet.LocallyConstant.functor`. -/
theorem isDiscrete_lightCondSet_iff_essImage_locallyConstant (X : LightCondSet.{u}) :
    X.IsDiscrete ↔ LightCondSet.LocallyConstant.functor.{u}.essImage X := by
  have hess :
      LightCondSet.LocallyConstant.functor.{u}.essImage X ↔
        (LightCondensed.discrete (Type u)).essImage X := by
    rw [Functor.essImage_eq_of_natIso lightCondSetLocallyConstantIsoDiscrete.{u}]
  exact ⟨fun ⟨h⟩ ↦ hess.mpr h, fun h ↦ ⟨hess.mp h⟩⟩

/-- A light condensed set `X` is discrete if and only if there exists a set `X' : Type u` and an
isomorphism `X ≅ LightCondSet.LocallyConstant.functor.obj X'`. -/
theorem isDiscrete_lightCondSet_iff_exists_iso_locallyConstant (X : LightCondSet.{u}) :
    X.IsDiscrete ↔
      ∃ X' : Type u, Nonempty (X ≅ LightCondSet.LocallyConstant.functor.{u}.obj X') := by
  rw [isDiscrete_lightCondSet_iff_essImage_locallyConstant]
  exact ⟨fun ⟨X', ⟨i⟩⟩ ↦ ⟨X', ⟨i.symm⟩⟩, fun ⟨X', ⟨i⟩⟩ ↦ ⟨X', ⟨i.symm⟩⟩⟩

end Papers.arxiv_2410_17847
