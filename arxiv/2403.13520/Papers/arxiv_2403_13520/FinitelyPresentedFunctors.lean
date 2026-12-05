module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Martsinkovsky, "The defect, the
   Malgrange functor, and linear control systems", arXiv:2403.13520 (v1),
   https://arxiv.org/abs/2403.13520v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import TauCeti.CategoryTheory.FinitelyPresentedFunctor.ProjectiveDimension

import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# Finitely Presented Functors and Auslander's Defect

This module formalizes Section 3 of Alex Martsinkovsky,
*The defect, the Malgrange functor, and linear control systems* (`arXiv:2403.13520v1`),
working over an arbitrary associative ring `Λ` (`ModuleCat.{v} Λ`).

## Main declarations

* `covYonedaObj`, `covYonedaMap`, `contraYonedaObj`, `contraYonedaMap`: covariant and
  contravariant representable functors `(X, -)` and `(-, X)` on `ModuleCat.{v} Λ` with values in
  `AddCommGrpCat.{v}`.
* `IsFinitelyGeneratedCovFunctor`, `IsFinitelyGeneratedContraFunctor`: finitely generated covariant
  and contravariant functors.
* `small_natTrans_of_isFinitelyGeneratedCovFunctor`,
  `small_natTrans_of_isFinitelyGeneratedContraFunctor`: the natural transformations out of a
  finitely generated functor into any functor form a `v`-small type.
* `IsFinitelyPresentedCovFunctor`, `IsFinitelyPresentedCovFunctor.isFinitelyGeneratedCovFunctor`,
  `IsFinitelyPresentedCovFunctor.additive`: finitely presented covariant functors
  `(X, -) ⟶ (Y, -) ⟶ F ⟶ 0`, their finite generation, and their additivity.
* `isFinitelyPresentedCovFunctor`, `FPCovFunctor`, `fpCovFunctorEquiv`: the category
  `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` of finitely presented covariant functors,
  bridged via `opOpEquivalence` to `TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ`.
* `fpCovFunctor_mono_iff_forall_mono_app`, `fpCovFunctor_epi_iff_forall_epi_app`,
  `fpCovFunctor_isIso_iff_forall_isIso_app`: componentwise characterization of monomorphisms,
  epimorphisms, and isomorphisms, together with `HasKernels (FPCovFunctor.{v} Λ)`,
  `HasCokernels (FPCovFunctor.{v} Λ)`, and `Abelian (FPCovFunctor.{v} Λ)`.
* `fpCovYoneda`, `projective_fpCovYoneda_obj`,
  `projective_fpCovFunctor_iff_exists_iso_covYoneda`: `FPCovFunctor.{v} Λ` has enough projectives,
  and its projective objects are precisely the representable functors up to isomorphism.
* `nonempty_iso_covYonedaObj_kernel_of_preservesFiniteLimits`,
  `exists_iso_covYoneda_of_preservesFiniteLimits`,
  `projective_fpCovFunctor_iff_preservesFiniteLimits`: left-exact finitely presented covariant
  functors are representable (specifically corepresented by `kernel f` for any presentation `f`).
* `fpCovDefect`, `subsingleton_fpCovDefect_iff_forall_injective_isZero`: Auslander's defect
  `w(F) = \ker f` of a finitely presented covariant functor vanishes if and only if `F` vanishes
  on all injective modules.
* `fpContraDefect`, `fpContraDefectIsoEval`, `isZero_fpContraDefect_iff_isZero_eval_regular`:
  Auslander's defect `v(F) = \mathrm{coker}\, f` of a finitely presented contravariant functor is
  naturally isomorphic (as an abelian group) to `F(\Lambda)` and vanishes if and only if `F`
  vanishes on the regular module `\Lambda`.

## Source correspondence

Complete coverage of Section 3 (, lines 337–428) of
`main.tex` (`arXiv:2403.13520v1`):
* Definition 3.1 (`line 341`): `IsFinitelyGeneratedCovFunctor`, `IsFinitelyGeneratedContraFunctor`.
* Proposition 3.2 (, `line 345`):
  `small_natTrans_of_isFinitelyGeneratedCovFunctor`,
  `small_natTrans_of_isFinitelyGeneratedContraFunctor`.
* Definition 3.3 (`\eqref{Eq:fp}`, `line 352`): `IsFinitelyPresentedCovFunctor`,
  `IsFinitelyPresentedCovFunctor.isFinitelyGeneratedCovFunctor`,
  `IsFinitelyPresentedCovFunctor.additive`, `FPCovFunctor`.
* Componentwise monomorphisms, epimorphisms, and isomorphisms (`line 363`):
  `fpCovFunctor_mono_iff_forall_mono_app`, `fpCovFunctor_epi_iff_forall_epi_app`,
  `fpCovFunctor_isIso_iff_forall_isIso_app`.
* Proposition 3.4 (`line 366`): `HasKernels (FPCovFunctor.{v} Λ)`,
  `HasCokernels (FPCovFunctor.{v} Λ)`.
* Proposition 3.5 (`line 374`): `Abelian (FPCovFunctor.{v} Λ)`.
* Proposition 3.6 (`line 382`): `EnoughProjectives (FPCovFunctor.{v} Λ)`,
  `projective_fpCovFunctor_iff_exists_iso_covYoneda`.
* Remark 3.7 (`line 390`): `nonempty_iso_covYonedaObj_kernel_of_preservesFiniteLimits`,
  `exists_iso_covYoneda_of_preservesFiniteLimits`,
  `projective_fpCovFunctor_iff_preservesFiniteLimits`.
* Definition 3.8 (`line 396`): `fpCovDefect`.
* Lemma 3.9 (`line 406`): `subsingleton_fpCovDefect_iff_forall_injective_isZero`.
* Definition 3.10 (`\eqref{Eq:fp-contra}`, `line 411`) & Lemma 3.11 (`lines 419–423`):
  `fpContraDefect`, `fpContraDefectIsoEval`, `isZero_fpContraDefect_iff_isZero_eval_regular`.

## Formalization Notes

None.
-/

public section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace Papers.arxiv_2403_13520

section ArbitraryRing

variable {Λ : Type u} [Ring Λ]

/-! ### Representable functors and finite generation (Definition 3.1 & Proposition 3.2) -/

/-- The covariant representable functor `(X, -) = \mathrm{Hom}_\Lambda(X, -)` on left
`\Lambda`-modules with values in `AddCommGrpCat.{v}`. -/
abbrev covYonedaObj (X : ModuleCat.{v} Λ) : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v} :=
  preadditiveCoyoneda.obj (op X)

/-- The natural transformation `(f, -) : (X, -) ⟶ (Y, -)` induced by precomposition with
`f : Y ⟶ X`. -/
abbrev covYonedaMap {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X) : covYonedaObj X ⟶ covYonedaObj Y :=
  preadditiveCoyoneda.map f.op

/-- The contravariant representable functor `(-, X) = \mathrm{Hom}_\Lambda(-, X)` on left
`\Lambda`-modules with values in `AddCommGrpCat.{v}`. -/
abbrev contraYonedaObj (X : ModuleCat.{v} Λ) : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v} :=
  preadditiveYoneda.obj X

/-- The natural transformation `(-, f) : (-, X) ⟶ (-, Y)` induced by postcomposition with
`f : X ⟶ Y`. -/
abbrev contraYonedaMap {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) :
    contraYonedaObj X ⟶ contraYonedaObj Y :=
  preadditiveYoneda.map f

/-- Two natural transformations out of `(X, -)` that agree on `𝟙 X` are equal. -/
theorem covYonedaObj_hom_ext {X : ModuleCat.{v} Λ} {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}}
    {α β : covYonedaObj X ⟶ F} (h : α.app X (𝟙 X) = β.app X (𝟙 X)) : α = β :=
  ((Functor.whiskeringRight (ModuleCat.{v} Λ) _ _).obj (forget AddCommGrpCat)).map_injective
    (coyonedaEquiv.injective h)

/-- A covariant functor `F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}` is finitely generated if it
admits an epimorphism from a representable functor `(X, -)`. -/
def IsFinitelyGeneratedCovFunctor (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) : Prop :=
  ∃ (X : ModuleCat.{v} Λ) (α : covYonedaObj X ⟶ F), Epi α

/-- A contravariant functor `F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}` is finitely generated if
it admits an epimorphism from a representable functor `(-, X)`. -/
abbrev IsFinitelyGeneratedContraFunctor (F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}) : Prop :=
  TauCeti.IsFinitelyGeneratedFunctor F

/-- A finitely generated covariant functor is additive. -/
theorem IsFinitelyGeneratedCovFunctor.additive {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}}
    (hF : IsFinitelyGeneratedCovFunctor F) : F.Additive := by
  obtain ⟨X, α, _⟩ := hF
  refine ⟨fun {Z W a b} ↦ ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (α.app Z)).1 inferInstance x
  simp only [AddCommGrpCat.hom_add_apply, ← NatTrans.naturality_apply, Functor.map_add, map_add]

/-- If `F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}` is finitely generated, then the type of natural
transformations `F ⟶ G` is `v`-small for every functor `G`. -/
theorem small_natTrans_of_isFinitelyGeneratedCovFunctor
    {F G : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (hF : IsFinitelyGeneratedCovFunctor F) :
    Small.{v} (F ⟶ G) := by
  obtain ⟨X, α, _⟩ := hF
  refine small_of_injective (f := fun g : F ⟶ G ↦ (α ≫ g).app X (𝟙 X)) fun g₁ g₂ h ↦ ?_
  exact (cancel_epi α).1 (covYonedaObj_hom_ext h)

/-- If `F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}` is finitely generated, then the type of
natural transformations `F ⟶ G` is `v`-small for every functor `G`. -/
theorem small_natTrans_of_isFinitelyGeneratedContraFunctor
    {F G : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}} (hF : IsFinitelyGeneratedContraFunctor F) :
    Small.{v} (F ⟶ G) := by
  obtain ⟨X, α, _⟩ := TauCeti.isFinitelyGeneratedFunctor_def.1 hF
  refine small_of_injective (f := fun g : F ⟶ G ↦ (α ≫ g).app (op X) (𝟙 X)) fun g₁ g₂ h ↦ ?_
  exact (cancel_epi α).1 (preadditiveYoneda_obj_hom_ext h)

/-! ### Finitely presented covariant functors and the abelian category `fp(Λ-Mod, Ab)`
(Definition 3.3, Propositions 3.4–3.6, Remark 3.7) -/

/-- A covariant functor `F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}` is finitely presented if there
is a morphism `f : Y ⟶ X` of left `\Lambda`-modules and an exact sequence
`(X, -) ⟶[covYonedaMap f] (Y, -) ⟶[p] F ⟶ 0`. -/
def IsFinitelyPresentedCovFunctor (F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) : Prop :=
  ∃ (X Y : ModuleCat.{v} Λ) (f : Y ⟶ X) (p : covYonedaObj Y ⟶ F)
    (h : covYonedaMap f ≫ p = 0), Epi p ∧ (ShortComplex.mk (covYonedaMap f) p h).Exact

/-- Every finitely presented covariant functor is finitely generated. -/
theorem IsFinitelyPresentedCovFunctor.isFinitelyGeneratedCovFunctor
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (hF : IsFinitelyPresentedCovFunctor F) :
    IsFinitelyGeneratedCovFunctor F := by
  obtain ⟨_, Y, _, p, _, hp, _⟩ := hF
  exact ⟨Y, p, hp⟩

/-- Every finitely presented covariant functor is additive. -/
theorem IsFinitelyPresentedCovFunctor.additive
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (hF : IsFinitelyPresentedCovFunctor F) :
    F.Additive :=
  hF.isFinitelyGeneratedCovFunctor.additive

/-- A covariant representable functor `(X, -)` is finitely presented. -/
theorem isFinitelyPresentedCovFunctor_covYonedaObj (X : ModuleCat.{v} Λ) :
    IsFinitelyPresentedCovFunctor (covYonedaObj X) := by
  have h0 : covYonedaMap (0 : X ⟶ X) = 0 := by
    simp [covYonedaMap, op_zero, Functor.map_zero]
  exact ⟨X, X, 0, 𝟙 _, by rw [h0, zero_comp], inferInstance,
    ShortComplex.exact_of_g_is_cokernel _ (CokernelCofork.IsColimit.ofId _ h0)⟩

/-- The property of being a finitely presented covariant functor on `ModuleCat.{v} Λ`. -/
abbrev isFinitelyPresentedCovFunctor :
    ObjectProperty (ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) :=
  IsFinitelyPresentedCovFunctor

private noncomputable def opOpFunctorEquiv :
    (ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}) ≌ ((ModuleCat.{v} Λ)ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{v}) :=
  ((opOpEquivalence (ModuleCat.{v} Λ)).congrLeft (E := AddCommGrpCat.{v})).symm

private noncomputable def whiskeredCovYonedaIsoContra (Y : ModuleCat.{v} Λ) :
    (opOpFunctorEquiv.{v} (Λ := Λ)).functor.obj (covYonedaObj Y) ≅
      preadditiveYoneda.obj (op Y) :=
  NatIso.ofComponents (fun _ ↦ AddEquiv.toAddCommGrpIso
    { toFun g := g.op
      invFun g := g.unop
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }) fun _ ↦ rfl

private lemma whiskeredCovYonedaIsoContra_naturality {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X) :
    (opOpFunctorEquiv.{v} (Λ := Λ)).functor.map (covYonedaMap f) ≫
      (whiskeredCovYonedaIsoContra Y).hom =
      (whiskeredCovYonedaIsoContra X).hom ≫ preadditiveYoneda.map f.op :=
  rfl

private lemma inverseImage_isFinitelyPresentedFunctor_eq :
    (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).inverseImage
      (opOpFunctorEquiv.{v} (Λ := Λ)).functor =
      isFinitelyPresentedCovFunctor.{v} (Λ := Λ) := by
  let E := opOpFunctorEquiv.{v} (Λ := Λ)
  ext F
  change TauCeti.IsFinitelyPresentedFunctor (E.functor.obj F) ↔ IsFinitelyPresentedCovFunctor F
  constructor
  · intro hF
    obtain ⟨X', Y', f', p', h', hp', hS'⟩ := TauCeti.isFinitelyPresentedFunctor_def.1 hF
    let X : ModuleCat.{v} Λ := X'.unop
    let Y : ModuleCat.{v} Λ := Y'.unop
    let f : Y ⟶ X := f'.unop
    have hX : op X = X' := op_unop X'
    have hY : op Y = Y' := op_unop Y'
    let eX : E.functor.obj (covYonedaObj X) ≅ preadditiveYoneda.obj X' :=
      whiskeredCovYonedaIsoContra X ≪≫ preadditiveYoneda.mapIso (eqToIso hX)
    let eY : E.functor.obj (covYonedaObj Y) ≅ preadditiveYoneda.obj Y' :=
      whiskeredCovYonedaIsoContra Y ≪≫ preadditiveYoneda.mapIso (eqToIso hY)
    have hnat : E.functor.map (covYonedaMap f) ≫ eY.hom = eX.hom ≫ preadditiveYoneda.map f' := by
      dsimp [eX, eY]
      rw [← Category.assoc, whiskeredCovYonedaIsoContra_naturality, Category.assoc]
      congr 1
    obtain ⟨p, hp⟩ := E.functor.map_surjective (eY.hom ≫ p')
    have hfp : covYonedaMap f ≫ p = 0 := E.functor.map_injective (by
      rw [Functor.map_comp, hp, reassoc_of% hnat, h', comp_zero, Functor.map_zero])
    have hp_epi : Epi p := by
      have : Epi (E.functor.map p) := by rw [hp]; infer_instance
      exact E.functor.epi_of_epi_map this
    let S₁ := ShortComplex.mk (covYonedaMap f) p hfp
    let S₂ := ShortComplex.mk (preadditiveYoneda.map f') p' h'
    let isoS : S₁.map E.functor ≅ S₂ :=
      ShortComplex.isoMk eX eY (Iso.refl _) hnat (by dsimp [S₁, S₂]; rw [hp, Category.comp_id])
    have hS₁ : S₁.Exact :=
      (S₁.exact_map_iff_of_faithful E.functor).1 ((ShortComplex.exact_iff_of_iso isoS).2 hS')
    exact ⟨X, Y, f, p, hfp, hp_epi, hS₁⟩
  · rintro ⟨X, Y, f, p, hfp, hp, hS⟩
    let p' : preadditiveYoneda.obj (op Y) ⟶ E.functor.obj F :=
      (whiskeredCovYonedaIsoContra Y).inv ≫ E.functor.map p
    have hnat : E.functor.map (covYonedaMap f) ≫ (whiskeredCovYonedaIsoContra Y).hom =
        (whiskeredCovYonedaIsoContra X).hom ≫ preadditiveYoneda.map f.op :=
      whiskeredCovYonedaIsoContra_naturality f
    have hnat' : preadditiveYoneda.map f.op ≫ (whiskeredCovYonedaIsoContra Y).inv =
        (whiskeredCovYonedaIsoContra X).inv ≫ E.functor.map (covYonedaMap f) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hnat]
    have h' : preadditiveYoneda.map f.op ≫ p' = 0 := by
      dsimp [p']
      rw [reassoc_of% hnat', ← Functor.map_comp, hfp, Functor.map_zero, comp_zero]
    let S₁ := ShortComplex.mk (covYonedaMap f) p hfp
    let S₂ := ShortComplex.mk (preadditiveYoneda.map f.op) p' h'
    let isoS : S₁.map E.functor ≅ S₂ :=
      ShortComplex.isoMk (whiskeredCovYonedaIsoContra X) (whiskeredCovYonedaIsoContra Y)
        (Iso.refl _) hnat (by simp [S₁, S₂, p'])
    have hS₂ : S₂.Exact :=
      (ShortComplex.exact_iff_of_iso isoS).1 (hS.map E.functor)
    exact TauCeti.isFinitelyPresentedFunctor_def.2
      ⟨op X, op Y, f.op, p', h', inferInstance, hS₂⟩

instance : (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).IsClosedUnderIsomorphisms := by
  rw [← inverseImage_isFinitelyPresentedFunctor_eq]
  infer_instance

end ArbitraryRing

/-- The category `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` of finitely presented
covariant functors `ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}`, realized as a full subcategory of the
functor category. -/
abbrev FPCovFunctor.{v', u'} (Λ : Type u') [Ring Λ] :=
  ObjectProperty.FullSubcategory (isFinitelyPresentedCovFunctor.{v', u'} (Λ := Λ))

section ArbitraryRing

variable {Λ : Type u} [Ring Λ]

/-- The equivalence between `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` and the
category of finitely presented contravariant functors on `(ModuleCat.{v} Λ)ᵒᵖ`, induced by
`opOpEquivalence`. -/
noncomputable def fpCovFunctorEquiv :
    FPCovFunctor.{v} Λ ≌ (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).FullSubcategory :=
  (opOpFunctorEquiv.{v} (Λ := Λ)).congrFullSubcategory inverseImage_isFinitelyPresentedFunctor_eq

open ZeroObject in
instance : (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ContainsZero where
  exists_zero := by
    let E := opOpFunctorEquiv.{v} (Λ := Λ)
    refine ⟨0, isZero_zero _, ?_⟩
    rw [← inverseImage_isFinitelyPresentedFunctor_eq]
    exact (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).prop_of_iso
      (E.functor.mapZeroObject).symm (TauCeti.isFinitelyPresentedFunctor _).prop_zero

instance : (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨_, k, hk, hF, hG⟩
    let E := opOpFunctorEquiv.{v} (Λ := Λ)
    rw [← inverseImage_isFinitelyPresentedFunctor_eq] at hF hG ⊢
    exact (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).prop_of_isLimit_kernelFork
      (k.mapIsLimit hk E.functor) hF hG

instance : (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨_, k, hk, hF, hG⟩
    let E := opOpFunctorEquiv.{v} (Λ := Λ)
    rw [← inverseImage_isFinitelyPresentedFunctor_eq] at hF hG ⊢
    exact (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).prop_of_isColimit_cokernelCofork
      (k.mapIsColimit hk E.functor) hF hG

instance : (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let E := opOpFunctorEquiv.{v} (Λ := Λ)
    have h₀ := p.prop_diag_obj (.mk .left)
    have h₁ := p.prop_diag_obj (.mk .right)
    let p' : (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).LimitOfShape
        (Discrete WalkingPair) (E.functor.obj X) :=
      { toLimitPresentation :=
          { diag := p.diag ⋙ E.functor
            π := (E.functor.mapCone { pt := X, π := p.π }).π
            isLimit := isLimitOfPreserves E.functor p.isLimit }
        prop_diag_obj j := by
          rcases j with ⟨_ | _⟩
          · simpa [← inverseImage_isFinitelyPresentedFunctor_eq] using h₀
          · simpa [← inverseImage_isFinitelyPresentedFunctor_eq] using h₁ }
    have h' :=
      (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).limitsOfShape_le
        (Discrete WalkingPair) (E.functor.obj X) ⟨p'⟩
    rwa [← inverseImage_isFinitelyPresentedFunctor_eq]

instance : (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).IsClosedUnderFiniteProducts := .mk'

/-- The category `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` of finitely presented
covariant functors has kernels. -/
noncomputable instance : HasKernels (FPCovFunctor.{v} Λ) :=
  inferInstance

/-- The category `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` of finitely presented
covariant functors has cokernels. -/
noncomputable instance : HasCokernels (FPCovFunctor.{v} Λ) :=
  inferInstance

/-- The category `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` of finitely presented
covariant functors is an abelian category. -/
noncomputable instance : Abelian (FPCovFunctor.{v} Λ) :=
  inferInstance

/-- A morphism in `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` is a monomorphism if and
only if each of its components is a monomorphism in `AddCommGrpCat.{v}`. -/
theorem fpCovFunctor_mono_iff_forall_mono_app {F G : FPCovFunctor.{v} Λ} (φ : F ⟶ G) :
    Mono φ ↔ ∀ X : ModuleCat.{v} Λ, Mono (φ.hom.app X) := by
  have :=
    (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).preservesMonomorphisms_ι_of_isNormalEpiCategory
  rw [← NatTrans.mono_iff_mono_app]
  refine ⟨fun h ↦ inferInstanceAs (Mono ((isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.map φ)),
    fun h ↦ (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.mono_of_mono_map h⟩

/-- A morphism in `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` is an epimorphism if and
only if each of its components is an epimorphism in `AddCommGrpCat.{v}`. -/
theorem fpCovFunctor_epi_iff_forall_epi_app {F G : FPCovFunctor.{v} Λ} (φ : F ⟶ G) :
    Epi φ ↔ ∀ X : ModuleCat.{v} Λ, Epi (φ.hom.app X) := by
  have :=
    (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).preservesEpimorphisms_ι_of_isNormalMonoCategory
  rw [← NatTrans.epi_iff_epi_app]
  refine ⟨fun h ↦ inferInstanceAs (Epi ((isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.map φ)),
    fun h ↦ (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.epi_of_epi_map h⟩

/-- A morphism in `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` is an isomorphism if and
only if each of its components is an isomorphism in `AddCommGrpCat.{v}`. -/
theorem fpCovFunctor_isIso_iff_forall_isIso_app {F G : FPCovFunctor.{v} Λ} (φ : F ⟶ G) :
    IsIso φ ↔ ∀ X : ModuleCat.{v} Λ, IsIso (φ.hom.app X) := by
  rw [← NatTrans.isIso_iff_isIso_app]
  exact ⟨fun ⟨ψ, h1, h2⟩ ↦ ⟨(isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.map ψ,
      by simpa using congrArg ((isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.map) h1,
      by simpa using congrArg ((isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.map) h2⟩,
    fun ⟨ψ, h1, h2⟩ ↦ ⟨(isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).homMk ψ,
      ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2⟩⟩

/-- The contravariant Yoneda embedding `(ModuleCat.{v} Λ)ᵒᵖ ⥤ FPCovFunctor.{v} Λ` sending `op X` to
the corepresentable functor `(X, -)`. -/
abbrev fpCovYoneda : (ModuleCat.{v} Λ)ᵒᵖ ⥤ FPCovFunctor.{v} Λ :=
  (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).lift preadditiveCoyoneda
    (fun X ↦ isFinitelyPresentedCovFunctor_covYonedaObj X.unop)

private noncomputable def fpCovYonedaCompEquivIso :
    (fpCovYoneda : (ModuleCat.{v} Λ)ᵒᵖ ⥤ FPCovFunctor.{v} Λ) ⋙ fpCovFunctorEquiv.functor ≅
      TauCeti.modYoneda :=
  (TauCeti.isFinitelyPresentedFunctor (ModuleCat.{v} Λ)ᵒᵖ).fullyFaithfulι.whiskeringRight _
    |>.preimageIso (NatIso.ofComponents (fun X ↦ whiskeredCovYonedaIsoContra X.unop)
      fun f ↦ whiskeredCovYonedaIsoContra_naturality f.unop)

private lemma projective_fpCovFunctor_iff (F : FPCovFunctor.{v} Λ) :
    Projective F ↔ Projective (fpCovFunctorEquiv.functor.obj F) :=
  ⟨fun hF ↦ fpCovFunctorEquiv.toAdjunction.map_projective F hF,
   fun hEF ↦ Projective.of_iso (fpCovFunctorEquiv.unitIso.app F)
     (fpCovFunctorEquiv.symm.toAdjunction.map_projective (fpCovFunctorEquiv.functor.obj F) hEF)⟩

/-- Every representable functor `(X, -)` is a projective object of
`\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})`. -/
instance projective_fpCovYoneda_obj (X : ModuleCat.{v} Λ) :
    Projective (fpCovYoneda.obj (op X)) :=
  (projective_fpCovFunctor_iff _).2
    (Projective.of_iso (fpCovYonedaCompEquivIso.app (op X)).symm inferInstance)

/-- The category `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` has enough
projectives. -/
instance : EnoughProjectives (FPCovFunctor.{v} Λ) :=
  fpCovFunctorEquiv.enoughProjectives_iff.2 inferInstance

/-- An object of `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` is projective if and
only if it is isomorphic to a representable functor `(X, -)`. -/
theorem projective_fpCovFunctor_iff_exists_iso_covYoneda (F : FPCovFunctor.{v} Λ) :
    Projective F ↔ ∃ (X : ModuleCat.{v} Λ), Nonempty (F.obj ≅ covYonedaObj X) := by
  rw [projective_fpCovFunctor_iff, TauCeti.projective_iff_mem_essImage_modYoneda]
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    have e' : fpCovYoneda.obj X ≅ F :=
      fpCovFunctorEquiv.fullyFaithfulFunctor.preimageIso
        (fpCovYonedaCompEquivIso.app X ≪≫ e)
    exact ⟨X.unop, ⟨(isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).ι.mapIso e'.symm⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    have e' : fpCovYoneda.obj (op X) ≅ F :=
      (isFinitelyPresentedCovFunctor.{v} (Λ := Λ)).fullyFaithfulι.preimageIso e.symm
    exact ⟨op X, ⟨(fpCovYonedaCompEquivIso.app (op X)).symm ≪≫ fpCovFunctorEquiv.functor.mapIso e'⟩⟩

/-! ### Left-exact finitely presented functors (Remark 3.7) -/

/-- If `F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}` has an exact presentation
`(X, -) ⟶[covYonedaMap f] (Y, -) ⟶[p] F ⟶ 0` and preserves finite limits, then `F` is isomorphic
to `(kernel f, -)`. -/
theorem nonempty_iso_covYonedaObj_kernel_of_preservesFiniteLimits
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} [PreservesFiniteLimits F]
    {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X) (p : covYonedaObj Y ⟶ F)
    (h : covYonedaMap f ≫ p = 0) [Epi p]
    (hS : (ShortComplex.mk (covYonedaMap f) p h).Exact) :
    Nonempty (F ≅ covYonedaObj (kernel f)) := by
  have hF_add : F.Additive := Functor.additive_of_preserves_binary_products F
  have hF_zero : ∀ {A B : ModuleCat.{v} Λ}, F.map (0 : A ⟶ B) = 0 := fun {_ _} ↦ by simp
  let x : F.obj Y := p.app Y (𝟙 Y)
  have hfx : F.map f x = 0 := by
    have h1 : F.map f x = p.app X f :=
      (ConcreteCategory.congr_hom (p.naturality f) (𝟙 Y)).symm.trans
        (congrArg (p.app X) (Category.id_comp f))
    have h2 : p.app X f = (covYonedaMap f ≫ p).app X (𝟙 X) :=
      congrArg (p.app X) (Category.comp_id f).symm
    rw [h1, h2, h]
    rfl
  have hk : IsLimit (KernelFork.ofι (F.map (kernel.ι f))
      (by rw [← Functor.map_comp, kernel.condition, hF_zero])) := by
    have hlim := isLimitOfPreserves F (limit.isLimit (parallelPair f 0))
    let mkCone (s : KernelFork (F.map f)) : Cone (parallelPair f 0 ⋙ F) :=
      { pt := s.pt
        π :=
          { app j := match j with | .zero => s.ι | .one => 0
            naturality {j j'} u := by
              rcases j with _ | _ <;> rcases j' with _ | _ <;> cases u
              · simp
              · simp
              · simp
              · simp } }
    refine Fork.IsLimit.mk _
      (fun s ↦ hlim.lift (mkCone s))
      (fun s ↦ hlim.fac (mkCone s) WalkingParallelPair.zero)
      (fun s m hm ↦ hlim.hom_ext fun j ↦ ?_)
    rcases j with _ | _
    · exact hm.trans (hlim.fac (mkCone s) WalkingParallelPair.zero).symm
    · simp [mkCone, kernel.condition]
  have hS_F : (ShortComplex.mk (F.map (kernel.ι f)) (F.map f)
      (by rw [← Functor.map_comp, kernel.condition, hF_zero])).Exact :=
    ShortComplex.exact_of_f_is_kernel _ hk
  obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 hS_F x hfx
  let qApp (Z : ModuleCat.{v} Λ) : (kernel f ⟶ Z) →+ F.obj Z :=
    { toFun g := F.map g y
      map_zero' := by rw [hF_zero]; simp
      map_add' g₁ g₂ := by rw [hF_add.map_add]; simp }
  let q : covYonedaObj (kernel f) ⟶ F :=
    { app Z := AddCommGrpCat.ofHom (qApp Z)
      naturality Z W u := by
        ext (g : kernel f ⟶ Z)
        exact ConcreteCategory.congr_hom (F.map_comp g u) y }
  have hιq : covYonedaMap (kernel.ι f) ≫ q = p := by
    refine covYonedaObj_hom_ext ?_
    change F.map (kernel.ι f ≫ 𝟙 Y) y = p.app Y (𝟙 Y)
    rw [Category.comp_id]
    exact hy
  have hq_epi : Epi q := by
    have : Epi (covYonedaMap (kernel.ι f) ≫ q) := by rw [hιq]; infer_instance
    exact epi_of_epi_fac hιq
  have hq_mono : Mono q := by
    rw [NatTrans.mono_iff_mono_app]
    intro Z
    rw [AddCommGrpCat.mono_iff_injective]
    refine (injective_iff_map_eq_zero (q.app Z).hom).2 fun (g : kernel f ⟶ Z) hg ↦ ?_
    let P : ModuleCat.{v} Λ := pushout (kernel.ι f) g
    let inl : Y ⟶ P := pushout.inl (kernel.ι f) g
    let inr : Z ⟶ P := pushout.inr (kernel.ι f) g
    have hpush : kernel.ι f ≫ inl = g ≫ inr := pushout.condition
    have hinl_x : F.map inl x = 0 := by
      have hy' : (F.map (kernel.ι f)) y = x := hy
      rw [← hy', ← ConcreteCategory.comp_apply, ← Functor.map_comp, hpush, Functor.map_comp,
        ConcreteCategory.comp_apply]
      change F.map inr (q.app Z g) = 0
      rw [hg, map_zero]
    have hpinl : p.app P inl = 0 := by
      have h1 : p.app P inl = F.map inl x :=
        ConcreteCategory.congr_hom (p.naturality inl) (𝟙 Y)
      rw [h1, hinl_x]
    obtain ⟨(k : X ⟶ P), hk_eq⟩ := ((ShortComplex.ab_exact_iff _).1
      (hS.map ((evaluation _ _).obj P)) inl) hpinl
    change f ≫ k = inl at hk_eq
    have hginr : g ≫ inr = 0 := by
      rw [← hpush, ← hk_eq, ← Category.assoc, kernel.condition, zero_comp]
    exact (cancel_mono inr).1 (hginr.trans zero_comp.symm)
  have : IsIso q := isIso_of_mono_of_epi q
  exact ⟨(asIso q).symm⟩

/-- Any finitely presented covariant functor `F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}` preserving
finite limits is representable. -/
theorem exists_iso_covYoneda_of_preservesFiniteLimits
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}} (hF : IsFinitelyPresentedCovFunctor F)
    [PreservesFiniteLimits F] :
    ∃ (X : ModuleCat.{v} Λ), Nonempty (F ≅ covYonedaObj X) := by
  obtain ⟨X, Y, f, p, h, hp, hS⟩ := hF
  exact ⟨kernel f, nonempty_iso_covYonedaObj_kernel_of_preservesFiniteLimits f p h hS⟩

/-- An object of `\mathrm{fp}(\Lambda\text{-}\mathrm{Mod}, \mathbf{Ab})` is projective if and
only if its underlying functor preserves finite limits. -/
theorem projective_fpCovFunctor_iff_preservesFiniteLimits (F : FPCovFunctor.{v} Λ) :
    Projective F ↔ PreservesFiniteLimits F.obj := by
  rw [projective_fpCovFunctor_iff_exists_iso_covYoneda]
  refine ⟨?_, fun h ↦ exists_iso_covYoneda_of_preservesFiniteLimits F.property⟩
  rintro ⟨X, ⟨e⟩⟩
  have : PreservesLimits F.obj := preservesLimits_of_natIso e.symm
  infer_instance

/-! ### Auslander's defect for covariant functors (Definition 3.8 & Lemma 3.9) -/

/-- Auslander's defect `w(F) := \ker f` of a finitely presented covariant functor with
presentation `(X, -) ⟶[covYonedaMap f] (Y, -) ⟶ F ⟶ 0`. -/
def fpCovDefect {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X) : Submodule Λ Y :=
  LinearMap.ker f.hom

@[simp]
theorem mem_fpCovDefect_iff {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X) {y : Y} :
    y ∈ fpCovDefect f ↔ f.hom y = 0 := by
  rfl

/-- Auslander's defect `w(F) = \ker f` is subsingleton (zero) if and only if `f` is a
monomorphism in `ModuleCat.{v} Λ`. -/
theorem subsingleton_fpCovDefect_iff_mono {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X) :
    Subsingleton (fpCovDefect f) ↔ Mono f := by
  rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  refine ⟨fun h y hy ↦ ?_,
    fun h ↦ ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext ((h a ha).trans (h b hb).symm)⟩⟩
  have hsub : (⟨y, hy⟩ : fpCovDefect f) = 0 := Subsingleton.elim _ _
  exact congrArg Subtype.val hsub

/-- The defect `w(F) = \ker f` of a finitely presented covariant functor `F` is zero if and only if
`F` vanishes on every injective left `\Lambda`-module. -/
theorem subsingleton_fpCovDefect_iff_forall_injective_isZero [Small.{v} Λ]
    {F : ModuleCat.{v} Λ ⥤ AddCommGrpCat.{v}}
    {X Y : ModuleCat.{v} Λ} (f : Y ⟶ X) (p : covYonedaObj Y ⟶ F)
    (h : covYonedaMap f ≫ p = 0) [Epi p]
    (hS : (ShortComplex.mk (covYonedaMap f) p h).Exact) :
    Subsingleton (fpCovDefect f) ↔ ∀ (I : ModuleCat.{v} Λ), Injective I → IsZero (F.obj I) := by
  rw [subsingleton_fpCovDefect_iff_mono]
  constructor
  · intro hf I hI
    refine (IsZero.iff_id_eq_zero _).2 ?_
    ext z
    obtain ⟨g, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (p.app I)).1 inferInstance z
    obtain ⟨k, rfl⟩ := hI.factors g f
    exact congrArg (fun α : covYonedaObj X ⟶ F ↦ α.app I k) h
  · intro hI
    obtain ⟨P⟩ := EnoughInjectives.presentation Y
    have hzero : IsZero (F.obj P.J) := hI P.J P.injective
    have hp : p.app P.J P.f = 0 :=
      ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1 hzero) (p.app P.J P.f)
    obtain ⟨g, hg⟩ := (ShortComplex.ab_exact_iff _).1 (hS.map ((evaluation _ _).obj P.J))
      (x₂ := P.f) hp
    have hfg : f ≫ g = P.f := hg
    exact mono_of_mono_fac hfg

end ArbitraryRing

/-! ### Auslander's defect for contravariant functors (Definition 3.10 & Lemma 3.11) -/

section RegularModule

variable {Λ : Type v} [Ring Λ]

/-- Auslander's defect `v(F) := \mathrm{coker}\, f` of a finitely presented contravariant functor
with presentation `(-, X) ⟶[contraYonedaMap f] (-, Y) ⟶ F ⟶ 0`. -/
noncomputable def fpContraDefect {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) : ModuleCat.{v} Λ :=
  cokernel f

private def contraYonedaEvalRegularIso (M : ModuleCat.{v} Λ) :
    (contraYonedaObj M).obj (op (ModuleCat.of Λ Λ)) ≅
      (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}).obj M :=
  AddEquiv.toAddCommGrpIso
    { toFun φ := φ.hom 1
      invFun m := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)
      left_inv φ := ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
        simp [LinearMap.toSpanSingleton_apply, ← map_smul]
      right_inv m := by
        simp [LinearMap.toSpanSingleton_apply]
      map_add' _ _ := rfl }

private lemma contraYonedaEvalRegularIso_naturality {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) :
    (contraYonedaMap f).app (op (ModuleCat.of Λ Λ)) ≫ (contraYonedaEvalRegularIso Y).hom =
      (contraYonedaEvalRegularIso X).hom ≫
        (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}).map f :=
  rfl

/-- For any exact presentation `(-, X) ⟶[contraYonedaMap f] (-, Y) ⟶[p] F ⟶ 0`, the defect
`v(F) = \mathrm{coker}\, f` is isomorphic as an abelian group to `F(\Lambda)`. -/
noncomputable def fpContraDefectIsoEval
    {F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) (p : contraYonedaObj Y ⟶ F)
    (h : contraYonedaMap f ≫ p = 0) [Epi p]
    (hS : (ShortComplex.mk (contraYonedaMap f) p h).Exact) :
    (forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}).obj (fpContraDefect f) ≅
      F.obj (op (ModuleCat.of Λ Λ)) := by
  let U := forget₂ (ModuleCat.{v} Λ) AddCommGrpCat.{v}
  let Reg := op (ModuleCat.of Λ Λ)
  have hU_epi : Epi (U.map (cokernel.π f)) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    exact (ModuleCat.epi_iff_surjective (cokernel.π f)).1 inferInstance
  have hU_exact : (ShortComplex.mk (U.map f) (U.map (cokernel.π f))
      (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro y hy
    have hy' : (cokernel.π f) y = 0 := hy
    have hq : (LinearMap.range f.hom).mkQ y = 0 := by
      have h1 := ConcreteCategory.congr_hom (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom f) y
      rw [ConcreteCategory.comp_apply, hy', map_zero] at h1
      exact h1.symm
    exact (Submodule.Quotient.mk_eq_zero _).1 hq
  have hc₁ : IsColimit (CokernelCofork.ofπ (U.map (cokernel.π f))
      (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])) :=
    ShortComplex.Exact.gIsCokernel hU_exact
  have : Epi (((ShortComplex.mk (contraYonedaMap f) p h).map
      ((evaluation (ModuleCat.{v} Λ)ᵒᵖ AddCommGrpCat.{v}).obj Reg)).g) :=
    inferInstanceAs (Epi (p.app Reg))
  have hc₂ : IsColimit (CokernelCofork.ofπ (p.app Reg) (congrArg (fun α ↦ α.app Reg) h)) :=
    ShortComplex.Exact.gIsCokernel
      (hS.map ((evaluation (ModuleCat.{v} Λ)ᵒᵖ AddCommGrpCat.{v}).obj Reg))
  have hReg : (contraYonedaMap f).app Reg ≫ p.app Reg = 0 :=
    congrArg (fun α ↦ α.app Reg) h
  have hc₂' : IsColimit (CokernelCofork.ofπ
      ((contraYonedaEvalRegularIso Y).inv ≫ p.app Reg)
      (by
        have hnat : U.map f ≫ (contraYonedaEvalRegularIso Y).inv =
            (contraYonedaEvalRegularIso X).inv ≫ (contraYonedaMap f).app Reg := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
            contraYonedaEvalRegularIso_naturality]
        rw [reassoc_of% hnat, hReg, comp_zero])) :=
    CokernelCofork.isColimitOfIsColimitOfIff hc₂ (U.map f) (contraYonedaEvalRegularIso Y).symm
      fun W ψ ↦ by
        have hnat : (contraYonedaMap f).app Reg ≫ (contraYonedaEvalRegularIso Y).hom =
            (contraYonedaEvalRegularIso X).hom ≫ U.map f :=
          contraYonedaEvalRegularIso_naturality f
        rw [Iso.symm_hom]
        constructor
        · intro hψ
          rw [← cancel_epi (contraYonedaEvalRegularIso X).hom, ← reassoc_of% hnat]
          simp only [Iso.hom_inv_id_assoc, hψ, comp_zero]
        · intro hψ
          rw [← cancel_epi (contraYonedaEvalRegularIso X).inv, ← Category.assoc]
          have : (contraYonedaEvalRegularIso X).inv ≫ (contraYonedaMap f).app Reg =
              U.map f ≫ (contraYonedaEvalRegularIso Y).inv := by
            rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hnat]
          rw [this, Category.assoc, hψ, comp_zero]
  exact hc₁.coconePointUniqueUpToIso hc₂'

/-- The defect `v(F) = \mathrm{coker}\, f` of a finitely presented contravariant functor `F` is
zero if and only if `F` vanishes on the regular module `\Lambda`. -/
theorem isZero_fpContraDefect_iff_isZero_eval_regular
    {F : (ModuleCat.{v} Λ)ᵒᵖ ⥤ AddCommGrpCat.{v}}
    {X Y : ModuleCat.{v} Λ} (f : X ⟶ Y) (p : contraYonedaObj Y ⟶ F)
    (h : contraYonedaMap f ≫ p = 0) [Epi p]
    (hS : (ShortComplex.mk (contraYonedaMap f) p h).Exact) :
    IsZero (fpContraDefect f) ↔ IsZero (F.obj (op (ModuleCat.of Λ Λ))) := by
  rw [(fpContraDefectIsoEval f p h hS).isZero_iff.symm, IsZero.iff_id_eq_zero,
    IsZero.iff_id_eq_zero]
  constructor
  · intro hU
    ext x
    exact ConcreteCategory.congr_hom hU x
  · intro hM
    ext x
    exact ConcreteCategory.congr_hom hM x

end RegularModule

end Papers.arxiv_2403_13520
