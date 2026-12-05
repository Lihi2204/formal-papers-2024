module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dagur Asgeirsson, "A formal
   characterization of discrete condensed objects", arXiv:2410.17847 (v1),
   https://arxiv.org/abs/2410.17847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Condensed.Discrete.Colimit
public import Mathlib.Topology.Category.Profinite.Extend
public import Papers.arxiv_2410_17847.Sheafification
public import Papers.arxiv_2410_17847.LocallyConstant

/-!
# Colimit Characterization of Discrete Condensed Sets and Light Condensed Sets

This module formalizes Section 5 (`5-colimit.tex`) of Dagur Asgeirsson, *"A formal
characterization of discrete condensed objects"* (`arXiv:2410.17847v1`), proving that a
condensed set or light condensed set is discrete if and only if its underlying presheaf takes
profinite (resp. sequential light profinite) limits of finite discrete sets to colimits.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `discreteQuotient_proj_surjective`, `discreteQuotient_proj_isQuotientMap`,
  `discreteQuotient_le_iff`, `discreteQuotient_isCofiltered`, `discreteQuotient_ofLE_proj_comp`,
  `profinite_fintypeDiagram_obj`, `profinite_asLimitCone_isLimit`,
  `lightProfinite_asLimitCone_isLimit`, `locallyConstant_factors_through_limit`,
  `profinite_hom_factors_through_limit`: discrete quotients, cofiltered limits, and
  factorizations (`subsec:profinite_as_limit`).
* `profiniteLimitCocone`, `lightProfiniteLimitCocone`, `SatisfiesColimitCondition`,
  `SatisfiesLightColimitCondition`, `isColimit_profiniteLimitCocone_iff_isIso_colimitDesc`,
  `isColimit_lightProfiniteLimitCocone_iff_isIso_colimitDesc`: limit cocones and the colimit
  condition (`const:cocone`, `def:colimit_condition`, `rem:cocone_vs_informal`).
* `locallyConstantPresheaf_isColimit_of_cofiltered`, `satisfiesColimitCondition_of_isDiscrete`,
  `presheafIsoLeftKanExtension`, `finSetPowPresheaf`, `restrictFinSetIsoFinSetPow`,
  `finSetPowIsoLocallyConstant`, `lanMiddleIsoOfColimitCondition`, `lanLocallyConstantIso`,
  `presheafIsoLocallyConstantOfColimitCondition`,
  `mem_locallyConstant_essImage_of_colimitCondition`,
  `isDiscrete_condensedSet_iff_colimitCondition` (and `LightProfinite` counterparts): forward
  proof and 3-step Kan extension chain (`subsec:proof`).
* `extendFunctor`, `extendFunctor_initial`, `extendFunctorOp`, `extendFunctorOp_final`,
  `extendCocone`, `isColimitExtendCocone`, `extendCone`, `isLimitExtendCone`,
  `profiniteStructuredArrowLimitCone`, `profiniteStructuredArrowIsLimit` (and `LightProfinite`
  counterparts): comma-category initiality/finality and cone/cocone extensions (`Extend`).
-/

public section

namespace Papers.arxiv_2410_17847

open CategoryTheory Limits Functor FintypeCat Opposite

universe u v w

/-! ### Profinite sets as limits of discrete quotients -/

/-- The quotient projection from a topological space onto a discrete quotient is surjective. -/
theorem discreteQuotient_proj_surjective {X : Type*} [TopologicalSpace X]
    (r : DiscreteQuotient X) : Function.Surjective r.proj := r.proj_surjective

/-- The quotient projection from a topological space onto a discrete quotient is a quotient map. -/
theorem discreteQuotient_proj_isQuotientMap {X : Type*} [TopologicalSpace X]
    (r : DiscreteQuotient X) : Topology.IsQuotientMap r.proj := r.proj_isQuotientMap

/-- A discrete quotient carries the discrete topology. -/
theorem discreteQuotient_discreteTopology {X : Type*} [TopologicalSpace X]
    (r : DiscreteQuotient X) : DiscreteTopology r := inferInstance

/-- The order `r ≤ s` on discrete quotients holds iff `r` refines `s` as an equivalence relation. -/
theorem discreteQuotient_le_iff {X : Type*} [TopologicalSpace X] (r s : DiscreteQuotient X) :
    r ≤ s ↔ ∀ x y : X, r.toSetoid x y → s.toSetoid x y := Iff.rfl

/-- The category of discrete quotients of a topological space is cofiltered. -/
theorem discreteQuotient_isCofiltered (X : Type*) [TopologicalSpace X] :
    IsCofiltered (DiscreteQuotient X) := inferInstance

/-- Function-level compatibility of `DiscreteQuotient.ofLE h` with `r.proj` and `s.proj`. -/
theorem discreteQuotient_ofLE_proj_comp {X : Type*} [TopologicalSpace X] {r s : DiscreteQuotient X}
    (h : r ≤ s) : DiscreteQuotient.ofLE h ∘ r.proj = s.proj := DiscreteQuotient.ofLE_comp_proj h

/-- The underlying set of `S.fintypeDiagram.obj r` is the discrete quotient `r`. -/
theorem profinite_fintypeDiagram_obj (S : Profinite.{u}) (r : DiscreteQuotient S) :
    (S.fintypeDiagram.obj r : Type u) = r := rfl

/-- Every profinite set `S` is the limit in `Profinite` of its diagram of discrete quotients. -/
noncomputable def profinite_asLimitCone_isLimit (S : Profinite.{u}) : IsLimit S.asLimitCone :=
  S.asLimit

/-- Every light profinite set `S` is the limit in `LightProfinite` of its sequential diagram. -/
noncomputable def lightProfinite_asLimitCone_isLimit (S : LightProfinite.{u}) :
    IsLimit S.asLimitCone := S.asLimit

/-- Any locally constant map from a cofiltered limit of profinite sets factors through a
projection. -/
theorem locallyConstant_factors_through_limit {I : Type u} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ Profinite.{max u w}} (c : Cone F) (hc : IsLimit c)
    {α : Type*} (f : LocallyConstant c.pt α) :
    ∃ (i : I) (g : LocallyConstant (F.obj i) α),
      f = g.comap (c.π.app i).hom.hom := Profinite.exists_locallyConstant c hc f

/-- Any `Profinite` morphism from a cofiltered limit to a finite set factors through a
projection. -/
theorem profinite_hom_factors_through_limit {I : Type u} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ FintypeCat.{max u w}} (c : Cone (F ⋙ toProfinite)) (hc : IsLimit c)
    {X : FintypeCat.{max u w}} (f : c.pt ⟶ toProfinite.obj X) :
    ∃ (i : I) (g : F.obj i ⟶ X), f = c.π.app i ≫ toProfinite.map g := Profinite.exists_hom c hc f

/-- Any locally constant map from a sequential limit of light profinite sets factors through a
projection. -/
theorem locallyConstant_factors_through_lightLimit {F : ℕᵒᵖ ⥤ LightProfinite.{u}}
    (c : Cone F) (hc : IsLimit c)
    {α : Type*} (f : LocallyConstant c.pt α) :
    ∃ (n : ℕᵒᵖ) (g : LocallyConstant (F.obj n) α),
      f = g.comap (c.π.app n).hom.hom := by
  obtain ⟨n, g, h⟩ := Profinite.exists_locallyConstant.{u, 0} (lightToProfinite.mapCone c)
    (isLimitOfPreserves lightToProfinite hc) f
  exact ⟨n, g, h⟩

/-- Any `LightProfinite` map from a sequential limit to a finite set factors through a
projection. -/
theorem lightProfinite_hom_factors_through_lightLimit {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) (hc : IsLimit c)
    {X : FintypeCat.{u}} (f : c.pt ⟶ toLightProfinite.obj X) :
    ∃ (n : ℕᵒᵖ) (g : F.obj n ⟶ X), f = c.π.app n ≫ toLightProfinite.map g := by
  let _ : DiscreteTopology (toLightProfinite.obj X) := ⟨rfl⟩
  let f' : LocallyConstant c.pt (toLightProfinite.obj X) :=
    ⟨f, (IsLocallyConstant.iff_continuous _).mpr f.hom.hom.continuous⟩
  obtain ⟨n, g, h⟩ := locallyConstant_factors_through_lightLimit c hc f'
  refine ⟨n, FintypeCat.homMk g, ?_⟩
  ext x
  exact DFunLike.congr_fun h x

/-! ### The colimit condition -/

/-- The cocone with vertex `X(S)` over `i ↦ X(S_i)` for a profinite set `S`. -/
@[expose] def profiniteLimitCocone (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) (S : Profinite.{u}) :
    Cocone (S.diagram.op ⋙ X) := X.mapCocone S.asLimitCone.op

/-- Defining equation for `profiniteLimitCocone`. -/
theorem profiniteLimitCocone_def (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) (S : Profinite.{u}) :
    profiniteLimitCocone X S = X.mapCocone S.asLimitCone.op := rfl

/-- Coprojection evaluation of `profiniteLimitCocone`. -/
@[simp]
theorem profiniteLimitCocone_ι_app (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) (S : Profinite.{u})
    (i : (DiscreteQuotient S)ᵒᵖ) :
    (profiniteLimitCocone X S).ι.app i = X.map (S.asLimitCone.π.app i.unop).op := rfl

/-- The cocone with vertex `X(S)` over `n ↦ X(S_n)` for a light profinite set `S`. -/
@[expose] noncomputable def lightProfiniteLimitCocone (X : LightProfinite.{u}ᵒᵖ ⥤ Type u)
    (S : LightProfinite.{u}) : Cocone (S.diagram.rightOp ⋙ X) :=
  X.mapCocone (coconeRightOpOfCone S.asLimitCone)

/-- Defining equation for `lightProfiniteLimitCocone`. -/
theorem lightProfiniteLimitCocone_def (X : LightProfinite.{u}ᵒᵖ ⥤ Type u)
    (S : LightProfinite.{u}) :
    lightProfiniteLimitCocone X S = X.mapCocone (coconeRightOpOfCone S.asLimitCone) := rfl

/-- Coprojection evaluation of `lightProfiniteLimitCocone`. -/
@[simp]
theorem lightProfiniteLimitCocone_ι_app (X : LightProfinite.{u}ᵒᵖ ⥤ Type u)
    (S : LightProfinite.{u}) (n : ℕ) :
    (lightProfiniteLimitCocone X S).ι.app n = X.map (S.asLimitCone.π.app ⟨n⟩).op := rfl

/-- `X` satisfies the colimit condition if `profiniteLimitCocone X S` is colimiting for all `S`. -/
@[expose] def SatisfiesColimitCondition (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) : Prop :=
  ∀ S : Profinite.{u}, Nonempty (IsColimit (profiniteLimitCocone X S))

/-- Defining equation for `SatisfiesColimitCondition`. -/
theorem satisfiesColimitCondition_def (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) :
    SatisfiesColimitCondition X =
      ∀ S : Profinite.{u}, Nonempty (IsColimit (profiniteLimitCocone X S)) := rfl

/-- Unfolding equivalence for `SatisfiesColimitCondition`. -/
@[simp]
theorem satisfiesColimitCondition_iff (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) :
    SatisfiesColimitCondition X ↔
      ∀ S : Profinite.{u}, Nonempty (IsColimit (profiniteLimitCocone X S)) := Iff.rfl

/-- `X` satisfies the light colimit condition if `lightProfiniteLimitCocone X S` is colimiting. -/
@[expose] def SatisfiesLightColimitCondition (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) : Prop :=
  ∀ S : LightProfinite.{u}, Nonempty (IsColimit (lightProfiniteLimitCocone X S))

/-- Defining equation for `SatisfiesLightColimitCondition`. -/
theorem satisfiesLightColimitCondition_def (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) :
    SatisfiesLightColimitCondition X =
      ∀ S : LightProfinite.{u}, Nonempty (IsColimit (lightProfiniteLimitCocone X S)) := rfl

/-- Unfolding equivalence for `SatisfiesLightColimitCondition`. -/
@[simp]
theorem satisfiesLightColimitCondition_iff (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) :
    SatisfiesLightColimitCondition X ↔
      ∀ S : LightProfinite.{u}, Nonempty (IsColimit (lightProfiniteLimitCocone X S)) := Iff.rfl

private theorem isColimit_iff_isIso_colimitDesc {J : Type u} [Category.{v} J]
    {C : Type*} [Category* C] (F : J ⥤ C) [HasColimit F] (c : Cocone F) :
    Nonempty (IsColimit c) ↔ IsIso (colimit.desc F c) := by
  refine ⟨fun ⟨h⟩ ↦ ?_, fun _ ↦ ⟨IsColimit.ofIsoColimit (colimit.isColimit F)
    (Cocone.ext (asIso (colimit.desc F c)) (fun j ↦ colimit.ι_desc c j))⟩⟩
  have heq : colimit.desc F c = ((colimit.isColimit F).coconePointUniqueUpToIso h).hom := rfl
  rw [heq]; infer_instance

/-- `profiniteLimitCocone X S` is colimiting iff `colimit.desc (S.diagram.op ⋙ X) _` is an iso. -/
theorem isColimit_profiniteLimitCocone_iff_isIso_colimitDesc
    (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) (S : Profinite.{u}) :
    Nonempty (IsColimit (profiniteLimitCocone X S)) ↔
      IsIso (colimit.desc (S.diagram.op ⋙ X) (profiniteLimitCocone X S)) :=
  isColimit_iff_isIso_colimitDesc (S.diagram.op ⋙ X) (profiniteLimitCocone X S)

/-- `SatisfiesColimitCondition X` iff `colimit (S.diagram.op ⋙ X) ⟶ X(S)` is an iso for all `S`. -/
theorem satisfiesColimitCondition_iff_isIso_colimitDesc (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) :
    SatisfiesColimitCondition X ↔
      ∀ S : Profinite.{u}, IsIso (colimit.desc (S.diagram.op ⋙ X) (profiniteLimitCocone X S)) :=
  forall_congr' (isColimit_profiniteLimitCocone_iff_isIso_colimitDesc X)

/-- `lightProfiniteLimitCocone X S` is colimiting iff `colimit.desc` is an isomorphism. -/
theorem isColimit_lightProfiniteLimitCocone_iff_isIso_colimitDesc
    (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) (S : LightProfinite.{u}) :
    Nonempty (IsColimit (lightProfiniteLimitCocone X S)) ↔
      IsIso (colimit.desc (S.diagram.rightOp ⋙ X) (lightProfiniteLimitCocone X S)) :=
  isColimit_iff_isIso_colimitDesc (S.diagram.rightOp ⋙ X) (lightProfiniteLimitCocone X S)

/-- `SatisfiesLightColimitCondition X` iff `colimit (S.diagram.rightOp ⋙ X) ⟶ X(S)` is an iso. -/
theorem satisfiesLightColimitCondition_iff_isIso_colimitDesc (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) :
    SatisfiesLightColimitCondition X ↔
      ∀ S : LightProfinite.{u},
        IsIso (colimit.desc (S.diagram.rightOp ⋙ X) (lightProfiniteLimitCocone X S)) :=
  forall_congr' (isColimit_lightProfiniteLimitCocone_iff_isIso_colimitDesc X)

/-! ### Forward direction for locally constant presheaves and discrete condensed sets -/

private noncomputable def locallyConstant_isColimit_aux {P : TopCat.{v} → Prop}
    (L : FintypeCat.{v} ⥤ CompHausLike.{v} P) {I : Type u} [Category.{u} I] [IsCofiltered I]
    {F : I ⥤ FintypeCat.{v}} (c : Cone (F ⋙ L)) (Y : Type max v w)
    (hfac : ∀ f : LocallyConstant c.pt Y,
      ∃ (j : I) (g : LocallyConstant (L.obj (F.obj j)) Y), f = g.comap (c.π.app j).hom.hom)
    (hsurj : ∀ i : I, Function.Surjective (c.π.app i)) :
    IsColimit ((CompHausLike.LocallyConstant.functorToPresheaves.{v, w}.obj Y).mapCocone c.op) := by
  refine Types.FilteredColimit.isColimitOf
    ((F ⋙ L).op ⋙ CompHausLike.LocallyConstant.functorToPresheaves.{v, w}.obj Y)
    ((CompHausLike.LocallyConstant.functorToPresheaves.{v, w}.obj Y).mapCocone c.op)
    (fun f ↦ let ⟨j, g, h⟩ := hfac f; ⟨⟨j⟩, g, h⟩) ?_
  intro ⟨i⟩ ⟨j⟩ (fi : LocallyConstant (L.obj (F.obj i)) Y)
    (fj : LocallyConstant (L.obj (F.obj j)) Y) h
  obtain ⟨k, ki, kj, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  refine ⟨⟨k⟩, ki.op, kj.op, ?_⟩
  change fi.comap (L.map (F.map ki)).hom.hom = fj.comap (L.map (F.map kj)).hom.hom
  apply LocallyConstant.ext
  intro y
  obtain ⟨x, hx⟩ := hsurj k y
  change fi (L.map (F.map ki) y) = fj (L.map (F.map kj) y)
  rw [← hx]
  change fi ((c.π.app k ≫ (F ⋙ L).map ki) x) = fj ((c.π.app k ≫ (F ⋙ L).map kj) x)
  rw [c.w ki, c.w kj]
  have h' : fi.comap (c.π.app i).hom.hom = fj.comap (c.π.app j).hom.hom := h
  exact DFunLike.congr_fun h' x

/-- `LocallyConstant(-, Y)` sends cofiltered limits with epimorphic projections to colimits. -/
noncomputable def locallyConstantPresheaf_isColimit_of_cofiltered {I : Type u} [Category.{u} I]
    [IsCofiltered I] {F : I ⥤ FintypeCat.{u}} (c : Cone (F ⋙ toProfinite)) (hc : IsLimit c)
    [∀ i, Epi (c.π.app i)] (Y : Type (u + 1)) :
    IsColimit
      ((CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj Y).mapCocone c.op) :=
  locallyConstant_isColimit_aux.{u, u, u + 1} toProfinite c Y
    (Profinite.exists_locallyConstant.{u, u} c hc)
    (fun i ↦ (Profinite.epi_iff_surjective (c.π.app i)).mp inferInstance)

/-- For any set `Y : Type (u + 1)`, `LocallyConstant(-, Y)` satisfies the colimit condition. -/
theorem locallyConstantPresheaf_satisfiesColimitCondition (Y : Type (u + 1)) :
    SatisfiesColimitCondition (CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj Y) :=
  fun S ↦ ⟨locallyConstantPresheaf_isColimit_of_cofiltered S.asLimitCone S.asLimit Y⟩

/-- Every discrete condensed set satisfies the colimit condition on `Profinite`. -/
theorem satisfiesColimitCondition_of_isDiscrete (X : CondensedSet.{u}) (hX : X.IsDiscrete) :
    SatisfiesColimitCondition (profiniteToCompHaus.op ⋙ X.obj) := by
  obtain ⟨Y, ⟨e⟩⟩ := (isDiscrete_condensedSet_iff_exists_iso_locallyConstant X).mp hX
  have he : profiniteToCompHaus.op ⋙ X.obj ≅
      CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj Y :=
    isoWhiskerLeft profiniteToCompHaus.op ((sheafToPresheaf _ _).mapIso e)
  exact fun S ↦ ⟨IsColimit.mapCoconeEquiv he.symm
    (locallyConstantPresheaf_isColimit_of_cofiltered S.asLimitCone S.asLimit Y)⟩

/-- `LocallyConstant(-, Y)` sends sequential limits with epimorphic projections to colimits. -/
noncomputable def lightLocallyConstantPresheaf_isColimit_of_cofiltered
    {F : ℕᵒᵖ ⥤ FintypeCat.{u}} (c : Cone (F ⋙ toLightProfinite)) (hc : IsLimit c)
    [∀ n, Epi (c.π.app n)] (Y : Type u) :
    IsColimit ((CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj Y).mapCocone c.op) :=
  locallyConstant_isColimit_aux.{0, u, u} toLightProfinite c Y
    (locallyConstant_factors_through_lightLimit c hc)
    (fun n ↦ (LightProfinite.epi_iff_surjective (c.π.app n)).mp inferInstance)

/-- For any set `Y : Type u`, `LocallyConstant(-, Y)` satisfies the light colimit condition. -/
theorem lightLocallyConstantPresheaf_satisfiesLightColimitCondition (Y : Type u) :
    SatisfiesLightColimitCondition
      (CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj Y) :=
  fun S ↦ ⟨(Functor.Final.isColimitWhiskerEquiv (opOpEquivalence ℕ).inverse _).symm
    (lightLocallyConstantPresheaf_isColimit_of_cofiltered S.asLimitCone S.asLimit Y)⟩

/-- Every discrete light condensed set satisfies the light colimit condition. -/
theorem satisfiesLightColimitCondition_of_isDiscrete (X : LightCondSet.{u}) (hX : X.IsDiscrete) :
    SatisfiesLightColimitCondition X.obj := by
  obtain ⟨Y, ⟨e⟩⟩ := (isDiscrete_lightCondSet_iff_exists_iso_locallyConstant X).mp hX
  have he : X.obj ≅ CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj Y :=
    (sheafToPresheaf _ _).mapIso e
  exact fun S ↦ ⟨IsColimit.mapCoconeEquiv he.symm
    (lightLocallyConstantPresheaf_satisfiesLightColimitCondition Y S).some⟩

/-! ### General Kan-extension comma functors and cone/cocone extensions -/

private theorem extendFunctor_initial_aux {P : TopCat.{v} → Prop}
    (L : FintypeCat.{v} ⥤ CompHausLike.{v} P)
    (hL : ∀ {X Y : FintypeCat.{v}} (f g : X ⟶ Y), L.map f = L.map g → f = g)
    {I : Type u} [Category.{u} I] [IsCofiltered I] {F : I ⥤ FintypeCat.{v}}
    (c : Cone (F ⋙ L)) [∀ i, Epi (c.π.app i)]
    (hfac : ∀ {X : FintypeCat.{v}} (f : c.pt ⟶ L.obj X), ∃ (i : I) (g : F.obj i ⟶ X),
      f = c.π.app i ≫ L.map g) :
    Initial (C := I) (D := StructuredArrow c.pt L)
      { obj := fun i ↦ StructuredArrow.mk (c.π.app i)
        map := fun f ↦ StructuredArrow.homMk (F.map f) (c.w f) } := by
  let H : I ⥤ StructuredArrow c.pt L :=
    { obj := fun i ↦ StructuredArrow.mk (c.π.app i)
      map := fun f ↦ StructuredArrow.homMk (F.map f) (c.w f) }
  have : ∀ d : StructuredArrow c.pt L, IsCofiltered (CostructuredArrow H d) := fun d ↦ by
    refine isCofiltered_costructuredArrow_of_isCofiltered_of_exists H d ?_ ?_
    · obtain ⟨i, g, hg⟩ := hfac d.hom
      exact ⟨i, ⟨StructuredArrow.homMk g hg.symm⟩⟩
    · intro i s s'
      refine ⟨i, 𝟙 i, ?_⟩
      have hss : L.map s.right = L.map s'.right :=
        Epi.left_cancellation (f := c.π.app i) _ _ (s.w.trans s'.w.symm)
      rw [StructuredArrow.hom_ext s s' (hL _ _ hss)]
  exact Functor.initial_of_isCofiltered_costructuredArrow H

/-- Comparison functor `I ⥤ StructuredArrow c.pt toProfinite` induced by a cone `c`. -/
@[expose] def extendFunctor {I : Type u} [SmallCategory I] {F : I ⥤ FintypeCat.{v}}
    (c : Cone (F ⋙ toProfinite)) : I ⥤ StructuredArrow c.pt toProfinite where
  obj i := StructuredArrow.mk (c.π.app i)
  map f := StructuredArrow.homMk (F.map f) (c.w f)

/-- `extendFunctor c` is initial for a cofiltered limit cone `c` with epimorphic projections. -/
theorem extendFunctor_initial {I : Type u} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ FintypeCat.{max u w}} (c : Cone (F ⋙ toProfinite)) (hc : IsLimit c)
    [∀ i, Epi (c.π.app i)] : Initial (extendFunctor c) :=
  extendFunctor_initial_aux toProfinite (fun _ _ h ↦ toProfinite.map_injective h) c
    (profinite_hom_factors_through_limit c hc)

/-- Opposite comparison functor `Iᵒᵖ ⥤ CostructuredArrow toProfinite.op ⟨c.pt⟩`. -/
@[expose] def extendFunctorOp {I : Type u} [SmallCategory I] {F : I ⥤ FintypeCat.{v}}
    (c : Cone (F ⋙ toProfinite)) : Iᵒᵖ ⥤ CostructuredArrow toProfinite.op ⟨c.pt⟩ :=
  (extendFunctor c).op ⋙ StructuredArrow.toCostructuredArrow _ _

/-- `extendFunctorOp c` is final for a cofiltered limit cone `c` with epimorphic projections. -/
theorem extendFunctorOp_final {I : Type u} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ FintypeCat.{max u w}} (c : Cone (F ⋙ toProfinite)) (hc : IsLimit c)
    [∀ i, Epi (c.π.app i)] : Final (extendFunctorOp c) :=
  have := extendFunctor_initial c hc
  have : (StructuredArrow.toCostructuredArrow toProfinite c.pt).IsEquivalence :=
    (inferInstance : (structuredArrowOpEquivalence _ _).functor.IsEquivalence)
  Functor.final_comp (extendFunctor c).op _

/-- Cocone with vertex `G.obj ⟨S⟩` over `CostructuredArrow.proj toProfinite.op ⟨S⟩ ⋙ _`. -/
@[expose] def extendCocone {C : Type*} [Category* C] (G : Profinite.{v}ᵒᵖ ⥤ C)
    (S : Profinite.{v}) :
    Cocone (CostructuredArrow.proj toProfinite.op ⟨S⟩ ⋙ toProfinite.op ⋙ G) where
  pt := G.obj ⟨S⟩
  ι :=
    { app := fun i ↦ G.map i.hom
      naturality := fun _ _ f ↦ by
        have hw := f.w; simp only [op_obj, op_map] at hw; simp [← Functor.map_comp, hw] }

/-- Definitional equality `G.mapCocone c.op = (extendCocone G c.pt).whisker (extendFunctorOp c)`. -/
theorem mapCocone_op_eq_whisker_extendCocone {I : Type u} [SmallCategory I]
    {F : I ⥤ FintypeCat.{v}} (c : Cone (F ⋙ toProfinite)) {C : Type*} [Category* C]
    (G : Profinite.{v}ᵒᵖ ⥤ C) :
    G.mapCocone c.op = (extendCocone G c.pt).whisker (extendFunctorOp c) := rfl

/-- If `c` is a cofiltered limit cone with epimorphic projections and `G.mapCocone c.op` is
colimiting, then `extendCocone G c.pt` is colimiting. -/
noncomputable def isColimitExtendCocone {I : Type u} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ FintypeCat.{max u w}} (c : Cone (F ⋙ toProfinite)) {C : Type*} [Category* C]
    (G : Profinite.{max u w}ᵒᵖ ⥤ C) (hc : IsLimit c) [∀ i, Epi (c.π.app i)]
    (hc' : IsColimit (G.mapCocone c.op)) : IsColimit (extendCocone G c.pt) :=
  (extendFunctorOp_final c hc).isColimitWhiskerEquiv _ _ hc'

/-- Cone with vertex `G.obj S` over `StructuredArrow.proj S toProfinite ⋙ toProfinite ⋙ G`. -/
@[expose] def extendCone {C : Type*} [Category* C] (G : Profinite.{v} ⥤ C) (S : Profinite.{v}) :
    Cone (StructuredArrow.proj S toProfinite ⋙ toProfinite ⋙ G) where
  pt := G.obj S
  π := { app := fun i ↦ G.map i.hom, naturality := fun _ _ f ↦ by simp [← Functor.map_comp] }

/-- Definitional equality `G.mapCone c = (extendCone G c.pt).whisker (extendFunctor c)`. -/
theorem mapCone_eq_whisker_extendCone {I : Type u} [SmallCategory I]
    {F : I ⥤ FintypeCat.{v}} (c : Cone (F ⋙ toProfinite)) {C : Type*} [Category* C]
    (G : Profinite.{v} ⥤ C) :
    G.mapCone c = (extendCone G c.pt).whisker (extendFunctor c) := rfl

/-- `extendCone G c.pt` is limiting when `c` has epi projections and `G.mapCone c` is limiting. -/
noncomputable def isLimitExtendCone {I : Type u} [SmallCategory I] [IsCofiltered I]
    {F : I ⥤ FintypeCat.{max u w}} (c : Cone (F ⋙ toProfinite)) {C : Type*} [Category* C]
    (G : Profinite.{max u w} ⥤ C) (hc : IsLimit c) [∀ i, Epi (c.π.app i)]
    (hc' : IsLimit (G.mapCone c)) : IsLimit (extendCone G c.pt) :=
  (extendFunctor_initial c hc).isLimitWhiskerEquiv _ _ hc'

/-- The cone over `StructuredArrow.proj S toProfinite ⋙ toProfinite` with vertex `S`. -/
@[expose] def profiniteStructuredArrowLimitCone (S : Profinite.{u}) :
    Cone (StructuredArrow.proj S toProfinite ⋙ toProfinite) := extendCone (𝟭 Profinite.{u}) S

/-- Defining equation for `profiniteStructuredArrowLimitCone`. -/
theorem profiniteStructuredArrowLimitCone_def (S : Profinite.{u}) :
    profiniteStructuredArrowLimitCone S = extendCone (𝟭 Profinite.{u}) S := rfl

/-- Every profinite set `S` is the limit of `StructuredArrow S toProfinite`. -/
noncomputable def profiniteStructuredArrowIsLimit (S : Profinite.{u}) :
    IsLimit (profiniteStructuredArrowLimitCone S) :=
  isLimitExtendCone S.asLimitCone (𝟭 Profinite.{u}) S.asLimit S.asLimit

/-- Comparison functor `ℕᵒᵖ ⥤ StructuredArrow c.pt toLightProfinite` for a sequential cone `c`. -/
@[expose] def lightExtendFunctor {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) : ℕᵒᵖ ⥤ StructuredArrow c.pt toLightProfinite where
  obj n := StructuredArrow.mk (c.π.app n)
  map f := StructuredArrow.homMk (F.map f) (c.w f)

/-- `lightExtendFunctor c` is initial for a sequential limit cone `c` with epi projections. -/
theorem lightExtendFunctor_initial {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) (hc : IsLimit c) [∀ n, Epi (c.π.app n)] :
    Initial (lightExtendFunctor c) :=
  extendFunctor_initial_aux toLightProfinite (fun _ _ h ↦ toLightProfinite.map_injective h) c
    (lightProfinite_hom_factors_through_lightLimit c hc)

/-- Comparison functor `ℕ ⥤ CostructuredArrow toLightProfinite.op ⟨c.pt⟩` induced by `c`. -/
@[expose] def lightExtendFunctorOp {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) : ℕ ⥤ CostructuredArrow toLightProfinite.op ⟨c.pt⟩ :=
  (lightExtendFunctor c).rightOp ⋙ StructuredArrow.toCostructuredArrow _ _

/-- `lightExtendFunctorOp c` is final for a sequential limit cone `c` with epi projections. -/
theorem lightExtendFunctorOp_final {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) (hc : IsLimit c) [∀ n, Epi (c.π.app n)] :
    Final (lightExtendFunctorOp c) :=
  have := lightExtendFunctor_initial c hc
  have : (StructuredArrow.toCostructuredArrow toLightProfinite c.pt).IsEquivalence :=
    (inferInstance : (structuredArrowOpEquivalence _ _).functor.IsEquivalence)
  have : (lightExtendFunctor c).rightOp.Final :=
    inferInstanceAs ((opOpEquivalence ℕ).inverse ⋙ (lightExtendFunctor c).op).Final
  Functor.final_comp (lightExtendFunctor c).rightOp _

/-- Cocone with vertex `G.obj ⟨S⟩` over `CostructuredArrow.proj toLightProfinite.op ⟨S⟩ ⋙ _`. -/
@[expose] def lightExtendCocone {C : Type*} [Category* C] (G : LightProfinite.{u}ᵒᵖ ⥤ C)
    (S : LightProfinite.{u}) :
    Cocone (CostructuredArrow.proj toLightProfinite.op ⟨S⟩ ⋙ toLightProfinite.op ⋙ G) where
  pt := G.obj ⟨S⟩
  ι :=
    { app := fun i ↦ G.map i.hom
      naturality := fun _ _ f ↦ by
        have hw := f.w; simp only [op_obj, op_map] at hw; simp [← Functor.map_comp, hw] }

/-- Definitional equality for `(lightExtendCocone G c.pt).whisker (lightExtendFunctorOp c)`. -/
theorem lightMapCocone_rightOp_eq_whisker_extendCocone {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) {C : Type*} [Category* C] (G : LightProfinite.{u}ᵒᵖ ⥤ C) :
    G.mapCocone (coconeRightOpOfCone c) =
      (lightExtendCocone G c.pt).whisker (lightExtendFunctorOp c) := rfl

/-- If `c` is a sequential limit cone in `LightProfinite` with epimorphic projections and
`G.mapCocone (coconeRightOpOfCone c)` is colimiting, then `lightExtendCocone G c.pt` is
colimiting. -/
noncomputable def isColimitLightExtendCocone {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) {C : Type*} [Category* C]
    (G : LightProfinite.{u}ᵒᵖ ⥤ C) (hc : IsLimit c) [∀ n, Epi (c.π.app n)]
    (hc' : IsColimit (G.mapCocone (coconeRightOpOfCone c))) :
    IsColimit (lightExtendCocone G c.pt) :=
  (lightExtendFunctorOp_final c hc).isColimitWhiskerEquiv _ _ hc'

/-- Cone with vertex `G.obj S` over `StructuredArrow.proj S toLightProfinite ⋙ _`. -/
@[expose] def lightExtendCone {C : Type*} [Category* C] (G : LightProfinite.{u} ⥤ C)
    (S : LightProfinite.{u}) :
    Cone (StructuredArrow.proj S toLightProfinite ⋙ toLightProfinite ⋙ G) where
  pt := G.obj S
  π := { app := fun i ↦ G.map i.hom, naturality := fun _ _ f ↦ by simp [← Functor.map_comp] }

/-- Definitional equality for `(lightExtendCone G c.pt).whisker (lightExtendFunctor c)`. -/
theorem lightMapCone_eq_whisker_extendCone {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) {C : Type*} [Category* C] (G : LightProfinite.{u} ⥤ C) :
    G.mapCone c = (lightExtendCone G c.pt).whisker (lightExtendFunctor c) := rfl

/-- If `c` is a sequential limit cone in `LightProfinite` with epimorphic projections and
`G.mapCone c` is limiting, then `lightExtendCone G c.pt` is limiting. -/
noncomputable def isLimitLightExtendCone {F : ℕᵒᵖ ⥤ FintypeCat.{u}}
    (c : Cone (F ⋙ toLightProfinite)) {C : Type*} [Category* C]
    (G : LightProfinite.{u} ⥤ C) (hc : IsLimit c) [∀ n, Epi (c.π.app n)]
    (hc' : IsLimit (G.mapCone c)) : IsLimit (lightExtendCone G c.pt) :=
  (lightExtendFunctor_initial c hc).isLimitWhiskerEquiv _ _ hc'

/-- The cone over `StructuredArrow.proj S toLightProfinite ⋙ toLightProfinite` with vertex `S`. -/
@[expose] def lightProfiniteStructuredArrowLimitCone (S : LightProfinite.{u}) :
    Cone (StructuredArrow.proj S toLightProfinite ⋙ toLightProfinite) :=
  lightExtendCone (𝟭 LightProfinite.{u}) S

/-- Defining equation for `lightProfiniteStructuredArrowLimitCone`. -/
theorem lightProfiniteStructuredArrowLimitCone_def (S : LightProfinite.{u}) :
    lightProfiniteStructuredArrowLimitCone S = lightExtendCone (𝟭 LightProfinite.{u}) S := rfl

/-- Every light profinite set `S` is the limit of `StructuredArrow S toLightProfinite`. -/
noncomputable def lightProfiniteStructuredArrowIsLimit (S : LightProfinite.{u}) :
    IsLimit (lightProfiniteStructuredArrowLimitCone S) :=
  isLimitLightExtendCone S.asLimitCone (𝟭 LightProfinite.{u}) S.asLimit S.asLimit

/-! ### Backward direction: Kan extension isomorphism chain -/

private noncomputable def presheafIsoLeftKanExtensionAux {C : Type (u + 1)} [LargeCategory C]
    (L : FintypeCat.{u} ⥤ C) (X : Cᵒᵖ ⥤ Type w) [HasPointwiseLeftKanExtension L.op (L.op ⋙ X)]
    (hext : ∀ S : C, IsColimit (Cocone.mk (F := CostructuredArrow.proj L.op ⟨S⟩ ⋙ L.op ⋙ X)
      (X.obj ⟨S⟩)
      { app := fun i ↦ X.map i.hom
        naturality := fun _ _ f ↦ by
          have hw := f.w; simp only [op_obj, op_map] at hw; simp [← Functor.map_comp, hw] })) :
    X ≅ pointwiseLeftKanExtension L.op (L.op ⋙ X) := by
  let e : ∀ S : Cᵒᵖ, X.obj S ≅ (pointwiseLeftKanExtension L.op (L.op ⋙ X)).obj S :=
    fun S ↦ (hext S.unop).coconePointUniqueUpToIso (colimit.isColimit _)
  refine NatIso.ofComponents e fun {S T} f ↦ ?_
  let ι : ∀ (Y : Cᵒᵖ) (g : CostructuredArrow L.op Y),
      (L.op ⋙ X).obj g.left ⟶ (pointwiseLeftKanExtension L.op (L.op ⋙ X)).obj Y :=
    fun Y g ↦ colimit.ι (CostructuredArrow.proj L.op Y ⋙ L.op ⋙ X) g
  have hinv :
      (pointwiseLeftKanExtension L.op (L.op ⋙ X)).map f ≫ (e T).inv = (e S).inv ≫ X.map f := by
    apply colimit.hom_ext
    intro g
    have hmap : ι S g ≫ (pointwiseLeftKanExtension L.op (L.op ⋙ X)).map f =
        ι T ((CostructuredArrow.map f).obj g) := by
      dsimp only [ι]; rw [pointwiseLeftKanExtension_map]; exact colimit.ι_desc _ g
    have hdescT : ι T ((CostructuredArrow.map f).obj g) ≫ (e T).inv = X.map (g.hom ≫ f) :=
      colimit.ι_desc _ ((CostructuredArrow.map f).obj g)
    have hdescS : ι S g ≫ (e S).inv = X.map g.hom := colimit.ι_desc _ g
    change ι S g ≫ _ = ι S g ≫ _
    rw [← Category.assoc, hmap, hdescT, ← Category.assoc, hdescS, ← Functor.map_comp]
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← hinv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private noncomputable def lanMiddleIsoAux {C : Type (u + 1)} [LargeCategory C]
    (L : FintypeCat.{u} ⥤ C) (F G : Cᵒᵖ ⥤ Type w)
    [HasPointwiseLeftKanExtension L.op (L.op ⋙ F)]
    [HasPointwiseLeftKanExtension L.op (L.op ⋙ G)] (e : L.op ⋙ F ≅ L.op ⋙ G) :
    pointwiseLeftKanExtension L.op (L.op ⋙ F) ≅
      pointwiseLeftKanExtension L.op (L.op ⋙ G) :=
  leftKanExtensionUniqueOfIso _ (pointwiseLeftKanExtensionUnit L.op _) e _
    (pointwiseLeftKanExtensionUnit L.op _)

private def isColimitCompHausLikePointCofan (P : TopCat.{u} → Prop)
    [CompHausLike.HasProp P PUnit.{u + 1}] (S : CompHausLike.{u} P) [Finite S] :
    IsColimit (Cofan.mk S (fun x ↦ (CompHausLike.of P PUnit.{u + 1}).const x)) :=
  Cofan.IsColimit.mk _
    (fun t ↦ ConcreteCategory.ofHom ⟨fun x ↦
      (t.inj x : CompHausLike.of P PUnit.{u + 1} ⟶ t.pt) PUnit.unit,
      continuous_of_discreteTopology (α := S)⟩)
    (fun _ _ ↦ by ext ⟨⟩; rfl)
    (fun t _ hm ↦ by
      ext x; exact congrArg (fun f : CompHausLike.of P PUnit.{u + 1} ⟶ t.pt ↦ f PUnit.unit) (hm x))

private noncomputable def compHausLikeIsoPowObj (P : TopCat.{u} → Prop)
    [CompHausLike.HasProp P PUnit.{u + 1}] (X : (CompHausLike.{u} P)ᵒᵖ ⥤ Type max u w)
    [PreservesFiniteProducts X] (Y : CompHausLike.{u} P) [Finite Y] :
    X.obj (op Y) ≅ (Y → X.obj (op (CompHausLike.of P PUnit.{u + 1}))) :=
  have : PreservesLimitsOfShape (Discrete Y) X :=
    let e := (Countable.toSmall.{0} Y).equiv_small.choose_spec.some
    have : Finite _ := Finite.of_equiv Y e
    preservesLimitsOfShape_of_equiv (Discrete.equivalence e.symm) X
  (isLimitFanMkObjOfIsLimit X _ _
    (Cofan.IsColimit.op (isColimitCompHausLikePointCofan P Y))).conePointUniqueUpToIso
    (Types.productLimitCone.{u, max u w} fun _ ↦ X.obj (op (CompHausLike.of P PUnit.{u + 1}))).2

private theorem compHausLikeIsoPowObj_natural (P : TopCat.{u} → Prop)
    [CompHausLike.HasProp P PUnit.{u + 1}] (X : (CompHausLike.{u} P)ᵒᵖ ⥤ Type max u w)
    [PreservesFiniteProducts X] {S T : CompHausLike.{u} P} [Finite S] [Finite T] (g : S ⟶ T)
    (y : X.obj (op T)) (s : S) :
    (compHausLikeIsoPowObj P X S).hom (X.map g.op y) s =
      (compHausLikeIsoPowObj P X T).hom y (g s) := by
  change X.map ((CompHausLike.of P PUnit.{u + 1}).const s).op (X.map g.op y) =
    X.map ((CompHausLike.of P PUnit.{u + 1}).const (g s)).op y
  rw [← Functor.map_comp_apply, ← op_comp, CompHausLike.const_comp]

/-- A presheaf `X` satisfying the colimit condition is isomorphic to `Lan_{ι^op}(X ∘ ι^op)`. -/
noncomputable def presheafIsoLeftKanExtension
    (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) (hX : SatisfiesColimitCondition X) :
    X ≅ pointwiseLeftKanExtension toProfinite.op (toProfinite.op ⋙ X) :=
  presheafIsoLeftKanExtensionAux toProfinite X
    (fun S ↦ isColimitExtendCocone S.asLimitCone X S.asLimit (hX S).some)

/-- The presheaf `Y ↦ (Y → X(*))` on `FintypeCat` associated to a presheaf `X` on `Profinite`. -/
@[expose] def finSetPowPresheaf (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) :
    FintypeCat.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj Y := Y.unop → X.obj (op (Profinite.of PUnit.{u + 1}))
  map f := TypeCat.ofHom fun g ↦ g ∘ f.unop

/-- Defining equation for `finSetPowPresheaf`. -/
theorem finSetPowPresheaf_def (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) :
    finSetPowPresheaf X =
      { obj := fun Y ↦ Y.unop → X.obj (op (Profinite.of PUnit.{u + 1}))
        map := fun f ↦ TypeCat.ofHom fun g ↦ g ∘ f.unop } := rfl

/-- Morphism evaluation of `finSetPowPresheaf X`. -/
@[simp]
theorem finSetPowPresheaf_map_apply (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1))
    {Y Z : FintypeCat.{u}ᵒᵖ} (f : Y ⟶ Z)
    (g : Y.unop → X.obj (op (Profinite.of PUnit.{u + 1}))) (z : Z.unop) :
    (finSetPowPresheaf X).map f g z = g (f.unop z) := rfl

/-- Isomorphism `toProfinite.op ⋙ X ≅ finSetPowPresheaf X` for finite-product-preserving `X`. -/
noncomputable def restrictFinSetIsoFinSetPow
    (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) [PreservesFiniteProducts X] :
    toProfinite.op ⋙ X ≅ finSetPowPresheaf X :=
  NatIso.ofComponents (fun Y ↦ compHausLikeIsoPowObj.{u, u + 1} _ X (toProfinite.obj Y.unop))
    (fun f ↦ by
      ext y; funext z
      exact compHausLikeIsoPowObj_natural.{u, u + 1} _ X (toProfinite.map f.unop) y z)

/-- Isomorphism `finSetPowPresheaf X ≅ toProfinite.op ⋙ LocallyConstant(-, X(*))`. -/
def finSetPowIsoLocallyConstant (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) :
    finSetPowPresheaf X ≅
      toProfinite.op ⋙ CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj
        (X.obj (op (Profinite.of PUnit.{u + 1}))) :=
  NatIso.ofComponents (fun _ ↦
    { hom := TypeCat.ofHom fun g ↦ ⟨g, @IsLocallyConstant.of_discrete _ _ _ ⟨rfl⟩ _⟩
      inv := TypeCat.ofHom fun g ↦ g.1
      hom_inv_id := rfl
      inv_hom_id := by ext g; apply LocallyConstant.ext; intro _; rfl })
    (fun _ ↦ by ext g; apply LocallyConstant.ext; intro _; rfl)

/-- Middle isomorphism `Lan_{ι^op}(X ∘ ι^op) ≅ Lan_{ι^op}(LocConst(-, X(*)) ∘ ι^op)`. -/
noncomputable def lanMiddleIsoOfColimitCondition
    (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) [PreservesFiniteProducts X] :
    pointwiseLeftKanExtension toProfinite.op (toProfinite.op ⋙ X) ≅
      pointwiseLeftKanExtension toProfinite.op
        (toProfinite.op ⋙ CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj
          (X.obj (op (Profinite.of PUnit.{u + 1})))) :=
  lanMiddleIsoAux toProfinite X _ (restrictFinSetIsoFinSetPow X ≪≫ finSetPowIsoLocallyConstant X)

/-- Third isomorphism `Lan_{ι^op}(LocConst(-, X(*)) ∘ ι^op) ≅ LocConst(-, X(*))`. -/
noncomputable def lanLocallyConstantIso (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) :
    pointwiseLeftKanExtension toProfinite.op
        (toProfinite.op ⋙ CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj
          (X.obj (op (Profinite.of PUnit.{u + 1})))) ≅
      CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj
        (X.obj (op (Profinite.of PUnit.{u + 1}))) :=
  (presheafIsoLeftKanExtension _
    (locallyConstantPresheaf_satisfiesColimitCondition
      (X.obj (op (Profinite.of PUnit.{u + 1}))))).symm

/-- Three-step isomorphism `X ≅ LocallyConstant(-, X(*))` for product-preserving `X`. -/
noncomputable def presheafIsoLocallyConstantOfColimitCondition
    (X : Profinite.{u}ᵒᵖ ⥤ Type (u + 1)) [PreservesFiniteProducts X]
    (hX : SatisfiesColimitCondition X) :
    X ≅ CompHausLike.LocallyConstant.functorToPresheaves.{u, u + 1}.obj
      (X.obj (op (Profinite.of PUnit.{u + 1}))) :=
  presheafIsoLeftKanExtension X hX ≪≫
    lanMiddleIsoOfColimitCondition X ≪≫ lanLocallyConstantIso X

/-- A condensed set satisfying the colimit condition lies in `LocallyConstant.functor.essImage`. -/
theorem mem_locallyConstant_essImage_of_colimitCondition (X : CondensedSet.{u})
    (hX : SatisfiesColimitCondition (profiniteToCompHaus.op ⋙ X.obj)) :
    CondensedSet.LocallyConstant.functor.{u}.essImage X := by
  let e := (Condensed.ProfiniteCompHaus.equivalence (Type (u + 1))).symm
  have : PreservesFiniteProducts (profiniteToCompHaus.op ⋙ X.obj) :=
    inferInstanceAs (PreservesFiniteProducts (e.functor.obj X).obj)
  let Y := (profiniteToCompHaus.op ⋙ X.obj).obj (op (Profinite.of PUnit.{u + 1}))
  let β : e.functor.obj X ≅ e.functor.obj (CondensedSet.LocallyConstant.functor.obj Y) :=
    (sheafToPresheaf (coherentTopology Profinite.{u}) (Type (u + 1))).preimageIso
      (presheafIsoLocallyConstantOfColimitCondition (profiniteToCompHaus.op ⋙ X.obj) hX)
  exact ⟨Y, ⟨(e.functor.preimageIso β).symm⟩⟩

/-- A condensed set is discrete iff its presheaf on `Profinite` satisfies the colimit condition. -/
theorem isDiscrete_condensedSet_iff_colimitCondition (X : CondensedSet.{u}) :
    X.IsDiscrete ↔ SatisfiesColimitCondition (profiniteToCompHaus.op ⋙ X.obj) :=
  ⟨satisfiesColimitCondition_of_isDiscrete X,
    fun hX ↦ (isDiscrete_condensedSet_iff_essImage_locallyConstant X).mpr
      (mem_locallyConstant_essImage_of_colimitCondition X hX)⟩

/-- A presheaf satisfying the light colimit condition is isomorphic to `Lan_{ι^op}(X ∘ ι^op)`. -/
noncomputable def lightPresheafIsoLeftKanExtension
    (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) (hX : SatisfiesLightColimitCondition X) :
    X ≅ pointwiseLeftKanExtension toLightProfinite.op (toLightProfinite.op ⋙ X) :=
  presheafIsoLeftKanExtensionAux toLightProfinite X
    (fun S ↦ isColimitLightExtendCocone S.asLimitCone X S.asLimit (hX S).some)

/-- The presheaf `Y ↦ (Y → X(*))` on `FintypeCat` for a presheaf `X` on `LightProfinite`. -/
@[expose] def lightFinSetPowPresheaf (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) :
    FintypeCat.{u}ᵒᵖ ⥤ Type u where
  obj Y := Y.unop → X.obj (op (LightProfinite.of PUnit.{u + 1}))
  map f := TypeCat.ofHom fun g ↦ g ∘ f.unop

/-- Defining equation for `lightFinSetPowPresheaf`. -/
theorem lightFinSetPowPresheaf_def (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) :
    lightFinSetPowPresheaf X =
      { obj := fun Y ↦ Y.unop → X.obj (op (LightProfinite.of PUnit.{u + 1}))
        map := fun f ↦ TypeCat.ofHom fun g ↦ g ∘ f.unop } := rfl

/-- Morphism evaluation of `lightFinSetPowPresheaf X`. -/
@[simp]
theorem lightFinSetPowPresheaf_map_apply (X : LightProfinite.{u}ᵒᵖ ⥤ Type u)
    {Y Z : FintypeCat.{u}ᵒᵖ} (f : Y ⟶ Z)
    (g : Y.unop → X.obj (op (LightProfinite.of PUnit.{u + 1}))) (z : Z.unop) :
    (lightFinSetPowPresheaf X).map f g z = g (f.unop z) := rfl

/-- Isomorphism `toLightProfinite.op ⋙ X ≅ lightFinSetPowPresheaf X` for product-preserving `X`. -/
noncomputable def lightRestrictFinSetIsoFinSetPow
    (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) [PreservesFiniteProducts X] :
    toLightProfinite.op ⋙ X ≅ lightFinSetPowPresheaf X :=
  NatIso.ofComponents (fun Y ↦ compHausLikeIsoPowObj.{u, u} _ X (toLightProfinite.obj Y.unop))
    (fun f ↦ by
      ext y; funext z
      exact compHausLikeIsoPowObj_natural.{u, u} _ X (toLightProfinite.map f.unop) y z)

/-- Isomorphism `lightFinSetPowPresheaf X ≅ toLightProfinite.op ⋙ LocallyConstant(-, X(*))`. -/
def lightFinSetPowIsoLocallyConstant (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) :
    lightFinSetPowPresheaf X ≅
      toLightProfinite.op ⋙ CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj
        (X.obj (op (LightProfinite.of PUnit.{u + 1}))) :=
  NatIso.ofComponents (fun _ ↦
    { hom := TypeCat.ofHom fun g ↦ ⟨g, @IsLocallyConstant.of_discrete _ _ _ ⟨rfl⟩ _⟩
      inv := TypeCat.ofHom fun g ↦ g.1
      hom_inv_id := rfl
      inv_hom_id := by ext g; apply LocallyConstant.ext; intro _; rfl })
    (fun _ ↦ by ext g; apply LocallyConstant.ext; intro _; rfl)

/-- Middle isomorphism `Lan_{ι^op}(X ∘ ι^op) ≅ Lan_{ι^op}(LocConst(-, X(*)) ∘ ι^op)`. -/
noncomputable def lightLanMiddleIsoOfColimitCondition
    (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) [PreservesFiniteProducts X] :
    pointwiseLeftKanExtension toLightProfinite.op (toLightProfinite.op ⋙ X) ≅
      pointwiseLeftKanExtension toLightProfinite.op
        (toLightProfinite.op ⋙ CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj
          (X.obj (op (LightProfinite.of PUnit.{u + 1})))) :=
  lanMiddleIsoAux toLightProfinite X _
    (lightRestrictFinSetIsoFinSetPow X ≪≫ lightFinSetPowIsoLocallyConstant X)

/-- Third isomorphism `Lan_{ι^op}(LocConst(-, X(*)) ∘ ι^op) ≅ LocConst(-, X(*))`. -/
noncomputable def lightLanLocallyConstantIso (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) :
    pointwiseLeftKanExtension toLightProfinite.op
        (toLightProfinite.op ⋙ CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj
          (X.obj (op (LightProfinite.of PUnit.{u + 1})))) ≅
      CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj
        (X.obj (op (LightProfinite.of PUnit.{u + 1}))) :=
  (lightPresheafIsoLeftKanExtension _
    (lightLocallyConstantPresheaf_satisfiesLightColimitCondition
      (X.obj (op (LightProfinite.of PUnit.{u + 1}))))).symm

/-- Three-step isomorphism `X ≅ LocallyConstant(-, X(*))` for product-preserving `X`. -/
noncomputable def lightPresheafIsoLocallyConstantOfColimitCondition
    (X : LightProfinite.{u}ᵒᵖ ⥤ Type u) [PreservesFiniteProducts X]
    (hX : SatisfiesLightColimitCondition X) :
    X ≅ CompHausLike.LocallyConstant.functorToPresheaves.{u, u}.obj
      (X.obj (op (LightProfinite.of PUnit.{u + 1}))) :=
  lightPresheafIsoLeftKanExtension X hX ≪≫
    lightLanMiddleIsoOfColimitCondition X ≪≫ lightLanLocallyConstantIso X

/-- A light condensed set satisfying the light colimit condition lies in
`LocallyConstant.functor.essImage`. -/
theorem mem_lightLocallyConstant_essImage_of_colimitCondition (X : LightCondSet.{u})
    (hX : SatisfiesLightColimitCondition X.obj) :
    LightCondSet.LocallyConstant.functor.{u}.essImage X := by
  let Y := X.obj.obj (op (LightProfinite.of PUnit.{u + 1}))
  let β : X ≅ LightCondSet.LocallyConstant.functor.obj Y :=
    (sheafToPresheaf (coherentTopology LightProfinite.{u}) (Type u)).preimageIso
      (lightPresheafIsoLocallyConstantOfColimitCondition X.obj hX)
  exact ⟨Y, ⟨β.symm⟩⟩

/-- A light condensed set is discrete iff it satisfies the light colimit condition. -/
theorem isDiscrete_lightCondSet_iff_colimitCondition (X : LightCondSet.{u}) :
    X.IsDiscrete ↔ SatisfiesLightColimitCondition X.obj :=
  ⟨satisfiesLightColimitCondition_of_isDiscrete X,
    fun hX ↦ (isDiscrete_lightCondSet_iff_essImage_locallyConstant X).mpr
      (mem_lightLocallyConstant_essImage_of_colimitCondition X hX)⟩

end Papers.arxiv_2410_17847
