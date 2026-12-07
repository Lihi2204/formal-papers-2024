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

public import Mathlib.Condensed.Discrete.Characterization
public import Papers.arxiv_2410_17847.Sheafification
public import Papers.arxiv_2410_17847.LocallyConstant
public import Papers.arxiv_2410_17847.ConstantSheaves
public import Papers.arxiv_2410_17847.ProfiniteColimit

/-!
# Characterization of Discrete Condensed Sets and Condensed Modules

This module completes the formalization of Dagur Asgeirsson, *"A formal characterization of
discrete condensed objects"* (`arXiv:2410.17847v3`), covering Section 1 (`1-intro.tex:58-92`),
the canonical-map form of Theorem B (`5-colimit.tex:66-74`), Section 6 (`6-modules.tex:1-64`),
and Section 7 (`8-summary.tex:1-38`).

In Section 6, we study `L : ModuleCat.{u + 1} R ⥤ CondensedMod.{u} R` sending `M` to
`LocallyConstant(-, M)` by reducing to condensed sets along `Condensed.forget R` via
`sheafCompose_reflectsIsomorphisms` (`Sheafification.lean`),
`constantSheafAdj_counit_triangle_hom` and `isConstant_iff_isIso_constantSheafAdj_counit`
(`ConstantSheaves.lean`), and `isDiscrete_condensedSet_iff_essImage_locallyConstant`
(`LocallyConstant.lean`). We construct `constantSheafModuleIso : Condensed.discrete _ ≅ L`,
deduce the adjunction and full faithfulness of `L` via `fullyFaithfulOfCompIsoId`, and prove
Theorem C (`isDiscrete_condensedMod_iff_forget`) via
`isConstant_iff_sheafCompose_of_reflectsIsomorphisms`, together with light condensed variants.

In Section 7, we assemble the five-condition summary characterizations
`condensedSet_discrete_tfae`, `condensedMod_discrete_tfae`, `lightCondSet_discrete_tfae`, and
`lightCondMod_discrete_tfae`, and verify non-vacuity on `ULift.{1} Bool` and `ULift.{1} ℤ`.
All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2410.17847».isDiscrete_condensedSet_iff_exists_iso`,
  `Papers.«arxiv-2410.17847».isDiscrete_condensedSet_iff_isIso_colimitDesc`: Definition 1.1 and
  canonical-colimit-map Theorem B (with light variants).
* `Papers.«arxiv-2410.17847».condensedModLocallyConstantFunctor`,
  `Papers.«arxiv-2410.17847».moduleIsoLocallyConstantPUnit`,
  `Papers.«arxiv-2410.17847».isIso_counit_condensedModLocallyConstant`,
  `Papers.«arxiv-2410.17847».constantSheafModuleIsoComponents`,
  `Papers.«arxiv-2410.17847».constantSheafModuleIso_naturality`,
  `Papers.«arxiv-2410.17847».constantSheafModuleIso`: Construction 6.1, Lemma 6.2, and
  Lemma 6.3.
* `Papers.«arxiv-2410.17847».condensedModLocallyConstant_adjunction`,
  `Papers.«arxiv-2410.17847».condensedModLocallyConstant_fullyFaithful`,
  `Papers.«arxiv-2410.17847».isDiscrete_condensedMod_iff_forget`: Lemma 6.4 and Theorem C
  (with light variants).
* `Papers.«arxiv-2410.17847».condensedSet_discrete_tfae`,
  `Papers.«arxiv-2410.17847».condensedMod_discrete_tfae`,
  `Papers.«arxiv-2410.17847».lightCondSet_discrete_tfae`,
  `Papers.«arxiv-2410.17847».lightCondMod_discrete_tfae`: Section 7 summary theorems and remark.

## Source correspondence

* `1-intro.tex`:
  * `def:discrete_condensed_set` ↔ `isDiscrete_condensedSet_iff_exists_iso`
  * `thm:A` ↔ `isDiscrete_condensedSet_iff_essImage_locallyConstant`,
    `isDiscrete_condensedSet_iff_exists_iso_locallyConstant` (`LocallyConstant.lean`)
  * `thm:B` ↔ `isDiscrete_condensedSet_iff_colimitCondition` (`ProfiniteColimit.lean`),
    `isDiscrete_condensedSet_iff_isIso_colimitDesc`
  * `thm:C` ↔ `isDiscrete_condensedMod_iff_forget`
* `6-modules.tex`:
  * Unlabelled functor (`6-modules.tex:3-7`) ↔ `condensedModLocallyConstantFunctor`
  * `const:constantSheafModuleIso` ↔ `moduleIsoLocallyConstantPUnit`,
    `constantSheafModuleIsoComponents`, `constantSheafModuleIso`
  * Unlabelled lemma (`6-modules.tex:32-39`) ↔ `isIso_counit_condensedModLocallyConstant`
  * `lemma:constantSheafModuleIso_natural` ↔ `constantSheafModuleIso_naturality`
  * `lemma:LModuleFF` ↔ `condensedModLocallyConstant_adjunction`,
    `condensedModLocallyConstant_fullyFaithful`
  * `thm:main_module` ↔ `isDiscrete_condensedMod_iff_forget`
* `8-summary.tex`:
  * `thm:summary` ↔ `condensedSet_discrete_tfae`
  * `thm:summary_mod` ↔ `condensedMod_discrete_tfae`
  * Remark 7.3 (`8-summary.tex:31-36`) ↔ `lightCondSet_discrete_tfae`,
    `lightCondMod_discrete_tfae`
-/

public section

namespace Papers.arxiv_2410_17847

open CategoryTheory Limits Functor Opposite

universe u v

/-! ### Section 1 and Theorem B bridges -/

/-- Definition 1.1 (`def:discrete_condensed_set`): a condensed set `X` is discrete if and only if
there exists a set `X'` and an isomorphism `X ≅ (Condensed.discrete (Type (u + 1))).obj X'`. -/
theorem isDiscrete_condensedSet_iff_exists_iso (X : CondensedSet.{u}) :
    X.IsDiscrete ↔
      ∃ X' : Type (u + 1), Nonempty (X ≅ (Condensed.discrete (Type (u + 1))).obj X') :=
  (isConstantSheaf_iff_exists_iso (coherentTopology CompHaus.{u}) X).trans
    ⟨fun ⟨X', ⟨e⟩⟩ ↦ ⟨X', ⟨e.symm⟩⟩, fun ⟨X', ⟨e⟩⟩ ↦ ⟨X', ⟨e.symm⟩⟩⟩

/-- A light condensed set `X` is discrete if and only if there exists a set `X'` and an
isomorphism `X ≅ (LightCondensed.discrete (Type u)).obj X'`. -/
theorem isDiscrete_lightCondSet_iff_exists_iso (X : LightCondSet.{u}) :
    X.IsDiscrete ↔ ∃ X' : Type u, Nonempty (X ≅ (LightCondensed.discrete (Type u)).obj X') :=
  (isConstantSheaf_iff_exists_iso (coherentTopology LightProfinite.{u}) X).trans
    ⟨fun ⟨X', ⟨e⟩⟩ ↦ ⟨X', ⟨e.symm⟩⟩, fun ⟨X', ⟨e⟩⟩ ↦ ⟨X', ⟨e.symm⟩⟩⟩

/-- Theorem B (canonical colimit map formulation): a condensed set `X` is discrete iff for every
profinite set `S`, the canonical map `colimit (S.diagram.op ⋙ X) ⟶ X(S)` is an isomorphism. -/
theorem isDiscrete_condensedSet_iff_isIso_colimitDesc (X : CondensedSet.{u}) :
    X.IsDiscrete ↔
      ∀ S : Profinite.{u},
        IsIso (colimit.desc (S.diagram.op ⋙ (profiniteToCompHaus.op ⋙ X.obj))
          (profiniteLimitCocone (profiniteToCompHaus.op ⋙ X.obj) S)) :=
  (isDiscrete_condensedSet_iff_colimitCondition X).trans
    (satisfiesColimitCondition_iff_isIso_colimitDesc (profiniteToCompHaus.op ⋙ X.obj))

/-- Light condensed counterpart of `isDiscrete_condensedSet_iff_isIso_colimitDesc`. -/
theorem isDiscrete_lightCondSet_iff_isIso_colimitDesc (X : LightCondSet.{u}) :
    X.IsDiscrete ↔
      ∀ S : LightProfinite.{u},
        IsIso (colimit.desc (S.diagram.rightOp ⋙ X.obj) (lightProfiniteLimitCocone X.obj S)) :=
  (isDiscrete_lightCondSet_iff_colimitCondition X).trans
    (satisfiesLightColimitCondition_iff_isIso_colimitDesc X.obj)

/-! ### Section 6: Discrete condensed `R`-modules -/

private theorem isIso_constantSheafAdj_counit_of_forget_isConstant
    {C : Type (u + 1)} [LargeCategory C] (J : GrothendieckTopology C)
    {T : C} (hT : IsTerminal T) (R : Type v) [Ring R]
    [HasWeakSheafify J (ModuleCat.{v} R)] [HasWeakSheafify J (Type v)]
    [J.HasSheafCompose (CategoryTheory.forget (ModuleCat.{v} R))]
    [J.PreservesSheafification (CategoryTheory.forget (ModuleCat.{v} R))]
    [(constantSheaf J (Type v)).Full] [(constantSheaf J (Type v)).Faithful]
    (F : Sheaf J (ModuleCat.{v} R))
    (hF : ((sheafCompose J (CategoryTheory.forget (ModuleCat.{v} R))).obj F).IsConstant J) :
    IsIso ((CategoryTheory.constantSheafAdj J (ModuleCat.{v} R) hT).counit.app F) := by
  let U := CategoryTheory.forget (ModuleCat.{v} R)
  have hRefl : (sheafCompose J U).ReflectsIsomorphisms := sheafCompose_reflectsIsomorphisms J U
  have hCounit :
      IsIso ((constantSheafAdjunction J (Type v) hT).counit.app ((sheafCompose J U).obj F)) :=
    (isConstant_iff_isIso_constantSheafAdj_counit J hT ((sheafCompose J U).obj F)).mp hF
  have hMap : IsIso ((sheafCompose J U).map
      ((CategoryTheory.constantSheafAdj J (ModuleCat.{v} R) hT).counit.app F)) := by
    rw [← constantSheafAdjunction_eq J (ModuleCat.{v} R) hT,
      ← constantSheafAdj_counit_triangle_hom J U hT F]
    exact IsIso.comp_isIso' inferInstance hCounit
  have : IsIso ((sheafCompose J U).map
      ((CategoryTheory.constantSheafAdj J (ModuleCat.{v} R) hT).counit.app F)) := hMap
  exact isIso_of_reflects_iso _ (sheafCompose J U)

section CondensedModules

variable (R : Type (u + 1)) [Ring R]

/-- The locally constant sheaf functor `L : ModuleCat.{u + 1} R ⥤ CondensedMod.{u} R`. -/
@[expose] def condensedModLocallyConstantFunctor : ModuleCat.{u + 1} R ⥤ CondensedMod.{u} R :=
  CondensedMod.LocallyConstant.functor R

/-- Defining equation for `condensedModLocallyConstantFunctor`. -/
theorem condensedModLocallyConstantFunctor_def :
    condensedModLocallyConstantFunctor R = CondensedMod.LocallyConstant.functor R := rfl

/-- Canonical isomorphism `M ≅ LocallyConstant (CompHaus.of PUnit) M` in `ModuleCat.{u + 1} R`
given by constant functions and evaluation at `PUnit.unit`. -/
@[expose] noncomputable def moduleIsoLocallyConstantPUnit (M : ModuleCat.{u + 1} R) :
    M ≅ ModuleCat.of R (LocallyConstant (CompHaus.of PUnit.{u + 1}) M) where
  hom := ModuleCat.ofHom (LocallyConstant.constₗ R)
  inv := ModuleCat.ofHom (LocallyConstant.evalₗ R PUnit.unit)
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext f p; rcases p with ⟨⟩; rfl

/-- Defining equations for `moduleIsoLocallyConstantPUnit`. -/
theorem moduleIsoLocallyConstantPUnit_def (M : ModuleCat.{u + 1} R) :
    (moduleIsoLocallyConstantPUnit R M).hom = ModuleCat.ofHom (LocallyConstant.constₗ R) ∧
      (moduleIsoLocallyConstantPUnit R M).inv =
        ModuleCat.ofHom (LocallyConstant.evalₗ R PUnit.unit) := ⟨rfl, rfl⟩

/-- Applying `(moduleIsoLocallyConstantPUnit R M).hom` gives the constant locally constant map. -/
@[simp]
theorem moduleIsoLocallyConstantPUnit_hom_apply (M : ModuleCat.{u + 1} R) (x : M) :
    (moduleIsoLocallyConstantPUnit R M).hom x =
      LocallyConstant.const (CompHaus.of PUnit.{u + 1}) x := rfl

/-- Applying `(moduleIsoLocallyConstantPUnit R M).inv` evaluates at `PUnit.unit`. -/
@[simp]
theorem moduleIsoLocallyConstantPUnit_inv_apply (M : ModuleCat.{u + 1} R)
    (f : LocallyConstant (CompHaus.of PUnit.{u + 1}) M) :
    (moduleIsoLocallyConstantPUnit R M).inv f = f PUnit.unit := rfl

/-- Naturality of `moduleIsoLocallyConstantPUnit` in `M`. -/
theorem moduleIsoLocallyConstantPUnit_naturality {M N : ModuleCat.{u + 1} R} (f : M ⟶ N) :
    f ≫ (moduleIsoLocallyConstantPUnit R N).hom =
      (moduleIsoLocallyConstantPUnit R M).hom ≫
        (Condensed.underlying (ModuleCat.{u + 1} R)).map
          ((CondensedMod.LocallyConstant.functor R).map f) := by
  ext x p; rcases p with ⟨⟩; rfl

/-- Naturality of `(moduleIsoLocallyConstantPUnit R _).inv` in `M`. -/
theorem moduleIsoLocallyConstantPUnit_inv_naturality {M N : ModuleCat.{u + 1} R} (f : M ⟶ N) :
    (Condensed.underlying (ModuleCat.{u + 1} R)).map
        ((CondensedMod.LocallyConstant.functor R).map f) ≫
      (moduleIsoLocallyConstantPUnit R N).inv =
      (moduleIsoLocallyConstantPUnit R M).inv ≫ f := by
  ext f; rfl

/-- Lemma 6.2 (`6-modules.tex:32-39`): for any `R`-module `M`, the counit of the constant
sheaf adjunction applied at `(CondensedMod.LocallyConstant.functor R).obj M` is an isomorphism. -/
theorem isIso_counit_condensedModLocallyConstant (M : ModuleCat.{u + 1} R) :
    IsIso ((Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)).counit.app
      ((CondensedMod.LocallyConstant.functor R).obj M)) := by
  let J := coherentTopology CompHaus.{u}
  let U := CategoryTheory.forget (ModuleCat.{u + 1} R)
  let F := (CondensedMod.LocallyConstant.functor R).obj M
  have : HasSheafify J (ModuleCat.{u + 1} R) := hasSheafify_largeModule J R
  have : HasSheafify J (Type (u + 1)) := hasSheafify_largeType J
  have : J.HasSheafCompose U := hasSheafCompose_forget_largeModule J R
  have : J.PreservesSheafification U := preservesSheafification_forget_largeModule J R
  have : (constantSheaf J (Type (u + 1))).Full := condensedSetDiscrete_full
  have : (constantSheaf J (Type (u + 1))).Faithful := condensedSetDiscrete_faithful
  have hDisc : ((sheafCompose J U).obj F).IsConstant J :=
    (isDiscrete_condensedSet_iff_essImage_locallyConstant ((sheafCompose J U).obj F)).mpr
      ⟨(M : Type (u + 1)), ⟨Iso.refl _⟩⟩
  exact isIso_constantSheafAdj_counit_of_forget_isConstant J CompHaus.isTerminalPUnit R F hDisc

/-- Component isomorphism `(Condensed.discrete (ModuleCat.{u + 1} R)).obj M ≅
(CondensedMod.LocallyConstant.functor R).obj M` of Construction 6.1. -/
@[expose] noncomputable def constantSheafModuleIsoComponents (M : ModuleCat.{u + 1} R) :
    (Condensed.discrete (ModuleCat.{u + 1} R)).obj M ≅
      (CondensedMod.LocallyConstant.functor R).obj M :=
  (Condensed.discrete (ModuleCat.{u + 1} R)).mapIso (moduleIsoLocallyConstantPUnit R M) ≪≫
    @asIso _ _ _ _ ((Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)).counit.app
      ((CondensedMod.LocallyConstant.functor R).obj M))
      (isIso_counit_condensedModLocallyConstant R M)

/-- Defining equation for `constantSheafModuleIsoComponents`. -/
theorem constantSheafModuleIsoComponents_def (M : ModuleCat.{u + 1} R) :
    constantSheafModuleIsoComponents R M =
      (Condensed.discrete (ModuleCat.{u + 1} R)).mapIso (moduleIsoLocallyConstantPUnit R M) ≪≫
        @asIso _ _ _ _ ((Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)).counit.app
          ((CondensedMod.LocallyConstant.functor R).obj M))
          (isIso_counit_condensedModLocallyConstant R M) := rfl

/-- Forward morphism formula for `constantSheafModuleIsoComponents`. -/
@[simp]
theorem constantSheafModuleIsoComponents_hom (M : ModuleCat.{u + 1} R) :
    (constantSheafModuleIsoComponents R M).hom =
      (Condensed.discrete (ModuleCat.{u + 1} R)).map (moduleIsoLocallyConstantPUnit R M).hom ≫
        (Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)).counit.app
          ((CondensedMod.LocallyConstant.functor R).obj M) := rfl

/-- Lemma 6.3 (`lemma:constantSheafModuleIso_natural`): naturality of
`constantSheafModuleIsoComponents` in `M : ModuleCat.{u + 1} R`. -/
theorem constantSheafModuleIso_naturality {M N : ModuleCat.{u + 1} R} (f : M ⟶ N) :
    (Condensed.discrete (ModuleCat.{u + 1} R)).map f ≫
        (constantSheafModuleIsoComponents R N).hom =
      (constantSheafModuleIsoComponents R M).hom ≫
        (CondensedMod.LocallyConstant.functor R).map f := by
  rw [constantSheafModuleIsoComponents_hom, constantSheafModuleIsoComponents_hom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm).trans ?_
  refine (congrArg (fun k ↦ (Condensed.discrete (ModuleCat.{u + 1} R)).map k ≫ _)
    (moduleIsoLocallyConstantPUnit_naturality R f)).trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have hnat := (Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)).counit.naturality
    ((CondensedMod.LocallyConstant.functor R).map f)
  exact (congrArg ((Condensed.discrete (ModuleCat.{u + 1} R)).map
    (moduleIsoLocallyConstantPUnit R M).hom ≫ ·) hnat).trans (Category.assoc _ _ _).symm

/-- Construction 6.1 (`const:constantSheafModuleIso`): natural isomorphism
`Condensed.discrete (ModuleCat.{u + 1} R) ≅ CondensedMod.LocallyConstant.functor R`. -/
@[expose] noncomputable def constantSheafModuleIso :
    Condensed.discrete (ModuleCat.{u + 1} R) ≅ CondensedMod.LocallyConstant.functor R :=
  NatIso.ofComponents (constantSheafModuleIsoComponents R)
    (fun {_ _} f ↦ constantSheafModuleIso_naturality R f)

/-- Defining equation for `constantSheafModuleIso`. -/
theorem constantSheafModuleIso_def :
    constantSheafModuleIso R =
      NatIso.ofComponents (constantSheafModuleIsoComponents R)
        (fun {_ _} f ↦ constantSheafModuleIso_naturality R f) := rfl

/-- Component formula for the forward direction of `constantSheafModuleIso`. -/
@[simp]
theorem constantSheafModuleIso_hom_app (M : ModuleCat.{u + 1} R) :
    (constantSheafModuleIso R).hom.app M = (constantSheafModuleIsoComponents R M).hom := rfl

/-- Component formula for the inverse direction of `constantSheafModuleIso`. -/
@[simp]
theorem constantSheafModuleIso_inv_app (M : ModuleCat.{u + 1} R) :
    (constantSheafModuleIso R).inv.app M = (constantSheafModuleIsoComponents R M).inv := rfl

/-- Inverse natural isomorphism
`CondensedMod.LocallyConstant.functor R ≅ Condensed.discrete _`. -/
@[expose] noncomputable def locallyConstantModuleIsoDiscrete :
    CondensedMod.LocallyConstant.functor R ≅ Condensed.discrete (ModuleCat.{u + 1} R) :=
  (constantSheafModuleIso R).symm

/-- Defining equation for `locallyConstantModuleIsoDiscrete`. -/
theorem locallyConstantModuleIsoDiscrete_def :
    locallyConstantModuleIsoDiscrete R = (constantSheafModuleIso R).symm := rfl

/-- Adjunction `CondensedMod.LocallyConstant.functor R ⊣ Condensed.underlying (ModuleCat R)`
obtained from `Condensed.discreteUnderlyingAdj` along `constantSheafModuleIso`. -/
noncomputable def condensedModLocallyConstant_adjunction :
    CondensedMod.LocallyConstant.functor R ⊣ Condensed.underlying (ModuleCat.{u + 1} R) :=
  Adjunction.ofNatIsoLeft (Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R))
    (constantSheafModuleIso R)

/-- Lemma 6.4 (`lemma:LModuleFF`): `CondensedMod.LocallyConstant.functor R` is fully faithful,
proved via `fullyFaithfulOfCompIsoId` (`Sheafification.lean`). -/
noncomputable def condensedModLocallyConstant_fullyFaithful :
    (CondensedMod.LocallyConstant.functor R).FullyFaithful :=
  fullyFaithfulOfCompIsoId (condensedModLocallyConstant_adjunction R)
    (NatIso.ofComponents (fun M ↦ (moduleIsoLocallyConstantPUnit R M).symm)
      (fun {_ _} f ↦ (moduleIsoLocallyConstantPUnit_inv_naturality R f).symm))

/-- Full faithfulness of `Condensed.discrete (ModuleCat.{u + 1} R)` transported along
`locallyConstantModuleIsoDiscrete`. -/
noncomputable def condensedModDiscrete_fullyFaithful :
    (Condensed.discrete (ModuleCat.{u + 1} R)).FullyFaithful :=
  (condensedModLocallyConstant_fullyFaithful R).ofIso (locallyConstantModuleIsoDiscrete R)

/-- A condensed `R`-module is discrete iff it lies in the essential image of
`CondensedMod.LocallyConstant.functor R`. -/
theorem isDiscrete_condensedMod_iff_essImage_locallyConstant (M : CondensedMod.{u} R) :
    M.IsDiscrete ↔ (CondensedMod.LocallyConstant.functor R).essImage M := by
  have hess :
      (CondensedMod.LocallyConstant.functor R).essImage M ↔
        (Condensed.discrete (ModuleCat.{u + 1} R)).essImage M := by
    rw [Functor.essImage_eq_of_natIso (locallyConstantModuleIsoDiscrete R)]
  exact ⟨fun ⟨h⟩ ↦ hess.mpr h, fun h ↦ ⟨hess.mp h⟩⟩

/-- A condensed `R`-module is discrete iff `M ≅ (CondensedMod.LocallyConstant.functor R).obj N`
for some `N : ModuleCat.{u + 1} R`. -/
theorem isDiscrete_condensedMod_iff_exists_iso_locallyConstant (M : CondensedMod.{u} R) :
    M.IsDiscrete ↔
      ∃ N : ModuleCat.{u + 1} R,
        Nonempty (M ≅ (CondensedMod.LocallyConstant.functor R).obj N) := by
  rw [isDiscrete_condensedMod_iff_essImage_locallyConstant]
  exact ⟨fun ⟨N, ⟨i⟩⟩ ↦ ⟨N, ⟨i.symm⟩⟩, fun ⟨N, ⟨i⟩⟩ ↦ ⟨N, ⟨i.symm⟩⟩⟩

/-- A condensed `R`-module is discrete iff `M ≅ (Condensed.discrete (ModuleCat.{u + 1} R)).obj N`
for some `N : ModuleCat.{u + 1} R`. -/
theorem isDiscrete_condensedMod_iff_exists_iso (M : CondensedMod.{u} R) :
    M.IsDiscrete ↔
      ∃ N : ModuleCat.{u + 1} R,
        Nonempty (M ≅ (Condensed.discrete (ModuleCat.{u + 1} R)).obj N) :=
  (isConstantSheaf_iff_exists_iso (coherentTopology CompHaus.{u}) M).trans
    ⟨fun ⟨N, ⟨e⟩⟩ ↦ ⟨N, ⟨e.symm⟩⟩, fun ⟨N, ⟨e⟩⟩ ↦ ⟨N, ⟨e.symm⟩⟩⟩

/-- Theorem C (`thm:main_module`, `thm:C`): a condensed `R`-module `M` is discrete
if and only if its underlying condensed set `(Condensed.forget R).obj M` is discrete. -/
theorem isDiscrete_condensedMod_iff_forget (M : CondensedMod.{u} R) :
    M.IsDiscrete ↔ ((Condensed.forget R).obj M).IsDiscrete := by
  let J := coherentTopology CompHaus.{u}
  let U := CategoryTheory.forget (ModuleCat.{u + 1} R)
  have : HasSheafify J (ModuleCat.{u + 1} R) := hasSheafify_largeModule J R
  have : HasSheafify J (Type (u + 1)) := hasSheafify_largeType J
  have : J.HasSheafCompose U := hasSheafCompose_forget_largeModule J R
  have : J.PreservesSheafification U := preservesSheafification_forget_largeModule J R
  have : (constantSheaf J (ModuleCat.{u + 1} R)).Full :=
    (condensedModDiscrete_fullyFaithful R).full
  have : (constantSheaf J (ModuleCat.{u + 1} R)).Faithful :=
    (condensedModDiscrete_fullyFaithful R).faithful
  have : (constantSheaf J (Type (u + 1))).Full := condensedSetDiscrete_full
  have : (constantSheaf J (Type (u + 1))).Faithful := condensedSetDiscrete_faithful
  exact isConstant_iff_sheafCompose_of_reflectsIsomorphisms J U CompHaus.isTerminalPUnit M

end CondensedModules

/-! ### Light condensed `R`-modules -/

section LightCondensedModules

variable (R : Type u) [Ring R]

/-- The locally constant sheaf functor `L : ModuleCat.{u} R ⥤ LightCondMod.{u} R`. -/
@[expose] def lightCondModLocallyConstantFunctor : ModuleCat.{u} R ⥤ LightCondMod.{u} R :=
  LightCondMod.LocallyConstant.functor R

/-- Defining equation for `lightCondModLocallyConstantFunctor`. -/
theorem lightCondModLocallyConstantFunctor_def :
    lightCondModLocallyConstantFunctor R = LightCondMod.LocallyConstant.functor R := rfl

/-- Canonical isomorphism `M ≅ LocallyConstant (LightProfinite.of PUnit) M`. -/
@[expose] noncomputable def lightModuleIsoLocallyConstantPUnit (M : ModuleCat.{u} R) :
    M ≅ ModuleCat.of R (LocallyConstant (LightProfinite.of PUnit.{u + 1}) M) where
  hom := ModuleCat.ofHom (LocallyConstant.constₗ R)
  inv := ModuleCat.ofHom (LocallyConstant.evalₗ R PUnit.unit)
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext f p; rcases p with ⟨⟩; rfl

/-- Naturality of `lightModuleIsoLocallyConstantPUnit` in `M`. -/
theorem lightModuleIsoLocallyConstantPUnit_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    f ≫ (lightModuleIsoLocallyConstantPUnit R N).hom =
      (lightModuleIsoLocallyConstantPUnit R M).hom ≫
        (LightCondensed.underlying (ModuleCat.{u} R)).map
          ((LightCondMod.LocallyConstant.functor R).map f) := by
  ext x p; rcases p with ⟨⟩; rfl

/-- Naturality of `(lightModuleIsoLocallyConstantPUnit R _).inv` in `M`. -/
theorem lightModuleIsoLocallyConstantPUnit_inv_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (LightCondensed.underlying (ModuleCat.{u} R)).map
        ((LightCondMod.LocallyConstant.functor R).map f) ≫
      (lightModuleIsoLocallyConstantPUnit R N).inv =
      (lightModuleIsoLocallyConstantPUnit R M).inv ≫ f := by
  ext f; rfl

/-- Light condensed counterpart of `isIso_counit_condensedModLocallyConstant`. -/
theorem isIso_counit_lightCondModLocallyConstant (M : ModuleCat.{u} R) :
    IsIso ((LightCondensed.discreteUnderlyingAdj (ModuleCat.{u} R)).counit.app
      ((LightCondMod.LocallyConstant.functor R).obj M)) := by
  let J := coherentTopology LightProfinite.{u}
  let U := CategoryTheory.forget (ModuleCat.{u} R)
  let F := (LightCondMod.LocallyConstant.functor R).obj M
  have : HasSheafify J (ModuleCat.{u} R) := hasSheafify_smallModule J R
  have : HasSheafify J (Type u) := hasSheafify_smallType J
  have : J.HasSheafCompose U := hasSheafCompose_forget_smallModule J R
  have : J.PreservesSheafification U := preservesSheafification_forget_smallModule J R
  have : (constantSheaf J (Type u)).Full := lightCondSetDiscrete_full
  have : (constantSheaf J (Type u)).Faithful := lightCondSetDiscrete_faithful
  have hDisc : ((sheafCompose J U).obj F).IsConstant J :=
    (isDiscrete_lightCondSet_iff_essImage_locallyConstant ((sheafCompose J U).obj F)).mpr
      ⟨(M : Type u), ⟨Iso.refl _⟩⟩
  exact isIso_constantSheafAdj_counit_of_forget_isConstant
    J LightProfinite.isTerminalPUnit R F hDisc

/-- Component isomorphism `(LightCondensed.discrete (ModuleCat.{u} R)).obj M ≅
(LightCondMod.LocallyConstant.functor R).obj M`. -/
@[expose] noncomputable def lightConstantSheafModuleIsoComponents (M : ModuleCat.{u} R) :
    (LightCondensed.discrete (ModuleCat.{u} R)).obj M ≅
      (LightCondMod.LocallyConstant.functor R).obj M :=
  (LightCondensed.discrete (ModuleCat.{u} R)).mapIso (lightModuleIsoLocallyConstantPUnit R M) ≪≫
    @asIso _ _ _ _ ((LightCondensed.discreteUnderlyingAdj (ModuleCat.{u} R)).counit.app
      ((LightCondMod.LocallyConstant.functor R).obj M))
      (isIso_counit_lightCondModLocallyConstant R M)

/-- Forward morphism formula for `lightConstantSheafModuleIsoComponents`. -/
@[simp]
theorem lightConstantSheafModuleIsoComponents_hom (M : ModuleCat.{u} R) :
    (lightConstantSheafModuleIsoComponents R M).hom =
      (LightCondensed.discrete (ModuleCat.{u} R)).map
          (lightModuleIsoLocallyConstantPUnit R M).hom ≫
        (LightCondensed.discreteUnderlyingAdj (ModuleCat.{u} R)).counit.app
          ((LightCondMod.LocallyConstant.functor R).obj M) := rfl

/-- Naturality of `lightConstantSheafModuleIsoComponents` in `M : ModuleCat.{u} R`. -/
theorem lightConstantSheafModuleIso_naturality {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (LightCondensed.discrete (ModuleCat.{u} R)).map f ≫
        (lightConstantSheafModuleIsoComponents R N).hom =
      (lightConstantSheafModuleIsoComponents R M).hom ≫
        (LightCondMod.LocallyConstant.functor R).map f := by
  rw [lightConstantSheafModuleIsoComponents_hom, lightConstantSheafModuleIsoComponents_hom]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm).trans ?_
  refine (congrArg (fun k ↦ (LightCondensed.discrete (ModuleCat.{u} R)).map k ≫ _)
    (lightModuleIsoLocallyConstantPUnit_naturality R f)).trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  have hnat := (LightCondensed.discreteUnderlyingAdj (ModuleCat.{u} R)).counit.naturality
    ((LightCondMod.LocallyConstant.functor R).map f)
  exact (congrArg ((LightCondensed.discrete (ModuleCat.{u} R)).map
    (lightModuleIsoLocallyConstantPUnit R M).hom ≫ ·) hnat).trans (Category.assoc _ _ _).symm

/-- Natural isomorphism
`LightCondensed.discrete (ModuleCat.{u} R) ≅ LightCondMod.LocallyConstant.functor R`. -/
@[expose] noncomputable def lightConstantSheafModuleIso :
    LightCondensed.discrete (ModuleCat.{u} R) ≅ LightCondMod.LocallyConstant.functor R :=
  NatIso.ofComponents (lightConstantSheafModuleIsoComponents R)
    (fun {_ _} f ↦ lightConstantSheafModuleIso_naturality R f)

/-- Inverse natural isomorphism
`LightCondMod.LocallyConstant.functor R ≅ LightCondensed.discrete (ModuleCat.{u} R)`. -/
@[expose] noncomputable def lightLocallyConstantModuleIsoDiscrete :
    LightCondMod.LocallyConstant.functor R ≅ LightCondensed.discrete (ModuleCat.{u} R) :=
  (lightConstantSheafModuleIso R).symm

/-- Adjunction `LightCondMod.LocallyConstant.functor R ⊣ LightCondensed.underlying _`. -/
noncomputable def lightCondModLocallyConstant_adjunction :
    LightCondMod.LocallyConstant.functor R ⊣ LightCondensed.underlying (ModuleCat.{u} R) :=
  Adjunction.ofNatIsoLeft (LightCondensed.discreteUnderlyingAdj (ModuleCat.{u} R))
    (lightConstantSheafModuleIso R)

/-- Full faithfulness of `LightCondMod.LocallyConstant.functor R` via
`fullyFaithfulOfCompIsoId`. -/
noncomputable def lightCondModLocallyConstant_fullyFaithful :
    (LightCondMod.LocallyConstant.functor R).FullyFaithful :=
  fullyFaithfulOfCompIsoId (lightCondModLocallyConstant_adjunction R)
    (NatIso.ofComponents (fun M ↦ (lightModuleIsoLocallyConstantPUnit R M).symm)
      (fun {_ _} f ↦ (lightModuleIsoLocallyConstantPUnit_inv_naturality R f).symm))

/-- Full faithfulness of `LightCondensed.discrete (ModuleCat.{u} R)`. -/
noncomputable def lightCondModDiscrete_fullyFaithful :
    (LightCondensed.discrete (ModuleCat.{u} R)).FullyFaithful :=
  (lightCondModLocallyConstant_fullyFaithful R).ofIso (lightLocallyConstantModuleIsoDiscrete R)

/-- A light condensed `R`-module is discrete iff it lies in the essential image of
`LightCondMod.LocallyConstant.functor R`. -/
theorem isDiscrete_lightCondMod_iff_essImage_locallyConstant (M : LightCondMod.{u} R) :
    M.IsDiscrete ↔ (LightCondMod.LocallyConstant.functor R).essImage M := by
  have hess :
      (LightCondMod.LocallyConstant.functor R).essImage M ↔
        (LightCondensed.discrete (ModuleCat.{u} R)).essImage M := by
    rw [Functor.essImage_eq_of_natIso (lightLocallyConstantModuleIsoDiscrete R)]
  exact ⟨fun ⟨h⟩ ↦ hess.mpr h, fun h ↦ ⟨hess.mp h⟩⟩

/-- Light condensed counterpart of `isDiscrete_condensedMod_iff_forget`. -/
theorem isDiscrete_lightCondMod_iff_forget (M : LightCondMod.{u} R) :
    M.IsDiscrete ↔ ((LightCondensed.forget R).obj M).IsDiscrete := by
  let J := coherentTopology LightProfinite.{u}
  let U := CategoryTheory.forget (ModuleCat.{u} R)
  have : HasSheafify J (ModuleCat.{u} R) := hasSheafify_smallModule J R
  have : HasSheafify J (Type u) := hasSheafify_smallType J
  have : J.HasSheafCompose U := hasSheafCompose_forget_smallModule J R
  have : J.PreservesSheafification U := preservesSheafification_forget_smallModule J R
  have : (constantSheaf J (ModuleCat.{u} R)).Full :=
    (lightCondModDiscrete_fullyFaithful R).full
  have : (constantSheaf J (ModuleCat.{u} R)).Faithful :=
    (lightCondModDiscrete_fullyFaithful R).faithful
  have : (constantSheaf J (Type u)).Full := lightCondSetDiscrete_full
  have : (constantSheaf J (Type u)).Faithful := lightCondSetDiscrete_faithful
  exact isConstant_iff_sheafCompose_of_reflectsIsomorphisms J U LightProfinite.isTerminalPUnit M

end LightCondensedModules

/-! ### Section 7: Summary characterization theorems -/

private theorem isConstant_iff_isIso_adj_counit_aux
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    {D : Type*} [Category* D] [HasWeakSheafify J D]
    (hFull : (constantSheaf J D).Full) (hFaith : (constantSheaf J D).Faithful)
    {T : C} (hT : IsTerminal T) (F : Sheaf J D) :
    F.IsConstant J ↔ IsIso ((CategoryTheory.constantSheafAdj J D hT).counit.app F) := by
  rw [← constantSheafAdjunction_eq J D hT]
  exact isConstant_iff_isIso_constantSheafAdj_counit J hT F

/-- Theorem 7.1 (`thm:summary`): five-condition characterization of discrete condensed sets,
proved from `LocallyConstant.lean`, `ConstantSheaves.lean`, and `ProfiniteColimit.lean`. -/
theorem condensedSet_discrete_tfae (X : CondensedSet.{u}) :
    List.TFAE
      [ X.IsDiscrete
      , CondensedSet.LocallyConstant.functor.{u}.essImage X
      , IsIso ((Condensed.discreteUnderlyingAdj (Type (u + 1))).counit.app X)
      , IsIso (CondensedSet.LocallyConstant.adjunction.{u}.counit.app X)
      , SatisfiesColimitCondition (profiniteToCompHaus.op ⋙ X.obj)
      ] := by
  tfae_have 1 ↔ 2 := isDiscrete_condensedSet_iff_essImage_locallyConstant X
  tfae_have 1 ↔ 3 := isConstant_iff_isIso_adj_counit_aux (coherentTopology CompHaus.{u})
    condensedSetDiscrete_full condensedSetDiscrete_faithful CompHaus.isTerminalPUnit X
  tfae_have 2 ↔ 4 := by
    rw [← condensedSetLocallyConstantAdj_counit_eq]
    exact mem_essImage_iff_isIso_counit_app_of_fullyFaithful
      condensedSetLocallyConstantAdj condensedSetLocallyConstant_fullyFaithful X
  tfae_have 1 ↔ 5 := isDiscrete_condensedSet_iff_colimitCondition X
  tfae_finish

/-- Theorem 7.2 (`thm:summary_mod`): five-condition characterization of discrete condensed
`R`-modules via `isDiscrete_condensedMod_iff_forget` and filtered colimit preservation and
reflection of `forget (ModuleCat.{u + 1} R)`. -/
theorem condensedMod_discrete_tfae (R : Type (u + 1)) [Ring R] (M : CondensedMod.{u} R) :
    List.TFAE
      [ M.IsDiscrete
      , (CondensedMod.LocallyConstant.functor R).essImage M
      , IsIso ((Condensed.discreteUnderlyingAdj (ModuleCat.{u + 1} R)).counit.app M)
      , IsIso ((CondensedMod.LocallyConstant.adjunction R).counit.app M)
      , ∀ S : Profinite.{u}, Nonempty
          (IsColimit ((profiniteToCompHaus.op ⋙ M.obj).mapCocone S.asLimitCone.op))
      ] := by
  tfae_have 1 ↔ 2 := isDiscrete_condensedMod_iff_essImage_locallyConstant R M
  tfae_have 1 ↔ 3 := isConstant_iff_isIso_adj_counit_aux (coherentTopology CompHaus.{u})
    (condensedModDiscrete_fullyFaithful R).full (condensedModDiscrete_fullyFaithful R).faithful
    CompHaus.isTerminalPUnit M
  tfae_have 2 ↔ 4 :=
    mem_essImage_iff_isIso_counit_app_of_fullyFaithful
      (CondensedMod.LocallyConstant.adjunction R) (condensedModLocallyConstant_fullyFaithful R) M
  tfae_have 1 ↔ 5 := by
    rw [isDiscrete_condensedMod_iff_forget R M,
      ((condensedSet_discrete_tfae ((Condensed.forget R).obj M)).out 1 5 :),
      satisfiesColimitCondition_iff]
    let _ : PreservesFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{u + 1} R)) :=
      preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
    let _ : ReflectsFilteredColimitsOfSize.{u, u} (forget (ModuleCat.{u + 1} R)) :=
      reflectsFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
    exact ⟨fun h S ↦ ⟨isColimitOfReflects (forget (ModuleCat.{u + 1} R)) (h S).some⟩,
      fun h S ↦ ⟨isColimitOfPreserves (forget (ModuleCat.{u + 1} R)) (h S).some⟩⟩
  tfae_finish

/-- Remark 7.3 (light condensed sets): five-condition characterization of discrete light
condensed sets. -/
theorem lightCondSet_discrete_tfae (X : LightCondSet.{u}) :
    List.TFAE
      [ X.IsDiscrete
      , LightCondSet.LocallyConstant.functor.{u}.essImage X
      , IsIso ((LightCondensed.discreteUnderlyingAdj (Type u)).counit.app X)
      , IsIso (LightCondSet.LocallyConstant.adjunction.{u}.counit.app X)
      , SatisfiesLightColimitCondition X.obj
      ] := by
  tfae_have 1 ↔ 2 := isDiscrete_lightCondSet_iff_essImage_locallyConstant X
  tfae_have 1 ↔ 3 := isConstant_iff_isIso_adj_counit_aux (coherentTopology LightProfinite.{u})
    lightCondSetDiscrete_full lightCondSetDiscrete_faithful LightProfinite.isTerminalPUnit X
  tfae_have 2 ↔ 4 := by
    rw [← lightCondSetLocallyConstantAdj_counit_eq]
    exact mem_essImage_iff_isIso_counit_app_of_fullyFaithful
      lightCondSetLocallyConstantAdj lightCondSetLocallyConstant_fullyFaithful X
  tfae_have 1 ↔ 5 := isDiscrete_lightCondSet_iff_colimitCondition X
  tfae_finish

/-- Remark 7.3 (light condensed `R`-modules): five-condition characterization of discrete light
condensed `R`-modules. -/
theorem lightCondMod_discrete_tfae (R : Type u) [Ring R] (M : LightCondMod.{u} R) :
    List.TFAE
      [ M.IsDiscrete
      , (LightCondMod.LocallyConstant.functor R).essImage M
      , IsIso ((LightCondensed.discreteUnderlyingAdj (ModuleCat.{u} R)).counit.app M)
      , IsIso ((LightCondMod.LocallyConstant.adjunction R).counit.app M)
      , ∀ S : LightProfinite.{u}, Nonempty
          (IsColimit (M.obj.mapCocone (coconeRightOpOfCone S.asLimitCone)))
      ] := by
  tfae_have 1 ↔ 2 := isDiscrete_lightCondMod_iff_essImage_locallyConstant R M
  tfae_have 1 ↔ 3 := isConstant_iff_isIso_adj_counit_aux (coherentTopology LightProfinite.{u})
    (lightCondModDiscrete_fullyFaithful R).full (lightCondModDiscrete_fullyFaithful R).faithful
    LightProfinite.isTerminalPUnit M
  tfae_have 2 ↔ 4 :=
    mem_essImage_iff_isIso_counit_app_of_fullyFaithful
      (LightCondMod.LocallyConstant.adjunction R) (lightCondModLocallyConstant_fullyFaithful R) M
  tfae_have 1 ↔ 5 := by
    rw [isDiscrete_lightCondMod_iff_forget R M,
      ((lightCondSet_discrete_tfae ((LightCondensed.forget R).obj M)).out 1 5 :),
      satisfiesLightColimitCondition_iff]
    let _ : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
      preservesFilteredColimitsOfSize_shrink.{0, u, 0, u} _
    let _ : ReflectsFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{u} R)) :=
      reflectsFilteredColimitsOfSize_shrink.{0, u, 0, u} _
    exact ⟨fun h S ↦ ⟨isColimitOfReflects (forget (ModuleCat.{u} R)) (h S).some⟩,
      fun h S ↦ ⟨isColimitOfPreserves (forget (ModuleCat.{u} R)) (h S).some⟩⟩
  tfae_finish

/-! ### Non-vacuity sanity checks -/

/-- Non-vacuity check: `(Condensed.discrete (Type 1)).obj (ULift.{1} Bool)` has nontrivial global
sections and satisfies all five equivalent conditions of `condensedSet_discrete_tfae`. -/
theorem nonvacuity_discrete_ulift_bool :
    let X : CondensedSet.{0} := (Condensed.discrete (Type 1)).obj (ULift.{1} Bool)
    Nontrivial (X.obj.obj (op (CompHaus.of PUnit.{1}))) ∧
      X.IsDiscrete ∧
      CondensedSet.LocallyConstant.functor.{0}.essImage X ∧
      IsIso ((Condensed.discreteUnderlyingAdj (Type 1)).counit.app X) ∧
      IsIso (CondensedSet.LocallyConstant.adjunction.{0}.counit.app X) ∧
      SatisfiesColimitCondition (profiniteToCompHaus.op ⋙ X.obj) := by
  let X : CondensedSet.{0} := (Condensed.discrete (Type 1)).obj (ULift.{1} Bool)
  have hDisc : X.IsDiscrete := ⟨⟨ULift.{1} Bool, ⟨Iso.refl _⟩⟩⟩
  have htfae := condensedSet_discrete_tfae X
  let ePts :
      X.obj.obj (op (CompHaus.of PUnit.{1})) ≃
        LocallyConstant (CompHaus.of PUnit.{1}) (ULift.{1} Bool) :=
    (((sheafToPresheaf (coherentTopology CompHaus.{0}) (Type 1)).mapIso
      (condensedSetLocallyConstantIsoDiscrete.{0}.app (ULift.{1} Bool)).symm).app
        (op (CompHaus.of PUnit.{1}))).toEquiv
  have hNontriv : Nontrivial (X.obj.obj (op (CompHaus.of PUnit.{1}))) := by
    refine ⟨⟨ePts.symm (LocallyConstant.const _ (ULift.up true)),
      ePts.symm (LocallyConstant.const _ (ULift.up false)), fun h ↦ ?_⟩⟩
    have hval := congrArg (fun f ↦ (ePts f) PUnit.unit) h
    simp only [Equiv.apply_symm_apply] at hval
    exact Bool.noConfusion (congrArg ULift.down hval)
  exact ⟨hNontriv, hDisc, (htfae.out 1 2).mp hDisc, (htfae.out 1 3).mp hDisc,
    (htfae.out 1 4).mp hDisc, (htfae.out 1 5).mp hDisc⟩

/-- Non-vacuity check: `(Condensed.discrete (ModuleCat.{1} (ULift.{1} ℤ))).obj _` has nontrivial
global sections and satisfies all five conditions of `condensedMod_discrete_tfae`. -/
theorem nonvacuity_discrete_ulift_int :
    let R := ULift.{1} ℤ
    let M₀ : ModuleCat.{1} R := ModuleCat.of R R
    let M : CondensedMod.{0} R := (Condensed.discrete (ModuleCat.{1} R)).obj M₀
    Nontrivial (M.obj.obj (op (CompHaus.of PUnit.{1}))) ∧
      M.IsDiscrete ∧
      (CondensedMod.LocallyConstant.functor R).essImage M ∧
      IsIso ((Condensed.discreteUnderlyingAdj (ModuleCat.{1} R)).counit.app M) ∧
      IsIso ((CondensedMod.LocallyConstant.adjunction R).counit.app M) ∧
      ∀ S : Profinite.{0}, Nonempty
        (IsColimit ((profiniteToCompHaus.op ⋙ M.obj).mapCocone S.asLimitCone.op)) := by
  let R := ULift.{1} ℤ
  let M₀ : ModuleCat.{1} R := ModuleCat.of R R
  let M : CondensedMod.{0} R := (Condensed.discrete (ModuleCat.{1} R)).obj M₀
  have hDisc : M.IsDiscrete := ⟨⟨M₀, ⟨Iso.refl _⟩⟩⟩
  have htfae := condensedMod_discrete_tfae R M
  let e := constantSheafModuleIsoComponents R M₀
  let pt := op (CompHaus.of PUnit.{1})
  let fPt : M.obj.obj pt ⟶ ModuleCat.of R (LocallyConstant (CompHaus.of PUnit.{1}) M₀) :=
    e.hom.hom.app pt
  let gPt : ModuleCat.of R (LocallyConstant (CompHaus.of PUnit.{1}) M₀) ⟶ M.obj.obj pt :=
    e.inv.hom.app pt
  have hfg : gPt (LocallyConstant.const _ (ULift.up (1 : ℤ))) ≠
      gPt (LocallyConstant.const _ (ULift.up (0 : ℤ))) := by
    intro h
    have h1 := congrArg (fun x ↦ (fPt x) PUnit.unit) h
    have hid (z : R) :
        fPt (gPt (LocallyConstant.const _ z)) = LocallyConstant.const _ z :=
      congrArg (fun α : (CondensedMod.LocallyConstant.functor R).obj M₀ ⟶ _ ↦
        α.hom.app pt (LocallyConstant.const _ z)) e.inv_hom_id
    rw [hid, hid] at h1
    exact one_ne_zero (congrArg ULift.down h1)
  exact ⟨⟨⟨_, _, hfg⟩⟩, hDisc, (htfae.out 1 2).mp hDisc, (htfae.out 1 3).mp hDisc,
    (htfae.out 1 4).mp hDisc, (htfae.out 1 5).mp hDisc⟩

end Papers.arxiv_2410_17847
