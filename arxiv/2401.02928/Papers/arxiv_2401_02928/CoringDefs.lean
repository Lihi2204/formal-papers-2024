module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Positselski, "The categories of
   corings and coalgebras over a ring are locally countably presentable", arXiv:2401.02928,
   https://arxiv.org/abs/2401.02928, DOI: https://doi.org/10.1007/s10474-025-01538-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Presentable.ModuleCat
public import PaperLib.RingTheory.Coherent.CardinalPresentability
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.RingTheory.Flat.Basic
public import Papers.arxiv_2401_02928.CoalgebraDefs

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Creates
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Bimodules, Corings, and Cocompleteness

Foundational bimodule and coring categories and cocompleteness results from Section 5 of Leonid
Positselski's *The categories of corings and coalgebras over a ring are locally countably
presentable* (`arXiv:2401.02928`):
- Colimit creation by `Bimod.forget` and preservation by `bimodTensorLeftFunctor` /
  `bimodTensorRightFunctor` (`GeneralBimodColimits`).
- Algebra monoids `algAsMon k R`, bimodule category `BimodCat k R`, equivalence
  `bimodEquivEnvelopingMod : BimodCat k R ≌ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`, forgetful functors
  to enveloping, base, left, and right modules, and colimit preservation (`BimodCat`).
- Coring category `CoringCat k R := Comon (BimodCat k R)`, regular coring `CoringCat.reg k R`,
  counit `CoringCat.counitEnvHom`, regular isomorphism `regEnvIso k R`, and Lemma 5.1
  (`corings_cocomplete`).
- Generic pseudopullback equivalence `categoricalPullbackFullSubcategoryEquiv` (and `OfIff`).
- Non-degenerate `[Nontrivial]` witness `coringDefs_nontrivial_witness` on
  `R = Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

- `Papers.«arxiv-2401.02928».bimodForgetCreatesColimitsOfShape`,
  `Papers.«arxiv-2401.02928».bimodTensorLeftFunctor_preservesColimitsOfShape`,
  `Papers.«arxiv-2401.02928».bimodTensorRightFunctor_preservesColimitsOfShape`.
- `Papers.«arxiv-2401.02928».algAsMon`, `Papers.«arxiv-2401.02928».BimodCat`,
  `Papers.«arxiv-2401.02928».BimodCat.equivBimod`,
  `Papers.«arxiv-2401.02928».bimodEquivEnvelopingMod`,
  `Papers.«arxiv-2401.02928».BimodCat.forgetToEnvelopingMod`,
  `Papers.«arxiv-2401.02928».BimodCat.forgetToBaseMod`,
  `Papers.«arxiv-2401.02928».BimodCat.forgetToLeftMod`,
  `Papers.«arxiv-2401.02928».BimodCat.forgetToRightMod`,
  `Papers.«arxiv-2401.02928».BimodCat.forgetToBaseModIso`.
- `Papers.«arxiv-2401.02928».CoringCat`,
  `Papers.«arxiv-2401.02928».CoringCat.forgetToBimod`,
  `Papers.«arxiv-2401.02928».CoringCat.forgetToEnvelopingMod`,
  `Papers.«arxiv-2401.02928».CoringCat.reg`,
  `Papers.«arxiv-2401.02928».CoringCat.counitEnvHom`,
  `Papers.«arxiv-2401.02928».CoringCat.counitEnvHom_naturality`,
  `Papers.«arxiv-2401.02928».regEnvelopingMod`,
  `Papers.«arxiv-2401.02928».regEnvIso`,
  `Papers.«arxiv-2401.02928».corings_cocomplete`.
- `Papers.«arxiv-2401.02928».categoricalPullbackFullSubcategoryEquiv`,
  `Papers.«arxiv-2401.02928».categoricalPullbackFullSubcategoryEquivOfIff`,
  `Papers.«arxiv-2401.02928».coringDefs_nontrivial_witness`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Section 5
(`arXiv:2401.02928`):
- $R_k\mathsf{-Bimod-}_kR \simeq (R \otimes_k R^{\mathrm{op}})\mathsf{-Mod}$ and
  $R_k\mathsf{-Corings}$: `algAsMon`, `BimodCat`, `bimodEquivEnvelopingMod`, `CoringCat`,
  `regEnvelopingMod`, `regEnvIso`.
- `\label{corings-cocomplete}` (Lemma 5.1): `corings_cocomplete`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped Cardinal ComonObj MonObj TensorProduct

universe w' w v₁ v₂ u₁ u₂ u

/-! ### 1. Colimits and Tensor Preservation in `Bimod` -/

section GeneralBimodColimits

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
variable {J : Type w} [Category.{w'} J]

/-- `Bimod.forget` is faithful. -/
scoped instance bimodForgetFaithful {A B : Mon C} :
    (Bimod.forget A (B := B)).Faithful where
  map_injective h := Bimod.hom_ext _ _ h

/-- `Bimod.forget` reflects isomorphisms. -/
scoped instance bimodForgetReflectsIsomorphisms {A B : Mon C} :
    (Bimod.forget A (B := B)).ReflectsIsomorphisms where
  reflects {P Q} f hf := by
    have : IsIso f.hom := hf
    refine ⟨⟨Bimod.Hom.mk (inv f.hom) ?_ ?_, ?_, ?_⟩⟩
    · rw [← cancel_mono f.hom, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        f.left_act_hom, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · rw [← cancel_mono f.hom, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
        f.right_act_hom, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, IsIso.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    · ext; dsimp; exact IsIso.hom_inv_id f.hom
    · ext; dsimp; exact IsIso.inv_hom_id f.hom

/-- Left action on the colimit point `c.pt` of `D ⋙ Bimod.forget A` when `tensorLeft A.X`
preserves the colimit. -/
noncomputable def bimodColimitActLeft {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [PreservesColimit (D ⋙ Bimod.forget A) (tensorLeft A.X)] : A.X ⊗ c.pt ⟶ c.pt :=
  (isColimitOfPreserves (tensorLeft A.X) hc).desc
    { pt := c.pt
      ι :=
        { app := fun j ↦ (D.obj j).actLeft ≫ (c.ι.app j : (D.obj j).X ⟶ c.pt)
          naturality := fun j₁ j₂ φ ↦ by
            let ι₁ : (D.obj j₁).X ⟶ c.pt := c.ι.app j₁
            let ι₂ : (D.obj j₂).X ⟶ c.pt := c.ι.app j₂
            have hφ : (D.map φ).hom ≫ ι₂ = ι₁ := c.w φ
            change (A.X ◁ (D.map φ).hom) ≫ ((D.obj j₂).actLeft ≫ ι₂) =
              ((D.obj j₁).actLeft ≫ ι₁) ≫ 𝟙 c.pt
            rw [Category.comp_id, ← Bimod.Hom.left_act_hom_assoc, hφ] } }

@[reassoc (attr := simp)]
theorem whiskerLeft_ι_bimodColimitActLeft {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [PreservesColimit (D ⋙ Bimod.forget A) (tensorLeft A.X)] (j : J) :
    (A.X ◁ (c.ι.app j : (D.obj j).X ⟶ c.pt)) ≫ bimodColimitActLeft hc =
      (D.obj j).actLeft ≫ (c.ι.app j : (D.obj j).X ⟶ c.pt) :=
  (isColimitOfPreserves (tensorLeft A.X) hc).fac _ j

/-- Right action on the colimit point `c.pt` of `D ⋙ Bimod.forget A` when `tensorRight B.X`
preserves the colimit. -/
noncomputable def bimodColimitActRight {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [PreservesColimit (D ⋙ Bimod.forget A) (tensorRight B.X)] : c.pt ⊗ B.X ⟶ c.pt :=
  (isColimitOfPreserves (tensorRight B.X) hc).desc
    { pt := c.pt
      ι :=
        { app := fun j ↦ (D.obj j).actRight ≫ (c.ι.app j : (D.obj j).X ⟶ c.pt)
          naturality := fun j₁ j₂ φ ↦ by
            let ι₁ : (D.obj j₁).X ⟶ c.pt := c.ι.app j₁
            let ι₂ : (D.obj j₂).X ⟶ c.pt := c.ι.app j₂
            have hφ : (D.map φ).hom ≫ ι₂ = ι₁ := c.w φ
            change ((D.map φ).hom ▷ B.X) ≫ ((D.obj j₂).actRight ≫ ι₂) =
              ((D.obj j₁).actRight ≫ ι₁) ≫ 𝟙 c.pt
            rw [Category.comp_id, ← Bimod.Hom.right_act_hom_assoc, hφ] } }

@[reassoc (attr := simp)]
theorem whiskerRight_ι_bimodColimitActRight {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [PreservesColimit (D ⋙ Bimod.forget A) (tensorRight B.X)] (j : J) :
    ((c.ι.app j : (D.obj j).X ⟶ c.pt) ▷ B.X) ≫ bimodColimitActRight hc =
      (D.obj j).actRight ≫ (c.ι.app j : (D.obj j).X ⟶ c.pt) :=
  (isColimitOfPreserves (tensorRight B.X) hc).fac _ j

/-- Bimodule object lifted to the colimit point `c.pt` of `D ⋙ Bimod.forget A`. -/
@[expose]
noncomputable def bimodPtOfColimit {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorLeft X)]
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorRight X)]
    [∀ X Y : C, PreservesColimit ((D ⋙ Bimod.forget A) ⋙ tensorLeft X) (tensorRight Y)] :
    Bimod A B where
  X := c.pt
  actLeft := bimodColimitActLeft hc
  one_actLeft := by
    refine (isColimitOfPreserves (tensorLeft (𝟙_ C)) hc).hom_ext fun j ↦ ?_
    let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
    have hL : (A.X ◁ ιj) ≫ bimodColimitActLeft hc = (D.obj j).actLeft ≫ ιj :=
      whiskerLeft_ι_bimodColimitActLeft hc j
    change (𝟙_ C ◁ ιj) ≫ η[A.X] ▷ c.pt ≫ bimodColimitActLeft hc = (𝟙_ C ◁ ιj) ≫ (λ_ c.pt).hom
    rw [MonoidalCategory.whisker_exchange_assoc, hL, Bimod.one_actLeft_assoc,
      leftUnitor_naturality]
  left_assoc := by
    refine (isColimitOfPreserves (tensorLeft (A.X ⊗ A.X)) hc).hom_ext fun j ↦ ?_
    let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
    have hL : (A.X ◁ ιj) ≫ bimodColimitActLeft hc = (D.obj j).actLeft ≫ ιj :=
      whiskerLeft_ι_bimodColimitActLeft hc j
    change ((A.X ⊗ A.X) ◁ ιj) ≫ μ[A.X] ▷ c.pt ≫ bimodColimitActLeft hc =
      ((A.X ⊗ A.X) ◁ ιj) ≫ (α_ A.X A.X c.pt).hom ≫ A.X ◁ bimodColimitActLeft hc ≫
        bimodColimitActLeft hc
    rw [MonoidalCategory.whisker_exchange_assoc, hL, Bimod.left_assoc_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hL,
      MonoidalCategory.whiskerLeft_comp_assoc, hL]
  actRight := bimodColimitActRight hc
  actRight_one := by
    refine (isColimitOfPreserves (tensorRight (𝟙_ C)) hc).hom_ext fun j ↦ ?_
    let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
    have hR : (ιj ▷ B.X) ≫ bimodColimitActRight hc = (D.obj j).actRight ≫ ιj :=
      whiskerRight_ι_bimodColimitActRight hc j
    change (ιj ▷ 𝟙_ C) ≫ c.pt ◁ η[B.X] ≫ bimodColimitActRight hc = (ιj ▷ 𝟙_ C) ≫ (ρ_ c.pt).hom
    rw [← MonoidalCategory.whisker_exchange_assoc, hR, Bimod.actRight_one_assoc,
      rightUnitor_naturality]
  right_assoc := by
    refine (isColimitOfPreserves (tensorRight (B.X ⊗ B.X)) hc).hom_ext fun j ↦ ?_
    let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
    have hR : (ιj ▷ B.X) ≫ bimodColimitActRight hc = (D.obj j).actRight ≫ ιj :=
      whiskerRight_ι_bimodColimitActRight hc j
    change (ιj ▷ (B.X ⊗ B.X)) ≫ c.pt ◁ μ[B.X] ≫ bimodColimitActRight hc =
      (ιj ▷ (B.X ⊗ B.X)) ≫ (α_ c.pt B.X B.X).inv ≫ bimodColimitActRight hc ▷ B.X ≫
        bimodColimitActRight hc
    rw [← MonoidalCategory.whisker_exchange_assoc, hR, Bimod.right_assoc_assoc,
      associator_inv_naturality_left_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hR,
      MonoidalCategory.comp_whiskerRight_assoc, hR]
  middle_assoc := by
    refine (isColimitOfPreserves (tensorLeft A.X ⋙ tensorRight B.X) hc).hom_ext fun j ↦ ?_
    let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
    have hL : (A.X ◁ ιj) ≫ bimodColimitActLeft hc = (D.obj j).actLeft ≫ ιj :=
      whiskerLeft_ι_bimodColimitActLeft hc j
    have hR : (ιj ▷ B.X) ≫ bimodColimitActRight hc = (D.obj j).actRight ≫ ιj :=
      whiskerRight_ι_bimodColimitActRight hc j
    change ((A.X ◁ ιj) ▷ B.X) ≫ bimodColimitActLeft hc ▷ B.X ≫ bimodColimitActRight hc =
      ((A.X ◁ ιj) ▷ B.X) ≫ (α_ A.X c.pt B.X).hom ≫ A.X ◁ bimodColimitActRight hc ≫
        bimodColimitActLeft hc
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hL,
      MonoidalCategory.comp_whiskerRight_assoc, hR, Bimod.middle_assoc_assoc,
      associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hR,
      MonoidalCategory.whiskerLeft_comp_assoc, hL]

/-- Lifted cocone in `Bimod A B` from a colimit cocone `c` for `D ⋙ Bimod.forget A`. -/
@[expose]
noncomputable def bimodCoconeOfColimit {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorLeft X)]
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorRight X)]
    [∀ X Y : C, PreservesColimit ((D ⋙ Bimod.forget A) ⋙ tensorLeft X) (tensorRight Y)] :
    Cocone D where
  pt := bimodPtOfColimit hc
  ι :=
    { app := fun j ↦
        @Bimod.Hom.mk C _ _ A B (D.obj j) (bimodPtOfColimit hc) (c.ι.app j)
          (whiskerLeft_ι_bimodColimitActLeft hc j).symm
          (whiskerRight_ι_bimodColimitActRight hc j).symm
      naturality := fun j₁ j₂ φ ↦ by
        apply Bimod.hom_ext
        let ι₁ : (D.obj j₁).X ⟶ c.pt := c.ι.app j₁
        let ι₂ : (D.obj j₂).X ⟶ c.pt := c.ι.app j₂
        change (D.map φ).hom ≫ ι₂ = ι₁ ≫ 𝟙 c.pt
        rw [Category.comp_id]
        exact c.w φ }

/-- The image of `bimodCoconeOfColimit hc` under `Bimod.forget A` is isomorphic to `c`. -/
noncomputable def mapBimodCoconeOfColimitIso {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorLeft X)]
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorRight X)]
    [∀ X Y : C, PreservesColimit ((D ⋙ Bimod.forget A) ⋙ tensorLeft X) (tensorRight Y)] :
    (Bimod.forget A).mapCocone (bimodCoconeOfColimit hc) ≅ c :=
  Cocone.ext (Iso.refl c.pt) fun j ↦ Category.comp_id (c.ι.app j)

/-- The lifted cocone `bimodCoconeOfColimit hc` is a colimit cocone in `Bimod A B`. -/
noncomputable def isColimitBimodCoconeOfColimit {A B : Mon C} {D : J ⥤ Bimod A B}
    {c : Cocone (D ⋙ Bimod.forget A)} (hc : IsColimit c)
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorLeft X)]
    [∀ X : C, PreservesColimit (D ⋙ Bimod.forget A) (tensorRight X)]
    [∀ X Y : C, PreservesColimit ((D ⋙ Bimod.forget A) ⋙ tensorLeft X) (tensorRight Y)] :
    IsColimit (bimodCoconeOfColimit hc) where
  desc s :=
    @Bimod.Hom.mk C _ _ A B (bimodPtOfColimit hc) s.pt
      (hc.desc ((Bimod.forget A).mapCocone s))
      (by
        refine (isColimitOfPreserves (tensorLeft A.X) hc).hom_ext fun j ↦ ?_
        let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
        let u : c.pt ⟶ s.pt.X := hc.desc ((Bimod.forget A).mapCocone s)
        have hfac : ιj ≫ u = (s.ι.app j).hom := hc.fac ((Bimod.forget A).mapCocone s) j
        have hL : (A.X ◁ ιj) ≫ bimodColimitActLeft hc = (D.obj j).actLeft ≫ ιj :=
          whiskerLeft_ι_bimodColimitActLeft hc j
        change (A.X ◁ ιj) ≫ bimodColimitActLeft hc ≫ u = (A.X ◁ ιj) ≫ (A.X ◁ u) ≫ s.pt.actLeft
        rw [← Category.assoc, hL, Category.assoc, hfac, ← MonoidalCategory.whiskerLeft_comp_assoc,
          hfac]
        exact (s.ι.app j).left_act_hom)
      (by
        refine (isColimitOfPreserves (tensorRight B.X) hc).hom_ext fun j ↦ ?_
        let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
        let u : c.pt ⟶ s.pt.X := hc.desc ((Bimod.forget A).mapCocone s)
        have hfac : ιj ≫ u = (s.ι.app j).hom := hc.fac ((Bimod.forget A).mapCocone s) j
        have hR : (ιj ▷ B.X) ≫ bimodColimitActRight hc = (D.obj j).actRight ≫ ιj :=
          whiskerRight_ι_bimodColimitActRight hc j
        change (ιj ▷ B.X) ≫ bimodColimitActRight hc ≫ u = (ιj ▷ B.X) ≫ (u ▷ B.X) ≫ s.pt.actRight
        rw [← Category.assoc, hR, Category.assoc, hfac, ← MonoidalCategory.comp_whiskerRight_assoc,
          hfac]
        exact (s.ι.app j).right_act_hom)
  fac s j := Bimod.hom_ext _ _ (hc.fac ((Bimod.forget A).mapCocone s) j)
  uniq s m hm := Bimod.hom_ext _ _ <|
    hc.uniq ((Bimod.forget A).mapCocone s) m.hom fun j ↦ congrArg Bimod.Hom.hom (hm j)

/-- `Bimod.forget A` creates colimits of shape `J` whenever `tensorLeft X` and `tensorRight X`
preserve colimits of shape `J`. -/
@[instance_reducible]
noncomputable def bimodForgetCreatesColimitsOfShape {A B : Mon C}
    [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfShape J (tensorRight X)] :
    CreatesColimitsOfShape J (Bimod.forget A (B := B)) where
  CreatesColimit :=
    createsColimitOfReflectsIso fun _ hc ↦
      { liftedCocone := bimodCoconeOfColimit hc
        validLift := mapBimodCoconeOfColimitIso hc
        makesColimit := isColimitBimodCoconeOfColimit hc }

section BimodTensorColimits

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Left bimodule tensoring `P.tensorBimod -` as a functor `Bimod S T ⥤ Bimod R T`. -/
noncomputable def bimodTensorLeftFunctor {R S T : Mon C} (P : Bimod R S) :
    Bimod S T ⥤ Bimod R T where
  obj Q := P.tensorBimod Q
  map f := Bimod.whiskerLeft P f
  map_id _ := Bimod.whiskerLeft_id_bimod
  map_comp f g := Bimod.whiskerLeft_comp_bimod P f g

/-- Right bimodule tensoring `- .tensorBimod Q` as a functor `Bimod R S ⥤ Bimod R T`. -/
noncomputable def bimodTensorRightFunctor {R S T : Mon C} (Q : Bimod S T) :
    Bimod R S ⥤ Bimod R T where
  obj P := P.tensorBimod Q
  map f := Bimod.whiskerRight f Q
  map_id _ := Bimod.id_whiskerRight_bimod
  map_comp f g := Bimod.comp_whiskerRight_bimod f g Q

/-- Parallel-pair diagram functor `Bimod S T ⥤ WalkingParallelPair ⥤ C` whose colimit is
`(P.tensorBimod Q).X`. -/
noncomputable def bimodTensorLeftPairFunctor {R S T : Mon C} (P : Bimod R S) :
    Bimod S T ⥤ WalkingParallelPair ⥤ C where
  obj Q := parallelPair (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ (P.X ◁ Q.actLeft))
  map {Q₁ Q₂} f :=
    parallelPairHom _ _ _ _ ((P.X ⊗ S.X) ◁ f.hom) (P.X ◁ f.hom)
      (by rw [MonoidalCategory.whisker_exchange])
      (by
        simp only [Category.assoc, MonoidalCategory.tensor_whiskerLeft, Iso.inv_hom_id_assoc,
          Iso.cancel_iso_hom_left]
        rw [← MonoidalCategory.whiskerLeft_comp, Bimod.Hom.left_act_hom,
          MonoidalCategory.whiskerLeft_comp])
  map_id Q := by
    ext (_ | _) <;> simp
  map_comp f g := by
    ext (_ | _) <;> simp [MonoidalCategory.whiskerLeft_comp]

/-- Natural isomorphism `bimodTensorLeftPairFunctor P ⋙ colim ≅ bimodTensorLeftFunctor P ⋙ forget`.
-/
noncomputable def bimodTensorLeftPairColimIso {R S T : Mon C} (P : Bimod R S) :
    bimodTensorLeftPairFunctor (T := T) P ⋙ colim ≅
      bimodTensorLeftFunctor (T := T) P ⋙ Bimod.forget R :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    dsimp [bimodTensorLeftPairFunctor, bimodTensorLeftFunctor, Bimod.forget]
    rw [Category.comp_id, Category.id_comp]
    rfl

/-- Parallel-pair diagram functor `Bimod R S ⥤ WalkingParallelPair ⥤ C` whose colimit is
`(P.tensorBimod Q).X`. -/
noncomputable def bimodTensorRightPairFunctor {R S T : Mon C} (Q : Bimod S T) :
    Bimod R S ⥤ WalkingParallelPair ⥤ C where
  obj P := parallelPair (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ (P.X ◁ Q.actLeft))
  map {P₁ P₂} f :=
    parallelPairHom _ _ _ _ (f.hom ▷ S.X ▷ Q.X) (f.hom ▷ Q.X)
      (by rw [← MonoidalCategory.comp_whiskerRight, Bimod.Hom.right_act_hom,
        MonoidalCategory.comp_whiskerRight])
      (by
        slice_lhs 2 3 => rw [MonoidalCategory.whisker_exchange]
        simp)
  map_id P := by
    ext (_ | _) <;> simp
  map_comp f g := by
    ext (_ | _) <;> simp [MonoidalCategory.comp_whiskerRight]

/-- Natural isomorphism
`bimodTensorRightPairFunctor Q ⋙ colim ≅ bimodTensorRightFunctor Q ⋙ forget`. -/
noncomputable def bimodTensorRightPairColimIso {R S T : Mon C} (Q : Bimod S T) :
    bimodTensorRightPairFunctor (R := R) Q ⋙ colim ≅
      bimodTensorRightFunctor (R := R) Q ⋙ Bimod.forget R :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    dsimp [bimodTensorRightPairFunctor, bimodTensorRightFunctor, Bimod.forget]
    rw [Category.comp_id, Category.id_comp]
    rfl

/-- `bimodTensorLeftFunctor P` preserves colimits of shape `J` whenever `C` has colimits of shape
`J` and `tensorLeft X` and `tensorRight X` preserve colimits of shape `J`. -/
theorem bimodTensorLeftFunctor_preservesColimitsOfShape {R S T : Mon C} (P : Bimod R S)
    [HasColimitsOfShape J C]
    [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfShape J (tensorRight X)] :
    PreservesColimitsOfShape J (bimodTensorLeftFunctor (T := T) P) := by
  let _ : CreatesColimitsOfShape J (Bimod.forget S (B := T)) := bimodForgetCreatesColimitsOfShape
  let _ : CreatesColimitsOfShape J (Bimod.forget R (B := T)) := bimodForgetCreatesColimitsOfShape
  have _ : HasColimitsOfShape J (Bimod S T) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Bimod.forget S)
  have _ : HasColimitsOfShape J (Bimod R T) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Bimod.forget R)
  have _ : PreservesColimitsOfShape J (Bimod.forget S (B := T)) :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (Bimod.forget S)
  have _ : PreservesColimitsOfShape J (Bimod.forget R (B := T)) :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (Bimod.forget R)
  have _ : ReflectsColimitsOfShape J (Bimod.forget R (B := T)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have hPair : PreservesColimitsOfShape J (bimodTensorLeftPairFunctor (T := T) P) := by
    refine preservesColimitsOfShape_of_evaluation _ J fun k ↦ ?_
    cases k with
    | zero =>
      exact preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun Q ↦ Iso.refl ((P.X ⊗ S.X) ⊗ Q.X)) fun f ↦ by
          dsimp [bimodTensorLeftPairFunctor, Bimod.forget]
          rw [Category.comp_id, Category.id_comp] :
          Bimod.forget S ⋙ tensorLeft (P.X ⊗ S.X) ≅
            bimodTensorLeftPairFunctor (T := T) P ⋙ (evaluation _ C).obj .zero)
    | one =>
      exact preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun Q ↦ Iso.refl (P.X ⊗ Q.X)) fun f ↦ by
          dsimp [bimodTensorLeftPairFunctor, Bimod.forget]
          rw [Category.comp_id, Category.id_comp] :
          Bimod.forget S ⋙ tensorLeft P.X ≅
            bimodTensorLeftPairFunctor (T := T) P ⋙ (evaluation _ C).obj .one)
  have _ : PreservesColimitsOfShape J (bimodTensorLeftPairFunctor (T := T) P ⋙ colim) :=
    comp_preservesColimitsOfShape _ _
  have _ : PreservesColimitsOfShape J (bimodTensorLeftFunctor (T := T) P ⋙ Bimod.forget R) :=
    preservesColimitsOfShape_of_natIso (bimodTensorLeftPairColimIso P)
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (bimodTensorLeftFunctor (T := T) P) (Bimod.forget R)

/-- `bimodTensorRightFunctor Q` preserves colimits of shape `J` whenever `C` has colimits of shape
`J` and `tensorLeft X` and `tensorRight X` preserve colimits of shape `J`. -/
theorem bimodTensorRightFunctor_preservesColimitsOfShape {R S T : Mon C} (Q : Bimod S T)
    [HasColimitsOfShape J C]
    [∀ X : C, PreservesColimitsOfShape J (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfShape J (tensorRight X)] :
    PreservesColimitsOfShape J (bimodTensorRightFunctor (R := R) Q) := by
  let _ : CreatesColimitsOfShape J (Bimod.forget R (B := S)) := bimodForgetCreatesColimitsOfShape
  let _ : CreatesColimitsOfShape J (Bimod.forget R (B := T)) := bimodForgetCreatesColimitsOfShape
  have _ : HasColimitsOfShape J (Bimod R S) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Bimod.forget R)
  have _ : HasColimitsOfShape J (Bimod R T) :=
    hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Bimod.forget R)
  have _ : PreservesColimitsOfShape J (Bimod.forget R (B := S)) :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (Bimod.forget R)
  have _ : PreservesColimitsOfShape J (Bimod.forget R (B := T)) :=
    preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (Bimod.forget R)
  have _ : ReflectsColimitsOfShape J (Bimod.forget R (B := T)) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have hPair : PreservesColimitsOfShape J (bimodTensorRightPairFunctor (R := R) Q) := by
    refine preservesColimitsOfShape_of_evaluation _ J fun k ↦ ?_
    cases k with
    | zero =>
      exact preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun P ↦ Iso.refl ((P.X ⊗ S.X) ⊗ Q.X)) fun f ↦ by
          dsimp [bimodTensorRightPairFunctor, Bimod.forget]
          rw [Category.comp_id, Category.id_comp] :
          (Bimod.forget R ⋙ tensorRight S.X) ⋙ tensorRight Q.X ≅
            bimodTensorRightPairFunctor (R := R) Q ⋙ (evaluation _ C).obj .zero)
    | one =>
      exact preservesColimitsOfShape_of_natIso
        (NatIso.ofComponents (fun P ↦ Iso.refl (P.X ⊗ Q.X)) fun f ↦ by
          dsimp [bimodTensorRightPairFunctor, Bimod.forget]
          rw [Category.comp_id, Category.id_comp] :
          Bimod.forget R ⋙ tensorRight Q.X ≅
            bimodTensorRightPairFunctor (R := R) Q ⋙ (evaluation _ C).obj .one)
  have _ : PreservesColimitsOfShape J (bimodTensorRightPairFunctor (R := R) Q ⋙ colim) :=
    comp_preservesColimitsOfShape _ _
  have _ : PreservesColimitsOfShape J (bimodTensorRightFunctor (R := R) Q ⋙ Bimod.forget R) :=
    preservesColimitsOfShape_of_natIso (bimodTensorRightPairColimIso Q)
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (bimodTensorRightFunctor (R := R) Q) (Bimod.forget R)

end BimodTensorColimits

end GeneralBimodColimits

/-! ### 2. `algAsMon` and `BimodCat` -/

section BimodCatDefs

/-- An associative unital `k`-algebra `R` viewed as a monoid object in `ModuleCat.{u} k`. -/
@[expose] noncomputable def algAsMon (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Mon (ModuleCat.{u} k) :=
  (ModuleCat.MonModuleEquivalenceAlgebra.inverse).obj (AlgCat.of k R)

/-- Definitional expansion of `algAsMon`. -/
theorem algAsMon_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    algAsMon k R = (ModuleCat.MonModuleEquivalenceAlgebra.inverse).obj (AlgCat.of k R) := rfl

/-- The underlying `k`-module of `algAsMon k R` is `ModuleCat.of k R`. -/
@[simp] theorem algAsMon_X (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (algAsMon k R).X = ModuleCat.of k R := rfl

/-- The category of `R`-`R`-bimodules over a commutative ring `k`. -/
@[expose] def BimodCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] : Type (u + 1) :=
  Bimod (algAsMon k R) (algAsMon k R)

noncomputable instance instCategoryBimodCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Category.{u, u + 1} (BimodCat k R) := Bimod.instCategory

private theorem modTensorLeftPreserves {k : Type u} [CommRing k] (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{w', w} (tensorLeft X) :=
  Adjunction.leftAdjoint_preservesColimits (ihom.adjunction X)

private theorem modTensorRightPreserves {k : Type u} [CommRing k] (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{w', w} (tensorRight X) :=
  Adjunction.leftAdjoint_preservesColimits
    ((ihom.adjunction X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X))

local instance instLocalModTensorLeftPreserves {k : Type u} [CommRing k] (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) := modTensorLeftPreserves X

local instance instLocalModTensorRightPreserves {k : Type u} [CommRing k] (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) := modTensorRightPreserves X

/-- Local monoid bicategory instance on `Mon (ModuleCat.{u} k)`. -/
noncomputable local instance instLocalBimodMonBicategory {k : Type u} [CommRing k] :
    Bicategory (Mon (ModuleCat.{u} k)) := Bimod.monBicategory

noncomputable instance instMonoidalCategoryBimodCat (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] : MonoidalCategory (BimodCat k R) :=
  inferInstanceAs (MonoidalCategory (EndMonoidal (algAsMon k R)))

noncomputable instance instInhabitedBimodCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Inhabited (BimodCat k R) := ⟨𝟙_ (BimodCat k R)⟩

namespace BimodCat

section API

variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- View an object of `Bimod (algAsMon k R) (algAsMon k R)` as an object of `BimodCat k R`. -/
@[expose] def ofBimod (B : Bimod (algAsMon k R) (algAsMon k R)) : BimodCat k R := B

/-- View an object of `BimodCat k R` as an object of `Bimod (algAsMon k R) (algAsMon k R)`. -/
@[expose] def toBimod (B : BimodCat k R) : Bimod (algAsMon k R) (algAsMon k R) := B

/-- View a morphism in `Bimod (algAsMon k R) (algAsMon k R)` as a morphism in `BimodCat k R`. -/
@[expose] def homMk {B₁ B₂ : BimodCat k R} (f : B₁.toBimod ⟶ B₂.toBimod) : B₁ ⟶ B₂ := f

/-- View a morphism in `BimodCat k R` as a morphism in `Bimod (algAsMon k R) (algAsMon k R)`. -/
@[expose] def toHom {B₁ B₂ : BimodCat k R} (f : B₁ ⟶ B₂) : B₁.toBimod ⟶ B₂.toBimod := f

@[simp] theorem toBimod_ofBimod (B : Bimod (algAsMon k R) (algAsMon k R)) :
    (ofBimod B).toBimod = B := rfl
@[simp] theorem ofBimod_toBimod (B : BimodCat k R) : ofBimod B.toBimod = B := rfl
@[simp] theorem toHom_homMk {B₁ B₂ : BimodCat k R} (f : B₁.toBimod ⟶ B₂.toBimod) :
    toHom (homMk f) = f := rfl
@[simp] theorem homMk_toHom {B₁ B₂ : BimodCat k R} (f : B₁ ⟶ B₂) : homMk (toHom f) = f := rfl
@[simp] theorem toHom_id (B : BimodCat k R) : toHom (𝟙 B) = 𝟙 B.toBimod := rfl
@[simp] theorem toHom_comp {B₁ B₂ B₃ : BimodCat k R} (f : B₁ ⟶ B₂) (g : B₂ ⟶ B₃) :
    toHom (f ≫ g) = toHom f ≫ toHom g := rfl
@[simp] theorem toBimod_tensorUnit :
    (𝟙_ (BimodCat k R)).toBimod = Bimod.regular (algAsMon k R) := rfl

/-- Extensionality for morphisms in `BimodCat k R`. -/
@[ext] theorem ext {B₁ B₂ : BimodCat k R} {f g : B₁ ⟶ B₂}
    (h : (toHom f).hom = (toHom g).hom) : f = g := Bimod.hom_ext _ _ h

/-- Functor identifying `BimodCat k R` with `Bimod (algAsMon k R) (algAsMon k R)`. -/
@[expose] def toBimodFunctor : BimodCat k R ⥤ Bimod (algAsMon k R) (algAsMon k R) :=
  { obj := toBimod, map := toHom }

/-- Functor identifying `Bimod (algAsMon k R) (algAsMon k R)` with `BimodCat k R`. -/
@[expose] def ofBimodFunctor : Bimod (algAsMon k R) (algAsMon k R) ⥤ BimodCat k R :=
  { obj := ofBimod, map := homMk }

@[simp] theorem toBimodFunctor_obj (B : BimodCat k R) :
    (toBimodFunctor (k := k) (R := R)).obj B = B.toBimod := rfl
@[simp] theorem toBimodFunctor_map {B₁ B₂ : BimodCat k R} (f : B₁ ⟶ B₂) :
    (toBimodFunctor (k := k) (R := R)).map f = toHom f := rfl
@[simp] theorem ofBimodFunctor_obj (B : Bimod (algAsMon k R) (algAsMon k R)) :
    (ofBimodFunctor (k := k) (R := R)).obj B = ofBimod B := rfl
@[simp] theorem ofBimodFunctor_map {B₁ B₂ : Bimod (algAsMon k R) (algAsMon k R)} (f : B₁ ⟶ B₂) :
    (ofBimodFunctor (k := k) (R := R)).map f = homMk f := rfl

/-- Equivalence between `BimodCat k R` and `Bimod (algAsMon k R) (algAsMon k R)`. -/
@[expose] noncomputable def equivBimod : BimodCat k R ≌ Bimod (algAsMon k R) (algAsMon k R) where
  functor := toBimodFunctor
  inverse := ofBimodFunctor
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

instance : (toBimodFunctor (k := k) (R := R)).IsEquivalence :=
  (equivBimod (k := k) (R := R)).isEquivalence_functor
instance : (ofBimodFunctor (k := k) (R := R)).IsEquivalence :=
  (equivBimod (k := k) (R := R)).symm.isEquivalence_functor

end API

end BimodCat

end BimodCatDefs

/-! ### 3. Enveloping Module Equivalence, Forgetful Functors, and Colimits -/

section BimodEquivalence

private lemma bimod_one_actLeft {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) (m : B.X) :
    B.actLeft (((1 : R) : (algAsMon k R).X) ⊗ₜ[k] m) = m := by
  have h := congrArg (fun φ ↦ φ ((1 : k) ⊗ₜ[k] m)) B.one_actLeft
  change B.actLeft ((algebraMap k R (1 : k) : (algAsMon k R).X) ⊗ₜ[k] m) = (1 : k) • m at h
  rwa [map_one, one_smul] at h

private lemma bimod_mul_actLeft {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) (r₁ r₂ : R) (m : B.X) :
    B.actLeft (((r₁ * r₂ : R) : (algAsMon k R).X) ⊗ₜ[k] m) =
      B.actLeft ((r₁ : (algAsMon k R).X) ⊗ₜ[k] B.actLeft ((r₂ : (algAsMon k R).X) ⊗ₜ[k] m)) :=
  congrArg (fun φ ↦ φ (((r₁ : (algAsMon k R).X) ⊗ₜ[k] (r₂ : (algAsMon k R).X)) ⊗ₜ[k] m))
    B.left_assoc

private lemma bimod_actRight_one {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) (m : B.X) :
    B.actRight (m ⊗ₜ[k] ((1 : R) : (algAsMon k R).X)) = m := by
  have h := congrArg (fun φ ↦ φ (m ⊗ₜ[k] (1 : k))) B.actRight_one
  change B.actRight (m ⊗ₜ[k] (algebraMap k R (1 : k) : (algAsMon k R).X)) = (1 : k) • m at h
  rwa [map_one, one_smul] at h

private lemma bimod_actRight_mul {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) (m : B.X) (r₁ r₂ : R) :
    B.actRight (m ⊗ₜ[k] ((r₁ * r₂ : R) : (algAsMon k R).X)) =
      B.actRight (B.actRight (m ⊗ₜ[k] (r₁ : (algAsMon k R).X)) ⊗ₜ[k]
        (r₂ : (algAsMon k R).X)) :=
  congrArg (fun φ ↦ φ (m ⊗ₜ[k] ((r₁ : (algAsMon k R).X) ⊗ₜ[k] (r₂ : (algAsMon k R).X))))
    B.right_assoc

private lemma bimod_middle_act {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) (r : R) (m : B.X) (s : R) :
    B.actRight (B.actLeft ((r : (algAsMon k R).X) ⊗ₜ[k] m) ⊗ₜ[k] (s : (algAsMon k R).X)) =
      B.actLeft ((r : (algAsMon k R).X) ⊗ₜ[k] B.actRight (m ⊗ₜ[k] (s : (algAsMon k R).X))) :=
  congrArg (fun φ ↦ φ (((r : (algAsMon k R).X) ⊗ₜ[k] m) ⊗ₜ[k] (s : (algAsMon k R).X)))
    B.middle_assoc

@[instance_reducible]
private noncomputable def bimodLeftModule (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) : Module R B.X where
  smul r m := B.actLeft ((r : (algAsMon k R).X) ⊗ₜ[k] m)
  one_smul := bimod_one_actLeft B
  mul_smul := bimod_mul_actLeft B
  smul_zero r := by
    let r' : (algAsMon k R).X := r; change B.actLeft (r' ⊗ₜ[k] 0) = 0
    rw [TensorProduct.tmul_zero, map_zero]
  smul_add r m₁ m₂ := by
    let r' : (algAsMon k R).X := r; change B.actLeft (r' ⊗ₜ[k] (m₁ + m₂)) = _
    rw [TensorProduct.tmul_add, map_add]; rfl
  add_smul r₁ r₂ m := by
    let r₁' : (algAsMon k R).X := r₁; let r₂' : (algAsMon k R).X := r₂
    change B.actLeft ((r₁' + r₂') ⊗ₜ[k] m) = _; rw [TensorProduct.add_tmul, map_add]; rfl
  zero_smul m := by
    change B.actLeft ((0 : (algAsMon k R).X) ⊗ₜ[k] m) = 0; rw [TensorProduct.zero_tmul, map_zero]

private lemma bimodLeftIsScalarTower (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) :
    @IsScalarTower k R B.X _ (bimodLeftModule k R B).toSMul _ := by
  let _ : Module R B.X := bimodLeftModule k R B
  refine IsScalarTower.of_algebraMap_smul fun c m ↦ ?_
  let o : (algAsMon k R).X := (1 : R)
  have h : (algebraMap k R c : (algAsMon k R).X) = c • o :=
    congrArg (fun x : R ↦ (x : (algAsMon k R).X)) (Algebra.algebraMap_eq_smul_one c)
  change B.actLeft ((algebraMap k R c : (algAsMon k R).X) ⊗ₜ[k] m) = c • m
  rw [h, ← TensorProduct.smul_tmul', map_smul, bimod_one_actLeft]

@[instance_reducible]
private noncomputable def bimodRightModule (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) : Module Rᵐᵒᵖ B.X where
  smul s m := B.actRight (m ⊗ₜ[k] (s.unop : (algAsMon k R).X))
  one_smul := bimod_actRight_one B
  mul_smul s₁ s₂ m := bimod_actRight_mul B m s₂.unop s₁.unop
  smul_zero s := by
    let s' : (algAsMon k R).X := s.unop; change B.actRight (0 ⊗ₜ[k] s') = 0
    rw [TensorProduct.zero_tmul, map_zero]
  smul_add s m₁ m₂ := by
    let s' : (algAsMon k R).X := s.unop; change B.actRight ((m₁ + m₂) ⊗ₜ[k] s') = _
    rw [TensorProduct.add_tmul, map_add]; rfl
  add_smul s₁ s₂ m := by
    let s₁' : (algAsMon k R).X := s₁.unop; let s₂' : (algAsMon k R).X := s₂.unop
    change B.actRight (m ⊗ₜ[k] (s₁' + s₂')) = _; rw [TensorProduct.tmul_add, map_add]; rfl
  zero_smul m := by
    change B.actRight (m ⊗ₜ[k] (0 : (algAsMon k R).X)) = 0; rw [TensorProduct.tmul_zero, map_zero]

private lemma bimodRightIsScalarTower (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) :
    @IsScalarTower k Rᵐᵒᵖ B.X _ (bimodRightModule k R B).toSMul _ := by
  let _ : Module Rᵐᵒᵖ B.X := bimodRightModule k R B
  refine IsScalarTower.of_algebraMap_smul fun c m ↦ ?_
  let o : (algAsMon k R).X := (1 : R)
  have h : ((algebraMap k Rᵐᵒᵖ c).unop : (algAsMon k R).X) = c • o :=
    congrArg (fun x : R ↦ (x : (algAsMon k R).X)) (Algebra.algebraMap_eq_smul_one c)
  change B.actRight (m ⊗ₜ[k] ((algebraMap k Rᵐᵒᵖ c).unop : (algAsMon k R).X)) = c • m
  rw [h, TensorProduct.tmul_smul, map_smul, bimod_actRight_one]

private lemma bimodSMulCommClass (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : Bimod (algAsMon k R) (algAsMon k R)) :
    @SMulCommClass R Rᵐᵒᵖ B.X
      (bimodLeftModule k R B).toSMul (bimodRightModule k R B).toSMul :=
  let _ : Module R B.X := bimodLeftModule k R B
  let _ : Module Rᵐᵒᵖ B.X := bimodRightModule k R B
  ⟨fun r s m ↦ (bimod_middle_act B r m s.unop).symm⟩

@[instance_reducible] private noncomputable def envelopingModuleOfBimod (k R : Type u)
    [CommRing k] [Ring R] [Algebra k R] (B : Bimod (algAsMon k R) (algAsMon k R)) :
    Module (R ⊗[k] Rᵐᵒᵖ) B.X :=
  @TensorProduct.Algebra.module k R Rᵐᵒᵖ B.X _ _ _ _ _ (bimodLeftModule k R B)
    (bimodRightModule k R B) _ _ (bimodLeftIsScalarTower k R B)
    (bimodRightIsScalarTower k R B) (bimodSMulCommClass k R B)

private noncomputable def bimodToEnvelopingObj (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : BimodCat k R) : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  @ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) _ B.toBimod.X _ (envelopingModuleOfBimod k R B.toBimod)

private lemma bimodToEnvelopingObj_smul {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (B : BimodCat k R) (r : R) (s : Rᵐᵒᵖ) (m : bimodToEnvelopingObj k R B) :
    ((r ⊗ₜ[k] s) • m : B.toBimod.X) = B.toBimod.actLeft ((r : (algAsMon k R).X) ⊗ₜ[k]
      B.toBimod.actRight ((m : B.toBimod.X) ⊗ₜ[k] (s.unop : (algAsMon k R).X))) := rfl

private noncomputable def bimodToEnvelopingMap (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    {B₁ B₂ : BimodCat k R} (f : B₁ ⟶ B₂) :
    bimodToEnvelopingObj k R B₁ ⟶ bimodToEnvelopingObj k R B₂ :=
  let _ : Module (R ⊗[k] Rᵐᵒᵖ) B₁.toBimod.X := envelopingModuleOfBimod k R B₁.toBimod
  let _ : Module (R ⊗[k] Rᵐᵒᵖ) B₂.toBimod.X := envelopingModuleOfBimod k R B₂.toBimod
  ModuleCat.ofHom (X := bimodToEnvelopingObj k R B₁) (Y := bimodToEnvelopingObj k R B₂)
    { toFun := (BimodCat.toHom f).hom
      map_add' := (BimodCat.toHom f).hom.hom.map_add
      map_smul' := fun t m ↦ by
        rw [RingHom.id_apply]
        induction t using TensorProduct.inductionOn with
        | tmul r s =>
          let r' : (algAsMon k R).X := r; let s' : (algAsMon k R).X := s.unop
          let m' : B₁.toBimod.X := m
          have hL := congrArg (fun φ : _ ⟶ B₂.toBimod.X ↦
            φ (r' ⊗ₜ[k] B₁.toBimod.actRight (m' ⊗ₜ[k] s'))) (BimodCat.toHom f).left_act_hom
          have hR := congrArg (fun φ : _ ⟶ B₂.toBimod.X ↦
            φ (m' ⊗ₜ[k] s')) (BimodCat.toHom f).right_act_hom
          exact hL.trans (congrArg (fun z ↦ B₂.toBimod.actLeft (r' ⊗ₜ[k] z)) hR)
        | add t₁ t₂ ht₁ ht₂ =>
          let m₁ : bimodToEnvelopingObj k R B₁ := m
          let g : bimodToEnvelopingObj k R B₁ →+ bimodToEnvelopingObj k R B₂ :=
            (BimodCat.toHom f).hom.hom.toAddMonoidHom
          change g ((t₁ + t₂) • m₁) = (t₁ + t₂) • g m₁
          rw [add_smul, add_smul, map_add]; exact congrArg₂ (· + ·) ht₁ ht₂ }

private noncomputable def bimodToEnvelopingFunctor (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] : BimodCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) where
  obj := bimodToEnvelopingObj k R
  map := bimodToEnvelopingMap k R
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def algXToR {k R : Type u} [CommRing k] [Ring R] [Algebra k R] (r : (algAsMon k R).X) :
    R := r
private def envM {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    {M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)}
    (m : (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M) : M := m
private def toEnv {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    {M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)} (m : M) :
    (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M := m

private noncomputable def envelopingToBimodActLeft (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] (M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) :
    (algAsMon k R).X ⊗ (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M ⟶
      (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M :=
  let X := (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M
  ModuleCat.MonoidalCategory.tensorLift (M₁ := (algAsMon k R).X) (M₂ := X) (M₃ := X)
    (fun r m ↦ toEnv (((algXToR r) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m))
    (fun r₁ r₂ m ↦ by
      change toEnv (((algXToR r₁ + algXToR r₂) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m) =
        toEnv ((algXToR r₁ ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m +
          (algXToR r₂ ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m)
      exact congrArg toEnv (by rw [TensorProduct.add_tmul, add_smul]))
    (fun c r m ↦ by
      change toEnv (((c • algXToR r) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m) =
        toEnv (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • ((algXToR r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m))
      exact congrArg toEnv (by rw [← TensorProduct.smul_tmul', Algebra.smul_def, mul_smul]))
    (fun r m₁ m₂ ↦ congrArg toEnv (smul_add _ (envM m₁) (envM m₂)))
    (fun c r m ↦ by
      change toEnv ((algXToR r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • envM m)) =
        toEnv (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • ((algXToR r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m))
      exact congrArg toEnv (by rw [← mul_smul, ← Algebra.commutes, mul_smul]))

private lemma envelopingToBimodActLeft_tmul {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) (r : (algAsMon k R).X)
    (m : (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M) :
    envelopingToBimodActLeft k R M (r ⊗ₜ[k] m) =
      toEnv (((algXToR r) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m) := rfl

private noncomputable def envelopingToBimodActRight (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] (M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) :
    (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M ⊗ (algAsMon k R).X ⟶
      (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M :=
  let X := (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M
  ModuleCat.MonoidalCategory.tensorLift (M₁ := X) (M₂ := (algAsMon k R).X) (M₃ := X)
    (fun m r ↦ toEnv (((1 : R) ⊗ₜ[k] op (algXToR r)) • envM m))
    (fun m₁ m₂ r ↦ congrArg toEnv (smul_add _ (envM m₁) (envM m₂)))
    (fun c m r ↦ by
      change toEnv (((1 : R) ⊗ₜ[k] op (algXToR r)) • (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • envM m)) =
        toEnv (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • (((1 : R) ⊗ₜ[k] op (algXToR r)) • envM m))
      exact congrArg toEnv (by rw [← mul_smul, ← Algebra.commutes, mul_smul]))
    (fun m r₁ r₂ ↦ by
      change toEnv (((1 : R) ⊗ₜ[k] op (algXToR r₁ + algXToR r₂)) • envM m) =
        toEnv (((1 : R) ⊗ₜ[k] op (algXToR r₁)) • envM m +
          ((1 : R) ⊗ₜ[k] op (algXToR r₂)) • envM m)
      exact congrArg toEnv (by rw [MulOpposite.op_add, TensorProduct.tmul_add, add_smul]))
    (fun c m r ↦ by
      change toEnv (((1 : R) ⊗ₜ[k] op (c • algXToR r)) • envM m) =
        toEnv (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • (((1 : R) ⊗ₜ[k] op (algXToR r)) • envM m))
      exact congrArg toEnv (by
        rw [MulOpposite.op_smul, TensorProduct.tmul_smul, Algebra.smul_def, mul_smul]))

private lemma envelopingToBimodActRight_tmul {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ))
    (m : (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M)
    (r : (algAsMon k R).X) :
    envelopingToBimodActRight k R M (m ⊗ₜ[k] r) =
      toEnv (((1 : R) ⊗ₜ[k] op (algXToR r)) • envM m) := rfl

private noncomputable def envelopingToBimodObj (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) : BimodCat k R :=
  BimodCat.ofBimod
    { X := (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M
      actLeft := envelopingToBimodActLeft k R M
      one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun c m ↦ by
        change envelopingToBimodActLeft k R M (η[(algAsMon k R).X] c ⊗ₜ[k] m) =
          toEnv ((algebraMap k (R ⊗[k] Rᵐᵒᵖ) (c : k)) • envM m)
        rw [envelopingToBimodActLeft_tmul]
        exact congrArg toEnv (by
          change (algebraMap k R (c : k) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m = _
          rw [Algebra.TensorProduct.algebraMap_apply])
      left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun r₁ r₂ m ↦ by
        change envelopingToBimodActLeft k R M (μ[(algAsMon k R).X] (r₁ ⊗ₜ[k] r₂) ⊗ₜ[k] m) =
          envelopingToBimodActLeft k R M (r₁ ⊗ₜ[k] envelopingToBimodActLeft k R M (r₂ ⊗ₜ[k] m))
        rw [envelopingToBimodActLeft_tmul, envelopingToBimodActLeft_tmul,
          envelopingToBimodActLeft_tmul]
        exact congrArg toEnv (by
          change ((algXToR r₁ * algXToR r₂) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m =
            (algXToR r₁ ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((algXToR r₂ ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m)
          rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one])
      actRight := envelopingToBimodActRight k R M
      actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun m c ↦ by
        change envelopingToBimodActRight k R M (m ⊗ₜ[k] η[(algAsMon k R).X] c) =
          toEnv ((algebraMap k (R ⊗[k] Rᵐᵒᵖ) (c : k)) • envM m)
        rw [envelopingToBimodActRight_tmul]
        exact congrArg toEnv (by
          change ((1 : R) ⊗ₜ[k] op (algebraMap k R (c : k))) • envM m = _
          rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
            MulOpposite.op_smul, MulOpposite.op_one, TensorProduct.tmul_smul,
            TensorProduct.smul_tmul'])
      right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun m r₁ r₂ ↦ by
        change envelopingToBimodActRight k R M (m ⊗ₜ[k] μ[(algAsMon k R).X] (r₁ ⊗ₜ[k] r₂)) =
          envelopingToBimodActRight k R M (envelopingToBimodActRight k R M (m ⊗ₜ[k] r₁) ⊗ₜ[k] r₂)
        rw [envelopingToBimodActRight_tmul, envelopingToBimodActRight_tmul,
          envelopingToBimodActRight_tmul]
        exact congrArg toEnv (by
          change ((1 : R) ⊗ₜ[k] op (algXToR r₁ * algXToR r₂)) • envM m =
            ((1 : R) ⊗ₜ[k] op (algXToR r₂)) • (((1 : R) ⊗ₜ[k] op (algXToR r₁)) • envM m)
          rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, op_mul])
      middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun r m s ↦ by
        change envelopingToBimodActRight k R M
            (envelopingToBimodActLeft k R M (r ⊗ₜ[k] m) ⊗ₜ[k] s) =
          envelopingToBimodActLeft k R M (r ⊗ₜ[k] envelopingToBimodActRight k R M (m ⊗ₜ[k] s))
        rw [envelopingToBimodActLeft_tmul, envelopingToBimodActRight_tmul,
          envelopingToBimodActRight_tmul, envelopingToBimodActLeft_tmul]
        exact congrArg toEnv (by
          change ((1 : R) ⊗ₜ[k] op (algXToR s)) • ((algXToR r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m) =
            (algXToR r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (((1 : R) ⊗ₜ[k] op (algXToR s)) • envM m)
          rw [← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_mul, mul_one]) }

private noncomputable def envelopingToBimodFunctor (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) ⥤ BimodCat k R where
  obj := envelopingToBimodObj k R
  map {M₁ M₂} g := BimodCat.homMk
    { hom := (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).map g
      left_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun r m ↦ by
        let X₁ := (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M₁
        let m₁ : X₁ := m
        change g.hom (envelopingToBimodActLeft k R M₁ (r ⊗ₜ[k] m₁)) =
          envelopingToBimodActLeft k R M₂
            (r ⊗ₜ[k] (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).map g m₁)
        rw [envelopingToBimodActLeft_tmul, envelopingToBimodActLeft_tmul]
        change g.hom ((algXToR r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • envM m₁) =
          (algXToR r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • g.hom (envM m₁); rw [map_smul]
      right_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun m r ↦ by
        let X₁ := (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj M₁
        let m₁ : X₁ := m
        change g.hom (envelopingToBimodActRight k R M₁ (m₁ ⊗ₜ[k] r)) =
          envelopingToBimodActRight k R M₂
            ((ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).map g m₁ ⊗ₜ[k] r)
        rw [envelopingToBimodActRight_tmul, envelopingToBimodActRight_tmul]
        change g.hom (((1 : R) ⊗ₜ[k] op (algXToR r)) • envM m₁) =
          ((1 : R) ⊗ₜ[k] op (algXToR r)) • g.hom (envM m₁); rw [map_smul] }
  map_id _ := by apply BimodCat.ext; ext; rfl
  map_comp _ _ := by apply BimodCat.ext; ext; rfl

private noncomputable def bimodUnitIsoApp (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : BimodCat k R) :
    B ≅ (bimodToEnvelopingFunctor k R ⋙ envelopingToBimodFunctor k R).obj B :=
  let Y := (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj
    (bimodToEnvelopingObj k R B)
  let e : B.toBimod.X ≃ₗ[k] Y :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c m ↦ by
        rw [RingHom.id_apply]; let m' : bimodToEnvelopingObj k R B := m
        change c • (m : B.toBimod.X) = (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c) • m'
        rw [Algebra.TensorProduct.algebraMap_apply, bimodToEnvelopingObj_smul,
          Algebra.algebraMap_eq_smul_one, MulOpposite.unop_one, bimod_actRight_one]
        let o : (algAsMon k R).X := (1 : R)
        change c • (m : B.toBimod.X) = B.toBimod.actLeft ((c • o) ⊗ₜ[k] (m : B.toBimod.X))
        rw [← TensorProduct.smul_tmul', map_smul, bimod_one_actLeft] }
  BimodCat.equivBimod.symm.functor.mapIso <| Bimod.isoOfIso e.toModuleIso
    (ModuleCat.MonoidalCategory.tensor_ext fun r m ↦ by
      let mB : B.toBimod.X := m; let m' : bimodToEnvelopingObj k R B := mB
      let r' : R := r; let rA : (algAsMon k R).X := r; let oA : (algAsMon k R).X := (1 : R)
      change e.toModuleIso.hom (B.toBimod.actLeft (r ⊗ₜ[k] mB)) =
        envelopingToBimodActLeft k R (bimodToEnvelopingObj k R B) (r ⊗ₜ[k] e.toModuleIso.hom mB)
      rw [envelopingToBimodActLeft_tmul]
      change B.toBimod.actLeft (r ⊗ₜ[k] mB) = ((r' ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • m' : _)
      rw [bimodToEnvelopingObj_smul, MulOpposite.unop_one]
      change B.toBimod.actLeft (rA ⊗ₜ[k] mB) =
        B.toBimod.actLeft (rA ⊗ₜ[k] B.toBimod.actRight (mB ⊗ₜ[k] oA))
      rw [bimod_actRight_one])
    (ModuleCat.MonoidalCategory.tensor_ext fun m r ↦ by
      let mB : B.toBimod.X := m; let m' : bimodToEnvelopingObj k R B := mB; let r' : R := r
      change e.toModuleIso.hom (B.toBimod.actRight (mB ⊗ₜ[k] r)) =
        envelopingToBimodActRight k R (bimodToEnvelopingObj k R B) (e.toModuleIso.hom mB ⊗ₜ[k] r)
      rw [envelopingToBimodActRight_tmul]
      change B.toBimod.actRight (mB ⊗ₜ[k] r) = (((1 : R) ⊗ₜ[k] op r') • m' : _)
      rw [bimodToEnvelopingObj_smul, MulOpposite.unop_op, bimod_one_actLeft])

private noncomputable def bimodCounitIsoApp (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) :
    (envelopingToBimodFunctor k R ⋙ bimodToEnvelopingFunctor k R).obj M ≅ M :=
  let B := envelopingToBimodObj k R M; let Y := bimodToEnvelopingObj k R B
  let e : Y ≃ₗ[R ⊗[k] Rᵐᵒᵖ] M :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun t m ↦ by
        rw [RingHom.id_apply]
        induction t using TensorProduct.inductionOn with
        | tmul r s =>
          let mY : Y := m; let mM : M := m
          let r' : (algAsMon k R).X := r; let s' : (algAsMon k R).X := s.unop
          change ((r ⊗ₜ[k] s) • mY : B.toBimod.X) = ((r ⊗ₜ[k] s) • mM : M)
          rw [bimodToEnvelopingObj_smul]
          change envelopingToBimodActLeft k R M
            (r' ⊗ₜ[k] envelopingToBimodActRight k R M ((toEnv mM) ⊗ₜ[k] s')) =
            ((r ⊗ₜ[k] s) • mM : M)
          rw [envelopingToBimodActRight_tmul, envelopingToBimodActLeft_tmul]
          change ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (((1 : R) ⊗ₜ[k] op s.unop) • mM)) =
            ((r ⊗ₜ[k] s) • mM : M)
          rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            MulOpposite.op_unop]
        | add t₁ t₂ ht₁ ht₂ =>
          let mY : Y := m; let mM : M := m
          change ((t₁ + t₂) • mY : Y) = ((t₁ + t₂) • mM : M)
          rw [add_smul, add_smul]; exact congrArg₂ (· + ·) ht₁ ht₂ }
  e.toModuleIso

/-- Equivalence of categories between `BimodCat k R` and `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
noncomputable def bimodEquivEnvelopingMod (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    BimodCat k R ≌ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) where
  functor := bimodToEnvelopingFunctor k R
  inverse := envelopingToBimodFunctor k R
  unitIso := NatIso.ofComponents (bimodUnitIsoApp k R) fun _ ↦ by apply BimodCat.ext; ext; rfl
  counitIso := NatIso.ofComponents (bimodCounitIsoApp k R) fun _ ↦ by ext; rfl
  functor_unitIso_comp _ := by ext; rfl

namespace BimodCat

section Forgetful

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The forgetful functor from `BimodCat k R` to `(R ⊗[k] Rᵐᵒᵖ)`-modules (an equivalence). -/
@[expose] noncomputable def forgetToEnvelopingMod : BimodCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  (bimodEquivEnvelopingMod k R).functor

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = (bimodEquivEnvelopingMod k R).functor := rfl
@[simp] theorem bimodEquivEnvelopingMod_functor :
    (bimodEquivEnvelopingMod k R).functor = forgetToEnvelopingMod k R := rfl

/-- The forgetful functor from `BimodCat k R` to `k`-modules. -/
@[expose] noncomputable def forgetToBaseMod : BimodCat k R ⥤ ModuleCat.{u} k :=
  forgetToEnvelopingMod k R ⋙ ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))

theorem forgetToBaseMod_def : forgetToBaseMod k R =
    forgetToEnvelopingMod k R ⋙ ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ)) := rfl
@[simp] theorem forgetToBaseMod_obj (B : BimodCat k R) :
    (forgetToBaseMod k R).obj B = (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).obj
      ((forgetToEnvelopingMod k R).obj B) := rfl
@[simp] theorem forgetToBaseMod_map {B₁ B₂ : BimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToBaseMod k R).map f = (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).map
      ((forgetToEnvelopingMod k R).map f) := rfl

/-- The forgetful functor from `BimodCat k R` to left `R`-modules. -/
@[expose] noncomputable def forgetToLeftMod : BimodCat k R ⥤ ModuleCat.{u} R :=
  forgetToEnvelopingMod k R ⋙
    ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] Rᵐᵒᵖ)

theorem forgetToLeftMod_def : forgetToLeftMod k R = forgetToEnvelopingMod k R ⋙
    ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] Rᵐᵒᵖ) :=
  rfl
@[simp] theorem forgetToLeftMod_obj (B : BimodCat k R) :
    (forgetToLeftMod k R).obj B = (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] Rᵐᵒᵖ)).obj
      ((forgetToEnvelopingMod k R).obj B) := rfl
@[simp] theorem forgetToLeftMod_map {B₁ B₂ : BimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToLeftMod k R).map f = (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] Rᵐᵒᵖ)).map
      ((forgetToEnvelopingMod k R).map f) := rfl

/-- The forgetful functor from `BimodCat k R` to right `R`-modules (i.e. left `Rᵐᵒᵖ`-modules). -/
@[expose] noncomputable def forgetToRightMod : BimodCat k R ⥤ ModuleCat.{u} Rᵐᵒᵖ :=
  forgetToEnvelopingMod k R ⋙ ModuleCat.restrictScalars
    (Algebra.TensorProduct.includeRight : Rᵐᵒᵖ →ₐ[k] R ⊗[k] Rᵐᵒᵖ).toRingHom

theorem forgetToRightMod_def : forgetToRightMod k R = forgetToEnvelopingMod k R ⋙
    ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Rᵐᵒᵖ →ₐ[k] R ⊗[k] Rᵐᵒᵖ).toRingHom := rfl
@[simp] theorem forgetToRightMod_obj (B : BimodCat k R) :
    (forgetToRightMod k R).obj B = (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Rᵐᵒᵖ →ₐ[k] R ⊗[k] Rᵐᵒᵖ).toRingHom).obj
      ((forgetToEnvelopingMod k R).obj B) := rfl
@[simp] theorem forgetToRightMod_map {B₁ B₂ : BimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToRightMod k R).map f = (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : Rᵐᵒᵖ →ₐ[k] R ⊗[k] Rᵐᵒᵖ).toRingHom).map
      ((forgetToEnvelopingMod k R).map f) := rfl

/-- Compatibility natural isomorphism between `BimodCat.forgetToBaseMod k R` and
`BimodCat.toBimodFunctor ⋙ Bimod.forget (algAsMon k R)`. -/
noncomputable def forgetToBaseModIso :
    forgetToBaseMod k R ≅ toBimodFunctor ⋙ Bimod.forget (algAsMon k R) :=
  NatIso.ofComponents
    (fun B ↦ (Bimod.forget (algAsMon k R)).mapIso (bimodUnitIsoApp k R B).symm)
    fun _ ↦ by ext; rfl

instance : (forgetToEnvelopingMod k R).IsEquivalence :=
  inferInstanceAs (bimodEquivEnvelopingMod k R).functor.IsEquivalence
instance : (forgetToEnvelopingMod k R).Full :=
  inferInstanceAs (bimodEquivEnvelopingMod k R).functor.Full
instance : (forgetToEnvelopingMod k R).Faithful :=
  inferInstanceAs (bimodEquivEnvelopingMod k R).functor.Faithful
instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms :=
  inferInstanceAs (bimodEquivEnvelopingMod k R).functor.ReflectsIsomorphisms
instance : (forgetToBaseMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToBaseMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _
instance : (forgetToLeftMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToLeftMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _
instance : (forgetToRightMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToRightMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

end Forgetful

section Colimits

variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

noncomputable instance instCreatesColimitsOfShapeForgetToEnvelopingMod
    (J : Type w) [Category.{w'} J] : CreatesColimitsOfShape J (forgetToEnvelopingMod k R) :=
  (Functor.createsColimitsOfIsEquivalence (forgetToEnvelopingMod k R)).CreatesColimitsOfShape
noncomputable instance instCreatesColimitsOfSizeForgetToEnvelopingMod :
    CreatesColimitsOfSize.{w, w'} (forgetToEnvelopingMod k R) :=
  Functor.createsColimitsOfIsEquivalence (forgetToEnvelopingMod k R)
instance instHasColimitsOfShapeBimodCat (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ))] : HasColimitsOfShape J (BimodCat k R) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (forgetToEnvelopingMod k R)
instance instHasColimitsOfSizeBimodCat : HasColimitsOfSize.{u, u} (BimodCat k R) :=
  hasColimits_of_hasColimits_createsColimits (forgetToEnvelopingMod k R)
instance instHasCoequalizersBimodCat : HasCoequalizers (BimodCat k R) := inferInstance
noncomputable instance instPreservesColimitsOfShapeForgetToEnvelopingMod
    (J : Type w) [Category.{w'} J] : PreservesColimitsOfShape J (forgetToEnvelopingMod k R) :=
  inferInstance
noncomputable instance instPreservesColimitsOfSizeForgetToEnvelopingMod :
    PreservesColimitsOfSize.{w, w'} (forgetToEnvelopingMod k R) := inferInstance

local instance instLocalRestrictScalarsPreservesColimits {A B : Type u} [Ring A] [Ring B]
    (f : A →+* B) (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (ModuleCat.restrictScalars.{u} f) :=
  (Adjunction.leftAdjoint_preservesColimits
    (Adjunction.ofIsLeftAdjoint (ModuleCat.restrictScalars.{u} f))).preservesColimitsOfShape

instance instPreservesColimitsOfShapeForgetToBaseMod (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (forgetToBaseMod k R) :=
  comp_preservesColimitsOfShape (forgetToEnvelopingMod k R) _
instance instPreservesColimitsOfSizeForgetToBaseMod :
    PreservesColimitsOfSize.{w, w'} (forgetToBaseMod k R) := ⟨inferInstance⟩
instance instPreservesColimitsOfShapeForgetToLeftMod (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (forgetToLeftMod k R) :=
  comp_preservesColimitsOfShape (forgetToEnvelopingMod k R) _
instance instPreservesColimitsOfSizeForgetToLeftMod :
    PreservesColimitsOfSize.{w, w'} (forgetToLeftMod k R) := ⟨inferInstance⟩
instance instPreservesColimitsOfShapeForgetToRightMod (J : Type w) [Category.{w'} J] :
    PreservesColimitsOfShape J (forgetToRightMod k R) :=
  comp_preservesColimitsOfShape (forgetToEnvelopingMod k R) _
instance instPreservesColimitsOfSizeForgetToRightMod :
    PreservesColimitsOfSize.{w, w'} (forgetToRightMod k R) := ⟨inferInstance⟩

private noncomputable def tensorLeftIsoComp (B : BimodCat k R) :
    tensorLeft B ≅ toBimodFunctor ⋙ bimodTensorLeftFunctor B.toBimod ⋙ ofBimodFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl
private noncomputable def tensorRightIsoComp (B : BimodCat k R) :
    tensorRight B ≅ toBimodFunctor ⋙ bimodTensorRightFunctor B.toBimod ⋙ ofBimodFunctor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

private lemma modTensorPreservesShape (J : Type w) [Category.{w'} J] :
    (∀ X : ModuleCat.{u} k, PreservesColimitsOfSize.{0, 0} (tensorLeft X)) ∧
      (∀ X : ModuleCat.{u} k, PreservesColimitsOfSize.{0, 0} (tensorRight X)) ∧
      (∀ X : ModuleCat.{u} k, PreservesColimitsOfShape J (tensorLeft X)) ∧
      (∀ X : ModuleCat.{u} k, PreservesColimitsOfShape J (tensorRight X)) :=
  ⟨modTensorLeftPreserves, modTensorRightPreserves,
    fun X ↦ (modTensorLeftPreserves X).preservesColimitsOfShape,
    fun X ↦ (modTensorRightPreserves X).preservesColimitsOfShape⟩

noncomputable instance instPreservesColimitsOfShapeTensorLeft (B : BimodCat k R) (J : Type w)
    [Category.{w'} J] [HasColimitsOfShape J (ModuleCat.{u} k)] :
    PreservesColimitsOfShape J (tensorLeft B) := by
  obtain ⟨_, _, _, _⟩ := modTensorPreservesShape (k := k) J
  have _ : PreservesColimitsOfShape J (bimodTensorLeftFunctor (T := algAsMon k R) B.toBimod) :=
    bimodTensorLeftFunctor_preservesColimitsOfShape B.toBimod
  have _ : PreservesColimitsOfShape J
      (toBimodFunctor ⋙ bimodTensorLeftFunctor (T := algAsMon k R) B.toBimod ⋙ ofBimodFunctor) :=
    comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (tensorLeftIsoComp B).symm
noncomputable instance instPreservesColimitsOfSizeTensorLeft (B : BimodCat k R) :
    PreservesColimitsOfSize.{u, u} (tensorLeft B) := ⟨inferInstance⟩

noncomputable instance instPreservesColimitsOfShapeTensorRight (B : BimodCat k R) (J : Type w)
    [Category.{w'} J] [HasColimitsOfShape J (ModuleCat.{u} k)] :
    PreservesColimitsOfShape J (tensorRight B) := by
  obtain ⟨_, _, _, _⟩ := modTensorPreservesShape (k := k) J
  have _ : PreservesColimitsOfShape J (bimodTensorRightFunctor (R := algAsMon k R) B.toBimod) :=
    bimodTensorRightFunctor_preservesColimitsOfShape B.toBimod
  have _ : PreservesColimitsOfShape J
      (toBimodFunctor ⋙ bimodTensorRightFunctor (R := algAsMon k R) B.toBimod ⋙
        ofBimodFunctor) := comp_preservesColimitsOfShape _ _
  exact preservesColimitsOfShape_of_natIso (tensorRightIsoComp B).symm
noncomputable instance instPreservesColimitsOfSizeTensorRight (B : BimodCat k R) :
    PreservesColimitsOfSize.{u, u} (tensorRight B) := ⟨inferInstance⟩

end Colimits

end BimodCat

end BimodEquivalence

/-! ### 4. `CoringCat` and Lemma 5.1 (`corings_cocomplete`) -/

section CoringCatDefs

/-- The category $R_k\mathsf{-Corings}$ of coassociative, counital $R$-corings over $k$. -/
abbrev CoringCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] := Comon (BimodCat k R)

namespace CoringCat

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The forgetful functor $R_k\mathsf{-Corings} \to R_k\mathsf{-Bimod-}_k R$. -/
@[expose] noncomputable def forgetToBimod : CoringCat k R ⥤ BimodCat k R :=
  Comon.forget (BimodCat k R)

theorem forgetToBimod_def : forgetToBimod k R = Comon.forget (BimodCat k R) := rfl
@[simp] theorem forgetToBimod_obj (C : CoringCat k R) : (forgetToBimod k R).obj C = C.X := rfl
@[simp] theorem forgetToBimod_map {C D : CoringCat k R} (f : C ⟶ D) :
    (forgetToBimod k R).map f = f.hom := rfl
instance : (forgetToBimod k R).Faithful := Comon.forget_faithful
instance : (forgetToBimod k R).ReflectsIsomorphisms :=
  inferInstanceAs (Comon.forget (BimodCat k R)).ReflectsIsomorphisms

/-- The forgetful functor
$R_k\mathsf{-Corings} \to (R \otimes_k R^{\mathrm{op}})\mathsf{-Mod}$. -/
@[expose] noncomputable def forgetToEnvelopingMod : CoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToBimod k R ⋙ BimodCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToBimod k R ⋙ BimodCat.forgetToEnvelopingMod k R := rfl
@[simp] theorem forgetToEnvelopingMod_obj (C : CoringCat k R) :
    (forgetToEnvelopingMod k R).obj C = (BimodCat.forgetToEnvelopingMod k R).obj C.X := rfl
@[simp] theorem forgetToEnvelopingMod_map {C D : CoringCat k R} (f : C ⟶ D) :
    (forgetToEnvelopingMod k R).map f = (BimodCat.forgetToEnvelopingMod k R).map f.hom := rfl
instance : (forgetToEnvelopingMod k R).Faithful :=
  Functor.Faithful.comp (forgetToBimod k R) (BimodCat.forgetToEnvelopingMod k R)
instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (forgetToBimod k R) (BimodCat.forgetToEnvelopingMod k R)

/-- The trivial (regular) `R`-coring on `R` over `k`. -/
@[expose] noncomputable def reg : CoringCat k R := Comon.trivial (BimodCat k R)

theorem reg_def : reg k R = Comon.trivial (BimodCat k R) := rfl
@[simp] theorem reg_X : (reg k R).X = 𝟙_ (BimodCat k R) := rfl

variable {k R} in
/-- The counit of an `R`-coring `C` viewed as a morphism in `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`
into `(CoringCat.forgetToEnvelopingMod k R).obj (CoringCat.reg k R)`. -/
noncomputable def counitEnvHom (C : CoringCat k R) :
    (forgetToEnvelopingMod k R).obj C ⟶ (forgetToEnvelopingMod k R).obj (reg k R) :=
  (BimodCat.forgetToEnvelopingMod k R).map ε[C.X]

variable {k R} in
/-- Naturality of the counit map `CoringCat.counitEnvHom` with respect to coring morphisms. -/
@[reassoc]
theorem counitEnvHom_naturality {C D : CoringCat k R} (f : C ⟶ D) :
    (forgetToEnvelopingMod k R).map f ≫ counitEnvHom D = counitEnvHom C := by
  let _ : Unique (C ⟶ reg k R) := Comon.uniqueHomToTrivial C
  let _ : Unique (D ⟶ reg k R) := Comon.uniqueHomToTrivial D
  have hmap := congrArg (BimodCat.forgetToEnvelopingMod k R).map
    (congrArg Comon.Hom.hom (Unique.eq_default (f ≫ (default : D ⟶ reg k R))))
  have hdefD : (default : D ⟶ reg k R).hom = ε[D.X] := rfl
  have hdefC : (default : C ⟶ reg k R).hom = ε[C.X] := rfl
  change (BimodCat.forgetToEnvelopingMod k R).map f.hom ≫
      (BimodCat.forgetToEnvelopingMod k R).map ε[D.X] =
    (BimodCat.forgetToEnvelopingMod k R).map ε[C.X]
  rw [← Functor.map_comp, ← hdefD, ← hdefC]; exact hmap

end CoringCat

/-- The ring `R` viewed as a left `(R ⊗[k] Rᵐᵒᵖ)`-module via `TensorProduct.Algebra.module`,
representing the regular `R`-`R`-bimodule over `k`. -/
@[expose] def regEnvelopingMod (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  @ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) _ R _
    (TensorProduct.Algebra.module (R := k) (A := R) (B := Rᵐᵒᵖ) (M := R))

/-- Isomorphism between `(BimodCat.forgetToEnvelopingMod k R).obj (𝟙_ (BimodCat k R))` and
`regEnvelopingMod k R`. -/
noncomputable def regEnvIso (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (BimodCat.forgetToEnvelopingMod k R).obj (𝟙_ (BimodCat k R)) ≅ regEnvelopingMod k R :=
  let M₀ := bimodToEnvelopingObj k R (𝟙_ (BimodCat k R))
  let e : M₀ ≃ₗ[R ⊗[k] Rᵐᵒᵖ] regEnvelopingMod k R :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun t x ↦ by
        rw [RingHom.id_apply]
        induction t using TensorProduct.inductionOn with
        | tmul r s =>
          let xM : M₀ := x; let xR : regEnvelopingMod k R := x
          change ((r ⊗ₜ[k] s) • xM : (𝟙_ (BimodCat k R)).toBimod.X) = ((r ⊗ₜ[k] s) • xR : R)
          rw [bimodToEnvelopingObj_smul]; rfl
        | add t₁ t₂ ht₁ ht₂ =>
          let xM : M₀ := x; let xR : regEnvelopingMod k R := x
          change ((t₁ + t₂) • xM : M₀) = ((t₁ + t₂) • xR : regEnvelopingMod k R)
          rw [add_smul, add_smul]; exact congrArg₂ (· + ·) ht₁ ht₂ }
  e.toModuleIso

section CoringColimits

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

noncomputable instance instCreatesColimitsOfShapeForgetToBimod (J : Type w) [Category.{w'} J] :
    CreatesColimitsOfShape J (CoringCat.forgetToBimod k R) := comonForgetCreatesColimitsOfShape
noncomputable instance instCreatesColimitsOfSizeForgetToBimod :
    CreatesColimitsOfSize.{w, w'} (CoringCat.forgetToBimod k R) :=
  comonForgetCreatesColimitsOfSize
instance instHasColimitsOfShapeCoringCat (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (BimodCat k R)] : HasColimitsOfShape J (CoringCat k R) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (CoringCat.forgetToBimod k R)
instance instHasColimitsOfSizeCoringCat : HasColimitsOfSize.{u, u} (CoringCat k R) :=
  hasColimits_of_hasColimits_createsColimits (CoringCat.forgetToBimod k R)
instance instPreservesColimitsOfShapeForgetToBimod (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (BimodCat k R)] :
    PreservesColimitsOfShape J (CoringCat.forgetToBimod k R) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape _
instance instPreservesColimitsOfSizeForgetToBimod :
    PreservesColimitsOfSize.{u, u} (CoringCat.forgetToBimod k R) :=
  preservesColimits_of_createsColimits_and_hasColimits (CoringCat.forgetToBimod k R)
instance instPreservesColimitsOfShapeForgetToEnvelopingMod (J : Type w) [Category.{w'} J]
    [HasColimitsOfShape J (BimodCat k R)] :
    PreservesColimitsOfShape J (CoringCat.forgetToEnvelopingMod k R) :=
  comp_preservesColimitsOfShape _ _
instance instPreservesColimitsOfSizeForgetToEnvelopingMod :
    PreservesColimitsOfSize.{u, u} (CoringCat.forgetToEnvelopingMod k R) := ⟨inferInstance⟩

/-- **Lemma 5.1** (`\label{corings-cocomplete}`): For any commutative ring `k` and associative
unital `k`-algebra `R`, all small colimits exist in `CoringCat k R`, and the forgetful functors
`CoringCat.forgetToBimod k R` and `CoringCat.forgetToEnvelopingMod k R` preserve all small
colimits. -/
theorem corings_cocomplete :
    HasColimitsOfSize.{u, u} (CoringCat k R) ∧
      PreservesColimitsOfSize.{u, u} (CoringCat.forgetToBimod k R) ∧
      PreservesColimitsOfSize.{u, u} (CoringCat.forgetToEnvelopingMod k R) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end CoringColimits

end CoringCatDefs

/-! ### 5. Generic Pseudopullback-Subcategory Equivalence -/

section PseudopullbackEquiv

variable {K : Type u₁} [Category.{v₁} K] {L : Type u₂} [Category.{v₂} L]

/-- For a functor `F : K ⥤ L` and an isomorphism-closed `P : ObjectProperty L`, the categorical
pseudopullback `CategoricalPullback F P.ι` is equivalent to `(P.inverseImage F).FullSubcategory`.
-/
@[expose] def categoricalPullbackFullSubcategoryEquiv
    (F : K ⥤ L) (P : ObjectProperty L) [P.IsClosedUnderIsomorphisms] :
    CategoricalPullback F P.ι ≌ (P.inverseImage F).FullSubcategory where
  functor := { obj := fun x ↦ ⟨x.fst, P.prop_of_iso x.iso.symm x.snd.property⟩
               map := fun f ↦ ObjectProperty.homMk f.fst }
  inverse := { obj := fun A ↦ ⟨A.obj, ⟨F.obj A.obj, A.property⟩, Iso.refl (F.obj A.obj)⟩
               map := fun g ↦ ⟨g.hom, ObjectProperty.homMk (F.map g.hom), by simp⟩ }
  unitIso := NatIso.ofComponents
    (fun x ↦ CategoricalPullback.mkIso (Iso.refl x.fst)
      (ObjectProperty.isoMk (P := P) (X := x.snd)
        (Y := ⟨F.obj x.fst, P.prop_of_iso x.iso.symm x.snd.property⟩) x.iso.symm) (by simp))
    fun f ↦ by
      apply CategoricalPullback.hom_ext
      · simp
      · apply ObjectProperty.hom_ext; simpa using CategoricalPullback.Hom.w' f
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ by apply ObjectProperty.hom_ext; simp
  functor_unitIso_comp := fun _ ↦ by apply ObjectProperty.hom_ext; simp

section
variable (F : K ⥤ L) (P : ObjectProperty L) [P.IsClosedUnderIsomorphisms]
@[simp] theorem categoricalPullbackFullSubcategoryEquiv_functor_obj_obj
    (x : CategoricalPullback F P.ι) :
    ((categoricalPullbackFullSubcategoryEquiv F P).functor.obj x).obj = x.fst := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquiv_functor_map_hom
    {x y : CategoricalPullback F P.ι} (f : x ⟶ y) :
    ((categoricalPullbackFullSubcategoryEquiv F P).functor.map f).hom = f.fst := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquiv_inverse_obj_fst
    (A : (P.inverseImage F).FullSubcategory) :
    ((categoricalPullbackFullSubcategoryEquiv F P).inverse.obj A).fst = A.obj := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquiv_inverse_obj_snd_obj
    (A : (P.inverseImage F).FullSubcategory) :
    ((categoricalPullbackFullSubcategoryEquiv F P).inverse.obj A).snd.obj = F.obj A.obj := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquiv_inverse_map_fst
    {A B : (P.inverseImage F).FullSubcategory} (g : A ⟶ B) :
    ((categoricalPullbackFullSubcategoryEquiv F P).inverse.map g).fst = g.hom := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquiv_inverse_map_snd_hom
    {A B : (P.inverseImage F).FullSubcategory} (g : A ⟶ B) :
    ((categoricalPullbackFullSubcategoryEquiv F P).inverse.map g).snd.hom = F.map g.hom := rfl
end

/-- Variant of `categoricalPullbackFullSubcategoryEquiv` landing in `Q.FullSubcategory` for any
object property `Q : ObjectProperty K` pointwise equivalent to `P.inverseImage F`. -/
@[expose] def categoricalPullbackFullSubcategoryEquivOfIff
    (F : K ⥤ L) (P : ObjectProperty L) [P.IsClosedUnderIsomorphisms]
    (Q : ObjectProperty K) (hQ : ∀ X : K, Q X ↔ P (F.obj X)) :
    CategoricalPullback F P.ι ≌ Q.FullSubcategory :=
  (categoricalPullbackFullSubcategoryEquiv F P).trans
    { functor := { obj := fun A ↦ ⟨A.obj, (hQ A.obj).mpr A.property⟩
                   map := fun f ↦ ObjectProperty.homMk f.hom }
      inverse := { obj := fun B ↦ ⟨B.obj, (hQ B.obj).mp B.property⟩
                   map := fun g ↦ ObjectProperty.homMk g.hom }
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ by apply ObjectProperty.hom_ext; simp
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _)
        fun _ ↦ by apply ObjectProperty.hom_ext; simp
      functor_unitIso_comp := fun _ ↦ by apply ObjectProperty.hom_ext; simp }

section
variable (F : K ⥤ L) (P : ObjectProperty L) [P.IsClosedUnderIsomorphisms]
variable (Q : ObjectProperty K) (hQ : ∀ X : K, Q X ↔ P (F.obj X))
@[simp] theorem categoricalPullbackFullSubcategoryEquivOfIff_functor_obj_obj
    (x : CategoricalPullback F P.ι) :
    ((categoricalPullbackFullSubcategoryEquivOfIff F P Q hQ).functor.obj x).obj = x.fst := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquivOfIff_functor_map_hom
    {x y : CategoricalPullback F P.ι} (f : x ⟶ y) :
    ((categoricalPullbackFullSubcategoryEquivOfIff F P Q hQ).functor.map f).hom = f.fst := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_fst
    (B : Q.FullSubcategory) :
    ((categoricalPullbackFullSubcategoryEquivOfIff F P Q hQ).inverse.obj B).fst = B.obj := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_snd_obj
    (B : Q.FullSubcategory) :
    ((categoricalPullbackFullSubcategoryEquivOfIff F P Q hQ).inverse.obj B).snd.obj =
      F.obj B.obj := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquivOfIff_inverse_map_fst
    {A B : Q.FullSubcategory} (g : A ⟶ B) :
    ((categoricalPullbackFullSubcategoryEquivOfIff F P Q hQ).inverse.map g).fst = g.hom := rfl
@[simp] theorem categoricalPullbackFullSubcategoryEquivOfIff_inverse_map_snd_hom
    {A B : Q.FullSubcategory} (g : A ⟶ B) :
    ((categoricalPullbackFullSubcategoryEquivOfIff F P Q hQ).inverse.map g).snd.hom =
      F.map g.hom := rfl
end

end PseudopullbackEquiv

/-! ### 6. Non-Degenerate Noncommutative Witness -/

section Witnesses

private lemma coring_nontrivial_of_nontrivial_ring (k R : Type) [CommRing k] [Ring R]
    [Algebra k R] [Nontrivial R] :
    Nontrivial (BimodCat k R) ∧ Nontrivial (CoringCat k R) ∧
      HasColimitsOfSize.{0, 0} (CoringCat k R) ∧
      PreservesColimitsOfSize.{0, 0} (CoringCat.forgetToBimod k R) ∧
      PreservesColimitsOfSize.{0, 0} (CoringCat.forgetToEnvelopingMod k R) ∧
      Nonempty ((BimodCat.forgetToEnvelopingMod k R).obj (𝟙_ (BimodCat k R)) ≅
        regEnvelopingMod k R) ∧
      IsIso (CoringCat.counitEnvHom (CoringCat.reg k R)) := by
  have hto : ∀ {M : ModuleCat.{0} k} {f g : M ⟶ ModuleCat.of k PUnit}, f = g :=
    fun {_ _ _} ↦ by ext x
  let B₀ : BimodCat k R := BimodCat.ofBimod
    { X := ModuleCat.of k PUnit, actLeft := 0, actRight := 0, one_actLeft := hto
      left_assoc := hto, actRight_one := hto, right_assoc := hto, middle_assoc := hto }
  let _ : Subsingleton B₀.toBimod.X := inferInstanceAs (Subsingleton PUnit)
  have hsubHom : ∀ Y : BimodCat k R, Subsingleton (B₀ ⟶ Y) := fun Y ↦ ⟨fun f g ↦ by
    apply BimodCat.ext; ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  let zhom (Y : BimodCat k R) : B₀ ⟶ Y := BimodCat.homMk
    { hom := 0
      left_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun _ x ↦ by
        rw [Subsingleton.elim x 0, TensorProduct.tmul_zero, map_zero, map_zero]
      right_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun x _ ↦ by
        rw [Subsingleton.elim x 0, TensorProduct.zero_tmul, map_zero, map_zero] }
  let _ : ComonObj B₀ :=
    { counit := zhom _, comul := zhom _, counit_comul := @Subsingleton.elim _ (hsubHom _) _ _
      comul_counit := @Subsingleton.elim _ (hsubHom _) _ _
      comul_assoc := @Subsingleton.elim _ (hsubHom _) _ _ }
  let C₀ : CoringCat k R := Comon.mk B₀
  have hne_bimod : B₀ ≠ 𝟙_ (BimodCat k R) := by
    intro h
    have heqv := eqToIso (congrArg (BimodCat.forgetToEnvelopingMod k R).obj h) ≪≫ regEnvIso k R
    let _ : Subsingleton ((BimodCat.forgetToEnvelopingMod k R).obj B₀) :=
      inferInstanceAs (Subsingleton PUnit)
    have hsub : Subsingleton (regEnvelopingMod k R) :=
      ((ModuleCat.epi_iff_surjective heqv.hom).mp inferInstance).subsingleton
    exact absurd (@Subsingleton.elim R hsub 1 0) one_ne_zero
  have hne_coring : C₀ ≠ CoringCat.reg k R := fun h ↦ hne_bimod (congrArg Comon.X h)
  have hcc := corings_cocomplete k R
  have hiso : IsIso (CoringCat.counitEnvHom (CoringCat.reg k R)) := by
    have heps : ε[(CoringCat.reg k R).X] = 𝟙 (CoringCat.reg k R).X := rfl
    rw [CoringCat.counitEnvHom, heps]
    exact Functor.map_isIso (BimodCat.forgetToEnvelopingMod k R) (𝟙 (CoringCat.reg k R).X)
  exact ⟨⟨⟨B₀, 𝟙_ (BimodCat k R), hne_bimod⟩⟩, ⟨⟨C₀, CoringCat.reg k R, hne_coring⟩⟩,
    hcc.1, hcc.2.1, hcc.2.2, ⟨regEnvIso k R⟩, hiso⟩

/-- Non-degenerate `[Nontrivial]` witness instantiating `BimodCat`, `bimodEquivEnvelopingMod`,
`CoringCat`, `regEnvIso`, `CoringCat.counitEnvHom`, and `corings_cocomplete` over `k = ℤ` for
the noncommutative `ℤ`-algebra `R = Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem coringDefs_nontrivial_witness :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    (∃ a b : R, a * b ≠ b * a) ∧ Nontrivial (BimodCat ℤ R) ∧ Nontrivial (CoringCat ℤ R) ∧
      HasColimitsOfSize.{0, 0} (CoringCat ℤ R) ∧
      PreservesColimitsOfSize.{0, 0} (CoringCat.forgetToBimod ℤ R) ∧
      PreservesColimitsOfSize.{0, 0} (CoringCat.forgetToEnvelopingMod ℤ R) ∧
      Nonempty ((BimodCat.forgetToEnvelopingMod ℤ R).obj (𝟙_ (BimodCat ℤ R)) ≅
        regEnvelopingMod ℤ R) ∧
      IsIso (CoringCat.counitEnvHom (CoringCat.reg ℤ R)) := by
  let R := Matrix (Fin 2) (Fin 2) ℤ
  have hnoncomm : ∃ a b : R, a * b ≠ b * a := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congrArg (fun M : R ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    simp [Matrix.single] at h00
  have _ : Nontrivial R := ⟨⟨1, 0, fun h ↦ by
    have h00 := congrArg (fun M : R ↦ M 0 0) h; simp [R] at h00⟩⟩
  exact ⟨hnoncomm, coring_nontrivial_of_nontrivial_ring ℤ R⟩

end Witnesses

end Papers.arxiv_2401_02928
