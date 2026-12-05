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
public import Papers.arxiv_2401_02928.CoringDefs

import Mathlib.RingTheory.Flat.Basic

/-!
# Module-Flat Bimodule and Coring Categories (Section 8, Part 1)

Formalization of the full subcategories and forgetful functors of Section 8 (*Module-Flat Corings*)
of Leonid Positselski's paper *The categories of corings and coalgebras over a ring are locally
countably presentable* (`arXiv:2401.02928`):

1. Right-flat and two-sided module-flat bimodule categories: `isRightFlatBimodProp`,
   `RightFlatBimodCat`, `isLeftRightFlatBimodProp`, and `LeftRightFlatBimodCat`, together with
   closure under filtered colimits and forgetful functors.
2. Right-flat and two-sided module-flat coring categories: `isRightFlatCoringProp`,
   `RightFlatCoringCat`, `isLeftRightFlatCoringProp`, and `LeftRightFlatCoringCat`, together with
   forgetful functors to corings, bimodules, and enveloping modules.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped Cardinal ComonObj MonObj TensorProduct

universe u

/-! ### 1. Right-Flat and Left-Right-Flat Bimodule Categories -/

section FlatBimodCats

/-- The object property on `BimodCat k R` of being flat as a right `R`-module (left
`Rᵐᵒᵖ`-module). -/
@[expose] def isRightFlatBimodProp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ObjectProperty (BimodCat k R) :=
  fun B ↦ Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)

theorem isRightFlatBimodProp_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isRightFlatBimodProp k R =
      fun B : BimodCat k R ↦ Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B) := rfl

@[simp] theorem isRightFlatBimodProp_iff (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : BimodCat k R) :
    isRightFlatBimodProp k R B ↔ Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B) :=
  Iff.rfl

instance instIsClosedUnderIsomorphismsIsRightFlatBimodProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (isRightFlatBimodProp k R).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hB :=
    (ModuleCat.isFlat_iff Rᵐᵒᵖ _).mp
      ((ModuleCat.isFlat Rᵐᵒᵖ).prop_of_iso ((BimodCat.forgetToRightMod k R).mapIso e)
        ((isRightFlatBimodProp_iff k R _).mp hB))

instance instIsClosedUnderColimitsOfShapeIsRightFlatBimodProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    (isRightFlatBimodProp k R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    rw [isRightFlatBimodProp_iff, ← ModuleCat.isFlat_iff Rᵐᵒᵖ]
    exact (ModuleCat.isFlat Rᵐᵒᵖ).colimitsOfShape_le J _
      ⟨{ toColimitPresentation := p.toColimitPresentation.map (BimodCat.forgetToRightMod k R)
         prop_diag_obj := fun j ↦ (ModuleCat.isFlat_iff Rᵐᵒᵖ _).mpr
           ((isRightFlatBimodProp_iff k R _).mp (p.prop_diag_obj j)) }⟩

instance instIsClosedUnderCardinalFilteredColimitsIsRightFlatBimodProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (isRightFlatBimodProp k R).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := isFiltered_of_isCardinalFiltered J κ; infer_instance

/-- The full subcategory $R_k\text{-Bimod}_{\mathsf{rfl}}\text{-}_kR$ of right `R`-module flat
`R`-`R`-bimodules over `k`. -/
abbrev RightFlatBimodCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :=
  (isRightFlatBimodProp k R).FullSubcategory

namespace RightFlatBimodCat

section
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- Construct an object of `RightFlatBimodCat k R` from a right-flat bimodule. -/
@[expose] def mk (B : BimodCat k R)
    (hB : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)) :
    RightFlatBimodCat k R :=
  ⟨B, (isRightFlatBimodProp_iff k R B).mpr hB⟩

theorem mk_def (B : BimodCat k R)
    (hB : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)) :
    RightFlatBimodCat.mk B hB = ⟨B, (isRightFlatBimodProp_iff k R B).mpr hB⟩ := rfl

@[simp] theorem mk_obj (B : BimodCat k R)
    (hB : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)) :
    (RightFlatBimodCat.mk B hB).obj = B := rfl

/-- Every object `B : RightFlatBimodCat k R` is flat as a right `R`-module. -/
theorem isRightFlat (B : RightFlatBimodCat k R) :
    Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B.obj) :=
  (isRightFlatBimodProp_iff k R B.obj).mp B.property
end

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The full inclusion $R_k\text{-Bimod}_{\mathsf{rfl}}\text{-}_kR \hookrightarrow
R_k\text{-Bimod-}_kR$. -/
@[expose] noncomputable def forgetToBimod : RightFlatBimodCat k R ⥤ BimodCat k R :=
  (isRightFlatBimodProp k R).ι

theorem forgetToBimod_def : forgetToBimod k R = (isRightFlatBimodProp k R).ι := rfl
@[simp] theorem forgetToBimod_obj (B : RightFlatBimodCat k R) :
    (forgetToBimod k R).obj B = B.obj := rfl
@[simp] theorem forgetToBimod_map {B₁ B₂ : RightFlatBimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToBimod k R).map f = f.hom := rfl
instance : (forgetToBimod k R).Full := ObjectProperty.full_ι _
instance : (forgetToBimod k R).Faithful := ObjectProperty.faithful_ι _
instance : (forgetToBimod k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToBimod k R)

/-- The forgetful functor from `RightFlatBimodCat k R` to `(R ⊗[k] Rᵐᵒᵖ)`-modules. -/
@[expose] noncomputable def forgetToEnvelopingMod :
    RightFlatBimodCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToBimod k R ⋙ BimodCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToBimod k R ⋙ BimodCat.forgetToEnvelopingMod k R := rfl
@[simp] theorem forgetToEnvelopingMod_obj (B : RightFlatBimodCat k R) :
    (forgetToEnvelopingMod k R).obj B = (BimodCat.forgetToEnvelopingMod k R).obj B.obj := rfl
@[simp] theorem forgetToEnvelopingMod_map {B₁ B₂ : RightFlatBimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToEnvelopingMod k R).map f = (BimodCat.forgetToEnvelopingMod k R).map f.hom := rfl
instance : (forgetToEnvelopingMod k R).Full := Functor.Full.comp _ _
instance : (forgetToEnvelopingMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

/-- The forgetful functor from `RightFlatBimodCat k R` to right `R`-modules (left
`Rᵐᵒᵖ`-modules). -/
@[expose] noncomputable def forgetToRightMod : RightFlatBimodCat k R ⥤ ModuleCat.{u} Rᵐᵒᵖ :=
  forgetToBimod k R ⋙ BimodCat.forgetToRightMod k R

theorem forgetToRightMod_def :
    forgetToRightMod k R = forgetToBimod k R ⋙ BimodCat.forgetToRightMod k R := rfl
@[simp] theorem forgetToRightMod_obj (B : RightFlatBimodCat k R) :
    (forgetToRightMod k R).obj B = (BimodCat.forgetToRightMod k R).obj B.obj := rfl
@[simp] theorem forgetToRightMod_map {B₁ B₂ : RightFlatBimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToRightMod k R).map f = (BimodCat.forgetToRightMod k R).map f.hom := rfl
instance : (forgetToRightMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToRightMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

end RightFlatBimodCat

/-- The object property on `BimodCat k R` of being flat both as a left `R`-module and as a right
`R`-module. -/
@[expose] def isLeftRightFlatBimodProp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ObjectProperty (BimodCat k R) :=
  fun B ↦
    Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj B) ∧
      Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)

theorem isLeftRightFlatBimodProp_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isLeftRightFlatBimodProp k R =
      fun B : BimodCat k R ↦
        Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj B) ∧
          Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B) := rfl

@[simp] theorem isLeftRightFlatBimodProp_iff (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (B : BimodCat k R) :
    isLeftRightFlatBimodProp k R B ↔
      Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj B) ∧
        Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B) := Iff.rfl

instance instIsClosedUnderIsomorphismsIsLeftRightFlatBimodProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (isLeftRightFlatBimodProp k R).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hB := by
    have h := (isLeftRightFlatBimodProp_iff k R _).mp hB
    exact (isLeftRightFlatBimodProp_iff k R _).mpr
      ⟨(ModuleCat.isFlat_iff R _).mp
        ((ModuleCat.isFlat R).prop_of_iso ((BimodCat.forgetToLeftMod k R).mapIso e) h.1),
       (ModuleCat.isFlat_iff Rᵐᵒᵖ _).mp
        ((ModuleCat.isFlat Rᵐᵒᵖ).prop_of_iso ((BimodCat.forgetToRightMod k R).mapIso e) h.2)⟩

instance instIsClosedUnderColimitsOfShapeIsLeftRightFlatBimodProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (J : Type u) [SmallCategory J] [IsFiltered J] :
    (isLeftRightFlatBimodProp k R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    rw [isLeftRightFlatBimodProp_iff, ← ModuleCat.isFlat_iff R, ← ModuleCat.isFlat_iff Rᵐᵒᵖ]
    refine ⟨(ModuleCat.isFlat R).colimitsOfShape_le J _
        ⟨{ toColimitPresentation := p.toColimitPresentation.map (BimodCat.forgetToLeftMod k R)
           prop_diag_obj := fun j ↦ (ModuleCat.isFlat_iff R _).mpr
             ((isLeftRightFlatBimodProp_iff k R _).mp (p.prop_diag_obj j)).1 }⟩,
      (ModuleCat.isFlat Rᵐᵒᵖ).colimitsOfShape_le J _
        ⟨{ toColimitPresentation := p.toColimitPresentation.map (BimodCat.forgetToRightMod k R)
           prop_diag_obj := fun j ↦ (ModuleCat.isFlat_iff Rᵐᵒᵖ _).mpr
             ((isLeftRightFlatBimodProp_iff k R _).mp (p.prop_diag_obj j)).2 }⟩⟩

instance instIsClosedUnderCardinalFilteredColimitsIsLeftRightFlatBimodProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (isLeftRightFlatBimodProp k R).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := isFiltered_of_isCardinalFiltered J κ; infer_instance

/-- The full subcategory $R_k\text{-}_{fl}\text{Bimod}_{\mathsf{fl}}\text{-}_kR$ of left and
right `R`-module flat `R`-`R`-bimodules over `k`. -/
abbrev LeftRightFlatBimodCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :=
  (isLeftRightFlatBimodProp k R).FullSubcategory

namespace LeftRightFlatBimodCat

section
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- Construct an object of `LeftRightFlatBimodCat k R` from a two-sided flat bimodule. -/
@[expose] def mk (B : BimodCat k R)
    (hL : Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj B))
    (hR : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)) :
    LeftRightFlatBimodCat k R :=
  ⟨B, (isLeftRightFlatBimodProp_iff k R B).mpr ⟨hL, hR⟩⟩

theorem mk_def (B : BimodCat k R)
    (hL : Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj B))
    (hR : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)) :
    LeftRightFlatBimodCat.mk B hL hR =
      ⟨B, (isLeftRightFlatBimodProp_iff k R B).mpr ⟨hL, hR⟩⟩ := rfl

@[simp] theorem mk_obj (B : BimodCat k R)
    (hL : Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj B))
    (hR : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B)) :
    (LeftRightFlatBimodCat.mk B hL hR).obj = B := rfl

/-- Every object `B : LeftRightFlatBimodCat k R` is flat as a left `R`-module. -/
theorem isLeftFlat (B : LeftRightFlatBimodCat k R) :
    Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj B.obj) :=
  ((isLeftRightFlatBimodProp_iff k R B.obj).mp B.property).1

/-- Every object `B : LeftRightFlatBimodCat k R` is flat as a right `R`-module. -/
theorem isRightFlat (B : LeftRightFlatBimodCat k R) :
    Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj B.obj) :=
  ((isLeftRightFlatBimodProp_iff k R B.obj).mp B.property).2
end

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The full inclusion $R_k\text{-}_{fl}\text{Bimod}_{\mathsf{fl}}\text{-}_kR \hookrightarrow
R_k\text{-Bimod}_{\mathsf{rfl}}\text{-}_kR$. -/
@[expose] noncomputable def forgetToRightFlatBimod :
    LeftRightFlatBimodCat k R ⥤ RightFlatBimodCat k R :=
  ObjectProperty.ιOfLE fun _ h ↦
    (isRightFlatBimodProp_iff k R _).mpr ((isLeftRightFlatBimodProp_iff k R _).mp h).2

theorem forgetToRightFlatBimod_def :
    forgetToRightFlatBimod k R = ObjectProperty.ιOfLE (fun _ h ↦
      (isRightFlatBimodProp_iff k R _).mpr ((isLeftRightFlatBimodProp_iff k R _).mp h).2) := rfl
@[simp] theorem forgetToRightFlatBimod_obj_obj (B : LeftRightFlatBimodCat k R) :
    ((forgetToRightFlatBimod k R).obj B).obj = B.obj := rfl
@[simp] theorem forgetToRightFlatBimod_map_hom {B₁ B₂ : LeftRightFlatBimodCat k R}
    (f : B₁ ⟶ B₂) : ((forgetToRightFlatBimod k R).map f).hom = f.hom := rfl
instance : (forgetToRightFlatBimod k R).Full := ObjectProperty.full_ιOfLE _
instance : (forgetToRightFlatBimod k R).Faithful := ObjectProperty.faithful_ιOfLE _
instance : (forgetToRightFlatBimod k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToRightFlatBimod k R)

/-- The full inclusion $R_k\text{-}_{fl}\text{Bimod}_{\mathsf{fl}}\text{-}_kR \hookrightarrow
R_k\text{-Bimod-}_kR$. -/
@[expose] noncomputable def forgetToBimod : LeftRightFlatBimodCat k R ⥤ BimodCat k R :=
  (isLeftRightFlatBimodProp k R).ι

theorem forgetToBimod_def : forgetToBimod k R = (isLeftRightFlatBimodProp k R).ι := rfl
@[simp] theorem forgetToBimod_obj (B : LeftRightFlatBimodCat k R) :
    (forgetToBimod k R).obj B = B.obj := rfl
@[simp] theorem forgetToBimod_map {B₁ B₂ : LeftRightFlatBimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToBimod k R).map f = f.hom := rfl
instance : (forgetToBimod k R).Full := ObjectProperty.full_ι _
instance : (forgetToBimod k R).Faithful := ObjectProperty.faithful_ι _
instance : (forgetToBimod k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToBimod k R)

/-- The forgetful functor from `LeftRightFlatBimodCat k R` to `(R ⊗[k] Rᵐᵒᵖ)`-modules. -/
@[expose] noncomputable def forgetToEnvelopingMod :
    LeftRightFlatBimodCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToBimod k R ⋙ BimodCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToBimod k R ⋙ BimodCat.forgetToEnvelopingMod k R := rfl
@[simp] theorem forgetToEnvelopingMod_obj (B : LeftRightFlatBimodCat k R) :
    (forgetToEnvelopingMod k R).obj B = (BimodCat.forgetToEnvelopingMod k R).obj B.obj := rfl
@[simp] theorem forgetToEnvelopingMod_map {B₁ B₂ : LeftRightFlatBimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToEnvelopingMod k R).map f = (BimodCat.forgetToEnvelopingMod k R).map f.hom := rfl
instance : (forgetToEnvelopingMod k R).Full := Functor.Full.comp _ _
instance : (forgetToEnvelopingMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

/-- The forgetful functor from `LeftRightFlatBimodCat k R` to left `R`-modules. -/
@[expose] noncomputable def forgetToLeftMod : LeftRightFlatBimodCat k R ⥤ ModuleCat.{u} R :=
  forgetToBimod k R ⋙ BimodCat.forgetToLeftMod k R

theorem forgetToLeftMod_def :
    forgetToLeftMod k R = forgetToBimod k R ⋙ BimodCat.forgetToLeftMod k R := rfl
@[simp] theorem forgetToLeftMod_obj (B : LeftRightFlatBimodCat k R) :
    (forgetToLeftMod k R).obj B = (BimodCat.forgetToLeftMod k R).obj B.obj := rfl
@[simp] theorem forgetToLeftMod_map {B₁ B₂ : LeftRightFlatBimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToLeftMod k R).map f = (BimodCat.forgetToLeftMod k R).map f.hom := rfl
instance : (forgetToLeftMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToLeftMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

/-- The forgetful functor from `LeftRightFlatBimodCat k R` to right `R`-modules (left
`Rᵐᵒᵖ`-modules). -/
@[expose] noncomputable def forgetToRightMod : LeftRightFlatBimodCat k R ⥤ ModuleCat.{u} Rᵐᵒᵖ :=
  forgetToBimod k R ⋙ BimodCat.forgetToRightMod k R

theorem forgetToRightMod_def :
    forgetToRightMod k R = forgetToBimod k R ⋙ BimodCat.forgetToRightMod k R := rfl
@[simp] theorem forgetToRightMod_obj (B : LeftRightFlatBimodCat k R) :
    (forgetToRightMod k R).obj B = (BimodCat.forgetToRightMod k R).obj B.obj := rfl
@[simp] theorem forgetToRightMod_map {B₁ B₂ : LeftRightFlatBimodCat k R} (f : B₁ ⟶ B₂) :
    (forgetToRightMod k R).map f = (BimodCat.forgetToRightMod k R).map f.hom := rfl
instance : (forgetToRightMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToRightMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

end LeftRightFlatBimodCat

end FlatBimodCats

/-! ### 2. Right-Flat and Left-Right-Flat Coring Categories -/

section FlatCoringCats

/-- The object property on `CoringCat k R` of being flat as a right `R`-module. -/
@[expose] def isRightFlatCoringProp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ObjectProperty (CoringCat k R) :=
  fun C ↦ isRightFlatBimodProp k R ((CoringCat.forgetToBimod k R).obj C)

theorem isRightFlatCoringProp_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isRightFlatCoringProp k R =
      fun C : CoringCat k R ↦ isRightFlatBimodProp k R ((CoringCat.forgetToBimod k R).obj C) :=
  rfl

@[simp] theorem isRightFlatCoringProp_iff (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (C : CoringCat k R) :
    isRightFlatCoringProp k R C ↔
      Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X) :=
  isRightFlatBimodProp_iff k R C.X

instance instIsClosedUnderIsomorphismsIsRightFlatCoringProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (isRightFlatCoringProp k R).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hC :=
    (isRightFlatCoringProp_iff k R _).mpr <| (isRightFlatBimodProp_iff k R _).mp <|
      (isRightFlatBimodProp k R).prop_of_iso ((CoringCat.forgetToBimod k R).mapIso e)
        ((isRightFlatCoringProp_iff k R _).mp hC)

/-- The full subcategory $R_k\text{-Corings}_{\mathsf{rfl}}$ of right `R`-module flat
`R`-corings over `k`. -/
abbrev RightFlatCoringCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :=
  (isRightFlatCoringProp k R).FullSubcategory

namespace RightFlatCoringCat

section
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- Construct an object of `RightFlatCoringCat k R` from a right-flat coring. -/
@[expose] def mk (C : CoringCat k R)
    (hC : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X)) :
    RightFlatCoringCat k R :=
  ⟨C, (isRightFlatCoringProp_iff k R C).mpr hC⟩

theorem mk_def (C : CoringCat k R)
    (hC : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X)) :
    RightFlatCoringCat.mk C hC = ⟨C, (isRightFlatCoringProp_iff k R C).mpr hC⟩ := rfl

@[simp] theorem mk_obj (C : CoringCat k R)
    (hC : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X)) :
    (RightFlatCoringCat.mk C hC).obj = C := rfl

/-- Every object `C : RightFlatCoringCat k R` is flat as a right `R`-module. -/
theorem isRightFlat (C : RightFlatCoringCat k R) :
    Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.obj.X) :=
  (isRightFlatCoringProp_iff k R C.obj).mp C.property
end

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The full inclusion $R_k\text{-Corings}_{\mathsf{rfl}} \hookrightarrow R_k\text{-Corings}$. -/
@[expose] noncomputable def forgetToCoring : RightFlatCoringCat k R ⥤ CoringCat k R :=
  (isRightFlatCoringProp k R).ι

theorem forgetToCoring_def : forgetToCoring k R = (isRightFlatCoringProp k R).ι := rfl
@[simp] theorem forgetToCoring_obj (C : RightFlatCoringCat k R) :
    (forgetToCoring k R).obj C = C.obj := rfl
@[simp] theorem forgetToCoring_map {C D : RightFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToCoring k R).map f = f.hom := rfl
instance : (forgetToCoring k R).Full := ObjectProperty.full_ι _
instance : (forgetToCoring k R).Faithful := ObjectProperty.faithful_ι _
instance : (forgetToCoring k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToCoring k R)

/-- The forgetful functor $R_k\text{-Corings}_{\mathsf{rfl}} \to R_k\text{-Bimod-}_kR$. -/
@[expose] noncomputable def forgetToBimod : RightFlatCoringCat k R ⥤ BimodCat k R :=
  forgetToCoring k R ⋙ CoringCat.forgetToBimod k R

theorem forgetToBimod_def :
    forgetToBimod k R = forgetToCoring k R ⋙ CoringCat.forgetToBimod k R := rfl
@[simp] theorem forgetToBimod_obj (C : RightFlatCoringCat k R) :
    (forgetToBimod k R).obj C = C.obj.X := rfl
@[simp] theorem forgetToBimod_map {C D : RightFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToBimod k R).map f = f.hom.hom := rfl
instance : (forgetToBimod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToBimod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

/-- The forgetful functor $R_k\text{-Corings}_{\mathsf{rfl}} \to
R_k\text{-Bimod}_{\mathsf{rfl}}\text{-}_kR$. -/
@[expose] noncomputable def forgetToRightFlatBimod :
    RightFlatCoringCat k R ⥤ RightFlatBimodCat k R :=
  (isRightFlatBimodProp k R).lift (forgetToBimod k R) fun C ↦
    (isRightFlatBimodProp_iff k R _).mpr ((isRightFlatCoringProp_iff k R C.obj).mp C.property)

theorem forgetToRightFlatBimod_def :
    forgetToRightFlatBimod k R = (isRightFlatBimodProp k R).lift (forgetToBimod k R) (fun C ↦
      (isRightFlatBimodProp_iff k R _).mpr ((isRightFlatCoringProp_iff k R C.obj).mp C.property)) :=
  rfl
@[simp] theorem forgetToRightFlatBimod_obj_obj (C : RightFlatCoringCat k R) :
    ((forgetToRightFlatBimod k R).obj C).obj = C.obj.X := rfl
@[simp] theorem forgetToRightFlatBimod_map_hom {C D : RightFlatCoringCat k R} (f : C ⟶ D) :
    ((forgetToRightFlatBimod k R).map f).hom = f.hom.hom := rfl
instance : (forgetToRightFlatBimod k R).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (Comon.Hom.ext (congrArg (fun g ↦ g.hom) h))
instance : (forgetToRightFlatBimod k R).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso ((forgetToBimod k R).map f) :=
      (RightFlatBimodCat.forgetToBimod k R).map_isIso ((forgetToRightFlatBimod k R).map f)
    exact isIso_of_reflects_iso f (forgetToBimod k R)

/-- The forgetful functor $R_k\text{-Corings}_{\mathsf{rfl}} \to
(R \otimes_k R^{\mathrm{op}})\text{-Mod}$. -/
@[expose] noncomputable def forgetToEnvelopingMod :
    RightFlatCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R := rfl
@[simp] theorem forgetToEnvelopingMod_obj (C : RightFlatCoringCat k R) :
    (forgetToEnvelopingMod k R).obj C = (BimodCat.forgetToEnvelopingMod k R).obj C.obj.X := rfl
@[simp] theorem forgetToEnvelopingMod_map {C D : RightFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToEnvelopingMod k R).map f = (BimodCat.forgetToEnvelopingMod k R).map f.hom.hom := rfl
instance : (forgetToEnvelopingMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

end RightFlatCoringCat

/-- The object property on `CoringCat k R` of being flat both as a left `R`-module and as a
right `R`-module. -/
@[expose] def isLeftRightFlatCoringProp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ObjectProperty (CoringCat k R) :=
  fun C ↦ isLeftRightFlatBimodProp k R ((CoringCat.forgetToBimod k R).obj C)

theorem isLeftRightFlatCoringProp_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isLeftRightFlatCoringProp k R =
      fun C : CoringCat k R ↦
        isLeftRightFlatBimodProp k R ((CoringCat.forgetToBimod k R).obj C) := rfl

@[simp] theorem isLeftRightFlatCoringProp_iff (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (C : CoringCat k R) :
    isLeftRightFlatCoringProp k R C ↔
      Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj C.X) ∧
        Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X) :=
  isLeftRightFlatBimodProp_iff k R C.X

instance instIsClosedUnderIsomorphismsIsLeftRightFlatCoringProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (isLeftRightFlatCoringProp k R).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hC :=
    (isLeftRightFlatCoringProp_iff k R _).mpr <| (isLeftRightFlatBimodProp_iff k R _).mp <|
      (isLeftRightFlatBimodProp k R).prop_of_iso ((CoringCat.forgetToBimod k R).mapIso e)
        ((isLeftRightFlatCoringProp_iff k R _).mp hC)

/-- The full subcategory $R_k\text{-Corings}_{\mathsf{lrfl}}$ of left and right `R`-module flat
`R`-corings over `k`. -/
abbrev LeftRightFlatCoringCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :=
  (isLeftRightFlatCoringProp k R).FullSubcategory

namespace LeftRightFlatCoringCat

section
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- Construct an object of `LeftRightFlatCoringCat k R` from a two-sided flat coring. -/
@[expose] def mk (C : CoringCat k R)
    (hL : Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj C.X))
    (hR : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X)) :
    LeftRightFlatCoringCat k R :=
  ⟨C, (isLeftRightFlatCoringProp_iff k R C).mpr ⟨hL, hR⟩⟩

theorem mk_def (C : CoringCat k R)
    (hL : Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj C.X))
    (hR : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X)) :
    LeftRightFlatCoringCat.mk C hL hR =
      ⟨C, (isLeftRightFlatCoringProp_iff k R C).mpr ⟨hL, hR⟩⟩ := rfl

@[simp] theorem mk_obj (C : CoringCat k R)
    (hL : Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj C.X))
    (hR : Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.X)) :
    (LeftRightFlatCoringCat.mk C hL hR).obj = C := rfl

/-- Every object `C : LeftRightFlatCoringCat k R` is flat as a left `R`-module. -/
theorem isLeftFlat (C : LeftRightFlatCoringCat k R) :
    Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj C.obj.X) :=
  ((isLeftRightFlatCoringProp_iff k R C.obj).mp C.property).1

/-- Every object `C : LeftRightFlatCoringCat k R` is flat as a right `R`-module. -/
theorem isRightFlat (C : LeftRightFlatCoringCat k R) :
    Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj C.obj.X) :=
  ((isLeftRightFlatCoringProp_iff k R C.obj).mp C.property).2
end

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The full inclusion $R_k\text{-Corings}_{\mathsf{lrfl}} \hookrightarrow
R_k\text{-Corings}_{\mathsf{rfl}}$. -/
@[expose] noncomputable def forgetToRightFlatCoring :
    LeftRightFlatCoringCat k R ⥤ RightFlatCoringCat k R :=
  ObjectProperty.ιOfLE fun _ h ↦
    (isRightFlatCoringProp_iff k R _).mpr ((isLeftRightFlatCoringProp_iff k R _).mp h).2

theorem forgetToRightFlatCoring_def :
    forgetToRightFlatCoring k R = ObjectProperty.ιOfLE (fun _ h ↦
      (isRightFlatCoringProp_iff k R _).mpr ((isLeftRightFlatCoringProp_iff k R _).mp h).2) :=
  rfl
@[simp] theorem forgetToRightFlatCoring_obj_obj (C : LeftRightFlatCoringCat k R) :
    ((forgetToRightFlatCoring k R).obj C).obj = C.obj := rfl
@[simp] theorem forgetToRightFlatCoring_map_hom {C D : LeftRightFlatCoringCat k R}
    (f : C ⟶ D) : ((forgetToRightFlatCoring k R).map f).hom = f.hom := rfl
instance : (forgetToRightFlatCoring k R).Full := ObjectProperty.full_ιOfLE _
instance : (forgetToRightFlatCoring k R).Faithful := ObjectProperty.faithful_ιOfLE _
instance : (forgetToRightFlatCoring k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToRightFlatCoring k R)

/-- The full inclusion $R_k\text{-Corings}_{\mathsf{lrfl}} \hookrightarrow
R_k\text{-Corings}$. -/
@[expose] noncomputable def forgetToCoring : LeftRightFlatCoringCat k R ⥤ CoringCat k R :=
  (isLeftRightFlatCoringProp k R).ι

theorem forgetToCoring_def : forgetToCoring k R = (isLeftRightFlatCoringProp k R).ι := rfl
@[simp] theorem forgetToCoring_obj (C : LeftRightFlatCoringCat k R) :
    (forgetToCoring k R).obj C = C.obj := rfl
@[simp] theorem forgetToCoring_map {C D : LeftRightFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToCoring k R).map f = f.hom := rfl
instance : (forgetToCoring k R).Full := ObjectProperty.full_ι _
instance : (forgetToCoring k R).Faithful := ObjectProperty.faithful_ι _
instance : (forgetToCoring k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToCoring k R)

/-- The forgetful functor $R_k\text{-Corings}_{\mathsf{lrfl}} \to R_k\text{-Bimod-}_kR$. -/
@[expose] noncomputable def forgetToBimod : LeftRightFlatCoringCat k R ⥤ BimodCat k R :=
  forgetToCoring k R ⋙ CoringCat.forgetToBimod k R

theorem forgetToBimod_def :
    forgetToBimod k R = forgetToCoring k R ⋙ CoringCat.forgetToBimod k R := rfl
@[simp] theorem forgetToBimod_obj (C : LeftRightFlatCoringCat k R) :
    (forgetToBimod k R).obj C = C.obj.X := rfl
@[simp] theorem forgetToBimod_map {C D : LeftRightFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToBimod k R).map f = f.hom.hom := rfl
instance : (forgetToBimod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToBimod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

/-- The forgetful functor $R_k\text{-Corings}_{\mathsf{lrfl}} \to
R_k\text{-}_{fl}\text{Bimod}_{\mathsf{fl}}\text{-}_kR$. -/
@[expose] noncomputable def forgetToLeftRightFlatBimod :
    LeftRightFlatCoringCat k R ⥤ LeftRightFlatBimodCat k R :=
  (isLeftRightFlatBimodProp k R).lift (forgetToBimod k R) fun C ↦
    (isLeftRightFlatBimodProp_iff k R _).mpr
      ((isLeftRightFlatCoringProp_iff k R C.obj).mp C.property)

theorem forgetToLeftRightFlatBimod_def :
    forgetToLeftRightFlatBimod k R = (isLeftRightFlatBimodProp k R).lift (forgetToBimod k R)
      (fun C ↦ (isLeftRightFlatBimodProp_iff k R _).mpr
        ((isLeftRightFlatCoringProp_iff k R C.obj).mp C.property)) := rfl
@[simp] theorem forgetToLeftRightFlatBimod_obj_obj (C : LeftRightFlatCoringCat k R) :
    ((forgetToLeftRightFlatBimod k R).obj C).obj = C.obj.X := rfl
@[simp] theorem forgetToLeftRightFlatBimod_map_hom {C D : LeftRightFlatCoringCat k R}
    (f : C ⟶ D) : ((forgetToLeftRightFlatBimod k R).map f).hom = f.hom.hom := rfl
instance : (forgetToLeftRightFlatBimod k R).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (Comon.Hom.ext (congrArg (fun g ↦ g.hom) h))
instance : (forgetToLeftRightFlatBimod k R).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso ((forgetToBimod k R).map f) :=
      (LeftRightFlatBimodCat.forgetToBimod k R).map_isIso
        ((forgetToLeftRightFlatBimod k R).map f)
    exact isIso_of_reflects_iso f (forgetToBimod k R)

/-- The forgetful functor $R_k\text{-Corings}_{\mathsf{lrfl}} \to
(R \otimes_k R^{\mathrm{op}})\text{-Mod}$. -/
@[expose] noncomputable def forgetToEnvelopingMod :
    LeftRightFlatCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R := rfl
@[simp] theorem forgetToEnvelopingMod_obj (C : LeftRightFlatCoringCat k R) :
    (forgetToEnvelopingMod k R).obj C = (BimodCat.forgetToEnvelopingMod k R).obj C.obj.X := rfl
@[simp] theorem forgetToEnvelopingMod_map {C D : LeftRightFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToEnvelopingMod k R).map f = (BimodCat.forgetToEnvelopingMod k R).map f.hom.hom := rfl
instance : (forgetToEnvelopingMod k R).Faithful := Functor.Faithful.comp _ _
instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms := reflectsIsomorphisms_comp _ _

end LeftRightFlatCoringCat

end FlatCoringCats

end Papers.arxiv_2401_02928
