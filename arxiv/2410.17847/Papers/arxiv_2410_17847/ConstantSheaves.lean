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

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Papers.arxiv_2410_17847.Sheafification

/-!
# Constant Sheaves and Reflection Under Forgetful Functors

This module formalizes Section 3 (`3-constant.tex`, lines 1–66) of Dagur Asgeirsson, *"A formal
characterization of discrete condensed objects"* (`arXiv:2410.17847v1`).

Given a site `(C, J)` and a category `D` with weak sheafification with respect to `J`, we treat
the constant sheaf object `constantSheafObj J D X`, construct the constant presheaf and constant
sheaf adjunctions `constantPresheafAdjunction` and `constantSheafAdjunction` when `C` has a
terminal object `T`, characterize constant sheaves as the essential image of `constantSheaf J D`,
and deduce via `mem_essImage_iff_isIso_counit_app` that when `constantSheaf J D` is fully faithful
a sheaf `F` is constant if and only if the counit component at `F` is an isomorphism. For a
functor `U : D ⥤ B` that has sheaf composition and preserves sheafification, we construct the
commutation isomorphism `constantSheafComposeIso` from `preservesSheafificationNatIso` and
`Functor.constComp`, prove the commutative counit triangle `constantSheafAdj_counit_triangle`
directly by precomposing with the sheafification unit, and establish
`isConstant_iff_sheafCompose_of_reflectsIsomorphisms` assuming `[U.ReflectsIsomorphisms]`.

We also construct an explicit counterexample
`not_isConstant_of_sheafCompose_without_reflectsIsomorphisms` on `(Fin 2, ⊥)` valued in `Type`
showing that Proposition 3.6 fails as stated in the source paper when the hypothesis
`[U.ReflectsIsomorphisms]` is omitted.

All proofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2410.17847».constantSheafObj`: notation for `(constantSheaf J D).obj X`.
* `Papers.«arxiv-2410.17847».constantPresheafAdjunction` and
  `Papers.«arxiv-2410.17847».constantSheafAdjunction`: explicit constant presheaf and constant
  sheaf adjunctions for a terminal object `T : C`.
* `Papers.«arxiv-2410.17847».isConstantSheaf_iff_exists_iso` and
  `Papers.«arxiv-2410.17847».isConstantSheaf_iff_essImage`: essential-image characterizations of
  constant sheaves.
* `Papers.«arxiv-2410.17847».isConstant_iff_isIso_constantSheafAdj_counit`: characterization of
  constant sheaves via invertibility of the constant sheaf adjunction counit.
* `Papers.«arxiv-2410.17847».constantSheafComposeIso` and
  `Papers.«arxiv-2410.17847».constantSheafAdj_counit_triangle`: commutation isomorphism between
  `constantSheaf` and `sheafCompose` and its commutative counit triangle.
* `Papers.«arxiv-2410.17847».isConstant_iff_sheafCompose_of_reflectsIsomorphisms`: reflection and
  preservation of constancy under `sheafCompose J U` when `U` reflects isomorphisms.
* `Papers.«arxiv-2410.17847».not_isConstant_of_sheafCompose_without_reflectsIsomorphisms`:
  genuine-carrier counterexample showing the necessity of `[U.ReflectsIsomorphisms]`.

## Source correspondence

* `3-constant.tex`:
  * Unlabelled notation (lines 1–3) ↔ `constantSheafObj`, `constantSheafObj_def`
  * Construction 3.2 (`const:constantSheafAdj`, lines 5–9) ↔ `constantPresheafAdjunction`,
    `constantSheafAdjunction`, `constantPresheafAdjunction_eq`, `constantSheafAdjunction_eq`
  * Definition 3.3 (`def:discreteSheaf`, lines 11–13) ↔ `isConstantSheaf_iff_exists_iso`,
    `isConstantSheaf_iff_essImage`
  * Proposition 3.4 (`prop:isDiscrete_iff_mem_essImage`, lines 15–20) ↔
    `isConstant_iff_isIso_constantSheafAdj_counit`
  * Lemma 3.5 (`lemma:constantSheafAdj_counit_w`, lines 24–54) ↔ `constantSheafComposeIso`,
    `constantSheafComposeIso_eq`, `constantSheafAdj_counit_triangle`
  * Proposition 3.6 (`prop:isDiscrete_iff_forget`, lines 56–65) ↔
    `isConstant_iff_sheafCompose_of_reflectsIsomorphisms`
    (repaired with `[U.ReflectsIsomorphisms]`)

## Formalization notes

* `prop:isDiscrete_iff_forget` (`3-constant.tex:56-65`) omits the hypothesis that `U : D ⥤ B`
  reflects isomorphisms (`[U.ReflectsIsomorphisms]`). The proof in line 64 invokes
  `prop:reflectsIso_etc` (`2c-sheafification.tex:17-24`), whose conclusion that `F_U` reflects
  isomorphisms explicitly requires `U` to reflect isomorphisms. Without
  `[U.ReflectsIsomorphisms]`, the equivalence is false
  (`not_isConstant_of_sheafCompose_without_reflectsIsomorphisms`).
-/

public section

namespace Papers.arxiv_2410_17847

open CategoryTheory Limits Functor GrothendieckTopology Opposite Sheaf

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Notation and the constant sheaf adjunction -/

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
variable (D : Type u₂) [Category.{v₂} D]

/-- Notation for the constant `J`-sheaf at an object `X : D`, defined as
`(constantSheaf J D).obj X`, the sheafification of `(Functor.const Cᵒᵖ).obj X`. -/
@[expose] noncomputable def constantSheafObj [HasWeakSheafify J D] (X : D) : Sheaf J D :=
  (constantSheaf J D).obj X

/-- Defining equation of `constantSheafObj` as the sheafification of the constant presheaf. -/
theorem constantSheafObj_def [HasWeakSheafify J D] (X : D) :
    constantSheafObj J D X = (presheafToSheaf J D).obj ((Functor.const Cᵒᵖ).obj X) :=
  rfl

/-- Characterization of `constantSheafObj` as `(constantSheaf J D).obj X`. -/
theorem constantSheafObj_eq [HasWeakSheafify J D] (X : D) :
    constantSheafObj J D X = (constantSheaf J D).obj X :=
  rfl

/-- Given a terminal object `T : C` witnessed by `hT : IsTerminal T`, the constant presheaf
functor `Functor.const Cᵒᵖ : D ⥤ (Cᵒᵖ ⥤ D)` is left adjoint to evaluation at `op T`. -/
@[expose] noncomputable def constantPresheafAdjunction {T : C} (hT : IsTerminal T) :
    Functor.const Cᵒᵖ ⊣ (evaluation Cᵒᵖ D).obj (op T) where
  unit := (Functor.constCompEvaluationObj D (op T)).hom
  counit :=
    { app := fun F =>
        { app := fun ⟨Y⟩ => F.map (hT.from Y).op
          naturality := fun ⟨X⟩ ⟨Y⟩ f => by
            dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.id_obj,
              Functor.const_obj_map]
            rw [Category.id_comp, ← f.op_unop, ← F.map_comp, ← op_comp,
              hT.hom_ext (f.unop ≫ hT.from X)] }
      naturality := fun {F G} η => by
        ext ⟨Y⟩
        dsimp only [Functor.comp_obj, Functor.const_obj_obj, Functor.id_obj,
          Functor.comp_map, Functor.id_map]
        exact (η.naturality (hT.from Y).op).symm }
  left_triangle_components X := by
    ext ⟨Y⟩
    dsimp only [NatTrans.comp_app, Functor.id_obj, Functor.comp_obj, Functor.const_obj_obj,
      Functor.constCompEvaluationObj_hom_app]
    simp
  right_triangle_components F := by
    dsimp only [Functor.comp_obj, evaluation_obj_obj, evaluation_obj_map,
      Functor.constCompEvaluationObj_hom_app]
    rw [Category.id_comp, hT.hom_ext (hT.from T) (𝟙 T), op_id]
    exact F.map_id (op T)

/-- Unapplied characterization of the unit and counit of `constantPresheafAdjunction`. -/
theorem constantPresheafAdjunction_def {T : C} (hT : IsTerminal T) :
    (constantPresheafAdjunction D hT).unit = (Functor.constCompEvaluationObj D (op T)).hom ∧
      ∀ (F : Cᵒᵖ ⥤ D) (Y : Cᵒᵖ),
        ((constantPresheafAdjunction D hT).counit.app F).app Y = F.map (hT.from Y.unop).op :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Agreement of `constantPresheafAdjunction` with `CategoryTheory.constantPresheafAdj`. -/
theorem constantPresheafAdjunction_eq {T : C} (hT : IsTerminal T) :
    constantPresheafAdjunction D hT = CategoryTheory.constantPresheafAdj D hT :=
  rfl

/-- Evaluating the unit of `constantPresheafAdjunction` at `X : D` yields the identity. -/
@[simp]
theorem constantPresheafAdjunction_unit_app {T : C} (hT : IsTerminal T) (X : D) :
    (constantPresheafAdjunction D hT).unit.app X = 𝟙 X :=
  rfl

/-- Evaluating the counit of `constantPresheafAdjunction` at presheaf `F` and `Y : Cᵒᵖ` yields
`F.map (hT.from Y.unop).op`. -/
@[simp]
theorem constantPresheafAdjunction_counit_app_app {T : C} (hT : IsTerminal T)
    (F : Cᵒᵖ ⥤ D) (Y : Cᵒᵖ) :
    ((constantPresheafAdjunction D hT).counit.app F).app Y = F.map (hT.from Y.unop).op :=
  rfl

/-- The constant sheaf adjunction `constantSheaf J D ⊣ (sheafSections J D).obj (op T)`, obtained
by composing `constantPresheafAdjunction D hT` with `sheafificationAdjunction J D`. -/
@[expose] noncomputable def constantSheafAdjunction [HasWeakSheafify J D]
    {T : C} (hT : IsTerminal T) :
    constantSheaf J D ⊣ (sheafSections J D).obj (op T) :=
  (constantPresheafAdjunction D hT).comp (sheafificationAdjunction J D)

/-- Defining formula for `constantSheafAdjunction` as an adjunction composition. -/
theorem constantSheafAdjunction_def [HasWeakSheafify J D] {T : C} (hT : IsTerminal T) :
    constantSheafAdjunction J D hT =
      (constantPresheafAdjunction D hT).comp (sheafificationAdjunction J D) :=
  rfl

/-- Agreement of `constantSheafAdjunction` with Mathlib's `CategoryTheory.constantSheafAdj`. -/
theorem constantSheafAdjunction_eq [HasWeakSheafify J D] {T : C} (hT : IsTerminal T) :
    constantSheafAdjunction J D hT = CategoryTheory.constantSheafAdj J D hT :=
  rfl

/-- Component formula for the counit of `constantSheafAdjunction`. -/
@[simp]
theorem constantSheafAdjunction_counit_app [HasWeakSheafify J D] {T : C} (hT : IsTerminal T)
    (F : Sheaf J D) :
    (constantSheafAdjunction J D hT).counit.app F =
      (presheafToSheaf J D).map
        ((constantPresheafAdjunction D hT).counit.app ((sheafToPresheaf J D).obj F)) ≫
        (sheafificationAdjunction J D).counit.app F := by
  rw [constantSheafAdjunction_def, Adjunction.comp_counit_app]

end Adjunction

/-! ### Constant sheaves and the counit criterion -/

section ConstantSheaves

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
variable {D : Type u₂} [Category.{v₂} D] [HasWeakSheafify J D]

/-- A `J`-sheaf `F : Sheaf J D` is constant if and only if it lies in the essential image of the
constant sheaf functor `constantSheaf J D`. -/
theorem isConstantSheaf_iff_essImage (F : Sheaf J D) :
    F.IsConstant J ↔ (constantSheaf J D).essImage F :=
  ⟨fun h => h.mem_essImage, fun h => ⟨h⟩⟩

/-- A `J`-sheaf `F : Sheaf J D` is constant if and only if there exists an object `X : D` and an
isomorphism `(constantSheaf J D).obj X ≅ F`. -/
theorem isConstantSheaf_iff_exists_iso (F : Sheaf J D) :
    F.IsConstant J ↔ ∃ X : D, Nonempty ((constantSheaf J D).obj X ≅ F) :=
  isConstantSheaf_iff_essImage J F

/-- Suppose `C` has a terminal object `T` (`hT : IsTerminal T`) and the constant sheaf functor
`constantSheaf J D` is full and faithful. Then a sheaf `F : Sheaf J D` is constant if and only
if the counit component `(constantSheafAdjunction J D hT).counit.app F` is an isomorphism. -/
theorem isConstant_iff_isIso_constantSheafAdj_counit
    [(constantSheaf J D).Full] [(constantSheaf J D).Faithful]
    {T : C} (hT : IsTerminal T) (F : Sheaf J D) :
    F.IsConstant J ↔ IsIso ((constantSheafAdjunction J D hT).counit.app F) :=
  (isConstantSheaf_iff_essImage J F).trans
    (mem_essImage_iff_isIso_counit_app (constantSheafAdjunction J D hT) F)

end ConstantSheaves

/-! ### Commutation with sheaf composition and reflection of constancy -/

section Forget

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
variable {D : Type u₂} [Category.{v₂} D] {B : Type u₃} [Category.{v₃} B]
variable (U : D ⥤ B) [HasWeakSheafify J D] [HasWeakSheafify J B]
variable [J.PreservesSheafification U] [J.HasSheafCompose U]

/-- Natural isomorphism `constantSheaf J D ⋙ sheafCompose J U ≅ U ⋙ constantSheaf J B` built
from `preservesSheafificationNatIso J U` and the constant-presheaf commutation isomorphism
`Functor.compConstIso Cᵒᵖ U`. -/
@[expose] noncomputable def constantSheafComposeIso :
    constantSheaf J D ⋙ sheafCompose J U ≅ U ⋙ constantSheaf J B :=
  (Functor.isoWhiskerLeft (Functor.const Cᵒᵖ) (preservesSheafificationNatIso J U).symm) ≪≫
    Functor.isoWhiskerRight (Functor.compConstIso Cᵒᵖ U).symm (presheafToSheaf J B)

/-- Unapplied defining equation for `constantSheafComposeIso`. -/
theorem constantSheafComposeIso_def :
    constantSheafComposeIso J U =
      (Functor.isoWhiskerLeft (Functor.const Cᵒᵖ) (preservesSheafificationNatIso J U).symm) ≪≫
        Functor.isoWhiskerRight (Functor.compConstIso Cᵒᵖ U).symm (presheafToSheaf J B) :=
  rfl

/-- Component formula for the forward direction of `constantSheafComposeIso`. -/
@[simp]
theorem constantSheafComposeIso_hom_app (X : D) :
    (constantSheafComposeIso J U).hom.app X =
      (preservesSheafificationNatIso J U).inv.app ((Functor.const Cᵒᵖ).obj X) ≫
        (presheafToSheaf J B).map (Functor.constComp Cᵒᵖ X U).hom :=
  rfl

/-- Component formula for the inverse direction of `constantSheafComposeIso`. -/
@[simp]
theorem constantSheafComposeIso_inv_app (X : D) :
    (constantSheafComposeIso J U).inv.app X =
      (presheafToSheaf J B).map (Functor.constComp Cᵒᵖ X U).inv ≫
        (preservesSheafificationNatIso J U).hom.app ((Functor.const Cᵒᵖ).obj X) :=
  rfl

/-- Agreement of `constantSheafComposeIso` with `CategoryTheory.constantCommuteCompose`. -/
theorem constantSheafComposeIso_eq :
    constantSheafComposeIso J U = CategoryTheory.constantCommuteCompose J U := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply Sheaf.hom_ext
  dsimp only [constantSheafComposeIso_hom_app]
  rw [CategoryTheory.constantCommuteCompose_hom_app_hom]
  have hnat :
      (preservesSheafificationNatIso J U).inv =
        (CategoryTheory.sheafComposeNatIso J U
          (sheafificationAdjunction J D) (sheafificationAdjunction J B)).inv := by
    have hhom :
        (preservesSheafificationNatIso J U).hom =
          (CategoryTheory.sheafComposeNatIso J U
            (sheafificationAdjunction J D) (sheafificationAdjunction J B)).hom := by
      rw [preservesSheafificationNatIso_hom]
      exact preservesSheafificationNatTrans_eq_sheafComposeNatTrans J U
    have hiso :
        preservesSheafificationNatIso J U =
          CategoryTheory.sheafComposeNatIso J U
            (sheafificationAdjunction J D) (sheafificationAdjunction J B) :=
      Iso.ext hhom
    exact congrArg Iso.inv hiso
  rw [hnat]
  rfl

/-- Commutative counit triangle comparing the constant sheaf adjunction counits for `D` and `B`
along `constantSheafComposeIso J U` (matching the orientation in `3-constant.tex`). Proved
directly by precomposing with the sheafification unit and unfolding definitions. -/
theorem constantSheafAdj_counit_triangle {T : C} (hT : IsTerminal T) (F : Sheaf J D) :
    ((constantSheafComposeIso J U).inv.app (F.obj.obj (op T))) ≫
      (sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F) =
        (constantSheafAdjunction J B hT).counit.app ((sheafCompose J U).obj F) := by
  let P_D : Cᵒᵖ ⥤ D := (Functor.const Cᵒᵖ).obj (F.obj.obj (op T))
  let P_B : Cᵒᵖ ⥤ B := (Functor.const Cᵒᵖ).obj (U.obj (F.obj.obj (op T)))
  let adjD := sheafificationAdjunction J D
  let adjB := sheafificationAdjunction J B
  let cD : P_D ⟶ F.obj := (constantPresheafAdjunction D hT).counit.app F.obj
  let cB : P_B ⟶ ((sheafCompose J U).obj F).obj :=
    (constantPresheafAdjunction B hT).counit.app (((sheafCompose J U).obj F).obj)
  let fLHS : (presheafToSheaf J B).obj P_B ⟶ (sheafCompose J U).obj F :=
    ((constantSheafComposeIso J U).inv.app (F.obj.obj (op T))) ≫
      (sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F)
  let fRHS : (presheafToSheaf J B).obj P_B ⟶ (sheafCompose J U).obj F :=
    (constantSheafAdjunction J B hT).counit.app ((sheafCompose J U).obj F)
  change fLHS = fRHS
  apply (adjB.homEquiv P_B ((sheafCompose J U).obj F)).injective
  rw [adjB.homEquiv_unit, adjB.homEquiv_unit]
  have hLHS :
      adjB.unit.app P_B ≫ (sheafToPresheaf J B).map fLHS =
        (Functor.constComp Cᵒᵖ (F.obj.obj (op T)) U).inv ≫
          (whiskerRight cD U :
            P_D ⋙ U ⟶ (sheafToPresheaf J B).obj ((sheafCompose J U).obj F)) := by
    let g1 : (presheafToSheaf J B).obj P_B ⟶ (presheafToSheaf J B).obj (P_D ⋙ U) :=
      (presheafToSheaf J B).map (Functor.constComp Cᵒᵖ (F.obj.obj (op T)) U).inv
    let g2 : (presheafToSheaf J B).obj (P_D ⋙ U) ⟶
        (sheafCompose J U).obj ((constantSheaf J D).obj (F.obj.obj (op T))) :=
      (preservesSheafificationNatTrans J U).app P_D
    let g3 : (sheafCompose J U).obj ((constantSheaf J D).obj (F.obj.obj (op T))) ⟶
        (sheafCompose J U).obj F :=
      (sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F)
    let wU : P_D ⋙ U ⟶
        (sheafToPresheaf J B).obj
          ((sheafCompose J U).obj ((constantSheaf J D).obj (F.obj.obj (op T)))) :=
      whiskerRight (adjD.unit.app P_D) U
    let uD : P_D ⟶ ((constantSheaf J D).obj (F.obj.obj (op T))).obj := adjD.unit.app P_D
    have hfLHS : fLHS = (g1 ≫ g2) ≫ g3 := by
      dsimp only [fLHS, g1, g2, g3]
      rw [constantSheafComposeIso_inv_app, preservesSheafificationNatIso_hom_app]
    have hnatConst :
        adjB.unit.app P_B ≫ (sheafToPresheaf J B).map g1 =
          (Functor.constComp Cᵒᵖ (F.obj.obj (op T)) U).inv ≫ adjB.unit.app (P_D ⋙ U) :=
      (CategoryTheory.toSheafify_naturality J
        (Functor.constComp Cᵒᵖ (F.obj.obj (op T)) U).inv).symm
    have hfac : adjB.unit.app (P_D ⋙ U) ≫ (sheafToPresheaf J B).map g2 = wU :=
      preservesSheafificationNatTrans_app_fac J U P_D
    have hw :
        wU ≫ (sheafToPresheaf J B).map g3 =
          (whiskerRight cD U :
            P_D ⋙ U ⟶ (sheafToPresheaf J B).obj ((sheafCompose J U).obj F)) := by
      have hcomp :
          (sheafToPresheaf J B).map g3 =
            whiskerRight (((constantSheafAdjunction J D hT).counit.app F).hom) U := rfl
      have hwU : wU = whiskerRight uD U := rfl
      rw [hwU, hcomp]
      change whiskerRight uD U ≫
          whiskerRight (((constantSheafAdjunction J D hT).counit.app F).hom :
            ((constantSheaf J D).obj (F.obj.obj (op T))).obj ⟶ F.obj) U =
        whiskerRight cD U
      rw [← whiskerRight_comp]
      congr 1
      let d1 : (presheafToSheaf J D).obj P_D ⟶ (presheafToSheaf J D).obj F.obj :=
        (presheafToSheaf J D).map cD
      let d2 : (presheafToSheaf J D).obj F.obj ⟶ F := adjD.counit.app F
      have hd : (constantSheafAdjunction J D hT).counit.app F = d1 ≫ d2 :=
        constantSheafAdjunction_counit_app J D hT F
      have hnatD : adjD.unit.app P_D ≫ (sheafToPresheaf J D).map d1 = cD ≫ adjD.unit.app F.obj :=
        (CategoryTheory.toSheafify_naturality J cD).symm
      have htriD : adjD.unit.app F.obj ≫ (sheafToPresheaf J D).map d2 = 𝟙 F.obj :=
        adjD.right_triangle_components F
      calc uD ≫ ((constantSheafAdjunction J D hT).counit.app F).hom
          = adjD.unit.app P_D ≫
              ((sheafToPresheaf J D).map d1 ≫ (sheafToPresheaf J D).map d2) := by
            rw [hd]
            rfl
        _ = (adjD.unit.app P_D ≫ (sheafToPresheaf J D).map d1) ≫
              (sheafToPresheaf J D).map d2 := (Category.assoc _ _ _).symm
        _ = (cD ≫ adjD.unit.app F.obj) ≫ (sheafToPresheaf J D).map d2 := by rw [hnatD]
        _ = cD ≫ (adjD.unit.app F.obj ≫ (sheafToPresheaf J D).map d2) := Category.assoc _ _ _
        _ = cD ≫ 𝟙 F.obj := by rw [htriD]
        _ = cD := Category.comp_id cD
    rw [hfLHS, (sheafToPresheaf J B).map_comp, (sheafToPresheaf J B).map_comp,
      ← Category.assoc, ← Category.assoc, hnatConst,
      Category.assoc ((Functor.constComp Cᵒᵖ (F.obj.obj (op T)) U).inv),
      hfac, Category.assoc]
    exact congrArg
      (fun k : P_D ⋙ U ⟶ (sheafToPresheaf J B).obj ((sheafCompose J U).obj F) =>
        (Functor.constComp Cᵒᵖ (F.obj.obj (op T)) U).inv ≫ k)
      hw
  have hRHS :
      adjB.unit.app P_B ≫ (sheafToPresheaf J B).map fRHS = cB := by
    let r1 : (presheafToSheaf J B).obj P_B ⟶
        (presheafToSheaf J B).obj (((sheafCompose J U).obj F).obj) :=
      (presheafToSheaf J B).map cB
    let r2 : (presheafToSheaf J B).obj (((sheafCompose J U).obj F).obj) ⟶
        (sheafCompose J U).obj F :=
      adjB.counit.app ((sheafCompose J U).obj F)
    have hfRHS : fRHS = r1 ≫ r2 :=
      constantSheafAdjunction_counit_app J B hT ((sheafCompose J U).obj F)
    have hnatB :
        adjB.unit.app P_B ≫ (sheafToPresheaf J B).map r1 =
          cB ≫ adjB.unit.app (((sheafCompose J U).obj F).obj) :=
      (CategoryTheory.toSheafify_naturality J cB).symm
    have htriB :
        adjB.unit.app (((sheafCompose J U).obj F).obj) ≫ (sheafToPresheaf J B).map r2 =
          𝟙 (((sheafCompose J U).obj F).obj) :=
      adjB.right_triangle_components ((sheafCompose J U).obj F)
    calc adjB.unit.app P_B ≫ (sheafToPresheaf J B).map fRHS
        = adjB.unit.app P_B ≫ ((sheafToPresheaf J B).map r1 ≫ (sheafToPresheaf J B).map r2) := by
          rw [hfRHS, (sheafToPresheaf J B).map_comp]
      _ = (adjB.unit.app P_B ≫ (sheafToPresheaf J B).map r1) ≫
            (sheafToPresheaf J B).map r2 := (Category.assoc _ _ _).symm
      _ = (cB ≫ adjB.unit.app (((sheafCompose J U).obj F).obj)) ≫
            (sheafToPresheaf J B).map r2 := by
          rw [hnatB]
      _ = cB ≫ (adjB.unit.app (((sheafCompose J U).obj F).obj) ≫
            (sheafToPresheaf J B).map r2) := Category.assoc _ _ _
      _ = cB ≫ 𝟙 (((sheafCompose J U).obj F).obj) := by rw [htriB]
      _ = cB := Category.comp_id cB
  rw [hLHS, hRHS]
  ext ⟨Y⟩
  dsimp only [NatTrans.comp_app, whiskerRight_app, cD, cB,
    constantPresheafAdjunction_counit_app_app, sheafCompose_obj_val, Functor.comp_map]
  rw [Functor.constComp_inv_app, Category.id_comp]

/-- Variant of `constantSheafAdj_counit_triangle` with the isomorphism component on the
right-hand functor side (matching `CategoryTheory.constantSheafAdj_counit_w`). -/
theorem constantSheafAdj_counit_triangle_hom {T : C} (hT : IsTerminal T) (F : Sheaf J D) :
    ((constantSheafComposeIso J U).hom.app (F.obj.obj (op T))) ≫
      (constantSheafAdjunction J B hT).counit.app ((sheafCompose J U).obj F) =
        (sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F) := by
  have htri := constantSheafAdj_counit_triangle J U hT F
  rw [← htri, ← Category.assoc]
  have hid :
      ((constantSheafComposeIso J U).hom.app (F.obj.obj (op T))) ≫
        ((constantSheafComposeIso J U).inv.app (F.obj.obj (op T))) =
        𝟙 ((sheafCompose J U).obj ((constantSheaf J D).obj (F.obj.obj (op T)))) :=
    ((constantSheafComposeIso J U).app (F.obj.obj (op T))).hom_inv_id
  dsimp only [Functor.comp_obj] at hid ⊢
  rw [hid, Category.id_comp]

/-- If `U : D ⥤ B` preserves sheafification, has sheaf composition, and reflects isomorphisms,
and if `constantSheaf J D` and `constantSheaf J B` are fully faithful while `C` has a terminal
object `T`, then a `J`-sheaf `F : Sheaf J D` is constant if and only if `(sheafCompose J U).obj F`
is constant. -/
theorem isConstant_iff_sheafCompose_of_reflectsIsomorphisms
    [U.ReflectsIsomorphisms] [(constantSheaf J D).Full] [(constantSheaf J D).Faithful]
    [(constantSheaf J B).Full] [(constantSheaf J B).Faithful]
    {T : C} (hT : IsTerminal T) (F : Sheaf J D) :
    F.IsConstant J ↔ ((sheafCompose J U).obj F).IsConstant J := by
  rw [isConstant_iff_isIso_constantSheafAdj_counit J hT F,
    isConstant_iff_isIso_constantSheafAdj_counit J hT ((sheafCompose J U).obj F)]
  have htri :
      (constantSheafAdjunction J B hT).counit.app ((sheafCompose J U).obj F) =
        ((constantSheafComposeIso J U).inv.app (F.obj.obj (op T))) ≫
          (sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F) :=
    (constantSheafAdj_counit_triangle J U hT F).symm
  let eInv : (constantSheaf J B).obj (U.obj (F.obj.obj (op T))) ⟶
      (sheafCompose J U).obj ((constantSheaf J D).obj (F.obj.obj (op T))) :=
    (constantSheafComposeIso J U).inv.app (F.obj.obj (op T))
  have heInv : IsIso eInv :=
    inferInstanceAs (IsIso (((constantSheafComposeIso J U).app (F.obj.obj (op T))).inv))
  have hcomp :
      IsIso ((constantSheafAdjunction J B hT).counit.app ((sheafCompose J U).obj F)) ↔
        IsIso ((sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F)) := by
    rw [htri]
    change IsIso (eInv ≫
      (sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F)) ↔ _
    constructor
    · intro h
      exact IsIso.of_isIso_comp_left eInv
        ((sheafCompose J U).map ((constantSheafAdjunction J D hT).counit.app F))
    · intro h
      exact IsIso.comp_isIso
  rw [hcomp]
  have hRefl : (sheafCompose J U).ReflectsIsomorphisms := sheafCompose_reflectsIsomorphisms J U
  exact ⟨fun _ => Functor.map_isIso (sheafCompose J U) _,
    fun _ => isIso_of_reflects_iso _ (sheafCompose J U)⟩

end Forget

/-! ### Counterexample without `[U.ReflectsIsomorphisms]` -/

section ErrataCounterexample

/-- Presheaf on `Fin 2` sending `op 0` to `Bool` and `op 1` to `PUnit`, with restriction
`op 1 ⟶ op 0` taking `PUnit.unit` to `true`. -/
@[expose] def counterexamplePresheaf : (Fin 2)ᵒᵖ ⥤ Type where
  obj i := match i.unop with
    | ⟨0, _⟩ => Bool
    | ⟨1, _⟩ => PUnit
  map {i j} f :=
    match hi : i.unop, hj : j.unop with
    | ⟨0, _⟩, ⟨0, _⟩ => 𝟙 Bool
    | ⟨0, _⟩, ⟨1, _⟩ => False.elim (by
        have hle : j.unop ≤ i.unop := leOfHom f.unop
        rw [hi, hj] at hle
        exact Nat.not_succ_le_zero 0 hle)
    | ⟨1, _⟩, ⟨0, _⟩ => TypeCat.ofHom fun _ => true
    | ⟨1, _⟩, ⟨1, _⟩ => 𝟙 PUnit
  map_id i := by
    rcases i with ⟨⟨i, hi⟩⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  map_comp {x y z} f g := by
    rcases x with ⟨⟨x, hx⟩⟩
    rcases y with ⟨⟨y, hy⟩⟩
    rcases z with ⟨⟨z, hz⟩⟩
    match x, hx, y, hy, z, hz with
    | 0, _, 0, _, 0, _ => rfl
    | 0, _, 0, _, 1, _ =>
        exact False.elim (Nat.not_succ_le_zero 0 (leOfHom g.unop))
    | 0, _, 1, _, 0, _ =>
        exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f.unop))
    | 0, _, 1, _, 1, _ =>
        exact False.elim (Nat.not_succ_le_zero 0 (leOfHom f.unop))
    | 1, _, 0, _, 0, _ => rfl
    | 1, _, 0, _, 1, _ =>
        exact False.elim (Nat.not_succ_le_zero 0 (leOfHom g.unop))
    | 1, _, 1, _, 0, _ => rfl
    | 1, _, 1, _, 1, _ => rfl

/-- Defining formula for `counterexamplePresheaf` on objects. -/
theorem counterexamplePresheaf_def (i : (Fin 2)ᵒᵖ) :
    counterexamplePresheaf.obj i =
      (match i.unop with
      | ⟨0, _⟩ => Bool
      | ⟨1, _⟩ => PUnit) :=
  rfl

/-- Value of `counterexamplePresheaf` at `op 0`. -/
@[simp]
theorem counterexamplePresheaf_obj_zero : counterexamplePresheaf.obj (op 0) = Bool :=
  rfl

/-- Value of `counterexamplePresheaf` at `op 1`. -/
@[simp]
theorem counterexamplePresheaf_obj_one : counterexamplePresheaf.obj (op 1) = PUnit :=
  rfl

/-- `counterexamplePresheaf` regarded as a sheaf for the bottom Grothendieck topology `⊥` on
`Fin 2`. -/
@[expose] def counterexampleSheaf : Sheaf (⊥ : GrothendieckTopology (Fin 2)) Type where
  obj := counterexamplePresheaf
  property := Presheaf.isSheaf_bot counterexamplePresheaf

/-- Defining equation for the underlying presheaf of `counterexampleSheaf`. -/
theorem counterexampleSheaf_def : counterexampleSheaf.obj = counterexamplePresheaf :=
  rfl

/-- Underlying presheaf of `counterexampleSheaf`. -/
@[simp]
theorem counterexampleSheaf_obj : counterexampleSheaf.obj = counterexamplePresheaf :=
  rfl

private def counterexample_isTerminal_one : IsTerminal (1 : Fin 2) :=
  isTerminalTop

/-- The constant functor `(Functor.const Type).obj PUnit` has sheaf composition for `⊥` on
`Fin 2`. -/
theorem counterexample_hasSheafCompose :
    (⊥ : GrothendieckTopology (Fin 2)).HasSheafCompose ((Functor.const Type).obj PUnit) :=
  ⟨fun P _ => Presheaf.isSheaf_bot (P ⋙ (Functor.const Type).obj PUnit)⟩

private theorem counterexample_preservesSheafification :
    (⊥ : GrothendieckTopology (Fin 2)).PreservesSheafification
      ((Functor.const (Type 0)).obj PUnit.{1}) := by
  rw [preservesSheafification_iff_isIso_map]
  intro P₁ P₂ φ hφ
  have h1 : IsIso (CategoryTheory.toSheafify (⊥ : GrothendieckTopology (Fin 2)) P₁) :=
    isIso_toSheafify _ (Presheaf.isSheaf_bot P₁)
  have h2 : IsIso (CategoryTheory.toSheafify (⊥ : GrothendieckTopology (Fin 2)) P₂) :=
    isIso_toSheafify _ (Presheaf.isSheaf_bot P₂)
  have hnat :
      φ ≫ CategoryTheory.toSheafify (⊥ : GrothendieckTopology (Fin 2)) P₂ =
        CategoryTheory.toSheafify (⊥ : GrothendieckTopology (Fin 2)) P₁ ≫
          (sheafToPresheaf (⊥ : GrothendieckTopology (Fin 2)) Type).map
            ((presheafToSheaf (⊥ : GrothendieckTopology (Fin 2)) Type).map φ) :=
    CategoryTheory.toSheafify_naturality _ φ
  have hcomp :
      IsIso (φ ≫ CategoryTheory.toSheafify (⊥ : GrothendieckTopology (Fin 2)) P₂) := by
    rw [hnat]
    infer_instance
  have hφIso : IsIso φ :=
    IsIso.of_isIso_comp_right φ (CategoryTheory.toSheafify (⊥ : GrothendieckTopology (Fin 2)) P₂)
  exact (presheafToSheaf (⊥ : GrothendieckTopology (Fin 2)) (Type 0)).map_isIso
    (whiskerRight φ ((Functor.const (Type 0)).obj PUnit.{1}))

private noncomputable def counterexampleCompIsoId :
    constantSheaf (⊥ : GrothendieckTopology (Fin 2)) Type ⋙
      (sheafSections (⊥ : GrothendieckTopology (Fin 2)) Type).obj (op (1 : Fin 2)) ≅
      𝟭 Type :=
  NatIso.ofComponents
    (fun X =>
      ((evaluation (Fin 2)ᵒᵖ Type).obj (op 1)).mapIso
        (CategoryTheory.isoSheafify (⊥ : GrothendieckTopology (Fin 2))
          (Presheaf.isSheaf_bot ((Functor.const (Fin 2)ᵒᵖ).obj X))).symm ≪≫
        (Functor.constCompEvaluationObj Type (op (1 : Fin 2))).app X)
    (fun {X Y} f => by
      have hnat :
          ((Functor.const (Fin 2)ᵒᵖ).map f) ≫
            (CategoryTheory.isoSheafify (⊥ : GrothendieckTopology (Fin 2))
              (Presheaf.isSheaf_bot ((Functor.const (Fin 2)ᵒᵖ).obj Y))).hom =
            (CategoryTheory.isoSheafify (⊥ : GrothendieckTopology (Fin 2))
              (Presheaf.isSheaf_bot ((Functor.const (Fin 2)ᵒᵖ).obj X))).hom ≫
              ((presheafToSheaf (⊥ : GrothendieckTopology (Fin 2)) Type).map
                ((Functor.const (Fin 2)ᵒᵖ).map f)).hom := by
        simpa only [CategoryTheory.isoSheafify_hom] using
          CategoryTheory.toSheafify_naturality (⊥ : GrothendieckTopology (Fin 2))
            ((Functor.const (Fin 2)ᵒᵖ).map f)
      have hnatInv :
          ((presheafToSheaf (⊥ : GrothendieckTopology (Fin 2)) Type).map
            ((Functor.const (Fin 2)ᵒᵖ).map f)).hom ≫
            (CategoryTheory.isoSheafify (⊥ : GrothendieckTopology (Fin 2))
              (Presheaf.isSheaf_bot ((Functor.const (Fin 2)ᵒᵖ).obj Y))).inv =
            (CategoryTheory.isoSheafify (⊥ : GrothendieckTopology (Fin 2))
              (Presheaf.isSheaf_bot ((Functor.const (Fin 2)ᵒᵖ).obj X))).inv ≫
              (Functor.const (Fin 2)ᵒᵖ).map f := by
        rw [Iso.comp_inv_eq, Category.assoc, hnat, Iso.inv_hom_id_assoc]
      have hcomp := congrArg (fun α => α.app (op (1 : Fin 2))) hnatInv
      dsimp only [NatTrans.comp_app, Functor.const_obj_map] at hcomp
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        constantSheaf, sheafSections, evaluation_obj_obj,
        evaluation_obj_map, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Functor.constCompEvaluationObj_hom_app, Iso.refl_hom, Category.comp_id]
      exact hcomp)

private theorem counterexample_full_constantSheaf :
    (constantSheaf (⊥ : GrothendieckTopology (Fin 2)) Type).Full :=
  full_of_compIsoId
    (constantSheafAdjunction (⊥ : GrothendieckTopology (Fin 2)) Type
      counterexample_isTerminal_one)
    counterexampleCompIsoId

private theorem counterexample_faithful_constantSheaf :
    (constantSheaf (⊥ : GrothendieckTopology (Fin 2)) Type).Faithful :=
  faithful_of_compIsoId
    (constantSheafAdjunction (⊥ : GrothendieckTopology (Fin 2)) Type
      counterexample_isTerminal_one)
    counterexampleCompIsoId

private theorem false_of_bool_iso_punit (e : Bool ≅ PUnit) : False := by
  have htrue : e.inv (e.hom true) = true :=
    congrArg (fun k : Bool ⟶ Bool => k true) e.hom_inv_id
  have hfalse : e.inv (e.hom false) = false :=
    congrArg (fun k : Bool ⟶ Bool => k false) e.hom_inv_id
  have hsame : e.hom true = e.hom false := Subsingleton.elim _ _
  rw [hsame] at htrue
  exact Bool.noConfusion (htrue.symm.trans hfalse)

private theorem counterexample_not_reflectsIsomorphisms :
    ¬ ((Functor.const Type).obj PUnit).ReflectsIsomorphisms := by
  intro hRefl
  let f : Bool ⟶ PUnit := TypeCat.ofHom fun _ => PUnit.unit
  have hMapIso : IsIso (((Functor.const Type).obj PUnit).map f) := by
    change IsIso (𝟙 PUnit)
    infer_instance
  have hfIso : IsIso f := isIso_of_reflects_iso f ((Functor.const Type).obj PUnit)
  exact false_of_bool_iso_punit (asIso f)

/-- Explicit counterexample showing that Proposition 3.6 (`prop:isDiscrete_iff_forget`) fails
without the omitted hypothesis `[U.ReflectsIsomorphisms]`: on the site `(Fin 2, ⊥)` with
terminal object `1` and constant functor `U = (Functor.const Type).obj PUnit`, all stated
hypotheses of Proposition 3.6 hold, the postcomposed sheaf `(sheafCompose ⊥ U).obj F` is constant,
yet `F = counterexampleSheaf` is not constant. -/
theorem not_isConstant_of_sheafCompose_without_reflectsIsomorphisms :
    let J : GrothendieckTopology (Fin 2) := ⊥
    let U : Type ⥤ Type := (Functor.const Type).obj PUnit
    have : J.HasSheafCompose U := counterexample_hasSheafCompose
    HasWeakSheafify J Type ∧
      J.HasSheafCompose U ∧
      J.PreservesSheafification U ∧
      (constantSheaf J Type).Full ∧
      (constantSheaf J Type).Faithful ∧
      Nonempty (IsTerminal (1 : Fin 2)) ∧
      ¬ U.ReflectsIsomorphisms ∧
      ((sheafCompose J U).obj counterexampleSheaf).IsConstant J ∧
        ¬ counterexampleSheaf.IsConstant J := by
  let J : GrothendieckTopology (Fin 2) := ⊥
  let U : Type ⥤ Type := (Functor.const Type).obj PUnit
  have hComp : J.HasSheafCompose U := counterexample_hasSheafCompose
  refine ⟨inferInstance, hComp, counterexample_preservesSheafification,
    counterexample_full_constantSheaf, counterexample_faithful_constantSheaf,
    ⟨counterexample_isTerminal_one⟩, counterexample_not_reflectsIsomorphisms, ?_, ?_⟩
  · have hPres :
        ((Functor.const (Fin 2)ᵒᵖ).obj PUnit) ≅
          ((sheafCompose J U).obj counterexampleSheaf).obj :=
      NatIso.ofComponents (fun _ => Iso.refl PUnit) (fun _ => rfl)
    have hSheafIso :
        (constantSheaf J Type).obj PUnit ≅ (sheafCompose J U).obj counterexampleSheaf :=
      (fullyFaithfulSheafToPresheaf J Type).preimageIso
        ((CategoryTheory.isoSheafify J
          (Presheaf.isSheaf_bot ((Functor.const (Fin 2)ᵒᵖ).obj PUnit))).symm ≪≫ hPres)
    exact ⟨⟨PUnit, ⟨hSheafIso⟩⟩⟩
  · intro hConst
    rcases (isConstantSheaf_iff_exists_iso J counterexampleSheaf).mp hConst with ⟨X, ⟨e⟩⟩
    have hPresIso : (Functor.const (Fin 2)ᵒᵖ).obj X ≅ counterexamplePresheaf :=
      CategoryTheory.isoSheafify J (Presheaf.isSheaf_bot ((Functor.const (Fin 2)ᵒᵖ).obj X)) ≪≫
        (sheafToPresheaf J Type).mapIso e
    exact false_of_bool_iso_punit
      ((hPresIso.app (op (0 : Fin 2))).symm ≪≫ hPresIso.app (op (1 : Fin 2)))

end ErrataCounterexample

end Papers.arxiv_2410_17847
