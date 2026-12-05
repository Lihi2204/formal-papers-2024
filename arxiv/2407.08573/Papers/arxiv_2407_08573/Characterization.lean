module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Rui Prezado,
   "Effective descent morphisms of ordered families", arXiv:2407.08573,
   https://arxiv.org/abs/2407.08573. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.DescentMorphism
public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import Papers.arxiv_2407_08573.Defs
public import Papers.arxiv_2407_08573.FamilialDescent
public import Papers.arxiv_2407_08573.PreorderDescent

/-!
# Characterization of Effective Descent Morphisms in `Ord // X`

Formalizes the characterization theorems of *Effective descent morphisms of ordered families*
(`arXiv:2407.08573`) under standard Lean axioms:
- Remark `rem:stabregepi.to.edm`: `laxCommaToPreord X` and `laxCommaToFam X` preserve effective
  descent morphisms when `X` locally has binary meets
  (`laxCommaToPreord_preserves_isEffectiveDescent`, `laxCommaToFam_preserves_isEffectiveDescent`).
- Lemma `lem:inbetween`: effective descent in `PreordProdFam X` for locally complete `X`
  (`prodFam_isEffectiveDescent_iff`).
- Theorem `th:char` and Corollary `cor:char`: characterizations of effective descent morphisms in
  `LaxCommaPreord X` (`laxComma_isEffectiveDescent_iff`,
  `laxComma_isEffectiveDescent_iff_of_locallyCartesianClosed`).
- Theorems `th:CLN` and `th:CJ`: upper-fiber criteria (`upperFiber`, `upperFiberMap`,
  `cln_one_imp_two`, `cln_two_imp_three`, `cj_one_imp_two`,
  `cj_iff_of_nonempty_iic_has_greatest`).

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`):
- Section 1 (lines 290--373): `upperFiber`, `upperFiberMap`, Theorems `th:CLN`, `th:CJ`.
- Section 2 (lines 561--585): Remark `rem:stabregepi.to.edm`.
- Section 3 (lines 587--805): Lemma `lem:inbetween`, Theorem `th:char`, Corollary `cor:char`.

## Formalization Notes
None.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace Papers.arxiv_2407_08573

open scoped Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section FaithfulPullbackPreservation

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private def overMapFunctor (U : C ⥤ D) (B : C) : Over B ⥤ Over (U.obj B) where
  obj Y := Over.mk (U.map Y.hom)
  map u := Over.homMk (U.map u.left) (by
    change U.map u.left ≫ U.map _ = U.map _; rw [← U.map_comp, Over.w u])
  map_id _ := Over.OverMorphism.ext (U.map_id _)
  map_comp _ _ := Over.OverMorphism.ext (U.map_comp _ _)

private instance overMapFunctor_faithful (U : C ⥤ D) [U.Faithful] (B : C) :
    (overMapFunctor U B).Faithful where
  map_injective h := Over.OverMorphism.ext (U.map_injective (congrArg Over.Hom.left h))

variable [HasPullbacks C] [HasPullbacks D]

private lemma overAdj_unit_fst {A B : C} (f : A ⟶ B) (X : Over A) :
    ((Over.mapPullbackAdj f).toMonad.η.app X).left ≫ pullback.fst (X.hom ≫ f) f = 𝟙 X.left := by
  have ht := congrArg Over.Hom.left ((Over.mapPullbackAdj f).left_triangle_components X)
  have hc : ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left =
      pullback.fst (X.hom ≫ f) f := by rw [Over.mapPullbackAdj_counit_app]; rfl
  change ((Over.mapPullbackAdj f).toMonad.η.app X).left ≫
    ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left = 𝟙 X.left at ht
  rwa [hc] at ht

private lemma overPullback_counit_fst {A B : C} (f : A ⟶ B) (Y : Over B) :
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).a.left ≫ pullback.fst Y.hom f =
      pullback.fst (pullback.snd Y.hom f ≫ f) f ≫ pullback.fst Y.hom f := by
  change ((Over.pullback f).map ((Over.mapPullbackAdj f).counit.app Y)).left ≫ _ = _
  rw [Over.mapPullbackAdj_counit_app]; simp only [Over.pullback_map_left]
  exact pullback.lift_fst _ _ _

private lemma overMonad_map_fst {A B : C} (f : A ⟶ B) {X Y : Over A} (u : X ⟶ Y) :
    ((Over.mapPullbackAdj f).toMonad.map u).left ≫ pullback.fst (Y.hom ≫ f) f =
      pullback.fst (X.hom ≫ f) f ≫ u.left := by
  change ((Over.pullback f).map ((Over.map f).map u)).left ≫ _ = _
  simp only [Over.pullback_map_left]; exact pullback.lift_fst _ _ _

variable (U : C ⥤ D) [PreservesLimitsOfShape WalkingCospan U] {A B : C} (f : A ⟶ B)

private noncomputable def overPullbackIsoApp (Y : Over B) :
    (overMapFunctor U A).obj ((Over.pullback f).obj Y) ≅
      (Over.pullback (U.map f)).obj ((overMapFunctor U B).obj Y) :=
  let sq := (IsPullback.of_hasPullback Y.hom f).map U
  Over.isoMk sq.isoPullback sq.isoPullback_hom_snd

private lemma overPullbackIsoApp_hom_fst (Y : Over B) :
    (overPullbackIsoApp U f Y).hom.left ≫ pullback.fst (U.map Y.hom) (U.map f) =
      U.map (pullback.fst Y.hom f) :=
  ((IsPullback.of_hasPullback Y.hom f).map U).isoPullback_hom_fst

private lemma overPullbackIsoApp_hom_snd (Y : Over B) :
    (overPullbackIsoApp U f Y).hom.left ≫ pullback.snd (U.map Y.hom) (U.map f) =
      U.map (pullback.snd Y.hom f) :=
  ((IsPullback.of_hasPullback Y.hom f).map U).isoPullback_hom_snd

private lemma overPullbackIsoApp_naturality {Y₁ Y₂ : Over B} (u : Y₁ ⟶ Y₂) :
    (overMapFunctor U A).map ((Over.pullback f).map u) ≫ (overPullbackIsoApp U f Y₂).hom =
      (overPullbackIsoApp U f Y₁).hom ≫
        (Over.pullback (U.map f)).map ((overMapFunctor U B).map u) := by
  let mC : pullback Y₁.hom f ⟶ pullback Y₂.hom f := ((Over.pullback f).map u).left
  let e₁ : U.obj (pullback Y₁.hom f) ⟶ pullback (U.map Y₁.hom) (U.map f) :=
    (overPullbackIsoApp U f Y₁).hom.left
  let e₂ : U.obj (pullback Y₂.hom f) ⟶ pullback (U.map Y₂.hom) (U.map f) :=
    (overPullbackIsoApp U f Y₂).hom.left
  let hR : pullback (U.map Y₁.hom) (U.map f) ⟶ pullback (U.map Y₂.hom) (U.map f) :=
    ((Over.pullback (U.map f)).map ((overMapFunctor U B).map u)).left
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · change (U.map mC ≫ e₂) ≫ pullback.fst _ _ = (e₁ ≫ hR) ≫ pullback.fst _ _
    have hRf : hR ≫ pullback.fst (U.map Y₂.hom) (U.map f) =
        pullback.fst (U.map Y₁.hom) (U.map f) ≫ U.map u.left := by
      change ((Over.pullback (U.map f)).map ((overMapFunctor U B).map u)).left ≫ _ = _
      simp [Over.pullback_map_left, overMapFunctor]
    have hLf : mC ≫ pullback.fst Y₂.hom f = pullback.fst Y₁.hom f ≫ u.left := by
      change ((Over.pullback f).map u).left ≫ _ = _; simp [Over.pullback_map_left]
    rw [assoc, show e₂ ≫ pullback.fst _ _ = _ from overPullbackIsoApp_hom_fst U f Y₂, assoc, hRf,
      ← assoc, show e₁ ≫ pullback.fst _ _ = _ from overPullbackIsoApp_hom_fst U f Y₁,
      ← U.map_comp, ← U.map_comp, hLf]
  · change (U.map mC ≫ e₂) ≫ pullback.snd _ _ = (e₁ ≫ hR) ≫ pullback.snd _ _
    rw [assoc, show e₂ ≫ pullback.snd _ _ = _ from overPullbackIsoApp_hom_snd U f Y₂, assoc,
      show hR ≫ pullback.snd _ _ = pullback.snd (U.map Y₁.hom) (U.map f) from Over.w _,
      show e₁ ≫ pullback.snd _ _ = _ from overPullbackIsoApp_hom_snd U f Y₁, ← U.map_comp,
      show mC ≫ pullback.snd _ _ = pullback.snd Y₁.hom f from Over.w _]

private def overMonadEqMap (X : Over A) :
    (overMapFunctor U B).obj ((Over.map f).obj X) ≅
      (Over.map (U.map f)).obj ((overMapFunctor U A).obj X) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 (U.obj X.left) ≫ (U.map X.hom ≫ U.map f) = U.map (X.hom ≫ f)
    rw [id_comp, U.map_comp])

private noncomputable def overMonadIsoApp (X : Over A) :
    (overMapFunctor U A).obj ((Over.mapPullbackAdj f).toMonad.obj X) ≅
      (Over.mapPullbackAdj (U.map f)).toMonad.obj ((overMapFunctor U A).obj X) :=
  overPullbackIsoApp U f ((Over.map f).obj X) ≪≫
    (Over.pullback (U.map f)).mapIso (overMonadEqMap U f X)

private lemma overMonadIsoApp_hom_fst (X : Over A) :
    (overMonadIsoApp U f X).hom.left ≫ pullback.fst (U.map X.hom ≫ U.map f) (U.map f) =
      U.map (pullback.fst (X.hom ≫ f) f) := by
  let e₁ : U.obj (pullback (X.hom ≫ f) f) ⟶ pullback (U.map (X.hom ≫ f)) (U.map f) :=
    (overPullbackIsoApp U f ((Over.map f).obj X)).hom.left
  let e₂ : pullback (U.map (X.hom ≫ f)) (U.map f) ⟶
      pullback (U.map X.hom ≫ U.map f) (U.map f) :=
    ((Over.pullback (U.map f)).map (overMonadEqMap U f X).hom).left
  change (e₁ ≫ e₂) ≫ _ = _
  have he₂ : e₂ ≫ pullback.fst (U.map X.hom ≫ U.map f) (U.map f) =
      pullback.fst (U.map (X.hom ≫ f)) (U.map f) := by
    change ((Over.pullback (U.map f)).map (overMonadEqMap U f X).hom).left ≫ _ = _
    simp [overMonadEqMap, Over.pullback_map_left, overMapFunctor]
  rw [assoc, he₂]; exact overPullbackIsoApp_hom_fst U f ((Over.map f).obj X)

private lemma overMonadIsoApp_hom_snd (X : Over A) :
    (overMonadIsoApp U f X).hom.left ≫ pullback.snd (U.map X.hom ≫ U.map f) (U.map f) =
      U.map (pullback.snd (X.hom ≫ f) f) := by
  let e₁ : U.obj (pullback (X.hom ≫ f) f) ⟶ pullback (U.map (X.hom ≫ f)) (U.map f) :=
    (overPullbackIsoApp U f ((Over.map f).obj X)).hom.left
  let e₂ : pullback (U.map (X.hom ≫ f)) (U.map f) ⟶
      pullback (U.map X.hom ≫ U.map f) (U.map f) :=
    ((Over.pullback (U.map f)).map (overMonadEqMap U f X).hom).left
  change (e₁ ≫ e₂) ≫ _ = _
  rw [assoc, show e₂ ≫ pullback.snd _ _ = pullback.snd (U.map (X.hom ≫ f)) (U.map f) from
    Over.w _]
  exact overPullbackIsoApp_hom_snd U f ((Over.map f).obj X)

private lemma overMonadIsoApp_naturality {X Y : Over A} (u : X ⟶ Y) :
    (overMapFunctor U A).map ((Over.mapPullbackAdj f).toMonad.map u) ≫
        (overMonadIsoApp U f Y).hom =
      (overMonadIsoApp U f X).hom ≫
        (Over.mapPullbackAdj (U.map f)).toMonad.map ((overMapFunctor U A).map u) := by
  have heq : (overMapFunctor U B).map ((Over.map f).map u) ≫ (overMonadEqMap U f Y).hom =
      (overMonadEqMap U f X).hom ≫ (Over.map (U.map f)).map ((overMapFunctor U A).map u) :=
    Over.OverMorphism.ext (by simp [overMonadEqMap, overMapFunctor])
  change (overMapFunctor U A).map ((Over.pullback f).map ((Over.map f).map u)) ≫
      ((overPullbackIsoApp U f ((Over.map f).obj Y)).hom ≫
        (Over.pullback (U.map f)).map (overMonadEqMap U f Y).hom) =
    ((overPullbackIsoApp U f ((Over.map f).obj X)).hom ≫
        (Over.pullback (U.map f)).map (overMonadEqMap U f X).hom) ≫
      (Over.pullback (U.map f)).map ((Over.map (U.map f)).map ((overMapFunctor U A).map u))
  rw [← assoc, overPullbackIsoApp_naturality U f ((Over.map f).map u), assoc,
    ← (Over.pullback (U.map f)).map_comp, heq, (Over.pullback (U.map f)).map_comp, assoc]

private lemma overMonadIsoApp_η (X : Over A) :
    (overMapFunctor U A).map ((Over.mapPullbackAdj f).toMonad.η.app X) ≫
        (overMonadIsoApp U f X).hom =
      (Over.mapPullbackAdj (U.map f)).toMonad.η.app ((overMapFunctor U A).obj X) := by
  let ηC : X.left ⟶ pullback (X.hom ≫ f) f := ((Over.mapPullbackAdj f).toMonad.η.app X).left
  let eX : U.obj (pullback (X.hom ≫ f) f) ⟶ pullback (U.map X.hom ≫ U.map f) (U.map f) :=
    (overMonadIsoApp U f X).hom.left
  let ηD : U.obj X.left ⟶ pullback (U.map X.hom ≫ U.map f) (U.map f) :=
    ((Over.mapPullbackAdj (U.map f)).toMonad.η.app ((overMapFunctor U A).obj X)).left
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · change (U.map ηC ≫ eX) ≫ pullback.fst _ _ = ηD ≫ pullback.fst _ _
    have hD : ηD ≫ pullback.fst (U.map X.hom ≫ U.map f) (U.map f) = 𝟙 (U.obj X.left) :=
      overAdj_unit_fst (U.map f) ((overMapFunctor U A).obj X)
    rw [assoc, show eX ≫ pullback.fst _ _ = _ from overMonadIsoApp_hom_fst U f X, ← U.map_comp,
      show ηC ≫ pullback.fst _ _ = _ from overAdj_unit_fst f X, U.map_id, hD]
  · change (U.map ηC ≫ eX) ≫ pullback.snd _ _ = ηD ≫ pullback.snd _ _
    rw [assoc, show eX ≫ pullback.snd _ _ = _ from overMonadIsoApp_hom_snd U f X, ← U.map_comp,
      show ηC ≫ pullback.snd _ _ = X.hom from Over.w _,
      show ηD ≫ pullback.snd _ _ = U.map X.hom from Over.w _]

private lemma overPullbackIsoApp_comparison_a (Y : Over B) :
    (overMapFunctor U A).map ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).a ≫
        (overPullbackIsoApp U f Y).hom =
      (overMonadIsoApp U f ((Over.pullback f).obj Y)).hom ≫
        (Over.mapPullbackAdj (U.map f)).toMonad.map (overPullbackIsoApp U f Y).hom ≫
          ((Monad.comparison (Over.mapPullbackAdj (U.map f))).obj
            ((overMapFunctor U B).obj Y)).a := by
  let pY := pullback.snd Y.hom f
  let aC : pullback (pY ≫ f) f ⟶ pullback Y.hom f :=
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).a.left
  let eY : U.obj (pullback Y.hom f) ⟶ pullback (U.map Y.hom) (U.map f) :=
    (overPullbackIsoApp U f Y).hom.left
  let eM : U.obj (pullback (pY ≫ f) f) ⟶ pullback (U.map pY ≫ U.map f) (U.map f) :=
    (overMonadIsoApp U f ((Over.pullback f).obj Y)).hom.left
  let meY : pullback (U.map pY ≫ U.map f) (U.map f) ⟶
      pullback ((pullback.snd (U.map Y.hom) (U.map f)) ≫ U.map f) (U.map f) :=
    ((Over.mapPullbackAdj (U.map f)).toMonad.map (overPullbackIsoApp U f Y).hom).left
  let aD : pullback ((pullback.snd (U.map Y.hom) (U.map f)) ≫ U.map f) (U.map f) ⟶
      pullback (U.map Y.hom) (U.map f) :=
    ((Monad.comparison (Over.mapPullbackAdj (U.map f))).obj ((overMapFunctor U B).obj Y)).a.left
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · change (U.map aC ≫ eY) ≫ pullback.fst _ _ = (eM ≫ meY ≫ aD) ≫ pullback.fst _ _
    have hD : aD ≫ pullback.fst (U.map Y.hom) (U.map f) =
        pullback.fst ((pullback.snd (U.map Y.hom) (U.map f)) ≫ U.map f) (U.map f) ≫
          pullback.fst (U.map Y.hom) (U.map f) :=
      overPullback_counit_fst (U.map f) ((overMapFunctor U B).obj Y)
    have hM : meY ≫ pullback.fst _ (U.map f) = pullback.fst (U.map pY ≫ U.map f) (U.map f) ≫ eY :=
      overMonad_map_fst (U.map f) (overPullbackIsoApp U f Y).hom
    have hC : aC ≫ pullback.fst Y.hom f = pullback.fst (pY ≫ f) f ≫ pullback.fst Y.hom f :=
      overPullback_counit_fst f Y
    have heY : eY ≫ pullback.fst _ _ = U.map (pullback.fst Y.hom f) :=
      overPullbackIsoApp_hom_fst U f Y
    have heM : eM ≫ pullback.fst _ _ = U.map (pullback.fst (pY ≫ f) f) :=
      overMonadIsoApp_hom_fst U f ((Over.pullback f).obj Y)
    rw [assoc, heY, assoc, assoc, hD, ← assoc meY, hM, assoc, heY, ← assoc, heM,
      ← U.map_comp, hC, U.map_comp]
  · change (U.map aC ≫ eY) ≫ pullback.snd _ _ = (eM ≫ meY ≫ aD) ≫ pullback.snd _ _
    have heM : eM ≫ pullback.snd _ _ = U.map (pullback.snd (pY ≫ f) f) :=
      overMonadIsoApp_hom_snd U f ((Over.pullback f).obj Y)
    rw [assoc, show eY ≫ pullback.snd _ _ = _ from overPullbackIsoApp_hom_snd U f Y, assoc, assoc,
      show aD ≫ pullback.snd _ _ = pullback.snd _ (U.map f) from Over.w _,
      show meY ≫ pullback.snd _ _ = pullback.snd (U.map pY ≫ U.map f) (U.map f) from Over.w _,
      heM, ← U.map_comp, show aC ≫ pullback.snd _ _ = pullback.snd (pY ≫ f) f from Over.w _]

private lemma overMonadIsoApp_μ (X : Over A) :
    (overMapFunctor U A).map ((Over.mapPullbackAdj f).toMonad.μ.app X) ≫
        (overMonadIsoApp U f X).hom =
      (overMonadIsoApp U f ((Over.mapPullbackAdj f).toMonad.obj X)).hom ≫
        (Over.mapPullbackAdj (U.map f)).toMonad.map (overMonadIsoApp U f X).hom ≫
          (Over.mapPullbackAdj (U.map f)).toMonad.μ.app ((overMapFunctor U A).obj X) := by
  let aC : (Over.mapPullbackAdj f).toMonad.obj ((Over.pullback f).obj ((Over.map f).obj X)) ⟶
      (Over.pullback f).obj ((Over.map f).obj X) :=
    ((Monad.comparison (Over.mapPullbackAdj f)).obj ((Over.map f).obj X)).a
  let aD : (Over.mapPullbackAdj (U.map f)).toMonad.obj
        ((Over.pullback (U.map f)).obj ((overMapFunctor U B).obj ((Over.map f).obj X))) ⟶
      (Over.pullback (U.map f)).obj ((overMapFunctor U B).obj ((Over.map f).obj X)) :=
    ((Monad.comparison (Over.mapPullbackAdj (U.map f))).obj
      ((overMapFunctor U B).obj ((Over.map f).obj X))).a
  let e₁ := (overPullbackIsoApp U f ((Over.map f).obj X)).hom
  let e₂ := (Over.pullback (U.map f)).map (overMonadEqMap U f X).hom
  have hEq : (Over.mapPullbackAdj (U.map f)).toMonad.map e₂ ≫
      (Over.mapPullbackAdj (U.map f)).toMonad.μ.app ((overMapFunctor U A).obj X) = aD ≫ e₂ :=
    ((Monad.comparison (Over.mapPullbackAdj (U.map f))).map (overMonadEqMap U f X).hom).h
  have hca : (overMapFunctor U A).map aC ≫ e₁ =
      (overMonadIsoApp U f ((Over.pullback f).obj ((Over.map f).obj X))).hom ≫
        (Over.mapPullbackAdj (U.map f)).toMonad.map e₁ ≫ aD :=
    overPullbackIsoApp_comparison_a U f ((Over.map f).obj X)
  change (overMapFunctor U A).map aC ≫ (e₁ ≫ e₂) =
    (overMonadIsoApp U f ((Over.pullback f).obj ((Over.map f).obj X))).hom ≫
      (Over.mapPullbackAdj (U.map f)).toMonad.map (e₁ ≫ e₂) ≫
        (Over.mapPullbackAdj (U.map f)).toMonad.μ.app ((overMapFunctor U A).obj X)
  rw [← assoc, hca, assoc, assoc, ← hEq, (Over.mapPullbackAdj (U.map f)).toMonad.map_comp]
  exact congrArg _ (Category.assoc _ _ _).symm

private lemma isEffectiveDescent_map_of_faithful_pullback [U.Faithful] (hf : IsEffectiveDescent f)
    (liftB : Over (U.obj B) → Over B)
    (eB : ∀ Y : Over (U.obj B), (overMapFunctor U B).obj (liftB Y) ≅ Y)
    (hLiftMor : ∀ {Y₁ Y₂ : Over (U.obj B)} (u : Y₁ ⟶ Y₂),
      ∃ u' : liftB Y₁ ⟶ liftB Y₂,
        (overMapFunctor U B).map u' = (eB Y₁).hom ≫ u ≫ (eB Y₂).inv)
    (hLiftAlgMor : ∀ (Y₁ Y₂ : Over (U.obj B))
      (φ : (Monad.comparison (Over.mapPullbackAdj (U.map f))).obj
            ((overMapFunctor U B).obj (liftB Y₁)) ⟶
          (Monad.comparison (Over.mapPullbackAdj (U.map f))).obj
            ((overMapFunctor U B).obj (liftB Y₂))),
      ∃ φ' : (Over.pullback f).obj (liftB Y₁) ⟶ (Over.pullback f).obj (liftB Y₂),
        (overPullbackIsoApp U f (liftB Y₁)).inv ≫ (overMapFunctor U A).map φ' ≫
          (overPullbackIsoApp U f (liftB Y₂)).hom = φ.f)
    (hLiftAlg : ∀ P : (Over.mapPullbackAdj (U.map f)).toMonad.Algebra,
      ∃ (P' : Over A) (eP : (overMapFunctor U A).obj P' ≅ P.A)
        (act' : (Over.mapPullbackAdj f).toMonad.obj P' ⟶ P'),
        (overMapFunctor U A).map act' =
          (overMonadIsoApp U f P').hom ≫
            (Over.mapPullbackAdj (U.map f)).toMonad.map eP.hom ≫ P.a ≫ eP.inv) :
    IsEffectiveDescent (U.map f) := by
  have : (Monad.comparison (Over.mapPullbackAdj f)).IsEquivalence :=
    (isEffectiveDescent_iff_isEquivalence_comparison f).mp hf
  let KC := Monad.comparison (Over.mapPullbackAdj f)
  let KD := Monad.comparison (Over.mapPullbackAdj (U.map f))
  let FA := overMapFunctor U A; let FB := overMapFunctor U B
  let TC := (Over.mapPullbackAdj f).toMonad; let TD := (Over.mapPullbackAdj (U.map f)).toMonad
  have : KD.Faithful := ⟨fun {Y₁ Y₂} u₁ u₂ hu ↦ by
    obtain ⟨u₁', hu₁'⟩ := hLiftMor u₁; obtain ⟨u₂', hu₂'⟩ := hLiftMor u₂
    have hPB : (Over.pullback (U.map f)).map (FB.map u₁') =
        (Over.pullback (U.map f)).map (FB.map u₂') := by
      have huf : (Over.pullback (U.map f)).map u₁ = (Over.pullback (U.map f)).map u₂ :=
        congrArg Monad.Algebra.Hom.f hu
      simp only [FB, hu₁', hu₂', Functor.map_comp, huf]
    have hPB_C : (Over.pullback f).map u₁' = (Over.pullback f).map u₂' := FA.map_injective <| by
      have h1 := overPullbackIsoApp_naturality U f u₁'; rw [hPB] at h1
      exact (cancel_mono (overPullbackIsoApp U f (liftB Y₂)).hom).mp
        (h1.trans (overPullbackIsoApp_naturality U f u₂').symm)
    exact (cancel_mono (eB Y₂).inv).mp ((cancel_epi (eB Y₁).hom).mp (hu₁'.symm.trans
      ((congrArg FB.map (KC.map_injective (Monad.Algebra.Hom.ext hPB_C))).trans hu₂')))⟩
  have : KD.Full := ⟨fun {Y₁ Y₂} φ ↦ by
    let φ_lift : KD.obj (FB.obj (liftB Y₁)) ⟶ KD.obj (FB.obj (liftB Y₂)) :=
      KD.map (eB Y₁).hom ≫ φ ≫ KD.map (eB Y₂).inv
    obtain ⟨φ', hφ'⟩ := hLiftAlgMor Y₁ Y₂ φ_lift
    have hφ'_alg : TC.map φ' ≫ (KC.obj (liftB Y₂)).a = (KC.obj (liftB Y₁)).a ≫ φ' := by
      apply FA.map_injective; apply (cancel_mono (overPullbackIsoApp U f (liftB Y₂)).hom).mp
      let a₁ : TC.obj ((Over.pullback f).obj (liftB Y₁)) ⟶ (Over.pullback f).obj (liftB Y₁) :=
        (KC.obj (liftB Y₁)).a
      let a₂ : TC.obj ((Over.pullback f).obj (liftB Y₂)) ⟶ (Over.pullback f).obj (liftB Y₂) :=
        (KC.obj (liftB Y₂)).a
      let aD₁ : TD.obj ((Over.pullback (U.map f)).obj (FB.obj (liftB Y₁))) ⟶
          (Over.pullback (U.map f)).obj (FB.obj (liftB Y₁)) := (KD.obj (FB.obj (liftB Y₁))).a
      let aD₂ : TD.obj ((Over.pullback (U.map f)).obj (FB.obj (liftB Y₂))) ⟶
          (Over.pullback (U.map f)).obj (FB.obj (liftB Y₂)) := (KD.obj (FB.obj (liftB Y₂))).a
      let φlf : (Over.pullback (U.map f)).obj (FB.obj (liftB Y₁)) ⟶
          (Over.pullback (U.map f)).obj (FB.obj (liftB Y₂)) := φ_lift.f
      change FA.map (TC.map φ' ≫ a₂) ≫ _ = FA.map (a₁ ≫ φ') ≫ _; rw [FA.map_comp, FA.map_comp]
      have h1 : FA.map φ' ≫ (overPullbackIsoApp U f (liftB Y₂)).hom =
          (overPullbackIsoApp U f (liftB Y₁)).hom ≫ φlf := (Iso.inv_comp_eq _).mp hφ'
      have hC1 : FA.map a₁ ≫ (overPullbackIsoApp U f (liftB Y₁)).hom =
          (overMonadIsoApp U f ((Over.pullback f).obj (liftB Y₁))).hom ≫
            TD.map (overPullbackIsoApp U f (liftB Y₁)).hom ≫ aD₁ :=
        overPullbackIsoApp_comparison_a U f (liftB Y₁)
      have hC2 : FA.map a₂ ≫ (overPullbackIsoApp U f (liftB Y₂)).hom =
          (overMonadIsoApp U f ((Over.pullback f).obj (liftB Y₂))).hom ≫
            TD.map (overPullbackIsoApp U f (liftB Y₂)).hom ≫ aD₂ :=
        overPullbackIsoApp_comparison_a U f (liftB Y₂)
      have hφ_h : TD.map φlf ≫ aD₂ = aD₁ ≫ φlf := φ_lift.h
      calc _ = (FA.map (TC.map φ') ≫
              (overMonadIsoApp U f ((Over.pullback f).obj (liftB Y₂))).hom) ≫
              TD.map (overPullbackIsoApp U f (liftB Y₂)).hom ≫ aD₂ := by rw [assoc, hC2, ← assoc]
        _ = (overMonadIsoApp U f ((Over.pullback f).obj (liftB Y₁))).hom ≫
              (TD.map (FA.map φ') ≫ TD.map (overPullbackIsoApp U f (liftB Y₂)).hom) ≫ aD₂ := by
            rw [overMonadIsoApp_naturality U f φ']; simp only [assoc]; rfl
        _ = (overMonadIsoApp U f ((Over.pullback f).obj (liftB Y₁))).hom ≫
              TD.map (overPullbackIsoApp U f (liftB Y₁)).hom ≫ (TD.map φlf ≫ aD₂) := by
            rw [← TD.map_comp, h1, TD.map_comp]; simp only [assoc]
        _ = ((overMonadIsoApp U f ((Over.pullback f).obj (liftB Y₁))).hom ≫
              TD.map (overPullbackIsoApp U f (liftB Y₁)).hom ≫ aD₁) ≫ φlf := by
            rw [hφ_h]; simp only [assoc]
        _ = _ := by rw [← hC1, assoc, ← h1, ← assoc]
    obtain ⟨u', hu'⟩ := KC.map_surjective (⟨φ', hφ'_alg⟩ : KC.obj (liftB Y₁) ⟶ KC.obj (liftB Y₂))
    refine ⟨(eB Y₁).inv ≫ FB.map u' ≫ (eB Y₂).hom, Monad.Algebra.Hom.ext ?_⟩
    have hnat := overPullbackIsoApp_naturality U f u'
    rw [show (Over.pullback f).map u' = φ' from congrArg Monad.Algebra.Hom.f hu'] at hnat
    have h_inner : (Over.pullback (U.map f)).map (FB.map u') = φ_lift.f := by
      rw [← hφ']; exact (Iso.eq_inv_comp _).mpr hnat.symm
    let φf : (Over.pullback (U.map f)).obj Y₁ ⟶ (Over.pullback (U.map f)).obj Y₂ := φ.f
    change (Over.pullback (U.map f)).map ((eB Y₁).inv ≫ FB.map u' ≫ (eB Y₂).hom) = φf
    rw [(Over.pullback (U.map f)).map_comp, (Over.pullback (U.map f)).map_comp, h_inner]
    change (Over.pullback (U.map f)).map (eB Y₁).inv ≫
      ((Over.pullback (U.map f)).map (eB Y₁).hom ≫ φf ≫
        (Over.pullback (U.map f)).map (eB Y₂).inv) ≫
      (Over.pullback (U.map f)).map (eB Y₂).hom = φf
    rw [← assoc, ← assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, id_comp, assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, comp_id]⟩
  have : KD.EssSurj := ⟨fun P ↦ by
    obtain ⟨P', eP, act', hact'⟩ := hLiftAlg P
    have hunit : TC.η.app P' ≫ act' = 𝟙 P' := FA.map_injective <| by
      rw [FA.map_comp, FA.map_id P', hact', ← assoc, overMonadIsoApp_η U f P']
      have hη := TD.η.naturality eP.hom; dsimp only [Functor.id_obj, Functor.id_map] at hη
      calc _ = eP.hom ≫ (TD.η.app P.A ≫ P.a) ≫ eP.inv := by rw [← assoc, ← hη]; simp only [assoc]
        _ = _ := by rw [P.unit, id_comp, Iso.hom_inv_id]
    have hassoc : TC.μ.app P' ≫ act' = TC.map act' ≫ act' := Eq.symm <| FA.map_injective <| by
      rw [FA.map_comp, FA.map_comp, hact', ← assoc, overMonadIsoApp_naturality U f act', hact',
        TD.map_comp, TD.map_comp, TD.map_comp, ← assoc (FA.map _), overMonadIsoApp_μ U f P']
      have hμ := TD.μ.naturality eP.hom; dsimp only [Functor.comp_obj, Functor.comp_map] at hμ
      simp only [assoc]; congr 1; congr 1
      calc _ = TD.map (TD.map eP.hom) ≫ (TD.map P.a ≫ P.a) ≫ eP.inv := by
            rw [← assoc (TD.map eP.inv), ← TD.map_comp, Iso.inv_hom_id, TD.map_id, id_comp, assoc]
        _ = (TD.map (TD.map eP.hom) ≫ TD.μ.app P.A) ≫ P.a ≫ eP.inv := by
            rw [← P.assoc]; simp only [assoc]; rfl
        _ = _ := by rw [hμ, assoc]
    let P'_alg : TC.Algebra := ⟨P', act', hunit, hassoc⟩
    let Y' := KC.objPreimage P'_alg; let eY' : KC.obj Y' ≅ P'_alg := KC.objObjPreimageIso P'_alg
    let eY'_over : (Over.pullback f).obj Y' ≅ P' := TC.forget.mapIso eY'
    let eFull : (Over.pullback (U.map f)).obj (FB.obj Y') ≅ P.A :=
      (overPullbackIsoApp U f Y').symm ≪≫ FA.mapIso eY'_over ≪≫ eP
    refine ⟨FB.obj Y', ⟨Monad.Algebra.isoMk eFull ?_⟩⟩
    let aY : TC.obj ((Over.pullback f).obj Y') ⟶ (Over.pullback f).obj Y' := (KC.obj Y').a
    let aDY : TD.obj ((Over.pullback (U.map f)).obj (FB.obj Y')) ⟶
        (Over.pullback (U.map f)).obj (FB.obj Y') := (KD.obj (FB.obj Y')).a
    change TD.map eFull.hom ≫ P.a = aDY ≫ eFull.hom
    have hY_map : FA.map (TC.map eY'_over.hom) ≫ FA.map act' =
        FA.map aY ≫ FA.map eY'_over.hom := by
      rw [← FA.map_comp, ← FA.map_comp]; exact congrArg FA.map eY'.hom.h
    have hCY : FA.map aY ≫ (overPullbackIsoApp U f Y').hom =
        (overMonadIsoApp U f ((Over.pullback f).obj Y')).hom ≫
          TD.map (overPullbackIsoApp U f Y').hom ≫ aDY := overPullbackIsoApp_comparison_a U f Y'
    have hact_r : FA.map act' ≫ eP.hom = (overMonadIsoApp U f P').hom ≫ TD.map eP.hom ≫ P.a := by
      rw [hact']; simp only [assoc, Iso.inv_hom_id, comp_id]; rfl
    have hkey : TD.map (FA.map eY'_over.hom ≫ eP.hom) ≫ P.a =
        TD.map (overPullbackIsoApp U f Y').hom ≫ aDY ≫ eFull.hom :=
      (cancel_epi (overMonadIsoApp U f ((Over.pullback f).obj Y')).hom).mp <| by
        calc _ = ((overMonadIsoApp U f ((Over.pullback f).obj Y')).hom ≫
                TD.map (FA.map eY'_over.hom)) ≫ TD.map eP.hom ≫ P.a := by
              rw [TD.map_comp]; simp only [assoc]
          _ = FA.map (TC.map eY'_over.hom) ≫
                ((overMonadIsoApp U f P').hom ≫ TD.map eP.hom ≫ P.a) := by
              rw [← overMonadIsoApp_naturality U f eY'_over.hom]; simp only [assoc]; rfl
          _ = (FA.map aY ≫ FA.map eY'_over.hom) ≫ eP.hom := by rw [← hact_r, ← assoc, hY_map]
          _ = (FA.map aY ≫ (overPullbackIsoApp U f Y').hom) ≫ eFull.hom := by
              dsimp only [eFull]; simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
                assoc, Iso.hom_inv_id_assoc]
          _ = _ := by rw [hCY]; simp only [assoc]
    have hcomp : TD.map (overPullbackIsoApp U f Y').hom ≫ TD.map eFull.hom =
        TD.map (FA.map eY'_over.hom ≫ eP.hom) := by
      rw [← TD.map_comp]; dsimp only [eFull]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.hom_inv_id_assoc]
    exact (cancel_epi (TD.map (overPullbackIsoApp U f Y').hom)).mp (by rw [← assoc, hcomp, hkey])⟩
  exact (isEffectiveDescent_iff_isEquivalence_comparison (U.map f)).mpr Functor.IsEquivalence.mk

end FaithfulPullbackPreservation

section ForgetfulPreservation

universe u
variable {X : Type u} [Preorder X]

private lemma preord_hom_apply {A B : Preord.{u}} {f g : A ⟶ B} (h : f = g) (a : A) : f a = g a :=
  congrFun (congrArg (fun k : A ⟶ B ↦ (k : A → B)) h) a
private lemma fam_hom_apply {α β : FormalCoproduct.{u} X} {f g : α ⟶ β} (h : f = g) (i : α.I) :
    f.f i = g.f i := congrFun (congrArg FormalCoproduct.Hom.f h) i
private lemma fam_hom_ext {α β : FormalCoproduct.{u} X} {f g : α ⟶ β} (h : ∀ i, f.f i = g.f i) :
    f = g := FormalCoproduct.hom_ext (funext h) fun _ ↦ Subsingleton.elim _ _

private instance instFaithfulLaxCommaToPreord : (laxCommaToPreord X).Faithful :=
  ⟨fun h ↦ LaxCommaPreord.Hom.ext h⟩
private instance instFaithfulLaxCommaToFam : (laxCommaToFam X).Faithful :=
  ⟨fun h ↦ LaxCommaPreord.Hom.ext (Preord.ext fun a ↦ fam_hom_apply h a)⟩
private instance instFaithfulProdFamToPreord : (prodFamToPreord X).Faithful :=
  ⟨fun h ↦ PreordProdFam.Hom.ext h⟩
private instance instFaithfulProdFamToFam : (prodFamToFam X).Faithful :=
  ⟨fun h ↦ PreordProdFam.Hom.ext (Preord.ext fun a ↦ fam_hom_apply h a)⟩

private instance instPreservesPullbacksProdFamToPreord [HasLocalBinaryMeets X] :
    PreservesLimitsOfShape WalkingCospan (prodFamToPreord X) where
  preservesLimit {K} := by
    let F := prodFamToPreord X
    let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
    have : PreservesLimit (cospan f g) F :=
      preservesLimit_of_preserves_limit_cone (PreordProdFam.isLimitPullbackCone f g)
        ((IsLimit.postcomposeHomEquiv (diagramIsoCospan (cospan f g ⋙ F)) _) <|
          IsLimit.ofIsoLimit (preordIsLimitPullbackCone (F.map f) (F.map g))
            (Cone.ext (Iso.refl _) (by rintro (_ | _ | _) <;> exact Preord.ext fun _ ↦ rfl)))
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm

private instance instPreservesPullbacksProdFamToFam [HasLocalBinaryMeets X] :
    PreservesLimitsOfShape WalkingCospan (prodFamToFam X) where
  preservesLimit {K} := by
    let F := prodFamToFam X
    let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
    let cF : PullbackCone (F.map f) (F.map g) :=
      PullbackCone.mk (W := F.obj (PreordProdFam.pullbackCone f g).pt)
        (F.map (PreordProdFam.pullbackCone f g).fst) (F.map (PreordProdFam.pullbackCone f g).snd)
        (by rw [← F.map_comp, ← F.map_comp, (PreordProdFam.pullbackCone f g).condition])
    let hcF : IsLimit cF := PullbackCone.IsLimit.mk cF.condition
      (fun s ↦
        have hc (z : s.pt.I) : f.hom (s.fst.f z) = g.hom (s.snd.f z) :=
          fam_hom_apply s.condition z
        ⟨fun z ↦ ⟨(s.fst.f z, s.snd.f z), hc z⟩, fun z ↦ homOfLE (le_localMeet (f.le_val _)
          (hc z ▸ g.le_val _) (leOfHom (s.fst.φ z)) (leOfHom (s.snd.φ z)))⟩)
      (fun _ ↦ fam_hom_ext fun _ ↦ rfl) (fun _ ↦ fam_hom_ext fun _ ↦ rfl)
      (fun _ _ h₁ h₂ ↦ fam_hom_ext fun z ↦ Subtype.ext (Prod.ext
        (fam_hom_apply h₁ z) (fam_hom_apply h₂ z)))
    have : PreservesLimit (cospan f g) F :=
      preservesLimit_of_preserves_limit_cone (PreordProdFam.isLimitPullbackCone f g)
        ((IsLimit.postcomposeHomEquiv (diagramIsoCospan (cospan f g ⋙ F)) _) <|
          IsLimit.ofIsoLimit hcF (Cone.ext (Iso.refl _) (by
            rintro (_ | _ | _) <;> (dsimp [F, cF, diagramIsoCospan]; simp))))
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm

private instance instPreservesPullbacksLaxCommaToPreord [HasLocalBinaryMeets X] :
    PreservesLimitsOfShape WalkingCospan (laxCommaToPreord X) :=
  show PreservesLimitsOfShape WalkingCospan (laxCommaToProdFam X ⋙ prodFamToPreord X) from
    inferInstance

private instance instPreservesPullbacksLaxCommaToFam [HasLocalBinaryMeets X] :
    PreservesLimitsOfShape WalkingCospan (laxCommaToFam X) :=
  show PreservesLimitsOfShape WalkingCospan (laxCommaToProdFam X ⋙ prodFamToFam X) from
    inferInstance

private def constPreord {A : Preord.{u}} (a : A) : Preord.of PUnit.{u + 1} ⟶ A :=
  Preord.ofHom ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩

private lemma isPullback_preord_ext {P A B C : Preord.{u}} {fst : P ⟶ C} {snd : P ⟶ A}
    {g : C ⟶ B} {f : A ⟶ B} (sq : IsPullback fst snd g f) {p₁ p₂ : P}
    (h₁ : fst p₁ = fst p₂) (h₂ : snd p₁ = snd p₂) : p₁ = p₂ :=
  preord_hom_apply (sq.hom_ext (Preord.ext fun _ ↦ h₁) (Preord.ext fun _ ↦ h₂) :
    constPreord p₁ = constPreord p₂) PUnit.unit

private def fin2Pair {A : Preord.{u}} {a₀ a₁ : A} (h : a₀ ≤ a₁) :
    Preord.of (ULift.{u} (Fin 2)) ⟶ A :=
  Preord.ofHom ⟨fun i ↦ if i.down = 0 then a₀ else a₁, fun ⟨i⟩ ⟨j⟩ hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact h | exact absurd hij (by decide)⟩

private lemma isPullback_preord_le_iff {P A B C : Preord.{u}} {fst : P ⟶ C} {snd : P ⟶ A}
    {g : C ⟶ B} {f : A ⟶ B} (sq : IsPullback fst snd g f) {p q : P} :
    p ≤ q ↔ fst p ≤ fst q ∧ snd p ≤ snd q := by
  refine ⟨fun h ↦ ⟨fst.hom.monotone h, snd.hom.monotone h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  let l : Preord.of (ULift.{u} (Fin 2)) ⟶ P := sq.lift (fin2Pair h₁) (fin2Pair h₂)
    (Preord.ext fun ⟨i⟩ ↦ by fin_cases i <;> exact preord_hom_apply sq.w _)
  have hl0 : l ⟨0⟩ = p := isPullback_preord_ext sq
    (preord_hom_apply (sq.lift_fst _ _ _) _) (preord_hom_apply (sq.lift_snd _ _ _) _)
  have hl1 : l ⟨1⟩ = q := isPullback_preord_ext sq
    (preord_hom_apply (sq.lift_fst _ _ _) _) (preord_hom_apply (sq.lift_snd _ _ _) _)
  rw [← hl0, ← hl1]; exact l.hom.monotone (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ by decide)

private lemma laxCommaPullback_le_val [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} {g : C ⟶ B} {f : A ⟶ B} (p : (pullback g f).base)
    {x : X} (h₁ : x ≤ C.val ((pullback.fst g f).hom p))
    (h₂ : x ≤ A.val ((pullback.snd g f).hom p)) : x ≤ (pullback g f).val p := by
  let Z : LaxCommaPreord X := ⟨Preord.of PUnit.{u + 1}, ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩⟩
  let l₁ : Z ⟶ C := ⟨constPreord ((pullback.fst g f).hom p), fun _ ↦ h₁⟩
  let l₂ : Z ⟶ A := ⟨constPreord ((pullback.snd g f).hom p), fun _ ↦ h₂⟩
  have hcond : l₁ ≫ g = l₂ ≫ f := LaxCommaPreord.Hom.ext (Preord.ext fun _ ↦
    preord_hom_apply (congrArg LaxCommaPreord.Hom.hom (pullback.condition (f := g) (g := f))) p)
  exact ((pullback.lift l₁ l₂ hcond).le_val PUnit.unit).trans_eq (congrArg (pullback g f).val
    (isPullback_preord_ext ((IsPullback.of_hasPullback g f).map (laxCommaToPreord X))
      (preord_hom_apply (congrArg LaxCommaPreord.Hom.hom (pullback.lift_fst l₁ l₂ hcond)) _)
      (preord_hom_apply (congrArg LaxCommaPreord.Hom.hom (pullback.lift_snd l₁ l₂ hcond)) _)))

private lemma laxCommaPullback_le_iff [HasLocalBinaryMeets X]
    {A B C : LaxCommaPreord X} {g : C ⟶ B} {f : A ⟶ B} {p q : (pullback g f).base} :
    p ≤ q ↔ (pullback.fst g f).hom p ≤ (pullback.fst g f).hom q ∧
      (pullback.snd g f).hom p ≤ (pullback.snd g f).hom q :=
  isPullback_preord_le_iff ((IsPullback.of_hasPullback g f).map (laxCommaToPreord X))

private lemma prodFamPullback_le_val [HasLocalBinaryMeets X]
    {A B C : PreordProdFam X} {g : C ⟶ B} {f : A ⟶ B} (p : (pullback g f).base)
    {x : X} (h₁ : x ≤ C.val ((pullback.fst g f).hom p))
    (h₂ : x ≤ A.val ((pullback.snd g f).hom p)) : x ≤ (pullback g f).val p := by
  let Z : PreordProdFam X := ⟨Preord.of PUnit.{u + 1}, fun _ ↦ x⟩
  let l₁ : Z ⟶ C := ⟨constPreord ((pullback.fst g f).hom p), fun _ ↦ h₁⟩
  let l₂ : Z ⟶ A := ⟨constPreord ((pullback.snd g f).hom p), fun _ ↦ h₂⟩
  have hcond : l₁ ≫ g = l₂ ≫ f := PreordProdFam.Hom.ext (Preord.ext fun _ ↦
    preord_hom_apply (congrArg PreordProdFam.Hom.hom (pullback.condition (f := g) (g := f))) p)
  exact ((pullback.lift l₁ l₂ hcond).le_val PUnit.unit).trans_eq (congrArg (pullback g f).val
    (isPullback_preord_ext ((IsPullback.of_hasPullback g f).map (prodFamToPreord X))
      (preord_hom_apply (congrArg PreordProdFam.Hom.hom (pullback.lift_fst l₁ l₂ hcond)) _)
      (preord_hom_apply (congrArg PreordProdFam.Hom.hom (pullback.lift_snd l₁ l₂ hcond)) _)))

private lemma prodFamPullback_le_iff [HasLocalBinaryMeets X]
    {A B C : PreordProdFam X} {g : C ⟶ B} {f : A ⟶ B} {p q : (pullback g f).base} :
    p ≤ q ↔ (pullback.fst g f).hom p ≤ (pullback.fst g f).hom q ∧
      (pullback.snd g f).hom p ≤ (pullback.snd g f).hom q :=
  isPullback_preord_le_iff ((IsPullback.of_hasPullback g f).map (prodFamToPreord X))

private noncomputable def famPullbackMkHom [HasLocalBinaryMeets X] {α β γ : FormalCoproduct.{u} X}
    (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) :
    (⟨PUnit.{u + 1}, fun _ ↦ localMeet (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a))⟩ :
      FormalCoproduct.{u} X) ⟶ pullback g f :=
  pullback.lift
    ⟨fun _ ↦ c, fun _ ↦ homOfLE (localMeet_le_left (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩
    ⟨fun _ ↦ a, fun _ ↦ homOfLE (localMeet_le_right (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩
    (fam_hom_ext fun _ ↦ h)

private noncomputable def famPullbackMk [HasLocalBinaryMeets X] {α β γ : FormalCoproduct.{u} X}
    (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) : (pullback g f).I :=
  (famPullbackMkHom g f c a h).f PUnit.unit

private lemma famPullbackMk_fst [HasLocalBinaryMeets X] {α β γ : FormalCoproduct.{u} X}
    (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) :
    (pullback.fst g f).f (famPullbackMk g f c a h) = c :=
  fam_hom_apply (pullback.lift_fst _ _ _ : famPullbackMkHom g f c a h ≫ pullback.fst g f =
    ⟨fun _ ↦ c, fun _ ↦ homOfLE (localMeet_le_left (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩)
    PUnit.unit

private lemma famPullbackMk_snd [HasLocalBinaryMeets X] {α β γ : FormalCoproduct.{u} X}
    (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) :
    (pullback.snd g f).f (famPullbackMk g f c a h) = a :=
  fam_hom_apply (pullback.lift_snd _ _ _ : famPullbackMkHom g f c a h ≫ pullback.snd g f =
    ⟨fun _ ↦ a, fun _ ↦ homOfLE (localMeet_le_right (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩)
    PUnit.unit

private lemma famPullbackMk_le_obj [HasLocalBinaryMeets X] {α β γ : FormalCoproduct.{u} X}
    (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) :
    localMeet (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)) ≤
      (pullback g f).obj (famPullbackMk g f c a h) :=
  leOfHom ((famPullbackMkHom g f c a h).φ PUnit.unit)

private lemma famPullback_ext [HasLocalBinaryMeets X] {α β γ : FormalCoproduct.{u} X}
    {g : γ ⟶ β} {f : α ⟶ β} {w₁ w₂ : (pullback g f).I}
    (h₁ : (pullback.fst g f).f w₁ = (pullback.fst g f).f w₂)
    (h₂ : (pullback.snd g f).f w₁ = (pullback.snd g f).f w₂) : w₁ = w₂ := by
  have hw₁ : (pullback g f).obj w₁ ≤ β.obj (g.f ((pullback.fst g f).f w₁)) :=
    (leOfHom ((pullback.fst g f).φ w₁)).trans (leOfHom (g.φ _))
  have hw₂ : (pullback g f).obj w₂ ≤ β.obj (g.f ((pullback.fst g f).f w₁)) :=
    ((leOfHom ((pullback.fst g f).φ w₂)).trans (leOfHom (g.φ _))).trans_eq
      (congrArg (fun c ↦ β.obj (g.f c)) h₁.symm)
  exact fam_hom_apply (pullback.hom_ext (fam_hom_ext fun _ ↦ h₁) (fam_hom_ext fun _ ↦ h₂) :
    (⟨fun _ ↦ w₁, fun _ ↦ homOfLE (localMeet_le_left hw₁ hw₂)⟩ :
      (⟨PUnit.{u + 1}, fun _ ↦ localMeet hw₁ hw₂⟩ : FormalCoproduct.{u} X) ⟶ pullback g f) =
    ⟨fun _ ↦ w₂, fun _ ↦ homOfLE (localMeet_le_right hw₁ hw₂)⟩) PUnit.unit

private def DiscreteIdx (I : Type u) : Type u := I

private instance instPreorderDiscreteIdx (I : Type u) : Preorder (DiscreteIdx I) where
  le := Eq; lt _ _ := False; le_refl _ := rfl; le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h, hne⟩ ↦ hne h.symm⟩

private lemma famAlgMor_fst_eq [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X} (f : α ⟶ β)
    {Y₁ Y₂ : Over β} (φ : (Monad.comparison (Over.mapPullbackAdj f)).obj Y₁ ⟶
      (Monad.comparison (Over.mapPullbackAdj f)).obj Y₂) {p₁ p₂ : (pullback Y₁.hom f).I}
    (hfst : (pullback.fst Y₁.hom f).f p₁ = (pullback.fst Y₁.hom f).f p₂) :
    (pullback.fst Y₂.hom f).f (φ.f.left.f p₁) = (pullback.fst Y₂.hom f).f (φ.f.left.f p₂) := by
  let z := famPullbackMk (pullback.snd Y₁.hom f ≫ f) f p₁ ((pullback.snd Y₁.hom f).f p₂)
    ((fam_hom_apply (pullback.condition (f := Y₁.hom) (g := f)) p₁).symm.trans
      ((congrArg Y₁.hom.f hfst).trans
        (fam_hom_apply (pullback.condition (f := Y₁.hom) (g := f)) p₂)))
  have ha₁_eq : ((Monad.comparison (Over.mapPullbackAdj f)).obj Y₁).a.left.f z = p₂ :=
    famPullback_ext (((fam_hom_apply (overPullback_counit_fst f Y₁) z).trans
        (congrArg (pullback.fst Y₁.hom f).f (famPullbackMk_fst _ _ _ _ _))).trans hfst)
      ((fam_hom_apply (Over.w ((Monad.comparison (Over.mapPullbackAdj f)).obj Y₁).a) z).trans
        (famPullbackMk_snd _ _ _ _ _))
  have hφ := fam_hom_apply (congrArg Over.Hom.left φ.h.symm) z
  change φ.f.left.f (((Monad.comparison (Over.mapPullbackAdj f)).obj Y₁).a.left.f z) =
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y₂).a.left.f
      (((Over.mapPullbackAdj f).toMonad.map φ.f).left.f z) at hφ
  rw [← ha₁_eq, hφ]
  exact ((fam_hom_apply (overPullback_counit_fst f Y₂) _).trans
    (congrArg (pullback.fst Y₂.hom f).f ((fam_hom_apply (overMonad_map_fst f φ.f) z).trans
      (congrArg φ.f.left.f (famPullbackMk_fst _ _ _ _ _))))).symm

private lemma famPullbackIsoApp_conj_fst_eq [HasLocalBinaryMeets X]
    {C : Type (u + 1)} [Category.{u} C] [HasPullbacks C]
    (U : C ⥤ FormalCoproduct.{u} X) [PreservesLimitsOfShape WalkingCospan U]
    {A B : C} (f : A ⟶ B) {Y₁ Y₂ : Over B}
    (φ : (Monad.comparison (Over.mapPullbackAdj (U.map f))).obj ((overMapFunctor U B).obj Y₁) ⟶
      (Monad.comparison (Over.mapPullbackAdj (U.map f))).obj ((overMapFunctor U B).obj Y₂))
    {w₁ w₂ : (U.obj ((Over.pullback f).obj Y₁).left).I}
    (hfst : (U.map (pullback.fst Y₁.hom f)).f w₁ = (U.map (pullback.fst Y₁.hom f)).f w₂) :
    let m : U.obj ((Over.pullback f).obj Y₁).left ⟶ U.obj ((Over.pullback f).obj Y₂).left :=
      ((overPullbackIsoApp U f Y₁).hom ≫ φ.f ≫ (overPullbackIsoApp U f Y₂).inv).left
    (U.map (pullback.fst Y₂.hom f)).f (m.f w₁) = (U.map (pullback.fst Y₂.hom f)).f (m.f w₂) := by
  let e₂ := overPullbackIsoApp U f Y₂
  have he₁ := fun w ↦ fam_hom_apply (overPullbackIsoApp_hom_fst U f Y₁) w
  have he₂ (z) : (U.map (pullback.fst Y₂.hom f)).f (e₂.inv.left.f z) =
      (pullback.fst (U.map Y₂.hom) (U.map f)).f z :=
    (fam_hom_apply (overPullbackIsoApp_hom_fst U f Y₂) (e₂.inv.left.f z)).symm.trans
      (congrArg (pullback.fst (U.map Y₂.hom) (U.map f)).f
        (fam_hom_apply (congrArg Over.Hom.left e₂.inv_hom_id) z))
  exact (he₂ _).trans ((famAlgMor_fst_eq (U.map f) φ
    ((he₁ w₁).trans (hfst.trans (he₁ w₂).symm))).trans (he₂ _).symm)

private noncomputable def famAlgActVal [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X}
    {f : α ⟶ β} (P : (Over.mapPullbackAdj f).toMonad.Algebra)
    (p : P.A.left.I) (a : α.I) (h : f.f (P.A.hom.f p) = f.f a) : P.A.left.I :=
  P.a.left.f (famPullbackMk (P.A.hom ≫ f) f p a h)

private lemma famAlgActVal_hom [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X} {f : α ⟶ β}
    (P : (Over.mapPullbackAdj f).toMonad.Algebra) (p : P.A.left.I) (a : α.I)
    (h : f.f (P.A.hom.f p) = f.f a) : P.A.hom.f (famAlgActVal P p a h) = a :=
  (fam_hom_apply (Over.w P.a) _).trans (famPullbackMk_snd _ _ _ _ _)

private lemma famAlgActVal_unit [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X} {f : α ⟶ β}
    (P : (Over.mapPullbackAdj f).toMonad.Algebra) (p : P.A.left.I) :
    famAlgActVal P p (P.A.hom.f p) rfl = p :=
  (congrArg P.a.left.f (famPullback_ext
    ((famPullbackMk_fst ..).trans (fam_hom_apply (overAdj_unit_fst f P.A) p).symm)
    ((famPullbackMk_snd ..).trans
      (fam_hom_apply (Over.w ((Over.mapPullbackAdj f).toMonad.η.app P.A)) p).symm))).trans
    (fam_hom_apply (congrArg Over.Hom.left P.unit) p)

private lemma famAlgActVal_assoc [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X} {f : α ⟶ β}
    (P : (Over.mapPullbackAdj f).toMonad.Algebra) (p : P.A.left.I) (a₁ a₂ : α.I)
    (h₁ : f.f (P.A.hom.f p) = f.f a₁) (h₂ : f.f a₁ = f.f a₂) :
    famAlgActVal P (famAlgActVal P p a₁ h₁) a₂
        ((congrArg f.f (famAlgActVal_hom P p a₁ h₁)).trans h₂) =
      famAlgActVal P p a₂ (h₁.trans h₂) := by
  let z := famPullbackMk (pullback.snd (P.A.hom ≫ f) f ≫ f) f
    (famPullbackMk (P.A.hom ≫ f) f p a₁ h₁) a₂ ((congrArg f.f (famPullbackMk_snd ..)).trans h₂)
  have hμ : ((Over.mapPullbackAdj f).toMonad.μ.app P.A).left.f z =
      famPullbackMk (P.A.hom ≫ f) f p a₂ (h₁.trans h₂) :=
    famPullback_ext ((fam_hom_apply (overPullback_counit_fst f ((Over.map f).obj P.A)) z).trans
        ((congrArg (pullback.fst (P.A.hom ≫ f) f).f (famPullbackMk_fst ..)).trans
          ((famPullbackMk_fst ..).trans (famPullbackMk_fst ..).symm)))
      ((fam_hom_apply (Over.w ((Over.mapPullbackAdj f).toMonad.μ.app P.A)) z).trans
        ((famPullbackMk_snd ..).trans (famPullbackMk_snd ..).symm))
  have hmap : ((Over.mapPullbackAdj f).toMonad.map P.a).left.f z =
      famPullbackMk (P.A.hom ≫ f) f (famAlgActVal P p a₁ h₁) a₂
        ((congrArg f.f (famAlgActVal_hom P p a₁ h₁)).trans h₂) :=
    famPullback_ext ((fam_hom_apply (overMonad_map_fst f P.a) z).trans
        ((congrArg P.a.left.f (famPullbackMk_fst ..)).trans (famPullbackMk_fst ..).symm))
      ((fam_hom_apply (Over.w ((Over.mapPullbackAdj f).toMonad.map P.a)) z).trans
        ((famPullbackMk_snd ..).trans (famPullbackMk_snd ..).symm))
  have hass := fam_hom_apply (congrArg Over.Hom.left P.assoc) z
  change P.a.left.f (((Over.mapPullbackAdj f).toMonad.μ.app P.A).left.f z) =
    P.a.left.f (((Over.mapPullbackAdj f).toMonad.map P.a).left.f z) at hass
  rw [hμ, hmap] at hass; exact hass.symm

private def FamAlgIdx [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X} {f : α ⟶ β}
    (P : (Over.mapPullbackAdj f).toMonad.Algebra) : Type u := P.A.left.I

@[instance_reducible]
private def famAlgPreorder [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X} {f : α ⟶ β}
    (instA : Preorder α.I) (P : (Over.mapPullbackAdj f).toMonad.Algebra) :
    Preorder (FamAlgIdx P) where
  le p₁ p₂ := @LE.le α.I instA.toLE (P.A.hom.f p₁) (P.A.hom.f p₂) ∧
    ∃ h : f.f (P.A.hom.f p₁) = f.f (P.A.hom.f p₂), famAlgActVal P p₁ (P.A.hom.f p₂) h = p₂
  le_refl p := ⟨instA.le_refl _, rfl, famAlgActVal_unit P p⟩
  le_trans p₁ p₂ p₃ := fun ⟨h12, heq12, ha12⟩ ⟨h23, heq23, ha23⟩ ↦
    ⟨instA.le_trans _ _ _ h12 h23, heq12.trans heq23, by
      rw [← famAlgActVal_assoc P p₁ (P.A.hom.f p₂) (P.A.hom.f p₃) heq12 heq23]
      simp_rw [ha12]; exact ha23⟩

private lemma famAlgActVal_mono [HasLocalBinaryMeets X] {α β : FormalCoproduct.{u} X} {f : α ⟶ β}
    (instA : Preorder α.I) (P : (Over.mapPullbackAdj f).toMonad.Algebra)
    {p₁ p₂ : FamAlgIdx P} {a₁ a₂ : α.I}
    (hp : @LE.le (FamAlgIdx P) (famAlgPreorder instA P).toLE p₁ p₂)
    (ha : @LE.le α.I instA.toLE a₁ a₂)
    (h₁ : f.f (P.A.hom.f p₁) = f.f a₁) (h₂ : f.f (P.A.hom.f p₂) = f.f a₂) :
    @LE.le (FamAlgIdx P) (famAlgPreorder instA P).toLE
      (famAlgActVal P p₁ a₁ h₁) (famAlgActVal P p₂ a₂ h₂) := by
  obtain ⟨_, hp_eq, hp_act⟩ := hp
  have h1 := famAlgActVal_hom P p₁ a₁ h₁; have h2 := famAlgActVal_hom P p₂ a₂ h₂
  refine ⟨by rw [h1, h2]; exact ha, by rw [h1, h2]; exact h₁.symm.trans (hp_eq.trans h₂), ?_⟩
  have hrew : ∀ (x : P.A.left.I) (b c : α.I) (hbc : b = c) (hb : f.f (P.A.hom.f x) = f.f b),
      famAlgActVal P x b hb = famAlgActVal P x c (hb.trans (congrArg f.f hbc)) := by
    rintro x b _ rfl hb; rfl
  rw [hrew _ _ _ h2, famAlgActVal_assoc P p₁ a₁ a₂ h₁ (h₁.symm.trans (hp_eq.trans h₂)),
    ← famAlgActVal_assoc P p₁ (P.A.hom.f p₂) a₂ hp_eq h₂]
  simp_rw [hp_act]

private lemma iso_conj_cancel.{v₁, u₁} {C : Type u₁} [Category.{v₁} C] {X Y X' Y' : C}
    (e₁ : X ≅ X') (e₂ : Y ≅ Y') (g : X' ⟶ Y') :
    e₁.inv ≫ (e₁.hom ≫ g ≫ e₂.inv) ≫ e₂.hom = g := by
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]

private lemma monad_map_id_comp.{v₁, u₁} {C : Type u₁} [Category.{v₁} C] (T : Monad C)
    {X Y Z : C} (e : Z ⟶ T.obj X) (a : T.obj X ⟶ Y) :
    e ≫ a = e ≫ T.map (𝟙 X) ≫ a ≫ 𝟙 Y := by rw [T.map_id, id_comp, comp_id]

/-- The forgetful functor `laxCommaToPreord X : LaxCommaPreord X ⥤ Preord` preserves effective
descent morphisms whenever `X` locally has binary meets. -/
theorem laxCommaToPreord_preserves_isEffectiveDescent [HasLocalBinaryMeets X]
    {A B : LaxCommaPreord X} {f : A ⟶ B} (hf : IsEffectiveDescent f) :
    IsEffectiveDescent ((laxCommaToPreord X).map f) := by
  let U := laxCommaToPreord X
  let liftB : Over (U.obj B) → Over B := fun Y ↦
    Over.mk (⟨Y.hom, fun _ ↦ le_rfl⟩ : LaxCommaPreord.Hom ⟨Y.left, B.val.comp Y.hom.hom⟩ B)
  refine isEffectiveDescent_map_of_faithful_pullback U f hf liftB (fun Y ↦ Iso.refl Y)
    (fun {Y₁ Y₂} u ↦ ⟨Over.homMk ⟨u.left, fun y ↦ le_of_eq (congrArg B.val
        (preord_hom_apply (Over.w u).symm y))⟩
      (LaxCommaPreord.Hom.ext (Over.w u)), Over.OverMorphism.ext rfl⟩)
    (fun Y₁ Y₂ φ ↦ by
      let e₁ := overPullbackIsoApp U f (liftB Y₁); let e₂ := overPullbackIsoApp U f (liftB Y₂)
      let g := e₁.hom ≫ φ.f ≫ e₂.inv
      refine ⟨Over.homMk ⟨g.left, fun w ↦ laxCommaPullback_le_val (g.left w)
          (((pullback.snd (liftB Y₁).hom f).le_val w).trans ((preord_hom_apply (Over.w g) w) ▸
            (f.le_val _).trans_eq (congrArg B.val (preord_hom_apply
              (congrArg LaxCommaPreord.Hom.hom
                (pullback.condition (f := (liftB Y₂).hom) (g := f))) (g.left w)).symm)))
          (((pullback.snd (liftB Y₁).hom f).le_val w).trans_eq
            (congrArg A.val (preord_hom_apply (Over.w g) w).symm))⟩
          (LaxCommaPreord.Hom.ext (Over.w g)),
        Over.OverMorphism.ext (congrArg Over.Hom.left (iso_conj_cancel e₁ e₂ φ.f))⟩)
    (fun P ↦ by
      let P' : Over A := Over.mk (⟨P.A.hom, fun _ ↦ le_rfl⟩ :
        LaxCommaPreord.Hom ⟨P.A.left, A.val.comp P.A.hom.hom⟩ A)
      let eM := overMonadIsoApp U f P'; let g := eM.hom ≫ P.a
      exact ⟨P', Iso.refl P.A, Over.homMk ⟨g.left, fun w ↦
          ((pullback.snd (P'.hom ≫ f) f).le_val w).trans_eq
            (congrArg A.val (preord_hom_apply (Over.w g) w).symm)⟩
          (LaxCommaPreord.Hom.ext (Over.w g)),
        Over.OverMorphism.ext (congrArg Over.Hom.left
          (monad_map_id_comp (Over.mapPullbackAdj (U.map f)).toMonad eM.hom P.a))⟩)

/-- The forgetful functor `laxCommaToFam X : LaxCommaPreord X ⥤ FormalCoproduct X` preserves
effective descent morphisms whenever `X` locally has binary meets. -/
theorem laxCommaToFam_preserves_isEffectiveDescent [HasLocalBinaryMeets X]
    {A B : LaxCommaPreord X} {f : A ⟶ B} (hf : IsEffectiveDescent f) :
    IsEffectiveDescent ((laxCommaToFam X).map f) := by
  let U := laxCommaToFam X
  let liftB : Over (U.obj B) → Over B := fun Y ↦
    Over.mk (⟨Preord.ofHom ⟨Y.hom.f, fun _ _ h ↦ h ▸ le_rfl⟩, fun y ↦ leOfHom (Y.hom.φ y)⟩ :
      (⟨Preord.of (DiscreteIdx Y.left.I), ⟨Y.left.obj, fun _ _ h ↦ h ▸ le_rfl⟩⟩ :
        LaxCommaPreord X) ⟶ B)
  refine isEffectiveDescent_map_of_faithful_pullback U f hf liftB (fun Y ↦ Iso.refl Y)
    (fun {Y₁ Y₂} u ↦ ⟨Over.homMk
        ⟨Preord.ofHom ⟨u.left.f, fun _ _ h ↦ h ▸ rfl⟩, fun y ↦ leOfHom (u.left.φ y)⟩
        (LaxCommaPreord.Hom.ext (Preord.ext fun y ↦ fam_hom_apply (Over.w u) y)),
      Over.OverMorphism.ext (fam_hom_ext fun _ ↦ rfl)⟩)
    (fun Y₁ Y₂ φ ↦ by
      let e₁ := overPullbackIsoApp U f (liftB Y₁); let e₂ := overPullbackIsoApp U f (liftB Y₂)
      let g := e₁.hom ≫ φ.f ≫ e₂.inv
      let m : ((Over.pullback f).obj (liftB Y₁)).left.base →
          ((Over.pullback f).obj (liftB Y₂)).left.base := g.left.f
      have hm_snd (w) : (pullback.snd (liftB Y₂).hom f).hom (m w) =
          (pullback.snd (liftB Y₁).hom f).hom w := fam_hom_apply (Over.w g) w
      exact ⟨Over.homMk ⟨Preord.ofHom ⟨m, fun w₁ w₂ hw ↦ by
          obtain ⟨h1, h2⟩ := laxCommaPullback_le_iff.mp hw
          exact laxCommaPullback_le_iff.mpr
            ⟨famPullbackIsoApp_conj_fst_eq U f φ h1, by rw [hm_snd w₁, hm_snd w₂]; exact h2⟩⟩,
        fun w ↦ leOfHom (g.left.φ w)⟩ (LaxCommaPreord.Hom.ext (Preord.ext hm_snd)),
        Over.OverMorphism.ext (congrArg Over.Hom.left (iso_conj_cancel e₁ e₂ φ.f))⟩)
    (fun P ↦ by
      let instP : Preorder (FamAlgIdx P) := famAlgPreorder (inferInstance : Preorder A.base) P
      let P' : Over A := Over.mk (⟨@Preord.ofHom (FamAlgIdx P) A.base instP _
        ⟨P.A.hom.f, fun _ _ h ↦ h.1⟩, fun p ↦ leOfHom (P.A.hom.φ p)⟩ :
        (⟨@Preord.of (FamAlgIdx P) instP, ⟨P.A.left.obj, fun p₁ p₂ ⟨hle, heq, ha⟩ ↦
          ((le_localMeet (leOfHom ((P.A.hom ≫ U.map f).φ p₁))
              (heq ▸ leOfHom ((U.map f).φ (P.A.hom.f p₂))) le_rfl
              ((leOfHom (P.A.hom.φ p₁)).trans (A.val.monotone hle))).trans
            ((famPullbackMk_le_obj _ _ p₁ (P.A.hom.f p₂) heq).trans
              (leOfHom (P.a.left.φ _)))).trans_eq (congrArg P.A.left.obj ha)⟩⟩ :
          LaxCommaPreord X) ⟶ A)
      let eM := overMonadIsoApp U f P'; let g := eM.hom ≫ P.a
      let actFun : ((Over.mapPullbackAdj f).toMonad.obj P').left.base → P'.left.base := g.left.f
      have hactF_eq (w : ((Over.mapPullbackAdj f).toMonad.obj P').left.base) :
          actFun w = famAlgActVal P ((pullback.fst (P'.hom ≫ f) f).hom w)
            ((pullback.snd (P'.hom ≫ f) f).hom w) (preord_hom_apply (congrArg
              LaxCommaPreord.Hom.hom (pullback.condition (f := P'.hom ≫ f) (g := f))) w) :=
        congrArg P.a.left.f (famPullback_ext
          ((fam_hom_apply (overMonadIsoApp_hom_fst U f P') w).trans (famPullbackMk_fst ..).symm)
          ((fam_hom_apply (overMonadIsoApp_hom_snd U f P') w).trans (famPullbackMk_snd ..).symm))
      exact ⟨P', Iso.refl P.A, Over.homMk ⟨Preord.ofHom ⟨actFun, fun w₁ w₂ hw ↦ by
          obtain ⟨hp_le, ha_le⟩ := laxCommaPullback_le_iff.mp hw
          rw [hactF_eq w₁, hactF_eq w₂]
          exact famAlgActVal_mono (inferInstance : Preorder A.base) P hp_le ha_le _ _⟩,
        fun w ↦ leOfHom (g.left.φ w)⟩
        (LaxCommaPreord.Hom.ext (Preord.ext fun w ↦ fam_hom_apply (Over.w g) w)),
        Over.OverMorphism.ext (congrArg Over.Hom.left
          (monad_map_id_comp (Over.mapPullbackAdj (U.map f)).toMonad eM.hom P.a))⟩)

private lemma prodFamToPreord_preserves_isEffectiveDescent [HasLocalBinaryMeets X]
    {A B : PreordProdFam X} {f : A ⟶ B} (hf : IsEffectiveDescent f) :
    IsEffectiveDescent ((prodFamToPreord X).map f) := by
  let U := prodFamToPreord X
  let liftB : Over (U.obj B) → Over B := fun Y ↦
    Over.mk (⟨Y.hom, fun _ ↦ le_rfl⟩ : PreordProdFam.Hom ⟨Y.left, fun y ↦ B.val (Y.hom y)⟩ B)
  refine isEffectiveDescent_map_of_faithful_pullback U f hf liftB (fun Y ↦ Iso.refl Y)
    (fun {Y₁ Y₂} u ↦ ⟨Over.homMk ⟨u.left, fun y ↦ le_of_eq (congrArg B.val
        (preord_hom_apply (Over.w u).symm y))⟩
      (PreordProdFam.Hom.ext (Over.w u)), Over.OverMorphism.ext rfl⟩)
    (fun Y₁ Y₂ φ ↦ by
      let e₁ := overPullbackIsoApp U f (liftB Y₁); let e₂ := overPullbackIsoApp U f (liftB Y₂)
      let g := e₁.hom ≫ φ.f ≫ e₂.inv
      refine ⟨Over.homMk ⟨g.left, fun w ↦ prodFamPullback_le_val (g.left w)
          (((pullback.snd (liftB Y₁).hom f).le_val w).trans ((preord_hom_apply (Over.w g) w) ▸
            (f.le_val _).trans_eq (congrArg B.val (preord_hom_apply
              (congrArg PreordProdFam.Hom.hom
                (pullback.condition (f := (liftB Y₂).hom) (g := f))) (g.left w)).symm)))
          (((pullback.snd (liftB Y₁).hom f).le_val w).trans_eq
            (congrArg A.val (preord_hom_apply (Over.w g) w).symm))⟩
          (PreordProdFam.Hom.ext (Over.w g)),
        Over.OverMorphism.ext (congrArg Over.Hom.left (iso_conj_cancel e₁ e₂ φ.f))⟩)
    (fun P ↦ by
      let P' : Over A := Over.mk (⟨P.A.hom, fun _ ↦ le_rfl⟩ :
        PreordProdFam.Hom ⟨P.A.left, fun p ↦ A.val (P.A.hom p)⟩ A)
      let eM := overMonadIsoApp U f P'; let g := eM.hom ≫ P.a
      exact ⟨P', Iso.refl P.A, Over.homMk ⟨g.left, fun w ↦
          ((pullback.snd (P'.hom ≫ f) f).le_val w).trans_eq
            (congrArg A.val (preord_hom_apply (Over.w g) w).symm)⟩
          (PreordProdFam.Hom.ext (Over.w g)),
        Over.OverMorphism.ext (congrArg Over.Hom.left
          (monad_map_id_comp (Over.mapPullbackAdj (U.map f)).toMonad eM.hom P.a))⟩)

private lemma prodFamToFam_preserves_isEffectiveDescent [HasLocalBinaryMeets X]
    {A B : PreordProdFam X} {f : A ⟶ B} (hf : IsEffectiveDescent f) :
    IsEffectiveDescent ((prodFamToFam X).map f) := by
  let U := prodFamToFam X
  let liftB : Over (U.obj B) → Over B := fun Y ↦
    Over.mk (⟨Preord.ofHom ⟨Y.hom.f, fun _ _ h ↦ h ▸ le_rfl⟩, fun y ↦ leOfHom (Y.hom.φ y)⟩ :
      (⟨Preord.of (DiscreteIdx Y.left.I), Y.left.obj⟩ : PreordProdFam X) ⟶ B)
  refine isEffectiveDescent_map_of_faithful_pullback U f hf liftB (fun Y ↦ Iso.refl Y)
    (fun {Y₁ Y₂} u ↦ ⟨Over.homMk
        ⟨Preord.ofHom ⟨u.left.f, fun _ _ h ↦ h ▸ rfl⟩, fun y ↦ leOfHom (u.left.φ y)⟩
        (PreordProdFam.Hom.ext (Preord.ext fun y ↦ fam_hom_apply (Over.w u) y)),
      Over.OverMorphism.ext (fam_hom_ext fun _ ↦ rfl)⟩)
    (fun Y₁ Y₂ φ ↦ by
      let e₁ := overPullbackIsoApp U f (liftB Y₁); let e₂ := overPullbackIsoApp U f (liftB Y₂)
      let g := e₁.hom ≫ φ.f ≫ e₂.inv
      let m : ((Over.pullback f).obj (liftB Y₁)).left.base →
          ((Over.pullback f).obj (liftB Y₂)).left.base := g.left.f
      have hm_snd (w) : (pullback.snd (liftB Y₂).hom f).hom (m w) =
          (pullback.snd (liftB Y₁).hom f).hom w := fam_hom_apply (Over.w g) w
      exact ⟨Over.homMk ⟨Preord.ofHom ⟨m, fun w₁ w₂ hw ↦ by
          obtain ⟨h1, h2⟩ := prodFamPullback_le_iff.mp hw
          exact prodFamPullback_le_iff.mpr
            ⟨famPullbackIsoApp_conj_fst_eq U f φ h1, by rw [hm_snd w₁, hm_snd w₂]; exact h2⟩⟩,
        fun w ↦ leOfHom (g.left.φ w)⟩ (PreordProdFam.Hom.ext (Preord.ext hm_snd)),
        Over.OverMorphism.ext (congrArg Over.Hom.left (iso_conj_cancel e₁ e₂ φ.f))⟩)
    (fun P ↦ by
      let instP : Preorder (FamAlgIdx P) := famAlgPreorder (inferInstance : Preorder A.base) P
      let P' : Over A := Over.mk (⟨@Preord.ofHom (FamAlgIdx P) A.base instP _
        ⟨P.A.hom.f, fun _ _ h ↦ h.1⟩, fun p ↦ leOfHom (P.A.hom.φ p)⟩ :
        (⟨@Preord.of (FamAlgIdx P) instP, P.A.left.obj⟩ : PreordProdFam X) ⟶ A)
      let eM := overMonadIsoApp U f P'; let g := eM.hom ≫ P.a
      let actFun : ((Over.mapPullbackAdj f).toMonad.obj P').left.base → P'.left.base := g.left.f
      have hactF_eq (w : ((Over.mapPullbackAdj f).toMonad.obj P').left.base) :
          actFun w = famAlgActVal P ((pullback.fst (P'.hom ≫ f) f).hom w)
            ((pullback.snd (P'.hom ≫ f) f).hom w) (preord_hom_apply (congrArg
              PreordProdFam.Hom.hom (pullback.condition (f := P'.hom ≫ f) (g := f))) w) :=
        congrArg P.a.left.f (famPullback_ext
          ((fam_hom_apply (overMonadIsoApp_hom_fst U f P') w).trans (famPullbackMk_fst ..).symm)
          ((fam_hom_apply (overMonadIsoApp_hom_snd U f P') w).trans (famPullbackMk_snd ..).symm))
      exact ⟨P', Iso.refl P.A, Over.homMk ⟨Preord.ofHom ⟨actFun, fun w₁ w₂ hw ↦ by
          obtain ⟨hp_le, ha_le⟩ := prodFamPullback_le_iff.mp hw
          rw [hactF_eq w₁, hactF_eq w₂]
          exact famAlgActVal_mono (inferInstance : Preorder A.base) P hp_le ha_le _ _⟩,
        fun w ↦ leOfHom (g.left.φ w)⟩
        (PreordProdFam.Hom.ext (Preord.ext fun w ↦ fam_hom_apply (Over.w g) w)),
        Over.OverMorphism.ext (congrArg Over.Hom.left
          (monad_map_id_comp (Over.mapPullbackAdj (U.map f)).toMonad eM.hom P.a))⟩)

end ForgetfulPreservation

section Characterization

universe u
variable {X : Type u} [Preorder X]

private noncomputable def preordPbMk {A B C : Preord.{u}} (g : C ⟶ B) (f : A ⟶ B)
    (c : C) (a : A) (h : g c = f a) : (pullback g f : Preord.{u}) :=
  (pullback.lift (constPreord c) (constPreord a) (Preord.ext fun _ ↦ h)) PUnit.unit

private lemma preordPbMk_fst {A B C : Preord.{u}} (g : C ⟶ B) (f : A ⟶ B) (c : C) (a : A)
    (h : g c = f a) : pullback.fst g f (preordPbMk g f c a h) = c :=
  preord_hom_apply (pullback.lift_fst (constPreord c) (constPreord a) (Preord.ext fun _ ↦ h)) _

private lemma preordPbMk_snd {A B C : Preord.{u}} (g : C ⟶ B) (f : A ⟶ B) (c : C) (a : A)
    (h : g c = f a) : pullback.snd g f (preordPbMk g f c a h) = a :=
  preord_hom_apply (pullback.lift_snd (constPreord c) (constPreord a) (Preord.ext fun _ ↦ h)) _

private noncomputable def prodFamPbMkHom [HasLocalBinaryMeets X] {A B C : PreordProdFam X}
    (g : C ⟶ B) (f : A ⟶ B) (c : C.base) (a : A.base) (h : g.hom c = f.hom a) :
    (⟨Preord.of PUnit.{u + 1}, fun _ ↦ localMeet (g.le_val c) (h ▸ f.le_val a)⟩ :
      PreordProdFam X) ⟶ pullback g f :=
  pullback.lift ⟨constPreord c, fun _ ↦ localMeet_le_left (g.le_val c) (h ▸ f.le_val a)⟩
    ⟨constPreord a, fun _ ↦ localMeet_le_right (g.le_val c) (h ▸ f.le_val a)⟩
    (PreordProdFam.Hom.ext (Preord.ext fun _ ↦ h))

private noncomputable def prodFamPbMk [HasLocalBinaryMeets X] {A B C : PreordProdFam X}
    (g : C ⟶ B) (f : A ⟶ B) (c : C.base) (a : A.base) (h : g.hom c = f.hom a) :
    (pullback g f).base :=
  (prodFamPbMkHom g f c a h).hom PUnit.unit

private lemma prodFamPbMk_fst [HasLocalBinaryMeets X] {A B C : PreordProdFam X} (g : C ⟶ B)
    (f : A ⟶ B) (c : C.base) (a : A.base) (h : g.hom c = f.hom a) :
    (pullback.fst g f).hom (prodFamPbMk g f c a h) = c :=
  preord_hom_apply (congrArg PreordProdFam.Hom.hom (pullback.lift_fst _ _ _ :
    prodFamPbMkHom g f c a h ≫ pullback.fst g f =
      ⟨constPreord c, fun _ ↦ localMeet_le_left (g.le_val c) (h ▸ f.le_val a)⟩)) _

private lemma prodFamPbMk_snd [HasLocalBinaryMeets X] {A B C : PreordProdFam X} (g : C ⟶ B)
    (f : A ⟶ B) (c : C.base) (a : A.base) (h : g.hom c = f.hom a) :
    (pullback.snd g f).hom (prodFamPbMk g f c a h) = a :=
  preord_hom_apply (congrArg PreordProdFam.Hom.hom (pullback.lift_snd _ _ _ :
    prodFamPbMkHom g f c a h ≫ pullback.snd g f =
      ⟨constPreord a, fun _ ↦ localMeet_le_right (g.le_val c) (h ▸ f.le_val a)⟩)) _

private lemma prodFamPbMk_le_val [HasLocalBinaryMeets X] {A B C : PreordProdFam X} (g : C ⟶ B)
    (f : A ⟶ B) (c : C.base) (a : A.base) (h : g.hom c = f.hom a) :
    localMeet (g.le_val c) (h ▸ f.le_val a) ≤ (pullback g f).val (prodFamPbMk g f c a h) :=
  (prodFamPbMkHom g f c a h).le_val PUnit.unit

/-- A morphism `f` in `PreordProdFam X` (with `X` locally complete) is an effective descent
morphism if and only if both forgetful projections `(prodFamToPreord X).map f` and
`(prodFamToFam X).map f` are effective descent morphisms. -/
theorem prodFam_isEffectiveDescent_iff [IsLocallyComplete X] {A B : PreordProdFam X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      IsEffectiveDescent ((prodFamToPreord X).map f) ∧
        IsEffectiveDescent ((prodFamToFam X).map f) := by
  refine ⟨fun hf ↦ ⟨prodFamToPreord_preserves_isEffectiveDescent hf,
    prodFamToFam_preserves_isEffectiveDescent hf⟩, fun ⟨hf₁, hf₂⟩ ↦ ?_⟩
  let U₁ := prodFamToPreord X; let U₂ := prodFamToFam X
  let K := Monad.comparison (Over.mapPullbackAdj f)
  let K₁ := Monad.comparison (Over.mapPullbackAdj (U₁.map f))
  let TC := (Over.mapPullbackAdj f).toMonad; let TD := (Over.mapPullbackAdj (U₁.map f)).toMonad
  let FA := overMapFunctor U₁ A
  have hPair : ∀ b₀ b₁ : B.base, b₀ ≤ b₁ →
      ∃ a₀ a₁ : A.base, a₀ ≤ a₁ ∧ f.hom a₀ = b₀ ∧ f.hom a₁ = b₁ :=
    (preord_isDescent_iff (U₁.map f)).mp hf₁.isDescent
  obtain ⟨hFamDesc, hCocycle⟩ := (formalCoproduct_isEffectiveDescent_iff (U₂.map f)).mp hf₂
  obtain ⟨hSurj₀, hJoin⟩ := (formalCoproduct_isDescent_iff (U₂.map f)).mp hFamDesc
  have hSurj : Function.Surjective f.hom := hSurj₀
  have hDesc : IsDescent f := (isDescent_iff_slice_coequalizer f).mpr fun X₀ W e he ↦ by
    have he_eq (x : X₀.left.base) (a₁ a₂ : A.base)
        (h₁ : X₀.hom.hom x = f.hom a₁) (h₂ : X₀.hom.hom x = f.hom a₂) :
        e.left.hom (prodFamPbMk X₀.hom f x a₁ h₁) =
          e.left.hom (prodFamPbMk X₀.hom f x a₂ h₂) := by
      let Z : Over B := Over.mk (⟨constPreord (X₀.hom.hom x), fun _ ↦ localBot_le_self _⟩ :
        (⟨Preord.of PUnit.{u + 1}, fun _ ↦ localBot (B.val (X₀.hom.hom x))⟩ :
          PreordProdFam X) ⟶ B)
      let mkG (a : A.base) (ha : X₀.hom.hom x = f.hom a) :
          Z ⟶ (Over.map f).obj ((Over.pullback f).obj X₀) :=
        Over.homMk ⟨constPreord (prodFamPbMk X₀.hom f x a ha), fun _ ↦ localBot_le
            (((pullback.fst X₀.hom f).le_val _).trans ((X₀.hom.le_val _).trans_eq
              (congrArg B.val (congrArg X₀.hom.hom (prodFamPbMk_fst X₀.hom f x a ha)))))⟩
          (PreordProdFam.Hom.ext (Preord.ext fun _ ↦
            (congrArg f.hom (prodFamPbMk_snd X₀.hom f x a ha)).trans ha.symm))
      exact preord_hom_apply (congrArg PreordProdFam.Hom.hom (congrArg Over.Hom.left
        (he Z (mkG a₁ h₁) (mkG a₂ h₂) (Over.OverMorphism.ext (PreordProdFam.Hom.ext
          (Preord.ext fun _ ↦ (prodFamPbMk_fst _ _ _ _ _).trans
            (prodFamPbMk_fst _ _ _ _ _).symm)))))) PUnit.unit
    let uFun (x : X₀.left.base) : W.left.base :=
      e.left.hom (prodFamPbMk X₀.hom f x (hSurj (X₀.hom.hom x)).choose
        (hSurj (X₀.hom.hom x)).choose_spec.symm)
    have hu_w (x) : W.hom.hom (uFun x) = X₀.hom.hom x :=
      (preord_hom_apply (congrArg PreordProdFam.Hom.hom (Over.w e)) _).trans
        ((congrArg f.hom (prodFamPbMk_snd _ _ _ _ _)).trans (hSurj (X₀.hom.hom x)).choose_spec)
    refine ⟨Over.homMk ⟨Preord.ofHom ⟨uFun, fun x₀ x₁ hx ↦ by
          obtain ⟨a₀, a₁, ha, h₀, h₁⟩ := hPair _ _ (X₀.hom.hom.hom.monotone hx)
          dsimp only [uFun]; rw [he_eq x₀ _ a₀ _ h₀.symm, he_eq x₁ _ a₁ _ h₁.symm]
          exact e.left.hom.hom.monotone (prodFamPullback_le_iff.mpr
            ⟨by rw [prodFamPbMk_fst, prodFamPbMk_fst]; exact hx,
             by rw [prodFamPbMk_snd, prodFamPbMk_snd]; exact ha⟩)⟩,
        fun x ↦ (hJoin (X₀.hom.hom x) (X₀.left.val x) (X₀.hom.le_val x)).2.2 (W.left.val (uFun x))
          ((W.hom.le_val (uFun x)).trans_eq (congrArg B.val (hu_w x))) <| by
            rintro z ⟨a, ha, rfl⟩; have ha' : f.hom a = X₀.hom.hom x := ha
            exact ((le_localMeet (X₀.hom.le_val x) (ha'.symm ▸ f.le_val a)
                (localMeet_le_left _ _) (localMeet_le_right _ _)).trans
              ((prodFamPbMk_le_val X₀.hom f x a ha'.symm).trans (e.left.le_val _))).trans_eq
                (congrArg W.left.val (he_eq x a _ ha'.symm _))⟩
        (PreordProdFam.Hom.ext (Preord.ext hu_w)),
      Over.OverMorphism.ext (PreordProdFam.Hom.ext (Preord.ext fun p ↦
        (he_eq _ _ _ _ _).trans (congrArg e.left.hom
          (isPullback_preord_ext ((IsPullback.of_hasPullback X₀.hom f).map U₁)
            (prodFamPbMk_fst X₀.hom f ((pullback.fst X₀.hom f).hom p)
              ((pullback.snd X₀.hom f).hom p) (preord_hom_apply (congrArg PreordProdFam.Hom.hom
                (pullback.condition (f := X₀.hom) (g := f))) p)).symm
            (prodFamPbMk_snd _ _ _ _ _).symm).symm))),
      fun u' hu' ↦ Over.OverMorphism.ext (PreordProdFam.Hom.ext (Preord.ext fun x ↦
        (congrArg u'.left.hom (prodFamPbMk_fst X₀.hom f x (hSurj (X₀.hom.hom x)).choose
          (hSurj (X₀.hom.hom x)).choose_spec.symm)).symm.trans (preord_hom_apply
          (congrArg PreordProdFam.Hom.hom (congrArg Over.Hom.left hu')) _)))⟩
  have : K₁.IsEquivalence := (isEffectiveDescent_iff_isEquivalence_comparison (U₁.map f)).mp hf₁
  have : K.EssSurj := ⟨fun P ↦ by
    let P₁ : TD.Algebra :=
      { A := FA.obj P.A, a := (overMonadIsoApp U₁ f P.A).inv ≫ FA.map P.a
        unit := by
          rw [← overMonadIsoApp_η U₁ f P.A, assoc, Iso.hom_inv_id_assoc, ← FA.map_comp, P.unit,
            FA.map_id P.A]
        assoc := by
          have hgoal : (overMonadIsoApp U₁ f (TC.obj P.A)).hom ≫
              TD.map (overMonadIsoApp U₁ f P.A).hom ≫
                (TD.map ((overMonadIsoApp U₁ f P.A).inv ≫ FA.map P.a) ≫
                  (overMonadIsoApp U₁ f P.A).inv ≫ FA.map P.a) =
              (overMonadIsoApp U₁ f (TC.obj P.A)).hom ≫
                TD.map (overMonadIsoApp U₁ f P.A).hom ≫
                  (TD.μ.app (FA.obj P.A) ≫ (overMonadIsoApp U₁ f P.A).inv ≫ FA.map P.a) := by
            calc _ = ((overMonadIsoApp U₁ f (TC.obj P.A)).hom ≫ TD.map (FA.map P.a)) ≫
                    (overMonadIsoApp U₁ f P.A).inv ≫ FA.map P.a := by
                  rw [TD.map_comp, ← assoc (TD.map (overMonadIsoApp U₁ f P.A).hom),
                    ← assoc (TD.map (overMonadIsoApp U₁ f P.A).hom), ← TD.map_comp,
                    Iso.hom_inv_id, TD.map_id, id_comp, assoc]
              _ = (FA.map (TC.μ.app P.A) ≫ (overMonadIsoApp U₁ f P.A).hom) ≫
                    (overMonadIsoApp U₁ f P.A).inv ≫ FA.map P.a := by
                  rw [← overMonadIsoApp_naturality U₁ f P.a, assoc, Iso.hom_inv_id_assoc,
                    ← FA.map_comp, ← P.assoc, FA.map_comp, assoc, Iso.hom_inv_id_assoc]
              _ = _ := by rw [overMonadIsoApp_μ U₁ f P.A]; simp only [assoc]; rfl
          exact ((cancel_epi (TD.map (overMonadIsoApp U₁ f P.A).hom)).mp
            ((cancel_epi (overMonadIsoApp U₁ f (TC.obj P.A)).hom).mp hgoal)).symm }
    let Y₁ := K₁.objPreimage P₁; let e₁ : K₁.obj Y₁ ≅ P₁ := K₁.objObjPreimageIso P₁
    let e₁_over : (Over.pullback (U₁.map f)).obj Y₁ ≅ FA.obj P.A := TD.forget.mapIso e₁
    let S_y (y : Y₁.left) : Set X := { x : X | ∃ (a : A.base) (h : Y₁.hom y = f.hom a),
      x = P.A.left.val (e₁_over.hom.left (preordPbMk Y₁.hom (U₁.map f) y a h)) }
    let Y : Over B := Over.mk (⟨Y₁.hom, fun y ↦ localSup_le_bound _ _⟩ :
      PreordProdFam.Hom ⟨Y₁.left, fun y ↦ localSup (B.val (Y₁.hom y)) (S_y y)⟩ B)
    let e₁' : K₁.obj ((overMapFunctor U₁ B).obj Y) ≅ P₁ := e₁
    let e₁_over' : (Over.pullback (U₁.map f)).obj ((overMapFunctor U₁ B).obj Y) ≅ FA.obj P.A :=
      TD.forget.mapIso e₁'
    let ePre : FA.obj ((Over.pullback f).obj Y) ≅ FA.obj P.A :=
      overPullbackIsoApp U₁ f Y ≪≫ e₁_over'
    have he₁_w : ∀ z : ((Over.pullback (U₁.map f)).obj Y₁).left,
        P.A.hom.hom (e₁_over.hom.left z) = pullback.snd Y₁.hom (U₁.map f) z :=
      preord_hom_apply (Over.w e₁_over.hom)
    have hAct_e₁ (y : Y₁.left) (a₁ a₂ : A.base)
        (h₁ : Y₁.hom y = (U₁.map f) a₁) (h₂ : Y₁.hom y = (U₁.map f) a₂) :
        let p₁ : P.A.left.base := e₁_over.hom.left (preordPbMk Y₁.hom (U₁.map f) y a₁ h₁)
        have hp₁ : (P.A.hom ≫ f).hom p₁ = f.hom a₂ :=
          (congrArg (U₁.map f) ((he₁_w _).trans
            (preordPbMk_snd Y₁.hom (U₁.map f) y a₁ h₁))).trans (h₁.symm.trans h₂)
        P.a.left.hom (prodFamPbMk (P.A.hom ≫ f) f p₁ a₂ hp₁) =
          e₁_over.hom.left (preordPbMk Y₁.hom (U₁.map f) y a₂ h₂) := by
      intro p₁ hp₁
      let q := preordPbMk (pullback.snd Y₁.hom (U₁.map f) ≫ U₁.map f) (U₁.map f)
        (preordPbMk Y₁.hom (U₁.map f) y a₁ h₁) a₂
        ((congrArg (U₁.map f) (preordPbMk_snd _ _ y a₁ h₁)).trans (h₁.symm.trans h₂))
      have hKa : (K₁.obj Y₁).a.left q = preordPbMk Y₁.hom (U₁.map f) y a₂ h₂ :=
        isPullback_preord_ext (IsPullback.of_hasPullback Y₁.hom (U₁.map f))
          ((preord_hom_apply (overPullback_counit_fst (U₁.map f) Y₁) q).trans
            ((congrArg (pullback.fst Y₁.hom (U₁.map f)) (preordPbMk_fst _ _ _ _ _)).trans
              ((preordPbMk_fst _ _ _ _ _).trans (preordPbMk_fst _ _ _ _ _).symm)))
          ((preord_hom_apply (Over.w (K₁.obj Y₁).a) q).trans
            ((preordPbMk_snd _ _ _ _ _).trans (preordPbMk_snd _ _ _ _ _).symm))
      have hTmap : (TD.map e₁_over.hom).left q =
          (overMonadIsoApp U₁ f P.A).hom.left (prodFamPbMk (P.A.hom ≫ f) f p₁ a₂ hp₁) :=
        isPullback_preord_ext (IsPullback.of_hasPullback (U₁.map (P.A.hom ≫ f)) (U₁.map f))
          ((preord_hom_apply (overMonad_map_fst (U₁.map f) e₁_over.hom) q).trans
            ((congrArg e₁_over.hom.left (preordPbMk_fst _ _ _ _ _)).trans
              ((prodFamPbMk_fst (P.A.hom ≫ f) f p₁ a₂ hp₁).symm.trans
                (preord_hom_apply (overMonadIsoApp_hom_fst U₁ f P.A) _).symm)))
          ((preord_hom_apply (Over.w (TD.map e₁_over.hom)) q).trans
            ((preordPbMk_snd _ _ _ _ _).trans
              ((prodFamPbMk_snd (P.A.hom ≫ f) f p₁ a₂ hp₁).symm.trans
                (preord_hom_apply (overMonadIsoApp_hom_snd U₁ f P.A) _).symm)))
      have he1h := preord_hom_apply (congrArg Over.Hom.left e₁.hom.h) q
      change P.a.left.hom ((overMonadIsoApp U₁ f P.A).inv.left ((TD.map e₁_over.hom).left q)) =
        e₁_over.hom.left ((K₁.obj Y₁).a.left q) at he1h
      rw [hTmap, hKa] at he1h
      exact (congrArg P.a.left.hom (preord_hom_apply (congrArg Over.Hom.left
        (overMonadIsoApp U₁ f P.A).hom_inv_id) _)).symm.trans he1h
    have hVal_rel (w : ((Over.pullback f).obj Y).left.base) :
        AntisymmRel (· ≤ ·) (((Over.pullback f).obj Y).left.val w)
          (P.A.left.val (ePre.hom.left w)) := by
      classical
      let y := (pullback.fst Y.hom f).hom w; let a' := (pullback.snd Y.hom f).hom w
      have ha' : f.hom a' = Y₁.hom y := (preord_hom_apply
        (congrArg PreordProdFam.Hom.hom (pullback.condition (f := Y.hom) (g := f))) w).symm
      have hw_img : (overPullbackIsoApp U₁ f Y).hom.left w =
          preordPbMk Y₁.hom (U₁.map f) y a' ha'.symm :=
        isPullback_preord_ext (IsPullback.of_hasPullback Y₁.hom (U₁.map f))
          ((preord_hom_apply (overPullbackIsoApp_hom_fst U₁ f Y) w).trans
            (preordPbMk_fst ..).symm)
          ((preord_hom_apply (overPullbackIsoApp_hom_snd U₁ f Y) w).trans
            (preordPbMk_snd ..).symm)
      let σ (a : A.base) : X := if h : f.hom a = Y₁.hom y then
        P.A.left.val (e₁_over.hom.left (preordPbMk Y₁.hom (U₁.map f) y a h.symm))
        else localBot (B.val (f.hom a))
      have hσ (a) : σ a ≤ A.val a := by
        dsimp only [σ]; split_ifs with h
        · exact (P.A.hom.le_val _).trans_eq
            (congrArg A.val ((he₁_w _).trans (preordPbMk_snd Y₁.hom (U₁.map f) y a h.symm)))
        · exact localBot_le (f.le_val a)
      have hσ_pos {a} (ha : f.hom a = Y₁.hom y) :
          σ a = P.A.left.val (e₁_over.hom.left (preordPbMk Y₁.hom (U₁.map f) y a ha.symm)) := by
        simp only [σ, eq_true ha, ↓reduceDIte]
      have hσ_neg {a} (ha : f.hom a ≠ Y₁.hom y) : σ a = localBot (B.val (f.hom a)) := by
        simp only [σ, ha, ↓reduceDIte]
      have hstep (b' : B.base) (a₁ a₂ : A.base) (h₁ : f.hom a₁ = b') (h₂ : f.hom a₂ = b') :
          localMeet ((f.le_val a₂).trans_eq (congrArg B.val h₂))
            ((hσ a₁).trans ((f.le_val a₁).trans_eq (congrArg B.val h₁))) ≤
          localMeet ((hσ a₂).trans ((f.le_val a₂).trans_eq (congrArg B.val h₂)))
            ((f.le_val a₁).trans_eq (congrArg B.val h₁)) := by
        refine le_localMeet _ _ ?_ ((localMeet_le_right _ _).trans (hσ a₁))
        by_cases hby : b' = Y₁.hom y
        · subst hby
          let p₁ : P.A.left.base := e₁_over.hom.left (preordPbMk Y₁.hom (U₁.map f) y a₁ h₁.symm)
          have hp₁ : (P.A.hom ≫ f).hom p₁ = f.hom a₂ :=
            (congrArg (U₁.map f) ((he₁_w _).trans
              (preordPbMk_snd Y₁.hom (U₁.map f) y a₁ h₁.symm))).trans (h₁.trans h₂.symm)
          exact (((le_localMeet ((P.A.hom ≫ f).le_val p₁) (hp₁ ▸ f.le_val a₂)
              ((localMeet_le_right _ _).trans_eq (hσ_pos h₁)) (localMeet_le_left _ _)).trans
            ((prodFamPbMk_le_val (P.A.hom ≫ f) f p₁ a₂ hp₁).trans (P.a.left.le_val _))).trans_eq
              (congrArg P.A.left.val (hAct_e₁ y a₁ a₂ h₁.symm h₂.symm))).trans_eq (hσ_pos h₂).symm
        · exact ((localMeet_le_right _ _).trans_eq (hσ_neg (h₁.symm ▸ hby))).trans_eq
            ((congrArg (fun b ↦ localBot (B.val b)) (h₁.trans h₂.symm)).trans
              (hσ_neg (h₂.symm ▸ hby)).symm)
      have hRec := hCocycle σ hσ (fun b' a₁ a₂ h₁ h₂ ↦
        ⟨(localMeet_comm_antisymmRel _ _).1.trans ((hstep b' a₂ a₁ h₂ h₁).trans
          (localMeet_comm_antisymmRel _ _).1), hstep b' a₁ a₂ h₁ h₂⟩) (Y₁.hom y) a' ha'
      have hSet_eq :
          { x : X | ∃ a : (U₂.obj A).I, (U₂.map f).f a = Y₁.hom y ∧ x = σ a } = S_y y := by
        apply Set.ext; intro x; constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha.symm, hσ_pos ha⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha.symm, (hσ_pos ha.symm).symm⟩
      have hRec' : AntisymmRel (· ≤ ·)
          (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
            (localSup_le_bound (B.val (Y₁.hom y)) (S_y y)))
          (P.A.left.val (ePre.hom.left w)) := by
        rw [hSet_eq] at hRec
        rwa [(hσ_pos ha').trans
          (congrArg (fun z ↦ P.A.left.val (e₁_over.hom.left z)) hw_img.symm)] at hRec
      exact ⟨(le_localMeet _ _ ((pullback.snd Y.hom f).le_val w)
          ((pullback.fst Y.hom f).le_val w)).trans hRec'.1,
        hRec'.2.trans (prodFamPullback_le_val w (localMeet_le_right _ _) (localMeet_le_left _ _))⟩
    let eFull : (Over.pullback f).obj Y ≅ P.A :=
      Over.isoMk (PreordProdFam.isoMk (Over.forget _ |>.mapIso ePre) (fun w ↦ (hVal_rel w).1)
        (fun p ↦ ((hVal_rel (ePre.inv.left p)).2).trans_eq' (congrArg P.A.left.val
          (preord_hom_apply (congrArg Over.Hom.left ePre.inv_hom_id) p))))
        (PreordProdFam.Hom.ext (Over.w ePre.hom))
    refine ⟨Y, ⟨Monad.Algebra.isoMk eFull (FA.map_injective ?_)⟩⟩
    let aY : TC.obj ((Over.pullback f).obj Y) ⟶ (Over.pullback f).obj Y := (K.obj Y).a
    let aY₁ : TD.obj ((Over.pullback (U₁.map f)).obj ((overMapFunctor U₁ B).obj Y)) ⟶
        (Over.pullback (U₁.map f)).obj ((overMapFunctor U₁ B).obj Y) :=
      (K₁.obj ((overMapFunctor U₁ B).obj Y)).a
    have hE : FA.map eFull.hom = (overPullbackIsoApp U₁ f Y).hom ≫ e₁_over'.hom :=
      Over.OverMorphism.ext rfl
    have hPa : FA.map P.a = (overMonadIsoApp U₁ f P.A).hom ≫ P₁.a := by
      dsimp only [P₁]; rw [Iso.hom_inv_id_assoc]
    have he1h : TD.map e₁_over'.hom ≫ P₁.a = aY₁ ≫ e₁_over'.hom := e₁'.hom.h
    have hca : FA.map aY ≫ (overPullbackIsoApp U₁ f Y).hom =
        (overMonadIsoApp U₁ f ((Over.pullback f).obj Y)).hom ≫
          TD.map (overPullbackIsoApp U₁ f Y).hom ≫ aY₁ :=
      overPullbackIsoApp_comparison_a U₁ f Y
    change FA.map (TC.map eFull.hom ≫ P.a) = FA.map (aY ≫ eFull.hom)
    rw [FA.map_comp, FA.map_comp, hPa, ← assoc, overMonadIsoApp_naturality U₁ f eFull.hom, assoc,
      hE, CategoryTheory.Functor.map_comp, assoc, he1h, ← assoc, ← assoc,
      assoc (overMonadIsoApp U₁ f _).hom, ← hca, assoc]⟩
  obtain ⟨hFull, hFaith⟩ := (isDescent_iff f).mp hDesc
  have : K.Full := hFull; have : K.Faithful := hFaith
  exact (isEffectiveDescent_iff_isEquivalence_comparison f).mpr Functor.IsEquivalence.mk

/-- Characterization of effective descent morphisms in `LaxCommaPreord X` for a locally complete
preorder `X`: `f : A ⟶ B` is an effective descent morphism if and only if (1) `f.hom` is an
effective descent morphism in `Preord`, (2) every `b₀ ≤ b₁` and `w ≤ B.val b₀` is a local least
upper bound of `{ w ∧ A.val a₀ | a₀ ≤ a₁, f a₀ = b₀, f a₁ = b₁ }` in `↓ B.val b₀`, and (3) every
descent-compatible family `σ ≤ A.val` is recovered by fiberwise local joins. -/
theorem laxComma_isEffectiveDescent_iff [IsLocallyComplete X]
    {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      IsEffectiveDescent f.hom ∧
      (∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁) (w : X) (hw : w ≤ B.val b₀),
        IsLocalLUB (B.val b₀)
          { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀) (_ : f.hom a₁ = b₁),
            z = localMeet hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) } w) ∧
      (∀ (σ : A.base → X) (hσ : ∀ a, σ a ≤ A.val a),
        (∀ (b : B.base) (a a' : A.base) (ha : f.hom a = b) (ha' : f.hom a' = b),
          AntisymmRel (· ≤ ·)
            (localMeet ((hσ a').trans ((f.le_val a').trans_eq (congrArg B.val ha')))
              ((f.le_val a).trans_eq (congrArg B.val ha)))
            (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              ((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha))))) →
        ∀ (b : B.base) (a' : A.base) (ha' : f.hom a' = b),
          AntisymmRel (· ≤ ·)
            (localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              (localSup_le_bound (B.val b) { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a }))
            (σ a')) := by
  let U := laxCommaToProdFam X
  constructor
  · intro hf
    have hf₁ : IsEffectiveDescent f.hom := laxCommaToPreord_preserves_isEffectiveDescent hf
    have hf₂ : IsEffectiveDescent ((laxCommaToFam X).map f) :=
      laxCommaToFam_preserves_isEffectiveDescent hf
    have hfU : IsEffectiveDescent (U.map f) :=
      (prodFam_isEffectiveDescent_iff (U.map f)).mpr ⟨hf₁, hf₂⟩
    have hObst := (isEffectiveDescent_iff_of_fullyFaithful_pullback U f hfU).mp hf
    refine ⟨hf₁, fun b₀ b₁ hb w hw ↦ ?_,
      ((formalCoproduct_isEffectiveDescent_iff ((laxCommaToFam X).map f)).mp hf₂).2⟩
    let S : Set X := { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀)
      (_ : f.hom a₁ = b₁), z = localMeet hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) }
    have hS_le : ∀ z ∈ S, z ≤ B.val b₀ := by
      rintro z ⟨_, _, _, _, _, rfl⟩; exact localMeet_le_bound _ _
    let E : PreordProdFam X :=
      ⟨Preord.of (ULift.{u} (Fin 2)), fun i ↦ if i.down = 0 then w else localSup (B.val b₀) S⟩
    let g : E ⟶ U.obj B := ⟨fin2Pair hb, fun ⟨i⟩ ↦ by
      fin_cases i
      · exact hw
      · exact (localSup_le_bound (B.val b₀) S).trans (B.val.monotone hb)⟩
    have hD_mono : Monotone (pullback g (U.map f)).val := fun p q hpq ↦ by
      obtain ⟨h1, h2⟩ := prodFamPullback_le_iff.mp hpq
      refine prodFamPullback_le_val q ?_
        (((pullback.snd g (U.map f)).le_val p).trans (A.val.monotone h2))
      have hcondp := preord_hom_apply
        (congrArg PreordProdFam.Hom.hom (pullback.condition (f := g) (g := U.map f))) p
      have hcondq := preord_hom_apply
        (congrArg PreordProdFam.Hom.hom (pullback.condition (f := g) (g := U.map f))) q
      rcases hpi : (pullback.fst g (U.map f)).hom p with ⟨ip⟩
      rcases hqi : (pullback.fst g (U.map f)).hom q with ⟨iq⟩
      rw [hpi, hqi] at h1
      match ip, iq with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
        exact ((pullback.fst g (U.map f)).le_val p).trans_eq (by rw [hpi])
      | ⟨0, _⟩, ⟨1, _⟩ =>
        have hp0 : f.hom ((pullback.snd g (U.map f)).hom p) = b₀ :=
          hcondp.symm.trans (congrArg g.hom hpi)
        have hq1 : f.hom ((pullback.snd g (U.map f)).hom q) = b₁ :=
          hcondq.symm.trans (congrArg g.hom hqi)
        exact (le_localMeet _ _
          (((pullback.fst g (U.map f)).le_val p).trans_eq (by rw [hpi]; rfl))
          ((pullback.snd g (U.map f)).le_val p)).trans
          ((le_localSup hS_le ⟨_, _, h2, hp0, hq1, rfl⟩).trans_eq rfl)
      | ⟨1, _⟩, ⟨0, _⟩ => exact absurd h1 (by change ¬ (1 : Fin 2) ≤ 0; decide)
    let C : LaxCommaPreord X :=
      ⟨(pullback g (U.map f)).base, ⟨(pullback g (U.map f)).val, hD_mono⟩⟩
    have hE_mono : Monotone E.val := (essImage_laxCommaToProdFam_iff E).mp
      (hObst C E g (pullback.fst g (U.map f)) (pullback.snd g (U.map f))
        (IsPullback.of_hasPullback g (U.map f)))
    exact (isLocalLUB_localSup (B.val b₀) S hS_le).of_antisymmRel
      ⟨localSup_le hS_le hw (by rintro z ⟨_, _, _, _, _, rfl⟩; exact localMeet_le_left _ _),
       hE_mono (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ by decide)⟩
  · rintro ⟨hf₁, hLub, hCoc⟩
    have hFamDesc : IsDescent ((laxCommaToFam X).map f) := (formalCoproduct_isDescent_iff _).mpr
      ⟨fun b ↦ by
        obtain ⟨a, _, _, _, _, h0, _, _⟩ :=
          (preord_isEffectiveDescent_iff f.hom).mp hf₁ b b b le_rfl le_rfl
        exact ⟨a, h0⟩,
       fun b w hw ↦ by
        have hL := hLub b b le_rfl w hw
        refine ⟨hw, ?_, fun u hub hu ↦ hL.2.2 u hub ?_⟩
        · rintro z ⟨a, ha, rfl⟩; exact hL.2.1 _ ⟨a, a, le_rfl, ha, ha, rfl⟩
        · rintro z ⟨a₀, _, _, h₀, _, rfl⟩; exact hu _ ⟨a₀, h₀, rfl⟩⟩
    have hfU : IsEffectiveDescent (U.map f) := (prodFam_isEffectiveDescent_iff (U.map f)).mpr
      ⟨hf₁, (formalCoproduct_isEffectiveDescent_iff _).mpr ⟨hFamDesc, hCoc⟩⟩
    refine (isEffectiveDescent_iff_of_fullyFaithful_pullback U f hfU).mpr fun C E g p₁ p₂ sq ↦
      (essImage_laxCommaToProdFam_iff E).mpr fun e₀ e₁ he ↦ ?_
    have hb : g.hom e₀ ≤ g.hom e₁ := g.hom.hom.monotone he
    let ub := localMeet (B.val.monotone hb) (g.le_val e₁)
    refine ((hLub _ _ hb (E.val e₀) (g.le_val e₀)).2.2 ub (localMeet_le_left _ _) ?_).trans
      (localMeet_le_right _ _)
    rintro z ⟨a₀, a₁, ha, h₀, h₁, rfl⟩
    refine le_localMeet _ _ (localMeet_le_bound _ _) ?_
    let ha₀ : A.val a₀ ≤ B.val (g.hom e₀) := (f.le_val a₀).trans_eq (congrArg B.val h₀)
    let Z₀ : PreordProdFam X := ⟨Preord.of PUnit.{u + 1}, fun _ ↦ localMeet (g.le_val e₀) ha₀⟩
    let Z₁ : PreordProdFam X := ⟨Preord.of PUnit.{u + 1}, fun _ ↦ localBot (B.val (g.hom e₁))⟩
    let c₀E : Z₀ ⟶ E := ⟨constPreord e₀, fun _ ↦ localMeet_le_left (g.le_val e₀) ha₀⟩
    let c₀A : Z₀ ⟶ U.obj A := ⟨constPreord a₀, fun _ ↦ localMeet_le_right (g.le_val e₀) ha₀⟩
    let c₀ := sq.lift c₀E c₀A (PreordProdFam.Hom.ext (Preord.ext fun _ ↦ h₀.symm))
    let c₁E : Z₁ ⟶ E := ⟨constPreord e₁, fun _ ↦ localBot_le (g.le_val e₁)⟩
    let c₁A : Z₁ ⟶ U.obj A :=
      ⟨constPreord a₁, fun _ ↦ localBot_le ((f.le_val a₁).trans_eq (congrArg B.val h₁))⟩
    let c₁ := sq.lift c₁E c₁A (PreordProdFam.Hom.ext (Preord.ext fun _ ↦ h₁.symm))
    have hc₀1 : p₁.hom (c₀.hom PUnit.unit) = e₀ :=
      preord_hom_apply (congrArg PreordProdFam.Hom.hom (sq.lift_fst c₀E c₀A _)) _
    have hc₀2 : p₂.hom (c₀.hom PUnit.unit) = a₀ :=
      preord_hom_apply (congrArg PreordProdFam.Hom.hom (sq.lift_snd c₀E c₀A _)) _
    have hc₁1 : p₁.hom (c₁.hom PUnit.unit) = e₁ :=
      preord_hom_apply (congrArg PreordProdFam.Hom.hom (sq.lift_fst c₁E c₁A _)) _
    have hc₁2 : p₂.hom (c₁.hom PUnit.unit) = a₁ :=
      preord_hom_apply (congrArg PreordProdFam.Hom.hom (sq.lift_snd c₁E c₁A _)) _
    exact ((c₀.le_val PUnit.unit).trans ((C.val.monotone
      ((isPullback_preord_le_iff (sq.map (prodFamToPreord X))).mpr
        ⟨hc₀1.symm ▸ hc₁1.symm ▸ he, hc₀2.symm ▸ hc₁2.symm ▸ ha⟩)).trans (p₁.le_val _))).trans_eq
      (congrArg E.val hc₁1)

/-- Characterization of effective descent morphisms in `LaxCommaPreord X` when `X` is both
locally complete and locally cartesian closed. -/
theorem laxComma_isEffectiveDescent_iff_of_locallyCartesianClosed
    [IsLocallyComplete X] [IsLocallyCartesianClosed X] {A B : LaxCommaPreord X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      IsEffectiveDescent f.hom ∧
        ∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁),
          IsLocalLUB (B.val b₀)
            { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁),
              f.hom a₀ = b₀ ∧ f.hom a₁ = b₁ ∧ z = A.val a₀ } (B.val b₀) := by
  rw [laxComma_isEffectiveDescent_iff]
  refine ⟨fun ⟨hf₁, hLub, _⟩ ↦ ⟨hf₁, fun b₀ b₁ hb ↦ ?_⟩, fun ⟨hf₁, hLub⟩ ↦ ?_⟩
  · have hL := hLub b₀ b₁ hb (B.val b₀) le_rfl
    refine ⟨le_rfl, fun z ⟨a₀, a₁, ha, h₀, h₁, hz⟩ ↦ hz ▸ (le_localMeet le_rfl
        ((f.le_val a₀).trans_eq (congrArg B.val h₀))
        ((f.le_val a₀).trans_eq (congrArg B.val h₀)) le_rfl).trans
        (hL.2.1 _ ⟨a₀, a₁, ha, h₀, h₁, rfl⟩),
      fun u hub hu ↦ hL.2.2 u hub fun z ⟨a₀, a₁, ha, h₀, h₁, hz⟩ ↦
        hz ▸ (localMeet_le_right _ _).trans (hu _ ⟨a₀, a₁, ha, h₀, h₁, rfl⟩)⟩
  · have hCond2 (b₀ b₁ : B.base) (hb : b₀ ≤ b₁) (w : X) (hw : w ≤ B.val b₀) :
        IsLocalLUB (B.val b₀)
          { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀) (_ : f.hom a₁ = b₁),
            z = localMeet hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) } w := by
      have hL := (IsLocallyCartesianClosed.isLocalLUB_meet hw
        (by rintro z ⟨a₀, _, _, h₀, _, rfl⟩; exact (f.le_val a₀).trans_eq (congrArg B.val h₀))
        (hLub b₀ b₁ hb)).of_antisymmRel
        ⟨localMeet_le_left hw le_rfl, le_localMeet hw le_rfl le_rfl hw⟩
      exact ⟨hw, fun z ⟨a₀, a₁, ha, h₀, h₁, hz⟩ ↦
          hz ▸ hL.2.1 _ ⟨A.val a₀, ⟨a₀, a₁, ha, h₀, h₁, rfl⟩, _, rfl⟩,
        fun u hub hu ↦ hL.2.2 u hub fun z ⟨_, ⟨a₀, a₁, ha, h₀, h₁, rfl⟩, _, hz⟩ ↦
          hz ▸ hu _ ⟨a₀, a₁, ha, h₀, h₁, rfl⟩⟩
    refine ⟨hf₁, hCond2, fun σ hσ hCompat b a' ha' ↦ ?_⟩
    let S := { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a }
    have hS : ∀ x ∈ S, x ≤ B.val b := by
      rintro x ⟨a, ha, rfl⟩; exact (hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha))
    have hDist := IsLocallyCartesianClosed.isLocalLUB_meet
      ((f.le_val a').trans_eq (congrArg B.val ha')) hS (isLocalLUB_localSup (B.val b) S hS)
    have hσ' : σ a' ≤ B.val b := (hσ a').trans ((f.le_val a').trans_eq (congrArg B.val ha'))
    refine ⟨hDist.2.2 (σ a') hσ' fun z ⟨_, ⟨a, ha, rfl⟩, _, hz⟩ ↦ hz ▸
        (le_localMeet _ _ (localMeet_le_left _ _) (localMeet_le_right _ _)).trans
          ((hCompat b a a' ha ha').2.trans (localMeet_le_left _ _)),
      (hCond2 b b le_rfl (σ a') hσ').2.2 _ (localMeet_le_bound _ _) fun z ⟨a, _, _, ha, _, hz⟩ ↦
        hz ▸ (hCompat b a a' ha ha').1.trans ((le_localMeet _ _ (localMeet_le_left _ _)
          (localMeet_le_right _ _)).trans
            (hDist.2.1 _ ⟨σ a, ⟨a, ha, rfl⟩, hS _ ⟨a, ha, rfl⟩, rfl⟩))⟩

/-- The upper fiber `{ a : A.base // x ≤ A.val a }` of an object `A : LaxCommaPreord X` over
`x : X`, viewed as a sub-preorder of `A.base`. -/
@[expose] def upperFiber (A : LaxCommaPreord X) (x : X) : Preord.{u} :=
  Preord.of { a : A.base // x ≤ A.val a }

/-- The restriction of a morphism `f : A ⟶ B` in `LaxCommaPreord X` to upper fibers over
`x : X`. -/
@[expose] def upperFiberMap {A B : LaxCommaPreord X} (f : A ⟶ B) (x : X) :
    upperFiber A x ⟶ upperFiber B x :=
  Preord.ofHom ⟨fun a ↦ ⟨f.hom a.1, a.2.trans (f.le_val a.1)⟩, fun _ _ h ↦ f.hom.hom.monotone h⟩

/-- If `f.hom : A.base ⟶ B.base` is an effective descent morphism and every upper-fiber
restriction `upperFiberMap f x` is a descent morphism in `Preord`, then `f` is an effective
descent morphism in `LaxCommaPreord X`. -/
theorem cj_one_imp_two [IsLocallyComplete X] {A B : LaxCommaPreord X} (f : A ⟶ B)
    (hf : IsEffectiveDescent f.hom) (hfx : ∀ x : X, IsDescent (upperFiberMap f x)) :
    IsEffectiveDescent f := by
  refine (laxComma_isEffectiveDescent_iff f).mpr ⟨hf, fun b₀ b₁ hb w hw ↦ ?_,
    fun σ hσ hCompat b a' ha' ↦ ?_⟩
  · obtain ⟨a₀, a₁, ha, h₀, h₁⟩ := (preord_isDescent_iff (upperFiberMap f w)).mp (hfx w)
      ⟨b₀, hw⟩ ⟨b₁, hw.trans (B.val.monotone hb)⟩ hb
    have h₀' : f.hom a₀.1 = b₀ := congrArg Subtype.val h₀
    refine ⟨hw, by rintro z ⟨_, _, _, _, _, rfl⟩; exact localMeet_le_left _ _, fun u _ hu ↦
      (le_localMeet hw ((f.le_val a₀.1).trans_eq (congrArg B.val h₀')) le_rfl a₀.2).trans
        (hu _ ⟨a₀.1, a₁.1, ha, h₀', congrArg Subtype.val h₁, rfl⟩)⟩
  · obtain ⟨aM, _, _, hM, _⟩ := (preord_isDescent_iff (upperFiberMap f (B.val b))).mp
      (hfx (B.val b)) ⟨b, le_rfl⟩ ⟨b, le_rfl⟩ le_rfl
    have hM' : f.hom aM.1 = b := congrArg Subtype.val hM
    let S := { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a }
    have hS : ∀ x ∈ S, x ≤ B.val b := by
      rintro x ⟨a, ha, rfl⟩; exact (hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha))
    have hleM {a} (ha : f.hom a = b) :
        σ a ≤ localMeet ((f.le_val a).trans_eq (congrArg B.val ha))
          ((hσ aM.1).trans ((f.le_val aM.1).trans_eq (congrArg B.val hM'))) :=
      (le_localMeet ((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha)))
        ((f.le_val aM.1).trans_eq (congrArg B.val hM')) le_rfl
        (((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha))).trans aM.2)).trans
        (hCompat b aM.1 a hM' ha).1
    have hSup_le : localSup (B.val b) S ≤ σ aM.1 := localSup_le hS (hS _ ⟨aM.1, hM', rfl⟩)
      fun _ ⟨a, ha, hx⟩ ↦ hx ▸ (hleM ha).trans (localMeet_le_right _ _)
    exact ⟨(localMeet_mono _ _ _ _ le_rfl hSup_le).trans
        ((hCompat b aM.1 a' hM' ha').2.trans (localMeet_le_left _ _)),
      (hleM ha').trans (localMeet_mono _ _ _ _ le_rfl (le_localSup hS ⟨aM.1, hM', rfl⟩))⟩

/-- For a complete preorder `X`, if `f.hom` and every upper-fiber restriction `upperFiberMap f x`
are effective descent morphisms in `Preord`, then `f` is an effective descent morphism in
`LaxCommaPreord X`. -/
theorem cln_one_imp_two [IsCompletePreorder X] {A B : LaxCommaPreord X} (f : A ⟶ B)
    (hf : IsEffectiveDescent f.hom) (hfx : ∀ x : X, IsEffectiveDescent (upperFiberMap f x)) :
    IsEffectiveDescent f :=
  cj_one_imp_two f hf fun x ↦ (hfx x).isDescent

/-- For a complete preorder `X`, if `f` is an effective descent morphism in `LaxCommaPreord X`,
then its underlying monotone map `f.hom` is an effective descent morphism in `Preord`. -/
theorem cln_two_imp_three [IsCompletePreorder X] {A B : LaxCommaPreord X} (f : A ⟶ B)
    (hf : IsEffectiveDescent f) : IsEffectiveDescent f.hom :=
  laxCommaToPreord_preserves_isEffectiveDescent hf

/-- When `X` is locally complete and every nonempty subset of every principal downset `↓ x` has a
greatest element, `f` is an effective descent morphism in `LaxCommaPreord X` if and only if
`f.hom` is an effective descent morphism and every upper-fiber restriction `upperFiberMap f x` is
a descent morphism in `Preord`. -/
theorem cj_iff_of_nonempty_iic_has_greatest [IsLocallyComplete X]
    (hMax : ∀ (x : X) (S : Set (Set.Iic x)), S.Nonempty → ∃ m ∈ S, ∀ s ∈ S, s ≤ m)
    {A B : LaxCommaPreord X} (f : A ⟶ B) :
    (IsEffectiveDescent f.hom ∧ ∀ x : X, IsDescent (upperFiberMap f x)) ↔
      IsEffectiveDescent f := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ cj_one_imp_two f h₁ h₂, fun hf ↦ ?_⟩
  obtain ⟨hf₁, hLub, _⟩ := (laxComma_isEffectiveDescent_iff f).mp hf
  refine ⟨hf₁, fun x ↦ (preord_isDescent_iff (upperFiberMap f x)).mpr fun b₀ b₁ hb ↦ ?_⟩
  let S : Set X := { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀.1)
    (_ : f.hom a₁ = b₁.1), z = localMeet b₀.2 ((f.le_val a₀).trans_eq (congrArg B.val h₀)) }
  have hS_ne : { y : Set.Iic (B.val b₀.1) | y.1 ∈ S }.Nonempty := by
    obtain ⟨a₀, a₁, ha, h₀, h₁⟩ := (preord_isDescent_iff f.hom).mp hf₁.isDescent b₀.1 b₁.1 hb
    exact ⟨⟨localMeet b₀.2 ((f.le_val a₀).trans_eq (congrArg B.val h₀)), localMeet_le_bound _ _⟩,
      a₀, a₁, ha, h₀, h₁, rfl⟩
  obtain ⟨⟨m, hm_le⟩, ⟨a₀, a₁, ha, h₀, h₁, hm_eq⟩, hm_max⟩ :=
    hMax (B.val b₀.1) { y : Set.Iic (B.val b₀.1) | y.1 ∈ S } hS_ne
  have hx_le : x ≤ m := (hLub b₀.1 b₁.1 hb x b₀.2).2.2 m hm_le fun z hz ↦ by
    rcases hz with ⟨a₀', a₁', ha', h₀', h₁', rfl⟩
    exact hm_max ⟨localMeet b₀.2 ((f.le_val a₀').trans_eq (congrArg B.val h₀')),
      localMeet_le_bound _ _⟩ ⟨a₀', a₁', ha', h₀', h₁', rfl⟩
  have hxa₀ : x ≤ A.val a₀ := (hx_le.trans_eq hm_eq).trans (localMeet_le_right _ _)
  exact ⟨⟨a₀, hxa₀⟩, ⟨a₁, hxa₀.trans (A.val.monotone ha)⟩, ha, Subtype.ext h₀, Subtype.ext h₁⟩

end Characterization

end Papers.arxiv_2407_08573
