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

import Mathlib.Data.Fin.Basic
import Papers.arxiv_2407_08573.Characterization
import Papers.arxiv_2407_08573.FamilialDescent
import Papers.arxiv_2407_08573.LaxCommaRegularEpi
import Papers.arxiv_2407_08573.PartOrdDescent
import Papers.arxiv_2407_08573.PreorderDescent

/-!
# Appendix A: Antisymmetric Setting `Pos // X`

Formalizes Appendix A (*Antisymmetry*) of *Effective descent morphisms of ordered families*
(`arXiv:2407.08573`) under standard Lean axioms for a partial order `X` and `LaxCommaPartOrd X`
($\mathsf{Pos} // X$):

1. **Preservation and reflection along $\mathsf{Pos} // X \hookrightarrow \mathsf{Ord} // X$**:
   `laxCommaPartOrd_isEffectiveDescent_of_preord`,
   `laxCommaPartOrdToPartOrd_preserves_isEffectiveDescent`,
   `laxCommaPartOrdToFam_preserves_isEffectiveDescent`, and
   `laxCommaPartOrd_isEffectiveDescent_iff_preord`.
2. **Appendix A, Theorem (1)--(3)**:
   - Part (1): `laxCommaPartOrd_isRegularEpi_imp`, `laxCommaPartOrd_isRegularEpi_of_global_isLUB`,
     `laxCommaPartOrd_isRegularEpi_iff_of_hasBinaryMeets`.
   - Part (2): `laxCommaPartOrd_isStableRegularEpi_iff`,
     `laxCommaPartOrd_isStableRegularEpi_iff_of_hasBinaryMeets`, `laxCommaPartOrd_isDescent_iff`,
     `laxCommaPartOrd_isDescent_iff_isStableRegularEpi`.
   - Part (3): `laxCommaPartOrd_isEffectiveDescent_iff`, `not_printed_appendix_thm_part3`.
3. **Appendix A, Corollary**: `laxCommaPartOrd_isEffectiveDescent_iff_of_locallyFrame`.

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`), Appendix A
(lines 1016--1125): antisymmetric setting `Pos // X`, Theorem (1)--(3), and locally-frame
Corollary.

## Formalization Notes
- **Appendix A, Theorem (1)--(2)**: When `X` is locally complete without global binary meets, the
  local-join conditions characterize descent morphisms rather than regular or pullback-stable
  regular epimorphisms (counterexamples `not_isRegularEpi_partOrd_erratumTwoFive` and
  `isRegularEpi_erratumTwoSix_no_global_lub` in `LaxCommaRegularEpi.lean`). Under
  `HasBinaryMeets X`, both characterizations hold verbatim.
- **Appendix A, Theorem (3)**: The printed third condition takes the join over all `a ∈ A` instead
  of the fiber `a ∈ f⁻¹(b)`. On `X = Fin 2` with `A = B` the two-element discrete poset weighted
  constantly by `1`, `f = 𝟙 A` is an effective descent morphism yet fails the printed unrestricted
  join equation (`not_printed_appendix_thm_part3`); restricting to `f⁻¹(b)` restores the
  characterization (`laxCommaPartOrd_isEffectiveDescent_iff`).
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace Papers.arxiv_2407_08573

open scoped Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section CategoricalHelpers

universe v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

private lemma iso_conj_cancel {X Y X' Y' : C} (e₁ : X ≅ X') (e₂ : Y ≅ Y') (g : X' ⟶ Y') :
    e₁.inv ≫ (e₁.hom ≫ g ≫ e₂.inv) ≫ e₂.hom = g := by
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id]
private lemma monad_map_id_comp (T : Monad C) {X Y Z : C} (e : Z ⟶ T.obj X) (a : T.obj X ⟶ Y) :
    e ≫ a = e ≫ T.map (𝟙 X) ≫ a ≫ 𝟙 Y := by rw [T.map_id, id_comp, comp_id]

private lemma isRegularEpi_of_map_of_fullyFaithful [HasPullbacks C] [HasPullbacks D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [PreservesLimitsOfShape WalkingCospan F]
    {A B : C} (f : A ⟶ B) (hf : IsRegularEpi (F.map f)) : IsRegularEpi f := by
  rw [isRegularEpi_iff_isColimit_kernelPair]
  obtain ⟨hc⟩ := (isRegularEpi_iff_isColimit_kernelPair (F.map f)).mp hf
  let sq := (IsPullback.of_hasPullback f f).map F
  have hcond (s : Cofork (pullback.fst f f) (pullback.snd f f)) :
      pullback.fst (F.map f) (F.map f) ≫ F.map s.π =
        pullback.snd (F.map f) (F.map f) ≫ F.map s.π :=
    (cancel_epi sq.isoPullback.hom).mp <| by
      rw [← assoc, sq.isoPullback_hom_fst, ← F.map_comp, s.condition, F.map_comp,
        ← assoc, sq.isoPullback_hom_snd]
  refine ⟨Cofork.IsColimit.mk _
    (fun s ↦ F.preimage (Cofork.IsColimit.desc hc (F.map s.π) (hcond s)))
    (fun s ↦ F.map_injective (by
      rw [F.map_comp, F.map_preimage]; exact Cofork.IsColimit.π_desc hc))
    (fun s m hm ↦ F.map_injective (by
      rw [F.map_preimage]; refine Cofork.IsColimit.hom_ext hc ?_
      change f ≫ m = s.π at hm
      have hfac : F.map f ≫ Cofork.IsColimit.desc hc (F.map s.π) (hcond s) = F.map s.π :=
        Cofork.IsColimit.π_desc hc
      change F.map f ≫ F.map m = F.map f ≫ Cofork.IsColimit.desc hc (F.map s.π) (hcond s)
      rw [← F.map_comp, hm, hfac]))⟩

private lemma isStableRegularEpi_of_map_of_fullyFaithful [HasPullbacks C] [HasPullbacks D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [PreservesLimitsOfShape WalkingCospan F]
    {A B : C} (f : A ⟶ B) (hf : IsStableRegularEpi (F.map f)) : IsStableRegularEpi f := by
  rw [isStableRegularEpi_iff_forall_pullback_fst]; intro Z g
  exact isRegularEpi_of_map_of_fullyFaithful F (pullback.fst g f)
    ((isStableRegularEpi_iff (F.map f)).mp hf ((IsPullback.of_hasPullback g f).map F))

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
  exact pullback.lift_fst ..
private lemma overMonad_map_fst {A B : C} (f : A ⟶ B) {X Y : Over A} (u : X ⟶ Y) :
    ((Over.mapPullbackAdj f).toMonad.map u).left ≫ pullback.fst (Y.hom ≫ f) f =
      pullback.fst (X.hom ≫ f) f ≫ u.left := by
  change ((Over.pullback f).map ((Over.map f).map u)).left ≫ _ = _
  simp only [Over.pullback_map_left]; exact pullback.lift_fst ..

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
  rw [assoc, show e₂ ≫ pullback.snd _ _ =
    pullback.snd (U.map (X.hom ≫ f)) (U.map f) from Over.w _]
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
        (overMapFunctor U A).map act' = (overMonadIsoApp U f P').hom ≫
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
    exact iso_conj_cancel ((Over.pullback (U.map f)).mapIso (eB Y₁))
      ((Over.pullback (U.map f)).mapIso (eB Y₂)) φf⟩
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

end CategoricalHelpers

section PosetHelpers

universe u
variable {X : Type u} [PartialOrder X]

private lemma partOrd_hom_congr {A B : PartOrd.{u}} {f g : A ⟶ B} (h : f = g) (a : A) :
    f a = g a := congrArg (fun k : A ⟶ B ↦ k a) h
private lemma preord_hom_congr {A B : Preord.{u}} {f g : A ⟶ B} (h : f = g) (a : A) :
    f a = g a := congrFun (congrArg (fun k : A ⟶ B ↦ (k : A → B)) h) a
private lemma laxCommaPartOrd_hom_congr {A B : LaxCommaPartOrd X} {f g : A ⟶ B} (h : f = g)
    (a : A.base) : f.hom a = g.hom a := partOrd_hom_congr (congrArg LaxCommaPartOrd.Hom.hom h) a
private lemma fam_hom_apply {α β : FormalCoproduct.{u} X} {f g : α ⟶ β} (h : f = g) (i : α.I) :
    f.f i = g.f i := congrFun (congrArg FormalCoproduct.Hom.f h) i
private lemma fam_hom_ext {α β : FormalCoproduct.{u} X} {f g : α ⟶ β} (h : ∀ i, f.f i = g.f i) :
    f = g := FormalCoproduct.hom_ext (funext h) fun _ ↦ Subsingleton.elim _ _

private structure IndiscreteBool : Type u where val : ULift.{u} Bool
private instance : Preorder IndiscreteBool.{u} where
  le _ _ := True; le_refl _ := trivial; le_trans _ _ _ _ _ := trivial
private def DiscreteIdx (I : Type u) : Type u := I
private instance instPartialOrderDiscreteIdx (I : Type u) : PartialOrder (DiscreteIdx I) where
  le := Eq; lt _ _ := False; le_refl _ := rfl; le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h; lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h, hne⟩ ↦ hne h.symm⟩
private def fin2Map {B : Type u} (b₀ b₁ : B) : Fin 2 → B | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁
private lemma fin2Map_mono {B : Type u} [Preorder B] {b₀ b₁ : B} (hb : b₀ ≤ b₁) :
    Monotone (fun x : ULift.{u} (Fin 2) ↦ fin2Map b₀ b₁ x.down) := by
  rintro ⟨i⟩ ⟨j⟩ hij
  fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hb | exact absurd hij (by decide)
private lemma exists_rel_zero_one_of_reflTransGen
    {R : ULift.{u} (Fin 2) → ULift.{u} (Fin 2) → Prop}
    (h : Relation.ReflTransGen R ⟨0⟩ ⟨1⟩) : R ⟨0⟩ ⟨1⟩ := by
  have aux : ∀ {y : ULift.{u} (Fin 2)}, Relation.ReflTransGen R ⟨0⟩ y →
      y = ⟨1⟩ → R ⟨0⟩ ⟨1⟩ := fun {y} hy ↦ by
    induction hy with
    | refl => intro h01; exact absurd (congrArg ULift.down h01) (by decide)
    | @tail b c _ hbc ih =>
      intro hc; subst hc; rcases b with ⟨bi⟩; fin_cases bi <;> [exact hbc; exact ih rfl]
  exact aux h rfl

private structure DoubledPoset (B : Type u) (b₀ : B) : Type u where val : B ⊕ ULift.{u} PUnit
private instance {B : Type u} [PartialOrder B] {b₀ : B} : PartialOrder (DoubledPoset B b₀) where
  le p q := match p.val, q.val with
    | Sum.inl x, Sum.inl y => x ≤ y | Sum.inl x, Sum.inr _ => x < b₀
    | Sum.inr _, Sum.inl y => b₀ < y | Sum.inr _, Sum.inr _ => True
  le_refl p := by rcases p with ⟨_ | _⟩ <;> [exact le_rfl; trivial]
  le_trans p q r hpq hqr := by
    rcases p with ⟨_ | _⟩ <;> rcases q with ⟨_ | _⟩ <;> rcases r with ⟨_ | _⟩ <;>
      first | exact le_trans hpq hqr | exact lt_of_le_of_lt hpq hqr
            | exact le_of_lt (lt_trans hpq hqr) | exact hpq
            | exact lt_of_lt_of_le hpq hqr | exact hqr | trivial
  le_antisymm p q hpq hqp := by
    rcases p with ⟨_ | ⟨u⟩⟩ <;> rcases q with ⟨_ | ⟨v⟩⟩
    · exact congrArg (fun t ↦ DoubledPoset.mk (Sum.inl t)) (le_antisymm hpq hqp)
    · exact (lt_asymm hpq hqp).elim
    · exact (lt_asymm hqp hpq).elim
    · cases u; cases v; rfl

private structure ReflTransPoset {B : Type u} [PartialOrder B] {R : B → B → Prop}
    (hR : ∀ {x y : B}, Relation.ReflTransGen R x y → x ≤ y) : Type u where val : B
private instance {B : Type u} [PartialOrder B] {R : B → B → Prop}
    {hR : ∀ {x y : B}, Relation.ReflTransGen R x y → x ≤ y} :
    PartialOrder (ReflTransPoset hR) where
  le a b := Relation.ReflTransGen R a.val b.val
  le_refl _ := Relation.ReflTransGen.refl; le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm a b h₁ h₂ := by
    cases a; cases b; exact congrArg ReflTransPoset.mk (le_antisymm (hR h₁) (hR h₂))

private instance instFaithfulLaxCommaPartOrdToPartOrd :
    (laxCommaPartOrdToPartOrd X).Faithful := ⟨fun h ↦ LaxCommaPartOrd.Hom.ext h⟩
private instance instFaithfulLaxCommaPartOrdToFam :
    (laxCommaPartOrdToFam X).Faithful :=
  ⟨fun h ↦ LaxCommaPartOrd.Hom.ext (PartOrd.ext fun a ↦ fam_hom_apply h a)⟩

variable [HasLocalBinaryMeets X]

private instance instPreservesPullbacksLaxCommaPartOrdToPartOrd :
    PreservesLimitsOfShape WalkingCospan (laxCommaPartOrdToPartOrd X) where
  preservesLimit {K} := by
    let F := laxCommaPartOrdToPartOrd X
    let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
    have : PreservesLimit (cospan f g) F :=
      preservesLimit_of_preserves_limit_cone (LaxCommaPartOrd.isLimitPullbackCone f g)
        ((IsLimit.postcomposeHomEquiv (diagramIsoCospan (cospan f g ⋙ F)) _) <|
          IsLimit.ofIsoLimit (partOrdIsLimitPullbackCone (F.map f) (F.map g))
            (Cone.ext (Iso.refl _) (by rintro (_ | _ | _) <;> exact PartOrd.ext fun _ ↦ rfl)))
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm

private instance instPreservesPullbacksLaxCommaPartOrdToFam :
    PreservesLimitsOfShape WalkingCospan (laxCommaPartOrdToFam X) where
  preservesLimit {K} := by
    let F := laxCommaPartOrdToFam X
    let f := K.map WalkingCospan.Hom.inl; let g := K.map WalkingCospan.Hom.inr
    let cF : PullbackCone (F.map f) (F.map g) :=
      PullbackCone.mk (W := F.obj (LaxCommaPartOrd.pullbackCone f g).pt)
        (F.map (LaxCommaPartOrd.pullbackCone f g).fst)
        (F.map (LaxCommaPartOrd.pullbackCone f g).snd)
        (by rw [← F.map_comp, ← F.map_comp, (LaxCommaPartOrd.pullbackCone f g).condition])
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
      preservesLimit_of_preserves_limit_cone (LaxCommaPartOrd.isLimitPullbackCone f g)
        ((IsLimit.postcomposeHomEquiv (diagramIsoCospan (cospan f g ⋙ F)) _) <|
          IsLimit.ofIsoLimit hcF (Cone.ext (Iso.refl _) (by
            rintro (_ | _ | _) <;> (dsimp [F, cF, diagramIsoCospan]; simp))))
    exact preservesLimit_of_iso_diagram F (diagramIsoCospan K).symm

section
variable {A B C : LaxCommaPartOrd X}
private noncomputable def lcPartOrdPbIso (f : A ⟶ B) (g : C ⟶ B) :
    Limits.pullback f g ≅ (LaxCommaPartOrd.pullbackCone f g).pt :=
  limit.isoLimitCone ⟨LaxCommaPartOrd.pullbackCone f g, LaxCommaPartOrd.isLimitPullbackCone f g⟩
private lemma lcPartOrdPbIso_hom_fst (f : A ⟶ B) (g : C ⟶ B) :
    (lcPartOrdPbIso f g).hom ≫ (LaxCommaPartOrd.pullbackCone f g).fst = Limits.pullback.fst f g :=
  limit.isoLimitCone_hom_π ⟨_, LaxCommaPartOrd.isLimitPullbackCone f g⟩ WalkingCospan.left
private lemma lcPartOrdPbIso_hom_snd (f : A ⟶ B) (g : C ⟶ B) :
    (lcPartOrdPbIso f g).hom ≫ (LaxCommaPartOrd.pullbackCone f g).snd = Limits.pullback.snd f g :=
  limit.isoLimitCone_hom_π ⟨_, LaxCommaPartOrd.isLimitPullbackCone f g⟩ WalkingCospan.right
private lemma lcPartOrdPbIso_inv_fst (f : A ⟶ B) (g : C ⟶ B) :
    (lcPartOrdPbIso f g).inv ≫ Limits.pullback.fst f g = (LaxCommaPartOrd.pullbackCone f g).fst :=
  limit.isoLimitCone_inv_π ⟨_, LaxCommaPartOrd.isLimitPullbackCone f g⟩ WalkingCospan.left
private lemma lcPartOrdPbIso_inv_snd (f : A ⟶ B) (g : C ⟶ B) :
    (lcPartOrdPbIso f g).inv ≫ Limits.pullback.snd f g = (LaxCommaPartOrd.pullbackCone f g).snd :=
  limit.isoLimitCone_inv_π ⟨_, LaxCommaPartOrd.isLimitPullbackCone f g⟩ WalkingCospan.right
private noncomputable def lcPartOrdPbMk (f : A ⟶ B) (g : C ⟶ B) (a : A.base) (c : C.base)
    (h : f.hom a = g.hom c) : (Limits.pullback f g).base :=
  (lcPartOrdPbIso f g).inv.hom ⟨(a, c), h⟩
private lemma lcPartOrdPbMk_fst (f : A ⟶ B) (g : C ⟶ B) (a : A.base) (c : C.base)
    (h : f.hom a = g.hom c) : (Limits.pullback.fst f g).hom (lcPartOrdPbMk f g a c h) = a :=
  laxCommaPartOrd_hom_congr (lcPartOrdPbIso_inv_fst f g) ⟨(a, c), h⟩
private lemma lcPartOrdPbMk_snd (f : A ⟶ B) (g : C ⟶ B) (a : A.base) (c : C.base)
    (h : f.hom a = g.hom c) : (Limits.pullback.snd f g).hom (lcPartOrdPbMk f g a c h) = c :=
  laxCommaPartOrd_hom_congr (lcPartOrdPbIso_inv_snd f g) ⟨(a, c), h⟩
private lemma lcPartOrdPb_cond (f : A ⟶ B) (g : C ⟶ B) (w : (Limits.pullback f g).base) :
    f.hom ((Limits.pullback.fst f g).hom w) = g.hom ((Limits.pullback.snd f g).hom w) :=
  laxCommaPartOrd_hom_congr (Limits.pullback.condition (f := f) (g := g)) w
private lemma lcPartOrdPb_ext {f : A ⟶ B} {g : C ⟶ B} {w₁ w₂ : (Limits.pullback f g).base}
    (h₁ : (Limits.pullback.fst f g).hom w₁ = (Limits.pullback.fst f g).hom w₂)
    (h₂ : (Limits.pullback.snd f g).hom w₁ = (Limits.pullback.snd f g).hom w₂) : w₁ = w₂ := by
  have heq : (lcPartOrdPbIso f g).hom.hom w₁ = (lcPartOrdPbIso f g).hom.hom w₂ :=
    Subtype.ext (Prod.ext
      ((laxCommaPartOrd_hom_congr (lcPartOrdPbIso_hom_fst f g) w₁).trans
        (h₁.trans (laxCommaPartOrd_hom_congr (lcPartOrdPbIso_hom_fst f g) w₂).symm))
      ((laxCommaPartOrd_hom_congr (lcPartOrdPbIso_hom_snd f g) w₁).trans
        (h₂.trans (laxCommaPartOrd_hom_congr (lcPartOrdPbIso_hom_snd f g) w₂).symm)))
  exact (laxCommaPartOrd_hom_congr (lcPartOrdPbIso f g).hom_inv_id w₁).symm.trans
    ((congrArg (lcPartOrdPbIso f g).inv.hom heq).trans
      (laxCommaPartOrd_hom_congr (lcPartOrdPbIso f g).hom_inv_id w₂))
private lemma lcPartOrdPb_le_iff {f : A ⟶ B} {g : C ⟶ B} {w₁ w₂ : (Limits.pullback f g).base} :
    w₁ ≤ w₂ ↔ (Limits.pullback.fst f g).hom w₁ ≤ (Limits.pullback.fst f g).hom w₂ ∧
      (Limits.pullback.snd f g).hom w₁ ≤ (Limits.pullback.snd f g).hom w₂ := by
  refine ⟨fun h ↦ ⟨(Limits.pullback.fst f g).hom.hom.monotone h,
    (Limits.pullback.snd f g).hom.hom.monotone h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hid (w) : (lcPartOrdPbIso f g).inv.hom ((lcPartOrdPbIso f g).hom.hom w) = w :=
    laxCommaPartOrd_hom_congr (lcPartOrdPbIso f g).hom_inv_id w
  rw [← hid w₁, ← hid w₂]; refine (lcPartOrdPbIso f g).inv.hom.hom.monotone ⟨?_, ?_⟩
  · change ((lcPartOrdPbIso f g).hom ≫ (LaxCommaPartOrd.pullbackCone f g).fst).hom w₁ ≤ _
    rwa [lcPartOrdPbIso_hom_fst]
  · change ((lcPartOrdPbIso f g).hom ≫ (LaxCommaPartOrd.pullbackCone f g).snd).hom w₁ ≤ _
    rwa [lcPartOrdPbIso_hom_snd]
private lemma lcPartOrdPb_le_val {g : C ⟶ B} {f : A ⟶ B} (p : (pullback g f).base) {x : X}
    (h₁ : x ≤ C.val ((pullback.fst g f).hom p)) (h₂ : x ≤ A.val ((pullback.snd g f).hom p)) :
    x ≤ (pullback g f).val p := by
  let Z : LaxCommaPartOrd X := ⟨PartOrd.of PUnit.{u + 1}, ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩⟩
  let l₁ : Z ⟶ C :=
    ⟨PartOrd.ofHom ⟨fun _ ↦ (pullback.fst g f).hom p, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ h₁⟩
  let l₂ : Z ⟶ A :=
    ⟨PartOrd.ofHom ⟨fun _ ↦ (pullback.snd g f).hom p, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ h₂⟩
  have hcond : l₁ ≫ g = l₂ ≫ f :=
    LaxCommaPartOrd.Hom.ext (PartOrd.ext fun _ ↦ lcPartOrdPb_cond g f p)
  exact ((pullback.lift l₁ l₂ hcond).le_val PUnit.unit).trans_eq (congrArg (pullback g f).val
    (lcPartOrdPb_ext (laxCommaPartOrd_hom_congr (pullback.lift_fst l₁ l₂ hcond) _)
      (laxCommaPartOrd_hom_congr (pullback.lift_snd l₁ l₂ hcond) _)))
end

section
variable {α β γ : FormalCoproduct.{u} X}
private noncomputable def famPbMkHom (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I)
    (h : g.f c = f.f a) :
    (⟨PUnit.{u + 1}, fun _ ↦ localMeet (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a))⟩ :
      FormalCoproduct.{u} X) ⟶ pullback g f :=
  pullback.lift
    ⟨fun _ ↦ c, fun _ ↦ homOfLE (localMeet_le_left (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩
    ⟨fun _ ↦ a, fun _ ↦ homOfLE (localMeet_le_right (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩
    (fam_hom_ext fun _ ↦ h)
private noncomputable def famPbMk (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I)
    (h : g.f c = f.f a) : (pullback g f).I := (famPbMkHom g f c a h).f PUnit.unit
private lemma famPbMk_fst (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) :
    (pullback.fst g f).f (famPbMk g f c a h) = c :=
  fam_hom_apply (pullback.lift_fst _ _ _ : famPbMkHom g f c a h ≫ pullback.fst g f =
    ⟨fun _ ↦ c, fun _ ↦ homOfLE (localMeet_le_left (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩) _
private lemma famPbMk_snd (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) :
    (pullback.snd g f).f (famPbMk g f c a h) = a :=
  fam_hom_apply (pullback.lift_snd _ _ _ : famPbMkHom g f c a h ≫ pullback.snd g f =
    ⟨fun _ ↦ a, fun _ ↦ homOfLE (localMeet_le_right (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)))⟩) _
private lemma famPbMk_le_obj (g : γ ⟶ β) (f : α ⟶ β) (c : γ.I) (a : α.I) (h : g.f c = f.f a) :
    localMeet (leOfHom (g.φ c)) (h ▸ leOfHom (f.φ a)) ≤ (pullback g f).obj (famPbMk g f c a h) :=
  leOfHom ((famPbMkHom g f c a h).φ PUnit.unit)
private lemma famPb_ext {g : γ ⟶ β} {f : α ⟶ β} {w₁ w₂ : (pullback g f).I}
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
private lemma famAlgMor_fst_eq (f : α ⟶ β) {Y₁ Y₂ : Over β}
    (φ : (Monad.comparison (Over.mapPullbackAdj f)).obj Y₁ ⟶
      (Monad.comparison (Over.mapPullbackAdj f)).obj Y₂) {p₁ p₂ : (pullback Y₁.hom f).I}
    (hfst : (pullback.fst Y₁.hom f).f p₁ = (pullback.fst Y₁.hom f).f p₂) :
    (pullback.fst Y₂.hom f).f (φ.f.left.f p₁) = (pullback.fst Y₂.hom f).f (φ.f.left.f p₂) := by
  let z := famPbMk (pullback.snd Y₁.hom f ≫ f) f p₁ ((pullback.snd Y₁.hom f).f p₂)
    ((fam_hom_apply (pullback.condition (f := Y₁.hom) (g := f)) p₁).symm.trans
      ((congrArg Y₁.hom.f hfst).trans
        (fam_hom_apply (pullback.condition (f := Y₁.hom) (g := f)) p₂)))
  have ha₁_eq : ((Monad.comparison (Over.mapPullbackAdj f)).obj Y₁).a.left.f z = p₂ :=
    famPb_ext (((fam_hom_apply (overPullback_counit_fst f Y₁) z).trans
        (congrArg (pullback.fst Y₁.hom f).f (famPbMk_fst ..))).trans hfst)
      ((fam_hom_apply (Over.w ((Monad.comparison (Over.mapPullbackAdj f)).obj Y₁).a) z).trans
        (famPbMk_snd ..))
  have hφ := fam_hom_apply (congrArg Over.Hom.left φ.h.symm) z
  change φ.f.left.f (((Monad.comparison (Over.mapPullbackAdj f)).obj Y₁).a.left.f z) =
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y₂).a.left.f
      (((Over.mapPullbackAdj f).toMonad.map φ.f).left.f z) at hφ
  rw [← ha₁_eq, hφ]
  exact ((fam_hom_apply (overPullback_counit_fst f Y₂) _).trans
    (congrArg (pullback.fst Y₂.hom f).f ((fam_hom_apply (overMonad_map_fst f φ.f) z).trans
      (congrArg φ.f.left.f (famPbMk_fst ..))))).symm
private lemma famPullbackIsoApp_conj_fst_eq {C : Type (u + 1)} [Category.{u} C] [HasPullbacks C]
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
private noncomputable def famAlgActVal {f : α ⟶ β} (P : (Over.mapPullbackAdj f).toMonad.Algebra)
    (p : P.A.left.I) (a : α.I) (h : f.f (P.A.hom.f p) = f.f a) : P.A.left.I :=
  P.a.left.f (famPbMk (P.A.hom ≫ f) f p a h)
private lemma famAlgActVal_congr {f : α ⟶ β} (P : (Over.mapPullbackAdj f).toMonad.Algebra)
    (p : P.A.left.I) {a b : α.I} (hab : a = b) (ha : f.f (P.A.hom.f p) = f.f a) :
    famAlgActVal P p a ha = famAlgActVal P p b (ha.trans (congrArg f.f hab)) := by subst hab; rfl
private lemma famAlgActVal_hom {f : α ⟶ β} (P : (Over.mapPullbackAdj f).toMonad.Algebra)
    (p : P.A.left.I) (a : α.I) (h : f.f (P.A.hom.f p) = f.f a) :
    P.A.hom.f (famAlgActVal P p a h) = a := (fam_hom_apply (Over.w P.a) _).trans (famPbMk_snd ..)
private lemma famAlgActVal_unit {f : α ⟶ β} (P : (Over.mapPullbackAdj f).toMonad.Algebra)
    (p : P.A.left.I) : famAlgActVal P p (P.A.hom.f p) rfl = p :=
  (congrArg P.a.left.f (famPb_ext
    ((famPbMk_fst ..).trans (fam_hom_apply (overAdj_unit_fst f P.A) p).symm)
    ((famPbMk_snd ..).trans
      (fam_hom_apply (Over.w ((Over.mapPullbackAdj f).toMonad.η.app P.A)) p).symm))).trans
    (fam_hom_apply (congrArg Over.Hom.left P.unit) p)
private lemma famAlgActVal_assoc {f : α ⟶ β} (P : (Over.mapPullbackAdj f).toMonad.Algebra)
    (p : P.A.left.I) (a₁ a₂ : α.I) (h₁ : f.f (P.A.hom.f p) = f.f a₁) (h₂ : f.f a₁ = f.f a₂) :
    famAlgActVal P (famAlgActVal P p a₁ h₁) a₂
        ((congrArg f.f (famAlgActVal_hom P p a₁ h₁)).trans h₂) =
      famAlgActVal P p a₂ (h₁.trans h₂) := by
  let z := famPbMk (pullback.snd (P.A.hom ≫ f) f ≫ f) f
    (famPbMk (P.A.hom ≫ f) f p a₁ h₁) a₂ ((congrArg f.f (famPbMk_snd ..)).trans h₂)
  have hμ : ((Over.mapPullbackAdj f).toMonad.μ.app P.A).left.f z =
      famPbMk (P.A.hom ≫ f) f p a₂ (h₁.trans h₂) :=
    famPb_ext ((fam_hom_apply (overPullback_counit_fst f ((Over.map f).obj P.A)) z).trans
        ((congrArg (pullback.fst (P.A.hom ≫ f) f).f (famPbMk_fst ..)).trans
          ((famPbMk_fst ..).trans (famPbMk_fst ..).symm)))
      ((fam_hom_apply (Over.w ((Over.mapPullbackAdj f).toMonad.μ.app P.A)) z).trans
        ((famPbMk_snd ..).trans (famPbMk_snd ..).symm))
  have hmap : ((Over.mapPullbackAdj f).toMonad.map P.a).left.f z =
      famPbMk (P.A.hom ≫ f) f (famAlgActVal P p a₁ h₁) a₂
        ((congrArg f.f (famAlgActVal_hom P p a₁ h₁)).trans h₂) :=
    famPb_ext ((fam_hom_apply (overMonad_map_fst f P.a) z).trans
        ((congrArg P.a.left.f (famPbMk_fst ..)).trans (famPbMk_fst ..).symm))
      ((fam_hom_apply (Over.w ((Over.mapPullbackAdj f).toMonad.map P.a)) z).trans
        ((famPbMk_snd ..).trans (famPbMk_snd ..).symm))
  have hass := fam_hom_apply (congrArg Over.Hom.left P.assoc) z
  change P.a.left.f (((Over.mapPullbackAdj f).toMonad.μ.app P.A).left.f z) =
    P.a.left.f (((Over.mapPullbackAdj f).toMonad.map P.a).left.f z) at hass
  rw [hμ, hmap] at hass; exact hass.symm
private def FamAlgIdx {f : α ⟶ β} (P : (Over.mapPullbackAdj f).toMonad.Algebra) : Type u :=
  P.A.left.I
@[instance_reducible]
private def famAlgPartialOrder {f : α ⟶ β} (instA : PartialOrder α.I)
    (P : (Over.mapPullbackAdj f).toMonad.Algebra) : PartialOrder (FamAlgIdx P) where
  le p₁ p₂ := @LE.le α.I instA.toLE (P.A.hom.f p₁) (P.A.hom.f p₂) ∧
    ∃ h : f.f (P.A.hom.f p₁) = f.f (P.A.hom.f p₂), famAlgActVal P p₁ (P.A.hom.f p₂) h = p₂
  le_refl p := ⟨instA.le_refl _, rfl, famAlgActVal_unit P p⟩
  le_trans p₁ p₂ p₃ := fun ⟨h12, heq12, ha12⟩ ⟨h23, heq23, ha23⟩ ↦
    ⟨instA.le_trans _ _ _ h12 h23, heq12.trans heq23, by
      rw [← famAlgActVal_assoc P p₁ (P.A.hom.f p₂) (P.A.hom.f p₃) heq12 heq23]
      simp_rw [ha12]; exact ha23⟩
  le_antisymm p₁ p₂ := fun ⟨h12, heq12, ha12⟩ ⟨h21, _, _⟩ ↦ by
    have hA : P.A.hom.f p₁ = P.A.hom.f p₂ := @le_antisymm α.I instA _ _ h12 h21
    rw [← ha12, famAlgActVal_congr P p₁ hA.symm heq12, famAlgActVal_unit P p₁]
private lemma famAlgActVal_mono {f : α ⟶ β} (instA : PartialOrder α.I)
    (P : (Over.mapPullbackAdj f).toMonad.Algebra) {p₁ p₂ : FamAlgIdx P} {a₁ a₂ : α.I}
    (hp : @LE.le (FamAlgIdx P) (famAlgPartialOrder instA P).toLE p₁ p₂)
    (ha : @LE.le α.I instA.toLE a₁ a₂)
    (h₁ : f.f (P.A.hom.f p₁) = f.f a₁) (h₂ : f.f (P.A.hom.f p₂) = f.f a₂) :
    @LE.le (FamAlgIdx P) (famAlgPartialOrder instA P).toLE
      (famAlgActVal P p₁ a₁ h₁) (famAlgActVal P p₂ a₂ h₂) := by
  obtain ⟨_, hp_eq, hp_act⟩ := hp
  have h1 := famAlgActVal_hom P p₁ a₁ h₁; have h2 := famAlgActVal_hom P p₂ a₂ h₂
  refine ⟨by rw [h1, h2]; exact ha, by rw [h1, h2]; exact h₁.symm.trans (hp_eq.trans h₂), ?_⟩
  rw [famAlgActVal_congr P _ h2,
    famAlgActVal_assoc P p₁ a₁ a₂ h₁ (h₁.symm.trans (hp_eq.trans h₂)),
    ← famAlgActVal_assoc P p₁ (P.A.hom.f p₂) a₂ hp_eq h₂]; simp_rw [hp_act]
end

end PosetHelpers

section EffectiveDescentTransfer

universe u
variable {X : Type u} [PartialOrder X]

/-- The full embedding `laxCommaPartOrdToPreord X : LaxCommaPartOrd X ⥤ LaxCommaPreord X` reflects
effective descent morphisms whenever `X` locally has binary meets. -/
theorem laxCommaPartOrd_isEffectiveDescent_of_preord [HasLocalBinaryMeets X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B)
    (hf : IsEffectiveDescent ((laxCommaPartOrdToPreord X).map f)) :
    IsEffectiveDescent f := by
  let F := laxCommaPartOrdToPreord X
  rw [isEffectiveDescent_iff_of_fullyFaithful_pullback F f hf]
  intro C E g p₁ p₂ hsq
  have h3 := (preord_isEffectiveDescent_iff (F.map f).hom).mp
    (laxCommaToPreord_preserves_isEffectiveDescent hf)
  have hanti : ∀ e₁ e₂ : E.base, e₁ ≤ e₂ → e₂ ≤ e₁ → e₁ = e₂ := fun e₁ e₂ h₁₂ h₂₁ ↦ by
    have hg_eq : g.hom e₁ = g.hom e₂ := @le_antisymm B.base B.base.str (g.hom e₁) (g.hom e₂)
      (g.hom.hom.monotone h₁₂) (g.hom.hom.monotone h₂₁)
    have hval_eq : E.val e₁ = E.val e₂ := le_antisymm (E.val.monotone h₁₂) (E.val.monotone h₂₁)
    obtain ⟨a, _, _, _, _, ha, _, _⟩ := h3 (g.hom e₁) (g.hom e₁) (g.hom e₁) le_rfl le_rfl
    have haA : A.val a ≤ B.val (g.hom e₁) := (f.le_val a).trans_eq (congrArg B.val ha)
    let Z : LaxCommaPreord X :=
      ⟨Preord.of IndiscreteBool.{u}, ⟨fun _ ↦ localMeet (g.le_val e₁) haA, fun _ _ _ ↦ le_rfl⟩⟩
    let s₁ : Z ⟶ E :=
      ⟨Preord.ofHom ⟨fun x ↦ if x.val.down then e₂ else e₁, fun ⟨⟨bx⟩⟩ ⟨⟨by_⟩⟩ _ ↦ by
          cases bx <;> cases by_ <;> first | exact le_rfl | exact h₁₂ | exact h₂₁⟩,
        fun ⟨⟨b⟩⟩ ↦ by
          cases b
          · exact localMeet_le_left (g.le_val e₁) haA
          · exact (localMeet_le_left (g.le_val e₁) haA).trans_eq hval_eq⟩
    let s₂ : Z ⟶ F.obj A :=
      ⟨Preord.ofHom ⟨fun _ ↦ a, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ localMeet_le_right (g.le_val e₁) haA⟩
    have hs : s₁ ≫ g = s₂ ≫ F.map f := LaxCommaPreord.Hom.ext (Preord.ext fun ⟨⟨b⟩⟩ ↦ by
      cases b <;> [exact ha.symm; exact hg_eq.symm.trans ha.symm])
    let l : Z ⟶ F.obj C := hsq.lift s₁ s₂ hs
    have hlp₁ : l ≫ p₁ = s₁ := hsq.lift_fst s₁ s₂ hs
    have hlc : l.hom ⟨⟨false⟩⟩ = l.hom ⟨⟨true⟩⟩ := @le_antisymm C.base C.base.str _ _
      (l.hom.hom.monotone trivial) (l.hom.hom.monotone trivial)
    have h0 : p₁.hom (l.hom ⟨⟨false⟩⟩) = e₁ :=
      preord_hom_congr (congrArg LaxCommaPreord.Hom.hom hlp₁) ⟨⟨false⟩⟩
    have h1 : p₁.hom (l.hom ⟨⟨true⟩⟩) = e₂ :=
      preord_hom_congr (congrArg LaxCommaPreord.Hom.hom hlp₁) ⟨⟨true⟩⟩
    rw [← h0, ← h1, hlc]
  let instE : PartialOrder E.base := { E.base.str with le_antisymm := hanti }
  exact ⟨⟨@PartOrd.of E.base instE, E.val⟩, ⟨Iso.refl E⟩⟩

/-- The forgetful functor `laxCommaPartOrdToPartOrd X : LaxCommaPartOrd X ⥤ PartOrd` preserves
effective descent morphisms whenever `X` locally has binary meets. -/
theorem laxCommaPartOrdToPartOrd_preserves_isEffectiveDescent [HasLocalBinaryMeets X]
    {A B : LaxCommaPartOrd X} {f : A ⟶ B} (hf : IsEffectiveDescent f) :
    IsEffectiveDescent ((laxCommaPartOrdToPartOrd X).map f) := by
  let U := laxCommaPartOrdToPartOrd X
  let liftB : Over (U.obj B) → Over B := fun Y ↦
    Over.mk (⟨Y.hom, fun _ ↦ le_rfl⟩ : LaxCommaPartOrd.Hom ⟨Y.left, B.val.comp Y.hom.hom⟩ B)
  refine isEffectiveDescent_map_of_faithful_pullback U f hf liftB (fun Y ↦ Iso.refl Y)
    (fun {Y₁ Y₂} u ↦ ⟨Over.homMk ⟨u.left, fun y ↦ le_of_eq (congrArg B.val
        (partOrd_hom_congr (Over.w u).symm y))⟩
      (LaxCommaPartOrd.Hom.ext (Over.w u)), Over.OverMorphism.ext rfl⟩)
    (fun Y₁ Y₂ φ ↦ by
      let e₁ := overPullbackIsoApp U f (liftB Y₁); let e₂ := overPullbackIsoApp U f (liftB Y₂)
      let g := e₁.hom ≫ φ.f ≫ e₂.inv
      refine ⟨Over.homMk ⟨g.left, fun w ↦ lcPartOrdPb_le_val (g.left w)
          (((pullback.snd (liftB Y₁).hom f).le_val w).trans ((partOrd_hom_congr (Over.w g) w) ▸
            (f.le_val _).trans_eq (congrArg B.val (partOrd_hom_congr
              (congrArg LaxCommaPartOrd.Hom.hom
                (pullback.condition (f := (liftB Y₂).hom) (g := f))) (g.left w)).symm)))
          (((pullback.snd (liftB Y₁).hom f).le_val w).trans_eq
            (congrArg A.val (partOrd_hom_congr (Over.w g) w).symm))⟩
          (LaxCommaPartOrd.Hom.ext (Over.w g)),
        Over.OverMorphism.ext (congrArg Over.Hom.left (iso_conj_cancel e₁ e₂ φ.f))⟩)
    (fun P ↦ by
      let P' : Over A := Over.mk (⟨P.A.hom, fun _ ↦ le_rfl⟩ :
        LaxCommaPartOrd.Hom ⟨P.A.left, A.val.comp P.A.hom.hom⟩ A)
      let eM := overMonadIsoApp U f P'; let g := eM.hom ≫ P.a
      exact ⟨P', Iso.refl P.A, Over.homMk ⟨g.left, fun w ↦
          ((pullback.snd (P'.hom ≫ f) f).le_val w).trans_eq
            (congrArg A.val (partOrd_hom_congr (Over.w g) w).symm)⟩
          (LaxCommaPartOrd.Hom.ext (Over.w g)),
        Over.OverMorphism.ext (congrArg Over.Hom.left
          (monad_map_id_comp (Over.mapPullbackAdj (U.map f)).toMonad eM.hom P.a))⟩)

/-- The forgetful functor `laxCommaPartOrdToFam X : LaxCommaPartOrd X ⥤ FormalCoproduct X`
preserves effective descent morphisms whenever `X` locally has binary meets. -/
theorem laxCommaPartOrdToFam_preserves_isEffectiveDescent [HasLocalBinaryMeets X]
    {A B : LaxCommaPartOrd X} {f : A ⟶ B} (hf : IsEffectiveDescent f) :
    IsEffectiveDescent ((laxCommaPartOrdToFam X).map f) := by
  let U := laxCommaPartOrdToFam X
  let liftB : Over (U.obj B) → Over B := fun Y ↦
    Over.mk (⟨PartOrd.ofHom ⟨Y.hom.f, fun _ _ h ↦ h ▸ le_rfl⟩, fun y ↦ leOfHom (Y.hom.φ y)⟩ :
      (⟨PartOrd.of (DiscreteIdx Y.left.I), ⟨Y.left.obj, fun _ _ h ↦ h ▸ le_rfl⟩⟩ :
        LaxCommaPartOrd X) ⟶ B)
  refine isEffectiveDescent_map_of_faithful_pullback U f hf liftB (fun Y ↦ Iso.refl Y)
    (fun {Y₁ Y₂} u ↦ ⟨Over.homMk
        ⟨PartOrd.ofHom ⟨u.left.f, fun _ _ h ↦ h ▸ rfl⟩, fun y ↦ leOfHom (u.left.φ y)⟩
        (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun y ↦ fam_hom_apply (Over.w u) y)),
      Over.OverMorphism.ext (fam_hom_ext fun _ ↦ rfl)⟩)
    (fun Y₁ Y₂ φ ↦ by
      let e₁ := overPullbackIsoApp U f (liftB Y₁); let e₂ := overPullbackIsoApp U f (liftB Y₂)
      let g := e₁.hom ≫ φ.f ≫ e₂.inv
      let m : ((Over.pullback f).obj (liftB Y₁)).left.base →
          ((Over.pullback f).obj (liftB Y₂)).left.base := g.left.f
      have hm_snd (w) : (pullback.snd (liftB Y₂).hom f).hom (m w) =
          (pullback.snd (liftB Y₁).hom f).hom w := fam_hom_apply (Over.w g) w
      exact ⟨Over.homMk ⟨PartOrd.ofHom ⟨m, fun w₁ w₂ hw ↦ by
          obtain ⟨h1, h2⟩ := lcPartOrdPb_le_iff.mp hw
          exact lcPartOrdPb_le_iff.mpr
            ⟨famPullbackIsoApp_conj_fst_eq U f φ h1, by rw [hm_snd w₁, hm_snd w₂]; exact h2⟩⟩,
        fun w ↦ leOfHom (g.left.φ w)⟩ (LaxCommaPartOrd.Hom.ext (PartOrd.ext hm_snd)),
        Over.OverMorphism.ext (congrArg Over.Hom.left (iso_conj_cancel e₁ e₂ φ.f))⟩)
    (fun P ↦ by
      let instP : PartialOrder (FamAlgIdx P) :=
        famAlgPartialOrder (inferInstance : PartialOrder A.base) P
      let P' : Over A := Over.mk (⟨@PartOrd.ofHom (FamAlgIdx P) A.base instP _
        ⟨P.A.hom.f, fun _ _ h ↦ h.1⟩, fun p ↦ leOfHom (P.A.hom.φ p)⟩ :
        (⟨@PartOrd.of (FamAlgIdx P) instP, ⟨P.A.left.obj, fun p₁ p₂ ⟨hle, heq, ha⟩ ↦
          ((le_localMeet (leOfHom ((P.A.hom ≫ U.map f).φ p₁))
              (heq ▸ leOfHom ((U.map f).φ (P.A.hom.f p₂))) le_rfl
              ((leOfHom (P.A.hom.φ p₁)).trans (A.val.monotone hle))).trans
            ((famPbMk_le_obj _ _ p₁ (P.A.hom.f p₂) heq).trans
              (leOfHom (P.a.left.φ _)))).trans_eq (congrArg P.A.left.obj ha)⟩⟩ :
          LaxCommaPartOrd X) ⟶ A)
      let eM := overMonadIsoApp U f P'; let g := eM.hom ≫ P.a
      let actFun : ((Over.mapPullbackAdj f).toMonad.obj P').left.base → P'.left.base := g.left.f
      have hactF_eq (w : ((Over.mapPullbackAdj f).toMonad.obj P').left.base) :
          actFun w = famAlgActVal P ((pullback.fst (P'.hom ≫ f) f).hom w)
            ((pullback.snd (P'.hom ≫ f) f).hom w) (lcPartOrdPb_cond (P'.hom ≫ f) f w) :=
        congrArg P.a.left.f (famPb_ext
          ((fam_hom_apply (overMonadIsoApp_hom_fst U f P') w).trans (famPbMk_fst ..).symm)
          ((fam_hom_apply (overMonadIsoApp_hom_snd U f P') w).trans (famPbMk_snd ..).symm))
      exact ⟨P', Iso.refl P.A, Over.homMk ⟨PartOrd.ofHom ⟨actFun, fun w₁ w₂ hw ↦ by
          obtain ⟨hp_le, ha_le⟩ := lcPartOrdPb_le_iff.mp hw; rw [hactF_eq w₁, hactF_eq w₂]
          exact famAlgActVal_mono (inferInstance : PartialOrder A.base) P hp_le ha_le _ _⟩,
        fun w ↦ leOfHom (g.left.φ w)⟩
        (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun w ↦ fam_hom_apply (Over.w g) w)),
        Over.OverMorphism.ext (congrArg Over.Hom.left
          (monad_map_id_comp (Over.mapPullbackAdj (U.map f)).toMonad eM.hom P.a))⟩)

/-- When `X` is a locally complete partial order, a morphism in `LaxCommaPartOrd X` is an
effective descent morphism if and only if its image under `laxCommaPartOrdToPreord X` is an
effective descent morphism in `LaxCommaPreord X`. -/
theorem laxCommaPartOrd_isEffectiveDescent_iff_preord [IsLocallyComplete X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔ IsEffectiveDescent ((laxCommaPartOrdToPreord X).map f) := by
  refine ⟨fun hf ↦ ?_, laxCommaPartOrd_isEffectiveDescent_of_preord f⟩
  have hf₁_pos : IsEffectiveDescent f.hom :=
    laxCommaPartOrdToPartOrd_preserves_isEffectiveDescent hf
  have hf₁ : IsEffectiveDescent ((laxCommaPartOrdToPreord X).map f).hom :=
    (isEffectiveDescent_partOrd_iff_preord f.hom).mp hf₁_pos
  have hf₂ : IsEffectiveDescent ((laxCommaPartOrdToFam X).map f) :=
    laxCommaPartOrdToFam_preserves_isEffectiveDescent hf
  obtain ⟨hFamDesc, hCoc⟩ := (formalCoproduct_isEffectiveDescent_iff _).mp hf₂
  obtain ⟨_, hJoin⟩ := (formalCoproduct_isDescent_iff _).mp hFamDesc
  have hPair := (partOrd_isDescent_iff f.hom).mp hf₁_pos.isDescent
  refine (laxComma_isEffectiveDescent_iff ((laxCommaPartOrdToPreord X).map f)).mpr
    ⟨hf₁, fun b₀ b₁ hb w hw ↦ ?_, hCoc⟩
  let S : Set X := { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀)
    (_ : f.hom a₁ = b₁), z = localMeet hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) }
  have hS_le : ∀ z ∈ S, z ≤ B.val b₀ := by
    rintro z ⟨_, _, _, _, _, rfl⟩; exact localMeet_le_bound _ _
  let s : X := localSup (B.val b₀) S
  have hs_le : s ≤ B.val b₀ := localSup_le_bound (B.val b₀) S
  let eVal : ULift.{u} (Fin 2) → X := fun i ↦ if i.down = 0 then w else s
  have heVal_le (i : ULift.{u} (Fin 2)) : eVal i ≤ B.val (fin2Map b₀ b₁ i.down) := by
    rcases i with ⟨i⟩; fin_cases i <;> [exact hw; exact hs_le.trans (B.val.monotone hb)]
  let D_base := { p : ULift.{u} (Fin 2) × A.base // fin2Map b₀ b₁ p.1.down = f.hom p.2 }
  let dVal (p : D_base) : X :=
    localMeet (heVal_le p.1.1) ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm))
  have hdVal_mono : Monotone dVal := by
    rintro ⟨⟨⟨ip⟩, ap⟩, hp⟩ ⟨⟨⟨iq⟩, aq⟩, hq⟩ ⟨hi, ha⟩
    refine le_localMeet _ _ ?_ ((localMeet_le_right _ _).trans (A.val.monotone ha))
    fin_cases ip <;> fin_cases iq
    · exact localMeet_le_left _ _
    · exact (le_localMeet hw ((f.le_val ap).trans_eq (congrArg B.val hp.symm))
        (localMeet_le_left _ _) (localMeet_le_right _ _)).trans
        (le_localSup hS_le ⟨ap, aq, ha, hp.symm, hq.symm, rfl⟩)
    · exact absurd (show (1 : Fin 2) ≤ 0 from hi) (by decide)
    · exact localMeet_le_left _ _
  let D : LaxCommaPartOrd X := ⟨PartOrd.of D_base, ⟨dVal, hdVal_mono⟩⟩
  have hd_left (p : D.base) : D.val p ≤ eVal p.1.1 :=
    localMeet_le_left (heVal_le p.1.1) ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm))
  have hle_d {p : D.base} {x : X} (h₁ : x ≤ eVal p.1.1) (h₂ : x ≤ A.val p.1.2) : x ≤ D.val p :=
    le_localMeet (heVal_le p.1.1) ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm)) h₁ h₂
  let P : Over A := Over.mk (⟨PartOrd.ofHom ⟨fun p ↦ p.1.2, fun _ _ h ↦ h.2⟩,
    fun p ↦ localMeet_le_right (heVal_le p.1.1)
      ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm))⟩ : D ⟶ A)
  let T := (Over.mapPullbackAdj f).toMonad; let K := Monad.comparison (Over.mapPullbackAdj f)
  have : K.IsEquivalence := (isEffectiveDescent_iff_isEquivalence_comparison f).mp hf
  let actFun (q : (T.obj P).left.base) : D.base :=
    ⟨(((pullback.fst (P.hom ≫ f) f).hom q).1.1, (pullback.snd (P.hom ≫ f) f).hom q),
      ((pullback.fst (P.hom ≫ f) f).hom q).2.trans (lcPartOrdPb_cond (P.hom ≫ f) f q)⟩
  let act : T.obj P ⟶ P := Over.homMk
    ⟨PartOrd.ofHom ⟨actFun, fun q₁ q₂ hq ↦ ⟨((pullback.fst (P.hom ≫ f) f).hom.hom.monotone hq).1,
        (pullback.snd (P.hom ≫ f) f).hom.hom.monotone hq⟩⟩,
      fun q ↦ hle_d (((pullback.fst (P.hom ≫ f) f).le_val q).trans (hd_left _))
        ((pullback.snd (P.hom ≫ f) f).le_val q)⟩
    (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun _ ↦ rfl))
  let PAlg : T.Algebra :=
    { A := P, a := act
      unit := Over.OverMorphism.ext (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun p ↦ by
        change actFun ((T.η.app P).left.hom p) = p
        apply Subtype.ext; apply Prod.ext
        · dsimp only [actFun]
          exact congrArg (fun x : D.base ↦ x.1.1)
            (laxCommaPartOrd_hom_congr (overAdj_unit_fst f P) p)
        · exact laxCommaPartOrd_hom_congr (Over.w (T.η.app P)) p))
      assoc := Over.OverMorphism.ext (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun z ↦ by
        change actFun ((T.μ.app P).left.hom z) = actFun ((T.map act).left.hom z)
        apply Subtype.ext; apply Prod.ext
        · dsimp only [actFun]
          exact (congrArg (fun x : D.base ↦ x.1.1)
            (laxCommaPartOrd_hom_congr (overPullback_counit_fst f ((Over.map f).obj P)) z)).trans
            (congrArg (fun x : D.base ↦ x.1.1)
              (laxCommaPartOrd_hom_congr (overMonad_map_fst f act) z)).symm
        · exact (laxCommaPartOrd_hom_congr (Over.w (T.μ.app P)) z).trans
            (laxCommaPartOrd_hom_congr (Over.w (T.map act)) z).symm)) }
  let Y : Over B := K.objPreimage PAlg; let e : K.obj Y ≅ PAlg := K.objObjPreimageIso PAlg
  have hfib (i : ULift.{u} (Fin 2)) (a a' : A.base)
      (ha : fin2Map b₀ b₁ i.down = f.hom a) (ha' : fin2Map b₀ b₁ i.down = f.hom a') :
      (pullback.fst Y.hom f).hom (e.inv.f.left.hom ⟨(i, a'), ha'⟩) =
        (pullback.fst Y.hom f).hom (e.inv.f.left.hom ⟨(i, a), ha⟩) := by
    let p : D.base := ⟨(i, a), ha⟩
    let z := lcPartOrdPbMk (P.hom ≫ f) f p a' (ha.symm.trans ha')
    have hact_z : actFun z = ⟨(i, a'), ha'⟩ := by
      apply Subtype.ext; apply Prod.ext
      · dsimp only [actFun]; exact congrArg (fun x : D.base ↦ x.1.1) (lcPartOrdPbMk_fst ..)
      · exact lcPartOrdPbMk_snd ..
    have hψ := laxCommaPartOrd_hom_congr
      (congrArg (fun m ↦ m.left ≫ pullback.fst Y.hom f) e.inv.h) z
    change (pullback.fst Y.hom f).hom ((K.obj Y).a.left.hom ((T.map e.inv.f).left.hom z)) =
      (pullback.fst Y.hom f).hom (e.inv.f.left.hom (actFun z)) at hψ
    rw [hact_z] at hψ
    exact hψ.symm.trans ((laxCommaPartOrd_hom_congr (overPullback_counit_fst f Y) _).trans
      (congrArg (pullback.fst Y.hom f).hom
        ((laxCommaPartOrd_hom_congr (overMonad_map_fst f e.inv.f) z).trans
          (congrArg e.inv.f.left.hom (lcPartOrdPbMk_fst ..)))))
  obtain ⟨a₀, a₁, ha01, hf0, hf1⟩ := hPair b₀ b₁ hb
  let y₀ : Y.left.base := (pullback.fst Y.hom f).hom (e.inv.f.left.hom ⟨(⟨0⟩, a₀), hf0.symm⟩)
  let y₁ : Y.left.base := (pullback.fst Y.hom f).hom (e.inv.f.left.hom ⟨(⟨1⟩, a₁), hf1.symm⟩)
  have hy0_hom : Y.hom.hom y₀ = b₀ := (lcPartOrdPb_cond Y.hom f _).trans
    ((congrArg f.hom (laxCommaPartOrd_hom_congr (Over.w e.inv.f) _)).trans hf0)
  have hy1_hom : Y.hom.hom y₁ = b₁ := (lcPartOrdPb_cond Y.hom f _).trans
    ((congrArg f.hom (laxCommaPartOrd_hom_congr (Over.w e.inv.f) _)).trans hf1)
  have hy01 : Y.left.val y₀ ≤ Y.left.val y₁ :=
    Y.left.val.monotone ((pullback.fst Y.hom f).hom.hom.monotone
      (e.inv.f.left.hom.hom.monotone (show (⟨(⟨0⟩, a₀), hf0.symm⟩ : D.base) ≤
        ⟨(⟨1⟩, a₁), hf1.symm⟩ from ⟨show (0 : Fin 2) ≤ 1 by decide, ha01⟩)))
  have hw_le_y0 : w ≤ Y.left.val y₀ := by
    refine (hJoin b₀ w hw).2.2 (Y.left.val y₀)
      ((Y.hom.le_val y₀).trans_eq (congrArg B.val hy0_hom)) ?_
    rintro z ⟨a, ha, rfl⟩; let p : D.base := ⟨(⟨0⟩, a), ha.symm⟩
    exact (hle_d (localMeet_le_left _ _) (localMeet_le_right _ _) : _ ≤ D.val p).trans
      (((e.inv.f.left.le_val p).trans ((pullback.fst Y.hom f).le_val _)).trans_eq
        (congrArg Y.left.val (hfib ⟨0⟩ a₀ a hf0.symm ha.symm)))
  have hy1_le_s : Y.left.val y₁ ≤ s := by
    have hy1_le : Y.left.val y₁ ≤ B.val b₁ := (Y.hom.le_val y₁).trans_eq (congrArg B.val hy1_hom)
    refine (hJoin b₁ (Y.left.val y₁) hy1_le).2.2 s (hs_le.trans (B.val.monotone hb)) ?_
    rintro z ⟨a, ha, rfl⟩
    let p : D.base := ⟨(⟨1⟩, a), ha.symm⟩
    let q := lcPartOrdPbMk Y.hom f y₁ a (hy1_hom.trans ha.symm)
    have hq_eq : e.inv.f.left.hom p = q := lcPartOrdPb_ext
      ((hfib ⟨1⟩ a₁ a hf1.symm ha.symm).trans (lcPartOrdPbMk_fst ..).symm)
      ((laxCommaPartOrd_hom_congr (Over.w e.inv.f) p).trans (lcPartOrdPbMk_snd ..).symm)
    have hp_eq : e.hom.f.left.hom q = p := by
      rw [← hq_eq]
      exact laxCommaPartOrd_hom_congr (congrArg (fun m : PAlg ⟶ PAlg ↦ m.f.left) e.inv_hom_id) p
    have hq_le : localMeet hy1_le ((f.le_val a).trans_eq (congrArg B.val ha)) ≤
        (pullback Y.hom f).val q :=
      lcPartOrdPb_le_val q
        ((localMeet_le_left _ _).trans_eq (congrArg Y.left.val (lcPartOrdPbMk_fst ..).symm))
        ((localMeet_le_right _ _).trans_eq (congrArg A.val (lcPartOrdPbMk_snd ..).symm))
    exact (hq_le.trans ((e.hom.f.left.le_val q).trans_eq (congrArg D.val hp_eq))).trans
      (hd_left p)
  exact (isLocalLUB_localSup (B.val b₀) S hS_le).of_antisymmRel
    ⟨localSup_le hS_le hw (by rintro z ⟨_, _, _, _, _, rfl⟩; exact localMeet_le_left _ _),
     hw_le_y0.trans (hy01.trans hy1_le_s)⟩

end EffectiveDescentTransfer

section AppendixTheorem

universe u
variable {X : Type u} [PartialOrder X]

/-- **Appendix A, Theorem (1) (necessity)**: every regular epimorphism `f : A ⟶ B` in
`LaxCommaPartOrd X` has a regular epimorphism `f.hom` in `PartOrd` and satisfies the local
fiberwise join condition whenever `X` locally has binary meets. -/
theorem laxCommaPartOrd_isRegularEpi_imp [HasLocalBinaryMeets X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) (hf : IsRegularEpi f) :
    IsRegularEpi f.hom ∧
      ∀ b : B.base,
        IsLocalLUB (B.val b) { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b) := by
  classical
  have hsurj : Function.Surjective f.hom := fun b₀ ↦ by
    have : Epi f := (IsRegularEpi.getStruct f).epi; by_contra hnot
    let wVal (p : DoubledPoset B.base b₀) : X :=
      match p.val with | Sum.inl x => B.val x | Sum.inr _ => B.val b₀
    have hwMono : Monotone wVal := by
      rintro ⟨x | _⟩ ⟨y | _⟩ hxy <;>
        first | exact B.val.monotone hxy | exact B.val.monotone (le_of_lt hxy) | exact le_rfl
    let W : LaxCommaPartOrd X := ⟨PartOrd.of (DoubledPoset B.base b₀), ⟨wVal, hwMono⟩⟩
    let h₁ : B ⟶ W := ⟨PartOrd.ofHom ⟨fun x ↦ ⟨Sum.inl x⟩, fun _ _ h ↦ h⟩, fun _ ↦ le_rfl⟩
    let h₂ : B ⟶ W :=
      ⟨PartOrd.ofHom ⟨fun x ↦ if x = b₀ then ⟨Sum.inr ⟨PUnit.unit⟩⟩ else ⟨Sum.inl x⟩,
          fun x y hxy ↦ by
            by_cases hx : x = b₀ <;> by_cases hy : y = b₀ <;> simp only [hx, hy, ↓reduceIte] <;>
              first | exact le_rfl | exact lt_of_le_of_ne (hx ▸ hxy) (Ne.symm hy)
                    | exact lt_of_le_of_ne (hy ▸ hxy) hx | exact hxy⟩,
        fun x ↦ by
          change B.val x ≤ wVal (if x = b₀ then ⟨Sum.inr ⟨PUnit.unit⟩⟩ else ⟨Sum.inl x⟩)
          by_cases hx : x = b₀ <;> simp [hx, wVal]⟩
    have heq : h₁ = h₂ := (cancel_epi f).mp (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun a ↦ by
      have hne : f.hom a ≠ b₀ := fun h ↦ hnot ⟨a, h⟩
      change (⟨Sum.inl (f.hom a)⟩ : DoubledPoset B.base b₀) =
        if f.hom a = b₀ then ⟨Sum.inr ⟨PUnit.unit⟩⟩ else ⟨Sum.inl (f.hom a)⟩; simp [hne]))
    have hb := laxCommaPartOrd_hom_congr heq b₀
    change (⟨Sum.inl b₀⟩ : DoubledPoset B.base b₀) =
      if b₀ = b₀ then ⟨Sum.inr ⟨PUnit.unit⟩⟩ else ⟨Sum.inl b₀⟩ at hb; simp at hb
  refine ⟨(partOrd_isRegularEpi_iff f.hom).mpr ⟨hsurj, fun b₀ b₁ hb ↦ ?_⟩, fun b ↦ ?_⟩
  · let R : B.base → B.base → Prop :=
      fun x y ↦ ∃ a₀ a₁ : A.base, a₀ ≤ a₁ ∧ f.hom a₀ = x ∧ f.hom a₁ = y
    have hR_le : ∀ {x y : B.base}, Relation.ReflTransGen R x y → x ≤ y := fun h ↦ by
      induction h with
      | refl => exact le_rfl
      | @tail _ _ _ huv ih =>
        obtain ⟨_, _, ha, hu, hv⟩ := huv; exact ih.trans (hu ▸ hv ▸ f.hom.hom.monotone ha)
    let W : LaxCommaPartOrd X := ⟨PartOrd.of (ReflTransPoset (R := R) hR_le),
      ⟨fun b ↦ B.val b.val, fun _ _ h ↦ B.val.monotone (hR_le h)⟩⟩
    let f' : A ⟶ W := ⟨PartOrd.ofHom ⟨fun a ↦ ⟨f.hom a⟩, fun a₀ a₁ ha ↦
      Relation.ReflTransGen.single ⟨a₀, a₁, ha, rfl, rfl⟩⟩, f.le_val⟩
    let S := IsRegularEpi.getStruct f
    let d : B ⟶ W := Cofork.IsColimit.desc S.isColimit f' (LaxCommaPartOrd.Hom.ext (PartOrd.ext
      fun z ↦ congrArg ReflTransPoset.mk (laxCommaPartOrd_hom_congr S.w z)))
    have hd_id (b : B.base) : (d.hom b).val = b := by
      obtain ⟨a, rfl⟩ := hsurj b
      exact congrArg ReflTransPoset.val
        (laxCommaPartOrd_hom_congr (Cofork.IsColimit.π_desc S.isColimit) a)
    have hmono : Relation.ReflTransGen R (d.hom b₀).val (d.hom b₁).val := d.hom.hom.monotone hb
    rwa [hd_id b₀, hd_id b₁] at hmono
  · refine ⟨le_rfl, fun _ ⟨a, ha, hz⟩ ↦ hz ▸ (f.le_val a).trans (B.val.monotone ha),
      fun u hu hub ↦ ?_⟩
    let wVal (b' : B.base) : X :=
      if h : b' ≤ b then localMeet hu (B.val.monotone h) else B.val b'
    have hwMono : Monotone wVal := fun b₁ b₂ h₁₂ ↦ by
      dsimp only [wVal]; split_ifs with h₁ h₂ h₂
      · exact localMeet_mono hu (B.val.monotone h₁) hu (B.val.monotone h₂)
          le_rfl (B.val.monotone h₁₂)
      · exact (localMeet_le_right hu (B.val.monotone h₁)).trans (B.val.monotone h₁₂)
      · exact absurd (h₁₂.trans h₂) h₁
      · exact B.val.monotone h₁₂
    let W : LaxCommaPartOrd X := ⟨B.base, ⟨wVal, hwMono⟩⟩
    let f' : A ⟶ W := ⟨f.hom, fun a ↦ by
      change A.val a ≤ wVal (f.hom a); dsimp only [wVal]; split_ifs with ha
      · exact le_localMeet hu (B.val.monotone ha) (hub _ ⟨a, ha, rfl⟩) (f.le_val a)
      · exact f.le_val a⟩
    let S := IsRegularEpi.getStruct f
    let d : B ⟶ W := Cofork.IsColimit.desc S.isColimit f'
      (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun z ↦ laxCommaPartOrd_hom_congr S.w z))
    have hd_b : d.hom b = b := by
      obtain ⟨a, rfl⟩ := hsurj b
      exact laxCommaPartOrd_hom_congr (Cofork.IsColimit.π_desc S.isColimit) a
    have hle : B.val b ≤ W.val b := by simpa [hd_b] using d.le_val b
    change B.val b ≤ wVal b at hle
    have hw_eq : wVal b = localMeet hu (B.val.monotone le_rfl) := by
      dsimp only [wVal]; split_ifs with h <;> [rfl; exact absurd le_rfl h]
    rw [hw_eq] at hle; exact hle.trans (localMeet_le_left hu (B.val.monotone le_rfl))

/-- A morphism in `LaxCommaPartOrd X` whose underlying map is a regular epimorphism in `PartOrd`
and whose weights are global least upper bounds of `{ A.val a | f.hom a ≤ b }` is a regular
epimorphism in `LaxCommaPartOrd X`. -/
theorem laxCommaPartOrd_isRegularEpi_of_global_isLUB [HasLocalBinaryMeets X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) (hPos : IsRegularEpi f.hom)
    (hLUB : ∀ b : B.base,
      IsLUB { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b)) :
    IsRegularEpi f :=
  isRegularEpi_of_map_of_fullyFaithful (laxCommaPartOrdToPreord X) f
    (laxComma_isRegularEpi_of_global_isLUB ((laxCommaPartOrdToPreord X).map f)
      ((preord_isRegularEpi_iff _).mpr ((partOrd_isRegularEpi_iff f.hom).mp hPos)) hLUB)

/-- **Appendix A, Theorem (1) (under global binary meets)**: when `X` admits global binary meets,
a morphism in `LaxCommaPartOrd X` is a regular epimorphism if and only if `f.hom` is a regular
epimorphism in `PartOrd` and every `B.val b` is the local least upper bound of
`{ A.val a | f.hom a ≤ b }` in `↓ B.val b`. -/
theorem laxCommaPartOrd_isRegularEpi_iff_of_hasBinaryMeets [HasBinaryMeets X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) :
    IsRegularEpi f ↔
      IsRegularEpi f.hom ∧
        ∀ b : B.base,
          IsLocalLUB (B.val b) { x : X | ∃ a : A.base, f.hom a ≤ b ∧ x = A.val a } (B.val b) := by
  refine ⟨laxCommaPartOrd_isRegularEpi_imp f, fun ⟨hPos, hLoc⟩ ↦
    laxCommaPartOrd_isRegularEpi_of_global_isLUB f hPos fun b ↦
      (hLoc b).isLUB_of_hasBinaryMeets ?_⟩
  rintro _ ⟨a, ha, rfl⟩; exact (f.le_val a).trans (B.val.monotone ha)

/-- Characterization of pullback-stable regular epimorphisms in `LaxCommaPartOrd X` for any
partial order `X` with local binary meets: `f` is a pullback-stable regular epimorphism if and
only if `f.hom` is a pullback-stable regular epimorphism in `PartOrd` and every `w ≤ B.val b` is a
global least upper bound of `{ localMeet w (A.val a) | f.hom a = b }`. -/
theorem laxCommaPartOrd_isStableRegularEpi_iff [HasLocalBinaryMeets X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      IsStableRegularEpi f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLUB
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  constructor
  · intro hf
    refine ⟨?_, fun b w hw ↦ ⟨fun _ ⟨a, ha, hz⟩ ↦
      hz ▸ localMeet_le_left hw ((f.le_val a).trans_eq (congrArg B.val ha)), fun u hu ↦ ?_⟩⟩
    · rw [partOrd_isStableRegularEpi_iff]; intro b₀ b₁ hb
      let C : LaxCommaPartOrd X :=
        ⟨PartOrd.of (ULift.{u} (Fin 2)), ⟨fun x ↦ B.val (fin2Map b₀ b₁ x.down),
          fun _ _ h ↦ B.val.monotone (fin2Map_mono hb h)⟩⟩
      let g : C ⟶ B :=
        ⟨PartOrd.ofHom ⟨fun x ↦ fin2Map b₀ b₁ x.down, fin2Map_mono hb⟩, fun _ ↦ le_rfl⟩
      let c := LaxCommaPartOrd.pullbackCone g f
      have hcReg : IsRegularEpi c.fst := (isStableRegularEpi_iff f).mp hf
        ⟨⟨c.condition⟩, ⟨LaxCommaPartOrd.isLimitPullbackCone g f⟩⟩
      have hrt := ((partOrd_isRegularEpi_iff c.fst.hom).mp
        (laxCommaPartOrd_isRegularEpi_imp c.fst hcReg).1).2 ⟨0⟩ ⟨1⟩
        (show (0 : Fin 2) ≤ 1 by decide)
      obtain ⟨p₀, p₁, hp, h₀, h₁⟩ := exists_rel_zero_one_of_reflTransGen hrt
      exact ⟨c.snd.hom p₀, c.snd.hom p₁, c.snd.hom.hom.monotone hp,
        p₀.2.symm.trans (congrArg g.hom h₀), p₁.2.symm.trans (congrArg g.hom h₁)⟩
    · let C : LaxCommaPartOrd X := ⟨PartOrd.of PUnit.{u + 1}, ⟨fun _ ↦ w, fun _ _ _ ↦ le_rfl⟩⟩
      let g : C ⟶ B := ⟨PartOrd.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ hw⟩
      let c := LaxCommaPartOrd.pullbackCone g f
      have hcReg : IsRegularEpi c.fst := (isStableRegularEpi_iff f).mp hf
        ⟨⟨c.condition⟩, ⟨LaxCommaPartOrd.isLimitPullbackCone g f⟩⟩
      let W : LaxCommaPartOrd X := ⟨PartOrd.of PUnit.{u + 1}, ⟨fun _ ↦ u, fun _ _ _ ↦ le_rfl⟩⟩
      let e : c.pt ⟶ W :=
        ⟨PartOrd.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩,
          fun p ↦ (localMeet_mono (g.le_val p.1.1) (p.2 ▸ f.le_val p.1.2)
            hw ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm)) le_rfl le_rfl).trans
            (hu ⟨p.1.2, p.2.symm, rfl⟩)⟩
      exact (Cofork.IsColimit.desc (IsRegularEpi.getStruct c.fst).isColimit e
        (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun _ ↦ rfl))).le_val PUnit.unit
  · rintro ⟨hPos, hLUB⟩
    exact isStableRegularEpi_of_map_of_fullyFaithful (laxCommaPartOrdToPreord X) f
      ((laxComma_isStableRegularEpi_iff ((laxCommaPartOrdToPreord X).map f)).mpr
        ⟨(preord_isStableRegularEpi_iff _).mpr ((partOrd_isStableRegularEpi_iff f.hom).mp hPos),
          hLUB⟩)

/-- **Appendix A, Theorem (2) (under global binary meets)**: when `X` admits global binary meets,
pullback-stable regular epimorphisms in `LaxCommaPartOrd X` are characterized by
`IsStableRegularEpi f.hom` together with the local join condition. -/
theorem laxCommaPartOrd_isStableRegularEpi_iff_of_hasBinaryMeets [HasBinaryMeets X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      IsStableRegularEpi f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLocalLUB (B.val b)
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  rw [laxCommaPartOrd_isStableRegularEpi_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun b ↦ forall_congr' fun w ↦
    forall_congr' fun hw ↦ ⟨fun h ↦ IsLUB.isLocalLUB h hw, fun h ↦ h.isLUB_of_hasBinaryMeets ?_⟩
  rintro _ ⟨a, ha, rfl⟩; exact localMeet_le_bound hw ((f.le_val a).trans_eq (congrArg B.val ha))

/-- Exact characterization of descent morphisms in `LaxCommaPartOrd X` for any partial order `X`
with local binary meets. -/
theorem laxCommaPartOrd_isDescent_iff [HasLocalBinaryMeets X] {A B : LaxCommaPartOrd X}
    (f : A ⟶ B) :
    IsDescent f ↔
      IsDescent f.hom ∧
        ∀ (b : B.base) (w : X) (hw : w ≤ B.val b),
          IsLocalLUB (B.val b)
            { z : X | ∃ (a : A.base) (ha : f.hom a = b),
              z = localMeet hw ((f.le_val a).trans_eq (congrArg B.val ha)) } w := by
  constructor
  · intro hf
    have hSlice := (isDescent_iff_slice_coequalizer f).mp hf
    have hsurj : Function.Surjective f.hom := fun b ↦ by
      by_contra hnot
      let X₀ : Over B := Over.mk
        (⟨PartOrd.ofHom ⟨fun _ : ULift.{u} PUnit ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ le_rfl⟩ :
          (⟨PartOrd.of (ULift.{u} PUnit), ⟨fun _ ↦ B.val b, fun _ _ _ ↦ le_rfl⟩⟩ :
            LaxCommaPartOrd X) ⟶ B)
      let W : Over B := Over.mk
        (⟨PartOrd.ofHom ⟨fun _ : DiscreteIdx (ULift.{u} (Fin 2)) ↦ b, fun _ _ _ ↦ le_rfl⟩,
          fun _ ↦ le_rfl⟩ :
          (⟨PartOrd.of (DiscreteIdx (ULift.{u} (Fin 2))), ⟨fun _ ↦ B.val b, fun _ _ _ ↦ le_rfl⟩⟩ :
            LaxCommaPartOrd X) ⟶ B)
      let u (i : Fin 2) : X₀ ⟶ W := Over.homMk
        ⟨PartOrd.ofHom ⟨fun _ ↦ (⟨i⟩ : DiscreteIdx (ULift.{u} (Fin 2))), fun _ _ _ ↦ rfl⟩,
          fun _ ↦ le_rfl⟩ (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun _ ↦ rfl))
      have heq : (Over.mapPullbackAdj f).counit.app X₀ ≫ u 1 =
          (Over.mapPullbackAdj f).counit.app X₀ ≫ u 0 :=
        Over.OverMorphism.ext (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun w ↦
          (hnot ⟨(Limits.pullback.snd X₀.hom f).hom w, (lcPartOrdPb_cond X₀.hom f w).symm⟩).elim))
      obtain ⟨_, _, huniq⟩ := hSlice X₀ W ((Over.mapPullbackAdj f).counit.app X₀ ≫ u 0)
        (fun _ _ _ h ↦ by rw [← assoc, h, assoc])
      have h01 : (⟨0⟩ : ULift.{u} (Fin 2)) = ⟨1⟩ := laxCommaPartOrd_hom_congr
        (congrArg Over.Hom.left ((huniq (u 0) rfl).trans (huniq (u 1) heq).symm)) ⟨PUnit.unit⟩
      exact absurd (congrArg ULift.down h01) (by decide)
    refine ⟨(partOrd_isDescent_iff f.hom).mpr ?_, fun b w hw ↦ ⟨hw, fun _ ⟨a, ha, hz⟩ ↦
      hz ▸ localMeet_le_left hw ((f.le_val a).trans_eq (congrArg B.val ha)), fun u hub hu ↦ ?_⟩⟩
    · intro b₀ b₁ hb; by_contra hno
      let Y : Over B := Over.mk
        (⟨PartOrd.ofHom ⟨fun x : ULift.{u} (Fin 2) ↦ fin2Map b₀ b₁ x.down, fin2Map_mono hb⟩,
          fun _ ↦ le_rfl⟩ :
          (⟨PartOrd.of (ULift.{u} (Fin 2)), ⟨fun x ↦ B.val (fin2Map b₀ b₁ x.down),
            fun _ _ h ↦ B.val.monotone (fin2Map_mono hb h)⟩⟩ : LaxCommaPartOrd X) ⟶ B)
      let W : Over B := Over.mk
        (⟨PartOrd.ofHom ⟨fun x : DiscreteIdx (ULift.{u} (Fin 2)) ↦ fin2Map b₀ b₁ x.down,
            fun _ _ h ↦ by cases h; exact le_rfl⟩, fun _ ↦ le_rfl⟩ :
          (⟨PartOrd.of (DiscreteIdx (ULift.{u} (Fin 2))),
            ⟨fun x ↦ B.val (fin2Map b₀ b₁ x.down), fun _ _ h ↦ by cases h; exact le_rfl⟩⟩ :
            LaxCommaPartOrd X) ⟶ B)
      have hε : ((Over.mapPullbackAdj f).counit.app Y).left = Limits.pullback.fst Y.hom f := by
        rw [Over.mapPullbackAdj_counit_app]; rfl
      let toDisc : ULift.{u} (Fin 2) → DiscreteIdx (ULift.{u} (Fin 2)) := id
      have he_mono : Monotone (fun w : (Limits.pullback Y.hom f).base ↦
          toDisc ((Limits.pullback.fst Y.hom f).hom w)) := fun w₁ w₂ hw ↦ by
        have hfst : ((Limits.pullback.fst Y.hom f).hom w₁).down ≤
            ((Limits.pullback.fst Y.hom f).hom w₂).down :=
          (Limits.pullback.fst Y.hom f).hom.hom.monotone hw
        have hsnd := (Limits.pullback.snd Y.hom f).hom.hom.monotone hw
        change (Limits.pullback.fst Y.hom f).hom w₁ = (Limits.pullback.fst Y.hom f).hom w₂
        rcases h₁ : (Limits.pullback.fst Y.hom f).hom w₁ with ⟨i₁⟩
        rcases h₂ : (Limits.pullback.fst Y.hom f).hom w₂ with ⟨i₂⟩
        rw [h₁, h₂] at hfst; fin_cases i₁ <;> fin_cases i₂
        · rfl
        · exact (hno ⟨(Limits.pullback.snd Y.hom f).hom w₁, (Limits.pullback.snd Y.hom f).hom w₂,
            hsnd, (lcPartOrdPb_cond Y.hom f w₁).symm.trans (congrArg Y.hom.hom h₁),
            (lcPartOrdPb_cond Y.hom f w₂).symm.trans (congrArg Y.hom.hom h₂)⟩).elim
        · exact absurd hfst (by decide)
        · rfl
      let e : (Over.map f).obj ((Over.pullback f).obj Y) ⟶ W := Over.homMk
        ⟨PartOrd.ofHom ⟨fun w ↦ toDisc ((Limits.pullback.fst Y.hom f).hom w), he_mono⟩,
          fun w ↦ (Limits.pullback.fst Y.hom f).le_val w⟩
        (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun w ↦ lcPartOrdPb_cond Y.hom f w))
      obtain ⟨u, hu, _⟩ := hSlice Y W e (fun Z g₁ g₂ hg ↦
        Over.OverMorphism.ext (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun z ↦ by
          have hgz := laxCommaPartOrd_hom_congr (congrArg Over.Hom.left hg) z
          change ((Over.mapPullbackAdj f).counit.app Y).left.hom (g₁.left.hom z) =
            ((Over.mapPullbackAdj f).counit.app Y).left.hom (g₂.left.hom z) at hgz
          rwa [hε] at hgz)))
      obtain ⟨a₀, ha₀⟩ := hsurj b₀; obtain ⟨a₁, ha₁⟩ := hsurj b₁
      have hu_pt (i : Fin 2) (a : A.base) (ha : fin2Map b₀ b₁ i = f.hom a) :
          u.left.hom ⟨i⟩ = (⟨i⟩ : DiscreteIdx (ULift.{u} (Fin 2))) := by
        have hw := laxCommaPartOrd_hom_congr (congrArg Over.Hom.left hu)
          (lcPartOrdPbMk Y.hom f ⟨i⟩ a ha)
        change u.left.hom (((Over.mapPullbackAdj f).counit.app Y).left.hom _) =
          (Limits.pullback.fst Y.hom f).hom _ at hw
        rwa [hε, lcPartOrdPbMk_fst ..] at hw
      have hle : u.left.hom ⟨0⟩ ≤ u.left.hom ⟨1⟩ :=
        u.left.hom.hom.monotone (show (⟨0⟩ : ULift.{u} (Fin 2)) ≤ ⟨1⟩ from by decide)
      rw [hu_pt 0 a₀ ha₀.symm, hu_pt 1 a₁ ha₁.symm] at hle
      exact absurd (congrArg ULift.down hle) (by decide)
    · let g : (⟨PartOrd.of PUnit.{u + 1}, ⟨fun _ ↦ w, fun _ _ _ ↦ le_rfl⟩⟩ :
          LaxCommaPartOrd X) ⟶ B := ⟨PartOrd.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ hw⟩
      let W_obj : LaxCommaPartOrd X := ⟨PartOrd.of PUnit.{u + 1}, ⟨fun _ ↦ u, fun _ _ _ ↦ le_rfl⟩⟩
      let e_c : (LaxCommaPartOrd.pullbackCone g f).pt ⟶ W_obj :=
        ⟨PartOrd.ofHom ⟨fun _ ↦ PUnit.unit, fun _ _ _ ↦ le_rfl⟩,
          fun p ↦ (localMeet_mono (g.le_val p.1.1) (p.2 ▸ f.le_val p.1.2)
            hw ((f.le_val p.1.2).trans_eq (congrArg B.val p.2.symm)) le_rfl le_rfl).trans
            (hu _ ⟨p.1.2, p.2.symm, rfl⟩)⟩
      let e : (Over.map f).obj ((Over.pullback f).obj (Over.mk g)) ⟶
          Over.mk (⟨PartOrd.ofHom ⟨fun _ ↦ b, fun _ _ _ ↦ le_rfl⟩, fun _ ↦ hub⟩ : W_obj ⟶ B) :=
        Over.homMk ((lcPartOrdPbIso g f).hom ≫ e_c)
          (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun q ↦ lcPartOrdPb_cond g f q))
      obtain ⟨m, _, _⟩ := hSlice (Over.mk g) _ e (fun _ _ _ _ ↦
        Over.OverMorphism.ext (LaxCommaPartOrd.Hom.ext (PartOrd.ext fun _ ↦ rfl)))
      exact m.left.le_val PUnit.unit
  · rintro ⟨hDescPos, hJoin⟩
    exact isDescent_of_map_of_fullyFaithful (laxCommaPartOrdToPreord X) f
      ((laxComma_isDescent_iff ((laxCommaPartOrdToPreord X).map f)).mpr
        ⟨(preord_isDescent_iff _).mpr ((partOrd_isDescent_iff f.hom).mp hDescPos), hJoin⟩)

/-- When `X` admits global binary meets, descent morphisms and pullback-stable regular
epimorphisms coincide in `LaxCommaPartOrd X`. -/
theorem laxCommaPartOrd_isDescent_iff_isStableRegularEpi [HasBinaryMeets X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) :
    IsDescent f ↔ IsStableRegularEpi f := by
  rw [laxCommaPartOrd_isDescent_iff, laxCommaPartOrd_isStableRegularEpi_iff_of_hasBinaryMeets,
    partOrd_isDescent_iff_isStableRegularEpi]

/-- **Appendix A, Theorem (3)**: characterization of effective descent morphisms in
`LaxCommaPartOrd X` for a locally complete partial order `X`, with exact posetal equalities in the
descent-compatibility condition. -/
theorem laxCommaPartOrd_isEffectiveDescent_iff [IsLocallyComplete X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      IsEffectiveDescent f.hom ∧
        (∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁) (w : X) (hw : w ≤ B.val b₀),
          IsLocalLUB (B.val b₀)
            { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁) (h₀ : f.hom a₀ = b₀) (_ : f.hom a₁ = b₁),
              z = localMeet hw ((f.le_val a₀).trans_eq (congrArg B.val h₀)) } w) ∧
        (∀ (σ : A.base → X) (hσ : ∀ a, σ a ≤ A.val a),
          (∀ (b : B.base) (a a' : A.base) (ha : f.hom a = b) (ha' : f.hom a' = b),
            localMeet ((hσ a').trans ((f.le_val a').trans_eq (congrArg B.val ha')))
              ((f.le_val a).trans_eq (congrArg B.val ha)) =
            localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              ((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha)))) →
          ∀ (b : B.base) (a' : A.base) (ha' : f.hom a' = b),
            localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
              (localSup_le_bound (B.val b) { x : X | ∃ a : A.base, f.hom a = b ∧ x = σ a }) =
            σ a') := by
  rw [laxCommaPartOrd_isEffectiveDescent_iff_preord, laxComma_isEffectiveDescent_iff]
  refine and_congr (isEffectiveDescent_partOrd_iff_preord f.hom).symm (and_congr_right fun _ ↦
    forall_congr' fun σ ↦ forall_congr' fun hσ ↦ ?_)
  have hanti {x y : X} : AntisymmRel (· ≤ ·) x y ↔ x = y :=
    ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩
  exact imp_congr
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ forall_congr' fun _ ↦ hanti)
    (forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ hanti)

/-- The two-element chain `Fin 2` is a complete preorder (hence locally complete with global
binary meets). -/
instance instIsCompletePreorderFin2 : IsCompletePreorder (Fin 2) where
  exists_isLUB S := by
    classical
    by_cases h1 : (1 : Fin 2) ∈ S
    · exact ⟨1, fun x _ ↦ Fin.le_last x, fun u hu ↦ hu h1⟩
    · refine ⟨0, fun x hx ↦ ?_, fun u _ ↦ Fin.zero_le u⟩
      fin_cases x <;> [exact le_rfl; exact (h1 hx).elim]

/-- Counterexample to the printed unrestricted-join condition in Appendix A, Theorem (3): on the
two-element frame `Fin 2`, the identity morphism on the two-element discrete poset weighted
constantly by `1` is an effective descent morphism in `LaxCommaPartOrd (Fin 2)`, yet the
compatible family `σ(false) = 0, σ(true) = 1` fails `α(a') ∧ ⋁_{a ∈ A} σ(a) = σ(a')` at
`a' = false`. -/
theorem not_printed_appendix_thm_part3 :
    ∃ (A B : LaxCommaPartOrd (Fin 2)) (f : A ⟶ B),
      IsEffectiveDescent f ∧
      ∃ (σ : A.base → Fin 2) (hσ : ∀ a, σ a ≤ A.val a),
        (∀ (b : B.base) (a a' : A.base) (ha : f.hom a = b) (ha' : f.hom a' = b),
          localMeet ((hσ a').trans ((f.le_val a').trans_eq (congrArg B.val ha')))
            ((f.le_val a).trans_eq (congrArg B.val ha)) =
          localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
            ((hσ a).trans ((f.le_val a).trans_eq (congrArg B.val ha)))) ∧
        ∃ (b : B.base) (a' : A.base) (ha' : f.hom a' = b),
          localMeet ((f.le_val a').trans_eq (congrArg B.val ha'))
            (localSup_le_bound (B.val b) { x : Fin 2 | ∃ a : A.base, x = σ a }) ≠
          σ a' := by
  let A : LaxCommaPartOrd (Fin 2) :=
    ⟨PartOrd.of (DiscreteIdx Bool), ⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩⟩
  let σ : A.base → Fin 2 := fun a ↦ match (a : Bool) with | false => 0 | true => 1
  refine ⟨A, A, 𝟙 A, IsEffectiveDescent.of_isIso (𝟙 A),
    σ, fun b ↦ by cases (b : Bool) <;> decide, ?_,
    (false : DiscreteIdx Bool), (false : DiscreteIdx Bool), rfl, ?_⟩
  · intro b a a' ha ha'
    have hEq : a = a' := ha.trans ha'.symm; subst hEq
    exact le_antisymm (localMeet_comm_antisymmRel _ _).1 (localMeet_comm_antisymmRel _ _).2
  · have hS : ∀ x ∈ { x : Fin 2 | ∃ a : A.base, x = σ a }, x ≤ (1 : Fin 2) := by
      rintro x ⟨b, rfl⟩; cases (b : Bool) <;> decide
    have h1_le_meet : (1 : Fin 2) ≤ localMeet (le_rfl : (1 : Fin 2) ≤ 1)
        (localSup_le_bound (1 : Fin 2) { x : Fin 2 | ∃ a : A.base, x = σ a }) :=
      le_localMeet _ _ le_rfl (le_localSup hS ⟨(true : DiscreteIdx Bool), rfl⟩)
    intro hEq; rw [hEq] at h1_le_meet; exact absurd h1_le_meet (by decide)

/-- **Appendix A, Corollary**: when `X` is locally a frame, a morphism `f : A ⟶ B` in
`LaxCommaPartOrd X` is an effective descent morphism if and only if `f.hom` is an effective
descent morphism in `PartOrd` and every `b₀ ≤ b₁` satisfies
`B.val b₀ = ⋁_{a₀ ≤ a₁, f aᵢ = bᵢ} A.val a₀` in `↓ B.val b₀`. -/
theorem laxCommaPartOrd_isEffectiveDescent_iff_of_locallyFrame [IsLocallyFrame X]
    {A B : LaxCommaPartOrd X} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      IsEffectiveDescent f.hom ∧
        ∀ (b₀ b₁ : B.base) (_ : b₀ ≤ b₁),
          IsLocalLUB (B.val b₀)
            { z : X | ∃ (a₀ a₁ : A.base) (_ : a₀ ≤ a₁),
              f.hom a₀ = b₀ ∧ f.hom a₁ = b₁ ∧ z = A.val a₀ } (B.val b₀) := by
  rw [laxCommaPartOrd_isEffectiveDescent_iff_preord,
    laxComma_isEffectiveDescent_iff_of_locallyCartesianClosed]
  exact and_congr (isEffectiveDescent_partOrd_iff_preord f.hom).symm Iff.rfl

end AppendixTheorem

end Papers.arxiv_2407_08573
