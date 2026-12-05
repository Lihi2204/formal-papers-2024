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

public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import PaperLib.CategoryTheory.RegularCategory.DescentMorphism
public import Papers.arxiv_2407_08573.Defs

import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Data.Fin.Basic
import Papers.arxiv_2407_08573.FamilialDescent

/-!
# Subcategory Descent Criterion and Descent in `Preord`

This module formalizes the foundational descent criteria used in
*Effective descent morphisms of ordered families* (`arXiv:2407.08573`) under standard Lean axioms:

1. **Section 1, Theorem `th:obstruction`** (`isEffectiveDescent_iff_of_fullyFaithful_pullback`):
   the Janelidze--Tholen criterion for effective descent along a fully faithful,
   pullback-preserving functor, restated directly in terms of arbitrary pullback squares, together
   with reflection of descent morphisms (`isDescent_of_map_of_fullyFaithful`).
2. **Regular epimorphisms in `Preord`** (`preord_isRegularEpi_surjective`,
   `preord_isRegularEpi_reflTransGen`, `preord_isRegularEpi_iff`,
   `preord_isRegularEpi_of_lift_le`): a monotone map `f : A ⟶ B` in `Preord.{u}` is a regular
   epimorphism if and only if it is surjective and the preorder on `B` is the reflexive-transitive
   closure of the image of `≤` on `A`.
3. **Section 1, Theorem `[JS]` (Janelidze--Sobral characterization in `Preord`)**:
   - `preord_isStableRegularEpi_iff`: pullback-stable regular epimorphisms in `Preord` are
     precisely the monotone maps lifting every comparable pair `b₀ ≤ b₁`.
   - `preord_isDescent_iff` and `preord_isDescent_iff_isStableRegularEpi`: descent morphisms in
     `Preord` coincide with pullback-stable regular epimorphisms and are characterized by lifting
     comparable pairs.
   - `preord_isEffectiveDescent_iff`: effective descent morphisms in `Preord` are precisely the
     monotone maps lifting every composable chain `b₀ ≤ b₁ ≤ b₂`.

The corresponding characterizations in `PartOrd` (Appendix A, Lemma `lem:ap`) are formalized in
`Papers.arxiv_2407_08573.PartOrdDescent`.

## Main declarations
- `Papers.arxiv_2407_08573.isEffectiveDescent_iff_of_fullyFaithful_pullback`
- `Papers.arxiv_2407_08573.isDescent_of_map_of_fullyFaithful`
- `Papers.arxiv_2407_08573.preord_isRegularEpi_surjective`
- `Papers.arxiv_2407_08573.preord_isRegularEpi_reflTransGen`
- `Papers.arxiv_2407_08573.preord_isRegularEpi_iff`
- `Papers.arxiv_2407_08573.preord_isRegularEpi_of_lift_le`
- `Papers.arxiv_2407_08573.preord_isStableRegularEpi_iff`
- `Papers.arxiv_2407_08573.preord_isDescent_iff`
- `Papers.arxiv_2407_08573.preord_isDescent_iff_isStableRegularEpi`
- `Papers.arxiv_2407_08573.preord_isEffectiveDescent_iff`

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`):
- Section 1 (lines 230--276): Theorem `th:obstruction` and Theorem `[JS]`.

## Formalization Notes
None.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace Papers.arxiv_2407_08573

open scoped Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section Obstruction

universe v₁ v₂ u₁ u₂

/-- **Section 1, Theorem `th:obstruction`**: Let `F : A ⥤ D` be a fully faithful,
pullback-preserving functor between categories with pullbacks, and let `f : A₀ ⟶ B₀` in `A`
be a morphism such that `F.map f` is an effective descent morphism in `D`. Then `f` is an
effective descent morphism in `A` if and only if for every pullback square with right vertical
edge `g : E ⟶ F.obj B₀`, bottom edge `F.map f`, and top-left vertex `F.obj C`, the object `E`
lies in the essential image of `F`. -/
theorem isEffectiveDescent_iff_of_fullyFaithful_pullback
    {A : Type u₁} [Category.{v₁} A] [HasPullbacks A]
    {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
    (F : A ⥤ D) [F.Full] [F.Faithful] [PreservesLimitsOfShape WalkingCospan F]
    {A₀ B₀ : A} (f : A₀ ⟶ B₀) (hf : IsEffectiveDescent (F.map f)) :
    IsEffectiveDescent f ↔
      ∀ (C : A) (E : D) (g : E ⟶ F.obj B₀)
        (p₁ : F.obj C ⟶ E) (p₂ : F.obj C ⟶ F.obj A₀),
        IsPullback p₁ p₂ g (F.map f) → F.essImage E := by
  let eA : A ≌ ULiftHom.{v₂} A := ULiftHom.equiv
  let eD : D ≌ ULiftHom.{v₁} D := ULiftHom.equiv
  have : HasPullbacks (ULiftHom.{v₂} A) :=
    Adjunction.hasLimitsOfShape_of_equivalence eA.inverse
  have : HasPullbacks (ULiftHom.{v₁} D) :=
    Adjunction.hasLimitsOfShape_of_equivalence eD.inverse
  let J : ULiftHom.{v₂} A ⥤ ULiftHom.{v₁} D := eA.inverse ⋙ F ⋙ eD.functor
  have : J.Full := inferInstance
  have : J.Faithful := inferInstance
  have : PreservesLimitsOfShape WalkingCospan J := inferInstance
  have hfJ : IsEffectiveDescent (J.map (eA.functor.map f)) :=
    (isEffectiveDescent_map_iff_of_equivalence eD (F.map f)).mpr hf
  have hMain := isEffectiveDescent_iff_essImage_of_fullyFaithful J (eA.functor.map f) hfJ
  rw [← isEffectiveDescent_map_iff_of_equivalence eA f, hMain]
  constructor
  · intro h C E g p₁ p₂ hsq
    have hEssPB : J.essImage (Limits.pullback (eD.functor.map g) (J.map (eA.functor.map f))) :=
      ⟨eA.functor.obj C, ⟨(hsq.map eD.functor).isoPullback⟩⟩
    obtain ⟨X, ⟨eX⟩⟩ := h (eD.functor.obj E) (eD.functor.map g) hEssPB
    exact ⟨eA.inverse.obj X, ⟨eD.functor.preimageIso eX⟩⟩
  · intro h X g hg
    obtain ⟨C, ⟨eC⟩⟩ := hg
    let E : D := eD.inverse.obj X
    let gD : E ⟶ F.obj B₀ := eD.inverse.map g
    let sqX : IsPullback
        (eC.hom ≫ Limits.pullback.fst g (J.map (eA.functor.map f)))
        (eC.hom ≫ Limits.pullback.snd g (J.map (eA.functor.map f)))
        g (J.map (eA.functor.map f)) :=
      (IsPullback.of_hasPullback g (J.map (eA.functor.map f))).of_iso eC.symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
    have hEssE : F.essImage E :=
      h (eA.inverse.obj C) E gD
        (eD.inverse.map (eC.hom ≫ Limits.pullback.fst g (J.map (eA.functor.map f))))
        (eD.inverse.map (eC.hom ≫ Limits.pullback.snd g (J.map (eA.functor.map f))))
        (sqX.map eD.inverse)
    obtain ⟨Y, ⟨eY⟩⟩ := hEssE
    exact ⟨eA.functor.obj Y, ⟨eD.functor.mapIso eY⟩⟩

/-- Any fully faithful, pullback-preserving functor between categories with pullbacks reflects
descent morphisms. -/
theorem isDescent_of_map_of_fullyFaithful
    {A : Type u₁} [Category.{v₁} A] [HasPullbacks A]
    {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
    (F : A ⥤ D) [F.Full] [F.Faithful] [PreservesLimitsOfShape WalkingCospan F]
    {A₀ B₀ : A} (f : A₀ ⟶ B₀) (hf : IsDescent (F.map f)) :
    IsDescent f := by
  rw [isDescent_iff_slice_coequalizer] at hf ⊢
  intro X₀ W e he
  let p : Limits.pullback X₀.hom f ⟶ X₀.left := Limits.pullback.fst X₀.hom f
  have hε : ((Over.mapPullbackAdj f).counit.app X₀).left = p := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  let K : A := Limits.pullback p p
  let k₁ : K ⟶ Limits.pullback X₀.hom f := Limits.pullback.fst p p
  let k₂ : K ⟶ Limits.pullback X₀.hom f := Limits.pullback.snd p p
  let KO : Over B₀ := Over.mk (k₁ ≫ ((Over.map f).obj ((Over.pullback f).obj X₀)).hom)
  let k₁O : KO ⟶ (Over.map f).obj ((Over.pullback f).obj X₀) := Over.homMk k₁ rfl
  have hk₂_w : k₂ ≫ ((Over.map f).obj ((Over.pullback f).obj X₀)).hom = KO.hom := by
    change k₂ ≫ (Limits.pullback.snd X₀.hom f ≫ f) =
      k₁ ≫ (Limits.pullback.snd X₀.hom f ≫ f)
    rw [← Limits.pullback.condition (f := X₀.hom) (g := f), ← assoc, ← assoc,
      Limits.pullback.condition (f := p) (g := p)]
  let k₂O : KO ⟶ (Over.map f).obj ((Over.pullback f).obj X₀) := Over.homMk k₂ hk₂_w
  have hk_eq : k₁O ≫ (Over.mapPullbackAdj f).counit.app X₀ =
      k₂O ≫ (Over.mapPullbackAdj f).counit.app X₀ := by
    apply Over.OverMorphism.ext
    change k₁ ≫ ((Over.mapPullbackAdj f).counit.app X₀).left =
      k₂ ≫ ((Over.mapPullbackAdj f).counit.app X₀).left
    rw [hε]
    exact Limits.pullback.condition
  have hke : k₁ ≫ e.left = k₂ ≫ e.left :=
    congrArg Over.Hom.left (he KO k₁O k₂O hk_eq)
  let sq : IsPullback (F.map p) (F.map (Limits.pullback.snd X₀.hom f))
      (F.map X₀.hom) (F.map f) := (IsPullback.of_hasPullback X₀.hom f).map F
  let θ : F.obj (Limits.pullback X₀.hom f) ≅ Limits.pullback (F.map X₀.hom) (F.map f) :=
    sq.isoPullback
  have hθ_fst : θ.inv ≫ F.map p = Limits.pullback.fst (F.map X₀.hom) (F.map f) := by
    rw [← sq.isoPullback_hom_fst, Iso.inv_hom_id_assoc]
  have hθ_snd : θ.inv ≫ F.map (Limits.pullback.snd X₀.hom f) =
      Limits.pullback.snd (F.map X₀.hom) (F.map f) := by
    rw [← sq.isoPullback_hom_snd, Iso.inv_hom_id_assoc]
  let X₀' : Over (F.obj B₀) := Over.mk (F.map X₀.hom)
  let W' : Over (F.obj B₀) := Over.mk (F.map W.hom)
  have he'_w : (θ.inv ≫ F.map e.left) ≫ W'.hom =
      ((Over.map (F.map f)).obj ((Over.pullback (F.map f)).obj X₀')).hom := by
    change (θ.inv ≫ F.map e.left) ≫ F.map W.hom =
      Limits.pullback.snd (F.map X₀.hom) (F.map f) ≫ F.map f
    rw [assoc, ← F.map_comp, Over.w e]
    change θ.inv ≫ F.map (Limits.pullback.snd X₀.hom f ≫ f) = _
    rw [F.map_comp, ← assoc, hθ_snd]
  let e' : (Over.map (F.map f)).obj ((Over.pullback (F.map f)).obj X₀') ⟶ W' :=
    Over.homMk (θ.inv ≫ F.map e.left) he'_w
  have hε' : ((Over.mapPullbackAdj (F.map f)).counit.app X₀').left =
      Limits.pullback.fst (F.map X₀.hom) (F.map f) := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  have sqK : IsPullback (F.map k₁) (F.map k₂) (F.map p) (F.map p) :=
    (IsPullback.of_hasPullback p p).map F
  obtain ⟨u', hu', huniq'⟩ := hf X₀' W' e' (fun Z' g₁' g₂' hg' ↦ by
    have hg'_left : (g₁'.left ≫ θ.inv) ≫ F.map p = (g₂'.left ≫ θ.inv) ≫ F.map p := by
      rw [assoc, assoc, hθ_fst, ← hε']
      exact congrArg Over.Hom.left hg'
    let t : Z'.left ⟶ F.obj K := sqK.lift (g₁'.left ≫ θ.inv) (g₂'.left ≫ θ.inv) hg'_left
    have ht₁ : t ≫ F.map k₁ = g₁'.left ≫ θ.inv := sqK.lift_fst _ _ _
    have ht₂ : t ≫ F.map k₂ = g₂'.left ≫ θ.inv := sqK.lift_snd _ _ _
    apply Over.OverMorphism.ext
    change g₁'.left ≫ (θ.inv ≫ F.map e.left) = g₂'.left ≫ (θ.inv ≫ F.map e.left)
    rw [← assoc, ← assoc, ← ht₁, ← ht₂, assoc, assoc, ← F.map_comp, ← F.map_comp, hke])
  let u : X₀ ⟶ W := Over.homMk (F.preimage u'.left) (F.map_injective (by
    rw [F.map_comp, F.map_preimage]; exact Over.w u'))
  refine ⟨u, ?_, fun v hv ↦ ?_⟩
  · apply Over.OverMorphism.ext
    apply F.map_injective
    change F.map (((Over.mapPullbackAdj f).counit.app X₀).left ≫ F.preimage u'.left) =
      F.map e.left
    rw [hε, F.map_comp, F.map_preimage, ← sq.isoPullback_hom_fst, assoc, ← hε']
    have hu'_left : ((Over.mapPullbackAdj (F.map f)).counit.app X₀').left ≫ u'.left =
        θ.inv ≫ F.map e.left := congrArg Over.Hom.left hu'
    rw [hu'_left, Iso.hom_inv_id_assoc]
  · let v' : X₀' ⟶ W' := Over.homMk (F.map v.left) (by
      change F.map v.left ≫ F.map W.hom = F.map X₀.hom
      rw [← F.map_comp, Over.w v])
    have hv' : (Over.mapPullbackAdj (F.map f)).counit.app X₀' ≫ v' = e' := by
      apply Over.OverMorphism.ext
      change ((Over.mapPullbackAdj (F.map f)).counit.app X₀').left ≫ F.map v.left =
        θ.inv ≫ F.map e.left
      rw [hε', ← hθ_fst, assoc, ← F.map_comp, ← hε]
      exact congrArg (fun m ↦ θ.inv ≫ F.map m) (congrArg Over.Hom.left hv)
    have hv'_eq : v' = u' := huniq' v' hv'
    apply Over.OverMorphism.ext
    apply F.map_injective
    have hlv : F.map v.left = u'.left := congrArg Over.Hom.left hv'_eq
    change F.map v.left = F.map (F.preimage u'.left)
    rw [F.map_preimage, hlv]

end Obstruction

section AuxiliaryOrderCarriers

universe u

private structure IndiscreteBool : Type u where
  val : ULift.{u} Bool

private instance : Preorder IndiscreteBool.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

private structure DiscreteFin2 : Type u where
  val : ULift.{u} (Fin 2)

private instance : PartialOrder DiscreteFin2.{u} where
  le a b := a.val = b.val
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm a b h _ := by cases a; cases b; congr

private structure LinearFin2 : Type u where
  val : ULift.{u} (Fin 2)

private instance : PartialOrder LinearFin2.{u} where
  le a b := a.val.down ≤ b.val.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm a b h₁ h₂ := by
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        cases a; cases b
        congr
        exact le_antisymm h₁ h₂

private def fin2Map {B : Type u} (b₀ b₁ : B) (i : Fin 2) : B :=
  match i with
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁

private lemma fin2Map_mono {B : Type u} [Preorder B] {b₀ b₁ : B} (h : b₀ ≤ b₁) :
    Monotone (fun x : LinearFin2.{u} ↦ fin2Map b₀ b₁ x.val.down) := by
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact h
  · exact absurd hij (by decide)
  · exact le_rfl

private def fin3Map {B : Type u} (b₀ b₁ b₂ : B) (i : Fin 3) : B :=
  match i with
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂

private structure Chain3Carrier {A B : Type u} (f : A → B) (b₀ b₁ b₂ : B) : Type u where
  idx : ULift.{u} (Fin 3)
  pt : A
  eq : fin3Map b₀ b₁ b₂ idx.down = f pt

@[instance_reducible]
private def chain3Preorder {A B : Type u} [Preorder A] {f : A → B} {b₀ b₁ b₂ : B}
    (hno : ¬ ∃ a₀ a₁ a₂ : A, a₀ ≤ a₁ ∧ a₁ ≤ a₂ ∧ f a₀ = b₀ ∧ f a₁ = b₁ ∧ f a₂ = b₂) :
    Preorder (Chain3Carrier f b₀ b₁ b₂) where
  le p q := p.idx.down ≤ q.idx.down ∧ p.pt ≤ q.pt ∧ ¬(p.idx.down = 0 ∧ q.idx.down = 2)
  le_refl p := ⟨le_rfl, le_rfl, fun ⟨h₀, h₂⟩ ↦ by rw [h₀] at h₂; exact absurd h₂ (by decide)⟩
  le_trans p q r hpq hqr := by
    refine ⟨hpq.1.trans hqr.1, hpq.2.1.trans hqr.2.1, fun ⟨hp0, hr2⟩ ↦ ?_⟩
    rcases q with ⟨⟨qi⟩, qa, hqeq⟩
    fin_cases qi
    · exact hqr.2.2 ⟨rfl, hr2⟩
    · refine hno ⟨p.pt, qa, r.pt, hpq.2.1, hqr.2.1, ?_, ?_, ?_⟩
      · rw [← p.eq, hp0]; rfl
      · rw [← hqeq]; rfl
      · rw [← r.eq, hr2]; rfl
    · exact hpq.2.2 ⟨hp0, rfl⟩

private lemma exists_rel_zero_one_of_reflTransGen
    {R : LinearFin2.{u} → LinearFin2.{u} → Prop}
    (h : Relation.ReflTransGen R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) : R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := by
  have haux : ∀ y : LinearFin2.{u}, Relation.ReflTransGen R ⟨⟨0⟩⟩ y →
      y = ⟨⟨1⟩⟩ → R ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ := fun y hy ↦ by
    induction hy with
    | refl =>
      intro h01
      exact absurd (congrArg (fun z : LinearFin2.{u} ↦ z.val.down) h01) (by decide)
    | @tail b c _ hbc ih =>
      intro hc
      subst hc
      rcases b with ⟨⟨bi⟩⟩
      fin_cases bi
      · exact hbc
      · exact ih rfl
  exact haux ⟨⟨1⟩⟩ h rfl

end AuxiliaryOrderCarriers

section PreordDescent

universe u

private lemma preord_hom_congr {X Y : Preord.{u}} {f g : X ⟶ Y} (h : f = g) (x : X) :
    f x = g x := congrArg (fun k : X ⟶ Y ↦ k x) h

private noncomputable def preordPullbackIso {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B) :
    Limits.pullback f g ≅ Preord.of { p : A × C // f p.1 = g p.2 } :=
  limit.isoLimitCone ⟨preordPullbackCone f g, preordIsLimitPullbackCone f g⟩

private lemma preordPullbackIso_hom_fst {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (w : ↥(Limits.pullback f g)) :
    ((preordPullbackIso f g).hom w).1.1 = Limits.pullback.fst f g w :=
  preord_hom_congr
    (limit.isoLimitCone_hom_π ⟨preordPullbackCone f g, preordIsLimitPullbackCone f g⟩
      WalkingCospan.left) w

private lemma preordPullbackIso_hom_snd {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (w : ↥(Limits.pullback f g)) :
    ((preordPullbackIso f g).hom w).1.2 = Limits.pullback.snd f g w :=
  preord_hom_congr
    (limit.isoLimitCone_hom_π ⟨preordPullbackCone f g, preordIsLimitPullbackCone f g⟩
      WalkingCospan.right) w

private noncomputable def preordPullbackMk {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (a : A) (c : C) (h : f a = g c) : ↥(Limits.pullback f g) :=
  (preordPullbackIso f g).inv ⟨(a, c), h⟩

private lemma preordPullbackMk_fst {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (a : A) (c : C) (h : f a = g c) :
    Limits.pullback.fst f g (preordPullbackMk f g a c h) = a := by
  rw [← preordPullbackIso_hom_fst, preordPullbackMk, Preord.hom_inv_apply]

private lemma preordPullbackMk_snd {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (a : A) (c : C) (h : f a = g c) :
    Limits.pullback.snd f g (preordPullbackMk f g a c h) = c := by
  rw [← preordPullbackIso_hom_snd, preordPullbackMk, Preord.hom_inv_apply]

private lemma preordPullback_cond {A B C : Preord.{u}} (f : A ⟶ B) (g : C ⟶ B)
    (w : ↥(Limits.pullback f g)) :
    f (Limits.pullback.fst f g w) = g (Limits.pullback.snd f g w) :=
  preord_hom_congr (Limits.pullback.condition (f := f) (g := g)) w

private lemma preordPullback_ext {A B C : Preord.{u}} {f : A ⟶ B} {g : C ⟶ B}
    {w₁ w₂ : ↥(Limits.pullback f g)}
    (h₁ : Limits.pullback.fst f g w₁ = Limits.pullback.fst f g w₂)
    (h₂ : Limits.pullback.snd f g w₁ = Limits.pullback.snd f g w₂) :
    w₁ = w₂ := by
  have heq : (preordPullbackIso f g).hom w₁ = (preordPullbackIso f g).hom w₂ :=
    Subtype.ext (Prod.ext
      ((preordPullbackIso_hom_fst f g w₁).trans (h₁.trans (preordPullbackIso_hom_fst f g w₂).symm))
      ((preordPullbackIso_hom_snd f g w₁).trans (h₂.trans (preordPullbackIso_hom_snd f g w₂).symm)))
  rw [← Preord.inv_hom_apply (preordPullbackIso f g) w₁,
    ← Preord.inv_hom_apply (preordPullbackIso f g) w₂, heq]

private lemma preordPullback_le_iff {A B C : Preord.{u}} {f : A ⟶ B} {g : C ⟶ B}
    {w₁ w₂ : ↥(Limits.pullback f g)} :
    w₁ ≤ w₂ ↔
      Limits.pullback.fst f g w₁ ≤ Limits.pullback.fst f g w₂ ∧
        Limits.pullback.snd f g w₁ ≤ Limits.pullback.snd f g w₂ := by
  refine ⟨fun h ↦ ⟨(Limits.pullback.fst f g).hom.monotone h,
    (Limits.pullback.snd f g).hom.monotone h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← Preord.inv_hom_apply (preordPullbackIso f g) w₁,
    ← Preord.inv_hom_apply (preordPullbackIso f g) w₂]
  refine (preordPullbackIso f g).inv.hom.monotone ⟨?_, ?_⟩
  · rwa [preordPullbackIso_hom_fst, preordPullbackIso_hom_fst]
  · rwa [preordPullbackIso_hom_snd, preordPullbackIso_hom_snd]

/-- Every regular epimorphism in `Preord.{u}` is surjective on underlying sets. -/
theorem preord_isRegularEpi_surjective {E Z : Preord.{u}} (p : E ⟶ Z) [IsRegularEpi p] :
    Function.Surjective p := by
  classical
  have : Epi p := (IsRegularEpi.getStruct p).epi
  intro z
  let h₁ : Z ⟶ Preord.of IndiscreteBool.{u} :=
    Preord.ofHom ⟨fun _ ↦ ⟨⟨true⟩⟩, fun _ _ _ ↦ trivial⟩
  let h₂ : Z ⟶ Preord.of IndiscreteBool.{u} :=
    Preord.ofHom ⟨fun z' ↦ ⟨⟨if z' ∈ Set.range p then true else false⟩⟩, fun _ _ _ ↦ trivial⟩
  have heq : h₁ = h₂ := (cancel_epi p).mp (Preord.ext fun e ↦ by
    change (⟨⟨true⟩⟩ : IndiscreteBool.{u}) = ⟨⟨if p e ∈ Set.range p then true else false⟩⟩
    simp)
  have hz := congrArg (fun b : IndiscreteBool.{u} ↦ b.val.down) (preord_hom_congr heq z)
  change true = (if z ∈ Set.range p then true else false) at hz
  by_contra hnot
  simp [hnot] at hz

private structure ReflTransCarrier {Z : Type u} (R : Z → Z → Prop) : Type u where
  val : Z

private instance {Z : Type u} {R : Z → Z → Prop} : Preorder (ReflTransCarrier R) where
  le a b := Relation.ReflTransGen R a.val b.val
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

/-- For any regular epimorphism `p : E ⟶ Z` in `Preord.{u}`, the preorder on `Z` is contained in
the reflexive-transitive closure of the image of `≤` along `p`. -/
theorem preord_isRegularEpi_reflTransGen {E Z : Preord.{u}} (p : E ⟶ Z) [IsRegularEpi p]
    {z₁ z₂ : Z} (hz : z₁ ≤ z₂) :
    Relation.ReflTransGen
      (fun x y : Z ↦ ∃ e₁ e₂ : E, e₁ ≤ e₂ ∧ p e₁ = x ∧ p e₂ = y) z₁ z₂ := by
  let R : Z → Z → Prop := fun x y ↦ ∃ e₁ e₂ : E, e₁ ≤ e₂ ∧ p e₁ = x ∧ p e₂ = y
  let Z' : Preord.{u} := Preord.of (ReflTransCarrier R)
  let p' : E ⟶ Z' := Preord.ofHom ⟨fun e ↦ ⟨p e⟩, fun e₁ e₂ h ↦
    Relation.ReflTransGen.single ⟨e₁, e₂, h, rfl, rfl⟩⟩
  obtain ⟨hc⟩ := (isRegularEpi_iff_isColimit_kernelPair p).mp inferInstance
  have hcond : Limits.pullback.fst p p ≫ p' = Limits.pullback.snd p p ≫ p' :=
    Preord.ext fun w ↦ by
      change (⟨p (Limits.pullback.fst p p w)⟩ : ReflTransCarrier R) =
        ⟨p (Limits.pullback.snd p p w)⟩
      exact congrArg ReflTransCarrier.mk (preordPullback_cond p p w)
  let d : Z ⟶ Z' := Cofork.IsColimit.desc hc p' hcond
  have hd_fac : p ≫ d = p' := Cofork.IsColimit.π_desc hc
  have hsurj : Function.Surjective p := preord_isRegularEpi_surjective p
  have hd_id : ∀ z : Z, (d z).val = z := fun z ↦ by
    obtain ⟨e, rfl⟩ := hsurj z
    exact congrArg ReflTransCarrier.val (preord_hom_congr hd_fac e)
  have hmono : Relation.ReflTransGen R (d z₁).val (d z₂).val := d.hom.monotone hz
  rwa [hd_id z₁, hd_id z₂] at hmono

/-- A morphism `f : A ⟶ B` in `Preord.{u}` is a regular epimorphism if and only if `f` is
surjective and `≤` on `B` is generated as a preorder by the image of `≤` on `A`. -/
theorem preord_isRegularEpi_iff {A B : Preord.{u}} (f : A ⟶ B) :
    IsRegularEpi f ↔
      Function.Surjective f ∧
        ∀ b₀ b₁ : B, b₀ ≤ b₁ →
          Relation.ReflTransGen
            (fun x y : B ↦ ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = x ∧ f a₁ = y) b₀ b₁ := by
  constructor
  · intro hf
    exact ⟨preord_isRegularEpi_surjective f, fun _ _ h ↦ preord_isRegularEpi_reflTransGen f h⟩
  · rintro ⟨hsurj, hrt⟩
    rw [isRegularEpi_iff_isColimit_kernelPair]
    refine ⟨Cofork.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm ↦ ?_)⟩
    · have hfib : ∀ {a₁ a₂ : A}, f a₁ = f a₂ → s.π a₁ = s.π a₂ := fun {a₁ a₂} heq ↦ by
        have hc := preord_hom_congr s.condition (preordPullbackMk f f a₁ a₂ heq)
        change s.π (Limits.pullback.fst f f _) = s.π (Limits.pullback.snd f f _) at hc
        rwa [preordPullbackMk_fst, preordPullbackMk_snd] at hc
      refine Preord.ofHom ⟨fun b ↦ s.π (hsurj b).choose, fun b₀ b₁ hle ↦ ?_⟩
      have hchain := hrt b₀ b₁ hle
      clear hle
      induction hchain with
      | refl => exact le_rfl
      | @tail x y _ hxy ih =>
        obtain ⟨a₀, a₁, ha, hx, hy⟩ := hxy
        refine ih.trans ?_
        dsimp only
        rw [hfib ((hsurj x).choose_spec.trans hx.symm), hfib ((hsurj y).choose_spec.trans hy.symm)]
        exact s.π.hom.monotone ha
    · apply Preord.ext
      intro a
      have hc := preord_hom_congr s.condition
        (preordPullbackMk f f (hsurj (f a)).choose a (hsurj (f a)).choose_spec)
      change s.π (Limits.pullback.fst f f _) = s.π (Limits.pullback.snd f f _) at hc
      rwa [preordPullbackMk_fst, preordPullbackMk_snd] at hc
    · apply Preord.ext
      intro b
      obtain ⟨a, rfl⟩ := hsurj b
      have hma := preord_hom_congr hm a
      have hc := preord_hom_congr s.condition
        (preordPullbackMk f f (hsurj (f a)).choose a (hsurj (f a)).choose_spec)
      change s.π (Limits.pullback.fst f f _) = s.π (Limits.pullback.snd f f _) at hc
      rw [preordPullbackMk_fst, preordPullbackMk_snd] at hc
      exact hma.trans hc.symm

/-- Every monotone map in `Preord.{u}` that lifts all comparable pairs `z₀ ≤ z₁` is a regular
epimorphism. -/
theorem preord_isRegularEpi_of_lift_le {E Z : Preord.{u}} (p : E ⟶ Z)
    (hp : ∀ z₀ z₁ : Z, z₀ ≤ z₁ → ∃ e₀ e₁ : E, e₀ ≤ e₁ ∧ p e₀ = z₀ ∧ p e₁ = z₁) :
    IsRegularEpi p :=
  (preord_isRegularEpi_iff p).mpr
    ⟨fun z ↦ let ⟨e, _, _, he, _⟩ := hp z z le_rfl; ⟨e, he⟩,
      fun z₀ z₁ h ↦ Relation.ReflTransGen.single (hp z₀ z₁ h)⟩

/-- **Section 1, Theorem `[JS]` (stable regular epimorphisms in `Preord`)**: A morphism `f : A ⟶ B`
in `Preord.{u}` is a pullback-stable regular epimorphism if and only if every comparable pair
`b₀ ≤ b₁` in `B` lifts to a comparable pair `a₀ ≤ a₁` in `A`. -/
theorem preord_isStableRegularEpi_iff {A B : Preord.{u}} (f : A ⟶ B) :
    IsStableRegularEpi f ↔
      ∀ b₀ b₁ : B, b₀ ≤ b₁ → ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = b₀ ∧ f a₁ = b₁ := by
  rw [isStableRegularEpi_iff_forall_pullback_fst]
  constructor
  · intro hf b₀ b₁ hb
    let g : Preord.of LinearFin2.{u} ⟶ B :=
      Preord.ofHom ⟨fun x ↦ fin2Map b₀ b₁ x.val.down, fin2Map_mono hb⟩
    have : IsRegularEpi (Limits.pullback.fst g f) := hf g
    have hrt := preord_isRegularEpi_reflTransGen (Limits.pullback.fst g f)
      (show (⟨⟨0⟩⟩ : LinearFin2.{u}) ≤ ⟨⟨1⟩⟩ from by decide)
    obtain ⟨w₀, w₁, hw, h₀, h₁⟩ := exists_rel_zero_one_of_reflTransGen hrt
    refine ⟨Limits.pullback.snd g f w₀, Limits.pullback.snd g f w₁,
      (Limits.pullback.snd g f).hom.monotone hw, ?_, ?_⟩
    · have hc := (preordPullback_cond g f w₀).symm
      rw [h₀] at hc; exact hc
    · have hc := (preordPullback_cond g f w₁).symm
      rw [h₁] at hc; exact hc
  · intro hf Z g
    apply preord_isRegularEpi_of_lift_le
    intro z₀ z₁ hz
    obtain ⟨a₀, a₁, ha, h₀, h₁⟩ := hf (g z₀) (g z₁) (g.hom.monotone hz)
    refine ⟨preordPullbackMk g f z₀ a₀ h₀.symm, preordPullbackMk g f z₁ a₁ h₁.symm,
      preordPullback_le_iff.mpr ?_, preordPullbackMk_fst _ _ _ _ _, preordPullbackMk_fst _ _ _ _ _⟩
    rw [preordPullbackMk_fst, preordPullbackMk_fst, preordPullbackMk_snd, preordPullbackMk_snd]
    exact ⟨hz, ha⟩

/-- **Section 1, Theorem `[JS]` (descent morphisms in `Preord`)**: A morphism `f : A ⟶ B` in
`Preord.{u}` is a descent morphism if and only if every comparable pair `b₀ ≤ b₁` in `B` lifts
to a comparable pair `a₀ ≤ a₁` in `A`. -/
theorem preord_isDescent_iff {A B : Preord.{u}} (f : A ⟶ B) :
    IsDescent f ↔
      ∀ b₀ b₁ : B, b₀ ≤ b₁ → ∃ a₀ a₁ : A, a₀ ≤ a₁ ∧ f a₀ = b₀ ∧ f a₁ = b₁ := by
  constructor
  · intro hDesc
    have hSlice := (isDescent_iff_slice_coequalizer f).mp hDesc
    have hsurj : Function.Surjective f := fun b ↦ by
      by_contra hnot
      let X₀ : Over B := Over.mk (Preord.ofHom ⟨fun _ : ULift.{u} PUnit ↦ b, fun _ _ _ ↦ le_rfl⟩)
      let W : Over B := Over.mk (Preord.ofHom ⟨fun _ : DiscreteFin2.{u} ↦ b, fun _ _ _ ↦ le_rfl⟩)
      let u₀ : X₀ ⟶ W := Over.homMk
        (Preord.ofHom ⟨fun _ ↦ ⟨⟨0⟩⟩, fun _ _ _ ↦ rfl⟩) (Preord.ext fun _ ↦ rfl)
      let u₁ : X₀ ⟶ W := Over.homMk
        (Preord.ofHom ⟨fun _ ↦ ⟨⟨1⟩⟩, fun _ _ _ ↦ rfl⟩) (Preord.ext fun _ ↦ rfl)
      have heq : (Over.mapPullbackAdj f).counit.app X₀ ≫ u₁ =
          (Over.mapPullbackAdj f).counit.app X₀ ≫ u₀ :=
        Over.OverMorphism.ext (Preord.ext fun w ↦ by
          exfalso
          exact hnot ⟨Limits.pullback.snd X₀.hom f w, (preordPullback_cond X₀.hom f w).symm⟩)
      obtain ⟨_, _, huniq⟩ := hSlice X₀ W ((Over.mapPullbackAdj f).counit.app X₀ ≫ u₀)
        (fun _ _ _ h ↦ by rw [← assoc, h, assoc])
      have hu : u₀ = u₁ := (huniq u₀ rfl).trans (huniq u₁ heq).symm
      have h01 := preord_hom_congr (congrArg Over.Hom.left hu) ⟨PUnit.unit⟩
      change (⟨⟨0⟩⟩ : DiscreteFin2.{u}) = ⟨⟨1⟩⟩ at h01
      exact absurd (congrArg (fun x : DiscreteFin2.{u} ↦ x.val.down) h01) (by decide)
    intro b₀ b₁ hb
    by_contra hno
    let Y : Over B := Over.mk (Preord.ofHom
      ⟨fun x : LinearFin2.{u} ↦ fin2Map b₀ b₁ x.val.down, fin2Map_mono hb⟩)
    let W : Over B := Over.mk (Preord.ofHom
      ⟨fun x : DiscreteFin2.{u} ↦ fin2Map b₀ b₁ x.val.down,
        fun x₁ x₂ h ↦ by
          have heq : x₁.val = x₂.val := h
          dsimp only; rw [heq]⟩)
    have hε : ((Over.mapPullbackAdj f).counit.app Y).left = Limits.pullback.fst Y.hom f := by
      rw [Over.mapPullbackAdj_counit_app]; rfl
    have he_mono : Monotone (fun w : ↥(Limits.pullback Y.hom f) ↦
        (⟨(Limits.pullback.fst Y.hom f w).val⟩ : DiscreteFin2.{u})) := by
      intro w₁ w₂ hw
      have hfst : (Limits.pullback.fst Y.hom f w₁).val.down ≤
          (Limits.pullback.fst Y.hom f w₂).val.down := (Limits.pullback.fst Y.hom f).hom.monotone hw
      have hsnd := (Limits.pullback.snd Y.hom f).hom.monotone hw
      change (Limits.pullback.fst Y.hom f w₁).val = (Limits.pullback.fst Y.hom f w₂).val
      rcases h₁ : (Limits.pullback.fst Y.hom f w₁).val with ⟨i₁⟩
      rcases h₂ : (Limits.pullback.fst Y.hom f w₂).val with ⟨i₂⟩
      rw [h₁, h₂] at hfst
      fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exfalso
        refine hno ⟨Limits.pullback.snd Y.hom f w₁, Limits.pullback.snd Y.hom f w₂, hsnd, ?_, ?_⟩
        · have hc := (preordPullback_cond Y.hom f w₁).symm
          change f _ = fin2Map b₀ b₁ (Limits.pullback.fst Y.hom f w₁).val.down at hc
          rw [h₁] at hc; exact hc
        · have hc := (preordPullback_cond Y.hom f w₂).symm
          change f _ = fin2Map b₀ b₁ (Limits.pullback.fst Y.hom f w₂).val.down at hc
          rw [h₂] at hc; exact hc
      · exact absurd hfst (by decide)
      · rfl
    let e : (Over.map f).obj ((Over.pullback f).obj Y) ⟶ W :=
      Over.homMk (Preord.ofHom ⟨fun w ↦ ⟨(Limits.pullback.fst Y.hom f w).val⟩, he_mono⟩)
        (Preord.ext fun w ↦ preordPullback_cond Y.hom f w)
    obtain ⟨u, hu, _⟩ := hSlice Y W e (fun Z g₁ g₂ hg ↦ by
      apply Over.OverMorphism.ext
      apply Preord.ext
      intro z
      have hgz := preord_hom_congr (congrArg Over.Hom.left hg) z
      change ((Over.mapPullbackAdj f).counit.app Y).left (g₁.left z) =
        ((Over.mapPullbackAdj f).counit.app Y).left (g₂.left z) at hgz
      rw [hε] at hgz
      change (⟨(Limits.pullback.fst Y.hom f (g₁.left z)).val⟩ : DiscreteFin2.{u}) =
        ⟨(Limits.pullback.fst Y.hom f (g₂.left z)).val⟩
      rw [hgz])
    obtain ⟨a₀, ha₀⟩ := hsurj b₀
    obtain ⟨a₁, ha₁⟩ := hsurj b₁
    have hu_eq : ∀ w : ↥(Limits.pullback Y.hom f),
        u.left (Limits.pullback.fst Y.hom f w) = ⟨(Limits.pullback.fst Y.hom f w).val⟩ := fun w ↦ by
      have hw := preord_hom_congr (congrArg Over.Hom.left hu) w
      change u.left (((Over.mapPullbackAdj f).counit.app Y).left w) = _ at hw
      rwa [hε] at hw
    have hu0 : u.left ⟨⟨0⟩⟩ = ⟨⟨0⟩⟩ := by
      have h := hu_eq (preordPullbackMk Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm)
      have hfst0 : Limits.pullback.fst Y.hom f (preordPullbackMk Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm) =
          ⟨⟨0⟩⟩ := preordPullbackMk_fst Y.hom f ⟨⟨0⟩⟩ a₀ ha₀.symm
      rw [hfst0] at h
      exact h
    have hu1 : u.left ⟨⟨1⟩⟩ = ⟨⟨1⟩⟩ := by
      have h := hu_eq (preordPullbackMk Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm)
      have hfst1 : Limits.pullback.fst Y.hom f (preordPullbackMk Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm) =
          ⟨⟨1⟩⟩ := preordPullbackMk_fst Y.hom f ⟨⟨1⟩⟩ a₁ ha₁.symm
      rw [hfst1] at h
      exact h
    have hle : u.left ⟨⟨0⟩⟩ ≤ u.left ⟨⟨1⟩⟩ :=
      u.left.hom.monotone (show (⟨⟨0⟩⟩ : LinearFin2.{u}) ≤ ⟨⟨1⟩⟩ from by decide)
    rw [hu0, hu1] at hle
    exact absurd (congrArg ULift.down hle) (by decide)
  · intro hf
    exact isDescent_of_isStableRegularEpi ((preord_isStableRegularEpi_iff f).mpr hf)

/-- **Section 1, Theorem `[JS]`**: In `Preord.{u}`, descent morphisms coincide with
pullback-stable regular epimorphisms. -/
theorem preord_isDescent_iff_isStableRegularEpi {A B : Preord.{u}} (f : A ⟶ B) :
    IsDescent f ↔ IsStableRegularEpi f :=
  (preord_isDescent_iff f).trans (preord_isStableRegularEpi_iff f).symm

private noncomputable def preordT_fst {A B : Preord.{u}} (f : A ⟶ B) (X : Over A) :
    ((Over.mapPullbackAdj f).toMonad.obj X).left ⟶ X.left :=
  Limits.pullback.fst (X.hom ≫ f) f

private noncomputable def preordT_snd {A B : Preord.{u}} (f : A ⟶ B) (X : Over A) :
    ((Over.mapPullbackAdj f).toMonad.obj X).left ⟶ A :=
  Limits.pullback.snd (X.hom ≫ f) f

private noncomputable def preordT_mk {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    (p : X.left) (a : A) (h : f (X.hom p) = f a) :
    ((Over.mapPullbackAdj f).toMonad.obj X).left :=
  preordPullbackMk (X.hom ≫ f) f p a ((Preord.comp_apply X.hom f p).trans h)

private lemma preordT_mk_fst {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    (p : X.left) (a : A) (h : f (X.hom p) = f a) :
    preordT_fst f X (preordT_mk f X p a h) = p :=
  preordPullbackMk_fst (X.hom ≫ f) f p a _

private lemma preordT_mk_snd {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    (p : X.left) (a : A) (h : f (X.hom p) = f a) :
    preordT_snd f X (preordT_mk f X p a h) = a :=
  preordPullbackMk_snd (X.hom ≫ f) f p a _

private lemma preordT_cond {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    (z : ((Over.mapPullbackAdj f).toMonad.obj X).left) :
    f (X.hom (preordT_fst f X z)) = f (preordT_snd f X z) :=
  preordPullback_cond (X.hom ≫ f) f z

private lemma preordT_ext {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    {z₁ z₂ : ((Over.mapPullbackAdj f).toMonad.obj X).left}
    (h₁ : preordT_fst f X z₁ = preordT_fst f X z₂)
    (h₂ : preordT_snd f X z₁ = preordT_snd f X z₂) : z₁ = z₂ :=
  preordPullback_ext h₁ h₂

private lemma preordT_le_iff {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    {z₁ z₂ : ((Over.mapPullbackAdj f).toMonad.obj X).left} :
    z₁ ≤ z₂ ↔ preordT_fst f X z₁ ≤ preordT_fst f X z₂ ∧
      preordT_snd f X z₁ ≤ preordT_snd f X z₂ :=
  preordPullback_le_iff

private lemma preord_overMap_pullback_fst {A B : Preord.{u}} {f : A ⟶ B} {X Y : Over B}
    (u : X ⟶ Y) (w : ↥(Limits.pullback X.hom f)) :
    Limits.pullback.fst Y.hom f (((Over.pullback f).map u).left w) =
      u.left (Limits.pullback.fst X.hom f w) :=
  preord_hom_congr (by simp [Over.pullback_map_left] :
    ((Over.pullback f).map u).left ≫ Limits.pullback.fst Y.hom f =
      Limits.pullback.fst X.hom f ≫ u.left) w

private lemma preord_overMap_pullback_snd {A B : Preord.{u}} {f : A ⟶ B} {X Y : Over B}
    (u : X ⟶ Y) (w : ↥(Limits.pullback X.hom f)) :
    Limits.pullback.snd Y.hom f (((Over.pullback f).map u).left w) =
      Limits.pullback.snd X.hom f w :=
  preord_hom_congr (Over.w ((Over.pullback f).map u)) w

private lemma preordT_map_fst {A B : Preord.{u}} (f : A ⟶ B) {X Y : Over A} (u : X ⟶ Y)
    (z : ((Over.mapPullbackAdj f).toMonad.obj X).left) :
    preordT_fst f Y (((Over.mapPullbackAdj f).toMonad.map u).left z) =
      u.left (preordT_fst f X z) :=
  preord_overMap_pullback_fst ((Over.map f).map u) z

private lemma preordT_map_snd {A B : Preord.{u}} (f : A ⟶ B) {X Y : Over A} (u : X ⟶ Y)
    (z : ((Over.mapPullbackAdj f).toMonad.obj X).left) :
    preordT_snd f Y (((Over.mapPullbackAdj f).toMonad.map u).left z) =
      preordT_snd f X z :=
  preord_overMap_pullback_snd ((Over.map f).map u) z

private lemma preordT_η_fst {A B : Preord.{u}} (f : A ⟶ B) (X : Over A) (x : X.left) :
    preordT_fst f X (((Over.mapPullbackAdj f).toMonad.η.app X).left x) = x := by
  have htri : ((Over.mapPullbackAdj f).toMonad.η.app X).left ≫
      ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left = 𝟙 X.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj f).left_triangle_components X)
  have hc : ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left = preordT_fst f X := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  rw [hc] at htri
  exact preord_hom_congr htri x

private lemma preordT_η_snd {A B : Preord.{u}} (f : A ⟶ B) (X : Over A) (x : X.left) :
    preordT_snd f X (((Over.mapPullbackAdj f).toMonad.η.app X).left x) = X.hom x :=
  preord_hom_congr (Over.w ((Over.mapPullbackAdj f).toMonad.η.app X)) x

private lemma preordT_μ_fst {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    (z : (((Over.mapPullbackAdj f).toMonad.toFunctor ⋙
      (Over.mapPullbackAdj f).toMonad.toFunctor).obj X).left) :
    preordT_fst f X (((Over.mapPullbackAdj f).toMonad.μ.app X).left z) =
      preordT_fst f X (preordT_fst f ((Over.mapPullbackAdj f).toMonad.obj X) z) := by
  have hc : ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)).left = preordT_fst f X := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  have h := preord_overMap_pullback_fst
    ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)) z
  rwa [hc] at h

private lemma preordT_μ_snd {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    (z : (((Over.mapPullbackAdj f).toMonad.toFunctor ⋙
      (Over.mapPullbackAdj f).toMonad.toFunctor).obj X).left) :
    preordT_snd f X (((Over.mapPullbackAdj f).toMonad.μ.app X).left z) =
      preordT_snd f ((Over.mapPullbackAdj f).toMonad.obj X) z :=
  preord_overMap_pullback_snd ((Over.mapPullbackAdj f).counit.app ((Over.map f).obj X)) z

private noncomputable def preordK_fst {A B : Preord.{u}} (f : A ⟶ B) (Y : Over B) :
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A.left ⟶ Y.left :=
  Limits.pullback.fst Y.hom f

private noncomputable def preordK_snd {A B : Preord.{u}} (f : A ⟶ B) (Y : Over B) :
    ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A.left ⟶ A :=
  Limits.pullback.snd Y.hom f

private lemma preordK_le_iff {A B : Preord.{u}} (f : A ⟶ B) (Y : Over B)
    {w₁ w₂ : ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A.left} :
    w₁ ≤ w₂ ↔ preordK_fst f Y w₁ ≤ preordK_fst f Y w₂ ∧
      preordK_snd f Y w₁ ≤ preordK_snd f Y w₂ :=
  preordPullback_le_iff

private lemma preordK_a_fst {A B : Preord.{u}} (f : A ⟶ B) (Y : Over B)
    (z : ((Over.mapPullbackAdj f).toMonad.obj
      ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A).left) :
    preordK_fst f Y (((Monad.comparison (Over.mapPullbackAdj f)).obj Y).a.left z) =
      preordK_fst f Y (preordT_fst f _ z) := by
  have hc : ((Over.mapPullbackAdj f).counit.app Y).left = preordK_fst f Y := by
    rw [Over.mapPullbackAdj_counit_app]; rfl
  have h := preord_overMap_pullback_fst ((Over.mapPullbackAdj f).counit.app Y) z
  rwa [hc] at h

private lemma preordK_a_snd {A B : Preord.{u}} (f : A ⟶ B) (Y : Over B)
    (z : ((Over.mapPullbackAdj f).toMonad.obj
      ((Monad.comparison (Over.mapPullbackAdj f)).obj Y).A).left) :
    preordK_snd f Y (((Monad.comparison (Over.mapPullbackAdj f)).obj Y).a.left z) =
      preordT_snd f _ z :=
  preord_overMap_pullback_snd ((Over.mapPullbackAdj f).counit.app Y) z

private lemma preordT_map_mk {A B : Preord.{u}} (f : A ⟶ B) {X Y : Over A} (u : X ⟶ Y)
    (p : X.left) (a : A) (h : f (X.hom p) = f a) (h' : f (Y.hom (u.left p)) = f a) :
    ((Over.mapPullbackAdj f).toMonad.map u).left (preordT_mk f X p a h) =
      preordT_mk f Y (u.left p) a h' :=
  preordT_ext f Y
    ((preordT_map_fst f u _).trans ((congrArg u.left (preordT_mk_fst f X p a h)).trans
      (preordT_mk_fst f Y (u.left p) a h').symm))
    ((preordT_map_snd f u _).trans ((preordT_mk_snd f X p a h).trans
      (preordT_mk_snd f Y (u.left p) a h').symm))

private lemma preordT_μ_mk {A B : Preord.{u}} (f : A ⟶ B) (X : Over A)
    (p : X.left) (a₁ a₂ : A) (h₁ : f (X.hom p) = f a₁)
    (h₂' : f (((Over.mapPullbackAdj f).toMonad.obj X).hom (preordT_mk f X p a₁ h₁)) = f a₂)
    (h₁₂ : f (X.hom p) = f a₂) :
    ((Over.mapPullbackAdj f).toMonad.μ.app X).left
      (preordT_mk f ((Over.mapPullbackAdj f).toMonad.obj X) (preordT_mk f X p a₁ h₁) a₂ h₂') =
      preordT_mk f X p a₂ h₁₂ :=
  preordT_ext f X
    ((preordT_μ_fst f X _).trans
      ((congrArg (preordT_fst f X) (preordT_mk_fst f _ _ _ _)).trans
        ((preordT_mk_fst f X p a₁ h₁).trans (preordT_mk_fst f X p a₂ h₁₂).symm)))
    ((preordT_μ_snd f X _).trans
      ((preordT_mk_snd f _ _ _ _).trans (preordT_mk_snd f X p a₂ h₁₂).symm))

/-- **Section 1, Theorem `[JS]` (effective descent morphisms in `Preord`)**: A morphism `f : A ⟶ B`
in `Preord.{u}` is an effective descent morphism if and only if every composable triple
`b₀ ≤ b₁ ≤ b₂` in `B` lifts to a composable triple `a₀ ≤ a₁ ≤ a₂` in `A`. -/
theorem preord_isEffectiveDescent_iff {A B : Preord.{u}} (f : A ⟶ B) :
    IsEffectiveDescent f ↔
      ∀ b₀ b₁ b₂ : B, b₀ ≤ b₁ → b₁ ≤ b₂ →
        ∃ a₀ a₁ a₂ : A, a₀ ≤ a₁ ∧ a₁ ≤ a₂ ∧ f a₀ = b₀ ∧ f a₁ = b₁ ∧ f a₂ = b₂ := by
  let T := (Over.mapPullbackAdj f).toMonad
  let K := Monad.comparison (Over.mapPullbackAdj f)
  constructor
  · intro hf b₀ b₁ b₂ h01 h12
    have hDesc := (preord_isDescent_iff f).mp hf.isDescent
    have : K.IsEquivalence := (isEffectiveDescent_iff_isEquivalence_comparison f).mp hf
    by_contra hno
    let instP : Preorder (Chain3Carrier f b₀ b₁ b₂) := chain3Preorder hno
    let PObj : Preord.{u} := @Preord.of (Chain3Carrier f b₀ b₁ b₂) instP
    let P : Over A := Over.mk (Preord.ofHom ⟨fun p : PObj ↦ p.pt, fun _ _ h ↦
      (show _ ∧ _ ∧ _ from h).2.1⟩)
    let actFun : (T.obj P).left → PObj := fun w ↦
      ⟨(preordT_fst f P w).idx, preordT_snd f P w,
        (preordT_fst f P w).eq.trans (preordT_cond f P w)⟩
    let act : T.obj P ⟶ P := Over.homMk
      (Preord.ofHom ⟨actFun, fun w₁ w₂ hw ↦ by
        have hfst : _ ∧ _ ∧ _ := (preordT_fst f P).hom.monotone hw
        have hsnd := (preordT_snd f P).hom.monotone hw
        exact ⟨hfst.1, hsnd, hfst.2.2⟩⟩)
      (Preord.ext fun _ ↦ rfl)
    let PAlg : T.Algebra :=
      { A := P
        a := act
        unit := Over.OverMorphism.ext (Preord.ext fun p ↦ by
          change actFun ((T.η.app P).left p) = p
          rcases p with ⟨i, a, heq⟩
          dsimp [actFun]
          congr 1
          · exact congrArg Chain3Carrier.idx (preordT_η_fst f P ⟨i, a, heq⟩)
          · exact preordT_η_snd f P ⟨i, a, heq⟩)
        assoc := Over.OverMorphism.ext (Preord.ext fun z ↦ by
          change actFun ((T.μ.app P).left z) = actFun ((T.map act).left z)
          dsimp [actFun]
          congr 1
          · rw [preordT_μ_fst, preordT_map_fst]; rfl
          · rw [preordT_μ_snd, preordT_map_snd]) }
    let Y : Over B := K.objPreimage PAlg
    let e : K.obj Y ≅ PAlg := K.objObjPreimageIso PAlg
    let φ : K.obj Y ⟶ PAlg := e.hom
    let ψ : PAlg ⟶ K.obj Y := e.inv
    have hfib : ∀ (i : Fin 3) (a a' : A) (ha : fin3Map b₀ b₁ b₂ i = f a)
        (ha' : fin3Map b₀ b₁ b₂ i = f a'),
        preordK_fst f Y (ψ.f.left ⟨⟨i⟩, a', ha'⟩) =
          preordK_fst f Y (ψ.f.left ⟨⟨i⟩, a, ha⟩) := by
      intro i a a' ha ha'
      let p : PAlg.A.left := ⟨⟨i⟩, a, ha⟩
      let z : (T.obj PAlg.A).left := preordT_mk f PAlg.A p a' (ha.symm.trans ha')
      have hψ := preord_hom_congr (congrArg (fun m ↦ m.left ≫ preordK_fst f Y) ψ.h) z
      change preordK_fst f Y ((K.obj Y).a.left ((T.map ψ.f).left z)) =
        preordK_fst f Y (ψ.f.left (actFun z)) at hψ
      rw [preordK_a_fst f Y, preordT_map_fst f ψ.f z, preordT_mk_fst] at hψ
      have hact : actFun z = (⟨⟨i⟩, a', ha'⟩ : PObj) := by
        dsimp [actFun, z]
        congr 1
        · exact congrArg Chain3Carrier.idx (preordT_mk_fst f PAlg.A p a' _)
        · exact preordT_mk_snd f PAlg.A p a' _
      rw [hact] at hψ
      exact hψ.symm
    obtain ⟨a₀₁, a₁₀, ha01, hf01, hf10⟩ := hDesc b₀ b₁ h01
    obtain ⟨a₁₂, a₂₁, ha12, hf12, hf21⟩ := hDesc b₁ b₂ h12
    obtain ⟨a₀₂, a₂₀, ha02, hf02, hf20⟩ := hDesc b₀ b₂ (h01.trans h12)
    let p₀₁ : PObj := ⟨⟨0⟩, a₀₁, hf01.symm⟩
    let p₁₀ : PObj := ⟨⟨1⟩, a₁₀, hf10.symm⟩
    let p₁₂ : PObj := ⟨⟨1⟩, a₁₂, hf12.symm⟩
    let p₂₁ : PObj := ⟨⟨2⟩, a₂₁, hf21.symm⟩
    let p₀₂ : PObj := ⟨⟨0⟩, a₀₂, hf02.symm⟩
    let p₂₀ : PObj := ⟨⟨2⟩, a₂₀, hf20.symm⟩
    have hp01 : p₀₁ ≤ p₁₀ := by
      change (0 : Fin 3) ≤ 1 ∧ a₀₁ ≤ a₁₀ ∧ ¬((0 : Fin 3) = 0 ∧ (1 : Fin 3) = 2)
      exact ⟨by decide, ha01, by decide⟩
    have hp12 : p₁₂ ≤ p₂₁ := by
      change (1 : Fin 3) ≤ 2 ∧ a₁₂ ≤ a₂₁ ∧ ¬((1 : Fin 3) = 0 ∧ (2 : Fin 3) = 2)
      exact ⟨by decide, ha12, by decide⟩
    have hy01 : preordK_fst f Y (ψ.f.left p₀₁) ≤ preordK_fst f Y (ψ.f.left p₁₀) :=
      (preordK_fst f Y).hom.monotone (ψ.f.left.hom.monotone hp01)
    have hy12 : preordK_fst f Y (ψ.f.left p₁₂) ≤ preordK_fst f Y (ψ.f.left p₂₁) :=
      (preordK_fst f Y).hom.monotone (ψ.f.left.hom.monotone hp12)
    have hy02 : preordK_fst f Y (ψ.f.left p₀₂) ≤ preordK_fst f Y (ψ.f.left p₂₀) := by
      have h0 : preordK_fst f Y (ψ.f.left p₀₂) = preordK_fst f Y (ψ.f.left p₀₁) :=
        hfib 0 a₀₁ a₀₂ hf01.symm hf02.symm
      have h1 : preordK_fst f Y (ψ.f.left p₁₀) = preordK_fst f Y (ψ.f.left p₁₂) :=
        hfib 1 a₁₂ a₁₀ hf12.symm hf10.symm
      have h2 : preordK_fst f Y (ψ.f.left p₂₀) = preordK_fst f Y (ψ.f.left p₂₁) :=
        hfib 2 a₂₁ a₂₀ hf21.symm hf20.symm
      rw [h0, h2]
      exact hy01.trans (h1 ▸ hy12)
    have hψle : ψ.f.left p₀₂ ≤ ψ.f.left p₂₀ := by
      refine (preordK_le_iff f Y).mpr ⟨hy02, ?_⟩
      have hs0 : preordK_snd f Y (ψ.f.left p₀₂) = a₀₂ :=
        preord_hom_congr (Over.w ψ.f) p₀₂
      have hs2 : preordK_snd f Y (ψ.f.left p₂₀) = a₂₀ :=
        preord_hom_congr (Over.w ψ.f) p₂₀
      rw [hs0, hs2]
      exact ha02
    have hφψ : φ.f.left (ψ.f.left p₀₂) ≤ φ.f.left (ψ.f.left p₂₀) :=
      φ.f.left.hom.monotone hψle
    have hid : ∀ p : PObj, φ.f.left (ψ.f.left p) = p := fun p ↦
      preord_hom_congr (congrArg (fun m : PAlg ⟶ PAlg ↦ m.f.left) e.inv_hom_id) p
    rw [hid p₀₂, hid p₂₀] at hφψ
    exact (show _ ∧ _ ∧ _ from hφψ).2.2 ⟨rfl, rfl⟩
  · intro hf
    rw [isEffectiveDescent_iff_isEquivalence_comparison]
    have hDesc : IsDescent f := (preord_isDescent_iff f).mpr fun b₀ b₁ hb ↦ by
      obtain ⟨a₀, a₁, _, h01, _, hf0, hf1, _⟩ := hf b₀ b₁ b₁ hb le_rfl
      exact ⟨a₀, a₁, h01, hf0, hf1⟩
    obtain ⟨hFull, hFaith⟩ := (isDescent_iff f).mp hDesc
    have hEss : K.EssSurj := ⟨fun X ↦ by
      let P : Preord.{u} := X.A.left
      let α : P ⟶ A := X.A.hom
      let actVal (p : P) (a : A) (h : f (α p) = f a) : P :=
        X.a.left (preordT_mk f X.A p a h)
      have hact_congr : ∀ {p₁ p₂ : P} {a₁ a₂ : A} (hp : p₁ = p₂) (ha : a₁ = a₂)
          (h₁ : f (α p₁) = f a₁) (h₂ : f (α p₂) = f a₂),
          actVal p₁ a₁ h₁ = actVal p₂ a₂ h₂ := by
        rintro p _ a _ rfl rfl h₁ h₂; rfl
      have hα_act : ∀ (p : P) (a : A) (h : f (α p) = f a), α (actVal p a h) = a := fun p a h ↦
        (preord_hom_congr (Over.w X.a) _).trans (preordT_mk_snd f X.A p a h)
      have hact_self : ∀ p : P, actVal p (α p) rfl = p := fun p ↦ by
        have hu : X.a.left ((T.η.app X.A).left p) = p :=
          preord_hom_congr (congrArg Over.Hom.left X.unit) p
        have heq : (T.η.app X.A).left p = preordT_mk f X.A p (α p) rfl :=
          preordT_ext f X.A
            ((preordT_η_fst f X.A p).trans (preordT_mk_fst f X.A p (α p) rfl).symm)
            ((preordT_η_snd f X.A p).trans (preordT_mk_snd f X.A p (α p) rfl).symm)
        rw [heq] at hu
        exact hu
      have hact_assoc : ∀ (p : P) (a₁ a₂ : A) (h₁ : f (α p) = f a₁) (h₂ : f a₁ = f a₂),
          actVal (actVal p a₁ h₁) a₂ ((congrArg f (hα_act p a₁ h₁)).trans h₂) =
            actVal p a₂ (h₁.trans h₂) := fun p a₁ a₂ h₁ h₂ ↦ by
        let w₁ := preordT_mk f X.A p a₁ h₁
        have hz_eq : f ((T.obj X.A).hom w₁) = f a₂ :=
          (congrArg f (preordT_mk_snd f X.A p a₁ h₁)).trans h₂
        let z := preordT_mk f (T.obj X.A) w₁ a₂ hz_eq
        have ha : X.a.left ((T.μ.app X.A).left z) = X.a.left ((T.map X.a).left z) :=
          preord_hom_congr (congrArg Over.Hom.left X.assoc) z
        have hL : (T.map X.a).left z = preordT_mk f X.A (actVal p a₁ h₁) a₂
            ((congrArg f (hα_act p a₁ h₁)).trans h₂) :=
          preordT_map_mk f X.a w₁ a₂ hz_eq _
        have hR : (T.μ.app X.A).left z = preordT_mk f X.A p a₂ (h₁.trans h₂) :=
          preordT_μ_mk f X.A p a₁ a₂ h₁ hz_eq (h₁.trans h₂)
        rw [hL, hR] at ha
        exact ha.symm
      have hact_mono : ∀ {p₁ p₂ : P} {a₁ a₂ : A} (h₁ : f (α p₁) = f a₁) (h₂ : f (α p₂) = f a₂),
          p₁ ≤ p₂ → a₁ ≤ a₂ → actVal p₁ a₁ h₁ ≤ actVal p₂ a₂ h₂ := fun h₁ h₂ hp ha ↦ by
        refine X.a.left.hom.monotone ((preordT_le_iff f X.A).mpr ?_)
        rw [preordT_mk_fst, preordT_mk_fst, preordT_mk_snd, preordT_mk_snd]
        exact ⟨hp, ha⟩
      let sim : P → P → Prop := fun p q ↦ ∃ h : f (α p) = f (α q), actVal p (α q) h = q
      have hsim_eqv : Equivalence sim :=
        { refl := fun p ↦ ⟨rfl, hact_self p⟩
          symm := fun {p q} ⟨h, hact⟩ ↦ ⟨h.symm, by
            have h' := hact_assoc p (α q) (α p) h h.symm
            exact (hact_congr hact.symm rfl _ _).trans (h'.trans (hact_self p))⟩
          trans := fun {p q r} ⟨h₁, hact₁⟩ ⟨h₂, hact₂⟩ ↦ ⟨h₁.trans h₂, by
            rw [← hact_assoc p (α q) (α r) h₁ h₂]
            exact (hact_congr hact₁ rfl _ _).trans hact₂⟩ }
      have hsim_act : ∀ (p : P) (a : A) (h : f (α p) = f a), sim p (actVal p a h) := fun p a h ↦
        ⟨h.trans (congrArg f (hα_act p a h)).symm, hact_congr rfl (hα_act p a h) _ _⟩
      have hact_of_sim : ∀ {p q : P} {a : A} (hpq : sim p q) (hp : f (α p) = f a)
          (hq : f (α q) = f a), actVal p a hp = actVal q a hq := fun {p q a} ⟨h, hact⟩ hp hq ↦
        (hact_assoc p (α q) a h hq).symm.trans (hact_congr hact rfl _ _)
      let sSetoid : Setoid P := ⟨sim, hsim_eqv⟩
      let QType : Type u := Quotient sSetoid
      let leQ : QType → QType → Prop := fun x y ↦
        ∃ p q : P, Quotient.mk sSetoid p = x ∧ Quotient.mk sSetoid q = y ∧ p ≤ q
      let instQ : Preorder QType :=
        { le := leQ
          lt := fun x y ↦ leQ x y ∧ ¬ leQ y x
          le_refl := fun x ↦ Quotient.inductionOn x fun p ↦ ⟨p, p, rfl, rfl, le_rfl⟩
          le_trans := fun x y z ⟨p₀, q₁, hp₀, hq₁, hpq⟩ ⟨q₂, r₀, hq₂, hr₀, hqr⟩ ↦ by
            have hqsim : sim q₁ q₂ := Quotient.exact (hq₁.trans hq₂.symm)
            have h01 : f (α p₀) ≤ f (α q₁) := f.hom.monotone (α.hom.monotone hpq)
            have h12 : f (α q₁) ≤ f (α r₀) := by
              rw [hqsim.1]; exact f.hom.monotone (α.hom.monotone hqr)
            obtain ⟨a₀, a₁, a₂, ha01, ha12, hf0, hf1, hf2⟩ := hf _ _ _ h01 h12
            let p' := actVal p₀ a₀ hf0.symm
            let q₁' := actVal q₁ a₁ hf1.symm
            let q₂' := actVal q₂ a₁ (hqsim.1.symm.trans hf1.symm)
            let r' := actVal r₀ a₂ hf2.symm
            have hqeq : q₁' = q₂' := hact_of_sim hqsim hf1.symm (hqsim.1.symm.trans hf1.symm)
            have hpq' : p' ≤ q₁' := hact_mono hf0.symm hf1.symm hpq ha01
            have hqr' : q₂' ≤ r' := hact_mono (hqsim.1.symm.trans hf1.symm) hf2.symm hqr ha12
            have hpr : p' ≤ r' := hpq'.trans (hqeq.symm ▸ hqr')
            refine ⟨p', r', ?_, ?_, hpr⟩
            · rw [← hp₀]; exact Quotient.sound (hsim_eqv.symm (hsim_act p₀ a₀ hf0.symm))
            · rw [← hr₀]; exact Quotient.sound (hsim_eqv.symm (hsim_act r₀ a₂ hf2.symm))
          lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
      let Q : Preord.{u} := @Preord.of QType instQ
      let qHomFun : Q → B := Quotient.lift (fun p : P ↦ f (α p)) (fun _ _ h ↦ h.1)
      let Y : Over B := Over.mk (Preord.ofHom ⟨qHomFun, fun x y hxy ↦ by
        obtain ⟨p, q, hp, hq, hpq⟩ := hxy
        rw [← hp, ← hq]; exact f.hom.monotone (α.hom.monotone hpq)⟩)
      have hYp : ∀ p : P, Y.hom (Quotient.mk sSetoid p) = f (α p) := fun _ ↦ rfl
      have hOut_hom : ∀ x : Q, f (α (Quotient.out (s := sSetoid) x)) = Y.hom x := fun x ↦ by
        have hq : Quotient.mk sSetoid (Quotient.out (s := sSetoid) x) = x := Quotient.out_eq x
        conv_rhs => rw [← hq]
        rfl
      let toFun : ↥(Limits.pullback Y.hom f) → P := fun w ↦
        actVal (Quotient.out (s := sSetoid) (Limits.pullback.fst Y.hom f w))
          (Limits.pullback.snd Y.hom f w)
          ((hOut_hom (Limits.pullback.fst Y.hom f w)).trans (preordPullback_cond Y.hom f w))
      have htoFun_eq : ∀ (w : ↥(Limits.pullback Y.hom f)) (p : P)
          (hp : Quotient.mk sSetoid p = Limits.pullback.fst Y.hom f w)
          (hfa : f (α p) = f (Limits.pullback.snd Y.hom f w)),
          toFun w = actVal p (Limits.pullback.snd Y.hom f w) hfa := fun w p hp hfa ↦ by
        have hsim : sim (Quotient.out (s := sSetoid) (Limits.pullback.fst Y.hom f w)) p :=
          Quotient.exact ((Quotient.out_eq _).trans hp.symm)
        dsimp only [toFun]
        exact hact_of_sim hsim _ hfa
      let eHom : (Over.pullback f).obj Y ⟶ X.A := Over.homMk
        (Preord.ofHom ⟨toFun, fun w₁ w₂ hw ↦ by
          have hfst : leQ (Limits.pullback.fst Y.hom f w₁) (Limits.pullback.fst Y.hom f w₂) :=
            (Limits.pullback.fst Y.hom f).hom.monotone hw
          have hsnd := (Limits.pullback.snd Y.hom f).hom.monotone hw
          obtain ⟨p₁, p₂, hp₁, hp₂, hp12⟩ := hfst
          have hf₁ : f (α p₁) = f (Limits.pullback.snd Y.hom f w₁) := by
            have := preordPullback_cond Y.hom f w₁
            rw [← hp₁] at this; exact this
          have hf₂ : f (α p₂) = f (Limits.pullback.snd Y.hom f w₂) := by
            have := preordPullback_cond Y.hom f w₂
            rw [← hp₂] at this; exact this
          rw [htoFun_eq w₁ p₁ hp₁ hf₁, htoFun_eq w₂ p₂ hp₂ hf₂]
          exact hact_mono hf₁ hf₂ hp12 hsnd⟩)
        (Preord.ext fun w ↦ hα_act _ _ _)
      let eInvFun : P → ↥(Limits.pullback Y.hom f) := fun p ↦
        preordPullbackMk Y.hom f (Quotient.mk sSetoid p) (α p) (hYp p)
      let eInv : X.A ⟶ (Over.pullback f).obj Y := Over.homMk
        (Preord.ofHom ⟨eInvFun, fun p₁ p₂ hp ↦ by
          refine preordPullback_le_iff.mpr ?_
          dsimp only [eInvFun]
          rw [preordPullbackMk_fst, preordPullbackMk_fst, preordPullbackMk_snd,
            preordPullbackMk_snd]
          exact ⟨⟨p₁, p₂, rfl, rfl, hp⟩, α.hom.monotone hp⟩⟩)
        (Preord.ext fun p ↦ preordPullbackMk_snd _ _ _ _ _)
      let eIso : (Over.pullback f).obj Y ≅ X.A :=
        { hom := eHom
          inv := eInv
          hom_inv_id := Over.OverMorphism.ext (Preord.ext fun w ↦ preordPullback_ext
            (by
              change Limits.pullback.fst Y.hom f (eInvFun (toFun w)) =
                Limits.pullback.fst Y.hom f w
              dsimp only [eInvFun]
              rw [preordPullbackMk_fst]
              exact (Quotient.sound (hsim_eqv.symm (hsim_act _ _ _))).trans (Quotient.out_eq _))
            (by
              change Limits.pullback.snd Y.hom f (eInvFun (toFun w)) =
                Limits.pullback.snd Y.hom f w
              dsimp only [eInvFun]
              rw [preordPullbackMk_snd]
              exact hα_act _ _ _))
          inv_hom_id := Over.OverMorphism.ext (Preord.ext fun p ↦ by
            change toFun (eInvFun p) = p
            have hfst : Quotient.mk sSetoid p = Limits.pullback.fst Y.hom f (eInvFun p) :=
              (preordPullbackMk_fst Y.hom f (Quotient.mk sSetoid p) (α p) (hYp p)).symm
            have hfa : f (α p) = f (Limits.pullback.snd Y.hom f (eInvFun p)) := by
              dsimp only [eInvFun]; rw [preordPullbackMk_snd]
            rw [htoFun_eq (eInvFun p) p hfst hfa]
            exact (hact_congr rfl (preordPullbackMk_snd _ _ _ _ _) _ _).trans (hact_self p)) }
      refine ⟨Y, ⟨Monad.Algebra.isoMk eIso (Over.OverMorphism.ext (Preord.ext fun z ↦ ?_))⟩⟩
      let w := preordT_fst f ((K.obj Y).A) z
      let a₂ := preordT_snd f ((K.obj Y).A) z
      let p := Quotient.out (s := sSetoid) (preordK_fst f Y w)
      have hp_eq : Quotient.mk sSetoid p = preordK_fst f Y w := Quotient.out_eq _
      have hw_cond : f (α p) = f (preordK_snd f Y w) :=
        (hOut_hom _).trans (preordPullback_cond Y.hom f w)
      have hz_cond : f (preordK_snd f Y w) = f a₂ := preordT_cond f ((K.obj Y).A) z
      change X.a.left ((T.map eHom).left z) = toFun (((K.obj Y).a.left) z)
      have hL : toFun (((K.obj Y).a.left) z) = actVal p a₂ (hw_cond.trans hz_cond) := by
        have hfst : Quotient.mk sSetoid p = preordK_fst f Y (((K.obj Y).a.left) z) := by
          rw [preordK_a_fst f Y z]; exact hp_eq
        have hfa : f (α p) = f (preordK_snd f Y (((K.obj Y).a.left) z)) := by
          rw [preordK_a_snd f Y z]; exact hw_cond.trans hz_cond
        rw [htoFun_eq _ p hfst hfa]
        exact hact_congr rfl (preordK_a_snd f Y z) _ _
      have hR : X.a.left ((T.map eHom).left z) = actVal p a₂ (hw_cond.trans hz_cond) := by
        have hmap : (T.map eHom).left z =
            preordT_mk f X.A (actVal p (preordK_snd f Y w) hw_cond) a₂
              ((congrArg f (hα_act p _ hw_cond)).trans hz_cond) :=
          preordT_ext f X.A
            ((preordT_map_fst f eHom z).trans
              ((htoFun_eq w p hp_eq hw_cond).trans (preordT_mk_fst f X.A _ a₂ _).symm))
            ((preordT_map_snd f eHom z).trans (preordT_mk_snd f X.A _ a₂ _).symm)
        rw [hmap]
        exact hact_assoc p (preordK_snd f Y w) a₂ hw_cond hz_cond
      exact hR.trans hL.symm⟩
    exact ⟨inferInstance, inferInstance, hEss⟩

end PreordDescent

end Papers.arxiv_2407_08573
