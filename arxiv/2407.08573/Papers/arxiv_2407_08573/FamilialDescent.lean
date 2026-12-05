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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.CompleteLatticeIntervals
public import Papers.arxiv_2407_08573.Defs

import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Descent

/-!
# Familial Descent Morphisms

This module formalizes Section 2, Lemma 2.1 (`lem:fam.desc`) of *Effective descent morphisms of
ordered families* (`arXiv:2407.08573`) under standard Lean axioms, covering descent morphisms,
pullback-stable regular epimorphisms, and effective descent morphisms in `FormalCoproduct.{u} X`
($\mathsf{Fam}(X)$), together with the slice-coequalizer characterization of descent morphisms.

## Main declarations
- `Papers.arxiv_2407_08573.isDescent_iff_slice_coequalizer`
- `Papers.arxiv_2407_08573.isDescent_of_isStableRegularEpi`
- `Papers.arxiv_2407_08573.formalCoproduct_isDescent_iff`
- `Papers.arxiv_2407_08573.formalCoproduct_isStableRegularEpi_iff`
- `Papers.arxiv_2407_08573.formalCoproduct_isStableRegularEpi_iff_of_hasBinaryMeets`
- `Papers.arxiv_2407_08573.formalCoproduct_isDescent_iff_isStableRegularEpi`
- `Papers.arxiv_2407_08573.not_isDescent_pempty_to_zero_icc`
- `Papers.arxiv_2407_08573.formalCoproduct_isEffectiveDescent_iff`
- `Papers.arxiv_2407_08573.formalCoproduct_isEffectiveDescent_iff_isDescent`

## Source correspondence
Matches `main.tex` (`arXiv:2407.08573`):
- Section 2, Lemma 2.1 (`lem:fam.desc`, lines 427--489): parts (1), (2), and (3), together with
  the global-join and global-binary-meets refinements for pullback-stable regular epimorphisms.

## Formalization Notes
- **Section 2, Lemma 2.1(1) (`lem:fam.desc`)**: The printed join condition omits
  `Function.Surjective f.f`. On `X = Set.Icc (0 : ℝ) 1`, the empty family mapped to `(0)`
  satisfies the local join condition vacuously (`0` is the bottom element), yet is neither
  surjective nor a descent morphism (`not_isDescent_pempty_to_zero_icc`).
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits PaperLib.CategoryTheory

namespace Papers.arxiv_2407_08573

open scoped Papers.arxiv_2407_08573

attribute [local instance] IsCartesianClosedPreorder.hasBinaryMeets
attribute [local instance] IsLocallyCartesianClosed.iic_cartesianClosed
section GeneralSliceDescent

universe v u
variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- A morphism `p : E ⟶ B` in a category with pullbacks is a descent morphism if and only if
every counit component `(Over.mapPullbackAdj p).counit.app X₀` in `Over B` is a regular
epimorphism (equivalently, coequalizes every parallel pair it identifies in `Over B`). -/
theorem isDescent_iff_slice_coequalizer {E B : C} (p : E ⟶ B) :
    IsDescent p ↔
      ∀ (X₀ W : Over B) (e : (Over.map p).obj ((Over.pullback p).obj X₀) ⟶ W),
        (∀ (Z : Over B) (g₁ g₂ : Z ⟶ (Over.map p).obj ((Over.pullback p).obj X₀)),
          g₁ ≫ (Over.mapPullbackAdj p).counit.app X₀ =
            g₂ ≫ (Over.mapPullbackAdj p).counit.app X₀ →
          g₁ ≫ e = g₂ ≫ e) →
        ∃! u : X₀ ⟶ W, (Over.mapPullbackAdj p).counit.app X₀ ≫ u = e := by
  rw [isDescent_iff]
  constructor
  · rintro ⟨hFull, hFaith⟩ X₀ W e he
    have : (Monad.comparison (Over.mapPullbackAdj p)).Full := hFull
    have : (Monad.comparison (Over.mapPullbackAdj p)).Faithful := hFaith
    have : (Monad.comparison (Over.mapPullbackAdj p) ⋙
        (Over.mapPullbackAdj p).toMonad.forget).Faithful := inferInstance
    have hR_faith : (Over.pullback p).Faithful :=
      Functor.Faithful.of_iso (Monad.comparisonForget (Over.mapPullbackAdj p))
    let e_tilde : (Over.pullback p).obj X₀ ⟶ (Over.pullback p).obj W :=
      ((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W) e
    have he_eq : e = (Over.map p).map e_tilde ≫ (Over.mapPullbackAdj p).counit.app W := by
      have hsymm :=
        ((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W).symm_apply_apply e
      rw [Adjunction.homEquiv_counit] at hsymm
      exact hsymm.symm
    have hAlg : (Over.pullback p).map ((Over.map p).map e_tilde) ≫
        (Over.pullback p).map ((Over.mapPullbackAdj p).counit.app W) =
        (Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X₀) ≫ e_tilde := by
      apply ((Over.mapPullbackAdj p).homEquiv
        ((Over.pullback p).obj ((Over.map p).obj ((Over.pullback p).obj X₀))) W).symm.injective
      rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
        Functor.map_comp, assoc, assoc]
      let Y := (Over.map p).obj ((Over.pullback p).obj X₀)
      let g₁ : (Over.map p).obj
          ((Over.pullback p).obj ((Over.map p).obj ((Over.pullback p).obj X₀))) ⟶ Y :=
        (Over.mapPullbackAdj p).counit.app Y
      let g₂ : (Over.map p).obj
          ((Over.pullback p).obj ((Over.map p).obj ((Over.pullback p).obj X₀))) ⟶ Y :=
        (Over.map p).map ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X₀))
      have he₁₂ : g₁ ≫ e = g₂ ≫ e := he _ g₁ g₂
        ((Over.mapPullbackAdj p).counit.naturality ((Over.mapPullbackAdj p).counit.app X₀)).symm
      have hlhs : (Over.map p).map ((Over.pullback p).map ((Over.map p).map e_tilde)) ≫
          ((Over.map p).map ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app W)) ≫
            (Over.mapPullbackAdj p).counit.app W) = g₁ ≫ e := by
        have hcW := (Over.mapPullbackAdj p).counit.naturality ((Over.mapPullbackAdj p).counit.app W)
        have hce := (Over.mapPullbackAdj p).counit.naturality ((Over.map p).map e_tilde)
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hcW hce
        rw [hcW, ← assoc ((Over.map p).map _), hce, assoc, ← he_eq]
      have hrhs :
          (Over.map p).map ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X₀)) ≫
            ((Over.map p).map e_tilde ≫ (Over.mapPullbackAdj p).counit.app W) = g₂ ≫ e := by
        rw [← he_eq]
      exact hlhs.trans (he₁₂.trans hrhs.symm)
    let φ : (Monad.comparison (Over.mapPullbackAdj p)).obj X₀ ⟶
        (Monad.comparison (Over.mapPullbackAdj p)).obj W := ⟨e_tilde, hAlg⟩
    obtain ⟨u, hu⟩ := (Monad.comparison (Over.mapPullbackAdj p)).map_surjective φ
    have hu_f : (Over.pullback p).map u = e_tilde := congrArg Monad.Algebra.Hom.f hu
    have htri := (Over.mapPullbackAdj p).right_triangle_components X₀
    refine ⟨u, ?_, fun u' hu' ↦ hR_faith.map_injective ?_⟩
    · apply ((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W).injective
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← assoc]
      exact (congrArg (· ≫ (Over.pullback p).map u) htri).trans
        ((Category.id_comp _).trans hu_f)
    · have h1 := congrArg ((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W) hu'
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← assoc] at h1
      exact (Category.id_comp _).symm.trans
        (((congrArg (· ≫ (Over.pullback p).map u') htri.symm).trans h1).trans hu_f.symm)
  · intro hUniv
    refine ⟨⟨fun {X₀ W} φ ↦ ?_⟩, ⟨fun {X₀ W} u₁ u₂ hu ↦ ?_⟩⟩
    · let φf : (Over.pullback p).obj X₀ ⟶ (Over.pullback p).obj W := φ.f
      have hφh : (Over.pullback p).map ((Over.map p).map φf) ≫
          (Over.pullback p).map ((Over.mapPullbackAdj p).counit.app W) =
          (Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X₀) ≫ φf := φ.h
      let e : (Over.map p).obj ((Over.pullback p).obj X₀) ⟶ W :=
        ((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W).symm φf
      obtain ⟨u, hu, _⟩ := hUniv X₀ W e (fun Z g₁ g₂ hg ↦ by
        have hg_left : g₁.left ≫ pullback.fst X₀.hom p = g₂.left ≫ pullback.fst X₀.hom p := by
          simpa using congrArg Over.Hom.left hg
        have hg₁_cond : g₁.left ≫ (((Over.map p).obj ((Over.pullback p).obj X₀)).hom) =
            (g₂.left ≫ pullback.snd X₀.hom p) ≫ p := by
          calc g₁.left ≫ (pullback.snd X₀.hom p ≫ p)
              = g₁.left ≫ (pullback.fst X₀.hom p ≫ X₀.hom) := by
                rw [← pullback.condition (f := X₀.hom) (g := p)]
            _ = (g₂.left ≫ pullback.fst X₀.hom p) ≫ X₀.hom := by rw [← assoc, hg_left]
            _ = (g₂.left ≫ pullback.snd X₀.hom p) ≫ p := by
                rw [assoc, pullback.condition (f := X₀.hom) (g := p), ← assoc]
        let t_left : Z.left ⟶
            pullback ((Over.map p).obj ((Over.pullback p).obj X₀)).hom p :=
          pullback.lift g₁.left (g₂.left ≫ pullback.snd X₀.hom p) hg₁_cond
        let q : Over E := Over.mk (g₂.left ≫ pullback.snd X₀.hom p)
        let k : q ⟶ (Over.pullback p).obj ((Over.map p).obj ((Over.pullback p).obj X₀)) :=
          Over.homMk (U := q)
            (V := (Over.pullback p).obj ((Over.map p).obj ((Over.pullback p).obj X₀)))
            t_left (pullback.lift_snd g₁.left (g₂.left ≫ pullback.snd X₀.hom p) hg₁_cond)
        let qIsoZ_inv : Z ⟶ (Over.map p).obj q :=
          Over.homMk (𝟙 Z.left) (by
            change 𝟙 Z.left ≫ ((g₂.left ≫ pullback.snd X₀.hom p) ≫ p) = Z.hom
            rw [Category.id_comp, assoc]; exact Over.w g₂)
        have ht₁ : qIsoZ_inv ≫ (Over.map p).map
            (k ≫ (Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X₀)) = g₂ := by
          apply Over.OverMorphism.ext
          dsimp only [qIsoZ_inv, k, t_left, Functor.id_obj]
          simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Over.pullback_map_left,
            Over.mapPullbackAdj_counit_app, Category.id_comp]
          apply pullback.hom_ext
          · simp only [assoc, pullback.lift_fst]
            exact (pullback.lift_fst_assoc g₁.left (g₂.left ≫ pullback.snd X₀.hom p) hg₁_cond
              (pullback.fst X₀.hom p)).trans hg_left
          · simp only [assoc, pullback.lift_snd]
        have ht₂ : qIsoZ_inv ≫ (Over.map p).map k ≫
            (Over.mapPullbackAdj p).counit.app ((Over.map p).obj ((Over.pullback p).obj X₀)) =
              g₁ := by
          apply Over.OverMorphism.ext
          dsimp only [qIsoZ_inv, k, t_left]
          simp only [Over.comp_left, Over.homMk_left, Over.map_map_left,
            Over.mapPullbackAdj_counit_app, Category.id_comp, pullback.lift_fst]
        have he_def : e = (Over.map p).map φf ≫ (Over.mapPullbackAdj p).counit.app W := by
          dsimp only [e]; rw [Adjunction.homEquiv_counit]
        have mid : (Over.map p).map k ≫
            (Over.map p).map ((Over.pullback p).map ((Over.map p).map φf)) ≫
            (Over.map p).map ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app W)) ≫
            (Over.mapPullbackAdj p).counit.app W =
            ((Over.map p).map k ≫
              (Over.mapPullbackAdj p).counit.app ((Over.map p).obj ((Over.pullback p).obj X₀))) ≫
              (Over.map p).map φf ≫ (Over.mapPullbackAdj p).counit.app W := by
          have hcW :=
            (Over.mapPullbackAdj p).counit.naturality ((Over.mapPullbackAdj p).counit.app W)
          have hcφ := (Over.mapPullbackAdj p).counit.naturality ((Over.map p).map φf)
          dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj,
            Functor.id_map] at hcW hcφ
          rw [hcW, ← assoc ((Over.map p).map ((Over.pullback p).map ((Over.map p).map φf))), hcφ]
          simp only [assoc]
        calc g₁ ≫ e
            = qIsoZ_inv ≫ (((Over.map p).map k ≫
                (Over.mapPullbackAdj p).counit.app
                  ((Over.map p).obj ((Over.pullback p).obj X₀))) ≫
                (Over.map p).map φf ≫ (Over.mapPullbackAdj p).counit.app W) := by
                rw [← ht₂, he_def]; simp only [assoc]
          _ = qIsoZ_inv ≫ ((Over.map p).map
                (k ≫ ((Over.pullback p).map ((Over.map p).map φf) ≫
                  (Over.pullback p).map ((Over.mapPullbackAdj p).counit.app W))) ≫
                (Over.mapPullbackAdj p).counit.app W) := by
                rw [← mid]; simp only [Functor.map_comp, assoc]
          _ = qIsoZ_inv ≫ ((Over.map p).map
                (k ≫ ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app X₀) ≫ φf)) ≫
                (Over.mapPullbackAdj p).counit.app W) := by rw [hφh]
          _ = g₂ ≫ e := by rw [← ht₁, he_def]; simp only [Functor.map_comp, assoc])
      refine ⟨u, Monad.Algebra.Hom.ext ?_⟩
      change (Over.pullback p).map u = φf
      have htri := (Over.mapPullbackAdj p).right_triangle_components X₀
      have h1 := congrArg ((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W) hu
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← assoc] at h1
      exact (Category.id_comp _).symm.trans
        (((congrArg (· ≫ (Over.pullback p).map u) htri.symm).trans h1).trans
          (((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W).apply_symm_apply φf))
    · have hu_f : (Over.pullback p).map u₁ = (Over.pullback p).map u₂ :=
        congrArg Monad.Algebra.Hom.f hu
      obtain ⟨u, _, huniq⟩ := hUniv X₀ W ((Over.mapPullbackAdj p).counit.app X₀ ≫ u₁)
        (fun Z g₁ g₂ hg ↦ by rw [← assoc, hg, assoc])
      refine (huniq u₁ rfl).trans (huniq u₂ ?_).symm
      apply ((Over.mapPullbackAdj p).homEquiv ((Over.pullback p).obj X₀) W).injective
      have htri := (Over.mapPullbackAdj p).right_triangle_components X₀
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
        ← assoc, ← assoc]
      exact (congrArg (· ≫ (Over.pullback p).map u₂) htri).trans
        ((Category.id_comp _).trans (hu_f.symm.trans
          ((Category.id_comp _).symm.trans (congrArg (· ≫ (Over.pullback p).map u₁) htri.symm))))

/-- Every pullback-stable regular epimorphism in a category with pullbacks is a descent
morphism. -/
theorem isDescent_of_isStableRegularEpi {E B : C} {p : E ⟶ B} (hp : IsStableRegularEpi p) :
    IsDescent p := by
  have : UniversalEffectiveEpi p := by
    rw [universalEffectiveEpi_iff_forall_pullback_fst]
    intro Z g
    exact (isRegularEpi_iff_effectiveEpi (pullback.fst g p)).mp
      ((isStableRegularEpi_iff_forall_pullback_fst p).mp hp g)
  have : (DescentCategory.comparison p).Full := inferInstance
  have : (DescentCategory.comparison p).Faithful := inferInstance
  have hFF : (DescentCategory.comparison p ⋙ DescentCategory.toMonadAlgebra p).Full ∧
      (DescentCategory.comparison p ⋙ DescentCategory.toMonadAlgebra p).Faithful :=
    ⟨inferInstance, inferInstance⟩
  rw [DescentCategory.comparison_comp_toMonadAlgebra p] at hFF
  exact (isDescent_iff p).mpr hFF

private lemma isEffectiveDescent_of_isDescent_of_essSurj {E B : C} (p : E ⟶ B)
    (hDesc : IsDescent p)
    (hEss : ∀ D : DescentCategory p, (DescentCategory.comparison p).essImage D) :
    IsEffectiveDescent p := by
  have hFF : (DescentCategory.comparison p ⋙ DescentCategory.toMonadAlgebra p).Full ∧
      (DescentCategory.comparison p ⋙ DescentCategory.toMonadAlgebra p).Faithful := by
    rw [DescentCategory.comparison_comp_toMonadAlgebra p]
    exact (isDescent_iff p).mp hDesc
  have : (DescentCategory.comparison p ⋙ DescentCategory.toMonadAlgebra p).Full := hFF.1
  have : (DescentCategory.comparison p ⋙ DescentCategory.toMonadAlgebra p).Faithful := hFF.2
  have : (DescentCategory.comparison p).Full :=
    Functor.Full.of_comp_faithful (DescentCategory.comparison p) (DescentCategory.toMonadAlgebra p)
  have : (DescentCategory.comparison p).Faithful :=
    Functor.Faithful.of_comp (DescentCategory.comparison p) (DescentCategory.toMonadAlgebra p)
  have : (DescentCategory.comparison p).EssSurj := ⟨hEss⟩
  exact (DescentCategory.hasEffectiveDescent_iff_isEffectiveDescent p).mp
    ((DescentCategory.hasEffectiveDescent_iff p).mpr (Functor.IsEquivalence.mk))

end GeneralSliceDescent

section FamilialDescent

universe u
variable {X : Type u} [Preorder X]

private lemma fam_hom_ext {α β : FormalCoproduct.{u} X} {f g : α ⟶ β} (h : ∀ i, f.f i = g.f i) :
    f = g :=
  FormalCoproduct.hom_ext (funext h) fun _ ↦ Subsingleton.elim _ _

private noncomputable def thinPullbackCone [HasLocalBinaryMeets X] {y z x : X}
    (hy : y ⟶ x) (hz : z ⟶ x) : PullbackCone hy hz :=
  PullbackCone.mk
    (W := localMeet (leOfHom hy) (leOfHom hz))
    (homOfLE (localMeet_le_left (leOfHom hy) (leOfHom hz)))
    (homOfLE (localMeet_le_right (leOfHom hy) (leOfHom hz)))
    (Subsingleton.elim _ _)

private noncomputable def thinIsLimitPullbackCone [HasLocalBinaryMeets X] {y z x : X}
    (hy : y ⟶ x) (hz : z ⟶ x) : IsLimit (thinPullbackCone hy hz) :=
  PullbackCone.IsLimit.mk (thinPullbackCone hy hz).condition
    (fun s ↦ homOfLE (le_localMeet (leOfHom hy) (leOfHom hz) (leOfHom s.fst) (leOfHom s.snd)))
    (fun _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)

private noncomputable def famPullbackCone [HasLocalBinaryMeets X]
    {α β γ : FormalCoproduct.{u} X} (f : α ⟶ β) (g : γ ⟶ β) : PullbackCone f g :=
  FormalCoproduct.pullbackCone f g
    (fun p ↦ thinPullbackCone (f.φ p.1.1 ≫ eqToHom (congrArg β.obj p.2)) (g.φ p.1.2))

private noncomputable def famIsLimitPullbackCone [HasLocalBinaryMeets X]
    {α β γ : FormalCoproduct.{u} X} (f : α ⟶ β) (g : γ ⟶ β) :
    IsLimit (famPullbackCone f g) :=
  FormalCoproduct.isLimitPullbackCone f g
    (fun p ↦ thinPullbackCone (f.φ p.1.1 ≫ eqToHom (congrArg β.obj p.2)) (g.φ p.1.2))
    (fun _ ↦ thinIsLimitPullbackCone _ _)

private noncomputable def famPullbackIso [HasLocalBinaryMeets X]
    {α β γ : FormalCoproduct.{u} X} (f : α ⟶ β) (g : γ ⟶ β) :
    pullback f g ≅ (famPullbackCone f g).pt :=
  IsLimit.conePointUniqueUpToIso (pullback.isLimit f g) (famIsLimitPullbackCone f g)

private lemma famPullbackIso_hom_fst [HasLocalBinaryMeets X]
    {α β γ : FormalCoproduct.{u} X} (f : α ⟶ β) (g : γ ⟶ β) :
    (famPullbackIso f g).hom ≫ (famPullbackCone f g).fst = pullback.fst f g :=
  IsLimit.conePointUniqueUpToIso_hom_comp (pullback.isLimit f g) (famIsLimitPullbackCone f g)
    WalkingCospan.left

private lemma famPullbackIso_hom_snd [HasLocalBinaryMeets X]
    {α β γ : FormalCoproduct.{u} X} (f : α ⟶ β) (g : γ ⟶ β) :
    (famPullbackIso f g).hom ≫ (famPullbackCone f g).snd = pullback.snd f g :=
  IsLimit.conePointUniqueUpToIso_hom_comp (pullback.isLimit f g) (famIsLimitPullbackCone f g)
    WalkingCospan.right

private lemma famPullbackIso_inv_fst [HasLocalBinaryMeets X]
    {α β γ : FormalCoproduct.{u} X} (f : α ⟶ β) (g : γ ⟶ β) :
    (famPullbackIso f g).inv ≫ pullback.fst f g = (famPullbackCone f g).fst := by
  rw [← famPullbackIso_hom_fst, Iso.inv_hom_id_assoc]

private lemma famPullbackIso_inv_snd [HasLocalBinaryMeets X]
    {α β γ : FormalCoproduct.{u} X} (f : α ⟶ β) (g : γ ⟶ β) :
    (famPullbackIso f g).inv ≫ pullback.snd f g = (famPullbackCone f g).snd := by
  rw [← famPullbackIso_hom_snd, Iso.inv_hom_id_assoc]

/-- **Section 2, Lemma 2.1(1) (descent characterization, repaired with surjectivity)**: in
`FormalCoproduct.{u} X` for a preorder `X` with local binary meets, `f : α ⟶ β` is a descent
morphism if and only if `f.f` is surjective and for every `k : β.I` and `w ≤ β.obj k`, `w` is a
local least upper bound in `↓ β.obj k` of `{ localMeet w (α.obj j) | f.f j = k }`. -/
theorem formalCoproduct_isDescent_iff [HasLocalBinaryMeets X]
    {α β : FormalCoproduct.{u} X} (f : α ⟶ β) :
    IsDescent f ↔
      Function.Surjective f.f ∧
        ∀ (k : β.I) (w : X) (hw : w ≤ β.obj k),
          IsLocalLUB (β.obj k)
            { z : X | ∃ (j : α.I) (hj : f.f j = k),
              z = localMeet hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) } w := by
  rw [isDescent_iff_slice_coequalizer f]
  constructor
  · intro hSlice
    refine ⟨fun k ↦ ?_, fun k w hw ↦ ⟨hw, ?_, fun u huk hu ↦ ?_⟩⟩
    · by_contra hk
      let γ : FormalCoproduct.{u} X := ⟨PUnit.{u + 1}, fun _ ↦ β.obj k⟩
      let g : γ ⟶ β := ⟨fun _ ↦ k, fun _ ↦ 𝟙 (β.obj k)⟩
      let X₀ : Over β := Over.mk g
      let Wobj : FormalCoproduct.{u} X := ⟨ULift.{u} Bool, fun _ ↦ β.obj k⟩
      let W : Over β := Over.mk (⟨fun _ ↦ k, fun _ ↦ 𝟙 (β.obj k)⟩ : Wobj ⟶ β)
      let u₁ : X₀ ⟶ W := Over.homMk ⟨fun _ ↦ ⟨false⟩, fun _ ↦ 𝟙 _⟩ (fam_hom_ext fun _ ↦ rfl)
      let u₂ : X₀ ⟶ W := Over.homMk ⟨fun _ ↦ ⟨true⟩, fun _ ↦ 𝟙 _⟩ (fam_hom_ext fun _ ↦ rfl)
      obtain ⟨_, _, huniq⟩ := hSlice X₀ W ((Over.mapPullbackAdj f).counit.app X₀ ≫ u₁)
        (fun _ g₁ g₂ hg ↦ by rw [← assoc, hg, assoc])
      have h12 : u₁ = u₂ := (huniq u₁ rfl).trans (huniq u₂ (by
        apply Over.OverMorphism.ext
        exact fam_hom_ext fun q ↦
          False.elim (hk ⟨((famPullbackIso g f).hom.f q).1.2,
            ((famPullbackIso g f).hom.f q).2.symm⟩))).symm
      exact Bool.noConfusion (congrArg ULift.down
        (congrFun (congrArg FormalCoproduct.Hom.f (congrArg Over.Hom.left h12)) PUnit.unit))
    · rintro _ ⟨j, hj, rfl⟩
      exact localMeet_le_left hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))
    · let γ : FormalCoproduct.{u} X := ⟨PUnit.{u + 1}, fun _ ↦ w⟩
      let g : γ ⟶ β := ⟨fun _ ↦ k, fun _ ↦ homOfLE hw⟩
      let X₀ : Over β := Over.mk g
      let Wobj : FormalCoproduct.{u} X := ⟨PUnit.{u + 1}, fun _ ↦ u⟩
      let W : Over β := Over.mk (⟨fun _ ↦ k, fun _ ↦ homOfLE huk⟩ : Wobj ⟶ β)
      let c := famPullbackCone g f
      let e_c : c.pt ⟶ Wobj :=
        ⟨fun _ ↦ PUnit.unit,
         fun p ↦ homOfLE <| by
           have hle : c.pt.obj p ≤
               localMeet hw ((leOfHom (f.φ p.1.2)).trans_eq (congrArg β.obj p.2.symm)) :=
             localMeet_mono
               (leOfHom (g.φ p.1.1 ≫ eqToHom (congrArg β.obj p.2))) (leOfHom (f.φ p.1.2))
               hw ((leOfHom (f.φ p.1.2)).trans_eq (congrArg β.obj p.2.symm)) le_rfl le_rfl
           exact hle.trans (hu _ ⟨p.1.2, p.2.symm, rfl⟩)⟩
      let e : (Over.map f).obj ((Over.pullback f).obj X₀) ⟶ W :=
        Over.homMk ((famPullbackIso g f).hom ≫ e_c) (fam_hom_ext fun q ↦ by
          change k = f.f ((pullback.snd g f).f q)
          exact congrFun (congrArg FormalCoproduct.Hom.f
            (pullback.condition (f := g) (g := f))) q)
      obtain ⟨m, _, _⟩ := hSlice X₀ W e (fun _ _ _ _ ↦
        Over.OverMorphism.ext (fam_hom_ext fun _ ↦ rfl))
      exact leOfHom (m.left.φ PUnit.unit)
  · rintro ⟨hSurj, hJoin⟩ X₀ W e he
    let c := famPullbackCone X₀.hom f
    let eIso := famPullbackIso X₀.hom f
    let e_c : c.pt ⟶ W.left := eIso.inv ≫ e.left
    have he_c_w : e_c ≫ W.hom = c.fst ≫ X₀.hom := by
      dsimp only [e_c]
      rw [assoc, Over.w e]
      change eIso.inv ≫ pullback.snd X₀.hom f ≫ f = c.fst ≫ X₀.hom
      rw [← pullback.condition, ← assoc, famPullbackIso_inv_fst]
    let idx (z : X₀.left.I) : W.left.I :=
      e_c.f ⟨(z, (hSurj (X₀.hom.f z)).choose), (hSurj (X₀.hom.f z)).choose_spec.symm⟩
    have hidx (z : X₀.left.I) (j : α.I) (hj : f.f j = X₀.hom.f z) :
        e_c.f ⟨(z, j), hj.symm⟩ = idx z := by
      let p₀ : c.pt.I := ⟨(z, (hSurj (X₀.hom.f z)).choose), (hSurj (X₀.hom.f z)).choose_spec.symm⟩
      let p₁ : c.pt.I := ⟨(z, j), hj.symm⟩
      let Qobj : FormalCoproduct.{u} X :=
        ⟨PUnit.{u + 1}, fun _ ↦ localMeet (leOfHom (c.fst.φ p₁)) (leOfHom (c.fst.φ p₀))⟩
      let v₁ : Qobj ⟶ c.pt :=
        ⟨fun _ ↦ p₁, fun _ ↦ homOfLE
          (localMeet_le_left (leOfHom (c.fst.φ p₁)) (leOfHom (c.fst.φ p₀)))⟩
      let v₂ : Qobj ⟶ c.pt :=
        ⟨fun _ ↦ p₀, fun _ ↦ homOfLE
          (localMeet_le_right (leOfHom (c.fst.φ p₁)) (leOfHom (c.fst.φ p₀)))⟩
      let Q : Over β := Over.mk (v₁ ≫ c.fst ≫ X₀.hom)
      let g₁ : Q ⟶ (Over.map f).obj ((Over.pullback f).obj X₀) :=
        Over.homMk (v₁ ≫ eIso.inv) (by
          change (v₁ ≫ eIso.inv) ≫ pullback.snd X₀.hom f ≫ f = v₁ ≫ c.fst ≫ X₀.hom
          rw [assoc, ← pullback.condition, ← assoc eIso.inv, famPullbackIso_inv_fst])
      let g₂ : Q ⟶ (Over.map f).obj ((Over.pullback f).obj X₀) :=
        Over.homMk (v₂ ≫ eIso.inv) (by
          change (v₂ ≫ eIso.inv) ≫ pullback.snd X₀.hom f ≫ f = v₁ ≫ c.fst ≫ X₀.hom
          rw [assoc, ← pullback.condition, ← assoc eIso.inv, famPullbackIso_inv_fst]
          exact fam_hom_ext fun _ ↦ rfl)
      have hg : g₁ ≫ (Over.mapPullbackAdj f).counit.app X₀ =
          g₂ ≫ (Over.mapPullbackAdj f).counit.app X₀ :=
        Over.OverMorphism.ext (by
          change (v₁ ≫ eIso.inv) ≫ pullback.fst X₀.hom f = (v₂ ≫ eIso.inv) ≫ pullback.fst X₀.hom f
          rw [assoc, assoc, famPullbackIso_inv_fst]
          exact fam_hom_ext fun _ ↦ rfl)
      have hge := congrFun (congrArg FormalCoproduct.Hom.f
        (congrArg Over.Hom.left (he Q g₁ g₂ hg))) PUnit.unit
      exact hge
    have hidx_w (z : X₀.left.I) : W.hom.f (idx z) = X₀.hom.f z :=
      congrFun (congrArg FormalCoproduct.Hom.f he_c_w)
        ⟨(z, (hSurj (X₀.hom.f z)).choose), (hSurj (X₀.hom.f z)).choose_spec.symm⟩
    let u_left : X₀.left ⟶ W.left :=
      ⟨idx, fun z ↦ homOfLE <| by
        have hw : X₀.left.obj z ≤ β.obj (X₀.hom.f z) := leOfHom (X₀.hom.φ z)
        have huk : W.left.obj (idx z) ≤ β.obj (X₀.hom.f z) :=
          (leOfHom (W.hom.φ (idx z))).trans_eq (congrArg β.obj (hidx_w z))
        refine (hJoin (X₀.hom.f z) (X₀.left.obj z) hw).2.2 (W.left.obj (idx z)) huk ?_
        rintro _ ⟨j, hj, rfl⟩
        let p₁ : c.pt.I := ⟨(z, j), hj.symm⟩
        have hle₁ : localMeet hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) ≤ c.pt.obj p₁ :=
          localMeet_mono hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))
            (leOfHom (X₀.hom.φ z ≫ eqToHom (congrArg β.obj hj.symm))) (leOfHom (f.φ j))
            le_rfl le_rfl
        have hle₂ : c.pt.obj p₁ ≤ W.left.obj (idx z) :=
          (leOfHom (e_c.φ p₁)).trans_eq (congrArg W.left.obj (hidx z j hj))
        exact hle₁.trans hle₂⟩
    let u : X₀ ⟶ W := Over.homMk u_left (fam_hom_ext hidx_w)
    refine ⟨u, Over.OverMorphism.ext ?_,
      fun u' hu' ↦ Over.OverMorphism.ext (fam_hom_ext fun z ↦ ?_)⟩
    · refine (cancel_epi eIso.inv).mp ?_
      change eIso.inv ≫ pullback.fst X₀.hom f ≫ u_left = e_c
      rw [← assoc, famPullbackIso_inv_fst]
      exact fam_hom_ext fun p ↦ (hidx p.1.1 p.1.2 p.2.symm).symm
    · have h1 : c.fst ≫ u'.left = e_c := by
        rw [← famPullbackIso_inv_fst, assoc]
        exact eIso.inv ≫= congrArg Over.Hom.left hu'
      exact congrFun (congrArg FormalCoproduct.Hom.f h1)
        ⟨(z, (hSurj (X₀.hom.f z)).choose), (hSurj (X₀.hom.f z)).choose_spec.symm⟩

/-- **Pullback-stable regular epimorphisms in `FormalCoproduct.{u} X`**: for a preorder `X` with
local binary meets, `f : α ⟶ β` is a pullback-stable regular epimorphism if and only if `f.f` is
surjective and every `w ≤ β.obj k` is a *global* least upper bound in `X` of
`{ localMeet w (α.obj j) | f.f j = k }`. -/
theorem formalCoproduct_isStableRegularEpi_iff [HasLocalBinaryMeets X]
    {α β : FormalCoproduct.{u} X} (f : α ⟶ β) :
    IsStableRegularEpi f ↔
      Function.Surjective f.f ∧
        ∀ (k : β.I) (w : X) (hw : w ≤ β.obj k),
          IsLUB
            { z : X | ∃ (j : α.I) (hj : f.f j = k),
              z = localMeet hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) } w := by
  constructor
  · intro hf
    have hDesc := (formalCoproduct_isDescent_iff f).mp (isDescent_of_isStableRegularEpi hf)
    refine ⟨hDesc.1, fun k w hw ↦ ⟨(hDesc.2 k w hw).2.1, fun u hu ↦ ?_⟩⟩
    let γ : FormalCoproduct.{u} X := ⟨PUnit.{u + 1}, fun _ ↦ w⟩
    let g : γ ⟶ β := ⟨fun _ ↦ k, fun _ ↦ homOfLE hw⟩
    let c := famPullbackCone g f
    have hReg : IsRegularEpi c.fst :=
      (isStableRegularEpi_iff f).mp hf ⟨⟨c.condition⟩, ⟨famIsLimitPullbackCone g f⟩⟩
    have : EffectiveEpi c.fst := inferInstance
    let W : FormalCoproduct.{u} X := ⟨PUnit.{u + 1}, fun _ ↦ u⟩
    let e : c.pt ⟶ W :=
      ⟨fun _ ↦ PUnit.unit,
       fun p ↦ homOfLE <| (localMeet_mono
         (leOfHom (g.φ p.1.1 ≫ eqToHom (congrArg β.obj p.2))) (leOfHom (f.φ p.1.2))
         hw ((leOfHom (f.φ p.1.2)).trans_eq (congrArg β.obj p.2.symm)) le_rfl le_rfl).trans
         (hu ⟨p.1.2, p.2.symm, rfl⟩)⟩
    let m : γ ⟶ W := EffectiveEpi.desc c.fst e fun _ _ _ ↦ fam_hom_ext fun _ ↦ rfl
    exact leOfHom (m.φ PUnit.unit)
  · rintro ⟨hSurj, hLUB⟩
    rw [isStableRegularEpi_iff_forall_pullback_fst]
    intro Z g
    rw [isRegularEpi_iff_effectiveEpi]
    let c := famPullbackCone g f
    let eIso := famPullbackIso g f
    have hcEff : EffectiveEpi c.fst := ⟨⟨{
      desc := fun {W} e he ↦
        let idx (z : Z.I) : W.I :=
          e.f ⟨(z, (hSurj (g.f z)).choose), (hSurj (g.f z)).choose_spec.symm⟩
        have hidx (z : Z.I) (j : α.I) (hj : f.f j = g.f z) : e.f ⟨(z, j), hj.symm⟩ = idx z := by
          let p₀ : c.pt.I := ⟨(z, (hSurj (g.f z)).choose), (hSurj (g.f z)).choose_spec.symm⟩
          let p₁ : c.pt.I := ⟨(z, j), hj.symm⟩
          let Q : FormalCoproduct.{u} X :=
            ⟨PUnit.{u + 1}, fun _ ↦ localMeet (leOfHom (c.fst.φ p₁)) (leOfHom (c.fst.φ p₀))⟩
          let v₁ : Q ⟶ c.pt :=
            ⟨fun _ ↦ p₁, fun _ ↦ homOfLE (localMeet_le_left (leOfHom (c.fst.φ p₁))
              (leOfHom (c.fst.φ p₀)))⟩
          let v₂ : Q ⟶ c.pt :=
            ⟨fun _ ↦ p₀, fun _ ↦ homOfLE (localMeet_le_right (leOfHom (c.fst.φ p₁))
              (leOfHom (c.fst.φ p₀)))⟩
          exact congrFun (congrArg FormalCoproduct.Hom.f
            (he v₁ v₂ (fam_hom_ext fun _ ↦ rfl))) PUnit.unit
        ⟨idx, fun z ↦ homOfLE <| by
          have hw : Z.obj z ≤ β.obj (g.f z) := leOfHom (g.φ z)
          refine (hLUB (g.f z) (Z.obj z) hw).2 ?_
          rintro _ ⟨j, hj, rfl⟩
          let p₁ : c.pt.I := ⟨(z, j), hj.symm⟩
          have hle₁ : localMeet hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) ≤ c.pt.obj p₁ :=
            localMeet_mono hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))
              (leOfHom (g.φ z ≫ eqToHom (congrArg β.obj hj.symm))) (leOfHom (f.φ j)) le_rfl le_rfl
          exact hle₁.trans ((leOfHom (e.φ p₁)).trans_eq (congrArg W.obj (hidx z j hj)))⟩
      fac := fun {W} e he ↦ fam_hom_ext fun p ↦ by
        let p₀ : c.pt.I :=
          ⟨(p.1.1, (hSurj (g.f p.1.1)).choose), (hSurj (g.f p.1.1)).choose_spec.symm⟩
        let Q : FormalCoproduct.{u} X :=
          ⟨PUnit.{u + 1}, fun _ ↦ localMeet (leOfHom (c.fst.φ p₀)) (leOfHom (c.fst.φ p))⟩
        let v₁ : Q ⟶ c.pt :=
          ⟨fun _ ↦ p₀, fun _ ↦ homOfLE (localMeet_le_left (leOfHom (c.fst.φ p₀))
            (leOfHom (c.fst.φ p)))⟩
        let v₂ : Q ⟶ c.pt :=
          ⟨fun _ ↦ p, fun _ ↦ homOfLE (localMeet_le_right (leOfHom (c.fst.φ p₀))
            (leOfHom (c.fst.φ p)))⟩
        exact congrFun (congrArg FormalCoproduct.Hom.f
          (he v₁ v₂ (fam_hom_ext fun _ ↦ rfl))) PUnit.unit
      uniq := fun {W} _ _ m hm ↦ fam_hom_ext fun z ↦
        congrFun (congrArg FormalCoproduct.Hom.f hm)
          ⟨(z, (hSurj (g.f z)).choose), (hSurj (g.f z)).choose_spec.symm⟩ }⟩⟩
    exact EffectiveEpi.of_arrowIso
      (Arrow.isoMk (f := Arrow.mk c.fst) (g := Arrow.mk (pullback.fst g f)) eIso.symm (Iso.refl Z)
        (by change eIso.inv ≫ pullback.fst g f = c.fst ≫ 𝟙 Z
            rw [comp_id, famPullbackIso_inv_fst]))

/-- When `X` admits global binary meets, pullback-stable regular epimorphisms in
`FormalCoproduct.{u} X` are characterized by surjectivity plus the local join condition. -/
theorem formalCoproduct_isStableRegularEpi_iff_of_hasBinaryMeets [HasBinaryMeets X]
    {α β : FormalCoproduct.{u} X} (f : α ⟶ β) :
    IsStableRegularEpi f ↔
      Function.Surjective f.f ∧
        ∀ (k : β.I) (w : X) (hw : w ≤ β.obj k),
          IsLocalLUB (β.obj k)
            { z : X | ∃ (j : α.I) (hj : f.f j = k),
              z = localMeet hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) } w := by
  rw [formalCoproduct_isStableRegularEpi_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ forall_congr' fun w ↦
    forall_congr' fun hw ↦ ?_
  refine ⟨fun h ↦ IsLUB.isLocalLUB h hw, fun h ↦ h.isLUB_of_hasBinaryMeets ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact localMeet_le_bound hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))

/-- When `X` admits global binary meets, descent morphisms and pullback-stable regular
epimorphisms coincide in `FormalCoproduct.{u} X`. -/
theorem formalCoproduct_isDescent_iff_isStableRegularEpi [HasBinaryMeets X]
    {α β : FormalCoproduct.{u} X} (f : α ⟶ β) :
    IsDescent f ↔ IsStableRegularEpi f :=
  (formalCoproduct_isDescent_iff f).trans
    (formalCoproduct_isStableRegularEpi_iff_of_hasBinaryMeets f).symm

/-- **Erratum 1 counterexample (`lem:fam.desc` (1))**: on `X = Set.Icc (0 : ℝ) 1`, the empty family
mapped to the singleton family `(0)` satisfies the unguarded local join condition vacuously, yet
is not surjective, not a descent morphism, and not a pullback-stable regular epimorphism. -/
theorem not_isDescent_pempty_to_zero_icc :
    let X := Set.Icc (0 : ℝ) 1
    let α : FormalCoproduct.{0} X := ⟨PEmpty, PEmpty.elim⟩
    let β : FormalCoproduct.{0} X := ⟨PUnit, fun _ ↦ ⟨0, le_rfl, zero_le_one⟩⟩
    let f : α ⟶ β := ⟨PEmpty.elim, fun i ↦ PEmpty.elim i⟩
    have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    (∀ (k : β.I) (w : X) (hw : w ≤ β.obj k),
      IsLocalLUB (β.obj k)
        { z : X | ∃ (j : α.I) (hj : f.f j = k),
          z = localMeet hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) } w) ∧
      ¬ Function.Surjective f.f ∧ ¬ IsDescent f ∧ ¬ IsStableRegularEpi f := by
  intro X α β f
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  have hJoin : ∀ (k : β.I) (w : X) (hw : w ≤ β.obj k),
      IsLocalLUB (β.obj k)
        { z : X | ∃ (j : α.I) (hj : f.f j = k),
          z = localMeet hw ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) } w := by
    intro k w hw
    refine ⟨hw, ?_, fun u _ _ ↦ ?_⟩
    · rintro _ ⟨j, _, _⟩; exact PEmpty.elim j
    · exact hw.trans u.2.1
  have hNotSurj : ¬ Function.Surjective f.f := fun h ↦
    let ⟨j, _⟩ := h PUnit.unit; PEmpty.elim j
  refine ⟨hJoin, hNotSurj, ?_, ?_⟩
  · intro hDesc
    exact hNotSurj ((formalCoproduct_isDescent_iff f).mp hDesc).1
  · intro hStab
    exact hNotSurj ((formalCoproduct_isStableRegularEpi_iff f).mp hStab).1

/-- **Section 2, Lemma 2.1(2) (`lem:fam.desc`)**: when `X` is locally complete, a morphism
`f : α ⟶ β` in `FormalCoproduct.{u} X` is an effective descent morphism if and only if `f` is a
descent morphism and every family `σ ≤ α` satisfying the descent cocycle condition is recovered by
local joins on fibers. -/
theorem formalCoproduct_isEffectiveDescent_iff [IsLocallyComplete X]
    {α β : FormalCoproduct.{u} X} (f : α ⟶ β) :
    IsEffectiveDescent f ↔
      IsDescent f ∧
        ∀ (σ : α.I → X) (hσ : ∀ j, σ j ≤ α.obj j),
          (∀ (k : β.I) (i j : α.I) (hi : f.f i = k) (hj : f.f j = k),
            AntisymmRel (· ≤ ·)
              (localMeet ((hσ j).trans ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)))
                ((leOfHom (f.φ i)).trans_eq (congrArg β.obj hi)))
              (localMeet ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))
                ((hσ i).trans ((leOfHom (f.φ i)).trans_eq (congrArg β.obj hi))))) →
          ∀ (k : β.I) (j : α.I) (hj : f.f j = k),
            AntisymmRel (· ≤ ·)
              (localMeet ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))
                (localSup_le_bound (β.obj k) { x : X | ∃ i : α.I, f.f i = k ∧ x = σ i }))
              (σ j) := by
  constructor
  · intro hf
    have hDesc : IsDescent f := hf.isDescent
    have hJoin := ((formalCoproduct_isDescent_iff f).mp hDesc).2
    refine ⟨hDesc, fun σ hσ hCompat k j hj ↦ ?_⟩
    let E_left : FormalCoproduct.{u} X := ⟨α.I, σ⟩
    let E : Over α := Over.mk (⟨id, fun i ↦ homOfLE (hσ i)⟩ : E_left ⟶ α)
    let c := famPullbackCone f (E.hom ≫ f)
    let eIso := famPullbackIso f (E.hom ≫ f)
    let act_c : c.pt ⟶ E_left :=
      ⟨fun p ↦ p.1.1, fun p ↦ homOfLE <| by
        have hp_eq : f.f p.1.1 = f.f p.1.2 := p.2
        have hle₁ : c.pt.obj p ≤
            localMeet ((hσ p.1.2).trans (leOfHom (f.φ p.1.2)))
              ((leOfHom (f.φ p.1.1)).trans_eq (congrArg β.obj hp_eq)) :=
          le_localMeet _ _ (leOfHom (c.snd.φ p)) (leOfHom (c.fst.φ p))
        have hle₂ := (hCompat (f.f p.1.2) p.1.1 p.1.2 hp_eq rfl).1
        exact hle₁.trans (hle₂.trans (localMeet_le_right _ _))⟩
    let datum : TauCeti.DescentDatum f E :=
      { act := eIso.hom ≫ act_c
        act_hom := fam_hom_ext fun q ↦ by
          change (eIso.hom.f q).1.1 = (pullback.fst f (E.hom ≫ f)).f q
          exact congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_hom_fst f (E.hom ≫ f))) q
        lift_act := fam_hom_ext fun i ↦ by
          have hlift : E.hom ≫ f = 𝟙 E.left ≫ (E.hom ≫ f) := (id_comp _).symm
          change (eIso.hom.f ((pullback.lift E.hom (𝟙 E.left) hlift).f i)).1.1 = i
          have h1 := congrFun (congrArg FormalCoproduct.Hom.f
            (famPullbackIso_hom_fst f (E.hom ≫ f))) ((pullback.lift E.hom (𝟙 E.left) hlift).f i)
          have h2 := congrFun (congrArg FormalCoproduct.Hom.f
            (pullback.lift_fst E.hom (𝟙 E.left) hlift)) i
          exact h1.trans h2
        act_assoc := fam_hom_ext fun q ↦ by
          have hfst (u : pullback f (pullback.fst f (E.hom ≫ f) ≫ f) ⟶ pullback f (E.hom ≫ f)) :
              (u ≫ eIso.hom ≫ act_c).f q = (u ≫ pullback.fst f (E.hom ≫ f)).f q := by
            rw [← assoc]
            exact congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_hom_fst f (E.hom ≫ f)))
              (u.f q)
          rw [hfst, hfst, pullback.lift_fst, pullback.lift_fst] }
    have : (DescentCategory.comparison f).IsEquivalence :=
      (DescentCategory.hasEffectiveDescent_iff f).mp
        ((DescentCategory.hasEffectiveDescent_iff_isEffectiveDescent f).mpr hf)
    let Q := (DescentCategory.comparison f).objPreimage (⟨E, datum⟩ : DescentCategory f)
    let eQ : (DescentCategory.comparison f).obj Q ≅ ⟨E, datum⟩ :=
      (DescentCategory.comparison f).objObjPreimageIso (⟨E, datum⟩ : DescentCategory f)
    let cQ := famPullbackCone Q.hom f
    let eQ_over : (Over.pullback f).obj Q ≅ E :=
      (DescentCategory.forget f).mapIso eQ
    let φ_left : pullback Q.hom f ≅ E.left :=
      { hom := eQ_over.hom.left
        inv := eQ_over.inv.left
        hom_inv_id := congrArg Over.Hom.left eQ_over.hom_inv_id
        inv_hom_id := congrArg Over.Hom.left eQ_over.inv_hom_id }
    let φ : cQ.pt ≅ E.left := (famPullbackIso Q.hom f).symm ≪≫ φ_left
    have hφ_over : φ.hom ≫ E.hom = cQ.snd := by
      change ((famPullbackIso Q.hom f).inv ≫ eQ_over.hom.left) ≫ E.hom = cQ.snd
      rw [assoc, Over.w eQ_over.hom]
      exact famPullbackIso_inv_snd Q.hom f
    have hφ_hom_f (p : cQ.pt.I) : φ.hom.f p = p.1.2 :=
      congrFun (congrArg FormalCoproduct.Hom.f hφ_over) p
    let q₀ : Q.left.I := (φ.inv.f j).1.1
    have hp_snd : (φ.inv.f j).1.2 = j :=
      (hφ_hom_f (φ.inv.f j)).symm.trans (congrFun (congrArg FormalCoproduct.Hom.f φ.inv_hom_id) j)
    have hq₀_eq : Q.hom.f q₀ = k := ((φ.inv.f j).2.trans (congrArg f.f hp_snd)).trans hj
    have hval_rel (i : α.I) (hi : f.f i = k) :
        AntisymmRel (· ≤ ·)
          (localMeet ((leOfHom (Q.hom.φ q₀)).trans_eq (congrArg β.obj hq₀_eq))
            ((leOfHom (f.φ i)).trans_eq (congrArg β.obj hi)))
          (σ i) := by
      let p_i : cQ.pt.I := ⟨(q₀, i), hq₀_eq.trans hi.symm⟩
      have hp_hom : φ.hom.f p_i = i := hφ_hom_f p_i
      have hp_inv : φ.inv.f i = p_i := by
        rw [← hp_hom]
        exact congrFun (congrArg FormalCoproduct.Hom.f φ.hom_inv_id) p_i
      have hle₁ : localMeet ((leOfHom (Q.hom.φ q₀)).trans_eq (congrArg β.obj hq₀_eq))
          ((leOfHom (f.φ i)).trans_eq (congrArg β.obj hi)) ≤ cQ.pt.obj p_i :=
        localMeet_mono _ _ (leOfHom (Q.hom.φ q₀ ≫ eqToHom (congrArg β.obj (hq₀_eq.trans hi.symm))))
          (leOfHom (f.φ i)) le_rfl le_rfl
      have hle₂ : cQ.pt.obj p_i ≤ σ i :=
        (leOfHom (φ.hom.φ p_i)).trans_eq (congrArg σ hp_hom)
      have hle₃ : σ i ≤ cQ.pt.obj p_i :=
        (leOfHom (φ.inv.φ i)).trans_eq (congrArg cQ.pt.obj hp_inv)
      have hle₄ : cQ.pt.obj p_i ≤
          localMeet ((leOfHom (Q.hom.φ q₀)).trans_eq (congrArg β.obj hq₀_eq))
            ((leOfHom (f.φ i)).trans_eq (congrArg β.obj hi)) :=
        localMeet_mono (leOfHom (Q.hom.φ q₀ ≫ eqToHom (congrArg β.obj (hq₀_eq.trans hi.symm))))
          (leOfHom (f.φ i)) _ _ le_rfl le_rfl
      exact ⟨hle₁.trans hle₂, hle₃.trans hle₄⟩
    let S : Set X := { x : X | ∃ i : α.I, f.f i = k ∧ x = σ i }
    have hS_le : ∀ x ∈ S, x ≤ β.obj k := by
      rintro _ ⟨i, hi, rfl⟩
      exact (hσ i).trans ((leOfHom (f.φ i)).trans_eq (congrArg β.obj hi))
    have hQ_lub : IsLocalLUB (β.obj k) S (Q.left.obj q₀) := by
      have hL := hJoin k (Q.left.obj q₀) ((leOfHom (Q.hom.φ q₀)).trans_eq (congrArg β.obj hq₀_eq))
      refine ⟨hL.1, ?_, fun u huk hu ↦ hL.2.2 u huk ?_⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact (hval_rel i hi).2.trans (hL.2.1 _ ⟨i, hi, rfl⟩)
      · rintro _ ⟨i, hi, rfl⟩
        exact (hval_rel i hi).1.trans (hu _ ⟨i, hi, rfl⟩)
    have hQ_sup : AntisymmRel (· ≤ ·) (Q.left.obj q₀) (localSup (β.obj k) S) :=
      hQ_lub.antisymmRel (isLocalLUB_localSup (β.obj k) S hS_le)
    refine ⟨?_, ?_⟩
    · have h1 : localMeet ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))
          (localSup_le_bound (β.obj k) S) ≤
          localMeet ((leOfHom (Q.hom.φ q₀)).trans_eq (congrArg β.obj hq₀_eq))
            ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) :=
        le_localMeet _ _ ((localMeet_le_right _ _).trans hQ_sup.2) (localMeet_le_left _ _)
      exact h1.trans (hval_rel j hj).1
    · have h2 : localMeet ((leOfHom (Q.hom.φ q₀)).trans_eq (congrArg β.obj hq₀_eq))
          ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) ≤
          localMeet ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj))
            (localSup_le_bound (β.obj k) S) :=
        le_localMeet _ _ (localMeet_le_right _ _) ((localMeet_le_left _ _).trans hQ_sup.1)
      exact (hval_rel j hj).2.trans h2
  · rintro ⟨hDesc, hEff⟩
    classical
    refine isEffectiveDescent_of_isDescent_of_essSurj f hDesc fun D ↦ ?_
    let E := D.obj
    let c := famPullbackCone f (E.hom ≫ f)
    let eIso := famPullbackIso f (E.hom ≫ f)
    let act_c : c.pt ⟶ E.left := eIso.inv ≫ D.datum.act
    have hact_hom (p : c.pt.I) : E.hom.f (act_c.f p) = p.1.1 := by
      have h := congrFun (congrArg FormalCoproduct.Hom.f
        (show act_c ≫ E.hom = c.fst by
          dsimp only [act_c]; rw [assoc, D.datum.act_hom, famPullbackIso_inv_fst])) p
      exact h
    have hact_refl (e : E.left.I) : act_c.f ⟨(E.hom.f e, e), rfl⟩ = e := by
      have hlift : E.hom ≫ f = 𝟙 E.left ≫ (E.hom ≫ f) := (id_comp _).symm
      let u := pullback.lift E.hom (𝟙 E.left) hlift
      have hu_e : eIso.hom.f (u.f e) = ⟨(E.hom.f e, e), rfl⟩ :=
        Subtype.ext (Prod.ext
          ((congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_hom_fst f (E.hom ≫ f)))
            (u.f e)).trans (congrFun (congrArg FormalCoproduct.Hom.f
              (pullback.lift_fst E.hom (𝟙 E.left) hlift)) e))
          ((congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_hom_snd f (E.hom ≫ f)))
            (u.f e)).trans (congrFun (congrArg FormalCoproduct.Hom.f
              (pullback.lift_snd E.hom (𝟙 E.left) hlift)) e)))
      have h := congrFun (congrArg FormalCoproduct.Hom.f
        (show (u ≫ eIso.hom) ≫ act_c = 𝟙 E.left by
          dsimp only [act_c]; rw [assoc, Iso.hom_inv_id_assoc]; exact D.datum.lift_act)) e
      change act_c.f (eIso.hom.f (u.f e)) = e at h
      rw [hu_e] at h
      exact h
    have hact_assoc (i₁ i₂ : α.I) (e : E.left.I)
        (h₁ : f.f i₁ = f.f (E.hom.f e)) (h₂ : f.f i₂ = f.f (E.hom.f e)) :
        act_c.f ⟨(i₁, act_c.f ⟨(i₂, e), h₂⟩), h₁.trans (h₂.symm.trans
          (congrArg f.f (hact_hom ⟨(i₂, e), h₂⟩).symm))⟩ = act_c.f ⟨(i₁, e), h₁⟩ := by
      let c2 := famPullbackCone f (pullback.fst f (E.hom ≫ f) ≫ f)
      let e2 := famPullbackIso f (pullback.fst f (E.hom ≫ f) ≫ f)
      let p₂ : c.pt.I := ⟨(i₂, e), h₂⟩
      let q₂ : (pullback f (E.hom ≫ f)).I := eIso.inv.f p₂
      have hq₂_fst : (pullback.fst f (E.hom ≫ f)).f q₂ = i₂ :=
        congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_inv_fst f (E.hom ≫ f))) p₂
      have hq₂_snd : (pullback.snd f (E.hom ≫ f)).f q₂ = e :=
        congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_inv_snd f (E.hom ≫ f))) p₂
      let r : c2.pt.I := ⟨(i₁, q₂), h₁.trans (h₂.symm.trans (congrArg f.f hq₂_fst.symm))⟩
      let q3 := e2.inv.f r
      have hq3_fst : (pullback.fst f (pullback.fst f (E.hom ≫ f) ≫ f)).f q3 = i₁ :=
        congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_inv_fst _ _)) r
      have hq3_snd : (pullback.snd f (pullback.fst f (E.hom ≫ f) ≫ f)).f q3 = q₂ :=
        congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_inv_snd _ _)) r
      have hEq := congrFun (congrArg FormalCoproduct.Hom.f D.datum.act_assoc) q3
      have hL_cond : pullback.fst f (pullback.fst f (E.hom ≫ f) ≫ f) ≫ f =
          (pullback.snd f (pullback.fst f (E.hom ≫ f) ≫ f) ≫ D.datum.act) ≫ (E.hom ≫ f) := by
        rw [assoc, D.datum.act_hom_assoc]
        exact pullback.condition (f := f) (g := pullback.fst f (E.hom ≫ f) ≫ f)
      have hR_cond : pullback.fst f (pullback.fst f (E.hom ≫ f) ≫ f) ≫ f =
          (pullback.snd f (pullback.fst f (E.hom ≫ f) ≫ f) ≫ pullback.snd f (E.hom ≫ f)) ≫
            (E.hom ≫ f) := by
        exact (pullback.condition (f := f) (g := pullback.fst f (E.hom ≫ f) ≫ f)).trans
          (by rw [pullback.condition (f := f) (g := E.hom ≫ f), assoc])
      let liftL := pullback.lift (pullback.fst f (pullback.fst f (E.hom ≫ f) ≫ f))
        (pullback.snd f (pullback.fst f (E.hom ≫ f) ≫ f) ≫ D.datum.act) hL_cond
      let liftR := pullback.lift (pullback.fst f (pullback.fst f (E.hom ≫ f) ≫ f))
        (pullback.snd f (pullback.fst f (E.hom ≫ f) ≫ f) ≫ pullback.snd f (E.hom ≫ f)) hR_cond
      have hL_eq : eIso.hom.f (liftL.f q3) =
          ⟨(i₁, act_c.f p₂), h₁.trans (h₂.symm.trans (congrArg f.f (hact_hom p₂).symm))⟩ := by
        apply Subtype.ext; apply Prod.ext
        · have h1 := congrFun (congrArg FormalCoproduct.Hom.f
            (famPullbackIso_hom_fst f (E.hom ≫ f))) (liftL.f q3)
          have h2 := congrFun (congrArg FormalCoproduct.Hom.f
            (pullback.lift_fst _ _ hL_cond)) q3
          exact h1.trans (h2.trans hq3_fst)
        · have h1 := congrFun (congrArg FormalCoproduct.Hom.f
            (famPullbackIso_hom_snd f (E.hom ≫ f))) (liftL.f q3)
          have h2 := congrFun (congrArg FormalCoproduct.Hom.f
            (pullback.lift_snd _ _ hL_cond)) q3
          exact h1.trans (h2.trans (congrArg D.datum.act.f hq3_snd))
      have hR_eq : eIso.hom.f (liftR.f q3) = ⟨(i₁, e), h₁⟩ := by
        apply Subtype.ext; apply Prod.ext
        · have h1 := congrFun (congrArg FormalCoproduct.Hom.f
            (famPullbackIso_hom_fst f (E.hom ≫ f))) (liftR.f q3)
          have h2 := congrFun (congrArg FormalCoproduct.Hom.f
            (pullback.lift_fst _ _ hR_cond)) q3
          exact h1.trans (h2.trans hq3_fst)
        · have h1 := congrFun (congrArg FormalCoproduct.Hom.f
            (famPullbackIso_hom_snd f (E.hom ≫ f))) (liftR.f q3)
          have h2 := congrFun (congrArg FormalCoproduct.Hom.f
            (pullback.lift_snd _ _ hR_cond)) q3
          exact h1.trans (h2.trans ((congrArg (pullback.snd f (E.hom ≫ f)).f hq3_snd).trans
            hq₂_snd))
      have hact_f (q : (pullback f (E.hom ≫ f)).I) : D.datum.act.f q = act_c.f (eIso.hom.f q) := by
        have h : D.datum.act = eIso.hom ≫ act_c := by
          dsimp only [act_c]; rw [Iso.hom_inv_id_assoc]
        exact congrFun (congrArg FormalCoproduct.Hom.f h) q
      change D.datum.act.f (liftL.f q3) = D.datum.act.f (liftR.f q3) at hEq
      rw [hact_f, hact_f, hL_eq, hR_eq] at hEq
      exact hEq
    let rel (e₁ e₂ : E.left.I) : Prop :=
      ∃ h : f.f (E.hom.f e₂) = f.f (E.hom.f e₁), act_c.f ⟨(E.hom.f e₂, e₁), h⟩ = e₂
    let s : Setoid E.left.I :=
      { r := rel
        iseqv :=
          { refl := fun e ↦ ⟨rfl, hact_refl e⟩
            symm := fun {e₁ e₂} ⟨h, heq⟩ ↦ ⟨h.symm, by
              have h1 := hact_assoc (E.hom.f e₁) (E.hom.f e₂) e₁ rfl h
              have h2 : act_c.f ⟨(E.hom.f e₁, e₂), h.symm⟩ =
                  act_c.f ⟨(E.hom.f e₁, act_c.f ⟨(E.hom.f e₂, e₁), h⟩),
                    (rfl : f.f (E.hom.f e₁) = _).trans (h.symm.trans
                      (congrArg f.f (hact_hom ⟨(E.hom.f e₂, e₁), h⟩).symm))⟩ :=
                congrArg act_c.f (Subtype.ext (Prod.ext rfl heq.symm))
              exact h2.trans (h1.trans (hact_refl e₁))⟩
            trans := fun {e₁ e₂ e₃} ⟨h₁₂, heq₁₂⟩ ⟨h₂₃, heq₂₃⟩ ↦ ⟨h₂₃.trans h₁₂, by
              have h1 := hact_assoc (E.hom.f e₃) (E.hom.f e₂) e₁ (h₂₃.trans h₁₂) h₁₂
              have h2 : act_c.f ⟨(E.hom.f e₃, act_c.f ⟨(E.hom.f e₂, e₁), h₁₂⟩),
                    (h₂₃.trans h₁₂).trans (h₁₂.symm.trans
                      (congrArg f.f (hact_hom ⟨(E.hom.f e₂, e₁), h₁₂⟩).symm))⟩ =
                  act_c.f ⟨(E.hom.f e₃, e₂), h₂₃⟩ :=
                congrArg act_c.f (Subtype.ext (Prod.ext rfl heq₁₂))
              exact h1.symm.trans (h2.trans heq₂₃)⟩ } }
    let Q_I := Quotient s
    let q_f : Q_I → β.I := Quotient.lift (fun e ↦ f.f (E.hom.f e)) fun _ _ ⟨h, _⟩ ↦ h.symm
    let Q_obj (q : Q_I) : X :=
      localSup (β.obj (q_f q)) { x : X | ∃ e : E.left.I, Quotient.mk s e = q ∧ x = E.left.obj e }
    let Q : Over β := Over.mk
      (⟨q_f, fun q ↦ homOfLE (localSup_le_bound (β.obj (q_f q)) _)⟩ : ⟨Q_I, Q_obj⟩ ⟶ β)
    let cQ := famPullbackCone Q.hom f
    let eQ := famPullbackIso Q.hom f
    have hact_well (q : Q_I) (j : α.I) (hqj : q_f q = f.f j) :
        ∀ e₁ e₂ : E.left.I, Quotient.mk s e₁ = q → Quotient.mk s e₂ = q →
          ∀ (h₁ : f.f j = f.f (E.hom.f e₁)) (h₂ : f.f j = f.f (E.hom.f e₂)),
            act_c.f ⟨(j, e₁), h₁⟩ = act_c.f ⟨(j, e₂), h₂⟩ := by
      intro e₁ e₂ he₁ he₂ h₁ h₂
      obtain ⟨h12, heq12⟩ := Quotient.exact (he₁.trans he₂.symm)
      have h1 := hact_assoc j (E.hom.f e₂) e₁ h₁ h12
      have h2 : act_c.f ⟨(j, act_c.f ⟨(E.hom.f e₂, e₁), h12⟩),
            h₁.trans (h12.symm.trans (congrArg f.f (hact_hom ⟨(E.hom.f e₂, e₁), h12⟩).symm))⟩ =
          act_c.f ⟨(j, e₂), h₂⟩ :=
        congrArg act_c.f (Subtype.ext (Prod.ext rfl heq12))
      exact h1.symm.trans h2
    have hval_iso (e : E.left.I) :
        let q := Quotient.mk s e
        let k := f.f (E.hom.f e)
        AntisymmRel (· ≤ ·)
          (localMeet (leOfHom (f.φ (E.hom.f e))) (localSup_le_bound (β.obj k)
            { x : X | ∃ e' : E.left.I, Quotient.mk s e' = q ∧ x = E.left.obj e' }))
          (E.left.obj e) := by
      intro q k
      let σ : α.I → X := fun i ↦
        if hi : f.f i = k then E.left.obj (act_c.f ⟨(i, e), hi⟩) else localBot (β.obj (f.f i))
      have hσ_pos (i : α.I) (hi : f.f i = k) : σ i = E.left.obj (act_c.f ⟨(i, e), hi⟩) := by
        dsimp only [σ]; split_ifs; rfl
      have hσ_neg (i : α.I) (hi : f.f i ≠ k) : σ i = localBot (β.obj (f.f i)) := by
        dsimp only [σ]; split_ifs with h
        · exact False.elim (hi h)
        · rfl
      have hσ : ∀ i, σ i ≤ α.obj i := fun i ↦ by
        dsimp only [σ]; split_ifs with hi
        · exact (leOfHom (E.hom.φ (act_c.f ⟨(i, e), hi⟩))).trans_eq
            (congrArg α.obj (hact_hom ⟨(i, e), hi⟩))
        · exact localBot_le (leOfHom (f.φ i))
      have hCompat : ∀ (k' : β.I) (i₁ i₂ : α.I) (hi₁ : f.f i₁ = k') (hi₂ : f.f i₂ = k'),
          AntisymmRel (· ≤ ·)
            (localMeet ((hσ i₂).trans ((leOfHom (f.φ i₂)).trans_eq (congrArg β.obj hi₂)))
              ((leOfHom (f.φ i₁)).trans_eq (congrArg β.obj hi₁)))
            (localMeet ((leOfHom (f.φ i₂)).trans_eq (congrArg β.obj hi₂))
              ((hσ i₁).trans ((leOfHom (f.φ i₁)).trans_eq (congrArg β.obj hi₁)))) := by
        intro k' i₁ i₂ hi₁ hi₂
        by_cases hk' : k' = k
        · subst hk'
          have hdir (a₁ a₂ : α.I) (ha₁ : f.f a₁ = k) (ha₂ : f.f a₂ = k) :
              localMeet ((hσ a₂).trans ((leOfHom (f.φ a₂)).trans_eq (congrArg β.obj ha₂)))
                ((leOfHom (f.φ a₁)).trans_eq (congrArg β.obj ha₁)) ≤ σ a₁ := by
            let e₂ := act_c.f ⟨(a₂, e), ha₂⟩
            have he₂_hom : E.hom.f e₂ = a₂ := hact_hom ⟨(a₂, e), ha₂⟩
            have hp_eq : f.f a₁ = f.f (E.hom.f e₂) :=
              ha₁.trans (ha₂.symm.trans (congrArg f.f he₂_hom.symm))
            let p : c.pt.I := ⟨(a₁, e₂), hp_eq⟩
            have hle₁ : localMeet ((hσ a₂).trans ((leOfHom (f.φ a₂)).trans_eq (congrArg β.obj ha₂)))
                ((leOfHom (f.φ a₁)).trans_eq (congrArg β.obj ha₁)) ≤ c.pt.obj p :=
              le_localMeet (leOfHom (f.φ p.1.1 ≫ eqToHom (congrArg β.obj p.2)))
                (leOfHom ((E.hom ≫ f).φ p.1.2))
                (localMeet_le_right _ _)
                ((localMeet_le_left _ _).trans_eq (hσ_pos a₂ ha₂))
            have hle₂ : c.pt.obj p ≤ E.left.obj (act_c.f p) := leOfHom (act_c.φ p)
            have hact_p : act_c.f p = act_c.f ⟨(a₁, e), ha₁⟩ := hact_assoc a₁ a₂ e ha₁ ha₂
            exact (hle₁.trans hle₂).trans_eq
              ((congrArg E.left.obj hact_p).trans (hσ_pos a₁ ha₁).symm)
          refine ⟨le_localMeet _ _ ((localMeet_le_left _ _).trans (hσ i₂)) (hdir i₁ i₂ hi₁ hi₂),
            le_localMeet _ _ ?_ ((localMeet_le_right _ _).trans (hσ i₁))⟩
          exact (localMeet_comm_antisymmRel _ _).1.trans (hdir i₂ i₁ hi₂ hi₁)
        · have hne₁ : f.f i₁ ≠ k := fun h ↦ hk' (hi₁.symm.trans h)
          have hne₂ : f.f i₂ ≠ k := fun h ↦ hk' (hi₂.symm.trans h)
          have hσ₁ : σ i₁ = localBot (β.obj k') :=
            (hσ_neg i₁ hne₁).trans (congrArg (fun t ↦ localBot (β.obj t)) hi₁)
          have hσ₂ : σ i₂ = localBot (β.obj k') :=
            (hσ_neg i₂ hne₂).trans (congrArg (fun t ↦ localBot (β.obj t)) hi₂)
          refine ⟨le_localMeet _ _ ((localMeet_le_left _ _).trans (hσ i₂))
              ((localMeet_le_left _ _).trans ((le_of_eq hσ₂).trans (le_of_eq hσ₁.symm))),
            le_localMeet _ _
              ((localMeet_le_right _ _).trans ((le_of_eq hσ₁).trans (le_of_eq hσ₂.symm)))
              ((localMeet_le_right _ _).trans (hσ i₁))⟩
      have hSetEq : { x : X | ∃ e' : E.left.I, Quotient.mk s e' = q ∧ x = E.left.obj e' } =
          { x : X | ∃ i : α.I, f.f i = k ∧ x = σ i } := by
        ext x; constructor
        · rintro ⟨e', he', rfl⟩
          have hf_e' : f.f (E.hom.f e') = k := congrArg q_f he'
          refine ⟨E.hom.f e', hf_e', ?_⟩
          have hrel : s.r e' e := Quotient.exact he'
          obtain ⟨_, hact_eq'⟩ := s.iseqv.symm hrel
          rw [hσ_pos (E.hom.f e') hf_e']
          exact (congrArg E.left.obj hact_eq').symm
        · rintro ⟨i, hi, rfl⟩
          rw [hσ_pos i hi]
          refine ⟨act_c.f ⟨(i, e), hi⟩, Quotient.sound (s := s) ⟨?_, ?_⟩, rfl⟩
          · exact ((congrArg f.f (hact_hom ⟨(i, e), hi⟩)).trans hi).symm
          · exact (hact_assoc (E.hom.f e) i e rfl hi).trans (hact_refl e)
      have hRes := hEff σ hσ hCompat k (E.hom.f e) rfl
      rw [hσ_pos (E.hom.f e) rfl, hact_refl e] at hRes
      rw [hSetEq]
      exact hRes
    let φ_hom : cQ.pt ⟶ E.left :=
      ⟨fun p ↦ act_c.f ⟨(p.1.2, p.1.1.out),
          p.2.symm.trans (congrArg q_f (Quotient.out_eq p.1.1).symm)⟩,
       fun p ↦ homOfLE <| by
         let e' := act_c.f ⟨(p.1.2, p.1.1.out),
           p.2.symm.trans (congrArg q_f (Quotient.out_eq p.1.1).symm)⟩
         have he'_q : Quotient.mk s e' = p.1.1 := by
           refine (Quotient.sound (s := s) ⟨?_, ?_⟩).trans (Quotient.out_eq p.1.1)
           · exact ((congrArg f.f (hact_hom _)).trans
               (p.2.symm.trans (congrArg q_f (Quotient.out_eq p.1.1).symm))).symm
           · exact (hact_assoc (E.hom.f p.1.1.out) p.1.2 p.1.1.out rfl _).trans (hact_refl _)
         have he'_hom : E.hom.f e' = p.1.2 := hact_hom _
         have hrel := hval_iso e'
         have hle₁ : cQ.pt.obj p ≤
             localMeet (leOfHom (f.φ (E.hom.f e'))) (localSup_le_bound (β.obj (f.f (E.hom.f e')))
               { x : X | ∃ e'' : E.left.I, Quotient.mk s e'' = Quotient.mk s e' ∧
                 x = E.left.obj e'' }) :=
           le_localMeet _ _
             ((leOfHom (cQ.snd.φ p)).trans_eq (congrArg α.obj he'_hom.symm))
             ((leOfHom (cQ.fst.φ p)).trans_eq (by
               change Q_obj p.1.1 = Q_obj (Quotient.mk s e')
               rw [he'_q]))
         exact hle₁.trans hrel.1⟩
    let φ_inv : E.left ⟶ cQ.pt :=
      ⟨fun e ↦ ⟨(Quotient.mk s e, E.hom.f e), rfl⟩,
       fun e ↦ homOfLE <| by
         have hrel := hval_iso e
         exact hrel.2.trans (le_localMeet
           (leOfHom (Q.hom.φ (Quotient.mk s e) ≫ eqToHom rfl))
           (leOfHom (f.φ (E.hom.f e)))
           (localMeet_le_right _ _) (localMeet_le_left _ _))⟩
    let hφ_iso : cQ.pt ≅ E.left :=
      { hom := φ_hom
        inv := φ_inv
        hom_inv_id := fam_hom_ext fun p ↦ Subtype.ext (Prod.ext
          ((Quotient.sound (s := s) ⟨((congrArg f.f (hact_hom _)).trans
              (p.2.symm.trans (congrArg q_f (Quotient.out_eq p.1.1).symm))).symm,
            (hact_assoc (E.hom.f p.1.1.out) p.1.2 p.1.1.out rfl _).trans (hact_refl _)⟩).trans
            (Quotient.out_eq p.1.1))
          (hact_hom _))
        inv_hom_id := fam_hom_ext fun e ↦
          (hact_well (Quotient.mk s e) (E.hom.f e) rfl (Quotient.mk s e).out e
            (Quotient.out_eq _) rfl _ rfl).trans (hact_refl e) }
    let eOver : ((DescentCategory.comparison f).obj Q).obj ≅ E :=
      Over.isoMk (eQ ≪≫ hφ_iso) (by
        change (eQ.hom ≫ φ_hom) ≫ E.hom = pullback.snd Q.hom f
        rw [assoc, ← famPullbackIso_hom_snd Q.hom f]
        exact eQ.hom ≫= fam_hom_ext fun p ↦ hact_hom _)
    refine ⟨Q, ⟨DescentCategory.isoMk eOver (fam_hom_ext fun r ↦ ?_)⟩⟩
    have hact_eq : D.datum.act = eIso.hom ≫ act_c := by
      dsimp only [act_c]; rw [Iso.hom_inv_id_assoc]
    have hpb_fst :
        (pullback.map f (((Over.pullback f).obj Q).hom ≫ f) f (E.hom ≫ f) (𝟙 α)
          eOver.hom.left (𝟙 β) (by simp) (by simp) ≫ pullback.fst f (E.hom ≫ f)).f r =
        (pullback.fst f (((Over.pullback f).obj Q).hom ≫ f)).f r := by
      rw [pullback.lift_fst, comp_id]
    have hpb_snd :
        (pullback.map f (((Over.pullback f).obj Q).hom ≫ f) f (E.hom ≫ f) (𝟙 α)
          eOver.hom.left (𝟙 β) (by simp) (by simp) ≫ pullback.snd f (E.hom ≫ f)).f r =
        eOver.hom.left.f ((pullback.snd f (((Over.pullback f).obj Q).hom ≫ f)).f r) := by
      rw [pullback.lift_snd]; rfl
    have h1 :
        (pullback.map f (((Over.pullback f).obj Q).hom ≫ f) f (E.hom ≫ f) (𝟙 α)
          eOver.hom.left (𝟙 β) (by simp) (by simp) ≫ D.datum.act).f r =
        act_c.f ⟨((pullback.fst f (((Over.pullback f).obj Q).hom ≫ f)).f r,
          eOver.hom.left.f ((pullback.snd f (((Over.pullback f).obj Q).hom ≫ f)).f r)),
          by
            have hcond := congrFun (congrArg FormalCoproduct.Hom.f
              (pullback.condition (f := f) (g := ((Over.pullback f).obj Q).hom ≫ f))) r
            have hw := congrFun (congrArg FormalCoproduct.Hom.f
              (Over.w eOver.hom)) ((pullback.snd f (((Over.pullback f).obj Q).hom ≫ f)).f r)
            exact hcond.trans (congrArg f.f hw.symm)⟩ := by
      rw [hact_eq, ← assoc]
      change act_c.f (eIso.hom.f _) = _
      congr 1; apply Subtype.ext; apply Prod.ext
      · exact (congrFun (congrArg FormalCoproduct.Hom.f
          (famPullbackIso_hom_fst f (E.hom ≫ f))) _).trans hpb_fst
      · exact (congrFun (congrArg FormalCoproduct.Hom.f
          (famPullbackIso_hom_snd f (E.hom ≫ f))) _).trans hpb_snd
    have h2 : ((TauCeti.DescentDatum.baseChange f Q).act ≫ eOver.hom.left).f r =
        φ_hom.f (eQ.hom.f ((TauCeti.DescentDatum.baseChange f Q).act.f r)) := rfl
    change (pullback.map f (((Over.pullback f).obj Q).hom ≫ f) f (E.hom ≫ f) (𝟙 α)
      eOver.hom.left (𝟙 β) (by simp) (by simp) ≫ D.datum.act).f r =
      ((TauCeti.DescentDatum.baseChange f Q).act ≫ eOver.hom.left).f r
    rw [h1, h2]
    let p_r : cQ.pt.I := eQ.hom.f ((pullback.snd f (((Over.pullback f).obj Q).hom ≫ f)).f r)
    have hp_act : eQ.hom.f ((TauCeti.DescentDatum.baseChange f Q).act.f r) =
        ⟨(p_r.1.1, (pullback.fst f (((Over.pullback f).obj Q).hom ≫ f)).f r),
          p_r.2.trans ((congrArg f.f (congrFun (congrArg FormalCoproduct.Hom.f
            (famPullbackIso_hom_snd Q.hom f)) _)).trans (congrFun (congrArg FormalCoproduct.Hom.f
              (pullback.condition (f := f) (g := ((Over.pullback f).obj Q).hom ≫ f))) r).symm)⟩ :=
      Subtype.ext (Prod.ext
        ((congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_hom_fst Q.hom f)) _).trans
          ((congrFun (congrArg FormalCoproduct.Hom.f (TauCeti.DescentDatum.baseChange_act_fst f Q))
            r).trans (congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_hom_fst Q.hom f))
              _).symm))
        ((congrFun (congrArg FormalCoproduct.Hom.f (famPullbackIso_hom_snd Q.hom f)) _).trans
          (congrFun (congrArg FormalCoproduct.Hom.f (TauCeti.DescentDatum.baseChange_act_snd f Q))
            r)))
    rw [hp_act]
    exact hact_assoc _ p_r.1.2 p_r.1.1.out _ _

/-- **Section 2, Lemma 2.1(3) (`lem:fam.desc`)**: when `X` is locally complete and locally
cartesian closed, a morphism `f : α ⟶ β` in `FormalCoproduct.{u} X` is an effective descent
morphism if and only if it is a descent morphism. -/
theorem formalCoproduct_isEffectiveDescent_iff_isDescent [IsLocallyComplete X]
    [IsLocallyCartesianClosed X] {α β : FormalCoproduct.{u} X} (f : α ⟶ β) :
    IsEffectiveDescent f ↔ IsDescent f := by
  refine ⟨IsEffectiveDescent.isDescent, fun hDesc ↦
    (formalCoproduct_isEffectiveDescent_iff f).mpr ⟨hDesc, fun σ hσ hCompat k j hj ↦ ?_⟩⟩
  let S : Set X := { x : X | ∃ i : α.I, f.f i = k ∧ x = σ i }
  have hS_le : ∀ x ∈ S, x ≤ β.obj k := by
    rintro _ ⟨i, hi, rfl⟩
    exact (hσ i).trans ((leOfHom (f.φ i)).trans_eq (congrArg β.obj hi))
  have hDist := IsLocallyCartesianClosed.isLocalLUB_meet
    ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)) hS_le (isLocalLUB_localSup (β.obj k) S hS_le)
  have hJoin := ((formalCoproduct_isDescent_iff f).mp hDesc).2 k (σ j)
    ((hσ j).trans ((leOfHom (f.φ j)).trans_eq (congrArg β.obj hj)))
  refine ⟨hDist.2.2 (σ j) hJoin.1 ?_, hJoin.2.2 _ hDist.1 ?_⟩
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, hxi, rfl⟩
    exact (hCompat k i j hi hj).2.trans (hJoin.2.1 _ ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    exact (hCompat k i j hi hj).1.trans
      (hDist.2.1 _ ⟨σ i, ⟨i, hi, rfl⟩, hS_le _ ⟨i, hi, rfl⟩, rfl⟩)

end FamilialDescent

end Papers.arxiv_2407_08573
