module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hoefnagel, Diana Rodelo,
   "Categorical aspects of congruence distributivity", Theory and Applications of Categories
   (DOI: https://doi.org/10.70930/tac/ugrides5), arXiv:2401.05325 (v1),
   https://arxiv.org/abs/2401.05325v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.RegularCategory.Coslice
public import PaperLib.CategoryTheory.RegularCategory.Homological
public import PaperLib.CategoryTheory.SemiAbelian.AlgebraicallyCoherent
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Papers.arxiv_2401_05325.JonssonCharacterization

/-!
# Stability of Jónsson Categories Under Comma, Points, and Functor Categories

This module formalizes Subsection 3.2 (stability and permanence results) of Michael Hoefnagel and
Diana Rodelo, *Categorical aspects of congruence distributivity* (`arXiv:2401.05325v1`), under
standard Lean axioms:

1. Reflection of the order-`n` Jónsson property along any jointly conservative family of regular
   functors `F i : C ⥤ E i` (`IsJonssonCategory.of_forall_regular_functor`) and along a single
   conservative regular functor (`IsJonssonCategory.of_conservative_regular_functor`), together with
   invariance under categorical equivalence (`isJonssonCategory_iff_of_equivalence`).
2. Permanence of order-`n` Jónsson categories under functor categories `D ⥤ C`
   (`IsJonssonCategory.functorCategory`) and coslice categories `Under X`
   (`IsJonssonCategory.under`).
3. Faithfulness, finite-limit preservation, and regular-epimorphism preservation of `Over.forget X`
   on slice binary products via `Over.prodLeftIsoPullback` and `Over.regular X`, yielding stability
   of order-`n` Jónsson categories under slice categories `Over X` (`IsJonssonCategory.over`).
4. Pointwise regularity of the category of points `PtCat X` (`ptCat_isRegularEpi_iff_hom`,
   `ptCat_regular`) and stability of order-`n` Jónsson categories under `PtCat X`
   (`IsJonssonCategory.ptCat`), proved directly via the equivalence
   `Under.overInitialEquivPtCat X : Over (Under.mk (𝟙 X)) ≌ PtCat X`.
5. Non-degenerate witnesses instantiating all four stability theorems (`D ⥤ (Type u)ᵒᵖ`,
   `Under X`, `Over X`, and `PtCat X`) on the nontrivial order-`1` Jónsson category `(Type u)ᵒᵖ`.

## Main declarations
- `Papers.arxiv_2401_05325.IsJonssonCategory.of_forall_regular_functor`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.of_conservative_regular_functor`,
  `Papers.arxiv_2401_05325.isJonssonCategory_iff_of_equivalence`: reflection of Jónsson
  categories along jointly conservative families of regular functors and invariance under
  equivalence.
- `Papers.arxiv_2401_05325.IsJonssonCategory.functorCategory`: stability under functor
  categories `D ⥤ C`.
- `Papers.arxiv_2401_05325.IsJonssonCategory.under`: stability under coslice categories
  `Under X`.
- `Papers.arxiv_2401_05325.IsJonssonCategory.over`: stability under slice categories `Over X`.
- `Papers.arxiv_2401_05325.ptCat_isRegularEpi_iff_hom`,
  `Papers.arxiv_2401_05325.ptCat_regular`,
  `Papers.arxiv_2401_05325.IsJonssonCategory.ptCat`: regularity of `PtCat X` and stability of
  Jónsson categories under categories of points `PtCat X`.
- `Papers.arxiv_2401_05325.exists_isJonssonCategory_stability_witnesses_type_op`: joint
  non-degenerate instantiation of stability on `(Type u)ᵒᵖ`.

## Source correspondence
References statements in Subsection 3.2 of `main.tex`
(`arXiv:2401.05325v1`):
- Permanence of Jónsson categories of order `n` under `C^D`, `X/C`, `C/X`, and `Pt_X(C)` ↔
  `IsJonssonCategory.functorCategory`, `IsJonssonCategory.under`, `IsJonssonCategory.over`,
  `IsJonssonCategory.ptCat`, `isJonssonCategory_iff_of_equivalence`

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2401_05325

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped CategoryTheory.InternalRelation

universe w v₂ u₂ v₁ u₁ v u

/-! ### Reflection along regular functors and equivalence invariance -/

section ReflectionAndEquivalence

/-- Reflection of the order-`n` Jónsson property along any jointly conservative family of regular
functors `F i : C ⥤ E i`: if each `E i` is a Jónsson category of order `n`, then so is `C`. -/
theorem IsJonssonCategory.of_forall_regular_functor {C : Type u} [Category.{v} C] [Regular C]
    {ι : Type w} {E : ι → Type u₁} [∀ i, Category.{v₁} (E i)] [∀ i, Regular (E i)]
    (F : ∀ i : ι, C ⥤ E i) [∀ i, PreservesFiniteLimits (F i)]
    (hReg : ∀ (i : ι) ⦃U V : C⦄ (e : U ⟶ V), IsRegularEpi e → IsRegularEpi ((F i).map e))
    (hCons : ∀ ⦃U V : C⦄ (f : U ⟶ V), (∀ i, IsIso ((F i).map f)) → IsIso f)
    {n : ℕ} (hE : ∀ i, IsJonssonCategory (E i) n) : IsJonssonCategory C n := by
  intro A R S T
  refine Functor.rel_le_of_forall_mapRel_le F hCons fun i ↦ ?_
  rw [(F i).mapRel_inf, (F i).mapRel_relComp (hReg i),
    (F i).mapRel_altRelComp (hReg i), EqRel.inf_rel, EqRel.inf_rel,
    (F i).mapRel_inf, (F i).mapRel_inf]
  simpa only [EqRel.map_rel, EqRel.inf_rel] using
    hE i ((F i).obj A) (EqRel.map (F i) R) (EqRel.map (F i) S) (EqRel.map (F i) T)

/-- Reflection of the order-`n` Jónsson property along a single conservative regular functor
`F : C ⥤ E`. -/
theorem IsJonssonCategory.of_conservative_regular_functor {C : Type u} [Category.{v} C] [Regular C]
    {E : Type u₁} [Category.{v₁} E] [Regular E]
    (F : C ⥤ E) [PreservesFiniteLimits F] [F.ReflectsIsomorphisms]
    (hReg : ∀ ⦃U V : C⦄ (e : U ⟶ V), IsRegularEpi e → IsRegularEpi (F.map e))
    {n : ℕ} (hE : IsJonssonCategory E n) : IsJonssonCategory C n :=
  IsJonssonCategory.of_forall_regular_functor (ι := PUnit.{1}) (fun _ ↦ F)
    (fun _ _ _ e he ↦ hReg e he)
    (fun _ _ f hf ↦ by have := hf PUnit.unit; exact isIso_of_reflects_iso f F)
    (fun _ ↦ hE)

private lemma isRegularEpi_map_of_isEquivalence {C : Type u} [Category.{v} C]
    {E : Type u₁} [Category.{v₁} E] (F : C ⥤ E) [F.IsEquivalence]
    {U V : C} (e : U ⟶ V) (he : IsRegularEpi e) : IsRegularEpi (F.map e) := by
  let r := he.getStruct
  have hw : F.map r.left ≫ F.map e = F.map r.right ≫ F.map e := by
    rw [← F.map_comp, ← F.map_comp, r.w]
  have hcolim : IsColimit (Cofork.ofπ (F.map e) hw) :=
    isColimitCoforkMapOfIsColimit F _ r.isColimit
  exact ⟨⟨{ W := F.obj r.W
            left := F.map r.left
            right := F.map r.right
            w := hw
            isColimit := hcolim }⟩⟩

/-- Every equivalence of regular categories preserves and reflects being a Jónsson category of
order `n`. -/
theorem isJonssonCategory_iff_of_equivalence {C : Type u} [Category.{v} C] [Regular C]
    {E : Type u₁} [Category.{v₁} E] [Regular E] (e : C ≌ E) (n : ℕ) :
    IsJonssonCategory C n ↔ IsJonssonCategory E n :=
  ⟨fun hC ↦ IsJonssonCategory.of_conservative_regular_functor e.inverse
      (fun _ _ f hf ↦ isRegularEpi_map_of_isEquivalence e.inverse f hf) hC,
    fun hE ↦ IsJonssonCategory.of_conservative_regular_functor e.functor
      (fun _ _ f hf ↦ isRegularEpi_map_of_isEquivalence e.functor f hf) hE⟩

end ReflectionAndEquivalence

/-! ### Stability under functor categories and coslice categories -/

section FunctorAndCosliceStability

/-- If `C` is a Jónsson regular category of order `n`, then for every category `D`, the functor
category `D ⥤ C` is a Jónsson regular category of order `n`. -/
theorem IsJonssonCategory.functorCategory {C : Type u} [Category.{v} C] [Regular C]
    (D : Type u₂) [Category.{v₂} D] {n : ℕ} (hC : IsJonssonCategory C n) :
    IsJonssonCategory (D ⥤ C) n :=
  IsJonssonCategory.of_forall_regular_functor (fun d : D ↦ (evaluation D C).obj d)
    (fun d _ _ α hα ↦ (NatTrans.isRegularEpi_iff_app α).mp hα d)
    (fun _ _ α hα ↦ @NatIso.isIso_of_isIso_app _ _ _ _ _ _ α hα)
    (fun _ ↦ hC)

/-- If `C` is a Jónsson regular category of order `n`, then for every object `X : C`, the coslice
category `Under X` is a Jónsson regular category of order `n`. -/
theorem IsJonssonCategory.under {C : Type u} [Category.{v} C] [Regular C]
    (X : C) {n : ℕ} (hC : IsJonssonCategory C n) :
    IsJonssonCategory (Under X) n :=
  IsJonssonCategory.of_conservative_regular_functor (Under.forget X)
    (fun _ _ f hf ↦ (Under.isRegularEpi_iff f).mp hf) hC

end FunctorAndCosliceStability

/-! ### Stability under slice categories `Over X` -/

section SliceStability
variable {C : Type u} [Category.{v} C] [Regular C]

/-- For an object `A : Over X`, lift an internal binary relation `R : Subobject (A ⨯ A)` in
`Over X` to a binary relation on `A.left` in `C` via the canonical monomorphism
`((A ⨯ A).left ⟶ A.left ⨯ A.left)` from the pullback square of `A ⨯ A` over `X`. -/
private noncomputable def overRelToBase {X : C} {A : Over X} (R : Subobject (A ⨯ A)) :
    Subobject (A.left ⨯ A.left) := by
  let p₁ : (R : Over X).left ⟶ A.left := (R.arrow ≫ Limits.prod.fst).left
  let p₂ : (R : Over X).left ⟶ A.left := (R.arrow ≫ Limits.prod.snd).left
  have hm : Mono (Limits.prod.lift p₁ p₂) := by
    refine ⟨fun {W} u v huv ↦ ?_⟩
    have h₁ : u ≫ p₁ = v ≫ p₁ := by
      simpa only [assoc, Limits.prod.lift_fst] using huv =≫ Limits.prod.fst
    have h₂ : u ≫ p₂ = v ≫ p₂ := by
      simpa only [assoc, Limits.prod.lift_snd] using huv =≫ Limits.prod.snd
    have hW : u ≫ (R : Over X).hom = v ≫ (R : Over X).hom := by
      have hR : (R : Over X).hom = p₁ ≫ A.hom := by
        simpa only [p₁, Over.comp_left] using (Over.w (R.arrow ≫ Limits.prod.fst)).symm
      rw [hR, ← assoc, ← assoc, h₁]
    let W₀ : Over X := Over.mk (u ≫ (R : Over X).hom)
    let u₀ : W₀ ⟶ (R : Over X) := Over.homMk u rfl
    let v₀ : W₀ ⟶ (R : Over X) := Over.homMk v hW.symm
    have hprod : u₀ ≫ R.arrow = v₀ ≫ R.arrow :=
      Limits.prod.hom_ext
        (Over.OverMorphism.ext (by
          simpa only [u₀, v₀, p₁, Over.comp_left, Over.homMk_left, assoc] using h₁))
        (Over.OverMorphism.ext (by
          simpa only [u₀, v₀, p₂, Over.comp_left, Over.homMk_left, assoc] using h₂))
    exact congrArg Over.Hom.left ((cancel_mono R.arrow).mp hprod)
  exact Subobject.mk (Limits.prod.lift p₁ p₂)

private lemma relates_overRelToBase_iff {X : C} {A : Over X} (R : Subobject (A ⨯ A))
    {W : C} (x y : W ⟶ A.left) :
    Relates (overRelToBase R) x y ↔
      ∃ u : W ⟶ (R : Over X).left,
        u ≫ (R.arrow ≫ Limits.prod.fst).left = x ∧
          u ≫ (R.arrow ≫ Limits.prod.snd).left = y := by
  rw [relates_iff, overRelToBase]
  change (∃ u : W ⟶ (R : Over X).left, u ≫ Limits.prod.lift _ _ = Limits.prod.lift x y) ↔ _
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u,
      by simpa only [assoc, Limits.prod.lift_fst] using hu =≫ Limits.prod.fst,
      by simpa only [assoc, Limits.prod.lift_snd] using hu =≫ Limits.prod.snd⟩,
    fun ⟨u, h₁, h₂⟩ ↦ ⟨u, Limits.prod.hom_ext
      (by simp only [assoc, Limits.prod.lift_fst, h₁])
      (by simp only [assoc, Limits.prod.lift_snd, h₂])⟩⟩

private lemma relates_over_iff_overRelToBase {X : C} {A : Over X} (R : Subobject (A ⨯ A))
    {W : Over X} (x y : W ⟶ A) :
    Relates R x y ↔ Relates (overRelToBase R) x.left y.left := by
  rw [relates_iff_exists, relates_overRelToBase_iff]
  refine ⟨fun ⟨u, hu₁, hu₂⟩ ↦ ⟨u.left, congrArg Over.Hom.left hu₁, congrArg Over.Hom.left hu₂⟩,
    fun ⟨u, hu₁, hu₂⟩ ↦ ?_⟩
  have hw : u ≫ (R : Over X).hom = W.hom := by
    have hR : (R : Over X).hom = (R.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
      (Over.w (R.arrow ≫ Limits.prod.fst)).symm
    rw [hR, ← assoc, hu₁, Over.w x]
  exact ⟨Over.homMk u hw, Over.OverMorphism.ext hu₁, Over.OverMorphism.ext hu₂⟩

private lemma overRelToBase_le_iff {X : C} {A : Over X} (R S : Subobject (A ⨯ A)) :
    overRelToBase R ≤ overRelToBase S ↔ R ≤ S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [rel_le_iff_relates]
    intro W x y hR
    exact (relates_over_iff_overRelToBase S x y).mpr
      (((relates_over_iff_overRelToBase R x y).mp hR).of_le h)
  · rw [rel_le_iff_relates]
    intro W x y hR
    obtain ⟨u, hu₁, hu₂⟩ := (relates_overRelToBase_iff R x y).mp hR
    let W₀ : Over X := Over.mk (u ≫ (R : Over X).hom)
    let x₀ : W₀ ⟶ A := Over.homMk x (by
      have hR' : (R : Over X).hom = (R.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
        (Over.w (R.arrow ≫ Limits.prod.fst)).symm
      rw [← hu₁, assoc, ← hR']; rfl)
    let y₀ : W₀ ⟶ A := Over.homMk y (by
      have hR' : (R : Over X).hom = (R.arrow ≫ Limits.prod.snd).left ≫ A.hom :=
        (Over.w (R.arrow ≫ Limits.prod.snd)).symm
      rw [← hu₂, assoc, ← hR']; rfl)
    have hR₀ : Relates R x₀ y₀ := (relates_over_iff_overRelToBase R x₀ y₀).mpr hR
    exact (relates_over_iff_overRelToBase S x₀ y₀).mp (hR₀.of_le h)

private lemma overRelToBase_inf {X : C} {A : Over X} (R S : Subobject (A ⨯ A)) :
    overRelToBase (R ⊓ S) = overRelToBase R ⊓ overRelToBase S := by
  rw [rel_eq_iff_relates]
  intro W x y
  rw [inf_relates]
  refine ⟨fun h ↦ ⟨h.of_le ((overRelToBase_le_iff (R ⊓ S) R).mpr inf_le_left),
      h.of_le ((overRelToBase_le_iff (R ⊓ S) S).mpr inf_le_right)⟩, fun ⟨hR, hS⟩ ↦ ?_⟩
  obtain ⟨u, hu₁, hu₂⟩ := (relates_overRelToBase_iff R x y).mp hR
  let W₀ : Over X := Over.mk (u ≫ (R : Over X).hom)
  have hx₀ : x ≫ A.hom = W₀.hom := by
    have hR' : (R : Over X).hom = (R.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
      (Over.w (R.arrow ≫ Limits.prod.fst)).symm
    rw [← hu₁, assoc, ← hR']; rfl
  have hy₀ : y ≫ A.hom = W₀.hom := by
    have hR' : (R : Over X).hom = (R.arrow ≫ Limits.prod.snd).left ≫ A.hom :=
      (Over.w (R.arrow ≫ Limits.prod.snd)).symm
    rw [← hu₂, assoc, ← hR']; rfl
  let x₀ : W₀ ⟶ A := Over.homMk x hx₀
  let y₀ : W₀ ⟶ A := Over.homMk y hy₀
  have hinf : Relates (R ⊓ S) x₀ y₀ := (inf_relates R S x₀ y₀).mpr
    ⟨(relates_over_iff_overRelToBase R x₀ y₀).mpr hR,
      (relates_over_iff_overRelToBase S x₀ y₀).mpr hS⟩
  exact (relates_over_iff_overRelToBase (R ⊓ S) x₀ y₀).mp hinf

private lemma overRelToBase_isEquivRel {X : C} {A : Over X} (R : EqRel A) :
    IsEquivRel (overRelToBase R.rel) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W x
    let W₀ : Over X := Over.mk (x ≫ A.hom)
    let x₀ : W₀ ⟶ A := Over.homMk x rfl
    exact (relates_over_iff_overRelToBase R.rel x₀ x₀).mp (R.isRefl x₀)
  · rw [isSymmRel_iff_relates]
    intro W x y hxy
    obtain ⟨u, hu₁, hu₂⟩ := (relates_overRelToBase_iff R.rel x y).mp hxy
    let W₀ : Over X := Over.mk (u ≫ (R.rel : Over X).hom)
    have hx₀ : x ≫ A.hom = W₀.hom := by
      have hR' : (R.rel : Over X).hom = (R.rel.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
        (Over.w (R.rel.arrow ≫ Limits.prod.fst)).symm
      rw [← hu₁, assoc, ← hR']; rfl
    have hy₀ : y ≫ A.hom = W₀.hom := by
      have hR' : (R.rel : Over X).hom = (R.rel.arrow ≫ Limits.prod.snd).left ≫ A.hom :=
        (Over.w (R.rel.arrow ≫ Limits.prod.snd)).symm
      rw [← hu₂, assoc, ← hR']; rfl
    let x₀ : W₀ ⟶ A := Over.homMk x hx₀
    let y₀ : W₀ ⟶ A := Over.homMk y hy₀
    exact (relates_over_iff_overRelToBase R.rel y₀ x₀).mp
      (R.isSymm.symm ((relates_over_iff_overRelToBase R.rel x₀ y₀).mpr hxy))
  · intro W x y z hxy hyz
    obtain ⟨u, hu₁, hu₂⟩ := (relates_overRelToBase_iff R.rel x y).mp hxy
    obtain ⟨v, hv₁, hv₂⟩ := (relates_overRelToBase_iff R.rel y z).mp hyz
    let W₀ : Over X := Over.mk (x ≫ A.hom)
    have hxyA : x ≫ A.hom = y ≫ A.hom := by
      have h₁ : (R.rel : Over X).hom = (R.rel.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
        (Over.w (R.rel.arrow ≫ Limits.prod.fst)).symm
      have h₂ : (R.rel : Over X).hom = (R.rel.arrow ≫ Limits.prod.snd).left ≫ A.hom :=
        (Over.w (R.rel.arrow ≫ Limits.prod.snd)).symm
      rw [← hu₁, assoc, ← h₁, h₂, ← assoc, hu₂]
    have hyzA : y ≫ A.hom = z ≫ A.hom := by
      have h₁ : (R.rel : Over X).hom = (R.rel.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
        (Over.w (R.rel.arrow ≫ Limits.prod.fst)).symm
      have h₂ : (R.rel : Over X).hom = (R.rel.arrow ≫ Limits.prod.snd).left ≫ A.hom :=
        (Over.w (R.rel.arrow ≫ Limits.prod.snd)).symm
      rw [← hv₁, assoc, ← h₁, h₂, ← assoc, hv₂]
    let x₀ : W₀ ⟶ A := Over.homMk x rfl
    let y₀ : W₀ ⟶ A := Over.homMk y hxyA.symm
    let z₀ : W₀ ⟶ A := Over.homMk z (hxyA.trans hyzA).symm
    exact (relates_over_iff_overRelToBase R.rel x₀ z₀).mp
      (R.isTrans.trans ((relates_over_iff_overRelToBase R.rel x₀ y₀).mpr hxy)
        ((relates_over_iff_overRelToBase R.rel y₀ z₀).mpr hyz))

private noncomputable def overEqRelToBase {X : C} {A : Over X} (R : EqRel A) : EqRel A.left :=
  ⟨overRelToBase R.rel, overRelToBase_isEquivRel R⟩

private lemma overRelToBase_relComp {X : C} {A : Over X} (R S : Subobject (A ⨯ A)) :
    let _ : Regular (Over X) := Over.regular X
    overRelToBase (relComp R S) = relComp (overRelToBase R) (overRelToBase S) := by
  let _ : Regular (Over X) := Over.regular X
  rw [rel_eq_iff_relates]
  intro W x z
  rw [relates_relComp_iff]
  refine ⟨fun h ↦ ?_, fun ⟨E, e, he, y, hR, hS⟩ ↦ ?_⟩
  · obtain ⟨u, hu₁, hu₂⟩ := (relates_overRelToBase_iff (relComp R S) x z).mp h
    let W₀ : Over X := Over.mk (u ≫ (relComp R S : Over X).hom)
    have hx₀ : x ≫ A.hom = W₀.hom := by
      have hRS : (relComp R S : Over X).hom =
          ((relComp R S).arrow ≫ Limits.prod.fst).left ≫ A.hom :=
        (Over.w ((relComp R S).arrow ≫ Limits.prod.fst)).symm
      rw [← hu₁, assoc, ← hRS]; rfl
    have hz₀ : z ≫ A.hom = W₀.hom := by
      have hRS : (relComp R S : Over X).hom =
          ((relComp R S).arrow ≫ Limits.prod.snd).left ≫ A.hom :=
        (Over.w ((relComp R S).arrow ≫ Limits.prod.snd)).symm
      rw [← hu₂, assoc, ← hRS]; rfl
    let x₀ : W₀ ⟶ A := Over.homMk x hx₀
    let z₀ : W₀ ⟶ A := Over.homMk z hz₀
    have hcomp : Relates (relComp R S) x₀ z₀ := (relates_over_iff_overRelToBase _ x₀ z₀).mpr h
    obtain ⟨E, e, he, y, hR, hS⟩ := (relates_relComp_iff R S x₀ z₀).mp hcomp
    exact ⟨E.left, e.left, (Over.isRegularEpi_iff_left e).mp he, y.left,
      (relates_over_iff_overRelToBase R (e ≫ x₀) y).mp hR,
      (relates_over_iff_overRelToBase S y (e ≫ z₀)).mp hS⟩
  · obtain ⟨u, hu₁, hu₂⟩ := (relates_overRelToBase_iff R (e ≫ x) y).mp hR
    obtain ⟨v, hv₁, hv₂⟩ := (relates_overRelToBase_iff S y (e ≫ z)).mp hS
    have hxyA : (e ≫ x) ≫ A.hom = y ≫ A.hom := by
      have h₁ : (R : Over X).hom = (R.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
        (Over.w (R.arrow ≫ Limits.prod.fst)).symm
      have h₂ : (R : Over X).hom = (R.arrow ≫ Limits.prod.snd).left ≫ A.hom :=
        (Over.w (R.arrow ≫ Limits.prod.snd)).symm
      rw [← hu₁, assoc, ← h₁, h₂, ← assoc, hu₂]
    have hyzA : y ≫ A.hom = (e ≫ z) ≫ A.hom := by
      have h₁ : (S : Over X).hom = (S.arrow ≫ Limits.prod.fst).left ≫ A.hom :=
        (Over.w (S.arrow ≫ Limits.prod.fst)).symm
      have h₂ : (S : Over X).hom = (S.arrow ≫ Limits.prod.snd).left ≫ A.hom :=
        (Over.w (S.arrow ≫ Limits.prod.snd)).symm
      rw [← hv₁, assoc, ← h₁, h₂, ← assoc, hv₂]
    have : Epi e := he.getStruct.epi
    have hxzA : x ≫ A.hom = z ≫ A.hom := (cancel_epi e).mp (by
      simpa only [assoc] using hxyA.trans hyzA)
    let W₀ : Over X := Over.mk (x ≫ A.hom)
    let E₀ : Over X := Over.mk (e ≫ W₀.hom)
    let e₀ : E₀ ⟶ W₀ := Over.homMk e rfl
    have he₀ : IsRegularEpi e₀ := (Over.isRegularEpi_iff_left e₀).mpr he
    let x₀ : W₀ ⟶ A := Over.homMk x rfl
    let z₀ : W₀ ⟶ A := Over.homMk z hxzA.symm
    let y₀ : E₀ ⟶ A := Over.homMk y (by
      change y ≫ A.hom = e ≫ x ≫ A.hom
      rw [← assoc, hxyA])
    have hcomp : Relates (relComp R S) x₀ z₀ :=
      (relates_relComp_iff R S x₀ z₀).mpr ⟨E₀, e₀, he₀, y₀,
        (relates_over_iff_overRelToBase R (e₀ ≫ x₀) y₀).mpr hR,
        (relates_over_iff_overRelToBase S y₀ (e₀ ≫ z₀)).mpr hS⟩
    exact (relates_over_iff_overRelToBase (relComp R S) x₀ z₀).mp hcomp

private lemma overRelToBase_altRelComp {X : C} {A : Over X} (R S : Subobject (A ⨯ A)) (m : ℕ) :
    let _ : Regular (Over X) := Over.regular X
    overRelToBase (altRelComp R S m) = altRelComp (overRelToBase R) (overRelToBase S) m := by
  let _ : Regular (Over X) := Over.regular X
  induction m generalizing R S with
  | zero =>
      dsimp only
      rw [altRelComp_zero, altRelComp_zero, rel_eq_iff_relates]
      intro W x y
      rw [relates_diagRel_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨u, hu₁, hu₂⟩ := (relates_overRelToBase_iff (diagRel A) x y).mp h
        have hdiag : ((diagRel A).arrow ≫ Limits.prod.fst).left =
            ((diagRel A).arrow ≫ Limits.prod.snd).left := by
          have : Relates (diagRel A) ((diagRel A).arrow ≫ Limits.prod.fst)
              ((diagRel A).arrow ≫ Limits.prod.snd) :=
            (relates_iff_exists (diagRel A) _ _).mpr ⟨𝟙 _, id_comp _, id_comp _⟩
          exact congrArg Over.Hom.left ((relates_diagRel_iff _ _).mp this)
        rw [← hu₁, hdiag, hu₂]
      · subst h
        let W₀ : Over X := Over.mk (x ≫ A.hom)
        let x₀ : W₀ ⟶ A := Over.homMk x rfl
        exact (relates_over_iff_overRelToBase (diagRel A) x₀ x₀).mp
          ((relates_diagRel_iff x₀ x₀).mpr rfl)
  | succ k ih =>
      dsimp only
      rcases Nat.even_or_odd k with hk | hk
      · rw [altRelComp_succ_of_even R S hk, altRelComp_succ_of_even _ _ hk,
          overRelToBase_relComp, ih]
      · rw [altRelComp_succ_of_odd R S hk, altRelComp_succ_of_odd _ _ hk,
          overRelToBase_relComp, ih]

/-- If `C` is a Jónsson regular category of order `n`, then for every object `X : C`, the slice
category `Over X` (equipped with its canonical regular structure `Over.regular X`) is a Jónsson
regular category of order `n`. -/
theorem IsJonssonCategory.over (X : C) {n : ℕ} (hC : IsJonssonCategory C n) :
    @IsJonssonCategory (Over X) _ (Over.regular X) n := by
  let _ : Regular (Over X) := Over.regular X
  intro A R S T
  rw [← overRelToBase_le_iff, overRelToBase_inf, overRelToBase_relComp,
    overRelToBase_altRelComp, EqRel.inf_rel, EqRel.inf_rel, overRelToBase_inf, overRelToBase_inf]
  exact hC A.left (overEqRelToBase R) (overEqRelToBase S) (overEqRelToBase T)

end SliceStability

/-! ### Regularity and Jónsson stability for categories of points `PtCat X` -/

section PointsStability
variable {C : Type u} [Category.{v} C] [Regular C]

/-- In `PtCat X` over a regular category `C`, a morphism `f : P ⟶ Q` is a regular epimorphism if
and only if its underlying morphism `f.hom : P.obj ⟶ Q.obj` is a regular epimorphism in `C`. -/
theorem ptCat_isRegularEpi_iff_hom {X : C} {P Q : PtCat X} (f : P ⟶ Q) :
    IsRegularEpi f ↔ IsRegularEpi f.hom := by
  let e := Under.overInitialEquivPtCat X
  have he : IsRegularEpi f ↔ IsRegularEpi (e.inverse.map f) :=
    ⟨fun hf ↦ isRegularEpi_map_of_isEquivalence e.inverse f hf, fun hf ↦ by
      have h1 : IsRegularEpi (e.functor.map (e.inverse.map f)) :=
        isRegularEpi_map_of_isEquivalence e.functor (e.inverse.map f) hf
      let aiso : Arrow.mk (e.functor.map (e.inverse.map f)) ≅ Arrow.mk f :=
        Arrow.isoMk (e.counitIso.app P) (e.counitIso.app Q) (e.counitIso.hom.naturality f).symm
      exact ⟨⟨RegularEpi.ofArrowIso aiso h1.getStruct⟩⟩⟩
  rw [he, Over.isRegularEpi_iff_left, Under.isRegularEpi_iff]
  rfl

/-- Every category of points `PtCat X` over a regular category `C` is a regular category. -/
theorem ptCat_regular (X : C) : Regular (PtCat X) where
  hasCoequalizer_of_isKernelPair {_ _ _ f g₁ g₂} hkp := by
    let e := Under.overInitialEquivPtCat X
    let _ : Regular (Over (Under.mk (𝟙 X))) := Over.regular (Under.mk (𝟙 X))
    have hkp' := hkp.map e.inverse
    have hcoeq : HasCoequalizer (e.inverse.map g₁) (e.inverse.map g₂) :=
      Regular.hasCoequalizer_of_isKernelPair hkp'
    have hcolim_comp :
        HasColimit (parallelPair (e.inverse.map g₁) (e.inverse.map g₂) ⋙ e.functor) :=
      inferInstance
    have hiso : parallelPair (e.inverse.map g₁) (e.inverse.map g₂) ⋙ e.functor ≅
        parallelPair g₁ g₂ :=
      parallelPair.ext (e.counitIso.app _) (e.counitIso.app _)
        (e.counitIso.hom.naturality g₁) (e.counitIso.hom.naturality g₂)
    exact hasColimit_of_iso hiso.symm
  regularEpiIsStableUnderBaseChange := ⟨fun {_ _ _ _ _ f _ b} hpb hreg ↦ by
    rw [MorphismProperty.regularEpi_iff, ptCat_isRegularEpi_iff_hom] at hreg ⊢
    let e := Under.overInitialEquivPtCat X
    have hpb' : IsPullback (e.inverse.map _).left.right (e.inverse.map _).left.right
        f.hom (e.inverse.map _).left.right :=
      ((hpb.map e.inverse).map (Over.forget (Under.mk (𝟙 X)))).map (Under.forget X)
    exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback hpb' hreg⟩

/-- If `C` is a Jónsson regular category of order `n`, then for every object `X : C`, the category
of points `PtCat X` (equipped with its canonical regular structure `ptCat_regular X`) is a Jónsson
regular category of order `n`. -/
theorem IsJonssonCategory.ptCat (X : C) {n : ℕ} (hC : IsJonssonCategory C n) :
    @IsJonssonCategory (PtCat X) _ (ptCat_regular X) n := by
  let _ : Regular (Over (Under.mk (𝟙 X))) := Over.regular (Under.mk (𝟙 X))
  let _ : Regular (PtCat X) := ptCat_regular X
  exact (isJonssonCategory_iff_of_equivalence (Under.overInitialEquivPtCat X) n).mp
    ((hC.under X).over (Under.mk (𝟙 X)))

end PointsStability

/-! ### Non-degenerate stability witnesses on `(Type u)ᵒᵖ` -/

section StabilityWitnesses

/-- Joint non-degenerate instantiation of all four Subsection 3.2 stability theorems on `(Type u)ᵒᵖ`
at Jónsson order `n = 1` (hence all `1 ≤ n`): for `X = Opposite.op (ULift Bool)`, the functor
category `Discrete Bool ⥤ (Type u)ᵒᵖ`, the coslice category `Under X`, the slice category
`Over X`, and the category of points `PtCat X` are all regular Jónsson categories of order `1`. -/
theorem exists_isJonssonCategory_stability_witnesses_type_op :
    let X : (Type u)ᵒᵖ := Opposite.op (ULift.{u} Bool)
    ∃ (hReg : Regular (Type u)ᵒᵖ),
      @IsJonssonCategory (Discrete Bool ⥤ (Type u)ᵒᵖ) _
          (@InternalRelation.instRegularFunctor (Type u)ᵒᵖ _ (Discrete Bool) _ hReg) 1 ∧
        @IsJonssonCategory (Under X) _ (@Under.instRegular (Type u)ᵒᵖ _ hReg X) 1 ∧
        @IsJonssonCategory (Over X) _ (@Over.regular (Type u)ᵒᵖ _ hReg X) 1 ∧
        @IsJonssonCategory (PtCat X) _ (@ptCat_regular (Type u)ᵒᵖ _ hReg X) 1 := by
  obtain ⟨hReg, hJ, _, _⟩ := exists_regular_isJonssonCategory_one_not_zero_type_op.{u}
  let _ : Regular (Type u)ᵒᵖ := hReg
  have hJ1 : IsJonssonCategory (Type u)ᵒᵖ 1 := hJ le_rfl
  exact ⟨hReg, hJ1.functorCategory (Discrete Bool),
    hJ1.under (Opposite.op (ULift.{u} Bool)),
    hJ1.over (Opposite.op (ULift.{u} Bool)),
    hJ1.ptCat (Opposite.op (ULift.{u} Bool))⟩

end StabilityWitnesses

end Papers.arxiv_2401_05325
