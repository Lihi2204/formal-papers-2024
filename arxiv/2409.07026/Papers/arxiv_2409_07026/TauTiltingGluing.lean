module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongduo Wang, Hongyang Luo, Yu-Zhe Liu,
   Jian He, Dejun Wu, "Wakamatsu tilting subcategories and weak support tau-tilting
   subcategories in recollements", arXiv:2409.07026, https://arxiv.org/abs/2409.07026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Abelian.Recollement.Basic
public import PaperLib.CategoryTheory.Abelian.TauTilting

import PaperLib.CategoryTheory.Abelian.Recollement.Ext
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Adjunction.Additive

/-!
# Gluing Weak Support $\tau$-Tilting Subcategories in Abelian Recollements

This module formalizes Section 4 ("Gluing weak support $\tau$-tilting subcategories") of
Wang–Luo–Liu–He–Wu, *Wakamatsu tilting subcategories and weak support tau-tilting subcategories
in recollements* (`arXiv:2409.07026`), building on `CategoryTheory.Abelian.Recollement` and
`CategoryTheory.Abelian.IsWeakSupportTauTilting`.

## Main declarations

* `Papers.arxiv_2409_07026.isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar`:
  gluing weak support $\tau$-tilting subcategories from $\mathcal{A}$ and $\mathcal{C}$ to
  $\mathcal{B}$ along a good abelian recollement $(\mathcal{A}, \mathcal{B}, \mathcal{C})$.
* `Papers.arxiv_2409_07026.isWeakSupportTauTilting_map_of_adjointTriple_left`,
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_strictMap_of_adjointTriple_left`,
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_map_of_adjointTriple_mid`,
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_strictMap_of_adjointTriple_mid`:
  transfer of weak support $\tau$-tilting subcategories along exact adjoint triples $(f, g, h)$
  when either $g$ or $f$ is fully faithful.
* `Papers.arxiv_2409_07026.isWeakSupportTauTilting_map_iStar_and_jStar`,
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_strictMap_iStar_and_jStar`:
  converse gluing from $\mathcal{B}$ to $\mathcal{A}$ and $\mathcal{C}$ in a good recollement
  under stability of $\mathcal{Y}$ under $i_* i^*$ and $j_* j^*$.

## Source correspondence

Corresponds to Section 4 ("Gluing weak support $\tau$-tilting subcategories") of
`arXiv:2409.07026`:

* Definition `\label{support}`: `CategoryTheory.Abelian.IsWeakSupportTauTilting`,
  `CategoryTheory.Abelian.IsSupportTauTilting`, `CategoryTheory.ObjectProperty.fac`, and
  `CategoryTheory.ObjectProperty.IsLeftApproximation` (reused from
  `PaperLib.CategoryTheory.Abelian.TauTilting` and
  `PaperLib.CategoryTheory.ObjectProperty.Approximation`).
* Theorem `\label{main3}`:
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar`
  (proved without requiring enough projectives or injectives).
* Lemma `\label{vv}`:
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_map_of_adjointTriple_left` and
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_map_of_adjointTriple_mid` (together with their
  `ObjectProperty.strictMap` variants).
* Theorem `\label{main4}`:
  `Papers.arxiv_2409_07026.isWeakSupportTauTilting_map_iStar_and_jStar` (together with its
  `ObjectProperty.strictMap` variant).

## Formalization Notes

None (in Section 4 statements; the proof of `\label{main3}` uses `Ext^1`-adjunction transfer for
arbitrary abelian categories with `Ext` groups without needing enough projectives, and the proof
of `IsLeftApproximation` in `\label{main3}` factors morphisms via `Adjunction.homEquiv` directly
on `Z` without assuming `Z'` or `Z''` contain zero objects).
-/

@[expose] public section

namespace Papers.arxiv_2409_07026

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Category CategoryTheory.Limits
  ZeroObject TauCeti

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

universe w w₁ w₂ w₃ wA wB v v' v₁ v₂ v₃ vA vB u u' u₁ u₂ u₃ uA uB

/-! ### Internal exactness and biproduct helpers -/

section Helpers

private noncomputable def biprodZeroLeftIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {X Y : C} (hX : IsZero X) : X ⊞ Y ≅ Y where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    rw [← biprod.total, hX.eq_of_tgt biprod.fst 0, zero_comp, zero_add]
  inv_hom_id := biprod.inr_snd

private noncomputable def biprodZeroRightIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {X Y : C} (hY : IsZero Y) : X ⊞ Y ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    rw [← biprod.total, hY.eq_of_tgt biprod.snd 0, zero_comp, add_zero]
  inv_hom_id := biprod.inl_fst

private noncomputable def mapBiprodIso {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive] (X Y : C) :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by ext <;> simp [← F.map_comp]

private lemma exact_and_epi_map_of_preservesFiniteColimits
    {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type u'} [Category.{v'} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {hz : f ≫ g = 0}
    (hEx : (ShortComplex.mk f g hz).Exact) (hg : Epi g) :
    (ShortComplex.mk (F.map f) (F.map g) (by rw [← F.map_comp, hz, F.map_zero])).Exact ∧
      Epi (F.map g) := by
  have hcol := (((ShortComplex.mk f g hz).map F).exact_and_epi_g_iff_g_is_cokernel).mpr
    ⟨CokernelCofork.mapIsColimit _ hEx.gIsCokernel F⟩
  refine ⟨ShortComplex.exact_of_iso ?_ hcol.1, hcol.2⟩
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((id_comp _).trans (comp_id _).symm) ((id_comp _).trans (comp_id _).symm)

private lemma exact_biprod_of_exact_of_epi {C : Type u} [Category.{v} C] [Abelian C]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C}
    {f₁ : X₁ ⟶ Y₁} {g₁ : Y₁ ⟶ Z₁} {hz₁ : f₁ ≫ g₁ = 0}
    {f₂ : X₂ ⟶ Y₂} {g₂ : Y₂ ⟶ Z₂} {hz₂ : f₂ ≫ g₂ = 0}
    (hEx₁ : (ShortComplex.mk f₁ g₁ hz₁).Exact) [Epi g₁]
    (hEx₂ : (ShortComplex.mk f₂ g₂ hz₂).Exact) [Epi g₂] :
    (ShortComplex.mk (biprod.map f₁ f₂) (biprod.map g₁ g₂)
      (by ext <;> simp [hz₁, hz₂])).Exact := by
  have hzero : biprod.map f₁ f₂ ≫ biprod.map g₁ g₂ = 0 := by ext <;> simp [hz₁, hz₂]
  have hCok : IsColimit (CokernelCofork.ofπ (f := biprod.map f₁ f₂) (biprod.map g₁ g₂) hzero) := by
    refine CokernelCofork.IsColimit.ofπ' _ _ fun {W} k hk ↦ ?_
    have hk₁ : f₁ ≫ (biprod.inl ≫ k) = 0 := by
      rw [← Category.assoc, ← biprod.inl_map f₁ f₂, Category.assoc, hk, comp_zero]
    have hk₂ : f₂ ≫ (biprod.inr ≫ k) = 0 := by
      rw [← Category.assoc, ← biprod.inr_map f₁ f₂, Category.assoc, hk, comp_zero]
    refine ⟨biprod.desc (hEx₁.desc (biprod.inl ≫ k) hk₁) (hEx₂.desc (biprod.inr ≫ k) hk₂), ?_⟩
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, hEx₁.g_desc]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, hEx₂.g_desc]
  exact ((ShortComplex.mk (biprod.map f₁ f₂) (biprod.map g₁ g₂)
    hzero).exact_and_epi_g_iff_g_is_cokernel).mpr ⟨hCok⟩ |>.1

private lemma isExtOrthogonal_one_of_shortExact_left
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {S : ShortComplex C} (hS : S.ShortExact) {L : C}
    (h₁ : IsExtOrthogonal.{w} S.X₁ L 1) (h₃ : IsExtOrthogonal.{w} S.X₃ L 1) :
    IsExtOrthogonal.{w} S.X₂ L 1 := by
  intro e
  obtain ⟨e₃, rfl⟩ := Ext.contravariant_sequence_exact₂ hS L e (h₁ _)
  rw [h₃ e₃, Ext.comp_zero]

private lemma isExtOrthogonal_one_of_shortExact_right
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {X : C} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : IsExtOrthogonal.{w} X S.X₁ 1) (h₃ : IsExtOrthogonal.{w} X S.X₃ 1) :
    IsExtOrthogonal.{w} X S.X₂ 1 := by
  intro e
  obtain ⟨e₁, rfl⟩ := Ext.covariant_sequence_exact₂ X hS e (h₃ _)
  rw [h₁ e₁, Ext.zero_comp]

end Helpers

/-! ### Theorem 4.2: Gluing weak support $\tau$-tilting subcategories in a good recollement -/

section GluingTheorem

private lemma mem_recollement_glued_biprod
    {A : Type u₁} [Category.{v₁} A] [Abelian A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C]
    (R : Recollement A B C) [R.IsGood]
    {Z' : ObjectProperty A} {Z'' : ObjectProperty C}
    [Z'.IsClosedUnderIsomorphisms] [Z''.IsClosedUnderIsomorphisms]
    {Z₀ : A} {Y₀ : C} (hZ₀ : Z' Z₀) (hY₀ : Z'' Y₀) :
    (Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar)
      (R.jShriek.obj Y₀ ⊞ R.iLowerStar.obj Z₀) := by
  constructor
  · rw [ObjectProperty.prop_inverseImage_iff]
    have eI : R.iShriek.obj (R.jShriek.obj Y₀ ⊞ R.iLowerStar.obj Z₀) ≅ Z₀ :=
      mapBiprodIso R.iShriek (R.jShriek.obj Y₀) (R.iLowerStar.obj Z₀) ≪≫
        biprodZeroLeftIso (R.isZero_iShriek_jShriek Y₀) ≪≫
          (R.idIsoILowerStarCompIShriek.app Z₀).symm
    exact Z'.prop_of_iso eI.symm hZ₀
  · rw [ObjectProperty.prop_inverseImage_iff]
    have eJ : R.jStar.obj (R.jShriek.obj Y₀ ⊞ R.iLowerStar.obj Z₀) ≅ Y₀ :=
      mapBiprodIso R.jStar (R.jShriek.obj Y₀) (R.iLowerStar.obj Z₀) ≪≫
        biprodZeroRightIso (R.isZero_jStar_iLowerStar Z₀) ≪≫
          (R.idIsoJShriekCompJStar.app Y₀).symm
    exact Z''.prop_of_iso eJ.symm hY₀

/-- **Gluing theorem for weak support $\tau$-tilting subcategories**: if `(A, B, C)` is a good
recollement of abelian categories and `Z'` and `Z''` are isomorphism-closed weak support
$\tau$-tilting subcategories of `A` and `C` respectively, then
`Z := { Z ∈ B | i^!(Z) ∈ Z' ∧ j^*(Z) ∈ Z'' }` is a weak support $\tau$-tilting subcategory of
`B`. -/
theorem isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C]
    (R : Recollement A B C) [R.IsGood]
    (Z' : ObjectProperty A) (Z'' : ObjectProperty C)
    [Z'.IsClosedUnderIsomorphisms] [Z''.IsClosedUnderIsomorphisms]
    (hZ' : IsWeakSupportTauTilting.{w₁} Z')
    (hZ'' : IsWeakSupportTauTilting.{w₃} Z'') :
    IsWeakSupportTauTilting.{w₂} (Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar) := by
  let Z : ObjectProperty B := Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar
  rw [isWeakSupportTauTilting_iff]
  refine ⟨fun S hS ↦ ?_, fun P hP ↦ ?_⟩
  · rw [ObjectProperty.extLeftOrthogonal_iff]
    intro L hL
    obtain ⟨M₁, hM₁, p, hp⟩ := (Z.fac_iff L).mp hL
    have hFacI : Z'.fac (R.iShriek.obj L) :=
      ⟨R.iShriek.obj M₁, hM₁.1, R.iShriek.map p, inferInstance⟩
    have hFacJ : Z''.fac (R.jStar.obj L) :=
      ⟨R.jStar.obj M₁, hM₁.2, R.jStar.map p, inferInstance⟩
    have hExtI : IsExtOrthogonal.{w₂} (R.iLowerStar.obj (R.iShriek.obj S)) L 1 := by
      rw [R.isExtOrthogonal_iLowerStar_iff]
      exact fun e ↦ hZ'.ext_one_fac_eq_zero hS.1 hFacI e
    have hExtJI : IsExtOrthogonal.{w₂}
        (R.jLowerStar.obj (R.jStar.obj S)) (R.iLowerStar.obj (R.iShriek.obj L)) 1 :=
      R.isExtOrthogonal_jLowerStar_iLowerStar (R.jStar.obj S) (R.iShriek.obj L) 1
    have hExtJJ : IsExtOrthogonal.{w₂}
        (R.jLowerStar.obj (R.jStar.obj S)) (R.jLowerStar.obj (R.jStar.obj L)) 1 := fun e ↦ by
      apply (R.extEquivJLowerStarSelf (R.jStar.obj S) (R.jStar.obj L) 1).injective
      rw [map_zero]
      exact hZ''.ext_one_fac_eq_zero hS.2 hFacJ _
    have hExtJ : IsExtOrthogonal.{w₂} (R.jLowerStar.obj (R.jStar.obj S)) L 1 :=
      isExtOrthogonal_one_of_shortExact_right (R.shortExact_iShriek_jStar L) hExtJI hExtJJ
    exact isExtOrthogonal_one_of_shortExact_left (R.shortExact_iShriek_jStar S) hExtI hExtJ
  · have hProjI : Projective (R.iStar.obj P) := R.iStar.projective_obj_of_projective hP
    have hProjJ : Projective (R.jStar.obj P) := R.jStar.projective_obj_of_projective hP
    obtain ⟨Z₀, Z₁, m, d₀, hzd, hZ₀, hZ₁, hExI, hd₀, hm⟩ :=
      hZ'.exists_exact_of_projective (R.iStar.obj P)
    obtain ⟨Y₀, Y₁, n, q₀, hzq, hY₀, hY₁, hExJ, hq₀, hn⟩ :=
      hZ''.exists_exact_of_projective (R.jStar.obj P)
    obtain ⟨hExIMap, hEpiIMap⟩ :=
      exact_and_epi_map_of_preservesFiniteColimits R.iLowerStar hExI hd₀
    obtain ⟨hExJMap, hEpiJMap⟩ :=
      exact_and_epi_map_of_preservesFiniteColimits R.jShriek hExJ hq₀
    let fIso : P ≅ R.jShriek.obj (R.jStar.obj P) ⊞ R.iLowerStar.obj (R.iStar.obj P) :=
      (R.biprodJShriekIStarIso P).symm
    let M₀ : B := R.jShriek.obj Y₀ ⊞ R.iLowerStar.obj Z₀
    let M₁ : B := R.jShriek.obj Y₁ ⊞ R.iLowerStar.obj Z₁
    let midMap : R.jShriek.obj (R.jStar.obj P) ⊞ R.iLowerStar.obj (R.iStar.obj P) ⟶ M₀ :=
      biprod.map (R.jShriek.map n) (R.iLowerStar.map m)
    let m' : P ⟶ M₀ := fIso.hom ≫ midMap
    let q' : M₀ ⟶ M₁ := biprod.map (R.jShriek.map q₀) (R.iLowerStar.map d₀)
    have hmidz : midMap ≫ q' = 0 := by
      dsimp [midMap, q']
      ext <;> simp [← R.jShriek.map_comp, ← R.iLowerStar.map_comp, hzq, hzd]
    have hz' : m' ≫ q' = 0 := by
      dsimp [m']
      rw [Category.assoc, hmidz, comp_zero]
    have hM₀ : Z M₀ := mem_recollement_glued_biprod R hZ₀ hY₀
    have hM₁ : Z M₁ := mem_recollement_glued_biprod R hZ₁ hY₁
    have hExMid : (ShortComplex.mk midMap q' hmidz).Exact :=
      exact_biprod_of_exact_of_epi hExJMap hExIMap
    have hEx' : (ShortComplex.mk m' q' hz').Exact := by
      refine ShortComplex.exact_of_iso ?_ hExMid
      exact ShortComplex.isoMk fIso.symm (Iso.refl M₀) (Iso.refl M₁)
        (by dsimp [m']; simp)
        ((id_comp q').trans (comp_id q').symm)
    have hq' : Epi q' := by dsimp [q']; infer_instance
    refine ⟨M₀, M₁, m', q', hz', hM₀, hM₁, hEx', hq', hM₀, fun B' hB' g ↦ ?_⟩
    obtain ⟨h₁, hh₁⟩ := hn.exists_comp_eq hB'.2
      (R.adjJShriekJStar.homEquiv (R.jStar.obj P) B' (biprod.inl ≫ fIso.inv ≫ g))
    obtain ⟨h₂, hh₂⟩ := hm.exists_comp_eq hB'.1
      (R.adjILowerStarIShriek.homEquiv (R.iStar.obj P) B' (biprod.inr ≫ fIso.inv ≫ g))
    let k₁ : R.jShriek.obj Y₀ ⟶ B' := (R.adjJShriekJStar.homEquiv Y₀ B').symm h₁
    let k₂ : R.iLowerStar.obj Z₀ ⟶ B' := (R.adjILowerStarIShriek.homEquiv Z₀ B').symm h₂
    have hk₁ : R.jShriek.map n ≫ k₁ = biprod.inl ≫ fIso.inv ≫ g := by
      dsimp [k₁]
      rw [← R.adjJShriekJStar.homEquiv_naturality_left_symm, hh₁, Equiv.symm_apply_apply]
    have hk₂ : R.iLowerStar.map m ≫ k₂ = biprod.inr ≫ fIso.inv ≫ g := by
      dsimp [k₂]
      rw [← R.adjILowerStarIShriek.homEquiv_naturality_left_symm, hh₂, Equiv.symm_apply_apply]
    refine ⟨biprod.desc k₁ k₂, ?_⟩
    have hmid : midMap ≫ biprod.desc k₁ k₂ = fIso.inv ≫ g := by
      apply biprod.hom_ext'
      · dsimp [midMap]
        rw [biprod.inl_map_assoc, biprod.inl_desc, hk₁]
      · dsimp [midMap]
        rw [biprod.inr_map_assoc, biprod.inr_desc, hk₂]
    dsimp [m']
    rw [Category.assoc, hmid, fIso.hom_inv_id_assoc]

end GluingTheorem

/-! ### Lemma 4.3: Transfer of weak support $\tau$-tilting subcategories along adjoint triples -/

section AdjointTriple

/-- **Transfer along an exact adjoint triple (1)**: given an adjoint triple `f ⊣ g ⊣ h`
(`f : B ⥤ A`, `g : A ⥤ B`, `h : B ⥤ A`) of exact functors between abelian categories with `Ext`
groups, if `g` is fully faithful and `Y` is a weak support $\tau$-tilting subcategory of `B`
satisfying `g(f(Y)) ⊆ Y`, then `Y.map f` is a weak support $\tau$-tilting subcategory of `A`. -/
theorem isWeakSupportTauTilting_map_of_adjointTriple_left
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasExt.{wB} B]
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasExt.{wA} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [PreservesFiniteLimits f] [PreservesFiniteColimits h]
    [g.Full] [g.Faithful]
    (Y : ObjectProperty B) (hY : IsWeakSupportTauTilting.{wB} Y)
    (hGF : ∀ y : B, Y y → Y (g.obj (f.obj y))) :
    IsWeakSupportTauTilting.{wA} (Y.map f) := by
  have hLeftF : f.IsLeftAdjoint := adj₁.isLeftAdjoint
  have hRightG : g.IsRightAdjoint := adj₁.isRightAdjoint
  have hLeftG : g.IsLeftAdjoint := adj₂.isLeftAdjoint
  have hRightH : h.IsRightAdjoint := adj₂.isRightAdjoint
  have hAddF : f.Additive := adj₁.left_adjoint_additive
  have hAddG : g.Additive := Functor.additive_of_isRightAdjoint g
  have hColimF : PreservesFiniteColimits f :=
    have := adj₁.leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} f
  have hLimG : PreservesFiniteLimits g :=
    have := adj₁.rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} g
  have hColimG : PreservesFiniteColimits g :=
    have := adj₂.leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} g
  have hPresProjG : g.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj₂
  have hIsoCounit : IsIso adj₁.counit :=
    Adjunction.counit_isIso_of_R_fully_faithful adj₁
  rw [isWeakSupportTauTilting_iff]
  refine ⟨fun X hX ↦ ?_, fun P hP ↦ ?_⟩
  · rw [ObjectProperty.extLeftOrthogonal_iff]
    intro K hK e
    obtain ⟨M₂, hM₂, ⟨eX⟩⟩ := (Y.prop_map_iff f X).mp hX
    obtain ⟨Z, hZ, p, hp⟩ := ((Y.map f).fac_iff K).mp hK
    obtain ⟨M₁, hM₁, ⟨eZ⟩⟩ := (Y.prop_map_iff f Z).mp hZ
    have hEpiGP : Epi (g.map (eZ.hom ≫ p)) := inferInstance
    have hFacGK : Y.fac (g.obj K) :=
      ⟨g.obj (f.obj M₁), hGF M₁ hM₁, g.map (eZ.hom ≫ p), hEpiGP⟩
    apply ext_eq_zero_of_iso eX.symm
    intro e'
    exact (adj₁.isExtOrthogonal_iff M₂ K 1).mpr
      (fun e'' ↦ hY.ext_one_fac_eq_zero hM₂ hFacGK e'') e'
  · have hProjGP : Projective (g.obj P) := g.projective_obj_of_projective hP
    obtain ⟨X₀, X₁, m, q, hz, hX₀, hX₁, hEx, hq, hm⟩ :=
      hY.exists_exact_of_projective (g.obj P)
    obtain ⟨hExMap, hEpiMap⟩ := exact_and_epi_map_of_preservesFiniteColimits f hEx hq
    let t : P ≅ f.obj (g.obj P) := (asIso (adj₁.counit.app P)).symm
    let m' : P ⟶ f.obj X₀ := t.hom ≫ f.map m
    let q' : f.obj X₀ ⟶ f.obj X₁ := f.map q
    have hz' : m' ≫ q' = 0 := by
      dsimp [m', q']
      rw [Category.assoc, ← f.map_comp, hz, f.map_zero, comp_zero]
    have hEx' : (ShortComplex.mk m' q' hz').Exact := by
      refine ShortComplex.exact_of_iso ?_ hExMap
      exact ShortComplex.isoMk t.symm (Iso.refl _) (Iso.refl _)
        (by dsimp [m']; simp)
        ((id_comp q').trans (comp_id q').symm)
    refine ⟨f.obj X₀, f.obj X₁, m', q', hz',
      Y.prop_map_obj f hX₀, Y.prop_map_obj f hX₁, hEx', hEpiMap,
      Y.prop_map_obj f hX₀, fun W hW φ ↦ ?_⟩
    obtain ⟨y, hy, ⟨eW⟩⟩ := (Y.prop_map_iff f W).mp hW
    obtain ⟨k, hk⟩ := hm.exists_comp_eq (hGF y hy)
      (adj₁.homEquiv (g.obj P) (f.obj y) (t.inv ≫ φ ≫ eW.inv))
    refine ⟨(adj₁.homEquiv X₀ (f.obj y)).symm k ≫ eW.hom, ?_⟩
    have hfac : f.map m ≫ (adj₁.homEquiv X₀ (f.obj y)).symm k = t.inv ≫ φ ≫ eW.inv := by
      rw [← adj₁.homEquiv_naturality_left_symm, hk, Equiv.symm_apply_apply]
    dsimp [m']
    rw [Category.assoc, reassoc_of% hfac, t.hom_inv_id_assoc, eW.inv_hom_id, comp_id]

/-- Strict-image corollary of `isWeakSupportTauTilting_map_of_adjointTriple_left`:
`Y.strictMap f` is weak support $\tau$-tilting in `A`. -/
theorem isWeakSupportTauTilting_strictMap_of_adjointTriple_left
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasExt.{wB} B]
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasExt.{wA} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [PreservesFiniteLimits f] [PreservesFiniteColimits h]
    [g.Full] [g.Faithful]
    (Y : ObjectProperty B) (hY : IsWeakSupportTauTilting.{wB} Y)
    (hGF : ∀ y : B, Y y → Y (g.obj (f.obj y))) :
    IsWeakSupportTauTilting.{wA} (Y.strictMap f) := by
  rw [← isWeakSupportTauTilting_isoClosure_iff, ObjectProperty.isoClosure_strictMap]
  exact isWeakSupportTauTilting_map_of_adjointTriple_left adj₁ adj₂ Y hY hGF

/-- **Transfer along an exact adjoint triple (2)**: given an adjoint triple `f ⊣ g ⊣ h`
(`f : B ⥤ A`, `g : A ⥤ B`, `h : B ⥤ A`) between abelian categories with `Ext` groups, if `h`
preserves finite colimits, `f` is fully faithful, and `Y` is a weak support $\tau$-tilting
subcategory of `A` satisfying `h(g(Y)) ⊆ Y`, then `Y.map g` is a weak support $\tau$-tilting
subcategory of `B`. -/
theorem isWeakSupportTauTilting_map_of_adjointTriple_mid
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasExt.{wB} B]
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasExt.{wA} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [PreservesFiniteColimits h]
    [f.Full] [f.Faithful]
    (Y : ObjectProperty A) (hY : IsWeakSupportTauTilting.{wA} Y)
    (hHG : ∀ y : A, Y y → Y (h.obj (g.obj y))) :
    IsWeakSupportTauTilting.{wB} (Y.map g) := by
  have hLeftF : f.IsLeftAdjoint := adj₁.isLeftAdjoint
  have hRightG : g.IsRightAdjoint := adj₁.isRightAdjoint
  have hLeftG : g.IsLeftAdjoint := adj₂.isLeftAdjoint
  have hRightH : h.IsRightAdjoint := adj₂.isRightAdjoint
  have hAddG : g.Additive := Functor.additive_of_isRightAdjoint g
  have hAddH : h.Additive := Functor.additive_of_isRightAdjoint h
  have hLimG : PreservesFiniteLimits g :=
    have := adj₁.rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} g
  have hColimG : PreservesFiniteColimits g :=
    have := adj₂.leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} g
  have hLimH : PreservesFiniteLimits h :=
    have := adj₂.rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} h
  have hPresProjF : f.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj₁
  have hIsoUnit : IsIso adj₁.unit :=
    Adjunction.unit_isIso_of_L_fully_faithful adj₁
  rw [isWeakSupportTauTilting_iff]
  refine ⟨fun X hX ↦ ?_, fun P hP ↦ ?_⟩
  · rw [ObjectProperty.extLeftOrthogonal_iff]
    intro K hK e
    obtain ⟨M₂, hM₂, ⟨eX⟩⟩ := (Y.prop_map_iff g X).mp hX
    obtain ⟨Z, hZ, p, hp⟩ := ((Y.map g).fac_iff K).mp hK
    obtain ⟨M₁, hM₁, ⟨eZ⟩⟩ := (Y.prop_map_iff g Z).mp hZ
    have hEpiHP : Epi (h.map (eZ.hom ≫ p)) := inferInstance
    have hFacHK : Y.fac (h.obj K) :=
      ⟨h.obj (g.obj M₁), hHG M₁ hM₁, h.map (eZ.hom ≫ p), hEpiHP⟩
    apply ext_eq_zero_of_iso eX.symm
    intro e'
    exact (adj₂.isExtOrthogonal_iff M₂ K 1).mpr
      (fun e'' ↦ hY.ext_one_fac_eq_zero hM₂ hFacHK e'') e'
  · have hProjFP : Projective (f.obj P) := f.projective_obj_of_projective hP
    obtain ⟨X₀, X₁, m, q, hz, hX₀, hX₁, hEx, hq, hm⟩ :=
      hY.exists_exact_of_projective (f.obj P)
    obtain ⟨hExMap, hEpiMap⟩ := exact_and_epi_map_of_preservesFiniteColimits g hEx hq
    let t : P ≅ g.obj (f.obj P) := asIso (adj₁.unit.app P)
    let m' : P ⟶ g.obj X₀ := t.hom ≫ g.map m
    let q' : g.obj X₀ ⟶ g.obj X₁ := g.map q
    have hz' : m' ≫ q' = 0 := by
      dsimp [m', q']
      rw [Category.assoc, ← g.map_comp, hz, g.map_zero, comp_zero]
    have hEx' : (ShortComplex.mk m' q' hz').Exact := by
      refine ShortComplex.exact_of_iso ?_ hExMap
      exact ShortComplex.isoMk t.symm (Iso.refl _) (Iso.refl _)
        (by dsimp [m']; simp)
        ((id_comp q').trans (comp_id q').symm)
    refine ⟨g.obj X₀, g.obj X₁, m', q', hz',
      Y.prop_map_obj g hX₀, Y.prop_map_obj g hX₁, hEx', hEpiMap,
      Y.prop_map_obj g hX₀, fun W hW φ ↦ ?_⟩
    obtain ⟨y, hy, ⟨eW⟩⟩ := (Y.prop_map_iff g W).mp hW
    obtain ⟨k, hk⟩ := hm.exists_comp_eq (hHG y hy)
      (adj₂.homEquiv (f.obj P) (g.obj y) (t.inv ≫ φ ≫ eW.inv))
    refine ⟨(adj₂.homEquiv X₀ (g.obj y)).symm k ≫ eW.hom, ?_⟩
    have hfac : g.map m ≫ (adj₂.homEquiv X₀ (g.obj y)).symm k = t.inv ≫ φ ≫ eW.inv := by
      rw [← adj₂.homEquiv_naturality_left_symm, hk, Equiv.symm_apply_apply]
    dsimp [m']
    rw [Category.assoc, reassoc_of% hfac, t.hom_inv_id_assoc, eW.inv_hom_id, comp_id]

/-- Strict-image corollary of `isWeakSupportTauTilting_map_of_adjointTriple_mid`:
`Y.strictMap g` is weak support $\tau$-tilting in `B`. -/
theorem isWeakSupportTauTilting_strictMap_of_adjointTriple_mid
    {B : Type uB} [Category.{vB} B] [Abelian B] [HasExt.{wB} B]
    {A : Type uA} [Category.{vA} A] [Abelian A] [HasExt.{wA} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [PreservesFiniteColimits h]
    [f.Full] [f.Faithful]
    (Y : ObjectProperty A) (hY : IsWeakSupportTauTilting.{wA} Y)
    (hHG : ∀ y : A, Y y → Y (h.obj (g.obj y))) :
    IsWeakSupportTauTilting.{wB} (Y.strictMap g) := by
  rw [← isWeakSupportTauTilting_isoClosure_iff, ObjectProperty.isoClosure_strictMap]
  exact isWeakSupportTauTilting_map_of_adjointTriple_mid adj₁ adj₂ Y hY hHG

end AdjointTriple

/-! ### Theorem 4.4: Converse gluing of weak support $\tau$-tilting subcategories -/

section ConverseGluing

/-- **Converse gluing theorem for weak support $\tau$-tilting subcategories**: if `(A, B, C)` is
a good recollement of abelian categories and `Y` is a weak support $\tau$-tilting subcategory of
`B` such that `i_* i^*(Y) ⊆ Y` and `j_* j^*(Y) ⊆ Y`, then `Y.map R.iStar` and `Y.map R.jStar`
are weak support $\tau$-tilting subcategories of `A` and `C`, respectively. -/
theorem isWeakSupportTauTilting_map_iStar_and_jStar
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C]
    (R : Recollement A B C) [R.IsGood]
    (Y : ObjectProperty B) (hY : IsWeakSupportTauTilting.{w₂} Y)
    (hI : ∀ y : B, Y y → Y (R.iLowerStar.obj (R.iStar.obj y)))
    (hJ : ∀ y : B, Y y → Y (R.jLowerStar.obj (R.jStar.obj y))) :
    IsWeakSupportTauTilting.{w₁} (Y.map R.iStar) ∧
      IsWeakSupportTauTilting.{w₃} (Y.map R.jStar) :=
  ⟨isWeakSupportTauTilting_map_of_adjointTriple_left
      R.adjIStarILowerStar R.adjILowerStarIShriek Y hY hI,
   isWeakSupportTauTilting_map_of_adjointTriple_mid
      R.adjJShriekJStar R.adjJStarJLowerStar Y hY hJ⟩

/-- Strict-image corollary of `isWeakSupportTauTilting_map_iStar_and_jStar`:
`Y.strictMap R.iStar` and `Y.strictMap R.jStar` are weak support $\tau$-tilting subcategories
of `A` and `C`, respectively. -/
theorem isWeakSupportTauTilting_strictMap_iStar_and_jStar
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C]
    (R : Recollement A B C) [R.IsGood]
    (Y : ObjectProperty B) (hY : IsWeakSupportTauTilting.{w₂} Y)
    (hI : ∀ y : B, Y y → Y (R.iLowerStar.obj (R.iStar.obj y)))
    (hJ : ∀ y : B, Y y → Y (R.jLowerStar.obj (R.jStar.obj y))) :
    IsWeakSupportTauTilting.{w₁} (Y.strictMap R.iStar) ∧
      IsWeakSupportTauTilting.{w₃} (Y.strictMap R.jStar) :=
  ⟨isWeakSupportTauTilting_strictMap_of_adjointTriple_left
      R.adjIStarILowerStar R.adjILowerStarIShriek Y hY hI,
   isWeakSupportTauTilting_strictMap_of_adjointTriple_mid
      R.adjJShriekJStar R.adjJStarJLowerStar Y hY hJ⟩

end ConverseGluing

/-! ### Concrete witnesses on the product recollement -/

section Witnesses

open scoped CategoryTheory.Abelian

private lemma isWeakSupportTauTilting_isProjective
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] :
    IsWeakSupportTauTilting.{w} (isProjective C) := by
  rw [isWeakSupportTauTilting_iff]
  refine ⟨fun X hX ↦ ?_, fun P hP ↦ ?_⟩
  · have : Projective X := hX
    exact (isProjective C).fac.extLeftOrthogonal_of_projective X 0
  · refine ⟨P, 0, 𝟙 P, 0, comp_zero, hP, (isZero_zero C).projective, ?_,
      (isZero_zero C).epi 0, PaperLib.CategoryTheory.ObjectProperty.isLeftApproximation_id hP⟩
    exact ((ShortComplex.mk (𝟙 P) (0 : P ⟶ 0) comp_zero).exact_iff_epi rfl).mpr inferInstance

private lemma isWeakSupportTauTilting_isZero
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] :
    IsWeakSupportTauTilting.{w} (IsZero (C := C)) := by
  rw [isWeakSupportTauTilting_iff]
  refine ⟨fun X hX ↦ ?_, fun P _ ↦ ?_⟩
  · rw [ObjectProperty.extLeftOrthogonal_iff]
    intro Y _ e
    exact (subsingleton_ext_of_isZero_left hX Y 1).elim e 0
  · refine ⟨0, 0, 0, 0, comp_zero, isZero_zero C, isZero_zero C, ?_,
      (isZero_zero C).epi 0, isZero_zero C, fun B' hB' g ↦ ⟨0, hB'.eq_of_tgt _ g⟩⟩
    exact ((ShortComplex.mk (0 : P ⟶ 0) (0 : (0 : C) ⟶ 0) comp_zero).exact_iff_epi rfl).mpr
      ((isZero_zero C).epi 0)

/-- Non-semisimple gluing and converse gluing witness over $\mathbf{Ab} =
\mathbb{Z}\text{-}\mathbf{Mod}$: in the product recollement
`Recollement.prod (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)`, gluing `isProjective (ModuleCat.{0} ℤ)`
and `IsZero` yields a weak support $\tau$-tilting subcategory `Z` of
`ModuleCat.{0} ℤ × ModuleCat.{0} ℤ`, and conversely `Z.map R.iStar` and `Z.map R.jStar` are
weak support $\tau$-tilting subcategories of `ModuleCat.{0} ℤ`. -/
theorem isWeakSupportTauTilting_prod_isProjective_inf_isZero_int :
    let R := Recollement.prod (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)
    let _ : HasExt.{1} (ModuleCat.{0} ℤ × ModuleCat.{0} ℤ) :=
      HasExt.standard.{0, 1} _
    let Z : ObjectProperty (ModuleCat.{0} ℤ × ModuleCat.{0} ℤ) :=
      (isProjective (ModuleCat.{0} ℤ)).inverseImage R.iShriek ⊓
        ObjectProperty.inverseImage (IsZero (C := ModuleCat.{0} ℤ)) R.jStar
    IsWeakSupportTauTilting.{1} Z ∧
      (IsWeakSupportTauTilting.{0} (Z.map R.iStar) ∧
        IsWeakSupportTauTilting.{0} (Z.map R.jStar)) := by
  let R := Recollement.prod (ModuleCat.{0} ℤ) (ModuleCat.{0} ℤ)
  let _ : HasExt.{1} (ModuleCat.{0} ℤ × ModuleCat.{0} ℤ) :=
    HasExt.standard.{0, 1} _
  let Z : ObjectProperty (ModuleCat.{0} ℤ × ModuleCat.{0} ℤ) :=
    (isProjective (ModuleCat.{0} ℤ)).inverseImage R.iShriek ⊓
      ObjectProperty.inverseImage (IsZero (C := ModuleCat.{0} ℤ)) R.jStar
  have hZ : IsWeakSupportTauTilting.{1} Z :=
    isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar R
      (isProjective (ModuleCat.{0} ℤ)) (IsZero (C := ModuleCat.{0} ℤ))
      isWeakSupportTauTilting_isProjective isWeakSupportTauTilting_isZero
  refine ⟨hZ, isWeakSupportTauTilting_map_iStar_and_jStar R Z hZ ?_ ?_⟩
  · intro y hy
    refine ⟨?_, ?_⟩
    · rw [ObjectProperty.prop_inverseImage_iff, Recollement.prod_iShriek,
        Recollement.prod_iLowerStar, Recollement.prod_iStar]
      exact hy.1
    · rw [ObjectProperty.prop_inverseImage_iff, Recollement.prod_jStar,
        Recollement.prod_iLowerStar]
      exact isZero_zero _
  · intro y hy
    refine ⟨?_, ?_⟩
    · rw [ObjectProperty.prop_inverseImage_iff, Recollement.prod_iShriek,
        Recollement.prod_jLowerStar]
      exact (isZero_zero _).projective
    · rw [ObjectProperty.prop_inverseImage_iff, Recollement.prod_jStar,
        Recollement.prod_jLowerStar]
      exact hy.2

/-- Concrete gluing and converse gluing witness on `Recollement.prod (ModuleCat.{0} ℚ)
(ModuleCat.{0} ℚ)` with `zeroSndProdRat`: `zeroSndProdRat` coincides with the glued property of
`⊤` and `IsZero`, and conversely maps via `i^*` and `j^*` to weak support $\tau$-tilting
subcategories of `ModuleCat.{0} ℚ`. -/
theorem isWeakSupportTauTilting_prod_rat_zeroSndProdRat :
    let R := Recollement.prod (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
    IsWeakSupportTauTilting.{0}
      ((⊤ : ObjectProperty (ModuleCat.{0} ℚ)).inverseImage R.iShriek ⊓
        ObjectProperty.inverseImage (IsZero (C := ModuleCat.{0} ℚ)) R.jStar) ∧
    (IsWeakSupportTauTilting.{0} (zeroSndProdRat.map R.iStar) ∧
      IsWeakSupportTauTilting.{0} (zeroSndProdRat.map R.jStar)) := by
  let R := Recollement.prod (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  refine ⟨?_, ?_⟩
  · exact isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar R
      (⊤ : ObjectProperty (ModuleCat.{0} ℚ)) (IsZero (C := ModuleCat.{0} ℚ))
      isSupportTauTilting_top_rat.isWeakSupportTauTilting isWeakSupportTauTilting_isZero
  · exact isWeakSupportTauTilting_map_iStar_and_jStar R zeroSndProdRat
      isSupportTauTilting_zeroSndProdRat.isWeakSupportTauTilting
      (fun y _ ↦ by
        rw [zeroSndProdRat_iff, Recollement.prod_iLowerStar, Recollement.prod_iStar]
        exact isZero_zero _)
      (fun y hy ↦ by
        rw [zeroSndProdRat_iff, Recollement.prod_jLowerStar, Recollement.prod_jStar]
        exact (zeroSndProdRat_iff y).mp hy)

end Witnesses

end Papers.arxiv_2409_07026
