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
public import Papers.arxiv_2409_07026.TauTiltingGluing

import PaperLib.CategoryTheory.Abelian.Recollement.Ext

/-!
# Gluing Support $\tau$-Tilting Subcategories and $\tau$-Cotorsion Torsion Triples

This module formalizes Section 5 ("Application") of Wang, Luo, Liu, He, and Wu (*Wakamatsu
tilting subcategories and weak support tau-tilting subcategories in recollements*,
`arXiv:2409.07026`), applying Section 4 and Asadollahi–Sadeghi–Treffinger's bijection
(`CategoryTheory.Abelian.tauCotorsionTorsionTripleEquivSupportTauTilting`) to contravariantly
finite subcategories, support $\tau$-tilting subcategories, and $\tau$-cotorsion torsion
triples in abelian recollements.

## Main declarations

- `Papers.arxiv_2409_07026.isContravariantlyFinite_inverseImage_iShriek_inf_jStar`,
  `Papers.arxiv_2409_07026.isContravariantlyFinite_inverseImage_iStar_inf_jStar`:
  gluing contravariantly finite subcategories in a good recollement.
- `Papers.arxiv_2409_07026.isSupportTauTilting_inverseImage_iStar_inf_iShriek_inf_jStar`,
  `Papers.arxiv_2409_07026.isSupportTauTilting_inverseImage_iStar_inf_jStar`:
  gluing support $\tau$-tilting subcategories in a good recollement.
- `Papers.arxiv_2409_07026.isContravariantlyFinite_map_of_adjointTriple_left`,
  `Papers.arxiv_2409_07026.isContravariantlyFinite_strictMap_of_adjointTriple_left`,
  `Papers.arxiv_2409_07026.isContravariantlyFinite_map_of_adjointTriple_mid`,
  `Papers.arxiv_2409_07026.isContravariantlyFinite_strictMap_of_adjointTriple_mid`:
  transfer of contravariantly finite subcategories along adjoint triples.
- `Papers.arxiv_2409_07026.isSupportTauTilting_map_iStar_and_jStar`,
  `Papers.arxiv_2409_07026.isSupportTauTilting_strictMap_iStar_and_jStar`:
  converse gluing of support $\tau$-tilting subcategories along a good recollement.
- `Papers.arxiv_2409_07026.isTauCotorsionTorsionTriple_glued`:
  gluing $\tau$-cotorsion torsion triples from $\mathcal{A}$ and $\mathcal{C}$ to $\mathcal{B}$.
- `Papers.arxiv_2409_07026.isTauCotorsionTorsionTriple_iStar_and_jStar`,
  `Papers.arxiv_2409_07026.isTauCotorsionTorsionTriple_strictMap_iStar_and_jStar`:
  converse gluing of $\tau$-cotorsion torsion triples from $\mathcal{B}$ to $\mathcal{A}$ and
  $\mathcal{C}$.

## Source correspondence

Corresponds to Section 5 of `arXiv:2409.07026` (2025-10-05).

## Formalization Notes

None (in Section 5 statements; in `\label{p1}` and `\label{p2}`, enough projectives in
$\mathcal{A}, \mathcal{B}, \mathcal{C}$ is recorded explicitly as a typeclass hypothesis in
accordance with Section 3's standing assumption and Asadollahi–Sadeghi–Treffinger Theorem 5.7).
-/

@[expose] public section

namespace Papers.arxiv_2409_07026

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Category CategoryTheory.Limits
  ZeroObject TauCeti
open PaperLib.CategoryTheory.ObjectProperty
  (IsContravariantlyFinite exists_isRightApproximation isRightApproximation_iff
    isContravariantlyFinite_isoClosure_iff)

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

universe w w₁ w₂ w₃ v v' v₁ v₂ v₃ u u' u₁ u₂ u₃

/-! ### Private biproduct zero-component helpers -/

section Helpers

private noncomputable def biprodZeroLeftIso' {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {X Y : C} (hX : IsZero X) : X ⊞ Y ≅ Y where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    rw [← biprod.total, hX.eq_of_tgt biprod.fst 0, zero_comp, zero_add]
  inv_hom_id := biprod.inr_snd

private noncomputable def biprodZeroRightIso' {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {X Y : C} (hY : IsZero Y) : X ⊞ Y ≅ X where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := by
    rw [← biprod.total, hY.eq_of_tgt biprod.snd 0, zero_comp, add_zero]
  inv_hom_id := biprod.inl_fst

private noncomputable def mapBiprodIso' {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive] (X Y : C) :
    F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by ext <;> simp [← F.map_comp]

end Helpers

/-! ### Lemma 5.1 and Corollary 5.2: Gluing contravariantly finite and support $\tau$-tilting -/

section GluingContravariantlyFinite

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]

private lemma mem_recollement_glued_right_biprod (R : Recollement A B C)
    {Z' : ObjectProperty A} {Z'' : ObjectProperty C}
    [Z'.IsClosedUnderIsomorphisms] [Z''.IsClosedUnderIsomorphisms]
    {W' : A} {R'' : C} (hW' : Z' W') (hR'' : Z'' R'') :
    (Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar)
      (R.jLowerStar.obj R'' ⊞ R.iLowerStar.obj W') := by
  constructor
  · rw [ObjectProperty.prop_inverseImage_iff]
    have eI : R.iShriek.obj (R.jLowerStar.obj R'' ⊞ R.iLowerStar.obj W') ≅ W' :=
      mapBiprodIso' R.iShriek (R.jLowerStar.obj R'') (R.iLowerStar.obj W') ≪≫
        biprodZeroLeftIso' (R.isZero_iShriek_jLowerStar R'') ≪≫
          (R.idIsoILowerStarCompIShriek.app W').symm
    exact Z'.prop_of_iso eI.symm hW'
  · rw [ObjectProperty.prop_inverseImage_iff]
    have eJ : R.jStar.obj (R.jLowerStar.obj R'' ⊞ R.iLowerStar.obj W') ≅ R'' :=
      mapBiprodIso' R.jStar (R.jLowerStar.obj R'') (R.iLowerStar.obj W') ≪≫
        biprodZeroRightIso' (R.isZero_jStar_iLowerStar W') ≪≫
          R.jStarCompJLowerStarIso.app R''
    exact Z''.prop_of_iso eJ.symm hR''

/-- **Gluing contravariantly finite subcategories (`i^!`/`j^*` form)**: in a good recollement
`R : Recollement A B C`, if `Z'` and `Z''` are isomorphism-closed contravariantly finite
subcategories of `A` and `C`, then `Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar` is
contravariantly finite in `B`. -/
theorem isContravariantlyFinite_inverseImage_iShriek_inf_jStar
    (R : Recollement A B C) [R.IsGood]
    (Z' : ObjectProperty A) (Z'' : ObjectProperty C)
    [Z'.IsClosedUnderIsomorphisms] [Z''.IsClosedUnderIsomorphisms]
    [IsContravariantlyFinite Z'] [IsContravariantlyFinite Z''] :
    IsContravariantlyFinite (Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar) := by
  let Z : ObjectProperty B := Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar
  refine ⟨fun B₀ ↦ ?_⟩
  obtain ⟨W', φ, hφ⟩ := exists_isRightApproximation Z' (R.iShriek.obj B₀)
  obtain ⟨R'', ψ, hψ⟩ := exists_isRightApproximation Z'' (R.jStar.obj B₀)
  obtain ⟨hW', hφ_lift⟩ := (isRightApproximation_iff Z' φ).mp hφ
  obtain ⟨hR'', hψ_lift⟩ := (isRightApproximation_iff Z'' ψ).mp hψ
  let lIso : R.iLowerStar.obj (R.iShriek.obj B₀) ⊞ R.jLowerStar.obj (R.jStar.obj B₀) ≅ B₀ :=
    R.biprodIShriekJStarIso B₀
  let sIso : R.jLowerStar.obj (R.jStar.obj B₀) ⊞ R.iLowerStar.obj (R.iShriek.obj B₀) ≅ B₀ :=
    biprod.braiding _ _ ≪≫ lIso
  let dom : B := R.jLowerStar.obj R'' ⊞ R.iLowerStar.obj W'
  let mid : dom ⟶ R.jLowerStar.obj (R.jStar.obj B₀) ⊞ R.iLowerStar.obj (R.iShriek.obj B₀) :=
    biprod.map (R.jLowerStar.map ψ) (R.iLowerStar.map φ)
  refine ⟨dom, mid ≫ sIso.hom, mem_recollement_glued_right_biprod R hW' hR'', fun F hF g ↦ ?_⟩
  have hFi : Z' (R.iStar.obj F) := by
    have : Z' (R.iShriek.obj F) := hF.1
    exact Z'.prop_of_iso ((R.iStarIsoIShriek).app F).symm this
  have hFj : Z'' (R.jStar.obj F) := hF.2
  obtain ⟨h₁, hh₁⟩ := hψ_lift hFj
    ((R.adjJStarJLowerStar.homEquiv F (R.jStar.obj B₀)).symm (g ≫ sIso.inv ≫ biprod.fst))
  obtain ⟨h₂, hh₂⟩ := hφ_lift hFi
    ((R.adjIStarILowerStar.homEquiv F (R.iShriek.obj B₀)).symm (g ≫ sIso.inv ≫ biprod.snd))
  let k₁ : F ⟶ R.jLowerStar.obj R'' := R.adjJStarJLowerStar.homEquiv F R'' h₁
  let k₂ : F ⟶ R.iLowerStar.obj W' := R.adjIStarILowerStar.homEquiv F W' h₂
  have hk₁ : k₁ ≫ R.jLowerStar.map ψ = g ≫ sIso.inv ≫ biprod.fst := by
    dsimp [k₁]
    rw [← R.adjJStarJLowerStar.homEquiv_naturality_right, hh₁, Equiv.apply_symm_apply]
  have hk₂ : k₂ ≫ R.iLowerStar.map φ = g ≫ sIso.inv ≫ biprod.snd := by
    dsimp [k₂]
    rw [← R.adjIStarILowerStar.homEquiv_naturality_right, hh₂, Equiv.apply_symm_apply]
  refine ⟨biprod.lift k₁ k₂, ?_⟩
  have hmid : biprod.lift k₁ k₂ ≫ mid = g ≫ sIso.inv := by
    apply biprod.hom_ext
    · dsimp [mid]
      rw [Category.assoc, biprod.map_fst, biprod.lift_fst_assoc, hk₁, Category.assoc]
    · dsimp [mid]
      rw [Category.assoc, biprod.map_snd, biprod.lift_snd_assoc, hk₂, Category.assoc]
  rw [← Category.assoc, hmid, Category.assoc, sIso.inv_hom_id, Category.comp_id]

/-- **Gluing contravariantly finite subcategories (`i^*`/`j^*` form)**: in a good recollement
`R : Recollement A B C`, if `Z'` and `Z''` are isomorphism-closed contravariantly finite
subcategories of `A` and `C`, then `Z'.inverseImage R.iStar ⊓ Z''.inverseImage R.jStar` is
contravariantly finite in `B`. -/
theorem isContravariantlyFinite_inverseImage_iStar_inf_jStar
    (R : Recollement A B C) [R.IsGood]
    (Z' : ObjectProperty A) (Z'' : ObjectProperty C)
    [Z'.IsClosedUnderIsomorphisms] [Z''.IsClosedUnderIsomorphisms]
    [IsContravariantlyFinite Z'] [IsContravariantlyFinite Z''] :
    IsContravariantlyFinite (Z'.inverseImage R.iStar ⊓ Z''.inverseImage R.jStar) := by
  rw [R.inverseImage_iStar_eq_inverseImage_iShriek Z']
  exact isContravariantlyFinite_inverseImage_iShriek_inf_jStar R Z' Z''

/-- **Corollary 5.2 (three-condition form)**: in a good recollement `R : Recollement A B C`, if
`Z'` and `Z''` are isomorphism-closed support $\tau$-tilting subcategories of `A` and `C`, then
`{ Z ∈ B | i^*(Z) ∈ Z' ∧ i^!(Z) ∈ Z' ∧ j^*(Z) ∈ Z'' }` is support $\tau$-tilting in `B`. -/
theorem isSupportTauTilting_inverseImage_iStar_inf_iShriek_inf_jStar
    [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C]
    (R : Recollement A B C) [R.IsGood]
    (Z' : ObjectProperty A) (Z'' : ObjectProperty C)
    [Z'.IsClosedUnderIsomorphisms] [Z''.IsClosedUnderIsomorphisms]
    (hZ' : IsSupportTauTilting.{w₁} Z') (hZ'' : IsSupportTauTilting.{w₃} Z'') :
    IsSupportTauTilting.{w₂}
      (Z'.inverseImage R.iStar ⊓ Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar) := by
  have heq : Z'.inverseImage R.iStar ⊓ Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar =
      Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar := by
    rw [R.inverseImage_iStar_eq_inverseImage_iShriek Z', inf_idem]
  rw [heq]
  have _ : IsContravariantlyFinite Z' := hZ'.isContravariantlyFinite
  have _ : IsContravariantlyFinite Z'' := hZ''.isContravariantlyFinite
  exact ⟨isWeakSupportTauTilting_inverseImage_iShriek_inf_jStar R Z' Z''
      hZ'.isWeakSupportTauTilting hZ''.isWeakSupportTauTilting,
    isContravariantlyFinite_inverseImage_iShriek_inf_jStar R Z' Z''⟩

/-- **Corollary 5.2 (two-condition form)**: in a good recollement `R : Recollement A B C`, if
`Z'` and `Z''` are isomorphism-closed support $\tau$-tilting subcategories of `A` and `C`, then
`Z'.inverseImage R.iStar ⊓ Z''.inverseImage R.jStar` is support $\tau$-tilting in `B`. -/
theorem isSupportTauTilting_inverseImage_iStar_inf_jStar
    [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C]
    (R : Recollement A B C) [R.IsGood]
    (Z' : ObjectProperty A) (Z'' : ObjectProperty C)
    [Z'.IsClosedUnderIsomorphisms] [Z''.IsClosedUnderIsomorphisms]
    (hZ' : IsSupportTauTilting.{w₁} Z') (hZ'' : IsSupportTauTilting.{w₃} Z'') :
    IsSupportTauTilting.{w₂} (Z'.inverseImage R.iStar ⊓ Z''.inverseImage R.jStar) := by
  have heq : Z'.inverseImage R.iStar ⊓ Z''.inverseImage R.jStar =
      Z'.inverseImage R.iStar ⊓ Z'.inverseImage R.iShriek ⊓ Z''.inverseImage R.jStar := by
    rw [R.inverseImage_iStar_eq_inverseImage_iShriek Z', inf_idem]
  rw [heq]
  exact isSupportTauTilting_inverseImage_iStar_inf_iShriek_inf_jStar R Z' Z'' hZ' hZ''

end GluingContravariantlyFinite

/-! ### Lemma 5.3 and Corollary 5.4: Adjoint-triple transfer and converse support $\tau$-tilting -/

section ConverseSupportTauTilting

/-- **Lemma 5.3 (1) (essential-image form)**: given an adjoint triple `f ⊣ g ⊣ h` (`f : B ⥤ A`,
`g : A ⥤ B`, `h : B ⥤ A`) with `g` fully faithful and `Y : ObjectProperty B` contravariantly
finite satisfying `g(h(Y)) ⊆ Y` and `g(f(Y)) ⊆ Y`, `Y.map f` is contravariantly finite in `A`. -/
theorem isContravariantlyFinite_map_of_adjointTriple_left
    {B : Type u} [Category.{v} B] {A : Type u'} [Category.{v'} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [g.Full] [g.Faithful]
    (Y : ObjectProperty B) [IsContravariantlyFinite Y]
    (hGH : ∀ y : B, Y y → Y (g.obj (h.obj y)))
    (hGF : ∀ y : B, Y y → Y (g.obj (f.obj y))) :
    IsContravariantlyFinite (Y.map f) := by
  have hIsoUnit : IsIso adj₂.unit := Adjunction.unit_isIso_of_L_fully_faithful adj₂
  have hIsoCounit : IsIso adj₁.counit := Adjunction.counit_isIso_of_R_fully_faithful adj₁
  refine ⟨fun A₀ ↦ ?_⟩
  obtain ⟨Z, t, ht⟩ := exists_isRightApproximation Y (g.obj A₀)
  obtain ⟨hZ, ht_lift⟩ := (isRightApproximation_iff Y t).mp ht
  let kIso : h.obj (g.obj A₀) ≅ A₀ := (asIso (adj₂.unit.app A₀)).symm
  have hHZ : (Y.map f) (h.obj Z) := by
    have eHZ : f.obj (g.obj (h.obj Z)) ≅ h.obj Z := asIso (adj₁.counit.app (h.obj Z))
    exact ⟨g.obj (h.obj Z), hGH Z hZ, ⟨eHZ⟩⟩
  refine ⟨h.obj Z, h.map t ≫ kIso.hom, hHZ, fun W hW φ ↦ ?_⟩
  obtain ⟨y, hy, ⟨eW⟩⟩ := (Y.prop_map_iff f W).mp hW
  let ψ : g.obj (f.obj y) ⟶ g.obj A₀ :=
    (adj₂.homEquiv (f.obj y) (g.obj A₀)).symm (eW.hom ≫ φ ≫ kIso.inv)
  obtain ⟨m, hm⟩ := ht_lift (hGF y hy) ψ
  refine ⟨eW.inv ≫ adj₂.homEquiv (f.obj y) Z m, ?_⟩
  have hnat : adj₂.homEquiv (f.obj y) Z m ≫ h.map t = eW.hom ≫ φ ≫ kIso.inv := by
    rw [← adj₂.homEquiv_naturality_right, hm]
    dsimp [ψ]
    exact Equiv.apply_symm_apply _ _
  rw [Category.assoc, reassoc_of% hnat, kIso.inv_hom_id, Category.comp_id, eW.inv_hom_id_assoc]

/-- **Lemma 5.3 (1) (strict-image form)**: `Y.strictMap f` is contravariantly finite in `A`. -/
theorem isContravariantlyFinite_strictMap_of_adjointTriple_left
    {B : Type u} [Category.{v} B] {A : Type u'} [Category.{v'} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [g.Full] [g.Faithful]
    (Y : ObjectProperty B) [IsContravariantlyFinite Y]
    (hGH : ∀ y : B, Y y → Y (g.obj (h.obj y)))
    (hGF : ∀ y : B, Y y → Y (g.obj (f.obj y))) :
    IsContravariantlyFinite (Y.strictMap f) := by
  rw [← isContravariantlyFinite_isoClosure_iff, ObjectProperty.isoClosure_strictMap]
  exact isContravariantlyFinite_map_of_adjointTriple_left adj₁ adj₂ Y hGH hGF

/-- **Lemma 5.3 (2) (essential-image form)**: given an adjoint triple `f ⊣ g ⊣ h` (`f : B ⥤ A`,
`g : A ⥤ B`, `h : B ⥤ A`) with `h` fully faithful and `Y : ObjectProperty A` contravariantly
finite satisfying `f(g(Y)) ⊆ Y`, `Y.map g` is contravariantly finite in `B`. -/
theorem isContravariantlyFinite_map_of_adjointTriple_mid
    {B : Type u} [Category.{v} B] {A : Type u'} [Category.{v'} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [h.Full] [h.Faithful]
    (Y : ObjectProperty A) [IsContravariantlyFinite Y]
    (hFG : ∀ y : A, Y y → Y (f.obj (g.obj y))) :
    IsContravariantlyFinite (Y.map g) := by
  have hIsoCounit : IsIso adj₂.counit := Adjunction.counit_isIso_of_R_fully_faithful adj₂
  refine ⟨fun B₀ ↦ ?_⟩
  obtain ⟨Z, t, ht⟩ := exists_isRightApproximation Y (h.obj B₀)
  obtain ⟨hZ, ht_lift⟩ := (isRightApproximation_iff Y t).mp ht
  let kIso : g.obj (h.obj B₀) ≅ B₀ := asIso (adj₂.counit.app B₀)
  refine ⟨g.obj Z, g.map t ≫ kIso.hom, Y.prop_map_obj g hZ, fun W hW φ ↦ ?_⟩
  obtain ⟨y, hy, ⟨eW⟩⟩ := (Y.prop_map_iff g W).mp hW
  let ψ : f.obj (g.obj y) ⟶ h.obj B₀ :=
    (adj₁.homEquiv (g.obj y) (h.obj B₀)).symm (eW.hom ≫ φ ≫ kIso.inv)
  obtain ⟨m, hm⟩ := ht_lift (hFG y hy) ψ
  refine ⟨eW.inv ≫ adj₁.homEquiv (g.obj y) Z m, ?_⟩
  have hnat : adj₁.homEquiv (g.obj y) Z m ≫ g.map t = eW.hom ≫ φ ≫ kIso.inv := by
    rw [← adj₁.homEquiv_naturality_right, hm]
    dsimp [ψ]
    exact Equiv.apply_symm_apply _ _
  rw [Category.assoc, reassoc_of% hnat, kIso.inv_hom_id, Category.comp_id, eW.inv_hom_id_assoc]

/-- **Lemma 5.3 (2) (strict-image form)**: `Y.strictMap g` is contravariantly finite in `B`. -/
theorem isContravariantlyFinite_strictMap_of_adjointTriple_mid
    {B : Type u} [Category.{v} B] {A : Type u'} [Category.{v'} A]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [h.Full] [h.Faithful]
    (Y : ObjectProperty A) [IsContravariantlyFinite Y]
    (hFG : ∀ y : A, Y y → Y (f.obj (g.obj y))) :
    IsContravariantlyFinite (Y.strictMap g) := by
  rw [← isContravariantlyFinite_isoClosure_iff, ObjectProperty.isoClosure_strictMap]
  exact isContravariantlyFinite_map_of_adjointTriple_mid adj₁ adj₂ Y hFG

/-- **Corollary 5.4 (essential-image form)**: in a good recollement `R : Recollement A B C`, if
`Y` is a support $\tau$-tilting subcategory of `B` satisfying `i_* i^!(Y) ⊆ Y`,
`i_* i^*(Y) ⊆ Y`, `j_! j^*(Y) ⊆ Y`, and `j_* j^*(Y) ⊆ Y`, then `Y.map R.iStar` and
`Y.map R.jStar` are support $\tau$-tilting subcategories of `A` and `C`, respectively. -/
theorem isSupportTauTilting_map_iStar_and_jStar
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C]
    (R : Recollement A B C) [R.IsGood]
    (Y : ObjectProperty B)
    (hY : IsSupportTauTilting.{w₂} Y)
    (hIShriek : ∀ y : B, Y y → Y (R.iLowerStar.obj (R.iShriek.obj y)))
    (hIStar : ∀ y : B, Y y → Y (R.iLowerStar.obj (R.iStar.obj y)))
    (hJShriek : ∀ y : B, Y y → Y (R.jShriek.obj (R.jStar.obj y)))
    (hJLowerStar : ∀ y : B, Y y → Y (R.jLowerStar.obj (R.jStar.obj y))) :
    IsSupportTauTilting.{w₁} (Y.map R.iStar) ∧ IsSupportTauTilting.{w₃} (Y.map R.jStar) := by
  have _ : IsContravariantlyFinite Y := hY.isContravariantlyFinite
  have hWeak := isWeakSupportTauTilting_map_iStar_and_jStar R Y
    hY.isWeakSupportTauTilting hIStar hJLowerStar
  exact ⟨⟨hWeak.1, isContravariantlyFinite_map_of_adjointTriple_left
      R.adjIStarILowerStar R.adjILowerStarIShriek Y hIShriek hIStar⟩,
    ⟨hWeak.2, isContravariantlyFinite_map_of_adjointTriple_mid
      R.adjJShriekJStar R.adjJStarJLowerStar Y hJShriek⟩⟩

/-- **Corollary 5.4 (strict-image form)**: `Y.strictMap R.iStar` and `Y.strictMap R.jStar` are
support $\tau$-tilting subcategories of `A` and `C`, respectively. -/
theorem isSupportTauTilting_strictMap_iStar_and_jStar
    {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A]
    {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B]
    {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C]
    (R : Recollement A B C) [R.IsGood]
    (Y : ObjectProperty B)
    (hY : IsSupportTauTilting.{w₂} Y)
    (hIShriek : ∀ y : B, Y y → Y (R.iLowerStar.obj (R.iShriek.obj y)))
    (hIStar : ∀ y : B, Y y → Y (R.iLowerStar.obj (R.iStar.obj y)))
    (hJShriek : ∀ y : B, Y y → Y (R.jShriek.obj (R.jStar.obj y)))
    (hJLowerStar : ∀ y : B, Y y → Y (R.jLowerStar.obj (R.jStar.obj y))) :
    IsSupportTauTilting.{w₁} (Y.strictMap R.iStar) ∧
      IsSupportTauTilting.{w₃} (Y.strictMap R.jStar) := by
  have h := isSupportTauTilting_map_iStar_and_jStar R Y hY hIShriek hIStar hJShriek hJLowerStar
  refine ⟨(isSupportTauTilting_isoClosure_iff _).mp ?_,
    (isSupportTauTilting_isoClosure_iff _).mp ?_⟩
  · rw [ObjectProperty.isoClosure_strictMap]
    exact h.1
  · rw [ObjectProperty.isoClosure_strictMap]
    exact h.2

end ConverseSupportTauTilting

/-! ### Propositions 5.7 and 5.8: Gluing and restricting $\tau$-cotorsion torsion triples -/

section TauCotorsionTorsionTriples

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasExt.{w₁} A] [EnoughProjectives A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasExt.{w₂} B] [EnoughProjectives B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [HasExt.{w₃} C] [EnoughProjectives C]

/-- **Proposition 5.7**: in a good recollement `R : Recollement A B C` of abelian categories
with enough projectives, if `(E, F, G)` and `(E', F', G')` are $\tau$-cotorsion torsion
triples of `A` and `C` respectively, then for
`Z := { Z ∈ B | i^*(Z) ∈ E ∩ F ∧ i^!(Z) ∈ E ∩ F ∧ j^*(Z) ∈ E' ∩ F' }`,
the triple `(^⊥₁(Fac(Z)), Fac(Z), Z^⊥₀)` is a $\tau$-cotorsion torsion triple of `B`. -/
theorem isTauCotorsionTorsionTriple_glued
    (R : Recollement A B C) [R.IsGood]
    {E F G : ObjectProperty A} {E' F' G' : ObjectProperty C}
    (hEFG : IsTauCotorsionTorsionTriple.{w₁} E F G)
    (hEFG' : IsTauCotorsionTorsionTriple.{w₃} E' F' G') :
    let Z : ObjectProperty B :=
      (E ⊓ F).inverseImage R.iStar ⊓
        (E ⊓ F).inverseImage R.iShriek ⊓
        (E' ⊓ F').inverseImage R.jStar
    IsTauCotorsionTorsionTriple.{w₂}
      (Z.fac.extLeftOrthogonal.{w₂} 1) Z.fac Z.rightOrthogonal := by
  have _ : (E ⊓ F).IsClosedUnderIsomorphisms := hEFG.isClosedUnderIsomorphisms_inf
  have _ : (E' ⊓ F').IsClosedUnderIsomorphisms := hEFG'.isClosedUnderIsomorphisms_inf
  have hZ : IsSupportTauTilting.{w₂}
      ((E ⊓ F).inverseImage R.iStar ⊓
        (E ⊓ F).inverseImage R.iShriek ⊓
        (E' ⊓ F').inverseImage R.jStar) :=
    isSupportTauTilting_inverseImage_iStar_inf_iShriek_inf_jStar R (E ⊓ F) (E' ⊓ F')
      hEFG.isSupportTauTilting_inf hEFG'.isSupportTauTilting_inf
  exact hZ.isTauCotorsionTorsionTriple_fac

/-- **Proposition 5.8 (essential-image form)**: in a good recollement `R : Recollement A B C` of
abelian categories with enough projectives, if `(E, F, G)` is a $\tau$-cotorsion torsion triple
of `B` and `Y := E ⊓ F` satisfies `i_* i^!(Y) ⊆ Y`, `i_* i^*(Y) ⊆ Y`, `j_! j^*(Y) ⊆ Y`, and
`j_* j^*(Y) ⊆ Y`, then `(^⊥₁(Fac(i^*(Y))), Fac(i^*(Y)), (i^*(Y))^⊥₀)` and
`(^⊥₁(Fac(j^*(Y))), Fac(j^*(Y)), (j^*(Y))^⊥₀)` are $\tau$-cotorsion torsion triples of `A`
and `C`, respectively. -/
theorem isTauCotorsionTorsionTriple_iStar_and_jStar
    (R : Recollement A B C) [R.IsGood]
    {E F G : ObjectProperty B}
    (hEFG : IsTauCotorsionTorsionTriple.{w₂} E F G)
    (hIShriek : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.iLowerStar.obj (R.iShriek.obj y)))
    (hIStar : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.iLowerStar.obj (R.iStar.obj y)))
    (hJShriek : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.jShriek.obj (R.jStar.obj y)))
    (hJLowerStar : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.jLowerStar.obj (R.jStar.obj y))) :
    let YI := (E ⊓ F).map R.iStar
    let YJ := (E ⊓ F).map R.jStar
    IsTauCotorsionTorsionTriple.{w₁}
        (YI.fac.extLeftOrthogonal.{w₁} 1) YI.fac YI.rightOrthogonal ∧
      IsTauCotorsionTorsionTriple.{w₃}
        (YJ.fac.extLeftOrthogonal.{w₃} 1) YJ.fac YJ.rightOrthogonal := by
  have _ : (E ⊓ F).IsClosedUnderIsomorphisms := hEFG.isClosedUnderIsomorphisms_inf
  have hSupp := isSupportTauTilting_map_iStar_and_jStar R (E ⊓ F)
    hEFG.isSupportTauTilting_inf hIShriek hIStar hJShriek hJLowerStar
  exact ⟨hSupp.1.isTauCotorsionTorsionTriple_fac, hSupp.2.isTauCotorsionTorsionTriple_fac⟩

/-- **Proposition 5.8 (strict-image form)**: strict-image counterpart of
`isTauCotorsionTorsionTriple_iStar_and_jStar` for `(E ⊓ F).strictMap R.iStar` and
`(E ⊓ F).strictMap R.jStar`. -/
theorem isTauCotorsionTorsionTriple_strictMap_iStar_and_jStar
    (R : Recollement A B C) [R.IsGood]
    {E F G : ObjectProperty B}
    (hEFG : IsTauCotorsionTorsionTriple.{w₂} E F G)
    (hIShriek : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.iLowerStar.obj (R.iShriek.obj y)))
    (hIStar : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.iLowerStar.obj (R.iStar.obj y)))
    (hJShriek : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.jShriek.obj (R.jStar.obj y)))
    (hJLowerStar : ∀ y : B, (E ⊓ F) y → (E ⊓ F) (R.jLowerStar.obj (R.jStar.obj y))) :
    let YI := (E ⊓ F).strictMap R.iStar
    let YJ := (E ⊓ F).strictMap R.jStar
    IsTauCotorsionTorsionTriple.{w₁}
        (YI.fac.extLeftOrthogonal.{w₁} 1) YI.fac YI.rightOrthogonal ∧
      IsTauCotorsionTorsionTriple.{w₃}
        (YJ.fac.extLeftOrthogonal.{w₃} 1) YJ.fac YJ.rightOrthogonal := by
  have _ : (E ⊓ F).IsClosedUnderIsomorphisms := hEFG.isClosedUnderIsomorphisms_inf
  have hSupp := isSupportTauTilting_strictMap_iStar_and_jStar R (E ⊓ F)
    hEFG.isSupportTauTilting_inf hIShriek hIStar hJShriek hJLowerStar
  exact ⟨hSupp.1.isTauCotorsionTorsionTriple_fac, hSupp.2.isTauCotorsionTorsionTriple_fac⟩

end TauCotorsionTorsionTriples

/-! ### Concrete intended-domain witness on the product recollement over `ℚ` -/

section Witnesses

open scoped CategoryTheory.Abelian

private instance instProjectiveModuleCatRat' (V : ModuleCat.{0} ℚ) : Projective V :=
  have _ : Module.Free ℚ V := Module.Free.of_divisionRing ℚ V
  have _ : Module.Projective ℚ V := Module.Projective.of_free
  ModuleCat.projective_of_categoryTheory_projective V

/-- Zero-object `ObjectProperty` on `ModuleCat.{0} ℚ`. -/
abbrev isZeroRat : ObjectProperty (ModuleCat.{0} ℚ) :=
  IsZero (C := ModuleCat.{0} ℚ)

private lemma isSupportTauTilting_isZero_rat :
    IsSupportTauTilting.{0} isZeroRat := by
  refine ⟨⟨fun X hX ↦ ?_, fun P _ ↦ ?_⟩, inferInstance⟩
  · rw [ObjectProperty.extLeftOrthogonal_iff]
    intro Y _ e
    exact (subsingleton_ext_of_isZero_left hX Y 1).elim e 0
  · refine ⟨0, 0, 0, 0, comp_zero, isZero_zero _, isZero_zero _, ?_,
      (isZero_zero _).epi 0, isZero_zero _, fun B' hB' g ↦ ⟨0, hB'.eq_of_tgt _ g⟩⟩
    exact ((ShortComplex.mk (0 : P ⟶ 0) (0 : (0 : ModuleCat.{0} ℚ) ⟶ 0) comp_zero).exact_iff_epi
      rfl).mpr ((isZero_zero _).epi 0)

private lemma isTauCotorsionTorsionTriple_isZero_rat :
    IsTauCotorsionTorsionTriple.{0}
      (isZeroRat.fac.extLeftOrthogonal.{0} 1) isZeroRat.fac isZeroRat.rightOrthogonal :=
  isSupportTauTilting_isZero_rat.isTauCotorsionTorsionTriple_fac

/-- Concrete intended-domain witness on `Recollement.prod (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)`:
gluing `(⊤, ⊤, IsZero)` and `(⊤, IsZero, ⊤)` yields a $\tau$-cotorsion torsion triple in
`ModuleCat.{0} ℚ × ModuleCat.{0} ℚ`, and restricting `(⊤, zeroSndProdRat, zeroFstProdRat)` along
`i^*` and `j^*` yields $\tau$-cotorsion torsion triples in `ModuleCat.{0} ℚ`. -/
theorem isTauCotorsionTorsionTriple_prod_rat_witness :
    let R := Recollement.prod (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
    let Z : ObjectProperty (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :=
      ((⊤ : ObjectProperty (ModuleCat.{0} ℚ)) ⊓ ⊤).inverseImage R.iStar ⊓
        ((⊤ : ObjectProperty (ModuleCat.{0} ℚ)) ⊓ ⊤).inverseImage R.iShriek ⊓
        (isZeroRat.fac.extLeftOrthogonal.{0} 1 ⊓ isZeroRat.fac).inverseImage R.jStar
    let YI := ((⊤ : ObjectProperty (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ)) ⊓
      zeroSndProdRat).map R.iStar
    let YJ := ((⊤ : ObjectProperty (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ)) ⊓
      zeroSndProdRat).map R.jStar
    IsTauCotorsionTorsionTriple.{0}
        (Z.fac.extLeftOrthogonal.{0} 1) Z.fac Z.rightOrthogonal ∧
      (IsTauCotorsionTorsionTriple.{0}
          (YI.fac.extLeftOrthogonal.{0} 1) YI.fac YI.rightOrthogonal ∧
        IsTauCotorsionTorsionTriple.{0}
          (YJ.fac.extLeftOrthogonal.{0} 1) YJ.fac YJ.rightOrthogonal) := by
  let R := Recollement.prod (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
  refine ⟨isTauCotorsionTorsionTriple_glued R
      isTauCotorsionTorsionTriple_top_top_isZero_rat
      isTauCotorsionTorsionTriple_isZero_rat, ?_⟩
  refine isTauCotorsionTorsionTriple_iStar_and_jStar R
      isTauCotorsionTorsionTriple_zeroSndProdRat ?_ ?_ ?_ ?_
  · intro y hy
    refine ⟨trivial, ?_⟩
    rw [zeroSndProdRat_iff, Recollement.prod_iLowerStar, Recollement.prod_iShriek]
    exact isZero_zero _
  · intro y hy
    refine ⟨trivial, ?_⟩
    rw [zeroSndProdRat_iff, Recollement.prod_iLowerStar, Recollement.prod_iStar]
    exact isZero_zero _
  · intro y hy
    refine ⟨trivial, ?_⟩
    rw [zeroSndProdRat_iff, Recollement.prod_jShriek, Recollement.prod_jStar]
    exact (zeroSndProdRat_iff y).mp hy.2
  · intro y hy
    refine ⟨trivial, ?_⟩
    rw [zeroSndProdRat_iff, Recollement.prod_jLowerStar, Recollement.prod_jStar]
    exact (zeroSndProdRat_iff y).mp hy.2

end Witnesses

end Papers.arxiv_2409_07026
