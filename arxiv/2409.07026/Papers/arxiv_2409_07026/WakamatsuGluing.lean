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
public import PaperLib.CategoryTheory.Abelian.WakamatsuTilting

import PaperLib.CategoryTheory.Abelian.Recollement.Ext

/-!
# Gluing Wakamatsu Tilting Subcategories in Abelian Recollements

This module formalizes Section 3 ("Gluing Wakamatsu tilting subcategories") of Wang, Luo, Liu,
He, and Wu (*Wakamatsu tilting subcategories and weak support tau-tilting subcategories in
recollements*, arXiv:2409.07026):

- **Gluing theorem** (`isWakamatsuTiltingSubcategory_inverseImage_iShriek_inf_jStar`,
  `isWakamatsuTiltingSubcategory_inverseImage_iStar_inf_jStar`): for a good recollement
  `(A, B, C)` with `B` having enough projectives and isomorphism-closed Wakamatsu tilting
  subcategories `X'` of `A` and `X''` of `C`, the glued subcategory
  `{X ∈ B | i^!(X) ∈ X', j^*(X) ∈ X''} = {X ∈ B | i^*(X) ∈ X', j^*(X) ∈ X''}` is Wakamatsu
  tilting in `B`.
- **Self-orthogonality transfer** (`isPosExtSelfOrthogonal_map_right_of_adjunction`,
  `isPosExtSelfOrthogonal_strictMap_right_of_adjunction`,
  `isPosExtSelfOrthogonal_map_left_of_adjunction`,
  `isPosExtSelfOrthogonal_strictMap_left_of_adjunction`): exact adjunction transfer of positive
  `Ext`-self-orthogonality.
- **Wakamatsu tilting transfer along an exact adjunction**
  (`isWakamatsuTiltingSubcategory_map_right_of_adjunction`,
  `isWakamatsuTiltingSubcategory_strictMap_right_of_adjunction`,
  `isWakamatsuTiltingSubcategory_map_of_adjointTriple`,
  `isWakamatsuTiltingSubcategory_strictMap_of_adjointTriple`): transfer of Wakamatsu tilting
  subcategories along exact adjunctions with a fully faithful left adjoint and along adjoint
  triples.
- **Converse gluing theorem** (`isWakamatsuTiltingSubcategory_map_iShriek_and_jStar`,
  `isWakamatsuTiltingSubcategory_strictMap_iShriek_and_jStar`): under exactness of `i^!` and the
  closure conditions `i_* i^!({}^⊥ Y) ⊆ Y` and `j_* j^*(Y) ⊆ Y`, a Wakamatsu tilting subcategory
  `Y` of `B` projects to Wakamatsu tilting subcategories `i^!(Y)` of `A` and `j^*(Y)` of `C`.

## Main declarations

- `Papers.arxiv_2409_07026.isPosExtSelfOrthogonal_inverseImage_iShriek_inf_jStar`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_inverseImage_iShriek_inf_jStar`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_inverseImage_iStar_inf_jStar`
- `Papers.arxiv_2409_07026.isPosExtSelfOrthogonal_strictMap_right_of_adjunction`
- `Papers.arxiv_2409_07026.isPosExtSelfOrthogonal_map_right_of_adjunction`
- `Papers.arxiv_2409_07026.isPosExtSelfOrthogonal_strictMap_left_of_adjunction`
- `Papers.arxiv_2409_07026.isPosExtSelfOrthogonal_map_left_of_adjunction`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_strictMap_right_of_adjunction`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_map_right_of_adjunction`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_strictMap_of_adjointTriple`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_map_of_adjointTriple`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_map_iShriek_and_jStar`
- `Papers.arxiv_2409_07026.isWakamatsuTiltingSubcategory_strictMap_iShriek_and_jStar`

## Source correspondence

Corresponds to Section 3 of `arXiv:2409.07026` (2025-10-05).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_07026

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Category CategoryTheory.Limits
  ZeroObject TauCeti

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
attribute [local instance] CategoryTheory.Limits.hasBinaryBiproducts_of_finite_biproducts

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Private homological helpers -/

section Helpers

private lemma additive_of_preservesLimits_or_colimits {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [PreservesFiniteLimits F] :
    F.Additive :=
  F.additive_of_preserves_binary_products

private lemma exact_comp_left_right {D : Type*} [Category* D] [Abelian D]
    {W X Y Z U : D} (e : W ⟶ X) [Epi e] (f : X ⟶ Y) (g : Y ⟶ Z) (m : Z ⟶ U) [Mono m]
    (hfg : f ≫ g = 0) (hEx : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk (e ≫ f) (g ≫ m)
      (by rw [assoc, ← assoc f, hfg, zero_comp, comp_zero])).Exact := by
  let S₀ := ShortComplex.mk f g hfg
  let S₁ := ShortComplex.mk (e ≫ f) g (by rw [assoc, hfg, comp_zero])
  let S₂ := ShortComplex.mk (e ≫ f) (g ≫ m)
    (by rw [assoc, ← assoc f, hfg, zero_comp, comp_zero])
  let φ₁ : S₁ ⟶ S₀ :=
    { τ₁ := e
      τ₂ := 𝟙 Y
      τ₃ := 𝟙 Z
      comm₁₂ := by simp [S₁, S₀]
      comm₂₃ := by simp [S₁, S₀] }
  have : Epi φ₁.τ₁ := inferInstanceAs (Epi e)
  have : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 Y))
  have : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 Z))
  have hS₁ : S₁.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).mpr hEx
  let φ₂ : S₁ ⟶ S₂ :=
    { τ₁ := 𝟙 W
      τ₂ := 𝟙 Y
      τ₃ := m
      comm₁₂ := by simp [S₁, S₂]
      comm₂₃ := by simp [S₁, S₂] }
  have : Epi φ₂.τ₁ := inferInstanceAs (Epi (𝟙 W))
  have : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 Y))
  have : Mono φ₂.τ₃ := inferInstanceAs (Mono m)
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).mp hS₁

private noncomputable def isoKernelOfMonoExact {D : Type*} [Category* D] [Abelian D]
    {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (hfg : f ≫ g = 0)
    [Mono f] (hEx : (ShortComplex.mk f g hfg).Exact) : X ≅ kernel g where
  hom := kernel.lift g f hfg
  inv := hEx.fIsKernel.lift (KernelFork.ofι (kernel.ι g) (kernel.condition g))
  hom_inv_id := by
    have hfac : hEx.fIsKernel.lift (KernelFork.ofι (kernel.ι g) (kernel.condition g)) ≫ f =
        kernel.ι g := Fork.IsLimit.lift_ι hEx.fIsKernel
    rw [← cancel_mono f, assoc, hfac, kernel.lift_ι, id_comp]
  inv_hom_id := by
    have hfac : hEx.fIsKernel.lift (KernelFork.ofι (kernel.ι g) (kernel.condition g)) ≫ f =
        kernel.ι g := Fork.IsLimit.lift_ι hEx.fIsKernel
    rw [← cancel_mono (kernel.ι g), assoc, kernel.lift_ι, hfac, id_comp]

private lemma kernelShortExactOfExact {D : Type*} [Category* D] [Abelian D]
    {X₀ X₁ X₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (hfg : f ≫ g = 0)
    (hEx : (ShortComplex.mk f g hfg).Exact) :
    (ShortComplex.mk (kernel.ι f) (kernel.lift g f hfg) (by
      rw [← cancel_mono (kernel.ι g), assoc, kernel.lift_ι,
        kernel.condition, zero_comp])).ShortExact := by
  refine
    { exact := ?_
      mono_f := inferInstance
      epi_g := hEx.epi_kernelLift }
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {A} k hk ↦ ?_)
  have hk' : k ≫ f = 0 := by
    have := hk =≫ kernel.ι g
    simpa using this
  exact ⟨kernel.lift f k hk', kernel.lift_ι f k hk'⟩

private noncomputable def mapBiprodIsoLeft {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] (F : C ⥤ D) [F.Additive]
    {X Y : C} (hY : IsZero (F.obj Y)) : F.obj (X ⊞ Y) ≅ F.obj X where
  hom := F.map biprod.fst
  inv := F.map biprod.inl
  hom_inv_id := by
    rw [← F.map_comp, eq_sub_of_add_eq biprod.total, F.map_sub, F.map_id, F.map_comp,
      hY.eq_of_tgt (F.map biprod.snd) 0, zero_comp, sub_zero]
  inv_hom_id := by
    rw [← F.map_comp, biprod.inl_fst, F.map_id]

private noncomputable def mapBiprodIsoRight {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] (F : C ⥤ D) [F.Additive]
    {X Y : C} (hX : IsZero (F.obj X)) : F.obj (X ⊞ Y) ≅ F.obj Y where
  hom := F.map biprod.snd
  inv := F.map biprod.inr
  hom_inv_id := by
    rw [← F.map_comp, eq_sub_of_add_eq' biprod.total, F.map_sub, F.map_id, F.map_comp,
      hX.eq_of_tgt (F.map biprod.fst) 0, zero_comp, sub_zero]
  inv_hom_id := by
    rw [← F.map_comp, biprod.inr_snd, F.map_id]

private lemma isWakamatsuTiltingSubcategory_map_iff_strictMap
    {B : Type u₁} {A : Type u₂} [Category.{v₁} B] [Category.{v₂} A]
    [Abelian A] [HasExt.{w₁} A]
    (W : ObjectProperty B) (F : B ⥤ A) :
    IsWakamatsuTiltingSubcategory.{w₁} (W.map F) ↔
      IsWakamatsuTiltingSubcategory.{w₁} (W.strictMap F) := by
  simp only [isWakamatsuTiltingSubcategory_iff, ← ObjectProperty.isoClosure_strictMap W F,
    ObjectProperty.isPosExtSelfOrthogonal_isoClosure_iff,
    ObjectProperty.rightResolutionHull_isoClosure, ObjectProperty.isoClosure_le_iff]

end Helpers

/-! ### Theorem 3.2: Gluing Wakamatsu tilting subcategories along a good recollement -/

section TheoremMain1

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]

private lemma isPosExtSelfOrthogonal_glued (R : Recollement A B C)
    [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C] [R.IsGood]
    {X' : ObjectProperty A} {X'' : ObjectProperty C}
    (hX' : ObjectProperty.IsPosExtSelfOrthogonal.{w₁} X')
    (hX'' : ObjectProperty.IsPosExtSelfOrthogonal.{w₃} X'') :
    ObjectProperty.IsPosExtSelfOrthogonal.{w₂}
      (X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar) := by
  rw [ObjectProperty.isPosExtSelfOrthogonal_iff]
  intro M N hM hN k e
  obtain ⟨hM', hM''⟩ := hM
  obtain ⟨hN', hN''⟩ := hN
  dsimp [ObjectProperty.inverseImage] at hM' hM'' hN' hN''
  let SM := ShortComplex.mk (R.adjILowerStarIShriek.counit.app M)
    (R.adjJStarJLowerStar.unit.app M) (R.iShriekCounit_comp_jStarUnit M)
  let SN := ShortComplex.mk (R.adjILowerStarIShriek.counit.app N)
    (R.adjJStarJLowerStar.unit.app N) (R.iShriekCounit_comp_jStarUnit N)
  have hSM : SM.ShortExact := R.shortExact_iShriek_jStar M
  have hSN : SN.ShortExact := R.shortExact_iShriek_jStar N
  have hfM : (Ext.mk₀ SM.f).comp e (zero_add (k + 1)) = 0 := by
    apply (R.extEquivIShriek (R.iShriek.obj M) N (k + 1)).injective
    rw [map_zero]
    exact ObjectProperty.isPosExtSelfOrthogonal_iff.mp hX' hM' hN' k _
  obtain ⟨e', rfl⟩ := Ext.contravariant_sequence_exact₂ hSM N e hfM
  have hgN : e'.comp (Ext.mk₀ SN.g) (add_zero (k + 1)) = 0 := by
    apply (R.extEquivJLowerStarSelf (R.jStar.obj M) (R.jStar.obj N) (k + 1)).injective
    rw [map_zero]
    exact ObjectProperty.isPosExtSelfOrthogonal_iff.mp hX'' hM'' hN'' k _
  obtain ⟨e'', he''⟩ := Ext.covariant_sequence_exact₂ (R.jLowerStar.obj (R.jStar.obj M)) hSN e' hgN
  have hz : e'' = 0 := R.isExtOrthogonal_jLowerStar_iLowerStar (R.jStar.obj M) (R.iShriek.obj N)
    (k + 1) e''
  rw [← he'', hz, Ext.zero_comp, Ext.comp_zero]

/-- Self-orthogonality half of the Wakamatsu gluing theorem: in a good recollement `R`, if `X'`
and `X''` are positive `Ext`-self-orthogonal in `A` and `C`, then
`X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar` is positive `Ext`-self-orthogonal in `B`. -/
theorem Recollement.isPosExtSelfOrthogonal_inverseImage_iShriek_inf_jStar
    (R : Recollement A B C) [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C] [R.IsGood]
    {X' : ObjectProperty A} {X'' : ObjectProperty C}
    (hX' : ObjectProperty.IsPosExtSelfOrthogonal.{w₁} X')
    (hX'' : ObjectProperty.IsPosExtSelfOrthogonal.{w₃} X'') :
    ObjectProperty.IsPosExtSelfOrthogonal.{w₂}
      (X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar) :=
  isPosExtSelfOrthogonal_glued R hX' hX''

private lemma glued_rightResolutionHull_of_projective (R : Recollement A B C)
    [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C] [R.IsGood]
    {X' : ObjectProperty A} {X'' : ObjectProperty C}
    [X'.IsClosedUnderIsomorphisms] [X''.IsClosedUnderIsomorphisms]
    (hX' : IsWakamatsuTiltingSubcategory.{w₁} X')
    (hX'' : IsWakamatsuTiltingSubcategory.{w₃} X'')
    (P : B) (hP : Projective P) :
    ObjectProperty.rightResolutionHull.{w₂}
      (X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar) P := by
  let X := X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar
  have : Projective (R.iStar.obj P) := R.iStar.projective_obj_of_projective hP
  have : Projective (R.jStar.obj P) := R.jStar.projective_obj_of_projective hP
  obtain ⟨_, Z', Tseq, f', g', hz', ⟨e0'⟩, hZ', hT', hS'⟩ :=
    hX'.2.1 (R.iStar.obj P) inferInstance
  obtain ⟨_, Z'', Qseq, f'', g'', hz'', ⟨e0''⟩, hZ'', hQ'', hS''⟩ :=
    hX''.2.1 (R.jStar.obj P) inferInstance
  let bA : R.iStar.obj P ⟶ Tseq 0 := e0'.hom ≫ f' 0
  let bAStep : ∀ n : ℕ, Tseq n ⟶ Tseq (n + 1) := fun n ↦ g' n ≫ f' (n + 1)
  have hbA : bA ≫ bAStep 0 = 0 := by
    dsimp [bA, bAStep]
    rw [assoc, ← assoc (f' 0) (g' 0) (f' 1), hz' 0, zero_comp, comp_zero]
  have hbAStep : ∀ n : ℕ, bAStep n ≫ bAStep (n + 1) = 0 := fun n ↦ by
    dsimp [bAStep]
    rw [assoc, ← assoc (f' (n + 1)), hz' (n + 1), zero_comp, comp_zero]
  have hMonoBA : Mono bA := by
    have := (hS' 0).mono_f
    exact mono_comp e0'.hom (f' 0)
  have hbAEx0 : (ShortComplex.mk bA (bAStep 0) hbA).Exact := by
    have := (hS' 1).mono_f
    exact exact_comp_left_right e0'.hom (f' 0) (g' 0) (f' 1) (hz' 0) (hS' 0).exact
  have hbAEx : ∀ n : ℕ, (ShortComplex.mk (bAStep n) (bAStep (n + 1)) (hbAStep n)).Exact :=
    fun n ↦ by
      have := (hS' n).epi_g
      have := (hS' (n + 2)).mono_f
      exact exact_comp_left_right (g' n) (f' (n + 1)) (g' (n + 1)) (f' (n + 2))
        (hz' (n + 1)) (hS' (n + 1)).exact
  let bC : R.jStar.obj P ⟶ Qseq 0 := e0''.hom ≫ f'' 0
  let bCStep : ∀ n : ℕ, Qseq n ⟶ Qseq (n + 1) := fun n ↦ g'' n ≫ f'' (n + 1)
  have hbC : bC ≫ bCStep 0 = 0 := by
    dsimp [bC, bCStep]
    rw [assoc, ← assoc (f'' 0) (g'' 0) (f'' 1), hz'' 0, zero_comp, comp_zero]
  have hbCStep : ∀ n : ℕ, bCStep n ≫ bCStep (n + 1) = 0 := fun n ↦ by
    dsimp [bCStep]
    rw [assoc, ← assoc (f'' (n + 1)), hz'' (n + 1), zero_comp, comp_zero]
  have hMonoBC : Mono bC := by
    have := (hS'' 0).mono_f
    exact mono_comp e0''.hom (f'' 0)
  have hbCEx0 : (ShortComplex.mk bC (bCStep 0) hbC).Exact := by
    have := (hS'' 1).mono_f
    exact exact_comp_left_right e0''.hom (f'' 0) (g'' 0) (f'' 1) (hz'' 0) (hS'' 0).exact
  have hbCEx : ∀ n : ℕ, (ShortComplex.mk (bCStep n) (bCStep (n + 1)) (hbCStep n)).Exact :=
    fun n ↦ by
      have := (hS'' n).epi_g
      have := (hS'' (n + 2)).mono_f
      exact exact_comp_left_right (g'' n) (f'' (n + 1)) (g'' (n + 1)) (f'' (n + 2))
        (hz'' (n + 1)) (hS'' (n + 1)).exact
  let a : R.jShriek.obj (R.jStar.obj P) ⟶ R.jShriek.obj (Qseq 0) := R.jShriek.map bC
  let aStep : ∀ n : ℕ, R.jShriek.obj (Qseq n) ⟶ R.jShriek.obj (Qseq (n + 1)) :=
    fun n ↦ R.jShriek.map (bCStep n)
  have ha : a ≫ aStep 0 = 0 := by rw [← R.jShriek.map_comp, hbC, R.jShriek.map_zero]
  have haStep : ∀ n : ℕ, aStep n ≫ aStep (n + 1) = 0 := fun n ↦ by
    rw [← R.jShriek.map_comp, hbCStep n, R.jShriek.map_zero]
  have hMonoA : Mono a := R.jShriek.map_mono bC
  have haEx0 : (ShortComplex.mk a (aStep 0) ha).Exact := hbCEx0.map R.jShriek
  have haEx : ∀ n : ℕ, (ShortComplex.mk (aStep n) (aStep (n + 1)) (haStep n)).Exact :=
    fun n ↦ (hbCEx n).map R.jShriek
  let b : R.iLowerStar.obj (R.iStar.obj P) ⟶ R.iLowerStar.obj (Tseq 0) := R.iLowerStar.map bA
  let bStep : ∀ n : ℕ, R.iLowerStar.obj (Tseq n) ⟶ R.iLowerStar.obj (Tseq (n + 1)) :=
    fun n ↦ R.iLowerStar.map (bAStep n)
  have hb : b ≫ bStep 0 = 0 := by rw [← R.iLowerStar.map_comp, hbA, R.iLowerStar.map_zero]
  have hbStep : ∀ n : ℕ, bStep n ≫ bStep (n + 1) = 0 := fun n ↦ by
    rw [← R.iLowerStar.map_comp, hbAStep n, R.iLowerStar.map_zero]
  have hMonoB : Mono b := R.iLowerStar.map_mono bA
  have hbEx0 : (ShortComplex.mk b (bStep 0) hb).Exact := hbAEx0.map R.iLowerStar
  have hbEx : ∀ n : ℕ, (ShortComplex.mk (bStep n) (bStep (n + 1)) (hbStep n)).Exact :=
    fun n ↦ (hbAEx n).map R.iLowerStar
  have hExtHorse : ∀ n : ℕ,
      IsExtOrthogonal.{w₂} (kernel (bStep n)) (R.jShriek.obj (Qseq n)) 1 := fun n e ↦ by
    have eKer : kernel (bStep n) ≅ R.iLowerStar.obj (kernel (bAStep n)) :=
      (PreservesKernel.iso R.iLowerStar (bAStep n)).symm
    exact ext_eq_zero_of_iso eKer
      (fun e' ↦ R.isExtOrthogonal_iLowerStar_jShriek (kernel (bAStep n)) (Qseq n) 1 e') e
  let SP := ShortComplex.mk (R.adjJShriekJStar.counit.app P) (R.adjIStarILowerStar.unit.app P)
    (R.jShriekCounit_comp_iStarUnit P)
  have hSP : SP.ShortExact := R.shortExact_jShriek_iStar P
  obtain ⟨c, cStep, hc, hcStep, hfc, hcb, hcInr, hcFst, hHorseIff⟩ :=
    horseshoe_complex_right hSP a aStep ha haStep b bStep hb hbStep hbEx0 hbEx hExtHorse
  obtain ⟨hMonoC, hcEx0, hcEx⟩ := hHorseIff.mpr ⟨hMonoA, haEx0, haEx⟩
  let Wseq : ℕ → B := fun n ↦ R.iLowerStar.obj (Tseq n) ⊞ R.jShriek.obj (Qseq n)
  let Z : ℕ → B := fun n ↦ kernel (cStep n)
  let fSeq : ∀ n : ℕ, Z n ⟶ Wseq n := fun n ↦ kernel.ι (cStep n)
  let gSeq : ∀ n : ℕ, Wseq n ⟶ Z (n + 1) :=
    fun n ↦ kernel.lift (cStep (n + 1)) (cStep n) (hcStep n)
  have hzSeq : ∀ n : ℕ, fSeq n ≫ gSeq n = 0 := fun n ↦ by
    rw [← cancel_mono (kernel.ι (cStep (n + 1))), assoc, kernel.lift_ι,
      kernel.condition, zero_comp]
  have hW : ∀ n : ℕ, X (Wseq n) := fun n ↦ by
    refine ⟨?_, ?_⟩
    · have eI : R.iShriek.obj (Wseq n) ≅ Tseq n :=
        mapBiprodIsoLeft R.iShriek (R.isZero_iShriek_jShriek (Qseq n)) ≪≫
          (R.idIsoILowerStarCompIShriek.app (Tseq n)).symm
      exact X'.prop_of_iso eI.symm (hT' n)
    · have eJ : R.jStar.obj (Wseq n) ≅ Qseq n :=
        mapBiprodIsoRight R.jStar (R.isZero_jStar_iLowerStar (Tseq n)) ≪≫
          (R.idIsoJShriekCompJStar.app (Qseq n)).symm
      exact X''.prop_of_iso eJ.symm (hQ'' n)
  let u : ∀ n : ℕ, kernel (aStep n) ⟶ kernel (cStep n) := fun n ↦
    kernel.lift (cStep n) (kernel.ι (aStep n) ≫ biprod.inr) (by
      rw [assoc, hcInr n, ← assoc, kernel.condition, zero_comp])
  let v : ∀ n : ℕ, kernel (cStep n) ⟶ kernel (bStep n) := fun n ↦
    kernel.lift (bStep n) (kernel.ι (cStep n) ≫ biprod.fst) (by
      rw [assoc, ← hcFst n, ← assoc, kernel.condition, zero_comp])
  have huv : ∀ n : ℕ, u n ≫ v n = 0 := fun n ↦ by
    rw [← cancel_mono (kernel.ι (bStep n)), assoc, kernel.lift_ι,
      ← assoc, kernel.lift_ι, assoc, biprod.inr_fst, comp_zero, zero_comp]
  have hKerSE : ∀ n : ℕ, (ShortComplex.mk (u n) (v n) (huv n)).ShortExact := by
    intro n
    induction n with
    | zero =>
      let eA0 : SP.X₁ ≅ kernel (aStep 0) := isoKernelOfMonoExact a (aStep 0) ha haEx0
      let eC0 : SP.X₂ ≅ kernel (cStep 0) := isoKernelOfMonoExact c (cStep 0) hc hcEx0
      let eB0 : SP.X₃ ≅ kernel (bStep 0) := isoKernelOfMonoExact b (bStep 0) hb hbEx0
      have heA0 : eA0.hom ≫ kernel.ι (aStep 0) = a := kernel.lift_ι _ _ _
      have heC0 : eC0.hom ≫ kernel.ι (cStep 0) = c := kernel.lift_ι _ _ _
      have heB0 : eB0.hom ≫ kernel.ι (bStep 0) = b := kernel.lift_ι _ _ _
      let eS : SP ≅ ShortComplex.mk (u 0) (v 0) (huv 0) :=
        ShortComplex.isoMk eA0 eC0 eB0
          (by
            rw [← cancel_mono (kernel.ι (cStep 0)), assoc]
            change eA0.hom ≫ u 0 ≫ kernel.ι (cStep 0) = (SP.f ≫ eC0.hom) ≫ kernel.ι (cStep 0)
            dsimp [u]
            rw [kernel.lift_ι, ← assoc, heA0, assoc, heC0, hfc])
          (by
            rw [← cancel_mono (kernel.ι (bStep 0)), assoc]
            change eC0.hom ≫ v 0 ≫ kernel.ι (bStep 0) = (SP.g ≫ eB0.hom) ≫ kernel.ι (bStep 0)
            dsimp [v]
            rw [kernel.lift_ι, ← assoc, heC0, assoc, heB0, hcb])
      exact ShortComplex.shortExact_of_iso eS hSP
    | succ n ih =>
      let L₁ : ShortComplex B := ShortComplex.mk (u n) (v n) (huv n)
      let L₂ : ShortComplex B := ShortComplex.mk (biprod.inr : R.jShriek.obj (Qseq n) ⟶ Wseq n)
        biprod.fst biprod.inr_fst
      let L₃ : ShortComplex B := ShortComplex.mk (u (n + 1)) (v (n + 1)) (huv (n + 1))
      have hL₂ : L₂.ShortExact :=
        ({ r := biprod.snd, s := biprod.inl, s_g := biprod.inl_fst, f_r := biprod.inr_snd,
           id := by rw [← biprod.total, add_comm] } : L₂.Splitting).shortExact
      let ιMap : L₁ ⟶ L₂ :=
        { τ₁ := kernel.ι (aStep n)
          τ₂ := kernel.ι (cStep n)
          τ₃ := kernel.ι (bStep n)
          comm₁₂ := (kernel.lift_ι _ _ _).symm
          comm₂₃ := (kernel.lift_ι _ _ _).symm }
      let π_a := kernel.lift (aStep (n + 1)) (aStep n) (haStep n)
      let π_c := kernel.lift (cStep (n + 1)) (cStep n) (hcStep n)
      let π_b := kernel.lift (bStep (n + 1)) (bStep n) (hbStep n)
      let πMap : L₂ ⟶ L₃ :=
        { τ₁ := π_a
          τ₂ := π_c
          τ₃ := π_b
          comm₁₂ := by
            rw [← cancel_mono (kernel.ι (cStep (n + 1))), assoc]
            dsimp [L₂, L₃, u, π_a, π_c]
            rw [kernel.lift_ι, ← assoc, kernel.lift_ι, assoc, kernel.lift_ι, hcInr n]
          comm₂₃ := by
            rw [← cancel_mono (kernel.ι (bStep (n + 1))), assoc]
            dsimp [L₂, L₃, v, π_c, π_b]
            rw [kernel.lift_ι, ← assoc, kernel.lift_ι, hcFst n, assoc, kernel.lift_ι] }
      have hcomp : ιMap ≫ πMap = 0 := by
        refine ShortComplex.Hom.ext ?_ ?_ ?_
        · simp only [ShortComplex.comp_τ₁, ShortComplex.zero_τ₁, ιMap, πMap, π_a]
          rw [← cancel_mono (kernel.ι (aStep (n + 1))), assoc, kernel.lift_ι,
            kernel.condition, zero_comp]
        · simp only [ShortComplex.comp_τ₂, ShortComplex.zero_τ₂, ιMap, πMap, π_c]
          rw [← cancel_mono (kernel.ι (cStep (n + 1))), assoc, kernel.lift_ι,
            kernel.condition, zero_comp]
        · simp only [ShortComplex.comp_τ₃, ShortComplex.zero_τ₃, ιMap, πMap, π_b]
          rw [← cancel_mono (kernel.ι (bStep (n + 1))), assoc, kernel.lift_ι,
            kernel.condition, zero_comp]
      have hSE_a := kernelShortExactOfExact (aStep n) (aStep (n + 1)) (haStep n) (haEx n)
      have hSE_c := kernelShortExactOfExact (cStep n) (cStep (n + 1)) (hcStep n) (hcEx n)
      have hSE_b := kernelShortExactOfExact (bStep n) (bStep (n + 1)) (hbStep n) (hbEx n)
      have hColim : IsColimit (CokernelCofork.ofπ πMap hcomp) := by
        apply ShortComplex.isColimitOfIsColimitπ
        · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm hSE_a.gIsCokernel
        · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm hSE_c.gIsCokernel
        · exact (CokernelCofork.isColimitMapCoconeEquiv _ _).symm hSE_b.gIsCokernel
      have : Mono ιMap.τ₃ := inferInstanceAs (Mono (kernel.ι (bStep n)))
      have : Epi L₁.g := ih.epi_g
      exact ShortComplex.ShortExact.of_isColimit_cokernelCofork hL₂ ih.exact ιMap πMap hcomp hColim
  have hZ : ∀ n : ℕ, X.posExtLeftOrthogonal.{w₂} (Z n) := by
    intro n
    have hZ_a : X.posExtLeftOrthogonal.{w₂} (kernel (aStep n)) := by
      have := (hS'' n).mono_f
      have := (hS'' (n + 1)).mono_f
      have eA : kernel (aStep n) ≅ R.jShriek.obj (Z'' n) :=
        (PreservesKernel.iso R.jShriek (bCStep n)).symm ≪≫
          R.jShriek.mapIso (kernelCompMono (g'' n) (f'' (n + 1)) ≪≫
            (isoKernelOfMonoExact (f'' n) (g'' n) (hz'' n) (hS'' n).exact).symm)
      intro m N hN e
      apply (extAddEquivOfIso eA (Iso.refl N) (m + 1)).injective
      rw [map_zero]
      apply (R.extEquivJShriek (Z'' n) N (m + 1)).injective
      rw [map_zero]
      exact hZ'' n m hN.2 _
    have hZ_b : X.posExtLeftOrthogonal.{w₂} (kernel (bStep n)) := by
      have := (hS' n).mono_f
      have := (hS' (n + 1)).mono_f
      have eB : kernel (bStep n) ≅ R.iLowerStar.obj (Z' n) :=
        (PreservesKernel.iso R.iLowerStar (bAStep n)).symm ≪≫
          R.iLowerStar.mapIso (kernelCompMono (g' n) (f' (n + 1)) ≪≫
            (isoKernelOfMonoExact (f' n) (g' n) (hz' n) (hS' n).exact).symm)
      intro m N hN e
      apply (extAddEquivOfIso eB (Iso.refl N) (m + 1)).injective
      rw [map_zero]
      apply (R.extEquivIShriek (Z' n) N (m + 1)).injective
      rw [map_zero]
      exact hZ' n m hN.1 _
    exact X.posExtLeftOrthogonal.prop_X₂_of_shortExact (hKerSE n) hZ_a hZ_b
  exact ⟨X.posExtLeftOrthogonal_of_projective P, Z, Wseq, fSeq, gSeq, hzSeq,
    ⟨isoKernelOfMonoExact c (cStep 0) hc hcEx0⟩, hZ, hW,
    fun n ↦ kernelShortExactOfExact (cStep n) (cStep (n + 1)) (hcStep n) (hcEx n)⟩

/-- **Gluing theorem for Wakamatsu tilting subcategories**: in a good recollement
`R : Recollement A B C` where `B` has enough projectives, if `X'` and `X''` are isomorphism-closed
Wakamatsu tilting subcategories of `A` and `C`, then
`X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar` is a Wakamatsu tilting subcategory of `B`. -/
theorem isWakamatsuTiltingSubcategory_inverseImage_iShriek_inf_jStar
    (R : Recollement A B C) [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C]
    [EnoughProjectives B] [R.IsGood]
    {X' : ObjectProperty A} {X'' : ObjectProperty C}
    [X'.IsClosedUnderIsomorphisms] [X''.IsClosedUnderIsomorphisms]
    (hX' : IsWakamatsuTiltingSubcategory.{w₁} X')
    (hX'' : IsWakamatsuTiltingSubcategory.{w₃} X'') :
    IsWakamatsuTiltingSubcategory.{w₂}
      (X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar) := by
  rw [isWakamatsuTiltingSubcategory_iff_of_enoughProjectives]
  exact ⟨isPosExtSelfOrthogonal_glued R hX'.1 hX''.1,
    fun P hP ↦ glued_rightResolutionHull_of_projective R hX' hX'' P hP⟩

/-- Companion gluing theorem using `i^*`: in a good recollement `R : Recollement A B C` where `B`
has enough projectives, `X'.inverseImage R.iStar ⊓ X''.inverseImage R.jStar` coincides with
`X'.inverseImage R.iShriek ⊓ X''.inverseImage R.jStar` and is a Wakamatsu tilting subcategory
of `B`. -/
theorem isWakamatsuTiltingSubcategory_inverseImage_iStar_inf_jStar
    (R : Recollement A B C) [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C]
    [EnoughProjectives B] [R.IsGood]
    {X' : ObjectProperty A} {X'' : ObjectProperty C}
    [X'.IsClosedUnderIsomorphisms] [X''.IsClosedUnderIsomorphisms]
    (hX' : IsWakamatsuTiltingSubcategory.{w₁} X')
    (hX'' : IsWakamatsuTiltingSubcategory.{w₃} X'') :
    IsWakamatsuTiltingSubcategory.{w₂}
      (X'.inverseImage R.iStar ⊓ X''.inverseImage R.jStar) := by
  rw [R.inverseImage_iStar_eq_inverseImage_iShriek X']
  exact isWakamatsuTiltingSubcategory_inverseImage_iShriek_inf_jStar R hX' hX''

end TheoremMain1

/-! ### Lemmas 3.3, 3.4, and 3.5: Adjunction and adjoint-triple transfer -/

section AdjunctionTransfer

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]

/-- Transfer of positive `Ext`-self-orthogonality along the right adjoint `f` of an exact
adjunction `adj : g ⊣ f` (strict image): if `X` is positive `Ext`-self-orthogonal and
`g(f(X)) ⊆ X`, then `X.strictMap f` is positive `Ext`-self-orthogonal. -/
theorem isPosExtSelfOrthogonal_strictMap_right_of_adjunction
    [HasExt.{w₁} A] [HasExt.{w₂} B]
    {g : B ⥤ A} {f : A ⥤ B} (adj : g ⊣ f)
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    {X : ObjectProperty A} (hX : ObjectProperty.IsPosExtSelfOrthogonal.{w₁} X)
    (hgf : ∀ a, X a → X (g.obj (f.obj a))) :
    ObjectProperty.IsPosExtSelfOrthogonal.{w₂} (X.strictMap f) := by
  have : f.Additive := additive_of_preservesLimits_or_colimits f
  have : g.Additive := additive_of_preservesLimits_or_colimits g
  rw [ObjectProperty.isPosExtSelfOrthogonal_iff]
  rintro _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ k e
  apply adj.extEquiv.symm.injective
  rw [map_zero]
  exact ObjectProperty.isPosExtSelfOrthogonal_iff.mp hX (hgf a₁ ha₁) ha₂ k _

/-- Transfer of positive `Ext`-self-orthogonality along the right adjoint `f` of an exact
adjunction `adj : g ⊣ f` (essential image): if `X` is positive `Ext`-self-orthogonal and
`g(f(X)) ⊆ X`, then `X.map f` is positive `Ext`-self-orthogonal. -/
theorem isPosExtSelfOrthogonal_map_right_of_adjunction
    [HasExt.{w₁} A] [HasExt.{w₂} B]
    {g : B ⥤ A} {f : A ⥤ B} (adj : g ⊣ f)
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    {X : ObjectProperty A} (hX : ObjectProperty.IsPosExtSelfOrthogonal.{w₁} X)
    (hgf : ∀ a, X a → X (g.obj (f.obj a))) :
    ObjectProperty.IsPosExtSelfOrthogonal.{w₂} (X.map f) := by
  rw [← ObjectProperty.isoClosure_strictMap X f,
    ObjectProperty.isPosExtSelfOrthogonal_isoClosure_iff]
  exact isPosExtSelfOrthogonal_strictMap_right_of_adjunction adj hX hgf

/-- Transfer of positive `Ext`-self-orthogonality along the left adjoint `g` of an exact
adjunction `adj : g ⊣ f` (strict image): if `Y` is positive `Ext`-self-orthogonal and
`f(g(Y)) ⊆ Y`, then `Y.strictMap g` is positive `Ext`-self-orthogonal. -/
theorem isPosExtSelfOrthogonal_strictMap_left_of_adjunction
    [HasExt.{w₁} A] [HasExt.{w₂} B]
    {g : B ⥤ A} {f : A ⥤ B} (adj : g ⊣ f)
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    {Y : ObjectProperty B} (hY : ObjectProperty.IsPosExtSelfOrthogonal.{w₂} Y)
    (hfg : ∀ b, Y b → Y (f.obj (g.obj b))) :
    ObjectProperty.IsPosExtSelfOrthogonal.{w₁} (Y.strictMap g) := by
  have : f.Additive := additive_of_preservesLimits_or_colimits f
  have : g.Additive := additive_of_preservesLimits_or_colimits g
  rw [ObjectProperty.isPosExtSelfOrthogonal_iff]
  rintro _ _ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ k e
  apply adj.extEquiv.injective
  rw [map_zero]
  exact ObjectProperty.isPosExtSelfOrthogonal_iff.mp hY hb₁ (hfg b₂ hb₂) k _

/-- Transfer of positive `Ext`-self-orthogonality along the left adjoint `g` of an exact
adjunction `adj : g ⊣ f` (essential image): if `Y` is positive `Ext`-self-orthogonal and
`f(g(Y)) ⊆ Y`, then `Y.map g` is positive `Ext`-self-orthogonal. -/
theorem isPosExtSelfOrthogonal_map_left_of_adjunction
    [HasExt.{w₁} A] [HasExt.{w₂} B]
    {g : B ⥤ A} {f : A ⥤ B} (adj : g ⊣ f)
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    {Y : ObjectProperty B} (hY : ObjectProperty.IsPosExtSelfOrthogonal.{w₂} Y)
    (hfg : ∀ b, Y b → Y (f.obj (g.obj b))) :
    ObjectProperty.IsPosExtSelfOrthogonal.{w₁} (Y.map g) := by
  rw [← ObjectProperty.isoClosure_strictMap Y g,
    ObjectProperty.isPosExtSelfOrthogonal_isoClosure_iff]
  exact isPosExtSelfOrthogonal_strictMap_left_of_adjunction adj hY hfg

/-- Transfer of Wakamatsu tilting subcategories along the right adjoint `f` of an exact
adjunction `adj : g ⊣ f` with fully faithful left adjoint `g` (strict image): if `B` has enough
projectives, `X` is Wakamatsu tilting in `A`, and `g(f({}^⊥ X)) ⊆ X`, then `X.strictMap f` is
Wakamatsu tilting in `B`. -/
theorem isWakamatsuTiltingSubcategory_strictMap_right_of_adjunction
    [HasExt.{w₁} A] [HasExt.{w₂} B] [EnoughProjectives B]
    {g : B ⥤ A} {f : A ⥤ B} (adj : g ⊣ f)
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    [g.Full] [g.Faithful]
    {X : ObjectProperty A} (hX : IsWakamatsuTiltingSubcategory.{w₁} X)
    (hgf : ∀ a, X.posExtLeftOrthogonal.{w₁} a → X (g.obj (f.obj a))) :
    IsWakamatsuTiltingSubcategory.{w₂} (X.strictMap f) := by
  have : f.Additive := additive_of_preservesLimits_or_colimits f
  have : g.Additive := additive_of_preservesLimits_or_colimits g
  have : g.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj
  have : IsIso adj.unit := Adjunction.unit_isIso_of_L_fully_faithful adj
  rw [isWakamatsuTiltingSubcategory_iff_of_enoughProjectives]
  refine ⟨isPosExtSelfOrthogonal_strictMap_right_of_adjunction adj hX.1
      fun a ha ↦ hgf a (hX.1 a ha), fun P hP ↦ ?_⟩
  have : Projective (g.obj P) := g.projective_obj_of_projective hP
  obtain ⟨_, Z, Wseq, fSeq, gSeq, hz, ⟨e0⟩, hZ, hW, hS⟩ := hX.2.1 (g.obj P) inferInstance
  have eP : P ≅ f.obj (Z 0) := asIso (adj.unit.app P) ≪≫ f.mapIso e0
  refine ⟨(X.strictMap f).posExtLeftOrthogonal_of_projective P,
    fun k ↦ f.obj (Z k), fun k ↦ f.obj (Wseq k),
    fun k ↦ f.map (fSeq k), fun k ↦ f.map (gSeq k),
    fun k ↦ by rw [← f.map_comp, hz k, f.map_zero], ⟨eP⟩, fun k m _ hM e ↦ ?_,
    fun k ↦ ObjectProperty.strictMap_obj X f (hW k),
    fun k ↦ (hS k).map_of_exact f⟩
  rcases hM with ⟨M, hM⟩
  apply adj.extEquiv.symm.injective
  rw [map_zero]
  exact hX.1 _ (hgf (Z k) (hZ k)) m hM _

/-- Transfer of Wakamatsu tilting subcategories along the right adjoint `f` of an exact
adjunction `adj : g ⊣ f` with fully faithful left adjoint `g` (essential image): if `B` has enough
projectives, `X` is Wakamatsu tilting in `A`, and `g(f({}^⊥ X)) ⊆ X`, then `X.map f` is
Wakamatsu tilting in `B`. -/
theorem isWakamatsuTiltingSubcategory_map_right_of_adjunction
    [HasExt.{w₁} A] [HasExt.{w₂} B] [EnoughProjectives B]
    {g : B ⥤ A} {f : A ⥤ B} (adj : g ⊣ f)
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g]
    [g.Full] [g.Faithful]
    {X : ObjectProperty A} (hX : IsWakamatsuTiltingSubcategory.{w₁} X)
    (hgf : ∀ a, X.posExtLeftOrthogonal.{w₁} a → X (g.obj (f.obj a))) :
    IsWakamatsuTiltingSubcategory.{w₂} (X.map f) :=
  (isWakamatsuTiltingSubcategory_map_iff_strictMap X f).mpr
    (isWakamatsuTiltingSubcategory_strictMap_right_of_adjunction adj hX hgf)

/-- Transfer of Wakamatsu tilting subcategories along the middle functor `g` of an adjoint triple
`f ⊣ g ⊣ h` with `h` exact and `f` fully faithful (strict image): if `B` has enough projectives,
`X` is Wakamatsu tilting in `A`, and `h(g(X)) ⊆ X`, then `X.strictMap g` is Wakamatsu tilting
in `B`. -/
theorem isWakamatsuTiltingSubcategory_strictMap_of_adjointTriple
    [HasExt.{w₁} A] [HasExt.{w₂} B] [EnoughProjectives B]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [PreservesFiniteLimits h] [PreservesFiniteColimits h]
    [f.Full] [f.Faithful]
    {X : ObjectProperty A} (hX : IsWakamatsuTiltingSubcategory.{w₁} X)
    (hhg : ∀ a, X a → X (h.obj (g.obj a))) :
    IsWakamatsuTiltingSubcategory.{w₂} (X.strictMap g) := by
  have : PreservesLimitsOfSize.{0, 0} g := adj₁.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits g := PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} g
  have : PreservesColimitsOfSize.{0, 0} g := adj₂.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits g := PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} g
  have : g.Additive := additive_of_preservesLimits_or_colimits g
  have : h.Additive := additive_of_preservesLimits_or_colimits h
  have : f.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj₁
  have : IsIso adj₁.unit := Adjunction.unit_isIso_of_L_fully_faithful adj₁
  rw [isWakamatsuTiltingSubcategory_iff_of_enoughProjectives]
  refine ⟨isPosExtSelfOrthogonal_strictMap_left_of_adjunction adj₂ hX.1 hhg, fun P hP ↦ ?_⟩
  have : Projective (f.obj P) := f.projective_obj_of_projective hP
  obtain ⟨_, Z, Wseq, fSeq, gSeq, hz, ⟨e0⟩, hZ, hW, hS⟩ := hX.2.1 (f.obj P) inferInstance
  have eP : P ≅ g.obj (Z 0) := asIso (adj₁.unit.app P) ≪≫ g.mapIso e0
  refine ⟨(X.strictMap g).posExtLeftOrthogonal_of_projective P,
    fun k ↦ g.obj (Z k), fun k ↦ g.obj (Wseq k),
    fun k ↦ g.map (fSeq k), fun k ↦ g.map (gSeq k),
    fun k ↦ by rw [← g.map_comp, hz k, g.map_zero], ⟨eP⟩, fun k m _ hM e ↦ ?_,
    fun k ↦ ObjectProperty.strictMap_obj X g (hW k),
    fun k ↦ (hS k).map_of_exact g⟩
  rcases hM with ⟨M, hM⟩
  apply adj₂.extEquiv.injective
  rw [map_zero]
  exact hZ k m (hhg M hM) _

/-- Transfer of Wakamatsu tilting subcategories along the middle functor `g` of an adjoint triple
`f ⊣ g ⊣ h` with `h` exact and `f` fully faithful (essential image): if `B` has enough projectives,
`X` is Wakamatsu tilting in `A`, and `h(g(X)) ⊆ X`, then `X.map g` is Wakamatsu tilting
in `B`. -/
theorem isWakamatsuTiltingSubcategory_map_of_adjointTriple
    [HasExt.{w₁} A] [HasExt.{w₂} B] [EnoughProjectives B]
    {f : B ⥤ A} {g : A ⥤ B} {h : B ⥤ A}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    [PreservesFiniteLimits h] [PreservesFiniteColimits h]
    [f.Full] [f.Faithful]
    {X : ObjectProperty A} (hX : IsWakamatsuTiltingSubcategory.{w₁} X)
    (hhg : ∀ a, X a → X (h.obj (g.obj a))) :
    IsWakamatsuTiltingSubcategory.{w₂} (X.map g) :=
  (isWakamatsuTiltingSubcategory_map_iff_strictMap X g).mpr
    (isWakamatsuTiltingSubcategory_strictMap_of_adjointTriple adj₁ adj₂ hX hhg)

end AdjunctionTransfer

/-! ### Theorem 3.6: Restricting Wakamatsu tilting subcategories along a recollement -/

section TheoremMain2

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]

/-- **Converse gluing theorem (strict-image form)**: for a recollement `R : Recollement A B C`
with `A` and `C` having enough projectives and `R.iShriek` exact (preserving finite colimits),
if `Y` is a Wakamatsu tilting subcategory of `B` satisfying `i_* i^!({}^⊥ Y) ⊆ Y` and
`j_* j^*(Y) ⊆ Y`, then `Y.strictMap R.iShriek` and `Y.strictMap R.jStar` are Wakamatsu tilting
subcategories of `A` and `C`. -/
theorem isWakamatsuTiltingSubcategory_strictMap_iShriek_and_jStar
    (R : Recollement A B C) [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C]
    [EnoughProjectives A] [EnoughProjectives C] [PreservesFiniteColimits R.iShriek]
    {Y : ObjectProperty B} (hY : IsWakamatsuTiltingSubcategory.{w₂} Y)
    (hI : ∀ b, Y.posExtLeftOrthogonal.{w₂} b → Y (R.iLowerStar.obj (R.iShriek.obj b)))
    (hJ : ∀ b, Y b → Y (R.jLowerStar.obj (R.jStar.obj b))) :
    IsWakamatsuTiltingSubcategory.{w₁} (Y.strictMap R.iShriek) ∧
      IsWakamatsuTiltingSubcategory.{w₃} (Y.strictMap R.jStar) := by
  have : PreservesFiniteColimits R.jLowerStar :=
    R.preservesFiniteColimits_jLowerStar_of_preservesFiniteColimits_iShriek
  exact ⟨isWakamatsuTiltingSubcategory_strictMap_right_of_adjunction R.adjILowerStarIShriek hY hI,
    isWakamatsuTiltingSubcategory_strictMap_of_adjointTriple
      R.adjJShriekJStar R.adjJStarJLowerStar hY hJ⟩

/-- **Converse gluing theorem**: for a recollement `R : Recollement A B C` with `A` and `C` having
enough projectives and `R.iShriek` exact (preserving finite colimits), if `Y` is a Wakamatsu
tilting subcategory of `B` satisfying `i_* i^!({}^⊥ Y) ⊆ Y` and `j_* j^*(Y) ⊆ Y`, then
`Y.map R.iShriek` and `Y.map R.jStar` are Wakamatsu tilting subcategories of `A` and `C`. -/
theorem isWakamatsuTiltingSubcategory_map_iShriek_and_jStar
    (R : Recollement A B C) [HasExt.{w₁} A] [HasExt.{w₂} B] [HasExt.{w₃} C]
    [EnoughProjectives A] [EnoughProjectives C] [PreservesFiniteColimits R.iShriek]
    {Y : ObjectProperty B} (hY : IsWakamatsuTiltingSubcategory.{w₂} Y)
    (hI : ∀ b, Y.posExtLeftOrthogonal.{w₂} b → Y (R.iLowerStar.obj (R.iShriek.obj b)))
    (hJ : ∀ b, Y b → Y (R.jLowerStar.obj (R.jStar.obj b))) :
    IsWakamatsuTiltingSubcategory.{w₁} (Y.map R.iShriek) ∧
      IsWakamatsuTiltingSubcategory.{w₃} (Y.map R.jStar) := by
  have := isWakamatsuTiltingSubcategory_strictMap_iShriek_and_jStar R hY hI hJ
  exact ⟨(isWakamatsuTiltingSubcategory_map_iff_strictMap Y R.iShriek).mpr this.1,
    (isWakamatsuTiltingSubcategory_map_iff_strictMap Y R.jStar).mpr this.2⟩

end TheoremMain2

end Papers.arxiv_2409_07026
