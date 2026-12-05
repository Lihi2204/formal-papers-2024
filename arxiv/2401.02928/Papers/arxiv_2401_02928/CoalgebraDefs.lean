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

public import Mathlib.Algebra.Category.CoalgCat.Basic
public import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.RingTheory.Coalgebra.Quotient
public import Mathlib.RingTheory.Flat.Basic

/-!
# Coalgebra Subcategories and Colimits in Comonoids and Coalgebras

This module formalizes the foundational coalgebra categories and cocompleteness results from
Leonid Positselski's paper *The categories of corings and coalgebras over a ring are locally
countably presentable*:

1. **Colimit creation in `Comon M` and `CommComon M`**:
   - For any monoidal category `M`, the forgetful functor `Comon.forget M : Comon M ⥤ M` creates
     all colimits (with no colimit preservation assumption on the tensor product, since `ε` and
     `Δ` map out of the colimit object).
   - For any braided monoidal category `M`, `CommComon.forget₂Comon M` is fully faithful,
     `CommComon.forget₂Comon M ⋙ Comon.forget M` creates all colimits, and `CommComon M` is
     closed under colimits in `Comon M` (and has and preserves colimits of any shape existing in
     `M`).
2. **Coalgebra subcategories (Sections 3 and 4)**:
   - `CommCoalgCat R` ($R\mathsf{-Cocom}$), `FlatCoalgCat R` ($R\mathsf{-Coalg}_{\mathsf{fl}}$),
     and `FlatCommCoalgCat R` ($R\mathsf{-Cocom}_{\mathsf{fl}}$) as full subcategories via
     `CategoryTheory.ObjectProperty.FullSubcategory`, together with their forgetful functors to
     `CoalgCat.{u} R` and `ModuleCat.{u} R`, and the equivalence
     `commCoalgEquivCommComon : CommCoalgCat R ≌ CommComon (ModuleCat.{u} R)`.
3. **Cocompleteness of `CoalgCat` and `CommCoalgCat` (Lemma 3.1)**:
   - Positselski's explicit coideal coequalizer construction showing `LinearMap.range (f - g)` is
     a coideal in `D` and `D ⧸ LinearMap.range (f - g)` is the coequalizer of `f, g` in
     `CoalgCat`.
   - Full creation, existence, and preservation of small colimits for `CoalgCat.{u} R` and
     `CommCoalgCat R`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj TensorProduct

universe w' w v₁ u₁ u v

/-! ### 1. Colimit creation in `Comon M` and `CommComon M` -/

section ComonColimits

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M]
variable {J : Type w} [Category.{w'} J]

/-- Induced counit morphism out of a colimit cocone `c` in `M` for `D ⋙ Comon.forget M`. -/
noncomputable def comonObjCounitOfColimit {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) : c.pt ⟶ 𝟙_ M :=
  hc.desc
    { pt := 𝟙_ M
      ι :=
        { app := fun j ↦ ε[(D.obj j).X]
          naturality := fun j₁ j₂ f ↦ by
            change (D.map f).hom ≫ ε[(D.obj j₂).X] = ε[(D.obj j₁).X] ≫ 𝟙 (𝟙_ M)
            rw [Category.comp_id, IsComonHom.hom_counit] } }

@[reassoc (attr := simp)]
theorem comonObjCounitOfColimit_fac {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) (j : J) :
    (c.ι.app j : (D.obj j).X ⟶ c.pt) ≫ comonObjCounitOfColimit hc = ε[(D.obj j).X] :=
  hc.fac _ j

/-- Induced comultiplication morphism out of a colimit cocone `c` in `M` for
`D ⋙ Comon.forget M`. -/
noncomputable def comonObjComulOfColimit {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) : c.pt ⟶ c.pt ⊗ c.pt :=
  hc.desc
    { pt := c.pt ⊗ c.pt
      ι :=
        { app := fun j ↦
            Δ[(D.obj j).X] ≫
              ((c.ι.app j : (D.obj j).X ⟶ c.pt) ⊗ₘ (c.ι.app j : (D.obj j).X ⟶ c.pt))
          naturality := fun j₁ j₂ f ↦ by
            let ι₁ : (D.obj j₁).X ⟶ c.pt := c.ι.app j₁
            let ι₂ : (D.obj j₂).X ⟶ c.pt := c.ι.app j₂
            change (D.map f).hom ≫ Δ[(D.obj j₂).X] ≫ (ι₂ ⊗ₘ ι₂) =
              (Δ[(D.obj j₁).X] ≫ (ι₁ ⊗ₘ ι₁)) ≫ 𝟙 (c.pt ⊗ c.pt)
            rw [Category.comp_id, IsComonHom.hom_comul_assoc, tensorHom_comp_tensorHom]
            have hf : (D.map f).hom ≫ ι₂ = ι₁ := c.w f
            rw [hf] } }

@[reassoc (attr := simp)]
theorem comonObjComulOfColimit_fac {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) (j : J) :
    (c.ι.app j : (D.obj j).X ⟶ c.pt) ≫ comonObjComulOfColimit hc =
      Δ[(D.obj j).X] ≫
        ((c.ι.app j : (D.obj j).X ⟶ c.pt) ⊗ₘ (c.ι.app j : (D.obj j).X ⟶ c.pt)) :=
  hc.fac _ j

/-- Canonical `ComonObj` structure on the cocone point `c.pt` of a colimit cocone for
`D ⋙ Comon.forget M`. -/
@[instance_reducible]
noncomputable def comonObjOfColimit {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) : ComonObj c.pt where
  counit := comonObjCounitOfColimit hc
  comul := comonObjComulOfColimit hc
  counit_comul := by
    refine hc.hom_ext fun j ↦ ?_
    let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
    have hε : ιj ≫ comonObjCounitOfColimit hc = ε[(D.obj j).X] :=
      comonObjCounitOfColimit_fac hc j
    have hΔ : ιj ≫ comonObjComulOfColimit hc = Δ[(D.obj j).X] ≫ (ιj ⊗ₘ ιj) :=
      comonObjComulOfColimit_fac hc j
    change ιj ≫ comonObjComulOfColimit hc ≫ comonObjCounitOfColimit hc ▷ c.pt =
      ιj ≫ (λ_ c.pt).inv
    rw [← Category.assoc, hΔ, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      hε, Category.comp_id, ComonObj.counit_comul_hom]
  comul_counit := by
    refine hc.hom_ext fun j ↦ ?_
    let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
    have hε : ιj ≫ comonObjCounitOfColimit hc = ε[(D.obj j).X] :=
      comonObjCounitOfColimit_fac hc j
    have hΔ : ιj ≫ comonObjComulOfColimit hc = Δ[(D.obj j).X] ≫ (ιj ⊗ₘ ιj) :=
      comonObjComulOfColimit_fac hc j
    change ιj ≫ comonObjComulOfColimit hc ≫ c.pt ◁ comonObjCounitOfColimit hc =
      ιj ≫ (ρ_ c.pt).inv
    rw [← Category.assoc, hΔ, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, hε, ComonObj.comul_counit_hom]
  comul_assoc := by
    refine hc.hom_ext fun j ↦ ?_
    let Xj := (D.obj j).X
    let ιj : Xj ⟶ c.pt := c.ι.app j
    have hΔ : ιj ≫ comonObjComulOfColimit hc = Δ[Xj] ≫ (ιj ⊗ₘ ιj) :=
      comonObjComulOfColimit_fac hc j
    have hL : ιj ⊗ₘ (Δ[Xj] ≫ (ιj ⊗ₘ ιj)) = (Xj ◁ Δ[Xj]) ≫ (ιj ⊗ₘ (ιj ⊗ₘ ιj)) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    have hR : (Δ[Xj] ≫ (ιj ⊗ₘ ιj)) ⊗ₘ ιj = (Δ[Xj] ▷ Xj) ≫ ((ιj ⊗ₘ ιj) ⊗ₘ ιj) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    change ιj ≫ comonObjComulOfColimit hc ≫ c.pt ◁ comonObjComulOfColimit hc =
      ιj ≫ comonObjComulOfColimit hc ≫ comonObjComulOfColimit hc ▷ c.pt ≫ (α_ c.pt c.pt c.pt).hom
    calc
      ιj ≫ comonObjComulOfColimit hc ≫ c.pt ◁ comonObjComulOfColimit hc
          = (ιj ≫ comonObjComulOfColimit hc) ≫ c.pt ◁ comonObjComulOfColimit hc := by
            rw [Category.assoc]
      _ = Δ[Xj] ≫ (ιj ⊗ₘ ιj) ≫ (𝟙 c.pt ⊗ₘ comonObjComulOfColimit hc) := by
            rw [hΔ, Category.assoc, id_tensorHom]
      _ = Δ[Xj] ≫ (ιj ⊗ₘ (ιj ≫ comonObjComulOfColimit hc)) := by
            rw [tensorHom_comp_tensorHom, Category.comp_id]
      _ = Δ[Xj] ≫ (Xj ◁ Δ[Xj]) ≫ (ιj ⊗ₘ (ιj ⊗ₘ ιj)) := by
            rw [hΔ, hL]
      _ = Δ[Xj] ≫ (Δ[Xj] ▷ Xj) ≫ (α_ Xj Xj Xj).hom ≫ (ιj ⊗ₘ (ιj ⊗ₘ ιj)) := by
            rw [ComonObj.comul_assoc_assoc]
      _ = Δ[Xj] ≫ (Δ[Xj] ▷ Xj) ≫ ((ιj ⊗ₘ ιj) ⊗ₘ ιj) ≫ (α_ c.pt c.pt c.pt).hom := by
            rw [associator_naturality]
      _ = Δ[Xj] ≫ ((Δ[Xj] ≫ (ιj ⊗ₘ ιj)) ⊗ₘ ιj) ≫ (α_ c.pt c.pt c.pt).hom := by
            simp only [Category.assoc, hR]
      _ = Δ[Xj] ≫ ((ιj ≫ comonObjComulOfColimit hc) ⊗ₘ ιj) ≫ (α_ c.pt c.pt c.pt).hom := by
            rw [← hΔ]
      _ = Δ[Xj] ≫ ((ιj ⊗ₘ ιj) ≫ (comonObjComulOfColimit hc ⊗ₘ 𝟙 c.pt)) ≫
            (α_ c.pt c.pt c.pt).hom := by
            rw [tensorHom_comp_tensorHom, Category.comp_id]
      _ = (Δ[Xj] ≫ (ιj ⊗ₘ ιj)) ≫ (comonObjComulOfColimit hc ⊗ₘ 𝟙 c.pt) ≫
            (α_ c.pt c.pt c.pt).hom := by
            simp only [Category.assoc]
      _ = ιj ≫ comonObjComulOfColimit hc ≫ comonObjComulOfColimit hc ▷ c.pt ≫
            (α_ c.pt c.pt c.pt).hom := by
            rw [← hΔ, Category.assoc, tensorHom_id]

theorem comonObjOfColimit_counit {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) :
    @ComonObj.counit M _ _ c.pt (comonObjOfColimit hc) = comonObjCounitOfColimit hc := by
  rfl

theorem comonObjOfColimit_comul {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) :
    @ComonObj.comul M _ _ c.pt (comonObjOfColimit hc) = comonObjComulOfColimit hc := by
  rfl

/-- Comonoid object on `c.pt` lifted from a colimit cocone `c` for `D ⋙ Comon.forget M`. -/
@[expose]
noncomputable def comonPtOfColimit {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) : Comon M :=
  { X := c.pt, comon := comonObjOfColimit hc }

/-- The cocone leg `c.ι.app j` is a comonoid morphism into `comonObjOfColimit hc`. -/
theorem isComonHom_colimitCocone_ι {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) (j : J) :
    @IsComonHom M _ _ (D.obj j).X c.pt _ (comonObjOfColimit hc) (c.ι.app j) := by
  let _ : ComonObj c.pt := comonObjOfColimit hc
  let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
  constructor
  · change ιj ≫ @ComonObj.counit M _ _ c.pt (comonObjOfColimit hc) = ε[(D.obj j).X]
    rw [comonObjOfColimit_counit]
    exact comonObjCounitOfColimit_fac hc j
  · change ιj ≫ @ComonObj.comul M _ _ c.pt (comonObjOfColimit hc) =
      Δ[(D.obj j).X] ≫ (ιj ⊗ₘ ιj)
    rw [comonObjOfColimit_comul]
    exact comonObjComulOfColimit_fac hc j

/-- Lifted cocone in `Comon M` associated to a colimit cocone `c` for `D ⋙ Comon.forget M`. -/
@[expose]
noncomputable def comonCoconeOfColimit {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) : Cocone D where
  pt := comonPtOfColimit hc
  ι :=
    { app := fun j ↦
        @Comon.Hom.mk M _ _ (D.obj j) (comonPtOfColimit hc) (c.ι.app j)
          (isComonHom_colimitCocone_ι hc j)
      naturality := fun j₁ j₂ f ↦ by
        apply Comon.ext
        let ι₁ : (D.obj j₁).X ⟶ c.pt := c.ι.app j₁
        let ι₂ : (D.obj j₂).X ⟶ c.pt := c.ι.app j₂
        change (D.map f).hom ≫ ι₂ = ι₁ ≫ 𝟙 c.pt
        rw [Category.comp_id]
        exact c.w f }

@[simp]
theorem comonCoconeOfColimit_pt_X {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) :
    (comonCoconeOfColimit hc).pt.X = c.pt := by
  rfl

@[simp]
theorem comonCoconeOfColimit_ι_app_hom {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) (j : J) :
    ((comonCoconeOfColimit hc).ι.app j).hom = c.ι.app j := by
  rfl

/-- The image of `comonCoconeOfColimit hc` under `Comon.forget M` is isomorphic to `c`. -/
noncomputable def mapComonCoconeOfColimitIso {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) :
    (Comon.forget M).mapCocone (comonCoconeOfColimit hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun j ↦ (Category.comp_id _).trans (comonCoconeOfColimit_ι_app_hom hc j)

/-- The lifted cocone `comonCoconeOfColimit hc` is a colimit cocone in `Comon M`. -/
noncomputable def isColimitComonCoconeOfColimit {D : J ⥤ Comon M}
    {c : Cocone (D ⋙ Comon.forget M)} (hc : IsColimit c) :
    IsColimit (comonCoconeOfColimit hc) :=
  { desc := fun s ↦
      Comon.Hom.mk' (M := comonPtOfColimit hc) (N := s.pt)
        (hc.desc ((Comon.forget M).mapCocone s))
        (hc.hom_ext fun j ↦ by
          let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
          let u : c.pt ⟶ s.pt.X := hc.desc ((Comon.forget M).mapCocone s)
          have hfac : ιj ≫ u = (s.ι.app j).hom := hc.fac ((Comon.forget M).mapCocone s) j
          have hε : ιj ≫ comonObjCounitOfColimit hc = ε[(D.obj j).X] :=
            comonObjCounitOfColimit_fac hc j
          change ιj ≫ u ≫ ε[s.pt.X] = ιj ≫ comonObjCounitOfColimit hc
          rw [← Category.assoc, hfac, IsComonHom.hom_counit, hε])
        (hc.hom_ext fun j ↦ by
          let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
          let u : c.pt ⟶ s.pt.X := hc.desc ((Comon.forget M).mapCocone s)
          have hfac : ιj ≫ u = (s.ι.app j).hom := hc.fac ((Comon.forget M).mapCocone s) j
          have hΔ : ιj ≫ comonObjComulOfColimit hc = Δ[(D.obj j).X] ≫ (ιj ⊗ₘ ιj) :=
            comonObjComulOfColimit_fac hc j
          change ιj ≫ u ≫ Δ[s.pt.X] = ιj ≫ comonObjComulOfColimit hc ≫ (u ⊗ₘ u)
          rw [← Category.assoc, hfac, IsComonHom.hom_comul, ← Category.assoc, hΔ, Category.assoc,
            tensorHom_comp_tensorHom, hfac])
    fac := fun s j ↦ Comon.ext (hc.fac ((Comon.forget M).mapCocone s) j)
    uniq := fun s m hm ↦ Comon.ext <| hc.uniq ((Comon.forget M).mapCocone s) m.hom fun j ↦
      congrArg Comon.Hom.hom (hm j) }

/-- `Comon.forget M` creates the colimit of any diagram `D : J ⥤ Comon M`. -/
@[instance_reducible]
noncomputable def comonForgetCreatesColimit (D : J ⥤ Comon M) :
    CreatesColimit D (Comon.forget M) :=
  createsColimitOfReflectsIso fun _ hc ↦
    { liftedCocone := comonCoconeOfColimit hc
      validLift := mapComonCoconeOfColimitIso hc
      makesColimit := isColimitComonCoconeOfColimit hc }

/-- `Comon.forget M` creates colimits of every shape `J`. -/
noncomputable scoped instance comonForgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (Comon.forget M) where
  CreatesColimit {D} := comonForgetCreatesColimit D

/-- `Comon.forget M` creates all colimits of size `{w, w'}`. -/
noncomputable scoped instance comonForgetCreatesColimitsOfSize :
    CreatesColimitsOfSize.{w, w'} (Comon.forget M) where
  CreatesColimitsOfShape := comonForgetCreatesColimitsOfShape

/-- If `M` has colimits of shape `J`, then `Comon M` has colimits of shape `J`. -/
scoped instance comonHasColimitsOfShape [HasColimitsOfShape J M] :
    HasColimitsOfShape J (Comon M) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (Comon.forget M)

/-- If `M` has colimits of size `{w, w'}`, then `Comon M` has colimits of size `{w, w'}`. -/
scoped instance comonHasColimitsOfSize [HasColimitsOfSize.{w, w'} M] :
    HasColimitsOfSize.{w, w'} (Comon M) :=
  hasColimits_of_hasColimits_createsColimits (Comon.forget M)

/-- If `M` has colimits of shape `J`, then `Comon.forget M` preserves colimits of shape `J`. -/
scoped instance comonForgetPreservesColimitsOfShape [HasColimitsOfShape J M] :
    PreservesColimitsOfShape J (Comon.forget M) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape (Comon.forget M)

/-- If `M` has colimits of size `{w, w'}`, then `Comon.forget M` preserves colimits of size
`{w, w'}`. -/
scoped instance comonForgetPreservesColimitsOfSize [HasColimitsOfSize.{w, w'} M] :
    PreservesColimitsOfSize.{w, w'} (Comon.forget M) :=
  preservesColimits_of_createsColimits_and_hasColimits (Comon.forget M)

end ComonColimits

section CommComonColimits

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory.{v₁} M] [BraidedCategory.{v₁} M]
variable {J : Type w} [Category.{w'} J]

/-- `CommComon.forget₂Comon M` is full. -/
scoped instance commComonForget₂ComonFull : (CommComon.forget₂Comon M).Full where
  map_surjective f := ⟨⟨f⟩, rfl⟩

/-- `CommComon.forget₂Comon M` is faithful. -/
scoped instance commComonForget₂ComonFaithful : (CommComon.forget₂Comon M).Faithful where
  map_injective h := InducedCategory.hom_ext h

/-- `CommComon.forget₂Comon M` reflects isomorphisms. -/
scoped instance commComonForget₂ComonReflectsIsomorphisms :
    (CommComon.forget₂Comon M).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (CommComon.forget₂Comon M)

/-- The property of a comonoid object in `M` being commutative. -/
def isCommComonProp (M : Type u₁) [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    [BraidedCategory.{v₁} M] : ObjectProperty (Comon M) :=
  fun A ↦ IsCommComonObj A.X

theorem isCommComonProp_def :
    isCommComonProp M = fun A : Comon M ↦ IsCommComonObj A.X := by
  rfl

@[simp]
theorem isCommComonProp_iff (A : Comon M) :
    isCommComonProp M A ↔ IsCommComonObj A.X := by
  rfl

instance isClosedUnderIsomorphisms_isCommComonProp :
    (isCommComonProp M).IsClosedUnderIsomorphisms where
  of_iso {A B} e hA := by
    rw [isCommComonProp_iff] at hA ⊢
    refine ⟨?_⟩
    have h₁ : e.inv.hom ≫ e.hom.hom = 𝟙 B.X := congrArg Comon.Hom.hom e.inv_hom_id
    have hcomul : e.hom.hom ≫ Δ[B.X] = Δ[A.X] ≫ (e.hom.hom ⊗ₘ e.hom.hom) :=
      IsComonHom.hom_comul e.hom.hom
    calc
      Δ[B.X] ≫ (β_ B.X B.X).hom
          = (e.inv.hom ≫ e.hom.hom) ≫ Δ[B.X] ≫ (β_ B.X B.X).hom := by rw [h₁, Category.id_comp]
      _ = e.inv.hom ≫ (e.hom.hom ≫ Δ[B.X]) ≫ (β_ B.X B.X).hom := by simp only [Category.assoc]
      _ = e.inv.hom ≫ Δ[A.X] ≫ (e.hom.hom ⊗ₘ e.hom.hom) ≫ (β_ B.X B.X).hom := by
            rw [hcomul, Category.assoc]
      _ = e.inv.hom ≫ Δ[A.X] ≫ (β_ A.X A.X).hom ≫ (e.hom.hom ⊗ₘ e.hom.hom) := by
            rw [BraidedCategory.braiding_naturality]
      _ = e.inv.hom ≫ (Δ[A.X] ≫ (β_ A.X A.X).hom) ≫ (e.hom.hom ⊗ₘ e.hom.hom) := by
            simp only [Category.assoc]
      _ = e.inv.hom ≫ Δ[A.X] ≫ (e.hom.hom ⊗ₘ e.hom.hom) := by
            rw [hA.comul_comm]
      _ = e.inv.hom ≫ e.hom.hom ≫ Δ[B.X] := by rw [← hcomul]
      _ = (e.inv.hom ≫ e.hom.hom) ≫ Δ[B.X] := by rw [Category.assoc]
      _ = Δ[B.X] := by rw [h₁, Category.id_comp]

/-- Equivalence between `CommComon M` and the full subcategory `(isCommComonProp M).FullSubcategory`
of `Comon M`. -/
def commComonEquivFullSubcategory (M : Type u₁) [Category.{v₁} M] [MonoidalCategory.{v₁} M]
    [BraidedCategory.{v₁} M] : CommComon M ≌ (isCommComonProp M).FullSubcategory where
  functor :=
    { obj := fun A ↦ ⟨A.toComon, (isCommComonProp_iff A.toComon).mpr A.comm⟩
      map := fun f ↦ ObjectProperty.homMk f.hom }
  inverse :=
    { obj := fun A ↦
        { X := A.obj.X, comon := A.obj.comon, comm := (isCommComonProp_iff A.obj).mp A.property }
      map := fun f ↦ ⟨f.hom⟩ }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    apply CommComon.hom_ext
    change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
    simp
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    apply ObjectProperty.hom_ext
    apply Comon.ext
    change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
    simp
  functor_unitIso_comp := fun A ↦ by
    apply ObjectProperty.hom_ext
    apply Comon.ext
    change 𝟙 A.toComon.X ≫ 𝟙 A.toComon.X = 𝟙 A.toComon.X
    simp

/-- Compatibility isomorphism between `(commComonEquivFullSubcategory M).functor ⋙ ι` and
`CommComon.forget₂Comon M`. -/
noncomputable def commComonEquivFullSubcategoryCompιIso (M : Type u₁) [Category.{v₁} M]
    [MonoidalCategory.{v₁} M] [BraidedCategory.{v₁} M] :
    (commComonEquivFullSubcategory M).functor ⋙ (isCommComonProp M).ι ≅
      CommComon.forget₂Comon M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    apply Comon.ext
    change f.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.hom
    simp

/-- For any diagram `D : J ⥤ CommComon M` and any colimit cocone `c` for
`D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M` in `M`, the lifted comonoid `comonObjOfColimit`
on `c.pt` is commutative. -/
theorem isCommComonObj_of_isColimit {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c) :
    @IsCommComonObj M _ _ _ c.pt
      (comonObjOfColimit (D := D ⋙ CommComon.forget₂Comon M) hc) := by
  let _ : ComonObj c.pt := comonObjOfColimit (D := D ⋙ CommComon.forget₂Comon M) hc
  refine ⟨hc.hom_ext fun j ↦ ?_⟩
  let ιj : (D.obj j).X ⟶ c.pt := c.ι.app j
  have hΔ : ιj ≫ Δ[c.pt] = Δ[(D.obj j).X] ≫ (ιj ⊗ₘ ιj) :=
    comonObjComulOfColimit_fac (D := D ⋙ CommComon.forget₂Comon M) hc j
  change ιj ≫ Δ[c.pt] ≫ (β_ c.pt c.pt).hom = ιj ≫ Δ[c.pt]
  rw [← Category.assoc, hΔ, Category.assoc, BraidedCategory.braiding_naturality,
    IsCommComonObj.comul_comm_assoc, ← hΔ]

/-- Commutative comonoid object on `c.pt` lifted from a colimit cocone `c` for
`D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M`. -/
@[expose]
noncomputable def commComonPtOfColimit {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c) :
    CommComon M :=
  @CommComon.mk M _ _ _ c.pt
    (comonObjOfColimit (D := D ⋙ CommComon.forget₂Comon M) hc) (isCommComonObj_of_isColimit hc)

/-- The cocone leg `c.ι.app j` is a comonoid morphism into `commComonPtOfColimit hc`. -/
theorem isComonHom_commColimitCocone_ι {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c)
    (j : J) :
    @IsComonHom M _ _ (D.obj j).toComon.X c.pt _
      (comonObjOfColimit (D := D ⋙ CommComon.forget₂Comon M) hc) (c.ι.app j) :=
  isComonHom_colimitCocone_ι (D := D ⋙ CommComon.forget₂Comon M) hc j

/-- Lifted cocone in `CommComon M` associated to a colimit cocone `c` for
`D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M`. -/
@[expose]
noncomputable def commComonCoconeOfColimit {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c) :
    Cocone D where
  pt := commComonPtOfColimit hc
  ι :=
    { app := fun j ↦
        ⟨@Comon.Hom.mk M _ _ (D.obj j).toComon (commComonPtOfColimit hc).toComon (c.ι.app j)
          (isComonHom_commColimitCocone_ι hc j)⟩
      naturality := fun j₁ j₂ f ↦ by
        apply CommComon.hom_ext
        let ι₁ : (D.obj j₁).toComon.X ⟶ c.pt := c.ι.app j₁
        let ι₂ : (D.obj j₂).toComon.X ⟶ c.pt := c.ι.app j₂
        change (D.map f).hom.hom ≫ ι₂ = ι₁ ≫ 𝟙 c.pt
        rw [Category.comp_id]
        exact c.w f }

@[simp]
theorem commComonCoconeOfColimit_pt_X {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c) :
    (commComonCoconeOfColimit hc).pt.X = c.pt := by
  rfl

@[simp]
theorem commComonCoconeOfColimit_ι_app_hom_hom {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c) (j : J) :
    ((commComonCoconeOfColimit hc).ι.app j).hom.hom = c.ι.app j := by
  rfl

/-- The image of `commComonCoconeOfColimit hc` under the forgetful functor to `M` is
isomorphic to `c`. -/
noncomputable def mapCommComonCoconeOfColimitIso {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c) :
    (CommComon.forget₂Comon M ⋙ Comon.forget M).mapCocone (commComonCoconeOfColimit hc) ≅ c :=
  Cocone.ext (Iso.refl _) fun j ↦
    (Category.comp_id _).trans (commComonCoconeOfColimit_ι_app_hom_hom hc j)

/-- The lifted cocone `commComonCoconeOfColimit hc` is a colimit cocone in `CommComon M`. -/
noncomputable def isColimitCommComonCoconeOfColimit {D : J ⥤ CommComon M}
    {c : Cocone (D ⋙ CommComon.forget₂Comon M ⋙ Comon.forget M)} (hc : IsColimit c) :
    IsColimit (commComonCoconeOfColimit hc) :=
  let d : Cocone (D ⋙ CommComon.forget₂Comon M) :=
    comonCoconeOfColimit (D := D ⋙ CommComon.forget₂Comon M) hc
  let hd : IsColimit d :=
    isColimitComonCoconeOfColimit (D := D ⋙ CommComon.forget₂Comon M) hc
  { desc := fun s ↦ ⟨hd.desc ((CommComon.forget₂Comon M).mapCocone s)⟩
    fac := fun s j ↦ CommComon.hom_ext _ _ <|
      congrArg Comon.Hom.hom (hd.fac ((CommComon.forget₂Comon M).mapCocone s) j)
    uniq := fun s m hm ↦ CommComon.hom_ext _ _ <| congrArg Comon.Hom.hom <|
      hd.uniq ((CommComon.forget₂Comon M).mapCocone s) m.hom fun j ↦
        congrArg InducedCategory.Hom.hom (hm j) }

/-- `CommComon.forget₂Comon M ⋙ Comon.forget M` creates the colimit of any diagram
`D : J ⥤ CommComon M`. -/
@[instance_reducible]
noncomputable def commComonForgetCreatesColimit (D : J ⥤ CommComon M) :
    CreatesColimit D (CommComon.forget₂Comon M ⋙ Comon.forget M) :=
  createsColimitOfReflectsIso fun _ hc ↦
    { liftedCocone := commComonCoconeOfColimit hc
      validLift := mapCommComonCoconeOfColimitIso hc
      makesColimit := isColimitCommComonCoconeOfColimit hc }

/-- `CommComon.forget₂Comon M ⋙ Comon.forget M` creates colimits of every shape `J`. -/
noncomputable scoped instance commComonForgetCreatesColimitsOfShape :
    CreatesColimitsOfShape J (CommComon.forget₂Comon M ⋙ Comon.forget M) where
  CreatesColimit {D} := commComonForgetCreatesColimit D

/-- `CommComon.forget₂Comon M ⋙ Comon.forget M` creates all colimits of size `{w, w'}`. -/
noncomputable scoped instance commComonForgetCreatesColimitsOfSize :
    CreatesColimitsOfSize.{w, w'} (CommComon.forget₂Comon M ⋙ Comon.forget M) where
  CreatesColimitsOfShape := commComonForgetCreatesColimitsOfShape

/-- When `M` has colimits of shape `J`, the property of being commutative is closed under
colimits of shape `J` in `Comon M`. -/
instance isClosedUnderColimitsOfShape_isCommComonProp [HasColimitsOfShape J M] :
    (isCommComonProp M).IsClosedUnderColimitsOfShape J :=
  ObjectProperty.IsClosedUnderColimitsOfShape.mk' fun A hA ↦ by
    rcases hA with ⟨F, hF⟩
    have hc : IsColimit ((Comon.forget M).mapCocone (colimit.cocone F)) :=
      isColimitOfPreserves (Comon.forget M) (colimit.isColimit F)
    rw [isCommComonProp_iff]
    refine ⟨hc.hom_ext fun j ↦ ?_⟩
    have hj : IsCommComonObj (F.obj j).X := (isCommComonProp_iff _).mp (hF j)
    let ιj : (F.obj j).X ⟶ (colimit F).X := (colimit.ι F j).hom
    have hΔ : ιj ≫ Δ[(colimit F).X] = Δ[(F.obj j).X] ≫ (ιj ⊗ₘ ιj) :=
      IsComonHom.hom_comul (colimit.ι F j).hom
    change ιj ≫ Δ[(colimit F).X] ≫ (β_ (colimit F).X (colimit F).X).hom = ιj ≫ Δ[(colimit F).X]
    rw [← Category.assoc, hΔ, Category.assoc, BraidedCategory.braiding_naturality,
      hj.comul_comm_assoc, ← hΔ]

/-- When `M` has colimits of shape `J`, `CommComon.forget₂Comon M` creates colimits of shape
`J`. -/
noncomputable scoped instance commComonForget₂ComonCreatesColimitsOfShape
    [HasColimitsOfShape J M] :
    CreatesColimitsOfShape J (CommComon.forget₂Comon M) :=
  have : CreatesColimitsOfShape J (commComonEquivFullSubcategory M).functor :=
    (Functor.createsColimitsOfIsEquivalence _).CreatesColimitsOfShape
  createsColimitsOfShapeOfNatIso (commComonEquivFullSubcategoryCompιIso M)

/-- If `M` has colimits of shape `J`, then `CommComon M` has colimits of shape `J`. -/
scoped instance commComonHasColimitsOfShape [HasColimitsOfShape J M] :
    HasColimitsOfShape J (CommComon M) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (CommComon.forget₂Comon M ⋙ Comon.forget M)

/-- If `M` has colimits of size `{w, w'}`, then `CommComon M` has colimits of size `{w, w'}`. -/
scoped instance commComonHasColimitsOfSize [HasColimitsOfSize.{w, w'} M] :
    HasColimitsOfSize.{w, w'} (CommComon M) :=
  hasColimits_of_hasColimits_createsColimits (CommComon.forget₂Comon M ⋙ Comon.forget M)

/-- If `M` has colimits of shape `J`, then `CommComon.forget₂Comon M ⋙ Comon.forget M`
preserves colimits of shape `J`. -/
scoped instance commComonForgetPreservesColimitsOfShape [HasColimitsOfShape J M] :
    PreservesColimitsOfShape J (CommComon.forget₂Comon M ⋙ Comon.forget M) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
    (CommComon.forget₂Comon M ⋙ Comon.forget M)

/-- If `M` has colimits of size `{w, w'}`, then `CommComon.forget₂Comon M ⋙ Comon.forget M`
preserves colimits of size `{w, w'}`. -/
scoped instance commComonForgetPreservesColimitsOfSize [HasColimitsOfSize.{w, w'} M] :
    PreservesColimitsOfSize.{w, w'} (CommComon.forget₂Comon M ⋙ Comon.forget M) :=
  preservesColimits_of_createsColimits_and_hasColimits
    (CommComon.forget₂Comon M ⋙ Comon.forget M)

/-- If `M` has colimits of shape `J`, then `CommComon.forget₂Comon M` preserves colimits of shape
`J`. -/
scoped instance commComonForget₂ComonPreservesColimitsOfShape [HasColimitsOfShape J M] :
    PreservesColimitsOfShape J (CommComon.forget₂Comon M) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
    (CommComon.forget₂Comon M)

end CommComonColimits

/-! ### 2. Coalgebra Subcategories (Sections 3 and 4) -/

section CoalgebraSubcategories

variable (R : Type u) [CommRing R]

/-- The forgetful functor `CoalgCat.{v} R ⥤ ModuleCat.{v} R` reflects isomorphisms. -/
scoped instance coalgCatForget₂ReflectsIsomorphisms :
    (forget₂ (CoalgCat.{v} R) (ModuleCat.{v} R)).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso ((forget (CoalgCat.{v} R)).map f) :=
      (forget (ModuleCat.{v} R)).map_isIso ((forget₂ (CoalgCat.{v} R) (ModuleCat.{v} R)).map f)
    exact isIso_of_reflects_iso f (forget (CoalgCat.{v} R))

/-- The object property of cocommutative `R`-coalgebras inside `CoalgCat.{u} R`. -/
def isCocommCoalgProp : ObjectProperty (CoalgCat.{u} R) :=
  fun C ↦ Coalgebra.IsCocomm R C

theorem isCocommCoalgProp_def :
    isCocommCoalgProp R = fun C : CoalgCat.{u} R ↦ Coalgebra.IsCocomm R C := by
  rfl

@[simp]
theorem isCocommCoalgProp_iff (C : CoalgCat.{u} R) :
    isCocommCoalgProp R C ↔ Coalgebra.IsCocomm R C := by
  rfl

instance isClosedUnderIsomorphisms_isCocommCoalgProp :
    (isCocommCoalgProp R).IsClosedUnderIsomorphisms where
  of_iso {C D} e hC := by
    rw [isCocommCoalgProp_iff] at hC ⊢
    refine ⟨LinearMap.ext fun d ↦ ?_⟩
    have hfg : e.hom.toCoalgHom (e.inv.toCoalgHom d) = d :=
      congrArg (fun φ : D ⟶ D ↦ φ.toCoalgHom d) e.inv_hom_id
    have hcomul : ∀ x : C,
        TensorProduct.map e.hom.toCoalgHom.toLinearMap e.hom.toCoalgHom.toLinearMap
          (Coalgebra.comul x) = Coalgebra.comul (e.hom.toCoalgHom x) :=
      fun x ↦ congrArg (fun φ : C →ₗ[R] (TensorProduct R D D) ↦ φ x)
        e.hom.toCoalgHom.map_comp_comul
    calc
      (TensorProduct.comm R D D) (Coalgebra.comul d)
          = (TensorProduct.comm R D D)
              (Coalgebra.comul (e.hom.toCoalgHom (e.inv.toCoalgHom d))) := by rw [hfg]
      _ = (TensorProduct.comm R D D)
            (TensorProduct.map e.hom.toCoalgHom.toLinearMap e.hom.toCoalgHom.toLinearMap
              (Coalgebra.comul (e.inv.toCoalgHom d))) := by
            rw [hcomul]
      _ = TensorProduct.map e.hom.toCoalgHom.toLinearMap e.hom.toCoalgHom.toLinearMap
            ((TensorProduct.comm R C C) (Coalgebra.comul (e.inv.toCoalgHom d))) := by
            symm
            exact TensorProduct.map_comm _ _ _
      _ = TensorProduct.map e.hom.toCoalgHom.toLinearMap e.hom.toCoalgHom.toLinearMap
            (Coalgebra.comul (e.inv.toCoalgHom d)) := by
            rw [Coalgebra.comm_comul]
      _ = Coalgebra.comul (e.hom.toCoalgHom (e.inv.toCoalgHom d)) := by
            rw [hcomul]
      _ = Coalgebra.comul d := by rw [hfg]

/-- The category $R\mathsf{-Cocom}$ of coassociative, counital, cocommutative $R$-coalgebras. -/
abbrev CommCoalgCat := (isCocommCoalgProp R).FullSubcategory

namespace CommCoalgCat

/-- Construct an object of `CommCoalgCat R` from a cocommutative `R`-coalgebra. -/
@[expose]
def of (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Coalgebra.IsCocomm R C] : CommCoalgCat R :=
  ⟨CoalgCat.of R C, (isCocommCoalgProp_iff R (CoalgCat.of R C)).mpr inferInstance⟩

theorem of_def (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Coalgebra.IsCocomm R C] :
    CommCoalgCat.of R C =
      ⟨CoalgCat.of R C, (isCocommCoalgProp_iff R (CoalgCat.of R C)).mpr inferInstance⟩ :=
  rfl

@[simp]
theorem of_obj (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Coalgebra.IsCocomm R C] :
    (CommCoalgCat.of R C).obj = CoalgCat.of R C :=
  rfl

variable {R} in
/-- Construct a morphism in `CommCoalgCat R` from a `CoalgHom`. -/
@[expose]
def ofHom {C D : Type u} [AddCommGroup C] [Module R C]
    [Coalgebra R C] [Coalgebra.IsCocomm R C] [AddCommGroup D] [Module R D] [Coalgebra R D]
    [Coalgebra.IsCocomm R D] (f : C →ₗc[R] D) :
    CommCoalgCat.of R C ⟶ CommCoalgCat.of R D :=
  ObjectProperty.homMk (CoalgCat.ofHom f)

variable {R} in
theorem ofHom_def {C D : Type u} [AddCommGroup C] [Module R C]
    [Coalgebra R C] [Coalgebra.IsCocomm R C] [AddCommGroup D] [Module R D] [Coalgebra R D]
    [Coalgebra.IsCocomm R D] (f : C →ₗc[R] D) :
    CommCoalgCat.ofHom f = ObjectProperty.homMk (CoalgCat.ofHom f) :=
  rfl

variable {R} in
@[simp]
theorem ofHom_hom {C D : Type u} [AddCommGroup C] [Module R C]
    [Coalgebra R C] [Coalgebra.IsCocomm R C] [AddCommGroup D] [Module R D] [Coalgebra R D]
    [Coalgebra.IsCocomm R D] (f : C →ₗc[R] D) :
    (CommCoalgCat.ofHom f).hom = CoalgCat.ofHom f :=
  rfl

variable {R} in
scoped instance instIsCocomm (C : CommCoalgCat R) :
    Coalgebra.IsCocomm R C.obj :=
  (isCocommCoalgProp_iff R C.obj).mp C.property

/-- The full inclusion functor $R\mathsf{-Cocom} \hookrightarrow R\mathsf{-Coalg}$. -/
@[expose]
def forgetToCoalg : CommCoalgCat R ⥤ CoalgCat.{u} R :=
  (isCocommCoalgProp R).ι

theorem forgetToCoalg_def :
    forgetToCoalg R = (isCocommCoalgProp R).ι :=
  rfl

@[simp]
theorem forgetToCoalg_obj (C : CommCoalgCat R) :
    (forgetToCoalg R).obj C = C.obj :=
  rfl

@[simp]
theorem forgetToCoalg_map {C D : CommCoalgCat R} (f : C ⟶ D) :
    (forgetToCoalg R).map f = f.hom :=
  rfl

instance : (forgetToCoalg R).Full := ObjectProperty.full_ι _
instance : (forgetToCoalg R).Faithful := ObjectProperty.faithful_ι _

/-- The forgetful functor $R\mathsf{-Cocom} \to R\mathsf{-Mod}$. -/
@[expose]
def forgetToMod : CommCoalgCat R ⥤ ModuleCat.{u} R :=
  forgetToCoalg R ⋙ forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)

theorem forgetToMod_def :
    forgetToMod R = forgetToCoalg R ⋙ forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R) :=
  rfl

@[simp]
theorem forgetToMod_obj (C : CommCoalgCat R) :
    (forgetToMod R).obj C = ↧C.obj :=
  rfl

@[simp]
theorem forgetToMod_map {C D : CommCoalgCat R} (f : C ⟶ D) :
    (forgetToMod R).map f = ModuleCat.ofHom (f.hom.toCoalgHom : C.obj →ₗ[R] D.obj) :=
  rfl

instance : (forgetToMod R).Faithful :=
  Functor.Faithful.comp (forgetToCoalg R) (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

instance : (forgetToMod R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (forgetToCoalg R) (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

end CommCoalgCat

variable {R} in
/-- An `R`-coalgebra `X` is cocommutative if and only if `ModuleCat.of R X` is a commutative
comonoid object in `ModuleCat.{u} R`. -/
theorem isCocomm_iff_isCommComonObj (X : CoalgCat.{u} R) :
    Coalgebra.IsCocomm R X ↔ IsCommComonObj (ModuleCat.of R X) := by
  constructor
  · intro hX
    refine ⟨ModuleCat.hom_ext ?_⟩
    exact Coalgebra.comm_comp_comul R X
  · intro hX
    refine ⟨ModuleCat.hom_ext_iff.mp hX.comul_comm⟩

variable {R} in
/-- A comonoid object `X` in `ModuleCat.{u} R` gives a cocommutative coalgebra
`CoalgCat.ofComonObj X.X` if and only if `X` is a commutative comonoid object. -/
theorem isCocomm_ofComonObj_iff (X : Comon (ModuleCat.{u} R)) :
    Coalgebra.IsCocomm R (CoalgCat.ofComonObj X.X) ↔ IsCommComonObj X.X := by
  constructor
  · intro hX
    refine ⟨ModuleCat.hom_ext ?_⟩
    exact hX.comm_comp_comul
  · intro hX
    refine ⟨ModuleCat.hom_ext_iff.mp hX.comul_comm⟩

/-- Equivalence of categories between cocommutative `R`-coalgebras `CommCoalgCat R` and
commutative comonoid objects `CommComon (ModuleCat.{u} R)`. -/
@[expose]
noncomputable def commCoalgEquivCommComon : CommCoalgCat R ≌ CommComon (ModuleCat.{u} R) where
  functor :=
    { obj := fun C ↦
        { X := ModuleCat.of R C.obj
          comon := inferInstance
          comm := (isCocomm_iff_isCommComonObj C.obj).mp
            ((isCocommCoalgProp_iff R C.obj).mp C.property) }
      map := fun f ↦
        ⟨(CoalgCat.comonEquivalence (R := R)).functor.map f.hom⟩ }
  inverse :=
    { obj := fun A ↦
        ⟨CoalgCat.ofComonObj A.X,
          (isCocommCoalgProp_iff R _).mpr ((isCocomm_ofComonObj_iff A.toComon).mpr A.comm)⟩
      map := fun f ↦
        ObjectProperty.homMk ((CoalgCat.comonEquivalence (R := R)).inverse.map f.hom) }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    apply ObjectProperty.hom_ext
    apply CoalgCat.hom_ext
    rfl
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    apply CommComon.hom_ext
    rfl
  functor_unitIso_comp := fun _ ↦ by
    apply CommComon.hom_ext
    rfl

@[simp]
theorem commCoalgEquivCommComon_functor_obj_X (C : CommCoalgCat R) :
    ((commCoalgEquivCommComon R).functor.obj C).X = ModuleCat.of R C.obj :=
  rfl

@[simp]
theorem commCoalgEquivCommComon_functor_map_hom {C D : CommCoalgCat R} (f : C ⟶ D) :
    ((commCoalgEquivCommComon R).functor.map f).hom.hom =
      ModuleCat.ofHom (f.hom.toCoalgHom : C.obj →ₗ[R] D.obj) :=
  rfl

@[simp]
theorem commCoalgEquivCommComon_inverse_obj_obj (A : CommComon (ModuleCat.{u} R)) :
    ((commCoalgEquivCommComon R).inverse.obj A).obj = CoalgCat.ofComonObj A.X :=
  rfl

theorem commCoalgEquivCommComon_inverse_map_hom_toCoalgHom
    {A B : CommComon (ModuleCat.{u} R)} (f : A ⟶ B) :
    (((commCoalgEquivCommComon R).inverse.map f).hom.toCoalgHom.toLinearMap :
        CoalgCat.ofComonObj A.X →ₗ[R] CoalgCat.ofComonObj B.X) = f.hom.hom.hom :=
  rfl

theorem commCoalgEquivCommComon_inverse_map_hom_apply
    {A B : CommComon (ModuleCat.{u} R)} (f : A ⟶ B) (a : CoalgCat.ofComonObj A.X) :
    ((commCoalgEquivCommComon R).inverse.map f).hom.toCoalgHom a = f.hom.hom a :=
  rfl

/-- Compatibility isomorphism identifying `CoalgCat.comonEquivalence.functor ⋙ Comon.forget`
with `forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)`. -/
noncomputable def coalgForgetIsoComonForget :
    (CoalgCat.comonEquivalence (R := R)).functor ⋙ Comon.forget (ModuleCat.{u} R) ≅
      forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

/-- Compatibility isomorphism between `(commCoalgEquivCommComon R).functor ⋙ forget₂Comon`
and `CommCoalgCat.forgetToCoalg R ⋙ CoalgCat.comonEquivalence.functor`. -/
noncomputable def commCoalgEquivCommComonForget₂ComonIso :
    (commCoalgEquivCommComon R).functor ⋙ CommComon.forget₂Comon (ModuleCat.{u} R) ≅
      CommCoalgCat.forgetToCoalg R ⋙ (CoalgCat.comonEquivalence (R := R)).functor :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    apply Comon.ext
    rfl

/-- Compatibility isomorphism identifying
`(commCoalgEquivCommComon R).functor ⋙ forget₂Comon ⋙ Comon.forget` with
`CommCoalgCat.forgetToMod R`. -/
noncomputable def commCoalgEquivCommComonForgetIso :
    (commCoalgEquivCommComon R).functor ⋙
        (CommComon.forget₂Comon (ModuleCat.{u} R) ⋙ Comon.forget (ModuleCat.{u} R)) ≅
      CommCoalgCat.forgetToMod R :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by rfl

/-- Compatibility isomorphism identifying `(commCoalgEquivCommComon R).inverse ⋙ forgetToMod`
with `CommComon.forget₂Comon ⋙ Comon.forget`. -/
noncomputable def commCoalgEquivCommComonInverseForgetIso :
    (commCoalgEquivCommComon R).inverse ⋙ CommCoalgCat.forgetToMod R ≅
      CommComon.forget₂Comon (ModuleCat.{u} R) ⋙ Comon.forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by rfl

/-- The object property of `R`-coalgebras whose underlying `R`-module is flat. -/
def isFlatCoalgProp : ObjectProperty (CoalgCat.{u} R) :=
  fun C ↦ Module.Flat R C

theorem isFlatCoalgProp_def :
    isFlatCoalgProp R = fun C : CoalgCat.{u} R ↦ Module.Flat R C := by
  rfl

@[simp]
theorem isFlatCoalgProp_iff (C : CoalgCat.{u} R) :
    isFlatCoalgProp R C ↔ Module.Flat R C := by
  rfl

instance isClosedUnderIsomorphisms_isFlatCoalgProp :
    (isFlatCoalgProp R).IsClosedUnderIsomorphisms where
  of_iso {C _} e hC := by
    have : Module.Flat R C := (isFlatCoalgProp_iff R C).mp hC
    exact (isFlatCoalgProp_iff R _).mpr
      (Module.Flat.of_linearEquiv e.toCoalgEquiv.symm.toLinearEquiv)

/-- The category $R\mathsf{-Coalg}_{\mathsf{fl}}$ of $R$-flat coassociative, counital
$R$-coalgebras. -/
abbrev FlatCoalgCat := (isFlatCoalgProp R).FullSubcategory

namespace FlatCoalgCat

/-- Construct an object of `FlatCoalgCat R` from a flat `R`-coalgebra. -/
@[expose]
def of (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Module.Flat R C] : FlatCoalgCat R :=
  ⟨CoalgCat.of R C, (isFlatCoalgProp_iff R (CoalgCat.of R C)).mpr inferInstance⟩

theorem of_def (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Module.Flat R C] :
    FlatCoalgCat.of R C =
      ⟨CoalgCat.of R C, (isFlatCoalgProp_iff R (CoalgCat.of R C)).mpr inferInstance⟩ :=
  rfl

@[simp]
theorem of_obj (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Module.Flat R C] :
    (FlatCoalgCat.of R C).obj = CoalgCat.of R C :=
  rfl

variable {R} in
scoped instance instModuleFlat (C : FlatCoalgCat R) :
    Module.Flat R C.obj :=
  (isFlatCoalgProp_iff R C.obj).mp C.property

/-- The full inclusion functor $R\mathsf{-Coalg}_{\mathsf{fl}} \hookrightarrow R\mathsf{-Coalg}$.
-/
@[expose]
def forgetToCoalg : FlatCoalgCat R ⥤ CoalgCat.{u} R :=
  (isFlatCoalgProp R).ι

theorem forgetToCoalg_def :
    forgetToCoalg R = (isFlatCoalgProp R).ι :=
  rfl

@[simp]
theorem forgetToCoalg_obj (C : FlatCoalgCat R) :
    (forgetToCoalg R).obj C = C.obj :=
  rfl

@[simp]
theorem forgetToCoalg_map {C D : FlatCoalgCat R} (f : C ⟶ D) :
    (forgetToCoalg R).map f = f.hom :=
  rfl

instance : (forgetToCoalg R).Full := ObjectProperty.full_ι _
instance : (forgetToCoalg R).Faithful := ObjectProperty.faithful_ι _

/-- The forgetful functor $R\mathsf{-Coalg}_{\mathsf{fl}} \to R\mathsf{-Mod}$. -/
@[expose]
def forgetToMod : FlatCoalgCat R ⥤ ModuleCat.{u} R :=
  forgetToCoalg R ⋙ forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)

theorem forgetToMod_def :
    forgetToMod R = forgetToCoalg R ⋙ forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R) :=
  rfl

@[simp]
theorem forgetToMod_obj (C : FlatCoalgCat R) :
    (forgetToMod R).obj C = ↧C.obj :=
  rfl

@[simp]
theorem forgetToMod_map {C D : FlatCoalgCat R} (f : C ⟶ D) :
    (forgetToMod R).map f = ModuleCat.ofHom (f.hom.toCoalgHom : C.obj →ₗ[R] D.obj) :=
  rfl

instance : (forgetToMod R).Faithful :=
  Functor.Faithful.comp (forgetToCoalg R) (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

instance : (forgetToMod R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (forgetToCoalg R) (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

end FlatCoalgCat

/-- The object property of cocommutative `R`-coalgebras whose underlying `R`-module is flat. -/
def isFlatCommCoalgProp : ObjectProperty (CommCoalgCat R) :=
  fun C ↦ Module.Flat R C.obj

theorem isFlatCommCoalgProp_def :
    isFlatCommCoalgProp R = fun C : CommCoalgCat R ↦ Module.Flat R C.obj := by
  rfl

@[simp]
theorem isFlatCommCoalgProp_iff (C : CommCoalgCat R) :
    isFlatCommCoalgProp R C ↔ Module.Flat R C.obj := by
  rfl

instance isClosedUnderIsomorphisms_isFlatCommCoalgProp :
    (isFlatCommCoalgProp R).IsClosedUnderIsomorphisms where
  of_iso {C _} e hC := by
    have : Module.Flat R ((CommCoalgCat.forgetToCoalg R).obj C) :=
      (isFlatCommCoalgProp_iff R C).mp hC
    exact (isFlatCommCoalgProp_iff R _).mpr <| Module.Flat.of_linearEquiv
      ((CommCoalgCat.forgetToCoalg R).mapIso e).toCoalgEquiv.symm.toLinearEquiv

/-- The category $R\mathsf{-Cocom}_{\mathsf{fl}}$ of $R$-flat coassociative, counital,
cocommutative $R$-coalgebras. -/
abbrev FlatCommCoalgCat := (isFlatCommCoalgProp R).FullSubcategory

namespace FlatCommCoalgCat

/-- Construct an object of `FlatCommCoalgCat R` from a flat cocommutative `R`-coalgebra. -/
@[expose]
def of (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Coalgebra.IsCocomm R C] [Module.Flat R C] : FlatCommCoalgCat R :=
  ⟨CommCoalgCat.of R C,
    (isFlatCommCoalgProp_iff R (CommCoalgCat.of R C)).mpr
      (show Module.Flat R C from inferInstance)⟩

theorem of_def (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Coalgebra.IsCocomm R C] [Module.Flat R C] :
    FlatCommCoalgCat.of R C =
      ⟨CommCoalgCat.of R C,
        (isFlatCommCoalgProp_iff R (CommCoalgCat.of R C)).mpr
          (show Module.Flat R C from inferInstance)⟩ :=
  rfl

@[simp]
theorem of_obj (C : Type u) [AddCommGroup C] [Module R C] [Coalgebra R C]
    [Coalgebra.IsCocomm R C] [Module.Flat R C] :
    (FlatCommCoalgCat.of R C).obj = CommCoalgCat.of R C :=
  rfl

variable {R} in
scoped instance instModuleFlat (C : FlatCommCoalgCat R) :
    Module.Flat R C.obj.obj :=
  (isFlatCommCoalgProp_iff R C.obj).mp C.property

/-- The full inclusion functor
$R\mathsf{-Cocom}_{\mathsf{fl}} \hookrightarrow R\mathsf{-Cocom}$. -/
@[expose]
def forgetToCommCoalg : FlatCommCoalgCat R ⥤ CommCoalgCat R :=
  (isFlatCommCoalgProp R).ι

theorem forgetToCommCoalg_def :
    forgetToCommCoalg R = (isFlatCommCoalgProp R).ι :=
  rfl

@[simp]
theorem forgetToCommCoalg_obj (C : FlatCommCoalgCat R) :
    (forgetToCommCoalg R).obj C = C.obj :=
  rfl

@[simp]
theorem forgetToCommCoalg_map {C D : FlatCommCoalgCat R} (f : C ⟶ D) :
    (forgetToCommCoalg R).map f = f.hom :=
  rfl

instance : (forgetToCommCoalg R).Full := ObjectProperty.full_ι _
instance : (forgetToCommCoalg R).Faithful := ObjectProperty.faithful_ι _

/-- The full inclusion functor
$R\mathsf{-Cocom}_{\mathsf{fl}} \hookrightarrow R\mathsf{-Coalg}$. -/
@[expose]
def forgetToCoalg : FlatCommCoalgCat R ⥤ CoalgCat.{u} R :=
  forgetToCommCoalg R ⋙ CommCoalgCat.forgetToCoalg R

theorem forgetToCoalg_def :
    forgetToCoalg R = forgetToCommCoalg R ⋙ CommCoalgCat.forgetToCoalg R :=
  rfl

@[simp]
theorem forgetToCoalg_obj (C : FlatCommCoalgCat R) :
    (forgetToCoalg R).obj C = C.obj.obj :=
  rfl

@[simp]
theorem forgetToCoalg_map {C D : FlatCommCoalgCat R} (f : C ⟶ D) :
    (forgetToCoalg R).map f = f.hom.hom :=
  rfl

instance : (forgetToCoalg R).Full :=
  Functor.Full.comp (forgetToCommCoalg R) (CommCoalgCat.forgetToCoalg R)

instance : (forgetToCoalg R).Faithful :=
  Functor.Faithful.comp (forgetToCommCoalg R) (CommCoalgCat.forgetToCoalg R)

/-- The forgetful functor $R\mathsf{-Cocom}_{\mathsf{fl}} \to R\mathsf{-Mod}$. -/
@[expose]
def forgetToMod : FlatCommCoalgCat R ⥤ ModuleCat.{u} R :=
  forgetToCommCoalg R ⋙ CommCoalgCat.forgetToMod R

theorem forgetToMod_def :
    forgetToMod R = forgetToCommCoalg R ⋙ CommCoalgCat.forgetToMod R :=
  rfl

@[simp]
theorem forgetToMod_obj (C : FlatCommCoalgCat R) :
    (forgetToMod R).obj C = ↧C.obj.obj :=
  rfl

@[simp]
theorem forgetToMod_map {C D : FlatCommCoalgCat R} (f : C ⟶ D) :
    (forgetToMod R).map f = ModuleCat.ofHom (f.hom.hom.toCoalgHom : C.obj.obj →ₗ[R] D.obj.obj) :=
  rfl

instance : (forgetToMod R).Faithful :=
  Functor.Faithful.comp (forgetToCommCoalg R) (CommCoalgCat.forgetToMod R)

instance : (forgetToMod R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (forgetToCommCoalg R) (CommCoalgCat.forgetToMod R)

end FlatCommCoalgCat

end CoalgebraSubcategories

/-! ### 3. Cocompleteness of `CoalgCat` and `CommCoalgCat` (Lemma 3.1) -/

section CoidealCoequalizer

variable {R : Type u} [CommRing R]
variable {C D : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
variable [AddCommGroup D] [Module R D] [Coalgebra R D]

/-- Tensor identity used in Lemma 3.1 (`f c' ⊗ₜ f c'' - g c' ⊗ₜ g c'' =
(f c' - g c') ⊗ₜ f c'' + g c' ⊗ₜ (f c'' - g c'')`). -/
theorem coalgHom_tmul_sub_tmul_eq (f g : C →ₗc[R] D) (c' c'' : C) :
    f c' ⊗ₜ[R] f c'' - g c' ⊗ₜ[R] g c'' =
      (f c' - g c') ⊗ₜ[R] f c'' + g c' ⊗ₜ[R] (f c'' - g c'') := by
  rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- The counit of `D` vanishes on `f c - g c` for parallel coalgebra morphisms `f, g`. -/
private theorem counit_sub_eq_zero (f g : C →ₗc[R] D) (c : C) :
    Coalgebra.counit (R := R) (f c - g c) = 0 := by
  rw [map_sub, CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply, sub_self]

/-- For parallel coalgebra morphisms `f, g : C →ₗc[R] D`, `Δ_D(f c - g c)` lies in the sum of
the images of `I ⊗ D` and `D ⊗ I`, where `I = LinearMap.range (f - g)`. -/
theorem comul_sub_mem_range_lTensor_sup_rTensor (f g : C →ₗc[R] D) (c : C) :
    Coalgebra.comul (R := R) (f c - g c) ∈
      LinearMap.range
        (LinearMap.lTensor D (LinearMap.range (f.toLinearMap - g.toLinearMap)).subtype) ⊔
      LinearMap.range
        (LinearMap.rTensor D (LinearMap.range (f.toLinearMap - g.toLinearMap)).subtype) := by
  let I := LinearMap.range (f.toLinearMap - g.toLinearMap)
  rw [map_sub, ← CoalgHomClass.map_comp_comul_apply, ← CoalgHomClass.map_comp_comul_apply]
  change TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul c) -
      TensorProduct.map g.toLinearMap g.toLinearMap (Coalgebra.comul c) ∈
    LinearMap.range (LinearMap.lTensor D I.subtype) ⊔
      LinearMap.range (LinearMap.rTensor D I.subtype)
  induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
  | tmul c' c'' =>
      simp only [TensorProduct.map_tmul]
      change f c' ⊗ₜ[R] f c'' - g c' ⊗ₜ[R] g c'' ∈ _
      rw [coalgHom_tmul_sub_tmul_eq]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.mem_sup_right ⟨⟨f c' - g c', ⟨c', rfl⟩⟩ ⊗ₜ[R] f c'', ?_⟩
        rfl
      · refine Submodule.mem_sup_left ⟨g c' ⊗ₜ[R] ⟨f c'' - g c'', ⟨c'', rfl⟩⟩, ?_⟩
        rfl
  | add x y hx hy =>
      simp only [map_add]
      rw [add_sub_add_comm]
      exact Submodule.add_mem _ hx hy

/-- For parallel coalgebra morphisms `f, g : C →ₗc[R] D`, `LinearMap.range (f - g)` is a
coideal in `D`. -/
theorem isCoideal_range_sub (f g : C →ₗc[R] D) :
    (LinearMap.range (f.toLinearMap - g.toLinearMap)).IsCoideal := by
  refine (Submodule.isCoideal_iff_comul_mem _).mpr ⟨?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact counit_sub_eq_zero f g c
  · rintro _ ⟨c, rfl⟩
    exact comul_sub_mem_range_lTensor_sup_rTensor f g c

/-- Direct verification that `TensorProduct.map I.mkQ I.mkQ` kills `Δ_D(f c - g c)`. -/
theorem map_mkQ_comul_sub_eq_zero (f g : C →ₗc[R] D) (c : C) :
    TensorProduct.map
      (LinearMap.range (f.toLinearMap - g.toLinearMap)).mkQ
      (LinearMap.range (f.toLinearMap - g.toLinearMap)).mkQ
      (Coalgebra.comul (R := R) (f c - g c)) = 0 :=
  have : (LinearMap.range (f.toLinearMap - g.toLinearMap)).IsCoideal := isCoideal_range_sub f g
  Submodule.IsCoideal.map_mkQ_comul_eq_zero ⟨c, rfl⟩

/-- The cofork on `CoalgCat.ofHom f` and `CoalgCat.ofHom g` formed by the quotient coalgebra
`D ⧸ LinearMap.range (f - g)`. -/
@[expose]
noncomputable def coequalizerCoidealCofork (f g : C →ₗc[R] D) :
    Cofork (CoalgCat.ofHom f) (CoalgCat.ofHom g) :=
  have : (LinearMap.range (f.toLinearMap - g.toLinearMap)).IsCoideal := isCoideal_range_sub f g
  Cofork.ofπ
    (CoalgCat.ofHom (Coalgebra.Quotient.mkQCoalgHom
      (LinearMap.range (f.toLinearMap - g.toLinearMap))))
    (by
      ext c
      simp only [CoalgCat.toCoalgHom_comp, CoalgHom.coe_comp, Function.comp_apply]
      change Coalgebra.Quotient.mkQCoalgHom _ (f c) = Coalgebra.Quotient.mkQCoalgHom _ (g c)
      rw [Coalgebra.Quotient.mkQCoalgHom_apply, Coalgebra.Quotient.mkQCoalgHom_apply,
        Submodule.Quotient.eq]
      exact ⟨c, rfl⟩)

/-- The quotient coalgebra cofork `coequalizerCoidealCofork f g` is a colimit cofork in
`CoalgCat.{v} R`. -/
noncomputable def isColimitCoequalizerCoidealCofork (f g : C →ₗc[R] D) :
    IsColimit (coequalizerCoidealCofork f g) := by
  have : (LinearMap.range (f.toLinearMap - g.toLinearMap)).IsCoideal := isCoideal_range_sub f g
  let desc (s : Cofork (CoalgCat.ofHom f) (CoalgCat.ofHom g)) :
      (coequalizerCoidealCofork f g).pt ⟶ s.pt := by
    let πcoalg : D →ₗc[R] s.pt := s.π.toCoalgHom
    have hker :
        LinearMap.range (f.toLinearMap - g.toLinearMap) ≤ LinearMap.ker πcoalg.toLinearMap := by
      rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker]
      change πcoalg (f c - g c) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun φ : CoalgCat.of R C ⟶ s.pt ↦ φ.toCoalgHom c) s.condition
    let hlin : (D ⧸ LinearMap.range (f.toLinearMap - g.toLinearMap)) →ₗ[R] s.pt :=
      (LinearMap.range (f.toLinearMap - g.toLinearMap)).liftQ πcoalg.toLinearMap hker
    exact CoalgCat.ofHom
      { toLinearMap := hlin
        counit_comp := LinearMap.ext fun q ↦ by
          obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change Coalgebra.counit (hlin (Submodule.Quotient.mk d)) = Coalgebra.counit _
          rw [Submodule.liftQ_apply, Coalgebra.Quotient.counit_mk]
          exact congrArg (fun φ : D →ₗ[R] R ↦ φ d) πcoalg.counit_comp
        map_comp_comul := LinearMap.ext fun q ↦ by
          obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          change TensorProduct.map hlin hlin (Coalgebra.comul (Submodule.Quotient.mk d)) =
            Coalgebra.comul (hlin (Submodule.Quotient.mk d))
          rw [Coalgebra.Quotient.comul_mk, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
          have hcomp :
              hlin ∘ₗ (LinearMap.range (f.toLinearMap - g.toLinearMap)).mkQ = πcoalg.toLinearMap :=
            (LinearMap.range (f.toLinearMap - g.toLinearMap)).liftQ_mkQ _ hker
          rw [hcomp, Submodule.liftQ_apply]
          exact congrArg (fun φ : D →ₗ[R] (TensorProduct R s.pt s.pt) ↦ φ d)
            πcoalg.map_comp_comul }
  have hdesc (s : Cofork (CoalgCat.ofHom f) (CoalgCat.ofHom g)) (d : D) :
      (desc s).toCoalgHom (Submodule.Quotient.mk d) = s.π.toCoalgHom d :=
    Submodule.liftQ_apply _ _ _
  refine Cofork.IsColimit.mk _ desc (fun s ↦ ?_) (fun s m hm ↦ ?_)
  · ext d
    rw [CoalgCat.toCoalgHom_comp, CoalgHom.coe_comp, Function.comp_apply]
    change (desc s).toCoalgHom (Coalgebra.Quotient.mkQCoalgHom _ d) = s.π.toCoalgHom d
    rw [Coalgebra.Quotient.mkQCoalgHom_apply]
    exact hdesc s d
  · ext q
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hd := congrArg (fun φ : CoalgCat.of R D ⟶ s.pt ↦ φ.toCoalgHom d) hm
    rw [CoalgCat.toCoalgHom_comp, CoalgHom.coe_comp, Function.comp_apply] at hd
    change m.toCoalgHom (Coalgebra.Quotient.mkQCoalgHom _ d) = s.π.toCoalgHom d at hd
    rw [Coalgebra.Quotient.mkQCoalgHom_apply] at hd
    change m.toCoalgHom (Submodule.Quotient.mk d) = (desc s).toCoalgHom (Submodule.Quotient.mk d)
    rw [hd, hdesc s d]

end CoidealCoequalizer

section CoalgebrasCocomplete

variable (R : Type u) [CommRing R]

/-- The forgetful functor `CoalgCat.{u} R ⥤ ModuleCat.{u} R` creates colimits of every shape
`J`. -/
noncomputable scoped instance coalgCatForgetCreatesColimitsOfShape
    (J : Type w) [Category.{w'} J] :
    CreatesColimitsOfShape J (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) :=
  have : CreatesColimitsOfShape J (CoalgCat.comonEquivalence (R := R)).functor :=
    (Functor.createsColimitsOfIsEquivalence _).CreatesColimitsOfShape
  createsColimitsOfShapeOfNatIso (coalgForgetIsoComonForget R)

/-- The forgetful functor `CoalgCat.{u} R ⥤ ModuleCat.{u} R` creates all colimits of size
`{w, w'}`. -/
noncomputable scoped instance coalgCatForgetCreatesColimitsOfSize :
    CreatesColimitsOfSize.{w, w'} (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) where
  CreatesColimitsOfShape := coalgCatForgetCreatesColimitsOfShape R _

/-- `CoalgCat.{u} R` has colimits of every `u`-small shape `J`. -/
scoped instance coalgCatHasColimitsOfShape (J : Type w) [Category.{w'} J] [Small.{u} J] :
    HasColimitsOfShape J (CoalgCat.{u} R) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

/-- `CoalgCat.{u} R` is cocomplete (`HasColimitsOfSize.{u, u}`). -/
scoped instance coalgCatHasColimitsOfSize : HasColimitsOfSize.{u, u} (CoalgCat.{u} R) :=
  hasColimits_of_hasColimits_createsColimits (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

/-- The forgetful functor `CoalgCat.{u} R ⥤ ModuleCat.{u} R` preserves colimits of every
`u`-small shape `J`. -/
scoped instance coalgCatForgetPreservesColimitsOfShape
    (J : Type w) [Category.{w'} J] [Small.{u} J] :
    PreservesColimitsOfShape J (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
    (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

/-- The forgetful functor `CoalgCat.{u} R ⥤ ModuleCat.{u} R` preserves small colimits
(`PreservesColimitsOfSize.{u, u}`). -/
scoped instance coalgCatForgetPreservesColimitsOfSize :
    PreservesColimitsOfSize.{u, u} (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) :=
  preservesColimits_of_createsColimits_and_hasColimits
    (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))

/-- The forgetful functor `CommCoalgCat.forgetToMod R` creates colimits of every shape `J`. -/
noncomputable instance commCoalgCatForgetToModCreatesColimitsOfShape
    (J : Type w) [Category.{w'} J] :
    CreatesColimitsOfShape J (CommCoalgCat.forgetToMod R) :=
  have : CreatesColimitsOfShape J (commCoalgEquivCommComon R).functor :=
    (Functor.createsColimitsOfIsEquivalence _).CreatesColimitsOfShape
  createsColimitsOfShapeOfNatIso (commCoalgEquivCommComonForgetIso R)

/-- The forgetful functor `CommCoalgCat.forgetToMod R` creates all colimits of size
`{w, w'}`. -/
noncomputable instance commCoalgCatForgetToModCreatesColimitsOfSize :
    CreatesColimitsOfSize.{w, w'} (CommCoalgCat.forgetToMod R) where
  CreatesColimitsOfShape := commCoalgCatForgetToModCreatesColimitsOfShape R _

/-- `CommCoalgCat R` has colimits of every `u`-small shape `J`. -/
instance commCoalgCatHasColimitsOfShape (J : Type w) [Category.{w'} J] [Small.{u} J] :
    HasColimitsOfShape J (CommCoalgCat R) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (CommCoalgCat.forgetToMod R)

/-- `CommCoalgCat R` is cocomplete (`HasColimitsOfSize.{u, u}`). -/
instance commCoalgCatHasColimitsOfSize : HasColimitsOfSize.{u, u} (CommCoalgCat R) :=
  hasColimits_of_hasColimits_createsColimits (CommCoalgCat.forgetToMod R)

/-- `CommCoalgCat.forgetToMod R` preserves colimits of every `u`-small shape `J`. -/
instance commCoalgCatForgetToModPreservesColimitsOfShape
    (J : Type w) [Category.{w'} J] [Small.{u} J] :
    PreservesColimitsOfShape J (CommCoalgCat.forgetToMod R) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
    (CommCoalgCat.forgetToMod R)

/-- `CommCoalgCat.forgetToMod R` preserves small colimits (`PreservesColimitsOfSize.{u, u}`). -/
instance commCoalgCatForgetToModPreservesColimitsOfSize :
    PreservesColimitsOfSize.{u, u} (CommCoalgCat.forgetToMod R) :=
  preservesColimits_of_createsColimits_and_hasColimits (CommCoalgCat.forgetToMod R)

/-- `isCocommCoalgProp R` is closed under colimits of every `u`-small shape `J` in
`CoalgCat.{u} R`. -/
instance isClosedUnderColimitsOfShape_isCocommCoalgProp
    (J : Type w) [Category.{w'} J] [Small.{u} J] :
    (isCocommCoalgProp R).IsClosedUnderColimitsOfShape J := by
  refine ObjectProperty.IsClosedUnderColimitsOfShape.mk' fun C hC ↦ ?_
  rcases hC with ⟨F, hF⟩
  have hfc :
      IsColimit ((forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)).mapCocone (colimit.cocone F)) :=
    isColimitOfPreserves (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) (colimit.isColimit F)
  rw [isCocommCoalgProp_iff]
  have hmod :
      ModuleCat.ofHom (Coalgebra.comul : (colimit F : CoalgCat.{u} R) →ₗ[R] _) ≫
          (β_ (ModuleCat.of R (colimit F : CoalgCat.{u} R))
            (ModuleCat.of R (colimit F : CoalgCat.{u} R))).hom =
        ModuleCat.ofHom (Coalgebra.comul : (colimit F : CoalgCat.{u} R) →ₗ[R] _) := by
    refine hfc.hom_ext fun j ↦ ?_
    have hj : Coalgebra.IsCocomm R (F.obj j) := (isCocommCoalgProp_iff R (F.obj j)).mp (hF j)
    let ιj : ModuleCat.of R (F.obj j) ⟶ ModuleCat.of R (colimit F : CoalgCat.{u} R) :=
      ((forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)).mapCocone (colimit.cocone F)).ι.app j
    change ιj ≫ ModuleCat.ofHom (Coalgebra.comul : (colimit F : CoalgCat.{u} R) →ₗ[R] _) ≫
        (β_ (ModuleCat.of R (colimit F : CoalgCat.{u} R))
          (ModuleCat.of R (colimit F : CoalgCat.{u} R))).hom =
      ιj ≫ ModuleCat.ofHom (Coalgebra.comul : (colimit F : CoalgCat.{u} R) →ₗ[R] _)
    have hcoalg :
        ιj ≫ ModuleCat.ofHom (Coalgebra.comul : (colimit F : CoalgCat.{u} R) →ₗ[R] _) =
          ModuleCat.ofHom (Coalgebra.comul : F.obj j →ₗ[R] _) ≫ (ιj ⊗ₘ ιj) :=
      ModuleCat.hom_ext ((colimit.ι F j).toCoalgHom.map_comp_comul).symm
    rw [← Category.assoc, hcoalg, Category.assoc, BraidedCategory.braiding_naturality]
    have hcomm :
        ModuleCat.ofHom (Coalgebra.comul : F.obj j →ₗ[R] _) ≫
            (β_ (ModuleCat.of R (F.obj j)) (ModuleCat.of R (F.obj j))).hom =
          ModuleCat.ofHom (Coalgebra.comul : F.obj j →ₗ[R] _) :=
      ModuleCat.hom_ext hj.comm_comp_comul
    rw [← Category.assoc, hcomm, ← hcoalg]
  exact ⟨ModuleCat.hom_ext_iff.mp hmod⟩

/-- `CommCoalgCat.forgetToCoalg R` creates colimits of every `u`-small shape `J`. -/
noncomputable instance commCoalgCatForgetToCoalgCreatesColimitsOfShape
    (J : Type w) [Category.{w'} J] [Small.{u} J] :
    CreatesColimitsOfShape J (CommCoalgCat.forgetToCoalg R) :=
  createsColimitsOfShapeFullSubcategoryInclusion J (isCocommCoalgProp R)

/-- `CommCoalgCat.forgetToCoalg R` preserves colimits of every `u`-small shape `J`. -/
instance commCoalgCatForgetToCoalgPreservesColimitsOfShape
    (J : Type w) [Category.{w'} J] [Small.{u} J] :
    PreservesColimitsOfShape J (CommCoalgCat.forgetToCoalg R) :=
  preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
    (CommCoalgCat.forgetToCoalg R)

/-- **Lemma 3.1** (`\label{coalgebras-cocomplete}`): For any commutative ring `R`, all small
colimits exist in `CoalgCat.{u} R` and `CommCoalgCat R`, and the forgetful functors to
`ModuleCat.{u} R` preserve all small colimits. -/
theorem coalgebras_cocomplete :
    HasColimitsOfSize.{u, u} (CoalgCat.{u} R) ∧
      HasColimitsOfSize.{u, u} (CommCoalgCat R) ∧
      PreservesColimitsOfSize.{u, u} (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) ∧
      PreservesColimitsOfSize.{u, u} (CommCoalgCat.forgetToMod R) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end CoalgebrasCocomplete

end Papers.arxiv_2401_02928
