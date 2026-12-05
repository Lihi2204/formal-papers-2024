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

public import PaperLib.CategoryTheory.Presentable.ModuleCat
public import PaperLib.CategoryTheory.Presentable.Product
public import PaperLib.CategoryTheory.Presentable.Pseudopullback
public import Papers.arxiv_2401_02928.CoringDefs
public import Papers.arxiv_2401_02928.ModuleFlatCoringDefs
public import Papers.arxiv_2401_02928.Preliminaries

import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.RingTheory.Flat.Basic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# One-Sided and Two-Sided Module-Flat Bimodules (Section 8, Part 2)

Formalization of Proposition 8.1 and the enveloping-algebra cardinality bounds from Section 8
(*Module-Flat Corings*) of Leonid Positselski's paper *The categories of corings and coalgebras
over a ring are locally countably presentable* (`arXiv:2401.02928`):

1. `card_envelopingAlgebra_lt`: for any commutative ring `k`, associative unital `k`-algebra `R`,
   and regular cardinal `κ > #R + ℵ₀`, we have `#(R ⊗[k] Rᵐᵒᵖ) < κ` without any cardinality
   hypothesis on `k`.
2. Cardinality and `κ`-presentability equivalences across `BimodCat.forgetToEnvelopingMod`,
   `BimodCat.forgetToLeftMod`, and `BimodCat.forgetToRightMod`.
3. **Proposition 8.1** (`rightFlatBimod_kappa_accessible`, `leftRightFlatBimod_kappa_accessible`,
   and `one_sided_flat_bimodules`, `\label{one-sided-flat-bimodules}`): `κ`-accessibility and
   characterization of `κ`-presentable objects for `RightFlatBimodCat k R` and
   `LeftRightFlatBimodCat k R`.

## Main declarations

- `Papers.«arxiv-2401.02928».card_envelopingAlgebra_lt`,
  `Papers.«arxiv-2401.02928».bimod_forgetToLeftMod_card_eq`,
  `Papers.«arxiv-2401.02928».bimod_forgetToRightMod_card_eq`,
  `Papers.«arxiv-2401.02928».bimod_isCardinalPresentable_iff_card_lt`,
  `Papers.«arxiv-2401.02928».bimod_forgetToLeftMod_isCardinalPresentable_iff`,
  `Papers.«arxiv-2401.02928».bimod_forgetToRightMod_isCardinalPresentable_iff`.
- `Papers.«arxiv-2401.02928».rightFlatBimod_kappa_accessible`,
  `Papers.«arxiv-2401.02928».rightFlatBimod_isCardinalPresentable_iff_bimod`,
  `Papers.«arxiv-2401.02928».leftRightFlatBimod_kappa_accessible`,
  `Papers.«arxiv-2401.02928».leftRightFlatBimod_isCardinalPresentable_iff_bimod`,
  `Papers.«arxiv-2401.02928».one_sided_flat_bimodules`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Section 8
(`arXiv:2401.02928`):
- `\label{one-sided-flat-bimodules}` (Proposition 8.1(a, b)): `rightFlatBimod_kappa_accessible`,
  `leftRightFlatBimod_kappa_accessible`, `one_sided_flat_bimodules`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped Cardinal ComonObj MonObj TensorProduct

universe u

/-! ### 1. Cardinality Bound on `R ⊗[k] Rᵐᵒᵖ` and Presentability Equivalences -/

section CardinalityBounds

/-- If `κ : Cardinal.{u}` is regular and `κ > #R + ℵ₀`, then `#(R ⊗[k] Rᵐᵒᵖ) < κ` without any
cardinality assumption on `k`. -/
theorem card_envelopingAlgebra_lt
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ) :
    #(R ⊗[k] Rᵐᵒᵖ) < κ := by
  have hR : #R < κ := le_self_add.trans_lt hκ
  have hAleph0 : Cardinal.aleph0.{u} < κ := le_add_self.trans_lt hκ
  have hRop : #Rᵐᵒᵖ < κ := (Cardinal.mk_congr MulOpposite.opEquiv).symm.trans_lt hR
  have hRRop : #(R × Rᵐᵒᵖ) < κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt (Fact.out : κ.IsRegular).aleph0_le hR hRop
  have hZ : #(ULift.{u} ℤ) < κ := by
    have hZ0 : #(ULift.{u} ℤ) ≤ Cardinal.aleph0.{u} := by
      rw [Cardinal.mk_uLift, Cardinal.lift_le_aleph0]
      exact Cardinal.mk_le_aleph0
    exact hZ0.trans_lt hAleph0
  have hfin : #((R × Rᵐᵒᵖ) →₀ ULift.{u} ℤ) < κ :=
    Cardinal.mk_finsupp_lt_of_isRegular Fact.out hRRop hZ
  let g : ((R × Rᵐᵒᵖ) →₀ ULift.{u} ℤ) → (R ⊗[k] Rᵐᵒᵖ) := fun φ ↦
    Finsupp.linearCombination ℤ (fun p : R × Rᵐᵒᵖ ↦ p.1 ⊗ₜ[k] p.2)
      (φ.mapRange ULift.down rfl)
  have hg : Function.Surjective g := by
    intro x
    have hsurj : Function.Surjective
        (Finsupp.linearCombination ℤ (fun p : R × Rᵐᵒᵖ ↦ p.1 ⊗ₜ[k] p.2)) := by
      intro y
      rw [← LinearMap.mem_range, Finsupp.range_linearCombination]
      induction y using TensorProduct.inductionOn with
      | tmul r s => exact Submodule.subset_span ⟨(r, s), rfl⟩
      | add y₁ y₂ hy₁ hy₂ => exact Submodule.add_mem _ hy₁ hy₂
    obtain ⟨ψ, hψ⟩ := hsurj x
    refine ⟨ψ.mapRange ULift.up rfl, ?_⟩
    have hcomp : (ψ.mapRange ULift.up rfl).mapRange ULift.down rfl = ψ := by ext p; rfl
    dsimp only [g]
    rw [hcomp]
    exact hψ
  exact (Cardinal.mk_le_of_surjective hg).trans_lt hfin

/-- The underlying type of `(BimodCat.forgetToLeftMod k R).obj B` has the same cardinality as
`(BimodCat.forgetToEnvelopingMod k R).obj B`. -/
theorem bimod_forgetToLeftMod_card_eq
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (B : BimodCat k R) :
    #((BimodCat.forgetToLeftMod k R).obj B) = #((BimodCat.forgetToEnvelopingMod k R).obj B) :=
  rfl

/-- The underlying type of `(BimodCat.forgetToRightMod k R).obj B` has the same cardinality as
`(BimodCat.forgetToEnvelopingMod k R).obj B`. -/
theorem bimod_forgetToRightMod_card_eq
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (B : BimodCat k R) :
    #((BimodCat.forgetToRightMod k R).obj B) = #((BimodCat.forgetToEnvelopingMod k R).obj B) :=
  rfl

/-- When `κ > #R + ℵ₀` is regular, `B : BimodCat k R` is `κ`-presentable iff its underlying
enveloping module has cardinality `< κ`. -/
theorem bimod_isCardinalPresentable_iff_card_lt
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ)
    (B : BimodCat k R) :
    IsCardinalPresentable.{u} B κ ↔ #((BimodCat.forgetToEnvelopingMod k R).obj B) < κ := by
  have hEnv : #(R ⊗[k] Rᵐᵒᵖ) < κ := card_envelopingAlgebra_lt k R κ hκ
  exact (isCardinalPresentable_iff_of_isEquivalence B κ
    (BimodCat.forgetToEnvelopingMod k R)).symm.trans
    (ModuleCat.isCardinalPresentable_iff_card_lt _ κ hEnv)

/-- When `κ > #R + ℵ₀` is regular, `(BimodCat.forgetToLeftMod k R).obj B` is `κ`-presentable
iff `B` is `κ`-presentable in `BimodCat k R`. -/
theorem bimod_forgetToLeftMod_isCardinalPresentable_iff
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ)
    (B : BimodCat k R) :
    IsCardinalPresentable.{u} ((BimodCat.forgetToLeftMod k R).obj B) κ ↔
      IsCardinalPresentable.{u} B κ := by
  have hR : #R < κ := le_self_add.trans_lt hκ
  exact (ModuleCat.isCardinalPresentable_iff_card_lt _ κ hR).trans
    (by
      rw [bimod_forgetToLeftMod_card_eq]
      exact (bimod_isCardinalPresentable_iff_card_lt k R κ hκ B).symm)

/-- When `κ > #R + ℵ₀` is regular, `(BimodCat.forgetToRightMod k R).obj B` is `κ`-presentable
iff `B` is `κ`-presentable in `BimodCat k R`. -/
theorem bimod_forgetToRightMod_isCardinalPresentable_iff
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ)
    (B : BimodCat k R) :
    IsCardinalPresentable.{u} ((BimodCat.forgetToRightMod k R).obj B) κ ↔
      IsCardinalPresentable.{u} B κ := by
  have hRop : #Rᵐᵒᵖ < κ :=
    (Cardinal.mk_congr MulOpposite.opEquiv).symm.trans_lt (le_self_add.trans_lt hκ)
  exact (ModuleCat.isCardinalPresentable_iff_card_lt _ κ hRop).trans
    (by
      rw [bimod_forgetToRightMod_card_eq]
      exact (bimod_isCardinalPresentable_iff_card_lt k R κ hκ B).symm)

end CardinalityBounds

/-! ### 2. Proposition 8.1: One-Sided Flat Bimodules -/

section Prop8_1

/-- **Proposition 8.1(a)** (`\label{one-sided-flat-bimodules}`): for any regular cardinal
`κ > #R + ℵ₀`, `RightFlatBimodCat k R` is `κ`-accessible, and an object `B` is `κ`-presentable
iff `#((RightFlatBimodCat.forgetToEnvelopingMod k R).obj B) < κ`. -/
theorem rightFlatBimod_kappa_accessible
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ) :
    IsCardinalAccessibleCategory.{u} (RightFlatBimodCat k R) κ ∧
      ∀ B : RightFlatBimodCat k R,
        IsCardinalPresentable.{u} B κ ↔
          #((RightFlatBimodCat.forgetToEnvelopingMod k R).obj B) < κ := by
  have hAleph0 : Cardinal.aleph0.{u} < κ := le_add_self.trans_lt hκ
  let F₁ : BimodCat k R ⥤ ModuleCat.{u} Rᵐᵒᵖ := BimodCat.forgetToRightMod k R
  let F₂ : FlatModuleCat Rᵐᵒᵖ ⥤ ModuleCat.{u} Rᵐᵒᵖ := (ModuleCat.isFlat Rᵐᵒᵖ).ι
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) κ :=
    ModuleCat.isCardinalLocallyPresentable (R ⊗[k] Rᵐᵒᵖ) κ
  have _ : IsCardinalLocallyPresentable.{u} (BimodCat k R) κ :=
    (bimodEquivEnvelopingMod k R).symm.isCardinalLocallyPresentable κ
  have _ : IsCardinalAccessibleCategory.{u} (FlatModuleCat Rᵐᵒᵖ) κ :=
    (flat_modules_accessible Rᵐᵒᵖ κ).1
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} Rᵐᵒᵖ) κ :=
    ModuleCat.isCardinalLocallyPresentable Rᵐᵒᵖ κ
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (BimodCat k R) := inferInstance
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (FlatModuleCat Rᵐᵒᵖ) := inferInstance
  have _ : F₁.IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
  have _ : F₂.IsCardinalAccessible κ := inferInstance
  have _ : PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType F₁ := inferInstance
  have _ : PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType F₂ := inferInstance
  have hF₁_pres : ∀ S : BimodCat k R,
      IsCardinalPresentable.{u} S κ → IsCardinalPresentable.{u} (F₁.obj S) κ :=
    fun S hS ↦ (bimod_forgetToRightMod_isCardinalPresentable_iff k R κ hκ S).mpr hS
  have hF₂_pres : ∀ S : FlatModuleCat Rᵐᵒᵖ,
      IsCardinalPresentable.{u} S κ → IsCardinalPresentable.{u} (F₂.obj S) κ :=
    fun S hS ↦ (flat_modules_accessible Rᵐᵒᵖ κ).2 S |>.mp hS
  have hpb := pseudopullback_theorem F₁ F₂ hF₁_pres hF₂_pres le_rfl hAleph0
  let hQ : ∀ B : BimodCat k R,
      isRightFlatBimodProp k R B ↔ ModuleCat.isFlat Rᵐᵒᵖ (F₁.obj B) :=
    fun B ↦ (isRightFlatBimodProp_iff k R B).trans (ModuleCat.isFlat_iff Rᵐᵒᵖ (F₁.obj B)).symm
  let e : CategoricalPullback F₁ F₂ ≌ RightFlatBimodCat k R :=
    categoricalPullbackFullSubcategoryEquivOfIff F₁ (ModuleCat.isFlat Rᵐᵒᵖ)
      (isRightFlatBimodProp k R) hQ
  have _ : IsCardinalAccessibleCategory.{u} (CategoricalPullback F₁ F₂) κ := hpb.1
  refine ⟨e.isCardinalAccessibleCategory κ, fun B ↦ ?_⟩
  let X : CategoricalPullback F₁ F₂ := e.inverse.obj B
  have hpbX := (isCardinalPresentable_iff_of_isEquivalence B κ e.inverse).symm.trans (hpb.2 X)
  have hfst : IsCardinalPresentable.{u} X.fst κ ↔ IsCardinalPresentable.{u} B.obj κ := by
    dsimp only [X, e]
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_fst]
  have hsnd : IsCardinalPresentable.{u} X.snd κ ↔ IsCardinalPresentable.{u} B.obj κ := by
    have h1 := (flat_modules_accessible Rᵐᵒᵖ κ).2 X.snd
    dsimp only [X, F₂, e] at h1 ⊢
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_snd_obj] at h1
    exact h1.trans (bimod_forgetToRightMod_isCardinalPresentable_iff k R κ hκ B.obj)
  exact hpbX.trans ((and_congr hfst hsnd).trans
    (and_self_iff.trans (bimod_isCardinalPresentable_iff_card_lt k R κ hκ B.obj)))

/-- Under `κ > #R + ℵ₀` regular, `B : RightFlatBimodCat k R` is `κ`-presentable iff its
underlying bimodule `B.obj` is `κ`-presentable in `BimodCat k R`. -/
theorem rightFlatBimod_isCardinalPresentable_iff_bimod
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ)
    (B : RightFlatBimodCat k R) :
    IsCardinalPresentable.{u} B κ ↔
      IsCardinalPresentable.{u} ((RightFlatBimodCat.forgetToBimod k R).obj B) κ :=
  ((rightFlatBimod_kappa_accessible k R κ hκ).2 B).trans
    (bimod_isCardinalPresentable_iff_card_lt k R κ hκ B.obj).symm

private noncomputable def leftRightPullbackEquiv
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    CategoricalPullback ((BimodCat.forgetToLeftMod k R).prod' (BimodCat.forgetToRightMod k R))
        (Functor.prod (ModuleCat.isFlat R).ι (ModuleCat.isFlat Rᵐᵒᵖ).ι) ≌
      LeftRightFlatBimodCat k R where
  functor :=
    { obj := fun X ↦
        let eL : (BimodCat.forgetToLeftMod k R).obj X.fst ≅ X.snd.1.obj :=
          { hom := X.iso.hom.1, inv := X.iso.inv.1
            hom_inv_id := congrArg Prod.fst X.iso.hom_inv_id
            inv_hom_id := congrArg Prod.fst X.iso.inv_hom_id }
        let eR : (BimodCat.forgetToRightMod k R).obj X.fst ≅ X.snd.2.obj :=
          { hom := X.iso.hom.2, inv := X.iso.inv.2
            hom_inv_id := congrArg Prod.snd X.iso.hom_inv_id
            inv_hom_id := congrArg Prod.snd X.iso.inv_hom_id }
        LeftRightFlatBimodCat.mk X.fst
          ((ModuleCat.isFlat_iff R _).mp
            ((ModuleCat.isFlat R).prop_of_iso eL.symm X.snd.1.property))
          ((ModuleCat.isFlat_iff Rᵐᵒᵖ _).mp
            ((ModuleCat.isFlat Rᵐᵒᵖ).prop_of_iso eR.symm X.snd.2.property))
      map := fun f ↦ ObjectProperty.homMk f.fst }
  inverse :=
    { obj := fun B ↦
        ⟨B.obj, (⟨(BimodCat.forgetToLeftMod k R).obj B.obj,
            (ModuleCat.isFlat_iff R _).mpr ((isLeftRightFlatBimodProp_iff k R B.obj).mp
              B.property).1⟩,
          ⟨(BimodCat.forgetToRightMod k R).obj B.obj,
            (ModuleCat.isFlat_iff Rᵐᵒᵖ _).mpr ((isLeftRightFlatBimodProp_iff k R B.obj).mp
              B.property).2⟩),
          Iso.refl _⟩
      map := fun g ↦
        ⟨g.hom, (ObjectProperty.homMk ((BimodCat.forgetToLeftMod k R).map g.hom),
          ObjectProperty.homMk ((BimodCat.forgetToRightMod k R).map g.hom)),
          CategoryTheory.Prod.hom_ext rfl rfl⟩ }
  unitIso := NatIso.ofComponents
    (fun X ↦
      let kL := ObjectProperty.isoMk (ModuleCat.isFlat R)
        { hom := X.iso.inv.1, inv := X.iso.hom.1
          hom_inv_id := congrArg Prod.fst X.iso.inv_hom_id
          inv_hom_id := congrArg Prod.fst X.iso.hom_inv_id }
      let kR := ObjectProperty.isoMk (ModuleCat.isFlat Rᵐᵒᵖ)
        { hom := X.iso.inv.2, inv := X.iso.hom.2
          hom_inv_id := congrArg Prod.snd X.iso.inv_hom_id
          inv_hom_id := congrArg Prod.snd X.iso.hom_inv_id }
      CategoricalPullback.mkIso (Iso.refl X.fst)
        { hom := (kL.hom, kR.hom), inv := (kL.inv, kR.inv)
          hom_inv_id := CategoryTheory.Prod.hom_ext kL.hom_inv_id kR.hom_inv_id
          inv_hom_id := CategoryTheory.Prod.hom_ext kL.inv_hom_id kR.inv_hom_id }
        (CategoryTheory.Prod.hom_ext
          (by simpa [kL] using (congrArg Prod.fst X.iso.hom_inv_id).symm)
          (by simpa [kR] using (congrArg Prod.snd X.iso.hom_inv_id).symm)))
    (fun f ↦ by
      apply CategoricalPullback.hom_ext
      · rfl
      · apply CategoryTheory.Prod.hom_ext
        · apply ObjectProperty.hom_ext
          exact congrArg Prod.fst (CategoricalPullback.Hom.w' f)
        · apply ObjectProperty.hom_ext
          exact congrArg Prod.snd (CategoricalPullback.Hom.w' f))
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
    apply ObjectProperty.hom_ext; rfl
  functor_unitIso_comp := fun _ ↦ by apply ObjectProperty.hom_ext; rfl

/-- **Proposition 8.1(b)** (`\label{one-sided-flat-bimodules}`): for any regular cardinal
`κ > #R + ℵ₀`, `LeftRightFlatBimodCat k R` is `κ`-accessible, and an object `B` is
`κ`-presentable iff `#((LeftRightFlatBimodCat.forgetToEnvelopingMod k R).obj B) < κ`. -/
theorem leftRightFlatBimod_kappa_accessible
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ) :
    IsCardinalAccessibleCategory.{u} (LeftRightFlatBimodCat k R) κ ∧
      ∀ B : LeftRightFlatBimodCat k R,
        IsCardinalPresentable.{u} B κ ↔
          #((LeftRightFlatBimodCat.forgetToEnvelopingMod k R).obj B) < κ := by
  have hAleph0 : Cardinal.aleph0.{u} < κ := le_add_self.trans_lt hκ
  let FL := BimodCat.forgetToLeftMod k R
  let FR := BimodCat.forgetToRightMod k R
  let F₁ : BimodCat k R ⥤ ModuleCat.{u} R × ModuleCat.{u} Rᵐᵒᵖ := FL.prod' FR
  let iL := (ModuleCat.isFlat R).ι
  let iR := (ModuleCat.isFlat Rᵐᵒᵖ).ι
  let F₂ : FlatModuleCat R × FlatModuleCat Rᵐᵒᵖ ⥤ ModuleCat.{u} R × ModuleCat.{u} Rᵐᵒᵖ :=
    Functor.prod iL iR
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) κ :=
    ModuleCat.isCardinalLocallyPresentable (R ⊗[k] Rᵐᵒᵖ) κ
  have _ : IsCardinalLocallyPresentable.{u} (BimodCat k R) κ :=
    (bimodEquivEnvelopingMod k R).symm.isCardinalLocallyPresentable κ
  have _ : IsCardinalAccessibleCategory.{u} (FlatModuleCat R) κ := (flat_modules_accessible R κ).1
  have _ : IsCardinalAccessibleCategory.{u} (FlatModuleCat Rᵐᵒᵖ) κ :=
    (flat_modules_accessible Rᵐᵒᵖ κ).1
  have _ : IsCardinalAccessibleCategory.{u} (FlatModuleCat R × FlatModuleCat Rᵐᵒᵖ) κ :=
    (product_proposition_prod κ (FlatModuleCat R) (FlatModuleCat Rᵐᵒᵖ)).1
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} R) κ :=
    ModuleCat.isCardinalLocallyPresentable R κ
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} Rᵐᵒᵖ) κ :=
    ModuleCat.isCardinalLocallyPresentable Rᵐᵒᵖ κ
  have _ : IsCardinalAccessibleCategory.{u} (ModuleCat.{u} R × ModuleCat.{u} Rᵐᵒᵖ) κ :=
    (product_proposition_prod κ (ModuleCat.{u} R) (ModuleCat.{u} Rᵐᵒᵖ)).1
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  have hF₁_pres_colim : ∀ (J : Type u) [SmallCategory J] [IsFiltered J],
      PreservesColimitsOfShape J F₁ := fun J _ _ ↦
    { preservesColimit := fun {D} ↦
        { preserves := fun {c} hc ↦
            ⟨CategoryTheory.Prod.isColimitOfPair (F₁.mapCocone c)
              (isColimitOfPreserves FL hc) (isColimitOfPreserves FR hc)⟩ } }
  have _ : F₁.IsCardinalAccessible κ :=
    ⟨fun J _ _ ↦ by have := isFiltered_of_isCardinalFiltered J κ; exact hF₁_pres_colim J⟩
  have _ : PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType F₁ :=
    hF₁_pres_colim Cardinal.aleph0.{u}.ord.ToType
  have hF₂_pres_colim : ∀ (J : Type u) [SmallCategory J] [IsFiltered J],
      PreservesColimitsOfShape J F₂ := fun J _ _ ↦
    { preservesColimit := fun {D} ↦
        { preserves := fun {c} hc ↦ by
            have _ : HasColimitsOfShape J (FlatModuleCat R) := inferInstance
            have _ : HasColimitsOfShape J (FlatModuleCat Rᵐᵒᵖ) := inferInstance
            have _ : PreservesColimitsOfShape J iL := inferInstance
            have _ : PreservesColimitsOfShape J iR := inferInstance
            have _ := CategoryTheory.Prod.preservesColimitsOfShape_fst
              (C₁ := FlatModuleCat R) (C₂ := FlatModuleCat Rᵐᵒᵖ) (J := J)
            have _ := CategoryTheory.Prod.preservesColimitsOfShape_snd
              (C₁ := FlatModuleCat R) (C₂ := FlatModuleCat Rᵐᵒᵖ) (J := J)
            exact ⟨CategoryTheory.Prod.isColimitOfPair (F₂.mapCocone c)
              (isColimitOfPreserves (CategoryTheory.Prod.fst _ _ ⋙ iL) hc)
              (isColimitOfPreserves (CategoryTheory.Prod.snd _ _ ⋙ iR) hc)⟩ } }
  have _ : F₂.IsCardinalAccessible κ :=
    ⟨fun J _ _ ↦ by have := isFiltered_of_isCardinalFiltered J κ; exact hF₂_pres_colim J⟩
  have _ : PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType F₂ :=
    hF₂_pres_colim Cardinal.aleph0.{u}.ord.ToType
  have hF₁_pres : ∀ S : BimodCat k R,
      IsCardinalPresentable.{u} S κ → IsCardinalPresentable.{u} (F₁.obj S) κ := fun S hS ↦ by
    rw [CategoryTheory.Prod.isCardinalPresentable_iff]
    exact ⟨(bimod_forgetToLeftMod_isCardinalPresentable_iff k R κ hκ S).mpr hS,
      (bimod_forgetToRightMod_isCardinalPresentable_iff k R κ hκ S).mpr hS⟩
  have hF₂_pres : ∀ S : FlatModuleCat R × FlatModuleCat Rᵐᵒᵖ,
      IsCardinalPresentable.{u} S κ → IsCardinalPresentable.{u} (F₂.obj S) κ := fun S hS ↦ by
    rw [CategoryTheory.Prod.isCardinalPresentable_iff] at hS ⊢
    exact ⟨(flat_modules_accessible R κ).2 S.1 |>.mp hS.1,
      (flat_modules_accessible Rᵐᵒᵖ κ).2 S.2 |>.mp hS.2⟩
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (FlatModuleCat R) := inferInstance
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (FlatModuleCat Rᵐᵒᵖ) := inferInstance
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType
      (FlatModuleCat R × FlatModuleCat Rᵐᵒᵖ) :=
    CategoryTheory.Prod.hasColimitsOfShape
  have hpb := pseudopullback_theorem F₁ F₂ hF₁_pres hF₂_pres le_rfl hAleph0
  let e : CategoricalPullback F₁ F₂ ≌ LeftRightFlatBimodCat k R := leftRightPullbackEquiv k R
  have _ : IsCardinalAccessibleCategory.{u} (CategoricalPullback F₁ F₂) κ := hpb.1
  have _ : e.inverse.IsEquivalence := e.symm.isEquivalence_functor
  refine ⟨e.isCardinalAccessibleCategory κ, fun B ↦ ?_⟩
  let X : CategoricalPullback F₁ F₂ := e.inverse.obj B
  have hpbX := (isCardinalPresentable_iff_of_isEquivalence B κ e.inverse).symm.trans (hpb.2 X)
  have hfst : IsCardinalPresentable.{u} X.fst κ ↔ IsCardinalPresentable.{u} B.obj κ := Iff.rfl
  have hsnd : IsCardinalPresentable.{u} X.snd κ ↔ IsCardinalPresentable.{u} B.obj κ := by
    rw [CategoryTheory.Prod.isCardinalPresentable_iff]
    have hL := (flat_modules_accessible R κ).2 X.snd.1
    have hR := (flat_modules_accessible Rᵐᵒᵖ κ).2 X.snd.2
    change IsCardinalPresentable.{u} X.snd.1 κ ↔
      IsCardinalPresentable.{u} (FL.obj B.obj) κ at hL
    change IsCardinalPresentable.{u} X.snd.2 κ ↔
      IsCardinalPresentable.{u} (FR.obj B.obj) κ at hR
    rw [hL, hR, bimod_forgetToLeftMod_isCardinalPresentable_iff k R κ hκ B.obj,
      bimod_forgetToRightMod_isCardinalPresentable_iff k R κ hκ B.obj, and_self]
  exact hpbX.trans ((and_congr hfst hsnd).trans
    (and_self_iff.trans (bimod_isCardinalPresentable_iff_card_lt k R κ hκ B.obj)))

/-- Under `κ > #R + ℵ₀` regular, `B : LeftRightFlatBimodCat k R` is `κ`-presentable iff its
underlying bimodule `B.obj` is `κ`-presentable in `BimodCat k R`. -/
theorem leftRightFlatBimod_isCardinalPresentable_iff_bimod
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ)
    (B : LeftRightFlatBimodCat k R) :
    IsCardinalPresentable.{u} B κ ↔
      IsCardinalPresentable.{u} ((LeftRightFlatBimodCat.forgetToBimod k R).obj B) κ :=
  ((leftRightFlatBimod_kappa_accessible k R κ hκ).2 B).trans
    (bimod_isCardinalPresentable_iff_card_lt k R κ hκ B.obj).symm

/-- **Proposition 8.1** (`\label{one-sided-flat-bimodules}`): for any commutative ring `k`,
associative unital `k`-algebra `R`, and regular cardinal `κ > #R + ℵ₀`, both
`RightFlatBimodCat k R` and `LeftRightFlatBimodCat k R` are `κ`-accessible, and their
`κ`-presentable objects are precisely those whose underlying bimodule has cardinality `< κ`. -/
theorem one_sided_flat_bimodules
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ) :
    (IsCardinalAccessibleCategory.{u} (RightFlatBimodCat k R) κ ∧
      ∀ B : RightFlatBimodCat k R,
        IsCardinalPresentable.{u} B κ ↔
          #((RightFlatBimodCat.forgetToEnvelopingMod k R).obj B) < κ) ∧
    (IsCardinalAccessibleCategory.{u} (LeftRightFlatBimodCat k R) κ ∧
      ∀ B : LeftRightFlatBimodCat k R,
        IsCardinalPresentable.{u} B κ ↔
          #((LeftRightFlatBimodCat.forgetToEnvelopingMod k R).obj B) < κ) :=
  ⟨rightFlatBimod_kappa_accessible k R κ hκ, leftRightFlatBimod_kappa_accessible k R κ hκ⟩

end Prop8_1

end Papers.arxiv_2401_02928
