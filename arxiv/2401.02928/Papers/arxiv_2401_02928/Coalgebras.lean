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
public import PaperLib.CategoryTheory.Presentable.Pseudopullback
public import PaperLib.RingTheory.Flat.PureInjective
public import Papers.arxiv_2401_02928.CoalgebraDefs
public import Papers.arxiv_2401_02928.Comonoids
public import Papers.arxiv_2401_02928.CoringDefs
public import Papers.arxiv_2401_02928.Preliminaries

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.Data.Rat.Encodable
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Local Presentability of Coalgebras and Accessibility of Flat Coalgebras

This module formalizes Sections 3 and 4 of Leonid Positselski's paper *The categories of corings
and coalgebras over a ring are locally countably presentable* (`arXiv:2401.02928`):

1. **Theorem 3.2 (`coalgebras_locally_presentable_theorem`)**:
   For any commutative ring `R : Type u`, both `CoalgCat.{u} R` ($R\mathsf{-Coalg}$) and
   `CommCoalgCat R` ($R\mathsf{-Cocom}$) are locally `ℵ₁`-presentable. Moreover, a coalgebra
   (resp. cocommutative coalgebra) is `ℵ₁`-presentable if and only if its underlying `R`-module
   is `ℵ₁`-presentable in `ModuleCat.{u} R` (equivalently, countably presentable as an
   `R`-module).
2. **Theorem 4.1 (`flat_coalgebras_accessible_theorem`)**:
   For any commutative ring `R : Type u`, both `FlatCoalgCat R` ($R\mathsf{-Coalg}_{\mathsf{fl}}$)
   and `FlatCommCoalgCat R` ($R\mathsf{-Cocom}_{\mathsf{fl}}$) are `ℵ₁`-accessible, realized via
   categorical pseudopullbacks of `CoalgCat.{u} R` (resp. `CommCoalgCat R`) and `FlatModuleCat R`
   over `ModuleCat.{u} R`. An `R`-flat coalgebra (resp. `R`-flat cocommutative coalgebra) is
   `ℵ₁`-presentable if and only if its underlying `R`-module is `ℵ₁`-presentable in
   `ModuleCat.{u} R` (equivalently, countably presentable as an `R`-module).
3. **Non-degenerate `[Nontrivial]` witnesses**:
   - Over `ℤ` and `ℚ`: `CoalgCat.{0}`, `CommCoalgCat`, `FlatCoalgCat`, and `FlatCommCoalgCat` are
     `Nontrivial`; the countably generated free cocommutative coalgebra `ℕ →₀ ℤ` is
     `ℵ₁`-presentable across all four categories despite failing finite presentability as a
     `ℤ`-module; and the split extension `nonFlatIntCoalg` on `ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})`
     provides an `ℵ₁`-presentable cocommutative `ℤ`-coalgebra that is not `ℤ`-flat.

## Main declarations

- `Papers.«arxiv-2401.02928».coalgebras_locally_presentable_noncocomm`,
  `Papers.«arxiv-2401.02928».coalgebras_isCardinalPresentable_iff_module`,
  `Papers.«arxiv-2401.02928».coalgebras_locally_presentable_cocomm`,
  `Papers.«arxiv-2401.02928».commCoalgebras_isCardinalPresentable_iff_module`,
  `Papers.«arxiv-2401.02928».coalgebras_locally_presentable_theorem`.
- `Papers.«arxiv-2401.02928».flatCoalgEquivPullback`,
  `Papers.«arxiv-2401.02928».flatCommCoalgEquivPullback`,
  `Papers.«arxiv-2401.02928».flat_coalgebras_accessible_noncocomm`,
  `Papers.«arxiv-2401.02928».flatCoalgebras_isCardinalPresentable_iff_module`,
  `Papers.«arxiv-2401.02928».flat_coalgebras_accessible_cocomm`,
  `Papers.«arxiv-2401.02928».flatCommCoalgebras_isCardinalPresentable_iff_module`,
  `Papers.«arxiv-2401.02928».flat_coalgebras_accessible_theorem`.
- `Papers.«arxiv-2401.02928».nonFlatIntCoalg`,
  `Papers.«arxiv-2401.02928».nonFlatIntCoalg_not_flat`,
  `Papers.«arxiv-2401.02928».nonFlatIntCoalg_isCardinalPresentable`,
  `Papers.«arxiv-2401.02928».coalgebras_nontrivial_witness`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Sections 3 and 4
(`arXiv:2401.02928`):
- `\label{coalgebras-locally-presentable-theorem}` (Theorem 3.2(a, b)):
  `coalgebras_locally_presentable_noncocomm`, `coalgebras_locally_presentable_cocomm`,
  `coalgebras_locally_presentable_theorem`.
- `\label{flat-coalgebras-accessible-theorem}` (Theorem 4.1(a, b)):
  `flat_coalgebras_accessible_noncocomm`, `flat_coalgebras_accessible_cocomm`,
  `flat_coalgebras_accessible_theorem`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Cardinal

universe u

/-! ### 1. Local `ℵ₁`-Presentability of Coalgebras (Section 3, Theorem 3.2) -/

section Theorem3_2

private theorem moduleCat_tensorLeft_isCardinalAccessible
    (R : Type u) [CommRing R] (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : ModuleCat.{u} R) :
    (tensorLeft X).IsCardinalAccessible κ := by
  have : MonoidalClosed (ModuleCat.{u} R) := inferInstance
  have : (tensorLeft X).IsLeftAdjoint := inferInstance
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft X)).leftAdjoint_preservesColimits
  infer_instance

private theorem moduleCat_tensorRight_isCardinalAccessible
    (R : Type u) [CommRing R] (κ : Cardinal.{u}) [Fact κ.IsRegular] (X : ModuleCat.{u} R) :
    (tensorRight X).IsCardinalAccessible κ := by
  have : MonoidalClosed (ModuleCat.{u} R) := inferInstance
  have : (tensorRight X).IsLeftAdjoint := inferInstance
  have : PreservesColimitsOfSize.{u, u} (tensorRight X) :=
    (Adjunction.ofIsLeftAdjoint (tensorRight X)).leftAdjoint_preservesColimits
  infer_instance

private theorem comon_moduleCat_alephOne (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (Comon (ModuleCat.{u} R)) alephOne.{u} ∧
      ∀ C : Comon (ModuleCat.{u} R),
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} C.X alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have _ := ModuleCat.isCardinalLocallyPresentable R alephOne.{u}
  have : ∀ X : ModuleCat.{u} R, (tensorLeft X).IsCardinalAccessible alephOne.{u} :=
    fun X ↦ moduleCat_tensorLeft_isCardinalAccessible R alephOne.{u} X
  have : ∀ X : ModuleCat.{u} R, (tensorRight X).IsCardinalAccessible alephOne.{u} :=
    fun X ↦ moduleCat_tensorRight_isCardinalAccessible R alephOne.{u} X
  exact comonoids_accessible_theorem (M := ModuleCat.{u} R) alephOne.{u} Cardinal.aleph0.{u}
    le_rfl aleph0_lt_alephOne

private theorem commComon_moduleCat_alephOne (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (CommComon (ModuleCat.{u} R)) alephOne.{u} ∧
      ∀ C : CommComon (ModuleCat.{u} R),
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} C.X alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have _ := ModuleCat.isCardinalLocallyPresentable R alephOne.{u}
  have : ∀ X : ModuleCat.{u} R, (tensorLeft X).IsCardinalAccessible alephOne.{u} :=
    fun X ↦ moduleCat_tensorLeft_isCardinalAccessible R alephOne.{u} X
  have : ∀ X : ModuleCat.{u} R, (tensorRight X).IsCardinalAccessible alephOne.{u} :=
    fun X ↦ moduleCat_tensorRight_isCardinalAccessible R alephOne.{u} X
  exact cocomm_comonoids_accessible_theorem (M := ModuleCat.{u} R) alephOne.{u}
    Cardinal.aleph0.{u} le_rfl aleph0_lt_alephOne

/-- **Theorem 3.2(a)** (`\label{coalgebras-locally-presentable-theorem}`): For any commutative
ring `R : Type u`, `CoalgCat.{u} R` is locally `ℵ₁`-presentable, and an object
`C : CoalgCat.{u} R` is `ℵ₁`-presentable in `CoalgCat.{u} R` if and only if its underlying
`R`-module `ModuleCat.of R C` is `ℵ₁`-presentable in `ModuleCat.{u} R`. -/
theorem coalgebras_locally_presentable_noncocomm (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalLocallyPresentable.{u} (CoalgCat.{u} R) alephOne.{u} ∧
      ∀ C : CoalgCat.{u} R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} (ModuleCat.of R C) alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hComon := comon_moduleCat_alephOne R
  have _ : IsCardinalAccessibleCategory.{u} (Comon (ModuleCat.{u} R)) alephOne.{u} := hComon.1
  have _ : IsCardinalAccessibleCategory.{u} (CoalgCat.{u} R) alephOne.{u} :=
    (CoalgCat.comonEquivalence (R := R)).symm.isCardinalAccessibleCategory alephOne.{u}
  have _ : HasColimitsOfSize.{u, u} (CoalgCat.{u} R) := (coalgebras_cocomplete R).1
  refine ⟨{}, fun C ↦ ?_⟩
  have h1 : IsCardinalPresentable.{u}
      ((CoalgCat.comonEquivalence (R := R)).functor.obj C) alephOne.{u} ↔
      IsCardinalPresentable.{u} C alephOne.{u} :=
    isCardinalPresentable_iff_of_isEquivalence C alephOne.{u}
      (CoalgCat.comonEquivalence (R := R)).functor
  exact h1.symm.trans (hComon.2 _)

/-- Module-theoretic characterization of `ℵ₁`-presentable objects in `CoalgCat.{u} R`
(Theorem 3.2(a)): `C : CoalgCat.{u} R` is `ℵ₁`-presentable if and only if
`Module.IsCardinalPresentable R C alephOne.{u}`. -/
theorem coalgebras_isCardinalPresentable_iff_module (R : Type u) [CommRing R]
    (C : CoalgCat.{u} R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable R C alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  exact ((coalgebras_locally_presentable_noncocomm R).2 C).trans
    (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable
      (ModuleCat.of R C) alephOne.{u})

/-- **Theorem 3.2(b)** (`\label{coalgebras-locally-presentable-theorem}`): For any commutative
ring `R : Type u`, `CommCoalgCat R` is locally `ℵ₁`-presentable, and an object
`C : CommCoalgCat R` is `ℵ₁`-presentable in `CommCoalgCat R` if and only if its underlying
`R`-module `(CommCoalgCat.forgetToMod R).obj C` is `ℵ₁`-presentable in `ModuleCat.{u} R`. -/
theorem coalgebras_locally_presentable_cocomm (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalLocallyPresentable.{u} (CommCoalgCat R) alephOne.{u} ∧
      ∀ C : CommCoalgCat R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} ((CommCoalgCat.forgetToMod R).obj C) alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hComm := commComon_moduleCat_alephOne R
  have _ : IsCardinalAccessibleCategory.{u} (CommComon (ModuleCat.{u} R)) alephOne.{u} :=
    hComm.1
  have _ : IsCardinalAccessibleCategory.{u} (CommCoalgCat R) alephOne.{u} :=
    (commCoalgEquivCommComon R).symm.isCardinalAccessibleCategory alephOne.{u}
  have _ : HasColimitsOfSize.{u, u} (CommCoalgCat R) := (coalgebras_cocomplete R).2.1
  refine ⟨{}, fun C ↦ ?_⟩
  have h1 : IsCardinalPresentable.{u}
      ((commCoalgEquivCommComon R).functor.obj C) alephOne.{u} ↔
      IsCardinalPresentable.{u} C alephOne.{u} :=
    isCardinalPresentable_iff_of_isEquivalence C alephOne.{u}
      (commCoalgEquivCommComon R).functor
  have hX : ((commCoalgEquivCommComon R).functor.obj C).X =
      (CommCoalgCat.forgetToMod R).obj C := by
    rw [commCoalgEquivCommComon_functor_obj_X, CommCoalgCat.forgetToMod_obj]
  exact h1.symm.trans ((hComm.2 _).trans (by rw [hX]))

/-- Module-theoretic characterization of `ℵ₁`-presentable objects in `CommCoalgCat R`
(Theorem 3.2(b)): `C : CommCoalgCat R` is `ℵ₁`-presentable if and only if
`Module.IsCardinalPresentable R C.obj alephOne.{u}`. -/
theorem commCoalgebras_isCardinalPresentable_iff_module (R : Type u) [CommRing R]
    (C : CommCoalgCat R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable R C.obj alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  refine ((coalgebras_locally_presentable_cocomm R).2 C).trans ?_
  rw [CommCoalgCat.forgetToMod_obj]
  exact ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable
    (ModuleCat.of R C.obj) alephOne.{u}

/-- **Theorem 3.2** (`\label{coalgebras-locally-presentable-theorem}`): For any commutative ring
`R : Type u`, the categories `CoalgCat.{u} R` and `CommCoalgCat R` are locally `ℵ₁`-presentable,
and in both categories an object is `ℵ₁`-presentable if and only if its underlying `R`-module is
`ℵ₁`-presentable in `ModuleCat.{u} R`. -/
theorem coalgebras_locally_presentable_theorem (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalLocallyPresentable.{u} (CoalgCat.{u} R) alephOne.{u} ∧
      (∀ C : CoalgCat.{u} R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} (ModuleCat.of R C) alephOne.{u}) ∧
      IsCardinalLocallyPresentable.{u} (CommCoalgCat R) alephOne.{u} ∧
      (∀ C : CommCoalgCat R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} ((CommCoalgCat.forgetToMod R).obj C) alephOne.{u}) :=
  let hA := coalgebras_locally_presentable_noncocomm R
  let hB := coalgebras_locally_presentable_cocomm R
  ⟨hA.1, hA.2, hB.1, hB.2⟩

end Theorem3_2

/-! ### 2. `ℵ₁`-Accessibility of Flat Coalgebras (Section 4, Theorem 4.1) -/

section Theorem4_1

/-- Bridge between `isFlatCoalgProp R` and `ModuleCat.isFlat R` along the forgetful functor. -/
theorem isFlatCoalgProp_iff_moduleIsFlat (R : Type u) [CommRing R] (C : CoalgCat.{u} R) :
    isFlatCoalgProp R C ↔
      ModuleCat.isFlat R ((forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)).obj C) := by
  rw [isFlatCoalgProp_iff, CoalgCat.forget₂_obj, ModuleCat.isFlat_iff]
  exact (Module.isFlat_iff_flat (R := R) (M := C)).symm

/-- Bridge between `isFlatCommCoalgProp R` and `ModuleCat.isFlat R` along `forgetToMod`. -/
theorem isFlatCommCoalgProp_iff_moduleIsFlat (R : Type u) [CommRing R]
    (C : CommCoalgCat R) :
    isFlatCommCoalgProp R C ↔ ModuleCat.isFlat R ((CommCoalgCat.forgetToMod R).obj C) := by
  rw [isFlatCommCoalgProp_iff, CommCoalgCat.forgetToMod_obj, ModuleCat.isFlat_iff]
  exact (Module.isFlat_iff_flat (R := R) (M := C.obj)).symm

/-- Canonical equivalence between the categorical pseudopullback of
`forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)` and `(ModuleCat.isFlat R).ι` over `ModuleCat.{u} R`
and the category `FlatCoalgCat R` of flat `R`-coalgebras. -/
@[expose] noncomputable def flatCoalgEquivPullback (R : Type u) [CommRing R] :
    CategoricalPullback (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) (ModuleCat.isFlat R).ι ≌
      FlatCoalgCat R :=
  categoricalPullbackFullSubcategoryEquivOfIff
    (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) (ModuleCat.isFlat R)
    (isFlatCoalgProp R) (isFlatCoalgProp_iff_moduleIsFlat R)

theorem flatCoalgEquivPullback_def (R : Type u) [CommRing R] :
    flatCoalgEquivPullback R =
      categoricalPullbackFullSubcategoryEquivOfIff
        (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) (ModuleCat.isFlat R)
        (isFlatCoalgProp R) (isFlatCoalgProp_iff_moduleIsFlat R) :=
  rfl

@[simp]
theorem flatCoalgEquivPullback_inverse_obj_fst (R : Type u) [CommRing R] (C : FlatCoalgCat R) :
    ((flatCoalgEquivPullback R).inverse.obj C).fst = C.obj :=
  rfl

@[simp]
theorem flatCoalgEquivPullback_inverse_obj_snd_obj (R : Type u) [CommRing R]
    (C : FlatCoalgCat R) :
    ((flatCoalgEquivPullback R).inverse.obj C).snd.obj = (FlatCoalgCat.forgetToMod R).obj C :=
  rfl

/-- Canonical equivalence between the categorical pseudopullback of `CommCoalgCat.forgetToMod R`
and `(ModuleCat.isFlat R).ι` over `ModuleCat.{u} R` and the category `FlatCommCoalgCat R` of flat
cocommutative `R`-coalgebras. -/
@[expose] noncomputable def flatCommCoalgEquivPullback (R : Type u) [CommRing R] :
    CategoricalPullback (CommCoalgCat.forgetToMod R) (ModuleCat.isFlat R).ι ≌
      FlatCommCoalgCat R :=
  categoricalPullbackFullSubcategoryEquivOfIff
    (CommCoalgCat.forgetToMod R) (ModuleCat.isFlat R)
    (isFlatCommCoalgProp R) (isFlatCommCoalgProp_iff_moduleIsFlat R)

theorem flatCommCoalgEquivPullback_def (R : Type u) [CommRing R] :
    flatCommCoalgEquivPullback R =
      categoricalPullbackFullSubcategoryEquivOfIff
        (CommCoalgCat.forgetToMod R) (ModuleCat.isFlat R)
        (isFlatCommCoalgProp R) (isFlatCommCoalgProp_iff_moduleIsFlat R) :=
  rfl

@[simp]
theorem flatCommCoalgEquivPullback_inverse_obj_fst (R : Type u) [CommRing R]
    (C : FlatCommCoalgCat R) :
    ((flatCommCoalgEquivPullback R).inverse.obj C).fst = C.obj :=
  rfl

@[simp]
theorem flatCommCoalgEquivPullback_inverse_obj_snd_obj (R : Type u) [CommRing R]
    (C : FlatCommCoalgCat R) :
    ((flatCommCoalgEquivPullback R).inverse.obj C).snd.obj =
      (FlatCommCoalgCat.forgetToMod R).obj C :=
  rfl

private theorem flatCoalg_pseudopullback_aux (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    let F₁ := forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)
    let F₂ := (ModuleCat.isFlat R).ι
    IsCardinalAccessibleCategory.{u} (CategoricalPullback F₁ F₂) alephOne.{u} ∧
      ∀ X : CategoricalPullback F₁ F₂,
        IsCardinalPresentable.{u} X alephOne.{u} ↔
          IsCardinalPresentable.{u} X.fst alephOne.{u} ∧
            IsCardinalPresentable.{u} X.snd alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have _ := ModuleCat.isCardinalLocallyPresentable R alephOne.{u}
  have hThm32 := coalgebras_locally_presentable_noncocomm R
  have hcc := coalgebras_cocomplete R
  have _ : IsCardinalLocallyPresentable.{u} (CoalgCat.{u} R) alephOne.{u} := hThm32.1
  have _ : HasColimitsOfSize.{u, u} (CoalgCat.{u} R) := hcc.1
  have _ : PreservesColimitsOfSize.{u, u} (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)) :=
    hcc.2.2.1
  have _ : IsFiltered (Cardinal.aleph0.{u}).ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  have hF₁_pres : ∀ S : CoalgCat.{u} R,
      IsCardinalPresentable.{u} S alephOne.{u} →
      IsCardinalPresentable.{u} ((forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R)).obj S)
        alephOne.{u} :=
    fun S hS ↦ (hThm32.2 S).1 hS
  have hF₂_pres : ∀ S : FlatModuleCat R,
      IsCardinalPresentable.{u} S alephOne.{u} →
      IsCardinalPresentable.{u} ((ModuleCat.isFlat R).ι.obj S) alephOne.{u} :=
    fun S hS ↦ (FlatModuleCat.isCardinalPresentable_iff S alephOne.{u}).1 hS
  exact pseudopullback_theorem (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))
    (ModuleCat.isFlat R).ι hF₁_pres hF₂_pres le_rfl aleph0_lt_alephOne

private theorem flatCommCoalg_pseudopullback_aux (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    let F₁ := CommCoalgCat.forgetToMod R
    let F₂ := (ModuleCat.isFlat R).ι
    IsCardinalAccessibleCategory.{u} (CategoricalPullback F₁ F₂) alephOne.{u} ∧
      ∀ X : CategoricalPullback F₁ F₂,
        IsCardinalPresentable.{u} X alephOne.{u} ↔
          IsCardinalPresentable.{u} X.fst alephOne.{u} ∧
            IsCardinalPresentable.{u} X.snd alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have _ := ModuleCat.isCardinalLocallyPresentable R alephOne.{u}
  have hThm32 := coalgebras_locally_presentable_cocomm R
  have hcc := coalgebras_cocomplete R
  have _ : IsCardinalLocallyPresentable.{u} (CommCoalgCat R) alephOne.{u} := hThm32.1
  have _ : HasColimitsOfSize.{u, u} (CommCoalgCat R) := hcc.2.1
  have _ : PreservesColimitsOfSize.{u, u} (CommCoalgCat.forgetToMod R) := hcc.2.2.2
  have _ : IsFiltered (Cardinal.aleph0.{u}).ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  have hF₁_pres : ∀ S : CommCoalgCat R,
      IsCardinalPresentable.{u} S alephOne.{u} →
      IsCardinalPresentable.{u} ((CommCoalgCat.forgetToMod R).obj S) alephOne.{u} :=
    fun S hS ↦ (hThm32.2 S).1 hS
  have hF₂_pres : ∀ S : FlatModuleCat R,
      IsCardinalPresentable.{u} S alephOne.{u} →
      IsCardinalPresentable.{u} ((ModuleCat.isFlat R).ι.obj S) alephOne.{u} :=
    fun S hS ↦ (FlatModuleCat.isCardinalPresentable_iff S alephOne.{u}).1 hS
  exact pseudopullback_theorem (CommCoalgCat.forgetToMod R) (ModuleCat.isFlat R).ι
    hF₁_pres hF₂_pres le_rfl aleph0_lt_alephOne

/-- **Theorem 4.1(a)** (`\label{flat-coalgebras-accessible-theorem}`): For any commutative ring
`R : Type u`, the category `FlatCoalgCat R` of `R`-flat coassociative, counital `R`-coalgebras is
`ℵ₁`-accessible, and an object `C : FlatCoalgCat R` is `ℵ₁`-presentable in `FlatCoalgCat R` if
and only if its underlying `R`-module `(FlatCoalgCat.forgetToMod R).obj C` is `ℵ₁`-presentable in
`ModuleCat.{u} R`. -/
theorem flat_coalgebras_accessible_noncocomm (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (FlatCoalgCat R) alephOne.{u} ∧
      ∀ C : FlatCoalgCat R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} ((FlatCoalgCat.forgetToMod R).obj C) alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hpb := flatCoalg_pseudopullback_aux R
  have _ : IsCardinalAccessibleCategory.{u}
      (CategoricalPullback (forget₂ (CoalgCat.{u} R) (ModuleCat.{u} R))
        (ModuleCat.isFlat R).ι) alephOne.{u} := hpb.1
  have hacc : IsCardinalAccessibleCategory.{u} (FlatCoalgCat R) alephOne.{u} :=
    (flatCoalgEquivPullback R).isCardinalAccessibleCategory alephOne.{u}
  refine ⟨hacc, fun C ↦ ?_⟩
  have heq : IsCardinalPresentable.{u}
      ((flatCoalgEquivPullback R).inverse.obj C) alephOne.{u} ↔
      IsCardinalPresentable.{u} C alephOne.{u} :=
    isCardinalPresentable_iff_of_isEquivalence C alephOne.{u} (flatCoalgEquivPullback R).inverse
  have hcomp := heq.symm.trans (hpb.2 ((flatCoalgEquivPullback R).inverse.obj C))
  rw [flatCoalgEquivPullback_inverse_obj_fst, FlatModuleCat.isCardinalPresentable_iff,
    flatCoalgEquivPullback_inverse_obj_snd_obj,
    (coalgebras_locally_presentable_noncocomm R).2 C.obj] at hcomp
  change IsCardinalPresentable.{u} C alephOne.{u} ↔
    IsCardinalPresentable.{u} ((FlatCoalgCat.forgetToMod R).obj C) alephOne.{u} ∧
      IsCardinalPresentable.{u} ((FlatCoalgCat.forgetToMod R).obj C) alephOne.{u} at hcomp
  exact hcomp.trans and_self_iff

/-- Module-theoretic characterization of `ℵ₁`-presentable objects in `FlatCoalgCat R`
(Theorem 4.1(a)): `C : FlatCoalgCat R` is `ℵ₁`-presentable if and only if
`Module.IsCardinalPresentable R C.obj alephOne.{u}`. -/
theorem flatCoalgebras_isCardinalPresentable_iff_module (R : Type u) [CommRing R]
    (C : FlatCoalgCat R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable R C.obj alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  refine ((flat_coalgebras_accessible_noncocomm R).2 C).trans ?_
  rw [FlatCoalgCat.forgetToMod_obj]
  exact ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable
    (ModuleCat.of R C.obj) alephOne.{u}

/-- **Theorem 4.1(b)** (`\label{flat-coalgebras-accessible-theorem}`): For any commutative ring
`R : Type u`, the category `FlatCommCoalgCat R` of `R`-flat coassociative, counital, cocommutative
`R`-coalgebras is `ℵ₁`-accessible, and an object `C : FlatCommCoalgCat R` is `ℵ₁`-presentable in
`FlatCommCoalgCat R` if and only if its underlying `R`-module
`(FlatCommCoalgCat.forgetToMod R).obj C` is `ℵ₁`-presentable in `ModuleCat.{u} R`. -/
theorem flat_coalgebras_accessible_cocomm (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (FlatCommCoalgCat R) alephOne.{u} ∧
      ∀ C : FlatCommCoalgCat R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} ((FlatCommCoalgCat.forgetToMod R).obj C) alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hpb := flatCommCoalg_pseudopullback_aux R
  have _ : IsCardinalAccessibleCategory.{u}
      (CategoricalPullback (CommCoalgCat.forgetToMod R) (ModuleCat.isFlat R).ι)
      alephOne.{u} := hpb.1
  have hacc : IsCardinalAccessibleCategory.{u} (FlatCommCoalgCat R) alephOne.{u} :=
    (flatCommCoalgEquivPullback R).isCardinalAccessibleCategory alephOne.{u}
  refine ⟨hacc, fun C ↦ ?_⟩
  have heq : IsCardinalPresentable.{u}
      ((flatCommCoalgEquivPullback R).inverse.obj C) alephOne.{u} ↔
      IsCardinalPresentable.{u} C alephOne.{u} :=
    isCardinalPresentable_iff_of_isEquivalence C alephOne.{u}
      (flatCommCoalgEquivPullback R).inverse
  have hcomp := heq.symm.trans (hpb.2 ((flatCommCoalgEquivPullback R).inverse.obj C))
  rw [flatCommCoalgEquivPullback_inverse_obj_fst, FlatModuleCat.isCardinalPresentable_iff,
    flatCommCoalgEquivPullback_inverse_obj_snd_obj,
    (coalgebras_locally_presentable_cocomm R).2 C.obj] at hcomp
  change IsCardinalPresentable.{u} C alephOne.{u} ↔
    IsCardinalPresentable.{u} ((FlatCommCoalgCat.forgetToMod R).obj C) alephOne.{u} ∧
      IsCardinalPresentable.{u} ((FlatCommCoalgCat.forgetToMod R).obj C) alephOne.{u} at hcomp
  exact hcomp.trans and_self_iff

/-- Module-theoretic characterization of `ℵ₁`-presentable objects in `FlatCommCoalgCat R`
(Theorem 4.1(b)): `C : FlatCommCoalgCat R` is `ℵ₁`-presentable if and only if
`Module.IsCardinalPresentable R C.obj.obj alephOne.{u}`. -/
theorem flatCommCoalgebras_isCardinalPresentable_iff_module (R : Type u) [CommRing R]
    (C : FlatCommCoalgCat R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable R C.obj.obj alephOne.{u} := by
  have _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  refine ((flat_coalgebras_accessible_cocomm R).2 C).trans ?_
  rw [FlatCommCoalgCat.forgetToMod_obj]
  exact ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable
    (ModuleCat.of R C.obj.obj) alephOne.{u}

/-- **Theorem 4.1** (`\label{flat-coalgebras-accessible-theorem}`): For any commutative ring
`R : Type u`, the categories `FlatCoalgCat R` and `FlatCommCoalgCat R` are `ℵ₁`-accessible, and in
both categories an object is `ℵ₁`-presentable if and only if its underlying `R`-module is
`ℵ₁`-presentable in `ModuleCat.{u} R`. -/
theorem flat_coalgebras_accessible_theorem (R : Type u) [CommRing R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (FlatCoalgCat R) alephOne.{u} ∧
      (∀ C : FlatCoalgCat R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} ((FlatCoalgCat.forgetToMod R).obj C) alephOne.{u}) ∧
      IsCardinalAccessibleCategory.{u} (FlatCommCoalgCat R) alephOne.{u} ∧
      (∀ C : FlatCommCoalgCat R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} ((FlatCommCoalgCat.forgetToMod R).obj C) alephOne.{u}) :=
  let hA := flat_coalgebras_accessible_noncocomm R
  let hB := flat_coalgebras_accessible_cocomm R
  ⟨hA.1, hA.2, hB.1, hB.2⟩

end Theorem4_1

/-! ### 3. Non-Degenerate `[Nontrivial]` Witnesses -/

section Witnesses

private noncomputable def splitNullCoalgComul (R : Type u) [CommRing R] (I : Ideal R) :
    (R × (R ⧸ I)) →ₗ[R] TensorProduct R (R × (R ⧸ I)) (R × (R ⧸ I)) :=
  let C := R × (R ⧸ I)
  let e : C := (1, 0)
  let inl := LinearMap.inl R R (R ⧸ I)
  let inr := LinearMap.inr R R (R ⧸ I)
  let fst := LinearMap.fst R R (R ⧸ I)
  let snd := LinearMap.snd R R (R ⧸ I)
  ((TensorProduct.mk R C C).flip e).comp (inl.comp fst) +
    ((TensorProduct.mk R C C).flip e).comp (inr.comp snd) +
    ((TensorProduct.mk R C C e).comp (inr.comp snd))

private lemma splitNullCoalgComul_apply (R : Type u) [CommRing R] (I : Ideal R)
    (r : R) (a : R ⧸ I) :
    splitNullCoalgComul R I (r, a) =
      (r, (0 : R ⧸ I)) ⊗ₜ[R] (1, (0 : R ⧸ I)) +
      (0, a) ⊗ₜ[R] (1, (0 : R ⧸ I)) +
      (1, (0 : R ⧸ I)) ⊗ₜ[R] (0, a) :=
  rfl

private lemma splitNullCoalgComul_one_zero (R : Type u) [CommRing R] (I : Ideal R) :
    splitNullCoalgComul R I (1, (0 : R ⧸ I)) =
      (1, (0 : R ⧸ I)) ⊗ₜ[R] (1, (0 : R ⧸ I)) := by
  have hz : (0, (0 : R ⧸ I)) = (0 : R × (R ⧸ I)) := rfl
  rw [splitNullCoalgComul_apply, hz, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    add_zero, add_zero]

private lemma splitNullCoalgComul_zero (R : Type u) [CommRing R] (I : Ideal R) (a : R ⧸ I) :
    splitNullCoalgComul R I (0, a) =
      (0, a) ⊗ₜ[R] (1, (0 : R ⧸ I)) + (1, (0 : R ⧸ I)) ⊗ₜ[R] (0, a) := by
  have hz : (0, (0 : R ⧸ I)) = (0 : R × (R ⧸ I)) := rfl
  rw [splitNullCoalgComul_apply, hz, TensorProduct.zero_tmul, zero_add]

private lemma ext_prod_quot (R : Type u) [CommRing R] (I : Ideal R)
    {M : Type u} [AddCommGroup M] [Module R M]
    {f g : (R × (R ⧸ I)) →ₗ[R] M}
    (h1 : f (1, 0) = g (1, 0)) (h2 : ∀ a, f (0, a) = g (0, a)) : f = g := by
  refine LinearMap.ext fun ⟨r, a⟩ ↦ ?_
  have hsplit : (r, a) = r • (1, (0 : R ⧸ I)) + (0, a) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, map_smul, map_smul, h1, h2]

@[instance_reducible]
private noncomputable def splitNullCoalgebra (R : Type u) [CommRing R] (I : Ideal R) :
    Coalgebra R (R × (R ⧸ I)) :=
  let C := R × (R ⧸ I)
  let counit : C →ₗ[R] R := LinearMap.fst R R (R ⧸ I)
  { comul := splitNullCoalgComul R I
    counit := counit
    coassoc := by
      refine ext_prod_quot R I ?_ fun a ↦ ?_
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          splitNullCoalgComul_one_zero, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
          splitNullCoalgComul_one_zero, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
      · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, splitNullCoalgComul_zero, map_add,
          LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, splitNullCoalgComul_one_zero,
          TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul]
        abel
    rTensor_counit_comp_comul := by
      refine ext_prod_quot R I ?_ fun a ↦ ?_
      · rw [LinearMap.comp_apply, splitNullCoalgComul_one_zero, LinearMap.rTensor_tmul]
        simp [counit]
      · rw [LinearMap.comp_apply, splitNullCoalgComul_zero, map_add,
          LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
        simp [counit]
    lTensor_counit_comp_comul := by
      refine ext_prod_quot R I ?_ fun a ↦ ?_
      · rw [LinearMap.comp_apply, splitNullCoalgComul_one_zero, LinearMap.lTensor_tmul]
        simp [counit]
      · rw [LinearMap.comp_apply, splitNullCoalgComul_zero, map_add,
          LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
        simp [counit] }

private lemma splitNullCoalgebra_isCocomm (R : Type u) [CommRing R] (I : Ideal R) :
    @Coalgebra.IsCocomm R (R × (R ⧸ I)) _ _ _ (splitNullCoalgebra R I) := by
  let _ : Coalgebra R (R × (R ⧸ I)) := splitNullCoalgebra R I
  refine ⟨ext_prod_quot R I ?_ fun a ↦ ?_⟩
  · change (TensorProduct.comm R _ _) (splitNullCoalgComul R I (1, 0)) =
      splitNullCoalgComul R I (1, 0)
    rw [splitNullCoalgComul_one_zero, TensorProduct.comm_tmul]
  · change (TensorProduct.comm R _ _) (splitNullCoalgComul R I (0, a)) =
      splitNullCoalgComul R I (0, a)
    simp only [splitNullCoalgComul_zero, map_add, TensorProduct.comm_tmul]
    exact add_comm _ _

/-- A concrete cocommutative `ℤ`-coalgebra on `ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})`, obtained as the
split-zero extension of `ℤ` by `ℤ / 2ℤ` with grouplike element `(1, 0)` and primitive torsion
summand `{0} × (ℤ / 2ℤ)`. -/
noncomputable def nonFlatIntCoalg : CommCoalgCat ℤ :=
  let _ : Coalgebra ℤ (ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
    splitNullCoalgebra ℤ (Ideal.span {(2 : ℤ)})
  let _ : Coalgebra.IsCocomm ℤ (ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
    splitNullCoalgebra_isCocomm ℤ (Ideal.span {(2 : ℤ)})
  CommCoalgCat.of ℤ (ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)}))

/-- The cocommutative `ℤ`-coalgebra `nonFlatIntCoalg` is not `ℤ`-flat, distinguishing
`FlatCoalgCat ℤ` from `CoalgCat.{0} ℤ` and `FlatCommCoalgCat ℤ` from `CommCoalgCat ℤ`. -/
theorem nonFlatIntCoalg_not_flat :
    ¬ isFlatCoalgProp ℤ nonFlatIntCoalg.obj ∧ ¬ isFlatCommCoalgProp ℤ nonFlatIntCoalg := by
  have hnot_mod : ¬ Module.Flat ℤ (ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
    intro hflat
    have hisFlat : Module.IsFlat ℤ (ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
      Module.isFlat_iff_flat.mpr hflat
    have htors : Module.IsFlat ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
      rw [Module.isFlat_iff] at hisFlat ⊢
      intro P _ _ _ f
      obtain ⟨k, g, h, hcomp⟩ := hisFlat ((LinearMap.inr ℤ ℤ _).comp f)
      refine ⟨k, g, (LinearMap.snd ℤ ℤ _).comp h, ?_⟩
      ext p
      have hp := LinearMap.congr_fun hcomp p
      have hsnd := congrArg Prod.snd hp
      simpa [LinearMap.comp_apply] using hsnd
    exact Module.not_isFlat_int_quotient_span_two htors
  have h1 : ¬ isFlatCoalgProp ℤ nonFlatIntCoalg.obj := by
    rw [isFlatCoalgProp_iff]
    exact hnot_mod
  have h2 : ¬ isFlatCommCoalgProp ℤ nonFlatIntCoalg := by
    rw [isFlatCommCoalgProp_iff]
    exact hnot_mod
  exact ⟨h1, h2⟩

/-- Despite failing flatness, `nonFlatIntCoalg` has a countable underlying `ℤ`-module and is
therefore `ℵ₁`-presentable in both `CommCoalgCat ℤ` and `CoalgCat.{0} ℤ`. -/
theorem nonFlatIntCoalg_isCardinalPresentable :
    let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{0} nonFlatIntCoalg alephOne.{0} ∧
      IsCardinalPresentable.{0} nonFlatIntCoalg.obj alephOne.{0} := by
  have _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
  have hz : #ℤ < alephOne.{0} := Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne
  have hquot : #(ℤ ⧸ Ideal.span {(2 : ℤ)}) ≤ #ℤ :=
    Cardinal.mk_le_of_surjective (Submodule.mkQ_surjective _)
  have hprod : #(ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})) < alephOne.{0} := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt (Fact.out : alephOne.{0}.IsRegular).aleph0_le hz
      (hquot.trans_lt hz)
  have hmod : IsCardinalPresentable.{0}
      (ModuleCat.of ℤ (nonFlatIntCoalg.obj : Type 0)) alephOne.{0} :=
    (ModuleCat.isCardinalPresentable_iff_card_lt _ alephOne.{0} hz).mpr hprod
  have hcomm : IsCardinalPresentable.{0} nonFlatIntCoalg alephOne.{0} := by
    refine ((coalgebras_locally_presentable_cocomm ℤ).2 nonFlatIntCoalg).mpr ?_
    rw [CommCoalgCat.forgetToMod_obj]
    exact hmod
  have hcoalg : IsCardinalPresentable.{0} nonFlatIntCoalg.obj alephOne.{0} :=
    ((coalgebras_locally_presentable_noncocomm ℤ).2 nonFlatIntCoalg.obj).mpr hmod
  exact ⟨hcomm, hcoalg⟩

private lemma not_moduleFinite_finsupp_nat (R : Type 0) [Ring R] [Nontrivial R] :
    ¬ Module.Finite R (ℕ →₀ R) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let N : ℕ := s.sup (fun f ↦ f.support.sup id) + 1
  have hzero : ∀ x ∈ Submodule.span R (s : Set (ℕ →₀ R)), x N = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ ↦ y N = 0) ?_ (by simp) ?_ ?_ hx
    · intro f hf
      by_contra hne
      have hmem : N ∈ f.support := Finsupp.mem_support_iff.mpr hne
      have hle1 : N ≤ f.support.sup id := Finset.le_sup (f := id) hmem
      have hle2 : f.support.sup id ≤ s.sup (fun g ↦ g.support.sup id) :=
        Finset.le_sup (f := fun g : ℕ →₀ R ↦ g.support.sup id) hf
      omega
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro r a _ ha
      simp [ha]
  have hmem : Finsupp.single N (1 : R) ∈ Submodule.span R (s : Set (ℕ →₀ R)) := by
    rw [hs]
    exact Submodule.mem_top
  have h1 := hzero _ hmem
  simp at h1

private theorem coalgebras_nontrivial_of_nontrivial_ring
    (R : Type 0) [CommRing R] [Nontrivial R] :
    Nontrivial (CoalgCat.{0} R) ∧
      Nontrivial (CommCoalgCat R) ∧
      Nontrivial (FlatCoalgCat R) ∧
      Nontrivial (FlatCommCoalgCat R) := by
  let Z : FlatCommCoalgCat R := FlatCommCoalgCat.of R (Empty →₀ R)
  let U : FlatCommCoalgCat R := FlatCommCoalgCat.of R R
  have hne_fcomm : Z ≠ U := fun h ↦ by
    have heq : (Empty →₀ R) = R :=
      congrArg (fun C : FlatCommCoalgCat R ↦ (C.obj.obj : Type 0)) h
    have hsub : Subsingleton R := heq ▸ (inferInstance : Subsingleton (Empty →₀ R))
    exact zero_ne_one (α := R) (Subsingleton.elim 0 1)
  have hne_flat : FlatCoalgCat.of R (Empty →₀ R) ≠ FlatCoalgCat.of R R := fun h ↦ by
    have heq : (Empty →₀ R) = R :=
      congrArg (fun C : FlatCoalgCat R ↦ (C.obj : Type 0)) h
    have hsub : Subsingleton R := heq ▸ (inferInstance : Subsingleton (Empty →₀ R))
    exact zero_ne_one (α := R) (Subsingleton.elim 0 1)
  have hne_comm : CommCoalgCat.of R (Empty →₀ R) ≠ CommCoalgCat.of R R := fun h ↦ by
    have heq : (Empty →₀ R) = R :=
      congrArg (fun C : CommCoalgCat R ↦ (C.obj : Type 0)) h
    have hsub : Subsingleton R := heq ▸ (inferInstance : Subsingleton (Empty →₀ R))
    exact zero_ne_one (α := R) (Subsingleton.elim 0 1)
  have hne_coalg : CoalgCat.of R (Empty →₀ R) ≠ CoalgCat.of R R := fun h ↦ by
    have heq : (Empty →₀ R) = R :=
      congrArg (fun C : CoalgCat.{0} R ↦ (C : Type 0)) h
    have hsub : Subsingleton R := heq ▸ (inferInstance : Subsingleton (Empty →₀ R))
    exact zero_ne_one (α := R) (Subsingleton.elim 0 1)
  exact ⟨⟨_, _, hne_coalg⟩, ⟨_, _, hne_comm⟩, ⟨_, _, hne_flat⟩, ⟨_, _, hne_fcomm⟩⟩

/-- Non-degenerate `[Nontrivial]` witness instantiating Theorems 3.2(a, b) and 4.1(a, b)
(`coalgebras_locally_presentable_theorem` and `flat_coalgebras_accessible_theorem`) over `ℤ` and
`ℚ`:
- `CoalgCat.{0} ℤ`, `CommCoalgCat ℤ`, `FlatCoalgCat ℤ`, and `FlatCommCoalgCat ℤ` (and likewise
  over `ℚ`) are all `Nontrivial`.
- All four categories over `ℤ` and `ℚ` satisfy the local `ℵ₁`-presentability and
  `ℵ₁`-accessibility conclusions of Theorems 3.2 and 4.1.
- The countably generated free cocommutative coalgebra `ℕ →₀ ℤ` is `ℵ₁`-presentable in
  `CoalgCat.{0} ℤ`, `CommCoalgCat ℤ`, `FlatCoalgCat ℤ`, and `FlatCommCoalgCat ℤ`, while failing
  finite presentability as a `ℤ`-module (and likewise `ℕ →₀ ℚ` over `ℚ`).
- `nonFlatIntCoalg` (`ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)})`) is `ℵ₁`-presentable in `CommCoalgCat ℤ`
  and `CoalgCat.{0} ℤ` while failing `ℤ`-flatness. -/
theorem coalgebras_nontrivial_witness :
    let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
    Nontrivial (CoalgCat.{0} ℤ) ∧
      Nontrivial (CommCoalgCat ℤ) ∧
      Nontrivial (FlatCoalgCat ℤ) ∧
      Nontrivial (FlatCommCoalgCat ℤ) ∧
      IsCardinalLocallyPresentable.{0} (CoalgCat.{0} ℤ) alephOne.{0} ∧
      IsCardinalLocallyPresentable.{0} (CommCoalgCat ℤ) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (FlatCoalgCat ℤ) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (FlatCommCoalgCat ℤ) alephOne.{0} ∧
      ¬ IsFinitelyPresentable.{0} (ModuleCat.of ℤ (ℕ →₀ ℤ)) ∧
      IsCardinalPresentable.{0} (CoalgCat.of ℤ (ℕ →₀ ℤ)) alephOne.{0} ∧
      IsCardinalPresentable.{0} (CommCoalgCat.of ℤ (ℕ →₀ ℤ)) alephOne.{0} ∧
      IsCardinalPresentable.{0} (FlatCoalgCat.of ℤ (ℕ →₀ ℤ)) alephOne.{0} ∧
      IsCardinalPresentable.{0} (FlatCommCoalgCat.of ℤ (ℕ →₀ ℤ)) alephOne.{0} ∧
      ¬ isFlatCoalgProp ℤ nonFlatIntCoalg.obj ∧
      ¬ isFlatCommCoalgProp ℤ nonFlatIntCoalg ∧
      IsCardinalPresentable.{0} nonFlatIntCoalg alephOne.{0} ∧
      IsCardinalPresentable.{0} nonFlatIntCoalg.obj alephOne.{0} ∧
      Nontrivial (CoalgCat.{0} ℚ) ∧
      Nontrivial (CommCoalgCat ℚ) ∧
      Nontrivial (FlatCoalgCat ℚ) ∧
      Nontrivial (FlatCommCoalgCat ℚ) ∧
      IsCardinalLocallyPresentable.{0} (CoalgCat.{0} ℚ) alephOne.{0} ∧
      IsCardinalLocallyPresentable.{0} (CommCoalgCat ℚ) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (FlatCoalgCat ℚ) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (FlatCommCoalgCat ℚ) alephOne.{0} ∧
      IsCardinalPresentable.{0} (CoalgCat.of ℚ ℚ) alephOne.{0} ∧
      IsCardinalPresentable.{0} (FlatCommCoalgCat.of ℚ ℚ) alephOne.{0} ∧
      IsCardinalPresentable.{0} (CoalgCat.of ℚ (ℕ →₀ ℚ)) alephOne.{0} ∧
      IsCardinalPresentable.{0} (CommCoalgCat.of ℚ (ℕ →₀ ℚ)) alephOne.{0} ∧
      IsCardinalPresentable.{0} (FlatCoalgCat.of ℚ (ℕ →₀ ℚ)) alephOne.{0} ∧
      IsCardinalPresentable.{0} (FlatCommCoalgCat.of ℚ (ℕ →₀ ℚ)) alephOne.{0} := by
  have _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
  have hntZ := coalgebras_nontrivial_of_nontrivial_ring ℤ
  have hntQ := coalgebras_nontrivial_of_nontrivial_ring ℚ
  have hThm32Z := coalgebras_locally_presentable_theorem ℤ
  have hThm41Z := flat_coalgebras_accessible_theorem ℤ
  have hThm32Q := coalgebras_locally_presentable_theorem ℚ
  have hThm41Q := flat_coalgebras_accessible_theorem ℚ
  have hnat_card : #ℕ < alephOne.{0} := by simp
  have hq_card : #ℚ < alephOne.{0} := Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne
  have hq_mod : IsCardinalPresentable.{0} (ModuleCat.of ℚ ℚ) alephOne.{0} :=
    (ModuleCat.isCardinalPresentable_iff_card_lt _ alephOne.{0} hq_card).mpr hq_card
  have hfinsuppZ : IsCardinalPresentable.{0} (ModuleCat.of ℤ (ℕ →₀ ℤ)) alephOne.{0} :=
    ModuleCat.isCardinalPresentable_finsupp alephOne.{0} hnat_card
  have hfinsuppQ : IsCardinalPresentable.{0} (ModuleCat.of ℚ (ℕ →₀ ℚ)) alephOne.{0} :=
    ModuleCat.isCardinalPresentable_finsupp alephOne.{0} hnat_card
  have hnot_fp_Z : ¬ IsFinitelyPresentable.{0} (ModuleCat.of ℤ (ℕ →₀ ℤ)) := by
    rw [ModuleCat.isFinitelyPresentable_iff_finitePresentation]
    intro hfp
    have : Module.Finite ℤ (ℕ →₀ ℤ) := inferInstance
    exact not_moduleFinite_finsupp_nat ℤ this
  have hnf_flat := nonFlatIntCoalg_not_flat
  have hnf_pres := nonFlatIntCoalg_isCardinalPresentable
  refine ⟨hntZ.1, hntZ.2.1, hntZ.2.2.1, hntZ.2.2.2,
    hThm32Z.1, hThm32Z.2.2.1, hThm41Z.1, hThm41Z.2.2.1, hnot_fp_Z,
    (hThm32Z.2.1 (CoalgCat.of ℤ (ℕ →₀ ℤ))).mpr hfinsuppZ,
    (hThm32Z.2.2.2 (CommCoalgCat.of ℤ (ℕ →₀ ℤ))).mpr hfinsuppZ,
    (hThm41Z.2.1 (FlatCoalgCat.of ℤ (ℕ →₀ ℤ))).mpr hfinsuppZ,
    (hThm41Z.2.2.2 (FlatCommCoalgCat.of ℤ (ℕ →₀ ℤ))).mpr hfinsuppZ,
    hnf_flat.1, hnf_flat.2, hnf_pres.1, hnf_pres.2,
    hntQ.1, hntQ.2.1, hntQ.2.2.1, hntQ.2.2.2,
    hThm32Q.1, hThm32Q.2.2.1, hThm41Q.1, hThm41Q.2.2.1,
    (hThm32Q.2.1 (CoalgCat.of ℚ ℚ)).mpr hq_mod,
    (hThm41Q.2.2.2 (FlatCommCoalgCat.of ℚ ℚ)).mpr hq_mod,
    (hThm32Q.2.1 (CoalgCat.of ℚ (ℕ →₀ ℚ))).mpr hfinsuppQ,
    (hThm32Q.2.2.2 (CommCoalgCat.of ℚ (ℕ →₀ ℚ))).mpr hfinsuppQ,
    (hThm41Q.2.1 (FlatCoalgCat.of ℚ (ℕ →₀ ℚ))).mpr hfinsuppQ,
    (hThm41Q.2.2.2 (FlatCommCoalgCat.of ℚ (ℕ →₀ ℚ))).mpr hfinsuppQ⟩

end Witnesses

end Papers.arxiv_2401_02928
