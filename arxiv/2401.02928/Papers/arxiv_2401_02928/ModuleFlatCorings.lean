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
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2401_02928.CoringDefs
public import Papers.arxiv_2401_02928.Corings
public import Papers.arxiv_2401_02928.ModuleFlatBimodules
public import Papers.arxiv_2401_02928.ModuleFlatCoringDefs
public import Papers.arxiv_2401_02928.Preliminaries

import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Ring.Opposite
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Locally `κ`-Presentable Corings and Module-Flat Corings (Section 8, Part 3)

Formalization of Propositions 8.2, Theorem 8.3, and the noncommutative separation witnesses of
Section 8 (*Module-Flat Corings*) of Leonid Positselski's paper *The categories of corings and
coalgebras over a ring are locally countably presentable* (`arXiv:2401.02928`):

1. **Proposition 8.2** (`corings_kappa_locally_presentable`,
   `corings_kappa_presentable_iff_bimod`, `\label{corings-kappa-locally-presentable}`):
   for any uncountable regular cardinal `κ > ℵ₀`, `CoringCat k R` is locally `κ`-presentable and
   `κ`-presentable objects coincide with corings whose underlying enveloping module is
   `κ`-presentable.
2. **Theorem 8.3** (`rightFlatCorings_kappa_accessible`, `leftRightFlatCorings_kappa_accessible`,
   `module_flat_corings_kappa_accessible`, `\label{module-flat-corings-kappa-accessible}`):
   for any regular cardinal `κ > #R + ℵ₀`, both `RightFlatCoringCat k R` and
   `LeftRightFlatCoringCat k R` are `κ`-accessible, and their `κ`-presentable objects are precisely
   those of cardinality `< κ`.
3. **Zero, Sweedler, and noncommutative separation witnesses** over `k = ℤ` and
   `R = Matrix (Fin 2) (Fin 2) (Polynomial ℤ)`:
   - `zeroRightFlatCoring`, `zeroLeftRightFlatCoring`, `sweedlerCoring_isLeftFlat`,
     `sweedlerCoring_isRightFlat`, `sweedlerRightFlatCoring`, `sweedlerLeftRightFlatCoring`.
   - `regEnvBimod`, `regEnvBimod_isLeftRightFlat`, `not_isBimoduleFlat_regEnvBimod_matrix_poly_int`,
     `not_isBimoduleFlatCoringProp_reg_matrix_poly_int`, and `moduleFlatCorings_nontrivial_witness`,
     demonstrating that `CoringCat.reg ℤ R` is left and right `R`-flat yet not bimodule-flat over
     `R ⊗[ℤ] Rᵐᵒᵖ`.

## Main declarations

- `Papers.«arxiv-2401.02928».corings_kappa_locally_presentable`,
  `Papers.«arxiv-2401.02928».corings_kappa_presentable_iff_bimod`.
- `Papers.«arxiv-2401.02928».rightFlatCorings_kappa_accessible`,
  `Papers.«arxiv-2401.02928».leftRightFlatCorings_kappa_accessible`,
  `Papers.«arxiv-2401.02928».module_flat_corings_kappa_accessible`.
- `Papers.«arxiv-2401.02928».zeroRightFlatCoring`,
  `Papers.«arxiv-2401.02928».zeroLeftRightFlatCoring`,
  `Papers.«arxiv-2401.02928».sweedlerCoring_isLeftFlat`,
  `Papers.«arxiv-2401.02928».sweedlerCoring_isRightFlat`,
  `Papers.«arxiv-2401.02928».sweedlerRightFlatCoring`,
  `Papers.«arxiv-2401.02928».sweedlerLeftRightFlatCoring`,
  `Papers.«arxiv-2401.02928».regEnvBimod`,
  `Papers.«arxiv-2401.02928».regEnvBimod_isLeftRightFlat`,
  `Papers.«arxiv-2401.02928».not_isBimoduleFlat_regEnvBimod_matrix_poly_int`,
  `Papers.«arxiv-2401.02928».not_isBimoduleFlatCoringProp_reg_matrix_poly_int`,
  `Papers.«arxiv-2401.02928».moduleFlatCorings_nontrivial_witness`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Section 8
(`arXiv:2401.02928`):
- `\label{corings-kappa-locally-presentable}` (Proposition 8.2):
  `corings_kappa_locally_presentable`, `corings_kappa_presentable_iff_bimod`.
- `\label{module-flat-corings-kappa-accessible}` (Theorem 8.3(a, b)):
  `rightFlatCorings_kappa_accessible`, `leftRightFlatCorings_kappa_accessible`,
  `module_flat_corings_kappa_accessible`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped Cardinal ComonObj MonObj TensorProduct

universe u

/-! ### 1. Proposition 8.2: Local `κ`-Presentability of Corings -/

section Prop8_2

/-- **Proposition 8.2** (`\label{corings-kappa-locally-presentable}`): for any commutative ring
`k`, associative unital `k`-algebra `R`, and uncountable regular cardinal `κ > ℵ₀`,
`CoringCat k R` is locally `κ`-presentable, and an object `C : CoringCat k R` is `κ`-presentable
iff `(CoringCat.forgetToEnvelopingMod k R).obj C` is `κ`-presentable in
`ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
theorem corings_kappa_locally_presentable
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : Cardinal.aleph0.{u} < κ) :
    IsCardinalLocallyPresentable.{u} (CoringCat k R) κ ∧
      ∀ C : CoringCat k R,
        IsCardinalPresentable.{u} C κ ↔
          IsCardinalPresentable.{u} ((CoringCat.forgetToEnvelopingMod k R).obj C) κ :=
  corings_kappa_locally_presentable_aux k R κ hκ

/-- Equivalent bimodule-level form of Proposition 8.2: for any uncountable regular cardinal
`κ > ℵ₀`, `C : CoringCat k R` is `κ`-presentable iff `(CoringCat.forgetToBimod k R).obj C` is
`κ`-presentable in `BimodCat k R`. -/
theorem corings_kappa_presentable_iff_bimod
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : Cardinal.aleph0.{u} < κ)
    (C : CoringCat k R) :
    IsCardinalPresentable.{u} C κ ↔
      IsCardinalPresentable.{u} ((CoringCat.forgetToBimod k R).obj C) κ :=
  ((corings_kappa_locally_presentable k R κ hκ).2 C).trans
    (isCardinalPresentable_iff_of_isEquivalence C.X κ (BimodCat.forgetToEnvelopingMod k R))

end Prop8_2

/-! ### 2. Theorem 8.3: Module-Flat Corings -/

section Thm8_3

private theorem flatCoring_kappa_accessible_aux
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ)
    (P : ObjectProperty (BimodCat k R)) [P.IsClosedUnderIsomorphisms]
    (Q : ObjectProperty (CoringCat k R))
    (hQ : ∀ C : CoringCat k R, Q C ↔ P ((CoringCat.forgetToBimod k R).obj C))
    [IsCardinalAccessibleCategory.{u} P.FullSubcategory κ]
    [HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType P.FullSubcategory]
    [P.ι.IsCardinalAccessible κ]
    [PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType P.ι]
    (hP_pres : ∀ B : P.FullSubcategory,
      IsCardinalPresentable.{u} B κ ↔ IsCardinalPresentable.{u} B.obj κ) :
    IsCardinalAccessibleCategory.{u} Q.FullSubcategory κ ∧
      ∀ C : Q.FullSubcategory,
        IsCardinalPresentable.{u} C κ ↔
          #((BimodCat.forgetToEnvelopingMod k R).obj C.obj.X) < κ := by
  have hAleph0 : Cardinal.aleph0.{u} < κ := le_add_self.trans_lt hκ
  let F₁ : CoringCat k R ⥤ BimodCat k R := CoringCat.forgetToBimod k R
  let F₂ : P.FullSubcategory ⥤ BimodCat k R := P.ι
  have hcor := corings_kappa_locally_presentable k R κ hAleph0
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) κ :=
    ModuleCat.isCardinalLocallyPresentable (R ⊗[k] Rᵐᵒᵖ) κ
  have _ : IsCardinalLocallyPresentable.{u} (BimodCat k R) κ :=
    (bimodEquivEnvelopingMod k R).symm.isCardinalLocallyPresentable κ
  have _ : IsCardinalLocallyPresentable.{u} (CoringCat k R) κ := hcor.1
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (CoringCat k R) :=
    (corings_cocomplete k R).1.has_colimits_of_shape _
  have _ : PreservesColimitsOfSize.{u, u} F₁ := (corings_cocomplete k R).2.1
  have _ : F₁.IsCardinalAccessible κ := ⟨fun _ _ _ ↦ inferInstance⟩
  have _ : PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType F₁ := inferInstance
  have hF₁_pres : ∀ S : CoringCat k R,
      IsCardinalPresentable.{u} S κ → IsCardinalPresentable.{u} (F₁.obj S) κ :=
    fun S hS ↦ (corings_kappa_presentable_iff_bimod k R κ hAleph0 S).mp hS
  have hF₂_pres : ∀ S : P.FullSubcategory,
      IsCardinalPresentable.{u} S κ → IsCardinalPresentable.{u} (F₂.obj S) κ :=
    fun S hS ↦ (hP_pres S).mp hS
  have hpb := pseudopullback_theorem F₁ F₂ hF₁_pres hF₂_pres le_rfl hAleph0
  let e : CategoricalPullback F₁ F₂ ≌ Q.FullSubcategory :=
    categoricalPullbackFullSubcategoryEquivOfIff F₁ P Q hQ
  have _ : IsCardinalAccessibleCategory.{u} (CategoricalPullback F₁ F₂) κ := hpb.1
  refine ⟨e.isCardinalAccessibleCategory κ, fun C ↦ ?_⟩
  let X : CategoricalPullback F₁ F₂ := e.inverse.obj C
  have hpbX := (isCardinalPresentable_iff_of_isEquivalence C κ e.inverse).symm.trans (hpb.2 X)
  have hfst : IsCardinalPresentable.{u} X.fst κ ↔ IsCardinalPresentable.{u} C.obj.X κ := by
    dsimp only [X, e]
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_fst]
    exact corings_kappa_presentable_iff_bimod k R κ hAleph0 C.obj
  have hsnd : IsCardinalPresentable.{u} X.snd κ ↔ IsCardinalPresentable.{u} C.obj.X κ := by
    have h1 := hP_pres X.snd
    dsimp only [X, F₂, e] at h1 ⊢
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_snd_obj] at h1
    exact h1
  exact hpbX.trans ((and_congr hfst hsnd).trans
    (and_self_iff.trans (bimod_isCardinalPresentable_iff_card_lt k R κ hκ C.obj.X)))

/-- **Theorem 8.3(a)** (`\label{module-flat-corings-kappa-accessible}`): for any regular cardinal
`κ > #R + ℵ₀`, `RightFlatCoringCat k R` is `κ`-accessible, and an object `C` is `κ`-presentable
iff `#((RightFlatCoringCat.forgetToEnvelopingMod k R).obj C) < κ`. -/
theorem rightFlatCorings_kappa_accessible
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ) :
    IsCardinalAccessibleCategory.{u} (RightFlatCoringCat k R) κ ∧
      ∀ C : RightFlatCoringCat k R,
        IsCardinalPresentable.{u} C κ ↔
          #((RightFlatCoringCat.forgetToEnvelopingMod k R).obj C) < κ := by
  have _ := (rightFlatBimod_kappa_accessible k R κ hκ).1
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  exact flatCoring_kappa_accessible_aux k R κ hκ
    (isRightFlatBimodProp k R) (isRightFlatCoringProp k R) (fun _ ↦ Iff.rfl)
    (fun B ↦ rightFlatBimod_isCardinalPresentable_iff_bimod k R κ hκ B)

/-- **Theorem 8.3(b)** (`\label{module-flat-corings-kappa-accessible}`): for any regular cardinal
`κ > #R + ℵ₀`, `LeftRightFlatCoringCat k R` is `κ`-accessible, and an object `C` is
`κ`-presentable iff `#((LeftRightFlatCoringCat.forgetToEnvelopingMod k R).obj C) < κ`. -/
theorem leftRightFlatCorings_kappa_accessible
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ) :
    IsCardinalAccessibleCategory.{u} (LeftRightFlatCoringCat k R) κ ∧
      ∀ C : LeftRightFlatCoringCat k R,
        IsCardinalPresentable.{u} C κ ↔
          #((LeftRightFlatCoringCat.forgetToEnvelopingMod k R).obj C) < κ := by
  have _ := (leftRightFlatBimod_kappa_accessible k R κ hκ).1
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  exact flatCoring_kappa_accessible_aux k R κ hκ
    (isLeftRightFlatBimodProp k R) (isLeftRightFlatCoringProp k R) (fun _ ↦ Iff.rfl)
    (fun B ↦ leftRightFlatBimod_isCardinalPresentable_iff_bimod k R κ hκ B)

/-- **Theorem 8.3** (`\label{module-flat-corings-kappa-accessible}`): for any commutative ring
`k`, associative unital `k`-algebra `R`, and regular cardinal `κ > #R + ℵ₀`, both
`RightFlatCoringCat k R` and `LeftRightFlatCoringCat k R` are `κ`-accessible, and their
`κ`-presentable objects are precisely those whose underlying coring has cardinality `< κ`. -/
theorem module_flat_corings_kappa_accessible
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : #R + Cardinal.aleph0.{u} < κ) :
    (IsCardinalAccessibleCategory.{u} (RightFlatCoringCat k R) κ ∧
      ∀ C : RightFlatCoringCat k R,
        IsCardinalPresentable.{u} C κ ↔
          #((RightFlatCoringCat.forgetToEnvelopingMod k R).obj C) < κ) ∧
    (IsCardinalAccessibleCategory.{u} (LeftRightFlatCoringCat k R) κ ∧
      ∀ C : LeftRightFlatCoringCat k R,
        IsCardinalPresentable.{u} C κ ↔
          #((LeftRightFlatCoringCat.forgetToEnvelopingMod k R).obj C) < κ) :=
  ⟨rightFlatCorings_kappa_accessible k R κ hκ, leftRightFlatCorings_kappa_accessible k R κ hκ⟩

end Thm8_3

/-! ### 3. Zero, Sweedler, and Noncommutative Separation Witnesses -/

section Witnesses

private theorem isFlat_of_subsingleton (S : Type u) [Ring S] (M : Type u) [AddCommGroup M]
    [Module S M] [Subsingleton M] : Module.IsFlat S M :=
  fun _ _ _ _ _ ↦ ⟨0, 0, 0, by ext x; exact Subsingleton.elim _ _⟩

private theorem isFlat_of_moduleIso {S : Type u} [Ring S] {M N : ModuleCat.{u} S}
    (e : M ≅ N) (hN : Module.IsFlat S N) : Module.IsFlat S M :=
  (ModuleCat.isFlat_iff S M).mp
    ((ModuleCat.isFlat S).prop_of_iso e.symm ((ModuleCat.isFlat_iff S N).mpr hN))

private theorem isFlat_of_linearEquiv {S : Type u} [Ring S]
    {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (e : M ≃ₗ[S] N) (hN : Module.IsFlat S N) : Module.IsFlat S M :=
  isFlat_of_moduleIso (M := ModuleCat.of S M) (N := ModuleCat.of S N) e.toModuleIso hN

/-- The zero coring viewed in `RightFlatCoringCat k R`. -/
noncomputable def zeroRightFlatCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    RightFlatCoringCat k R :=
  let _ : Subsingleton ((BimodCat.forgetToRightMod k R).obj (zeroCoring k R).X) :=
    zeroCoring_subsingleton k R
  RightFlatCoringCat.mk (zeroCoring k R) (isFlat_of_subsingleton Rᵐᵒᵖ _)

/-- The zero coring viewed in `LeftRightFlatCoringCat k R`. -/
noncomputable def zeroLeftRightFlatCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    LeftRightFlatCoringCat k R :=
  let _ : Subsingleton ((BimodCat.forgetToLeftMod k R).obj (zeroCoring k R).X) :=
    zeroCoring_subsingleton k R
  let _ : Subsingleton ((BimodCat.forgetToRightMod k R).obj (zeroCoring k R).X) :=
    zeroCoring_subsingleton k R
  LeftRightFlatCoringCat.mk (zeroCoring k R)
    (isFlat_of_subsingleton R _) (isFlat_of_subsingleton Rᵐᵒᵖ _)

/-- When `R` is `k`-free, `sweedlerCoring k R` is flat as a left `R`-module. -/
theorem sweedlerCoring_isLeftFlat (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    [Module.Free k R] :
    Module.IsFlat R ((BimodCat.forgetToLeftMod k R).obj (sweedlerCoring k R).X) := by
  let φ := Algebra.TensorProduct.includeLeftRingHom (R := k) (A := R) (B := Rᵐᵒᵖ)
  let M := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ)
  let e1 : (BimodCat.forgetToLeftMod k R).obj (sweedlerCoring k R).X ≅
      (ModuleCat.restrictScalars φ).obj M :=
    (ModuleCat.restrictScalars φ).mapIso (sweedlerCoring_envelopingModIso k R)
  let e2 : (ModuleCat.restrictScalars φ).obj M ≃ₗ[R] ModuleCat.of R (R ⊗[k] Rᵐᵒᵖ) :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r t ↦ by
        rw [RingHom.id_apply]
        let tR : R ⊗[k] Rᵐᵒᵖ := t
        change φ r * tR = r • tR
        rw [Algebra.TensorProduct.includeLeftRingHom_apply]
        induction tR using TensorProduct.inductionOn with
        | tmul a b =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul]
        | add t₁ t₂ ht₁ ht₂ =>
          rw [mul_add, smul_add]; exact congrArg₂ (· + ·) ht₁ ht₂ }
  let bOp := (Module.Free.chooseBasis k R).map (MulOpposite.opLinearEquiv k)
  have _ : Module.Free R (R ⊗[k] Rᵐᵒᵖ) := Module.Free.of_basis (bOp.baseChange R)
  exact isFlat_of_moduleIso (e1 ≪≫ e2.toModuleIso) Module.Free.isFlat

/-- When `R` is `k`-free, `sweedlerCoring k R` is flat as a right `R`-module. -/
theorem sweedlerCoring_isRightFlat (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    [Module.Free k R] :
    Module.IsFlat Rᵐᵒᵖ ((BimodCat.forgetToRightMod k R).obj (sweedlerCoring k R).X) := by
  let φ := (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := Rᵐᵒᵖ)).toRingHom
  let M := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ)
  let e1 : (BimodCat.forgetToRightMod k R).obj (sweedlerCoring k R).X ≅
      (ModuleCat.restrictScalars φ).obj M :=
    (ModuleCat.restrictScalars φ).mapIso (sweedlerCoring_envelopingModIso k R)
  let c := TensorProduct.comm k R Rᵐᵒᵖ
  let e2 : (ModuleCat.restrictScalars φ).obj M ≃ₗ[Rᵐᵒᵖ] ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⊗[k] R) :=
    { toFun := c, invFun := c.symm, left_inv := c.left_inv, right_inv := c.right_inv
      map_add' := c.map_add
      map_smul' := fun s t ↦ by
        rw [RingHom.id_apply]
        let tR : R ⊗[k] Rᵐᵒᵖ := t
        change c (φ s * tR) = s • c tR
        dsimp only [φ]
        change c (Algebra.TensorProduct.includeRight s * tR) = s • c tR
        rw [Algebra.TensorProduct.includeRight_apply]
        induction tR using TensorProduct.inductionOn with
        | tmul a b =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          simp [c, TensorProduct.smul_tmul', smul_eq_mul]
        | add t₁ t₂ ht₁ ht₂ =>
          rw [mul_add, map_add, c.map_add, smul_add]; exact congrArg₂ (· + ·) ht₁ ht₂ }
  have _ : Module.Free Rᵐᵒᵖ (Rᵐᵒᵖ ⊗[k] R) :=
    Module.Free.of_basis ((Module.Free.chooseBasis k R).baseChange Rᵐᵒᵖ)
  exact isFlat_of_moduleIso (e1 ≪≫ e2.toModuleIso) Module.Free.isFlat

/-- The Sweedler coring viewed in `RightFlatCoringCat k R` when `[Module.Free k R]`. -/
noncomputable def sweedlerRightFlatCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    [Module.Free k R] : RightFlatCoringCat k R :=
  RightFlatCoringCat.mk (sweedlerCoring k R) (sweedlerCoring_isRightFlat k R)

/-- The Sweedler coring viewed in `LeftRightFlatCoringCat k R` when `[Module.Free k R]`. -/
noncomputable def sweedlerLeftRightFlatCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    [Module.Free k R] : LeftRightFlatCoringCat k R :=
  LeftRightFlatCoringCat.mk (sweedlerCoring k R)
    (sweedlerCoring_isLeftFlat k R) (sweedlerCoring_isRightFlat k R)

/-- The regular `(R ⊗[k] Rᵐᵒᵖ)`-module `R` pulled back into `BimodCat k R`. -/
noncomputable def regEnvBimod (k R : Type u) [CommRing k] [Ring R] [Algebra k R] : BimodCat k R :=
  (bimodEquivEnvelopingMod k R).inverse.obj (regEnvelopingMod k R)

private noncomputable def regEnvBimod_leftModIso (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] :
    (BimodCat.forgetToLeftMod k R).obj (regEnvBimod k R) ≅ ModuleCat.of R R :=
  let φ := Algebra.TensorProduct.includeLeftRingHom (R := k) (A := R) (B := Rᵐᵒᵖ)
  let M := regEnvelopingMod k R
  let e : (ModuleCat.restrictScalars φ).obj M ≃ₗ[R] ModuleCat.of R R :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply]
        let xM : M := x; let xR : R := x
        change ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • xM : M) = r * xR
        change r * (xR * (1 : Rᵐᵒᵖ).unop) = r * xR
        rw [MulOpposite.unop_one, mul_one] }
  (ModuleCat.restrictScalars φ).mapIso ((bimodEquivEnvelopingMod k R).counitIso.app M) ≪≫
    e.toModuleIso

private noncomputable def regEnvBimod_rightModIso (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] :
    (BimodCat.forgetToRightMod k R).obj (regEnvBimod k R) ≅ ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ :=
  let φ := (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := Rᵐᵒᵖ)).toRingHom
  let M := regEnvelopingMod k R
  let e : (ModuleCat.restrictScalars φ).obj M ≃ₗ[Rᵐᵒᵖ] ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ :=
    { toFun := MulOpposite.op, invFun := MulOpposite.unop
      left_inv := MulOpposite.unop_op, right_inv := MulOpposite.op_unop
      map_add' := MulOpposite.op_add
      map_smul' := fun s x ↦ by
        rw [RingHom.id_apply]
        let xM : M := x; let xR : R := x
        change op (((1 : R) ⊗ₜ[k] s) • xM : M) = s • op xR
        change op ((1 : R) * (xR * s.unop)) = op (xR * s.unop)
        rw [one_mul] }
  (ModuleCat.restrictScalars φ).mapIso ((bimodEquivEnvelopingMod k R).counitIso.app M) ≪≫
    e.toModuleIso

/-- `regEnvBimod k R` is flat both as a left `R`-module and as a right `R`-module. -/
theorem regEnvBimod_isLeftRightFlat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isLeftRightFlatBimodProp k R (regEnvBimod k R) := by
  rw [isLeftRightFlatBimodProp_iff]
  exact ⟨isFlat_of_moduleIso (regEnvBimod_leftModIso k R) (Module.isFlat_self (R := R)),
    isFlat_of_moduleIso (regEnvBimod_rightModIso k R) (Module.isFlat_self (R := Rᵐᵒᵖ))⟩

private abbrev M2ZPoly : Type := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)

private theorem t_mul_left_regular_matrix_poly_int :
    let x : M2ZPoly := Matrix.diagonal (fun _ : Fin 2 ↦ Polynomial.X)
    let t : M2ZPoly ⊗[ℤ] M2ZPolyᵐᵒᵖ :=
      (x ⊗ₜ[ℤ] (1 : M2ZPolyᵐᵒᵖ)) - ((1 : M2ZPoly) ⊗ₜ[ℤ] op x)
    ∀ s : M2ZPoly ⊗[ℤ] M2ZPolyᵐᵒᵖ, t * s = 0 → s = 0 := by
  classical
  intro x t s hs
  by_contra hs0
  let bPoly : Module.Basis ℕ ℤ (Polynomial ℤ) := Polynomial.basisMonomials ℤ
  let bR : Module.Basis (Fin 2 × Fin 2 × ℕ) ℤ M2ZPoly := bPoly.matrix (Fin 2) (Fin 2)
  let bRop : Module.Basis (Fin 2 × Fin 2 × ℕ) ℤ M2ZPolyᵐᵒᵖ := bR.map (MulOpposite.opLinearEquiv ℤ)
  let b := bR.tensorProduct bRop
  have hb_mul : ∀ (i j : Fin 2) (m : ℕ) (p q : Fin 2) (n : ℕ),
      t * b ((i, j, m), (p, q, n)) =
        b ((i, j, m + 1), (p, q, n)) - b ((i, j, m), (p, q, n + 1)) := by
    intro i j m p q n
    have hxL : x * bR (i, j, m) = bR (i, j, m + 1) := by
      simp only [bR, bPoly, Module.Basis.matrix_apply, Polynomial.coe_basisMonomials]
      refine Matrix.ext fun u v ↦ ?_
      simp only [x, Matrix.diagonal_mul, Matrix.single_apply]
      by_cases h : i = u ∧ j = v
      · rcases h with ⟨rfl, rfl⟩; simp [Polynomial.X_mul_monomial]
      · simp [h]
    have hxR : op x * bRop (p, q, n) = bRop (p, q, n + 1) := by
      simp only [bRop, bR, bPoly, Module.Basis.map_apply, MulOpposite.coe_opLinearEquiv,
        Module.Basis.matrix_apply, Polynomial.coe_basisMonomials]
      rw [← MulOpposite.op_mul]
      refine congrArg MulOpposite.op (Matrix.ext fun u v ↦ ?_)
      simp only [x, Matrix.mul_diagonal, Matrix.single_apply]
      by_cases h : p = u ∧ q = v
      · rcases h with ⟨rfl, rfl⟩; simp [Polynomial.monomial_mul_X]
      · simp [h]
    dsimp only [t, b]
    rw [Module.Basis.tensorProduct_apply, sub_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hxL,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, hxR,
      Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
  have hsupp : (b.repr s).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    intro h; exact hs0 (b.repr.injective (by simpa using h))
  let degs : Finset ℕ := (b.repr s).support.image (fun idx ↦ idx.1.2.2)
  have hdegs : degs.Nonempty := hsupp.image _
  obtain ⟨⟨⟨i₀, j₀, m₀⟩, ⟨p₀, q₀, n₀⟩⟩, hidx₀_mem, hidx₀_deg⟩ :=
    Finset.mem_image.mp (Finset.max'_mem degs hdegs)
  let target : (Fin 2 × Fin 2 × ℕ) × (Fin 2 × Fin 2 × ℕ) := ((i₀, j₀, m₀ + 1), (p₀, q₀, n₀))
  let φ : (M2ZPoly ⊗[ℤ] M2ZPolyᵐᵒᵖ) →ₗ[ℤ]
      (((Fin 2 × Fin 2 × ℕ) × (Fin 2 × Fin 2 × ℕ)) →₀ ℤ) :=
    b.repr.toLinearMap.comp (LinearMap.mulLeft ℤ t)
  have hts_zero : (φ s) target = 0 := by
    have h0 : φ s = 0 := by change b.repr (t * s) = 0; rw [hs, map_zero]
    rw [h0, Finsupp.zero_apply]
  have hφ_sum : φ s = ∑ idx ∈ (b.repr s).support, b.repr s idx • φ (b idx) := by
    conv_lhs => rw [← b.linearCombination_repr s, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun idx _ ↦ φ.map_smul _ _
  have hcoeff_single : ∀ idx ∈ (b.repr s).support,
      b.repr s idx * (φ (b idx)) target =
        if idx = ((i₀, j₀, m₀), (p₀, q₀, n₀)) then
          b.repr s ((i₀, j₀, m₀), (p₀, q₀, n₀)) else 0 := by
    rintro ⟨⟨i, j, m⟩, ⟨p, q, n⟩⟩ hmem
    have hm_le : m ≤ m₀ := by
      have hm_le' : m ≤ degs.max' hdegs := Finset.le_max' degs m (Finset.mem_image_of_mem _ hmem)
      exact hm_le'.trans_eq hidx₀_deg.symm
    have h1 : (φ (b ((i, j, m), (p, q, n)))) target =
        (b.repr (b ((i, j, m + 1), (p, q, n)) - b ((i, j, m), (p, q, n + 1)))) target := by
      change (b.repr (t * b ((i, j, m), (p, q, n)))) target = _
      rw [hb_mul]
    rw [map_sub, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.sub_apply] at h1
    have h2 : (Finsupp.single ((i, j, m), (p, q, n + 1)) (1 : ℤ)) target = 0 := by
      rw [Finsupp.single_apply]
      split_ifs with heq
      · have hm_eq : m = m₀ + 1 := congrArg (fun u ↦ u.1.2.2) heq; omega
      · rfl
    rw [h1, h2, sub_zero, Finsupp.single_apply]
    by_cases heq₁ : ((i, j, m + 1), (p, q, n)) = target
    · simp only [target, Prod.mk.injEq] at heq₁
      rcases heq₁ with ⟨⟨rfl, rfl, hm⟩, rfl, rfl, rfl⟩
      have : m = m₀ := by omega
      subst this; simp [target]
    · have heq₂ : ((i, j, m), (p, q, n)) ≠ ((i₀, j₀, m₀), (p₀, q₀, n₀)) := by
        rintro ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩; exact heq₁ rfl
      simp [heq₁, heq₂]
  have hval : (φ s) target = b.repr s ((i₀, j₀, m₀), (p₀, q₀, n₀)) := by
    let ev : (((Fin 2 × Fin 2 × ℕ) × (Fin 2 × Fin 2 × ℕ)) →₀ ℤ) →+ ℤ :=
      { toFun := fun f ↦ f target, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hev : ∀ g, ev g = g target := fun _ ↦ rfl
    change ev (φ s) = _
    rw [hφ_sum, map_sum]
    simp_rw [hev, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl hcoeff_single, Finset.sum_ite_eq']
    simp [hidx₀_mem]
  exact (Finsupp.mem_support_iff.mp hidx₀_mem) (hval.symm.trans hts_zero)

private theorem not_isFlat_enveloping_matrix_poly_int :
    ¬ Module.IsFlat (M2ZPoly ⊗[ℤ] M2ZPolyᵐᵒᵖ) (regEnvelopingMod ℤ M2ZPoly) := by
  intro hflat
  let S := M2ZPoly ⊗[ℤ] M2ZPolyᵐᵒᵖ
  let x : M2ZPoly := Matrix.diagonal (fun _ : Fin 2 ↦ Polynomial.X)
  let t : S := (x ⊗ₜ[ℤ] (1 : M2ZPolyᵐᵒᵖ)) - ((1 : M2ZPoly) ⊗ₜ[ℤ] op x)
  let oneReg : regEnvelopingMod ℤ M2ZPoly := (1 : M2ZPoly)
  have ht1 : t • oneReg = 0 := by
    rw [sub_smul]
    change (x * ((1 : M2ZPoly) * (1 : M2ZPolyᵐᵒᵖ).unop)) -
      ((1 : M2ZPoly) * ((1 : M2ZPoly) * (op x).unop)) = 0
    rw [MulOpposite.unop_one, MulOpposite.unop_op, mul_one, mul_one, one_mul, one_mul, sub_self]
  let K : Submodule S (Fin 1 →₀ S) := Submodule.span S {Finsupp.single (0 : Fin 1) t}
  let P := (Fin 1 →₀ S) ⧸ K
  have _ : Module.FinitePresentation S P :=
    Module.finitePresentation_of_surjective K.mkQ (Submodule.mkQ_surjective _) (by
      rw [Submodule.ker_mkQ]; exact Submodule.fg_span_singleton _)
  let f₀ : (Fin 1 →₀ S) →ₗ[S] regEnvelopingMod ℤ M2ZPoly :=
    Finsupp.linearCombination S (fun _ : Fin 1 ↦ oneReg)
  have hKle : K ≤ LinearMap.ker f₀ := by
    refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    change f₀ (Finsupp.single (0 : Fin 1) t) = 0
    simp [f₀, ht1]
  let f : P →ₗ[S] regEnvelopingMod ℤ M2ZPoly := K.liftQ f₀ hKle
  rw [Module.isFlat_iff] at hflat
  obtain ⟨k, a, z, hza⟩ := hflat f
  let e₀ : P := K.mkQ (Finsupp.single (0 : Fin 1) (1 : S))
  have hte₀ : t • e₀ = 0 := by
    change K.mkQ (t • Finsupp.single (0 : Fin 1) (1 : S)) = 0
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span (Set.mem_singleton _)
  have ha0 : a e₀ = 0 := by
    ext i
    have hta : t • a e₀ = 0 := by rw [← LinearMap.map_smul, hte₀, map_zero]
    have hti : t * (a e₀) i = 0 := by
      have hi := congrArg (fun v : Fin k →₀ S ↦ v i) hta
      simpa [Finsupp.smul_apply, smul_eq_mul] using hi
    exact t_mul_left_regular_matrix_poly_int (a e₀ i) hti
  have h10 : (1 : M2ZPoly) = 0 := by
    have hfe₀ : f e₀ = oneReg := by
      change f₀ (Finsupp.single (0 : Fin 1) (1 : S)) = oneReg; simp [f₀]
    have hze₀ : z (a e₀) = f e₀ := (LinearMap.congr_fun hza e₀).symm
    rw [ha0, map_zero, hfe₀] at hze₀
    exact hze₀.symm
  have h00 := congrArg (fun N : M2ZPoly ↦ N 0 0) h10
  simp at h00

/-- For `R = Matrix (Fin 2) (Fin 2) (Polynomial ℤ)`, `regEnvBimod ℤ R` is left and right
`R`-flat, yet not `(R ⊗[ℤ] Rᵐᵒᵖ)`-flat. -/
theorem not_isBimoduleFlat_regEnvBimod_matrix_poly_int :
    ¬ Module.IsFlat
        (Matrix (Fin 2) (Fin 2) (Polynomial ℤ) ⊗[ℤ]
          (Matrix (Fin 2) (Fin 2) (Polynomial ℤ))ᵐᵒᵖ)
        ((BimodCat.forgetToEnvelopingMod ℤ (Matrix (Fin 2) (Fin 2) (Polynomial ℤ))).obj
          (regEnvBimod ℤ (Matrix (Fin 2) (Fin 2) (Polynomial ℤ)))) := by
  intro hflat
  exact not_isFlat_enveloping_matrix_poly_int <|
    isFlat_of_moduleIso ((bimodEquivEnvelopingMod ℤ M2ZPoly).counitIso.app
      (regEnvelopingMod ℤ M2ZPoly)).symm hflat

/-- For `R = Matrix (Fin 2) (Fin 2) (Polynomial ℤ)`, the regular coring `CoringCat.reg ℤ R` is
left and right `R`-flat, yet **not** bimodule-flat over `R ⊗[ℤ] Rᵐᵒᵖ`. -/
theorem not_isBimoduleFlatCoringProp_reg_matrix_poly_int :
    ¬ isBimoduleFlatCoringProp ℤ (Matrix (Fin 2) (Fin 2) (Polynomial ℤ))
        (CoringCat.reg ℤ (Matrix (Fin 2) (Fin 2) (Polynomial ℤ))) := by
  intro hbi
  exact not_isFlat_enveloping_matrix_poly_int <|
    isFlat_of_moduleIso (regEnvIso ℤ M2ZPoly).symm hbi

/-- Non-degenerate noncommutative `[Nontrivial]` witness over `k = ℤ` and the countable
noncommutative ring `R = Matrix (Fin 2) (Fin 2) (Polynomial ℤ)`, instantiating
`one_sided_flat_bimodules` (Proposition 8.1), `corings_kappa_locally_presentable`
(Proposition 8.2), `module_flat_corings_kappa_accessible` (Theorem 8.3), `Nontrivial` for all
four flat subcategories, and separation against bimodule flatness via `regEnvBimod` and
`CoringCat.reg`. -/
theorem moduleFlatCorings_nontrivial_witness :
    let R := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)
    let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
    (∃ a b : R, a * b ≠ b * a) ∧
      Nontrivial R ∧
      #R + Cardinal.aleph0.{0} < alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (RightFlatBimodCat ℤ R) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (LeftRightFlatBimodCat ℤ R) alephOne.{0} ∧
      IsCardinalLocallyPresentable.{0} (CoringCat ℤ R) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (RightFlatCoringCat ℤ R) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (LeftRightFlatCoringCat ℤ R) alephOne.{0} ∧
      Nontrivial (RightFlatBimodCat ℤ R) ∧
      Nontrivial (LeftRightFlatBimodCat ℤ R) ∧
      Nontrivial (RightFlatCoringCat ℤ R) ∧
      Nontrivial (LeftRightFlatCoringCat ℤ R) ∧
      (isLeftRightFlatBimodProp ℤ R (regEnvBimod ℤ R) ∧
        ¬ Module.IsFlat (R ⊗[ℤ] Rᵐᵒᵖ) ((BimodCat.forgetToEnvelopingMod ℤ R).obj
          (regEnvBimod ℤ R))) ∧
      ¬ isBimoduleFlatCoringProp ℤ R (CoringCat.reg ℤ R) ∧
      IsCardinalPresentable.{0} (CoringCat.reg ℤ R) alephOne.{0} ∧
      (∃ (C₁ : RightFlatCoringCat ℤ R) (C₂ : LeftRightFlatCoringCat ℤ R),
        C₁.obj = sweedlerCoring ℤ R ∧ C₂.obj = sweedlerCoring ℤ R ∧
        IsCardinalPresentable.{0} C₁ alephOne.{0} ∧
        IsCardinalPresentable.{0} C₂ alephOne.{0}) := by
  let R := Matrix (Fin 2) (Fin 2) (Polynomial ℤ)
  have _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
  have hnoncomm : ∃ a b : R, a * b ≠ b * a := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congrArg (fun M : R ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    simp [Matrix.single] at h00
  have hntR : Nontrivial R := ⟨⟨1, 0, fun h ↦ by
    have h00 := congrArg (fun M : R ↦ M 0 0) h; simp [R] at h00⟩⟩
  have hN : #(ℕ : Type) < alephOne.{0} := Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne
  have hZ : #(ℤ : Type) < alephOne.{0} := Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne
  have hPoly : #(Polynomial ℤ) < alephOne.{0} :=
    (Cardinal.mk_congr (Polynomial.basisMonomials ℤ).repr.toEquiv).trans_lt
      (Cardinal.mk_finsupp_lt_of_isRegular Fact.out hN hZ)
  let eMat : R ≃ (Polynomial ℤ × Polynomial ℤ) × (Polynomial ℤ × Polynomial ℤ) :=
    { toFun := fun M ↦ ((M 0 0, M 0 1), (M 1 0, M 1 1))
      invFun := fun p ↦ Matrix.of fun i j ↦ match i, j with
        | 0, 0 => p.1.1
        | 0, 1 => p.1.2
        | 1, 0 => p.2.1
        | 1, 1 => p.2.2
      left_inv := fun M ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hPair : #(Polynomial ℤ × Polynomial ℤ) < alephOne.{0} := by
    rw [Cardinal.mk_prod]
    exact Cardinal.mul_lt_of_lt aleph0_lt_alephOne.le (by simpa using hPoly) (by simpa using hPoly)
  have hR_lt : #R < alephOne.{0} := (Cardinal.mk_congr eMat).trans_lt (by
    rw [Cardinal.mk_prod]
    exact Cardinal.mul_lt_of_lt aleph0_lt_alephOne.le (by simpa using hPair) (by simpa using hPair))
  have hκ : #R + Cardinal.aleph0.{0} < alephOne.{0} :=
    Cardinal.add_lt_of_lt aleph0_lt_alephOne.le hR_lt aleph0_lt_alephOne
  have h81 := one_sided_flat_bimodules ℤ R alephOne.{0} hκ
  have h82 := corings_kappa_locally_presentable ℤ R alephOne.{0} aleph0_lt_alephOne
  have h83 := module_flat_corings_kappa_accessible ℤ R alephOne.{0} hκ
  have _ : Module.Free ℤ R :=
    Module.Free.of_basis ((Polynomial.basisMonomials ℤ).matrix (Fin 2) (Fin 2))
  let C0R := zeroRightFlatCoring ℤ R
  let C1R := sweedlerRightFlatCoring ℤ R
  let C0LR := zeroLeftRightFlatCoring ℤ R
  let C1LR := sweedlerLeftRightFlatCoring ℤ R
  have hne_bimod : (zeroCoring ℤ R).X ≠ (sweedlerCoring ℤ R).X := fun h ↦ by
    have heq : ((CoringCat.forgetToEnvelopingMod ℤ R).obj (zeroCoring ℤ R) : Type) =
        ((CoringCat.forgetToEnvelopingMod ℤ R).obj (sweedlerCoring ℤ R) : Type) :=
      congrArg (fun B ↦ ((BimodCat.forgetToEnvelopingMod ℤ R).obj B : Type)) h
    have hsub : Subsingleton ((CoringCat.forgetToEnvelopingMod ℤ R).obj (sweedlerCoring ℤ R)) :=
      heq ▸ zeroCoring_subsingleton ℤ R
    exact @false_of_nontrivial_of_subsingleton _ (sweedlerCoring_nontrivial ℤ R) hsub
  have hnt_RB : Nontrivial (RightFlatBimodCat ℤ R) :=
    ⟨⟨(RightFlatCoringCat.forgetToRightFlatBimod ℤ R).obj C0R,
      (RightFlatCoringCat.forgetToRightFlatBimod ℤ R).obj C1R,
      fun h ↦ hne_bimod (congrArg ObjectProperty.FullSubcategory.obj h)⟩⟩
  have hnt_LRB : Nontrivial (LeftRightFlatBimodCat ℤ R) :=
    ⟨⟨(LeftRightFlatCoringCat.forgetToLeftRightFlatBimod ℤ R).obj C0LR,
      (LeftRightFlatCoringCat.forgetToLeftRightFlatBimod ℤ R).obj C1LR,
      fun h ↦ hne_bimod (congrArg ObjectProperty.FullSubcategory.obj h)⟩⟩
  have hnt_RC : Nontrivial (RightFlatCoringCat ℤ R) :=
    ⟨⟨C0R, C1R, fun h ↦ hne_bimod (congrArg (fun C ↦ C.obj.X) h)⟩⟩
  have hnt_LRC : Nontrivial (LeftRightFlatCoringCat ℤ R) :=
    ⟨⟨C0LR, C1LR, fun h ↦ hne_bimod (congrArg (fun C ↦ C.obj.X) h)⟩⟩
  have hEnv_lt : #(R ⊗[ℤ] Rᵐᵒᵖ) < alephOne.{0} := card_envelopingAlgebra_lt ℤ R alephOne.{0} hκ
  have hreg_pres : IsCardinalPresentable.{0} (CoringCat.reg ℤ R) alephOne.{0} := by
    rw [h82.2 (CoringCat.reg ℤ R)]
    refine (ModuleCat.isCardinalPresentable_iff_card_lt _ alephOne.{0} hEnv_lt).mpr ?_
    have hmk : #((CoringCat.forgetToEnvelopingMod ℤ R).obj (CoringCat.reg ℤ R)) = #R :=
      Cardinal.mk_congr
        ((BimodCat.forgetToBaseModIso ℤ R).app (𝟙_ (BimodCat ℤ R))).toLinearEquiv.toEquiv
    exact hmk ▸ hR_lt
  have hsw_card :
      #((CoringCat.forgetToEnvelopingMod ℤ R).obj (sweedlerCoring ℤ R)) < alephOne.{0} := by
    have hmk := Cardinal.mk_congr (sweedlerCoring_envelopingModIso ℤ R).toLinearEquiv.toEquiv
    exact hmk.symm ▸ hEnv_lt
  refine ⟨hnoncomm, hntR, hκ, h81.1.1, h81.2.1, h82.1, h83.1.1, h83.2.1,
    hnt_RB, hnt_LRB, hnt_RC, hnt_LRC,
    ⟨regEnvBimod_isLeftRightFlat ℤ R, not_isBimoduleFlat_regEnvBimod_matrix_poly_int⟩,
    not_isBimoduleFlatCoringProp_reg_matrix_poly_int, hreg_pres,
    ⟨C1R, C1LR, rfl, rfl, (h83.1.2 C1R).mpr hsw_card, (h83.2.2 C1LR).mpr hsw_card⟩⟩

end Witnesses

end Papers.arxiv_2401_02928
