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
public import Papers.arxiv_2401_02928.Comonoids
public import Papers.arxiv_2401_02928.CoringDefs
public import Papers.arxiv_2401_02928.Preliminaries

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Locally Countably Presentable Categories of Corings and Bimodule-Flat Corings

This module formalizes Sections 5 and 6 (together with the general-`κ` core of Proposition 8.2) of
Leonid Positselski's paper *The categories of corings and coalgebras over a ring are locally
countably presentable* (`arXiv:2401.02928`):

1. **General-`κ` and `ℵ₁` local presentability of `CoringCat k R`** (Theorem 5.2 and Proposition
   8.2 core):
   - `corings_kappa_locally_presentable_aux`: for any uncountable regular cardinal `κ > ℵ₀`,
     `CoringCat k R` is locally `κ`-presentable and a coring `C` is `κ`-presentable iff its
     underlying `(R ⊗[k] Rᵐᵒᵖ)`-module `(CoringCat.forgetToEnvelopingMod k R).obj C` is
     `κ`-presentable.
   - `corings_locally_presentable_theorem` (**Theorem 5.2**): specialization to `κ = alephOne`,
     together with the `Module.IsCardinalPresentable` characterization.
2. **Bimodule-flat corings** (Section 6 and **Theorem 6.1**):
   - `isBimoduleFlatCoringProp`, `BimoduleFlatCoringCat k R`,
     `BimoduleFlatCoringCat.forgetToCoring`, and `BimoduleFlatCoringCat.forgetToEnvelopingMod`.
   - `bimodule_flat_corings_accessible_theorem` (**Theorem 6.1**): `BimoduleFlatCoringCat k R`
     is `ℵ₁`-accessible (via `pseudopullback_theorem` and
     `categoricalPullbackFullSubcategoryEquivOfIff`), and an object `C` is `ℵ₁`-presentable iff
     its underlying `(R ⊗[k] Rᵐᵒᵖ)`-module is `ℵ₁`-presentable.
3. **Canonical Sweedler coring and noncommutative `[Nontrivial]` witnesses**:
   - `zeroCoring` and `zeroBimoduleFlatCoring`.
   - `sweedlerBimod`, `sweedlerCoring`, and `sweedlerBimoduleFlatCoring`, proving that the
     canonical Sweedler coring on `R ⊗[k] R` is isomorphic as an `(R ⊗[k] Rᵐᵒᵖ)`-module to
     `R ⊗[k] Rᵐᵒᵖ` (free of rank 1, hence bimodule-flat via `Module.Free.isFlat`) and
     `ℵ₁`-presentable in `BimoduleFlatCoringCat k R`.
   - `corings_nontrivial_witness`: non-degenerate witness on `k = ℤ`,
     `R = Matrix (Fin 2) (Fin 2) ℤ`.

## Main declarations

- `Papers.«arxiv-2401.02928».corings_kappa_locally_presentable_aux`,
  `Papers.«arxiv-2401.02928».corings_kappa_presentable_iff_module`,
  `Papers.«arxiv-2401.02928».corings_locally_presentable_theorem`,
  `Papers.«arxiv-2401.02928».corings_forgetToEnvelopingMod_isCardinalPresentable_iff_module`,
  `Papers.«arxiv-2401.02928».corings_isCardinalPresentable_iff_module`.
- `Papers.«arxiv-2401.02928».isBimoduleFlatCoringProp`,
  `Papers.«arxiv-2401.02928».BimoduleFlatCoringCat`,
  `Papers.«arxiv-2401.02928».BimoduleFlatCoringCat.forgetToCoring`,
  `Papers.«arxiv-2401.02928».BimoduleFlatCoringCat.forgetToEnvelopingMod`,
  `Papers.«arxiv-2401.02928».bimodule_flat_corings_accessible_theorem`,
  `Papers.«arxiv-2401.02928».bimodule_flat_corings_isCardinalPresentable_iff_module`.
- `Papers.«arxiv-2401.02928».zeroCoring`,
  `Papers.«arxiv-2401.02928».zeroBimoduleFlatCoring`,
  `Papers.«arxiv-2401.02928».sweedlerBimod`,
  `Papers.«arxiv-2401.02928».sweedlerCoring`,
  `Papers.«arxiv-2401.02928».sweedlerCoring_envelopingModIso`,
  `Papers.«arxiv-2401.02928».sweedlerCoring_isFlat`,
  `Papers.«arxiv-2401.02928».sweedlerBimoduleFlatCoring`,
  `Papers.«arxiv-2401.02928».corings_nontrivial_witness`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Sections 5, 6, and 8
(`arXiv:2401.02928`):
- `\label{corings-locally-presentable-theorem}` (Theorem 5.2):
  `corings_locally_presentable_theorem`, `corings_kappa_locally_presentable_aux`.
- `\label{corings-kappa-locally-presentable}` (Proposition 8.2):
  `corings_kappa_locally_presentable_aux`.
- `\label{bimodule-flat-secn}` and `\label{bimodule-flat-corings-accessible-theorem}`
  (Theorem 6.1): `isBimoduleFlatCoringProp`, `BimoduleFlatCoringCat`,
  `bimodule_flat_corings_accessible_theorem`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped Cardinal ComonObj MonObj TensorProduct

universe u u₁ v₁

/-! ### 1. Locally Presentable Categories of Corings (Theorem 5.2 & Proposition 8.2 Core) -/

section CoringsLocallyPresentable

/-- General-`κ` core for Theorem 5.2 (`\label{corings-locally-presentable-theorem}`) and
Proposition 8.2 (`\label{corings-kappa-locally-presentable}`): for any commutative ring `k`,
associative unital `k`-algebra `R`, and uncountable regular cardinal `κ > ℵ₀`, `CoringCat k R` is
locally `κ`-presentable, and `C : CoringCat k R` is `κ`-presentable iff
`(CoringCat.forgetToEnvelopingMod k R).obj C` is `κ`-presentable in `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`.
-/
theorem corings_kappa_locally_presentable_aux
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : Cardinal.aleph0.{u} < κ) :
    IsCardinalLocallyPresentable.{u} (CoringCat k R) κ ∧
      ∀ C : CoringCat k R,
        IsCardinalPresentable.{u} C κ ↔
          IsCardinalPresentable.{u} ((CoringCat.forgetToEnvelopingMod k R).obj C) κ := by
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) κ :=
    ModuleCat.isCardinalLocallyPresentable (R ⊗[k] Rᵐᵒᵖ) κ
  have _ : IsCardinalLocallyPresentable.{u} (BimodCat k R) κ :=
    (bimodEquivEnvelopingMod k R).symm.isCardinalLocallyPresentable κ
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (BimodCat k R) := inferInstance
  have _ : ∀ B : BimodCat k R, (tensorLeft B).IsCardinalAccessible κ := fun _ ↦ inferInstance
  have _ : ∀ B : BimodCat k R, (tensorRight B).IsCardinalAccessible κ := fun _ ↦ inferInstance
  have hcomon := comonoids_accessible_theorem (M := BimodCat k R) κ Cardinal.aleph0.{u} le_rfl hκ
  have _ : IsCardinalAccessibleCategory.{u} (CoringCat k R) κ := hcomon.1
  have _ : HasColimitsOfSize.{u, u} (CoringCat k R) := (corings_cocomplete k R).1
  refine ⟨⟨⟩, fun C ↦ ?_⟩
  exact (hcomon.2 C).trans
    (isCardinalPresentable_iff_of_isEquivalence C.X κ (BimodCat.forgetToEnvelopingMod k R)).symm

/-- For any uncountable regular cardinal `κ > ℵ₀`, an object `C : CoringCat k R` is
`κ`-presentable in `CoringCat k R` iff its underlying `(R ⊗[k] Rᵐᵒᵖ)`-module satisfies
`Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ) _ κ`. -/
theorem corings_kappa_presentable_iff_module
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (κ : Cardinal.{u}) [Fact κ.IsRegular] (hκ : Cardinal.aleph0.{u} < κ)
    (C : CoringCat k R) :
    IsCardinalPresentable.{u} C κ ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((CoringCat.forgetToEnvelopingMod k R).obj C) κ :=
  ((corings_kappa_locally_presentable_aux k R κ hκ).2 C).trans
    (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ κ)

/-- **Theorem 5.2** (`\label{corings-locally-presentable-theorem}`): For any commutative ring
`k` and associative unital `k`-algebra `R`, the category `CoringCat k R` of coassociative,
counital `R`-corings over `k` is locally `ℵ₁`-presentable, and an object `C : CoringCat k R` is
`ℵ₁`-presentable iff `(CoringCat.forgetToEnvelopingMod k R).obj C` is `ℵ₁`-presentable in
`ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
theorem corings_locally_presentable_theorem
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalLocallyPresentable.{u} (CoringCat k R) alephOne.{u} ∧
      ∀ C : CoringCat k R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u} ((CoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} :=
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  corings_kappa_locally_presentable_aux k R alephOne.{u} aleph0_lt_alephOne

/-- The underlying enveloping module `(CoringCat.forgetToEnvelopingMod k R).obj C` of a coring
`C` is `ℵ₁`-presentable in `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)` iff it is countably presentable in the
algebraic sense `Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ) _ alephOne.{u}`. -/
theorem corings_forgetToEnvelopingMod_isCardinalPresentable_iff_module
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (C : CoringCat k R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} ((CoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((CoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} :=
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ alephOne.{u}

/-- A coring `C : CoringCat k R` is `ℵ₁`-presentable in `CoringCat k R` iff its underlying
`(R ⊗[k] Rᵐᵒᵖ)`-module satisfies `Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ) _ alephOne.{u}`. -/
theorem corings_isCardinalPresentable_iff_module
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (C : CoringCat k R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((CoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} :=
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  corings_kappa_presentable_iff_module k R alephOne.{u} aleph0_lt_alephOne C

end CoringsLocallyPresentable

/-! ### 2. Bimodule-Flat Corings (Section 6 and Theorem 6.1) -/

section BimoduleFlatCorings

/-- The object property on `CoringCat k R` of being `(R ⊗[k] Rᵐᵒᵖ)`-flat. -/
@[expose]
def isBimoduleFlatCoringProp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ObjectProperty (CoringCat k R) :=
  fun C ↦ Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj C)

/-- Definitional expansion of `isBimoduleFlatCoringProp`. -/
theorem isBimoduleFlatCoringProp_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isBimoduleFlatCoringProp k R =
      fun C : CoringCat k R ↦
        Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj C) :=
  rfl

/-- Equivalence characterization of `isBimoduleFlatCoringProp`. -/
@[simp]
theorem isBimoduleFlatCoringProp_iff (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (C : CoringCat k R) :
    isBimoduleFlatCoringProp k R C ↔
      Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj C) :=
  Iff.rfl

instance instIsClosedUnderIsomorphismsIsBimoduleFlatCoringProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (isBimoduleFlatCoringProp k R).IsClosedUnderIsomorphisms where
  of_iso {_ _} e hC :=
    (ModuleCat.isFlat_iff (R ⊗[k] Rᵐᵒᵖ) _).mp
      ((ModuleCat.isFlat (R ⊗[k] Rᵐᵒᵖ)).prop_of_iso
        ((CoringCat.forgetToEnvelopingMod k R).mapIso e) hC)

/-- The full subcategory $R_k\mathsf{-Corings}_{\mathsf{bifl}}$ of bimodule-flat `R`-corings
over `k`. -/
abbrev BimoduleFlatCoringCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :=
  (isBimoduleFlatCoringProp k R).FullSubcategory

namespace BimoduleFlatCoringCat

section
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- Construct an object of `BimoduleFlatCoringCat k R` from a coring whose underlying
`(R ⊗[k] Rᵐᵒᵖ)`-module is flat. -/
@[expose]
def mk (C : CoringCat k R)
    (hC : Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj C)) :
    BimoduleFlatCoringCat k R :=
  ⟨C, (isBimoduleFlatCoringProp_iff k R C).mpr hC⟩

theorem mk_def (C : CoringCat k R)
    (hC : Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj C)) :
    BimoduleFlatCoringCat.mk C hC = ⟨C, (isBimoduleFlatCoringProp_iff k R C).mpr hC⟩ :=
  rfl

@[simp]
theorem mk_obj (C : CoringCat k R)
    (hC : Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj C)) :
    (BimoduleFlatCoringCat.mk C hC).obj = C :=
  rfl

/-- Every object `C : BimoduleFlatCoringCat k R` has a flat underlying `(R ⊗[k] Rᵐᵒᵖ)`-module. -/
theorem isFlat (C : BimoduleFlatCoringCat k R) :
    Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj C.obj) :=
  (isBimoduleFlatCoringProp_iff k R C.obj).mp C.property

end

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The full inclusion functor
$R_k\mathsf{-Corings}_{\mathsf{bifl}} \hookrightarrow R_k\mathsf{-Corings}$. -/
@[expose]
noncomputable def forgetToCoring : BimoduleFlatCoringCat k R ⥤ CoringCat k R :=
  (isBimoduleFlatCoringProp k R).ι

theorem forgetToCoring_def :
    forgetToCoring k R = (isBimoduleFlatCoringProp k R).ι :=
  rfl

@[simp]
theorem forgetToCoring_obj (C : BimoduleFlatCoringCat k R) :
    (forgetToCoring k R).obj C = C.obj :=
  rfl

@[simp]
theorem forgetToCoring_map {C D : BimoduleFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToCoring k R).map f = f.hom :=
  rfl

instance : (forgetToCoring k R).Full := ObjectProperty.full_ι _
instance : (forgetToCoring k R).Faithful := ObjectProperty.faithful_ι _
instance : (forgetToCoring k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToCoring k R)

/-- The forgetful functor
$R_k\mathsf{-Corings}_{\mathsf{bifl}} \to (R \otimes_k R^{\mathrm{op}})\mathsf{-Mod}$. -/
@[expose]
noncomputable def forgetToEnvelopingMod :
    BimoduleFlatCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R :=
  rfl

@[simp]
theorem forgetToEnvelopingMod_obj (C : BimoduleFlatCoringCat k R) :
    (forgetToEnvelopingMod k R).obj C = (CoringCat.forgetToEnvelopingMod k R).obj C.obj :=
  rfl

@[simp]
theorem forgetToEnvelopingMod_map {C D : BimoduleFlatCoringCat k R} (f : C ⟶ D) :
    (forgetToEnvelopingMod k R).map f = (CoringCat.forgetToEnvelopingMod k R).map f.hom :=
  rfl

instance : (forgetToEnvelopingMod k R).Faithful :=
  Functor.Faithful.comp (forgetToCoring k R) (CoringCat.forgetToEnvelopingMod k R)

instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (forgetToCoring k R) (CoringCat.forgetToEnvelopingMod k R)

end BimoduleFlatCoringCat

/-- **Theorem 6.1** (`\label{bimodule-flat-corings-accessible-theorem}`): For any commutative
ring `k` and associative unital `k`-algebra `R`, the category `BimoduleFlatCoringCat k R` of
bimodule-flat `R`-corings over `k` is `ℵ₁`-accessible, and an object `C : BimoduleFlatCoringCat k R`
is `ℵ₁`-presentable iff `(BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj C` is
`ℵ₁`-presentable in `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
theorem bimodule_flat_corings_accessible_theorem
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (BimoduleFlatCoringCat k R) alephOne.{u} ∧
      ∀ C : BimoduleFlatCoringCat k R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u}
            ((BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  let F₁ : CoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) := CoringCat.forgetToEnvelopingMod k R
  let F₂ : FlatModuleCat (R ⊗[k] Rᵐᵒᵖ) ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
    (ModuleCat.isFlat (R ⊗[k] Rᵐᵒᵖ)).ι
  have hcor := corings_locally_presentable_theorem k R
  have hflat := flat_modules_accessible (R ⊗[k] Rᵐᵒᵖ) alephOne.{u}
  have hcc := corings_cocomplete k R
  have _ : IsCardinalLocallyPresentable.{u} (CoringCat k R) alephOne.{u} := hcor.1
  have _ : IsCardinalAccessibleCategory.{u} (FlatModuleCat (R ⊗[k] Rᵐᵒᵖ)) alephOne.{u} := hflat.1
  have _ : IsCardinalLocallyPresentable.{u} (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) alephOne.{u} :=
    ModuleCat.isCardinalLocallyPresentable (R ⊗[k] Rᵐᵒᵖ) alephOne.{u}
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType :=
    (ordToType_isChain Cardinal.aleph0.{u} le_rfl).2.2.2.1
  have _ : HasColimitsOfSize.{u, u} (CoringCat k R) := hcc.1
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (CoringCat k R) := inferInstance
  have _ : HasColimitsOfShape Cardinal.aleph0.{u}.ord.ToType (FlatModuleCat (R ⊗[k] Rᵐᵒᵖ)) :=
    inferInstance
  have _ : PreservesColimitsOfSize.{u, u} F₁ := hcc.2.2
  have _ : F₁.IsCardinalAccessible alephOne.{u} := inferInstance
  have _ : F₂.IsCardinalAccessible alephOne.{u} := inferInstance
  have _ : PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType F₁ := inferInstance
  have _ : PreservesColimitsOfShape Cardinal.aleph0.{u}.ord.ToType F₂ := inferInstance
  have hF₁_pres : ∀ S : CoringCat k R,
      IsCardinalPresentable.{u} S alephOne.{u} →
        IsCardinalPresentable.{u} (F₁.obj S) alephOne.{u} :=
    fun S hS ↦ (hcor.2 S).mp hS
  have hF₂_pres : ∀ S : FlatModuleCat (R ⊗[k] Rᵐᵒᵖ),
      IsCardinalPresentable.{u} S alephOne.{u} →
        IsCardinalPresentable.{u} (F₂.obj S) alephOne.{u} :=
    fun S hS ↦ (hflat.2 S).mp hS
  have hpb := pseudopullback_theorem F₁ F₂ hF₁_pres hF₂_pres le_rfl aleph0_lt_alephOne
  let hQ : ∀ S : CoringCat k R,
      isBimoduleFlatCoringProp k R S ↔ ModuleCat.isFlat (R ⊗[k] Rᵐᵒᵖ) (F₁.obj S) :=
    fun S ↦ (isBimoduleFlatCoringProp_iff k R S).trans
      (ModuleCat.isFlat_iff (R ⊗[k] Rᵐᵒᵖ) (F₁.obj S)).symm
  let e : CategoricalPullback F₁ F₂ ≌ BimoduleFlatCoringCat k R :=
    categoricalPullbackFullSubcategoryEquivOfIff F₁ (ModuleCat.isFlat (R ⊗[k] Rᵐᵒᵖ))
      (isBimoduleFlatCoringProp k R) hQ
  have _ : IsCardinalAccessibleCategory.{u} (CategoricalPullback F₁ F₂) alephOne.{u} := hpb.1
  refine ⟨e.isCardinalAccessibleCategory alephOne.{u}, fun C ↦ ?_⟩
  let X : CategoricalPullback F₁ F₂ := e.inverse.obj C
  have hpbX := (isCardinalPresentable_iff_of_isEquivalence C alephOne.{u} e.inverse).symm.trans
    (hpb.2 X)
  have hfst : IsCardinalPresentable.{u} X.fst alephOne.{u} ↔
      IsCardinalPresentable.{u} (F₁.obj C.obj) alephOne.{u} := by
    dsimp only [X, e]
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_fst]
    exact hcor.2 C.obj
  have hsnd : IsCardinalPresentable.{u} X.snd alephOne.{u} ↔
      IsCardinalPresentable.{u} (F₁.obj C.obj) alephOne.{u} := by
    have h1 := hflat.2 X.snd
    dsimp only [X, F₂, e] at h1 ⊢
    rw [categoricalPullbackFullSubcategoryEquivOfIff_inverse_obj_snd_obj] at h1
    exact h1
  exact hpbX.trans ((and_congr hfst hsnd).trans and_self_iff)

/-- A bimodule-flat coring `C : BimoduleFlatCoringCat k R` is `ℵ₁`-presentable in
`BimoduleFlatCoringCat k R` iff its underlying `(R ⊗[k] Rᵐᵒᵖ)`-module satisfies
`Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ) _ alephOne.{u}`. -/
theorem bimodule_flat_corings_isCardinalPresentable_iff_module
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] (C : BimoduleFlatCoringCat k R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} :=
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  ((bimodule_flat_corings_accessible_theorem k R).2 C).trans
    (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ alephOne.{u})

end BimoduleFlatCorings

/-! ### 3. Zero Coring and Canonical Sweedler Coring -/

section AbstractSweedler

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]

private noncomputable def sweedlerBimodAbs (A : Mon C) : Bimod A A where
  X := A.X ⊗ A.X
  actLeft := (α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X)
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc,
      comp_whiskerRight, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    slice_rhs 3 4 => rw [associator_inv_naturality_middle]
    monoidal
  actRight := (α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X])
  actRight_one := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp, MonObj.mul_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp]
    have hmul : (A.X ◁ μ[A.X]) ≫ μ[A.X] = (α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X) ≫ μ[A.X] := by
      rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    rw [hmul, whiskerLeft_comp, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    slice_rhs 3 4 => rw [associator_naturality_middle]
    monoidal
  middle_assoc := by
    rw [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, ← whisker_exchange,
      whiskerLeft_comp, Category.assoc]
    slice_rhs 3 4 => rw [associator_inv_naturality_right]
    monoidal

private noncomputable def sweedlerCounitAbs (A : Mon C) :
    sweedlerBimodAbs A ⟶ Bimod.regular A where
  hom := μ[A.X]
  left_act_hom := by
    dsimp only [sweedlerBimodAbs, Bimod.regular]
    rw [Category.assoc, MonObj.mul_assoc, Iso.inv_hom_id_assoc]
  right_act_hom := by
    dsimp only [sweedlerBimodAbs, Bimod.regular]
    rw [Category.assoc, MonObj.mul_assoc]

private noncomputable def sweedlerLeftUnitAbs (A : Mon C) : A.X ⟶ A.X ⊗ A.X :=
  (ρ_ A.X).inv ≫ (A.X ◁ η[A.X])

private noncomputable def sweedlerRightUnitAbs (A : Mon C) : A.X ⟶ A.X ⊗ A.X :=
  (λ_ A.X).inv ≫ (η[A.X] ▷ A.X)

private lemma sweedlerLeftUnitAbs_mul (A : Mon C) :
    sweedlerLeftUnitAbs A ≫ μ[A.X] = 𝟙 A.X := by
  dsimp only [sweedlerLeftUnitAbs]
  rw [Category.assoc, MonObj.mul_one, Iso.inv_hom_id]

private lemma sweedlerRightUnitAbs_mul (A : Mon C) :
    sweedlerRightUnitAbs A ≫ μ[A.X] = 𝟙 A.X := by
  dsimp only [sweedlerRightUnitAbs]
  rw [Category.assoc, MonObj.one_mul, Iso.inv_hom_id]

private lemma sweedlerLeftUnitAbs_leftAct (A : Mon C) :
    (A.X ◁ sweedlerLeftUnitAbs A) ≫ (sweedlerBimodAbs A).actLeft =
      μ[A.X] ≫ sweedlerLeftUnitAbs A := by
  dsimp only [sweedlerLeftUnitAbs, sweedlerBimodAbs]
  rw [whiskerLeft_comp, Category.assoc]
  slice_lhs 2 3 => rw [associator_inv_naturality_right]
  slice_lhs 3 4 => rw [whisker_exchange]
  have hco : (A.X ◁ (ρ_ A.X).inv) ≫ (α_ A.X A.X (𝟙_ C)).inv = (ρ_ (A.X ⊗ A.X)).inv := by
    monoidal
  slice_lhs 1 2 => rw [hco]
  rw [rightUnitor_inv_naturality_assoc]
  monoidal

private lemma sweedlerRightUnitAbs_rightAct (A : Mon C) :
    (sweedlerRightUnitAbs A ▷ A.X) ≫ (sweedlerBimodAbs A).actRight =
      μ[A.X] ≫ sweedlerRightUnitAbs A := by
  dsimp only [sweedlerRightUnitAbs, sweedlerBimodAbs]
  rw [comp_whiskerRight, Category.assoc]
  slice_lhs 2 3 => rw [associator_naturality_left]
  slice_lhs 3 4 => rw [← whisker_exchange]
  have hco : ((λ_ A.X).inv ▷ A.X) ≫ (α_ (𝟙_ C) A.X A.X).hom = (λ_ (A.X ⊗ A.X)).inv := by
    monoidal
  slice_lhs 1 2 => rw [hco]
  rw [leftUnitor_inv_naturality_assoc]
  monoidal

private noncomputable def sweedlerComulRawAbs (A : Mon C) :
    (sweedlerBimodAbs A).X ⟶ (sweedlerBimodAbs A).X ⊗ (sweedlerBimodAbs A).X :=
  sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A

private noncomputable def sweedlerBimodUnitAbs (A : Mon C) :
    𝟙_ C ⟶ (sweedlerBimodAbs A).X :=
  (λ_ (𝟙_ C)).inv ≫ (η[A.X] ⊗ₘ η[A.X])

private noncomputable def sweedlerBimodHomAbs (A : Mon C) (N : Bimod A A)
    (u : 𝟙_ C ⟶ N.X) : sweedlerBimodAbs A ⟶ N :=
  let φ : A.X ⟶ N.X := (λ_ A.X).inv ≫ (u ▷ A.X) ≫ N.actRight
  { hom := (A.X ◁ φ) ≫ N.actLeft
    left_act_hom := by
      dsimp only [sweedlerBimodAbs]
      rw [Category.assoc]
      slice_lhs 2 3 => rw [← whisker_exchange]
      slice_lhs 1 2 => rw [← associator_inv_naturality_right]
      slice_lhs 2 4 => rw [N.left_assoc, Iso.inv_hom_id_assoc]
      rw [← whiskerLeft_comp_assoc]
    right_act_hom := by
      have hφ : μ[A.X] ≫ φ = (φ ▷ A.X) ≫ N.actRight := by
        dsimp only [φ]
        rw [leftUnitor_inv_naturality_assoc]
        slice_lhs 2 3 => rw [whisker_exchange]
        rw [Category.assoc, N.right_assoc]
        have hco : (λ_ (A.X ⊗ A.X)).inv ≫ (u ▷ (A.X ⊗ A.X)) ≫ (α_ N.X A.X A.X).inv =
            ((λ_ A.X).inv ▷ A.X) ≫ ((u ▷ A.X) ▷ A.X) := by
          rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, associator_naturality_left,
            ← Category.assoc]
          refine congrArg (· ≫ (u ▷ (A.X ⊗ A.X))) ?_
          monoidal
        slice_lhs 1 3 => rw [hco]
        simp only [comp_whiskerRight, Category.assoc]
      dsimp only [sweedlerBimodAbs]
      calc
        ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X])) ≫ ((A.X ◁ φ) ≫ N.actLeft)
            = (α_ A.X A.X A.X).hom ≫ (A.X ◁ (μ[A.X] ≫ φ)) ≫ N.actLeft := by
                simp only [whiskerLeft_comp, Category.assoc]
        _ = (α_ A.X A.X A.X).hom ≫ (A.X ◁ ((φ ▷ A.X) ≫ N.actRight)) ≫ N.actLeft := by
              rw [hφ]
        _ = ((α_ A.X A.X A.X).hom ≫ (A.X ◁ (φ ▷ A.X))) ≫
              ((A.X ◁ N.actRight) ≫ N.actLeft) := by
              simp only [whiskerLeft_comp, Category.assoc]
        _ = ((A.X ◁ φ) ▷ A.X) ≫ ((α_ A.X N.X A.X).hom ≫ (A.X ◁ N.actRight) ≫ N.actLeft) := by
              rw [← associator_naturality_middle, Category.assoc]
        _ = ((A.X ◁ φ) ▷ A.X) ≫ (N.actLeft ▷ A.X ≫ N.actRight) := by
              rw [← N.middle_assoc]
        _ = (((A.X ◁ φ) ≫ N.actLeft) ▷ A.X) ≫ N.actRight := by
              simp only [comp_whiskerRight, Category.assoc] }

private lemma sweedlerBimodUnitAbs_eq_right (A : Mon C) :
    sweedlerBimodUnitAbs A = η[A.X] ≫ sweedlerRightUnitAbs A := by
  dsimp only [sweedlerBimodUnitAbs, sweedlerRightUnitAbs, sweedlerBimodAbs]
  rw [leftUnitor_inv_naturality_assoc, ← MonoidalCategory.tensorHom_def']

private lemma sweedlerBimodUnitAbs_comp_hom (A : Mon C) (N : Bimod A A) (u : 𝟙_ C ⟶ N.X) :
    sweedlerBimodUnitAbs A ≫ (sweedlerBimodHomAbs A N u).hom = u := by
  dsimp only [sweedlerBimodUnitAbs, sweedlerBimodHomAbs, sweedlerBimodAbs]
  have hη : η[A.X] ≫ ((λ_ A.X).inv ≫ (u ▷ A.X) ≫ N.actRight) = u := by
    rw [leftUnitor_inv_naturality_assoc]
    slice_lhs 2 3 => rw [whisker_exchange]
    simp only [Category.assoc]
    slice_lhs 3 4 => rw [N.actRight_one]
    slice_lhs 2 3 => rw [rightUnitor_naturality]
    have hco : (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by monoidal
    rw [← Category.assoc, hco, Category.id_comp]
  have hL : (η[A.X] ⊗ₘ η[A.X]) ≫ (A.X ◁ ((λ_ A.X).inv ≫ (u ▷ A.X) ≫ N.actRight)) =
      η[A.X] ⊗ₘ u := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hη]
  rw [Category.assoc, ← Category.assoc (η[A.X] ⊗ₘ η[A.X]), hL,
    MonoidalCategory.tensorHom_def', Category.assoc]
  slice_lhs 3 4 => rw [N.one_actLeft]
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma sweedlerBimodHomAbs_of_hom (A : Mon C) {N : Bimod A A}
    (f : sweedlerBimodAbs A ⟶ N) :
    sweedlerBimodHomAbs A N (sweedlerBimodUnitAbs A ≫ f.hom) = f := by
  ext
  dsimp only [sweedlerBimodHomAbs]
  have hfR : (f.hom ▷ A.X) ≫ N.actRight = (sweedlerBimodAbs A).actRight ≫ f.hom :=
    f.right_act_hom.symm
  have hfL : (A.X ◁ f.hom) ≫ N.actLeft = (sweedlerBimodAbs A).actLeft ≫ f.hom :=
    f.left_act_hom.symm
  have hinner : (λ_ A.X).inv ≫ ((sweedlerBimodUnitAbs A ≫ f.hom) ▷ A.X) ≫ N.actRight =
      ((λ_ A.X).inv ≫ (sweedlerBimodUnitAbs A ▷ A.X) ≫ (sweedlerBimodAbs A).actRight) ≫
        f.hom := by
    simp only [comp_whiskerRight, Category.assoc, hfR]
  have hid : (A.X ◁ ((λ_ A.X).inv ≫ (sweedlerBimodUnitAbs A ▷ A.X) ≫
      (sweedlerBimodAbs A).actRight)) ≫ (sweedlerBimodAbs A).actLeft =
      𝟙 (sweedlerBimodAbs A).X := by
    have h0 : (sweedlerBimodUnitAbs A : 𝟙_ C ⟶ A.X ⊗ A.X) =
        η[A.X] ≫ sweedlerRightUnitAbs A :=
      sweedlerBimodUnitAbs_eq_right A
    have h1 : (λ_ A.X).inv ≫ ((η[A.X] ≫ sweedlerRightUnitAbs A) ▷ A.X) ≫
        ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X])) = sweedlerRightUnitAbs A := by
      have hact : (sweedlerRightUnitAbs A ▷ A.X) ≫
          ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X])) = μ[A.X] ≫ sweedlerRightUnitAbs A :=
        sweedlerRightUnitAbs_rightAct A
      rw [comp_whiskerRight, Category.assoc, hact, ← Category.assoc _ μ[A.X], MonObj.one_mul,
        Iso.inv_hom_id_assoc]
    have hu : ((λ_ A.X).inv ≫ (sweedlerBimodUnitAbs A ▷ A.X) ≫ (sweedlerBimodAbs A).actRight :
        A.X ⟶ A.X ⊗ A.X) = sweedlerRightUnitAbs A :=
      (congrArg (fun x : 𝟙_ C ⟶ A.X ⊗ A.X ↦
        (λ_ A.X).inv ≫ (x ▷ A.X) ≫ ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X]))) h0).trans h1
    have h2 : (A.X ◁ sweedlerRightUnitAbs A) ≫ ((α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X)) =
        𝟙 (A.X ⊗ A.X) := by
      dsimp only [sweedlerRightUnitAbs]
      rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
        ← comp_whiskerRight, MonObj.mul_one]
      monoidal
    exact (congrArg (fun y : A.X ⟶ A.X ⊗ A.X ↦
      (A.X ◁ y) ≫ ((α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X))) hu).trans h2
  change (A.X ◁ ((λ_ A.X).inv ≫ ((sweedlerBimodUnitAbs A ≫ f.hom) ▷ A.X) ≫ N.actRight)) ≫
      N.actLeft = f.hom
  rw [hinner, whiskerLeft_comp, Category.assoc, hfL, ← Category.assoc]
  exact (congrArg
    (fun g : (sweedlerBimodAbs A).X ⟶ (sweedlerBimodAbs A).X ↦ g ≫ f.hom) hid).trans
    (Category.id_comp f.hom)

private lemma sweedlerComulRaw_assoc_abs (A : Mon C) :
    sweedlerComulRawAbs A ≫ ((sweedlerBimodAbs A).X ◁ sweedlerComulRawAbs A) =
      sweedlerComulRawAbs A ≫ (sweedlerComulRawAbs A ▷ (sweedlerBimodAbs A).X) ≫
        (α_ (sweedlerBimodAbs A).X (sweedlerBimodAbs A).X (sweedlerBimodAbs A).X).hom := by
  dsimp only [sweedlerComulRawAbs, sweedlerBimodAbs]
  let X := A.X ⊗ A.X
  have hη : η[A.X] ≫ sweedlerRightUnitAbs A = η[A.X] ≫ sweedlerLeftUnitAbs A := by
    dsimp only [sweedlerRightUnitAbs, sweedlerLeftUnitAbs]
    rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
      ← MonoidalCategory.tensorHom_def', ← MonoidalCategory.tensorHom_def]
    have hco : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by monoidal
    rw [hco]
  let φ : 𝟙_ C ⟶ X := η[A.X] ≫ sweedlerRightUnitAbs A
  have h1 : sweedlerLeftUnitAbs A ≫ (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) =
      sweedlerLeftUnitAbs A ≫ (ρ_ X).inv ≫ (X ◁ φ) := by
    calc
      sweedlerLeftUnitAbs A ≫ (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A)
          = (ρ_ A.X).inv ≫ (A.X ◁ η[A.X]) ≫
              (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) := by
                dsimp only [sweedlerLeftUnitAbs]; rw [Category.assoc]
      _ = (ρ_ A.X).inv ≫ (sweedlerLeftUnitAbs A ⊗ₘ φ) := by
            rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      _ = (ρ_ A.X).inv ≫ (sweedlerLeftUnitAbs A ▷ 𝟙_ C) ≫ (X ◁ φ) := by
            rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
              Category.comp_id, Category.id_comp]
      _ = sweedlerLeftUnitAbs A ≫ (ρ_ X).inv ≫ (X ◁ φ) := by
            rw [← rightUnitor_inv_naturality_assoc]
  have h2 : sweedlerRightUnitAbs A ≫ (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) =
      sweedlerRightUnitAbs A ≫ (λ_ X).inv ≫ (φ ▷ X) := by
    calc
      sweedlerRightUnitAbs A ≫ (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A)
          = (λ_ A.X).inv ≫ (η[A.X] ▷ A.X) ≫
              (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) := by
                dsimp only [sweedlerRightUnitAbs]; rw [Category.assoc]
      _ = (λ_ A.X).inv ≫ (φ ⊗ₘ sweedlerRightUnitAbs A) := by
            rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ← hη]
      _ = (λ_ A.X).inv ≫ (𝟙_ C ◁ sweedlerRightUnitAbs A) ≫ (φ ▷ X) := by
            rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
              Category.id_comp, Category.comp_id]
      _ = sweedlerRightUnitAbs A ≫ (λ_ X).inv ≫ (φ ▷ X) := by
            rw [← leftUnitor_inv_naturality_assoc]
  have hL : (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ≫
      (X ◁ (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A)) =
      (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ≫
        (X ◁ ((λ_ X).inv ≫ (φ ▷ X))) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, h2,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have hR : (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ≫
      ((sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ▷ X) ≫ (α_ X X X).hom =
      (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ≫
        (((ρ_ X).inv ≫ (X ◁ φ)) ▷ X) ≫ (α_ X X X).hom := by
    slice_lhs 1 2 =>
      rw [← tensorHom_id (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) X,
        tensorHom_comp_tensorHom, Category.comp_id, h1]
    slice_rhs 1 2 =>
      rw [← tensorHom_id ((ρ_ X).inv ≫ (X ◁ φ)) X,
        tensorHom_comp_tensorHom, Category.comp_id]
  rw [hL, hR]
  refine congrArg ((sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ≫ ·) ?_
  have htri : ((ρ_ X).inv ▷ X) ≫ (α_ X (𝟙_ C) X).hom = X ◁ (λ_ X).inv := by
    monoidal
  symm
  calc
    (((ρ_ X).inv ≫ (X ◁ φ)) ▷ X) ≫ (α_ X X X).hom
        = ((ρ_ X).inv ▷ X) ≫ ((X ◁ φ) ▷ X) ≫ (α_ X X X).hom := by
            rw [comp_whiskerRight, Category.assoc]
    _ = ((ρ_ X).inv ▷ X) ≫ (α_ X (𝟙_ C) X).hom ≫ (X ◁ (φ ▷ X)) := by
          rw [associator_naturality_middle]
    _ = (X ◁ (λ_ X).inv) ≫ (X ◁ (φ ▷ X)) := by
          rw [← Category.assoc, htri]
    _ = X ◁ ((λ_ X).inv ≫ (φ ▷ X)) := by
          rw [← whiskerLeft_comp]

section BimodTensor

variable [HasCoequalizers C]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

private noncomputable def sweedlerComulAbs (A : Mon C) :
    sweedlerBimodAbs A ⟶ (sweedlerBimodAbs A).tensorBimod (sweedlerBimodAbs A) :=
  let S := sweedlerBimodAbs A
  let π := coequalizer.π (S.actRight ▷ S.X) ((α_ S.X A.X S.X).hom ≫ (S.X ◁ S.actLeft))
  { hom := sweedlerComulRawAbs A ≫ π
    left_act_hom := by
      have hL := sweedlerLeftUnitAbs_leftAct A
      have h4 : (α_ A.X A.X A.X).inv ≫ ((A.X ◁ sweedlerLeftUnitAbs A) ⊗ₘ sweedlerRightUnitAbs A) =
          (A.X ◁ (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A)) ≫
            (α_ A.X (A.X ⊗ A.X) (A.X ⊗ A.X)).inv := by
        symm
        rw [MonoidalCategory.tensorHom_def, whiskerLeft_comp, Category.assoc,
          associator_inv_naturality_right, associator_inv_naturality_middle_assoc,
          ← MonoidalCategory.tensorHom_def]
      have hraw : S.actLeft ≫ sweedlerComulRawAbs A =
          (A.X ◁ sweedlerComulRawAbs A) ≫ (α_ A.X S.X S.X).inv ≫ (S.actLeft ▷ S.X) := by
        dsimp only [sweedlerComulRawAbs, S, sweedlerBimodAbs] at hL ⊢
        calc
          ((α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X)) ≫
              (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A)
              = (α_ A.X A.X A.X).inv ≫
                  ((μ[A.X] ≫ sweedlerLeftUnitAbs A) ⊗ₘ sweedlerRightUnitAbs A) := by
                    rw [Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
                      Category.id_comp]
          _ = (α_ A.X A.X A.X).inv ≫
                (((A.X ◁ sweedlerLeftUnitAbs A) ≫ ((α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X))) ⊗ₘ
                  sweedlerRightUnitAbs A) := by rw [← hL]
          _ = (α_ A.X A.X A.X).inv ≫
                ((A.X ◁ sweedlerLeftUnitAbs A) ⊗ₘ sweedlerRightUnitAbs A) ≫
                (((α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X)) ▷ (A.X ⊗ A.X)) := by
                  rw [← tensorHom_id ((α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X)) (A.X ⊗ A.X),
                    tensorHom_comp_tensorHom, Category.comp_id]
          _ = (A.X ◁ (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A)) ≫
                (α_ A.X (A.X ⊗ A.X) (A.X ⊗ A.X)).inv ≫
                (((α_ A.X A.X A.X).inv ≫ (μ[A.X] ▷ A.X)) ▷ (A.X ⊗ A.X)) := by
                  rw [← Category.assoc, h4, Category.assoc]
      dsimp only [Bimod.tensorBimod]
      rw [whiskerLeft_comp, Category.assoc, Bimod.TensorBimod.whiskerLeft_π_actLeft]
      slice_rhs 1 3 => rw [← hraw]
      rw [Category.assoc]
    right_act_hom := by
      have hR := sweedlerRightUnitAbs_rightAct A
      have h4 : (α_ A.X A.X A.X).hom ≫ (sweedlerLeftUnitAbs A ⊗ₘ (sweedlerRightUnitAbs A ▷ A.X)) =
          ((sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ▷ A.X) ≫
            (α_ (A.X ⊗ A.X) (A.X ⊗ A.X) A.X).hom := by
        symm
        rw [MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
          associator_naturality_middle, associator_naturality_left_assoc,
          ← MonoidalCategory.tensorHom_def]
      have hraw : S.actRight ≫ sweedlerComulRawAbs A =
          (sweedlerComulRawAbs A ▷ A.X) ≫ (α_ S.X S.X A.X).hom ≫ (S.X ◁ S.actRight) := by
        dsimp only [sweedlerComulRawAbs, S, sweedlerBimodAbs] at hR ⊢
        calc
          ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X])) ≫
              (sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A)
              = (α_ A.X A.X A.X).hom ≫
                  (sweedlerLeftUnitAbs A ⊗ₘ (μ[A.X] ≫ sweedlerRightUnitAbs A)) := by
                    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
                      Category.id_comp]
          _ = (α_ A.X A.X A.X).hom ≫
                (sweedlerLeftUnitAbs A ⊗ₘ
                  ((sweedlerRightUnitAbs A ▷ A.X) ≫
                    ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X])))) := by rw [← hR]
          _ = (α_ A.X A.X A.X).hom ≫
                (sweedlerLeftUnitAbs A ⊗ₘ (sweedlerRightUnitAbs A ▷ A.X)) ≫
                ((A.X ⊗ A.X) ◁ ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X]))) := by
                  rw [← id_tensorHom (A.X ⊗ A.X) ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X])),
                    tensorHom_comp_tensorHom, Category.comp_id]
          _ = ((sweedlerLeftUnitAbs A ⊗ₘ sweedlerRightUnitAbs A) ▷ A.X) ≫
                (α_ (A.X ⊗ A.X) (A.X ⊗ A.X) A.X).hom ≫
                ((A.X ⊗ A.X) ◁ ((α_ A.X A.X A.X).hom ≫ (A.X ◁ μ[A.X]))) := by
                  rw [← Category.assoc, h4, Category.assoc]
      dsimp only [Bimod.tensorBimod]
      rw [comp_whiskerRight, Category.assoc, Bimod.TensorBimod.π_tensor_id_actRight]
      slice_rhs 1 3 => rw [← hraw]
      rw [Category.assoc] }

private lemma sweedlerComul_counit_abs (A : Mon C) :
    sweedlerComulAbs A ≫ Bimod.whiskerRight (sweedlerCounitAbs A) (sweedlerBimodAbs A) ≫
      (Bimod.leftUnitorBimod (sweedlerBimodAbs A)).hom = 𝟙 (sweedlerBimodAbs A) := by
  let S := sweedlerBimodAbs A
  ext
  change (sweedlerComulRawAbs A ≫ coequalizer.π _ _) ≫
      (Bimod.whiskerRight (sweedlerCounitAbs A) S).hom ≫ Bimod.LeftUnitorBimod.hom S = 𝟙 S.X
  slice_lhs 2 3 => rw [Bimod.whiskerRight_hom, ι_colimMap, parallelPairHom_app_one]
  have hπ : colimit.ι
      (parallelPair ((Bimod.regular A).actRight ▷ S.X)
        ((α_ (Bimod.regular A).X A.X S.X).hom ≫ ((Bimod.regular A).X ◁ S.actLeft)))
      WalkingParallelPair.one ≫ Bimod.LeftUnitorBimod.hom S =
      (S.actLeft : (Bimod.regular A).X ⊗ S.X ⟶ S.X) :=
    coequalizer.π_desc _ _
  rw [Category.assoc, hπ]
  dsimp only [sweedlerComulRawAbs, S, sweedlerBimodAbs, sweedlerCounitAbs, Bimod.regular]
  rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
    sweedlerLeftUnitAbs_mul]
  dsimp only [sweedlerRightUnitAbs]
  rw [id_tensorHom]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

private lemma sweedlerComul_counit_right_abs (A : Mon C) :
    sweedlerComulAbs A ≫ Bimod.whiskerLeft (sweedlerBimodAbs A) (sweedlerCounitAbs A) ≫
      (Bimod.rightUnitorBimod (sweedlerBimodAbs A)).hom = 𝟙 (sweedlerBimodAbs A) := by
  let S := sweedlerBimodAbs A
  ext
  change (sweedlerComulRawAbs A ≫ coequalizer.π _ _) ≫
      (Bimod.whiskerLeft S (sweedlerCounitAbs A)).hom ≫ Bimod.RightUnitorBimod.hom S = 𝟙 S.X
  slice_lhs 2 3 => rw [Bimod.whiskerLeft_hom, ι_colimMap, parallelPairHom_app_one]
  have hπ : colimit.ι
      (parallelPair (S.actRight ▷ (Bimod.regular A).X)
        ((α_ S.X A.X (Bimod.regular A).X).hom ≫ (S.X ◁ (Bimod.regular A).actLeft)))
      WalkingParallelPair.one ≫ Bimod.RightUnitorBimod.hom S =
      (S.actRight : S.X ⊗ (Bimod.regular A).X ⟶ S.X) :=
    coequalizer.π_desc _ _
  rw [Category.assoc, hπ]
  dsimp only [sweedlerComulRawAbs, S, sweedlerBimodAbs, sweedlerCounitAbs, Bimod.regular]
  rw [← Category.assoc, ← id_tensorHom (A.X ⊗ A.X) μ[A.X], tensorHom_comp_tensorHom,
    Category.comp_id, sweedlerRightUnitAbs_mul]
  dsimp only [sweedlerLeftUnitAbs]
  rw [tensorHom_id]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, MonObj.one_mul]
  monoidal

private lemma sweedlerComul_assoc_abs (A : Mon C) :
    sweedlerComulAbs A ≫ Bimod.whiskerLeft (sweedlerBimodAbs A) (sweedlerComulAbs A) =
      sweedlerComulAbs A ≫ Bimod.whiskerRight (sweedlerComulAbs A) (sweedlerBimodAbs A) ≫
        (Bimod.associatorBimod (sweedlerBimodAbs A) (sweedlerBimodAbs A)
          (sweedlerBimodAbs A)).hom := by
  let S := sweedlerBimodAbs A
  let π₂ := coequalizer.π (S.actRight ▷ S.X) ((α_ S.X A.X S.X).hom ≫ (S.X ◁ S.actLeft))
  let πR := coequalizer.π (S.actRight ▷ (S.tensorBimod S).X)
    ((α_ S.X A.X (S.tensorBimod S).X).hom ≫ (S.X ◁ (S.tensorBimod S).actLeft))
  ext
  change (sweedlerComulRawAbs A ≫ π₂) ≫ (Bimod.whiskerLeft S (sweedlerComulAbs A)).hom =
    (sweedlerComulRawAbs A ≫ π₂) ≫ (Bimod.whiskerRight (sweedlerComulAbs A) S).hom ≫
      Bimod.AssociatorBimod.hom S S S
  have hL : π₂ ≫ (Bimod.whiskerLeft S (sweedlerComulAbs A)).hom =
      (S.X ◁ (sweedlerComulAbs A).hom) ≫ πR := by
    rw [Bimod.whiskerLeft_hom, ι_colimMap, parallelPairHom_app_one]
  have hR : π₂ ≫ (Bimod.whiskerRight (sweedlerComulAbs A) S).hom ≫
      Bimod.AssociatorBimod.hom S S S =
      ((sweedlerComulAbs A).hom ▷ S.X) ≫ Bimod.AssociatorBimod.homAux S S S := by
    rw [← Category.assoc, Bimod.whiskerRight_hom, ι_colimMap, parallelPairHom_app_one,
      Category.assoc]
    have hdesc : colimit.ι
        (parallelPair ((S.tensorBimod S).actRight ▷ S.X)
          ((α_ (S.tensorBimod S).X A.X S.X).hom ≫ ((S.tensorBimod S).X ◁ S.actLeft)))
        WalkingParallelPair.one ≫ Bimod.AssociatorBimod.hom S S S =
        Bimod.AssociatorBimod.homAux S S S := by
      dsimp only [Bimod.AssociatorBimod.hom]
      change coequalizer.π _ _ ≫ coequalizer.desc _ _ = _
      exact coequalizer.π_desc _ _
    rw [hdesc]
  have haux : (π₂ ▷ S.X) ≫ Bimod.AssociatorBimod.homAux S S S =
      (α_ S.X S.X S.X).hom ≫ (S.X ◁ π₂) ≫ πR := by
    dsimp only [Bimod.AssociatorBimod.homAux]
    exact π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _
  rw [Category.assoc, hL, Category.assoc, hR]
  dsimp only [sweedlerComulAbs]
  have hπ : coequalizer.π ((sweedlerBimodAbs A).actRight ▷ (sweedlerBimodAbs A).X)
      ((α_ (sweedlerBimodAbs A).X A.X (sweedlerBimodAbs A).X).hom ≫
        ((sweedlerBimodAbs A).X ◁ (sweedlerBimodAbs A).actLeft)) = π₂ := rfl
  rw [hπ, whiskerLeft_comp, comp_whiskerRight_assoc, Category.assoc, haux]
  slice_lhs 1 2 => rw [sweedlerComulRaw_assoc_abs A]
  simp only [Category.assoc]
  rfl

end BimodTensor

end AbstractSweedler

section SweedlerCoring

private lemma modTensorLeftPreserves {k : Type u} [CommRing k] (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  Adjunction.leftAdjoint_preservesColimits (ihom.adjunction X)

private lemma modTensorRightPreserves {k : Type u} [CommRing k] (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  Adjunction.leftAdjoint_preservesColimits
    ((ihom.adjunction X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X))

local instance instLocalModTensorLeftPreservesCorings {k : Type u} [CommRing k]
    (X : ModuleCat.{u} k) : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
  modTensorLeftPreserves X

local instance instLocalModTensorRightPreservesCorings {k : Type u} [CommRing k]
    (X : ModuleCat.{u} k) : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  modTensorRightPreserves X

private theorem isFlat_of_subsingleton (S : Type u) [Ring S] (M : Type u) [AddCommGroup M]
    [Module S M] [Subsingleton M] : Module.IsFlat S M :=
  fun _ _ _ _ _ ↦ ⟨0, 0, 0, by ext x; exact Subsingleton.elim _ _⟩

private noncomputable def zeroBimod (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    BimodCat k R :=
  let hto : ∀ {M : ModuleCat.{u} k} {f g : M ⟶ ModuleCat.of k PUnit.{u + 1}}, f = g :=
    fun {_ _ _} ↦ by ext x
  BimodCat.ofBimod
    { X := ModuleCat.of k PUnit.{u + 1}
      actLeft := 0
      actRight := 0
      one_actLeft := hto
      left_assoc := hto
      actRight_one := hto
      right_assoc := hto
      middle_assoc := hto }

/-- The zero `R`-coring over `k`, built on `PUnit.{u + 1}`. -/
noncomputable def zeroCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    CoringCat k R :=
  let B₀ := zeroBimod k R
  let _ : Subsingleton B₀.toBimod.X := inferInstanceAs (Subsingleton PUnit.{u + 1})
  let hsubHom : ∀ Y : BimodCat k R, Subsingleton (B₀ ⟶ Y) := fun Y ↦ ⟨fun f g ↦ by
    apply BimodCat.ext
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  let zhom (Y : BimodCat k R) : B₀ ⟶ Y := BimodCat.homMk
    { hom := 0
      left_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun _ x ↦ by
        rw [Subsingleton.elim x 0, TensorProduct.tmul_zero, map_zero, map_zero]
      right_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun x _ ↦ by
        rw [Subsingleton.elim x 0, TensorProduct.zero_tmul, map_zero, map_zero] }
  let _ : ComonObj B₀ :=
    { counit := zhom _
      comul := zhom _
      counit_comul := @Subsingleton.elim _ (hsubHom _) _ _
      comul_counit := @Subsingleton.elim _ (hsubHom _) _ _
      comul_assoc := @Subsingleton.elim _ (hsubHom _) _ _ }
  Comon.mk B₀

theorem zeroCoring_subsingleton (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Subsingleton ((CoringCat.forgetToEnvelopingMod k R).obj (zeroCoring k R)) := by
  let B₀ := zeroBimod k R
  let M : ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) := (BimodCat.forgetToEnvelopingMod k R).obj B₀
  let e : (BimodCat.forgetToBaseMod k R).obj B₀ ≅ ModuleCat.of k PUnit.{u + 1} :=
    (BimodCat.forgetToBaseModIso k R).app B₀
  have hPUnit : (𝟙 (ModuleCat.of k PUnit.{u + 1})) = 0 := by ext x
  have hbase : (𝟙 ((BimodCat.forgetToBaseMod k R).obj B₀)) = 0 := by
    have h1 : (𝟙 ((BimodCat.forgetToBaseMod k R).obj B₀)) =
        e.hom ≫ 𝟙 (ModuleCat.of k PUnit.{u + 1}) ≫ e.inv := by
      rw [Category.id_comp, Iso.hom_inv_id]
    rw [h1, hPUnit, Limits.zero_comp, Limits.comp_zero]
  have hres : (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).map (𝟙 M) =
      (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).map (0 : M ⟶ M) := by
    have hz : (ModuleCat.restrictScalars (algebraMap k (R ⊗[k] Rᵐᵒᵖ))).map (0 : M ⟶ M) = 0 := by
      ext x; rfl
    rw [CategoryTheory.Functor.map_id, hz]
    exact hbase
  have hM : (𝟙 M : M ⟶ M) = 0 := (ModuleCat.restrictScalars _).map_injective hres
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := congrArg (fun φ : M ⟶ M ↦ φ x) hM
  have hy : y = 0 := congrArg (fun φ : M ⟶ M ↦ φ y) hM
  exact hx.trans hy.symm

theorem zeroCoring_isFlat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) ((CoringCat.forgetToEnvelopingMod k R).obj (zeroCoring k R)) :=
  let _ := zeroCoring_subsingleton k R
  isFlat_of_subsingleton (R ⊗[k] Rᵐᵒᵖ) _

/-- The zero coring viewed as an object of `BimoduleFlatCoringCat k R`. -/
noncomputable def zeroBimoduleFlatCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    BimoduleFlatCoringCat k R :=
  BimoduleFlatCoringCat.mk (zeroCoring k R) (zeroCoring_isFlat k R)

/-- The canonical Sweedler bimodule `R ⊗[k] R` in `BimodCat k R`. -/
noncomputable def sweedlerBimod (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    BimodCat k R :=
  BimodCat.ofBimod (sweedlerBimodAbs (algAsMon k R))

/-- The canonical Sweedler coring `R ⊗[k] R` in `CoringCat k R`, with counit `a ⊗ b ↦ a * b` and
comultiplication `a ⊗ b ↦ (a ⊗ 1) ⊗_R (1 ⊗ b)`. -/
noncomputable def sweedlerCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    CoringCat k R :=
  let _ : ComonObj (sweedlerBimod k R) :=
    { counit := BimodCat.homMk (sweedlerCounitAbs (algAsMon k R))
      comul := BimodCat.homMk (sweedlerComulAbs (algAsMon k R))
      counit_comul := by
        rw [← Iso.comp_hom_eq_id]
        exact congrArg BimodCat.homMk (sweedlerComul_counit_abs (algAsMon k R))
      comul_counit := by
        rw [← Iso.comp_hom_eq_id]
        exact congrArg BimodCat.homMk (sweedlerComul_counit_right_abs (algAsMon k R))
      comul_assoc := congrArg BimodCat.homMk (sweedlerComul_assoc_abs (algAsMon k R)) }
  Comon.mk (sweedlerBimod k R)

/-- Natural isomorphism between `coyoneda.obj (Opposite.op (sweedlerBimod k R))` and the
underlying-set forgetful functor `BimodCat k R ⥤ Type u`. -/
private noncomputable def sweedlerCoyonedaIso (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    coyoneda.obj (Opposite.op (sweedlerBimod k R)) ≅
      BimodCat.toBimodFunctor ⋙ Bimod.forget (algAsMon k R) ⋙ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun N ↦ Equiv.toIso
      { toFun := fun f ↦ (BimodCat.toHom f).hom (sweedlerBimodUnitAbs (algAsMon k R) (1 : k))
        invFun := fun n ↦
          BimodCat.homMk (sweedlerBimodHomAbs (algAsMon k R) N.toBimod
            (ModuleCat.ofHom (LinearMap.toSpanSingleton k N.toBimod.X n)))
        left_inv := fun f ↦ by
          apply BimodCat.ext
          have hu : ModuleCat.ofHom (LinearMap.toSpanSingleton k N.toBimod.X
              ((BimodCat.toHom f).hom (sweedlerBimodUnitAbs (algAsMon k R) (1 : k)))) =
              sweedlerBimodUnitAbs (algAsMon k R) ≫ (BimodCat.toHom f).hom := by
            apply ModuleCat.hom_ext
            apply LinearMap.ext_ring
            simp
            rfl
          change (sweedlerBimodHomAbs (algAsMon k R) N.toBimod _).hom = (BimodCat.toHom f).hom
          rw [hu]
          exact congrArg Bimod.Hom.hom (sweedlerBimodHomAbs_of_hom (algAsMon k R)
            (BimodCat.toHom f))
        right_inv := fun n ↦ by
          have h := congrArg (fun φ : 𝟙_ (ModuleCat.{u} k) ⟶ N.toBimod.X ↦ φ (1 : k))
            (sweedlerBimodUnitAbs_comp_hom (algAsMon k R) N.toBimod
              (ModuleCat.ofHom (LinearMap.toSpanSingleton k N.toBimod.X n)))
          change (sweedlerBimodUnitAbs (algAsMon k R) ≫
            (sweedlerBimodHomAbs (algAsMon k R) N.toBimod
              (ModuleCat.ofHom (LinearMap.toSpanSingleton k N.toBimod.X n))).hom) (1 : k) = n
          rw [h]
          simp only [ConcreteCategory.hom_ofHom]
          erw [LinearMap.toSpanSingleton_apply, one_smul] })
    (fun {N₁ N₂} g ↦ by
      ext f
      rfl)

/-- Natural isomorphism between `coyoneda.obj (Opposite.op B_env)` (where `B_env` is the image of
the rank-1 free `(R ⊗[k] Rᵐᵒᵖ)`-module) and the underlying-set forgetful functor
`BimodCat k R ⥤ Type u`. -/
private noncomputable def envelopingFreeCoyonedaIso
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    coyoneda.obj (Opposite.op ((bimodEquivEnvelopingMod k R).inverse.obj
        (ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ)))) ≅
      BimodCat.toBimodFunctor ⋙ Bimod.forget (algAsMon k R) ⋙ forget (ModuleCat.{u} k) :=
  let M := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ)
  let adj := (bimodEquivEnvelopingMod k R).symm.toAdjunction
  let iso1 : coyoneda.obj (Opposite.op ((bimodEquivEnvelopingMod k R).inverse.obj M)) ≅
      BimodCat.forgetToEnvelopingMod k R ⋙ coyoneda.obj (Opposite.op M) :=
    NatIso.ofComponents
      (fun N ↦ (adj.homEquiv M N).toIso)
      (fun {N₁ N₂} g ↦ by
        ext f
        exact adj.homEquiv_naturality_right f g)
  let iso2 : coyoneda.obj (Opposite.op M) ≅ forget (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) :=
    NatIso.ofComponents
      (fun Y ↦
        ((ModuleCat.homLinearEquiv (S := ℕ)).toEquiv.trans
          (LinearMap.ringLmapEquivSelf (R ⊗[k] Rᵐᵒᵖ) ℕ Y).toEquiv).toIso)
      (fun {Y₁ Y₂} g ↦ by
        ext f
        rfl)
  let iso3 : BimodCat.forgetToEnvelopingMod k R ⋙ forget (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)) ≅
      BimodCat.forgetToBaseMod k R ⋙ forget (ModuleCat.{u} k) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let iso4 : BimodCat.forgetToBaseMod k R ⋙ forget (ModuleCat.{u} k) ≅
      BimodCat.toBimodFunctor ⋙ Bimod.forget (algAsMon k R) ⋙ forget (ModuleCat.{u} k) :=
    Functor.isoWhiskerRight (BimodCat.forgetToBaseModIso k R) (forget (ModuleCat.{u} k))
  iso1 ≪≫ Functor.isoWhiskerLeft (BimodCat.forgetToEnvelopingMod k R) iso2 ≪≫ iso3 ≪≫ iso4

/-- Isomorphism in `ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)` between the enveloping module of
`sweedlerCoring k R` and the free rank-1 module `ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ)`. -/
noncomputable def sweedlerCoring_envelopingModIso
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (CoringCat.forgetToEnvelopingMod k R).obj (sweedlerCoring k R) ≅
      ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ) :=
  let M := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ)
  let eCoy : coyoneda.obj (Opposite.op (sweedlerBimod k R)) ≅
      coyoneda.obj (Opposite.op ((bimodEquivEnvelopingMod k R).inverse.obj M)) :=
    sweedlerCoyonedaIso k R ≪≫ (envelopingFreeCoyonedaIso k R).symm
  let eBimod : sweedlerBimod k R ≅ (bimodEquivEnvelopingMod k R).inverse.obj M :=
    (Coyoneda.fullyFaithful.preimageIso eCoy).unop.symm
  (BimodCat.forgetToEnvelopingMod k R).mapIso eBimod ≪≫
    (bimodEquivEnvelopingMod k R).counitIso.app M

theorem sweedlerCoring_isFree (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Module.Free (R ⊗[k] Rᵐᵒᵖ)
      ((CoringCat.forgetToEnvelopingMod k R).obj (sweedlerCoring k R)) :=
  Module.Free.of_equiv (sweedlerCoring_envelopingModIso k R).symm.toLinearEquiv

theorem sweedlerCoring_isFlat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    Module.IsFlat (R ⊗[k] Rᵐᵒᵖ)
      ((CoringCat.forgetToEnvelopingMod k R).obj (sweedlerCoring k R)) :=
  let _ := sweedlerCoring_isFree k R
  Module.Free.isFlat

/-- The canonical Sweedler coring viewed as an object of `BimoduleFlatCoringCat k R`. -/
noncomputable def sweedlerBimoduleFlatCoring (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    BimoduleFlatCoringCat k R :=
  BimoduleFlatCoringCat.mk (sweedlerCoring k R) (sweedlerCoring_isFlat k R)

theorem sweedlerCoring_nontrivial (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    [Nontrivial R] :
    Nontrivial ((CoringCat.forgetToEnvelopingMod k R).obj (sweedlerCoring k R)) := by
  let mulOp : (R ⊗[k] Rᵐᵒᵖ) →ₗ[k] R :=
    TensorProduct.lift (LinearMap.mk₂ k (fun a (b : Rᵐᵒᵖ) ↦ a * b.unop)
      (fun a₁ a₂ b ↦ add_mul a₁ a₂ b.unop) (fun c a b ↦ smul_mul_assoc c a b.unop)
      (fun a b₁ b₂ ↦ mul_add a b₁.unop b₂.unop) (fun c a b ↦ mul_smul_comm c a b.unop))
  have hne : (1 : R ⊗[k] Rᵐᵒᵖ) ≠ 0 := by
    intro h
    have hmul := congrArg mulOp h
    change mulOp ((1 : R) ⊗ₜ[k] (1 : Rᵐᵒᵖ)) = mulOp 0 at hmul
    simp only [mulOp, TensorProduct.lift.tmul, LinearMap.mk₂_apply, unop_one, mul_one,
      map_zero] at hmul
    exact one_ne_zero hmul
  have _ : Nontrivial (R ⊗[k] Rᵐᵒᵖ) := ⟨⟨1, 0, hne⟩⟩
  exact (sweedlerCoring_envelopingModIso k R).toLinearEquiv.toEquiv.nontrivial

theorem bimoduleFlatCoringCat_nontrivial (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    [Nontrivial R] :
    Nontrivial (BimoduleFlatCoringCat k R) := by
  refine ⟨⟨zeroBimoduleFlatCoring k R, sweedlerBimoduleFlatCoring k R, fun h ↦ ?_⟩⟩
  have heq : ((BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj
        (zeroBimoduleFlatCoring k R) : Type u) =
      ((BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj
        (sweedlerBimoduleFlatCoring k R) : Type u) :=
    congrArg (fun C ↦ ((BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj C : Type u)) h
  have hsub0 : Subsingleton
      ((BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj (zeroBimoduleFlatCoring k R)) :=
    zeroCoring_subsingleton k R
  have hsub : Subsingleton
      ((BimoduleFlatCoringCat.forgetToEnvelopingMod k R).obj (sweedlerBimoduleFlatCoring k R)) :=
    heq ▸ hsub0
  have hnt := sweedlerCoring_nontrivial k R
  exact @false_of_nontrivial_of_subsingleton _ hnt hsub

theorem sweedlerCoring_isCardinalPresentable (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} (sweedlerCoring k R) alephOne.{u} := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  rw [(corings_locally_presentable_theorem k R).2 (sweedlerCoring k R)]
  have hself : IsCardinalPresentable.{u}
      (ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (R ⊗[k] Rᵐᵒᵖ)) alephOne.{u} :=
    (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ alephOne.{u}).mpr
      (Module.isCardinalPresentable_self
        (Cardinal.one_lt_aleph0.trans aleph0_lt_alephOne))
  exact isCardinalPresentable_of_iso (sweedlerCoring_envelopingModIso k R).symm alephOne.{u}

theorem sweedlerBimoduleFlatCoring_isCardinalPresentable
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} (sweedlerBimoduleFlatCoring k R) alephOne.{u} := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  rw [(bimodule_flat_corings_accessible_theorem k R).2 (sweedlerBimoduleFlatCoring k R)]
  exact ((corings_locally_presentable_theorem k R).2 (sweedlerCoring k R)).mp
    (sweedlerCoring_isCardinalPresentable k R)

end SweedlerCoring

/-! ### 4. Non-Degenerate Noncommutative Witness -/

section Witnesses

private theorem card_tensorProduct_lt_of_lt {k : Type} [CommRing k]
    {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {κ : Cardinal.{0}} (hreg : κ.IsRegular) (hZ : #ℤ < κ)
    (hA : #A < κ) (hB : #B < κ) :
    #(A ⊗[k] B) < κ := by
  have hAB : #(A × B) < κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hreg.aleph0_le hA hB
  have hfin : #((A × B) →₀ ℤ) < κ :=
    Cardinal.mk_finsupp_lt_of_isRegular hreg hAB hZ
  let f : ((A × B) →₀ ℤ) →ₗ[ℤ] (A ⊗[k] B) :=
    Finsupp.linearCombination ℤ (fun p : A × B ↦ p.1 ⊗ₜ[k] p.2)
  have hf : Function.Surjective f := by
    intro x
    rw [← LinearMap.mem_range, Finsupp.range_linearCombination]
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact Submodule.subset_span ⟨(a, b), rfl⟩
    | add x₁ x₂ hx₁ hx₂ => exact Submodule.add_mem _ hx₁ hx₂
  exact (Cardinal.mk_le_of_surjective hf).trans_lt hfin

private theorem corings_nontrivial_witness_of_countable (R : Type) [Ring R] [Nontrivial R]
    [Countable R] :
    let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
    IsCardinalLocallyPresentable.{0} (CoringCat ℤ R) alephOne.{0} ∧
      IsCardinalPresentable.{0} (CoringCat.reg ℤ R) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (BimoduleFlatCoringCat ℤ R) alephOne.{0} ∧
      Nontrivial (BimoduleFlatCoringCat ℤ R) ∧
      zeroBimoduleFlatCoring ℤ R ≠ sweedlerBimoduleFlatCoring ℤ R ∧
      Nontrivial ((BimoduleFlatCoringCat.forgetToEnvelopingMod ℤ R).obj
        (sweedlerBimoduleFlatCoring ℤ R)) ∧
      IsCardinalPresentable.{0} (sweedlerBimoduleFlatCoring ℤ R) alephOne.{0} := by
  have _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
  have hZ_lt : #ℤ < alephOne.{0} := Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne
  have hR_lt : #R < alephOne.{0} := Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne
  have hRop_lt : #Rᵐᵒᵖ < alephOne.{0} := by
    rw [← Cardinal.mk_congr MulOpposite.opEquiv]
    exact hR_lt
  have hEnv_lt : #(R ⊗[ℤ] Rᵐᵒᵖ) < alephOne.{0} :=
    card_tensorProduct_lt_of_lt Fact.out hZ_lt hR_lt hRop_lt
  have hcor := corings_locally_presentable_theorem ℤ R
  have hreg_mod : IsCardinalPresentable.{0}
      ((CoringCat.forgetToEnvelopingMod ℤ R).obj (CoringCat.reg ℤ R)) alephOne.{0} :=
    (ModuleCat.isCardinalPresentable_iff_card_lt _ alephOne.{0} hEnv_lt).mpr (by
      let eBase : (BimodCat.forgetToBaseMod ℤ R).obj (𝟙_ (BimodCat ℤ R)) ≅ ModuleCat.of ℤ R :=
        (BimodCat.forgetToBaseModIso ℤ R).app (𝟙_ (BimodCat ℤ R))
      have hmk : #((CoringCat.forgetToEnvelopingMod ℤ R).obj (CoringCat.reg ℤ R)) = #R :=
        Cardinal.mk_congr eBase.toLinearEquiv.toEquiv
      exact hmk ▸ hR_lt)
  have hreg : IsCardinalPresentable.{0} (CoringCat.reg ℤ R) alephOne.{0} :=
    (hcor.2 (CoringCat.reg ℤ R)).mpr hreg_mod
  have hflat := bimodule_flat_corings_accessible_theorem ℤ R
  have hnt_flat := bimoduleFlatCoringCat_nontrivial ℤ R
  have hne : zeroBimoduleFlatCoring ℤ R ≠ sweedlerBimoduleFlatCoring ℤ R := fun h ↦ by
    have heq : ((BimoduleFlatCoringCat.forgetToEnvelopingMod ℤ R).obj
          (zeroBimoduleFlatCoring ℤ R) : Type 0) =
        ((BimoduleFlatCoringCat.forgetToEnvelopingMod ℤ R).obj
          (sweedlerBimoduleFlatCoring ℤ R) : Type 0) :=
      congrArg (fun C ↦ ((BimoduleFlatCoringCat.forgetToEnvelopingMod ℤ R).obj C : Type 0)) h
    have hsub0 : Subsingleton
        ((BimoduleFlatCoringCat.forgetToEnvelopingMod ℤ R).obj (zeroBimoduleFlatCoring ℤ R)) :=
      zeroCoring_subsingleton ℤ R
    have hsub : Subsingleton
        ((BimoduleFlatCoringCat.forgetToEnvelopingMod ℤ R).obj
          (sweedlerBimoduleFlatCoring ℤ R)) :=
      heq ▸ hsub0
    have hnt := sweedlerCoring_nontrivial ℤ R
    exact @false_of_nontrivial_of_subsingleton _ hnt hsub
  exact ⟨hcor.1, hreg, hflat.1, hnt_flat, hne,
    sweedlerCoring_nontrivial ℤ R, sweedlerBimoduleFlatCoring_isCardinalPresentable ℤ R⟩

/-- Non-degenerate noncommutative `[Nontrivial]` witness over `k = ℤ`,
`R = Matrix (Fin 2) (Fin 2) ℤ`, instantiating `corings_locally_presentable_theorem` (Theorem 5.2),
`bimodule_flat_corings_accessible_theorem` (Theorem 6.1), `CoringCat.reg ℤ R`, `zeroCoring`, and
`sweedlerBimoduleFlatCoring ℤ R`. -/
theorem corings_nontrivial_witness :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
    (∃ a b : R, a * b ≠ b * a) ∧
      Nontrivial R ∧
      IsCardinalLocallyPresentable.{0} (CoringCat ℤ R) alephOne.{0} ∧
      IsCardinalPresentable.{0} (CoringCat.reg ℤ R) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (BimoduleFlatCoringCat ℤ R) alephOne.{0} ∧
      Nontrivial (BimoduleFlatCoringCat ℤ R) ∧
      zeroBimoduleFlatCoring ℤ R ≠ sweedlerBimoduleFlatCoring ℤ R ∧
      Nontrivial ((BimoduleFlatCoringCat.forgetToEnvelopingMod ℤ R).obj
        (sweedlerBimoduleFlatCoring ℤ R)) ∧
      IsCardinalPresentable.{0} (sweedlerBimoduleFlatCoring ℤ R) alephOne.{0} := by
  have hnoncomm : ∃ a b : Matrix (Fin 2) (Fin 2) ℤ, a * b ≠ b * a := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    simp only [Matrix.single_apply, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
      and_true, true_and, mul_one, mul_zero, add_zero, zero_add] at h00
    omega
  have hntR : Nontrivial (Matrix (Fin 2) (Fin 2) ℤ) := ⟨⟨1, 0, fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    simp only [Matrix.one_apply_eq, Matrix.zero_apply, one_ne_zero] at h00⟩⟩
  have _ : Countable (Matrix (Fin 2) (Fin 2) ℤ) :=
    Countable.of_equiv (Fin 2 → Fin 2 → ℤ)
      (Matrix.of : (Fin 2 → Fin 2 → ℤ) ≃ Matrix (Fin 2) (Fin 2) ℤ)
  exact ⟨hnoncomm, hntR, corings_nontrivial_witness_of_countable (Matrix (Fin 2) (Fin 2) ℤ)⟩

end Witnesses

end Papers.arxiv_2401_02928
