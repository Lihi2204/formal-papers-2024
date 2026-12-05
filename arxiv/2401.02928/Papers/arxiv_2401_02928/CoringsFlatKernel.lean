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
public import PaperLib.RingTheory.Coherent.CardinalPresentability
public import Papers.arxiv_2401_02928.CoringDefs
public import Papers.arxiv_2401_02928.Corings
public import Papers.arxiv_2401_02928.Preliminaries
public import Papers.arxiv_2401_02928.SurjectiveCorings

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Ring.Opposite
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Corings with Flat Kernel (Section 7, Part 2)

Formalizes the second half of Section 7 (*Corings with Flat Kernel*) of Leonid Positselski's
*The categories of corings and coalgebras over a ring are locally countably presentable*
(`arXiv:2401.02928`):

1. **Corings with flat kernel** (Theorem 7.3(b)): `isFlatKernelCoringProp`, `FlatKernelCoringCat`,
   `counitKernelFunctor`, `counitKernelFunctor_preservesColimitsOfShape`,
   `counitKernelFunctor_preservesPresentable`, `corings_with_flat_kernel_accessible_theorem`,
   and `flatKernelCorings_isCardinalPresentable_iff_module`.
2. **Non-degenerate noncommutative witness**: `matrixTwoInt_enveloping_isLeftCountablyNoetherian`,
   `regSurjectiveCoring`, `regFlatKernelCoring`, `sweedlerCoring_epi_counit`,
   `sweedlerCoring_isFlat_ker`, `sweedlerSurjectiveCoring`, `sweedlerFlatKernelCoring`,
   `reg_ne_sweedler_coring`, and `coringsFlatKernel_nontrivial_witness` over `k = ℤ` and
   `R = Matrix (Fin 2) (Fin 2) ℤ`.

## Source correspondence

Corresponds to `coalgebras-corings.tex`, Section 7
(`arXiv:2401.02928`):
- `\label{corings-with-flat-kernel-accessible-theorem}` (Theorem 7.3(b)):
  `corings_with_flat_kernel_accessible_theorem`.

All results use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_02928

open CategoryTheory CategoryTheory.Limits MonoidalCategory MulOpposite
open scoped Cardinal ComonObj MonObj TensorProduct

universe u

/-! ### 1. Corings with Flat Kernel (Theorem 7.3(b)) -/

section FlatKernelCorings

/-- The object property on `CoringCat k R` selecting corings with surjective counit whose kernel
is flat over `R ⊗[k] Rᵐᵒᵖ`. -/
@[expose]
def isFlatKernelCoringProp (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    ObjectProperty (CoringCat k R) :=
  fun C ↦
    isSurjectiveCoringProp k R C ∧
      Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C).hom)

/-- Definitional expansion of `isFlatKernelCoringProp`. -/
theorem isFlatKernelCoringProp_def (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    isFlatKernelCoringProp k R = fun C : CoringCat k R ↦
      isSurjectiveCoringProp k R C ∧
        Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C).hom) := rfl

/-- Logical characterization of `isFlatKernelCoringProp`. -/
@[simp, grind =]
theorem isFlatKernelCoringProp_iff (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (C : CoringCat k R) :
    isFlatKernelCoringProp k R C ↔
      isSurjectiveCoringProp k R C ∧
        Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C).hom) := Iff.rfl

instance instIsClosedUnderIsomorphismsIsFlatKernelCoringProp
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    (isFlatKernelCoringProp k R).IsClosedUnderIsomorphisms where
  of_iso {C D} e hC := by
    rw [isFlatKernelCoringProp_iff] at hC ⊢
    refine ⟨(isSurjectiveCoringProp k R).prop_of_iso e hC.1, ?_⟩
    let F := CoringCat.forgetToEnvelopingMod k R
    let eM : F.obj C ≃ₗ[R ⊗[k] Rᵐᵒᵖ] F.obj D := (F.mapIso e).toLinearEquiv
    have hn : ∀ z : F.obj D, (CoringCat.counitEnvHom C).hom ((F.map e.inv).hom z) =
        (CoringCat.counitEnvHom D).hom z := fun z ↦
      congrArg (fun φ : F.obj D ⟶ _ ↦ φ z) (CoringCat.counitEnvHom_naturality e.inv)
    let eK : LinearMap.ker (CoringCat.counitEnvHom C).hom ≃ₗ[R ⊗[k] Rᵐᵒᵖ]
        LinearMap.ker (CoringCat.counitEnvHom D).hom :=
      { toFun := fun x ↦ ⟨eM x.1, by
          rw [LinearMap.mem_ker, ← hn (eM x.1),
            show (F.map e.inv).hom (eM x.1) = x.1 from eM.left_inv x.1,
            LinearMap.mem_ker.mp x.2]⟩
        invFun := fun y ↦ ⟨eM.symm y.1, by
          rw [LinearMap.mem_ker]; exact (hn y.1).trans (LinearMap.mem_ker.mp y.2)⟩
        left_inv := fun x ↦ Subtype.ext (eM.left_inv x.1)
        right_inv := fun y ↦ Subtype.ext (eM.right_inv y.1)
        map_add' := fun _ _ ↦ Subtype.ext (eM.map_add _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (eM.map_smul _ _) }
    exact (ModuleCat.isFlat_iff (R ⊗[k] Rᵐᵒᵖ) _).mp
      ((ModuleCat.isFlat (R ⊗[k] Rᵐᵒᵖ)).prop_of_iso eK.toModuleIso hC.2)

/-- The full subcategory $R_k\mathsf{-Corings}_{\mathrm{obifl}}$ of `R`-corings over `k` with
surjective counit and `(R ⊗[k] Rᵐᵒᵖ)`-flat counit kernel. -/
abbrev FlatKernelCoringCat (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :=
  (isFlatKernelCoringProp k R).FullSubcategory

namespace FlatKernelCoringCat

section
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- Construct an object of `FlatKernelCoringCat k R`. -/
@[expose]
def mk (C : CoringCat k R) (hsurj : Epi (CoringCat.counitEnvHom C))
    (hflat : Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C).hom)) :
    FlatKernelCoringCat k R :=
  ⟨C, (isFlatKernelCoringProp_iff k R C).mpr ⟨hsurj, hflat⟩⟩

theorem mk_def (C : CoringCat k R) (hsurj : Epi (CoringCat.counitEnvHom C))
    (hflat : Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C).hom)) :
    FlatKernelCoringCat.mk C hsurj hflat =
      ⟨C, (isFlatKernelCoringProp_iff k R C).mpr ⟨hsurj, hflat⟩⟩ := rfl

@[simp]
theorem mk_obj (C : CoringCat k R) (hsurj : Epi (CoringCat.counitEnvHom C))
    (hflat : Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C).hom)) :
    (FlatKernelCoringCat.mk C hsurj hflat).obj = C := rfl

/-- Every object of `FlatKernelCoringCat k R` has an epimorphic counit. -/
theorem epi_counit (C : FlatKernelCoringCat k R) : Epi (CoringCat.counitEnvHom C.obj) :=
  ((isFlatKernelCoringProp_iff k R C.obj).mp C.property).1

/-- Every object of `FlatKernelCoringCat k R` has a surjective counit. -/
theorem surjective_counit (C : FlatKernelCoringCat k R) :
    Function.Surjective (CoringCat.counitEnvHom C.obj) :=
  let _ := C.epi_counit
  (ModuleCat.epi_iff_surjective _).mp inferInstance

/-- Every object of `FlatKernelCoringCat k R` has an `(R ⊗[k] Rᵐᵒᵖ)`-flat counit kernel. -/
theorem isFlat_ker (C : FlatKernelCoringCat k R) :
    Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C.obj).hom) :=
  ((isFlatKernelCoringProp_iff k R C.obj).mp C.property).2

end

variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]

/-- The full inclusion functor
$R_k\mathsf{-Corings}_{\mathrm{obifl}} \hookrightarrow R_k\mathsf{-Corings}_{\mathsf{sur}}$. -/
@[expose]
noncomputable def forgetToSurjectiveCoring : FlatKernelCoringCat k R ⥤ SurjectiveCoringCat k R :=
  ObjectProperty.ιOfLE fun _ h ↦ h.1

theorem forgetToSurjectiveCoring_def :
    forgetToSurjectiveCoring k R = ObjectProperty.ιOfLE fun _ h ↦ h.1 := rfl

@[simp]
theorem forgetToSurjectiveCoring_obj (C : FlatKernelCoringCat k R) :
    (forgetToSurjectiveCoring k R).obj C = ⟨C.obj, C.property.1⟩ := rfl

@[simp]
theorem forgetToSurjectiveCoring_map {C D : FlatKernelCoringCat k R} (f : C ⟶ D) :
    (forgetToSurjectiveCoring k R).map f =
      ObjectProperty.homMk (P := isSurjectiveCoringProp k R) f.hom := rfl

instance : (forgetToSurjectiveCoring k R).Full := ObjectProperty.full_ιOfLE _
instance : (forgetToSurjectiveCoring k R).Faithful := ObjectProperty.faithful_ιOfLE _
instance : (forgetToSurjectiveCoring k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToSurjectiveCoring k R)

/-- The full inclusion functor
$R_k\mathsf{-Corings}_{\mathrm{obifl}} \hookrightarrow R_k\mathsf{-Corings}$. -/
@[expose]
noncomputable def forgetToCoring : FlatKernelCoringCat k R ⥤ CoringCat k R :=
  (isFlatKernelCoringProp k R).ι

theorem forgetToCoring_def : forgetToCoring k R = (isFlatKernelCoringProp k R).ι := rfl

@[simp]
theorem forgetToCoring_obj (C : FlatKernelCoringCat k R) :
    (forgetToCoring k R).obj C = C.obj := rfl

@[simp]
theorem forgetToCoring_map {C D : FlatKernelCoringCat k R} (f : C ⟶ D) :
    (forgetToCoring k R).map f = f.hom := rfl

instance : (forgetToCoring k R).Full := ObjectProperty.full_ι _
instance : (forgetToCoring k R).Faithful := ObjectProperty.faithful_ι _
instance : (forgetToCoring k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_of_full_and_faithful (forgetToCoring k R)

/-- The forgetful functor
$R_k\mathsf{-Corings}_{\mathrm{obifl}} \to (R \otimes_k R^{\mathrm{op}})\mathsf{-Mod}$. -/
@[expose]
noncomputable def forgetToEnvelopingMod :
    FlatKernelCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
  forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R

theorem forgetToEnvelopingMod_def :
    forgetToEnvelopingMod k R = forgetToCoring k R ⋙ CoringCat.forgetToEnvelopingMod k R := rfl

@[simp]
theorem forgetToEnvelopingMod_obj (C : FlatKernelCoringCat k R) :
    (forgetToEnvelopingMod k R).obj C = (CoringCat.forgetToEnvelopingMod k R).obj C.obj := rfl

@[simp]
theorem forgetToEnvelopingMod_map {C D : FlatKernelCoringCat k R} (f : C ⟶ D) :
    (forgetToEnvelopingMod k R).map f = (CoringCat.forgetToEnvelopingMod k R).map f.hom := rfl

instance : (forgetToEnvelopingMod k R).Faithful :=
  Functor.Faithful.comp (forgetToCoring k R) (CoringCat.forgetToEnvelopingMod k R)

instance : (forgetToEnvelopingMod k R).ReflectsIsomorphisms :=
  reflectsIsomorphisms_comp (forgetToCoring k R) (CoringCat.forgetToEnvelopingMod k R)

end FlatKernelCoringCat

/-- The counit kernel functor `SurjectiveCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)` sending
`C` to `LinearMap.ker (CoringCat.counitEnvHom C.obj).hom`. -/
noncomputable def counitKernelFunctor (k R : Type u) [CommRing k] [Ring R] [Algebra k R] :
    SurjectiveCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) where
  obj C := ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C.obj).hom)
  map {C D} f :=
    ModuleCat.ofHom
      { toFun := fun x ↦ ⟨((CoringCat.forgetToEnvelopingMod k R).map f.hom) x.1, by
          rw [LinearMap.mem_ker]
          have hn := congrArg (fun φ ↦ φ x.1) (CoringCat.counitEnvHom_naturality f.hom)
          change (CoringCat.counitEnvHom D.obj).hom
            (((CoringCat.forgetToEnvelopingMod k R).map f.hom) x.1) =
            (CoringCat.counitEnvHom C.obj).hom x.1 at hn
          rw [hn, LinearMap.mem_ker.mp x.2]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  map_id _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨x, _⟩
    exact Subtype.ext (by
      change ((CoringCat.forgetToEnvelopingMod k R).map (𝟙 _)) x = x
      rw [CategoryTheory.Functor.map_id]; rfl)
  map_comp _ _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨x, _⟩
    exact Subtype.ext (by
      change ((CoringCat.forgetToEnvelopingMod k R).map (_ ≫ _)) x =
        ((CoringCat.forgetToEnvelopingMod k R).map _)
          (((CoringCat.forgetToEnvelopingMod k R).map _) x)
      rw [CategoryTheory.Functor.map_comp]; rfl)

/-- `counitKernelFunctor k R` preserves filtered colimits of any small filtered shape `J`. -/
theorem counitKernelFunctor_preservesColimitsOfShape (k R : Type u) [CommRing k] [Ring R]
    [Algebra k R] (J : Type u) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (counitKernelFunctor k R) := by
  have _ : Nonempty J := IsFiltered.nonempty
  have hcol := surjectiveCorings_hasColimitsOfShape k R J
  have _ := hcol.1; have _ := hcol.2.2
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
  let F := SurjectiveCoringCat.forgetToEnvelopingMod k R
  have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  have hcFT : IsColimit ((F ⋙ forget (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ))).mapCocone c) :=
    isColimitOfPreserves (forget (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ))) hcF
  refine ⟨isColimitOfReflects (forget (ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ))) ?_⟩
  refine Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ ?_) (fun i x y hxy ↦ ?_)
  · obtain ⟨i, xi, hxi⟩ := Types.jointly_surjective_of_isColimit hcFT x.1
    let xi' : (CoringCat.forgetToEnvelopingMod k R).obj (D.obj i).obj := xi
    have hxiKer : xi' ∈ LinearMap.ker (CoringCat.counitEnvHom (D.obj i).obj).hom := by
      rw [LinearMap.mem_ker]
      have hn := congrArg (fun φ ↦ φ xi') (CoringCat.counitEnvHom_naturality (c.ι.app i).hom)
      change (CoringCat.counitEnvHom c.pt.obj).hom ((F.map (c.ι.app i)) xi') =
        (CoringCat.counitEnvHom (D.obj i).obj).hom xi' at hn
      have hxi' : (F.map (c.ι.app i)) xi' = x.1 := hxi
      rw [← hn, hxi', LinearMap.mem_ker.mp x.2]
    exact ⟨i, ⟨xi', hxiKer⟩, Subtype.ext hxi.symm⟩
  · have hxy' : ((F ⋙ forget _).map (c.ι.app i)) x.1 = ((F ⋙ forget _).map (c.ι.app i)) y.1 :=
      congrArg Subtype.val hxy
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcFT x.1 y.1).mp hxy'
    exact ⟨k, f, Subtype.ext hf⟩

/-- When `R ⊗[k] Rᵐᵒᵖ` is left countably Noetherian, `counitKernelFunctor k R` sends
`ℵ₁`-presentable objects to `ℵ₁`-presentable objects. -/
theorem counitKernelFunctor_preservesPresentable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (hS : IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ)) (C : SurjectiveCoringCat k R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalPresentable.{u} C alephOne.{u} →
      IsCardinalPresentable.{u} ((counitKernelFunctor k R).obj C) alephOne.{u} := by
  dsimp only; intro hC
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hModPres : Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
      ((SurjectiveCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} :=
    (surjectiveCorings_isCardinalPresentable_iff_module k R hS C).1.mp hC
  rcases Module.isCardinalGenerated_iff_exists_surjective_finsupp.mp
    hModPres.isCardinalGenerated with ⟨A, hA, p, hp⟩
  let S := R ⊗[k] Rᵐᵒᵖ
  have hPgen : Module.IsCardinalGenerated S (A →₀ S) alephOne.{u} :=
    Module.isCardinalGenerated_finsupp hA
  have hRenv : Module.IsCardinalPresentable S
      ((CoringCat.forgetToEnvelopingMod k R).obj (CoringCat.reg k R)) alephOne.{u} :=
    (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ alephOne.{u}).mp
      (regCoringEnvelopingMod_isCardinalPresentable k R hS)
  let q : (A →₀ S) →ₗ[S] (CoringCat.forgetToEnvelopingMod k R).obj (CoringCat.reg k R) :=
    (CoringCat.counitEnvHom C.obj).hom.comp p
  have hkerq : Module.IsCardinalGenerated S (LinearMap.ker q) alephOne.{u} :=
    hRenv.ker_isCardinalGenerated Fact.out hPgen q (C.surjective_counit.comp hp)
  let π : LinearMap.ker q →ₗ[S] LinearMap.ker (CoringCat.counitEnvHom C.obj).hom :=
    { toFun := fun a ↦ ⟨p a.1, a.2⟩
      map_add' := fun a b ↦ Subtype.ext (map_add p a.1 b.1)
      map_smul' := fun r a ↦ Subtype.ext (map_smul p r a.1) }
  have hπ : Function.Surjective π := fun ⟨x, hx⟩ ↦ by
    obtain ⟨a, rfl⟩ := hp x; exact ⟨⟨a, hx⟩, rfl⟩
  have hkerPres : Module.IsCardinalPresentable S
      (LinearMap.ker (CoringCat.counitEnvHom C.obj).hom) alephOne.{u} :=
    hS.isCardinalGenerated_iff_isCardinalPresentable.mp (hkerq.of_surjective π hπ)
  exact (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable
    ((counitKernelFunctor k R).obj C) alephOne.{u}).mpr hkerPres

/-- **Theorem 7.3(b)** (`\label{corings-with-flat-kernel-accessible-theorem}`): Suppose
`R ⊗[k] Rᵐᵒᵖ` is left countably Noetherian. Then the category `FlatKernelCoringCat k R` of
`R`-corings over `k` with surjective counit and `(R ⊗[k] Rᵐᵒᵖ)`-flat kernel is
`ℵ₁`-accessible, and an object `C : FlatKernelCoringCat k R` is `ℵ₁`-presentable iff
`(FlatKernelCoringCat.forgetToEnvelopingMod k R).obj C` is `ℵ₁`-presentable in
`ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ)`. -/
theorem corings_with_flat_kernel_accessible_theorem
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (hS : IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ)) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    IsCardinalAccessibleCategory.{u} (FlatKernelCoringCat k R) alephOne.{u} ∧
      ∀ C : FlatKernelCoringCat k R,
        IsCardinalPresentable.{u} C alephOne.{u} ↔
          IsCardinalPresentable.{u}
            ((FlatKernelCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  let F₁ : SurjectiveCoringCat k R ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) := counitKernelFunctor k R
  let F₂ : FlatModuleCat (R ⊗[k] Rᵐᵒᵖ) ⥤ ModuleCat.{u} (R ⊗[k] Rᵐᵒᵖ) :=
    (ModuleCat.isFlat (R ⊗[k] Rᵐᵒᵖ)).ι
  have hsurj := corings_with_surjective_counit_accessible_theorem k R hS
  have hflat := flat_modules_accessible (R ⊗[k] Rᵐᵒᵖ) alephOne.{u}
  have _ := hsurj.1; have _ := hflat.1
  have _ := ModuleCat.isCardinalLocallyPresentable (R ⊗[k] Rᵐᵒᵖ) alephOne.{u}
  have hord := ordToType_isChain Cardinal.aleph0.{u} le_rfl
  have _ : IsFiltered Cardinal.aleph0.{u}.ord.ToType := hord.2.2.2.1
  have _ : Nonempty Cardinal.aleph0.{u}.ord.ToType := hord.2.1
  have _ := (surjectiveCorings_hasColimitsOfShape k R Cardinal.aleph0.{u}.ord.ToType).1
  have _ := counitKernelFunctor_preservesColimitsOfShape k R Cardinal.aleph0.{u}.ord.ToType
  have _ : F₁.IsCardinalAccessible alephOne.{u} :=
    ⟨fun {J} _ _ ↦
      let _ : IsFiltered J := isFiltered_of_isCardinalFiltered J alephOne.{u}
      counitKernelFunctor_preservesColimitsOfShape k R J⟩
  have hF₁_pres : ∀ S : SurjectiveCoringCat k R,
      IsCardinalPresentable.{u} S alephOne.{u} →
        IsCardinalPresentable.{u} (F₁.obj S) alephOne.{u} :=
    counitKernelFunctor_preservesPresentable k R hS
  have hF₂_pres : ∀ S : FlatModuleCat (R ⊗[k] Rᵐᵒᵖ),
      IsCardinalPresentable.{u} S alephOne.{u} →
        IsCardinalPresentable.{u} (F₂.obj S) alephOne.{u} :=
    fun S hF ↦ (hflat.2 S).mp hF
  have hpb := pseudopullback_theorem F₁ F₂ hF₁_pres hF₂_pres le_rfl aleph0_lt_alephOne
  let P₁ : ObjectProperty (SurjectiveCoringCat k R) :=
    fun C ↦ Module.IsFlat (R ⊗[k] Rᵐᵒᵖ) (LinearMap.ker (CoringCat.counitEnvHom C.obj).hom)
  let e₁ : CategoricalPullback F₁ F₂ ≌ P₁.FullSubcategory :=
    categoricalPullbackFullSubcategoryEquivOfIff F₁ (ModuleCat.isFlat (R ⊗[k] Rᵐᵒᵖ)) P₁
      fun C ↦ (ModuleCat.isFlat_iff (R ⊗[k] Rᵐᵒᵖ) (F₁.obj C)).symm
  let e₂ : P₁.FullSubcategory ≌ FlatKernelCoringCat k R :=
    { functor := { obj := fun C ↦ ⟨C.obj.obj, ⟨C.obj.property, C.property⟩⟩
                   map := fun f ↦ ObjectProperty.homMk f.hom.hom }
      inverse := { obj := fun C ↦ ⟨⟨C.obj, C.property.1⟩, C.property.2⟩
                   map := fun f ↦ ObjectProperty.homMk (ObjectProperty.homMk f.hom) }
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
        apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext; simp
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by
        apply ObjectProperty.hom_ext; simp
      functor_unitIso_comp := fun _ ↦ by apply ObjectProperty.hom_ext; simp }
  let e : CategoricalPullback F₁ F₂ ≌ FlatKernelCoringCat k R := e₁.trans e₂
  have _ := hpb.1
  refine ⟨e.isCardinalAccessibleCategory alephOne.{u}, fun C ↦ ?_⟩
  let X : CategoricalPullback F₁ F₂ := e.inverse.obj C
  have hpbX := (isCardinalPresentable_iff_of_isEquivalence C alephOne.{u} e.inverse).symm.trans
    (hpb.2 X)
  have hXfst : X.fst = (FlatKernelCoringCat.forgetToSurjectiveCoring k R).obj C := rfl
  have hXsnd : X.snd.obj = F₁.obj ((FlatKernelCoringCat.forgetToSurjectiveCoring k R).obj C) := rfl
  have hfst : IsCardinalPresentable.{u} X.fst alephOne.{u} ↔
      IsCardinalPresentable.{u} ((FlatKernelCoringCat.forgetToEnvelopingMod k R).obj C)
        alephOne.{u} := by
    rw [hXfst]; exact hsurj.2 ((FlatKernelCoringCat.forgetToSurjectiveCoring k R).obj C)
  have hsnd_imp : IsCardinalPresentable.{u} X.fst alephOne.{u} →
      IsCardinalPresentable.{u} X.snd alephOne.{u} := fun h ↦ by
    have hF1 := hF₁_pres ((FlatKernelCoringCat.forgetToSurjectiveCoring k R).obj C) (hXfst ▸ h)
    rwa [hflat.2 X.snd, hXsnd]
  exact hpbX.trans ⟨fun h ↦ hfst.mp h.1, fun h ↦ ⟨hfst.mpr h, hsnd_imp (hfst.mpr h)⟩⟩

/-- Algebraic characterizations of `ℵ₁`-presentable corings with flat kernel when `R ⊗[k] Rᵐᵒᵖ`
is left countably Noetherian. -/
theorem flatKernelCorings_isCardinalPresentable_iff_module
    (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
    (hS : IsLeftCountablyNoetherianRing (R ⊗[k] Rᵐᵒᵖ))
    (C : FlatKernelCoringCat k R) :
    let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
    (IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((FlatKernelCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u}) ∧
      (IsCardinalPresentable.{u} C alephOne.{u} ↔
        Module.IsCardinalGenerated (R ⊗[k] Rᵐᵒᵖ)
          ((FlatKernelCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u}) := by
  let _ : Fact alephOne.{u}.IsRegular := fact_isRegular_alephOne
  have hpres : IsCardinalPresentable.{u} C alephOne.{u} ↔
      Module.IsCardinalPresentable (R ⊗[k] Rᵐᵒᵖ)
        ((FlatKernelCoringCat.forgetToEnvelopingMod k R).obj C) alephOne.{u} :=
    ((corings_with_flat_kernel_accessible_theorem k R hS).2 C).trans
      (ModuleCat.isCardinalPresentable_iff_moduleIsCardinalPresentable _ alephOne.{u})
  exact ⟨hpres, hpres.trans hS.isCardinalGenerated_iff_isCardinalPresentable.symm⟩

end FlatKernelCorings

/-! ### 2. Non-Degenerate Noncommutative Witness -/

section Witnesses

private theorem card_tensor_lt_alephOne {k A B : Type} [CommRing k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (hA : #A < alephOne.{0}) (hB : #B < alephOne.{0}) :
    #(A ⊗[k] B) < alephOne.{0} := by
  have hreg : alephOne.{0}.IsRegular := fact_isRegular_alephOne.out
  have hAB : #(A × B) < alephOne.{0} := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_lt_of_lt hreg.aleph0_le hA hB
  have hfin : #((A × B) →₀ ℤ) < alephOne.{0} := Cardinal.mk_finsupp_lt_of_isRegular hreg hAB
    (Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne)
  let f : ((A × B) →₀ ℤ) →ₗ[ℤ] (A ⊗[k] B) :=
    Finsupp.linearCombination ℤ (fun p : A × B ↦ p.1 ⊗ₜ[k] p.2)
  have hf : Function.Surjective f := fun x ↦ by
    rw [← LinearMap.mem_range, Finsupp.range_linearCombination]
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact Submodule.subset_span ⟨(a, b), rfl⟩
    | add _ _ hx₁ hx₂ => exact Submodule.add_mem _ hx₁ hx₂
  exact (Cardinal.mk_le_of_surjective hf).trans_lt hfin

/-- `Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ` is left countably Noetherian.
-/
theorem matrixTwoInt_enveloping_isLeftCountablyNoetherian :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    IsLeftCountablyNoetherianRing (R ⊗[ℤ] Rᵐᵒᵖ) := by
  let R := Matrix (Fin 2) (Fin 2) ℤ
  have _ : Countable R :=
    Countable.of_equiv (Fin 2 → Fin 2 → ℤ)
      (Matrix.of : (Fin 2 → Fin 2 → ℤ) ≃ Matrix (Fin 2) (Fin 2) ℤ)
  have hR : #R < alephOne.{0} := Cardinal.mk_le_aleph0.trans_lt aleph0_lt_alephOne
  have hRop : #Rᵐᵒᵖ < alephOne.{0} := by rwa [← Cardinal.mk_congr MulOpposite.opEquiv]
  exact (isLeftCountablyNoetherianRing_iff_isCardinalCoherent (R ⊗[ℤ] Rᵐᵒᵖ)).mpr
    (Ring.isCardinalCoherent_of_card_lt fact_isRegular_alephOne.out
      (card_tensor_lt_alephOne hR hRop))

private lemma reg_counit_isIso_witness :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    IsIso (CoringCat.counitEnvHom (CoringCat.reg ℤ R)) :=
  coringDefs_nontrivial_witness.2.2.2.2.2.2.2

/-- The regular coring `CoringCat.reg ℤ (Matrix (Fin 2) (Fin 2) ℤ)` as an object of
`SurjectiveCoringCat`. -/
noncomputable def regSurjectiveCoring :
    SurjectiveCoringCat ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  let _ := reg_counit_isIso_witness
  SurjectiveCoringCat.mk (CoringCat.reg ℤ (Matrix (Fin 2) (Fin 2) ℤ)) inferInstance

/-- The regular coring `CoringCat.reg ℤ (Matrix (Fin 2) (Fin 2) ℤ)` as an object of
`FlatKernelCoringCat`. -/
noncomputable def regFlatKernelCoring :
    FlatKernelCoringCat ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  let R := Matrix (Fin 2) (Fin 2) ℤ
  let _ : IsIso (CoringCat.counitEnvHom (CoringCat.reg ℤ R)) := reg_counit_isIso_witness
  have hinj : Function.Injective (CoringCat.counitEnvHom (CoringCat.reg ℤ R)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let _ : Subsingleton (LinearMap.ker (CoringCat.counitEnvHom (CoringCat.reg ℤ R)).hom) :=
    ⟨fun a b ↦ Subtype.ext (hinj (by rw [LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2]))⟩
  FlatKernelCoringCat.mk (CoringCat.reg ℤ R) inferInstance
    (fun _ _ _ _ _ ↦ ⟨0, 0, 0, LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩)

private lemma sweedler_counit_split_helper {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
    (C : CoringCat k R) :
    ∃ f : C ⟶ CoringCat.reg k R, (BimodCat.toHom f.hom).hom = (BimodCat.toHom ε[C.X]).hom := by
  let _ : Unique (C ⟶ CoringCat.reg k R) := Comon.uniqueHomToTrivial C
  let f : C ⟶ CoringCat.reg k R := default
  refine ⟨f, ?_⟩
  have hc := congrArg (fun φ : C.X ⟶ 𝟙_ (BimodCat k R) ↦ (BimodCat.toHom φ).hom)
    (IsComonHom.hom_counit f.hom)
  have hext : f.hom ≫ ε[(CoringCat.reg k R).X] = f.hom := by
    change (f.hom : C.X ⟶ 𝟙_ (BimodCat k R)) ≫ 𝟙 (𝟙_ (BimodCat k R)) = _
    exact Category.comp_id _
  rwa [hext] at hc

/-- Over `k = ℤ` and `R = Matrix (Fin 2) (Fin 2) ℤ`, the Sweedler coring `sweedlerCoring ℤ R`
has an epimorphic (surjective) counit. -/
theorem sweedlerCoring_epi_counit :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    Epi (CoringCat.counitEnvHom (sweedlerCoring ℤ R)) := by
  let R := Matrix (Fin 2) (Fin 2) ℤ
  let S := R ⊗[ℤ] Rᵐᵒᵖ
  let C := sweedlerCoring ℤ R
  obtain ⟨f, hf⟩ := sweedler_counit_split_helper C
  have _ := reg_counit_isIso_witness
  change Epi (CoringCat.counitEnvHom C)
  rw [← CoringCat.counitEnvHom_naturality f]
  suffices hEpi : Epi ((CoringCat.forgetToEnvelopingMod ℤ R).map f) from inferInstance
  suffices hSurj : Function.Surjective (BimodCat.toHom f.hom).hom by
    have hBase : Function.Surjective ((BimodCat.forgetToBaseMod ℤ R).map f.hom) := by
      let e₁ := (BimodCat.forgetToBaseModIso ℤ R).app C.X
      let e₂ := (BimodCat.forgetToBaseModIso ℤ R).app (CoringCat.reg ℤ R).X
      have hnat : (BimodCat.forgetToBaseMod ℤ R).map f.hom =
          e₁.hom ≫ (BimodCat.toHom f.hom).hom ≫ e₂.inv := by
        have hn := (BimodCat.forgetToBaseModIso ℤ R).hom.naturality f.hom
        change (BimodCat.forgetToBaseMod ℤ R).map f.hom ≫ e₂.hom =
          e₁.hom ≫ (BimodCat.toHom f.hom).hom at hn
        calc (BimodCat.forgetToBaseMod ℤ R).map f.hom
            = (BimodCat.forgetToBaseMod ℤ R).map f.hom ≫ (e₂.hom ≫ e₂.inv) := by
              rw [e₂.hom_inv_id, Category.comp_id]
          _ = ((BimodCat.forgetToBaseMod ℤ R).map f.hom ≫ e₂.hom) ≫ e₂.inv :=
              (Category.assoc _ _ _).symm
          _ = (e₁.hom ≫ (BimodCat.toHom f.hom).hom) ≫ e₂.inv := congrArg (· ≫ e₂.inv) hn
          _ = e₁.hom ≫ (BimodCat.toHom f.hom).hom ≫ e₂.inv := Category.assoc _ _ _
      rw [hnat]
      exact (ModuleCat.epi_iff_surjective e₂.inv |>.mp inferInstance).comp
        (hSurj.comp (ModuleCat.epi_iff_surjective e₁.hom |>.mp inferInstance))
    exact (ModuleCat.epi_iff_surjective _).mpr fun y ↦ hBase y
  rw [hf]
  let eps : C.X.toBimod.X ⟶ ModuleCat.of ℤ R := (BimodCat.toHom ε[C.X]).hom
  let I : AddSubgroup R := eps.hom.range.toAddSubgroup
  let toRL : (algAsMon ℤ R).X → R := fun a ↦ a
  let toRR : (𝟙_ (BimodCat ℤ R)).toBimod.X → R := fun b ↦ b
  have hactL : ∀ (a : (algAsMon ℤ R).X) (b : (𝟙_ (BimodCat ℤ R)).toBimod.X),
      toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actLeft (a ⊗ₜ[ℤ] b)) = toRL a * toRR b := fun _ _ ↦ rfl
  have hactR : ∀ (a : (𝟙_ (BimodCat ℤ R)).toBimod.X) (b : (algAsMon ℤ R).X),
      toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actRight (a ⊗ₜ[ℤ] b)) = toRR a * toRL b := fun _ _ ↦ rfl
  by_contra hnsurj
  have h1_not_mem : (1 : R) ∉ I := by
    rintro ⟨x, hx⟩; apply hnsurj; intro r
    let r' : (algAsMon ℤ R).X := r
    have hL : eps.hom (C.X.toBimod.actLeft (r' ⊗ₜ[ℤ] x)) =
        toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actLeft (r' ⊗ₜ[ℤ] (BimodCat.toHom ε[C.X]).hom x)) :=
      congrArg (fun φ : _ ⟶ (Bimod.regular (algAsMon ℤ R)).X ↦
        φ (r' ⊗ₜ[ℤ] x)) (BimodCat.toHom ε[C.X]).left_act_hom
    rw [hactL] at hL
    have hbx : toRR ((BimodCat.toHom ε[C.X]).hom x) = eps.hom x := rfl
    refine ⟨C.X.toBimod.actLeft (r' ⊗ₜ[ℤ] x), ?_⟩
    let rR : R := r
    change eps.hom (C.X.toBimod.actLeft (r' ⊗ₜ[ℤ] x)) = rR
    rw [hL, hbx, hx, show toRL r' = rR from rfl, mul_one rR]
  have hmul_left : ∀ (a : R) {m : R}, m ∈ I → a * m ∈ I := by
    rintro a m ⟨x, rfl⟩
    let a' : (algAsMon ℤ R).X := a
    have hL : eps.hom (C.X.toBimod.actLeft (a' ⊗ₜ[ℤ] x)) =
        toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actLeft (a' ⊗ₜ[ℤ] (BimodCat.toHom ε[C.X]).hom x)) :=
      congrArg (fun φ : _ ⟶ (Bimod.regular (algAsMon ℤ R)).X ↦
        φ (a' ⊗ₜ[ℤ] x)) (BimodCat.toHom ε[C.X]).left_act_hom
    rw [hactL] at hL
    exact ⟨C.X.toBimod.actLeft (a' ⊗ₜ[ℤ] x), hL⟩
  have hmul_right : ∀ {m : R} (b : R), m ∈ I → m * b ∈ I := by
    rintro m b ⟨x, rfl⟩
    let b' : (algAsMon ℤ R).X := b
    have hR : eps.hom (C.X.toBimod.actRight (x ⊗ₜ[ℤ] b')) =
        toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actRight ((BimodCat.toHom ε[C.X]).hom x ⊗ₜ[ℤ] b')) :=
      congrArg (fun φ : _ ⟶ (Bimod.regular (algAsMon ℤ R)).X ↦
        φ (x ⊗ₜ[ℤ] b')) (BimodCat.toHom ε[C.X]).right_act_hom
    rw [hactR] at hR
    exact ⟨C.X.toBimod.actRight (x ⊗ₜ[ℤ] b'), hR⟩
  let phi : ℤ →+ R :=
    { toFun := fun n ↦ n • (1 : R)
      map_zero' := zero_zsmul _
      map_add' := fun a b ↦ add_zsmul (1 : R) a b }
  let J : AddSubgroup ℤ := AddSubgroup.comap phi I
  have hJ1 : (1 : ℤ) ∉ J := by simpa [J, phi] using h1_not_mem
  have hphi : ∀ z : ℤ, ∀ a b : Fin 2, phi z a b = if a = b then z else 0 := fun z a b ↦ by
    change (z • (1 : Matrix (Fin 2) (Fin 2) ℤ)) a b = if a = b then z else 0
    rw [Matrix.smul_apply, Matrix.one_apply, zsmul_eq_mul]
    split_ifs <;> simp
  have hJentry : ∀ {m : R}, m ∈ I → ∀ i j : Fin 2, m i j ∈ J := fun {m} hm i j ↦ by
    have h0 := hmul_right (Matrix.single j (0 : Fin 2) (1 : ℤ))
      (hmul_left (Matrix.single (0 : Fin 2) i (1 : ℤ)) hm)
    have h1 := hmul_right (Matrix.single j (1 : Fin 2) (1 : ℤ))
      (hmul_left (Matrix.single (1 : Fin 2) i (1 : ℤ)) hm)
    have hsum : Matrix.single (0 : Fin 2) i (1 : ℤ) * m * Matrix.single j (0 : Fin 2) (1 : ℤ) +
        Matrix.single (1 : Fin 2) i (1 : ℤ) * m * Matrix.single j (1 : Fin 2) (1 : ℤ) =
        phi (m i j) := by
      dsimp only [R] at *; ext a b
      rw [Matrix.add_apply, hphi]
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
    simpa [J] using hsum ▸ I.add_mem h0 h1
  have _ : IsAddCyclic J := inferInstance
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_generator (α := J)
  let m : ℤ := if (a : ℤ) = 0 then 2 else (a : ℤ)
  have hm_ne : m ≠ 0 := by by_cases ha0 : (a : ℤ) = 0 <;> simp [m, ha0]
  have hm_not_dvd1 : ¬ m ∣ 1 := fun hdvd ↦ by
    have ha0 : (a : ℤ) ≠ 0 := fun h0 ↦ by simp [m, h0] at hdvd
    have hma : m = (a : ℤ) := by simp [m, ha0]
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with hm1 | hm1
    · have ha1 : (a : ℤ) = 1 := hma.symm.trans hm1
      exact hJ1 (ha1 ▸ a.2)
    · have ha1 : (a : ℤ) = -1 := hma.symm.trans hm1
      have hneg : -(a : ℤ) ∈ J := J.neg_mem a.2
      rw [ha1, neg_neg] at hneg
      exact hJ1 hneg
  have hm_dvd : ∀ z ∈ J, m ∣ z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha ⟨z, hz⟩)
    have hzk : k * (a : ℤ) = z := by simpa [zsmul_eq_mul] using congrArg Subtype.val hk
    have hma : m ∣ (a : ℤ) := by by_cases ha0 : (a : ℤ) = 0 <;> simp [m, ha0]
    exact hzk ▸ dvd_mul_of_dvd_right hma k
  let gFun : C.X.toBimod.X → R := fun x ↦ Matrix.of (fun i j ↦ (eps.hom x) i j / m)
  have hgMul : ∀ x : C.X.toBimod.X, m • gFun x = eps.hom x := fun x ↦ by
    dsimp only [R, gFun]; ext i j
    have hmul := Int.mul_ediv_cancel' (hm_dvd _ (hJentry ⟨x, rfl⟩ i j))
    simpa [Matrix.smul_apply, Matrix.of_apply, zsmul_eq_mul, Int.cast_id] using hmul
  have hR_torFree : ∀ x y : R, m • x = m • y → x = y := fun x y hxy ↦ by
    dsimp only [R] at x y ⊢; ext i j
    have hij := congrArg (fun M : R ↦ M i j) hxy
    rw [Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, zsmul_eq_mul] at hij
    exact mul_left_cancel₀ hm_ne hij
  let g' : C.X.toBimod.X → (𝟙_ (BimodCat ℤ R)).toBimod.X := gFun
  let g : C.X ⟶ 𝟙_ (BimodCat ℤ R) := BimodCat.homMk
    { hom := ModuleCat.ofHom
        { toFun := gFun
          map_add' := fun _ _ ↦ hR_torFree _ _ (by rw [smul_add, hgMul, hgMul, hgMul, map_add])
          map_smul' := fun c x ↦ hR_torFree _ _ (by
            rw [hgMul, eps.hom.map_smul, ← hgMul, RingHom.id_apply, smul_comm]) }
      left_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun r x ↦ hR_torFree _ _ (by
        have hL0 : eps.hom (C.X.toBimod.actLeft (r ⊗ₜ[ℤ] x)) =
            toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actLeft
              (r ⊗ₜ[ℤ] (BimodCat.toHom ε[C.X]).hom x)) :=
          congrArg (fun φ : _ ⟶ (Bimod.regular (algAsMon ℤ R)).X ↦
            φ (r ⊗ₜ[ℤ] x)) (BimodCat.toHom ε[C.X]).left_act_hom
        rw [hactL, show toRR ((BimodCat.toHom ε[C.X]).hom x) = eps.hom x from rfl] at hL0
        have hLHS : m • gFun (C.X.toBimod.actLeft (r ⊗ₜ[ℤ] x)) = toRL r * (m • gFun x) := by
          rw [hgMul, hL0, ← hgMul x]
        have hRHS : m • toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actLeft (r ⊗ₜ[ℤ] g' x)) =
            toRL r * (m • gFun x) := by
          rw [hactL, show toRR (g' x) = gFun x from rfl, mul_smul_comm]
        exact hLHS.trans hRHS.symm)
      right_act_hom := ModuleCat.MonoidalCategory.tensor_ext fun x r ↦ hR_torFree _ _ (by
        have hR0 : eps.hom (C.X.toBimod.actRight (x ⊗ₜ[ℤ] r)) =
            toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actRight
              ((BimodCat.toHom ε[C.X]).hom x ⊗ₜ[ℤ] r)) :=
          congrArg (fun φ : _ ⟶ (Bimod.regular (algAsMon ℤ R)).X ↦
            φ (x ⊗ₜ[ℤ] r)) (BimodCat.toHom ε[C.X]).right_act_hom
        rw [hactR, show toRR ((BimodCat.toHom ε[C.X]).hom x) = eps.hom x from rfl] at hR0
        have hLHS : m • gFun (C.X.toBimod.actRight (x ⊗ₜ[ℤ] r)) = (m • gFun x) * toRL r := by
          rw [hgMul, hR0, ← hgMul x]
        have hRHS : m • toRR ((𝟙_ (BimodCat ℤ R)).toBimod.actRight (g' x ⊗ₜ[ℤ] r)) =
            (m • gFun x) * toRL r := by
          rw [hactR, show toRR (g' x) = gFun x from rfl, smul_mul_assoc]
        exact hLHS.trans hRHS.symm) }
  have hεg : (BimodCat.toHom ε[C.X]).hom = m • (BimodCat.toHom g).hom := by
    ext x; exact (hgMul x).symm
  let φ : C.X ⟶ C.X := Δ[C.X] ≫ (C.X ◁ g) ≫ (ρ_ C.X).hom
  have hwhisk : (BimodCat.toHom (C.X ◁ ε[C.X])).hom = m • (BimodCat.toHom (C.X ◁ g)).hom := by
    let π := coequalizer.π (C.X.toBimod.actRight ▷ C.X.toBimod.X)
      ((α_ C.X.toBimod.X (algAsMon ℤ R).X C.X.toBimod.X).hom ≫
        (C.X.toBimod.X ◁ C.X.toBimod.actLeft))
    have _ : Epi π := coequalizer.π_epi
    change (Bimod.whiskerLeft C.X.toBimod (BimodCat.toHom ε[C.X])).hom =
      m • (Bimod.whiskerLeft C.X.toBimod (BimodCat.toHom g)).hom
    rw [Bimod.whiskerLeft_hom, Bimod.whiskerLeft_hom]
    refine (cancel_epi π).1 ?_
    have hten : C.X.toBimod.X ◁ (BimodCat.toHom ε[C.X]).hom =
        m • (C.X.toBimod.X ◁ (BimodCat.toHom g).hom) :=
      ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ by
        change x ⊗ₜ[ℤ] ((BimodCat.toHom ε[C.X]).hom y) =
          m • (x ⊗ₜ[ℤ] ((BimodCat.toHom g).hom y))
        have hεy : (BimodCat.toHom ε[C.X]).hom y = m • (BimodCat.toHom g).hom y :=
          congrArg (fun ψ : C.X.toBimod.X ⟶ (𝟙_ (BimodCat ℤ R)).toBimod.X ↦ ψ y) hεg
        rw [hεy]
        let fmk : (𝟙_ (BimodCat ℤ R)).toBimod.X →+
            (C.X.toBimod.X ⊗ (𝟙_ (BimodCat ℤ R)).toBimod.X : ModuleCat ℤ) :=
          (TensorProduct.mk ℤ C.X.toBimod.X (𝟙_ (BimodCat ℤ R)).toBimod.X x).toAddMonoidHom
        have hmk := fmk.map_zsmul m ((BimodCat.toHom g).hom y)
        change x ⊗ₜ[ℤ] (m • (BimodCat.toHom g).hom y) =
          m • (x ⊗ₜ[ℤ] (BimodCat.toHom g).hom y) at hmk
        exact hmk
    dsimp only [π]
    rw [Preadditive.comp_zsmul, ι_colimMap, parallelPairHom_app_one,
      ι_colimMap, parallelPairHom_app_one, hten, Preadditive.zsmul_comp]
  have hid_hom : (BimodCat.toHom (𝟙 C.X)).hom = m • (BimodCat.toHom φ).hom := by
    have hcounit := congrArg (fun u : C.X ⟶ C.X ⊗ 𝟙_ (BimodCat ℤ R) ↦
      (BimodCat.toHom (u ≫ (ρ_ C.X).hom)).hom) (ComonObj.comul_counit C.X)
    have h1 : (BimodCat.toHom ((ρ_ C.X).inv ≫ (ρ_ C.X).hom)).hom =
        (BimodCat.toHom (𝟙 C.X)).hom := by simp
    rw [h1, Category.assoc] at hcounit
    rw [← hcounit]
    change (BimodCat.toHom Δ[C.X]).hom ≫ (BimodCat.toHom (C.X ◁ ε[C.X])).hom ≫
        (BimodCat.toHom (ρ_ C.X).hom).hom =
      m • ((BimodCat.toHom Δ[C.X]).hom ≫ (BimodCat.toHom (C.X ◁ g)).hom ≫
        (BimodCat.toHom (ρ_ C.X).hom).hom)
    rw [hwhisk, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  have hid_forget :
      (BimodCat.toBimodFunctor (k := ℤ) (R := R) ⋙ Bimod.forget (algAsMon ℤ R)).map (𝟙 C.X) =
      m • (BimodCat.toBimodFunctor (k := ℤ) (R := R) ⋙ Bimod.forget (algAsMon ℤ R)).map φ :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ congrArg (fun u ↦ u x) hid_hom)
  have hBaseEq : (BimodCat.forgetToBaseMod ℤ R).map (𝟙 C.X) =
      m • (BimodCat.forgetToBaseMod ℤ R).map φ := by
    have _ : Mono ((BimodCat.forgetToBaseModIso ℤ R).hom.app C.X) := inferInstance
    rw [← cancel_mono ((BimodCat.forgetToBaseModIso ℤ R).hom.app C.X)]
    have h1 := (BimodCat.forgetToBaseModIso ℤ R).hom.naturality (𝟙 C.X)
    have h2 := (BimodCat.forgetToBaseModIso ℤ R).hom.naturality φ
    rw [h1, hid_forget, Preadditive.comp_zsmul, ← h2, Preadditive.zsmul_comp]
  let Φ := (BimodCat.forgetToEnvelopingMod ℤ R).map φ
  let eS : (BimodCat.forgetToEnvelopingMod ℤ R).obj C.X ≅ ModuleCat.of S S :=
    sweedlerCoring_envelopingModIso ℤ R
  have h1S : (1 : S) = m • eS.hom (Φ (eS.inv 1)) := by
    let x1 : (BimodCat.forgetToBaseMod ℤ R).obj C.X := eS.inv 1
    have hbase1 : (BimodCat.forgetToBaseMod ℤ R).map (𝟙 C.X) x1 =
        (m • (BimodCat.forgetToBaseMod ℤ R).map φ) x1 :=
      congrArg (fun ψ : (BimodCat.forgetToBaseMod ℤ R).obj C.X ⟶
        (BimodCat.forgetToBaseMod ℤ R).obj C.X ↦ ψ x1) hBaseEq
    have hmapid : (BimodCat.forgetToBaseMod ℤ R).map (𝟙 C.X) x1 = x1 := by
      rw [CategoryTheory.Functor.map_id]; rfl
    have hΦ : (m • (BimodCat.forgetToBaseMod ℤ R).map φ) x1 = m • Φ (eS.inv 1) := rfl
    rw [hmapid, hΦ] at hbase1
    have h1e := congrArg eS.hom hbase1
    have heS1 : eS.hom (eS.inv 1) = 1 :=
      congrArg (fun ψ : ModuleCat.of S S ⟶ ModuleCat.of S S ↦ ψ 1) eS.inv_hom_id
    have hsm : eS.hom (m • Φ (eS.inv 1)) = m • eS.hom (Φ (eS.inv 1)) :=
      eS.hom.hom.toAddMonoidHom.map_zsmul m (Φ (eS.inv 1))
    rw [heS1, hsm] at h1e
    exact h1e
  let mulOpBilin : R →ₗ[ℤ] Rᵐᵒᵖ →ₗ[ℤ] R :=
    LinearMap.mk₂ ℤ (fun (a : R) (b : Rᵐᵒᵖ) ↦ a * b.unop)
      (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ smul_mul_assoc _ _ _)
      (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_smul_comm _ _ _)
  let mulOp : (R ⊗[ℤ] Rᵐᵒᵖ) →ₗ[ℤ] R := TensorProduct.lift mulOpBilin
  have hmul1 : mulOp (1 : R ⊗[ℤ] Rᵐᵒᵖ) = 1 := by
    change TensorProduct.lift mulOpBilin ((1 : R) ⊗ₜ[ℤ] (1 : Rᵐᵒᵖ)) = 1
    exact (TensorProduct.lift.tmul (f' := mulOpBilin) (1 : R) (1 : Rᵐᵒᵖ)).trans
      (by simp [mulOpBilin])
  have h00 := congrArg (fun M : R ↦ M 0 0) (hmul1 ▸ congrArg mulOp h1S)
  have hsm2 : mulOp (m • eS.hom (Φ (eS.inv 1))) = m • mulOp (eS.hom (Φ (eS.inv 1))) :=
    mulOp.toAddMonoidHom.map_zsmul m (eS.hom (Φ (eS.inv 1)))
  rw [hsm2, Matrix.smul_apply, zsmul_eq_mul] at h00
  dsimp only [R] at h00
  rw [Matrix.one_apply_eq] at h00
  exact hm_not_dvd1 ⟨(mulOp (eS.hom (Φ (eS.inv 1)))) 0 0, h00⟩

private abbrev M2Z : Type := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M2ZEnv : Type := M2Z ⊗[ℤ] M2Zᵐᵒᵖ

private lemma matrixTwo_regEnvelopingMod_projective :
    CategoryTheory.Projective (regEnvelopingMod ℤ M2Z) := by
  let _ : Module M2ZEnv M2Z := TensorProduct.Algebra.module
  let oneReg : regEnvelopingMod ℤ M2Z := (1 : M2Z)
  let π : ModuleCat.of M2ZEnv M2ZEnv ⟶ regEnvelopingMod ℤ M2Z :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton M2ZEnv (regEnvelopingMod ℤ M2Z) oneReg)
  let σFun : M2Z → M2ZEnv := fun X ↦
    ∑ i : Fin 2, (X * Matrix.single i (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
      op (Matrix.single (0 : Fin 2) i (1 : ℤ))
  have hσ_add : ∀ X Y : M2Z, σFun (X + Y) = σFun X + σFun Y := fun X Y ↦ by
    simp only [σFun, add_mul, TensorProduct.add_tmul, Finset.sum_add_distrib]
  have hσ_left : ∀ a X : M2Z, (a ⊗ₜ[ℤ] (1 : M2Zᵐᵒᵖ)) • σFun X = σFun (a * X) := fun a X ↦ by
    change (a ⊗ₜ[ℤ] (1 : M2Zᵐᵒᵖ)) * σFun X = σFun (a * X)
    simp only [σFun, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_assoc]
  have hσ_right : ∀ X b : M2Z, ((1 : M2Z) ⊗ₜ[ℤ] op b) • σFun X = σFun (X * b) := fun X b ↦ by
    have hE0i : ∀ i : Fin 2, Matrix.single (0 : Fin 2) i (1 : ℤ) * b =
        ∑ j : Fin 2, b i j • Matrix.single (0 : Fin 2) j (1 : ℤ) := fun i ↦ by
      ext r c
      fin_cases i <;> fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Matrix.single_apply]
    have hbj0 : ∀ j : Fin 2, b * Matrix.single j (0 : Fin 2) (1 : ℤ) =
        ∑ i : Fin 2, b i j • Matrix.single i (0 : Fin 2) (1 : ℤ) := fun j ↦ by
      ext r c
      fin_cases j <;> fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Matrix.single_apply]
    have hop_sum : ∀ (s : Finset (Fin 2)) (f : Fin 2 → M2Z),
        op (∑ j ∈ s, f j) = ∑ j ∈ s, op (f j) := fun s f ↦ map_sum MulOpposite.opAddEquiv f s
    simp only [σFun, Finset.smul_sum]
    have hL : (∑ i : Fin 2, ((1 : M2Z) ⊗ₜ[ℤ] op b) •
        ((X * Matrix.single i (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
          op (Matrix.single (0 : Fin 2) i (1 : ℤ)))) =
        ∑ i : Fin 2, ∑ j : Fin 2, b i j •
          ((X * Matrix.single i (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
            op (Matrix.single (0 : Fin 2) j (1 : ℤ))) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← MulOpposite.op_mul, hE0i i,
        hop_sum]
      simp only [MulOpposite.op_smul, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    have hR : (∑ j : Fin 2, (X * b * Matrix.single j (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
        op (Matrix.single (0 : Fin 2) j (1 : ℤ))) =
        ∑ j : Fin 2, ∑ i : Fin 2, b i j •
          ((X * Matrix.single i (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
            op (Matrix.single (0 : Fin 2) j (1 : ℤ))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, hbj0 j, Finset.mul_sum, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_smul, TensorProduct.smul_tmul']
    rw [hL, hR, Finset.sum_comm]
  let σ : regEnvelopingMod ℤ M2Z ⟶ ModuleCat.of M2ZEnv M2ZEnv := ModuleCat.ofHom
    { toFun := fun x : regEnvelopingMod ℤ M2Z ↦ σFun x
      map_add' := hσ_add
      map_smul' := fun t x ↦ by
        rw [RingHom.id_apply]
        let X : M2Z := x
        induction t using TensorProduct.inductionOn with
        | tmul a b =>
          have hdecomp : a ⊗ₜ[ℤ] b = (a ⊗ₜ[ℤ] (1 : M2Zᵐᵒᵖ)) * ((1 : M2Z) ⊗ₜ[ℤ] b) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          have hsm : ((a ⊗ₜ[ℤ] b) • x : regEnvelopingMod ℤ M2Z) = a * (X * b.unop) := rfl
          change σFun ((a ⊗ₜ[ℤ] b) • x : regEnvelopingMod ℤ M2Z) = (a ⊗ₜ[ℤ] b) • σFun X
          rw [hsm, hdecomp, mul_smul, ← MulOpposite.op_unop b, hσ_right, hσ_left,
            MulOpposite.unop_op]
        | add t₁ t₂ ht₁ ht₂ =>
          change σFun ((t₁ + t₂) • x : regEnvelopingMod ℤ M2Z) = (t₁ + t₂) • σFun X
          rw [add_smul, add_smul, hσ_add, ht₁, ht₂] }
  have hsec : σ ≫ π = 𝟙 (regEnvelopingMod ℤ M2Z) := by
    ext x
    let X : M2Z := x
    dsimp only [σ, π]
    change (LinearMap.toSpanSingleton M2ZEnv (regEnvelopingMod ℤ M2Z) oneReg) (σFun X) = X
    rw [LinearMap.toSpanSingleton_apply]
    simp only [σFun, Finset.sum_smul]
    have hterm : ∀ i : Fin 2, ((X * Matrix.single i (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
        op (Matrix.single (0 : Fin 2) i (1 : ℤ))) • oneReg =
        X * (Matrix.single i (0 : Fin 2) (1 : ℤ) * Matrix.single (0 : Fin 2) i (1 : ℤ)) :=
      fun i ↦ by
        change (X * Matrix.single i (0 : Fin 2) (1 : ℤ)) *
          ((1 : M2Z) * (op (Matrix.single (0 : Fin 2) i (1 : ℤ))).unop) = _
        rw [MulOpposite.unop_op, one_mul, mul_assoc]
    have hid : (∑ i : Fin 2,
        Matrix.single i (0 : Fin 2) (1 : ℤ) * Matrix.single (0 : Fin 2) i (1 : ℤ)) = 1 := by
      ext r c
      fin_cases r <;> fin_cases c <;> simp [Fin.sum_univ_two]
    have h0 : (((X * Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
        op (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ))) • oneReg : M2Z) =
        X * (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) *
          Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ)) :=
      hterm 0
    have h1 : (((X * Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ)) ⊗ₜ[ℤ]
        op (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ))) • oneReg : M2Z) =
        X * (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) *
          Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)) :=
      hterm 1
    let addM : M2Z → M2Z → M2Z := (· + ·)
    rw [Fin.sum_univ_two] at hid ⊢
    exact (congrArg₂ addM h0 h1).trans (by
      change X * _ + X * _ = X
      rw [← mul_add, hid, mul_one])
  have _ : CategoryTheory.Projective (ModuleCat.of M2ZEnv M2ZEnv) := inferInstance
  refine ⟨fun {X Y} f e _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := CategoryTheory.Projective.factors (π ≫ f) e
  exact ⟨σ ≫ g, by rw [Category.assoc, hg, ← Category.assoc, hsec, Category.id_comp]⟩

/-- Over `k = ℤ` and `R = Matrix (Fin 2) (Fin 2) ℤ`, the Sweedler coring `sweedlerCoring ℤ R`
has an `(R ⊗[ℤ] Rᵐᵒᵖ)`-flat counit kernel (in fact projective, as the counit splits). -/
theorem sweedlerCoring_isFlat_ker :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    Module.IsFlat (R ⊗[ℤ] Rᵐᵒᵖ)
      (LinearMap.ker (CoringCat.counitEnvHom (sweedlerCoring ℤ R)).hom) := by
  let R := Matrix (Fin 2) (Fin 2) ℤ
  let S := R ⊗[ℤ] Rᵐᵒᵖ
  let C := sweedlerCoring ℤ R
  have _ : CategoryTheory.Projective (regEnvelopingMod ℤ R) := matrixTwo_regEnvelopingMod_projective
  let eReg : (CoringCat.forgetToEnvelopingMod ℤ R).obj (CoringCat.reg ℤ R) ≅
      regEnvelopingMod ℤ R := regEnvIso ℤ R
  have _ : CategoryTheory.Projective
      ((CoringCat.forgetToEnvelopingMod ℤ R).obj (CoringCat.reg ℤ R)) := by
    refine ⟨fun {X Y} f e _ ↦ ?_⟩
    obtain ⟨g, hg⟩ := CategoryTheory.Projective.factors (eReg.inv ≫ f) e
    exact ⟨eReg.hom ≫ g, by rw [Category.assoc, hg, ← Category.assoc, eReg.hom_inv_id,
      Category.id_comp]⟩
  have _ : Epi (CoringCat.counitEnvHom C) := sweedlerCoring_epi_counit
  obtain ⟨σ, hσ⟩ := CategoryTheory.Projective.factors
    (𝟙 ((CoringCat.forgetToEnvelopingMod ℤ R).obj (CoringCat.reg ℤ R)))
    (CoringCat.counitEnvHom C)
  let π := (CoringCat.counitEnvHom C).hom
  let K := LinearMap.ker π
  let r : (CoringCat.forgetToEnvelopingMod ℤ R).obj C →ₗ[S] K :=
    { toFun := fun x ↦ ⟨x - σ.hom (π x), by
        rw [LinearMap.mem_ker, map_sub]
        have hπσ : π (σ.hom (π x)) = π x := congrArg (fun ψ ↦ ψ.hom (π x)) hσ
        rw [hπσ, sub_self]⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change a + b - σ.hom (π (a + b)) = (a - σ.hom (π a)) + (b - σ.hom (π b))
        rw [map_add, map_add]; abel)
      map_smul' := fun c a ↦ Subtype.ext (by
        change c • a - σ.hom (π (c • a)) = c • (a - σ.hom (π a))
        rw [map_smul, map_smul, smul_sub]) }
  have hri : ∀ x : K, r (K.subtype x) = x := fun x ↦ Subtype.ext (by
    change x.1 - σ.hom (π x.1) = x.1
    rw [LinearMap.mem_ker.mp x.2, map_zero, sub_zero])
  have _ := sweedlerCoring_isFree ℤ R
  have hProjK : Module.Projective S K :=
    Module.Projective.of_lifting_property'' fun f hf ↦ by
      obtain ⟨g, hg⟩ := Module.projective_lifting_property f r hf
      exact ⟨g.comp K.subtype, LinearMap.ext fun x ↦ (LinearMap.congr_fun hg (K.subtype x)).trans
        (hri x)⟩
  exact Module.Projective.isFlat

/-- The Sweedler coring `sweedlerCoring ℤ (Matrix (Fin 2) (Fin 2) ℤ)` as an object of
`SurjectiveCoringCat`. -/
noncomputable def sweedlerSurjectiveCoring :
    SurjectiveCoringCat ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  SurjectiveCoringCat.mk (sweedlerCoring ℤ (Matrix (Fin 2) (Fin 2) ℤ)) sweedlerCoring_epi_counit

/-- The Sweedler coring `sweedlerCoring ℤ (Matrix (Fin 2) (Fin 2) ℤ)` as an object of
`FlatKernelCoringCat`. -/
noncomputable def sweedlerFlatKernelCoring :
    FlatKernelCoringCat ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
  FlatKernelCoringCat.mk (sweedlerCoring ℤ (Matrix (Fin 2) (Fin 2) ℤ))
    sweedlerCoring_epi_counit sweedlerCoring_isFlat_ker

private def addHomZMod2FunEquiv {ι : Type} [Fintype ι] [DecidableEq ι] :
    ((ι → ℤ) →+ ZMod 2) ≃ (ι → ZMod 2) where
  toFun φ i := φ (Pi.single i 1)
  invFun ψ :=
    { toFun := fun f ↦ ∑ i, f i • ψ i
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib] }
  left_inv φ := AddMonoidHom.ext fun f ↦ by
    have hf : f = ∑ i, f i • Pi.single i (1 : ℤ) := by
      ext j; simp [Pi.single_apply]
    conv_rhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul]
  right_inv ψ := funext fun i ↦ by
    simp [Pi.single_apply]

private theorem nat_card_addHom_zmod2 {A ι : Type} [AddCommGroup A] [Fintype ι]
    (e : A ≃+ (ι → ℤ)) : Nat.card (A →+ ZMod 2) = 2 ^ Fintype.card ι := by
  classical
  let congrZ2 : (A →+ ZMod 2) ≃ ((ι → ℤ) →+ ZMod 2) :=
    { toFun := fun φ ↦ φ.comp e.symm.toAddMonoidHom
      invFun := fun ψ ↦ ψ.comp e.toAddMonoidHom
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
  rw [Nat.card_congr (congrZ2.trans addHomZMod2FunEquiv), Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card]

/-- `CoringCat.reg ℤ (Matrix (Fin 2) (Fin 2) ℤ)` and
`sweedlerCoring ℤ (Matrix (Fin 2) (Fin 2) ℤ)` are distinct corings. -/
theorem reg_ne_sweedler_coring :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    CoringCat.reg ℤ R ≠ sweedlerCoring ℤ R := by
  classical
  dsimp only; intro heq
  let R := Matrix (Fin 2) (Fin 2) ℤ
  let S := R ⊗[ℤ] Rᵐᵒᵖ
  let F := CoringCat.forgetToEnvelopingMod ℤ R
  let M₁ := F.obj (CoringCat.reg ℤ R)
  let M₂ := F.obj (sweedlerCoring ℤ R)
  have hModEq : M₁ = M₂ := congrArg F.obj heq
  let e1Add : M₁ ≃+ R :=
    (((BimodCat.forgetToBaseModIso ℤ R).app (𝟙_ (BimodCat ℤ R))).toLinearEquiv).toAddEquiv
  let e2Add : M₂ ≃+ S := ((sweedlerCoring_envelopingModIso ℤ R).toLinearEquiv).toAddEquiv
  let eRFun : R ≃ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
    { toFun := fun M p ↦ M p.1 p.2
      invFun := fun f ↦ Matrix.of (fun i j ↦ f (i, j))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let bR : Module.Basis (Fin 2 × Fin 2) ℤ R :=
    ⟨eRFun.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 2 × Fin 2)).symm⟩
  let bRop : Module.Basis (Fin 2 × Fin 2) ℤ Rᵐᵒᵖ := bR.map (MulOpposite.opLinearEquiv ℤ)
  let bS := bR.tensorProduct bRop
  let eSAdd : S ≃+ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → ℤ) :=
    bS.repr.toAddEquiv.trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))).toAddEquiv
  have hcard1 : Nat.card (M₁ →+ ZMod 2) = 2 ^ 4 := by
    rw [nat_card_addHom_zmod2 (e1Add.trans eRFun.toAddEquiv)]
    norm_num
  have hcard2 : Nat.card (M₂ →+ ZMod 2) = 2 ^ 16 := by
    rw [nat_card_addHom_zmod2 (e2Add.trans eSAdd)]
    norm_num
  have hcard_eq : Nat.card (M₁ →+ ZMod 2) = Nat.card (M₂ →+ ZMod 2) := by rw [hModEq]
  omega

/-- Non-degenerate noncommutative `[Nontrivial]` witness over `k = ℤ`,
`R = Matrix (Fin 2) (Fin 2) ℤ`, instantiating `isLeftCountablyNoetherianRing_enveloping_iff_op`,
`surjectiveCorings_no_initial`, `corings_with_surjective_counit_accessible_theorem`
(Theorem 7.3(a)), and `corings_with_flat_kernel_accessible_theorem` (Theorem 7.3(b)) on distinct
`ℵ₁`-presentable objects `CoringCat.reg ℤ R` and `sweedlerCoring ℤ R`. -/
theorem coringsFlatKernel_nontrivial_witness :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
    (∃ a b : R, a * b ≠ b * a) ∧
      Nontrivial R ∧
      IsLeftCountablyNoetherianRing (R ⊗[ℤ] Rᵐᵒᵖ) ∧
      IsRightCountablyNoetherianRing (R ⊗[ℤ] Rᵐᵒᵖ) ∧
      IsCardinalAccessibleCategory.{0} (SurjectiveCoringCat ℤ R) alephOne.{0} ∧
      IsCardinalAccessibleCategory.{0} (FlatKernelCoringCat ℤ R) alephOne.{0} ∧
      (∀ I : SurjectiveCoringCat ℤ R, IsEmpty (IsInitial I)) ∧
      ¬ HasInitial (SurjectiveCoringCat ℤ R) ∧
      Nontrivial (SurjectiveCoringCat ℤ R) ∧
      Nontrivial (FlatKernelCoringCat ℤ R) ∧
      regSurjectiveCoring ≠ sweedlerSurjectiveCoring ∧
      regFlatKernelCoring ≠ sweedlerFlatKernelCoring ∧
      IsCardinalPresentable.{0} regSurjectiveCoring alephOne.{0} ∧
      IsCardinalPresentable.{0} sweedlerSurjectiveCoring alephOne.{0} ∧
      IsCardinalPresentable.{0} regFlatKernelCoring alephOne.{0} ∧
      IsCardinalPresentable.{0} sweedlerFlatKernelCoring alephOne.{0} := by
  let R := Matrix (Fin 2) (Fin 2) ℤ
  let _ : Fact alephOne.{0}.IsRegular := fact_isRegular_alephOne
  have hnoncomm : ∃ a b : R, a * b ≠ b * a := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congrArg (fun M : R ↦ M 0 0) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    simp [Matrix.single] at h00
  have _ : Nontrivial R := ⟨⟨1, 0, fun h ↦ by
    have h00 := congrArg (fun M : R ↦ M 0 0) h; simp [R] at h00⟩⟩
  have hL := matrixTwoInt_enveloping_isLeftCountablyNoetherian
  have hR := (isLeftCountablyNoetherianRing_enveloping_iff_op ℤ R).mp hL
  have hsurj := corings_with_surjective_counit_accessible_theorem ℤ R hL
  have hflat := corings_with_flat_kernel_accessible_theorem ℤ R hL
  have hno := surjectiveCorings_no_initial ℤ R
  have hne : CoringCat.reg ℤ R ≠ sweedlerCoring ℤ R := reg_ne_sweedler_coring
  have hneSurj : regSurjectiveCoring ≠ sweedlerSurjectiveCoring :=
    fun h ↦ hne (congrArg ObjectProperty.FullSubcategory.obj h)
  have hneFlat : regFlatKernelCoring ≠ sweedlerFlatKernelCoring :=
    fun h ↦ hne (congrArg ObjectProperty.FullSubcategory.obj h)
  have hregEnv := regCoringEnvelopingMod_isCardinalPresentable ℤ R hL
  have hswEnv := ((corings_locally_presentable_theorem ℤ R).2 (sweedlerCoring ℤ R)).mp
    (sweedlerCoring_isCardinalPresentable ℤ R)
  exact ⟨hnoncomm, inferInstance, hL, hR, hsurj.1, hflat.1, hno.1, hno.2,
    ⟨⟨regSurjectiveCoring, sweedlerSurjectiveCoring, hneSurj⟩⟩,
    ⟨⟨regFlatKernelCoring, sweedlerFlatKernelCoring, hneFlat⟩⟩,
    hneSurj, hneFlat,
    (hsurj.2 regSurjectiveCoring).mpr hregEnv,
    (hsurj.2 sweedlerSurjectiveCoring).mpr hswEnv,
    (hflat.2 regFlatKernelCoring).mpr hregEnv,
    (hflat.2 sweedlerFlatKernelCoring).mpr hswEnv⟩

end Witnesses

end Papers.arxiv_2401_02928
