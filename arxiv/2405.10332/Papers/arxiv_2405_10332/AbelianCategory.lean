module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Skyler Marks, "A Categorical Development of
   Right Derived Functors", arXiv:2405.10332 (v1), https://arxiv.org/abs/2405.10332. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Abelian.Basic
public import Papers.arxiv_2405_10332.AdditiveCategory

/-!
# Abelian Categories, Images, Coimages, and Subobject Quotients

This module formalizes Section 1.3 ("Abelian Categories") of Skyler Marks, *A Categorical
Development of Right Derived Functors* (`arXiv:2405.10332v1`).

## Main declarations

* `Papers.arxiv_2405_10332.mono_iff_comp_eq_zero` and
  `Papers.arxiv_2405_10332.epi_iff_comp_eq_zero`: zero-cancellation characterizations of
  monomorphisms and epimorphisms in a preadditive category.
* `Papers.arxiv_2405_10332.kernel_unique_up_to_iso` and
  `Papers.arxiv_2405_10332.cokernel_unique_up_to_iso`: uniqueness of kernels and cokernels up
  to canonical isomorphism.
* `Papers.arxiv_2405_10332.AbelianFromBiproducts` and
  `Papers.arxiv_2405_10332.abelianOfAbelianFromBiproducts`: equivalence between the paper's
  biproduct-based abelian category axioms and Mathlib's `CategoryTheory.Abelian`.
* `Papers.arxiv_2405_10332.subobjectQuotient`: the quotient object `b / a := cokernel f` of a
  monomorphism `a` factoring through a monomorphism `b` via `a = f ≫ b`.
* `Papers.arxiv_2405_10332.image_kernel_iso_kernel` and
  `Papers.arxiv_2405_10332.coimage_cokernel_iso_cokernel`: isomorphism between `ker(cok(ker f))`
  and `ker f` and dually between `cok(ker(cok f))` and `cok f`.
* `Papers.arxiv_2405_10332.abelian_epi_mono_factorisation`: canonical factorization of any
  morphism `f` through its coimage and image, with `Abelian.coimage f ≅ Abelian.image f`.

## Source correspondence

* Section 1.3 (`pset.tex`, lines 520–825): Definitions 1.6–1.12, Lemmas `\ref{monica}`,
  `\ref{kermon}`, `\ref{unique}`, `\ref{factoring}`, `\ref{differ}`, `\ref{me}`, and their
  corollaries (`\ref{monicaa}`, `\ref{isoker}`, etc.).
-/

@[expose] public section

namespace Papers.arxiv_2405_10332

open CategoryTheory CategoryTheory.Limits

universe v u

section MonicEpiKernels

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In an additive category, `m : A ⟶ B` is monic if and only if `f ≫ m = 0 → f = 0` for all
`f : Z ⟶ A`. -/
theorem mono_iff_comp_eq_zero {A B : C} (m : A ⟶ B) :
    Mono m ↔ ∀ {Z : C} (f : Z ⟶ A), f ≫ m = 0 → f = 0 := by
  constructor
  · intro hm Z f hf
    rw [← cancel_mono m, hf, zero_comp]
  · intro hzero
    refine ⟨fun {Z} g h hgh => ?_⟩
    have hdiff : (g - h) ≫ m = 0 := by
      rw [Preadditive.sub_comp, hgh, sub_self]
    exact sub_eq_zero.mp (hzero (g - h) hdiff)

/-- In an additive category, `e : A ⟶ B` is epi if and only if `e ≫ f = 0 → f = 0` for all
`f : B ⟶ Z`. -/
theorem epi_iff_comp_eq_zero {A B : C} (e : A ⟶ B) :
    Epi e ↔ ∀ {Z : C} (f : B ⟶ Z), e ≫ f = 0 → f = 0 := by
  constructor
  · intro he Z f hf
    rw [← cancel_epi e, hf, comp_zero]
  · intro hzero
    refine ⟨fun {Z} g h hgh => ?_⟩
    have hdiff : e ≫ (g - h) = 0 := by
      rw [Preadditive.comp_sub, hgh, sub_self]
    exact sub_eq_zero.mp (hzero (g - h) hdiff)

/-- A morphism `m` is monic if and only if its kernel is a zero object. -/
theorem mono_iff_kernel_isZero {A B : C} (m : A ⟶ B) [HasKernel m] :
    Mono m ↔ IsZero (kernel m) := by
  constructor
  · intro hm
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel.ι m), zero_comp, Category.id_comp,
      ← cancel_mono m, zero_comp, kernel.condition]
  · intro hzero
    rw [mono_iff_comp_eq_zero]
    intro Z f hf
    have hfac : kernel.lift m f hf ≫ kernel.ι m = f := kernel.lift_ι m f hf
    rw [← hfac, hzero.eq_of_tgt (kernel.lift m f hf) 0, zero_comp]

/-- A morphism `e` is epi if and only if its cokernel is a zero object. -/
theorem epi_iff_cokernel_isZero {A B : C} (e : A ⟶ B) [HasCokernel e] :
    Epi e ↔ IsZero (cokernel e) := by
  constructor
  · intro he
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (cokernel.π e), comp_zero, Category.comp_id,
      ← cancel_epi e, comp_zero, cokernel.condition]
  · intro hzero
    rw [epi_iff_comp_eq_zero]
    intro Z f hf
    have hfac : cokernel.π e ≫ cokernel.desc e f hf = f := cokernel.π_desc e f hf
    rw [← hfac, hzero.eq_of_src (cokernel.desc e f hf) 0, comp_zero]

/-- The kernel of any isomorphism is a zero object. -/
theorem isZero_kernel_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] [HasKernel f] :
    IsZero (kernel f) :=
  (mono_iff_kernel_isZero f).mp inferInstance

/-- The cokernel of any isomorphism is a zero object. -/
theorem isZero_cokernel_of_isIso {A B : C} (f : A ⟶ B) [IsIso f] [HasCokernel f] :
    IsZero (cokernel f) :=
  (epi_iff_cokernel_isZero f).mp inferInstance

/-- Every kernel morphism is monic. -/
theorem kernel_is_mono {A B : C} (f : A ⟶ B) [HasKernel f] :
    Mono (kernel.ι f) :=
  inferInstance

/-- Every cokernel morphism is epi. -/
theorem cokernel_is_epi {A B : C} (f : A ⟶ B) [HasCokernel f] :
    Epi (cokernel.π f) :=
  inferInstance

/-- Uniqueness of kernels up to unique compatible isomorphism. -/
noncomputable def kernel_unique_up_to_iso {A B : C} {f : A ⟶ B}
    (s₁ s₂ : KernelFork f) (hs₁ : IsLimit s₁) (hs₂ : IsLimit s₂) :
    s₁.pt ≅ s₂.pt :=
  IsLimit.conePointUniqueUpToIso hs₁ hs₂

/-- Compatibility of `kernel_unique_up_to_iso` with the kernel inclusions. -/
@[reassoc (attr := simp)]
theorem kernel_unique_up_to_iso_hom_ι {A B : C} {f : A ⟶ B}
    (s₁ s₂ : KernelFork f) (hs₁ : IsLimit s₁) (hs₂ : IsLimit s₂) :
    (kernel_unique_up_to_iso s₁ s₂ hs₁ hs₂).hom ≫ Fork.ι s₂ = Fork.ι s₁ :=
  IsLimit.conePointUniqueUpToIso_hom_comp hs₁ hs₂ WalkingParallelPair.zero

/-- Uniqueness of cokernels up to unique compatible isomorphism. -/
noncomputable def cokernel_unique_up_to_iso {A B : C} {f : A ⟶ B}
    (s₁ s₂ : CokernelCofork f) (hs₁ : IsColimit s₁) (hs₂ : IsColimit s₂) :
    s₁.pt ≅ s₂.pt :=
  IsColimit.coconePointUniqueUpToIso hs₁ hs₂

/-- Compatibility of `cokernel_unique_up_to_iso` with the cokernel projections. -/
@[reassoc (attr := simp)]
theorem cokernel_unique_up_to_iso_π_hom {A B : C} {f : A ⟶ B}
    (s₁ s₂ : CokernelCofork f) (hs₁ : IsColimit s₁) (hs₂ : IsColimit s₂) :
    Cofork.π s₁ ≫ (cokernel_unique_up_to_iso s₁ s₂ hs₁ hs₂).hom = Cofork.π s₂ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom hs₁ hs₂ WalkingParallelPair.one

end MonicEpiKernels

section AbelianFromBiproductsSection

/-- An abelian category defined on top of `AdditiveFromBiproducts`: every morphism has a kernel
and a cokernel, every monomorphism is a kernel, and every epimorphism is a cokernel. -/
@[ext]
structure AbelianFromBiproducts (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] [HasKernels C] [HasCokernels C]
    extends AdditiveFromBiproducts C where
  /-- Every monomorphism is a kernel. -/
  isNormalMonoCategory : IsNormalMonoCategory C
  /-- Every epimorphism is a cokernel. -/
  isNormalEpiCategory : IsNormalEpiCategory C

/-- Every `AbelianFromBiproducts` category is canonically a Mathlib `Abelian` category. -/
@[instance_reducible]
noncomputable def abelianOfAbelianFromBiproducts (C : Type u) [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] [HasBinaryBiproducts C] [HasKernels C] [HasCokernels C]
    (hAb : AbelianFromBiproducts C) : Abelian C :=
  let _ : Preadditive C := preadditiveOfBiproducts hAb.toAdditiveFromBiproducts
  let _ : HasTerminal C := HasZeroObject.hasTerminal
  let _ : HasFiniteProducts C := hasFiniteProducts_of_has_binary_and_terminal
  let _ : IsNormalMonoCategory C := hAb.isNormalMonoCategory
  let _ : IsNormalEpiCategory C := hAb.isNormalEpiCategory
  { has_finite_products := inferInstance
    has_kernels := inferInstance
    has_cokernels := inferInstance }

/-- Conversely, every Mathlib `Abelian` category satisfies `AbelianFromBiproducts`. -/
noncomputable def abelianFromBiproductsOfAbelian (C : Type u) [Category.{v} C] [Abelian C] :
    AbelianFromBiproducts C where
  toAdditiveFromBiproducts := additiveFromBiproductsOfPreadditive
  isNormalMonoCategory := inferInstance
  isNormalEpiCategory := inferInstance

end AbelianFromBiproductsSection

section ImagesAndFactorizations

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The quotient of a subobject `b : B ⟶ X` by a subobject `a : A ⟶ X` factoring through `b` as
`a = f ≫ b` is the cokernel object `cokernel f`. -/
noncomputable def subobjectQuotient {A B X : C} (a : A ⟶ X) (b : B ⟶ X)
    (f : A ⟶ B) (_hfac : f ≫ b = a) : C :=
  cokernel f

/-- Canonical quotient map `B ⟶ subobjectQuotient a b f hfac` onto the quotient of subobjects. -/
noncomputable def subobjectQuotientPi {A B X : C} (a : A ⟶ X) (b : B ⟶ X)
    (f : A ⟶ B) (hfac : f ≫ b = a) : B ⟶ subobjectQuotient a b f hfac :=
  cokernel.π f

/-- The image morphism `im f = ker(cok f) : Abelian.image f ⟶ B` of `f : A ⟶ B`. -/
noncomputable abbrev abelianImageMor {A B : C} (f : A ⟶ B) : Abelian.image f ⟶ B :=
  Abelian.image.ι f

/-- The coimage morphism `coim f = cok(ker f) : A ⟶ Abelian.coimage f` of `f : A ⟶ B`. -/
noncomputable abbrev abelianCoimageMor {A B : C} (f : A ⟶ B) : A ⟶ Abelian.coimage f :=
  Abelian.coimage.π f

/-- If `f = e ≫ m` with `m` monic and `e` epi, then `m` factors uniquely through `im f`. -/
theorem mono_factors_thru_image_of_fac {A B I : C} (f : A ⟶ B) (e : A ⟶ I) (m : I ⟶ B)
    [Epi e] (hfac : e ≫ m = f) :
    ∃ u : I ⟶ Abelian.image f, u ≫ Abelian.image.ι f = m := by
  have hm : m ≫ cokernel.π f = 0 := by
    rw [← cancel_epi e, ← Category.assoc, hfac, cokernel.condition, comp_zero]
  exact ⟨kernel.lift (cokernel.π f) m hm, kernel.lift_ι _ _ _⟩

/-- If `f = e ≫ m` with `m` monic and `e` epi, then `e` factors uniquely through `coim f`. -/
theorem epi_factors_thru_coimage_of_fac {A B I : C} (f : A ⟶ B) (e : A ⟶ I) (m : I ⟶ B)
    [Mono m] (hfac : e ≫ m = f) :
    ∃ v : Abelian.coimage f ⟶ I, Abelian.coimage.π f ≫ v = e := by
  have he : kernel.ι f ≫ e = 0 := by
    rw [← cancel_mono m, Category.assoc, hfac, kernel.condition, zero_comp]
  exact ⟨cokernel.desc (kernel.ι f) e he, cokernel.π_desc _ _ _⟩

/-- Any morphism `h ≫ f` factors through `im f = ker(cok f)`. -/
theorem comp_factors_thru_image {D A B : C} (f : A ⟶ B) (h : D ⟶ A) :
    ∃ u : D ⟶ Abelian.image f, u ≫ Abelian.image.ι f = h ≫ f := by
  refine ⟨kernel.lift (cokernel.π f) (h ≫ f) ?_, kernel.lift_ι _ _ _⟩
  rw [Category.assoc, cokernel.condition, comp_zero]

/-- Any morphism `f ≫ h` factors through `coim f = cok(ker f)`. -/
theorem comp_factors_thru_coimage {A B D : C} (f : A ⟶ B) (h : B ⟶ D) :
    ∃ v : Abelian.coimage f ⟶ D, Abelian.coimage.π f ≫ v = f ≫ h := by
  refine ⟨cokernel.desc (kernel.ι f) (f ≫ h) ?_, cokernel.π_desc _ _ _⟩
  rw [← Category.assoc, kernel.condition, zero_comp]

/-- Every morphism `f` factors through both `im f` and `coim f`. -/
theorem self_factors_thru_image_and_coimage {A B : C} (f : A ⟶ B) :
    (Abelian.factorThruImage f ≫ Abelian.image.ι f = f) ∧
      (Abelian.coimage.π f ≫ Abelian.factorThruCoimage f = f) :=
  ⟨Abelian.image.fac f, Abelian.coimage.fac f⟩

/-- For any morphism `f : A ⟶ B`, `ker(cok(ker f))` is isomorphic to `ker f` compatibly with
their inclusions into `A`. -/
noncomputable def image_kernel_iso_kernel {A B : C} (f : A ⟶ B) :
    Abelian.image (kernel.ι f) ≅ kernel f where
  hom := kernel.lift f (Abelian.image.ι (kernel.ι f)) (by
    calc
      Abelian.image.ι (kernel.ι f) ≫ f
          = Abelian.image.ι (kernel.ι f) ≫
              cokernel.π (kernel.ι f) ≫ cokernel.desc (kernel.ι f) f (kernel.condition f) := by
            rw [cokernel.π_desc]
      _ = 0 := by
            rw [← Category.assoc, kernel.condition, zero_comp])
  inv := kernel.lift (cokernel.π (kernel.ι f)) (kernel.ι f) (cokernel.condition (kernel.ι f))
  hom_inv_id := by
    rw [← cancel_mono (Abelian.image.ι (kernel.ι f)), Category.assoc, kernel.lift_ι,
      kernel.lift_ι, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (kernel.ι f), Category.assoc, kernel.lift_ι, kernel.lift_ι, Category.id_comp]

/-- Compatibility of `image_kernel_iso_kernel` with the canonical monomorphisms into `A`. -/
@[reassoc (attr := simp)]
theorem image_kernel_iso_kernel_hom_ι {A B : C} (f : A ⟶ B) :
    (image_kernel_iso_kernel f).hom ≫ kernel.ι f = Abelian.image.ι (kernel.ι f) :=
  kernel.lift_ι _ _ _

/-- For any morphism `f : A ⟶ B`, `cok(ker(cok f))` is isomorphic to `cok f` compatibly with
their projections from `B`. -/
noncomputable def coimage_cokernel_iso_cokernel {A B : C} (f : A ⟶ B) :
    Abelian.coimage (cokernel.π f) ≅ cokernel f where
  hom := cokernel.desc (kernel.ι (cokernel.π f)) (cokernel.π f)
    (kernel.condition (cokernel.π f))
  inv := cokernel.desc f (Abelian.coimage.π (cokernel.π f)) (by
    calc
      f ≫ Abelian.coimage.π (cokernel.π f)
          = (kernel.lift (cokernel.π f) f (cokernel.condition f) ≫ kernel.ι (cokernel.π f)) ≫
              Abelian.coimage.π (cokernel.π f) := by
            rw [kernel.lift_ι]
      _ = 0 := by
            rw [Category.assoc, cokernel.condition, comp_zero])
  hom_inv_id := by
    rw [← cancel_epi (Abelian.coimage.π (cokernel.π f)), ← Category.assoc, cokernel.π_desc,
      cokernel.π_desc, Category.comp_id]
  inv_hom_id := by
    rw [← cancel_epi (cokernel.π f), ← Category.assoc, cokernel.π_desc, cokernel.π_desc,
      Category.comp_id]

/-- Compatibility of `coimage_cokernel_iso_cokernel` with the canonical epimorphisms from `B`. -/
@[reassoc (attr := simp)]
theorem coimage_cokernel_iso_cokernel_π_hom {A B : C} (f : A ⟶ B) :
    Abelian.coimage.π (cokernel.π f) ≫ (coimage_cokernel_iso_cokernel f).hom = cokernel.π f :=
  cokernel.π_desc _ _ _

/-- Every monomorphism `m` is isomorphic to its abelian image `Abelian.image m`. -/
noncomputable def mono_iso_image {A B : C} (m : A ⟶ B) [Mono m] :
    A ≅ Abelian.image m :=
  asIso (Abelian.factorThruImage m)

/-- Every epimorphism `e` is isomorphic to its abelian coimage `Abelian.coimage e`. -/
noncomputable def epi_iso_coimage {A B : C} (e : A ⟶ B) [Epi e] :
    Abelian.coimage e ≅ B :=
  asIso (Abelian.factorThruCoimage e)

/-- Canonical isomorphism `Abelian.coimage f ≅ Abelian.image f` between coimage and image. -/
noncomputable def coimage_iso_image {A B : C} (f : A ⟶ B) :
    Abelian.coimage f ≅ Abelian.image f :=
  asIso (Abelian.coimageImageComparison f)

/-- Canonical epi-iso-mono factorization `f = coim f ≫ φ ≫ im f` of any morphism `f : A ⟶ B`
through its coimage and image. -/
theorem abelian_epi_mono_factorisation {A B : C} (f : A ⟶ B) :
    f = Abelian.coimage.π f ≫ (coimage_iso_image f).hom ≫ Abelian.image.ι f := by
  simp [coimage_iso_image]

end ImagesAndFactorizations

end Papers.arxiv_2405_10332
