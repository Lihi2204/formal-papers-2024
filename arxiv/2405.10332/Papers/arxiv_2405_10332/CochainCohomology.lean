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

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Papers.arxiv_2405_10332.AbelianCategory

/-!
# Cochain Complexes as an Abelian Category and the Cohomology Functor

This module formalizes Section 2.1 ("Sequences and Homology") of Skyler Marks, *A Categorical
Development of Right Derived Functors* (`arXiv:2405.10332v1`).

## Main declarations

* `Papers.arxiv_2405_10332.imageToKernelFactor` and
  `Papers.arxiv_2405_10332.coimageFromCokernelFactor`: factorization of `im g` through `ker f`
  and `coim f` through `cok g` whenever `g ≫ f = 0`.
* `Papers.arxiv_2405_10332.cochain_mono_degreewise`,
  `Papers.arxiv_2405_10332.cochain_epi_degreewise`, and
  `Papers.arxiv_2405_10332.cochainAbelian`: proof that `CochainComplex C ℤ` is an abelian
  category with degreewise biproducts, kernels, and cokernels, using the two-term concentrated
  test complex of the paper.
* `Papers.arxiv_2405_10332.cohomologyObj`: the `n`-th cohomology object
  `Hⁿ(A•) := cokernel (im dⁿ⁻¹ ⟶ ker dⁿ)` of a cochain complex `A•`.
* `Papers.arxiv_2405_10332.cohomologyObjIsoMathlib`: canonical isomorphism between
  `cohomologyObj K n` and Mathlib's `HomologicalComplex.homology K n`.
* `Papers.arxiv_2405_10332.IsExactAt` and
  `Papers.arxiv_2405_10332.isZero_cohomologyObj_of_isExactAt`: exactness of a composable pair
  and vanishing of cohomology at exact positions.
* `Papers.arxiv_2405_10332.cohomologyMap` and
  `Papers.arxiv_2405_10332.cohomologyFunctor`: construction of `Hⁿ(f) : Hⁿ(A•) ⟶ Hⁿ(B•)` via
  the kernel/image diagram and proof that `Hⁿ : CochainComplex C ℤ ⥤ C` is an additive functor.

## Source correspondence

* Section 2.1 (`pset.tex`, lines 827–1194): Definitions 2.1–2.5, Lemma 2.1, Theorem 2.2,
  Lemma 2.3, Figure 1, Lemma 2.4, and Theorem 2.5.
-/

@[expose] public section

namespace Papers.arxiv_2405_10332

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u

section Sequences

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Whenever `g ≫ f = 0`, `im g = ker(cok g)` factors uniquely through `ker f` via a
monomorphism `Abelian.image g ⟶ kernel f`. -/
noncomputable def imageToKernelFactor {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (hgf : g ≫ f = 0) :
    Abelian.image g ⟶ kernel f :=
  kernel.lift f (Abelian.image.ι g) (by
    rw [← cancel_epi (Abelian.factorThruImage g), ← Category.assoc, Abelian.image.fac, hgf,
      comp_zero])

/-- Compatibility of `imageToKernelFactor` with the kernel and image inclusions. -/
@[reassoc (attr := simp)]
theorem imageToKernelFactor_comp_ι {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (hgf : g ≫ f = 0) :
    imageToKernelFactor g f hgf ≫ kernel.ι f = Abelian.image.ι g :=
  kernel.lift_ι _ _ _

instance {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (hgf : g ≫ f = 0) :
    Mono (imageToKernelFactor g f hgf) :=
  mono_of_mono_fac (imageToKernelFactor_comp_ι g f hgf)

/-- Whenever `g ≫ f = 0`, `coim f = cok(ker f)` factors uniquely through `cok g` via an
epimorphism `cokernel g ⟶ Abelian.coimage f`. -/
noncomputable def coimageFromCokernelFactor {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (hgf : g ≫ f = 0) :
    cokernel g ⟶ Abelian.coimage f :=
  cokernel.desc g (Abelian.coimage.π f) (by
    rw [← cancel_mono (Abelian.factorThruCoimage f), Category.assoc, Abelian.coimage.fac, hgf,
      zero_comp])

/-- Compatibility of `coimageFromCokernelFactor` with the cokernel and coimage projections. -/
@[reassoc (attr := simp)]
theorem π_comp_coimageFromCokernelFactor {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (hgf : g ≫ f = 0) :
    cokernel.π g ≫ coimageFromCokernelFactor g f hgf = Abelian.coimage.π f :=
  cokernel.π_desc _ _ _

instance {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (hgf : g ≫ f = 0) :
    Epi (coimageFromCokernelFactor g f hgf) :=
  epi_of_epi_fac (π_comp_coimageFromCokernelFactor g f hgf)

end Sequences

section CochainAbelian

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma ne_add_one (n : ℤ) : n + 1 ≠ n := by omega

/-- Object family `⋯ ⟶ 0 ⟶ Z ⟶ Z ⟶ 0 ⟶ ⋯` supported in degrees `n` and `n + 1`. -/
noncomputable def twoTermX (n : ℤ) (Z : C) (i : ℤ) : C :=
  if i = n then Z else if i = n + 1 then Z else 0

/-- The two-term concentrated test complex `⋯ ⟶ 0 ⟶ Z ⟶ Z ⟶ 0 ⟶ ⋯` placed in degrees
`n` and `n + 1` with identity differential `𝟙 Z`, used to test monomorphisms and epimorphisms
in `CochainComplex C ℤ`. -/
noncomputable def twoTermTestComplex (n : ℤ) (Z : C) : CochainComplex C ℤ where
  X i := twoTermX n Z i
  d i j :=
    if hi : i = n then
      if hj : j = n + 1 then
        eqToHom (by simp [twoTermX, hi]) ≫ 𝟙 Z ≫ eqToHom (by simp [twoTermX, hj, ne_add_one n])
      else 0
    else 0
  shape i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    by_cases hi : i = n <;> by_cases hj : j = n + 1 <;> simp_all
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    by_cases hi : i = n <;> by_cases hj : j = n + 1 <;> simp_all

/-- Canonical isomorphism `(twoTermTestComplex n Z).X n ≅ Z`. -/
noncomputable def twoTermIso₀ (n : ℤ) (Z : C) : (twoTermTestComplex n Z).X n ≅ Z where
  hom := eqToHom (by dsimp [twoTermTestComplex]; simp [twoTermX])
  inv := eqToHom (by dsimp [twoTermTestComplex]; simp [twoTermX])

/-- Canonical isomorphism `(twoTermTestComplex n Z).X (n + 1) ≅ Z`. -/
noncomputable def twoTermIso₁ (n : ℤ) (Z : C) : (twoTermTestComplex n Z).X (n + 1) ≅ Z where
  hom := eqToHom (by dsimp [twoTermTestComplex]; simp [twoTermX, ne_add_one n])
  inv := eqToHom (by dsimp [twoTermTestComplex]; simp [twoTermX, ne_add_one n])

@[simp]
lemma twoTermTestComplex_d_eq (n : ℤ) (Z : C) :
    (twoTermTestComplex n Z).d n (n + 1) =
      (twoTermIso₀ n Z).hom ≫ (twoTermIso₁ n Z).inv := by
  dsimp [twoTermTestComplex, twoTermIso₀, twoTermIso₁]
  simp [twoTermX, ne_add_one n]

@[simp]
lemma twoTermTestComplex_d_eq_zero (n : ℤ) (Z : C) {i j : ℤ} (h : ¬(i = n ∧ j = n + 1)) :
    (twoTermTestComplex n Z).d i j = 0 := by
  dsimp [twoTermTestComplex]
  by_cases hi : i = n <;> by_cases hj : j = n + 1 <;> simp_all <;> rfl

/-- The cochain map `twoTermTestComplex n Z ⟶ A` induced by `u : Z ⟶ A.X n`, given by `u` in
degree `n`, `u ≫ A.d n (n + 1)` in degree `n + 1`, and `0` elsewhere. -/
noncomputable def twoTermTestHomTo (A : CochainComplex C ℤ) (n : ℤ) {Z : C} (u : Z ⟶ A.X n) :
    twoTermTestComplex n Z ⟶ A where
  f i :=
    if hi : i = n then
      eqToHom (by rw [hi]) ≫ (twoTermIso₀ n Z).hom ≫ u ≫ eqToHom (by rw [hi])
    else if hi' : i = n + 1 then
      eqToHom (by rw [hi']) ≫ (twoTermIso₁ n Z).hom ≫
        (u ≫ A.d n (n + 1)) ≫ eqToHom (by rw [hi'])
    else 0
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    by_cases hi : i = n
    · subst i
      subst j
      simp [ne_add_one n]
    · by_cases hi' : i = n + 1
      · subst i
        subst j
        have h1 : n + 1 ≠ n := ne_add_one n
        have h2 : n + 1 + 1 ≠ n := by omega
        have h3 : n + 1 + 1 ≠ n + 1 := ne_add_one (n + 1)
        simp [h1, h2, h3]
      · simp [hi, hi']

/-- The dual cochain map `B ⟶ twoTermTestComplex (n - 1) Z` induced by `v : B.X n ⟶ Z`, given
by `B.d (n - 1) n ≫ v` in degree `n - 1`, `v` in degree `n`, and `0` elsewhere. -/
noncomputable def twoTermTestHomFrom (B : CochainComplex C ℤ) (n : ℤ) {Z : C} (v : B.X n ⟶ Z) :
    B ⟶ twoTermTestComplex (n - 1) Z where
  f i :=
    if hi : i = n - 1 then
      eqToHom (by rw [hi]) ≫ (B.d (n - 1) n ≫ v) ≫ (twoTermIso₀ (n - 1) Z).inv ≫
        eqToHom (by rw [hi])
    else if hi' : i = n then
      have hsucc : n - 1 + 1 = n := by omega
      eqToHom (by rw [hi']) ≫ v ≫ (twoTermIso₁ (n - 1) Z).inv ≫
        eqToHom (by rw [hsucc, hi'])
    else 0
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    by_cases hi : i = n - 1
    · subst i
      subst j
      have heq : n - 1 + 1 = n := by omega
      have hne : n ≠ n - 1 := by omega
      simp [heq, hne]
    · by_cases hi0 : i = n - 1 - 1
      · subst i
        subst j
        have h1 : n - 1 - 1 ≠ n - 1 := by omega
        have h2 : n - 1 - 1 ≠ n := by omega
        have hj' : n - 1 - 1 + 1 = n - 1 := by omega
        simp [h1, h2, hj']
      · by_cases hi' : i = n
        · subst i
          subst j
          have hne1 : n ≠ n - 1 := by omega
          have hne2 : n + 1 ≠ n - 1 := by omega
          have hne3 : n + 1 ≠ n := ne_add_one n
          simp [hne1, hne2, hne3]
        · have hj1 : j ≠ n - 1 := by omega
          have hj2 : j ≠ n := by omega
          simp [hi, hi', hj1, hj2]

/-- Every monomorphism in `CochainComplex C ℤ` is degreewise monic, proved via
`twoTermTestComplex`. -/
theorem cochain_mono_degreewise {A B : CochainComplex C ℤ} (m : A ⟶ B) [Mono m] (n : ℤ) :
    Mono (m.f n) := by
  rw [mono_iff_comp_eq_zero]
  intro Z u hu
  have hcomp : twoTermTestHomTo A n u ≫ m = 0 := by
    ext i
    dsimp [twoTermTestHomTo]
    by_cases hi : i = n
    · subst i
      simp [hu]
    · by_cases hi' : i = n + 1
      · subst i
        have hne : n + 1 ≠ n := ne_add_one n
        simp only [hne, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
        calc
          ((twoTermIso₁ n Z).hom ≫ u ≫ A.d n (n + 1)) ≫ m.f (n + 1)
              = (twoTermIso₁ n Z).hom ≫ u ≫ A.d n (n + 1) ≫ m.f (n + 1) := by
                  simp only [Category.assoc]
          _ = (twoTermIso₁ n Z).hom ≫ u ≫ m.f n ≫ B.d n (n + 1) := by rw [m.comm n (n + 1)]
          _ = (twoTermIso₁ n Z).hom ≫ (u ≫ m.f n) ≫ B.d n (n + 1) := by
                  simp only [Category.assoc]
          _ = 0 := by rw [hu, zero_comp, comp_zero]
      · simp [hi, hi']
  have hzero : twoTermTestHomTo A n u = 0 := (mono_iff_comp_eq_zero m).mp inferInstance _ hcomp
  have hdeg := congr_arg (fun φ : twoTermTestComplex n Z ⟶ A => (twoTermIso₀ n Z).inv ≫ φ.f n) hzero
  simpa [twoTermTestHomTo] using hdeg

/-- Every epimorphism in `CochainComplex C ℤ` is degreewise epi, proved via
`twoTermTestComplex`. -/
theorem cochain_epi_degreewise {A B : CochainComplex C ℤ} (e : A ⟶ B) [Epi e] (n : ℤ) :
    Epi (e.f n) := by
  rw [epi_iff_comp_eq_zero]
  intro Z v hv
  have hcomp : e ≫ twoTermTestHomFrom B n v = 0 := by
    ext i
    dsimp [twoTermTestHomFrom]
    by_cases hi : i = n - 1
    · subst i
      simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
      calc
        e.f (n - 1) ≫ (B.d (n - 1) n ≫ v) ≫ (twoTermIso₀ (n - 1) Z).inv
            = ((e.f (n - 1) ≫ B.d (n - 1) n) ≫ v) ≫ (twoTermIso₀ (n - 1) Z).inv := by
                simp only [Category.assoc]
        _ = ((A.d (n - 1) n ≫ e.f n) ≫ v) ≫ (twoTermIso₀ (n - 1) Z).inv := by
                rw [e.comm (n - 1) n]
        _ = (A.d (n - 1) n ≫ (e.f n ≫ v)) ≫ (twoTermIso₀ (n - 1) Z).inv := by
                simp only [Category.assoc]
        _ = 0 := by rw [hv, comp_zero, zero_comp]
    · by_cases hi' : i = n
      · subst i
        have hne : n ≠ n - 1 := by omega
        simp only [hne, ↓reduceDIte, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% hv, zero_comp]
      · simp [hi, hi']
  have hzero : twoTermTestHomFrom B n v = 0 := (epi_iff_comp_eq_zero e).mp inferInstance _ hcomp
  have hsucc : n = n - 1 + 1 := by omega
  have hdeg := congr_arg
    (fun φ : B ⟶ twoTermTestComplex (n - 1) Z =>
      φ.f n ≫ eqToHom (congr_arg (twoTermTestComplex (n - 1) Z).X hsucc) ≫
        (twoTermIso₁ (n - 1) Z).hom)
    hzero
  have hne : n ≠ n - 1 := by omega
  simpa [twoTermTestHomFrom, hne] using hdeg

end CochainAbelian

/-- The category `CochainComplex C ℤ` of cochain complexes in an abelian category `C` is
abelian (with degreewise biproducts, kernels, and cokernels). -/
@[instance_reducible]
noncomputable def cochainAbelian (C : Type u) [Category.{v} C] [Abelian C] :
    Abelian (CochainComplex C ℤ) :=
  inferInstance

section Cohomology

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The canonical monomorphism `im dⁿ⁻¹ ⟶ ker dⁿ` from the image of the incoming differential
`K.d (n - 1) n` into the kernel of the outgoing differential `K.d n (n + 1)`. -/
noncomputable def cohomologyInclusion (K : CochainComplex C ℤ) (n : ℤ) :
    Abelian.image (K.d (n - 1) n) ⟶ kernel (K.d n (n + 1)) :=
  imageToKernelFactor (K.d (n - 1) n) (K.d n (n + 1)) (K.d_comp_d (n - 1) n (n + 1))

/-- Compatibility of `cohomologyInclusion` with the kernel and image inclusions. -/
@[reassoc (attr := simp)]
theorem cohomologyInclusion_comp_ι (K : CochainComplex C ℤ) (n : ℤ) :
    cohomologyInclusion K n ≫ kernel.ι (K.d n (n + 1)) = Abelian.image.ι (K.d (n - 1) n) :=
  imageToKernelFactor_comp_ι _ _ _

/-- The `n`-th cohomology object `Hⁿ(K) := cokernel (im dⁿ⁻¹ ⟶ ker dⁿ)` of a cochain complex
`K : CochainComplex C ℤ`. -/
noncomputable abbrev cohomologyObj (K : CochainComplex C ℤ) (n : ℤ) : C :=
  cokernel (cohomologyInclusion K n)

/-- Canonical projection `kernel (K.d n (n + 1)) ⟶ cohomologyObj K n`. -/
noncomputable abbrev cohomologyPi (K : CochainComplex C ℤ) (n : ℤ) :
    kernel (K.d n (n + 1)) ⟶ cohomologyObj K n :=
  cokernel.π (cohomologyInclusion K n)

/-- Canonical isomorphism `kernel (K.d n (n + 1)) ≅ HomologicalComplex.cycles K n`. -/
noncomputable def kernelIsoCycles (K : CochainComplex C ℤ) (n : ℤ) :
    kernel (K.d n (n + 1)) ≅ HomologicalComplex.cycles K n :=
  IsLimit.conePointUniqueUpToIso (kernelIsKernel (K.d n (n + 1)))
    (HomologicalComplex.cyclesIsKernel K n (n + 1) (by simp))

@[reassoc (attr := simp)]
theorem kernelIsoCycles_hom_iCycles (K : CochainComplex C ℤ) (n : ℤ) :
    (kernelIsoCycles K n).hom ≫ HomologicalComplex.iCycles K n =
      kernel.ι (K.d n (n + 1)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem kernelIsoCycles_inv_ι (K : CochainComplex C ℤ) (n : ℤ) :
    (kernelIsoCycles K n).inv ≫ kernel.ι (K.d n (n + 1)) =
      HomologicalComplex.iCycles K n :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

/-- Canonical isomorphism `cohomologyObj K n ≅ HomologicalComplex.homology K n` relating the
paper's quotient `ker dⁿ / im dⁿ⁻¹` to Mathlib's `HomologicalComplex.homology`. -/
noncomputable def cohomologyObjIsoMathlib (K : CochainComplex C ℤ) (n : ℤ) :
    cohomologyObj K n ≅ HomologicalComplex.homology K n := by
  have hfac : Abelian.factorThruImage (K.d (n - 1) n) ≫
      cohomologyInclusion K n ≫ (kernelIsoCycles K n).hom =
      HomologicalComplex.toCycles K (n - 1) n := by
    rw [← cancel_mono (HomologicalComplex.iCycles K n), Category.assoc,
      Category.assoc, kernelIsoCycles_hom_iCycles, cohomologyInclusion, imageToKernelFactor_comp_ι,
      Abelian.image.fac, HomologicalComplex.toCycles_i]
  have hw₁ : cohomologyInclusion K n ≫
      (kernelIsoCycles K n).hom ≫ HomologicalComplex.homologyπ K n = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage (K.d (n - 1) n)), comp_zero,
      reassoc_of% hfac, HomologicalComplex.toCycles_comp_homologyπ]
  have hw₂ : HomologicalComplex.toCycles K (n - 1) n ≫
      (kernelIsoCycles K n).inv ≫ cohomologyPi K n = 0 := by
    rw [← hfac, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      cokernel.condition, comp_zero]
  let hcolim : IsColimit (CokernelCofork.ofπ (HomologicalComplex.homologyπ K n)
      (HomologicalComplex.toCycles_comp_homologyπ K (n - 1) n)) :=
    HomologicalComplex.homologyIsCokernel K (n - 1) n (by simp)
  let invHom : HomologicalComplex.homology K n ⟶ cohomologyObj K n :=
    Cofork.IsColimit.desc hcolim
      ((kernelIsoCycles K n).inv ≫ cohomologyPi K n) (by rw [hw₂, zero_comp])
  have hinv : HomologicalComplex.homologyπ K n ≫ invHom =
      (kernelIsoCycles K n).inv ≫ cohomologyPi K n :=
    Cofork.IsColimit.π_desc hcolim
  refine
    { hom := cokernel.desc (cohomologyInclusion K n)
        ((kernelIsoCycles K n).hom ≫ HomologicalComplex.homologyπ K n) hw₁
      inv := invHom
      hom_inv_id := by
        rw [← cancel_epi (cohomologyPi K n), ← Category.assoc, cokernel.π_desc,
          Category.assoc, hinv, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (HomologicalComplex.homologyπ K n), ← Category.assoc,
          hinv, Category.assoc, cokernel.π_desc, Iso.inv_hom_id_assoc, Category.comp_id] }

@[reassoc (attr := simp)]
theorem cohomologyPi_comp_isoMathlib_hom (K : CochainComplex C ℤ) (n : ℤ) :
    cohomologyPi K n ≫ (cohomologyObjIsoMathlib K n).hom =
      (kernelIsoCycles K n).hom ≫ HomologicalComplex.homologyπ K n :=
  cokernel.π_desc _ _ _

/-- A composable pair `A ⟶ B ⟶ C'` in an abelian category is exact at `B` if `f ≫ g = 0` and
the canonical monomorphism `im f ⟶ ker g` is an isomorphism. -/
def IsExactAt {A B C' : C} (f : A ⟶ B) (g : B ⟶ C') : Prop :=
  ∃ (hfg : f ≫ g = 0), IsIso (imageToKernelFactor f g hfg)

/-- If a cochain complex `K` is exact at `K.X n`, then `cohomologyObj K n` is a zero object. -/
theorem isZero_cohomologyObj_of_isExactAt (K : CochainComplex C ℤ) (n : ℤ)
    (hex : IsExactAt (K.d (n - 1) n) (K.d n (n + 1))) :
    IsZero (cohomologyObj K n) := by
  rcases hex with ⟨_, hiso⟩
  have : IsIso (cohomologyInclusion K n) := hiso
  exact isZero_cokernel_of_isIso (cohomologyInclusion K n)

/-- Induced morphism `α : kernel (A.d n (n + 1)) ⟶ kernel (B.d n (n + 1))` on cycles from a
cochain map `f : A ⟶ B`. -/
noncomputable def cohomologyKernelMap {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    kernel (A.d n (n + 1)) ⟶ kernel (B.d n (n + 1)) :=
  kernel.lift (B.d n (n + 1)) (kernel.ι (A.d n (n + 1)) ≫ f.f n) (by
    rw [Category.assoc, f.comm n (n + 1), ← Category.assoc, kernel.condition, zero_comp])

@[reassoc (attr := simp)]
theorem cohomologyKernelMap_comp_ι {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cohomologyKernelMap f n ≫ kernel.ι (B.d n (n + 1)) =
      kernel.ι (A.d n (n + 1)) ≫ f.f n :=
  kernel.lift_ι _ _ _

/-- Induced morphism `β : Abelian.image (A.d (n - 1) n) ⟶ Abelian.image (B.d (n - 1) n)` on
coboundaries from a cochain map `f : A ⟶ B`. -/
noncomputable def cohomologyImageMap {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    Abelian.image (A.d (n - 1) n) ⟶ Abelian.image (B.d (n - 1) n) :=
  kernel.lift (cokernel.π (B.d (n - 1) n)) (Abelian.image.ι (A.d (n - 1) n) ≫ f.f n) (by
    rw [← cancel_epi (Abelian.factorThruImage (A.d (n - 1) n)), comp_zero]
    calc
      Abelian.factorThruImage (A.d (n - 1) n) ≫
          (Abelian.image.ι (A.d (n - 1) n) ≫ f.f n) ≫ cokernel.π (B.d (n - 1) n)
          = ((Abelian.factorThruImage (A.d (n - 1) n) ≫ Abelian.image.ι (A.d (n - 1) n)) ≫
              f.f n) ≫ cokernel.π (B.d (n - 1) n) := by
            simp only [Category.assoc]
      _ = (A.d (n - 1) n ≫ f.f n) ≫ cokernel.π (B.d (n - 1) n) := by
            rw [Abelian.image.fac]
      _ = (f.f (n - 1) ≫ B.d (n - 1) n) ≫ cokernel.π (B.d (n - 1) n) := by
            rw [← f.comm (n - 1) n]
      _ = 0 := by
            rw [Category.assoc, cokernel.condition, comp_zero])

@[reassoc (attr := simp)]
theorem cohomologyImageMap_comp_ι {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cohomologyImageMap f n ≫ Abelian.image.ι (B.d (n - 1) n) =
      Abelian.image.ι (A.d (n - 1) n) ≫ f.f n :=
  kernel.lift_ι _ _ _

/-- Commutativity `β ≫ a' = a ≫ α` in the diagram constructing `Hⁿ(f)`. -/
@[reassoc]
theorem cohomologyImageMap_comp_inclusion {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cohomologyImageMap f n ≫ cohomologyInclusion B n =
      cohomologyInclusion A n ≫ cohomologyKernelMap f n := by
  rw [← cancel_mono (kernel.ι (B.d n (n + 1))), Category.assoc, Category.assoc,
    cohomologyInclusion, imageToKernelFactor_comp_ι, cohomologyImageMap_comp_ι,
    cohomologyKernelMap_comp_ι, cohomologyInclusion, imageToKernelFactor_comp_ι_assoc]

/-- The induced morphism on cohomology `Hⁿ(f) : cohomologyObj A n ⟶ cohomologyObj B n` for a
cochain map `f : A ⟶ B`. -/
noncomputable def cohomologyMap {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cohomologyObj A n ⟶ cohomologyObj B n :=
  cokernel.desc (cohomologyInclusion A n) (cohomologyKernelMap f n ≫ cohomologyPi B n) (by
    rw [← Category.assoc, ← cohomologyImageMap_comp_inclusion, Category.assoc,
      cokernel.condition, comp_zero])

@[reassoc (attr := simp)]
theorem cohomologyPi_comp_cohomologyMap {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cohomologyPi A n ≫ cohomologyMap f n = cohomologyKernelMap f n ≫ cohomologyPi B n :=
  cokernel.π_desc _ _ _

/-- `cohomologyMap` preserves identity cochain maps. -/
@[simp]
theorem cohomologyMap_id (A : CochainComplex C ℤ) (n : ℤ) :
    cohomologyMap (𝟙 A) n = 𝟙 (cohomologyObj A n) := by
  rw [← cancel_epi (cohomologyPi A n), cohomologyPi_comp_cohomologyMap, Category.comp_id]
  have hker : cohomologyKernelMap (𝟙 A) n = 𝟙 (kernel (A.d n (n + 1))) := by
    rw [← cancel_mono (kernel.ι (A.d n (n + 1))), cohomologyKernelMap_comp_ι, Category.id_comp]
    simp
  rw [hker, Category.id_comp]

/-- `cohomologyMap` preserves composition of cochain maps. -/
@[simp]
theorem cohomologyMap_comp {A B D : CochainComplex C ℤ} (f : A ⟶ B) (g : B ⟶ D) (n : ℤ) :
    cohomologyMap (f ≫ g) n = cohomologyMap f n ≫ cohomologyMap g n := by
  rw [← cancel_epi (cohomologyPi A n), cohomologyPi_comp_cohomologyMap,
    cohomologyPi_comp_cohomologyMap_assoc, cohomologyPi_comp_cohomologyMap]
  have hker : cohomologyKernelMap (f ≫ g) n =
      cohomologyKernelMap f n ≫ cohomologyKernelMap g n := by
    rw [← cancel_mono (kernel.ι (D.d n (n + 1))), cohomologyKernelMap_comp_ι, Category.assoc,
      cohomologyKernelMap_comp_ι, cohomologyKernelMap_comp_ι_assoc]
    simp
  rw [hker, Category.assoc]

/-- `cohomologyMap` preserves addition of cochain maps. -/
@[simp]
theorem cohomologyMap_add {A B : CochainComplex C ℤ} (f g : A ⟶ B) (n : ℤ) :
    cohomologyMap (f + g) n = cohomologyMap f n + cohomologyMap g n := by
  rw [← cancel_epi (cohomologyPi A n), cohomologyPi_comp_cohomologyMap, Preadditive.comp_add,
    cohomologyPi_comp_cohomologyMap, cohomologyPi_comp_cohomologyMap, ← Preadditive.add_comp]
  have hker : cohomologyKernelMap (f + g) n =
      cohomologyKernelMap f n + cohomologyKernelMap g n := by
    rw [← cancel_mono (kernel.ι (B.d n (n + 1))), cohomologyKernelMap_comp_ι,
      Preadditive.add_comp, cohomologyKernelMap_comp_ι, cohomologyKernelMap_comp_ι,
      HomologicalComplex.add_f_apply, Preadditive.comp_add]
  rw [hker]

end Cohomology

/-- The `n`-th cohomology functor `Hⁿ : CochainComplex C ℤ ⥤ C`. -/
noncomputable def cohomologyFunctor (C : Type u) [Category.{v} C] [Abelian C] (n : ℤ) :
    CochainComplex C ℤ ⥤ C where
  obj K := cohomologyObj K n
  map f := cohomologyMap f n
  map_id A := cohomologyMap_id A n
  map_comp f g := cohomologyMap_comp f g n

section Cohomology

variable {C : Type u} [Category.{v} C] [Abelian C]

@[simp]
theorem cohomologyFunctor_obj (n : ℤ) (K : CochainComplex C ℤ) :
    (cohomologyFunctor C n).obj K = cohomologyObj K n :=
  rfl

@[simp]
theorem cohomologyFunctor_map {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    (cohomologyFunctor C n).map f = cohomologyMap f n :=
  rfl

/-- `cohomologyFunctor C n` is an additive functor. -/
instance (n : ℤ) : (cohomologyFunctor C n).Additive where
  map_add := cohomologyMap_add _ _ n

/-- Naturality of `cohomologyObjIsoMathlib` with respect to cochain maps `f : A ⟶ B`. -/
@[reassoc]
theorem cohomologyMap_naturality_mathlib {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cohomologyMap f n ≫ (cohomologyObjIsoMathlib B n).hom =
      (cohomologyObjIsoMathlib A n).hom ≫
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map f := by
  change cohomologyMap f n ≫ (cohomologyObjIsoMathlib B n).hom =
    (cohomologyObjIsoMathlib A n).hom ≫ HomologicalComplex.homologyMap f n
  rw [← cancel_epi (cohomologyPi A n), cohomologyPi_comp_cohomologyMap_assoc,
    cohomologyPi_comp_isoMathlib_hom, cohomologyPi_comp_isoMathlib_hom_assoc]
  have hcycles : cohomologyKernelMap f n ≫ (kernelIsoCycles B n).hom =
      (kernelIsoCycles A n).hom ≫ HomologicalComplex.cyclesMap f n := by
    rw [← cancel_mono (HomologicalComplex.iCycles B n), Category.assoc,
      kernelIsoCycles_hom_iCycles, cohomologyKernelMap_comp_ι, Category.assoc,
      HomologicalComplex.cyclesMap_i, kernelIsoCycles_hom_iCycles_assoc]
  rw [reassoc_of% hcycles, HomologicalComplex.homologyπ_naturality]

end Cohomology

end Papers.arxiv_2405_10332
