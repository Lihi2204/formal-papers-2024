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

public import Papers.arxiv_2405_10332.CochainCohomology
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Injective Resolutions and Right Derived Functors

This module formalizes Section 2.2 ("Injective Resolutions") and Section 2.3 ("Derived Functors")
of Skyler Marks, *A Categorical Development of Right Derived Functors* (`arXiv:2405.10332v1`),
connected directly to Mathlib's `CategoryTheory.InjectiveResolution` and
`CategoryTheory.Functor.rightDerived`.

## Main declarations

* `Papers.arxiv_2405_10332.isIso_coimageFromCokernelFactor_of_isExactAt`: Lemma 2.3 (dual
  exactness characterization `cokernel.π f = a ≫ Abelian.coimage.π g`).
* `Papers.arxiv_2405_10332.isExactAt_zero_left_iff_mono` and
  `Papers.arxiv_2405_10332.isExactAt_zero_right_iff_epi`: Lemma 2.4 (characterization of
  monomorphisms and epimorphisms via exactness of `0 ⟶ A ⟶ B` and `A ⟶ B ⟶ 0`).
* `Papers.arxiv_2405_10332.nextInjectiveStep` and
  `Papers.arxiv_2405_10332.exists_injectiveResolution`: Theorem 2.3 (existence of injective
  resolutions in an abelian category with enough injectives).
* `Papers.arxiv_2405_10332.CochainHomotopy`, `Papers.arxiv_2405_10332.comparisonLift`, and
  `Papers.arxiv_2405_10332.comparisonHomotopy`: Definition 2.8 and Theorem 2.4 (the Comparison
  Lemma).
* `Papers.arxiv_2405_10332.cohomologyMap_extendNat_eq_of_homotopy`: homotopy invariance of
  cohomology on `ℕ`-indexed cochain complexes.
* `Papers.arxiv_2405_10332.rightDerivedObjWith`, `Papers.arxiv_2405_10332.rightDerivedMapWith`,
  `Papers.arxiv_2405_10332.rightDerivedFunctorWith`: Definition 2.9 and Theorem 2.5 (the `n`-th
  right derived functor is a well-defined additive functor).
* `Papers.arxiv_2405_10332.rightDerivedObjIsoOfResolutions`: Theorem 2.6 (independence of
  `RⁿF(A)` from the choice of injective resolution up to canonical isomorphism).
* `Papers.arxiv_2405_10332.rightDerivedObjWithIsoMathlib`: canonical isomorphism identifying
  `rightDerivedFunctorWith res F n` with Mathlib's `F.rightDerived n`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10332

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe v u v' u'

section ExactSequencesMore

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Lemma 2.3 (`\ref{coimage}`): if `A ⟶ B ⟶ C'` is exact at `B`, then the canonical morphism
`coimageFromCokernelFactor f g hfg : cokernel f ⟶ Abelian.coimage g` is an isomorphism. -/
theorem isIso_coimageFromCokernelFactor_of_isExactAt {A B C' : C} (f : A ⟶ B) (g : B ⟶ C')
    (hex : IsExactAt f g) :
    IsIso (coimageFromCokernelFactor f g hex.1) := by
  rcases hex with ⟨hfg, hiso⟩
  let e₁ : cokernel f ≅ cokernel (Abelian.image.ι f) :=
    { hom := cokernel.desc f (cokernel.π (Abelian.image.ι f)) (by
        calc
          f ≫ cokernel.π (Abelian.image.ι f)
              = (Abelian.factorThruImage f ≫ Abelian.image.ι f) ≫
                  cokernel.π (Abelian.image.ι f) := by
                    rw [Abelian.image.fac]
          _ = 0 := by
                rw [Category.assoc, cokernel.condition, comp_zero])
      inv := cokernel.desc (Abelian.image.ι f) (cokernel.π f) (by
        rw [← cancel_epi (Abelian.factorThruImage f), comp_zero, ← Category.assoc,
          Abelian.image.fac, cokernel.condition])
      hom_inv_id := by
        rw [← cancel_epi (cokernel.π f), ← Category.assoc, cokernel.π_desc,
          cokernel.π_desc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (cokernel.π (Abelian.image.ι f)), ← Category.assoc,
          cokernel.π_desc, cokernel.π_desc, Category.comp_id] }
  let hom₂ : cokernel (Abelian.image.ι f) ⟶ Abelian.coimage g :=
    cokernel.desc (Abelian.image.ι f) (Abelian.coimage.π g) (by
      calc
        Abelian.image.ι f ≫ Abelian.coimage.π g
            = (imageToKernelFactor f g hfg ≫ kernel.ι g) ≫ Abelian.coimage.π g := by
                rw [imageToKernelFactor_comp_ι]
        _ = 0 := by
              rw [Category.assoc]
              have hk : kernel.ι g ≫ Abelian.coimage.π g = 0 := cokernel.condition (kernel.ι g)
              rw [hk, comp_zero])
  let inv₂ : Abelian.coimage g ⟶ cokernel (Abelian.image.ι f) :=
    cokernel.desc (kernel.ι g) (cokernel.π (Abelian.image.ι f)) (by
      rw [← cancel_epi (imageToKernelFactor f g hfg), comp_zero, ← Category.assoc,
        imageToKernelFactor_comp_ι, cokernel.condition])
  let e₂ : cokernel (Abelian.image.ι f) ≅ Abelian.coimage g :=
    { hom := hom₂
      inv := inv₂
      hom_inv_id := by
        rw [← cancel_epi (cokernel.π (Abelian.image.ι f)), ← Category.assoc]
        dsimp [hom₂, inv₂]
        rw [cokernel.π_desc]
        change Abelian.coimage.π g ≫ cokernel.desc (kernel.ι g) _ _ = _
        rw [cokernel.π_desc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (Abelian.coimage.π g), ← Category.assoc]
        dsimp [hom₂, inv₂]
        rw [cokernel.π_desc, cokernel.π_desc, Category.comp_id] }
  have heq : coimageFromCokernelFactor f g hfg = (e₁ ≪≫ e₂).hom := by
    rw [← cancel_epi (cokernel.π f), π_comp_coimageFromCokernelFactor]
    dsimp [e₁, e₂, hom₂]
    rw [cokernel.π_desc_assoc, cokernel.π_desc]
  rw [heq]
  infer_instance

/-- Factorization of `Abelian.coimage.π g` through `cokernel.π f` (and `cokernel.π f` via the
inverse of `coimageFromCokernelFactor`) when `A ⟶ B ⟶ C'` is exact at `B` (Lemma 2.3). -/
@[reassoc]
theorem cokernel_pi_eq_of_isExactAt {A B C' : C} (f : A ⟶ B) (g : B ⟶ C')
    (hex : IsExactAt f g) :
    have : IsIso (coimageFromCokernelFactor f g hex.1) :=
      isIso_coimageFromCokernelFactor_of_isExactAt f g hex
    cokernel.π f =
      Abelian.coimage.π g ≫ inv (coimageFromCokernelFactor f g hex.1) := by
  have : IsIso (coimageFromCokernelFactor f g hex.1) :=
    isIso_coimageFromCokernelFactor_of_isExactAt f g hex
  change cokernel.π f =
    Abelian.coimage.π g ≫ inv (coimageFromCokernelFactor f g hex.1)
  rw [← π_comp_coimageFromCokernelFactor f g hex.1, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- Lemma 2.4 (`\ref{insur}`), part 1: `0 ⟶ A ⟶ B` is exact at `A` if and only if `f : A ⟶ B`
is a monomorphism. -/
theorem isExactAt_zero_left_iff_mono {A B : C} (f : A ⟶ B) :
    IsExactAt (0 : (0 : C) ⟶ A) f ↔ Mono f := by
  have himZero : IsZero (Abelian.image (0 : (0 : C) ⟶ A)) := by
    have himι : Abelian.image.ι (0 : (0 : C) ⟶ A) = 0 := by
      rw [← cancel_epi (Abelian.factorThruImage (0 : (0 : C) ⟶ A)), Abelian.image.fac, comp_zero]
    have hid : 𝟙 (Abelian.image (0 : (0 : C) ⟶ A)) = 0 := by
      rw [← cancel_mono (Abelian.image.ι (0 : (0 : C) ⟶ A)), himι, comp_zero, zero_comp]
    exact (IsZero.iff_id_eq_zero _).mpr hid
  constructor
  · intro hex
    rcases hex with ⟨h0f, hiso⟩
    rw [mono_iff_kernel_isZero]
    exact IsZero.of_iso himZero (asIso (imageToKernelFactor (0 : (0 : C) ⟶ A) f h0f)).symm
  · intro hf
    refine ⟨zero_comp, ?_⟩
    have hker : IsZero (kernel f) := (mono_iff_kernel_isZero f).mp hf
    exact ⟨⟨0, himZero.eq_of_src _ _, hker.eq_of_src _ _⟩⟩

/-- Lemma 2.4 (`\ref{insur}`), part 2: `A ⟶ B ⟶ 0` is exact at `B` if and only if `f : A ⟶ B`
is an epimorphism. -/
theorem isExactAt_zero_right_iff_epi {A B : C} (f : A ⟶ B) :
    IsExactAt f (0 : B ⟶ (0 : C)) ↔ Epi f := by
  constructor
  · intro hex
    have hiso := isIso_coimageFromCokernelFactor_of_isExactAt f (0 : B ⟶ (0 : C)) hex
    rw [epi_iff_cokernel_isZero]
    have hzeroCoim : IsZero (Abelian.coimage (0 : B ⟶ (0 : C))) := by
      have hcoimπ : Abelian.coimage.π (0 : B ⟶ (0 : C)) = 0 := by
        rw [← cancel_mono (Abelian.factorThruCoimage (0 : B ⟶ (0 : C))),
          Abelian.coimage.fac, zero_comp]
      have hid : 𝟙 (Abelian.coimage (0 : B ⟶ (0 : C))) = 0 := by
        rw [← cancel_epi (Abelian.coimage.π (0 : B ⟶ (0 : C))), hcoimπ, zero_comp, comp_zero]
      exact (IsZero.iff_id_eq_zero _).mpr hid
    exact IsZero.of_iso hzeroCoim (asIso (coimageFromCokernelFactor f (0 : B ⟶ (0 : C)) hex.1))
  · intro hf
    refine ⟨comp_zero, ?_⟩
    have hepiIm : Epi (Abelian.image.ι f) :=
      epi_of_epi_fac (Abelian.image.fac f)
    have hisoIm : IsIso (Abelian.image.ι f) := isIso_of_mono_of_epi (Abelian.image.ι f)
    have hisoKer : IsIso (kernel.ι (0 : B ⟶ (0 : C))) := kernel.ι_of_zero rfl
    have hfac : imageToKernelFactor f (0 : B ⟶ (0 : C)) comp_zero ≫
        kernel.ι (0 : B ⟶ (0 : C)) = Abelian.image.ι f :=
      imageToKernelFactor_comp_ι f (0 : B ⟶ (0 : C)) comp_zero
    have : IsIso (imageToKernelFactor f (0 : B ⟶ (0 : C)) comp_zero ≫
        kernel.ι (0 : B ⟶ (0 : C))) := by
      rw [hfac]
      exact hisoIm
    exact IsIso.of_isIso_comp_right (imageToKernelFactor f (0 : B ⟶ (0 : C)) comp_zero)
      (kernel.ι (0 : B ⟶ (0 : C)))

end ExactSequencesMore

section InjectiveResolutions

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

/-- The inductive differential `d^{n+1} := cokernel.π d^n ≫ Injective.ι (cokernel d^n)` in the
construction of an injective resolution (Theorem 2.3). -/
noncomputable def nextInjectiveStep {X Y : C} (d : X ⟶ Y) :
    Y ⟶ Injective.under (cokernel d) :=
  cokernel.π d ≫ Injective.ι (cokernel d)

@[reassoc (attr := simp)]
theorem comp_nextInjectiveStep {X Y : C} (d : X ⟶ Y) :
    d ≫ nextInjectiveStep d = 0 := by
  dsimp [nextInjectiveStep]
  rw [cokernel.condition_assoc, zero_comp]

/-- Exactness of each inductive step `X ⟶ Y ⟶ Injective.under (cokernel d)` in Theorem 2.3. -/
theorem isExactAt_nextInjectiveStep {X Y : C} (d : X ⟶ Y) :
    IsExactAt d (nextInjectiveStep d) := by
  refine ⟨comp_nextInjectiveStep d, ?_⟩
  have hker_zero : kernel.ι (nextInjectiveStep d) ≫ cokernel.π d = 0 := by
    rw [← cancel_mono (Injective.ι (cokernel d)), Category.assoc, zero_comp]
    exact kernel.condition (nextInjectiveStep d)
  let invMor : kernel (nextInjectiveStep d) ⟶ Abelian.image d :=
    kernel.lift (cokernel.π d) (kernel.ι (nextInjectiveStep d)) hker_zero
  have hinv_ι : invMor ≫ Abelian.image.ι d = kernel.ι (nextInjectiveStep d) :=
    kernel.lift_ι (cokernel.π d) (kernel.ι (nextInjectiveStep d)) hker_zero
  refine ⟨⟨invMor, ?_, ?_⟩⟩
  · rw [← cancel_mono (Abelian.image.ι d), Category.assoc, hinv_ι,
      imageToKernelFactor_comp_ι, Category.id_comp]
  · rw [← cancel_mono (kernel.ι (nextInjectiveStep d)), Category.assoc,
      imageToKernelFactor_comp_ι, hinv_ι, Category.id_comp]

/-- Theorem 2.3: every object `A` in an abelian category with enough injectives admits an
injective resolution (`CategoryTheory.InjectiveResolution A`), constructed inductively via
`InjectiveResolution.of A`. -/
theorem exists_injectiveResolution (A : C) : Nonempty (InjectiveResolution A) :=
  ⟨InjectiveResolution.of A⟩

end InjectiveResolutions

section ComparisonLemma

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Definition 2.8: two cochain maps `f, g : K ⟶ L` in `CochainComplex C ℕ` are cochain
homotopic if there exists a family of morphisms `s i : K.X (i + 1) ⟶ L.X i` (with `s (-1) = 0`)
such that `f.f 0 - g.f 0 = K.d 0 1 ≫ s 0` and
`f.f (n + 1) - g.f (n + 1) = K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ L.d n (n + 1)`. -/
def CochainHomotopy {K L : CochainComplex C ℕ} (f g : K ⟶ L) : Prop :=
  ∃ s : ∀ n : ℕ, K.X (n + 1) ⟶ L.X n,
    (f.f 0 - g.f 0 = K.d 0 1 ≫ s 0) ∧
    (∀ n : ℕ, f.f (n + 1) - g.f (n + 1) =
      K.d (n + 1) (n + 2) ≫ s (n + 1) + s n ≫ L.d n (n + 1))

/-- Equivalence between `CochainHomotopy f g` and Mathlib's `Nonempty (Homotopy f g)` on
`ℕ`-indexed cochain complexes. -/
theorem cochainHomotopy_iff_nonempty_homotopy {K L : CochainComplex C ℕ} (f g : K ⟶ L) :
    CochainHomotopy f g ↔ Nonempty (Homotopy f g) := by
  constructor
  · rintro ⟨s, h0, hsucc⟩
    refine ⟨
      { hom := fun i j => if hij : j + 1 = i then eqToHom (by rw [hij]) ≫ s j else 0
        zero := fun i j hij => by
          simp only [ComplexShape.up_Rel] at hij
          simp [hij]
        comm := fun i => by
          cases i with
          | zero =>
            rw [sub_eq_iff_eq_add] at h0
            rw [h0, dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel 0 1),
              prevD_eq_zero _ 0 (by simp)]
            simp
          | succ n =>
            have h := hsucc n
            rw [sub_eq_iff_eq_add] at h
            rw [h, dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel (n + 1) (n + 2)),
              prevD_eq _ (by simp : (ComplexShape.up ℕ).Rel n (n + 1))]
            simp }⟩
  · rintro ⟨h⟩
    refine ⟨fun n => h.hom (n + 1) n, ?_, fun n => ?_⟩
    · have hc := h.comm 0
      rw [dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel 0 1),
        prevD_eq_zero _ 0 (by simp), add_zero] at hc
      rw [sub_eq_iff_eq_add]
      exact hc
    · have hc := h.comm (n + 1)
      rw [dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel (n + 1) (n + 2)),
        prevD_eq _ (by simp : (ComplexShape.up ℕ).Rel n (n + 1))] at hc
      rw [sub_eq_iff_eq_add]
      exact hc

/-- Theorem 2.4 (Comparison Lemma), existence part: any morphism `f : A ⟶ B` lifts to a cochain
map `I.cocomplex ⟶ J.cocomplex` between injective resolutions of `A` and `B`. -/
noncomputable def comparisonLift {A B : C} (f : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) :
    I.cocomplex ⟶ J.cocomplex :=
  InjectiveResolution.desc f J I

@[reassoc (attr := simp)]
theorem comparisonLift_commutes {A B : C} (f : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B) :
    I.ι ≫ comparisonLift f I J = (CochainComplex.single₀ C).map f ≫ J.ι :=
  InjectiveResolution.desc_commutes f J I

/-- Theorem 2.4 (Comparison Lemma), uniqueness up to homotopy: any two cochain maps
`g, h : I.cocomplex ⟶ J.cocomplex` extending `f : A ⟶ B` are cochain homotopic. -/
theorem comparisonHomotopy {A B : C} (f : A ⟶ B)
    {I : InjectiveResolution A} {J : InjectiveResolution B}
    (g h : I.cocomplex ⟶ J.cocomplex)
    (hg : I.ι ≫ g = (CochainComplex.single₀ C).map f ≫ J.ι)
    (hh : I.ι ≫ h = (CochainComplex.single₀ C).map f ≫ J.ι) :
    CochainHomotopy g h :=
  (cochainHomotopy_iff_nonempty_homotopy g h).mpr
    ⟨InjectiveResolution.descHomotopy f g h hg hh⟩

end ComparisonLemma

section DerivedFunctors

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]

/-- Canonical extension of an `ℕ`-indexed cochain complex `K : CochainComplex D ℕ` to a
`ℤ`-indexed cochain complex by placing zero objects in negative degrees. -/
noncomputable abbrev extendNatComplex (K : CochainComplex D ℕ) : CochainComplex D ℤ where
  X i := match i with
    | Int.ofNat n => K.X n
    | Int.negSucc _ => 0
  d i j := match i, j with
    | Int.ofNat n, Int.ofNat m => K.d n m
    | _, _ => 0
  shape i j hij := by
    cases i with
    | ofNat n =>
      cases j with
      | ofNat m =>
        apply K.shape n m
        intro hnm
        apply hij
        simp only [Int.ofNat_eq_natCast, ComplexShape.up_Rel] at hnm ⊢
        omega
      | negSucc _ => rfl
    | negSucc _ =>
      cases j <;> rfl
  d_comp_d' i j k hij hjk := by
    cases i with
    | ofNat n =>
      cases j with
      | ofNat m =>
        cases k with
        | ofNat l => exact K.d_comp_d n m l
        | negSucc _ => exact comp_zero
      | negSucc _ => exact zero_comp
    | negSucc _ => exact zero_comp

/-- Extension of a cochain map `φ : K ⟶ L` in `CochainComplex D ℕ` to `extendNatComplex`. -/
noncomputable def extendNatHom {K L : CochainComplex D ℕ} (φ : K ⟶ L) :
    extendNatComplex K ⟶ extendNatComplex L where
  f i := match i with
    | Int.ofNat n => φ.f n
    | Int.negSucc _ => 0
  comm' i j hij := by
    cases i with
    | ofNat n =>
      cases j with
      | ofNat m => exact φ.comm n m
      | negSucc _ => simp
    | negSucc _ =>
      cases j <;> simp

@[simp]
theorem extendNatHom_f_ofNat {K L : CochainComplex D ℕ} (φ : K ⟶ L) (n : ℕ) :
    (extendNatHom φ).f (n : ℤ) = φ.f n :=
  rfl

@[simp]
theorem extendNatHom_id (K : CochainComplex D ℕ) :
    extendNatHom (𝟙 K) = 𝟙 (extendNatComplex K) := by
  ext i
  cases i <;> simp [extendNatHom]

@[simp]
theorem extendNatHom_comp {K L M : CochainComplex D ℕ} (φ : K ⟶ L) (ψ : L ⟶ M) :
    extendNatHom (φ ≫ ψ) = extendNatHom φ ≫ extendNatHom ψ := by
  ext i
  cases i <;> simp [extendNatHom]

@[simp]
theorem extendNatHom_add {K L : CochainComplex D ℕ} (φ ψ : K ⟶ L) :
    extendNatHom (φ + ψ) = extendNatHom φ + extendNatHom ψ := by
  ext i
  cases i <;> simp [extendNatHom]

@[simp]
theorem extendNatHom_sub {K L : CochainComplex D ℕ} (φ ψ : K ⟶ L) :
    extendNatHom (φ - ψ) = extendNatHom φ - extendNatHom ψ := by
  ext i
  cases i <;> simp [extendNatHom]

/-- Auxiliary transport of differentials in `extendNatComplex` along `i = Int.ofNat k`. -/
lemma extendNatComplex_d_of_eq (K : CochainComplex D ℕ) {i : ℤ} {k m : ℕ}
    (hi : i = Int.ofNat k) :
    (extendNatComplex K).d i (Int.ofNat m) = eqToHom (by rw [hi]) ≫ K.d k m := by
  subst hi
  simp

/-- Homotopy invariance of cohomology (used in Theorem 2.5): if `f, g : K ⟶ L` in
`CochainComplex D ℕ` are homotopic, then `cohomologyMap (extendNatHom f) n =
cohomologyMap (extendNatHom g) n` for every `n : ℕ`. -/
theorem cohomologyMap_extendNat_eq_of_homotopy {K L : CochainComplex D ℕ}
    {f g : K ⟶ L} (h : Homotopy f g) (n : ℕ) :
    cohomologyMap (extendNatHom f) (Int.ofNat n) =
      cohomologyMap (extendNatHom g) (Int.ofNat n) := by
  have hsub : f = (f - g) + g := (sub_add_cancel f g).symm
  have hzero : cohomologyMap (extendNatHom (f - g)) (Int.ofNat n) = 0 := by
    rw [← cancel_epi (cohomologyPi (extendNatComplex K) (Int.ofNat n)), comp_zero,
      cohomologyPi_comp_cohomologyMap]
    cases n with
    | zero =>
      have hker0 : cohomologyKernelMap (extendNatHom (f - g)) (Int.ofNat 0) = 0 := by
        rw [← cancel_mono (kernel.ι ((extendNatComplex L).d (Int.ofNat 0) (Int.ofNat 0 + 1))),
          zero_comp, cohomologyKernelMap_comp_ι, Int.ofNat_eq_natCast, extendNatHom_f_ofNat]
        have hc : (f - g).f 0 = K.d 0 1 ≫ h.hom 1 0 := by
          have h0 := h.comm 0
          rw [dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel 0 1),
            prevD_eq_zero _ 0 (by simp), add_zero] at h0
          exact sub_eq_iff_eq_add.mpr h0
        have hk : kernel.ι ((extendNatComplex K).d (Int.ofNat 0) (Int.ofNat 1)) ≫
            K.d 0 1 = 0 :=
          kernel.condition ((extendNatComplex K).d (Int.ofNat 0) (Int.ofNat 1))
        calc
          kernel.ι ((extendNatComplex K).d (Int.ofNat 0) (Int.ofNat 0 + 1)) ≫ (f - g).f 0
              = kernel.ι ((extendNatComplex K).d (Int.ofNat 0) (Int.ofNat 1)) ≫
                  (f - g).f 0 := rfl
          _ = kernel.ι ((extendNatComplex K).d (Int.ofNat 0) (Int.ofNat 1)) ≫
                K.d 0 1 ≫ h.hom 1 0 := by rw [hc]
          _ = (kernel.ι ((extendNatComplex K).d (Int.ofNat 0) (Int.ofNat 1)) ≫
                K.d 0 1) ≫ h.hom 1 0 := (Category.assoc _ _ _).symm
          _ = 0 := by rw [hk, zero_comp]
      rw [hker0, zero_comp]
    | succ k =>
      have hc : (f - g).f (k + 1) =
          K.d (k + 1) (k + 2) ≫ h.hom (k + 2) (k + 1) + h.hom (k + 1) k ≫ L.d k (k + 1) := by
        have hk := h.comm (k + 1)
        rw [dNext_eq _ (by simp : (ComplexShape.up ℕ).Rel (k + 1) (k + 2)),
          prevD_eq _ (by simp : (ComplexShape.up ℕ).Rel k (k + 1))] at hk
        exact sub_eq_iff_eq_add.mpr hk
      have hidx0 : (Int.ofNat (k + 1) : ℤ) - 1 = Int.ofNat k := by
        simp [Int.ofNat_eq_natCast]
      let liftIm : kernel ((extendNatComplex K).d (Int.ofNat (k + 1)) (Int.ofNat (k + 1) + 1)) ⟶
          Abelian.image ((extendNatComplex L).d (Int.ofNat (k + 1) - 1) (Int.ofNat (k + 1))) :=
        kernel.ι ((extendNatComplex K).d (Int.ofNat (k + 1)) (Int.ofNat (k + 1) + 1)) ≫
          h.hom (k + 1) k ≫
            eqToHom (by rw [hidx0]) ≫
            Abelian.factorThruImage
              ((extendNatComplex L).d (Int.ofNat (k + 1) - 1) (Int.ofNat (k + 1)))
      have hfactor : cohomologyKernelMap (extendNatHom (f - g)) (Int.ofNat (k + 1)) =
          liftIm ≫ cohomologyInclusion (extendNatComplex L) (Int.ofNat (k + 1)) := by
        rw [← cancel_mono (kernel.ι ((extendNatComplex L).d (Int.ofNat (k + 1))
          (Int.ofNat (k + 1) + 1))), cohomologyKernelMap_comp_ι, Category.assoc,
          cohomologyInclusion_comp_ι]
        change kernel.ι ((extendNatComplex K).d (Int.ofNat (k + 1)) (Int.ofNat (k + 1) + 1)) ≫
            (f - g).f (k + 1) = _
        rw [Category.assoc, Category.assoc, Category.assoc, Abelian.image.fac,
          extendNatComplex_d_of_eq L hidx0, eqToHom_trans_assoc, hc, Preadditive.comp_add,
          ← Category.assoc]
        have hk : kernel.ι ((extendNatComplex K).d (Int.ofNat (k + 1)) (Int.ofNat (k + 1) + 1)) ≫
            K.d (k + 1) (k + 2) = 0 :=
          kernel.condition ((extendNatComplex K).d (Int.ofNat (k + 1)) (Int.ofNat (k + 1) + 1))
        rw [hk, zero_comp, zero_add]
        simp
      rw [hfactor, Category.assoc, cokernel.condition, comp_zero]
  conv_lhs => rw [hsub, extendNatHom_add, cohomologyMap_add, hzero, zero_add]

/-- Definition 2.9, object part: given a choice of injective resolutions `res` in `C` and an
additive functor `F : C ⥤ D`, `rightDerivedObjWith res F n A := Hⁿ(F(res A))`. -/
noncomputable def rightDerivedObjWith (res : ∀ A : C, InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (n : ℕ) (A : C) : D :=
  cohomologyObj (extendNatComplex ((F.mapHomologicalComplex _).obj (res A).cocomplex))
    (Int.ofNat n)

/-- Definition 2.9, morphism part: `rightDerivedMapWith res F n f := Hⁿ(F(desc f))`. -/
noncomputable def rightDerivedMapWith (res : ∀ A : C, InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (n : ℕ) {A B : C} (f : A ⟶ B) :
    rightDerivedObjWith res F n A ⟶ rightDerivedObjWith res F n B :=
  cohomologyMap
    (extendNatHom ((F.mapHomologicalComplex _).map (comparisonLift f (res A) (res B))))
    (Int.ofNat n)

/-- Well-definedness of `rightDerivedMapWith` (Theorem 2.5): any cochain map
`φ : (res A).cocomplex ⟶ (res B).cocomplex` extending `f : A ⟶ B` induces the same morphism
`rightDerivedMapWith res F n f` on cohomology. -/
theorem rightDerivedMapWith_eq_of_comm (res : ∀ A : C, InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (n : ℕ) {A B : C} (f : A ⟶ B)
    (φ : (res A).cocomplex ⟶ (res B).cocomplex)
    (hφ : (res A).ι ≫ φ = (CochainComplex.single₀ C).map f ≫ (res B).ι) :
    cohomologyMap (extendNatHom ((F.mapHomologicalComplex _).map φ)) (Int.ofNat n) =
      rightDerivedMapWith res F n f := by
  have hhom : Homotopy φ (comparisonLift f (res A) (res B)) :=
    InjectiveResolution.descHomotopy f φ (comparisonLift f (res A) (res B)) hφ
      (comparisonLift_commutes f (res A) (res B))
  exact cohomologyMap_extendNat_eq_of_homotopy (F.mapHomotopy hhom) n

theorem rightDerivedMapWith_id (res : ∀ A : C, InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (n : ℕ) (A : C) :
    rightDerivedMapWith res F n (𝟙 A) = 𝟙 (rightDerivedObjWith res F n A) := by
  have hid : (res A).ι ≫ 𝟙 (res A).cocomplex =
      (CochainComplex.single₀ C).map (𝟙 A) ≫ (res A).ι := by
    simp
  rw [← rightDerivedMapWith_eq_of_comm res F n (𝟙 A) (𝟙 (res A).cocomplex) hid]
  simp [rightDerivedObjWith]

theorem rightDerivedMapWith_comp (res : ∀ A : C, InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (n : ℕ) {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    rightDerivedMapWith res F n (f ≫ g) =
      rightDerivedMapWith res F n f ≫ rightDerivedMapWith res F n g := by
  have hcomp : (res A).ι ≫ (comparisonLift f (res A) (res B) ≫ comparisonLift g (res B) (res E)) =
      (CochainComplex.single₀ C).map (f ≫ g) ≫ (res E).ι := by
    simp
  rw [← rightDerivedMapWith_eq_of_comm res F n (f ≫ g) _ hcomp]
  simp [rightDerivedMapWith, cohomologyMap_comp]
  rfl

theorem rightDerivedMapWith_add (res : ∀ A : C, InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (n : ℕ) {A B : C} (f g : A ⟶ B) :
    rightDerivedMapWith res F n (f + g) =
      rightDerivedMapWith res F n f + rightDerivedMapWith res F n g := by
  have hadd : (res A).ι ≫ (comparisonLift f (res A) (res B) + comparisonLift g (res A) (res B)) =
      (CochainComplex.single₀ C).map (f + g) ≫ (res B).ι := by
    simp [Preadditive.comp_add, Preadditive.add_comp]
  rw [← rightDerivedMapWith_eq_of_comm res F n (f + g) _ hadd]
  simp [rightDerivedMapWith, cohomologyMap_add]
  rfl

/-- Theorem 2.5: for any choice `res` of injective resolutions and any additive functor
`F : C ⥤ D`, `rightDerivedFunctorWith res F n : C ⥤ D` is a functor. -/
noncomputable def rightDerivedFunctorWith (res : ∀ A : C, InjectiveResolution A)
    (F : C ⥤ D) [F.Additive] (n : ℕ) : C ⥤ D where
  obj A := rightDerivedObjWith res F n A
  map f := rightDerivedMapWith res F n f
  map_id A := rightDerivedMapWith_id res F n A
  map_comp f g := rightDerivedMapWith_comp res F n f g

/-- Theorem 2.5: `rightDerivedFunctorWith res F n` is an additive functor. -/
instance (res : ∀ A : C, InjectiveResolution A) (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (rightDerivedFunctorWith res F n).Additive where
  map_add := rightDerivedMapWith_add res F n _ _

/-- Theorem 2.6: for any object `A : C` and any two injective resolutions `I, J` of `A`, the
cohomology objects `Hⁿ(F(I))` and `Hⁿ(F(J))` are canonically isomorphic. -/
noncomputable def rightDerivedObjIsoOfResolutions (F : C ⥤ D) [F.Additive] (n : ℕ)
    {A : C} (I J : InjectiveResolution A) :
    cohomologyObj (extendNatComplex ((F.mapHomologicalComplex _).obj I.cocomplex))
      (Int.ofNat n) ≅
    cohomologyObj (extendNatComplex ((F.mapHomologicalComplex _).obj J.cocomplex))
      (Int.ofNat n) where
  hom := cohomologyMap
    (extendNatHom ((F.mapHomologicalComplex _).map (comparisonLift (𝟙 A) I J))) (Int.ofNat n)
  inv := cohomologyMap
    (extendNatHom ((F.mapHomologicalComplex _).map (comparisonLift (𝟙 A) J I))) (Int.ofNat n)
  hom_inv_id := by
    rw [← cohomologyMap_comp, ← extendNatHom_comp, ← Functor.map_comp]
    have hhom : Homotopy (comparisonLift (𝟙 A) I J ≫ comparisonLift (𝟙 A) J I)
        (𝟙 I.cocomplex) :=
      InjectiveResolution.descHomotopy (𝟙 A) _ _ (by simp) (by simp)
    rw [cohomologyMap_extendNat_eq_of_homotopy (F.mapHomotopy hhom) n]
    simp
  inv_hom_id := by
    rw [← cohomologyMap_comp, ← extendNatHom_comp, ← Functor.map_comp]
    have hhom : Homotopy (comparisonLift (𝟙 A) J I ≫ comparisonLift (𝟙 A) I J)
        (𝟙 J.cocomplex) :=
      InjectiveResolution.descHomotopy (𝟙 A) _ _ (by simp) (by simp)
    rw [cohomologyMap_extendNat_eq_of_homotopy (F.mapHomotopy hhom) n]
    simp

/-- Auxiliary transport of `toCycles` along an index equality `i = Int.ofNat k`. -/
lemma extendNatComplex_toCycles_of_eq (K : CochainComplex D ℕ) {i : ℤ} {k : ℕ}
    (hi : i = Int.ofNat k) :
    (extendNatComplex K).toCycles i (Int.ofNat (k + 1)) =
      eqToHom (by rw [hi]) ≫ K.toCycles k (k + 1) ≫
        (IsLimit.conePointUniqueUpToIso
          (HomologicalComplex.cyclesIsKernel (extendNatComplex K) (Int.ofNat (k + 1))
            (Int.ofNat (k + 1 + 1)) (by simp))
          (HomologicalComplex.cyclesIsKernel K (k + 1) (k + 1 + 1) (by simp))).inv := by
  subst hi
  have hinv : (IsLimit.conePointUniqueUpToIso
      (HomologicalComplex.cyclesIsKernel (extendNatComplex K) (Int.ofNat (k + 1))
        (Int.ofNat (k + 1 + 1)) (by simp))
      (HomologicalComplex.cyclesIsKernel K (k + 1) (k + 1 + 1) (by simp))).inv ≫
      (extendNatComplex K).iCycles (Int.ofNat (k + 1)) = K.iCycles (k + 1) :=
    IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero
  apply (cancel_mono ((extendNatComplex K).iCycles (Int.ofNat (k + 1)))).mp
  rw [Category.assoc, Category.assoc, hinv, HomologicalComplex.toCycles_i,
    HomologicalComplex.toCycles_i]
  simp

/-- Canonical isomorphism between `Hⁿ(extendNatComplex K)` and Mathlib's `K.homology n` for an
`ℕ`-indexed cochain complex `K : CochainComplex D ℕ`. -/
noncomputable def cohomologyExtendNatIsoMathlib (K : CochainComplex D ℕ) (n : ℕ) :
    cohomologyObj (extendNatComplex K) (Int.ofNat n) ≅
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).obj K := by
  change cohomologyObj (extendNatComplex K) (Int.ofNat n) ≅ K.homology n
  let eCyc : (extendNatComplex K).cycles (Int.ofNat n) ≅ K.cycles n :=
    IsLimit.conePointUniqueUpToIso
      (HomologicalComplex.cyclesIsKernel (extendNatComplex K) (Int.ofNat n)
        (Int.ofNat (n + 1)) (by simp))
      (HomologicalComplex.cyclesIsKernel K n (n + 1) (by simp))
  have heCyc_i : eCyc.hom ≫ K.iCycles n = (extendNatComplex K).iCycles (Int.ofNat n) :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have heCyc_inv_i : eCyc.inv ≫ (extendNatComplex K).iCycles (Int.ofNat n) = K.iCycles n :=
    IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero
  let hcolim : IsColimit (CokernelCofork.ofπ (K.homologyπ n)
      (K.toCycles_comp_homologyπ ((ComplexShape.up ℕ).prev n) n)) :=
    K.homologyIsCokernel ((ComplexShape.up ℕ).prev n) n rfl
  have hw₁ : (extendNatComplex K).toCycles (Int.ofNat n - 1) (Int.ofNat n) ≫
      eCyc.hom ≫ K.homologyπ n = 0 := by
    cases n with
    | zero =>
      have h0 : (extendNatComplex K).toCycles (Int.ofNat 0 - 1) (Int.ofNat 0) = 0 := by
        rw [← cancel_mono ((extendNatComplex K).iCycles (Int.ofNat 0))]
        simp [HomologicalComplex.toCycles_i]
      rw [h0, zero_comp]
    | succ k =>
      have hprev : (Int.ofNat (k + 1) : ℤ) - 1 = Int.ofNat k := by
        simp [Int.ofNat_eq_natCast]
      rw [extendNatComplex_toCycles_of_eq K hprev, Category.assoc, Category.assoc]
      dsimp only [eCyc]
      rw [Iso.inv_hom_id_assoc, K.toCycles_comp_homologyπ, comp_zero]
  have hw₂ : K.toCycles ((ComplexShape.up ℕ).prev n) n ≫
      eCyc.inv ≫ (extendNatComplex K).homologyπ (Int.ofNat n) = 0 := by
    cases n with
    | zero =>
      have h0 : K.toCycles ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
        K.toCycles_eq_zero (by simp)
      rw [h0, zero_comp]
    | succ k =>
      have hprev : (Int.ofNat (k + 1) : ℤ) - 1 = Int.ofNat k := by
        simp [Int.ofNat_eq_natCast]
      have hprevN : (ComplexShape.up ℕ).prev (k + 1) = k := by simp
      have hfac : K.toCycles ((ComplexShape.up ℕ).prev (k + 1)) (k + 1) ≫ eCyc.inv =
          eqToHom (by rw [hprevN, hprev]) ≫
            (extendNatComplex K).toCycles (Int.ofNat (k + 1) - 1) (Int.ofNat (k + 1)) := by
        have hstep : Int.ofNat (k + 1) - 1 = Int.ofNat ((ComplexShape.up ℕ).prev (k + 1)) := by
          rw [hprevN, hprev]
        rw [← cancel_mono ((extendNatComplex K).iCycles (Int.ofNat (k + 1))),
          Category.assoc, Category.assoc, heCyc_inv_i,
          HomologicalComplex.toCycles_i, HomologicalComplex.toCycles_i,
          extendNatComplex_d_of_eq K hstep]
        simp
      rw [reassoc_of% hfac, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
  let invHom : K.homology n ⟶ (extendNatComplex K).homology (Int.ofNat n) :=
    Cofork.IsColimit.desc hcolim
      (eCyc.inv ≫ (extendNatComplex K).homologyπ (Int.ofNat n)) (by rw [hw₂, zero_comp])
  have hinv : K.homologyπ n ≫ invHom =
      eCyc.inv ≫ (extendNatComplex K).homologyπ (Int.ofNat n) :=
    Cofork.IsColimit.π_desc hcolim
  let hcolimExt : IsColimit (CokernelCofork.ofπ ((extendNatComplex K).homologyπ (Int.ofNat n))
      ((extendNatComplex K).toCycles_comp_homologyπ (Int.ofNat n - 1) (Int.ofNat n))) :=
    (extendNatComplex K).homologyIsCokernel (Int.ofNat n - 1) (Int.ofNat n) (by simp)
  let homHom : (extendNatComplex K).homology (Int.ofNat n) ⟶ K.homology n :=
    Cofork.IsColimit.desc hcolimExt
      (eCyc.hom ≫ K.homologyπ n) (by rw [hw₁, zero_comp])
  have hhom : (extendNatComplex K).homologyπ (Int.ofNat n) ≫ homHom =
      eCyc.hom ≫ K.homologyπ n :=
    Cofork.IsColimit.π_desc hcolimExt
  refine cohomologyObjIsoMathlib (extendNatComplex K) (Int.ofNat n) ≪≫ ?_
  exact
    { hom := homHom
      inv := invHom
      hom_inv_id := by
        rw [← cancel_epi ((extendNatComplex K).homologyπ (Int.ofNat n)), ← Category.assoc,
          hhom, Category.assoc, hinv, Iso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (K.homologyπ n), ← Category.assoc, hinv, Category.assoc, hhom,
          Iso.inv_hom_id_assoc, Category.comp_id] }

/-- Canonical isomorphism identifying `rightDerivedFunctorWith res F n` with Mathlib's
`F.rightDerived n` on every object `A : C`. -/
noncomputable def rightDerivedObjWithIsoMathlib [HasInjectiveResolutions C]
    (res : ∀ A : C, InjectiveResolution A) (F : C ⥤ D) [F.Additive] (n : ℕ) (A : C) :
    (rightDerivedFunctorWith res F n).obj A ≅ (F.rightDerived n).obj A :=
  cohomologyExtendNatIsoMathlib ((F.mapHomologicalComplex _).obj (res A).cocomplex) n ≪≫
    ((res A).isoRightDerivedObj F n).symm

end DerivedFunctors

end Papers.arxiv_2405_10332
