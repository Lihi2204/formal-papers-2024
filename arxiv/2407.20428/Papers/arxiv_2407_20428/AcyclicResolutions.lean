module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wee Liang Gan, Khoa Ta, "Bounding
   regularity of $FI^m$-modules", arXiv:2407.20428, https://arxiv.org/abs/2407.20428. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact

import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.Images
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.Biproduct
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.CategoryTheory.Abelian.LeftDerived

/-!
# Projective horseshoe lemma and left-derived functors via acyclic resolutions

This module develops the projective horseshoe lemma and the computation of left-derived functors
via `F`-acyclic resolutions used in the formalization of Gan–Ta's
*Bounding regularity of $\mathrm{FI}^m$-modules*:

1. **Derived-functor naturality and composition** (`natIsoLeftDerived`,
   `leftDerivedCompExactIso`): natural isomorphisms of left-derived functors and commutation
   with postcomposition by homology-preserving additive functors.
2. **Projective horseshoe lemma** (`ProjectiveHorseshoe`,
   `ProjectiveHorseshoe.degreewiseShortExact`, `projectiveHorseshoe`): lifting projective
   resolutions of the outer terms of a short exact sequence in an abelian category to a
   degreewise-split short exact sequence of projective resolutions.
3. **Left-derived functors from `F`-acyclic resolutions** (`IsFAcyclic`, `isFAcyclic_of_projective`,
   `isFAcyclic_of_iso`, `map_shortExact_of_isFAcyclic`, `isFAcyclic_X₁_of_shortExact`,
   `liftToResolution`, `liftToResolution_comp_π`, `quasiIso_map_of_acyclic_resolution`,
   `leftDerivedObjIsoOfAcyclicResolution`): preservation of short exact sequences by right-exact
   functors when the quotient is `F`-acyclic, transfer of `F`-acyclicity to kernels, and
   computation of `(F.leftDerived n).obj Y` from any `F`-acyclic resolution of `Y`.
-/

public section

namespace Papers.arxiv_2407_20428

open CategoryTheory Limits HomologicalComplex ZeroObject

section Preliminaries

/-! ### Homological and derived-functor preliminaries -/

/-- A natural isomorphism between additive functors induces a natural isomorphism between
their `n`-th left-derived functors. -/
@[expose, simps]
noncomputable def natIsoLeftDerived {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [HasProjectiveResolutions A] [Abelian B]
    {F₁ F₂ : A ⥤ B} [F₁.Additive] [F₂.Additive] (α : F₁ ≅ F₂) (n : ℕ) :
    F₁.leftDerived n ≅ F₂.leftDerived n where
  hom := NatTrans.leftDerived α.hom n
  inv := NatTrans.leftDerived α.inv n
  hom_inv_id := by
    rw [← NatTrans.leftDerived_comp, α.hom_inv_id, NatTrans.leftDerived_id]
  inv_hom_id := by
    rw [← NatTrans.leftDerived_comp, α.inv_hom_id, NatTrans.leftDerived_id]

/-- Comparing `(G ⋙ E).mapHomologicalComplex c` with
`G.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c`. -/
private noncomputable def mapHomologicalComplexCompIso {A B D : Type*}
    [Category* A] [Category* B] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    (G : A ⥤ B) (E : B ⥤ D) [G.Additive] [E.Additive] {ι : Type*} (c : ComplexShape ι) :
    (G ⋙ E).mapHomologicalComplex c ≅
      G.mapHomologicalComplex c ⋙ E.mapHomologicalComplex c :=
  NatIso.ofComponents
    (fun K ↦ HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by simp))
    (fun f ↦ by ext; simp)

/-- Left-derived functors commute with postcomposition by an additive functor preserving
homology: `(G ⋙ E).leftDerived n ≅ G.leftDerived n ⋙ E`. -/
noncomputable def leftDerivedCompExactIso {A B D : Type*}
    [Category* A] [Category* B] [Category* D]
    [Abelian A] [HasProjectiveResolutions A] [Abelian B] [Abelian D]
    (G : A ⥤ B) (E : B ⥤ D) [G.Additive] [E.Additive] [E.PreservesHomology] (n : ℕ) :
    (G ⋙ E).leftDerived n ≅ G.leftDerived n ⋙ E :=
  NatIso.ofComponents
    (fun X ↦
      (projectiveResolution X).isoLeftDerivedObj (G ⋙ E) n ≪≫
        (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).mapIso
          ((mapHomologicalComplexCompIso G E (ComplexShape.down ℕ)).app
            (projectiveResolution X).complex) ≪≫
        (E.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) n).app _ ≪≫
        E.mapIso ((projectiveResolution X).isoLeftDerivedObj G n).symm)
    (fun {X Y} f ↦ by
      let P := projectiveResolution X
      let Q := projectiveResolution Y
      let φ := ProjectiveResolution.lift f P Q
      have hφ : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f := ProjectiveResolution.lift_commutes_zero f P Q
      have h1 := ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P Q φ hφ (G ⋙ E) n
      have h2 :
          (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
            (((G ⋙ E).mapHomologicalComplex _).map φ) ≫
            (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
              ((mapHomologicalComplexCompIso G E _).hom.app Q.complex) =
          (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
              ((mapHomologicalComplexCompIso G E _).hom.app P.complex) ≫
            (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
              ((E.mapHomologicalComplex _).map ((G.mapHomologicalComplex _).map φ)) := by
        simp only [← CategoryTheory.Functor.map_comp]
        congr 1
        exact (mapHomologicalComplexCompIso G E _).hom.naturality φ
      have h3 := (E.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) n).hom
        |>.naturality ((G.mapHomologicalComplex _).map φ)
      have h4 := congrArg E.map
        (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q φ hφ G n)
      simp only [CategoryTheory.Functor.map_comp] at h4
      dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        Functor.comp_map, Functor.comp_obj, Iso.app_hom]
      change ((G ⋙ E).leftDerived n).map f ≫ (Q.isoLeftDerivedObj (G ⋙ E) n).hom ≫
          (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
            ((mapHomologicalComplexCompIso G E (ComplexShape.down ℕ)).hom.app Q.complex) ≫
          ((E.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) n).hom.app
            ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex)) ≫
          E.map (Q.isoLeftDerivedObj G n).inv =
        ((P.isoLeftDerivedObj (G ⋙ E) n).hom ≫
          (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).map
            ((mapHomologicalComplexCompIso G E (ComplexShape.down ℕ)).hom.app P.complex) ≫
          ((E.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.down ℕ) n).hom.app
            ((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex)) ≫
          E.map (P.isoLeftDerivedObj G n).inv) ≫ E.map ((G.leftDerived n).map f)
      rw [reassoc_of% h1]
      rw [reassoc_of% h2]
      rw [reassoc_of% h3]
      simp only [Category.assoc, ← E.map_comp] at h4 ⊢
      dsimp only [Functor.comp_map] at h4
      rw [← h4])

private lemma epi_middle_of_shortExact_hom {C : Type*} [Category* C] [Abelian C]
    {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    [Epi φ.τ₁] [Epi φ.τ₃] : Epi φ.τ₂ := by
  apply Preadditive.epi_of_cancel_zero
  intro W h hh
  have hfh : S₂.f ≫ h = 0 := (cancel_epi φ.τ₁).1 (by
    rw [← Category.assoc, φ.comm₁₂, Category.assoc, hh, comp_zero, comp_zero])
  obtain ⟨k, hk⟩ := CokernelCofork.IsColimit.desc' h₂.gIsCokernel h hfh
  have hk' : S₂.g ≫ k = h := hk
  have : Epi S₁.g := h₁.epi_g
  have hgk : φ.τ₃ ≫ k = 0 := (cancel_epi S₁.g).1 (by
    rw [← Category.assoc, ← φ.comm₂₃, Category.assoc, hk', hh, comp_zero])
  have hk0 : k = 0 := (cancel_epi φ.τ₃).1 (by rw [hgk, comp_zero])
  rw [← hk', hk0, comp_zero]

private lemma kernel_shortExact_of_shortExact_hom {C : Type*} [Category* C] [Abelian C]
    {S₁ S₂ : ShortComplex C} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact) (φ : S₁ ⟶ S₂)
    [Epi φ.τ₁] :
    (ShortComplex.mk
      (kernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂)
      (kernel.map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃)
      (by rw [← cancel_mono (kernel.ι φ.τ₃)]; simp)).ShortExact := by
  have : Mono S₁.f := h₁.mono_f
  have : Mono S₂.f := h₂.mono_f
  have hmono : Mono (kernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂) := by
    have hfac : kernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂ ≫ kernel.ι φ.τ₂ =
        kernel.ι φ.τ₁ ≫ S₁.f := kernel.lift_ι _ _ _
    exact mono_of_mono_fac hfac
  have hex : (ShortComplex.mk
      (kernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂)
      (kernel.map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃)
      (by rw [← cancel_mono (kernel.ι φ.τ₃)]; simp)).Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι _ _ (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx m hm ↦ ?_)
    · have hxg : (x ≫ kernel.ι φ.τ₂) ≫ S₁.g = 0 := by
        have hx' : (x ≫ kernel.map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃) ≫ kernel.ι φ.τ₃ = 0 := by
          rw [hx, zero_comp]
        simpa [Category.assoc] using hx'
      let y : _ ⟶ S₁.X₁ := h₁.exact.lift (x ≫ kernel.ι φ.τ₂) hxg
      have hy : y ≫ S₁.f = x ≫ kernel.ι φ.τ₂ := h₁.exact.lift_f _ _
      have hyφ : y ≫ φ.τ₁ = 0 := by
        rw [← cancel_mono S₂.f, Category.assoc, φ.comm₁₂, ← Category.assoc, hy,
          Category.assoc, kernel.condition, comp_zero, zero_comp]
      exact kernel.lift φ.τ₁ y hyφ
    · rw [← cancel_mono (kernel.ι φ.τ₂)]
      simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
      exact h₁.exact.lift_f _ _
    · rw [← cancel_mono (kernel.map φ.τ₁ φ.τ₂ S₁.f S₂.f φ.comm₁₂)]
      rw [hm, ← cancel_mono (kernel.ι φ.τ₂)]
      simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc]
      exact (h₁.exact.lift_f _ _).symm
  have hepi : Epi (kernel.map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃) := by
    apply Preadditive.epi_of_cancel_zero
    intro W h hh
    let P := pullback S₁.g (kernel.ι φ.τ₃)
    let p₁ : P ⟶ S₁.X₂ := pullback.fst S₁.g (kernel.ι φ.τ₃)
    let p₂ : P ⟶ kernel φ.τ₃ := pullback.snd S₁.g (kernel.ι φ.τ₃)
    have hp : p₁ ≫ S₁.g = p₂ ≫ kernel.ι φ.τ₃ := pullback.condition
    have hp₂ : Epi p₂ := by
      have : Epi S₁.g := h₁.epi_g
      dsimp [P, p₂]
      infer_instance
    have hp₁g : (p₁ ≫ φ.τ₂) ≫ S₂.g = 0 := by
      rw [Category.assoc, φ.comm₂₃, ← Category.assoc, hp, Category.assoc,
        kernel.condition, comp_zero]
    let u : P ⟶ S₂.X₁ := h₂.exact.lift (p₁ ≫ φ.τ₂) hp₁g
    have hu : u ≫ S₂.f = p₁ ≫ φ.τ₂ := h₂.exact.lift_f _ _
    let Q := pullback φ.τ₁ u
    let q₁ : Q ⟶ S₁.X₁ := pullback.fst φ.τ₁ u
    let q₂ : Q ⟶ P := pullback.snd φ.τ₁ u
    have hq : q₁ ≫ φ.τ₁ = q₂ ≫ u := pullback.condition
    have hq₂ : Epi q₂ := by
      dsimp [Q, q₂]
      infer_instance
    let d : Q ⟶ S₁.X₂ := q₂ ≫ p₁ - q₁ ≫ S₁.f
    have hd : d ≫ φ.τ₂ = 0 := by
      dsimp [d]
      rw [Preadditive.sub_comp, Category.assoc, ← hu, ← Category.assoc, ← hq,
        Category.assoc, Category.assoc, φ.comm₁₂, sub_self]
    let w : Q ⟶ kernel φ.τ₂ := kernel.lift φ.τ₂ d hd
    have hwg : w ≫ kernel.map φ.τ₂ φ.τ₃ S₁.g S₂.g φ.comm₂₃ = q₂ ≫ p₂ := by
      rw [← cancel_mono (kernel.ι φ.τ₃)]
      dsimp [w, d]
      simp only [Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, Preadditive.sub_comp]
      rw [hp, S₁.zero, comp_zero, sub_zero]
    have hqph : (q₂ ≫ p₂) ≫ h = 0 := by
      rw [← hwg, Category.assoc, hh, comp_zero]
    exact (cancel_epi (q₂ ≫ p₂)).1 (by rw [hqph, comp_zero])
  exact ShortComplex.ShortExact.mk' hex hmono hepi

/-- Helper to extract the `0`-th component isomorphism `H₀(F(P)) ≅ F(X)` compatible with
`Functor.leftDerivedZeroIsoSelf`. -/
private noncomputable def projectiveResolutionLeftDerivedZeroIso {B D : Type*}
    [Category* B] [Category* D] [Abelian B] [HasProjectiveResolutions B] [Abelian D]
    (F : B ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {X : B} (P : ProjectiveResolution X) :
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex).homology 0 ≅ F.obj X :=
  (P.isoLeftDerivedObj F 0).symm ≪≫ (Functor.leftDerivedZeroIsoSelf F).app X

private lemma projectiveResolutionLeftDerivedZeroIso_naturality {B D : Type*}
    [Category* B] [Category* D] [Abelian B] [HasProjectiveResolutions B] [Abelian D]
    (F : B ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {X Y : B} {f : X ⟶ Y} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}
    (φ : P.complex ⟶ Q.complex) (comm : φ.f 0 ≫ Q.π.f 0 = P.π.f 0 ≫ f) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map φ) 0 ≫
        (projectiveResolutionLeftDerivedZeroIso F Q).hom =
      (projectiveResolutionLeftDerivedZeroIso F P).hom ≫ F.map f := by
  have hnat : (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) 0).map
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) ≫
      (Q.isoLeftDerivedObj F 0).inv =
      (P.isoLeftDerivedObj F 0).inv ≫ (F.leftDerived 0).map f :=
    (ProjectiveResolution.isoLeftDerivedObj_inv_naturality f P Q φ comm F 0).symm
  change (HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) 0).map
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) ≫
      ((Q.isoLeftDerivedObj F 0).inv ≫ (Functor.leftDerivedZeroIsoSelf F).hom.app Y) =
    ((P.isoLeftDerivedObj F 0).inv ≫ (Functor.leftDerivedZeroIsoSelf F).hom.app X) ≫ F.map f
  rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
  exact congrArg ((P.isoLeftDerivedObj F 0).inv ≫ ·)
    ((Functor.leftDerivedZeroIsoSelf F).hom.naturality f)

end Preliminaries

section Horseshoe

/-! ### Projective horseshoe lemma -/

variable {B : Type*} [Category* B] [Abelian B]

private structure SyzygyStage {Z : B} (P : ProjectiveResolution Z) (n : ℕ) where
  obj : B
  p : P.complex.X n ⟶ obj
  epi_p : Epi p
  comp_d : P.complex.d (n + 1) n ≫ p = 0
  exact : (ShortComplex.mk (P.complex.d (n + 1) n) p comp_d).Exact

private noncomputable def syzygyBase {Z : B} (P : ProjectiveResolution Z) :
    SyzygyStage P 0 :=
  let p0 : P.complex.X 0 ⟶ Z :=
    P.π.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z).hom
  have hcomp : P.complex.d 1 0 ≫ p0 = 0 :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) P.complex_d_comp_π_f_zero).trans zero_comp)
  { obj := Z
    p := p0
    epi_p := epi_comp _ _
    comp_d := hcomp
    exact := by
      let α : ShortComplex.mk (P.complex.d 1 0) (P.π.f 0) P.complex_d_comp_π_f_zero ≅
          ShortComplex.mk (P.complex.d 1 0) p0 hcomp :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z)
          (by simp) (by simp [p0])
      exact (ShortComplex.exact_iff_of_iso α).1 P.exact₀ }

private noncomputable def syzygyStep {Z : B} (P : ProjectiveResolution Z) {n : ℕ}
    (st : SyzygyStage P n) : SyzygyStage P (n + 1) :=
  let p' : P.complex.X (n + 1) ⟶ kernel st.p :=
    kernel.lift st.p (P.complex.d (n + 1) n) st.comp_d
  have hcomp : P.complex.d (n + 2) (n + 1) ≫ p' = 0 := by
    rw [← cancel_mono (kernel.ι st.p), Category.assoc, kernel.lift_ι,
      P.complex.d_comp_d, zero_comp]
  { obj := kernel st.p
    p := p'
    epi_p := (ShortComplex.exact_iff_epi_kernel_lift _).1 st.exact
    comp_d := hcomp
    exact := by
      let α : ShortComplex.mk (P.complex.d (n + 2) (n + 1)) p' hcomp ⟶
          ShortComplex.mk (P.complex.d (n + 2) (n + 1)) (P.complex.d (n + 1) n)
            (P.complex.d_comp_d _ _ _) :=
        { τ₁ := 𝟙 _
          τ₂ := 𝟙 _
          τ₃ := kernel.ι st.p
          comm₁₂ := by simp
          comm₂₃ := by simp [p'] }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 (P.exact_succ n) }

private noncomputable def syzygyStages {Z : B} (P : ProjectiveResolution Z) :
    (n : ℕ) → SyzygyStage P n
  | 0 => syzygyBase P
  | n + 1 => syzygyStep P (syzygyStages P n)

/-- Inductive state at stage `n` of the projective horseshoe construction. -/
private structure HorseshoeStage {Z₁ Z₃ : B}
    (P₁ : ProjectiveResolution Z₁) (P₃ : ProjectiveResolution Z₃) (n : ℕ) where
  mid : B
  f : (syzygyStages P₁ n).obj ⟶ mid
  g : mid ⟶ (syzygyStages P₃ n).obj
  fg : f ≫ g = 0
  shortExact : (ShortComplex.mk f g fg).ShortExact
  p₂ : P₁.complex.X n ⊞ P₃.complex.X n ⟶ mid
  epi_p₂ : Epi p₂
  inl_p₂ : biprod.inl ≫ p₂ = (syzygyStages P₁ n).p ≫ f
  p₂_g : p₂ ≫ g = biprod.snd ≫ (syzygyStages P₃ n).p

private lemma horseshoe_bp_shortExact (X Y : B) :
    (ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).exact
    inferInstance inferInstance

private noncomputable def horseshoeStep {Z₁ Z₃ : B}
    (P₁ : ProjectiveResolution Z₁) (P₃ : ProjectiveResolution Z₃) {n : ℕ}
    (st : HorseshoeStage P₁ P₃ n) : HorseshoeStage P₁ P₃ (n + 1) :=
  let p₁ := (syzygyStages P₁ n).p
  let p₃ := (syzygyStages P₃ n).p
  let φ : ShortComplex.mk (biprod.inl : P₁.complex.X n ⟶ _) biprod.snd biprod.inl_snd ⟶
      ShortComplex.mk st.f st.g st.fg :=
    { τ₁ := p₁
      τ₂ := st.p₂
      τ₃ := p₃
      comm₁₂ := st.inl_p₂.symm
      comm₂₃ := st.p₂_g }
  let f' : kernel p₁ ⟶ kernel st.p₂ := kernel.map p₁ st.p₂ biprod.inl st.f st.inl_p₂.symm
  let g' : kernel st.p₂ ⟶ kernel p₃ := kernel.map st.p₂ p₃ biprod.snd st.g st.p₂_g
  have hfg' : f' ≫ g' = 0 := by
    rw [← cancel_mono (kernel.ι p₃)]
    simp [f', g']
  have hS' : (ShortComplex.mk f' g' hfg').ShortExact := by
    have : Epi φ.τ₁ := (syzygyStages P₁ n).epi_p
    have : Epi φ.τ₂ := st.epi_p₂
    exact kernel_shortExact_of_shortExact_hom (horseshoe_bp_shortExact _ _) st.shortExact φ
  let p₁' : P₁.complex.X (n + 1) ⟶ kernel p₁ := (syzygyStages P₁ (n + 1)).p
  let p₃' : P₃.complex.X (n + 1) ⟶ kernel p₃ := (syzygyStages P₃ (n + 1)).p
  let s : P₃.complex.X (n + 1) ⟶ kernel st.p₂ :=
    @Projective.factorThru _ _ _ _ _ (P₃.projective (n + 1)) p₃' g' hS'.epi_g
  let p₂' : P₁.complex.X (n + 1) ⊞ P₃.complex.X (n + 1) ⟶ kernel st.p₂ :=
    biprod.desc (p₁' ≫ f') s
  have hinl' : biprod.inl ≫ p₂' = p₁' ≫ f' := biprod.inl_desc _ _
  have hpg' : p₂' ≫ g' = biprod.snd ≫ p₃' := by
    have hs : s ≫ g' = p₃' := @Projective.factorThru_comp _ _ _ _ _ (P₃.projective (n + 1))
      p₃' g' hS'.epi_g
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.assoc, hfg', comp_zero, biprod.inl_snd_assoc, zero_comp]
    · rw [biprod.inr_desc_assoc, hs, biprod.inr_snd_assoc]
  { mid := kernel st.p₂
    f := f'
    g := g'
    fg := hfg'
    shortExact := hS'
    p₂ := p₂'
    epi_p₂ := by
      let φ' : ShortComplex.mk (biprod.inl : P₁.complex.X (n + 1) ⟶ _) biprod.snd
            biprod.inl_snd ⟶ ShortComplex.mk f' g' hfg' :=
        { τ₁ := p₁'
          τ₂ := p₂'
          τ₃ := p₃'
          comm₁₂ := hinl'.symm
          comm₂₃ := hpg' }
      have : Epi φ'.τ₁ := (syzygyStages P₁ (n + 1)).epi_p
      have : Epi φ'.τ₃ := (syzygyStages P₃ (n + 1)).epi_p
      exact epi_middle_of_shortExact_hom (horseshoe_bp_shortExact _ _) hS' φ'
    inl_p₂ := hinl'
    p₂_g := hpg' }

private noncomputable def horseshoeBase {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) :
    HorseshoeStage P₁ P₃ 0 :=
  let p₁₀ : P₁.complex.X 0 ⟶ S.X₁ := (syzygyStages P₁ 0).p
  let p₃₀ : P₃.complex.X 0 ⟶ S.X₃ := (syzygyStages P₃ 0).p
  let s₀ : P₃.complex.X 0 ⟶ S.X₂ :=
    @Projective.factorThru _ _ _ _ _ (P₃.projective 0) p₃₀ S.g hS.epi_g
  let p₂ : P₁.complex.X 0 ⊞ P₃.complex.X 0 ⟶ S.X₂ :=
    biprod.desc (p₁₀ ≫ S.f) s₀
  have hinl : biprod.inl ≫ p₂ = p₁₀ ≫ S.f := biprod.inl_desc _ _
  have hpg : p₂ ≫ S.g = biprod.snd ≫ p₃₀ := by
    have hs₀ : s₀ ≫ S.g = p₃₀ :=
      @Projective.factorThru_comp _ _ _ _ _ (P₃.projective 0) p₃₀ S.g hS.epi_g
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, Category.assoc, S.zero, comp_zero, biprod.inl_snd_assoc,
        zero_comp]
    · rw [biprod.inr_desc_assoc, hs₀, biprod.inr_snd_assoc]
  { mid := S.X₂
    f := S.f
    g := S.g
    fg := S.zero
    shortExact := hS
    p₂ := p₂
    epi_p₂ := by
      let φ : ShortComplex.mk (biprod.inl : P₁.complex.X 0 ⟶ _) biprod.snd biprod.inl_snd ⟶ S :=
        { τ₁ := p₁₀
          τ₂ := p₂
          τ₃ := p₃₀
          comm₁₂ := hinl.symm
          comm₂₃ := hpg }
      have : Epi φ.τ₁ := (syzygyStages P₁ 0).epi_p
      have : Epi φ.τ₃ := (syzygyStages P₃ 0).epi_p
      exact epi_middle_of_shortExact_hom (horseshoe_bp_shortExact _ _) hS φ
    inl_p₂ := hinl
    p₂_g := hpg }

private noncomputable def horseshoeStages {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) :
    (n : ℕ) → HorseshoeStage P₁ P₃ n
  | 0 => horseshoeBase hS P₁ P₃
  | n + 1 => horseshoeStep P₁ P₃ (horseshoeStages hS P₁ P₃ n)

private noncomputable def horseshoeDiff {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) (n : ℕ) :
    P₁.complex.X (n + 1) ⊞ P₃.complex.X (n + 1) ⟶
      P₁.complex.X n ⊞ P₃.complex.X n :=
  (horseshoeStages hS P₁ P₃ (n + 1)).p₂ ≫ kernel.ι (horseshoeStages hS P₁ P₃ n).p₂

private lemma horseshoeDiff_comp_p₂ {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) (n : ℕ) :
    horseshoeDiff hS P₁ P₃ n ≫ (horseshoeStages hS P₁ P₃ n).p₂ = 0 :=
  (Category.assoc _ _ _).trans
    ((congrArg ((horseshoeStages hS P₁ P₃ (n + 1)).p₂ ≫ ·)
      (kernel.condition (horseshoeStages hS P₁ P₃ n).p₂)).trans comp_zero)

private lemma horseshoeDiff_comp_horseshoeDiff {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) (n : ℕ) :
    horseshoeDiff hS P₁ P₃ (n + 1) ≫ horseshoeDiff hS P₁ P₃ n = 0 :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ kernel.ι (horseshoeStages hS P₁ P₃ n).p₂)
      (horseshoeDiff_comp_p₂ hS P₁ P₃ (n + 1))).trans zero_comp)

private lemma horseshoeDiff_inl {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) (n : ℕ) :
    biprod.inl ≫ horseshoeDiff hS P₁ P₃ n = P₁.complex.d (n + 1) n ≫ biprod.inl := by
  have h1 := (horseshoeStages hS P₁ P₃ (n + 1)).inl_p₂
  have h2 : (horseshoeStages hS P₁ P₃ (n + 1)).f ≫
      kernel.ι (horseshoeStages hS P₁ P₃ n).p₂ =
      kernel.ι (syzygyStages P₁ n).p ≫ biprod.inl := by
    dsimp [horseshoeStages, horseshoeStep]
    exact kernel.lift_ι _ _ _
  have h3 : (syzygyStages P₁ (n + 1)).p ≫ kernel.ι (syzygyStages P₁ n).p =
      P₁.complex.d (n + 1) n := by
    dsimp [syzygyStages, syzygyStep]
    exact kernel.lift_ι _ _ _
  have hd1 : biprod.inl ≫ horseshoeDiff hS P₁ P₃ n =
      (syzygyStages P₁ (n + 1)).p ≫ kernel.ι (syzygyStages P₁ n).p ≫ biprod.inl :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h2)))
  exact hd1.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ biprod.inl) h3))

private lemma horseshoeDiff_snd {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) (n : ℕ) :
    horseshoeDiff hS P₁ P₃ n ≫ biprod.snd = biprod.snd ≫ P₃.complex.d (n + 1) n := by
  have h1 := (horseshoeStages hS P₁ P₃ (n + 1)).p₂_g
  have h2 : kernel.ι (horseshoeStages hS P₁ P₃ n).p₂ ≫ biprod.snd =
      (horseshoeStages hS P₁ P₃ (n + 1)).g ≫ kernel.ι (syzygyStages P₃ n).p := by
    dsimp [horseshoeStages, horseshoeStep]
    exact (kernel.lift_ι _ _ _).symm
  have h3 : (syzygyStages P₃ (n + 1)).p ≫ kernel.ι (syzygyStages P₃ n).p =
      P₃.complex.d (n + 1) n := by
    dsimp [syzygyStages, syzygyStep]
    exact kernel.lift_ι _ _ _
  have h1' : ((horseshoeStages hS P₁ P₃ (n + 1)).p₂ ≫ (horseshoeStages hS P₁ P₃ (n + 1)).g) ≫
      kernel.ι (syzygyStages P₃ n).p =
      (biprod.snd ≫ (syzygyStages P₃ (n + 1)).p) ≫ kernel.ι (syzygyStages P₃ n).p :=
    congrArg (· ≫ kernel.ι (syzygyStages P₃ n).p) h1
  have hd1 : horseshoeDiff hS P₁ P₃ n ≫ biprod.snd =
      biprod.snd ≫ (syzygyStages P₃ (n + 1)).p ≫ kernel.ι (syzygyStages P₃ n).p :=
    (Category.assoc _ _ _).trans
      ((congrArg ((horseshoeStages hS P₁ P₃ (n + 1)).p₂ ≫ ·) h2).trans
        ((Category.assoc _ _ _).symm.trans (h1'.trans (Category.assoc _ _ _))))
  exact hd1.trans (congrArg (biprod.snd ≫ ·) h3)

/-- Data of the projective horseshoe lemma over a short exact sequence `S`, resolving `S.X₂`
by a degreewise-split extension of `P₁` and `P₃`. -/
structure ProjectiveHorseshoe (S : ShortComplex B)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) where
  /-- The projective resolution of the middle term `S.X₂`. -/
  res : ProjectiveResolution S.X₂
  /-- Inclusion of `P₁.complex` into the middle projective resolution. -/
  inl : P₁.complex ⟶ res.complex
  /-- Projection from the middle projective resolution onto `P₃.complex`. -/
  snd : res.complex ⟶ P₃.complex
  inl_snd : inl ≫ snd = 0
  inl_π : inl ≫ res.π = P₁.π ≫ (ChainComplex.single₀ B).map S.f
  π_g : res.π ≫ (ChainComplex.single₀ B).map S.g = snd ≫ P₃.π
  /-- Explicit splitting of the short exact sequence in each chain degree `p`. -/
  degreewiseSplitting (p : ℕ) :
    (ShortComplex.mk (inl.f p) (snd.f p)
      (by rw [← HomologicalComplex.comp_f, inl_snd, HomologicalComplex.zero_f])).Splitting

lemma ProjectiveHorseshoe.degreewiseShortExact {S : ShortComplex B}
    {P₁ : ProjectiveResolution S.X₁} {P₃ : ProjectiveResolution S.X₃}
    (h : ProjectiveHorseshoe S P₁ P₃) :
    (ShortComplex.mk h.inl h.snd h.inl_snd).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
    (h.degreewiseSplitting p).shortExact

/-- **Projective horseshoe lemma.** Given a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` in
an abelian category and projective resolutions `P₁` of `X₁` and `P₃` of `X₃`, there is a
projective resolution of `X₂` with `p`-th term `P₁_p ⊞ P₃_p` fitting into a degreewise-split
short exact sequence `0 ⟶ P₁ ⟶ P₂ ⟶ P₃ ⟶ 0` lifting the given short exact sequence. -/
noncomputable def projectiveHorseshoe {S : ShortComplex B} (hS : S.ShortExact)
    (P₁ : ProjectiveResolution S.X₁) (P₃ : ProjectiveResolution S.X₃) :
    ProjectiveHorseshoe S P₁ P₃ := by
  let K : ChainComplex B ℕ :=
    ChainComplex.of (fun n ↦ P₁.complex.X n ⊞ P₃.complex.X n)
      (horseshoeDiff hS P₁ P₃) (horseshoeDiff_comp_horseshoeDiff hS P₁ P₃)
  let π₀ : K.X 0 ⟶ S.X₂ := (horseshoeStages hS P₁ P₃ 0).p₂
  have hk10 : K.d 1 0 = horseshoeDiff hS P₁ P₃ 0 :=
    ChainComplex.of_d (fun n ↦ P₁.complex.X n ⊞ P₃.complex.X n) (horseshoeDiff hS P₁ P₃) 0
  have hπ₀ : K.d 1 0 ≫ π₀ = 0 :=
    (congrArg (· ≫ π₀) hk10).trans (horseshoeDiff_comp_p₂ hS P₁ P₃ 0)
  let π : K ⟶ (ChainComplex.single₀ B).obj S.X₂ :=
    (ChainComplex.toSingle₀Equiv K S.X₂).symm ⟨π₀, hπ₀⟩
  have hπ_zero : π.f 0 = π₀ :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero π₀ hπ₀
  have hq : QuasiIso π := ⟨fun n ↦ by
    rcases n with _ | n
    · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl]
      let S_d := ShortComplex.mk (horseshoeDiff hS P₁ P₃ 0) π₀
        (horseshoeDiff_comp_p₂ hS P₁ P₃ 0)
      have hSd_ex : S_d.Exact := by
        have he : Epi (horseshoeStages hS P₁ P₃ 1).p₂ := (horseshoeStages hS P₁ P₃ 1).epi_p₂
        let S_k := ShortComplex.mk (kernel.ι (horseshoeStages hS P₁ P₃ 0).p₂)
          π₀ (kernel.condition (horseshoeStages hS P₁ P₃ 0).p₂)
        let α : S_d ⟶ S_k :=
          { τ₁ := (horseshoeStages hS P₁ P₃ 1).p₂
            τ₂ := 𝟙 _
            τ₃ := 𝟙 _
            comm₁₂ := by
              change (horseshoeStages hS P₁ P₃ 1).p₂ ≫
                kernel.ι (horseshoeStages hS P₁ P₃ 0).p₂ = horseshoeDiff hS P₁ P₃ 0 ≫ 𝟙 _
              simp [horseshoeDiff]
            comm₂₃ := by simp [S_k, S_d] }
        have : Epi α.τ₁ := he
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 (ShortComplex.exact_kernel _)
      refine ⟨?_, ?_⟩
      · let β : ShortComplex.mk
            ((HomologicalComplex.shortComplexFunctor' B (ComplexShape.down ℕ) 1 0 0).obj K).f
            ((HomologicalComplex.shortComplexFunctor' B (ComplexShape.down ℕ) 1 0 0).map π).τ₂
            (by
              rw [← ((HomologicalComplex.shortComplexFunctor' B
                (ComplexShape.down ℕ) 1 0 0).map π).comm₁₂]
              simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
                HomologicalComplex.single_obj_d, comp_zero]) ≅ S_d :=
          ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
            (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 S.X₂)
            (by simp [S_d, hk10])
            (by
              have hπi : π.f 0 = π₀ ≫
                  (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 S.X₂).inv :=
                HomologicalComplex.mkHomToSingle_f π₀ (fun i hi ↦ by
                  obtain rfl : i = 1 := by simpa using hi.symm
                  exact hπ₀)
              change 𝟙 _ ≫ π₀ = π.f 0 ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 S.X₂).hom
              rw [Category.id_comp, hπi, Category.assoc, Iso.inv_hom_id, Category.comp_id])
        exact (ShortComplex.exact_iff_of_iso β).2 hSd_ex
      · have hSg : ((HomologicalComplex.shortComplexFunctor' B (ComplexShape.down ℕ) 1 0 0).map
            π).τ₂ = π₀ := by
          rw [HomologicalComplex.shortComplexFunctor'_map_τ₂]
          exact hπ_zero
        rw [hSg]
        exact (horseshoeStages hS P₁ P₃ 0).epi_p₂
    · rw [quasiIsoAt_iff_exactAt' π (n + 1) (ChainComplex.exactAt_succ_single_obj _ _)]
      rw [HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n (by simp) (by simp)]
      have he : Epi (horseshoeStages hS P₁ P₃ (n + 2)).p₂ :=
        (horseshoeStages hS P₁ P₃ (n + 2)).epi_p₂
      let S₁ := ShortComplex.mk (K.d (n + 2) (n + 1)) (K.d (n + 1) n) (K.d_comp_d _ _ _)
      let S_mid := ShortComplex.mk (kernel.ι (horseshoeStages hS P₁ P₃ (n + 1)).p₂)
        ((horseshoeStages hS P₁ P₃ (n + 1)).p₂ ≫ kernel.ι (horseshoeStages hS P₁ P₃ n).p₂)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ kernel.ι (horseshoeStages hS P₁ P₃ n).p₂)
            (kernel.condition (horseshoeStages hS P₁ P₃ (n + 1)).p₂)).trans zero_comp))
      let S₂ := ShortComplex.mk (kernel.ι (horseshoeStages hS P₁ P₃ (n + 1)).p₂)
        (horseshoeStages hS P₁ P₃ (n + 1)).p₂ (kernel.condition _)
      let α₁ : S₁ ⟶ S_mid :=
        { τ₁ := (horseshoeStages hS P₁ P₃ (n + 2)).p₂
          τ₂ := 𝟙 _
          τ₃ := 𝟙 _
          comm₁₂ :=
            ((Category.comp_id (K.d (n + 2) (n + 1))).trans
              (ChainComplex.of_d (fun k ↦ P₁.complex.X k ⊞ P₃.complex.X k)
                (horseshoeDiff hS P₁ P₃) (n + 1))).symm
          comm₂₃ :=
            (Category.id_comp (horseshoeDiff hS P₁ P₃ n)).trans
              ((Category.comp_id (K.d (n + 1) n)).trans
                (ChainComplex.of_d (fun k ↦ P₁.complex.X k ⊞ P₃.complex.X k)
                  (horseshoeDiff hS P₁ P₃) n)).symm }
      let α₂ : S₂ ⟶ S_mid :=
        { τ₁ := 𝟙 _
          τ₂ := 𝟙 _
          τ₃ := kernel.ι (horseshoeStages hS P₁ P₃ n).p₂
          comm₁₂ := by simp [S_mid, S₂]
          comm₂₃ := by simp [S_mid, S₂] }
      have : Epi α₁.τ₁ := he
      have : Mono α₂.τ₃ := equalizer.ι_mono
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α₁).2
        ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono α₂).1
          (ShortComplex.exact_kernel (horseshoeStages hS P₁ P₃ (n + 1)).p₂))⟩
  let res : ProjectiveResolution S.X₂ :=
    { complex := K
      projective := fun n ↦ by
        have := P₁.projective n
        have := P₃.projective n
        dsimp [K]
        infer_instance
      π := π
      quasiIso := hq }
  let inl : P₁.complex ⟶ res.complex :=
    { f := fun _ ↦ biprod.inl
      comm' := by
        rintro _ n rfl
        exact (congrArg (biprod.inl ≫ ·)
          (ChainComplex.of_d (fun k ↦ P₁.complex.X k ⊞ P₃.complex.X k)
            (horseshoeDiff hS P₁ P₃) n)).trans (horseshoeDiff_inl hS P₁ P₃ n) }
  let snd : res.complex ⟶ P₃.complex :=
    { f := fun _ ↦ biprod.snd
      comm' := by
        rintro _ n rfl
        exact (horseshoeDiff_snd hS P₁ P₃ n).symm.trans
          (congrArg (· ≫ biprod.snd)
            (ChainComplex.of_d (fun k ↦ P₁.complex.X k ⊞ P₃.complex.X k)
              (horseshoeDiff hS P₁ P₃) n)).symm }
  exact
    { res := res
      inl := inl
      snd := snd
      inl_snd := by ext; simp [inl, snd]
      inl_π := by
        refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
        rcases n with _ | n
        · simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero, inl, res,
            hπ_zero]
          have hp1 : (syzygyStages P₁ 0).p = P₁.π.f 0 := Category.comp_id _
          exact (horseshoeStages hS P₁ P₃ 0).inl_p₂.trans (congrArg (· ≫ S.f) hp1)
        · exact (isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n)).eq_of_tgt _ _
      π_g := by
        refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
        rcases n with _ | n
        · simp only [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero, snd, res,
            hπ_zero]
          have hp3 : (syzygyStages P₃ 0).p = P₃.π.f 0 := Category.comp_id _
          exact (horseshoeStages hS P₁ P₃ 0).p₂_g.trans (congrArg (biprod.snd ≫ ·) hp3)
        · exact (isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n)).eq_of_tgt _ _
      degreewiseSplitting := fun _ ↦ ShortComplex.Splitting.ofHasBinaryBiproduct _ _ }

end Horseshoe

section AcyclicResolutions

/-! ### Left-derived functors from `F`-acyclic resolutions -/

variable {B D : Type*} [Category* B] [Category* D] [Abelian B] [Abelian D]
  [EnoughProjectives B]

/-- An object `Y : B` is `F`-acyclic when all higher left-derived functors
`(F.leftDerived (q + 1)).obj Y` vanish. -/
def IsFAcyclic (F : B ⥤ D) [F.Additive] (Y : B) : Prop :=
  ∀ q : ℕ, IsZero ((F.leftDerived (q + 1)).obj Y)

theorem isFAcyclic_iff (F : B ⥤ D) [F.Additive] (Y : B) :
    IsFAcyclic F Y ↔ ∀ q : ℕ, IsZero ((F.leftDerived (q + 1)).obj Y) :=
  Iff.rfl

lemma isFAcyclic_of_projective (F : B ⥤ D) [F.Additive] (Y : B) [Projective Y] :
    IsFAcyclic F Y :=
  fun q ↦ Functor.isZero_leftDerived_obj_projective_succ F q Y

lemma isFAcyclic_of_iso (F : B ⥤ D) [F.Additive] {X Y : B} (e : X ≅ Y) (hX : IsFAcyclic F X) :
    IsFAcyclic F Y :=
  fun q ↦ (hX q).of_iso ((F.leftDerived (q + 1)).mapIso e.symm)

/-- Given a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` where `X₃` is `F`-acyclic, the
right-exact additive functor `F` preserves its short exactness; if `X₂` is also `F`-acyclic,
then so is `X₁`. -/
theorem map_shortExact_of_isFAcyclic (F : B ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {S : ShortComplex B} (hS : S.ShortExact) (h₃ : IsFAcyclic F S.X₃) :
    (S.map F).ShortExact := by
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := projectiveHorseshoe hS P₁ P₃
  let FS : ShortComplex (ChainComplex D ℕ) :=
    (ShortComplex.mk H.inl H.snd H.inl_snd).map (F.mapHomologicalComplex (ComplexShape.down ℕ))
  have hFS : FS.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
      ((H.degreewiseSplitting p).map F).shortExact
  have hH1 : IsZero (FS.X₃.homology 1) :=
    (h₃ 0).of_iso (P₃.isoLeftDerivedObj F 1).symm
  have hEx1 := hFS.homology_exact₁ 1 0 (by simp)
  have hEx2 := hFS.homology_exact₂ 0
  have hmono0 : Mono (HomologicalComplex.homologyMap FS.f 0) :=
    hEx1.mono_g (hH1.eq_of_src _ _)
  have hepi0 : Epi (HomologicalComplex.homologyMap FS.g 0) := by
    have := hS.epi_g
    have : Epi (F.map S.g) := inferInstance
    let e₂ := projectiveResolutionLeftDerivedZeroIso F H.res
    let e₃ := projectiveResolutionLeftDerivedZeroIso F P₃
    have hnat := projectiveResolutionLeftDerivedZeroIso_naturality F H.snd
      (by simpa [HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero] using
        HomologicalComplex.congr_hom H.π_g.symm 0)
    have h_eq : HomologicalComplex.homologyMap FS.g 0 = (e₂.hom ≫ F.map S.g) ≫ e₃.inv := by
      dsimp only [e₂, e₃, FS, ShortComplex.map_g]
      rw [← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h_eq]
    infer_instance
  have hSH_zero :
      HomologicalComplex.homologyMap FS.f 0 ≫ HomologicalComplex.homologyMap FS.g 0 = 0 := by
    rw [← HomologicalComplex.homologyMap_comp, FS.zero, HomologicalComplex.homologyMap_zero]
  have hSH : (ShortComplex.mk (HomologicalComplex.homologyMap FS.f 0)
      (HomologicalComplex.homologyMap FS.g 0) hSH_zero).ShortExact :=
    ShortComplex.ShortExact.mk' hEx2 hmono0 hepi0
  let e₁ := projectiveResolutionLeftDerivedZeroIso F P₁
  let e₂ := projectiveResolutionLeftDerivedZeroIso F H.res
  let e₃ := projectiveResolutionLeftDerivedZeroIso F P₃
  have hinl0 : H.inl.f 0 ≫ H.res.π.f 0 = P₁.π.f 0 ≫ ((ChainComplex.single₀ B).map S.f).f 0 := by
    simpa [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom H.inl_π 0
  have hsnd0 : H.snd.f 0 ≫ P₃.π.f 0 = H.res.π.f 0 ≫ ((ChainComplex.single₀ B).map S.g).f 0 := by
    simpa [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom H.π_g.symm 0
  let α : ShortComplex.mk (HomologicalComplex.homologyMap FS.f 0)
      (HomologicalComplex.homologyMap FS.g 0) hSH_zero ≅ S.map F :=
    ShortComplex.isoMk e₁ e₂ e₃
      (by
        dsimp only [e₁, e₂, FS, ShortComplex.map_f]
        simpa [ChainComplex.single₀_map_f_zero] using
          (projectiveResolutionLeftDerivedZeroIso_naturality F H.inl hinl0).symm)
      (by
        dsimp only [e₂, e₃, FS, ShortComplex.map_g]
        simpa [ChainComplex.single₀_map_f_zero] using
          (projectiveResolutionLeftDerivedZeroIso_naturality F H.snd hsnd0).symm)
  exact ShortComplex.shortExact_of_iso α hSH

theorem isFAcyclic_X₁_of_shortExact (F : B ⥤ D) [F.Additive]
    {S : ShortComplex B} (hS : S.ShortExact) (h₂ : IsFAcyclic F S.X₂) (h₃ : IsFAcyclic F S.X₃) :
    IsFAcyclic F S.X₁ := by
  intro q
  let P₁ := projectiveResolution S.X₁
  let P₃ := projectiveResolution S.X₃
  let H := projectiveHorseshoe hS P₁ P₃
  let FS : ShortComplex (ChainComplex D ℕ) :=
    (ShortComplex.mk H.inl H.snd H.inl_snd).map (F.mapHomologicalComplex (ComplexShape.down ℕ))
  have hFS : FS.ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
      ((H.degreewiseSplitting p).map F).shortExact
  have hH3 : IsZero (FS.X₃.homology (q + 2)) :=
    (h₃ (q + 1)).of_iso (P₃.isoLeftDerivedObj F (q + 2)).symm
  have hH2 : IsZero (FS.X₂.homology (q + 1)) :=
    (h₂ q).of_iso (H.res.isoLeftDerivedObj F (q + 1)).symm
  have hEx := hFS.homology_exact₁ (q + 2) (q + 1) (by simp)
  have hz1 : IsZero (FS.X₁.homology (q + 1)) :=
    hEx.isZero_X₂ (hH3.eq_of_src _ _) (hH2.eq_of_tgt _ _)
  exact hz1.of_iso (P₁.isoLeftDerivedObj F (q + 1))

omit [EnoughProjectives B] in
private lemma quasiIsoAt₀_single₀_exact_and_epi {Y : B} {K : ChainComplex B ℕ}
    (π : K ⟶ (ChainComplex.single₀ B).obj Y) [QuasiIso π] :
    (ShortComplex.mk (K.d 1 0) (π.f 0) (by
      rw [← π.comm 1 0, HomologicalComplex.single_obj_d, comp_zero])).Exact ∧ Epi (π.f 0) := by
  have hq := (ChainComplex.quasiIsoAt₀_iff π).1 inferInstance
  rw [ShortComplex.quasiIso_iff_of_zeros' _ (by simp) rfl rfl] at hq
  refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).1 hq
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm) ?_
  simp only [HomologicalComplex.shortComplexFunctor'_map_τ₂, Iso.refl_hom]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

omit [EnoughProjectives B] in
/-- Lifting `𝟙 Y` from a projective resolution `Q : ProjectiveResolution Y` to an arbitrary
resolution `π : K ⟶ (ChainComplex.single₀ B).obj Y` (`QuasiIso π`). -/
noncomputable def liftToResolution {Y : B} (Q : ProjectiveResolution Y) {K : ChainComplex B ℕ}
    (π : K ⟶ (ChainComplex.single₀ B).obj Y) [QuasiIso π] : Q.complex ⟶ K := by
  have h0 := quasiIsoAt₀_single₀_exact_and_epi π
  have hπ0 : Epi (π.f 0) := h0.2
  have hex0 := h0.1
  have hproj0 : Projective (Q.complex.X 0) := Q.projective 0
  have hproj1 : Projective (Q.complex.X 1) := Q.projective 1
  let f₀ : Q.complex.X 0 ⟶ K.X 0 := Projective.factorThru (Q.π.f 0) (π.f 0)
  have hf₀ : f₀ ≫ π.f 0 = Q.π.f 0 := Projective.factorThru_comp _ _
  let f₁ : Q.complex.X 1 ⟶ K.X 1 :=
    hex0.liftFromProjective (Q.complex.d 1 0 ≫ f₀)
      (by rw [Category.assoc, hf₀, Q.complex_d_comp_π_f_zero])
  have hf₁ : f₁ ≫ K.d 1 0 = Q.complex.d 1 0 ≫ f₀ := hex0.liftFromProjective_comp _ _
  exact ChainComplex.mkHom Q.complex K f₀ f₁ hf₁ fun n ⟨g, g', w⟩ ↦ by
    have hex : (ShortComplex.mk (K.d (n + 2) (n + 1)) (K.d (n + 1) n)
        (K.d_comp_d _ _ _)).Exact := by
      have hk := (quasiIsoAt_iff_exactAt' π (n + 1)
        (ChainComplex.exactAt_succ_single_obj _ _)).1 inferInstance
      exact (HomologicalComplex.exactAt_iff' K (n + 2) (n + 1) n (by simp) (by simp)).1 hk
    have hproj : Projective (Q.complex.X (n + 2)) := Q.projective (n + 2)
    refine ⟨hex.liftFromProjective (Q.complex.d (n + 2) (n + 1) ≫ g') (by simp [w]),
      hex.liftFromProjective_comp _ _⟩

omit [EnoughProjectives B] in
private lemma liftToResolution_f_zero {Y : B} (Q : ProjectiveResolution Y) {K : ChainComplex B ℕ}
    (π : K ⟶ (ChainComplex.single₀ B).obj Y) [QuasiIso π] :
    (liftToResolution Q π).f 0 =
      @Projective.factorThru _ _ _ _ _ (Q.projective 0) (Q.π.f 0) (π.f 0)
        (quasiIsoAt₀_single₀_exact_and_epi π).2 := by
  dsimp [liftToResolution]
  rfl

omit [EnoughProjectives B] in
@[reassoc (attr := simp)]
lemma liftToResolution_comp_π {Y : B} (Q : ProjectiveResolution Y) {K : ChainComplex B ℕ}
    (π : K ⟶ (ChainComplex.single₀ B).obj Y) [QuasiIso π] :
    liftToResolution Q π ≫ π = Q.π := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rcases n with _ | n
  · have hπ0 : Epi (π.f 0) := (quasiIsoAt₀_single₀_exact_and_epi π).2
    simp only [HomologicalComplex.comp_f, liftToResolution_f_zero]
    exact Projective.factorThru_comp _ _
  · exact (isZero_single_obj_X _ _ _ _ (Nat.succ_ne_zero n)).eq_of_tgt _ _

omit [EnoughProjectives B] in
private noncomputable def acyclicCycleShortComplex (R : ChainComplex B ℕ) : ℕ → ShortComplex B
  | 0 => ShortComplex.mk (R.iCycles 1) (R.toCycles 1 0 ≫ R.cycles₀Iso.hom) (by
      rw [← Category.assoc, iCycles_toCycles, zero_comp])
  | m + 1 => ShortComplex.mk (R.iCycles (m + 2)) (R.toCycles (m + 2) (m + 1))
      (iCycles_toCycles R (m + 2) (m + 1))

private lemma isZero_acyclic_map_homology_of_isFAcyclic (F : B ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] {R : ChainComplex B ℕ} (hR : R.Acyclic)
    (hRF : ∀ n, IsFAcyclic F (R.X n)) (n : ℕ) :
    IsZero (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj R).homology n) := by
  have hcyc : ∀ m : ℕ, IsFAcyclic F (R.cycles (m + 1)) ∧
      ((acyclicCycleShortComplex R m).map F).ShortExact := by
    intro m
    induction m with
    | zero =>
      have hS₀ : (acyclicCycleShortComplex R 0).ShortExact := by
        have hEx := (HomologicalComplex.exactAt_iff' R 1 0 0 (by simp) (by simp)).1 (hR 0)
        have hepi : Epi (R.d 1 0) :=
          (ShortComplex.exact_iff_epi _ (by simp)).1 hEx
        have hker := R.cyclesIsKernel 1 0 (by simp)
        have hfac : R.toCycles 1 0 ≫ R.cycles₀Iso.hom = R.d 1 0 := by
          dsimp [ChainComplex.cycles₀Iso]
          exact toCycles_i R 1 0
        have : Mono (acyclicCycleShortComplex R 0).f := inferInstanceAs (Mono (R.iCycles 1))
        refine ShortComplex.ShortExact.mk' ?_ inferInstance (by
          change Epi (R.toCycles 1 0 ≫ R.cycles₀Iso.hom)
          rw [hfac]; exact hepi)
        apply ShortComplex.exact_of_f_is_kernel
        refine KernelFork.IsLimit.ofι _ _ (fun x hx ↦ hker.lift (KernelFork.ofι x (by
            change x ≫ R.d 1 0 = 0
            rw [← hfac]; exact hx)))
          (fun _ _ ↦ hker.fac _ WalkingParallelPair.zero)
          (fun x hx m hm ↦ by
            dsimp [acyclicCycleShortComplex] at hm
            have hfac_ker : hker.lift (KernelFork.ofι x (by
                change x ≫ R.d 1 0 = 0
                rw [← hfac]
                exact hx)) ≫ R.iCycles 1 = x :=
              hker.fac _ WalkingParallelPair.zero
            exact Fork.IsLimit.hom_ext hker (hm.trans hfac_ker.symm))
      refine ⟨isFAcyclic_X₁_of_shortExact F hS₀ (hRF 1) (hRF 0),
        map_shortExact_of_isFAcyclic F hS₀ (hRF 0)⟩
    | succ m ih =>
      have hS' : (acyclicCycleShortComplex R (m + 1)).ShortExact :=
        R.shortExact_mk_iCycles_toCycles (m + 2) (m + 1) (by simp) (hR (m + 1))
      have hcyc_prev : IsFAcyclic F (R.cycles (m + 1)) := ih.1
      refine ⟨isFAcyclic_X₁_of_shortExact F hS' (hRF (m + 2)) hcyc_prev,
        map_shortExact_of_isFAcyclic F hS' hcyc_prev⟩
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  rcases n with _ | n
  · rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)]
    have hS0 := (hcyc 0).2
    have hfac : F.map (R.toCycles 1 0 ≫ R.cycles₀Iso.hom) = F.map (R.d 1 0) := by
      congr 1
      dsimp [ChainComplex.cycles₀Iso]
      exact toCycles_i R 1 0
    have hepi : Epi (F.map (R.d 1 0)) := by
      rw [← hfac]
      exact hS0.epi_g
    exact (ShortComplex.exact_iff_epi _ (by simp)).2 hepi
  · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)]
    rcases n with _ | n
    · have hS0 := (hcyc 0).2
      have hS1 := (hcyc 1).2
      have hfac0 : F.map (R.toCycles 1 0 ≫ R.cycles₀Iso.hom) = F.map (R.d 1 0) := by
        congr 1
        dsimp [ChainComplex.cycles₀Iso]
        exact toCycles_i R 1 0
      have hmono : Mono (F.map (R.iCycles 1)) := hS0.mono_f
      have hepi : Epi (F.map (R.toCycles 2 1)) := hS1.epi_g
      let e0 : (acyclicCycleShortComplex R 0).map F ≅
          ShortComplex.mk (F.map (R.iCycles 1)) (F.map (R.d 1 0))
            (by rw [← F.map_comp, iCycles_d, F.map_zero]) :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by dsimp [acyclicCycleShortComplex]; simp)
          (by dsimp [acyclicCycleShortComplex]; rw [Category.id_comp, Category.comp_id, hfac0])
      have hEx0 : (ShortComplex.mk (F.map (R.iCycles 1)) (F.map (R.d 1 0))
          (by rw [← F.map_comp, iCycles_d, F.map_zero])).Exact :=
        (ShortComplex.exact_iff_of_iso e0).1 hS0.exact
      let α : ShortComplex.mk (F.map (R.d 2 1)) (F.map (R.d 1 0))
            (by rw [← F.map_comp, R.d_comp_d, F.map_zero]) ⟶
          ShortComplex.mk (F.map (R.iCycles 1)) (F.map (R.d 1 0))
            (by rw [← F.map_comp, iCycles_d, F.map_zero]) :=
        { τ₁ := F.map (R.toCycles 2 1)
          τ₂ := 𝟙 _
          τ₃ := 𝟙 _
          comm₁₂ := by dsimp; rw [Category.comp_id, ← F.map_comp, toCycles_i]
          comm₂₃ := by simp }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 hEx0
    · have hS1 := (hcyc (n + 1)).2
      have hS2 := (hcyc (n + 2)).2
      have hmono : Mono (F.map (R.iCycles (n + 2))) := hS1.mono_f
      have hepi : Epi (F.map (R.toCycles (n + 3) (n + 2))) := hS2.epi_g
      have hS1' : (ShortComplex.mk (F.map (R.iCycles (n + 2)))
          (F.map (R.toCycles (n + 2) (n + 1))) (by
            rw [← F.map_comp, iCycles_toCycles, F.map_zero])).Exact := hS1.exact
      let T := ShortComplex.mk (F.map (R.iCycles (n + 2))) (F.map (R.d (n + 2) (n + 1)))
        (by rw [← F.map_comp, iCycles_d, F.map_zero])
      let β : ShortComplex.mk (F.map (R.iCycles (n + 2)))
          (F.map (R.toCycles (n + 2) (n + 1)))
          (by rw [← F.map_comp, iCycles_toCycles, F.map_zero]) ⟶ T :=
        { τ₁ := 𝟙 _
          τ₂ := 𝟙 _
          τ₃ := F.map (R.iCycles (n + 1))
          comm₁₂ := by simp [T]
          comm₂₃ := by dsimp [T]; rw [Category.id_comp, ← F.map_comp, toCycles_i] }
      have hmono₁ : Mono (F.map (R.iCycles (n + 1))) := by
        rcases n with _ | m
        · exact (hcyc 0).2.mono_f
        · exact (hcyc (m + 1)).2.mono_f
      have : Mono (F.map (R.iCycles (n + 1))) := hmono₁
      have hT : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono β).1 hS1'
      let α : ShortComplex.mk (F.map (R.d (n + 3) (n + 2))) (F.map (R.d (n + 2) (n + 1)))
          (by rw [← F.map_comp, R.d_comp_d, F.map_zero]) ⟶ T :=
        { τ₁ := F.map (R.toCycles (n + 3) (n + 2))
          τ₂ := 𝟙 _
          τ₃ := 𝟙 _
          comm₁₂ := by dsimp [T]; rw [Category.comp_id, ← F.map_comp, toCycles_i]
          comm₂₃ := by simp [T] }
      exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2 hT

/-- **Left-derived functors from `F`-acyclic resolutions.** If `K : ChainComplex B ℕ` has
`F`-acyclic terms (`∀ p, IsFAcyclic F (K.X p)`), `π : K ⟶ (ChainComplex.single₀ B).obj Y` is
a quasi-isomorphism, `Q : ProjectiveResolution Y`, and `φ : Q.complex ⟶ K` lifts `𝟙 Y`
(`φ ≫ π = Q.π`), then `(F.mapHomologicalComplex _).map φ` is a quasi-isomorphism. -/
theorem quasiIso_map_of_acyclic_resolution (F : B ⥤ D) [F.Additive] [PreservesFiniteColimits F]
    {Y : B} {K : ChainComplex B ℕ} (π : K ⟶ (ChainComplex.single₀ B).obj Y) [QuasiIso π]
    (hK : ∀ p, IsFAcyclic F (K.X p)) (Q : ProjectiveResolution Y)
    (φ : Q.complex ⟶ K) (hφ : φ ≫ π = Q.π) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) := by
  let E : ℕ → B
    | 0 => (0 : B)
    | n + 1 => Projective.over (K.X (n + 1))
  let toKTerm : (n : ℕ) → E n ⟶ K.X n
    | 0 => 0
    | n + 1 => Projective.π (K.X (n + 1))
  have hepi_toKTerm : ∀ n, Epi (toKTerm (n + 1)) := fun n ↦
    inferInstanceAs (Epi (Projective.π (K.X (n + 1))))
  let T : ChainComplex B ℕ := ChainComplex.of (fun n ↦ E (n + 1) ⊞ E n)
    (fun _ ↦ biprod.snd ≫ biprod.inl) (fun _ ↦ by simp)
  let hHom : ∀ i j, (ComplexShape.down ℕ).Rel j i → (T.X i ⟶ T.X j)
    | _, _, rfl => biprod.fst ≫ biprod.inr
  have hd_T : ∀ m, T.d (m + 1) m = biprod.snd ≫ biprod.inl := fun m ↦ by
    dsimp [T]
    exact ChainComplex.of_d _ _ m
  have hh_T : ∀ m, hHom m (m + 1) (ComplexShape.down_mk (m + 1) m rfl) =
      biprod.fst ≫ biprod.inr := fun _ ↦ rfl
  have hT_homotopy : Homotopy (𝟙 T) 0 :=
    (Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun n ↦ by
      rcases n with _ | n
      · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (ComplexShape.down_mk 1 0 rfl)
          (by simp)]
        refine biprod.hom_ext' _ _ ?_ ?_
        · rw [hh_T 0, hd_T 0]
          simp [T]
        · exact (isZero_zero B).eq_of_src _ _
      · rw [Homotopy.nullHomotopicMap'_f (ComplexShape.down_mk (n + 2) (n + 1) rfl)
          (ComplexShape.down_mk (n + 1) n rfl)]
        refine biprod.hom_ext' _ _ ?_ ?_
        · rw [hd_T n, hh_T n, hh_T (n + 1), hd_T (n + 1)]
          simp [T]
        · rw [hd_T n, hh_T n, hh_T (n + 1), hd_T (n + 1)]
          simp [T])).trans (Homotopy.nullHomotopy' hHom)
  have hT_acyclic : T.Acyclic := fun n ↦
    (HomologicalComplex.exactAt_iff_isZero_homology T n).2
      ((IsZero.iff_id_eq_zero _).2 (by
        have h1 := HomologicalComplex.homologyMap_id T n
        have h2 := hT_homotopy.homologyMap_eq n
        rw [← h1, h2, HomologicalComplex.homologyMap_zero]))
  let fromT : T ⟶ K :=
    { f := fun n ↦ biprod.desc (toKTerm (n + 1) ≫ K.d (n + 1) n) (toKTerm n)
      comm' := by
        rintro _ n rfl
        apply biprod.hom_ext' <;> simp [T, K.d_comp_d] }
  let ψ : T ⊞ Q.complex ⟶ K := biprod.desc fromT φ
  have hepi_ψ : Epi ψ := by
    apply HomologicalComplex.epi_of_epi_f
    intro n
    rcases n with _ | n
    · apply Preadditive.epi_of_cancel_zero
      intro W g hg
      have hT0 : fromT.f 0 ≫ g = 0 := by
        have := (biprod.inl : T ⟶ T ⊞ Q.complex).f 0 ≫= hg
        simpa [ψ, ← HomologicalComplex.comp_f] using this
      have hQ0 : φ.f 0 ≫ g = 0 := by
        have := (biprod.inr : Q.complex ⟶ T ⊞ Q.complex).f 0 ≫= hg
        simpa [ψ, ← HomologicalComplex.comp_f] using this
      have hd10 : K.d 1 0 ≫ g = 0 := by
        have := biprod.inl ≫= hT0
        simp only [fromT, biprod.inl_desc_assoc, Category.assoc] at this
        exact (cancel_epi (toKTerm 1)).1 (by simpa using this)
      have h0 := quasiIsoAt₀_single₀_exact_and_epi π
      have hex0 := h0.1
      have hepi_π0 : Epi (π.f 0) := h0.2
      obtain ⟨h, hh⟩ := CokernelCofork.IsColimit.desc' hex0.gIsCokernel g hd10
      have hh' : π.f 0 ≫ h = g := hh
      have hh0 : h = 0 := (cancel_epi (Q.π.f 0)).1 (by
        have hcomm : Q.π.f 0 = φ.f 0 ≫ π.f 0 := by rw [← hφ]; rfl
        rw [hcomm, Category.assoc, hh', hQ0, comp_zero])
      rw [← hh', hh0, comp_zero]
    · have hfac : (biprod.inr ≫ (biprod.inl : T ⟶ T ⊞ Q.complex).f (n + 1)) ≫ ψ.f (n + 1) =
          toKTerm (n + 1) := by
        simp [ψ, fromT]
      exact epi_of_epi_fac hfac
  have hqi_fromT_Q : QuasiIso (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let S_bp := ShortComplex.mk (biprod.inl : T ⟶ T ⊞ Q.complex) biprod.snd (by simp)
    have hS_bp : S_bp.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.Splitting.ofHasBinaryBiproduct T Q.complex).exact
        inferInstance inferInstance
    have hz1 : IsZero (T.homology n) := (hT_acyclic n).isZero_homology
    have hMono :
        Mono (HomologicalComplex.homologyMap (biprod.snd : T ⊞ Q.complex ⟶ Q.complex) n) :=
      (hS_bp.homology_exact₂ n).mono_g (hz1.eq_of_src _ _)
    have hEpi :
        Epi (HomologicalComplex.homologyMap (biprod.snd : T ⊞ Q.complex ⟶ Q.complex) n) := by
      by_cases hn : ∃ m, (ComplexShape.down ℕ).Rel n m
      · obtain ⟨m, hnm⟩ := hn
        exact (hS_bp.homology_exact₃ n m hnm).epi_f ((hT_acyclic m).isZero_homology.eq_of_tgt _ _)
      · exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ n (by
          rintro m hm; exact hn ⟨m, hm⟩)
    have : IsIso (HomologicalComplex.homologyMap (biprod.snd : T ⊞ Q.complex ⟶ Q.complex) n) :=
      isIso_of_mono_of_epi _
    have hcomp : (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) ≫ biprod.snd = 𝟙 Q.complex := by simp
    have hhom : HomologicalComplex.homologyMap (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) n ≫
        HomologicalComplex.homologyMap (biprod.snd : T ⊞ Q.complex ⟶ Q.complex) n = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, hcomp, HomologicalComplex.homologyMap_id]
    have : IsIso (HomologicalComplex.homologyMap (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) n ≫
        HomologicalComplex.homologyMap (biprod.snd : T ⊞ Q.complex ⟶ Q.complex) n) := by
      rw [hhom]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (HomologicalComplex.homologyMap (biprod.snd : T ⊞ Q.complex ⟶ Q.complex) n)
  have hqi_φ : QuasiIso φ := by
    have : QuasiIso (φ ≫ π) := by rw [hφ]; infer_instance
    exact quasiIso_of_comp_right φ π
  have hqi_ψ : QuasiIso ψ := by
    have hcomp : (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) ≫ ψ = φ := by simp [ψ]
    rw [← hcomp] at hqi_φ
    exact quasiIso_of_comp_left (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) ψ
  let R := kernel ψ
  let S_ker : ShortComplex (ChainComplex B ℕ) :=
    ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition ψ)
  have hS_ker : S_ker.ShortExact := TauCeti.kernelSequence_shortExact ψ
  have hR_acyclic : R.Acyclic := hS_ker.acyclic_X₁ hqi_ψ
  have hT_proj : ∀ p, Projective (T.X p) := fun p ↦ by
    have : Projective (E p) := by rcases p with _ | p <;> dsimp [E] <;> infer_instance
    have : Projective (E (p + 1)) := by dsimp [E]; infer_instance
    dsimp [T]; infer_instance
  have hTQ_proj : ∀ p, Projective ((T ⊞ Q.complex).X p) := fun p ↦ by
    have := hT_proj p
    have := Q.projective p
    exact Projective.of_iso (HomologicalComplex.biprodXIso T Q.complex p).symm inferInstance
  have hR_acyc : ∀ p, IsFAcyclic F (R.X p) := fun p ↦ by
    have := hTQ_proj p
    exact isFAcyclic_X₁_of_shortExact F (hS_ker.map (HomologicalComplex.eval B _ p))
      (isFAcyclic_of_projective F ((T ⊞ Q.complex).X p)) (hK p)
  have hFR_acyclic : ((F.mapHomologicalComplex _).obj R).Acyclic := fun n ↦
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
      (isZero_acyclic_map_homology_of_isFAcyclic F hR_acyclic hR_acyc n)
  have hFS_ker : (S_ker.map (F.mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact :=
    HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
      map_shortExact_of_isFAcyclic F (hS_ker.map (HomologicalComplex.eval B _ p)) (hK p)
  have hFψ : QuasiIso ((F.mapHomologicalComplex _).map ψ) :=
    hFS_ker.quasiIso_g_iff.2 hFR_acyclic
  have hFinr : QuasiIso ((F.mapHomologicalComplex _).map
      (biprod.inr : Q.complex ⟶ T ⊞ Q.complex)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hFT_homotopy : Homotopy (𝟙 ((F.mapHomologicalComplex _).obj T)) 0 :=
      (Homotopy.ofEq ((F.mapHomologicalComplex _).map_id _).symm).trans
        ((F.mapHomotopy hT_homotopy).trans
          (Homotopy.ofEq ((F.mapHomologicalComplex _).map_zero _ _)))
    have hFT : ((F.mapHomologicalComplex _).obj T).Acyclic := fun n ↦
      (HomologicalComplex.exactAt_iff_isZero_homology _ n).2
        ((IsZero.iff_id_eq_zero _).2 (by
          have h1 := HomologicalComplex.homologyMap_id ((F.mapHomologicalComplex _).obj T) n
          have h2 := hFT_homotopy.homologyMap_eq n
          rw [← h1, h2, HomologicalComplex.homologyMap_zero]))
    have hFS_bp : ((ShortComplex.mk (biprod.inl : T ⟶ T ⊞ Q.complex) biprod.snd (by simp)).map
        (F.mapHomologicalComplex _)).ShortExact :=
      HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦
        ((ShortComplex.Splitting.ofHasBinaryBiproduct _ _).map
          (HomologicalComplex.eval B _ p ⋙ F)).shortExact
    have hz := (hFT n).isZero_homology
    have hMono : Mono (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex _).map (biprod.snd : T ⊞ Q.complex ⟶ Q.complex)) n) :=
      (hFS_bp.homology_exact₂ n).mono_g (hz.eq_of_src _ _)
    have hEpi : Epi (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex _).map (biprod.snd : T ⊞ Q.complex ⟶ Q.complex)) n) := by
      by_cases hn : ∃ m, (ComplexShape.down ℕ).Rel n m
      · obtain ⟨m, hnm⟩ := hn
        exact (hFS_bp.homology_exact₃ n m hnm).epi_f ((hFT m).isZero_homology.eq_of_tgt _ _)
      · exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ n (by
          rintro m hm; exact hn ⟨m, hm⟩)
    have : IsIso (HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex _).map (biprod.snd : T ⊞ Q.complex ⟶ Q.complex)) n) :=
      isIso_of_mono_of_epi _
    have hcomp : (F.mapHomologicalComplex _).map (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) ≫
        (F.mapHomologicalComplex _).map (biprod.snd : T ⊞ Q.complex ⟶ Q.complex) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]
    have hhom : HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map
          (biprod.inr : Q.complex ⟶ T ⊞ Q.complex)) n ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map
          (biprod.snd : T ⊞ Q.complex ⟶ Q.complex)) n = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, hcomp, HomologicalComplex.homologyMap_id]
    have : IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map
          (biprod.inr : Q.complex ⟶ T ⊞ Q.complex)) n ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map
          (biprod.snd : T ⊞ Q.complex ⟶ Q.complex)) n) := by
      rw [hhom]; infer_instance
    exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex _).map (biprod.snd : T ⊞ Q.complex ⟶ Q.complex)) n)
  have hcomp : (F.mapHomologicalComplex _).map (biprod.inr : Q.complex ⟶ T ⊞ Q.complex) ≫
      (F.mapHomologicalComplex _).map ψ = (F.mapHomologicalComplex _).map φ := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    simp [ψ]
  rw [← hcomp]
  infer_instance

/-- Computing `(F.leftDerived n).obj Y` from an `F`-acyclic resolution `K` of `Y`. -/
noncomputable def leftDerivedObjIsoOfAcyclicResolution (F : B ⥤ D) [F.Additive]
    [PreservesFiniteColimits F] {Y : B} {K : ChainComplex B ℕ}
    (π : K ⟶ (ChainComplex.single₀ B).obj Y) [QuasiIso π]
    (hK : ∀ p, IsFAcyclic F (K.X p)) (n : ℕ) :
    (F.leftDerived n).obj Y ≅
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology n :=
  have := quasiIso_map_of_acyclic_resolution F π hK (projectiveResolution Y)
    (liftToResolution (projectiveResolution Y) π) (liftToResolution_comp_π _ _)
  (projectiveResolution Y).isoLeftDerivedObj F n ≪≫
    isoOfQuasiIsoAt ((F.mapHomologicalComplex _).map
      (liftToResolution (projectiveResolution Y) π)) n

end AcyclicResolutions

end Papers.arxiv_2407_20428
