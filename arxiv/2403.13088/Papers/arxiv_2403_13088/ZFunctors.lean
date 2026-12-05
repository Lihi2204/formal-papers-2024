module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zeuner, Matthias Hutzler, "The Functor
   of Points Approach to Schemes in Cubical Agda", arXiv:2403.13088 (v1),
   https://arxiv.org/abs/2403.13088v1, DOI: https://doi.org/10.4230/LIPIcs.ITP.2024.38. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.RingTheory.Localization.FractionRing

/-!
# $\mathbb{Z}$-Functors, Solution Functors, and the Global Functions Relative Adjunction

This module formalizes the functor-of-points foundations from Section 1 and Section 3 of
Max Zeuner and Matthias Hutzler, *The Functor of Points Approach to Schemes in Cubical Agda*
(`arXiv:2403.13088v1`), proved under standard Lean axioms:

1. **Category of $\mathbb{Z}$-functors, spectrum functor, affine line, and affine schemes**:
   `ZFunctor.{u} := CommRingCat.{u} ⥤ Type u`, the fully faithful spectrum functor
   `spFunctor := coyoneda`, the affine line `affineLine := forget CommRingCat.{u}` and its
   corepresentation by `Polynomial (ULift.{u} ℤ)` (and `Polynomial ℤ` at universe `0`), the
   affine scheme predicate `IsAffineZFunctor`, and the Demazure--Gabriel universe-lift contrast
   (`dgSpFunctor` is not faithful, `not_faithful_dgSpFunctor`).
2. **Polynomial equation solution functors**: multivariate integer polynomial zero-locus functors
   `mvPolyZeroLocusFunctor` and `uliftMvPolyZeroLocusFunctor`, their natural isomorphisms with the
   spectra of quotient polynomial rings `spQuotientIsoMvPolyZeroLocus` and
   `spQuotientIsoULiftMvPolyZeroLocus`, and the Fermat polynomial specialization
   `fermatPolynomial`, `fermatSolutionFunctor`, and `spFermatQuotientIso`.
3. **Ring of global functions $\mathcal{O}(X)$**: pointwise commutative ring structure on natural
   transformations `GlobalSections X` ($X \Rightarrow \mathbb{A}^1$), precomposition ring
   homomorphisms `GlobalSections.precomp`, and the functor
   `globalSectionsFunctor : ZFunctor.{u} ⥤ (CommRingCat.{u + 1})ᵒᵖ`.
4. **Relative adjunction $\mathcal{O} \dashv \mathsf{Sp}$ and ring-isomorphic counit**:
   the natural hom-equivalence `homGlobalSectionsEquiv : (R →+* GlobalSections X) ≃ (X ⟶ spObj R)`,
   the ring-isomorphic counit `ospCounitRingEquiv : R ≃+* GlobalSections (spObj R)`, the
   universe-lift inclusion `commRingOpLiftFunctor`, and the categorical right relative adjunction
   `ospRelativeHomEquiv` with natural-isomorphism counit `ospRelativeCounitIso`.

## Main declarations

* `ZFunctor`, `spFunctor`, `spObj`, `spFunctorFullyFaithful`, `spYonedaEquiv`, `affineLine`,
  `spPolynomialIsoAffineLine`, `spULiftPolynomialIsoAffineLine`, `IsAffineZFunctor`.
* `dgZFunctor`, `dgSpFunctor`, `not_faithful_dgSpFunctor`.
* `mvPolyZeroLocusFunctor`, `spQuotientIsoMvPolyZeroLocus`, `uliftMvPolyZeroLocusFunctor`,
  `spQuotientIsoULiftMvPolyZeroLocus`, `fermatPolynomial`, `fermatSolutionFunctor`,
  `spFermatQuotientIso`.
* `GlobalSections`, `GlobalSections.instCommRing`, `GlobalSections.precomp`,
  `globalSectionsFunctor`.
* `homGlobalSectionsEquiv`, `ospCounit`, `ospCounitRingEquiv`, `commRingLiftFunctor`,
  `commRingOpLiftFunctor`, `ospRelativeHomEquiv`, `ospRelativeCounit`, `ospRelativeCounitIso`.

## Source correspondence

* Section 1 (`introduction.tex:25-55`): `mvPolyZeroLocusFunctor`, `spQuotientIsoMvPolyZeroLocus`,
  `uliftMvPolyZeroLocusFunctor`, `spQuotientIsoULiftMvPolyZeroLocus`, `fermatPolynomial`,
  `fermatSolutionFunctor`, `spFermatQuotientIso`.
* `\label{def: ZFunctors}`: `ZFunctor`, `spFunctor`, `spObj`, `spFunctorFullyFaithful`,
  `affineLine`, `IsAffineZFunctor`.
* `\label{rem: diffDemazureGabriel}`: `dgZFunctor`, `dgSpFunctor`, `not_faithful_dgSpFunctor`.
* `\label{def: globalSectionsFun}`: `GlobalSections`, `GlobalSections.instCommRing`,
  `GlobalSections.precomp`, `globalSectionsFunctor`.
* `\label{prop: OSpAdj}`: `homGlobalSectionsEquiv`, `homGlobalSectionsEquiv_naturality_ring`,
  `homGlobalSectionsEquiv_naturality_functor`, `ospCounit`, `ospCounitRingEquiv`.
* `\label{rem: relAdj}`: `commRingOpLiftFunctor`, `ospRelativeHomEquiv`, `ospRelativeCounit`,
  `ospRelativeCounitIso`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13088

open CategoryTheory Opposite

universe u

/-! ## 1. Category of $\mathbb{Z}$-Functors, Spectrum, Affine Line, and Affine Schemes -/

/-- The category of $\mathbb{Z}$-functors at universe level `u`, defined as covariant functors
from commutative rings in `Type u` to sets in `Type u`. -/
abbrev ZFunctor : Type (u + 1) := CommRingCat.{u} ⥤ Type u

/-- The spectrum functor from `(CommRingCat.{u})ᵒᵖ` to `ZFunctor.{u}`, defined as the co-Yoneda
embedding sending $R^{\mathrm{op}}$ to $\mathrm{Hom}(R, -)$. -/
abbrev spFunctor : (CommRingCat.{u})ᵒᵖ ⥤ ZFunctor.{u} := coyoneda

/-- The affine $\mathbb{Z}$-functor $\mathsf{Sp}(R) = \mathrm{Hom}(R, -)$ associated to a
commutative ring `R`. -/
abbrev spObj (R : CommRingCat.{u}) : ZFunctor.{u} := spFunctor.obj (op R)

theorem spObj_obj (R A : CommRingCat.{u}) : (spObj R).obj A = (R ⟶ A) := rfl

theorem spObj_map (R : CommRingCat.{u}) {A B : CommRingCat.{u}} (φ : A ⟶ B) (g : R ⟶ A) :
    (spObj R).map φ g = g ≫ φ := rfl

theorem spFunctor_map_app {R S : CommRingCat.{u}} (f : R ⟶ S) (A : CommRingCat.{u})
    (g : S ⟶ A) : (spFunctor.map f.op).app A g = f ≫ g := rfl

private theorem hom_spObj_ext {R : CommRingCat.{u}} {X : ZFunctor.{u}} {η₁ η₂ : X ⟶ spObj R}
    (h : ∀ (A : CommRingCat.{u}) (x : X.obj A) (r : R),
      (η₁.app A x : R ⟶ A).hom r = (η₂.app A x : R ⟶ A).hom r) : η₁ = η₂ := by
  ext A x
  apply CommRingCat.hom_ext
  ext r
  exact h A x r

/-- The spectrum functor $\mathsf{Sp}$ is fully faithful. -/
def spFunctorFullyFaithful : spFunctor.{u}.FullyFaithful := Coyoneda.fullyFaithful

/-- The Yoneda equivalence $\mathrm{Nat}(\mathsf{Sp}(R), X) \simeq X(R)$ for a commutative ring `R`
and a $\mathbb{Z}$-functor `X`. -/
def spYonedaEquiv (R : CommRingCat.{u}) (X : ZFunctor.{u}) : (spObj R ⟶ X) ≃ X.obj R :=
  coyonedaEquiv

@[simp]
theorem spYonedaEquiv_apply (R : CommRingCat.{u}) (X : ZFunctor.{u}) (η : spObj R ⟶ X) :
    spYonedaEquiv R X η = η.app R (𝟙 R) := by rfl

@[simp]
theorem spYonedaEquiv_symm_apply_app (R : CommRingCat.{u}) (X : ZFunctor.{u}) (x : X.obj R)
    (A : CommRingCat.{u}) (f : R ⟶ A) :
    ((spYonedaEquiv R X).symm x).app A f = X.map f x := by rfl

theorem spYonedaEquiv_symm_apply (R : CommRingCat.{u}) (X : ZFunctor.{u}) (x : X.obj R) :
    (spYonedaEquiv R X).symm x = coyonedaEquiv.symm x := by rfl

theorem spYonedaEquiv_naturality {R S : CommRingCat.{u}} (f : R ⟶ S) (X : ZFunctor.{u})
    (η : spObj R ⟶ X) :
    X.map f (spYonedaEquiv R X η) = spYonedaEquiv S X (spFunctor.map f.op ≫ η) :=
  coyonedaEquiv_naturality η f

theorem spYonedaEquiv_comp (R : CommRingCat.{u}) {X Y : ZFunctor.{u}} (η : spObj R ⟶ X)
    (θ : X ⟶ Y) :
    spYonedaEquiv R Y (η ≫ θ) = θ.app R (spYonedaEquiv R X η) := by rfl

/-- The affine line $\mathbb{A}^1$, defined as the forgetful functor from commutative rings to
their underlying carrier types. -/
abbrev affineLine : ZFunctor.{u} := forget CommRingCat.{u}

private theorem uliftInt_ringHom_eq {A : Type u} [CommRing A] (f : ULift.{u} ℤ →+* A) :
    f = (Int.castRingHom A).comp ULift.ringEquiv.toRingHom := by
  ext ⟨k⟩
  exact map_intCast f k

private noncomputable def spPolynomialOverIsoAffineLine (R₀ : Type u) [CommRing R₀]
    (c : ∀ A : CommRingCat.{u}, R₀ →+* A)
    (hc : ∀ (A : CommRingCat.{u}) (f : R₀ →+* A), f = c A) :
    spObj (CommRingCat.of (Polynomial R₀)) ≅ affineLine.{u} where
  hom := { app A := ↾fun (g : CommRingCat.of (Polynomial R₀) ⟶ A) ↦ g.hom Polynomial.X }
  inv := { app A := ↾fun a ↦ CommRingCat.ofHom (Polynomial.eval₂RingHom (c A) a)
           naturality A B φ := by
             apply TypeCat.Hom.ext; ext a; apply CommRingCat.hom_ext
             refine Polynomial.ringHom_ext' ?_ ?_
             · change (Polynomial.eval₂RingHom (c B) (φ.hom a)).comp Polynomial.C =
                 (φ.hom.comp (Polynomial.eval₂RingHom (c A) a)).comp Polynomial.C
               rw [RingHom.comp_assoc, Polynomial.eval₂RingHom_comp_C,
                 Polynomial.eval₂RingHom_comp_C, hc B (φ.hom.comp (c A))]
             · change (Polynomial.eval₂RingHom (c B) (φ.hom a)) Polynomial.X =
                 φ.hom (Polynomial.eval₂RingHom (c A) a Polynomial.X)
               rw [Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom,
                 Polynomial.eval₂_X, Polynomial.eval₂_X] }
  hom_inv_id := by
    ext A (g : CommRingCat.of (Polynomial R₀) ⟶ A)
    apply CommRingCat.hom_ext
    refine Polynomial.ringHom_ext' ?_ ?_
    · change (Polynomial.eval₂RingHom (c A) (g.hom Polynomial.X)).comp Polynomial.C =
        g.hom.comp Polynomial.C
      rw [Polynomial.eval₂RingHom_comp_C, hc A (g.hom.comp Polynomial.C)]
    · change (Polynomial.eval₂RingHom (c A) (g.hom Polynomial.X)) Polynomial.X =
        g.hom Polynomial.X
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  inv_hom_id := by
    ext A a
    change (Polynomial.eval₂RingHom (c A) a) Polynomial.X = a
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- Natural isomorphism $\mathsf{Sp}(\mathbb{Z}[T]) \cong \mathbb{A}^1$ at universe level `0`. -/
noncomputable def spPolynomialIsoAffineLine :
    spObj (CommRingCat.of (Polynomial ℤ)) ≅ affineLine.{0} :=
  spPolynomialOverIsoAffineLine ℤ (fun A ↦ Int.castRingHom A) (fun _ _ ↦ Subsingleton.elim _ _)

@[simp]
theorem spPolynomialIsoAffineLine_hom_app (A : CommRingCat.{0})
    (g : CommRingCat.of (Polynomial ℤ) ⟶ A) :
    spPolynomialIsoAffineLine.hom.app A g = g.hom Polynomial.X := by rfl

@[simp]
theorem spPolynomialIsoAffineLine_inv_app (A : CommRingCat.{0}) (a : A) :
    spPolynomialIsoAffineLine.inv.app A a =
      CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom A) a) := by rfl

/-- Universe-polymorphic natural isomorphism between the spectrum of the lifted integer polynomial
ring `Polynomial (ULift.{u} ℤ)` and the affine line `affineLine.{u}`. -/
noncomputable def spULiftPolynomialIsoAffineLine :
    spObj (CommRingCat.of (Polynomial (ULift.{u} ℤ))) ≅ affineLine.{u} :=
  spPolynomialOverIsoAffineLine (ULift.{u} ℤ)
    (fun A ↦ (Int.castRingHom A).comp ULift.ringEquiv.toRingHom)
    (fun _ f ↦ uliftInt_ringHom_eq f)

/-- A $\mathbb{Z}$-functor $X$ is an affine scheme if there exists $R : \mathsf{CommRing}_u$ such
that $X \cong \mathsf{Sp}(R)$. -/
def IsAffineZFunctor (X : ZFunctor.{u}) : Prop :=
  ∃ R : CommRingCat.{u}, Nonempty (X ≅ spObj R)

theorem isAffineZFunctor_def (X : ZFunctor.{u}) :
    IsAffineZFunctor X ↔ ∃ R : CommRingCat.{u}, Nonempty (X ≅ spObj R) := Iff.rfl

@[simp]
theorem isAffineZFunctor_spObj (R : CommRingCat.{u}) : IsAffineZFunctor (spObj R) :=
  ⟨R, ⟨Iso.refl _⟩⟩

theorem IsAffineZFunctor.of_iso {X Y : ZFunctor.{u}} (hX : IsAffineZFunctor X) (e : X ≅ Y) :
    IsAffineZFunctor Y := by
  rcases hX with ⟨R, ⟨i⟩⟩
  exact ⟨R, ⟨e.symm.trans i⟩⟩

theorem isAffineZFunctor_iff_of_iso {X Y : ZFunctor.{u}} (e : X ≅ Y) :
    IsAffineZFunctor X ↔ IsAffineZFunctor Y :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

theorem isAffineZFunctor_iff_isCorepresentable (X : ZFunctor.{u}) :
    IsAffineZFunctor X ↔ X.IsCorepresentable :=
  ⟨fun ⟨_, ⟨e⟩⟩ ↦ Functor.IsCorepresentable.mk' e.symm, fun _ ↦ ⟨X.coreprX, ⟨X.coreprW.symm⟩⟩⟩

theorem isAffineZFunctor_affineLine : IsAffineZFunctor affineLine.{u} :=
  (isAffineZFunctor_spObj _).of_iso spULiftPolynomialIsoAffineLine

/-! ### Contrast with Demazure--Gabriel's Universe-Lifted $\mathbb{Z}$-Functors -/

/-- Demazure--Gabriel's category of big $\mathbb{Z}$-functors `CommRingCat.{u} ⥤ Type (u + 1)`. -/
abbrev dgZFunctor : Type (u + 2) := CommRingCat.{u} ⥤ Type (u + 1)

/-- Demazure--Gabriel's big spectrum functor from `(CommRingCat.{u + 1})ᵒᵖ` to `dgZFunctor.{u}`. -/
def dgSpFunctor : (CommRingCat.{u + 1})ᵒᵖ ⥤ dgZFunctor.{u} where
  obj (R : (CommRingCat.{u + 1})ᵒᵖ) :=
    { obj A := (R.unop : Type (u + 1)) →+* A
      map φ := ↾fun g ↦ φ.hom.comp g }
  map {_ _} f := { app _ := ↾fun g ↦ g.comp f.unop.hom }

/-- Because of the universe level mismatch, Demazure--Gabriel's big spectrum functor `dgSpFunctor`
is not faithful. -/
theorem not_faithful_dgSpFunctor : ¬ dgSpFunctor.{u}.Faithful := by
  intro hFaithful
  let U : Type (u + 1) := Σ B : Type u, B
  let I : Type (u + 1) := Set U
  let D : Type (u + 1) := MvPolynomial I (ULift.{u + 1} ℤ)
  have : IsDomain (ULift.{u + 1} ℤ) := ULift.ringEquiv.toMulEquiv.isDomain ℤ
  let K : Type (u + 1) := FractionRing D
  have hSub : ∀ (A : CommRingCat.{u}), (K →+* A) → Subsingleton A := fun A g ↦ by
    by_contra hNotSub
    rw [not_subsingleton_iff_nontrivial] at hNotSub
    have hSigma : Function.Injective (fun a : A ↦ (⟨A, a⟩ : U)) := fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact Function.cantor_injective (fun s : I ↦ (⟨A, g (algebraMap D K (MvPolynomial.X s))⟩ : U))
      (hSigma.comp
        (g.injective.comp ((IsFractionRing.injective D K).comp MvPolynomial.X_injective)))
  let π₁ : CommRingCat.of (K × K) ⟶ CommRingCat.of K := CommRingCat.ofHom (RingHom.fst K K)
  let π₂ : CommRingCat.of (K × K) ⟶ CommRingCat.of K := CommRingCat.ofHom (RingHom.snd K K)
  have hMapEq : dgSpFunctor.map π₁.op = dgSpFunctor.map π₂.op := by
    ext A (g : K →+* A)
    have : Subsingleton A := hSub A g
    exact RingHom.ext fun _ ↦ Subsingleton.elim _ _
  have hEval : π₁.hom (1, 0) = π₂.hom (1, 0) :=
    congr_fun
      (congr_arg (fun f : CommRingCat.of (K × K) ⟶ CommRingCat.of K ↦ ⇑f.hom)
        (Quiver.Hom.op_inj (hFaithful.map_injective hMapEq)))
      (1, 0)
  exact one_ne_zero hEval

/-! ## 2. Polynomial Equation Solution Functors -/

/-- The $\mathbb{Z}$-functor of common zeros of a family of polynomials over an initial commutative
ring `R₀` (such as `ℤ` or `ULift.{u} ℤ`) with unique canonical ring maps `c A : R₀ →+* A`. -/
@[expose]
noncomputable def polyZeroLocusFunctor {R₀ : Type u} [CommRing R₀]
    (c : ∀ A : CommRingCat.{u}, R₀ →+* A)
    (hc : ∀ (A : CommRingCat.{u}) (f : R₀ →+* A), f = c A)
    {σ ι : Type u} (p : ι → MvPolynomial σ R₀) : ZFunctor.{u} where
  obj A := { a : σ → A // ∀ j : ι, MvPolynomial.eval₂ (c A) a (p j) = 0 }
  map {A B} φ := ↾fun a ↦
    ⟨φ.hom ∘ a.1, fun j ↦ by
      rw [← hc B (φ.hom.comp (c A)), ← MvPolynomial.eval₂_comp_left φ.hom, a.2 j, map_zero]⟩

private noncomputable def spQuotientIsoPolyZeroLocusAux {R₀ : Type u} [CommRing R₀]
    (c : ∀ A : CommRingCat.{u}, R₀ →+* A)
    (hc : ∀ (A : CommRingCat.{u}) (f : R₀ →+* A), f = c A)
    {σ ι : Type u} (p : ι → MvPolynomial σ R₀) :
    spObj (CommRingCat.of (MvPolynomial σ R₀ ⧸ Ideal.span (Set.range p))) ≅
      polyZeroLocusFunctor c hc p :=
  let I : Ideal (MvPolynomial σ R₀) := Ideal.span (Set.range p)
  { hom :=
      { app A := ↾fun (g : CommRingCat.of (MvPolynomial σ R₀ ⧸ I) ⟶ A) ↦
          ⟨fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i)), fun j ↦ by
            have hHom : g.hom.comp (Ideal.Quotient.mk I) =
                MvPolynomial.eval₂Hom (c A)
                  (fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))) := by
              refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ by simp)
              simpa using RingHom.congr_fun (hc A ((g.hom.comp (Ideal.Quotient.mk I)).comp
                MvPolynomial.C)) r
            calc MvPolynomial.eval₂ (c A) _ (p j)
              _ = (g.hom.comp (Ideal.Quotient.mk I)) (p j) := (RingHom.congr_fun hHom (p j)).symm
              _ = g.hom 0 := congr_arg g.hom
                    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩))
              _ = 0 := g.hom.map_zero⟩ }
    inv :=
      { app A := ↾fun a ↦ CommRingCat.ofHom <|
          Ideal.Quotient.lift I (MvPolynomial.eval₂Hom (c A) a.1) <| by
            intro q hq
            induction hq using Submodule.span_induction with
            | mem _ hx => rcases hx with ⟨j, rfl⟩; exact a.2 j
            | zero => simp
            | add _ _ _ _ h₁ h₂ => simp_all
            | smul r _ _ h => simp_all
        naturality A B φ := by
          apply TypeCat.Hom.ext; ext a; apply CommRingCat.hom_ext
          apply Ideal.Quotient.ringHom_ext
          refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
          · change MvPolynomial.eval₂Hom (c B) (φ.hom ∘ a.1) (MvPolynomial.C r) =
              φ.hom (MvPolynomial.eval₂Hom (c A) a.1 (MvPolynomial.C r))
            simpa using (RingHom.congr_fun (hc B (φ.hom.comp (c A))) r).symm
          · change MvPolynomial.eval₂Hom (c B) (φ.hom ∘ a.1) (MvPolynomial.X i) =
              φ.hom (MvPolynomial.eval₂Hom (c A) a.1 (MvPolynomial.X i))
            simp }
    hom_inv_id := by
      ext A (g : CommRingCat.of (MvPolynomial σ R₀ ⧸ I) ⟶ A)
      apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
      · change MvPolynomial.eval₂Hom (c A)
          (fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))) (MvPolynomial.C r) =
          g.hom (Ideal.Quotient.mk I (MvPolynomial.C r))
        simpa using (RingHom.congr_fun (hc A ((g.hom.comp (Ideal.Quotient.mk I)).comp
          MvPolynomial.C)) r).symm
      · change MvPolynomial.eval₂Hom (c A)
          (fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))) (MvPolynomial.X i) =
          g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))
        simp
    inv_hom_id := by
      ext A a; apply Subtype.ext; ext i
      change MvPolynomial.eval₂Hom (c A) a.1 (MvPolynomial.X i) = a.1 i
      simp }

/-- The $\mathbb{Z}$-functor of common zeros of a family of integer multivariate polynomials
`p : ι → MvPolynomial σ ℤ`, mapping a commutative ring `A` to
`{ a : σ → A // ∀ j, eval₂ (Int.castRingHom A) a (p j) = 0 }`. -/
@[expose]
noncomputable def mvPolyZeroLocusFunctor {σ ι : Type} (p : ι → MvPolynomial σ ℤ) :
    ZFunctor.{0} :=
  polyZeroLocusFunctor (fun A ↦ Int.castRingHom A) (fun _ _ ↦ Subsingleton.elim _ _) p

theorem mvPolyZeroLocusFunctor_obj {σ ι : Type} (p : ι → MvPolynomial σ ℤ) (A : CommRingCat.{0}) :
    (mvPolyZeroLocusFunctor p).obj A =
      { a : σ → A // ∀ j : ι, MvPolynomial.eval₂ (Int.castRingHom A) a (p j) = 0 } := rfl

@[simp]
theorem mvPolyZeroLocusFunctor_map_coe {σ ι : Type} (p : ι → MvPolynomial σ ℤ)
    {A B : CommRingCat.{0}} (φ : A ⟶ B) (a : (mvPolyZeroLocusFunctor p).obj A) :
    ((mvPolyZeroLocusFunctor p).map φ a).1 = φ.hom ∘ a.1 := rfl

/-- Natural isomorphism between $\mathsf{Sp}(\mathbb{Z}[X_\sigma] / \langle p_j \rangle)$ and the
zero-locus functor `mvPolyZeroLocusFunctor p`. -/
noncomputable def spQuotientIsoMvPolyZeroLocus {σ ι : Type} (p : ι → MvPolynomial σ ℤ) :
    spObj (CommRingCat.of (MvPolynomial σ ℤ ⧸ Ideal.span (Set.range p))) ≅
      mvPolyZeroLocusFunctor p :=
  spQuotientIsoPolyZeroLocusAux (fun A ↦ Int.castRingHom A) (fun _ _ ↦ Subsingleton.elim _ _) p

/-- Universe-polymorphic zero-locus $\mathbb{Z}$-functor of a family of integer polynomials
`p : ι → MvPolynomial σ (ULift.{u} ℤ)`. -/
noncomputable def uliftMvPolyZeroLocusFunctor {σ ι : Type u}
    (p : ι → MvPolynomial σ (ULift.{u} ℤ)) : ZFunctor.{u} where
  obj A :=
    { a : σ → A // ∀ j : ι,
      MvPolynomial.eval₂ ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) a (p j) = 0 }
  map {A B} φ := ↾fun a ↦
    ⟨φ.hom ∘ a.1, fun j ↦ by
      have hc : φ.hom.comp ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) =
          (Int.castRingHom B).comp ULift.ringEquiv.toRingHom := uliftInt_ringHom_eq _
      rw [← hc, ← MvPolynomial.eval₂_comp_left φ.hom, a.2 j, map_zero]⟩

/-- Universe-polymorphic natural isomorphism between the spectrum of the quotient polynomial ring
`MvPolynomial σ (ULift.{u} ℤ) ⧸ Ideal.span (Set.range p)` and `uliftMvPolyZeroLocusFunctor p`. -/
noncomputable def spQuotientIsoULiftMvPolyZeroLocus {σ ι : Type u}
    (p : ι → MvPolynomial σ (ULift.{u} ℤ)) :
    spObj (CommRingCat.of (MvPolynomial σ (ULift.{u} ℤ) ⧸ Ideal.span (Set.range p))) ≅
      uliftMvPolyZeroLocusFunctor p :=
  let I : Ideal (MvPolynomial σ (ULift.{u} ℤ)) := Ideal.span (Set.range p)
  let c : ∀ A : CommRingCat.{u}, ULift.{u} ℤ →+* A :=
    fun A ↦ (Int.castRingHom A).comp ULift.ringEquiv.toRingHom
  { hom :=
      { app A := ↾fun (g : CommRingCat.of (MvPolynomial σ (ULift.{u} ℤ) ⧸ I) ⟶ A) ↦
          ⟨fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i)), fun j ↦ by
            have hHom : g.hom.comp (Ideal.Quotient.mk I) =
                MvPolynomial.eval₂Hom (c A)
                  (fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))) := by
              refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ by simp)
              simpa [c] using RingHom.congr_fun
                (uliftInt_ringHom_eq ((g.hom.comp (Ideal.Quotient.mk I)).comp MvPolynomial.C)) r
            calc MvPolynomial.eval₂ (c A) _ (p j)
              _ = (g.hom.comp (Ideal.Quotient.mk I)) (p j) := (RingHom.congr_fun hHom (p j)).symm
              _ = g.hom 0 := congr_arg g.hom
                    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩))
              _ = 0 := g.hom.map_zero⟩ }
    inv :=
      { app A := ↾fun a ↦ CommRingCat.ofHom <|
          Ideal.Quotient.lift I (MvPolynomial.eval₂Hom (c A) a.1) <| by
            intro q hq
            induction hq using Submodule.span_induction with
            | mem _ hx => rcases hx with ⟨j, rfl⟩; exact a.2 j
            | zero => simp
            | add _ _ _ _ h₁ h₂ => simp_all
            | smul r _ _ h => simp_all
        naturality A B φ := by
          apply TypeCat.Hom.ext; ext a; apply CommRingCat.hom_ext
          apply Ideal.Quotient.ringHom_ext
          refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
          · change MvPolynomial.eval₂Hom (c B) (φ.hom ∘ a.1) (MvPolynomial.C r) =
              φ.hom (MvPolynomial.eval₂Hom (c A) a.1 (MvPolynomial.C r))
            simp [c]
          · change MvPolynomial.eval₂Hom (c B) (φ.hom ∘ a.1) (MvPolynomial.X i) =
              φ.hom (MvPolynomial.eval₂Hom (c A) a.1 (MvPolynomial.X i))
            simp }
    hom_inv_id := by
      ext A (g : CommRingCat.of (MvPolynomial σ (ULift.{u} ℤ) ⧸ I) ⟶ A)
      apply CommRingCat.hom_ext; apply Ideal.Quotient.ringHom_ext
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
      · change MvPolynomial.eval₂Hom (c A)
          (fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))) (MvPolynomial.C r) =
          g.hom (Ideal.Quotient.mk I (MvPolynomial.C r))
        simpa [c] using (RingHom.congr_fun
          (uliftInt_ringHom_eq ((g.hom.comp (Ideal.Quotient.mk I)).comp MvPolynomial.C)) r).symm
      · change MvPolynomial.eval₂Hom (c A)
          (fun i ↦ g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))) (MvPolynomial.X i) =
          g.hom (Ideal.Quotient.mk I (MvPolynomial.X i))
        simp
    inv_hom_id := by
      ext A a; apply Subtype.ext; ext i
      change MvPolynomial.eval₂Hom (c A) a.1 (MvPolynomial.X i) = a.1 i
      simp }

theorem isAffineZFunctor_mvPolyZeroLocusFunctor {σ ι : Type} (p : ι → MvPolynomial σ ℤ) :
    IsAffineZFunctor (mvPolyZeroLocusFunctor p) :=
  (isAffineZFunctor_spObj _).of_iso (spQuotientIsoMvPolyZeroLocus p)

theorem isAffineZFunctor_uliftMvPolyZeroLocusFunctor {σ ι : Type u}
    (p : ι → MvPolynomial σ (ULift.{u} ℤ)) :
    IsAffineZFunctor (uliftMvPolyZeroLocusFunctor p) :=
  (isAffineZFunctor_spObj _).of_iso (spQuotientIsoULiftMvPolyZeroLocus p)

/-- The Fermat polynomial $X_0^n + X_1^n - X_2^n \in \mathbb{Z}[X_0, X_1, X_2]$. -/
noncomputable def fermatPolynomial (n : ℕ) : MvPolynomial (Fin 3) ℤ :=
  MvPolynomial.X 0 ^ n + MvPolynomial.X 1 ^ n - MvPolynomial.X 2 ^ n

@[simp]
theorem eval₂_fermatPolynomial {A : Type u} [CommRing A] (n : ℕ) (a : Fin 3 → A) :
    MvPolynomial.eval₂ (Int.castRingHom A) a (fermatPolynomial n) =
      a 0 ^ n + a 1 ^ n - a 2 ^ n := by
  simp [fermatPolynomial]

/-- The Fermat solution functor $V_{x^n + y^n - z^n}$ mapping a commutative ring $A$ to
$\{(a_1, a_2, a_3) \in A^3 \mid a_1^n + a_2^n = a_3^n\}$. -/
@[expose]
def fermatSolutionFunctor (n : ℕ) : ZFunctor.{u} where
  obj A := { a : A × A × A // a.1 ^ n + a.2.1 ^ n = a.2.2 ^ n }
  map φ := ↾fun a ↦
    ⟨(φ.hom a.1.1, φ.hom a.1.2.1, φ.hom a.1.2.2), by
      rw [← map_pow, ← map_pow, ← map_add, a.2, map_pow]⟩

theorem fermatSolutionFunctor_obj (n : ℕ) (A : CommRingCat.{u}) :
    (fermatSolutionFunctor n).obj A = { a : A × A × A // a.1 ^ n + a.2.1 ^ n = a.2.2 ^ n } := rfl

@[simp]
theorem fermatSolutionFunctor_map_coe (n : ℕ) {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (a : (fermatSolutionFunctor n).obj A) :
    ((fermatSolutionFunctor n).map φ a).1 = (φ.hom a.1.1, φ.hom a.1.2.1, φ.hom a.1.2.2) := rfl

/-- Natural isomorphism between $\mathsf{Sp}(\mathbb{Z}[x, y, z] / \langle x^n + y^n - z^n \rangle)$
and the Fermat solution functor `fermatSolutionFunctor n`. -/
noncomputable def spFermatQuotientIso (n : ℕ) :
    spObj (CommRingCat.of (MvPolynomial (Fin 3) ℤ ⧸ Ideal.span {fermatPolynomial n})) ≅
      fermatSolutionFunctor.{0} n := by
  have hRange : (Set.range (fun _ : Unit ↦ fermatPolynomial n)) = {fermatPolynomial n} :=
    Set.range_const
  refine (hRange ▸ spQuotientIsoMvPolyZeroLocus (fun _ : Unit ↦ fermatPolynomial n)).trans ?_
  exact
    { hom := { app A := ↾fun a ↦ ⟨(a.1 0, a.1 1, a.1 2), sub_eq_zero.mp (by simpa using a.2 ())⟩ }
      inv := { app A := ↾fun b ↦
                 ⟨fun | ⟨0, _⟩ => b.1.1 | ⟨1, _⟩ => b.1.2.1 | ⟨2, _⟩ => b.1.2.2,
                  fun _ ↦ by simp [sub_eq_zero.mpr b.2]⟩
               naturality _ _ φ := by
                 apply TypeCat.Hom.ext; ext b; apply Subtype.ext; ext ⟨i, hi⟩
                 match i, hi with | 0, _ | 1, _ | 2, _ => rfl }
      hom_inv_id := by
        ext A a; apply Subtype.ext; ext ⟨i, hi⟩
        match i, hi with | 0, _ | 1, _ | 2, _ => rfl
      inv_hom_id := by ext A b; rfl }

/-! ## 3. Ring of Global Functions $\mathcal{O}(X)$ -/

/-- The ring of global functions $\mathcal{O}(X)$ of a $\mathbb{Z}$-functor $X$, whose elements are
natural transformations $X \Rightarrow \mathbb{A}^1$. -/
structure GlobalSections (X : ZFunctor.{u}) : Type (u + 1) where
  /-- The underlying natural transformation $X \Rightarrow \mathbb{A}^1$. -/
  toNatTrans : X ⟶ affineLine.{u}

namespace GlobalSections

/-- Evaluate a global function $\alpha \in \mathcal{O}(X)$ at a ring `R` and point `x : X.obj R`. -/
@[expose]
def app {X : ZFunctor.{u}} (α : GlobalSections X) (R : CommRingCat.{u}) (x : X.obj R) : R :=
  α.toNatTrans.app R x

@[simp]
theorem mk_app {X : ZFunctor.{u}} (η : X ⟶ affineLine.{u}) (R : CommRingCat.{u})
    (x : X.obj R) : (GlobalSections.mk η).app R x = η.app R x := rfl

@[ext]
theorem ext {X : ZFunctor.{u}} {α β : GlobalSections X}
    (h : ∀ (R : CommRingCat.{u}) (x : X.obj R), α.app R x = β.app R x) : α = β := by
  cases α; cases β; congr 1; ext R x; exact h R x

/-- Type equivalence between `GlobalSections X` and natural transformations `X ⟶ affineLine`. -/
def equivNatTrans (X : ZFunctor.{u}) : GlobalSections X ≃ (X ⟶ affineLine.{u}) where
  toFun := toNatTrans
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivNatTrans_apply {X : ZFunctor.{u}} (α : GlobalSections X) :
    equivNatTrans X α = α.toNatTrans := by rfl

@[simp]
theorem equivNatTrans_symm_apply {X : ZFunctor.{u}} (η : X ⟶ affineLine.{u}) :
    (equivNatTrans X).symm η = ⟨η⟩ := by rfl

@[simp]
theorem app_naturality {X : ZFunctor.{u}} (α : GlobalSections X) {R S : CommRingCat.{u}}
    (φ : R ⟶ S) (x : X.obj R) :
    α.app S (X.map φ x) = φ.hom (α.app R x) :=
  α.toNatTrans.naturality_apply φ x

/-- Pointwise commutative ring structure on global functions `GlobalSections X`. -/
instance instCommRing (X : ZFunctor.{u}) : CommRing (GlobalSections X) where
  add α β := ⟨{ app R := ↾fun x ↦ α.app R x + β.app R x }⟩
  zero := ⟨{ app _ := ↾fun _ ↦ 0 }⟩
  neg α := ⟨{ app R := ↾fun x ↦ -α.app R x }⟩
  sub α β := ⟨{ app R := ↾fun x ↦ α.app R x - β.app R x }⟩
  mul α β := ⟨{ app R := ↾fun x ↦ α.app R x * β.app R x }⟩
  one := ⟨{ app _ := ↾fun _ ↦ 1 }⟩
  nsmul n α := ⟨{ app R := ↾fun x ↦ n • α.app R x }⟩
  zsmul z α := ⟨{ app R := ↾fun x ↦ z • α.app R x }⟩
  npow n α := ⟨{ app R := ↾fun x ↦ α.app R x ^ n }⟩
  natCast n := ⟨{ app _ := ↾fun _ ↦ n }⟩
  intCast z := ⟨{ app _ := ↾fun _ ↦ z }⟩
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  left_distrib _ _ _ := by ext; exact left_distrib _ _ _
  right_distrib _ _ _ := by ext; exact right_distrib _ _ _
  zero_mul _ := by ext; exact zero_mul _
  mul_zero _ := by ext; exact mul_zero _
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  mul_comm _ _ := by ext; exact mul_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext; exact zero_nsmul _
  nsmul_succ _ _ := by ext; exact succ_nsmul _ _
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' _ _ := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext; exact SubNegMonoid.zsmul_neg' _ _
  npow_zero _ := by ext; exact pow_zero _
  npow_succ _ _ := by ext; exact pow_succ _ _
  natCast_zero := by ext; exact Nat.cast_zero
  natCast_succ _ := by ext; exact Nat.cast_succ _
  intCast_ofNat _ := by ext; exact Int.cast_natCast _
  intCast_negSucc _ := by ext; exact Int.cast_negSucc _

@[simp]
theorem add_app {X : ZFunctor.{u}} (α β : GlobalSections X) (R : CommRingCat.{u})
    (x : X.obj R) : (α + β).app R x = α.app R x + β.app R x := rfl

@[simp]
theorem mul_app {X : ZFunctor.{u}} (α β : GlobalSections X) (R : CommRingCat.{u})
    (x : X.obj R) : (α * β).app R x = α.app R x * β.app R x := rfl

@[simp]
theorem zero_app {X : ZFunctor.{u}} (R : CommRingCat.{u}) (x : X.obj R) :
    (0 : GlobalSections X).app R x = 0 := rfl

@[simp]
theorem one_app {X : ZFunctor.{u}} (R : CommRingCat.{u}) (x : X.obj R) :
    (1 : GlobalSections X).app R x = 1 := rfl

@[simp]
theorem neg_app {X : ZFunctor.{u}} (α : GlobalSections X) (R : CommRingCat.{u})
    (x : X.obj R) : (-α).app R x = -α.app R x := rfl

@[simp]
theorem sub_app {X : ZFunctor.{u}} (α β : GlobalSections X) (R : CommRingCat.{u})
    (x : X.obj R) : (α - β).app R x = α.app R x - β.app R x := rfl

@[simp]
theorem pow_app {X : ZFunctor.{u}} (α : GlobalSections X) (n : ℕ) (R : CommRingCat.{u})
    (x : X.obj R) : (α ^ n).app R x = α.app R x ^ n := rfl

@[simp]
theorem natCast_app {X : ZFunctor.{u}} (n : ℕ) (R : CommRingCat.{u}) (x : X.obj R) :
    (n : GlobalSections X).app R x = n := rfl

@[simp]
theorem intCast_app {X : ZFunctor.{u}} (k : ℤ) (R : CommRingCat.{u}) (x : X.obj R) :
    (k : GlobalSections X).app R x = k := rfl

theorem algebraMap_int_app {X : ZFunctor.{u}} (k : ℤ) (R : CommRingCat.{u}) (x : X.obj R) :
    (algebraMap ℤ (GlobalSections X) k).app R x = k := by simp

/-- Pointwise evaluation at `(R, x)` as a ring homomorphism $\mathcal{O}(X) \to R$. -/
def evalRingHom (X : ZFunctor.{u}) (R : CommRingCat.{u}) (x : X.obj R) :
    GlobalSections X →+* R where
  toFun α := α.app R x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem evalRingHom_apply (X : ZFunctor.{u}) (R : CommRingCat.{u}) (x : X.obj R)
    (α : GlobalSections X) : evalRingHom X R x α = α.app R x := by rfl

/-- Precomposition of global functions along a morphism $f : X \to Y$ of $\mathbb{Z}$-functors. -/
def precomp {X Y : ZFunctor.{u}} (f : X ⟶ Y) : GlobalSections Y →+* GlobalSections X where
  toFun α := ⟨f ≫ α.toNatTrans⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem precomp_app {X Y : ZFunctor.{u}} (f : X ⟶ Y) (α : GlobalSections Y)
    (R : CommRingCat.{u}) (x : X.obj R) :
    (precomp f α).app R x = α.app R (f.app R x) := by rfl

@[simp]
theorem precomp_id (X : ZFunctor.{u}) :
    precomp (𝟙 X) = RingHom.id (GlobalSections X) := by ext α R x; rfl

@[simp]
theorem precomp_comp {X Y Z : ZFunctor.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    precomp (f ≫ g) = (precomp f).comp (precomp g) := by ext α R x; rfl

end GlobalSections

/-- The global functions functor from `ZFunctor.{u}` to `(CommRingCat.{u + 1})ᵒᵖ`, mapping $X$ to
$\mathcal{O}(X)^{\mathrm{op}}$ and morphisms to precomposition. -/
@[expose]
def globalSectionsFunctor : ZFunctor.{u} ⥤ (CommRingCat.{u + 1})ᵒᵖ where
  obj X := op (CommRingCat.of (GlobalSections X))
  map f := (CommRingCat.ofHom (GlobalSections.precomp f)).op
  map_id _ := by simp
  map_comp _ _ := by simp

@[simp]
theorem globalSectionsFunctor_obj (X : ZFunctor.{u}) :
    globalSectionsFunctor.obj X = op (CommRingCat.of (GlobalSections X)) := rfl

@[simp]
theorem globalSectionsFunctor_map {X Y : ZFunctor.{u}} (f : X ⟶ Y) :
    globalSectionsFunctor.map f = (CommRingCat.ofHom (GlobalSections.precomp f)).op := rfl

/-! ## 4. Relative Adjunction $\mathcal{O} \dashv \mathsf{Sp}$ and Ring-Isomorphic Counit -/

/-- Natural equivalence $\mathrm{Hom}(R, \mathcal{O}(X)) \simeq \mathrm{Nat}(X, \mathsf{Sp}(R))$
for $R : \mathsf{CommRing}_u$ and $X : \mathbb{Z}\mathsf{Functor}_u$. -/
def homGlobalSectionsEquiv (R : CommRingCat.{u}) (X : ZFunctor.{u}) :
    (R →+* GlobalSections X) ≃ (X ⟶ spObj R) where
  toFun φ :=
    { app A := ↾fun x ↦ CommRingCat.ofHom ((GlobalSections.evalRingHom X A x).comp φ)
      naturality _ _ g := by
        apply TypeCat.Hom.ext; ext x; apply CommRingCat.hom_ext; ext r
        exact (φ r).app_naturality g x }
  invFun η :=
    { toFun r :=
        ⟨{ app A := ↾fun x ↦ (η.app A x : R ⟶ A).hom r
           naturality _ _ g := by
             apply TypeCat.Hom.ext; ext x
             exact congr_fun (congr_arg (fun h : R ⟶ _ ↦ ⇑h.hom) (η.naturality_apply g x)) r }⟩
      map_one' := by ext A x; exact (η.app A x : R ⟶ A).hom.map_one
      map_mul' r s := by ext A x; exact (η.app A x : R ⟶ A).hom.map_mul r s
      map_zero' := by ext A x; exact (η.app A x : R ⟶ A).hom.map_zero
      map_add' r s := by ext A x; exact (η.app A x : R ⟶ A).hom.map_add r s }
  left_inv _ := by ext r A x; rfl
  right_inv _ := hom_spObj_ext fun _ _ _ ↦ rfl

@[simp]
theorem homGlobalSectionsEquiv_apply_app (R : CommRingCat.{u}) (X : ZFunctor.{u})
    (φ : R →+* GlobalSections X) (A : CommRingCat.{u}) (x : X.obj A) (r : R) :
    ((homGlobalSectionsEquiv R X φ).app A x : R ⟶ A).hom r = (φ r).app A x := by rfl

@[simp]
theorem homGlobalSectionsEquiv_symm_apply_app (R : CommRingCat.{u}) (X : ZFunctor.{u})
    (η : X ⟶ spObj R) (r : R) (A : CommRingCat.{u}) (x : X.obj A) :
    ((homGlobalSectionsEquiv R X).symm η r).app A x = (η.app A x : R ⟶ A).hom r := by rfl

/-- Naturality of `homGlobalSectionsEquiv` in the commutative ring argument `R`. -/
theorem homGlobalSectionsEquiv_naturality_ring {R S : CommRingCat.{u}} (ψ : S ⟶ R)
    (X : ZFunctor.{u}) (φ : R →+* GlobalSections X) :
    homGlobalSectionsEquiv S X (φ.comp ψ.hom) =
      homGlobalSectionsEquiv R X φ ≫ spFunctor.map ψ.op :=
  hom_spObj_ext fun _ _ _ ↦ rfl

theorem homGlobalSectionsEquiv_symm_naturality_ring {R S : CommRingCat.{u}} (ψ : S ⟶ R)
    (X : ZFunctor.{u}) (η : X ⟶ spObj R) :
    (homGlobalSectionsEquiv S X).symm (η ≫ spFunctor.map ψ.op) =
      ((homGlobalSectionsEquiv R X).symm η).comp ψ.hom := by ext s A x; rfl

/-- Naturality of `homGlobalSectionsEquiv` in the $\mathbb{Z}$-functor argument `X`. -/
theorem homGlobalSectionsEquiv_naturality_functor (R : CommRingCat.{u}) {X Y : ZFunctor.{u}}
    (f : Y ⟶ X) (φ : R →+* GlobalSections X) :
    homGlobalSectionsEquiv R Y ((GlobalSections.precomp f).comp φ) =
      f ≫ homGlobalSectionsEquiv R X φ :=
  hom_spObj_ext fun _ _ _ ↦ rfl

theorem homGlobalSectionsEquiv_symm_naturality_functor (R : CommRingCat.{u})
    {X Y : ZFunctor.{u}} (f : Y ⟶ X) (η : X ⟶ spObj R) :
    (homGlobalSectionsEquiv R Y).symm (f ≫ η) =
      (GlobalSections.precomp f).comp ((homGlobalSectionsEquiv R X).symm η) := by ext r A y; rfl

/-- The induced counit ring homomorphism $\varepsilon_R : R \to \mathcal{O}(\mathsf{Sp}(R))$,
obtained by applying `(homGlobalSectionsEquiv R (spObj R)).symm` to `𝟙 (spObj R)`. -/
def ospCounit (R : CommRingCat.{u}) : R →+* GlobalSections (spObj R) :=
  (homGlobalSectionsEquiv R (spObj R)).symm (𝟙 (spObj R))

@[simp]
theorem ospCounit_app (R A : CommRingCat.{u}) (r : R) (f : R ⟶ A) :
    (ospCounit R r).app A f = f.hom r := by rfl

theorem homGlobalSectionsEquiv_symm_eq_precomp_ospCounit (R : CommRingCat.{u})
    (X : ZFunctor.{u}) (η : X ⟶ spObj R) :
    (homGlobalSectionsEquiv R X).symm η = (GlobalSections.precomp η).comp (ospCounit R) := by
  ext r A x; rfl

theorem ospCounit_naturality {R S : CommRingCat.{u}} (ψ : R ⟶ S) :
    (GlobalSections.precomp (spFunctor.map ψ.op)).comp (ospCounit R) =
      (ospCounit S).comp ψ.hom := by ext r A (g : S ⟶ A); rfl

/-- For every commutative ring `R`, the counit $\varepsilon_R : R \to \mathcal{O}(\mathsf{Sp}(R))$
is a ring isomorphism, with inverse sending $\alpha$ to $\alpha_R(\mathrm{id}_R)$. -/
def ospCounitRingEquiv (R : CommRingCat.{u}) : R ≃+* GlobalSections (spObj R) :=
  RingEquiv.ofRingHom (ospCounit R) (GlobalSections.evalRingHom (spObj R) R (𝟙 R))
    (by
      ext α A (f : R ⟶ A)
      simpa using (α.app_naturality f (𝟙 R)).symm)
    (by ext r; rfl)

theorem ospCounitRingEquiv_toRingHom (R : CommRingCat.{u}) :
    (ospCounitRingEquiv R).toRingHom = ospCounit R := by rfl

@[simp]
theorem ospCounitRingEquiv_apply (R : CommRingCat.{u}) (r : R) :
    ospCounitRingEquiv R r = ospCounit R r := by rfl

@[simp]
theorem ospCounitRingEquiv_symm_apply (R : CommRingCat.{u})
    (α : GlobalSections (spObj R)) :
    (ospCounitRingEquiv R).symm α = α.app R (𝟙 R) := by rfl

theorem ospCounit_bijective (R : CommRingCat.{u}) : Function.Bijective (ospCounit R) :=
  (ospCounitRingEquiv R).bijective

theorem ospCounitRingEquiv_naturality {R S : CommRingCat.{u}} (ψ : R ⟶ S) (r : R) :
    GlobalSections.precomp (spFunctor.map ψ.op) (ospCounitRingEquiv R r) =
      ospCounitRingEquiv S (ψ.hom r) :=
  RingHom.congr_fun (ospCounit_naturality ψ) r

/-! ### Categorical Right Relative Adjunction $\mathcal{O} \dashv_i \mathsf{Sp}$ -/

/-- Universe-lift functor on commutative rings sending `R` to `ULift.{u + 1} R`. -/
@[expose]
def commRingLiftFunctor : CommRingCat.{u} ⥤ CommRingCat.{u + 1} where
  obj R := CommRingCat.of (ULift.{u + 1} R)
  map f := CommRingCat.ofHom (RingHom.ulift.{u + 1, u + 1} f.hom)
  map_id _ := by apply CommRingCat.hom_ext; ext ⟨r⟩; rfl
  map_comp _ _ := by apply CommRingCat.hom_ext; ext ⟨r⟩; rfl

/-- Opposite universe-lift inclusion functor from `(CommRingCat.{u})ᵒᵖ` to
`(CommRingCat.{u + 1})ᵒᵖ`. -/
@[expose]
def commRingOpLiftFunctor : (CommRingCat.{u})ᵒᵖ ⥤ (CommRingCat.{u + 1})ᵒᵖ :=
  commRingLiftFunctor.{u}.op

@[simp]
theorem commRingOpLiftFunctor_obj (R : (CommRingCat.{u})ᵒᵖ) :
    commRingOpLiftFunctor.obj R = op (CommRingCat.of (ULift.{u + 1} (R.unop : Type u))) := rfl

@[simp]
theorem commRingOpLiftFunctor_map {R S : (CommRingCat.{u})ᵒᵖ} (f : R ⟶ S) :
    commRingOpLiftFunctor.map f =
      (CommRingCat.ofHom (RingHom.ulift.{u + 1, u + 1} f.unop.hom)).op := rfl

/-- The universe-lift functor `commRingOpLiftFunctor` is fully faithful. -/
def commRingOpLiftFunctorFullyFaithful : commRingOpLiftFunctor.{u}.FullyFaithful where
  preimage f :=
    (CommRingCat.ofHom
      (ULift.ringEquiv.toRingHom.comp
        (f.unop.hom.comp ULift.ringEquiv.symm.toRingHom))).op
  map_preimage _ := by apply Quiver.Hom.unop_inj; apply CommRingCat.hom_ext; ext ⟨s⟩; rfl
  preimage_map _ := by apply Quiver.Hom.unop_inj; apply CommRingCat.hom_ext; ext s; rfl

/-- Categorical right relative adjunction hom-equivalence between morphisms
`globalSectionsFunctor.obj X ⟶ commRingOpLiftFunctor.obj R` and `X ⟶ spFunctor.obj R`. -/
def ospRelativeHomEquiv (X : ZFunctor.{u}) (R : (CommRingCat.{u})ᵒᵖ) :
    (globalSectionsFunctor.obj X ⟶ commRingOpLiftFunctor.obj R) ≃ (X ⟶ spFunctor.obj R) where
  toFun Φ :=
    homGlobalSectionsEquiv R.unop X (Φ.unop.hom.comp ULift.ringEquiv.symm.toRingHom)
  invFun η :=
    (CommRingCat.ofHom
      (((homGlobalSectionsEquiv R.unop X).symm η).comp ULift.ringEquiv.toRingHom)).op
  left_inv _ := by apply Quiver.Hom.unop_inj; apply CommRingCat.hom_ext; ext ⟨r⟩ A x; rfl
  right_inv _ := hom_spObj_ext fun _ _ _ ↦ rfl

theorem ospRelativeHomEquiv_naturality_left {X' X : ZFunctor.{u}} (f : X' ⟶ X)
    (R : (CommRingCat.{u})ᵒᵖ)
    (Φ : globalSectionsFunctor.obj X ⟶ commRingOpLiftFunctor.obj R) :
    ospRelativeHomEquiv X' R (globalSectionsFunctor.map f ≫ Φ) =
      f ≫ ospRelativeHomEquiv X R Φ :=
  hom_spObj_ext fun _ _ _ ↦ rfl

theorem ospRelativeHomEquiv_naturality_right (X : ZFunctor.{u}) {R R' : (CommRingCat.{u})ᵒᵖ}
    (g : R ⟶ R') (Φ : globalSectionsFunctor.obj X ⟶ commRingOpLiftFunctor.obj R) :
    ospRelativeHomEquiv X R' (Φ ≫ commRingOpLiftFunctor.map g) =
      ospRelativeHomEquiv X R Φ ≫ spFunctor.map g :=
  hom_spObj_ext fun _ _ _ ↦ rfl

/-- Categorical counit $\varepsilon : \mathsf{Sp} \mathbin{\ggg} \mathcal{O} \Rightarrow i$ of the
right relative adjunction $\mathcal{O} \dashv_i \mathsf{Sp}$. -/
def ospRelativeCounit :
    spFunctor.{u} ⋙ globalSectionsFunctor.{u} ⟶ commRingOpLiftFunctor.{u} where
  app R := (ospRelativeHomEquiv (spFunctor.obj R) R).symm (𝟙 (spFunctor.obj R))
  naturality {R R'} g := by
    apply (ospRelativeHomEquiv (spFunctor.obj R) R').injective
    rw [ospRelativeHomEquiv_naturality_right]
    change ospRelativeHomEquiv (spFunctor.obj R) R'
        (globalSectionsFunctor.map (spFunctor.map g) ≫
          (ospRelativeHomEquiv (spFunctor.obj R') R').symm (𝟙 (spFunctor.obj R'))) = _
    rw [ospRelativeHomEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.id_comp, Category.comp_id]

@[simp]
theorem ospRelativeCounit_app_unop (R : (CommRingCat.{u})ᵒᵖ) :
    (ospRelativeCounit.app R).unop =
      CommRingCat.ofHom ((ospCounit R.unop).comp ULift.ringEquiv.{u, u + 1}.toRingHom) := by rfl

/-- Natural isomorphism refining the relative adjunction counit `ospRelativeCounit`. -/
def ospRelativeCounitIso :
    spFunctor.{u} ⋙ globalSectionsFunctor.{u} ≅ commRingOpLiftFunctor.{u} :=
  NatIso.ofComponents
    (fun R ↦ ((ULift.ringEquiv.{u, u + 1}.trans (ospCounitRingEquiv R.unop)).toCommRingCatIso).op)
    (fun g ↦ ospRelativeCounit.naturality g)

@[simp]
theorem ospRelativeCounitIso_hom :
    ospRelativeCounitIso.{u}.hom = ospRelativeCounit.{u} := by
  ext R : 2
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  ext ⟨r⟩
  rfl

/-- Each component of the relative adjunction counit `ospRelativeCounit` is an isomorphism. -/
instance instIsIsoOspRelativeCounitApp (R : (CommRingCat.{u})ᵒᵖ) :
    IsIso (ospRelativeCounit.app R) := by
  rw [← ospRelativeCounitIso_hom]
  infer_instance

/-- The relative adjunction counit `ospRelativeCounit` is a natural isomorphism. -/
instance instIsIsoOspRelativeCounit : IsIso ospRelativeCounit.{u} :=
  NatIso.isIso_of_isIso_app ospRelativeCounit

end Papers.arxiv_2403_13088
