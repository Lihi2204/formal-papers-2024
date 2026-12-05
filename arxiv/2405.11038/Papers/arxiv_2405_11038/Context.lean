module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Cappelletti and Andrea Montoli, "Homological lemmas in a non-pointed context",
arXiv:2405.11038 (published in Theory and Applications of Categories, Vol. 44, 2025, No. 18,
pp. 544-564), https://arxiv.org/abs/2405.11038. Original paper copyright (c) 2024-2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.RegularCategory.Basic

import Mathlib.CategoryTheory.Thin

/-!
# Zero Subcategories and Ideal of Trivial Morphisms (`arXiv:2405.11038`, Section 2 & Section 3)

This module formalizes Section 2 ("The context") and the general propositions of Section 3
("Examples") of Andrea Cappelletti and Andrea Montoli, *Homological lemmas in a non-pointed
context* (`arXiv:2405.11038`, `non-pointed_hom_lemmas_revised.tex`).

A category $\mathcal{C}$ is equipped with a full, posetal, monocoreflective subcategory
$\mathcal{Z}$ whose coreflector inverts monomorphisms. We formalize the characterization of such
subcategories via zero-part conditions, build the global coreflector API, establish uniqueness of
$\mathcal{Z}$ up to isomorphism closure, prove strong epimorphy of arrows into $\mathcal{Z}$,
develop the ideal $\mathcal{N}_{\mathcal{Z}}$ of morphisms factoring through $\mathcal{Z}$, and
prove the two general existence/construction results in regular categories with an initial object
or products.

## Main declarations

- `Papers.arxiv_2405_11038.IsPosetalMonoCoreflectiveInvertingMono`,
  `Papers.arxiv_2405_11038.HasZeroPartConditions`,
  `Papers.arxiv_2405_11038.isPosetalMonoCoreflectiveInvertingMono_iff_hasZeroPartConditions`:
  characterization of posetal monocoreflective subcategories whose coreflector inverts
  monomorphisms.
- `Papers.arxiv_2405_11038.IsZeroSubcategory`,
  `Papers.arxiv_2405_11038.coreflective`,
  `Papers.arxiv_2405_11038.zeroCoreflector`,
  `Papers.arxiv_2405_11038.zeroFunctor`,
  `Papers.arxiv_2405_11038.zeroCounit`,
  `Papers.arxiv_2405_11038.factorThroughZeroPart`:
  typeclass packaging a zero subcategory together with its chosen coreflector, zero-part
  endofunctor, counit, and basic API.
- `Papers.arxiv_2405_11038.isoClosure_eq_of_isZeroSubcategory`,
  `Papers.arxiv_2405_11038.eq_of_isZeroSubcategory`:
  uniqueness of a zero subcategory up to closure under isomorphisms.
- `Papers.arxiv_2405_11038.strongEpi_of_mem_codomain`,
  `Papers.arxiv_2405_11038.isIso_of_mono_of_mem_codomain`:
  morphisms into a trivial object are strong epimorphisms, and monomorphisms into a trivial object
  are isomorphisms.
- `Papers.arxiv_2405_11038.FactorsThrough`,
  `Papers.arxiv_2405_11038.factorsThrough_iff_exists_zeroCounit`,
  `Papers.arxiv_2405_11038.exists_mono_factorization_of_factorsThrough`,
  `Papers.arxiv_2405_11038.factorsThrough_of_strongEpi_comp`:
  the ideal of morphisms factoring through $\mathcal{Z}$ and right cancellation of strong
  epimorphisms.
- `Papers.arxiv_2405_11038.regularQuotientsOfInitial`,
  `Papers.arxiv_2405_11038.isZeroSubcategory_regularQuotientsOfInitial`,
  `Papers.arxiv_2405_11038.eq_regularQuotientsOfInitial`,
  `Papers.arxiv_2405_11038.hasInitial_of_essentiallySmall_zeroSubcategory`:
  regular quotients of an initial object form the unique replete zero subcategory in any regular
  category with an initial object, and an essentially small zero subcategory in a category with
  products yields an initial object.

## Source correspondence

Corresponds to `non-pointed_hom_lemmas_revised.tex`:
- Section 2, Proposition:
  `IsPosetalMonoCoreflectiveInvertingMono`, `HasZeroPartConditions`,
  `isPosetalMonoCoreflectiveInvertingMono_iff_hasZeroPartConditions`.
- Section 2, Remark:
  `isoClosure_eq_of_isZeroSubcategory`, `eq_of_isZeroSubcategory`.
- Section 2, Proposition (arrows into $\mathcal{Z}$):
  `strongEpi_of_mem_codomain`, `isIso_of_mono_of_mem_codomain`.
- Section 2, Remark and Proposition:
  `FactorsThrough`, `factorsThrough_iff_exists_zeroCounit`,
  `exists_mono_factorization_of_factorsThrough`, `factorsThrough_of_strongEpi_comp`.
- Section 3, first two Propositions (regular quotients of $0$ and construction of $0$):
  `regularQuotientsOfInitial`, `isZeroSubcategory_regularQuotientsOfInitial`,
  `eq_regularQuotientsOfInitial`, `hasInitial_of_essentiallySmall_zeroSubcategory`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Limits

namespace Papers.arxiv_2405_11038

universe u v

section ContextCharacterization

variable {C : Type u} [Category.{v} C]

/-- A full subcategory `Z` is posetal, monocoreflective, and has a coreflector inverting
monomorphisms if `Z.FullSubcategory` is thin and `Z.ι` admits a coreflective right adjoint whose
counit components are monomorphisms and which maps monomorphisms to isomorphisms. -/
def IsPosetalMonoCoreflectiveInvertingMono (Z : ObjectProperty C) : Prop :=
  Quiver.IsThin Z.FullSubcategory ∧
    ∃ (_ : Coreflective Z.ι),
      (∀ A : C, Mono ((coreflectorAdjunction Z.ι).counit.app A)) ∧
      (∀ ⦃A B : C⦄ (m : A ⟶ B), Mono m → IsIso ((coreflector Z.ι).map m))

/-- Definitional characterization of `IsPosetalMonoCoreflectiveInvertingMono`. -/
@[grind =]
lemma isPosetalMonoCoreflectiveInvertingMono_iff (Z : ObjectProperty C) :
    IsPosetalMonoCoreflectiveInvertingMono Z ↔
      Quiver.IsThin Z.FullSubcategory ∧
        ∃ (_ : Coreflective Z.ι),
          (∀ A : C, Mono ((coreflectorAdjunction Z.ι).counit.app A)) ∧
          (∀ ⦃A B : C⦄ (m : A ⟶ B), Mono m → IsIso ((coreflector Z.ι).map m)) :=
  Iff.rfl

/-- Elementary characterization of a zero subcategory `Z`: every object admits a monomorphism
from an object of `Z` unique up to isomorphism over the object, hom-sets out of `Z` have at most
one element, and any morphism out of `Z` factors uniquely through any monomorphism out of `Z`. -/
def HasZeroPartConditions (Z : ObjectProperty C) : Prop :=
  (∀ A : C,
    (∃ (z : Z.FullSubcategory) (e : z.obj ⟶ A), Mono e) ∧
      ∀ ⦃z₁ z₂ : Z.FullSubcategory⦄ (e₁ : z₁.obj ⟶ A) (e₂ : z₂.obj ⟶ A),
        Mono e₁ → Mono e₂ → ∃ i : z₁ ≅ z₂, i.hom.hom ≫ e₂ = e₁) ∧
  (∀ (z : Z.FullSubcategory) (A : C), Subsingleton (z.obj ⟶ A)) ∧
  (∀ ⦃A : C⦄ ⦃z z' : Z.FullSubcategory⦄ (e : z.obj ⟶ A) (e' : z'.obj ⟶ A),
    Mono e → ∃! φ : z' ⟶ z, φ.hom ≫ e = e')

/-- Definitional characterization of `HasZeroPartConditions`. -/
@[grind =]
lemma hasZeroPartConditions_iff (Z : ObjectProperty C) :
    HasZeroPartConditions Z ↔
      (∀ A : C,
        (∃ (z : Z.FullSubcategory) (e : z.obj ⟶ A), Mono e) ∧
          ∀ ⦃z₁ z₂ : Z.FullSubcategory⦄ (e₁ : z₁.obj ⟶ A) (e₂ : z₂.obj ⟶ A),
            Mono e₁ → Mono e₂ → ∃ i : z₁ ≅ z₂, i.hom.hom ≫ e₂ = e₁) ∧
      (∀ (z : Z.FullSubcategory) (A : C), Subsingleton (z.obj ⟶ A)) ∧
      (∀ ⦃A : C⦄ ⦃z z' : Z.FullSubcategory⦄ (e : z.obj ⟶ A) (e' : z'.obj ⟶ A),
        Mono e → ∃! φ : z' ⟶ z, φ.hom ≫ e = e') :=
  Iff.rfl

/-- A full subcategory `Z` is posetal, monocoreflective, and has a coreflector inverting
monomorphisms if and only if `Z` satisfies the elementary zero-part conditions. -/
theorem isPosetalMonoCoreflectiveInvertingMono_iff_hasZeroPartConditions
    (Z : ObjectProperty C) :
    IsPosetalMonoCoreflectiveInvertingMono Z ↔ HasZeroPartConditions Z := by
  constructor
  · rintro ⟨hThin, hc, hMono, hIso⟩
    let _ := hc
    let R := coreflector Z.ι
    let adj := coreflectorAdjunction Z.ι
    refine ⟨fun A ↦ ⟨⟨R.obj A, adj.counit.app A, hMono A⟩, ?_⟩, ?_, ?_⟩
    · intro z₁ z₂ e₁ e₂ he₁ he₂
      have hR1 : IsIso (R.map e₁) := hIso e₁ he₁
      have hR2 : IsIso (R.map e₂) := hIso e₂ he₂
      let φ₁ : z₁ ≅ R.obj A := asIso (adj.unit.app z₁) ≪≫ asIso (R.map e₁)
      let φ₂ : z₂ ≅ R.obj A := asIso (adj.unit.app z₂) ≪≫ asIso (R.map e₂)
      refine ⟨φ₁ ≪≫ φ₂.symm, ?_⟩
      have hfac₁ : φ₁.hom.hom ≫ adj.counit.app A = e₁ := by
        have h := (adj.homEquiv z₁ A).symm_apply_apply e₁
        rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] at h
        exact h
      have hfac₂ : φ₂.hom.hom ≫ adj.counit.app A = e₂ := by
        have h := (adj.homEquiv z₂ A).symm_apply_apply e₂
        rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] at h
        exact h
      calc
        (φ₁ ≪≫ φ₂.symm).hom.hom ≫ e₂
            = φ₁.hom.hom ≫ φ₂.inv.hom ≫ e₂ := by simp
        _ = φ₁.hom.hom ≫ φ₂.inv.hom ≫ (φ₂.hom.hom ≫ adj.counit.app A) := by rw [hfac₂]
        _ = φ₁.hom.hom ≫ (φ₂.inv ≫ φ₂.hom).hom ≫ adj.counit.app A := by
          simp only [Category.assoc, ObjectProperty.FullSubcategory.comp_hom]
        _ = φ₁.hom.hom ≫ adj.counit.app A := by simp
        _ = e₁ := hfac₁
    · intro z A
      exact ⟨fun f₁ f₂ ↦ (adj.homEquiv z A).injective (Subsingleton.elim _ _)⟩
    · intro A z z' e e' he
      have hR : IsIso (R.map e) := hIso e he
      let u : z ⟶ R.obj A := (adj.homEquiv z A) e
      have hu : IsIso u := by
        dsimp [u]
        rw [Adjunction.homEquiv_unit]
        infer_instance
      let ψ : z' ⟶ R.obj A := (adj.homEquiv z' A) e'
      have hu_fac : u.hom ≫ adj.counit.app A = e := by
        have h := (adj.homEquiv z A).symm_apply_apply e
        rw [Adjunction.homEquiv_counit] at h
        exact h
      have hψ_fac : ψ.hom ≫ adj.counit.app A = e' := by
        have h := (adj.homEquiv z' A).symm_apply_apply e'
        rw [Adjunction.homEquiv_counit] at h
        exact h
      refine ⟨ψ ≫ inv u, ?_, fun φ _ ↦ Subsingleton.elim _ _⟩
      calc
        (ψ ≫ inv u).hom ≫ e
            = ψ.hom ≫ (inv u).hom ≫ (u.hom ≫ adj.counit.app A) := by simp [hu_fac]
        _ = ψ.hom ≫ (inv u ≫ u).hom ≫ adj.counit.app A := by
          simp only [Category.assoc, ObjectProperty.FullSubcategory.comp_hom]
        _ = e' := by simp [hψ_fac]
  · rintro ⟨h1, h2, h3⟩
    have hThin : Quiver.IsThin Z.FullSubcategory := fun z₁ z₂ ↦ by
      have : Subsingleton (Z.ι.obj z₁ ⟶ Z.ι.obj z₂) := h2 z₁ z₂.obj
      exact Function.Injective.subsingleton (Z.ι.map_injective (X := z₁) (Y := z₂))
    classical
    let z₀ (A : C) : Z.FullSubcategory := (h1 A).1.choose
    let ε₀ (A : C) : (z₀ A).obj ⟶ A := (h1 A).1.choose_spec.choose
    have hε₀ (A : C) : Mono (ε₀ A) := (h1 A).1.choose_spec.choose_spec
    let eEquiv (z : Z.FullSubcategory) (A : C) : (Z.ι.obj z ⟶ A) ≃ (z ⟶ z₀ A) :=
      { toFun := fun f ↦ (h3 (ε₀ A) f (hε₀ A)).choose
        invFun := fun g ↦ g.hom ≫ ε₀ A
        left_inv := fun f ↦ (h3 (ε₀ A) f (hε₀ A)).choose_spec.1
        right_inv := fun g ↦ Subsingleton.elim _ _ }
    have heNat : ∀ (z' z : Z.FullSubcategory) (A : C) (f : z' ⟶ z) (g : Z.ι.obj z ⟶ A),
        eEquiv z' A (Z.ι.map f ≫ g) = f ≫ eEquiv z A g :=
      fun _ _ _ _ _ ↦ Subsingleton.elim _ _
    let R := Adjunction.rightAdjointOfEquiv eEquiv heNat
    let adj := Adjunction.adjunctionOfEquivRight eEquiv heNat
    let hc : Coreflective Z.ι := { R := R, adj := adj }
    refine ⟨hThin, hc, ?_, ?_⟩
    · intro A
      have hEq : (@coreflectorAdjunction _ _ _ _ Z.ι hc).counit.app A = ε₀ A := by
        change adj.counit.app A = ε₀ A
        simp [adj, eEquiv]
      rw [hEq]
      exact hε₀ A
    · intro A B m hm
      have := hε₀ A
      have hMonoComp : Mono (ε₀ A ≫ m) := mono_comp (ε₀ A) m
      obtain ⟨θ, _, _⟩ := h3 (ε₀ A ≫ m) (ε₀ B) hMonoComp
      exact (iso_of_both_ways ((@coreflector _ _ _ _ Z.ι hc).map m) θ).isIso_hom

end ContextCharacterization

section ZeroSubcategoryAPI

variable {C : Type u} [Category.{v} C]

/-- Typeclass asserting that `Z : ObjectProperty C` is a posetal, monocoreflective full
subcategory whose coreflector inverts monomorphisms. -/
class IsZeroSubcategory {C : Type u} [Category.{v} C] (Z : ObjectProperty C) : Prop where
  /-- `Z` is posetal, monocoreflective, and its coreflector inverts monomorphisms. -/
  isPosetalMonoCoreflectiveInvertingMono : IsPosetalMonoCoreflectiveInvertingMono Z

/-- Equivalence characterizing `IsZeroSubcategory Z`. -/
@[grind =]
lemma isZeroSubcategory_iff (Z : ObjectProperty C) :
    IsZeroSubcategory Z ↔ IsPosetalMonoCoreflectiveInvertingMono Z :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Construct `IsZeroSubcategory Z` from `HasZeroPartConditions Z`. -/
lemma isZeroSubcategory_of_hasZeroPartConditions (Z : ObjectProperty C)
    (h : HasZeroPartConditions Z) : IsZeroSubcategory Z :=
  ⟨(isPosetalMonoCoreflectiveInvertingMono_iff_hasZeroPartConditions Z).mpr h⟩

/-- Global choice of `Coreflective Z.ι` data associated to `[IsZeroSubcategory Z]`. -/
@[instance_reducible]
noncomputable def coreflective (Z : ObjectProperty C) [IsZeroSubcategory Z] : Coreflective Z.ι :=
  (IsZeroSubcategory.isPosetalMonoCoreflectiveInvertingMono (Z := Z)).2.choose

/-- Chosen coreflector functor `C ⥤ Z.FullSubcategory` for a zero subcategory `Z`. -/
noncomputable def zeroCoreflector (Z : ObjectProperty C) [IsZeroSubcategory Z] :
    C ⥤ Z.FullSubcategory :=
  @coreflector _ _ _ _ Z.ι (coreflective Z)

/-- Definitional unfolding of `zeroCoreflector`. -/
lemma zeroCoreflector_def (Z : ObjectProperty C) [IsZeroSubcategory Z] :
    zeroCoreflector Z = @coreflector _ _ _ _ Z.ι (coreflective Z) :=
  rfl

/-- Chosen zero-part endofunctor `C ⥤ C` sending each object `A` to `Z(A)`. -/
noncomputable def zeroFunctor (Z : ObjectProperty C) [IsZeroSubcategory Z] : C ⥤ C :=
  zeroCoreflector Z ⋙ Z.ι

/-- Definitional unfolding of `zeroFunctor`. -/
lemma zeroFunctor_def (Z : ObjectProperty C) [IsZeroSubcategory Z] :
    zeroFunctor Z = zeroCoreflector Z ⋙ Z.ι :=
  rfl

/-- Evaluation of `zeroFunctor Z` on objects. -/
lemma zeroFunctor_obj (Z : ObjectProperty C) [IsZeroSubcategory Z] (A : C) :
    (zeroFunctor Z).obj A = ((zeroCoreflector Z).obj A).obj :=
  rfl

/-- Evaluation of `zeroFunctor Z` on morphisms. -/
lemma zeroFunctor_map (Z : ObjectProperty C) [IsZeroSubcategory Z] {A B : C} (f : A ⟶ B) :
    (zeroFunctor Z).map f = ((zeroCoreflector Z).map f).hom :=
  rfl

/-- Chosen counit `zeroFunctor Z ⟶ 𝟭 C` giving the canonical monomorphism `Z(A) ↣ A`. -/
noncomputable def zeroCounit (Z : ObjectProperty C) [IsZeroSubcategory Z] : zeroFunctor Z ⟶ 𝟭 C :=
  (@coreflectorAdjunction _ _ _ _ Z.ι (coreflective Z)).counit

/-- Definitional unfolding of `zeroCounit`. -/
lemma zeroCounit_def (Z : ObjectProperty C) [IsZeroSubcategory Z] :
    zeroCounit Z = (@coreflectorAdjunction _ _ _ _ Z.ι (coreflective Z)).counit :=
  rfl

/-- For every object `A`, `(zeroFunctor Z).obj A` belongs to `Z`. -/
lemma zeroFunctor_obj_mem (Z : ObjectProperty C) [IsZeroSubcategory Z] (A : C) :
    Z ((zeroFunctor Z).obj A) :=
  ((zeroCoreflector Z).obj A).property

/-- The full subcategory associated to a zero subcategory is thin (posetal). -/
scoped instance isThin_fullSubcategory (Z : ObjectProperty C) [IsZeroSubcategory Z] :
    Quiver.IsThin Z.FullSubcategory :=
  (IsZeroSubcategory.isPosetalMonoCoreflectiveInvertingMono (Z := Z)).1

/-- Every component of `zeroCounit Z` is a monomorphism. -/
instance mono_zeroCounit_app (Z : ObjectProperty C) [IsZeroSubcategory Z] (A : C) :
    Mono ((zeroCounit Z).app A) :=
  (IsZeroSubcategory.isPosetalMonoCoreflectiveInvertingMono (Z := Z)).2.choose_spec.1 A

/-- The coreflector `zeroCoreflector Z` maps monomorphisms to isomorphisms. -/
lemma isIso_zeroCoreflector_map_of_mono (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} (m : A ⟶ B) [hm : Mono m] : IsIso ((zeroCoreflector Z).map m) :=
  (IsZeroSubcategory.isPosetalMonoCoreflectiveInvertingMono (Z := Z)).2.choose_spec.2 m hm

/-- The zero-part endofunctor `zeroFunctor Z` maps monomorphisms to isomorphisms. -/
lemma isIso_zeroFunctor_map_of_mono (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} (m : A ⟶ B) [Mono m] : IsIso ((zeroFunctor Z).map m) := by
  have := isIso_zeroCoreflector_map_of_mono Z m
  rw [zeroFunctor_def, Functor.comp_map]
  infer_instance

/-- Naturality of the counit `zeroCounit Z`. -/
@[reassoc]
lemma zeroCounit_naturality (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} (f : A ⟶ B) :
    (zeroFunctor Z).map f ≫ (zeroCounit Z).app B = (zeroCounit Z).app A ≫ f :=
  (zeroCounit Z).naturality f

/-- There is at most one morphism from any object of `Z` to any object of `C`. -/
lemma subsingleton_hom_of_mem (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {z A : C} (hz : Z z) : Subsingleton (z ⟶ A) := by
  let _ := coreflective Z
  let adj := coreflectorAdjunction Z.ι
  exact ⟨fun f₁ f₂ ↦ (adj.homEquiv ⟨z, hz⟩ A).injective (Subsingleton.elim _ _)⟩

/-- Any two parallel morphisms out of an object of `Z` are equal. -/
lemma hom_ext_of_mem (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {z A : C} (hz : Z z) (f g : z ⟶ A) : f = g := by
  have := subsingleton_hom_of_mem Z hz (A := A)
  exact Subsingleton.elim f g

/-- Any morphism out of `Z` factors uniquely through any monomorphism out of `Z` with the same
codomain. -/
lemma existsUnique_factor_of_mem_mono (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A z z' : C} (hz : Z z) (hz' : Z z') (e : z ⟶ A) (e' : z' ⟶ A) [he : Mono e] :
    ∃! φ : z' ⟶ z, φ ≫ e = e' := by
  obtain ⟨φ, hφ, huniq⟩ :=
    ((isPosetalMonoCoreflectiveInvertingMono_iff_hasZeroPartConditions Z).mp
      (IsZeroSubcategory.isPosetalMonoCoreflectiveInvertingMono (Z := Z))).2.2
        (z := ⟨z, hz⟩) (z' := ⟨z', hz'⟩) e e' he
  exact ⟨φ.hom, hφ, fun ψ hψ ↦
    congrArg InducedCategory.Hom.hom (huniq (ObjectProperty.homMk ψ) hψ)⟩

/-- On objects in `Z`, the counit `(zeroCounit Z).app z` is an isomorphism. -/
lemma isIso_zeroCounit_app_of_mem (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {z : C} (hz : Z z) : IsIso ((zeroCounit Z).app z) := by
  let _ := coreflective Z
  exact Functor.essImage.counit_isIso (j := Z.ι) ⟨⟨z, hz⟩, ⟨Iso.refl _⟩⟩

/-- Any morphism between objects whose zero parts are isomorphic is sent by `zeroFunctor Z` to an
isomorphism. -/
lemma isIso_zeroFunctor_map_of_iso (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} (f : A ⟶ B) (h : Nonempty ((zeroFunctor Z).obj A ≅ (zeroFunctor Z).obj B)) :
    IsIso ((zeroFunctor Z).map f) := by
  obtain ⟨e⟩ := h
  rw [hom_ext_of_mem Z (zeroFunctor_obj_mem Z A) ((zeroFunctor Z).map f) e.hom]
  infer_instance

/-- A morphism `f : A ⟶ B` is inverted by `zeroFunctor Z` if and only if the zero parts of `A`
and `B` are isomorphic. -/
lemma isIso_zeroFunctor_map_iff_nonempty_iso (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} (f : A ⟶ B) :
    IsIso ((zeroFunctor Z).map f) ↔ Nonempty ((zeroFunctor Z).obj A ≅ (zeroFunctor Z).obj B) :=
  ⟨fun _ ↦ ⟨asIso ((zeroFunctor Z).map f)⟩, isIso_zeroFunctor_map_of_iso Z f⟩

/-- Canonical factorization of a morphism `f : z ⟶ A` with `Z z` through `(zeroCounit Z).app A`. -/
noncomputable def factorThroughZeroPart (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {z A : C} (hz : Z z) (f : z ⟶ A) : z ⟶ (zeroFunctor Z).obj A :=
  (((@coreflectorAdjunction _ _ _ _ Z.ι (coreflective Z)).homEquiv ⟨z, hz⟩ A) f).hom

/-- Definitional unfolding of `factorThroughZeroPart`. -/
lemma factorThroughZeroPart_def (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {z A : C} (hz : Z z) (f : z ⟶ A) :
    factorThroughZeroPart Z hz f =
      (((@coreflectorAdjunction _ _ _ _ Z.ι (coreflective Z)).homEquiv ⟨z, hz⟩ A) f).hom :=
  rfl

@[reassoc (attr := simp)]
lemma factorThroughZeroPart_comp_zeroCounit (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {z A : C} (hz : Z z) (f : z ⟶ A) :
    factorThroughZeroPart Z hz f ≫ (zeroCounit Z).app A = f := by
  let _ := coreflective Z
  have h := ((coreflectorAdjunction Z.ι).homEquiv ⟨z, hz⟩ A).symm_apply_apply f
  rw [Adjunction.homEquiv_counit] at h
  exact h

end ZeroSubcategoryAPI

section Uniqueness

variable {C : Type u} [Category.{v} C]

private lemma isIso_zeroCounit_app_of_isZeroSubcategory {Z Y : ObjectProperty C}
    [IsZeroSubcategory Z] [IsZeroSubcategory Y] {y : C} (hy : Y y) :
    IsIso ((zeroCounit Z).app y) := by
  have hMono : Mono ((zeroCounit Z).app y) := inferInstance
  have hIsoMap : IsIso ((zeroFunctor Y).map ((zeroCounit Z).app y)) :=
    isIso_zeroFunctor_map_of_mono Y ((zeroCounit Z).app y)
  have hIsoCounitY : IsIso ((zeroCounit Y).app y) := isIso_zeroCounit_app_of_mem Y hy
  have hNat :
      (zeroFunctor Y).map ((zeroCounit Z).app y) ≫ (zeroCounit Y).app y =
        (zeroCounit Y).app ((zeroFunctor Z).obj y) ≫ (zeroCounit Z).app y :=
    zeroCounit_naturality Y ((zeroCounit Z).app y)
  have hCompIso : IsIso ((zeroCounit Y).app ((zeroFunctor Z).obj y) ≫ (zeroCounit Z).app y) := by
    rw [← hNat]
    infer_instance
  let compIso := asIso ((zeroCounit Y).app ((zeroFunctor Z).obj y) ≫ (zeroCounit Z).app y)
  have hSplit : IsSplitEpi ((zeroCounit Z).app y) :=
    IsSplitEpi.mk'
      { section_ := compIso.inv ≫ (zeroCounit Y).app ((zeroFunctor Z).obj y)
        id := by
          rw [Category.assoc]
          exact compIso.inv_hom_id }
  exact isIso_of_mono_of_isSplitEpi _

/-- Any two zero subcategories of `C` have the same closure under isomorphisms. -/
theorem isoClosure_eq_of_isZeroSubcategory {Z Y : ObjectProperty C}
    [IsZeroSubcategory Z] [IsZeroSubcategory Y] :
    Z.isoClosure = Y.isoClosure := by
  refine le_antisymm ?_ ?_
  · rintro A ⟨z, hz, ⟨e⟩⟩
    have := isIso_zeroCounit_app_of_isZeroSubcategory (Z := Y) (Y := Z) hz
    exact ⟨(zeroFunctor Y).obj z, zeroFunctor_obj_mem Y z,
      ⟨e ≪≫ (asIso ((zeroCounit Y).app z)).symm⟩⟩
  · rintro A ⟨y, hy, ⟨e⟩⟩
    have := isIso_zeroCounit_app_of_isZeroSubcategory (Z := Z) (Y := Y) hy
    exact ⟨(zeroFunctor Z).obj y, zeroFunctor_obj_mem Z y,
      ⟨e ≪≫ (asIso ((zeroCounit Z).app y)).symm⟩⟩

/-- Two replete zero subcategories of `C` are equal. -/
theorem eq_of_isZeroSubcategory {Z Y : ObjectProperty C}
    [Z.IsClosedUnderIsomorphisms] [Y.IsClosedUnderIsomorphisms]
    [IsZeroSubcategory Z] [IsZeroSubcategory Y] : Z = Y := by
  rw [← ObjectProperty.isoClosure_eq_self Z, ← ObjectProperty.isoClosure_eq_self Y]
  exact isoClosure_eq_of_isZeroSubcategory

end Uniqueness

section CodomainZero

variable {C : Type u} [Category.{v} C]

/-- Every morphism whose codomain lies in a zero subcategory `Z` is a strong epimorphism. -/
theorem strongEpi_of_mem_codomain (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} (f : A ⟶ B) (hB : Z B) : StrongEpi f := by
  have hEpi : Epi f := ⟨fun {W} u v _ ↦ hom_ext_of_mem Z hB u v⟩
  refine StrongEpi.mk' fun X Y z hz u v sq ↦ ?_
  have hIso : IsIso ((zeroFunctor Z).map z) := isIso_zeroFunctor_map_of_mono Z z
  let θ : B ⟶ (zeroFunctor Z).obj Y := factorThroughZeroPart Z hB v
  let d : B ⟶ X := θ ≫ inv ((zeroFunctor Z).map z) ≫ (zeroCounit Z).app X
  have hd_right : d ≫ z = v := calc
    d ≫ z
        = θ ≫ inv ((zeroFunctor Z).map z) ≫ ((zeroCounit Z).app X ≫ z) := by
          simp only [d, Category.assoc]
    _ = θ ≫ inv ((zeroFunctor Z).map z) ≫ ((zeroFunctor Z).map z ≫ (zeroCounit Z).app Y) := by
          rw [← zeroCounit_naturality Z z]
    _ = θ ≫ (zeroCounit Z).app Y := by rw [IsIso.inv_hom_id_assoc]
    _ = v := factorThroughZeroPart_comp_zeroCounit Z hB v
  have hd_left : f ≫ d = u := by
    rw [← cancel_mono z, Category.assoc, hd_right, sq.w]
  exact CommSq.HasLift.mk' ⟨d, hd_left, hd_right⟩

/-- Every monomorphism whose codomain lies in a zero subcategory `Z` is an isomorphism. -/
theorem isIso_of_mono_of_mem_codomain (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {S B : C} (s : S ⟶ B) [Mono s] (hB : Z B) : IsIso s := by
  have := strongEpi_of_mem_codomain Z s hB
  exact isIso_of_mono_of_strongEpi s

end CodomainZero

section Ideal

variable {C : Type u} [Category.{v} C]

/-- The ideal of morphisms in `C` that factor through an object satisfying `Z`. -/
def FactorsThrough (Z : ObjectProperty C) : MorphismProperty C :=
  fun A B f ↦ ∃ (z : C), Z z ∧ ∃ (a : A ⟶ z) (b : z ⟶ B), a ≫ b = f

/-- Definitional characterization of `FactorsThrough`. -/
@[grind =]
lemma factorsThrough_iff (Z : ObjectProperty C) {A B : C} (f : A ⟶ B) :
    FactorsThrough Z f ↔ ∃ (z : C), Z z ∧ ∃ (a : A ⟶ z) (b : z ⟶ B), a ≫ b = f :=
  Iff.rfl

/-- `FactorsThrough Z` is closed under precomposition with arbitrary morphisms. -/
lemma FactorsThrough.comp_left {Z : ObjectProperty C} {A B D : C} (f : A ⟶ B)
    {g : B ⟶ D} (hg : FactorsThrough Z g) : FactorsThrough Z (f ≫ g) := by
  obtain ⟨z, hz, a, b, hab⟩ := hg
  exact ⟨z, hz, f ≫ a, b, by rw [Category.assoc, hab]⟩

/-- `FactorsThrough Z` is closed under postcomposition with arbitrary morphisms. -/
lemma FactorsThrough.comp_right {Z : ObjectProperty C} {A B D : C} {f : A ⟶ B}
    (hf : FactorsThrough Z f) (g : B ⟶ D) : FactorsThrough Z (f ≫ g) := by
  obtain ⟨z, hz, a, b, hab⟩ := hf
  exact ⟨z, hz, a, b ≫ g, by rw [← Category.assoc, hab]⟩

/-- Every morphism out of an object in `Z` factors through `Z`. -/
lemma factorsThrough_of_mem_dom (Z : ObjectProperty C) {A B : C} (hA : Z A) (f : A ⟶ B) :
    FactorsThrough Z f :=
  ⟨A, hA, 𝟙 A, f, Category.id_comp f⟩

/-- Every morphism into an object in `Z` factors through `Z`. -/
lemma factorsThrough_of_mem_cod (Z : ObjectProperty C) {A B : C} (f : A ⟶ B) (hB : Z B) :
    FactorsThrough Z f :=
  ⟨B, hB, f, 𝟙 B, Category.comp_id f⟩

/-- Every component of `zeroCounit Z` factors through `Z`. -/
lemma factorsThrough_zeroCounit_app (Z : ObjectProperty C) [IsZeroSubcategory Z] (A : C) :
    FactorsThrough Z ((zeroCounit Z).app A) :=
  factorsThrough_of_mem_dom Z (zeroFunctor_obj_mem Z A) ((zeroCounit Z).app A)

/-- A morphism `f : A ⟶ B` factors through `Z` if and only if it factors through the canonical
zero-part monomorphism `(zeroCounit Z).app B`. -/
theorem factorsThrough_iff_exists_zeroCounit (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} (f : A ⟶ B) :
    FactorsThrough Z f ↔ ∃ χ : A ⟶ (zeroFunctor Z).obj B, χ ≫ (zeroCounit Z).app B = f := by
  constructor
  · rintro ⟨z, hz, a, b, rfl⟩
    refine ⟨a ≫ factorThroughZeroPart Z hz b, ?_⟩
    rw [Category.assoc, factorThroughZeroPart_comp_zeroCounit]
  · rintro ⟨χ, hχ⟩
    exact ⟨(zeroFunctor Z).obj B, zeroFunctor_obj_mem Z B, χ, (zeroCounit Z).app B, hχ⟩

/-- Every morphism factoring through `Z` admits a factorization `χ ≫ m` through an object of `Z`
with `m` a monomorphism. -/
theorem exists_mono_factorization_of_factorsThrough (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B : C} {f : A ⟶ B} (hf : FactorsThrough Z f) :
    ∃ (z : C) (_ : Z z) (χ : A ⟶ z) (m : z ⟶ B), Mono m ∧ χ ≫ m = f := by
  obtain ⟨χ, hχ⟩ := (factorsThrough_iff_exists_zeroCounit Z f).mp hf
  exact ⟨(zeroFunctor Z).obj B, zeroFunctor_obj_mem Z B, χ, (zeroCounit Z).app B,
    mono_zeroCounit_app Z B, hχ⟩

/-- Right cancellation for strong epimorphisms in the ideal `FactorsThrough Z`: if `f` is a strong
epimorphism and `f ≫ g` factors through `Z`, then `g` factors through `Z`. -/
theorem factorsThrough_of_strongEpi_comp (Z : ObjectProperty C) [IsZeroSubcategory Z]
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) [StrongEpi f] (h : FactorsThrough Z (f ≫ g)) :
    FactorsThrough Z g := by
  obtain ⟨χ, hχ⟩ := (factorsThrough_iff_exists_zeroCounit Z (f ≫ g)).mp h
  have sq : CommSq χ f ((zeroCounit Z).app D) g := ⟨hχ⟩
  exact (factorsThrough_iff_exists_zeroCounit Z g).mpr ⟨sq.lift, sq.fac_right⟩

end Ideal

section GeneralExamples

variable {C : Type u} [Category.{v} C]

/-- In a category with an initial object, the property of objects `Z` that are regular quotients
of the initial object (i.e., `initial.to Z` is a regular epimorphism). -/
def regularQuotientsOfInitial (C : Type u) [Category.{v} C] [HasInitial C] :
    ObjectProperty C :=
  fun Z ↦ IsRegularEpi (initial.to Z)

/-- Definitional characterization of `regularQuotientsOfInitial`. -/
@[grind =]
lemma regularQuotientsOfInitial_iff [HasInitial C] (Z : C) :
    regularQuotientsOfInitial C Z ↔ IsRegularEpi (initial.to Z) :=
  Iff.rfl

/-- `regularQuotientsOfInitial C` is closed under isomorphisms. -/
instance isClosedUnderIsomorphisms_regularQuotientsOfInitial [HasInitial C] :
    (regularQuotientsOfInitial C).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [regularQuotientsOfInitial_iff] at hX ⊢
    rw [← initial.to_comp e.hom]
    exact MorphismProperty.RespectsIso.postcomp (MorphismProperty.regularEpi C)
      e.hom (initial.to X) hX

/-- In a regular category with an initial object, the class of regular quotients of the initial
object forms a zero subcategory. -/
theorem isZeroSubcategory_regularQuotientsOfInitial [Regular C] [HasInitial C] :
    IsZeroSubcategory (regularQuotientsOfInitial C) := by
  refine isZeroSubcategory_of_hasZeroPartConditions (regularQuotientsOfInitial C) ?_
  refine ⟨fun A ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · let fac := Regular.strongEpiMonoFactorisation (initial.to A)
    have hreg : IsRegularEpi fac.e := inferInstance
    have he : fac.e = initial.to fac.I := initial.hom_ext _ _
    rw [he] at hreg
    exact ⟨⟨fac.I, hreg⟩, fac.m, inferInstance⟩
  · intro z₁ z₂ e₁ e₂ he₁ he₂
    have h1 : IsRegularEpi (initial.to z₁.obj) := z₁.property
    have h2 : IsRegularEpi (initial.to z₂.obj) := z₂.property
    let F₁ : Limits.StrongEpiMonoFactorisation (initial.to A) :=
      { I := z₁.obj
        m := e₁
        e := initial.to z₁.obj
        fac := initial.hom_ext _ _ }
    let F₂ : Limits.StrongEpiMonoFactorisation (initial.to A) :=
      { I := z₂.obj
        m := e₂
        e := initial.to z₂.obj
        fac := initial.hom_ext _ _ }
    let iso : z₁.obj ≅ z₂.obj := Limits.IsImage.isoExt F₁.toMonoIsImage F₂.toMonoIsImage
    refine ⟨(regularQuotientsOfInitial C).isoMk iso, ?_⟩
    exact Limits.IsImage.isoExt_hom_m F₁.toMonoIsImage F₂.toMonoIsImage
  · intro z A
    have : IsRegularEpi (initial.to z.obj) := z.property
    exact ⟨fun f g ↦ (cancel_epi (initial.to z.obj)).1 (initial.hom_ext _ _)⟩
  · intro A z z' e e' he
    have : IsRegularEpi (initial.to z'.obj) := z'.property
    have sq : CommSq (initial.to z.obj) (initial.to z'.obj) e e' := ⟨initial.hom_ext _ _⟩
    refine ⟨ObjectProperty.homMk sq.lift, sq.fac_right, fun ψ hψ ↦ ?_⟩
    exact ObjectProperty.hom_ext _ ((cancel_mono e).1 (hψ.trans sq.fac_right.symm))

/-- In a regular category with an initial object, any replete zero subcategory equals
`regularQuotientsOfInitial C`. -/
theorem eq_regularQuotientsOfInitial [Regular C] [HasInitial C]
    (Z : ObjectProperty C) [Z.IsClosedUnderIsomorphisms] [IsZeroSubcategory Z] :
    Z = regularQuotientsOfInitial C := by
  have := isZeroSubcategory_regularQuotientsOfInitial (C := C)
  exact eq_of_isZeroSubcategory

universe w

/-- If a category `C` has `w`-small products and admits a `w`-essentially small zero subcategory,
then `C` has an initial object (namely the zero part of the product of a generating family of
objects in `Z`). -/
theorem hasInitial_of_essentiallySmall_zeroSubcategory (Z : ObjectProperty C)
    [IsZeroSubcategory Z] [ObjectProperty.EssentiallySmall.{w} Z] [HasProducts.{w} C] :
    HasInitial C := by
  obtain ⟨Q, _, hQZ, hZQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} Z
  obtain ⟨ι, zFam, rfl⟩ := ObjectProperty.Small.exists_eq_ofObj.{w} Q
  let A : C := ∏ᶜ zFam
  let I : C := (zeroFunctor Z).obj A
  have hNonempty : ∀ X : C, Nonempty (I ⟶ X) := by
    intro X
    obtain ⟨Y, hY, ⟨e⟩⟩ := hZQ _ (zeroFunctor_obj_mem Z X)
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff zFam Y).mp hY
    exact ⟨(zeroFunctor Z).map (Pi.π zFam i) ≫ (zeroCounit Z).app (zFam i) ≫
      e.symm.hom ≫ (zeroCounit Z).app X⟩
  have hSub : ∀ X : C, Subsingleton (I ⟶ X) :=
    fun X ↦ subsingleton_hom_of_mem Z (zeroFunctor_obj_mem Z A)
  exact hasInitial_of_unique I

end GeneralExamples

end Papers.arxiv_2405_11038
