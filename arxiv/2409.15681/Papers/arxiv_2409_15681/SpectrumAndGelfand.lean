module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Alvarez Avendaño, Breitner
   Ocampo, Pedro Rizzo, "El Teorema de Gelfand Naimark desde una perspectiva Categ\'orica The
   Gelfand--Naimark Theorem from a Categorical Perspective", arXiv:2409.15681,
   https://arxiv.org/abs/2409.15681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Spectrum of a Commutative C⋆-Algebra and the Gelfand Transform

This module formalizes Sections 3 and 4 of Alvarez Avendaño, Ocampo, and Rizzo (arXiv:2409.15681)
under standard Lean axioms, on top of Mathlib's Gelfand duality theory and TauCeti's quotient
C⋆-algebra infrastructure.

## Main declarations

* `Papers.arxiv_2409_15681.algebraSpectrum`: the character space `WeakDual.characterSpace ℂ A`
  of a commutative unital complex C⋆-algebra `A`.
* `Papers.arxiv_2409_15681.nonUnitalStarAlgHom_map_one_of_ne_zero`,
  `Papers.arxiv_2409_15681.algebraSpectrumEquivStarAlgHom`, and
  `Papers.arxiv_2409_15681.algebraSpectrumEquivNonZeroHom`: every nonzero `ℂ`-linear
  multiplicative `⋆`-map `A →⋆ₙₐ[ℂ] ℂ` is automatically unital and continuous, giving canonical
  bijections between `WeakDual.characterSpace ℂ A`, unital `A →⋆ₐ[ℂ] ℂ`, and nonzero
  `A →⋆ₙₐ[ℂ] ℂ`.
* `Papers.arxiv_2409_15681.nonUnitalStarAlgHom_norm_le`,
  `Papers.arxiv_2409_15681.nonUnitalStarAlgHom_continuous`,
  `Papers.arxiv_2409_15681.characterSpace_toStrongDual_norm`, and
  `Papers.arxiv_2409_15681.starAlgHom_opNorm_eq_one`: characters and `⋆`-homomorphisms
  into `ℂ` are contractive (`‖φ a‖ ≤ ‖a‖`), continuous, and of operator norm `1` when unital.
* `Papers.arxiv_2409_15681.algebraSpectrum_compactSpace` and
  `Papers.arxiv_2409_15681.algebraSpectrum_t2Space`: `WeakDual.characterSpace ℂ A` is compact
  Hausdorff in the weak-⋆ topology.
* `Papers.arxiv_2409_15681.closedIdeal_star_mem`,
  `Papers.arxiv_2409_15681.closedTwoSidedIdeal_star_mem`,
  `Papers.arxiv_2409_15681.closedTwoSidedIdeal_smul_mem`,
  `Papers.arxiv_2409_15681.quotient_existsUnique_starAlgHom`, and
  `Papers.arxiv_2409_15681.quotientKerStarAlgEquiv`: closedness under `star` and scalar
  multiplication for closed ideals, the universal property of quotient C⋆-algebras, and the
  isometric first isomorphism theorem.
* `Papers.arxiv_2409_15681.spectrum_eq_range_characterSpace`: equality of `spectrum ℂ a` with the
  range of evaluation at characters `φ : WeakDual.characterSpace ℂ A`.
* `Papers.arxiv_2409_15681.gelfandTransformHom`,
  `Papers.arxiv_2409_15681.norm_gelfandTransform_eq_spectralRadius`,
  `Papers.arxiv_2409_15681.gelfandIsometricStarAlgEquiv`, and
  `Papers.arxiv_2409_15681.evalHomeomorphCharacterSpace`: the Gelfand transform as a unital
  `⋆`-homomorphism, equality of its sup norm with the spectral radius, Gelfand's isometric
  `⋆`-isomorphism `A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ)`, and the evaluation homeomorphism
  `X ≃ₜ WeakDual.characterSpace ℂ C(X, ℂ)`.

## Source correspondence

* `\label{EspectroCalg}` (Section 3, The spectrum of a $C^*$-algebra): overall section structure.
* `\label{espectro_algebra}`: `algebraSpectrum`, `nonUnitalStarAlgHom_map_one_of_ne_zero`,
  `algebraSpectrumEquivStarAlgHom`, `algebraSpectrumEquivNonZeroHom`.
* `\label{prop_homomorfismo_lipstchitz}`: `nonUnitalStarAlgHom_norm_le`,
  `nonUnitalStarAlgHom_continuous`, `characterSpace_toStrongDual_norm`, `starAlgHom_opNorm_eq_one`,
  `starAlgHom_toStrongDual_norm`.
* `\label{espectroCompacAlg}`: `algebraSpectrum_compactSpace`, `algebraSpectrum_t2Space`,
  `algebraSpectrum_isCompact`.
* `\label{prop_quot}`: `closedIdeal_star_mem`, `closedTwoSidedIdeal_star_mem`,
  `closedTwoSidedIdeal_smul_mem`, `quotient_norm_mk_eq`, `quotient_mk_surjective`,
  `quotient_existsUnique_starAlgHom`, `quotientKerStarAlgEquiv`,
  `quotientKerStarAlgEquiv_isometry`.
* `\label{theorem_espectros_relacionados}`: `spectrum_eq_range_characterSpace`.
* `\label{TransformadaG}` (Section 4, The Gelfand Transform): overall section structure.
* `\label{transGelfand}`: `gelfandTransformHom`.
* `\label{transformada_norma}`: `nnnorm_gelfandTransform_eq_spectralRadius`,
  `norm_gelfandTransform_eq_spectralRadius`, `norm_gelfandTransform_le`.
* `\label{gelfand_theorem}`: `gelfandIsometricStarAlgEquiv`,
  `gelfandIsometricStarAlgEquiv_isometry`, `gelfandStarTransform_isometry`,
  `norm_gelfandStarTransform`.
* `\label{homeomorphism_gn_spaces}`: `evalHomeomorphCharacterSpace`,
  `evalHomeomorphCharacterSpace_apply`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_15681

open scoped ENNReal NNReal

section SpectrumOfCStarAlgebra

/-- The spectrum (character space) of a commutative unital complex C⋆-algebra `A`, equipped with
the weak-⋆ topology on `WeakDual ℂ A`. -/
noncomputable abbrev algebraSpectrum (A : Type*) [CommCStarAlgebra A] : Set (WeakDual ℂ A) :=
  WeakDual.characterSpace ℂ A

/-- Membership in `algebraSpectrum A` holds if and only if a weak-⋆ continuous linear functional
is nonzero and multiplicative. -/
theorem mem_algebraSpectrum_iff {A : Type*} [CommCStarAlgebra A] (φ : WeakDual ℂ A) :
    φ ∈ algebraSpectrum A ↔ φ ≠ 0 ∧ ∀ x y : A, φ (x * y) = φ x * φ y :=
  Iff.rfl

/-- Every character in `algebraSpectrum A` preserves the multiplicative unit. -/
theorem algebraSpectrum_map_one {A : Type*} [CommCStarAlgebra A] (φ : algebraSpectrum A) :
    φ 1 = 1 :=
  map_one φ

/-- Every character in `algebraSpectrum A` preserves the involution `star`. -/
theorem algebraSpectrum_map_star {A : Type*} [CommCStarAlgebra A] (φ : algebraSpectrum A)
    (a : A) : φ (star a) = star (φ a) :=
  map_star φ a

/-- Every nonzero `ℂ`-linear multiplicative `⋆`-homomorphism from a unital complex C⋆-algebra `A`
to `ℂ` automatically satisfies `φ 1 = 1`. -/
theorem nonUnitalStarAlgHom_map_one_of_ne_zero {A : Type*} [CStarAlgebra A]
    {φ : A →⋆ₙₐ[ℂ] ℂ} (hφ : φ ≠ 0) : φ 1 = 1 := by
  have h1 : φ 1 * (1 - φ 1) = 0 := by
    rw [mul_sub, sub_eq_zero, mul_one, ← map_mul, one_mul]
  rcases mul_eq_zero.mp h1 with h0 | h1'
  · exfalso
    apply hφ
    ext a
    calc
      φ a = φ (a * 1) := by rw [mul_one]
      _ = φ a * φ 1 := map_mul φ a 1
      _ = 0 := by rw [h0, mul_zero]
  · exact (sub_eq_zero.mp h1').symm

/-- Upgrade a nonzero `ℂ`-linear multiplicative `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] ℂ` to a unital
`⋆`-algebra homomorphism `A →⋆ₐ[ℂ] ℂ`. -/
noncomputable def nonUnitalStarAlgHomToUnital {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₙₐ[ℂ] ℂ) (hφ : φ ≠ 0) : A →⋆ₐ[ℂ] ℂ where
  toFun := φ
  map_one' := nonUnitalStarAlgHom_map_one_of_ne_zero hφ
  map_mul' := map_mul φ
  map_zero' := map_zero φ
  map_add' := map_add φ
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, nonUnitalStarAlgHom_map_one_of_ne_zero hφ,
      Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, mul_one]
  map_star' := map_star φ

/-- Pointwise evaluation of `nonUnitalStarAlgHomToUnital`. -/
@[simp]
theorem nonUnitalStarAlgHomToUnital_apply {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₙₐ[ℂ] ℂ) (hφ : φ ≠ 0) (a : A) :
    nonUnitalStarAlgHomToUnital φ hφ a = φ a :=
  rfl

/-- Every nonunital `ℂ`-linear multiplicative `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] ℂ` on a complex
C⋆-algebra is contractive: `‖φ a‖ ≤ ‖a‖` for all `a : A`. -/
theorem nonUnitalStarAlgHom_norm_le {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₙₐ[ℂ] ℂ) (a : A) : ‖φ a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le φ a

/-- Every nonunital `ℂ`-linear multiplicative `⋆`-homomorphism `φ : A →⋆ₙₐ[ℂ] ℂ` on a complex
C⋆-algebra is automatically continuous. -/
theorem nonUnitalStarAlgHom_continuous {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₙₐ[ℂ] ℂ) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun a =>
    (one_mul ‖a‖).symm ▸ nonUnitalStarAlgHom_norm_le φ a

/-- Canonical bijection between the character space `WeakDual.characterSpace ℂ A` and unital
`⋆`-algebra homomorphisms `A →⋆ₐ[ℂ] ℂ`. -/
noncomputable def algebraSpectrumEquivStarAlgHom (A : Type*) [CStarAlgebra A] :
    WeakDual.characterSpace ℂ A ≃ (A →⋆ₐ[ℂ] ℂ) where
  toFun φ :=
    { WeakDual.CharacterSpace.toAlgHom φ with
      map_star' := map_star φ }
  invFun φ := WeakDual.CharacterSpace.equivAlgHom.symm φ.toAlgHom
  left_inv φ := by
    ext a
    rfl
  right_inv φ := by
    ext a
    rfl

/-- Forward evaluation of `algebraSpectrumEquivStarAlgHom`. -/
@[simp]
theorem algebraSpectrumEquivStarAlgHom_apply {A : Type*} [CStarAlgebra A]
    (φ : WeakDual.characterSpace ℂ A) (a : A) :
    algebraSpectrumEquivStarAlgHom A φ a = φ a :=
  rfl

/-- Inverse evaluation of `algebraSpectrumEquivStarAlgHom`. -/
@[simp]
theorem algebraSpectrumEquivStarAlgHom_symm_apply {A : Type*} [CStarAlgebra A]
    (φ : A →⋆ₐ[ℂ] ℂ) (a : A) :
    (algebraSpectrumEquivStarAlgHom A).symm φ a = φ a :=
  rfl

/-- Canonical bijection between `WeakDual.characterSpace ℂ A` and nonzero nonunital
`⋆`-algebra homomorphisms `A →⋆ₙₐ[ℂ] ℂ`. -/
noncomputable def algebraSpectrumEquivNonZeroHom (A : Type*) [CStarAlgebra A] :
    WeakDual.characterSpace ℂ A ≃ { φ : A →⋆ₙₐ[ℂ] ℂ // φ ≠ 0 } where
  toFun φ :=
    ⟨(algebraSpectrumEquivStarAlgHom A φ).toNonUnitalStarAlgHom, fun h0 =>
      one_ne_zero <| calc
        (1 : ℂ) = φ 1 := (map_one φ).symm
        _ = (0 : A →⋆ₙₐ[ℂ] ℂ) 1 := DFunLike.congr_fun h0 1
        _ = 0 := rfl⟩
  invFun φ := (algebraSpectrumEquivStarAlgHom A).symm (nonUnitalStarAlgHomToUnital φ.1 φ.2)
  left_inv φ := by
    ext a
    rfl
  right_inv φ := by
    ext a
    rfl

/-- Forward evaluation of `algebraSpectrumEquivNonZeroHom`. -/
@[simp]
theorem algebraSpectrumEquivNonZeroHom_apply {A : Type*} [CStarAlgebra A]
    (φ : WeakDual.characterSpace ℂ A) (a : A) :
    (algebraSpectrumEquivNonZeroHom A φ).1 a = φ a :=
  rfl

/-- Inverse evaluation of `algebraSpectrumEquivNonZeroHom`. -/
@[simp]
theorem algebraSpectrumEquivNonZeroHom_symm_apply {A : Type*} [CStarAlgebra A]
    (φ : { φ : A →⋆ₙₐ[ℂ] ℂ // φ ≠ 0 }) (a : A) :
    (algebraSpectrumEquivNonZeroHom A).symm φ a = φ.1 a :=
  rfl

/-- Every character `φ : WeakDual.characterSpace ℂ A` has operator norm `1` as an element of
the strong dual `StrongDual ℂ A`. -/
theorem characterSpace_toStrongDual_norm {A : Type*} [CStarAlgebra A]
    (φ : WeakDual.characterSpace ℂ A) :
    ‖WeakDual.toStrongDual (φ : WeakDual ℂ A)‖ = 1 := by
  have : Nontrivial A :=
    ⟨⟨1, 0, fun h => one_ne_zero (by simpa [h] using (map_one φ).symm : (1 : ℂ) = 0)⟩⟩
  exact ContinuousLinearMap.opNorm_eq_of_bounds zero_le_one
    (fun a => by
      simpa only [WeakDual.toStrongDual_apply, WeakDual.CharacterSpace.coe_coe, one_mul] using
        NonUnitalStarAlgHom.norm_apply_le φ a)
    fun N _ hN => by
      simpa only [WeakDual.toStrongDual_apply, WeakDual.CharacterSpace.coe_coe, map_one,
        norm_one, mul_one] using hN 1

/-- Every unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[ℂ] ℂ` has operator norm `1`. -/
theorem starAlgHom_opNorm_eq_one {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] ℂ) :
    ‖φ.toAlgHom.toContinuousLinearMap‖ = 1 := by
  have : Nontrivial A :=
    ⟨⟨1, 0, fun h => one_ne_zero (by simpa [h] using (map_one φ).symm : (1 : ℂ) = 0)⟩⟩
  exact AlgHom.toContinuousLinearMap_norm φ.toAlgHom

/-- Every unital `⋆`-algebra homomorphism `φ : A →⋆ₐ[ℂ] ℂ` has strong dual norm `1`. -/
theorem starAlgHom_toStrongDual_norm {A : Type*} [CStarAlgebra A] (φ : A →⋆ₐ[ℂ] ℂ) :
    ‖WeakDual.toStrongDual
      (((algebraSpectrumEquivStarAlgHom A).symm φ : WeakDual.characterSpace ℂ A) :
        WeakDual ℂ A)‖ = 1 :=
  characterSpace_toStrongDual_norm _

/-- The spectrum `WeakDual.characterSpace ℂ A` of a commutative unital complex C⋆-algebra `A`
is compact in the weak-⋆ topology. -/
theorem algebraSpectrum_compactSpace (A : Type*) [CommCStarAlgebra A] :
    CompactSpace (WeakDual.characterSpace ℂ A) :=
  inferInstance

/-- The spectrum `WeakDual.characterSpace ℂ A` of a commutative unital complex C⋆-algebra `A`
is Hausdorff in the weak-⋆ topology. -/
theorem algebraSpectrum_t2Space (A : Type*) [CommCStarAlgebra A] :
    T2Space (WeakDual.characterSpace ℂ A) :=
  inferInstance

/-- The spectrum `WeakDual.characterSpace ℂ A` is a compact subset of `WeakDual ℂ A`. -/
theorem algebraSpectrum_isCompact (A : Type*) [CommCStarAlgebra A] :
    IsCompact (WeakDual.characterSpace ℂ A : Set (WeakDual ℂ A)) :=
  isCompact_iff_compactSpace.mpr inferInstance

/-- Every closed ideal `I : Ideal A` of a commutative unital complex C⋆-algebra `A` is closed
under `star`. -/
theorem closedIdeal_star_mem {A : Type*} [CommCStarAlgebra A] (I : Ideal A)
    [IsClosed (I : Set A)] {a : A} (ha : a ∈ I) : star a ∈ I :=
  Ideal.star_mem_of_isClosed I ha

/-- Every closed two-sided ideal `I : TwoSidedIdeal A` of a unital complex C⋆-algebra `A` is
closed under `star`. -/
theorem closedTwoSidedIdeal_star_mem {A : Type*} [CStarAlgebra A] (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] {a : A} (ha : a ∈ I) : star a ∈ I :=
  I.star_mem_of_isClosed ha

/-- Every closed two-sided ideal `I : TwoSidedIdeal A` of a unital complex C⋆-algebra `A` is
closed under complex scalar multiplication. -/
theorem closedTwoSidedIdeal_smul_mem {A : Type*} [CStarAlgebra A] (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] (c : ℂ) {a : A} (ha : a ∈ I) : c • a ∈ I :=
  I.smul_mem_of_isClosed c ha

/-- The quotient norm on `A ⧸ I` equals the infimum of `‖a + y‖` over `y ∈ I`. -/
theorem quotient_norm_mk_eq {A : Type*} [CStarAlgebra A] (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] (a : A) :
    ‖TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I a‖ = sInf ((‖a + ·‖) '' (I : Set A)) := by
  rw [TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
  exact TwoSidedIdeal.Quotient.norm_mk_eq I a

/-- The canonical quotient `⋆`-homomorphism `A →⋆ₐ[ℂ] A ⧸ I` is surjective. -/
theorem quotient_mk_surjective {A : Type*} [CStarAlgebra A] (I : TwoSidedIdeal A)
    [IsClosed (I : Set A)] :
    Function.Surjective (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) :=
  TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I

/-- Universal property of quotient C⋆-algebras: given a unital `⋆`-algebra homomorphism
`φ : A →⋆ₐ[ℂ] B` between unital complex C⋆-algebras and a closed two-sided ideal `I` with
`I ≤ TwoSidedIdeal.ker φ`, there exists a unique unital `⋆`-algebra homomorphism
`ψ : A ⧸ I →⋆ₐ[ℂ] B` such that `ψ.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) = φ`. -/
theorem quotient_existsUnique_starAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (φ : A →⋆ₐ[ℂ] B)
    (hI : I ≤ TwoSidedIdeal.ker φ) :
    ∃! ψ : A ⧸ I →⋆ₐ[ℂ] B,
      ψ.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom I) = φ := by
  have hker : ∀ a ∈ I, φ a = 0 := fun a ha => (TwoSidedIdeal.mem_ker φ).mp (hI ha)
  refine ⟨TwoSidedIdeal.Quotient.liftUnitalStarAlgHom I φ hker,
    TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_comp_mkUnitalStarAlgHom I φ hker, ?_⟩
  intro ψ hψ
  ext x
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective I x
  have h1 := DFunLike.congr_fun hψ a
  simpa only [StarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply] using
    h1.trans (TwoSidedIdeal.Quotient.liftUnitalStarAlgHom_mk I φ hker a).symm

/-- First isomorphism theorem for unital complex C⋆-algebras: a surjective unital `⋆`-algebra
homomorphism `φ : A →⋆ₐ[ℂ] B` induces a `⋆`-isomorphism `A ⧸ TwoSidedIdeal.ker φ ≃⋆ₐ[ℂ] B`. -/
noncomputable def quotientKerStarAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {φ : A →⋆ₐ[ℂ] B} (hφ : Function.Surjective φ) :
    A ⧸ TwoSidedIdeal.ker φ ≃⋆ₐ[ℂ] B :=
  StarAlgHom.quotientKerEquivOfSurjective hφ

/-- Evaluation of `quotientKerStarAlgEquiv` on quotient classes. -/
@[simp]
theorem quotientKerStarAlgEquiv_mk {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {φ : A →⋆ₐ[ℂ] B} (hφ : Function.Surjective φ) (a : A) :
    quotientKerStarAlgEquiv hφ (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.ker φ) a) = φ a :=
  StarAlgHom.quotientKerEquivOfSurjective_mk hφ a

/-- The `⋆`-isomorphism `quotientKerStarAlgEquiv hφ` induced by a surjective unital
`⋆`-algebra homomorphism of C⋆-algebras is an isometry. -/
theorem quotientKerStarAlgEquiv_isometry {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {φ : A →⋆ₐ[ℂ] B} (hφ : Function.Surjective φ) :
    Isometry (quotientKerStarAlgEquiv hφ) :=
  StarAlgEquiv.isometry (quotientKerStarAlgEquiv hφ)

/-- For any element `a` of a commutative unital complex C⋆-algebra `A`, the spectrum of `a`
equals the set of values `φ a` as `φ` ranges over `WeakDual.characterSpace ℂ A`. -/
theorem spectrum_eq_range_characterSpace {A : Type*} [CommCStarAlgebra A] (a : A) :
    spectrum ℂ a = Set.range (fun φ : WeakDual.characterSpace ℂ A => φ a) := by
  ext z
  exact WeakDual.CharacterSpace.mem_spectrum_iff_exists

end SpectrumOfCStarAlgebra

section GelfandTransformSection

/-- The Gelfand transform on a commutative unital complex C⋆-algebra `A` as a unital
`⋆`-algebra homomorphism `A →⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ)`. -/
noncomputable def gelfandTransformHom (A : Type*) [CommCStarAlgebra A] :
    A →⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ) :=
  (gelfandStarTransform A).toStarAlgHom

/-- Pointwise evaluation of `gelfandTransformHom`. -/
@[simp]
theorem gelfandTransformHom_apply {A : Type*} [CommCStarAlgebra A] (a : A)
    (φ : WeakDual.characterSpace ℂ A) :
    gelfandTransformHom A a φ = φ a :=
  rfl

/-- The underlying `AlgHom` of `gelfandTransformHom A` equals `WeakDual.gelfandTransform ℂ A`.
-/
theorem gelfandTransformHom_toAlgHom (A : Type*) [CommCStarAlgebra A] :
    (gelfandTransformHom A).toAlgHom = WeakDual.gelfandTransform ℂ A :=
  rfl

/-- For every element `a` of a commutative unital complex C⋆-algebra `A`, the `nnnorm` of its
Gelfand transform equals `spectralRadius ℂ a` in `ℝ≥0∞`. -/
theorem nnnorm_gelfandTransform_eq_spectralRadius {A : Type*} [CommCStarAlgebra A] (a : A) :
    (‖gelfandStarTransform A a‖₊ : ℝ≥0∞) = spectralRadius ℂ a := by
  have hspec : spectralRadius ℂ (gelfandStarTransform A a) = spectralRadius ℂ a := by
    simp only [spectralRadius_eq_of_unital]
    change (⨆ k ∈ spectrum ℂ (WeakDual.gelfandTransform ℂ A a), (‖k‖₊ : ℝ≥0∞)) = _
    rw [spectrum.gelfandTransform_eq]
  rw [← hspec]
  exact (IsStarNormal.spectralRadius_eq_nnNorm (gelfandStarTransform A a)).symm

/-- For every element `a` of a commutative unital complex C⋆-algebra `A`, the supremum norm of
its Gelfand transform equals `(spectralRadius ℂ a).toReal`. -/
theorem norm_gelfandTransform_eq_spectralRadius {A : Type*} [CommCStarAlgebra A] (a : A) :
    ‖gelfandStarTransform A a‖ = (spectralRadius ℂ a).toReal := by
  rw [← nnnorm_gelfandTransform_eq_spectralRadius a, ENNReal.coe_toReal, coe_nnNorm]

/-- For every element `a` of a commutative unital complex C⋆-algebra `A`, the supremum norm of
its Gelfand transform is at most `‖a‖`. -/
theorem norm_gelfandTransform_le {A : Type*} [CommCStarAlgebra A] (a : A) :
    ‖gelfandStarTransform A a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le (gelfandStarTransform A) a

/-- Gelfand theorem: for every commutative unital complex C⋆-algebra `A`, the Gelfand transform
yields a unital `⋆`-algebra isomorphism `A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ)`. -/
noncomputable def gelfandIsometricStarAlgEquiv (A : Type*) [CommCStarAlgebra A] :
    A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ) :=
  gelfandStarTransform A

/-- Pointwise evaluation of `gelfandIsometricStarAlgEquiv`. -/
@[simp]
theorem gelfandIsometricStarAlgEquiv_apply {A : Type*} [CommCStarAlgebra A] (a : A)
    (φ : WeakDual.characterSpace ℂ A) :
    gelfandIsometricStarAlgEquiv A a φ = φ a :=
  rfl

/-- The Gelfand transform `gelfandIsometricStarAlgEquiv A` is an isometry. -/
theorem gelfandIsometricStarAlgEquiv_isometry (A : Type*) [CommCStarAlgebra A] :
    Isometry (gelfandIsometricStarAlgEquiv A) :=
  StarAlgEquiv.isometry (gelfandStarTransform A)

/-- The Gelfand transform `gelfandStarTransform A` is an isometry. -/
theorem gelfandStarTransform_isometry (A : Type*) [CommCStarAlgebra A] :
    Isometry (gelfandStarTransform A) :=
  StarAlgEquiv.isometry (gelfandStarTransform A)

/-- The Gelfand transform preserves norms: `‖gelfandStarTransform A a‖ = ‖a‖`. -/
theorem norm_gelfandStarTransform {A : Type*} [CommCStarAlgebra A] (a : A) :
    ‖gelfandStarTransform A a‖ = ‖a‖ :=
  StarAlgEquiv.norm_map (gelfandStarTransform A) a

/-- For any compact Hausdorff space `X`, point evaluation `x ↦ (f ↦ f x)` defines a
homeomorphism `X ≃ₜ WeakDual.characterSpace ℂ C(X, ℂ)`. -/
noncomputable def evalHomeomorphCharacterSpace (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    X ≃ₜ WeakDual.characterSpace ℂ C(X, ℂ) :=
  WeakDual.CharacterSpace.homeoEval X ℂ

/-- Evaluation of `evalHomeomorphCharacterSpace` at a point `x : X` and a continuous function
`f : C(X, ℂ)`. -/
@[simp]
theorem evalHomeomorphCharacterSpace_apply {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (x : X) (f : C(X, ℂ)) :
    evalHomeomorphCharacterSpace X x f = f x :=
  rfl

end GelfandTransformSection

end Papers.arxiv_2409_15681
