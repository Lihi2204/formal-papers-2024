module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Mercuri, "Formalising the local
   compactness of the adele ring", arXiv:2405.19270 (v1), https://arxiv.org/abs/2405.19270, DOI:
   https://doi.org/10.46298/afm.14840. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Papers.arxiv_2405_19270.InducedAbsoluteValue
public import Papers.arxiv_2405_19270.FiniteAdeleCover
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The Adele Ring of a Number Field, Local Compactness, and Mixed-Space Isomorphisms

This module formalizes Sections 4.1, 4.3, 5.3, and 6.3 of Salvatore Mercuri, *Formalising the local
compactness of the adele ring* (`arXiv:2405.19270v1`), under standard Lean axioms.

Combining `infiniteAdeleRing_locallyCompactSpace` with `finiteAdeleRing_locallyCompactSpace` and
`numberFieldFiniteAdeleRing_locallyCompactSpace` across `AdeleRing R K = InfiniteAdeleRing K ×
FiniteAdeleRing R K` proves local compactness of `NumberField.AdeleRing R K` and
`NumberField.AdeleRing (𝓞 K) K`. Extending infinite-place embeddings via `extensionEmbeddingOfComp`
yields isometric ring isomorphisms `v.Completion ≃+* ℝ` (`≃ᵢ ℝ`) for real places and
`v.Completion ≃+* ℂ` (`≃ᵢ ℂ`) for complex places, assembling into a topological ring isomorphism
`InfiniteAdeleRing K ≃+* NumberField.mixedEmbedding.mixedSpace K` compatible with
`NumberField.mixedEmbedding K`, together with rational adele ring specializations over `ℚ`.

## Main declarations

* `Papers.arxiv_2405_19270.adeleRing_locallyCompactSpace`,
  `Papers.arxiv_2405_19270.numberFieldAdeleRing_locallyCompactSpace`, and
  `Papers.arxiv_2405_19270.instLocallyCompactSpaceNumberFieldAdeleRing`: local compactness of
  `NumberField.AdeleRing R K` and `NumberField.AdeleRing (𝓞 K) K`.
* `Papers.arxiv_2405_19270.realPlaceExtension`, `Papers.arxiv_2405_19270.complexPlaceExtension`,
  `Papers.arxiv_2405_19270.infinitePlaceRealRingEquiv`,
  `Papers.arxiv_2405_19270.infinitePlaceRealIsometryEquiv`,
  `Papers.arxiv_2405_19270.infinitePlaceComplexRingEquiv`,
  `Papers.arxiv_2405_19270.infinitePlaceComplexIsometryEquiv`,
  `Papers.arxiv_2405_19270.infiniteAdeleRingEquivMixedSpace`,
  `Papers.arxiv_2405_19270.infiniteAdeleHomeomorphMixedSpace`, and
  `Papers.arxiv_2405_19270.infiniteAdeleRingEquivMixedSpace_algebraMap`: infinite-place isometric
  ring equivalences and mixed-space topological ring isomorphism.
* `Papers.arxiv_2405_19270.ratInfiniteAdeleRingEquivReal`,
  `Papers.arxiv_2405_19270.ratInfiniteAdeleHomeomorphReal`,
  `Papers.arxiv_2405_19270.ratFiniteAdeleRingEquiv`,
  `Papers.arxiv_2405_19270.ratFiniteAdeleHomeomorph`,
  `Papers.arxiv_2405_19270.ratAdeleRingEquiv`, and `Papers.arxiv_2405_19270.ratAdeleHomeomorph`:
  rational infinite, finite, and full adele ring topological ring isomorphisms.

## Source correspondence

* `sections/adelering.tex` (Sections 4.1, 4.3, Definition 4.5):
  `ratInfiniteAdeleRingEquivReal`, `ratInfiniteAdeleHomeomorphReal`, `ratFiniteAdeleRingEquiv`,
  `ratFiniteAdeleHomeomorph`, `ratAdeleRingEquiv`, `ratAdeleRingEquiv_apply`, `ratAdeleHomeomorph`.
* `sections/locallycompact.tex` (Section 5.3, Theorem 5.11): `adeleRing_locallyCompactSpace`,
  `numberFieldAdeleRing_locallyCompactSpace`, `instLocallyCompactSpaceNumberFieldAdeleRing`.
* `sections/discussion.tex` (Section 6.3):
  `realPlaceExtension`, `isometry_realPlaceExtension`, `surjective_realPlaceExtension`,
  `infinitePlaceRealRingEquiv`, `infinitePlaceRealIsometryEquiv`, `complexPlaceExtension`,
  `isometry_complexPlaceExtension`, `surjective_complexPlaceExtension`,
  `infinitePlaceComplexRingEquiv`, `infinitePlaceComplexIsometryEquiv`,
  `infiniteAdeleRingEquivMixedSpace`, `infiniteAdeleHomeomorphMixedSpace`,
  `infiniteAdeleRingEquivMixedSpace_algebraMap`.
-/

public section

namespace Papers.arxiv_2405_19270

open IsDedekindDomain NumberField Filter Topology
open scoped NumberField RestrictedProduct

section AdeleRingLocalCompactness

private noncomputable def adeleRingEquivProd (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    AdeleRing R K ≃+* InfiniteAdeleRing K × FiniteAdeleRing R K := RingEquiv.refl _

private noncomputable def adeleRingHomeomorphProd (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    AdeleRing R K ≃ₜ InfiniteAdeleRing K × FiniteAdeleRing R K := Homeomorph.refl _

/-- Local compactness of `NumberField.AdeleRing R K` for a Dedekind domain `R` with number field of
fractions `K` and finite residue fields at nonzero primes. -/
theorem adeleRing_locallyCompactSpace (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [NumberField K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] : LocallyCompactSpace (AdeleRing R K) :=
  @Prod.locallyCompactSpace (InfiniteAdeleRing K) (FiniteAdeleRing R K) _ _
    (infiniteAdeleRing_locallyCompactSpace K) (finiteAdeleRing_locallyCompactSpace R K)
/-- The adele ring `NumberField.AdeleRing (𝓞 K) K` of a number field `K` is locally compact. -/
theorem numberFieldAdeleRing_locallyCompactSpace (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (AdeleRing (𝓞 K) K) :=
  @Prod.locallyCompactSpace (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K) _ _
    (infiniteAdeleRing_locallyCompactSpace K) (numberFieldFiniteAdeleRing_locallyCompactSpace K)
/-- Scoped `LocallyCompactSpace` instance on `NumberField.AdeleRing (𝓞 K) K`. -/
scoped instance instLocallyCompactSpaceNumberFieldAdeleRing (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (AdeleRing (𝓞 K) K) := numberFieldAdeleRing_locallyCompactSpace K

end AdeleRingLocalCompactness

section MixedSpace

/-- Extension of the real embedding at a real infinite place `v` of `K` to `v.Completion →+* ℝ`. -/
noncomputable def realPlaceExtension {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) : v.Completion →+* ℝ :=
  extensionEmbeddingOfComp
    (f := (InfinitePlace.embedding_of_isReal hv).comp (WithAbs.equiv v.1).toRingHom)
    (fun x => InfinitePlace.norm_embedding_of_isReal hv x.ofAbs)
private theorem realPlaceExtension_coe_withAbs {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (x : WithAbs v.1) :
    realPlaceExtension hv (x : v.Completion) = InfinitePlace.embedding_of_isReal hv x.ofAbs := by
  simp [realPlaceExtension]
/-- On `K`, `realPlaceExtension hv` agrees with `NumberField.InfinitePlace.embedding_of_isReal`. -/
@[simp] theorem realPlaceExtension_coe {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (x : K) :
    realPlaceExtension hv (x : v.Completion) = InfinitePlace.embedding_of_isReal hv x :=
  realPlaceExtension_coe_withAbs hv (WithAbs.toAbs v.1 x)
/-- `realPlaceExtension hv : v.Completion →+* ℝ` is an isometry. -/
theorem isometry_realPlaceExtension {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) : Isometry (realPlaceExtension hv) :=
  isometry_extensionEmbeddingOfComp
    (f := (InfinitePlace.embedding_of_isReal hv).comp (WithAbs.equiv v.1).toRingHom)
    (fun x => InfinitePlace.norm_embedding_of_isReal hv x.ofAbs)
/-- `realPlaceExtension hv : v.Completion →+* ℝ` is surjective because its closed range contains the
dense image of `ℚ` in `ℝ`. -/
theorem surjective_realPlaceExtension {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) : Function.Surjective (realPlaceExtension hv) := by
  rw [← Set.range_eq_univ]
  have hsub : Set.range (Rat.cast : ℚ → ℝ) ⊆ Set.range (realPlaceExtension hv) := by
    rintro _ ⟨q, rfl⟩; exact ⟨(q : v.Completion), map_ratCast (realPlaceExtension hv) q⟩
  exact (isometry_realPlaceExtension hv).isClosedEmbedding.isClosed_range.closure_eq ▸
    (Rat.denseRange_cast.mono hsub).closure_eq
/-- `realPlaceExtension hv` agrees with `InfinitePlace.Completion.extensionEmbeddingOfIsReal`. -/
theorem realPlaceExtension_eq_extensionEmbeddingOfIsReal {K : Type*} [Field K]
    {v : InfinitePlace K} (hv : v.IsReal) (x : v.Completion) :
    realPlaceExtension hv x = InfinitePlace.Completion.extensionEmbeddingOfIsReal hv x := by
  induction x using AbsoluteValue.Completion.induction_on with
  | hp => exact isClosed_eq (isometry_realPlaceExtension hv).continuous
            (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).continuous
  | ih a => simp [realPlaceExtension_coe_withAbs]
/-- Ring isomorphism `v.Completion ≃+* ℝ` at a real infinite place `v` of `K`. -/
noncomputable def infinitePlaceRealRingEquiv {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) : v.Completion ≃+* ℝ :=
  RingEquiv.ofBijective (realPlaceExtension hv)
    ⟨(realPlaceExtension hv).injective, surjective_realPlaceExtension hv⟩
/-- Applying `infinitePlaceRealRingEquiv hv` evaluates `realPlaceExtension hv`. -/
@[simp] theorem infinitePlaceRealRingEquiv_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (x : v.Completion) :
    infinitePlaceRealRingEquiv hv x = realPlaceExtension hv x := by rfl
/-- Isometric equivalence `v.Completion ≃ᵢ ℝ` at a real infinite place `v` of `K`. -/
noncomputable def infinitePlaceRealIsometryEquiv {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) : v.Completion ≃ᵢ ℝ :=
  { (infinitePlaceRealRingEquiv hv).toEquiv with isometry_toFun := isometry_realPlaceExtension hv }
/-- Agreement between `infinitePlaceRealIsometryEquiv` and `infinitePlaceRealRingEquiv`. -/
@[simp] theorem infinitePlaceRealIsometryEquiv_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsReal) (x : v.Completion) :
    infinitePlaceRealIsometryEquiv hv x = infinitePlaceRealRingEquiv hv x := by rfl

/-- Extension of `v.embedding : K →+* ℂ` at an infinite place `v` to `v.Completion →+* ℂ`. -/
noncomputable def complexPlaceExtension {K : Type*} [Field K] (v : InfinitePlace K) :
    v.Completion →+* ℂ :=
  extensionEmbeddingOfComp (f := v.embedding.comp (WithAbs.equiv v.1).toRingHom)
    (fun x => v.norm_embedding_eq x.ofAbs)
private theorem complexPlaceExtension_coe_withAbs {K : Type*} [Field K] (v : InfinitePlace K)
    (x : WithAbs v.1) : complexPlaceExtension v (x : v.Completion) = v.embedding x.ofAbs := by
  simp [complexPlaceExtension]
/-- On `K`, `complexPlaceExtension v` agrees with `v.embedding`. -/
@[simp] theorem complexPlaceExtension_coe {K : Type*} [Field K] (v : InfinitePlace K) (x : K) :
    complexPlaceExtension v (x : v.Completion) = v.embedding x :=
  complexPlaceExtension_coe_withAbs v (WithAbs.toAbs v.1 x)
/-- `complexPlaceExtension v : v.Completion →+* ℂ` is an isometry. -/
theorem isometry_complexPlaceExtension {K : Type*} [Field K] (v : InfinitePlace K) :
    Isometry (complexPlaceExtension v) :=
  isometry_extensionEmbeddingOfComp (f := v.embedding.comp (WithAbs.equiv v.1).toRingHom)
    (fun x => v.norm_embedding_eq x.ofAbs)
/-- `complexPlaceExtension v` agrees with `InfinitePlace.Completion.extensionEmbedding v`. -/
theorem complexPlaceExtension_eq_extensionEmbedding {K : Type*} [Field K] (v : InfinitePlace K)
    (x : v.Completion) :
    complexPlaceExtension v x = InfinitePlace.Completion.extensionEmbedding v x := by
  induction x using AbsoluteValue.Completion.induction_on with
  | hp => exact isClosed_eq (isometry_complexPlaceExtension v).continuous
            (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous
  | ih a => simp [complexPlaceExtension_coe_withAbs]

private theorem ofReal_mem_range_complexPlaceExtension {K : Type*} [Field K] (v : InfinitePlace K)
    (r : ℝ) : (r : ℂ) ∈ Set.range (complexPlaceExtension v) := by
  let S : Set ℝ := Complex.ofReal ⁻¹' Set.range (complexPlaceExtension v)
  have hclosed : IsClosed S :=
    (isometry_complexPlaceExtension v).isClosedEmbedding.isClosed_range.preimage
      Complex.continuous_ofReal
  have hrat : Set.range (Rat.cast : ℚ → ℝ) ⊆ S := fun _ ⟨q, hq⟩ =>
    hq ▸ ⟨(q : v.Completion), (map_ratCast (complexPlaceExtension v) q).trans
      (Complex.ofReal_ratCast q).symm⟩
  have huniv : S = Set.univ := hclosed.closure_eq ▸ (Rat.denseRange_cast.mono hrat).closure_eq
  have hr : r ∈ S := by rw [huniv]; trivial
  exact hr

/-- At a complex infinite place `v`, `complexPlaceExtension v : v.Completion →+* ℂ` is surjective:
its closed subfield range contains `ℝ` and `Complex.I = (v.embedding x - re) / im`. -/
theorem surjective_complexPlaceExtension {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) : Function.Surjective (complexPlaceExtension v) := by
  have hnotreal := (ComplexEmbedding.isReal_iff.not).mp (InfinitePlace.isComplex_iff.mp hv)
  have hex : ∃ x : K, (v.embedding x).im ≠ 0 := by
    by_contra! hall; exact hnotreal (RingHom.ext fun x => by
      rw [ComplexEmbedding.conjugate_coe_eq, Complex.conj_eq_iff_im]; exact hall x)
  obtain ⟨x, hxim⟩ := hex
  let F : Subfield ℂ := (complexPlaceExtension v).fieldRange
  have hreal : ∀ r : ℝ, (r : ℂ) ∈ F := ofReal_mem_range_complexPlaceExtension v
  have hz : v.embedding x ∈ F := ⟨(x : v.Completion), complexPlaceExtension_coe v x⟩
  have hI_eq : (v.embedding x - ((v.embedding x).re : ℂ)) / ((v.embedding x).im : ℂ) =
      Complex.I := (div_eq_iff (Complex.ofReal_ne_zero.mpr hxim)).mpr
    (by linear_combination (Complex.re_add_im (v.embedding x)).symm)
  have hI : Complex.I ∈ F := hI_eq ▸ F.div_mem (F.sub_mem hz (hreal _)) (hreal _)
  intro w; rw [← Complex.re_add_im w]; exact F.add_mem (hreal w.re) (F.mul_mem (hreal w.im) hI)

/-- Ring isomorphism `v.Completion ≃+* ℂ` at a complex infinite place `v` of `K`. -/
noncomputable def infinitePlaceComplexRingEquiv {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) : v.Completion ≃+* ℂ :=
  RingEquiv.ofBijective (complexPlaceExtension v)
    ⟨(complexPlaceExtension v).injective, surjective_complexPlaceExtension hv⟩
/-- Applying `infinitePlaceComplexRingEquiv hv` evaluates `complexPlaceExtension v`. -/
@[simp] theorem infinitePlaceComplexRingEquiv_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (x : v.Completion) :
    infinitePlaceComplexRingEquiv hv x = complexPlaceExtension v x := by rfl
/-- Isometric equivalence `v.Completion ≃ᵢ ℂ` at a complex infinite place `v` of `K`. -/
noncomputable def infinitePlaceComplexIsometryEquiv {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) : v.Completion ≃ᵢ ℂ :=
  { (infinitePlaceComplexRingEquiv hv).toEquiv with
    isometry_toFun := isometry_complexPlaceExtension v }
/-- Agreement between `infinitePlaceComplexIsometryEquiv` and `infinitePlaceComplexRingEquiv`. -/
@[simp] theorem infinitePlaceComplexIsometryEquiv_apply {K : Type*} [Field K] {v : InfinitePlace K}
    (hv : v.IsComplex) (x : v.Completion) :
    infinitePlaceComplexIsometryEquiv hv x = infinitePlaceComplexRingEquiv hv x := by rfl

/-- Ring isomorphism between `NumberField.InfiniteAdeleRing K` and
`({w : InfinitePlace K // w.IsReal} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℂ)`. -/
noncomputable def infiniteAdeleRingEquivMixedSpace (K : Type*) [Field K] :
    InfiniteAdeleRing K ≃+*
      ({w : InfinitePlace K // w.IsReal} → ℝ) × ({w : InfinitePlace K // w.IsComplex} → ℂ) :=
  let _ : DecidablePred (fun v : InfinitePlace K => v.IsReal) := Classical.decPred _
  (RingEquiv.piEquivPiSubtypeProd (fun v : InfinitePlace K => v.IsReal)
    (fun v : InfinitePlace K => v.Completion)).trans
    (RingEquiv.prodCongr (RingEquiv.piCongrRight fun ⟨_, hv⟩ => infinitePlaceRealRingEquiv hv)
      ((RingEquiv.piCongrRight fun v => infinitePlaceComplexRingEquiv
          (InfinitePlace.not_isReal_iff_isComplex.mp v.2)).trans
        (RingEquiv.piCongrLeft (fun _ => ℂ)
          (Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex))))
/-- Evaluation of `infiniteAdeleRingEquivMixedSpace K x` on real and complex infinite places. -/
@[simp] theorem infiniteAdeleRingEquivMixedSpace_apply (K : Type*) [Field K]
    (x : InfiniteAdeleRing K) :
    infiniteAdeleRingEquivMixedSpace K x =
      (fun w : {w : InfinitePlace K // w.IsReal} => realPlaceExtension w.2 (x w.1),
        fun w : {w : InfinitePlace K // w.IsComplex} => complexPlaceExtension w.1 (x w.1)) := by rfl
/-- Homeomorphism between `NumberField.InfiniteAdeleRing K` and
`NumberField.mixedEmbedding.mixedSpace K` underlying `infiniteAdeleRingEquivMixedSpace K`. -/
noncomputable def infiniteAdeleHomeomorphMixedSpace (K : Type*) [Field K] :
    InfiniteAdeleRing K ≃ₜ mixedEmbedding.mixedSpace K :=
  let _ : DecidablePred (fun v : InfinitePlace K => v.IsReal) := Classical.decPred _
  (Homeomorph.piEquivPiSubtypeProd (fun v : InfinitePlace K => v.IsReal)
    (fun v : InfinitePlace K => v.Completion)).trans
    (Homeomorph.prodCongr
      (Homeomorph.piCongrRight fun ⟨_, hv⟩ => (infinitePlaceRealIsometryEquiv hv).toHomeomorph)
      ((Homeomorph.piCongrRight fun v => (infinitePlaceComplexIsometryEquiv
          (InfinitePlace.not_isReal_iff_isComplex.mp v.2)).toHomeomorph).trans
        (Homeomorph.piCongrLeft (Y := fun _ => ℂ)
          (Equiv.subtypeEquivRight fun _ => InfinitePlace.not_isReal_iff_isComplex))))
/-- Agreement between `infiniteAdeleHomeomorphMixedSpace` and `infiniteAdeleRingEquivMixedSpace`. -/
@[simp] theorem infiniteAdeleHomeomorphMixedSpace_apply (K : Type*) [Field K]
    (x : InfiniteAdeleRing K) :
    infiniteAdeleHomeomorphMixedSpace K x = infiniteAdeleRingEquivMixedSpace K x := by rfl
/-- Compatibility of `infiniteAdeleRingEquivMixedSpace K` with `NumberField.mixedEmbedding K`. -/
theorem infiniteAdeleRingEquivMixedSpace_algebraMap (K : Type*) [Field K] (x : K) :
    infiniteAdeleRingEquivMixedSpace K (algebraMap K (InfiniteAdeleRing K) x) =
      mixedEmbedding K x := by ext w <;> simp

end MixedSpace

section RationalAdeleRing

/-- Scoped `Fact p.1.Prime` instance for `p : Nat.Primes`, enabling `ℚ_[p]` and `ℤ_[p]` notation. -/
scoped instance instFactPrimeNatPrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- Ring isomorphism identifying `NumberField.InfiniteAdeleRing ℚ` with `ℝ`. -/
noncomputable def ratInfiniteAdeleRingEquivReal : InfiniteAdeleRing ℚ ≃+* ℝ :=
  (RingEquiv.piUnique fun v : InfinitePlace ℚ => v.Completion).trans
    (infinitePlaceRealRingEquiv Rat.isReal_infinitePlace)
/-- Evaluating `ratInfiniteAdeleRingEquivReal` at `Rat.infinitePlace`. -/
@[simp] theorem ratInfiniteAdeleRingEquivReal_apply (x : InfiniteAdeleRing ℚ) :
    ratInfiniteAdeleRingEquivReal x =
      realPlaceExtension Rat.isReal_infinitePlace (x Rat.infinitePlace) := by rfl
/-- Compatibility of `ratInfiniteAdeleRingEquivReal` with `ℚ → ℝ`. -/
theorem ratInfiniteAdeleRingEquivReal_algebraMap (q : ℚ) :
    ratInfiniteAdeleRingEquivReal (algebraMap ℚ (InfiniteAdeleRing ℚ) q) = (q : ℝ) :=
  map_ratCast (ratInfiniteAdeleRingEquivReal.toRingHom.comp (algebraMap ℚ (InfiniteAdeleRing ℚ))) q
/-- Homeomorphism identifying `NumberField.InfiniteAdeleRing ℚ` with `ℝ`. -/
noncomputable def ratInfiniteAdeleHomeomorphReal : InfiniteAdeleRing ℚ ≃ₜ ℝ :=
  (Homeomorph.piUnique fun v : InfinitePlace ℚ => v.Completion).trans
    (infinitePlaceRealIsometryEquiv Rat.isReal_infinitePlace).toHomeomorph
/-- Agreement between `ratInfiniteAdeleHomeomorphReal` and `ratInfiniteAdeleRingEquivReal`. -/
@[simp] theorem ratInfiniteAdeleHomeomorphReal_apply (x : InfiniteAdeleRing ℚ) :
    ratInfiniteAdeleHomeomorphReal x = ratInfiniteAdeleRingEquivReal x := by rfl

private noncomputable abbrev ratPrimesEquiv : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv
private noncomputable def localPadicRingEquiv (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.adicCompletion ℚ ≃+* ℚ_[ratPrimesEquiv v] :=
  (HeightOneSpectrum.adicCompletion.equiv ℚ v).trans
    ((UniformSpace.Completion.mapRingEquiv _ (Rat.HeightOneSpectrum.withValEquiv v).continuous
      (Rat.HeightOneSpectrum.withValEquiv v).symm.continuous).trans Padic.withValRingEquiv)
private noncomputable def localPadicHomeomorph (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.adicCompletion ℚ ≃ₜ ℚ_[ratPrimesEquiv v] :=
  ((HeightOneSpectrum.adicCompletion.uniformEquiv ℚ v).trans
    ((UniformSpace.Completion.mapEquiv (Rat.HeightOneSpectrum.withValEquiv v)).trans
      Padic.withValUniformEquiv)).toHomeomorph
private theorem localPadicHomeomorph_apply (v : HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletion ℚ) :
    localPadicHomeomorph v x = localPadicRingEquiv v x :=
  (congrFun (rfl : ⇑(localPadicHomeomorph v) = ⇑(Rat.HeightOneSpectrum.adicCompletion.padicEquiv v))
    x).trans (congrFun (rfl : ⇑(Rat.HeightOneSpectrum.adicCompletion.padicEquiv v) =
      ⇑(localPadicRingEquiv v)) x)
private theorem localPadicRingEquiv_mem_subring_iff (v : HeightOneSpectrum (𝓞 ℚ))
    (x : v.adicCompletion ℚ) :
    localPadicRingEquiv v x ∈ PadicInt.subring (ratPrimesEquiv v) ↔
      x ∈ v.adicCompletionIntegers ℚ := by
  have hbij := Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v
  have heq : ∀ z, localPadicRingEquiv v z = Rat.HeightOneSpectrum.adicCompletion.padicEquiv v z :=
    fun _ => rfl
  rw [heq]; refine ⟨fun hx => ?_, fun hx => hbij.mapsTo hx⟩
  obtain ⟨x', hx', hxx'⟩ := hbij.surjOn hx
  rwa [← (localPadicRingEquiv v).injective ((heq x').trans (hxx'.trans (heq x).symm))]
private noncomputable def castPadicRingEquiv {p q : Nat.Primes} (h : p = q) : ℚ_[p] ≃+* ℚ_[q] := by
  cases h; exact RingEquiv.refl _
private noncomputable def castPadicHomeomorph {p q : Nat.Primes} (h : p = q) : ℚ_[p] ≃ₜ ℚ_[q] := by
  cases h; exact Homeomorph.refl _
private theorem castPadicHomeomorph_eq {p q : Nat.Primes} (h : p = q) (x : ℚ_[p]) :
    castPadicHomeomorph h x = castPadicRingEquiv h x := by cases h; rfl
private theorem castPadicRingEquiv_mem_iff {p q : Nat.Primes} (h : p = q) (x : ℚ_[p]) :
    castPadicRingEquiv h x ∈ PadicInt.subring q ↔ x ∈ PadicInt.subring p := by cases h; rfl
private theorem castPadicRingEquiv_apply_dep {p q : Nat.Primes} (h : p = q)
    (g : (r : Nat.Primes) → ℚ_[r]) : castPadicRingEquiv h (g p) = g q := by cases h; rfl
private noncomputable def ratPrimeLocalRingEquiv (p : Nat.Primes) :
    (ratPrimesEquiv.symm p).adicCompletion ℚ ≃+* ℚ_[p] :=
  (localPadicRingEquiv (ratPrimesEquiv.symm p)).trans
    (castPadicRingEquiv (ratPrimesEquiv.apply_symm_apply p))
private noncomputable def ratPrimeLocalHomeomorph (p : Nat.Primes) :
    (ratPrimesEquiv.symm p).adicCompletion ℚ ≃ₜ ℚ_[p] :=
  (localPadicHomeomorph (ratPrimesEquiv.symm p)).trans
    (castPadicHomeomorph (ratPrimesEquiv.apply_symm_apply p))
private theorem ratPrimeLocal_mapsTo (p : Nat.Primes) :
    Set.MapsTo (ratPrimeLocalRingEquiv p).toRingHom
      ((ratPrimesEquiv.symm p).adicCompletionIntegers ℚ) (PadicInt.subring p) := fun x hx =>
  (castPadicRingEquiv_mem_iff _ _).mpr ((localPadicRingEquiv_mem_subring_iff _ x).mpr hx)
private theorem localPadic_symm_mapsTo (v : HeightOneSpectrum (𝓞 ℚ)) :
    Set.MapsTo (localPadicRingEquiv v).symm.toRingHom (PadicInt.subring (ratPrimesEquiv v))
      (v.adicCompletionIntegers ℚ) := fun _ hy =>
  (localPadicRingEquiv_mem_subring_iff v _).mp (by simpa using hy)

/-- Ring isomorphism between `IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ` and the restricted product
`Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p]` over rational primes `p`. -/
noncomputable def ratFiniteAdeleRingEquiv :
    FiniteAdeleRing (𝓞 ℚ) ℚ ≃+* Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p] :=
  let fwd := RestrictedProduct.mapAlongRingHom
    (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (fun p : Nat.Primes => ℚ_[p])
    ratPrimesEquiv.symm ratPrimesEquiv.symm.injective.tendsto_cofinite
    (fun p => (ratPrimeLocalRingEquiv p).toRingHom)
    (Filter.Eventually.of_forall ratPrimeLocal_mapsTo)
  let bwd := RestrictedProduct.mapAlongRingHom
    (fun p : Nat.Primes => ℚ_[p]) (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
    ratPrimesEquiv ratPrimesEquiv.injective.tendsto_cofinite
    (fun v => (localPadicRingEquiv v).symm.toRingHom)
    (Filter.Eventually.of_forall localPadic_symm_mapsTo)
  have hright : Function.RightInverse bwd fwd := fun y => by
    ext p; change castPadicRingEquiv (ratPrimesEquiv.apply_symm_apply p)
      (localPadicRingEquiv _ ((localPadicRingEquiv _).symm
        (y (ratPrimesEquiv (ratPrimesEquiv.symm p))))) = y p
    rw [RingEquiv.apply_symm_apply]
    exact castPadicRingEquiv_apply_dep (ratPrimesEquiv.apply_symm_apply p) y
  have hinj : Function.Injective fwd := fun x₁ x₂ hxy => by
    apply FiniteAdeleRing.ext; intro v
    have hp := (ratPrimeLocalRingEquiv (ratPrimesEquiv v)).injective
      (DFunLike.congr_fun hxy (ratPrimesEquiv v))
    change x₁ (ratPrimesEquiv.symm (ratPrimesEquiv v)) =
      x₂ (ratPrimesEquiv.symm (ratPrimesEquiv v)) at hp
    have hcongr : ∀ {u w : HeightOneSpectrum (𝓞 ℚ)}, u = w → (x₁ u = x₂ u ↔ x₁ w = x₂ w) := by
      rintro _ _ rfl; rfl
    exact (hcongr (ratPrimesEquiv.symm_apply_apply v)).mp hp
  { fwd with invFun := bwd, left_inv := fun _ => hinj (hright _), right_inv := hright }
/-- Compatibility of `ratFiniteAdeleRingEquiv` with the diagonal embedding of `ℚ` at each `p`. -/
@[simp] theorem ratFiniteAdeleRingEquiv_algebraMap (q : ℚ) (p : Nat.Primes) :
    ratFiniteAdeleRingEquiv (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q) p = (q : ℚ_[p]) :=
  map_ratCast ((RestrictedProduct.evalRingHom (fun r : Nat.Primes => ℚ_[r]) p).comp
    (ratFiniteAdeleRingEquiv.toRingHom.comp (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ)))) q

/-- Homeomorphism between `IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ` and
`Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p]`. -/
noncomputable def ratFiniteAdeleHomeomorph :
    FiniteAdeleRing (𝓞 ℚ) ℚ ≃ₜ Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p] := by
  refine { toEquiv := ratFiniteAdeleRingEquiv.toEquiv, continuous_toFun := ?_,
           continuous_invFun := ?_ }
  · refine (RestrictedProduct.mapAlong_continuous
      (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ) (fun p : Nat.Primes => ℚ_[p])
      ratPrimesEquiv.symm ratPrimesEquiv.symm.injective.tendsto_cofinite
      (fun p => ratPrimeLocalHomeomorph p) (Filter.Eventually.of_forall fun p x hx => by
        change castPadicHomeomorph _ (localPadicHomeomorph _ x) ∈ _
        rw [castPadicHomeomorph_eq, localPadicHomeomorph_apply]; exact ratPrimeLocal_mapsTo p hx)
      fun p => (ratPrimeLocalHomeomorph p).continuous).congr fun x => ?_
    ext p; change castPadicHomeomorph _ (localPadicHomeomorph _ (x (ratPrimesEquiv.symm p))) =
      castPadicRingEquiv _ (localPadicRingEquiv _ (x (ratPrimesEquiv.symm p)))
    rw [castPadicHomeomorph_eq, localPadicHomeomorph_apply]
  · refine (RestrictedProduct.mapAlong_continuous
      (fun p : Nat.Primes => ℚ_[p]) (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletion ℚ)
      ratPrimesEquiv ratPrimesEquiv.injective.tendsto_cofinite
      (fun v => (localPadicHomeomorph v).symm) (Filter.Eventually.of_forall fun v y hy => by
        have hsymm : (localPadicHomeomorph v).symm y = (localPadicRingEquiv v).symm y :=
          (localPadicRingEquiv v).injective (by
            rw [RingEquiv.apply_symm_apply, ← localPadicHomeomorph_apply,
              Homeomorph.apply_symm_apply])
        rw [hsymm]; exact localPadic_symm_mapsTo v hy)
      fun v => (localPadicHomeomorph v).symm.continuous).congr fun y => ?_
    apply FiniteAdeleRing.ext; intro v; apply (localPadicRingEquiv v).injective
    change localPadicRingEquiv v ((localPadicHomeomorph v).symm (y (ratPrimesEquiv v))) =
      localPadicRingEquiv v ((localPadicRingEquiv v).symm (y (ratPrimesEquiv v)))
    rw [← localPadicHomeomorph_apply, Homeomorph.apply_symm_apply, RingEquiv.apply_symm_apply]
/-- Pointwise agreement between `ratFiniteAdeleHomeomorph` and `ratFiniteAdeleRingEquiv`. -/
@[simp] theorem ratFiniteAdeleHomeomorph_apply (x : FiniteAdeleRing (𝓞 ℚ) ℚ) :
    ratFiniteAdeleHomeomorph x = ratFiniteAdeleRingEquiv x := by rfl

/-- Ring isomorphism `AdeleRing (𝓞 ℚ) ℚ ≃+* ℝ × Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p]`. -/
noncomputable def ratAdeleRingEquiv :
    AdeleRing (𝓞 ℚ) ℚ ≃+* ℝ × Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p] :=
  (adeleRingEquivProd (𝓞 ℚ) ℚ).trans
    (RingEquiv.prodCongr ratInfiniteAdeleRingEquivReal ratFiniteAdeleRingEquiv)
/-- Evaluating `ratAdeleRingEquiv` applies the infinite and finite rational equivalences. -/
@[simp] theorem ratAdeleRingEquiv_apply (x : AdeleRing (𝓞 ℚ) ℚ) :
    ratAdeleRingEquiv x = (ratInfiniteAdeleRingEquivReal x.1, ratFiniteAdeleRingEquiv x.2) := by rfl
/-- Homeomorphism `AdeleRing (𝓞 ℚ) ℚ ≃ₜ ℝ × Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p]`. -/
noncomputable def ratAdeleHomeomorph :
    AdeleRing (𝓞 ℚ) ℚ ≃ₜ ℝ × Πʳ p : Nat.Primes, [ℚ_[p], PadicInt.subring p] :=
  (adeleRingHomeomorphProd (𝓞 ℚ) ℚ).trans
    (Homeomorph.prodCongr ratInfiniteAdeleHomeomorphReal ratFiniteAdeleHomeomorph)
/-- Pointwise agreement between `ratAdeleHomeomorph` and `ratAdeleRingEquiv`. -/
@[simp] theorem ratAdeleHomeomorph_apply (x : AdeleRing (𝓞 ℚ) ℚ) :
    ratAdeleHomeomorph x = ratAdeleRingEquiv x := by
  exact Prod.ext rfl
    (DFunLike.ext _ _ fun _ => DFunLike.congr_fun (ratFiniteAdeleHomeomorph_apply x.2) _)

end RationalAdeleRing

section SanityCheck

private noncomputable def gaussianRatToComplex : FractionRing GaussianInt →+* ℂ :=
  IsFractionRing.lift GaussianInt.toComplex_injective
private theorem gaussianRatToComplex_algebraMap (z : GaussianInt) :
    gaussianRatToComplex (algebraMap GaussianInt (FractionRing GaussianInt) z) = z :=
  IsFractionRing.lift_algebraMap GaussianInt.toComplex_injective z
private noncomputable def gaussianRatPlace : InfinitePlace (FractionRing GaussianInt) :=
  InfinitePlace.mk gaussianRatToComplex
private theorem gaussianRatPlace_isComplex : gaussianRatPlace.IsComplex := by
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  change ¬ InfinitePlace.IsReal (InfinitePlace.mk gaussianRatToComplex)
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]; intro hconj
  have h1 := congrArg Complex.im (DFunLike.congr_fun hconj
    (algebraMap GaussianInt (FractionRing GaussianInt) Zsqrtd.sqrtd))
  simp [ComplexEmbedding.conjugate_coe_eq, gaussianRatToComplex_algebraMap,
    GaussianInt.toComplex_def] at h1; norm_num at h1

private local instance instNumberFieldGaussianRat : NumberField (FractionRing GaussianInt) := by
  have _ : CharZero (FractionRing GaussianInt) := RingHom.charZero gaussianRatToComplex
  let ι := algebraMap GaussianInt (FractionRing GaussianInt)
  let i : FractionRing GaussianInt := ι Zsqrtd.sqrtd
  have hspan : Submodule.span ℚ ({1, i} : Set (FractionRing GaussianInt)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨num, den, hden0, rfl⟩ := IsFractionRing.div_surjective (A := GaussianInt) x
    have hι_star : ι (star den) ≠ 0 :=
      (map_ne_zero_iff ι (IsFractionRing.injective GaussianInt _)).mpr
        (star_ne_zero.mpr (nonZeroDivisors.ne_zero hden0))
    let prod : GaussianInt := num * star den
    have hden_conj : ι den * ι (star den) = algebraMap ℚ (FractionRing GaussianInt) den.norm := by
      rw [← map_mul, show den * star den = (den.norm : GaussianInt) by
        ext <;> simp [Zsqrtd.norm, mul_comm], map_intCast, map_intCast]
    have hnum_conj : ι prod = (prod.re : ℚ) • (1 : FractionRing GaussianInt) +
        (prod.im : ℚ) • i := by
      rw [show prod = (prod.re : GaussianInt) + (Zsqrtd.sqrtd : GaussianInt) * (prod.im : ℤ) by
        ext <;> simp, map_add, map_mul, map_intCast, map_intCast]
      simp [i, Algebra.smul_def, mul_comm]
    rw [← mul_div_mul_right (ι num) (ι den) hι_star, ← map_mul, hden_conj, hnum_conj,
      show ((prod.re : ℚ) • (1 : FractionRing GaussianInt) + (prod.im : ℚ) • i) /
          algebraMap ℚ (FractionRing GaussianInt) den.norm =
        ((prod.re : ℚ) / den.norm) • (1 : FractionRing GaussianInt) +
        ((prod.im : ℚ) / den.norm) • i by simp only [Algebra.smul_def, map_div₀, mul_one]; ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have _ : FiniteDimensional ℚ (FractionRing GaussianInt) :=
    (Module.Finite.iff_fg.mpr ⟨{1, i}, by simpa using hspan⟩).equiv Submodule.topEquiv
  exact ⟨⟩
private theorem gaussianInt_quotient_finite (v : HeightOneSpectrum GaussianInt) :
    Finite (GaussianInt ⧸ v.asIdeal) := by
  obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let n : ℤ := a.norm; have hn_pos : 0 < n := GaussianInt.norm_pos.mpr ha0
  have hn_mem : (⟨n, 0⟩ : GaussianInt) ∈ v.asIdeal := by
    rw [show (⟨n, 0⟩ : GaussianInt) = a * star a by ext <;> simp [n, Zsqrtd.norm, mul_comm]]
    exact v.asIdeal.mul_mem_right (star a) ha_mem
  refine Finite.of_surjective
    (fun p : Fin n.natAbs × Fin n.natAbs => Ideal.Quotient.mk v.asIdeal ⟨p.1, p.2⟩) fun q => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hr1 : (z.re % n).toNat < n.natAbs := by have := Int.emod_lt_of_pos z.re hn_pos; omega
  have hr2 : (z.im % n).toNat < n.natAbs := by have := Int.emod_lt_of_pos z.im hn_pos; omega
  refine ⟨(⟨(z.re % n).toNat, hr1⟩, ⟨(z.im % n).toNat, hr2⟩), Ideal.Quotient.eq.mpr ?_⟩
  rw [show (⟨(z.re % n).toNat, (z.im % n).toNat⟩ : GaussianInt) - z =
      (⟨n, 0⟩ : GaussianInt) * ⟨-(z.re / n), -(z.im / n)⟩ by
    ext <;> [simp [Int.toNat_of_nonneg (Int.emod_nonneg z.re hn_pos.ne')];
             simp [Int.toNat_of_nonneg (Int.emod_nonneg z.im hn_pos.ne')]] <;>
      [linarith [Int.mul_ediv_add_emod z.re n]; linarith [Int.mul_ediv_add_emod z.im n]]]
  exact v.asIdeal.mul_mem_right _ hn_mem
private def natPrimeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩
private theorem ratHalf_notMem_padicInt_two :
    ratFiniteAdeleRingEquiv (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (1 / 2))
      natPrimeTwo ∉ PadicInt.subring natPrimeTwo := by
  rw [ratFiniteAdeleRingEquiv_algebraMap, PadicInt.mem_subring_iff]; push Not
  have h2 : (2 : ℚ_[natPrimeTwo]) = ((natPrimeTwo : ℕ) : ℚ_[natPrimeTwo]) := rfl
  have hnorm : ‖((1 / 2 : ℚ) : ℚ_[natPrimeTwo])‖ = 2 := by
    rw [one_div, Rat.cast_inv, Rat.cast_ofNat, norm_inv, h2, Padic.norm_p]; norm_num [natPrimeTwo]
  change 1 < ‖((1 / 2 : ℚ) : ℚ_[natPrimeTwo])‖; linarith
private noncomputable example :
    LocallyCompactSpace (AdeleRing (𝓞 ℚ) ℚ) ∧
      LocallyCompactSpace (AdeleRing (𝓞 (FractionRing GaussianInt)) (FractionRing GaussianInt)) ∧
      LocallyCompactSpace (AdeleRing GaussianInt (FractionRing GaussianInt)) ∧
      (ratAdeleRingEquiv (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (1 / 2))).1 = (1 / 2 : ℝ) ∧
      ratFiniteAdeleRingEquiv (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) (1 / 2))
        natPrimeTwo ∉ PadicInt.subring natPrimeTwo ∧
      gaussianRatPlace.IsComplex ∧
      ‖infinitePlaceComplexIsometryEquiv gaussianRatPlace_isComplex
        ((algebraMap GaussianInt (FractionRing GaussianInt) ⟨3, 4⟩ :
          FractionRing GaussianInt) : gaussianRatPlace.Completion)‖ = 5 := by
  let _ : ∀ v : HeightOneSpectrum GaussianInt, Finite (GaussianInt ⧸ v.asIdeal) :=
    gaussianInt_quotient_finite
  refine ⟨numberFieldAdeleRing_locallyCompactSpace ℚ,
    numberFieldAdeleRing_locallyCompactSpace (FractionRing GaussianInt),
    adeleRing_locallyCompactSpace GaussianInt (FractionRing GaussianInt), ?_,
    ratHalf_notMem_padicInt_two, gaussianRatPlace_isComplex, ?_⟩
  · rw [ratAdeleRingEquiv_apply]
    simp
  · rw [infinitePlaceComplexIsometryEquiv_apply, infinitePlaceComplexRingEquiv_apply,
      complexPlaceExtension_coe, InfinitePlace.norm_embedding_eq]
    change ‖gaussianRatToComplex (algebraMap GaussianInt (FractionRing GaussianInt) ⟨3, 4⟩)‖ = 5
    rw [gaussianRatToComplex_algebraMap, GaussianInt.toComplex_def']
    have hsq : Complex.normSq (((3 : ℤ) : ℂ) + ((4 : ℤ) : ℂ) * Complex.I) = 25 := by
      simp [Complex.normSq]; norm_num
    rw [Complex.norm_def, hsq, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end SanityCheck
end Papers.arxiv_2405_19270
end
