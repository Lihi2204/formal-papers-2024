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

public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Papers.arxiv_2405_19270.FinsetAdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Open Cover by Finite `S`-Adele Rings and Local Compactness of the Finite Adele Ring

This module formalizes Section 5.2.3 ("Using the finite `S`-adele rings to cover the finite adele
ring") of Salvatore Mercuri, *Formalising the local compactness of the adele ring*
(`arXiv:2405.19270v1`).

Embedding each finite `S`-adele ring `FinsetAdeleRing R K S` into
`IsDedekindDomain.FiniteAdeleRing R K` via `ι(S)` gives an open topological embedding whose image
is the subalgebra `sIntegralAdeles` of `S`-integral finite adeles. Every finite adele `x` belongs
to the image of `ι(FinsetAdeleRing.support x)`, pushing locally compact neighbourhoods from
`FinsetAdeleRing R K (FinsetAdeleRing.support x)` forward to `FiniteAdeleRing R K`.

## Main declarations

* `Papers.arxiv_2405_19270.FinsetAdeleRing.toFiniteAdeleRing` and
  `Papers.arxiv_2405_19270.FinsetAdeleRing.algebraMap_injective`: canonical injective algebra
  embedding `ι(S) : FinsetAdeleRing R K S →+* FiniteAdeleRing R K`.
* `Papers.arxiv_2405_19270.FinsetAdeleRing.support`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.ofFiniteAdeleSupport`, and
  `Papers.arxiv_2405_19270.FinsetAdeleRing.algebraMap_ofFiniteAdeleSupport`: finite non-integral
  support `S_x` of a finite adele `x` and lift into `FinsetAdeleRing R K S_x`.
* `Papers.arxiv_2405_19270.FinsetAdeleRing.algebraMap_image_mem_nhds`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.mem_nhds_comap_algebraMap`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.algebraMap_inducing`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.algebraMap_range_mem_nhds`,
  `Papers.arxiv_2405_19270.FinsetAdeleRing.algebraMap_isOpenEmbedding`, and
  `Papers.arxiv_2405_19270.FinsetAdeleRing.homeomorphSIntegralAdeles`: open-embedding and
  neighbourhood-preservation properties of `ι(S)`.
* `Papers.arxiv_2405_19270.finiteAdeleRing_locallyCompactSpace` and
  `Papers.arxiv_2405_19270.numberFieldFiniteAdeleRing_locallyCompactSpace`: local compactness of
  `IsDedekindDomain.FiniteAdeleRing R K` and its number-field specialization proved via the open
  cover by `FinsetAdeleRing R K S`.

## Source correspondence

* Theorem 5.9 (Section 5.2.3): `FinsetAdeleRing.algebraMap_injective`,
  `FinsetAdeleRing.algebraMap_image_mem_nhds`, `FinsetAdeleRing.mem_nhds_comap_algebraMap`,
  `FinsetAdeleRing.algebraMap_inducing`, `FinsetAdeleRing.algebraMap_isOpenEmbedding`,
  `finiteAdeleRing_locallyCompactSpace`, and `numberFieldFiniteAdeleRing_locallyCompactSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19270

open IsDedekindDomain Filter Topology
open scoped NumberField RestrictedProduct Valued WithZero

section FiniteAdeleCover

/-- The canonical ring homomorphism `ι(S) : FinsetAdeleRing R K S →+* FiniteAdeleRing R K`. -/
noncomputable def FinsetAdeleRing.toFiniteAdeleRing
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    FinsetAdeleRing R K S →+* FiniteAdeleRing R K where
  toFun x := ⟨x.1, Filter.eventually_cofinite.mpr
    (S.finite_toSet.subset fun v hv ↦ not_imp_comm.mp (x.2 v) hv)⟩
  map_one' := by apply FiniteAdeleRing.ext; intro v; rfl
  map_mul' _ _ := by apply FiniteAdeleRing.ext; intro v; rfl
  map_zero' := by apply FiniteAdeleRing.ext; intro v; rfl
  map_add' _ _ := by apply FiniteAdeleRing.ext; intro v; rfl

noncomputable instance (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Algebra (FinsetAdeleRing R K S) (FiniteAdeleRing R K) :=
  (FinsetAdeleRing.toFiniteAdeleRing R K S).toAlgebra

instance (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    IsScalarTower R (FinsetAdeleRing R K S) (FiniteAdeleRing R K) :=
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    apply FiniteAdeleRing.ext
    intro v
    rfl

local notation "ι(" S ")" => algebraMap (FinsetAdeleRing _ _ S) (FiniteAdeleRing _ _)

/-- Evaluation of `FinsetAdeleRing.toFiniteAdeleRing R K S x` at a finite place `v`. -/
@[simp]
theorem FinsetAdeleRing.toFiniteAdeleRing_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    FinsetAdeleRing.toFiniteAdeleRing R K S x v = x v :=
  rfl

/-- Evaluation of `algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K) x` at `v`. -/
@[simp]
theorem FinsetAdeleRing.algebraMap_finiteAdeleRing_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) (v : HeightOneSpectrum R) :
    algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K) x v = x v :=
  rfl

/-- The canonical embedding `ι(S) : FinsetAdeleRing R K S → FiniteAdeleRing R K` is injective. -/
theorem FinsetAdeleRing.algebraMap_injective
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Function.Injective (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K)) := by
  intro x y hxy
  apply FinsetAdeleRing.ext
  intro v
  exact DFunLike.congr_fun hxy v

/-- The finite set of places `S_x` at which a finite adele `x` fails to be integral. -/
noncomputable def FinsetAdeleRing.support
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : FiniteAdeleRing R K) :
    Finset (HeightOneSpectrum R) :=
  (FiniteAdeleRing.finite_valued_one_lt x).toFinset

/-- A place `v` lies in `FinsetAdeleRing.support x` if and only if `x v ∉ 𝒪_v`. -/
@[simp]
theorem FinsetAdeleRing.mem_support_iff
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    v ∈ FinsetAdeleRing.support x ↔ x v ∉ v.adicCompletionIntegers K := by
  rw [FinsetAdeleRing.support, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    HeightOneSpectrum.notMem_adicCompletionIntegers]

/-- Viewing a finite adele `x` as an element of the finite `S_x`-adele ring for its support
`S_x = FinsetAdeleRing.support x`. -/
noncomputable def FinsetAdeleRing.ofFiniteAdeleSupport
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : FiniteAdeleRing R K) :
    FinsetAdeleRing R K (FinsetAdeleRing.support x) :=
  ⟨fun v ↦ x v, fun v hv ↦ by
    rw [FinsetAdeleRing.mem_support_iff, not_not] at hv
    exact hv⟩

/-- Evaluation of `FinsetAdeleRing.ofFiniteAdeleSupport x` at a finite place `v`. -/
@[simp]
theorem FinsetAdeleRing.ofFiniteAdeleSupport_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : FiniteAdeleRing R K) (v : HeightOneSpectrum R) :
    FinsetAdeleRing.ofFiniteAdeleSupport x v = x v :=
  rfl

/-- Mapping `FinsetAdeleRing.ofFiniteAdeleSupport x` back into `FiniteAdeleRing R K` recovers
`x`. -/
@[simp]
theorem FinsetAdeleRing.algebraMap_ofFiniteAdeleSupport
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (x : FiniteAdeleRing R K) :
    algebraMap (FinsetAdeleRing R K (FinsetAdeleRing.support x)) (FiniteAdeleRing R K)
        (FinsetAdeleRing.ofFiniteAdeleSupport x) = x := by
  apply FiniteAdeleRing.ext
  intro v
  rfl

private noncomputable def finsetAdelePrincipalHomeomorph
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    FinsetAdeleRing R K S ≃ₜ
      Πʳ v : HeightOneSpectrum R,
        [v.adicCompletion K, (v.adicCompletionIntegers K : Set (v.adicCompletion K))]_[
          Filter.principal (S : Set (HeightOneSpectrum R))ᶜ] where
  toFun x := ⟨x.1, Filter.eventually_principal.mpr fun v hv ↦ x.2 v hv⟩
  invFun y := ⟨y.1, fun v hv ↦ Filter.eventually_principal.mp y.2 v hv⟩
  left_inv x := by apply FinsetAdeleRing.ext; intro v; rfl
  right_inv y := by ext v; rfl
  continuous_toFun :=
    RestrictedProduct.continuous_rng_of_principal.mpr (FinsetAdeleRing.continuous_coe S)
  continuous_invFun := continuous_induced_rng.mpr RestrictedProduct.continuous_coe

/-- The range of `ι(S) : FinsetAdeleRing R K S → FiniteAdeleRing R K` is the subalgebra of
`S`-integral finite adeles. -/
@[simp]
theorem FinsetAdeleRing.range_algebraMap
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Set.range (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K)) =
      (FiniteAdeleRing.sIntegralAdeles R K (S : Set (HeightOneSpectrum R)) :
        Set (FiniteAdeleRing R K)) := by
  ext a
  simp only [Set.mem_range, SetLike.mem_coe, FiniteAdeleRing.mem_sIntegralAdeles]
  refine ⟨?_, fun ha ↦ ⟨⟨fun v ↦ a v, ha⟩, by apply FiniteAdeleRing.ext; intro v; rfl⟩⟩
  rintro ⟨x, rfl⟩ v hv
  exact x.2 v hv

/-- The canonical embedding `ι(S) : FinsetAdeleRing R K S → FiniteAdeleRing R K` is an open
topological embedding. -/
theorem FinsetAdeleRing.algebraMap_isOpenEmbedding
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Topology.IsOpenEmbedding
      (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K)) := by
  have hT : (Filter.cofinite : Filter (HeightOneSpectrum R)) ≤
      Filter.principal (S : Set (HeightOneSpectrum R))ᶜ :=
    Filter.le_principal_iff.mpr S.finite_toSet.compl_mem_cofinite
  have hopen : ∀ v : HeightOneSpectrum R,
      IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    fun _ ↦ Valued.isOpen_valuationSubring _
  have hinc : Topology.IsOpenEmbedding
      (RestrictedProduct.inclusion
        (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
        (fun v ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))) hT) :=
    RestrictedProduct.isOpenEmbedding_inclusion_principal hopen hT
  have heq : ⇑(algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K)) =
      RestrictedProduct.inclusion
        (fun v : HeightOneSpectrum R ↦ v.adicCompletion K)
        (fun v ↦ (v.adicCompletionIntegers K : Set (v.adicCompletion K))) hT ∘
        finsetAdelePrincipalHomeomorph R K S := by
    ext x v
    rfl
  rw [heq]
  exact hinc.comp (finsetAdelePrincipalHomeomorph R K S).isOpenEmbedding

/-- The image under `ι(S)` of any neighbourhood of `x` in `FinsetAdeleRing R K S` is a
neighbourhood of `ι(S) x` in `FiniteAdeleRing R K`. -/
theorem FinsetAdeleRing.algebraMap_image_mem_nhds
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) {U : Set (FinsetAdeleRing R K S)} (h : U ∈ nhds x) :
    algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K) '' U ∈
      nhds (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K) x) :=
  (FinsetAdeleRing.algebraMap_isOpenEmbedding R K S).isOpenMap.image_mem_nhds h

/-- Every set in the comap along `ι(S)` of the neighbourhood filter at `ι(S) x` is a neighbourhood
of `x` in `FinsetAdeleRing R K S`. -/
theorem FinsetAdeleRing.mem_nhds_comap_algebraMap
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) {U : Set (FinsetAdeleRing R K S)}
    (h : U ∈ Filter.comap (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K))
      (nhds (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K) x))) :
    U ∈ nhds x := by
  rw [(FinsetAdeleRing.algebraMap_isOpenEmbedding R K S).isInducing.nhds_eq_comap]
  exact h

/-- The canonical embedding `ι(S) : FinsetAdeleRing R K S → FiniteAdeleRing R K` is a topological
inducing map, proved via neighbourhood images and preimages as in Section 5.2.3, so the
`FiniteAdeleRing`-subspace topology on `FinsetAdeleRing R K S` agrees with its
`ProdAdicCompletions`-subspace topology. -/
theorem FinsetAdeleRing.algebraMap_inducing
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    Topology.IsInducing
      (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K)) := by
  refine isInducing_iff_nhds.mpr fun x ↦ Filter.ext fun U ↦
    ⟨fun hU ↦ ⟨ι(S) '' U, FinsetAdeleRing.algebraMap_image_mem_nhds x hU, ?_⟩,
      FinsetAdeleRing.mem_nhds_comap_algebraMap x⟩
  rw [(FinsetAdeleRing.algebraMap_injective R K S).preimage_image]

/-- The range of `ι(S) : FinsetAdeleRing R K S → FiniteAdeleRing R K` is a neighbourhood of
`ι(S) x` in `FiniteAdeleRing R K`. -/
theorem FinsetAdeleRing.algebraMap_range_mem_nhds
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {S : Finset (HeightOneSpectrum R)}
    (x : FinsetAdeleRing R K S) :
    Set.range (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K)) ∈
      nhds (algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K) x) :=
  (FinsetAdeleRing.algebraMap_isOpenEmbedding R K S).isOpen_range.mem_nhds
    (Set.mem_range_self x)

/-- Homeomorphism identifying `FinsetAdeleRing R K S` with the `S`-integral finite adeles
`IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles R K S`. -/
noncomputable def FinsetAdeleRing.homeomorphSIntegralAdeles
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R)) :
    FinsetAdeleRing R K S ≃ₜ
      FiniteAdeleRing.sIntegralAdeles R K (S : Set (HeightOneSpectrum R)) :=
  (FinsetAdeleRing.algebraMap_isOpenEmbedding R K S).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (FinsetAdeleRing.range_algebraMap R K S))

/-- Coercion of `FinsetAdeleRing.homeomorphSIntegralAdeles R K S x` to `FiniteAdeleRing R K`. -/
@[simp]
theorem FinsetAdeleRing.homeomorphSIntegralAdeles_apply_coe
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : FinsetAdeleRing R K S) :
    (FinsetAdeleRing.homeomorphSIntegralAdeles R K S x : FiniteAdeleRing R K) =
      algebraMap (FinsetAdeleRing R K S) (FiniteAdeleRing R K) x :=
  rfl

/-- Evaluation of the inverse of `FinsetAdeleRing.homeomorphSIntegralAdeles R K S` at `v`. -/
@[simp]
theorem FinsetAdeleRing.homeomorphSIntegralAdeles_symm_apply
    {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (y : FiniteAdeleRing.sIntegralAdeles R K (S : Set (HeightOneSpectrum R)))
    (v : HeightOneSpectrum R) :
    ((FinsetAdeleRing.homeomorphSIntegralAdeles R K S).symm y) v =
      (y : FiniteAdeleRing R K) v := by
  have h := congrArg Subtype.val
    ((FinsetAdeleRing.homeomorphSIntegralAdeles R K S).apply_symm_apply y)
  rw [FinsetAdeleRing.homeomorphSIntegralAdeles_apply_coe] at h
  exact DFunLike.congr_fun h v

/-- When every residue field `R ⧸ v` is finite, `IsDedekindDomain.FiniteAdeleRing R K` is locally
compact, proved by covering `FiniteAdeleRing R K` with the open locally compact subspaces
`FinsetAdeleRing R K (FinsetAdeleRing.support x)`. -/
theorem finiteAdeleRing_locallyCompactSpace
    (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    LocallyCompactSpace (FiniteAdeleRing R K) := by
  refine LocallyCompactSpace.mk fun x N hN ↦ ?_
  let S := FinsetAdeleRing.support x
  have hind := FinsetAdeleRing.algebraMap_inducing R K S
  have hcomap : N ∈ nhds (ι(S) (FinsetAdeleRing.ofFiniteAdeleSupport x)) := by
    rw [FinsetAdeleRing.algebraMap_ofFiniteAdeleSupport]
    exact hN
  obtain ⟨M, hM_nhds, hM_sub, hM_comp⟩ :=
    (FinsetAdeleRing.locallyCompactSpace R K S).local_compact_nhds
      (FinsetAdeleRing.ofFiniteAdeleSupport x) _
      (hind.nhds_eq_comap (FinsetAdeleRing.ofFiniteAdeleSupport x) ▸
        Filter.preimage_mem_comap hcomap)
  refine ⟨ι(S) '' M, ?_, Set.image_subset_iff.2 hM_sub, hind.isCompact_iff.1 hM_comp⟩
  have hrange := FinsetAdeleRing.algebraMap_range_mem_nhds
    (FinsetAdeleRing.ofFiniteAdeleSupport x)
  have hmap := hind.map_nhds_of_mem (FinsetAdeleRing.ofFiniteAdeleSupport x) hrange
  rw [FinsetAdeleRing.algebraMap_ofFiniteAdeleSupport] at hmap
  exact hmap ▸ Filter.image_mem_map hM_nhds

/-- The finite adele ring `IsDedekindDomain.FiniteAdeleRing (𝓞 K) K` of a number field `K` is
locally compact. -/
theorem numberFieldFiniteAdeleRing_locallyCompactSpace
    (K : Type*) [Field K] [NumberField K] :
    LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K) := by
  have : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact finiteAdeleRing_locallyCompactSpace (𝓞 K) K

end FiniteAdeleCover

section SanityCheck

private theorem int_quotient_finite (v : HeightOneSpectrum ℤ) :
    Finite (ℤ ⧸ v.asIdeal) := by
  obtain ⟨n, hn_mem, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let f : Fin n.natAbs → ℤ ⧸ v.asIdeal :=
    fun k ↦ Ideal.Quotient.mk v.asIdeal (k : ℤ)
  refine Finite.of_surjective f fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hr_nn : 0 ≤ z % n := Int.emod_nonneg z hn0
  have hr_lt : (z % n).toNat < n.natAbs := by
    have hlt := Int.emod_lt z hn0
    omega
  refine ⟨⟨(z % n).toNat, hr_lt⟩, ?_⟩
  change Ideal.Quotient.mk v.asIdeal ((z % n).toNat : ℤ) = Ideal.Quotient.mk v.asIdeal z
  apply Ideal.Quotient.eq.mpr
  have hsub : ((z % n).toNat : ℤ) - z = n * -(z / n) := by
    rw [Int.toNat_of_nonneg hr_nn]
    linarith [Int.mul_ediv_add_emod z n]
  rw [hsub]
  exact v.asIdeal.mul_mem_right _ hn_mem

private def intPrimeTwo : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(2 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    decide

private noncomputable def ratHalfAtTwo : FiniteAdeleRing ℤ ℚ :=
  FiniteAdeleRing.ofAdicCompletion ℚ intPrimeTwo
    (algebraMap ℚ (intPrimeTwo.adicCompletion ℚ) (1 / 2))

private theorem intPrimeTwo_mem_support_ratHalfAtTwo :
    intPrimeTwo ∈ FinsetAdeleRing.support ratHalfAtTwo := by
  classical
  rw [FinsetAdeleRing.mem_support_iff, HeightOneSpectrum.notMem_adicCompletionIntegers]
  change 1 < Valued.v (RestrictedProduct.mulSingle
    (fun w : HeightOneSpectrum ℤ ↦ w.adicCompletionIntegers ℚ) intPrimeTwo
    (algebraMap ℚ (intPrimeTwo.adicCompletion ℚ) (1 / 2)) intPrimeTwo)
  rw [RestrictedProduct.mulSingle_eq_same, map_div₀, map_one, map_ofNat, map_div₀, map_one]
  have h2eq : (2 : intPrimeTwo.adicCompletion ℚ) =
      algebraMap ℤ (intPrimeTwo.adicCompletion ℚ) 2 := by
    simp
  rw [h2eq, HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
  have hv2 : intPrimeTwo.valuation ℚ (algebraMap ℤ ℚ 2) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap]
    exact intPrimeTwo.intValuation_singleton (r := (2 : ℤ)) (by decide) rfl
  change 1 < (1 : ℤᵐ⁰) / intPrimeTwo.valuation ℚ (algebraMap ℤ ℚ 2)
  rw [hv2, one_div, ← WithZero.exp_neg, neg_neg]
  exact WithZero.one_lt_exp_iff.mpr (by omega)

private theorem ratHalfAtTwo_notMem_empty_finsetAdele :
    ¬ IsFinsetAdele (R := ℤ) (K := ℚ) ∅ (fun v ↦ ratHalfAtTwo v) := by
  intro h
  have hmem := h intPrimeTwo (Finset.notMem_empty _)
  exact (FinsetAdeleRing.mem_support_iff ratHalfAtTwo intPrimeTwo).mp
    intPrimeTwo_mem_support_ratHalfAtTwo hmem

private theorem gaussianInt_quotient_finite (v : HeightOneSpectrum GaussianInt) :
    Finite (GaussianInt ⧸ v.asIdeal) := by
  obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let n : ℤ := a.norm
  have hn_pos : 0 < n := GaussianInt.norm_pos.mpr ha0
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hn_eq : (⟨n, 0⟩ : GaussianInt) = a * star a := by
    ext <;> simp [n, Zsqrtd.norm, mul_comm]
  have hn_mem : (⟨n, 0⟩ : GaussianInt) ∈ v.asIdeal := by
    rw [hn_eq]
    exact v.asIdeal.mul_mem_right (star a) ha_mem
  let f : Fin n.natAbs × Fin n.natAbs → GaussianInt ⧸ v.asIdeal :=
    fun p ↦ Ideal.Quotient.mk v.asIdeal ⟨(p.1 : ℤ), (p.2 : ℤ)⟩
  refine Finite.of_surjective f fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hr1_nn : 0 ≤ z.re % n := Int.emod_nonneg z.re hn0
  have hr2_nn : 0 ≤ z.im % n := Int.emod_nonneg z.im hn0
  have hr1_lt : (z.re % n).toNat < n.natAbs := by
    have hlt := Int.emod_lt_of_pos z.re hn_pos
    omega
  have hr2_lt : (z.im % n).toNat < n.natAbs := by
    have hlt := Int.emod_lt_of_pos z.im hn_pos
    omega
  let x : GaussianInt := ⟨(z.re % n).toNat, (z.im % n).toNat⟩
  let y : GaussianInt := ⟨-(z.re / n), -(z.im / n)⟩
  refine ⟨(⟨(z.re % n).toNat, hr1_lt⟩, ⟨(z.im % n).toNat, hr2_lt⟩), ?_⟩
  change Ideal.Quotient.mk v.asIdeal x = Ideal.Quotient.mk v.asIdeal z
  apply Ideal.Quotient.eq.mpr
  have hre : ((z.re % n).toNat : ℤ) = z.re % n := Int.toNat_of_nonneg hr1_nn
  have him : ((z.im % n).toNat : ℤ) = z.im % n := Int.toNat_of_nonneg hr2_nn
  have hsub : x - z = (⟨n, 0⟩ : GaussianInt) * y := by
    ext
    · change ((z.re % n).toNat : ℤ) - z.re = n * -(z.re / n) + (-1) * 0 * -(z.im / n)
      rw [hre]
      linarith [Int.mul_ediv_add_emod z.re n]
    · change ((z.im % n).toNat : ℤ) - z.im = n * -(z.im / n) + 0 * -(z.re / n)
      rw [him]
      linarith [Int.mul_ediv_add_emod z.im n]
  rw [hsub]
  exact v.asIdeal.mul_mem_right _ hn_mem

private theorem irreducible_gaussianInt_one_add_i :
    Irreducible (⟨1, 1⟩ : GaussianInt) := by
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro hu
    have hnorm := Zsqrtd.norm_eq_one_iff.mpr hu
    simp [Zsqrtd.norm] at hnorm
  · have hnorm : (⟨1, 1⟩ : GaussianInt).norm = (a * b).norm := congrArg Zsqrtd.norm hab
    rw [Zsqrtd.norm_mul] at hnorm
    have ha_nn : 0 ≤ a.norm := GaussianInt.norm_nonneg a
    have hb_nn : 0 ≤ b.norm := GaussianInt.norm_nonneg b
    have h2 : a.norm.natAbs * b.norm.natAbs = 2 := by
      have h11 : (⟨1, 1⟩ : GaussianInt).norm = 2 := by simp [Zsqrtd.norm]
      have hmul : (a.norm.natAbs : ℤ) * (b.norm.natAbs : ℤ) = 2 := by
        rw [Int.natAbs_of_nonneg ha_nn, Int.natAbs_of_nonneg hb_nn]
        exact hnorm.symm.trans h11
      exact_mod_cast hmul
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two a.norm.natAbs ⟨b.norm.natAbs, h2.symm⟩
      with ha1 | ha2
    · left
      exact Zsqrtd.norm_eq_one_iff.mp (by rw [← Int.natAbs_of_nonneg ha_nn, ha1]; rfl)
    · right
      have hb1 : b.norm.natAbs = 1 := by
        rw [ha2] at h2
        omega
      exact Zsqrtd.norm_eq_one_iff.mp (by rw [← Int.natAbs_of_nonneg hb_nn, hb1]; rfl)

private def gaussianIntPrimeOnePlusI : HeightOneSpectrum GaussianInt where
  asIdeal := Ideal.span {(⟨1, 1⟩ : GaussianInt)}
  isPrime := (Ideal.span_singleton_prime (by decide : (⟨1, 1⟩ : GaussianInt) ≠ 0)).mpr
    (irreducible_iff_prime.mp irreducible_gaussianInt_one_add_i)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    decide

private theorem int_finiteAdeleRing_locallyCompactSpace :
    LocallyCompactSpace (FiniteAdeleRing ℤ ℚ) := by
  have : ∀ v : HeightOneSpectrum ℤ, Finite (ℤ ⧸ v.asIdeal) := int_quotient_finite
  exact finiteAdeleRing_locallyCompactSpace ℤ ℚ

private theorem gaussianInt_finiteAdeleRing_locallyCompactSpace :
    LocallyCompactSpace (FiniteAdeleRing GaussianInt (FractionRing GaussianInt)) := by
  have : ∀ v : HeightOneSpectrum GaussianInt, Finite (GaussianInt ⧸ v.asIdeal) :=
    gaussianInt_quotient_finite
  exact finiteAdeleRing_locallyCompactSpace GaussianInt (FractionRing GaussianInt)

private noncomputable example :
    LocallyCompactSpace (FinsetAdeleRing (𝓞 ℚ) ℚ ∅) ∧
      LocallyCompactSpace (FiniteAdeleRing (𝓞 ℚ) ℚ) ∧
      LocallyCompactSpace (FiniteAdeleRing ℤ ℚ) ∧
      LocallyCompactSpace (FiniteAdeleRing GaussianInt (FractionRing GaussianInt)) ∧
      intPrimeTwo ∈ FinsetAdeleRing.support ratHalfAtTwo ∧
      ¬ IsFinsetAdele (R := ℤ) (K := ℚ) ∅ (fun v ↦ ratHalfAtTwo v) ∧
      algebraMap _ (FiniteAdeleRing ℤ ℚ)
        (FinsetAdeleRing.ofFiniteAdeleSupport ratHalfAtTwo) = ratHalfAtTwo ∧
      LocallyCompactSpace
        (FinsetAdeleRing GaussianInt (FractionRing GaussianInt) {gaussianIntPrimeOnePlusI}) :=
  ⟨FinsetAdeleRing.numberField_locallyCompactSpace ℚ ∅,
    numberFieldFiniteAdeleRing_locallyCompactSpace ℚ,
    int_finiteAdeleRing_locallyCompactSpace,
    gaussianInt_finiteAdeleRing_locallyCompactSpace,
    intPrimeTwo_mem_support_ratHalfAtTwo,
    ratHalfAtTwo_notMem_empty_finsetAdele,
    FinsetAdeleRing.algebraMap_ofFiniteAdeleSupport ratHalfAtTwo,
    let _ : ∀ v : HeightOneSpectrum GaussianInt, Finite (GaussianInt ⧸ v.asIdeal) :=
      gaussianInt_quotient_finite
    FinsetAdeleRing.locallyCompactSpace GaussianInt (FractionRing GaussianInt)
      {gaussianIntPrimeOnePlusI}⟩

end SanityCheck

end Papers.arxiv_2405_19270

end
