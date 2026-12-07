module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Mercuri, "Formalising the local
   compactness of the adele ring", arXiv:2405.19270 (v4), https://arxiv.org/abs/2405.19270, DOI:
   https://doi.org/10.46298/afm.14840. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Papers.arxiv_2405_19270.AdicCompletionCompact
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Neighbourhood-of-Zero Topology and Compact-Subring Proof for the Finite Adele Ring

This module formalizes Section 4.2.2 ("The finite adele ring", including Remarks 4.3 and 4.4) and
the Section 5.2.3 Remark ("simplified proof" of local compactness via `∏_v 𝒪_v`) of Salvatore
Mercuri, *Formalising the local compactness of the adele ring* (`arXiv:2405.19270v4`).

For a Dedekind domain `R` with fraction field `K`, Section 4.2.2 defines the topology on
`IsDedekindDomain.FiniteAdeleRing R K` via `SubmodulesRingBasis` from `{∏_v q 𝒪_v | 0 ≠ q ∈ R}`,
and Remark 4.4 records the refactor to `RestrictedProduct`. We prove
that `principalIdealAdeles R K` forms a `SubmodulesRingBasis` and a basis of `𝓝 0`, establishing
exact equality with the `RestrictedProduct` topology, formalize Remark 4.3,
and prove local compactness directly from the compact zero-neighbourhood `∏_v 𝒪_v`.

## Main declarations

* `Papers.arxiv_2405_19270.principalIdealAdeles`,
  `Papers.arxiv_2405_19270.mem_principalIdealAdeles_iff`,
  `Papers.arxiv_2405_19270.principalIdealAdeles_one`,
  `Papers.arxiv_2405_19270.principalIdealAdeles_le_integralAdeles`,
  `Papers.arxiv_2405_19270.principalIdealAdeles_submodulesRingBasis`,
  `Papers.arxiv_2405_19270.principalIdealAdeles_isTopologicalRing`,
  `Papers.arxiv_2405_19270.isOpen_principalIdealAdeles`,
  `Papers.arxiv_2405_19270.principalIdealAdeles_mem_nhds_zero`,
  `Papers.arxiv_2405_19270.hasBasis_nhds_zero_principalIdealAdeles`,
  `Papers.arxiv_2405_19270.hasBasis_nhds_zero_ringSmul`,
  `Papers.arxiv_2405_19270.numberFieldFiniteAdeleRing_hasBasis_nhds_zero_ringSmul`, and
  `Papers.arxiv_2405_19270.principalIdealAdeles_topology_eq`.
* `Papers.arxiv_2405_19270.maximalIdealPow_subset_integralAdeles`,
  `Papers.arxiv_2405_19270.hasBasis_nhds_zero_maximalIdealPow`,
  `Papers.arxiv_2405_19270.adicCompletionIntegers_subset_fieldSmul_of_one_le_valuation`,
  `Papers.arxiv_2405_19270.exists_principalIdealAdeles_subset_fieldSmul`,
  `Papers.arxiv_2405_19270.hasBasis_nhds_zero_fieldSmul`,
  `Papers.arxiv_2405_19270.ratHalf_fieldSmul_not_subset_integralAdeles`,
  `Papers.arxiv_2405_19270.ratHalf_fieldSmul_ne_maximalIdealPow`,
  `Papers.arxiv_2405_19270.numberFieldRatHalf_fieldSmul_not_subset_integralAdeles`, and
  `Papers.arxiv_2405_19270.numberFieldRatHalf_fieldSmul_ne_maximalIdealPow`.
* `Papers.arxiv_2405_19270.integralAdeles_isCompact_nhds_zero`,
  `Papers.arxiv_2405_19270.numberFieldIntegralAdeles_isCompact_nhds_zero`,
  `Papers.arxiv_2405_19270.finiteAdeleRing_locallyCompactSpace_of_nhds_zero`, and
  `Papers.arxiv_2405_19270.numberFieldFiniteAdeleRing_locallyCompactSpace_of_nhds_zero`.

## Source correspondence

* Definition 4.2, Remark 4.4: `principalIdealAdeles`,
  `principalIdealAdeles_submodulesRingBasis`, `hasBasis_nhds_zero_principalIdealAdeles`,
  `hasBasis_nhds_zero_ringSmul`, and `principalIdealAdeles_topology_eq`.
* Remark 4.3: `hasBasis_nhds_zero_maximalIdealPow`, `hasBasis_nhds_zero_fieldSmul`,
  `adicCompletionIntegers_subset_fieldSmul_of_one_le_valuation`, and
  `exists_principalIdealAdeles_subset_fieldSmul`.
* Section 5.2.3 Remark 5.10 (`sections/locallycompact.tex`, lines 322–325):
  `integralAdeles_isCompact_nhds_zero` and `finiteAdeleRing_locallyCompactSpace_of_nhds_zero`.

## Formalization notes

* Remark 4.3 (`sections/adelering.tex`, lines 105–106 of `arXiv:2405.19270v4`) writes that the sets
  `∏_{v ∈ S} B_{r_v}(0) × ∏_{v ∉ S} 𝒪_v` (`S` finite, `0 < r_v ∈ ℤ`) are parameterized by
  `0 ≠ q ∈ K` via `∏_v q 𝒪_v`. Every set of the first form lies in `∏_v 𝒪_v`
  (`maximalIdealPow_subset_integralAdeles`), whereas on `K = ℚ` at `q = 1 / 2` the diagonal adele
  `1 / 2` lies in `∏_v (1 / 2) 𝒪_v \ ∏_v 𝒪_v` (`ratHalf_fieldSmul_not_subset_integralAdeles`,
  `numberFieldRatHalf_fieldSmul_not_subset_integralAdeles`; hence
  `ratHalf_fieldSmul_ne_maximalIdealPow`, `numberFieldRatHalf_fieldSmul_ne_maximalIdealPow`). Both
  `{∏_v q 𝒪_v | 0 ≠ q ∈ K}` and `{∏_v q 𝒪_v | 0 ≠ q ∈ 𝒪_K}` still form bases of `𝓝 0` (lines
  107–108).
-/

public section

namespace Papers.arxiv_2405_19270

open IsDedekindDomain Filter Topology WithZero
open scoped NumberField Pointwise RestrictedProduct Valued

section PrincipalIdealBasis

private theorem algebraMap_ring_apply {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (r : R) (v : HeightOneSpectrum R) :
    algebraMap R (FiniteAdeleRing R K) r v = algebraMap R (v.adicCompletion K) r := by
  rw [IsScalarTower.algebraMap_apply R K (FiniteAdeleRing R K), FiniteAdeleRing.algebraMap_apply]
  exact (IsScalarTower.algebraMap_apply R K (v.adicCompletion K) r).symm

/-- For `q ∈ R⁰`, the `R`-submodule `∏_v q 𝒪_v` of `IsDedekindDomain.FiniteAdeleRing R K`. -/
def principalIdealAdeles (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (q : nonZeroDivisors R) :
    Submodule R (FiniteAdeleRing R K) where
  carrier := {x : FiniteAdeleRing R K | ∀ v : HeightOneSpectrum R,
    ∃ y ∈ v.adicCompletionIntegers K, x v = algebraMap R (v.adicCompletion K) q.1 * y}
  add_mem' hx₁ hx₂ v :=
    let ⟨y₁, hy₁, h₁⟩ := hx₁ v; let ⟨y₂, hy₂, h₂⟩ := hx₂ v
    ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [FiniteAdeleRing.add_apply, h₁, h₂, mul_add]⟩
  zero_mem' v := ⟨0, zero_mem _, by rw [FiniteAdeleRing.zero_apply, mul_zero]⟩
  smul_mem' r _ hx v :=
    let ⟨y, hy, hxy⟩ := hx v
    ⟨algebraMap R (v.adicCompletion K) r * y, mul_mem (v.coe_mem_adicCompletionIntegers r) hy, by
      rw [Algebra.smul_def, FiniteAdeleRing.mul_apply, algebraMap_ring_apply, hxy, mul_left_comm]⟩

/-- Membership in `principalIdealAdeles R K q` holds iff every coordinate is in `q 𝒪_v`. -/
@[simp]
theorem mem_principalIdealAdeles_iff {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {q : nonZeroDivisors R} {x : FiniteAdeleRing R K} :
    x ∈ principalIdealAdeles R K q ↔ ∀ v : HeightOneSpectrum R,
      ∃ y ∈ v.adicCompletionIntegers K, x v = algebraMap R (v.adicCompletion K) q.1 * y :=
  Iff.rfl

/-- At `q = 1`, `principalIdealAdeles R K 1` equals `(integralAdeles R K).toSubmodule`. -/
theorem principalIdealAdeles_one (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    principalIdealAdeles R K 1 = (FiniteAdeleRing.integralAdeles R K).toSubmodule := by
  ext x; simp only [mem_principalIdealAdeles_iff, Submonoid.coe_one, map_one, one_mul,
    exists_eq_right', Subalgebra.mem_toSubmodule, FiniteAdeleRing.mem_integralAdeles]

/-- Every `principalIdealAdeles R K q` (`q ∈ R⁰`) lies in the integral finite adeles `∏_v 𝒪_v`. -/
theorem principalIdealAdeles_le_integralAdeles (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (q : nonZeroDivisors R) :
    principalIdealAdeles R K q ≤ (FiniteAdeleRing.integralAdeles R K).toSubmodule := fun x hx ↦ by
  rw [Subalgebra.mem_toSubmodule, FiniteAdeleRing.mem_integralAdeles]
  exact fun v ↦ let ⟨y, hy, hxy⟩ := mem_principalIdealAdeles_iff.mp hx v
    hxy ▸ mul_mem (v.coe_mem_adicCompletionIntegers q.1) hy

/-- The family `{∏_v q 𝒪_v | q ∈ R⁰}` forms a `SubmodulesRingBasis` on `FiniteAdeleRing R K`
(Section 4.2.2, Definition 4.2). -/
theorem principalIdealAdeles_submodulesRingBasis (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    SubmodulesRingBasis (principalIdealAdeles R K) where
  inter q₁ q₂ := ⟨q₁ * q₂, fun x hx ↦ Submodule.mem_inf.mpr
    ⟨mem_principalIdealAdeles_iff.mpr fun v ↦
      let ⟨y, hy, hxy⟩ := mem_principalIdealAdeles_iff.mp hx v
      ⟨algebraMap R _ q₂.1 * y, mul_mem (v.coe_mem_adicCompletionIntegers q₂.1) hy,
        by rw [hxy, Submonoid.coe_mul, map_mul, mul_assoc]⟩,
    mem_principalIdealAdeles_iff.mpr fun v ↦
      let ⟨y, hy, hxy⟩ := mem_principalIdealAdeles_iff.mp hx v
      ⟨algebraMap R _ q₁.1 * y, mul_mem (v.coe_mem_adicCompletionIntegers q₁.1) hy,
        by rw [hxy, Submonoid.coe_mul, map_mul]; ring⟩⟩⟩
  leftMul a q := by
    obtain ⟨b, hb, hab⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles a
    refine ⟨⟨b, hb⟩ * q, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    refine mem_principalIdealAdeles_iff.mpr fun v ↦ ?_
    obtain ⟨y, hy, hxy⟩ := mem_principalIdealAdeles_iff.mp hx v
    have habv : a v * algebraMap R (v.adicCompletion K) b ∈ v.adicCompletionIntegers K := by
      have h := FiniteAdeleRing.mem_integralAdeles.mp hab v
      rwa [FiniteAdeleRing.mul_apply, algebraMap_ring_apply] at h
    refine ⟨(a v * algebraMap R _ b) * y, mul_mem habv hy, ?_⟩
    change a v * x v = algebraMap R _ q.1 * _; rw [hxy, Submonoid.coe_mul, map_mul]; ring
  mul q := ⟨q, by
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩; refine mem_principalIdealAdeles_iff.mpr fun v ↦ ?_
    obtain ⟨y₁, hy₁, h₁⟩ := mem_principalIdealAdeles_iff.mp hx₁ v
    obtain ⟨y₂, hy₂, h₂⟩ := mem_principalIdealAdeles_iff.mp hx₂ v
    exact ⟨algebraMap R _ q.1 * (y₁ * y₂),
      mul_mem (v.coe_mem_adicCompletionIntegers q.1) (mul_mem hy₁ hy₂),
      by rw [FiniteAdeleRing.mul_apply, h₁, h₂]; ring⟩⟩

/-- The `SubmodulesRingBasis` topology makes `FiniteAdeleRing R K` a topological ring. -/
theorem principalIdealAdeles_isTopologicalRing (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    @IsTopologicalRing (FiniteAdeleRing R K)
      (principalIdealAdeles_submodulesRingBasis R K).topology _ :=
  (principalIdealAdeles_submodulesRingBasis R K).toRing_subgroups_basis
    |>.toRingFilterBasis.isTopologicalRing

private theorem setOf_exists_mem_adicCompletionIntegers_mul_eq {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) {c : v.adicCompletion K} (hc : c ≠ 0) :
    {z : v.adicCompletion K | ∃ y ∈ v.adicCompletionIntegers K, z = c * y} =
      {z : v.adicCompletion K | Valued.v z ≤ Valued.v c} := by
  ext z; change (∃ y ∈ v.adicCompletionIntegers K, z = c * y) ↔ Valued.v z ≤ Valued.v c
  refine ⟨fun ⟨y, hy, hz⟩ ↦ hz ▸ (Valuation.map_mul _ _ _).trans_le
    (mul_le_of_le_one_right' ((HeightOneSpectrum.mem_adicCompletionIntegers R K v).mp hy)),
    fun hz ↦ ⟨c⁻¹ * z, ?_, (mul_inv_cancel_left₀ hc z).symm⟩⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, map_inv₀]
  exact (mul_le_mul_right hz (Valued.v c)⁻¹).trans_eq
    (inv_mul_cancel₀ ((Valuation.ne_zero_iff Valued.v).mpr hc))

private theorem isOpen_forall_mem_of_eq_outside_finset {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Finset (HeightOneSpectrum R)) (U : ∀ v : HeightOneSpectrum R, Set (v.adicCompletion K))
    (hU_open : ∀ v, IsOpen (U v))
    (hU_int : ∀ v ∉ S, U v = (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    IsOpen {x : FiniteAdeleRing R K | ∀ v, x v ∈ U v} := by
  have heq : {x : FiniteAdeleRing R K | ∀ v, x v ∈ U v} =
      (FiniteAdeleRing.sIntegralAdeles R K S : Set _) ∩
        ⋂ v ∈ S, (fun x : FiniteAdeleRing R K ↦ x v) ⁻¹' U v := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, FiniteAdeleRing.mem_sIntegralAdeles,
      Set.mem_iInter]
    change (∀ v, x v ∈ U v) ↔
      (∀ v ∉ S, x v ∈ v.adicCompletionIntegers K) ∧ ∀ v ∈ S, x v ∈ U v
    refine ⟨fun hx ↦ ⟨fun v hv ↦ ?_, fun v _ ↦ hx v⟩, fun ⟨h₁, h₂⟩ v ↦ ?_⟩
    · have hxv := hx v; rwa [hU_int v hv] at hxv
    · by_cases hv : v ∈ S <;> [exact h₂ v hv; (rw [hU_int v hv]; exact h₁ v hv)]
  exact heq ▸ (FiniteAdeleRing.isOpen_sIntegralAdeles R K _).inter
    (S.finite_toSet.isOpen_biInter fun v _ ↦ (hU_open v).preimage <| show Continuous fun x :
      Πʳ w : HeightOneSpectrum R, [w.adicCompletion K, w.adicCompletionIntegers K] ↦ x v from
      RestrictedProduct.continuous_eval v)

private theorem isOpen_fieldSmulSet {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {q : K} (hq : q ≠ 0) :
    IsOpen {x : FiniteAdeleRing R K | ∀ v : HeightOneSpectrum R,
      ∃ y ∈ v.adicCompletionIntegers K, x v = algebraMap K (v.adicCompletion K) q * y} := by
  classical
  have hfin : {v : HeightOneSpectrum R |
      Valued.v (algebraMap K (v.adicCompletion K) q) ≠ 1}.Finite :=
    (FiniteAdeleRing.isUnit_iff.mp (hq.isUnit.map (algebraMap K (FiniteAdeleRing R K)))).2
  have hqv : ∀ v : HeightOneSpectrum R, algebraMap K (v.adicCompletion K) q ≠ 0 := fun v ↦
    (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr hq
  refine isOpen_forall_mem_of_eq_outside_finset hfin.toFinset
    (fun v ↦ {z | ∃ y ∈ v.adicCompletionIntegers K, z = algebraMap K (v.adicCompletion K) q * y})
    (fun v ↦ ?_) (fun v hv ↦ ?_)
  · rw [setOf_exists_mem_adicCompletionIntegers_mul_eq v (hqv v)]
    exact v.isOpen_setOf_valued_le ((Valuation.ne_zero_iff Valued.v).mpr (hqv v))
  · have hv1 := not_ne_iff.mp fun hne ↦ hv (hfin.mem_toFinset.mpr hne)
    rw [setOf_exists_mem_adicCompletionIntegers_mul_eq v (hqv v), hv1]
    ext z; exact (HeightOneSpectrum.mem_adicCompletionIntegers R K v).symm

/-- Each submodule `principalIdealAdeles R K q` (`q ∈ R⁰`) is open in `FiniteAdeleRing R K`. -/
theorem isOpen_principalIdealAdeles (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (q : nonZeroDivisors R) :
    IsOpen (principalIdealAdeles R K q : Set (FiniteAdeleRing R K)) := by
  convert isOpen_fieldSmulSet (R := R)
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero q.2)) using 1
  ext x
  simp only [SetLike.mem_coe, mem_principalIdealAdeles_iff, ← IsScalarTower.algebraMap_apply R K]
  rfl

/-- Each submodule `principalIdealAdeles R K q` (`q ∈ R⁰`) belongs to `𝓝 0`. -/
theorem principalIdealAdeles_mem_nhds_zero (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (q : nonZeroDivisors R) :
    (principalIdealAdeles R K q : Set (FiniteAdeleRing R K)) ∈ 𝓝 (0 : FiniteAdeleRing R K) :=
  (isOpen_principalIdealAdeles R K q).mem_nhds (zero_mem _)

/-- The submodules `{∏_v q 𝒪_v | q ∈ R⁰}` form a basis of `𝓝 (0 : FiniteAdeleRing R K)`. -/
theorem hasBasis_nhds_zero_principalIdealAdeles (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Filter.HasBasis (𝓝 (0 : FiniteAdeleRing R K)) (fun _ : nonZeroDivisors R ↦ True)
      (fun q ↦ (principalIdealAdeles R K q : Set (FiniteAdeleRing R K))) := by
  classical
  rw [Filter.hasBasis_iff]
  refine fun U ↦ ⟨fun hU ↦ ?_, fun ⟨q, _, hqU⟩ ↦
    Filter.mem_of_superset (principalIdealAdeles_mem_nhds_zero R K q) hqU⟩
  obtain ⟨I, n, hIn⟩ := FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hU
  choose qv hqv_mem hqv_ne using
    fun v ↦ Submodule.exists_mem_ne_zero_of_ne_bot (pow_ne_zero (n v) v.ne_bot)
  let q₀ : R := ∏ v ∈ I, qv v
  have hq₀ : q₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ hqv_ne v
  refine ⟨⟨q₀, mem_nonZeroDivisors_of_ne_zero hq₀⟩, trivial, fun x hx ↦ ?_⟩
  refine hIn x (principalIdealAdeles_le_integralAdeles R K _ hx) fun v hv ↦ ?_
  obtain ⟨y, hy, hxy⟩ := mem_principalIdealAdeles_iff.mp hx v
  have hq₀_mem : q₀ ∈ v.asIdeal ^ n v := by
    dsimp only [q₀]; rw [← Finset.mul_prod_erase I _ hv]
    exact Ideal.mul_mem_right _ _ (hqv_mem v)
  rw [hxy, Valuation.map_mul]
  exact (mul_le_of_le_one_right'
    ((HeightOneSpectrum.mem_adicCompletionIntegers R K v).mp hy)).trans
    ((v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K)).mp hq₀_mem)

/-- The sets `{∏_v q 𝒪_v | 0 ≠ q ∈ R}` form a basis of `𝓝 (0 : FiniteAdeleRing R K)`. -/
theorem hasBasis_nhds_zero_ringSmul (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    Filter.HasBasis (𝓝 (0 : FiniteAdeleRing R K)) (fun q : R ↦ q ≠ 0)
      (fun q ↦ {x : FiniteAdeleRing R K | ∀ v : HeightOneSpectrum R,
        ∃ y ∈ v.adicCompletionIntegers K, x v = algebraMap R (v.adicCompletion K) q * y}) := by
  rw [Filter.hasBasis_iff]
  refine fun U ↦ (hasBasis_nhds_zero_principalIdealAdeles R K).mem_iff.trans
    ⟨fun ⟨q, _, hqU⟩ ↦ ⟨q.1, nonZeroDivisors.ne_zero q.2, hqU⟩,
      fun ⟨q, hq, hqU⟩ ↦ ⟨⟨q, mem_nonZeroDivisors_of_ne_zero hq⟩, trivial, hqU⟩⟩

/-- Number-field specialization of `hasBasis_nhds_zero_ringSmul` (Definition 4.2). -/
theorem numberFieldFiniteAdeleRing_hasBasis_nhds_zero_ringSmul (K : Type*) [Field K]
    [NumberField K] :
    Filter.HasBasis (𝓝 (0 : FiniteAdeleRing (𝓞 K) K)) (fun q : 𝓞 K ↦ q ≠ 0)
      (fun q ↦ {x : FiniteAdeleRing (𝓞 K) K | ∀ v : HeightOneSpectrum (𝓞 K),
        ∃ y ∈ v.adicCompletionIntegers K, x v = algebraMap (𝓞 K) (v.adicCompletion K) q * y}) :=
  hasBasis_nhds_zero_ringSmul (𝓞 K) K

private theorem nhds_eq_map_addLeft_zero {G : Type*} [AddCommGroup G] (t : TopologicalSpace G)
    [ht : @IsTopologicalAddGroup G t _] (x : G) :
    @nhds G t x = Filter.map (x + ·) (@nhds G t 0) := by
  let : TopologicalSpace G := t
  have h := (Homeomorph.addLeft x).map_nhds_eq 0
  simp only [Homeomorph.coe_addLeft, add_zero] at h; exact h.symm

/-- **Exact topological agreement** (Section 4.2.2 & Remark 4.4): the
topology generated by `principalIdealAdeles_submodulesRingBasis R K` equals the
`RestrictedProduct` topology on `IsDedekindDomain.FiniteAdeleRing R K`. -/
theorem principalIdealAdeles_topology_eq (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    (principalIdealAdeles_submodulesRingBasis R K).topology =
      (inferInstance : TopologicalSpace (FiniteAdeleRing R K)) := by
  let hB := (principalIdealAdeles_submodulesRingBasis R K).toRing_subgroups_basis
  have : @IsTopologicalAddGroup _ (principalIdealAdeles_submodulesRingBasis R K).topology _ :=
    hB.toRingFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup
  have h0 : @nhds _ (principalIdealAdeles_submodulesRingBasis R K).topology 0 =
      𝓝 (0 : FiniteAdeleRing R K) := by
    ext s
    rw [hB.hasBasis_nhds_zero.mem_iff, (hasBasis_nhds_zero_principalIdealAdeles R K).mem_iff]; rfl
  have hnhds : ∀ x : FiniteAdeleRing R K,
      @nhds _ (principalIdealAdeles_submodulesRingBasis R K).topology x = 𝓝 x := fun x ↦
    (nhds_eq_map_addLeft_zero (principalIdealAdeles_submodulesRingBasis R K).topology x).trans
      ((congrArg (Filter.map (x + ·)) h0).trans
        (nhds_eq_map_addLeft_zero (inferInstance : TopologicalSpace _) x).symm)
  exact le_antisymm (le_of_nhds_le_nhds fun x ↦ (hnhds x).le)
    (le_of_nhds_le_nhds fun x ↦ (hnhds x).ge)

end PrincipalIdealBasis

section ZeroNeighbourhoodRemark

/-- Every basic congruence set `∏_{v ∈ S} 𝔪_v^{r_v} × ∏_{v ∉ S} 𝒪_v` (`0 < r_v ∈ ℤ` for `v ∈ S`)
is contained in `FiniteAdeleRing.integralAdeles R K` (`∏_v 𝒪_v`). -/
theorem maximalIdealPow_subset_integralAdeles {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (r : HeightOneSpectrum R → ℤ) (hr : ∀ v ∈ S, 0 < r v) :
    {x : FiniteAdeleRing R K | (∀ v ∈ S, Valued.v (x v) ≤ exp (-r v)) ∧
        ∀ v ∉ S, x v ∈ v.adicCompletionIntegers K} ⊆
      (FiniteAdeleRing.integralAdeles R K : Set (FiniteAdeleRing R K)) := by
  rintro x ⟨h_in, h_out⟩; rw [SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]; intro v
  by_cases hv : v ∈ S
  · exact (HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr
      ((h_in v hv).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (hr v hv).le)))
  · exact h_out v hv

/-- Sets `∏_{v ∈ S} 𝔪_v^{r_v} × ∏_{v ∉ S} 𝒪_v` (`S` finite, `0 < r_v ∈ ℤ`) form a basis of
`𝓝 (0 : FiniteAdeleRing R K)` (Remark 4.3). -/
theorem hasBasis_nhds_zero_maximalIdealPow (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    Filter.HasBasis (𝓝 (0 : FiniteAdeleRing R K))
      (fun p : Finset (HeightOneSpectrum R) × (HeightOneSpectrum R → ℤ) ↦ ∀ v, 0 < p.2 v)
      (fun p ↦ {x : FiniteAdeleRing R K | (∀ v ∈ p.1, Valued.v (x v) ≤ exp (-p.2 v)) ∧
        ∀ v ∉ p.1, x v ∈ v.adicCompletionIntegers K}) := by
  classical
  rw [Filter.hasBasis_iff]; refine fun U ↦ ⟨fun hU ↦ ?_, fun ⟨⟨S, r⟩, _, hSU⟩ ↦ ?_⟩
  · obtain ⟨I, n, hIn⟩ := FiniteAdeleRing.exists_finset_forall_mem_of_mem_nhds_zero hU
    refine ⟨(I, fun v ↦ (n v : ℤ) + 1), fun v ↦ by dsimp only; omega, fun x hx ↦
      hIn x (maximalIdealPow_subset_integralAdeles I _ (fun _ _ ↦ by dsimp only; omega) hx)
        fun v hv ↦ (hx.1 v hv).trans (exp_le_exp.mpr (by dsimp only; omega))⟩
  · refine Filter.mem_of_superset ((isOpen_forall_mem_of_eq_outside_finset S
      (fun v ↦ if v ∈ S then {z | Valued.v z ≤ exp (-r v)}
        else (v.adicCompletionIntegers K : Set _))
      (fun v ↦ by
        by_cases hv : v ∈ S <;> simp only [hv, ↓reduceIte]
        · exact v.isOpen_setOf_valued_le exp_ne_zero
        · exact Valued.isOpen_valuationSubring _)
      (fun v hv ↦ by simp [hv])).mem_nhds fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]) ?_
    exact fun x h ↦ hSU ⟨fun v hv ↦ by simpa [hv] using h v, fun v hv ↦ by simpa [hv] using h v⟩

/-- Local denominator inclusion (Remark 4.3): `1 ≤ v.valuation K q` gives
`𝒪_v ⊆ q 𝒪_v`. -/
theorem adicCompletionIntegers_subset_fieldSmul_of_one_le_valuation {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {q : K} (hq : q ≠ 0)
    {v : HeightOneSpectrum R} (hv : 1 ≤ v.valuation K q) :
    (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ⊆
      {z | ∃ y ∈ v.adicCompletionIntegers K, z = algebraMap K (v.adicCompletion K) q * y} := by
  have hqv := (map_ne_zero_iff _ (algebraMap K (v.adicCompletion K)).injective).mpr hq
  rw [setOf_exists_mem_adicCompletionIntegers_mul_eq v hqv]
  exact fun z hz ↦ ((HeightOneSpectrum.mem_adicCompletionIntegers R K v).mp hz).trans
    ((HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v q).symm ▸ hv)

/-- Global denominator clearing (Remark 4.3): for `q ≠ 0` in `K`, some `a ∈ R⁰` satisfies
`∏_v a 𝒪_v ⊆ ∏_v q 𝒪_v`. -/
theorem exists_principalIdealAdeles_subset_fieldSmul {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {q : K} (hq : q ≠ 0) :
    ∃ a : nonZeroDivisors R, (principalIdealAdeles R K a : Set (FiniteAdeleRing R K)) ⊆
      {x : FiniteAdeleRing R K | ∀ v : HeightOneSpectrum R,
        ∃ y ∈ v.adicCompletionIntegers K, x v = algebraMap K (v.adicCompletion K) q * y} := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) q
  have ha0 : a ≠ 0 := fun ha ↦ mul_ne_zero hq
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero b.2))
    (by rwa [ha, map_zero] at hab)
  refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, fun x hx v ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_principalIdealAdeles_iff.mp hx v
  refine ⟨algebraMap R (v.adicCompletion K) b.1 * y,
    mul_mem (v.coe_mem_adicCompletionIntegers b.1) hy, ?_⟩
  rw [hxy, ← mul_assoc, IsScalarTower.algebraMap_apply R K (v.adicCompletion K),
    IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_mul, hab]

/-- By upwards closure (`exists_principalIdealAdeles_subset_fieldSmul`), `{∏_v q 𝒪_v | 0 ≠ q ∈ K}`
also forms a basis of `𝓝 (0 : FiniteAdeleRing R K)` (Remark 4.3). -/
theorem hasBasis_nhds_zero_fieldSmul (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] :
    Filter.HasBasis (𝓝 (0 : FiniteAdeleRing R K)) (fun q : K ↦ q ≠ 0)
      (fun q ↦ {x : FiniteAdeleRing R K | ∀ v : HeightOneSpectrum R,
        ∃ y ∈ v.adicCompletionIntegers K, x v = algebraMap K (v.adicCompletion K) q * y}) := by
  rw [Filter.hasBasis_iff]; refine fun U ↦ ⟨fun hU ↦ ?_, fun ⟨q, hq, hqU⟩ ↦ ?_⟩
  · obtain ⟨a, _, haU⟩ := (hasBasis_nhds_zero_principalIdealAdeles R K).mem_iff.mp hU
    refine ⟨algebraMap R K a.1,
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (nonZeroDivisors.ne_zero a.2),
      fun x hx ↦ haU (mem_principalIdealAdeles_iff.mpr fun v ↦ ?_)⟩
    obtain ⟨y, hy, hxy⟩ := hx v
    exact ⟨y, hy, by rwa [← IsScalarTower.algebraMap_apply R K (v.adicCompletion K)] at hxy⟩
  · obtain ⟨a, ha⟩ := exists_principalIdealAdeles_subset_fieldSmul (R := R) hq
    exact Filter.mem_of_superset (principalIdealAdeles_mem_nhds_zero R K a) (ha.trans hqU)

private theorem half_notMem_range_algebraMap_int_rat : (1 / 2 : ℚ) ∉ (algebraMap ℤ ℚ).range := by
  rintro ⟨n, hn⟩
  have := IsFractionRing.injective ℤ ℚ
    (show algebraMap ℤ ℚ (2 * n) = algebraMap ℤ ℚ 1 by
      rw [map_mul, map_ofNat, map_one, hn]; norm_num)
  omega

private theorem ratHalf_diag_mem_fieldSmul (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] :
    algebraMap ℚ (FiniteAdeleRing R ℚ) (1 / 2) ∈ {x : FiniteAdeleRing R ℚ |
      ∀ v : HeightOneSpectrum R, ∃ y ∈ v.adicCompletionIntegers ℚ,
        x v = algebraMap ℚ (v.adicCompletion ℚ) (1 / 2) * y} :=
  fun v ↦ ⟨1, one_mem _, by
    rw [FiniteAdeleRing.algebraMap_apply, mul_one, map_div₀, map_one, map_ofNat]
    have h := congrFun (v.algebraMap_adicCompletion R ℚ (S := ℚ)) (1 / 2)
    simp only [Function.comp_apply, map_div₀, map_one, map_ofNat] at h; exact h.symm⟩

/-- Counterexample to Remark 4.3 (`adelering.tex` line 106) on `(ℤ, ℚ)`: for
`q = 1 / 2 ≠ 0`, `∏_v (1 / 2) ℤ_v` is not contained in `integralAdeles ℤ ℚ`. -/
theorem ratHalf_fieldSmul_not_subset_integralAdeles :
    ¬ ({x : FiniteAdeleRing ℤ ℚ | ∀ v : HeightOneSpectrum ℤ, ∃ y ∈ v.adicCompletionIntegers ℚ,
        x v = algebraMap ℚ (v.adicCompletion ℚ) (1 / 2) * y} ⊆
      (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ))) := fun hsub ↦
  half_notMem_range_algebraMap_int_rat <|
    (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := ℤ) (1 / 2 : ℚ)).mp
      (hsub (ratHalf_diag_mem_fieldSmul ℤ))

/-- On `(ℤ, ℚ)`, `∏_v (1 / 2) ℤ_v` equals no `∏_{v ∈ S} 𝔪_v^{r_v} × ∏_{v ∉ S} ℤ_v` (`0 < r_v`). -/
theorem ratHalf_fieldSmul_ne_maximalIdealPow (S : Finset (HeightOneSpectrum ℤ))
    (r : HeightOneSpectrum ℤ → ℤ) (hr : ∀ v ∈ S, 0 < r v) :
    {x : FiniteAdeleRing ℤ ℚ | ∀ v : HeightOneSpectrum ℤ, ∃ y ∈ v.adicCompletionIntegers ℚ,
        x v = algebraMap ℚ (v.adicCompletion ℚ) (1 / 2) * y} ≠
      {x : FiniteAdeleRing ℤ ℚ |
        (∀ v ∈ S, Valued.v (x v) ≤ exp (-r v)) ∧ ∀ v ∉ S, x v ∈ v.adicCompletionIntegers ℚ} :=
  fun heq ↦ ratHalf_fieldSmul_not_subset_integralAdeles
    (heq ▸ maximalIdealPow_subset_integralAdeles S r hr)

/-- Number-field counterexample to Remark 4.3 (`adelering.tex` line 106) on
`K = ℚ` (`R = 𝓞 ℚ`) at `q = 1 / 2 ≠ 0`. -/
theorem numberFieldRatHalf_fieldSmul_not_subset_integralAdeles :
    ¬ ({x : FiniteAdeleRing (𝓞 ℚ) ℚ | ∀ v : HeightOneSpectrum (𝓞 ℚ),
        ∃ y ∈ v.adicCompletionIntegers ℚ, x v = algebraMap ℚ (v.adicCompletion ℚ) (1 / 2) * y} ⊆
      (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ : Set (FiniteAdeleRing (𝓞 ℚ) ℚ))) := fun hsub ↦
  let ⟨z, hz⟩ := (FiniteAdeleRing.algebraMap_mem_integralAdeles_iff (R := 𝓞 ℚ) (1 / 2 : ℚ)).mp
    (hsub (ratHalf_diag_mem_fieldSmul (𝓞 ℚ)))
  half_notMem_range_algebraMap_int_rat (IsIntegrallyClosed.isIntegral_iff.mp (hz ▸ z.2))

/-- Number-field specialization of `ratHalf_fieldSmul_ne_maximalIdealPow` on `K = ℚ`. -/
theorem numberFieldRatHalf_fieldSmul_ne_maximalIdealPow (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (r : HeightOneSpectrum (𝓞 ℚ) → ℤ) (hr : ∀ v ∈ S, 0 < r v) :
    {x : FiniteAdeleRing (𝓞 ℚ) ℚ | ∀ v : HeightOneSpectrum (𝓞 ℚ),
        ∃ y ∈ v.adicCompletionIntegers ℚ, x v = algebraMap ℚ (v.adicCompletion ℚ) (1 / 2) * y} ≠
      {x : FiniteAdeleRing (𝓞 ℚ) ℚ |
        (∀ v ∈ S, Valued.v (x v) ≤ exp (-r v)) ∧ ∀ v ∉ S, x v ∈ v.adicCompletionIntegers ℚ} :=
  fun heq ↦ numberFieldRatHalf_fieldSmul_not_subset_integralAdeles
    (heq ▸ maximalIdealPow_subset_integralAdeles S r hr)

end ZeroNeighbourhoodRemark

section ZeroNeighbourhoodLocallyCompact

/-- When every `R ⧸ v` is finite, `∏_v 𝒪_v` is a compact neighbourhood of `0` in
`IsDedekindDomain.FiniteAdeleRing R K` (Section 5.2.3 Remark). -/
theorem integralAdeles_isCompact_nhds_zero (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    IsCompact (FiniteAdeleRing.integralAdeles R K : Set (FiniteAdeleRing R K)) ∧
      (FiniteAdeleRing.integralAdeles R K : Set _) ∈ 𝓝 (0 : FiniteAdeleRing R K) := by
  have : ∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K) :=
    fun v ↦ adicCompletionIntegers_compactSpace K v
  have : CompactSpace (∀ v : HeightOneSpectrum R, v.adicCompletionIntegers K) := Pi.compactSpace
  refine ⟨?_, (FiniteAdeleRing.isOpen_integralAdeles R K).mem_nhds (zero_mem _)⟩
  rw [← FiniteAdeleRing.range_integralEmbedding]
  exact isCompact_range (FiniteAdeleRing.continuous_integralEmbedding (R := R) (K := K))

/-- Number-field specialization of `integralAdeles_isCompact_nhds_zero`. -/
theorem numberFieldIntegralAdeles_isCompact_nhds_zero (K : Type*) [Field K] [NumberField K] :
    IsCompact (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)) ∧
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set _) ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K) := by
  have : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact integralAdeles_isCompact_nhds_zero (𝓞 K) K

/-- Simplified zero-neighbourhood proof (Section 5.2.3 Remark, `locallycompact.tex` lines 322–325)
that `IsDedekindDomain.FiniteAdeleRing R K` is locally compact when every `R ⧸ v` is finite. -/
theorem finiteAdeleRing_locallyCompactSpace_of_nhds_zero (R K : Type*) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)] :
    LocallyCompactSpace (FiniteAdeleRing R K) :=
  let ⟨hcomp, hnhds⟩ := integralAdeles_isCompact_nhds_zero R K
  hcomp.locallyCompactSpace_of_mem_nhds_of_addGroup hnhds

/-- Simplified zero-neighbourhood proof (Section 5.2.3 Remark) for `FiniteAdeleRing (𝓞 K) K`. -/
theorem numberFieldFiniteAdeleRing_locallyCompactSpace_of_nhds_zero (K : Type*) [Field K]
    [NumberField K] : LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K) := by
  have : ∀ v : HeightOneSpectrum (𝓞 K), Finite (𝓞 K ⧸ v.asIdeal) :=
    fun v ↦ Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact finiteAdeleRing_locallyCompactSpace_of_nhds_zero (𝓞 K) K

end ZeroNeighbourhoodLocallyCompact

section SanityCheck

private def intTwoNzd : nonZeroDivisors ℤ := ⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩

private def intPrimeTwo : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(2 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; decide

private theorem one_notMem_principalIdealAdeles_two :
    (1 : FiniteAdeleRing ℤ ℚ) ∉ principalIdealAdeles ℤ ℚ intTwoNzd := by
  intro h; obtain ⟨y, hy, hy1⟩ := mem_principalIdealAdeles_iff.mp h intPrimeTwo
  rw [FiniteAdeleRing.one_apply] at hy1
  have h2val : Valued.v (algebraMap ℤ (intPrimeTwo.adicCompletion ℚ) (2 : ℤ)) ≤ exp (-(1 : ℤ)) :=
    (intPrimeTwo.mem_asIdeal_pow_iff_valued_algebraMap_le (K := ℚ) (n := 1)).mp
      ((pow_one intPrimeTwo.asIdeal).symm ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  have hyval := (HeightOneSpectrum.mem_adicCompletionIntegers ℤ ℚ intPrimeTwo).mp hy
  have h1val : (1 : ℤᵐ⁰) ≤ exp (-1 : ℤ) :=
    (map_one _).symm.trans_le <| (by rw [hy1, Valuation.map_mul]; rfl :
      Valued.v (1 : intPrimeTwo.adicCompletion ℚ) = _ * Valued.v y).trans_le <|
      (mul_le_of_le_one_right' hyval).trans h2val
  exact absurd h1val (by simp)

private theorem gaussianInt_quotient_finite (v : HeightOneSpectrum GaussianInt) :
    Finite (GaussianInt ⧸ v.asIdeal) := by
  obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  let n : ℤ := a.norm
  have hn_pos : 0 < n := GaussianInt.norm_pos.mpr ha0
  have hn_eq : (⟨n, 0⟩ : GaussianInt) = a * star a := by ext <;> simp [n, Zsqrtd.norm, mul_comm]
  refine Finite.of_surjective
    (fun p : Fin n.natAbs × Fin n.natAbs ↦ Ideal.Quotient.mk v.asIdeal ⟨(p.1 : ℤ), (p.2 : ℤ)⟩)
    fun q ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hr1 : (z.re % n).toNat < n.natAbs := by have := Int.emod_lt_of_pos z.re hn_pos; omega
  have hr2 : (z.im % n).toNat < n.natAbs := by have := Int.emod_lt_of_pos z.im hn_pos; omega
  refine ⟨(⟨(z.re % n).toNat, hr1⟩, ⟨(z.im % n).toNat, hr2⟩), Ideal.Quotient.eq.mpr ?_⟩
  have hsub : (⟨(z.re % n).toNat, (z.im % n).toNat⟩ : GaussianInt) - z =
      (⟨n, 0⟩ : GaussianInt) * ⟨-(z.re / n), -(z.im / n)⟩ := by
    ext <;> [change ((z.re % n).toNat : ℤ) - z.re = n * -(z.re / n) + (-1) * 0 * -(z.im / n);
      change ((z.im % n).toNat : ℤ) - z.im = n * -(z.im / n) + 0 * -(z.re / n)]
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg z.re hn_pos.ne')]
      linarith [Int.mul_ediv_add_emod z.re n]
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg z.im hn_pos.ne')]
      linarith [Int.mul_ediv_add_emod z.im n]
  exact hsub ▸ v.asIdeal.mul_mem_right _ (hn_eq ▸ v.asIdeal.mul_mem_right (star a) ha_mem)

private noncomputable example :
    (principalIdealAdeles_submodulesRingBasis (𝓞 ℚ) ℚ).topology =
        (inferInstance : TopologicalSpace _) ∧
      (principalIdealAdeles_submodulesRingBasis GaussianInt (FractionRing GaussianInt)).topology =
        (inferInstance : TopologicalSpace _) ∧
      algebraMap ℤ (FiniteAdeleRing ℤ ℚ) 2 ∈ principalIdealAdeles ℤ ℚ intTwoNzd ∧
      (1 : FiniteAdeleRing ℤ ℚ) ∉ principalIdealAdeles ℤ ℚ intTwoNzd ∧
      LocallyCompactSpace (FiniteAdeleRing (𝓞 ℚ) ℚ) ∧
      LocallyCompactSpace (FiniteAdeleRing GaussianInt (FractionRing GaussianInt)) :=
  ⟨principalIdealAdeles_topology_eq (𝓞 ℚ) ℚ,
    principalIdealAdeles_topology_eq GaussianInt (FractionRing GaussianInt),
    fun _ ↦ ⟨1, one_mem _, by rw [algebraMap_ring_apply, mul_one]; rfl⟩,
    one_notMem_principalIdealAdeles_two,
    numberFieldFiniteAdeleRing_locallyCompactSpace_of_nhds_zero ℚ,
    let _ := gaussianInt_quotient_finite
    finiteAdeleRing_locallyCompactSpace_of_nhds_zero GaussianInt (FractionRing GaussianInt)⟩

end SanityCheck

end Papers.arxiv_2405_19270

end
