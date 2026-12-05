module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09175.AlgebraicExpansion
public import TauCeti.FieldTheory.FunctionField.Place.Degree
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Algebraic.Basic
import TauCeti.Computability.AutomaticSequence
import TauCeti.Computability.DFAO
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.CoefficientField
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Series
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Algebraic Expansion Examples and Power-Series Property B Definitions

Formalization of the obstruction to degree-`1` uniformizer local-global degree equality on
non-rational function fields, polynomial and shifted residue-system examples for Property B, and
the formal power-series Property B definitions on `Fq((X))` from Sections 2 and 3 of
`arXiv:2404.09175v1` ("Expansions in completions of global function fields").

## Main declarations

* `Place.not_exists_uniformizer_finrank_eq_of_not_isIso_ratFunc`: if `K` is not `Fq`-isomorphic to
  `RatFunc Fq` and `P` has degree `1`, no uniformizer `π ∈ K` satisfies
  `[K : Fq(π)] = [K_v : Fq((π))]`.
* `Place.isCompleteResidueSystem_adicOfIrreducible`, `Place.isAddClosed_adicOfIrreducible`,
  `Place.hasPropertyB_adicOfIrreducible`, and `Place.hasPropertyB_adicOfIrreducible_X`: `P`-adic
  polynomial residue systems on `RatFunc Fq` and classical Christol's theorem at `P = X`.
* `Place.isCompleteResidueSystem_add_shift`, `Place.not_isAddClosed_add_shift`, and
  `Place.hasPropertyB_add_shift`: shifted residue systems `Γ + ξ` satisfying Property B without
  additive closure.
* `PowerSeries.IsCompleteResidueSystem`, `PowerSeries.IsExpansionFrom`, and
  `PowerSeries.HasPropertyB`: complete residue systems, `(Γ, P)`-expansions, and Property B on
  `LaurentSeries Fq`.

## Source correspondence

* `Place.not_exists_uniformizer_finrank_eq_of_not_isIso_ratFunc`: `arXiv:2404.09175v1`, Section 2,
  Remark 2.4 (`main.tex:258-260`).
* `Place.isCompleteResidueSystem_adicOfIrreducible`, `Place.isAddClosed_adicOfIrreducible`,
  `Place.hasPropertyB_adicOfIrreducible`, and `Place.hasPropertyB_adicOfIrreducible_X`:
  `arXiv:2404.09175v1`, Section 3, Example 1 (`main.tex:353-362`).
* `Place.isCompleteResidueSystem_add_shift`, `Place.not_isAddClosed_add_shift`, and
  `Place.hasPropertyB_add_shift`: `arXiv:2404.09175v1`, Section 3, Example 2 (`main.tex:363-366`).
* `PowerSeries.IsCompleteResidueSystem`, `PowerSeries.IsExpansionFrom`, and
  `PowerSeries.HasPropertyB`: `arXiv:2404.09175v1`, Section 3 (`main.tex:367-370`).
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc IntermediateField
open TauCeti

namespace Papers.arxiv_2404_09175

namespace Place

section UniformizerDegreeObstruction

/-- If `K` is an algebraic function field over `Fq` that is not `Fq`-algebra isomorphic to
`RatFunc Fq` and `P` is a degree-`1` place of `K`, there is no uniformizer `π ∈ K` (`P.ord π = 1`)
satisfying `[K : Fq(π)] = [K_v : Fq((π))]`. -/
theorem not_exists_uniformizer_finrank_eq_of_not_isIso_ratFunc
    {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]
    (P : Place Fq K) (hK : IsFunctionField Fq K)
    (hnot_iso : ¬ Nonempty (RatFunc Fq ≃ₐ[Fq] K))
    (hP : P.degree = 1) :
    ¬ ∃ (π : K), P.ord π = 1 ∧
      ∃ (hπ_comp : 0 < P.completionPlace.ord (P.completionEmbedding π)),
        Module.finrank Fq⟮π⟯ K = Module.finrank (laurentSubfield P hπ_comp) P.Completion := by
  rintro ⟨π, hπ, hπ_comp, hfin⟩
  have hfin_eq : Module.finrank (laurentSubfield P hπ_comp) P.Completion =
      (P.completionPlace.ord (P.completionEmbedding π)).toNat * P.degree :=
    finrank_laurentSubfield P hK hπ_comp
  rw [hfin_eq, P.ord_completionEmbedding, hπ, hP] at hfin
  simp only [Int.toNat_one, mul_one] at hfin
  have htr : Transcendental Fq π := P.transcendental_of_ord_ne_zero (by omega)
  have : FiniteDimensional Fq⟮π⟯ K := hK.finiteDimensional_adjoin htr
  have hspan1 := (finrank_eq_one_iff_of_ne_zero' (1 : K) one_ne_zero).mp hfin
  have htop : Fq⟮π⟯ = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨c, hc⟩ := hspan1 x
    rw [← hc, Algebra.smul_def, mul_one]; exact c.2
  exact hnot_iso
    ⟨(RatFunc.algEquivOfTranscendental π htr).trans (htop ▸ IntermediateField.topEquiv)⟩

end UniformizerDegreeObstruction

section IrreduciblePolynomialExample

private lemma ord_adicOfIrreducible_uniformizer {Fq : Type*} [Field Fq]
    {P : Fq[X]} (hq : Irreducible P) :
    (TauCeti.Place.adicOfIrreducible hq).completionPlace.ord
      ((TauCeti.Place.adicOfIrreducible hq).completionEmbedding
        (algebraMap Fq[X] (RatFunc Fq) P)) = 1 := by
  rw [(TauCeti.Place.adicOfIrreducible hq).ord_completionEmbedding,
    ← TauCeti.Place.isUniformizer_iff_ord_eq_one]
  exact TauCeti.Place.isUniformizer_adicOfIrreducible hq

/-- For an irreducible polynomial `P ∈ Fq[X]` and the `P`-adic place `v` of `RatFunc Fq`,
polynomials of degree strictly less than `P.natDegree` form a complete residue system modulo `P`
in `v.Completion`. -/
theorem isCompleteResidueSystem_adicOfIrreducible {Fq : Type*} [Field Fq]
    {P : Fq[X]} (hq : Irreducible P) :
    IsCompleteResidueSystem (TauCeti.Place.adicOfIrreducible hq)
      { (TauCeti.Place.adicOfIrreducible hq).completionEmbedding
          (algebraMap Fq[X] (RatFunc Fq) r) |
        (r : Fq[X]) (_ : r.natDegree < P.natDegree) }
      ((TauCeti.Place.adicOfIrreducible hq).completionEmbedding
        (algebraMap Fq[X] (RatFunc Fq) P)) := by
  set v := TauCeti.Place.adicOfIrreducible hq
  let pSpec := IsDedekindDomain.HeightOneSpectrum.ofIrreducible hq
  let v' := TauCeti.Place.ofPrime Fq (RatFunc Fq) pSpec
  let alg := algebraMap Fq[X] (RatFunc Fq)
  have hv_def : v = v' := TauCeti.Place.adicOfIrreducible_def hq
  set π := v.completionEmbedding (alg P)
  have hπ_ord : v.completionPlace.ord π = 1 := ord_adicOfIrreducible_uniformizer hq
  have hπ_pos : 0 < v.completionPlace.ord π := by omega
  rw [isCompleteResidueSystem_def]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨r, _, rfl⟩
    have hr_int : alg r ∈ v.integers :=
      hv_def ▸ TauCeti.Place.algebraMap_mem_integers_ofPrime Fq (RatFunc Fq) pSpec r
    simpa using (v.completionIntegersEmbedding ⟨alg r, hr_int⟩).2
  · intro x hx
    obtain ⟨f, hf_approx⟩ := v.exists_sub_completionEmbedding_mem_filtration x 1
    have hf_int : f ∈ v.integers := by
      rw [← v.mem_filtration_zero_iff, ← v.completionEmbedding_mem_filtration_iff,
        show v.completionEmbedding f = x - (x - v.completionEmbedding f) by ring]
      exact (v.completionPlace.filtration 0).sub_mem
        (v.completionPlace.mem_filtration_zero_iff.mpr hx)
        (v.completionPlace.filtration_antitone zero_le_one hf_approx)
    have hp_ideal : pSpec.asIdeal = Ideal.span {P} :=
      IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hq
    obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.mk'_surjective pSpec.asIdeal.primeCompl
      (⟨f, hv_def ▸ hf_int⟩ : v'.integers)
    have hden_not_dvd : ¬ P ∣ (den : Fq[X]) := by
      rw [← Ideal.mem_span_singleton, ← hp_ideal]; exact den.2
    have hden_poly_ne : (den : Fq[X]) ≠ 0 := fun h0 ↦ hden_not_dvd (h0 ▸ dvd_zero P)
    obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hq).mpr hden_not_dvd
    let q : Fq[X] := num * b
    let r : Fq[X] := q % P
    have hr_deg : r.natDegree < P.natDegree := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0, hq.natDegree_pos]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hr0).mpr
          (Polynomial.degree_eq_natDegree hq.ne_zero ▸ Polynomial.degree_mod_lt q hq.ne_zero)
    have hnum_eq : alg num = f * alg (den : Fq[X]) := by
      have h1 := congrArg (algebraMap v'.integers (RatFunc Fq)) (IsLocalization.mk'_spec' _ num den)
      simpa [alg, v', hmk, mul_comm,
        IsScalarTower.algebraMap_apply Fq[X] v'.integers (RatFunc Fq)] using h1.symm
    have hden_ord : v.ord (alg (den : Fq[X])) = 0 := by
      rw [hv_def]
      have h0 := TauCeti.Place.ord_ofPrime_algebraMap_nonneg Fq (RatFunc Fq) pSpec (den : Fq[X])
      have hnot_pos : ¬ 0 < v'.ord (alg (den : Fq[X])) := by
        rw [TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem Fq (RatFunc Fq) pSpec hden_poly_ne]
        exact den.2
      dsimp [v', alg] at hnot_pos ⊢; omega
    have hden_ne : alg (den : Fq[X]) ≠ 0 := IsFractionRing.to_map_eq_zero_iff.ne.mpr hden_poly_ne
    have hP_ord : v.ord (alg P) = 1 := by
      rw [← TauCeti.Place.isUniformizer_iff_ord_eq_one]
      exact TauCeti.Place.isUniformizer_adicOfIrreducible hq
    have hP_filt : alg P ∈ v.filtration 1 := by rw [← hP_ord]; exact v.mem_filtration_ord _
    have halg_filt0 : ∀ s : Fq[X], alg s ∈ v.filtration 0 := fun s ↦ by
      rw [v.mem_filtration_zero_iff, hv_def]
      exact TauCeti.Place.algebraMap_mem_integers_ofPrime Fq (RatFunc Fq) pSpec s
    have hf_sub_q : f - alg q ∈ v.filtration 1 := by
      have hab' := congrArg alg hab; simp only [map_add, map_mul, map_one] at hab'
      have hmul_eq : alg (den : Fq[X]) * (f - alg q) = alg P * alg (num * a) := by
        have h1 : alg (den : Fq[X]) * (f - alg q) = alg num * (1 - alg (den : Fq[X]) * alg b) := by
          dsimp [q]; rw [mul_sub, map_mul, hnum_eq]; ring
        rw [h1, show 1 - alg (den : Fq[X]) * alg b = alg a * alg P by linear_combination -hab',
          map_mul]; ring
      have hinv_filt : (alg (den : Fq[X]))⁻¹ ∈ v.filtration 0 := by
        rw [v.mem_filtration_iff_le_ord (inv_ne_zero hden_ne), v.ord_inv]; omega
      rw [show f - alg q = (alg (den : Fq[X]))⁻¹ * (alg P * alg (num * a)) by
        rw [← hmul_eq, inv_mul_cancel_left₀ hden_ne]]
      simpa using v.mul_mem_filtration hinv_filt
        (v.mul_mem_filtration hP_filt (halg_filt0 (num * a)))
    have hq_sub_r : alg q - alg r ∈ v.filtration 1 := by
      have hdiv : q - r = P * (q / P) := by
        have := EuclideanDomain.div_add_mod q P; dsimp [r]; linear_combination -this
      rw [← map_sub, hdiv, map_mul]; simpa using v.mul_mem_filtration hP_filt (halg_filt0 (q / P))
    let γ : v.Completion := v.completionEmbedding (alg r)
    have hdiff_filt : x - γ ∈ v.completionPlace.filtration (v.completionPlace.ord π) := by
      rw [hπ_ord, show x - γ = (x - v.completionEmbedding f) + (v.completionEmbedding f - γ) by
        ring]
      refine (v.completionPlace.filtration 1).add_mem hf_approx ?_
      dsimp [γ]; rw [← map_sub, v.completionEmbedding_mem_filtration_iff]
      simpa using (v.filtration 1).add_mem hf_sub_q hq_sub_r
    obtain ⟨u, hu, hxu⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ_pos).mpr hdiff_filt
    refine ⟨γ, ⟨⟨r, hr_deg, rfl⟩, u, hu, hxu⟩, fun _ ⟨⟨r', hr'_deg, hr'_eq⟩, u', hu', hxu'⟩ ↦ ?_⟩
    have hsub_filt : v.completionEmbedding (alg (r' - r)) ∈ v.completionPlace.filtration 1 := by
      rw [map_sub, map_sub, show v.completionEmbedding (alg r') - γ =
        (x - γ) - (x - v.completionEmbedding (alg r')) by ring, hxu, hr'_eq, hxu',
        ← mul_sub, ← hπ_ord]
      exact (exists_mem_integers_mul_eq_iff_mem_filtration hπ_pos).mp ⟨u - u', sub_mem hu hu', rfl⟩
    rw [v.completionEmbedding_mem_filtration_iff] at hsub_filt
    by_cases hrr' : r' - r = 0
    · rw [← hr'_eq]; dsimp [alg, γ]; congr 2; exact sub_eq_zero.mp hrr'
    · exfalso
      have hord_pos : 0 < v.ord (alg (r' - r)) := by
        have hle := (v.mem_filtration_iff_le_ord
          (IsFractionRing.to_map_eq_zero_iff.ne.mpr hrr')).mp hsub_filt
        dsimp [alg] at hle ⊢; omega
      rw [hv_def, TauCeti.Place.ord_ofPrime_algebraMap_pos_iff_mem Fq (RatFunc Fq) pSpec hrr',
        hp_ideal, Ideal.mem_span_singleton] at hord_pos
      have hle_deg := Polynomial.natDegree_le_of_dvd hord_pos hrr'
      have hlt_deg := (Polynomial.natDegree_sub_le r' r).trans_lt (max_lt hr'_deg hr_deg)
      omega

/-- The polynomial residue system of degree `< P.natDegree` is additively closed. -/
theorem isAddClosed_adicOfIrreducible {Fq : Type*} [Field Fq]
    {P : Fq[X]} (hq : Irreducible P) :
    Set.IsAddClosed
      { (TauCeti.Place.adicOfIrreducible hq).completionEmbedding
          (algebraMap Fq[X] (RatFunc Fq) r) |
        (r : Fq[X]) (_ : r.natDegree < P.natDegree) } := by
  rw [Set.isAddClosed_def]
  rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩
  exact ⟨r₁ + r₂, (Polynomial.natDegree_add_le r₁ r₂).trans_lt (max_lt hr₁ hr₂), by simp [map_add]⟩

/-- For any irreducible polynomial `P ∈ Fq[X]` over a finite field `Fq` of prime characteristic
`p`, the canonical polynomial residue system of degree `< P.natDegree` modulo `P` has Property B
in base `p` on the `P`-adic completion of `RatFunc Fq`. -/
theorem hasPropertyB_adicOfIrreducible {Fq : Type*} [Field Fq] [Finite Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] {P : Fq[X]} (hq : Irreducible P) :
    HasPropertyB (TauCeti.Place.adicOfIrreducible hq) p
      { (TauCeti.Place.adicOfIrreducible hq).completionEmbedding
          (algebraMap Fq[X] (RatFunc Fq) r) |
        (r : Fq[X]) (_ : r.natDegree < P.natDegree) }
      ((TauCeti.Place.adicOfIrreducible hq).completionEmbedding
        (algebraMap Fq[X] (RatFunc Fq) P)) := by
  set v := TauCeti.Place.adicOfIrreducible hq
  have hπ_pos : 0 < v.completionPlace.ord
      (v.completionEmbedding (algebraMap Fq[X] (RatFunc Fq) P)) := by
    rw [ord_adicOfIrreducible_uniformizer hq]; exact zero_lt_one
  rw [hasPropertyB_iff_isAlgebraicOver_of_isAddClosed v (IsFunctionField.ratFunc Fq) hπ_pos
    (isCompleteResidueSystem_adicOfIrreducible hq) (isAddClosed_adicOfIrreducible hq)]
  exact ⟨isAlgebraicOver_of_isRational (isRational_completionEmbedding _),
    by rintro _ ⟨r, _, rfl⟩; exact isAlgebraicOver_of_isRational (isRational_completionEmbedding _)⟩

/-- On the `X`-adic completion of `RatFunc Fq`, `(Fq, X)` has Property B in base `p`. -/
theorem hasPropertyB_adicOfIrreducible_X {Fq : Type*} [Field Fq] [Finite Fq]
    (p : ℕ) [Fact p.Prime] [CharP Fq p] :
    HasPropertyB (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := Fq))) p
      (Set.range (algebraMap Fq
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := Fq))).Completion))
      ((TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := Fq))).completionEmbedding
        RatFunc.X) := by
  set v := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X (R := Fq))
  have hB := hasPropertyB_adicOfIrreducible p (Polynomial.irreducible_X (R := Fq))
  have hΓ_eq : { v.completionEmbedding (algebraMap Fq[X] (RatFunc Fq) r) |
      (r : Fq[X]) (_ : r.natDegree < (Polynomial.X : Fq[X]).natDegree) } =
      Set.range (algebraMap Fq v.Completion) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_range, Polynomial.natDegree_X, Nat.lt_one_iff]
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ⟨Polynomial.C c, Polynomial.natDegree_C c, by
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, AlgHom.commutes, hc]⟩⟩
    rintro ⟨r, hr0, rfl⟩
    refine ⟨r.coeff 0, ?_⟩
    have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr0
    rw [hrC, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, AlgHom.commutes,
      Polynomial.coeff_C_zero]
  rwa [hΓ_eq, RatFunc.algebraMap_X] at hB

end IrreduciblePolynomialExample

section ShiftedResidueExample

/-- Shifting a complete residue system `Γ` modulo `π` by an integral element `ξ` yields a complete
residue system `Γ + ξ` modulo `π`. -/
theorem isCompleteResidueSystem_add_shift {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) {Γ : Set P.Completion} {π ξ : P.Completion}
    (hΓ : IsCompleteResidueSystem P Γ π) (hξ : ξ ∈ P.completionPlace.integers) :
    IsCompleteResidueSystem P (Set.image (· + ξ) Γ) π := by
  rw [isCompleteResidueSystem_def] at hΓ ⊢
  refine ⟨by rintro _ ⟨γ, hγ, rfl⟩; exact add_mem (hΓ.1 hγ) hξ, fun x hx ↦ ?_⟩
  obtain ⟨γ, ⟨hγ, u, hu, hdiff⟩, huniq⟩ := hΓ.2 (x - ξ) (sub_mem hx hξ)
  refine ⟨γ + ξ, ⟨⟨γ, hγ, rfl⟩, u, hu, by linear_combination hdiff⟩, ?_⟩
  rintro _ ⟨⟨γ', hγ', rfl⟩, u', hu', hdiff'⟩
  exact congrArg (· + ξ) (huniq γ' ⟨hγ', u', hu', by linear_combination hdiff'⟩)

/-- If `Γ` is an additively closed complete residue system over a finite constant field and
`ξ ∉ Γ`, then the shifted residue system `Γ + ξ` is not additively closed. -/
theorem not_isAddClosed_add_shift {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (P : Place k F) {Γ : Set P.Completion} {π ξ : P.Completion}
    (hΓ : IsCompleteResidueSystem P Γ π)
    (hΓ_add : Set.IsAddClosed Γ) (hξ : ξ ∉ Γ) :
    ¬ Set.IsAddClosed (Set.image (· + ξ) Γ) := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : CharP k p := hp
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; have : CharZero k := CharP.charP_to_charZero k
    exact not_injective_infinite_finite (algebraMap ℕ k) Nat.cast_injective
  have : CharP P.Completion p :=
    charP_of_injective_algebraMap (algebraMap k P.Completion).injective p
  obtain ⟨γ₀, ⟨hγ₀, _⟩, -⟩ := ((isCompleteResidueSystem_def _ _ _).mp hΓ).2 0 (zero_mem _)
  have hnsmul : ∀ n : ℕ, (n + 1) • γ₀ ∈ Γ := fun n ↦ Nat.rec (by simpa using hγ₀)
    (fun k ih ↦ by
      simpa [add_smul, one_smul] using (Set.isAddClosed_def _).mp hΓ_add ih hγ₀) n
  have h0_mem : (0 : P.Completion) ∈ Γ := by
    have h := hnsmul (p - 1)
    rwa [Nat.sub_add_cancel hp_pos, ← Nat.cast_smul_eq_nsmul (R := P.Completion),
      CharP.cast_eq_zero, zero_smul] at h
  intro hshift_add
  have hξ_mem : ξ ∈ Set.image (· + ξ) Γ := ⟨0, h0_mem, zero_add ξ⟩
  obtain ⟨γ', hγ', hsum⟩ := (Set.isAddClosed_def _).mp hshift_add hξ_mem hξ_mem
  exact hξ (add_right_cancel hsum.symm ▸ hγ')

/-- If `Γ` is an additively closed complete residue system modulo `π` such that `π`, every element
of `Γ`, and an integral shift `ξ` are algebraic over `F`, then `(Γ + ξ, π)` has Property B in base
`p` even when `Γ + ξ` is not additively closed. -/
theorem hasPropertyB_add_shift {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (P : Place k F) {p : ℕ} [Fact p.Prime] [CharP k p] (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π ξ : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π)
    (hΓ_add : Set.IsAddClosed Γ)
    (hπ_alg : IsAlgebraicOver P π) (hΓ_alg : ∀ γ ∈ Γ, IsAlgebraicOver P γ)
    (hξ_int : ξ ∈ P.completionPlace.integers) (hξ_alg : IsAlgebraicOver P ξ) :
    HasPropertyB P p (Set.image (· + ξ) Γ) π := by
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  have h1π_ord : P.completionPlace.ord (1 - π) = 0 := by
    have hlt : P.completionPlace.ord (1 : P.Completion) < P.completionPlace.ord (-π) := by
      rw [P.completionPlace.ord_one, P.completionPlace.ord_neg]; exact hπ
    have hmin := P.completionPlace.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr hπ0)
      (ne_of_lt hlt)
    rw [sub_eq_add_neg, hmin, min_eq_left hlt.le, P.completionPlace.ord_one]
  have h1π_ne : 1 - π ≠ 0 := fun h ↦ by have : π = 1 := (sub_eq_zero.mp h).symm; simp [this] at hπ
  have h1π_int : 1 - π ∈ P.completionPlace.integers :=
    P.completionPlace.mem_integers_iff_ord_nonneg.mpr (by omega)
  have hΓ'_crs := isCompleteResidueSystem_add_shift P hΓ hξ_int
  have hB_Γ := (hasPropertyB_iff_isAlgebraicOver_of_isAddClosed P hF hπ hΓ hΓ_add).mpr
    ⟨hπ_alg, hΓ_alg⟩
  rw [hasPropertyB_iff_forall_isExpansionFrom hF hπ hΓ'_crs]
  intro x m b hb
  have hb_exp := (isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ'_crs.subset_integers).mp hb
  let a : ℕ → P.Completion := fun n ↦ b n - ξ
  have ha_mem : ∀ n : ℕ, a n ∈ Γ := fun n ↦ by
    obtain ⟨γ, hγ, hbn⟩ := hb_exp.1 n; simpa [a, ← hbn] using hγ
  let shift : P.Completion := π ^ m * ξ / (1 - π)
  have hshift_alg : IsAlgebraicOver P shift :=
    ((hπ_alg.zpow m).mul hξ_alg).div ((isAlgebraicOver_one P).sub hπ_alg)
  let y : P.Completion := x - shift
  have ha_exp : IsExpansionFrom P Γ π m y a := by
    rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers]
    refine ⟨ha_mem, fun N ↦ ?_⟩
    rcases eq_or_ne (y - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) 0 with hd0 | hd_ne
    · rw [hd0]; exact Submodule.zero_mem _
    · have hgeom : (1 - π) * ∑ n ∈ Finset.range N, π ^ (m + (n : ℤ)) =
          π ^ m - π ^ (m + (N : ℤ)) := by
        clear hd_ne; induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, ← add_assoc,
            zpow_add₀ hπ0 (m + ↑n) 1, zpow_one]; ring
      have hsum_a : ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) =
          (∑ n ∈ Finset.range N, b n * π ^ (m + (n : ℤ))) -
            ξ * ∑ n ∈ Finset.range N, π ^ (m + (n : ℤ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by dsimp [a]; ring
      have hmul_eq : (1 - π) * (y - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ))) =
          (1 - π) * (x - ∑ n ∈ Finset.range N, b n * π ^ (m + (n : ℤ))) -
            ξ * π ^ (m + (N : ℤ)) := by
        dsimp [y, shift]
        rw [hsum_a]
        have hclear : (1 - π) * (π ^ m * ξ / (1 - π)) = π ^ m * ξ := mul_div_cancel₀ _ h1π_ne
        linear_combination -hclear + ξ * hgeom
      have h1π_filt : 1 - π ∈ P.completionPlace.filtration 0 :=
        P.completionPlace.mem_filtration_zero_iff.mpr h1π_int
      have hterm1 := P.completionPlace.mul_mem_filtration h1π_filt (hb_exp.2 N)
      rw [zero_add] at hterm1
      have hterm2 : ξ * π ^ (m + (N : ℤ)) ∈
          P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) := by
        have hord := P.completionPlace.mem_filtration_ord (π ^ (m + (N : ℤ)))
        rw [P.completionPlace.ord_zpow] at hord
        simpa using P.completionPlace.mul_mem_filtration
          (P.completionPlace.mem_filtration_zero_iff.mpr hξ_int) hord
      have hprod_filt := (P.completionPlace.filtration _).sub_mem hterm1 hterm2
      rw [← hmul_eq, P.completionPlace.mem_filtration_iff_le_ord (mul_ne_zero h1π_ne hd_ne),
        P.completionPlace.ord_mul h1π_ne hd_ne, h1π_ord, zero_add] at hprod_filt
      exact (P.completionPlace.mem_filtration_iff_le_ord hd_ne).mpr hprod_filt
  have hy_iff := (hasPropertyB_iff_forall_isExpansionFrom hF hπ hΓ).mp hB_Γ y m a ha_exp
  have hx_alg_iff : IsAlgebraicOver P x ↔ IsAlgebraicOver P y :=
    ⟨fun hx ↦ hx.sub hshift_alg, fun hy ↦ by
      have hx_eq : x = y + shift := by dsimp [y]; ring
      rw [hx_eq]; exact hy.add hshift_alg⟩
  have ha_aut_iff : TauCeti.IsAutomatic p a ↔ TauCeti.IsAutomatic p b :=
    ⟨fun ha_aut ↦ by
      have hb_eq : b = fun n ↦ a n + ξ := funext fun n ↦ by dsimp [a]; ring
      rw [hb_eq]; exact TauCeti.IsAutomatic.map ha_aut (· + ξ),
     fun hb_aut ↦ TauCeti.IsAutomatic.map hb_aut (· - ξ)⟩
  exact hx_alg_iff.trans (hy_iff.trans ha_aut_iff)

end ShiftedResidueExample

end Place

section PowerSeriesDefs

namespace PowerSeries

/-- A subset `Γ ⊆ PowerSeries Fq` is a complete residue system modulo `P` if every formal power
series is congruent modulo `P` to a unique element of `Γ`. -/
def IsCompleteResidueSystem (Fq : Type*) [Field Fq]
    (Γ : Set (PowerSeries Fq)) (P : PowerSeries Fq) : Prop :=
  ∀ f : PowerSeries Fq, ∃! γ, γ ∈ Γ ∧ ∃ u : PowerSeries Fq, f - γ = P * u

/-- Definitional unfolding of `PowerSeries.IsCompleteResidueSystem`. -/
theorem isCompleteResidueSystem_def (Fq : Type*) [Field Fq]
    (Γ : Set (PowerSeries Fq)) (P : PowerSeries Fq) :
    IsCompleteResidueSystem Fq Γ P ↔
      ∀ f : PowerSeries Fq, ∃! γ, γ ∈ Γ ∧ ∃ u : PowerSeries Fq, f - γ = P * u :=
  Iff.rfl

/-- Characterization of `PowerSeries.IsCompleteResidueSystem`. -/
@[simp, grind =]
theorem isCompleteResidueSystem_iff {Fq : Type*} [Field Fq]
    {Γ : Set (PowerSeries Fq)} {P : PowerSeries Fq} :
    IsCompleteResidueSystem Fq Γ P ↔
      ∀ f : PowerSeries Fq, ∃! γ, γ ∈ Γ ∧ ∃ u : PowerSeries Fq, f - γ = P * u :=
  Iff.rfl

/-- `a : ℕ → PowerSeries Fq` is a `(Γ, P)`-expansion of `x : LaurentSeries Fq` starting at
`m : ℤ`. -/
def IsExpansionFrom (Fq : Type*) [Field Fq]
    (Γ : Set (PowerSeries Fq)) (P : PowerSeries Fq) (m : ℤ)
    (x : LaurentSeries Fq) (a : ℕ → PowerSeries Fq) : Prop :=
  (∀ n, a n ∈ Γ) ∧
    Filter.Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N,
        (a n : LaurentSeries Fq) * (P : LaurentSeries Fq) ^ (m + (n : ℤ)))
      Filter.atTop (nhds x)

/-- Definitional unfolding of `PowerSeries.IsExpansionFrom`. -/
theorem isExpansionFrom_def (Fq : Type*) [Field Fq]
    (Γ : Set (PowerSeries Fq)) (P : PowerSeries Fq) (m : ℤ)
    (x : LaurentSeries Fq) (a : ℕ → PowerSeries Fq) :
    IsExpansionFrom Fq Γ P m x a ↔ (∀ n, a n ∈ Γ) ∧
      Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        (a n : LaurentSeries Fq) * (P : LaurentSeries Fq) ^ (m + (n : ℤ)))
        Filter.atTop (nhds x) :=
  Iff.rfl

/-- Characterization of `PowerSeries.IsExpansionFrom`. -/
@[simp, grind =]
theorem isExpansionFrom_iff {Fq : Type*} [Field Fq]
    {Γ : Set (PowerSeries Fq)} {P : PowerSeries Fq} {m : ℤ}
    {x : LaurentSeries Fq} {a : ℕ → PowerSeries Fq} :
    IsExpansionFrom Fq Γ P m x a ↔ (∀ n, a n ∈ Γ) ∧
      Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        (a n : LaurentSeries Fq) * (P : LaurentSeries Fq) ^ (m + (n : ℤ)))
        Filter.atTop (nhds x) :=
  Iff.rfl

/-- `(Γ, P)` has Property B in base `p` on `LaurentSeries Fq` if for every `(Γ, P)`-expansion
`x = ∑_{n ≥ m} a_n P^n`, `x` is algebraic over `RatFunc Fq` if and only if `a` is
`p`-automatic. -/
def HasPropertyB (Fq : Type*) [Field Fq] (p : ℕ) [NeZero p]
    (Γ : Set (PowerSeries Fq)) (P : PowerSeries Fq) : Prop :=
  ∀ (x : LaurentSeries Fq) (m : ℤ) (a : ℕ → PowerSeries Fq),
    IsExpansionFrom Fq Γ P m x a →
      (IsAlgebraic (RatFunc Fq) x ↔ TauCeti.IsAutomatic p a)

/-- Definitional unfolding of `PowerSeries.HasPropertyB`. -/
theorem hasPropertyB_def (Fq : Type*) [Field Fq] (p : ℕ) [NeZero p]
    (Γ : Set (PowerSeries Fq)) (P : PowerSeries Fq) :
    HasPropertyB Fq p Γ P ↔ ∀ (x : LaurentSeries Fq) (m : ℤ) (a : ℕ → PowerSeries Fq),
      IsExpansionFrom Fq Γ P m x a → (IsAlgebraic (RatFunc Fq) x ↔ TauCeti.IsAutomatic p a) :=
  Iff.rfl

/-- Characterization of `PowerSeries.HasPropertyB`. -/
@[simp, grind =]
theorem hasPropertyB_iff {Fq : Type*} [Field Fq] {p : ℕ} [NeZero p]
    {Γ : Set (PowerSeries Fq)} {P : PowerSeries Fq} :
    HasPropertyB Fq p Γ P ↔ ∀ (x : LaurentSeries Fq) (m : ℤ) (a : ℕ → PowerSeries Fq),
      IsExpansionFrom Fq Γ P m x a → (IsAlgebraic (RatFunc Fq) x ↔ TauCeti.IsAutomatic p a) :=
  Iff.rfl

end PowerSeries

end PowerSeriesDefs

end Papers.arxiv_2404_09175
