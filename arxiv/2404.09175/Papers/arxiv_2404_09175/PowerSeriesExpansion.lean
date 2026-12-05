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

public import Papers.arxiv_2404_09175.AlgebraicExamples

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
# Power-Series Formulation and Equivalence for the Property B Conjecture

This module states the formal power-series Property B conjecture on `LaurentSeries Fq`, develops
the `X`-adic place-to-Laurent bridge on `RatFunc Fq`, and proves that the place-completion
Property B conjecture across all global function fields of prime characteristic `p` is equivalent
to its concrete formal power-series formulation across all finite fields of characteristic `p`,
following Section 3 of `arXiv:2404.09175v1` ("Expansions in completions of global function fields").

## Main declarations

* `PowerSeries.PropertyBConjecture`, `PowerSeries.propertyBConjecture_def`, and
  `PowerSeries.propertyBConjecture_iff`: formal power-series formulation of the Property B
  conjecture on `LaurentSeries Fq`.
* `placeX`, `equivLaurentX`, `equivPowerSeriesX`, and `embedPowerSeriesX`: canonical `X`-adic
  identifications between `(placeX Fq).Completion` and `LaurentSeries Fq`.
* `propertyBConjecture_iff_powerSeries`: equivalence between `Place.PropertyBConjecture` across all
  global function fields of characteristic `p` and `PowerSeries.PropertyBConjecture` across all
  finite fields of characteristic `p`.

## Source correspondence

* `PowerSeries.PropertyBConjecture` and `propertyBConjecture_iff_powerSeries`:
  `arXiv:2404.09175v1`, Section 3, Conjecture `1.2'` and its equivalence to Conjecture 1.2
  (`main.tex:367-370`).
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero RatFunc IntermediateField
open TauCeti

namespace Papers.arxiv_2404_09175

namespace PowerSeries

/-- Over `LaurentSeries Fq`, `(Γ, P)` satisfies Property B in base `p` if and only if `P` and every
element of `Γ` are algebraic over `RatFunc Fq`, for every nonzero `P ∈ PowerSeries Fq` with
`PowerSeries.coeff 0 P = 0` and every complete residue system `Γ` modulo `P`. -/
def PropertyBConjecture (Fq : Type*) [Field Fq] (p : ℕ) [NeZero p] : Prop :=
  ∀ (P : PowerSeries Fq) (Γ : Set (PowerSeries Fq)),
    P ≠ 0 ∧ PowerSeries.coeff 0 P = 0 →
    IsCompleteResidueSystem Fq Γ P →
    (HasPropertyB Fq p Γ P ↔
      IsAlgebraic (RatFunc Fq) (P : LaurentSeries Fq) ∧
      ∀ γ ∈ Γ, IsAlgebraic (RatFunc Fq) (γ : LaurentSeries Fq))

/-- Definitional unfolding of `PowerSeries.PropertyBConjecture`. -/
theorem propertyBConjecture_def (Fq : Type*) [Field Fq] (p : ℕ) [NeZero p] :
    PropertyBConjecture Fq p ↔
      ∀ (P : PowerSeries Fq) (Γ : Set (PowerSeries Fq)),
        P ≠ 0 ∧ PowerSeries.coeff 0 P = 0 →
        IsCompleteResidueSystem Fq Γ P →
        (HasPropertyB Fq p Γ P ↔
          IsAlgebraic (RatFunc Fq) (P : LaurentSeries Fq) ∧
          ∀ γ ∈ Γ, IsAlgebraic (RatFunc Fq) (γ : LaurentSeries Fq)) :=
  Iff.rfl

/-- Characterization of `PowerSeries.PropertyBConjecture`. -/
@[simp, grind =]
theorem propertyBConjecture_iff {Fq : Type*} [Field Fq] {p : ℕ} [NeZero p] :
    PropertyBConjecture Fq p ↔
      ∀ (P : PowerSeries Fq) (Γ : Set (PowerSeries Fq)),
        P ≠ 0 ∧ PowerSeries.coeff 0 P = 0 → IsCompleteResidueSystem Fq Γ P →
        (HasPropertyB Fq p Γ P ↔ IsAlgebraic (RatFunc Fq) (P : LaurentSeries Fq) ∧
          ∀ γ ∈ Γ, IsAlgebraic (RatFunc Fq) (γ : LaurentSeries Fq)) :=
  Iff.rfl

end PowerSeries

/-- The `X`-adic place on `RatFunc Fq`. -/
noncomputable abbrev placeX (Fq : Type*) [Field Fq] : Place Fq (RatFunc Fq) :=
  Place.adicOfIrreducible (Polynomial.irreducible_X (R := Fq))

/-- Canonical `Fq`-algebra isomorphism between `(placeX Fq).Completion` and `LaurentSeries Fq`. -/
noncomputable def equivLaurentX (Fq : Type*) [Field Fq] :
    (placeX Fq).Completion ≃ₐ[Fq] LaurentSeries Fq :=
  (placeX Fq).completionEquivLaurentSeries
    (by rw [Place.degree_adicOfIrreducible]; simp : (placeX Fq).degree = 1)
    (Place.ord_adicOfIrreducible_X_self (k := Fq))

/-- Canonical `Fq`-algebra isomorphism between `(placeX Fq).completionPlace.integers` and
`PowerSeries Fq`. -/
noncomputable def equivPowerSeriesX (Fq : Type*) [Field Fq] :
    (placeX Fq).completionPlace.integers ≃ₐ[Fq] PowerSeries Fq :=
  (placeX Fq).completionIntegersEquivPowerSeries
    (by rw [Place.degree_adicOfIrreducible]; simp : (placeX Fq).degree = 1)
    (Place.ord_adicOfIrreducible_X_self (k := Fq))

/-- Embedding of `PowerSeries Fq` into `(placeX Fq).Completion` via
`(equivPowerSeriesX Fq).symm`. -/
noncomputable abbrev embedPowerSeriesX (Fq : Type*) [Field Fq] (f : PowerSeries Fq) :
    (placeX Fq).Completion :=
  ((equivPowerSeriesX Fq).symm f : (placeX Fq).Completion)

private lemma equivLaurentX_coe_integers {Fq : Type*} [Field Fq]
    (u : (placeX Fq).completionPlace.integers) :
    equivLaurentX Fq (u : (placeX Fq).Completion) =
      (equivPowerSeriesX Fq u : LaurentSeries Fq) := by
  dsimp [equivLaurentX, equivPowerSeriesX]
  exact (placeX Fq).completionEquivLaurentSeries_apply_integer _ _ u

/-- Applying `equivLaurentX` to `embedPowerSeriesX Fq f` yields `(f : LaurentSeries Fq)`. -/
theorem equivLaurentX_coe_symm_equivPowerSeriesX {Fq : Type*} [Field Fq]
    (f : PowerSeries Fq) :
    equivLaurentX Fq (embedPowerSeriesX Fq f) = (f : LaurentSeries Fq) := by
  rw [equivLaurentX_coe_integers, AlgEquiv.apply_symm_apply]

/-- Applying `(equivLaurentX Fq).symm` to `(f : LaurentSeries Fq)` agrees with
`embedPowerSeriesX Fq f`. -/
theorem equivLaurentX_symm_coe_powerSeries {Fq : Type*} [Field Fq]
    (f : PowerSeries Fq) :
    (equivLaurentX Fq).symm (f : LaurentSeries Fq) = embedPowerSeriesX Fq f := by
  apply (equivLaurentX Fq).injective
  rw [AlgEquiv.apply_symm_apply, equivLaurentX_coe_symm_equivPowerSeriesX]

/-- `equivLaurentX Fq` preserves the `ℤᵐ⁰`-valued valuation on `(placeX Fq).Completion`. -/
theorem valuation_equivLaurentX {Fq : Type*} [Field Fq]
    (w : (placeX Fq).Completion) :
    (Valued.v (equivLaurentX Fq w) : ℤᵐ⁰) = (placeX Fq).completionPlace.valuation w := by
  dsimp [equivLaurentX]
  exact (placeX Fq).valuation_completionEquivLaurentSeries _ _ w

/-- Every coerced power series maps into `(placeX Fq).completionPlace.integers` under
`(equivLaurentX Fq).symm`. -/
theorem symm_equivLaurentX_coe_mem_integers {Fq : Type*} [Field Fq]
    (f : PowerSeries Fq) :
    (equivLaurentX Fq).symm (f : LaurentSeries Fq) ∈
      (placeX Fq).completionPlace.integers := by
  rw [← (placeX Fq).exists_powerSeries_eq_completionEquivLaurentSeries_iff_mem_integers
    (by rw [Place.degree_adicOfIrreducible]; simp)
    (Place.ord_adicOfIrreducible_X_self (k := Fq))]
  exact ⟨f, ((equivLaurentX Fq).apply_symm_apply (f : LaurentSeries Fq)).symm⟩

/-- A nonzero formal power series with zero constant term has positive `X`-adic order under
`(equivLaurentX Fq).symm`. -/
theorem ord_equivLaurentX_symm_pos {Fq : Type*} [Field Fq]
    {P : PowerSeries Fq} (hP0 : P ≠ 0) (hP_coeff : PowerSeries.coeff 0 P = 0) :
    0 < (placeX Fq).completionPlace.ord ((equivLaurentX Fq).symm (P : LaurentSeries Fq)) := by
  have hπ_ne : (equivLaurentX Fq).symm (P : LaurentSeries Fq) ≠ 0 := fun h0 ↦
    hP0 (HahnSeries.ofPowerSeries_injective (by
      have h := congrArg (equivLaurentX Fq) h0
      rw [AlgEquiv.apply_symm_apply, map_zero] at h
      exact h.trans (map_zero (HahnSeries.ofPowerSeries ℤ Fq)).symm))
  rw [← (placeX Fq).completionPlace.valuation_lt_one_iff_ord_pos hπ_ne,
    ← valuation_equivLaurentX, AlgEquiv.apply_symm_apply,
    TauCeti.LaurentSeries.valuation_coe hP0, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  obtain ⟨Q, hQ⟩ := (PowerSeries.X_dvd_iff (R := Fq)).mpr
    (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff])
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 (by rw [hQ, h0, mul_zero])
  have hord_pos : 0 < P.order := by
    rw [hQ, PowerSeries.order_mul, PowerSeries.order_X]
    exact lt_of_lt_of_le (by decide : (0 : ENat) < 1) le_self_add
  have htoNat_pos : 0 < P.order.toNat := Nat.pos_of_ne_zero fun h0 ↦ by
    rcases ENat.toNat_eq_zero.mp h0 with h | h
    · rw [h] at hord_pos; exact lt_irrefl 0 hord_pos
    · exact hP0 (PowerSeries.order_eq_top.mp h)
  omega

/-- Transport of complete residue systems between `PowerSeries Fq` and `(placeX Fq).Completion`. -/
theorem isCompleteResidueSystem_equivPowerSeriesX_iff {Fq : Type*} [Field Fq]
    {Γ : Set (PowerSeries Fq)} {P : PowerSeries Fq} :
    PowerSeries.IsCompleteResidueSystem Fq Γ P ↔
      Place.IsCompleteResidueSystem (placeX Fq) (Set.image (embedPowerSeriesX Fq) Γ)
        ((equivLaurentX Fq).symm (P : LaurentSeries Fq)) := by
  let e := equivPowerSeriesX Fq
  rw [PowerSeries.isCompleteResidueSystem_iff, Place.isCompleteResidueSystem_def]
  constructor
  · intro hΓ
    refine ⟨by rintro _ ⟨f, _, rfl⟩; exact (e.symm f).2, fun x hx ↦ ?_⟩
    obtain ⟨γ, ⟨hγ, u, hdiff⟩, huniq⟩ := hΓ (e ⟨x, hx⟩)
    refine ⟨embedPowerSeriesX Fq γ, ⟨⟨γ, hγ, rfl⟩, embedPowerSeriesX Fq u, (e.symm u).2, ?_⟩, ?_⟩
    · apply (equivLaurentX Fq).injective
      have hd := congrArg (fun s : PowerSeries Fq ↦ (s : LaurentSeries Fq)) hdiff
      simp only [map_sub, map_mul] at hd
      rw [map_sub, map_mul, equivLaurentX_coe_symm_equivPowerSeriesX,
        equivLaurentX_coe_symm_equivPowerSeriesX, AlgEquiv.apply_symm_apply]
      change equivLaurentX Fq (⟨x, hx⟩ : (placeX Fq).completionPlace.integers) - _ = _
      rw [equivLaurentX_coe_integers]
      simpa [e] using hd
    · rintro _ ⟨⟨γ', hγ', rfl⟩, u', hu', hdiff'⟩
      have heq : γ' = γ := by
        refine huniq γ' ⟨hγ', e ⟨u', hu'⟩, ?_⟩
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Fq)
        have hd' := congrArg (equivLaurentX Fq) hdiff'
        simp only [map_sub, map_mul, equivLaurentX_coe_symm_equivPowerSeriesX,
          AlgEquiv.apply_symm_apply] at hd'
        change equivLaurentX Fq (⟨x, hx⟩ : (placeX Fq).completionPlace.integers) - _ =
          _ * equivLaurentX Fq (⟨u', hu'⟩ : (placeX Fq).completionPlace.integers) at hd'
        rw [equivLaurentX_coe_integers, equivLaurentX_coe_integers] at hd'
        simpa [e] using hd'
      subst heq; rfl
  · rintro ⟨_, hΓ⟩ f
    obtain ⟨γ_c, ⟨⟨γ, hγ, rfl⟩, u_c, hu_c, hdiff⟩, huniq⟩ := hΓ (e.symm f) (e.symm f).2
    refine ⟨γ, ⟨hγ, e ⟨u_c, hu_c⟩, ?_⟩, ?_⟩
    · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Fq)
      have hd := congrArg (equivLaurentX Fq) hdiff
      simp only [map_sub, map_mul, equivLaurentX_coe_symm_equivPowerSeriesX,
        AlgEquiv.apply_symm_apply] at hd
      change equivLaurentX Fq ((e.symm f : (placeX Fq).completionPlace.integers) :
        (placeX Fq).Completion) - _ =
        _ * equivLaurentX Fq (⟨u_c, hu_c⟩ : (placeX Fq).completionPlace.integers) at hd
      rw [equivLaurentX_coe_integers, equivLaurentX_coe_integers, AlgEquiv.apply_symm_apply] at hd
      simpa [e] using hd
    · rintro γ' ⟨hγ', u', hdiff'⟩
      have heq := huniq (embedPowerSeriesX Fq γ')
        ⟨⟨γ', hγ', rfl⟩, embedPowerSeriesX Fq u', (e.symm u').2, ?_⟩
      · exact e.symm.injective (Subtype.ext heq)
      · apply (equivLaurentX Fq).injective
        have hd' := congrArg (fun s : PowerSeries Fq ↦ (s : LaurentSeries Fq)) hdiff'
        simp only [map_sub, map_mul] at hd'
        rw [map_sub, map_mul, equivLaurentX_coe_symm_equivPowerSeriesX,
          equivLaurentX_coe_symm_equivPowerSeriesX, equivLaurentX_coe_symm_equivPowerSeriesX]
        simpa [e] using hd'

private lemma tendsto_sum_laurentSeries_iff_forall_sub_mem_filtration
    {k F Fs : Type*} [Field k] [Field F] [Algebra k F] [Field Fs] [Algebra k Fs]
    {P : Place k F} (e : P.Completion ≃ₐ[k] LaurentSeries Fs)
    (hval : ∀ w : P.Completion, (Valued.v (e w) : ℤᵐ⁰) = (Valued.v w : ℤᵐ⁰))
    {π : P.Completion} (hπ : 0 < P.completionPlace.ord π)
    {m : ℤ} {z : P.Completion} {a : ℕ → P.Completion}
    (ha_int : ∀ n, a n ∈ P.completionPlace.integers) :
    Filter.Tendsto
      (fun M ↦ ∑ n ∈ Finset.range M, e (a n) * e π ^ (m + (n : ℤ)))
      Filter.atTop (nhds (e z)) ↔
    ∀ N : ℕ, z - ∑ n ∈ Finset.range N, a n * π ^ (m + (n : ℤ)) ∈
      P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) := by
  have hsum_eq : ∀ M : ℕ, e (z - ∑ n ∈ Finset.range M, a n * π ^ (m + (n : ℤ))) =
      e z - ∑ n ∈ Finset.range M, e (a n) * e π ^ (m + (n : ℤ)) := fun M ↦ by
    simp only [map_sub, map_sum, map_mul, map_zpow₀]
  constructor
  · intro htend N
    let S : ℕ → P.Completion := fun M ↦ ∑ n ∈ Finset.range M, a n * π ^ (m + (n : ℤ))
    let L : ℤ := (m + (N : ℤ)) * P.completionPlace.ord π
    by_contra hnot
    rw [P.completionPlace.mem_filtration_iff, P.completionPlace_valuation _, ← hval] at hnot
    have hlt : WithZero.exp (-L) < (Valued.v (e (z - S N)) : ℤᵐ⁰) := lt_of_not_ge hnot
    have hv_ne : (Valued.v (e (z - S N)) : ℤᵐ⁰) ≠ 0 :=
      ne_of_gt (lt_trans WithZero.exp_pos hlt)
    let vLS : Valuation (LaurentSeries Fs) ℤᵐ⁰ := Valued.v
    let γ₀ : vLS.ValueGroup₀ˣ :=
      Units.mk0 (vLS.restrict (e (z - S N))) (vLS.restrict_eq_zero_iff.not.mpr hv_ne)
    have hU : {w : LaurentSeries Fs | vLS.restrict (w - e z) < γ₀} ∈ nhds (e z) :=
      Valued.mem_nhds.mpr ⟨γ₀, fun _ hw ↦ hw⟩
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((Filter.tendsto_iff_forall_eventually_mem.mp htend) _ hU)
    let M : ℕ := max N M₀
    have hM_lt : (Valued.v (e z - e (S M)) : ℤᵐ⁰) < (Valued.v (e (z - S N)) : ℤᵐ⁰) := by
      have hm := hM₀ M (le_max_right N M₀)
      simp only [vLS, γ₀, Units.val_mk0, Set.mem_ofPred_eq, Valuation.restrict_lt_iff] at hm
      rw [Valuation.map_sub_swap]
      convert hm using 2
      simp [S, map_sum, map_mul, map_zpow₀]
    have hdiff : S M - S N ∈ P.completionPlace.filtration L := by
      dsimp [S, L]; rw [← Finset.sum_Ico_eq_sub _ (le_max_left N M₀)]
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hnN : N ≤ n := (Finset.mem_Ico.mp hn).1
      have hle : (m + (N : ℤ)) * P.completionPlace.ord π ≤
          (m + (n : ℤ)) * P.completionPlace.ord π :=
        mul_le_mul_of_nonneg_right (by omega) hπ.le
      refine P.completionPlace.filtration_antitone hle ?_
      have hord := P.completionPlace.mem_filtration_ord (π ^ (m + (n : ℤ)))
      rw [P.completionPlace.ord_zpow] at hord
      simpa using P.completionPlace.mul_mem_filtration
        (P.completionPlace.mem_filtration_zero_iff.mpr (ha_int n)) hord
    rw [P.completionPlace.mem_filtration_iff, P.completionPlace_valuation _, ← hval] at hdiff
    have hsplit : e (z - S N) = (e z - e (S M)) + e (S M - S N) := by
      rw [map_sub, map_sub]; ring
    have hmax := Valuation.map_add_le_max' (Valued.v : Valuation (LaurentSeries Fs) ℤᵐ⁰)
      (e z - e (S M)) (e (S M - S N))
    rw [← hsplit] at hmax
    exact not_lt_of_ge hmax (max_lt hM_lt (lt_of_le_of_lt hdiff hlt))
  · intro hfilt
    rw [Filter.tendsto_iff_forall_eventually_mem]; intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
    obtain ⟨K, hK⟩ := WithZero.exists_exp_neg_natCast_lt
      (MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ)
    refine (Filter.eventually_ge_atTop (K + (-m).toNat)).mono fun M hM ↦ hγ ?_
    have hKmM : (K : ℤ) ≤ m + (M : ℤ) := by omega
    have hKM : (K : ℤ) ≤ (m + (M : ℤ)) * P.completionPlace.ord π :=
      hKmM.trans (le_mul_of_one_le_right (by omega) hπ)
    have hmem := P.completionPlace.filtration_antitone hKM (hfilt M)
    rw [P.completionPlace.mem_filtration_iff, P.completionPlace_valuation _,
      ← hval, hsum_eq M, Valuation.map_sub_swap] at hmem
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    exact hmem.trans_lt hK

/-- Transport of `(Γ, P)`-expansions between `LaurentSeries Fq` and `(placeX Fq).Completion`. -/
theorem isExpansionFrom_equivLaurentX_iff {Fq : Type*} [Field Fq]
    {Γ : Set (PowerSeries Fq)} {P : PowerSeries Fq}
    (hP0 : P ≠ 0) (hP_coeff : PowerSeries.coeff 0 P = 0)
    {m : ℤ} {x : LaurentSeries Fq} {a : ℕ → PowerSeries Fq} :
    PowerSeries.IsExpansionFrom Fq Γ P m x a ↔
      Place.IsExpansionFrom (placeX Fq) (Set.image (embedPowerSeriesX Fq) Γ)
        ((equivLaurentX Fq).symm (P : LaurentSeries Fq)) m ((equivLaurentX Fq).symm x)
        (fun n ↦ embedPowerSeriesX Fq (a n)) := by
  have hπ_pos := ord_equivLaurentX_symm_pos hP0 hP_coeff
  have hΓ_sub : Set.image (embedPowerSeriesX Fq) Γ ⊆
      ((placeX Fq).completionPlace.integers : Set (placeX Fq).Completion) := by
    rintro _ ⟨f, _, rfl⟩; exact ((equivPowerSeriesX Fq).symm f).2
  rw [Place.isExpansionFrom_iff_forall_sub_mem_filtration hπ_pos hΓ_sub,
    PowerSeries.isExpansionFrom_iff]
  have ha_iff : (∀ n, a n ∈ Γ) ↔ ∀ n, embedPowerSeriesX Fq (a n) ∈
      Set.image (embedPowerSeriesX Fq) Γ :=
    ⟨fun ha n ↦ ⟨a n, ha n, rfl⟩, fun ha n ↦ by
      obtain ⟨f, hf, hfeq⟩ := ha n
      exact (equivPowerSeriesX Fq).symm.injective (Subtype.ext hfeq) ▸ hf⟩
  rw [ha_iff]
  refine and_congr_right fun _ ↦ ?_
  have htop := tendsto_sum_laurentSeries_iff_forall_sub_mem_filtration (equivLaurentX Fq)
    (fun w ↦ (valuation_equivLaurentX w).trans ((placeX Fq).completionPlace_valuation w))
    hπ_pos (fun n ↦ ((equivPowerSeriesX Fq).symm (a n)).2)
    (m := m) (z := (equivLaurentX Fq).symm x)
  simp only [equivLaurentX_coe_symm_equivPowerSeriesX, AlgEquiv.apply_symm_apply] at htop
  exact htop

/-- Coercion of `PowerSeries.X` into `LaurentSeries Fq` agrees with `algebraMap _ _ RatFunc.X`. -/
theorem powerSeriesX_coe_eq_ratFuncX (Fq : Type*) [Field Fq] :
    ((PowerSeries.X : PowerSeries Fq) : LaurentSeries Fq) =
      algebraMap (RatFunc Fq) (LaurentSeries Fq) RatFunc.X := by
  ext k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : k ≠ 1 := by omega
    simp [RatFunc.coe_X, h1]
  · simp [RatFunc.coe_X]
  · rcases eq_or_ne k 1 with rfl | hk1
    · simp [RatFunc.coe_X]
    · simp [RatFunc.coe_X, hk1]

private lemma algebraMap_ratFunc_polynomial {F : Type*} [Field F] (p : F[X]) :
    algebraMap (RatFunc F) (LaurentSeries F) (algebraMap F[X] (RatFunc F) p) =
      ((p : PowerSeries F) : LaurentSeries F) := by
  rw [← RatFunc.coePolynomial_eq_algebraMap]
  exact (RatFunc.coe_coe p).symm

private lemma laurentSeries_algebraMap_eq_C {K F : Type*} [CommSemiring K] [Field F]
    [Algebra K F] (x : K) :
    algebraMap K (LaurentSeries F) x = HahnSeries.C (algebraMap K F x) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C]

private lemma algebraMap_ratFunc_C {F : Type*} [Field F] (x : F) :
    algebraMap (RatFunc F) (LaurentSeries F) (algebraMap F[X] (RatFunc F) (Polynomial.C x)) =
      algebraMap F (LaurentSeries F) x := by
  rw [algebraMap_ratFunc_polynomial, Polynomial.coe_C, PowerSeries.coe_C,
    laurentSeries_algebraMap_eq_C (K := F), Algebra.algebraMap_self, RingHom.id_apply]

/-- `equivLaurentX Fq` intertwines `(placeX Fq).completionEmbedding` with the canonical embedding
`RatFunc Fq →+* LaurentSeries Fq`. -/
theorem equivLaurentX_completionEmbedding {Fq : Type*} [Field Fq] (r : RatFunc Fq) :
    equivLaurentX Fq ((placeX Fq).completionEmbedding r) =
      algebraMap (RatFunc Fq) (LaurentSeries Fq) r := by
  have hpoly : ∀ q : Fq[X],
      equivLaurentX Fq ((placeX Fq).completionEmbedding (algebraMap Fq[X] (RatFunc Fq) q)) =
        algebraMap (RatFunc Fq) (LaurentSeries Fq) (algebraMap Fq[X] (RatFunc Fq) q) := by
    intro q
    rw [algebraMap_ratFunc_polynomial q]
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.coe_add, hp₁, hp₂]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul,
        map_pow, map_pow, map_pow, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
        RatFunc.algebraMap_X, (placeX Fq).completionEmbedding.commutes,
        (equivLaurentX Fq).commutes, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coe_mul, PowerSeries.coe_C,
        PowerSeries.coe_pow]
      congr 1
      · rw [laurentSeries_algebraMap_eq_C (K := Fq), Algebra.algebraMap_self, RingHom.id_apply]
      · congr 1
        exact (placeX Fq).completionEquivLaurentSeries_uniformizer _ _
  rw [← RatFunc.num_div_denom r]
  simp only [map_div₀, hpoly]

private lemma isAlgebraic_map_of_ringHom {K L A B : Type*} [CommRing K] [CommRing L]
    [Ring A] [Ring B] [Algebra K A] [Algebra L B] (φ : K ≃+* L) (ψ : A →+* B)
    (hcomm : ∀ c : K, ψ (algebraMap K A c) = algebraMap L B (φ c))
    {z : A} (hz : IsAlgebraic K z) : IsAlgebraic L (ψ z) := by
  obtain ⟨p, hp0, hpe⟩ := hz; simp only [Polynomial.aeval_def] at hpe
  refine ⟨p.map φ.toRingHom, fun h0 ↦ hp0 (AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦
    φ.injective (by
      have hc := congrArg (fun q : L[X] ↦ q.coeff n) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      rw [Polynomial.coeff_zero, map_zero]; exact hc)), ?_⟩
  have hcomm' : (algebraMap L B).comp φ.toRingHom = ψ.comp (algebraMap K A) :=
    RingHom.ext fun c ↦ (hcomm c).symm
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm',
    ← Polynomial.hom_eval₂ p (algebraMap K A) ψ z]
  exact (congrArg ψ hpe).trans (map_zero ψ)

private lemma isAlgebraic_iff_of_ringEquiv {K L A B : Type*} [CommRing K] [CommRing L]
    [Ring A] [Ring B] [Algebra K A] [Algebra L B] (φ : K ≃+* L) (ψ : A ≃+* B)
    (hcomm : ∀ c : K, ψ (algebraMap K A c) = algebraMap L B (φ c)) (z : A) :
    IsAlgebraic K z ↔ IsAlgebraic L (ψ z) :=
  ⟨isAlgebraic_map_of_ringHom φ ψ.toRingHom hcomm, fun hz ↦ RingEquiv.symm_apply_apply ψ z ▸
    isAlgebraic_map_of_ringHom φ.symm ψ.symm.toRingHom (fun c ↦ ψ.injective (by
      change ψ (ψ.symm (algebraMap L B c)) = _
      rw [RingEquiv.apply_symm_apply, hcomm, RingEquiv.apply_symm_apply])) hz⟩

/-- An element `z ∈ (placeX Fq).Completion` is algebraic over `RatFunc Fq` if and only if
`equivLaurentX Fq z` is algebraic over `RatFunc Fq`. -/
theorem isAlgebraicOver_placeX_iff {Fq : Type*} [Field Fq] (z : (placeX Fq).Completion) :
    Place.IsAlgebraicOver (placeX Fq) z ↔ IsAlgebraic (RatFunc Fq) (equivLaurentX Fq z) := by
  let _ : Algebra (RatFunc Fq) (placeX Fq).Completion := (placeX Fq).completionEmbedding.toAlgebra
  let φ := AlgEquiv.ofInjectiveField (placeX Fq).completionEmbedding
  rw [Place.isAlgebraicOver_iff]
  exact (isAlgebraic_iff_of_ringEquiv φ.symm.toRingEquiv (RingEquiv.refl _)
    (fun c ↦ (congrArg Subtype.val (φ.apply_symm_apply c)).symm) z).trans
    (isAlgebraic_iff_of_ringEquiv (RingEquiv.refl _) (equivLaurentX Fq).toRingEquiv
      equivLaurentX_completionEmbedding z)

private lemma isAlgebraic_of_intermediateField_le {K A : Type*} [Field K] [Field A] [Algebra K A]
    {E₁ E₂ : IntermediateField K A} (hle : E₁ ≤ E₂) {z : A} (hz : IsAlgebraic E₁ z) :
    IsAlgebraic E₂ z :=
  let ⟨q, hq0, hqe⟩ := hz
  ⟨q.map (Subsemiring.inclusion hle), Polynomial.map_ne_zero hq0,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hqe⟩

private lemma ratFunc_algHom_ext {k A : Type*} [Field k] [Field A] [Algebra k A]
    (ψL ψR : RatFunc k →ₐ[k] A) (hX : ψL RatFunc.X = ψR RatFunc.X) (r : RatFunc k) :
    ψL r = ψR r := by
  have hpoly : ∀ q : k[X], ψL (algebraMap k[X] (RatFunc k) q) =
      ψR (algebraMap k[X] (RatFunc k) q) := by
    intro q; induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_algebraMap]
      simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply k k[X] (RatFunc k),
        RatFunc.algebraMap_X, ψL.commutes, ψR.commutes, hX]
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, hpoly, hpoly]

private lemma isAlgebraicOver_iff_isAlgebraic_ratFunc_residueField
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) [Algebra.IsSeparable k P.ResidueField] (hF : IsFunctionField k F)
    {t₀ : F} (ht₀_ord : P.ord t₀ = 1) (z : P.Completion) :
    Place.IsAlgebraicOver P z ↔
      IsAlgebraic (RatFunc P.ResidueField)
        (P.completionEquivLaurentSeriesResidueField
          (t := P.completionEmbedding t₀) (by rwa [P.ord_completionEmbedding]) z) := by
  have : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  have htr₀ : Transcendental k t₀ := P.transcendental_of_ord_ne_zero (by omega)
  have : FiniteDimensional k⟮t₀⟯ F := hF.finiteDimensional_adjoin htr₀
  let t₁ : P.Completion := P.completionEmbedding t₀
  have ht₁ : P.completionPlace.ord t₁ = 1 := by dsimp [t₁]; rwa [P.ord_completionEmbedding]
  let e := P.completionEquivLaurentSeriesResidueField ht₁
  have htr₁ : Transcendental k t₁ := by
    let _ : Algebra F P.Completion := P.completionEmbedding.toAlgebra
    exact (transcendental_algebraMap_iff P.completionEmbedding.injective).mpr htr₀
  have halg_t₁ : Place.IsAlgebraicOver P z ↔ IsAlgebraic k⟮t₁⟯ z := by
    have hle : k⟮t₁⟯ ≤ P.completionEmbedding.fieldRange := by
      rw [IntermediateField.adjoin_simple_le_iff]; dsimp [t₁]; exact ⟨t₀, rfl⟩
    let _ : Algebra k⟮t₁⟯ P.completionEmbedding.fieldRange :=
      RingHom.toAlgebra (Subsemiring.inclusion hle)
    have hc_mem : ∀ c : k⟮t₀⟯, P.completionEmbedding c.1 ∈ k⟮t₁⟯ := fun c ↦
      (IntermediateField.adjoin_simple_le_iff.mpr
        (IntermediateField.mem_adjoin_simple_self k t₁) :
          k⟮t₀⟯ ≤ k⟮t₁⟯.comap P.completionEmbedding) c.2
    let ψ₀ : k⟮t₀⟯ →+* k⟮t₁⟯ :=
      { toFun := fun c ↦ ⟨P.completionEmbedding c.1, hc_mem c⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b ↦ Subtype.ext (map_mul _ a.1 b.1)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b ↦ Subtype.ext (map_add _ a.1 b.1) }
    have hψ₀_inj : Function.Injective ψ₀ := fun a b h ↦
      Subtype.ext (P.completionEmbedding.injective (congrArg Subtype.val h))
    have halg_ext : Algebra.IsAlgebraic k⟮t₁⟯ P.completionEmbedding.fieldRange := by
      constructor; rintro ⟨z_rng, hz_rng⟩
      obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hz_rng
      obtain ⟨q, hq0, hqe⟩ := (Algebra.IsAlgebraic.of_finite k⟮t₀⟯ F).isAlgebraic y
      refine ⟨q.map ψ₀, fun h0 ↦ hq0 (AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦
        hψ₀_inj (by
          have hc := congrArg (fun r : k⟮t₁⟯[X] ↦ r.coeff n) h0
          rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
          rw [Polynomial.coeff_zero, map_zero]; exact hc)), Subtype.ext ?_⟩
      have hmap := (congrArg P.completionEmbedding.toRingHom hqe).trans (map_zero _)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at hmap
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      refine (Polynomial.hom_eval₂ q _ P.completionEmbedding.fieldRange.subtype _).trans ?_
      have hfg : P.completionEmbedding.fieldRange.subtype.comp
          ((algebraMap k⟮t₁⟯ P.completionEmbedding.fieldRange).comp ψ₀) =
          P.completionEmbedding.toRingHom.comp (algebraMap k⟮t₀⟯ F) :=
        RingHom.ext fun _ ↦ rfl
      rw [hfg]; exact hmap
    have : IsScalarTower k⟮t₁⟯ P.completionEmbedding.fieldRange P.Completion :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    rw [Place.isAlgebraicOver_iff]
    exact ⟨fun hz ↦ IsAlgebraic.restrictScalars k⟮t₁⟯ hz, isAlgebraic_of_intermediateField_le hle⟩
  let Fs := P.ResidueField
  let xLS : LaurentSeries Fs := algebraMap (RatFunc Fs) (LaurentSeries Fs) RatFunc.X
  have het₁ : e t₁ = xLS := by
    dsimp [e, xLS]
    rw [P.completionEquivLaurentSeriesResidueField_uniformizer ht₁, RatFunc.coe_X]
  have htr_xLS : Transcendental k xLS := fun halg ↦
    htr₁ ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp (het₁.symm ▸ halg))
  let w : LaurentSeries Fs := e z
  let φ₁ : k⟮t₁⟯ ≃ₐ[k] k⟮xLS⟯ :=
    (RatFunc.algEquivOfTranscendental t₁ htr₁).symm.trans
      (RatFunc.algEquivOfTranscendental xLS htr_xLS)
  have he_alg : IsAlgebraic k⟮t₁⟯ z ↔ IsAlgebraic k⟮xLS⟯ w :=
    isAlgebraic_iff_of_ringEquiv φ₁.toRingEquiv e.toRingEquiv (fun c ↦ by
      change e (c : P.Completion) = (φ₁ c : LaurentSeries Fs)
      obtain ⟨r, rfl⟩ := (RatFunc.algEquivOfTranscendental t₁ htr₁).surjective c
      let ψL : RatFunc k →ₐ[k] LaurentSeries Fs :=
        e.toAlgHom.comp (k⟮t₁⟯.val.comp (RatFunc.algEquivOfTranscendental t₁ htr₁).toAlgHom)
      let ψR : RatFunc k →ₐ[k] LaurentSeries Fs :=
        k⟮xLS⟯.val.comp (RatFunc.algEquivOfTranscendental xLS htr_xLS).toAlgHom
      have hX : ψL RatFunc.X = ψR RatFunc.X := by
        change e ((RatFunc.algEquivOfTranscendental t₁ htr₁) RatFunc.X : P.Completion) =
          ((RatFunc.algEquivOfTranscendental xLS htr_xLS) RatFunc.X : LaurentSeries Fs)
        rw [RatFunc.algEquivOfTranscendental_X, RatFunc.algEquivOfTranscendental_X, het₁]
      simpa [φ₁, ψL, ψR] using ratFunc_algHom_ext ψL ψR hX r) z
  have hFs_comm : ∀ c : k,
      algebraMap Fs (LaurentSeries Fs) (algebraMap k Fs c) =
        algebraMap k (LaurentSeries Fs) c := fun c ↦ by
    rw [laurentSeries_algebraMap_eq_C (K := Fs), Algebra.algebraMap_self, RingHom.id_apply,
      laurentSeries_algebraMap_eq_C (K := k) (F := Fs)]
  let φ_Fs : Fs →ₐ[k] LaurentSeries Fs :=
    { algebraMap Fs (LaurentSeries Fs) with commutes' := hFs_comm }
  let ratSub : Subfield (LaurentSeries Fs) :=
    (algebraMap (RatFunc Fs) (LaurentSeries Fs)).fieldRange
  let ratSub_k : IntermediateField k (LaurentSeries Fs) :=
    { ratSub with
      algebraMap_mem' := fun c ↦
        ⟨algebraMap Fs[X] (RatFunc Fs) (Polynomial.C (algebraMap k Fs c)), by
          rw [algebraMap_ratFunc_C, hFs_comm]⟩ }
  let φR : RatFunc Fs ≃+* ratSub_k :=
    { toFun := fun r ↦ ⟨algebraMap (RatFunc Fs) (LaurentSeries Fs) r, ⟨r, rfl⟩⟩
      invFun := fun y ↦ Classical.choose y.2
      left_inv := fun r ↦ (RingHom.injective (algebraMap (RatFunc Fs) (LaurentSeries Fs)))
        (Classical.choose_spec (⟨r, rfl⟩ :
          algebraMap (RatFunc Fs) (LaurentSeries Fs) r ∈ ratSub))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  have halg_rat : IsAlgebraic (RatFunc Fs) w ↔ IsAlgebraic ratSub_k w :=
    isAlgebraic_iff_of_ringEquiv φR (RingEquiv.refl _) (fun _ ↦ rfl) w
  have hle_rat : k⟮xLS⟯ ≤ ratSub_k :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨RatFunc.X, rfl⟩
  let _ : Algebra k⟮xLS⟯ ratSub_k := RingHom.toAlgebra (Subsemiring.inclusion hle_rat)
  have halg_rat_ext : Algebra.IsAlgebraic k⟮xLS⟯ ratSub_k := by
    constructor; rintro ⟨_, ⟨r, rfl⟩⟩
    have hmem_alg : (algebraMap (RatFunc Fs) (LaurentSeries Fs) r) ∈
        algebraicClosure k⟮xLS⟯ (LaurentSeries Fs) := by
      have hpoly_alg : ∀ q : Fs[X],
          (algebraMap (RatFunc Fs) (LaurentSeries Fs) (algebraMap Fs[X] (RatFunc Fs) q)) ∈
            algebraicClosure k⟮xLS⟯ (LaurentSeries Fs) := by
        intro q; induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add]; exact add_mem hp₁ hp₂
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
            algebraMap_ratFunc_C, RatFunc.algebraMap_X]
          refine mul_mem ?_ (pow_mem ?_ n)
          · rw [mem_algebraicClosure_iff]
            obtain ⟨p, hp0, hpe⟩ :=
              ((Algebra.IsAlgebraic.of_finite k Fs).isAlgebraic c).algHom φ_Fs
            refine ⟨p.map (algebraMap k k⟮xLS⟯), Polynomial.map_ne_zero hp0, ?_⟩
            have hcomp : (algebraMap k⟮xLS⟯ (LaurentSeries Fs)).comp (algebraMap k k⟮xLS⟯) =
                algebraMap k (LaurentSeries Fs) :=
              RingHom.ext fun _ ↦ rfl
            rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
            simpa [Polynomial.aeval_def, φ_Fs] using hpe
          · rw [mem_algebraicClosure_iff]
            exact isAlgebraic_algebraMap
              (⟨xLS, IntermediateField.mem_adjoin_simple_self k xLS⟩ : k⟮xLS⟯)
      rw [← RatFunc.num_div_denom r, map_div₀]
      exact (algebraicClosure k⟮xLS⟯ (LaurentSeries Fs)).toSubfield.div_mem
        (hpoly_alg (RatFunc.num r)) (hpoly_alg (RatFunc.denom r))
    obtain ⟨q, hq0, hqe⟩ := mem_algebraicClosure_iff.mp hmem_alg
    refine ⟨q, hq0, Subtype.ext ?_⟩
    have hqe' : Polynomial.eval₂ (algebraMap k⟮xLS⟯ (LaurentSeries Fs))
        (algebraMap (RatFunc Fs) (LaurentSeries Fs) r) q = 0 := by
      rwa [Polynomial.aeval_def] at hqe
    rw [Polynomial.aeval_def]
    refine (Polynomial.hom_eval₂ q (algebraMap k⟮xLS⟯ ratSub_k) ratSub_k.val.toRingHom _).trans ?_
    have hfg : ratSub_k.val.toRingHom.comp (algebraMap k⟮xLS⟯ ratSub_k) =
        algebraMap k⟮xLS⟯ (LaurentSeries Fs) :=
      RingHom.ext fun _ ↦ rfl
    rw [hfg]; exact hqe'
  have : IsScalarTower k⟮xLS⟯ ratSub_k (LaurentSeries Fs) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have halg_xLS_ratSub : IsAlgebraic k⟮xLS⟯ w ↔ IsAlgebraic ratSub_k w :=
    ⟨isAlgebraic_of_intermediateField_le hle_rat,
      fun hz ↦ IsAlgebraic.restrictScalars k⟮xLS⟯ hz⟩
  exact halg_t₁.trans (he_alg.trans (halg_xLS_ratSub.trans halg_rat.symm))

private lemma isExpansionFrom_residueField_iff {k F : Type*} [Field k] [Field F] [Algebra k F]
    (P : Place k F) [Algebra.IsSeparable k P.ResidueField]
    {t : P.Completion} (ht : P.completionPlace.ord t = 1)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : Γ ⊆ (P.completionPlace.integers : Set P.Completion))
    {m : ℤ} {z : P.Completion} {a : ℕ → P.completionPlace.integers} :
    Place.IsExpansionFrom P Γ π m z (fun n ↦ (a n : P.Completion)) ↔
      PowerSeries.IsExpansionFrom P.ResidueField
        (Set.image (P.completionIntegersEquivPowerSeriesResidueField ht)
          {u : P.completionPlace.integers | (u : P.Completion) ∈ Γ})
        (P.completionIntegersEquivPowerSeriesResidueField ht
          ⟨π, P.completionPlace.mem_integers_iff_ord_nonneg.mpr hπ.le⟩)
        m (P.completionEquivLaurentSeriesResidueField ht z)
        (fun n ↦ P.completionIntegersEquivPowerSeriesResidueField ht (a n)) := by
  let e := P.completionEquivLaurentSeriesResidueField ht
  let e_int := P.completionIntegersEquivPowerSeriesResidueField ht
  let P_ps := e_int ⟨π, P.completionPlace.mem_integers_iff_ord_nonneg.mpr hπ.le⟩
  let Γ_ps := Set.image e_int {u : P.completionPlace.integers | (u : P.Completion) ∈ Γ}
  have hP_coe : (P_ps : LaurentSeries P.ResidueField) = e π :=
    (P.completionEquivLaurentSeriesResidueField_apply_integer ht _).symm
  rw [Place.isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ, PowerSeries.isExpansionFrom_iff]
  have ha_iff : (∀ n, (a n : P.Completion) ∈ Γ) ↔ ∀ n, e_int (a n) ∈ Γ_ps :=
    ⟨fun ha n ↦ ⟨a n, ha n, rfl⟩, fun ha n ↦ by
      obtain ⟨u, hu, heq⟩ := ha n
      exact (congrArg Subtype.val (e_int.injective heq) : (u : P.Completion) = a n) ▸ hu⟩
  rw [ha_iff]
  refine and_congr_right fun _ ↦ ?_
  have ha_coe : ∀ n, (e_int (a n) : LaurentSeries P.ResidueField) = e (a n) :=
    fun n ↦ (P.completionEquivLaurentSeriesResidueField_apply_integer ht (a n)).symm
  rw [← tendsto_sum_laurentSeries_iff_forall_sub_mem_filtration e
    (fun w ↦ (P.valuation_completionEquivLaurentSeriesResidueField ht w).trans
      (P.completionPlace_valuation w))
    hπ (fun n ↦ (a n).2)]
  change _ ↔ Filter.Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
      (e_int (a n) : LaurentSeries P.ResidueField) *
        (P_ps : LaurentSeries P.ResidueField) ^ (m + (n : ℤ)))
    Filter.atTop (nhds (e z))
  simp_rw [ha_coe, hP_coe]

/-- Transport of Property B between `LaurentSeries Fq` and `(placeX Fq).Completion`. -/
theorem powerSeries_hasPropertyB_iff_placeX {Fq : Type*} [Field Fq] [Finite Fq]
    (p : ℕ) [Fact p.Prime]
    {Γ : Set (PowerSeries Fq)} {P : PowerSeries Fq}
    (hP0 : P ≠ 0) (hP_coeff : PowerSeries.coeff 0 P = 0)
    (hΓ : PowerSeries.IsCompleteResidueSystem Fq Γ P) :
    PowerSeries.HasPropertyB Fq p Γ P ↔
      Place.HasPropertyB (placeX Fq) p
        (Set.image (embedPowerSeriesX Fq) Γ)
        ((equivLaurentX Fq).symm (P : LaurentSeries Fq)) := by
  classical
  let emb : PowerSeries Fq → (placeX Fq).Completion := embedPowerSeriesX Fq
  let proj : (placeX Fq).Completion → PowerSeries Fq := fun w ↦
    if hw : w ∈ (placeX Fq).completionPlace.integers then equivPowerSeriesX Fq ⟨w, hw⟩ else 0
  have hproj_emb : ∀ f : PowerSeries Fq, proj (emb f) = f := fun f ↦ by
    dsimp only [proj, emb, embedPowerSeriesX]
    rw [dite_eq_left ((equivPowerSeriesX Fq).symm f).2, AlgEquiv.apply_symm_apply]
  rw [PowerSeries.hasPropertyB_iff,
    Place.hasPropertyB_iff_forall_isExpansionFrom (IsFunctionField.ratFunc Fq)
      (ord_equivLaurentX_symm_pos hP0 hP_coeff)
      (isCompleteResidueSystem_equivPowerSeriesX_iff.mp hΓ)]
  constructor
  · intro hB z m a ha
    have ha_mem : ∀ n, a n ∈ Set.image emb Γ :=
      ((Place.isExpansionFrom_iff_forall_sub_mem_filtration
        (ord_equivLaurentX_symm_pos hP0 hP_coeff)
        (by rintro _ ⟨f, _, rfl⟩; exact ((equivPowerSeriesX Fq).symm f).2)).mp ha).1
    have ha_eq : ∀ n, embedPowerSeriesX Fq (proj (a n)) = a n := fun n ↦ by
      obtain ⟨f, _, hf_eq⟩ := ha_mem n; rw [← hf_eq, hproj_emb]
    have ha_eq_fun : (fun n ↦ embedPowerSeriesX Fq (proj (a n))) = a := funext ha_eq
    have ha_ps : PowerSeries.IsExpansionFrom Fq Γ P m (equivLaurentX Fq z)
        (fun n ↦ proj (a n)) := by
      rw [isExpansionFrom_equivLaurentX_iff hP0 hP_coeff, AlgEquiv.symm_apply_apply, ha_eq_fun]
      exact ha
    have hiff := hB (equivLaurentX Fq z) m (fun n ↦ proj (a n)) ha_ps
    rw [← isAlgebraicOver_placeX_iff] at hiff
    rw [hiff]
    exact ⟨fun haut ↦ ha_eq_fun ▸ TauCeti.IsAutomatic.map haut emb,
      fun haut ↦ TauCeti.IsAutomatic.map haut proj⟩
  · intro h x m a ha
    have ha_c := (isExpansionFrom_equivLaurentX_iff hP0 hP_coeff).mp ha
    have hiff := h ((equivLaurentX Fq).symm x) m (fun n ↦ emb (a n)) ha_c
    rw [isAlgebraicOver_placeX_iff, AlgEquiv.apply_symm_apply] at hiff
    rw [hiff]
    exact ⟨fun haut ↦ by
      simpa [Function.comp_def, hproj_emb] using TauCeti.IsAutomatic.map haut proj,
     fun haut ↦ TauCeti.IsAutomatic.map haut emb⟩

/-- For every prime `p`, `Place.PropertyBConjecture` holds across all places of global function
fields of characteristic `p` if and only if `PowerSeries.PropertyBConjecture` holds across all
finite fields of characteristic `p`. -/
theorem propertyBConjecture_iff_powerSeries.{u} (p : ℕ) [Fact p.Prime] :
    (∀ (k F : Type u) [Field k] [Finite k] [CharP k p] [Field F] [Algebra k F]
        (P : Place k F), IsFunctionField k F → Place.PropertyBConjecture P p) ↔
    (∀ (Fs : Type u) [Field Fs] [Finite Fs] [CharP Fs p],
      PowerSeries.PropertyBConjecture Fs p) := by
  classical
  constructor
  · intro h12 Fs _ _ _
    rw [PowerSeries.propertyBConjecture_iff]
    intro P_ps Γ_ps ⟨hP0, hP_coeff⟩ hΓ_ps
    let vX := placeX Fs
    let emb : PowerSeries Fs → vX.Completion := embedPowerSeriesX Fs
    have hinst := h12 Fs (RatFunc Fs) vX (IsFunctionField.ratFunc Fs)
    rw [Place.propertyBConjecture_iff] at hinst
    have hinst' := hinst (Set.image emb Γ_ps)
      ((equivLaurentX Fs).symm (P_ps : LaurentSeries Fs))
      (ord_equivLaurentX_symm_pos hP0 hP_coeff)
      (isCompleteResidueSystem_equivPowerSeriesX_iff.mp hΓ_ps)
    rw [powerSeries_hasPropertyB_iff_placeX p hP0 hP_coeff hΓ_ps, hinst',
      isAlgebraicOver_placeX_iff, AlgEquiv.apply_symm_apply]
    refine and_congr_right fun _ ↦ ⟨fun h γ hγ ↦ ?_, fun h _ ⟨γ, hγ, hγ_eq⟩ ↦ ?_⟩
    · have h1 := h (emb γ) (Set.mem_image_of_mem emb hγ)
      rwa [isAlgebraicOver_placeX_iff, equivLaurentX_coe_symm_equivPowerSeriesX] at h1
    · rw [← hγ_eq, isAlgebraicOver_placeX_iff, equivLaurentX_coe_symm_equivPowerSeriesX]
      exact h γ hγ
  · intro h12' k F _ _ _ _ _ P hF
    rw [Place.propertyBConjecture_iff]
    intro Γ π hπ hΓ
    have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
    let Fs := P.ResidueField
    have : FiniteDimensional k Fs := P.finiteDimensional_residueField hF
    have : Finite Fs := Module.finite_of_finite k
    have : CharP Fs p := charP_of_injective_algebraMap (algebraMap k Fs).injective p
    have : PerfectField k := inferInstance
    have : Algebra.IsAlgebraic k Fs := Algebra.IsAlgebraic.of_finite k Fs
    have : Algebra.IsSeparable k Fs := inferInstance
    obtain ⟨t₀, _, ht₀_ord⟩ := P.exists_ne_zero_ord_eq 1
    have ht₁ : P.completionPlace.ord (P.completionEmbedding t₀) = 1 := by
      rwa [P.ord_completionEmbedding]
    let e := P.completionEquivLaurentSeriesResidueField ht₁
    let e_int := P.completionIntegersEquivPowerSeriesResidueField ht₁
    have h_apply_int : ∀ u : P.completionPlace.integers,
        (e_int u : LaurentSeries Fs) = e u :=
      fun u ↦ (P.completionEquivLaurentSeriesResidueField_apply_integer ht₁ u).symm
    let P_ps : PowerSeries Fs :=
      e_int ⟨π, P.completionPlace.mem_integers_iff_ord_nonneg.mpr hπ.le⟩
    have hP_coe : (P_ps : LaurentSeries Fs) = e π := h_apply_int _
    have hP0 : P_ps ≠ 0 := fun h0 ↦ by
      have hπ0' : π = 0 := e.injective
        (by rw [← hP_coe, h0, map_zero (HahnSeries.ofPowerSeries ℤ Fs), map_zero])
      exact hπ0 hπ0'
    have hP_coeff : PowerSeries.coeff 0 P_ps = 0 := by
      by_contra hc0
      have hcoeff0 : (P_ps : LaurentSeries Fs).coeff 0 ≠ 0 := by
        simpa [PowerSeries.coeff_coe] using hc0
      have hord_le : (P_ps : LaurentSeries Fs).order ≤ 0 :=
        HahnSeries.order_le_of_coeff_ne_zero hcoeff0
      have hP_ls_ne : (P_ps : LaurentSeries Fs) ≠ 0 :=
        fun h0 ↦ hP0 (HahnSeries.ofPowerSeries_injective
          (h0.trans (map_zero (HahnSeries.ofPowerSeries ℤ Fs)).symm))
      have hval_ge : (1 : ℤᵐ⁰) ≤ Valued.v (P_ps : LaurentSeries Fs) := by
        rw [TauCeti.LaurentSeries.valuation_eq_exp_neg_order hP_ls_ne,
          ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega
      have hval_lt : Valued.v (P_ps : LaurentSeries Fs) < 1 := by
        rw [hP_coe, P.valuation_completionEquivLaurentSeriesResidueField ht₁]
        exact (P.completionPlace.valuation_lt_one_iff_ord_pos hπ0).mpr hπ
      exact not_lt_of_ge hval_ge hval_lt
    let Γ_ps : Set (PowerSeries Fs) :=
      Set.image e_int {u : P.completionPlace.integers | (u : P.Completion) ∈ Γ}
    have hΓ_ps : PowerSeries.IsCompleteResidueSystem Fs Γ_ps P_ps := by
      rw [PowerSeries.isCompleteResidueSystem_iff]
      intro f
      obtain ⟨γ, ⟨hγ, u, hu, hdiff⟩, huniq⟩ :=
        ((Place.isCompleteResidueSystem_def _ _ _).mp hΓ).2
          (e_int.symm f : P.Completion) (e_int.symm f).2
      let γ_int : P.completionPlace.integers := ⟨γ, hΓ.subset_integers hγ⟩
      refine ⟨e_int γ_int, ⟨⟨γ_int, hγ, rfl⟩, e_int ⟨u, hu⟩, ?_⟩, ?_⟩
      · apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := Fs)
        rw [map_sub, map_mul, ← AlgEquiv.apply_symm_apply e_int f,
          h_apply_int (e_int.symm f), h_apply_int γ_int, hP_coe, h_apply_int ⟨u, hu⟩,
          ← map_mul, ← map_sub, hdiff]
      · rintro _ ⟨⟨γ', hγ', rfl⟩, u', hdiff'⟩
        have heq := huniq γ'.1 ⟨hγ', (e_int.symm u' : P.Completion), (e_int.symm u').2, ?_⟩
        · exact congrArg e_int (Subtype.ext heq)
        · apply e.injective
          have hd := congrArg (fun s : PowerSeries Fs ↦ (s : LaurentSeries Fs)) hdiff'
          rw [map_sub, map_mul, ← AlgEquiv.apply_symm_apply e_int f,
            h_apply_int (e_int.symm f), h_apply_int γ', hP_coe,
            ← AlgEquiv.apply_symm_apply e_int u', h_apply_int (e_int.symm u')] at hd
          simpa [map_sub, map_mul] using hd
    have hB_iff : Place.HasPropertyB P p Γ π ↔ PowerSeries.HasPropertyB Fs p Γ_ps P_ps := by
      let proj_c : P.Completion → PowerSeries Fs := fun w ↦
        if hw : w ∈ P.completionPlace.integers then e_int ⟨w, hw⟩ else 0
      rw [Place.hasPropertyB_iff_forall_isExpansionFrom hF hπ hΓ, PowerSeries.hasPropertyB_iff]
      constructor
      · intro hB x m a ha
        let a_int : ℕ → P.completionPlace.integers := fun n ↦ e_int.symm (a n)
        have ha_place : Place.IsExpansionFrom P Γ π m (e.symm x)
            (fun n ↦ (a_int n : P.Completion)) := by
          rw [isExpansionFrom_residueField_iff P ht₁ hπ hΓ.subset_integers]
          change PowerSeries.IsExpansionFrom Fs Γ_ps P_ps m (e (e.symm x))
            (fun n ↦ e_int (a_int n))
          have ha_eq : (fun n ↦ e_int (a_int n)) = a :=
            funext fun n ↦ AlgEquiv.apply_symm_apply e_int (a n)
          rwa [AlgEquiv.apply_symm_apply e x, ha_eq]
        have hiff := hB (e.symm x) m (fun n ↦ (a_int n : P.Completion)) ha_place
        rw [isAlgebraicOver_iff_isAlgebraic_ratFunc_residueField P hF ht₀_ord,
          AlgEquiv.apply_symm_apply] at hiff
        rw [hiff]
        have hproj_a : (fun n ↦ proj_c (a_int n : P.Completion)) = a := funext fun n ↦ by
          dsimp only [proj_c, a_int]
          rw [dite_eq_left (e_int.symm (a n)).2, AlgEquiv.apply_symm_apply]
        exact ⟨fun haut ↦ hproj_a ▸ TauCeti.IsAutomatic.map haut proj_c,
          fun haut ↦ TauCeti.IsAutomatic.map haut
            (fun s : PowerSeries Fs ↦ (e_int.symm s : P.Completion))⟩
      · intro hB_ps z m a ha
        have ha_mem : ∀ n, a n ∈ Γ :=
          ((Place.isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers).mp ha).1
        let a_int : ℕ → P.completionPlace.integers := fun n ↦
          ⟨a n, hΓ.subset_integers (ha_mem n)⟩
        have ha_ps : PowerSeries.IsExpansionFrom Fs Γ_ps P_ps m (e z)
            (fun n ↦ e_int (a_int n)) :=
          (isExpansionFrom_residueField_iff P ht₁ hπ hΓ.subset_integers).mp ha
        have hiff := hB_ps (e z) m (fun n ↦ e_int (a_int n)) ha_ps
        rw [← isAlgebraicOver_iff_isAlgebraic_ratFunc_residueField P hF ht₀_ord] at hiff
        rw [hiff]
        have hproj_a : (fun n ↦ proj_c (a n)) = fun n ↦ e_int (a_int n) :=
          funext fun n ↦ dite_eq_left (hΓ.subset_integers (ha_mem n))
        have ha_back : (fun n ↦ (e_int.symm (e_int (a_int n)) : P.Completion)) = a :=
          funext fun n ↦ by simp [a_int]
        exact ⟨fun haut ↦ ha_back ▸ TauCeti.IsAutomatic.map haut
            (fun s : PowerSeries Fs ↦ (e_int.symm s : P.Completion)),
          fun haut ↦ hproj_a ▸ TauCeti.IsAutomatic.map haut proj_c⟩
    have hinst :=
      (PowerSeries.propertyBConjecture_iff.mp (h12' Fs)) P_ps Γ_ps ⟨hP0, hP_coeff⟩ hΓ_ps
    have halg_int : ∀ u : P.completionPlace.integers,
        Place.IsAlgebraicOver P u ↔ IsAlgebraic (RatFunc Fs) (e_int u : LaurentSeries Fs) :=
      fun u ↦ by
        rw [← P.completionEquivLaurentSeriesResidueField_apply_integer ht₁,
          ← isAlgebraicOver_iff_isAlgebraic_ratFunc_residueField P hF ht₀_ord]
    rw [hB_iff, hinst, hP_coe,
      ← isAlgebraicOver_iff_isAlgebraic_ratFunc_residueField P hF ht₀_ord]
    refine and_congr_right fun _ ↦ ⟨fun h γ hγ ↦ ?_, fun h _ ⟨u, hu, hγ_eq⟩ ↦ ?_⟩
    · let u : P.completionPlace.integers := ⟨γ, hΓ.subset_integers hγ⟩
      exact (halg_int u).mpr (h (e_int u) ⟨u, hγ, rfl⟩)
    · exact hγ_eq ▸ (halg_int u).mp (h u.1 hu)

end Papers.arxiv_2404_09175
