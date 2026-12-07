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

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Topology.Algebra.Valued.LocallyCompact
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Compactness of `v`-adic integers and local compactness of `v`-adic completions

This module formalizes Section 5.2.1 ("Compactness of the `v`-adic ring of integers") of
Salvatore Mercuri, *Formalising the local compactness of the adele ring* (`arXiv:2405.19270v4`).

Given a Dedekind domain `R` with field of fractions `K` and a height-one prime `v`, let `K_v`
denote `v.adicCompletion K` and `𝒪_v` denote `v.adicCompletionIntegers K`. When the residue field
`R ⧸ v` is finite, `𝒪_v` is compact and `K_v` is locally compact.

## Main declarations

* `Papers.arxiv_2405_19270.adicCompletionIntegers_isClosed`: `𝒪_v` is closed in `K_v`.
* `Papers.arxiv_2405_19270.isUniformizer_adicCompletionIntegers_iff`: characterization of
  uniformizers in `𝒪_v` by valuation `WithZero.exp (-1)`.
* `Papers.arxiv_2405_19270.piAdicRemainder`,
  `Papers.arxiv_2405_19270.piQuotientStep`,
  `Papers.arxiv_2405_19270.piAdicDigit`,
  `Papers.arxiv_2405_19270.forall_piAdicDigit_eq_iff`,
  `Papers.arxiv_2405_19270.toFiniteCoeffs`,
  `Papers.arxiv_2405_19270.toFiniteCoeffs_injective`: explicit `n`-digit `π`-adic expansion map
  `𝒪_v ⧸ 𝔪_v ^ n → Fin n → 𝒪_v ⧸ 𝔪_v` and proof of its injectivity.
* `Papers.arxiv_2405_19270.quotient_maximalIdeal_pow_finite` and
  `Papers.arxiv_2405_19270.quotient_valuedMaximalIdeal_pow_finite`: finiteness of `𝒪_v ⧸ 𝔪_v ^ n`
  when `R ⧸ v` is finite.
* `Papers.arxiv_2405_19270.adicCompletionIntegers_totallyBounded`: total boundedness of `𝒪_v` in
  `K_v` when `R ⧸ v` is finite.
* `Papers.arxiv_2405_19270.adicCompletionIntegers_isCompact`,
  `Papers.arxiv_2405_19270.adicCompletionIntegers_compactSpace`,
  `Papers.arxiv_2405_19270.numberFieldAdicCompletionIntegers_isCompact`,
  `Papers.arxiv_2405_19270.numberFieldAdicCompletionIntegers_compactSpace`: compactness of `𝒪_v`.
* `Papers.arxiv_2405_19270.adicCompletion_isCompact_nhds_zero`,
  `Papers.arxiv_2405_19270.adicCompletion_locallyCompactSpace`,
  `Papers.arxiv_2405_19270.numberFieldAdicCompletion_locallyCompactSpace`: local compactness of
  `K_v`.

## Source correspondence

* Theorem 5.5: `adicCompletionIntegers_isCompact`,
  `adicCompletionIntegers_compactSpace`, `numberFieldAdicCompletionIntegers_isCompact`, and
  `numberFieldAdicCompletionIntegers_compactSpace`.
* Theorem 5.6: `adicCompletion_locallyCompactSpace` and
  `numberFieldAdicCompletion_locallyCompactSpace`.
-/

@[expose] public section

namespace Papers.arxiv_2405_19270

open IsDedekindDomain WithZero
open scoped NumberField Valued

section ClosedAndUniformizer

/-- The ring of integers `𝒪_v` of the `v`-adic completion `K_v` is closed in `K_v`, since it is
an open additive subgroup of `K_v`. -/
theorem adicCompletionIntegers_isClosed
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    IsClosed (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have hopen : IsOpen ((v.adicCompletionIntegers K).toSubring.toAddSubgroup :
      Set (v.adicCompletion K)) :=
    Valued.isOpen_valuationSubring (v.adicCompletion K)
  exact AddSubgroup.isClosed_of_isOpen _ hopen

/-- An element `π` of `𝒪_v` is a uniformizer for the valuation on `K_v` if and only if its
valuation is `WithZero.exp (-1)`. -/
theorem isUniformizer_adicCompletionIntegers_iff
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    (π : v.adicCompletionIntegers K) :
    Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1 ↔
      Valued.v (π : v.adicCompletion K) = exp (-1) :=
  TauCeti.isUniformizer_adicCompletion_iff

end ClosedAndUniformizer

section PiAdicExpansion

/-- Canonical residue representative in `𝒪_v` of `x : 𝒪_v` modulo the maximal ideal of `𝒪_v`. -/
noncomputable def piAdicRemainder
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    (x : v.adicCompletionIntegers K) : v.adicCompletionIntegers K :=
  Quotient.out (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) x)

private theorem mk_piAdicRemainder
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    (x : v.adicCompletionIntegers K) :
    Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
        (piAdicRemainder x) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) x :=
  Quotient.out_eq _

/-- One step of `π`-adic division in `𝒪_v`: given a uniformizer `π` and `x : 𝒪_v`, returns the
unique element `q : 𝒪_v` such that `x = π * q + piAdicRemainder x`. -/
noncomputable def piQuotientStep
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K}
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (x : v.adicCompletionIntegers K) : v.adicCompletionIntegers K :=
  ⟨((x : v.adicCompletion K) - (piAdicRemainder x : v.adicCompletion K)) /
      (π : v.adicCompletion K), by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀,
      (isUniformizer_adicCompletionIntegers_iff π).mp hπ]
    have hsub : x - piAdicRemainder x ∈
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ 1 := by
      rw [pow_one]
      exact Ideal.Quotient.eq.mp (mk_piAdicRemainder x).symm
    have hval : Valued.v ((x : v.adicCompletion K) - (piAdicRemainder x : v.adicCompletion K)) ≤
        exp (-1) := by
      simpa using (v.mem_maximalIdeal_pow_iff (K := K) (n := 1)).mp hsub
    rw [div_eq_mul_inv]
    exact mul_inv_le_one_of_le₀ hval (zero_le : 0 ≤ (exp (-1) : ℤᵐ⁰))⟩

/-- Coercion of `piQuotientStep hπ x` to `K_v`. -/
@[simp]
theorem coe_piQuotientStep
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K}
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (x : v.adicCompletionIntegers K) :
    (piQuotientStep hπ x : v.adicCompletion K) =
      ((x : v.adicCompletion K) - (piAdicRemainder x : v.adicCompletion K)) /
        (π : v.adicCompletion K) :=
  rfl

/-- Division-with-remainder identity `π * q + r = x` for `piQuotientStep` and `piAdicRemainder`. -/
theorem pi_mul_piQuotientStep_add_piAdicRemainder
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K}
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (x : v.adicCompletionIntegers K) :
    π * piQuotientStep hπ x + piAdicRemainder x = x := by
  apply Subtype.ext
  push_cast [coe_piQuotientStep]
  rw [mul_div_cancel₀ _ hπ.ne_zero, sub_add_cancel]

/-- The `k`-th `π`-adic digit of `x : 𝒪_v` in the residue field `𝒪_v ⧸ 𝔪_v`, obtained by
applying `piQuotientStep` `k` times and reducing modulo the maximal ideal. -/
noncomputable def piAdicDigit
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K}
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (x : v.adicCompletionIntegers K) (k : ℕ) :
    v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :=
  Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
    ((piQuotientStep hπ)^[k] x)

/-- The `0`-th `π`-adic digit of `x` is its residue class modulo `𝔪_v`. -/
@[simp]
theorem piAdicDigit_zero
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K}
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (x : v.adicCompletionIntegers K) :
    piAdicDigit hπ x 0 =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) x :=
  rfl

/-- The `(k + 1)`-st `π`-adic digit of `x` is the `k`-th `π`-adic digit of `piQuotientStep hπ x`. -/
@[simp]
theorem piAdicDigit_succ
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K}
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (x : v.adicCompletionIntegers K) (k : ℕ) :
    piAdicDigit hπ x (k + 1) = piAdicDigit hπ (piQuotientStep hπ x) k := by
  simp only [piAdicDigit, Function.iterate_succ_apply]

/-- Two elements of `𝒪_v` have the same first `n` `π`-adic digits if and only if their
difference lies in the `n`-th power of the maximal ideal of `𝒪_v`. -/
theorem forall_piAdicDigit_eq_iff
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K}
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (n : ℕ) (x y : v.adicCompletionIntegers K) :
    (∀ k : ℕ, k < n → piAdicDigit hπ x k = piAdicDigit hπ y k) ↔
      x - y ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n := by
  induction n generalizing x y with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : (∀ k : ℕ, k < m + 1 → piAdicDigit hπ x k = piAdicDigit hπ y k) ↔
        piAdicDigit hπ x 0 = piAdicDigit hπ y 0 ∧
          ∀ k : ℕ, k < m →
            piAdicDigit hπ (piQuotientStep hπ x) k =
              piAdicDigit hπ (piQuotientStep hπ y) k := by
      constructor
      · intro h
        refine ⟨h 0 (Nat.zero_lt_succ m), fun k hk ↦ ?_⟩
        simpa only [piAdicDigit, Function.iterate_succ_apply] using
          h (k + 1) (Nat.add_lt_add_right hk 1)
      · rintro ⟨h0, hm⟩ k hk
        rcases k with _ | k
        · exact h0
        · simpa only [piAdicDigit, Function.iterate_succ_apply] using
            hm k (Nat.lt_of_succ_lt_succ hk)
    rw [hsplit, ih (piQuotientStep hπ x) (piQuotientStep hπ y)]
    constructor
    · rintro ⟨h0, hm⟩
      have hrem : piAdicRemainder x = piAdicRemainder y := congrArg Quotient.out h0
      have hdiff : x - y = π * (piQuotientStep hπ x - piQuotientStep hπ y) := by
        calc
          x - y = (π * piQuotientStep hπ x + piAdicRemainder x) -
              (π * piQuotientStep hπ y + piAdicRemainder y) := by
            rw [pi_mul_piQuotientStep_add_piAdicRemainder hπ x,
              pi_mul_piQuotientStep_add_piAdicRemainder hπ y]
          _ = π * (piQuotientStep hπ x - piQuotientStep hπ y) := by
            rw [hrem]
            ring
      have hπmem : π ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
        have h1 := (v.mem_maximalIdeal_pow_iff (K := K) (x := π) (n := 1)).mpr
          ((isUniformizer_adicCompletionIntegers_iff π).mp hπ).le
        simpa using h1
      rw [hdiff, pow_succ']
      exact Ideal.mul_mem_mul hπmem hm
    · intro hxy
      have hle : IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ (m + 1) ≤
          IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
        simpa using Ideal.pow_le_pow_right
          (I := IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) (Nat.succ_pos m)
      have h0 : piAdicDigit hπ x 0 = piAdicDigit hπ y 0 := Ideal.Quotient.eq.mpr (hle hxy)
      refine ⟨h0, ?_⟩
      have hrem : piAdicRemainder x = piAdicRemainder y := congrArg Quotient.out h0
      have hdiff : (x : v.adicCompletion K) - (y : v.adicCompletion K) =
          (π : v.adicCompletion K) *
            ((piQuotientStep hπ x : v.adicCompletion K) -
              (piQuotientStep hπ y : v.adicCompletion K)) := by
        have hsub : x - y = π * (piQuotientStep hπ x - piQuotientStep hπ y) := by
          calc
            x - y = (π * piQuotientStep hπ x + piAdicRemainder x) -
                (π * piQuotientStep hπ y + piAdicRemainder y) := by
              rw [pi_mul_piQuotientStep_add_piAdicRemainder hπ x,
                pi_mul_piQuotientStep_add_piAdicRemainder hπ y]
            _ = π * (piQuotientStep hπ x - piQuotientStep hπ y) := by
              rw [hrem]
              ring
        exact_mod_cast hsub
      have hval := (v.mem_maximalIdeal_pow_iff (K := K)).mp hxy
      rw [AddSubgroupClass.coe_sub, hdiff, map_mul,
        (isUniformizer_adicCompletionIntegers_iff π).mp hπ] at hval
      have hexp : (exp (-((m + 1 : ℕ) : ℤ)) : ℤᵐ⁰) = exp (-1) * exp (-(m : ℤ)) := by
        rw [← WithZero.exp_add]
        congr 1
        omega
      rw [hexp] at hval
      have hpos : (0 : ℤᵐ⁰) < exp (-1) := WithZero.zero_lt_coe _
      have hqval : Valued.v ((piQuotientStep hπ x : v.adicCompletion K) -
          (piQuotientStep hπ y : v.adicCompletion K)) ≤ exp (-(m : ℤ)) :=
        le_of_mul_le_mul_left hval hpos
      exact (v.mem_maximalIdeal_pow_iff (K := K)).mpr hqval

/-- The `n`-digit `π`-adic expansion map from `𝒪_v ⧸ 𝔪_v ^ n` to `Fin n → 𝒪_v ⧸ 𝔪_v`. -/
noncomputable def toFiniteCoeffs
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K} (n : ℕ)
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1) :
    v.adicCompletionIntegers K ⧸
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n →
      Fin n → v.adicCompletionIntegers K ⧸
        IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :=
  Quotient.lift (fun x (k : Fin n) ↦ piAdicDigit hπ x k.1) fun x y hxy ↦ by
    ext k
    exact ((forall_piAdicDigit_eq_iff hπ n x y).mpr
      ((Submodule.quotientRel_def _).mp hxy)) k.1 k.2

/-- Evaluation of `toFiniteCoeffs n hπ` on a quotient representative. -/
@[simp]
theorem toFiniteCoeffs_mk
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K} (n : ℕ)
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1)
    (x : v.adicCompletionIntegers K) (k : Fin n) :
    toFiniteCoeffs n hπ (Ideal.Quotient.mk _ x) k = piAdicDigit hπ x k.1 :=
  rfl

/-- The `n`-digit `π`-adic expansion map `toFiniteCoeffs n hπ` is injective. -/
theorem toFiniteCoeffs_injective
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {v : HeightOneSpectrum R}
    {π : v.adicCompletionIntegers K} (n : ℕ)
    (hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1) :
    Function.Injective (toFiniteCoeffs n hπ) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q₁
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q₂
  apply Ideal.Quotient.eq.mpr
  refine (forall_piAdicDigit_eq_iff hπ n x y).mp fun k hk ↦ ?_
  exact congrFun hq ⟨k, hk⟩

end PiAdicExpansion

section FiniteQuotients

/-- If the residue field `R ⧸ v` is finite, then `𝒪_v ⧸ 𝔪_v ^ n` is finite for every `n`. -/
theorem quotient_maximalIdeal_pow_finite
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (n : ℕ) :
    Finite (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n) := by
  obtain ⟨π, hπ_irr⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπ : Valuation.IsUniformizer (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) π.1 :=
    Valuation.isUniformizer_of_maximalIdeal_eq_span _ hπ_irr.maximalIdeal_eq
  have hres : Finite (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  exact Finite.of_injective _ (toFiniteCoeffs_injective n hπ)

scoped instance instFiniteQuotientMaximalIdealPow
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (n : ℕ) :
    Finite (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n) :=
  quotient_maximalIdeal_pow_finite K v n

private def adicCompletionIntegersRingEquiv
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    v.adicCompletionIntegers K ≃+* 𝒪[v.adicCompletion K] where
  toFun x := ⟨x.1, (Valuation.mem_integer_iff _ _).mpr
    ((HeightOneSpectrum.mem_adicCompletionIntegers R K v).mp x.2)⟩
  invFun x := ⟨x.1, (HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr
    ((Valuation.mem_integer_iff _ _).mp x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem map_maximalIdeal_adicCompletionIntegersRingEquiv
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) :
    Ideal.map (adicCompletionIntegersRingEquiv K v :
        v.adicCompletionIntegers K →+* 𝒪[v.adicCompletion K])
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) =
      Valued.maximalIdeal (v.adicCompletion K) := by
  let e := adicCompletionIntegersRingEquiv K v
  ext y
  rw [Ideal.mem_map_iff_of_surjective (e : v.adicCompletionIntegers K →+*
    𝒪[v.adicCompletion K]) e.surjective]
  change (∃ x, x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ∧ e x = y) ↔
    y ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion K]
  simp only [IsLocalRing.mem_maximalIdeal]
  constructor
  · rintro ⟨x, hx, rfl⟩ hu
    exact hx (by simpa using hu.map e.symm.toRingHom)
  · intro hy
    refine ⟨e.symm y, fun hu ↦ hy ?_, e.apply_symm_apply y⟩
    simpa using hu.map e.toRingHom

/-- If the residue field `R ⧸ v` is finite, then `𝒪[K_v] ⧸ Valued.maximalIdeal K_v ^ n` is
finite for every `n`. -/
theorem quotient_valuedMaximalIdeal_pow_finite
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] (n : ℕ) :
    Finite (𝒪[v.adicCompletion K] ⧸ Valued.maximalIdeal (v.adicCompletion K) ^ n) := by
  let e := adicCompletionIntegersRingEquiv K v
  have hmap : Ideal.map (e : v.adicCompletionIntegers K →+* 𝒪[v.adicCompletion K])
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n) =
      Valued.maximalIdeal (v.adicCompletion K) ^ n := by
    rw [Ideal.map_pow, map_maximalIdeal_adicCompletionIntegersRingEquiv K v]
  have hfin := quotient_maximalIdeal_pow_finite K v n
  exact Finite.of_equiv _ (Ideal.quotientEquiv _ _ e hmap.symm).toEquiv

end FiniteQuotients

section Compactness

/-- When `R ⧸ v` is finite, the ring of integers `𝒪_v` is totally bounded in `K_v`. -/
theorem adicCompletionIntegers_totallyBounded
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    TotallyBounded (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  rw [(Valued.hasBasis_uniformity (v.adicCompletion K) ℤᵐ⁰).totallyBounded_iff]
  rintro γ -
  let g : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hg0 : g ≠ 0 := MonoidWithZeroHom.ValueGroup₀.embedding_unit_ne_zero γ
  let m : ℤ := WithZero.log g
  let n : ℕ := (1 - m).toNat
  have hnm : -(n : ℤ) < m := by
    dsimp [n]
    omega
  have hexp_lt : (exp (-(n : ℤ)) : ℤᵐ⁰) < g := by
    calc
      (exp (-(n : ℤ)) : ℤᵐ⁰) < exp m := exp_lt_exp.mpr hnm
      _ = g := WithZero.exp_log hg0
  let I : Ideal (v.adicCompletionIntegers K) :=
    IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n
  have hQ : Finite (v.adicCompletionIntegers K ⧸ I) :=
    quotient_maximalIdeal_pow_finite K v n
  let rep : Quotient (Submodule.quotientRel I) → v.adicCompletionIntegers K :=
    @Quotient.out (v.adicCompletionIntegers K) (Submodule.quotientRel I)
  refine ⟨Set.range (fun q ↦ (rep q : v.adicCompletion K)),
    Set.finite_range _, ?_⟩
  intro x hx
  let x₀ : v.adicCompletionIntegers K := ⟨x, hx⟩
  let q : Quotient (Submodule.quotientRel I) := Ideal.Quotient.mk I x₀
  refine Set.mem_iUnion₂.mpr ⟨(rep q : v.adicCompletion K), ⟨q, rfl⟩, ?_⟩
  have hdiff : x₀ - rep q ∈ I :=
    Ideal.Quotient.eq.mp
      (@Quotient.out_eq (v.adicCompletionIntegers K) (Submodule.quotientRel I) q).symm
  have hval : Valued.v (x - (rep q : v.adicCompletion K)) ≤ exp (-(n : ℤ)) :=
    (v.mem_maximalIdeal_pow_iff (K := K)).mp hdiff
  have hlt : Valued.v (x - (rep q : v.adicCompletion K)) < g := hval.trans_lt hexp_lt
  rw [Valuation.map_sub_swap] at hlt
  simpa [Valuation.restrict_lt_iff_lt_embedding, g] using hlt

/-- When `R ⧸ v` is finite, the ring of integers `𝒪_v` is a compact subset of `K_v`. -/
theorem adicCompletionIntegers_isCompact
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  isCompact_iff_totallyBounded_isComplete.2
    ⟨adicCompletionIntegers_totallyBounded K v, (adicCompletionIntegers_isClosed K v).isComplete⟩

/-- When `R ⧸ v` is finite, the ring of integers `𝒪_v` is a compact topological space. -/
theorem adicCompletionIntegers_compactSpace
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    CompactSpace (v.adicCompletionIntegers K) :=
  isCompact_iff_compactSpace.1 (adicCompletionIntegers_isCompact K v)

scoped instance instCompactSpaceAdicCompletionIntegers
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    CompactSpace (v.adicCompletionIntegers K) :=
  adicCompletionIntegers_compactSpace K v

/-- The ring of integers `𝒪_v` of the completion `K_v` of a number field `K` at a finite place
`v` is a compact subset of `K_v`. -/
theorem numberFieldAdicCompletionIntegers_isCompact
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact adicCompletionIntegers_isCompact K v

/-- The ring of integers `𝒪_v` of the completion `K_v` of a number field `K` at a finite place
`v` is a compact topological space. -/
theorem numberFieldAdicCompletionIntegers_compactSpace
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    CompactSpace (v.adicCompletionIntegers K) :=
  isCompact_iff_compactSpace.1 (numberFieldAdicCompletionIntegers_isCompact K v)

scoped instance instCompactSpaceNumberFieldAdicCompletionIntegers
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    CompactSpace (v.adicCompletionIntegers K) :=
  numberFieldAdicCompletionIntegers_compactSpace K v

end Compactness

section LocalCompactness

/-- For any `γ : ℤᵐ⁰ˣ` with `γ ≤ 1`, the open valuation ball `{ y : K_v | Valued.v y < γ }`
is compact in `K_v`. -/
theorem adicCompletion_isCompact_nhds_zero
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)]
    {γ : ℤᵐ⁰ˣ} (hγ : γ ≤ 1) :
    IsCompact { y : v.adicCompletion K | Valued.v y < γ } := by
  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K (γ : ℤᵐ⁰)
  have hset : { y : v.adicCompletion K | Valued.v y < γ } =
      { y : v.adicCompletion K | Valued.v.restrict y < Valued.v.restrict z } := by
    ext y
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff, hz]
  have hclosed : IsClosed { y : v.adicCompletion K | Valued.v y < γ } := by
    rw [hset]
    exact Valued.isClosed_ball (v.adicCompletion K) (Valued.v.restrict z)
  refine (adicCompletionIntegers_isCompact K v).of_isClosed_subset hclosed fun y hy ↦ ?_
  exact (HeightOneSpectrum.mem_adicCompletionIntegers R K v).mpr
    (le_of_lt (lt_of_lt_of_le hy hγ))

/-- When `R ⧸ v` is finite, the `v`-adic completion `K_v` is locally compact. -/
theorem adicCompletion_locallyCompactSpace
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    LocallyCompactSpace (v.adicCompletion K) := by
  refine IsCompact.locallyCompactSpace_of_mem_nhds_of_addGroup
    (x := (0 : v.adicCompletion K))
    (adicCompletion_isCompact_nhds_zero K v (le_rfl : (1 : ℤᵐ⁰ˣ) ≤ 1)) ?_
  rw [Valued.mem_nhds_zero]
  refine ⟨1, fun x hx ↦ ?_⟩
  simpa [Valuation.restrict_lt_iff_lt_embedding] using hx

scoped instance instLocallyCompactSpaceAdicCompletion
    {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) [Finite (R ⧸ v.asIdeal)] :
    LocallyCompactSpace (v.adicCompletion K) :=
  adicCompletion_locallyCompactSpace K v

/-- The completion `K_v` of a number field `K` at a finite place `v` is locally compact. -/
theorem numberFieldAdicCompletion_locallyCompactSpace
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace (v.adicCompletion K) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact adicCompletion_locallyCompactSpace K v

scoped instance instLocallyCompactSpaceNumberFieldAdicCompletion
    (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    LocallyCompactSpace (v.adicCompletion K) :=
  numberFieldAdicCompletion_locallyCompactSpace K v

end LocalCompactness

section SanityCheck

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

private theorem gaussianInt_adicCompletionIntegers_compactSpace
    (v : HeightOneSpectrum GaussianInt) :
    CompactSpace (v.adicCompletionIntegers (FractionRing GaussianInt)) := by
  have : Finite (GaussianInt ⧸ v.asIdeal) := gaussianInt_quotient_finite v
  exact adicCompletionIntegers_compactSpace (FractionRing GaussianInt) v

private theorem gaussianInt_adicCompletion_locallyCompactSpace
    (v : HeightOneSpectrum GaussianInt) :
    LocallyCompactSpace (v.adicCompletion (FractionRing GaussianInt)) := by
  have : Finite (GaussianInt ⧸ v.asIdeal) := gaussianInt_quotient_finite v
  exact adicCompletion_locallyCompactSpace (FractionRing GaussianInt) v

private example :
    CompactSpace
        (gaussianIntPrimeOnePlusI.adicCompletionIntegers (FractionRing GaussianInt)) ∧
      LocallyCompactSpace
        (gaussianIntPrimeOnePlusI.adicCompletion (FractionRing GaussianInt)) :=
  ⟨gaussianInt_adicCompletionIntegers_compactSpace gaussianIntPrimeOnePlusI,
    gaussianInt_adicCompletion_locallyCompactSpace gaussianIntPrimeOnePlusI⟩

end SanityCheck

end Papers.arxiv_2405_19270

end
