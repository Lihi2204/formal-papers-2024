module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Nakato, Roswitha Rissner,
   "Irreducible integer-valued polynomials with prescribed minimal power that factors
   non-uniquely", arXiv:2405.16131, https://arxiv.org/abs/2405.16131, DOI:
   https://doi.org/10.1007/978-3-031-75326-8_17. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.DedekindDomain.AbsoluteIrred
public import PaperLib.RingTheory.DedekindDomain.IrreducibleReplacement
public import PaperLib.RingTheory.Polynomial.FixedDivisor
public import PaperLib.RingTheory.Polynomial.Quintessential
public import PaperLib.RingTheory.Polynomial.ReducedFraction
public import PaperLib.RingTheory.Polynomial.SquarefreeBound

import PaperLib.RingTheory.Polynomial.Ideal

/-!
# Preliminaries for `arXiv:2405.16131v2`

Formalization of Sections 1–2 of Sarah Nakato and Roswitha Rissner, *Irreducible integer-valued
polynomials with prescribed minimal power that factors non-uniquely* (`arXiv:2405.16131v2`),
exposing the definitions, facts, membership/prime-index criteria, and the compiled Section 2
image-primitivity repair with counterexamples on `(ℤ, ℚ)` and arbitrary domains with primes.

## Main declarations

* `Papers.arxiv_2405_16131.fact_squareFreeBound`: `\label{fact:square-free-bound}` (Section 1).
* `Papers.arxiv_2405_16131.not_isImagePrimitive_two_intValued`,
  `Papers.arxiv_2405_16131.irreducible_algebraMap_prime_intValued`,
  `Papers.arxiv_2405_16131.not_isImagePrimitive_algebraMap_prime`,
  `Papers.arxiv_2405_16131.isImagePrimitive_of_irreducible_of_natDegree_pos`: counterexamples and
  sharp positive-degree repair for the Section 2 image-primitivity statement
  (`main.tex`, lines 280–281).
* `Papers.arxiv_2405_16131.mem_intValued_iff_fixedDivisorPoly_le`,
  `Papers.arxiv_2405_16131.mem_intValued_iff_dvd_fixedDivisor`,
  `Papers.arxiv_2405_16131.primes_with_large_index`: fixed-divisor membership and
  `\eqref{eq:primes-with-large-index}`.
* `Papers.arxiv_2405_16131.fact_irreducibleReplacements`:
  `\label{fact:irreducible-replacements}`.
* `Papers.arxiv_2405_16131.fact_quintessential`: `\label{fact:quintessential}`.

## Source correspondence

* `main.tex` (`arXiv:2405.16131v2`):
  * Section 1 (`Definition`, lines 150–153): `Factorization.IsAbsolutelyIrreducibleAtom`.
  * Section 1 (`\label{fact:square-free-bound}`, lines 218–224):
    `Papers.arxiv_2405_16131.fact_squareFreeBound`.
  * Section 2 (`\fixdiv`, `image-primitive`, lines 273–281): `Polynomial.fixedDivisorPoly`,
    `Polynomial.fixedDivisor`, `Polynomial.IsImagePrimitive`, together with the compiled-text
    repair `Papers.arxiv_2405_16131.isImagePrimitive_of_irreducible_of_natDegree_pos` and
    counterexamples `Papers.arxiv_2405_16131.not_isImagePrimitive_two_intValued` and
    `Papers.arxiv_2405_16131.not_isImagePrimitive_algebraMap_prime`.
  * Section 2 (membership & `\eqref{eq:primes-with-large-index}`, lines 283–288):
    `Papers.arxiv_2405_16131.mem_intValued_iff_fixedDivisorPoly_le`,
    `Papers.arxiv_2405_16131.mem_intValued_iff_dvd_fixedDivisor`,
    `Papers.arxiv_2405_16131.primes_with_large_index`.
  * Section 2 (`\label{fact:irreducible-replacements}`, lines 301–322):
    `Papers.arxiv_2405_16131.fact_irreducibleReplacements`.
  * Section 2 (`\label{fact:quintessential}`, lines 327–351):
    `Papers.arxiv_2405_16131.fact_quintessential`.

## Formalization Notes

* Section 2 (`main.tex`, lines 280–281) states that every
  irreducible integer-valued polynomial is image-primitive. Constant prime elements (such as
  `2 : Polynomial.intValued ℤ ℚ`) are irreducible yet have fixed divisor `(p) ≠ ⊤`; adding
  `0 < (F : K[X]).natDegree` repairs the statement. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_16131

open Polynomial Factorization

section SectionOne

/-- Square-free denominator criterion: if `D` is a PID with
fraction field `K` and `F : intValued D K` is irreducible with square-free denominator over `D`
such that `F ^ 3` has a unique irreducible factorization, then `F` is an absolutely irreducible
atom. -/
theorem fact_squareFreeBound {D K : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [Field K] [Algebra D K] [IsFractionRing D K] {F : intValued D K} (hF : Irreducible F)
    (hsq : HasSquarefreeDenom D (F : K[X]))
    (hcube : HasUniqueIrreducibleFactorization (F ^ 3)) :
    IsAbsolutelyIrreducibleAtom F :=
  isAbsolutelyIrreducibleAtom_of_hasSquarefreeDenom_of_cube hF hsq hcube

end SectionOne

section SectionTwoErrata

/-- Concrete `(ℤ, ℚ)` counterexample to the unguarded Section 2 claim (`main.tex`, lines 280–281):
the constant polynomial `2 : intValued ℤ ℚ` is irreducible in `intValued ℤ ℚ` yet not
image-primitive (its fixed divisor is `(2) ≠ ⊤`). -/
theorem not_isImagePrimitive_two_intValued :
    ∃ F : intValued ℤ ℚ, Irreducible F ∧ ¬ IsImagePrimitive F :=
  ⟨2, irreducible_two_intValued, Polynomial.not_isImagePrimitive_two_intValued⟩

/-- In `intValued D K` over an integral domain `D` with fraction field `K`, the scalar constant
image of any prime element `p : D` is irreducible. -/
theorem irreducible_algebraMap_prime_intValued {D K : Type*} [CommRing D] [IsDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p) :
    Irreducible (algebraMap D (intValued D K) p) := by
  refine ⟨fun hu ↦ hp.not_isUnit (isUnit_algebraMap_intValued_iff.mp hu), fun G H hGH ↦ ?_⟩
  have hinj := IsFractionRing.injective D K
  have hp0 : (algebraMap D K p) ≠ 0 := (map_ne_zero_iff (algebraMap D K) hinj).mpr hp.ne_zero
  have hK : C (algebraMap D K p) = (G : K[X]) * (H : K[X]) := by
    have hval := congrArg Subtype.val hGH
    simpa only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Algebra.smul_def,
      Polynomial.algebraMap_apply, mul_one] using hval
  have hG0 : (G : K[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hK
    exact hp0 (C_eq_zero.mp hK)
  have hH0 : (H : K[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hK
    exact hp0 (C_eq_zero.mp hK)
  have hdeg : (G : K[X]).natDegree + (H : K[X]).natDegree = 0 := by
    rw [← natDegree_mul hG0 hH0, ← hK, natDegree_C]
  have hGdeg : (G : K[X]).natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hHdeg : (H : K[X]).natDegree = 0 := Nat.eq_zero_of_add_eq_zero_left hdeg
  let g : D := intValuedEvalAlgHom hinj 0 G
  let h : D := intValuedEvalAlgHom hinj 0 H
  have hg_eq : G = algebraMap D (intValued D K) g := by
    apply Subtype.ext
    have hev : (G : K[X]).coeff 0 = algebraMap D K g := by
      rw [coeff_zero_eq_eval_zero, ← map_zero (algebraMap D K),
        algebraMap_intValuedEvalAlgHom hinj 0 G]
    rw [eq_C_of_natDegree_eq_zero hGdeg, hev]
    rfl
  have hh_eq : H = algebraMap D (intValued D K) h := by
    apply Subtype.ext
    have hev : (H : K[X]).coeff 0 = algebraMap D K h := by
      rw [coeff_zero_eq_eval_zero, ← map_zero (algebraMap D K),
        algebraMap_intValuedEvalAlgHom hinj 0 H]
    rw [eq_C_of_natDegree_eq_zero hHdeg, hev]
    rfl
  have hgh : p = g * h := by
    have hev := congrArg (intValuedEvalAlgHom hinj 0) hGH
    rw [(intValuedEvalAlgHom hinj 0).commutes p, map_mul] at hev
    exact hev
  rcases hp.irreducible.isUnit_or_isUnit hgh with hgu | hhu
  · exact Or.inl (hg_eq ▸ isUnit_algebraMap_intValued_iff.mpr hgu)
  · exact Or.inr (hh_eq ▸ isUnit_algebraMap_intValued_iff.mpr hhu)

/-- Over any commutative ring `D` with fraction field `K`, for any prime element `p : D`, the
constant polynomial `algebraMap D (intValued D K) p` is not image-primitive. -/
theorem not_isImagePrimitive_algebraMap_prime {D K : Type*} [CommRing D] [Field K]
    [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p) :
    ¬ IsImagePrimitive (algebraMap D (intValued D K) p) := by
  rw [isImagePrimitive_iff, fixedDivisor_algebraMap, Ideal.span_singleton_eq_top]
  exact hp.not_isUnit

/-- Sharp repaired Section 2 image-primitivity result (`main.tex`, lines 280–281): over a PID `D`
with fraction field `K`, every irreducible integer-valued polynomial `F : intValued D K` of positive
degree is image-primitive. -/
theorem isImagePrimitive_of_irreducible_of_natDegree_pos {D K : Type*} [CommRing D] [IsDomain D]
    [IsPrincipalIdealRing D] [Field K] [Algebra D K] [IsFractionRing D K]
    {F : intValued D K} (hF : Irreducible F) (hdeg : 0 < (F : K[X]).natDegree) :
    IsImagePrimitive F :=
  Polynomial.Irreducible.isImagePrimitive_of_natDegree_pos hF hdeg

end SectionTwoErrata

section SectionTwoFacts

/-- Fixed-divisor membership criterion (`main.tex`, lines 283–284): for `f : D[X]` and `b ≠ 0`,
`f / b ∈ intValued D K` iff `fixedDivisorPoly D f ≤ Ideal.span {b}`. -/
theorem mem_intValued_iff_fixedDivisorPoly_le {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {f : D[X]} {b : D} (hb : b ≠ 0) :
    C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K ↔
      fixedDivisorPoly D f ≤ Ideal.span {b} :=
  C_inv_mul_map_mem_intValued_iff hb

/-- Principal fixed-divisor membership criterion (`main.tex`, lines 283–284): when
`fixedDivisorPoly D f = Ideal.span {d}` and `b ≠ 0`, `f / b ∈ intValued D K` iff `b ∣ d`. -/
theorem mem_intValued_iff_dvd_fixedDivisor {D K : Type*} [CommRing D] [Field K] [Algebra D K]
    [IsFractionRing D K] {f : D[X]} {b d : D} (hb : b ≠ 0)
    (hfd : fixedDivisorPoly D f = Ideal.span {d}) :
    C (algebraMap D K b)⁻¹ * f.map (algebraMap D K) ∈ intValued D K ↔ b ∣ d :=
  C_inv_mul_map_mem_intValued_iff_dvd_generator hb hfd

/-- Residue-index dichotomy for prime divisors of fixed divisors
(`\eqref{eq:primes-with-large-index}`, `main.tex`, lines 286–288): if a prime element `p : D`
divides `fixedDivisorPoly D f`, then either `f ∈ (Ideal.span {p}).map C` or `D ⧸ Ideal.span {p}` is
finite of cardinality at most `f.natDegree`. -/
theorem primes_with_large_index {D : Type*} [CommRing D] {p : D} (hp : Prime p) {f : D[X]}
    (hfd : fixedDivisorPoly D f ≤ Ideal.span {p}) :
    f ∈ (Ideal.span {p}).map (C : D →+* D[X]) ∨
      (Finite (D ⧸ Ideal.span {p}) ∧ Nat.card (D ⧸ Ideal.span {p}) ≤ f.natDegree) :=
  @fixedDivisorPoly_le_prime_imp D _ (Ideal.span {p}) (Ideal.isPrime_span_singleton_of_prime hp) f
    hfd

/-- Simultaneous monic irreducible replacement theorem and `P`-adic valuation preservation
(`\label{fact:irreducible-replacements}`, `main.tex`, lines 301–322). -/
theorem fact_irreducibleReplacements {D K : Type*} [CommRing D] [IsDedekindDomain D] [Field K]
    [Algebra D K] [IsFractionRing D K] (hInf : Infinite {M : Ideal D // M.IsMaximal})
    {q : ℕ} (g : Fin q → D[X]) (hg_monic : ∀ i, (g i).Monic)
    (hg_deg : ∀ i, 0 < (g i).natDegree) (m : ℕ) :
    ∃ f : Fin q → D[X],
      (∀ i, (f i).Monic) ∧
      (∀ i, (f i).natDegree = (g i).natDegree) ∧
      (∀ i, Irreducible ((f i).map (algebraMap D K))) ∧
      Pairwise (fun i j ↦
        ¬ Associated ((f i).map (algebraMap D K)) ((f j).map (algebraMap D K))) ∧
      (∀ (i : Fin q) (P : IsDedekindDomain.HeightOneSpectrum D),
        Finite (D ⧸ P.asIdeal) → Nat.card (D ⧸ P.asIdeal) ≤ (∑ j, (g j).natDegree) →
          f i - g i ∈ (P.asIdeal ^ (m + 1)).map (C : D →+* D[X])) ∧
      (∀ (i : Fin q) (P : IsDedekindDomain.HeightOneSpectrum D),
        Finite (D ⧸ P.asIdeal) → Nat.card (D ⧸ P.asIdeal) ≤ (∑ j, (g j).natDegree) →
          ∀ a : D,
            (WithZero.exp (-(m : ℤ)) ≤ P.intValuation ((g i).eval a) ∨
              WithZero.exp (-(m : ℤ)) ≤ P.intValuation ((f i).eval a)) →
            P.intValuation ((f i).eval a) = P.intValuation ((g i).eval a)) := by
  obtain ⟨f, hmon, hdeg, hirr, hpair, hcong⟩ :=
    exists_monic_irreducible_replacements (K := K) hInf g hg_monic hg_deg m
  refine ⟨f, hmon, hdeg, hirr, hpair, hcong, fun i P hfin hcard a hval ↦ ?_⟩
  exact intValuation_eval_eq_of_sub_mem_map_C (hcong i P hfin hcard) a hval

/-- Quintessential factorization characterization (`\label{fact:quintessential}`, `main.tex`,
lines 327–351): over a PID `D` with fraction field `K`, every two-factor decomposition of
`F ^ n` (`F = (∏ i, f i) / p ^ e`) in `intValued D K` is essentially of the quintessential form
with `a₁ + a₂ = b₁ + b₂ = n`. -/
theorem fact_quintessential {D K : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    [Field K] [Algebra D K] [IsFractionRing D K] {p : D} (hp : Prime p) {q e : ℕ}
    (hq : 2 ≤ q) (he : 1 ≤ e) {f : Fin q → D[X]} (hf_monic : ∀ i, (f i).Monic)
    (hf_irr : ∀ i, Irreducible (f i))
    (hfd : fixedDivisorPoly D (∏ i : Fin q, f i) = Ideal.span {p ^ e})
    (hw : ∀ j : Fin q, j.1 < q - 1 →
      ∃ w : D, (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
          ((f j).eval w) = WithZero.exp (-(e : ℤ)) ∧
        ∀ i : Fin q, i ≠ j →
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hp.irreducible).intValuation
            ((f i).eval w) = 1)
    {n : ℕ} {G₁ G₂ : intValued D K}
    (hprod : Associated (G₁ * G₂)
      ((⟨C (algebraMap D K (p ^ e))⁻¹ * (∏ i : Fin q, f i).map (algebraMap D K),
        quintessential_mem_intValued hp.ne_zero hfd⟩ : intValued D K) ^ n)) :
    ∃ a₁ a₂ b₁ b₂ : ℕ, a₁ + a₂ = n ∧ b₁ + b₂ = n ∧
      (∃ hmem₁ : C (algebraMap D K (p ^ (e * a₁)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a₁ *
            f ⟨q - 1, by omega⟩ ^ b₁).map (algebraMap D K)) ∈ intValued D K,
        Associated G₁ ⟨C (algebraMap D K (p ^ (e * a₁)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a₁ *
            f ⟨q - 1, by omega⟩ ^ b₁).map (algebraMap D K)), hmem₁⟩) ∧
      (∃ hmem₂ : C (algebraMap D K (p ^ (e * a₂)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a₂ *
            f ⟨q - 1, by omega⟩ ^ b₂).map (algebraMap D K)) ∈ intValued D K,
        Associated G₂ ⟨C (algebraMap D K (p ^ (e * a₂)))⁻¹ *
          (((∏ i : Fin (q - 1), f ⟨i.1, by omega⟩) ^ a₂ *
            f ⟨q - 1, by omega⟩ ^ b₂).map (algebraMap D K)), hmem₂⟩) :=
  quintessential_factorization_mul hp hq he hf_monic hf_irr hfd hw hprod

end SectionTwoFacts

end Papers.arxiv_2405_16131
