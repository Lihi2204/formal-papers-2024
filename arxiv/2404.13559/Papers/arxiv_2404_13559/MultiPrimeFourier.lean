module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lior Bary-Soroker, Noam Goldgraber, "Full
   Galois groups of polynomials with slowly growing coefficients", arXiv:2404.13559,
   https://arxiv.org/abs/2404.13559, DOI: https://doi.org/10.1112/blms.70008. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.FourierAnalysis
public import PaperLib.NumberTheory.FunctionField.MoebiusExpSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
public import TauCeti.Data.Nat.Prime.Basic

/-!
# Multi-Prime Function-Field Fourier Analysis

This module develops the simultaneous multi-prime discrete Fourier calculus over
`𝕄_{P, n} = ∏_{p ∈ P} 𝕄_{𝔽_p, n}` (Section 2.1 of `arXiv:2404.13559`), proved strictly under
standard Lean axioms:

1. **Multi-prime additive character (`multiAddChar`)**: product character
   `e_P(ξ) = ∏_{p ∈ P} e_{𝔽_p}(ξ_p)` with multiplicativity, conjugation, unit modulus, and
   componentwise `F_p[X]`-periodicity.
2. **Multi-prime discrete Fourier transform (`multiMonicPolys`, `multiMonicFourier`)**: exact
   cardinality `(∏_{p ∈ P} p) ^ n`, product factorization, multi-prime character orthogonality,
   Fourier inversion, Parseval–Plancherel, and subset-supported product factorization for `Q ⊆ P`.

Single-field Möbius exponential sums (`Polynomial.moebiusFourier`, `Polynomial.moebiusFourierTorus`,
the Porritt / Bienvenu–Lê pillar, and low-degree evaluations) are imported directly from the
canonical library leaf `PaperLib.NumberTheory.FunctionField.MoebiusExpSum`.

## Main declarations

* `Papers.arxiv_2404_13559.multiAddChar`, `Papers.arxiv_2404_13559.multiAddChar_add`,
  `Papers.arxiv_2404_13559.multiAddChar_neg`, `Papers.arxiv_2404_13559.norm_multiAddChar`.
* `Papers.arxiv_2404_13559.multiMonicPolys`, `Papers.arxiv_2404_13559.mem_multiMonicPolys`,
  `Papers.arxiv_2404_13559.card_multiMonicPolys`,
  `Papers.arxiv_2404_13559.multiMonicFourier`,
  `Papers.arxiv_2404_13559.multiMonicFourier_prod`,
  `Papers.arxiv_2404_13559.sum_multiMonicPolys_multiAddChar_shiftPoly_of_mem`,
  `Papers.arxiv_2404_13559.sum_multiMonicPolys_multiAddChar_neg_shiftPoly_of_mem`,
  `Papers.arxiv_2404_13559.multiMonicFourier_inversion`,
  `Papers.arxiv_2404_13559.multiMonicFourier_parseval`,
  `Papers.arxiv_2404_13559.multiMonicFourier_subset_prod_neg_shiftPoly`,
  `Papers.arxiv_2404_13559.multiMonicFourier_subset_prod_shiftPoly`,
  `Papers.arxiv_2404_13559.card_multiMonicPolys_two_three_witness`.

## Source correspondence

In `main.tex` (`arXiv:2404.13559`):

* Section 2.1:
  `multiAddChar`, `multiMonicPolys`, `multiMonicFourier`,
  `sum_multiMonicPolys_multiAddChar_shiftPoly_of_mem`, `multiMonicFourier_inversion`,
  `multiMonicFourier_parseval`.

## Formalization Notes

None in this module (the degree-`1` sharpness witness for `\label{thm:mu_exp_sum}` is formalized
in `Papers/arxiv_2404_13559/Errata.lean`).
-/

public section

open Polynomial
open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2404_13559

/-! ### 1. Multi-Prime Additive Character -/

section MultiAddChar

/-- The product additive character `e_P(ξ) = ∏_{p ∈ P} e_{𝔽_p}(ξ_p)` on tuples of Laurent
series indexed by a finite set of primes `P : Finset Nat.Primes`. -/
noncomputable def multiAddChar (P : Finset Nat.Primes)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) : ℂ :=
  ∏ p : P, LaurentSeries.ffAddChar (ξ p)

/-- Definitional unfolding of `multiAddChar`. -/
theorem multiAddChar_def (P : Finset Nat.Primes)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) :
    multiAddChar P ξ = ∏ p : P, LaurentSeries.ffAddChar (ξ p) := by
  unfold multiAddChar; rfl

@[simp, grind =] theorem multiAddChar_zero (P : Finset Nat.Primes) :
    multiAddChar P 0 = 1 := by simp [multiAddChar]

/-- Multiplicativity of `multiAddChar`. -/
theorem multiAddChar_add (P : Finset Nat.Primes)
    (ξ η : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) :
    multiAddChar P (ξ + η) = multiAddChar P ξ * multiAddChar P η := by
  simp only [multiAddChar, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ LaurentSeries.ffAddChar_add (ξ p) (η p)

/-- Negation corresponds to complex conjugation for `multiAddChar`. -/
theorem multiAddChar_neg (P : Finset Nat.Primes)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) :
    multiAddChar P (-ξ) = starRingEnd ℂ (multiAddChar P ξ) := by
  simp only [multiAddChar, Pi.neg_apply, map_prod]
  exact Finset.prod_congr rfl fun p _ ↦ LaurentSeries.ffAddChar_neg (ξ p)

/-- Unit modulus: `‖multiAddChar P ξ‖ = 1`. -/
@[simp, grind =] theorem norm_multiAddChar (P : Finset Nat.Primes)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) :
    ‖multiAddChar P ξ‖ = 1 := by
  rw [multiAddChar, norm_prod]
  exact Finset.prod_eq_one fun p _ ↦ LaurentSeries.norm_ffAddChar (ξ p)

/-- Componentwise polynomial periodicity of `multiAddChar`. -/
@[simp] theorem multiAddChar_add_polyToLaurentInf (P : Finset Nat.Primes)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ)))
    (f : ∀ p : P, (ZMod (p.1 : ℕ))[X]) :
    multiAddChar P (fun p ↦ ξ p + LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (f p)) =
      multiAddChar P ξ := by
  simp only [multiAddChar]
  exact Finset.prod_congr rfl fun p _ ↦ LaurentSeries.ffAddChar_add_polyToLaurentInf (ξ p) (f p)

end MultiAddChar

/-! ### 2. Multi-Prime Fourier Analysis on `∏_{p ∈ P} 𝕄_{𝔽_p, n}` -/

section MultiPrimeFourier

/-- The finite product `𝕄_{P, n} = ∏_{p ∈ P} 𝕄_{𝔽_p, n}` of monic degree-`n` polynomial
tuples across a finite set of primes `P : Finset Nat.Primes`. -/
noncomputable def multiMonicPolys (P : Finset Nat.Primes) (n : ℕ) :
    Finset (∀ p : P, (ZMod (p.1 : ℕ))[X]) :=
  Fintype.piFinset fun p : P ↦ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n

/-- Definitional unfolding of `multiMonicPolys`. -/
theorem multiMonicPolys_def (P : Finset Nat.Primes) (n : ℕ) :
    multiMonicPolys P n =
      Fintype.piFinset fun p : P ↦ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n := by
  unfold multiMonicPolys; rfl

/-- Membership characterization for `multiMonicPolys P n`. -/
@[simp, grind =] theorem mem_multiMonicPolys (P : Finset Nat.Primes) (n : ℕ)
    {F : ∀ p : P, (ZMod (p.1 : ℕ))[X]} :
    F ∈ multiMonicPolys P n ↔ ∀ p : P, (F p).Monic ∧ (F p).natDegree = n := by
  simp only [multiMonicPolys, Fintype.mem_piFinset, mem_monicPolysOfNatDegree]

/-- Cardinality of `multiMonicPolys P n`: `(∏_{p ∈ P} p) ^ n`. -/
@[simp, grind =] theorem card_multiMonicPolys (P : Finset Nat.Primes) (n : ℕ) :
    (multiMonicPolys P n).card = (∏ p ∈ P, (p : ℕ)) ^ n := by
  rw [multiMonicPolys, Fintype.card_piFinset]
  have h1 :
      (∏ p : P, (monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n).card) =
        ∏ p : P, ((p.1 : ℕ) ^ n) :=
    Finset.prod_congr rfl fun p _ ↦ by rw [card_monicPolysOfNatDegree, Nat.card_zmod]
  rw [h1]
  have hpow : (∏ p : P, ((p.1 : ℕ) ^ n)) = (∏ p : P, (p.1 : ℕ)) ^ n :=
    Finset.prod_pow Finset.univ n (fun p : P ↦ (p.1 : ℕ))
  rw [hpow]
  exact congrArg (· ^ n) (Finset.prod_coe_sort P (fun p : Nat.Primes ↦ (p : ℕ)))

/-- The multi-prime discrete Fourier transform on `𝕄_{P, n}`:
`η̂(ξ) = ∑_{G ∈ 𝕄_{P, n}} η(G) e_P(ξ · G)`. -/
noncomputable def multiMonicFourier (P : Finset Nat.Primes) (n : ℕ)
    (η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℂ)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) : ℂ :=
  ∑ G ∈ multiMonicPolys P n,
    η G * multiAddChar P
      (fun p ↦ ξ p * LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p))

/-- Definitional unfolding of `multiMonicFourier`. -/
theorem multiMonicFourier_def (P : Finset Nat.Primes) (n : ℕ)
    (η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℂ)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) :
    multiMonicFourier P n η ξ =
      ∑ G ∈ multiMonicPolys P n,
        η G * multiAddChar P
          (fun p ↦ ξ p * LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) := by
  unfold multiMonicFourier; rfl

/-- Factoring a sum of a coordinatewise product over `multiMonicPolys P n` into a product of
single-prime sums over `monicPolysOfNatDegree (ZMod p) n`. -/
theorem sum_multiMonicPolys_prod (P : Finset Nat.Primes) (n : ℕ)
    (f : ∀ p : P, (ZMod (p.1 : ℕ))[X] → ℂ) :
    ∑ G ∈ multiMonicPolys P n, ∏ p : P, f p (G p) =
      ∏ p : P, ∑ g ∈ monicPolysOfNatDegree (ZMod (p.1 : ℕ)) n, f p g :=
  (Finset.prod_univ_sum _ _).symm

/-- Product factorization of the multi-prime Fourier transform: if `η G = ∏ p, η_p (G p)`, then
`multiMonicFourier P n η ξ = ∏ p, monicFourier n (η_p) (ξ p)`. -/
theorem multiMonicFourier_prod (P : Finset Nat.Primes) (n : ℕ)
    (η : ∀ p : P, (ZMod (p.1 : ℕ))[X] → ℂ)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ))) :
    multiMonicFourier P n (fun G ↦ ∏ p : P, η p (G p)) ξ =
      ∏ p : P, monicFourier n (η p) (ξ p) := by
  simp only [multiMonicFourier, multiAddChar, monicFourier_def, ← Finset.prod_mul_distrib]
  exact sum_multiMonicPolys_prod P n fun p g ↦
    η p g * LaurentSeries.ffAddChar (ξ p * LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) g)

private theorem prod_primes_pos (P : Finset Nat.Primes) : 0 < ∏ p ∈ P, (p : ℕ) :=
  Finset.prod_pos fun p _ ↦ p.2.pos

private theorem coeff_lt_eq_zero_iff_eq_X_pow {F : Type*} [Field F] [Finite F]
    {n : ℕ} {P : F[X]} (hP : P ∈ monicPolysOfNatDegree F n) :
    (∀ j < n, P.coeff j = 0) ↔ P = X ^ n := by
  obtain ⟨hPm, hPdeg⟩ := (mem_monicPolysOfNatDegree n).mp hP
  refine ⟨fun h ↦ ?_, fun h j hj ↦ by rw [h, coeff_X_pow, ite_eq_right hj.ne]⟩
  ext m; rw [coeff_X_pow]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne, h m hlt]
  · rw [ite_eq_left rfl, ← hPdeg]; exact hPm.leadingCoeff
  · rw [ite_eq_right hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hgt)]

/-- General multi-prime character orthogonality on `𝕄_{P, n}`. -/
theorem sum_multiMonicPolys_multiAddChar_shiftPoly (P : Finset Nat.Primes) (n : ℕ)
    (F : ∀ p : P, (ZMod (p.1 : ℕ))[X])
    [Decidable (∀ p : P, ∀ j < n, (F p).coeff j = 0)] :
    ∑ G ∈ multiMonicPolys P n,
      multiAddChar P
        (fun p ↦ LaurentSeries.shiftPoly n (F p) *
          LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
      if ∀ p : P, ∀ j < n, (F p).coeff j = 0 then
        ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n
      else 0 := by
  classical
  simp only [multiAddChar]
  rw [sum_multiMonicPolys_prod P n fun p g ↦
    LaurentSeries.ffAddChar
      (LaurentSeries.shiftPoly n (F p) * LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) g)]
  simp_rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly, Nat.card_zmod]
  split_ifs with hall
  · have hconst :
        ∏ p : P, (if ∀ j < n, (F p).coeff j = 0 then ((p.1 : ℕ) : ℂ) ^ n else 0) =
          ∏ p : P, ((p.1 : ℕ) : ℂ) ^ n :=
      Finset.prod_congr rfl fun p _ ↦ ite_eq_left (hall p)
    rw [hconst]
    have hpow : (∏ p : P, ((p.1 : ℕ) : ℂ) ^ n) = (∏ p : P, ((p.1 : ℕ) : ℂ)) ^ n :=
      Finset.prod_pow Finset.univ n (fun p : P ↦ ((p.1 : ℕ) : ℂ))
    have hsort : (∏ p : P, ((p.1 : ℕ) : ℂ)) = ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_coe_sort P (fun p : Nat.Primes ↦ ((p : ℕ) : ℂ))
    rw [hpow, hsort]
  · push Not at hall
    obtain ⟨p, hp⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right (by push Not; exact hp))

private theorem multi_coeff_lt_eq_zero_iff {P : Finset Nat.Primes} {n : ℕ}
    {F : ∀ p : P, (ZMod (p.1 : ℕ))[X]} (hF : F ∈ multiMonicPolys P n) :
    (∀ p : P, ∀ j < n, (F p).coeff j = 0) ↔ ∀ p : P, F p = X ^ n := by
  have hmem := (mem_multiMonicPolys P n).mp hF
  exact forall_congr' fun p ↦
    coeff_lt_eq_zero_iff_eq_X_pow ((mem_monicPolysOfNatDegree n).mpr (hmem p))

/-- Multi-prime character orthogonality for `F ∈ multiMonicPolys P n`:
`∑_{G ∈ 𝕄_{P, n}} e_P(T⁻ⁿ F G) = (∏_{p ∈ P} p)^n` if `F_p = X^n` for all `p ∈ P`, and `0`
otherwise. -/
theorem sum_multiMonicPolys_multiAddChar_shiftPoly_of_mem {P : Finset Nat.Primes} {n : ℕ}
    {F : ∀ p : P, (ZMod (p.1 : ℕ))[X]} (hF : F ∈ multiMonicPolys P n)
    [Decidable (∀ p : P, F p = X ^ n)] :
    ∑ G ∈ multiMonicPolys P n,
      multiAddChar P
        (fun p ↦ LaurentSeries.shiftPoly n (F p) *
          LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
      if ∀ p : P, F p = X ^ n then ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n else 0 := by
  classical
  rw [sum_multiMonicPolys_multiAddChar_shiftPoly]
  have hiff := multi_coeff_lt_eq_zero_iff hF
  by_cases h : ∀ p : P, F p = X ^ n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Negated-frequency multi-prime character orthogonality for `F ∈ multiMonicPolys P n`. -/
theorem sum_multiMonicPolys_multiAddChar_neg_shiftPoly_of_mem {P : Finset Nat.Primes} {n : ℕ}
    {F : ∀ p : P, (ZMod (p.1 : ℕ))[X]} (hF : F ∈ multiMonicPolys P n)
    [Decidable (∀ p : P, F p = X ^ n)] :
    ∑ G ∈ multiMonicPolys P n,
      multiAddChar P
        (fun p ↦ -LaurentSeries.shiftPoly n (F p) *
          LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
      if ∀ p : P, F p = X ^ n then ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n else 0 := by
  classical
  have hrewrite :
      ∑ G ∈ multiMonicPolys P n,
        multiAddChar P
          (fun p ↦ -LaurentSeries.shiftPoly n (F p) *
            LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
      ∑ G ∈ multiMonicPolys P n,
        multiAddChar P
          (fun p ↦ LaurentSeries.shiftPoly n (-F p) *
            LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) :=
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; ext p; rw [LaurentSeries.shiftPoly_neg]
  rw [hrewrite, sum_multiMonicPolys_multiAddChar_shiftPoly]
  have hiff : (∀ p : P, ∀ j < n, (-F p).coeff j = 0) ↔ ∀ p : P, F p = X ^ n := by
    simpa [Polynomial.coeff_neg] using multi_coeff_lt_eq_zero_iff hF
  by_cases h : ∀ p : P, F p = X ^ n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Difference orthogonality on `multiMonicPolys P n`: for `F, H ∈ multiMonicPolys P n`,
`∑_{G ∈ 𝕄_{P, n}} e_P(T⁻ⁿ (F - H) G) = (∏_{p ∈ P} p)^n` if `F = H`, and `0` otherwise. -/
theorem sum_multiMonicPolys_multiAddChar_shiftPoly_sub_of_mem {P : Finset Nat.Primes} {n : ℕ}
    {F H : ∀ p : P, (ZMod (p.1 : ℕ))[X]}
    (hF : F ∈ multiMonicPolys P n) (hH : H ∈ multiMonicPolys P n)
    [Decidable (F = H)] :
    ∑ G ∈ multiMonicPolys P n,
      multiAddChar P
        (fun p ↦ LaurentSeries.shiftPoly n (F p - H p) *
          LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) =
      if F = H then ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n else 0 := by
  classical
  rw [sum_multiMonicPolys_multiAddChar_shiftPoly]
  have hFmem := (mem_multiMonicPolys P n).mp hF
  have hHmem := (mem_multiMonicPolys P n).mp hH
  have hiff : (∀ p : P, ∀ j < n, (F p - H p).coeff j = 0) ↔ F = H := by
    refine ⟨fun h ↦ ?_, fun h p j _ ↦ by simp [h]⟩
    funext p
    obtain ⟨hFm, hFdeg⟩ := hFmem p
    obtain ⟨hHm, hHdeg⟩ := hHmem p
    ext m
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using h p m hlt)
    · have hf1 : (F p).coeff m = 1 := hFdeg ▸ hFm.leadingCoeff
      have hh1 : (H p).coeff m = 1 := hHdeg ▸ hHm.leadingCoeff
      rw [hf1, hh1]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hFdeg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hHdeg ▸ hgt)]
  by_cases h : F = H
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Multi-prime Fourier inversion on `𝕄_{P, n}`: for any `η : (∀ p : P, (ZMod p)[X]) → ℂ` and
`F ∈ multiMonicPolys P n`,
`η F = (∏_{p ∈ P} p)⁻ⁿ ∑_{G ∈ 𝕄_{P, n}} η̂(T⁻ⁿ G) · e_P(-T⁻ⁿ G F)`. -/
theorem multiMonicFourier_inversion {P : Finset Nat.Primes} {n : ℕ}
    (η : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℂ)
    {F : ∀ p : P, (ZMod (p.1 : ℕ))[X]} (hF : F ∈ multiMonicPolys P n) :
    η F = (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n)⁻¹ *
      ∑ G ∈ multiMonicPolys P n,
        multiMonicFourier P n η (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
          multiAddChar P
            (fun p ↦ -(LaurentSeries.shiftPoly n (G p) *
              LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (F p))) := by
  classical
  have hP0 : (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (prod_primes_pos P).ne')
  have hsum :
      ∑ G ∈ multiMonicPolys P n,
        multiMonicFourier P n η (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
          multiAddChar P
            (fun p ↦ -(LaurentSeries.shiftPoly n (G p) *
              LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (F p))) =
      (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n) * η F := by
    simp only [multiMonicFourier, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner :
        ∀ H ∈ multiMonicPolys P n,
          ∑ G ∈ multiMonicPolys P n,
            η H * multiAddChar P
              (fun p ↦ LaurentSeries.shiftPoly n (G p) *
                LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (H p)) *
              multiAddChar P
                (fun p ↦ -(LaurentSeries.shiftPoly n (G p) *
                  LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (F p))) =
          η H * (if H = F then ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n else 0) := by
      intro H hH
      have hterm :
          ∀ G : ∀ p : P, (ZMod (p.1 : ℕ))[X],
            η H * multiAddChar P
              (fun p ↦ LaurentSeries.shiftPoly n (G p) *
                LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (H p)) *
              multiAddChar P
                (fun p ↦ -(LaurentSeries.shiftPoly n (G p) *
                  LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (F p))) =
            η H * multiAddChar P
              (fun p ↦ LaurentSeries.shiftPoly n (H p - F p) *
                LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) := by
        intro G
        rw [mul_assoc, ← multiAddChar_add]; congr 2; funext p
        rw [Pi.add_apply, LaurentSeries.shiftPoly_sub, sub_mul, sub_eq_add_neg,
          LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n (H p) (G p),
          LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n (F p) (G p)]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [sum_multiMonicPolys_multiAddChar_shiftPoly_sub_of_mem hH hF]
    rw [Finset.sum_congr rfl hinner]; simp [hF, mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

/-- Multi-prime Parseval–Plancherel identity on `𝕄_{P, n}`: for any complex-valued
`η ζ : (∀ p : P, (ZMod p)[X]) → ℂ`,
`∑_{F ∈ 𝕄_{P, n}} η(F) ζ(F) = (∏_{p ∈ P} p)⁻ⁿ ∑_{G ∈ 𝕄_{P, n}} η̂(T⁻ⁿ G) ζ̂(-T⁻ⁿ G)`. -/
theorem multiMonicFourier_parseval (P : Finset Nat.Primes) (n : ℕ)
    (η ζ : (∀ p : P, (ZMod (p.1 : ℕ))[X]) → ℂ) :
    ∑ F ∈ multiMonicPolys P n, η F * ζ F =
      (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n)⁻¹ *
        ∑ G ∈ multiMonicPolys P n,
          multiMonicFourier P n η (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
            multiMonicFourier P n ζ (fun p ↦ -LaurentSeries.shiftPoly n (G p)) := by
  classical
  have hP0 : (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n) ≠ 0 :=
    pow_ne_zero n (Nat.cast_ne_zero.mpr (prod_primes_pos P).ne')
  have hsum :
      ∑ G ∈ multiMonicPolys P n,
        multiMonicFourier P n η (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
          multiMonicFourier P n ζ (fun p ↦ -LaurentSeries.shiftPoly n (G p)) =
      (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n) * ∑ F ∈ multiMonicPolys P n, η F * ζ F := by
    calc ∑ G ∈ multiMonicPolys P n,
            multiMonicFourier P n η (fun p ↦ LaurentSeries.shiftPoly n (G p)) *
              multiMonicFourier P n ζ (fun p ↦ -LaurentSeries.shiftPoly n (G p))
        = ∑ G ∈ multiMonicPolys P n,
            ∑ F ∈ multiMonicPolys P n,
              ∑ H ∈ multiMonicPolys P n,
                η F * ζ H * multiAddChar P
                  (fun p ↦ LaurentSeries.shiftPoly n (F p - H p) *
                    LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) := by
          refine Finset.sum_congr rfl fun G _ ↦ ?_
          simp only [multiMonicFourier, Finset.sum_mul]
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun H _ ↦ ?_
          have harg :
              (fun p : P ↦ LaurentSeries.shiftPoly n (G p) *
                  LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (F p)) +
                (fun p : P ↦ -LaurentSeries.shiftPoly n (G p) *
                  LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (H p)) =
              fun p : P ↦ LaurentSeries.shiftPoly n (F p - H p) *
                LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p) := by
            funext p
            rw [Pi.add_apply, LaurentSeries.shiftPoly_sub, sub_mul, sub_eq_add_neg, neg_mul,
              LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n (F p) (G p),
              LaurentSeries.shiftPoly_mul_polyToLaurentInf_comm n (H p) (G p)]
          rw [← harg, multiAddChar_add]; ring
      _ = ∑ F ∈ multiMonicPolys P n, ∑ H ∈ multiMonicPolys P n,
            η F * ζ H * ∑ G ∈ multiMonicPolys P n, multiAddChar P
              (fun p ↦ LaurentSeries.shiftPoly n (F p - H p) *
                LaurentSeries.polyToLaurentInf (ZMod (p.1 : ℕ)) (G p)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun F _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]
      _ = ∑ F ∈ multiMonicPolys P n, ∑ H ∈ multiMonicPolys P n,
            η F * ζ H * (if F = H then ((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n else 0) :=
          Finset.sum_congr rfl fun _ hF ↦ Finset.sum_congr rfl fun _ hH ↦ by
            rw [sum_multiMonicPolys_multiAddChar_shiftPoly_sub_of_mem hF hH]
      _ = (((∏ p ∈ P, (p : ℕ) : ℕ) : ℂ) ^ n) * ∑ F ∈ multiMonicPolys P n, η F * ζ F := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ hF ↦ by simp [hF, mul_comm]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]

private theorem multiMonicFourier_subset_prod_aux {P Q : Finset Nat.Primes} (hQ : Q ⊆ P)
    {n : ℕ} (η : ∀ p : Nat.Primes, (ZMod (p : ℕ))[X] → ℂ)
    (ξ : ∀ p : P, LaurentSeries (ZMod (p.1 : ℕ)))
    (R : P → Prop) [DecidablePred R]
    (houtside : ∀ p : P, p.1 ∉ Q →
      monicFourier n (fun _ ↦ 1) (ξ p) = if R p then ((p.1 : ℕ) : ℂ) ^ n else 0)
    [Decidable (∀ p : P, p.1 ∉ Q → R p)] :
    multiMonicFourier P n
        (fun F ↦ ∏ p ∈ Q.attach, η p.1 (F ⟨p.1, hQ p.2⟩)) ξ =
      if ∀ p : P, p.1 ∉ Q → R p then
        (((∏ p ∈ P \ Q, (p : ℕ) : ℕ) : ℂ) ^ n) *
          ∏ p ∈ Q.attach, monicFourier n (η p.1) (ξ ⟨p.1, hQ p.2⟩)
      else 0 := by
  classical
  have hweight :
      (fun F : ∀ p : P, (ZMod (p.1 : ℕ))[X] ↦
        ∏ p ∈ Q.attach, η p.1 (F ⟨p.1, hQ p.2⟩)) =
      (fun F ↦ ∏ p : P, (if p.1 ∈ Q then η p.1 else fun _ ↦ 1) (F p)) := by
    funext F
    have hsplit :
        (∏ p : P, (if p.1 ∈ Q then η p.1 else fun _ ↦ 1) (F p)) =
          ∏ p ∈ Finset.univ.filter (fun p : P ↦ p.1 ∈ Q), η p.1 (F p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : P ↦ p.1 ∈ Q)]
      have h1 : ∏ p ∈ Finset.univ.filter (fun p : P ↦ p.1 ∈ Q),
          (if p.1 ∈ Q then η p.1 else fun _ ↦ 1) (F p) =
          ∏ p ∈ Finset.univ.filter (fun p : P ↦ p.1 ∈ Q), η p.1 (F p) :=
        Finset.prod_congr rfl fun p hp ↦ by rw [ite_eq_left (Finset.mem_filter.mp hp).2]
      have h2 : ∏ p ∈ Finset.univ.filter (fun p : P ↦ p.1 ∉ Q),
          (if p.1 ∈ Q then η p.1 else fun _ ↦ 1) (F p) = 1 :=
        Finset.prod_eq_one fun p hp ↦ by rw [ite_eq_right (Finset.mem_filter.mp hp).2]
      rw [h1, h2, mul_one]
    rw [hsplit]
    refine Finset.prod_bij (fun p _ ↦ (⟨p.1, hQ p.2⟩ : P))
      (fun p _ ↦ by simp [p.2]) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : P ↦ x.1) h))
      (fun p hp ↦ ⟨⟨p.1, (Finset.mem_filter.mp hp).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hweight, multiMonicFourier_prod]
  have hfactor : ∀ p : P,
      monicFourier n (if p.1 ∈ Q then η p.1 else fun _ ↦ 1) (ξ p) =
        if p.1 ∈ Q then monicFourier n (η p.1) (ξ p)
        else if R p then ((p.1 : ℕ) : ℂ) ^ n else 0 := fun p ↦ by
    by_cases hpQ : p.1 ∈ Q
    · simp [hpQ]
    · simp only [hpQ, ↓reduceIte]; exact houtside p hpQ
  rw [Finset.prod_congr rfl fun p _ ↦ hfactor p]
  split_ifs with hall
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : P ↦ p.1 ∈ Q), mul_comm]
    congr 1
    · have hsdiff : ∏ p ∈ Finset.univ.filter (fun p : P ↦ p.1 ∉ Q),
          (if p.1 ∈ Q then monicFourier n (η p.1) (ξ p)
          else if R p then ((p.1 : ℕ) : ℂ) ^ n else 0) =
          ∏ p ∈ P \ Q, ((p : ℕ) : ℂ) ^ n := by
        refine Finset.prod_bij (fun p _ ↦ p.1)
          (fun p hp ↦ Finset.mem_sdiff.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun p hp ↦ ⟨⟨p, (Finset.mem_sdiff.mp hp).1⟩,
            by simp [(Finset.mem_sdiff.mp hp).2], rfl⟩)
          (fun p hp ↦ by
            have hpQ : p.1 ∉ Q := (Finset.mem_filter.mp hp).2
            rw [ite_eq_right hpQ, ite_eq_left (hall p hpQ)])
      rw [hsdiff, Finset.prod_pow (P \ Q) n (fun p : Nat.Primes ↦ ((p : ℕ) : ℂ)),
        ← Nat.cast_prod]
    · refine Finset.prod_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩ : Q))
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : Q ↦ x.1) h))
        (fun p _ ↦ ⟨⟨p.1, hQ p.2⟩, by simp [p.2], Subtype.ext rfl⟩)
        (fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2)
  · push Not at hall
    obtain ⟨p, hpQ, hpR⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [ite_eq_right hpQ, ite_eq_right hpR])

/-- Subset-supported product factorization of `multiMonicFourier` at negated shifted frequencies:
for `Q ⊆ P`, single-prime weights `η`, and `G ∈ multiMonicPolys P n`, the Fourier transform of
`F ↦ ∏_{p ∈ Q} η_p (F_p)` at `(-T⁻ⁿ G_p)_{p ∈ P}` equals
`(∏_{p ∈ P \ Q} p)^n · ∏_{p ∈ Q} η̂_p(-T⁻ⁿ G_p)` if `G_p = X^n` for all `p ∈ P \ Q`, and `0`
otherwise. -/
theorem multiMonicFourier_subset_prod_neg_shiftPoly {P Q : Finset Nat.Primes} (hQ : Q ⊆ P)
    {n : ℕ} (η : ∀ p : Nat.Primes, (ZMod (p : ℕ))[X] → ℂ)
    {G : ∀ p : P, (ZMod (p.1 : ℕ))[X]} (hG : G ∈ multiMonicPolys P n)
    [Decidable (∀ p : P, p.1 ∉ Q → G p = X ^ n)] :
    multiMonicFourier P n
        (fun F ↦ ∏ p ∈ Q.attach, η p.1 (F ⟨p.1, hQ p.2⟩))
        (fun p ↦ -LaurentSeries.shiftPoly n (G p)) =
      if ∀ p : P, p.1 ∉ Q → G p = X ^ n then
        (((∏ p ∈ P \ Q, (p : ℕ) : ℕ) : ℂ) ^ n) *
          ∏ p ∈ Q.attach, monicFourier n (η p.1) (-LaurentSeries.shiftPoly n (G ⟨p.1, hQ p.2⟩))
      else 0 := by
  classical
  have hmem := (mem_multiMonicPolys P n).mp hG
  exact multiMonicFourier_subset_prod_aux hQ η
    (fun p ↦ -LaurentSeries.shiftPoly n (G p)) (fun p ↦ G p = X ^ n) fun p _ ↦ by
      rw [monicFourier_def]
      simp only [one_mul]
      rw [sum_monicPolysOfNatDegree_ffAddChar_neg_shiftPoly_of_mem
        ((mem_monicPolysOfNatDegree n).mpr (hmem p)), Nat.card_zmod]

/-- Subset-supported product factorization of `multiMonicFourier` at positive shifted
frequencies. -/
theorem multiMonicFourier_subset_prod_shiftPoly {P Q : Finset Nat.Primes} (hQ : Q ⊆ P)
    {n : ℕ} (η : ∀ p : Nat.Primes, (ZMod (p : ℕ))[X] → ℂ)
    {G : ∀ p : P, (ZMod (p.1 : ℕ))[X]} (hG : G ∈ multiMonicPolys P n)
    [Decidable (∀ p : P, p.1 ∉ Q → G p = X ^ n)] :
    multiMonicFourier P n
        (fun F ↦ ∏ p ∈ Q.attach, η p.1 (F ⟨p.1, hQ p.2⟩))
        (fun p ↦ LaurentSeries.shiftPoly n (G p)) =
      if ∀ p : P, p.1 ∉ Q → G p = X ^ n then
        (((∏ p ∈ P \ Q, (p : ℕ) : ℕ) : ℂ) ^ n) *
          ∏ p ∈ Q.attach, monicFourier n (η p.1) (LaurentSeries.shiftPoly n (G ⟨p.1, hQ p.2⟩))
      else 0 := by
  classical
  have hmem := (mem_multiMonicPolys P n).mp hG
  exact multiMonicFourier_subset_prod_aux hQ η
    (fun p ↦ LaurentSeries.shiftPoly n (G p)) (fun p ↦ G p = X ^ n) fun p _ ↦ by
      rw [monicFourier_def]
      simp only [one_mul]
      rw [sum_monicPolysOfNatDegree_ffAddChar_shiftPoly_of_mem
        ((mem_monicPolysOfNatDegree n).mpr (hmem p)), Nat.card_zmod]

/-- Multi-prime cardinality witness for `P = {2, 3}` at `n = 2`: `|𝕄_{{2, 3}, 2}| = 36`. -/
theorem card_multiMonicPolys_two_three_witness :
    (multiMonicPolys ({⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩} : Finset Nat.Primes) 2).card =
      36 := by
  rw [card_multiMonicPolys]
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hne : p2 ≠ p3 := fun h ↦ by have : (2 : ℕ) = 3 := congrArg (·.1) h; omega
  change (∏ p ∈ ({p2, p3} : Finset Nat.Primes), (p : ℕ)) ^ 2 = 36
  rw [Finset.prod_pair hne]; rfl

end MultiPrimeFourier

end Papers.arxiv_2404_13559
