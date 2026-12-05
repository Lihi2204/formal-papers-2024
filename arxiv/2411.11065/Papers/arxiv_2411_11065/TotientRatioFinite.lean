module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin Halupczok, Marvin Ohst, "Density
   properties of fractions with Euler's totient function", arXiv:2411.11065v1,
   https://arxiv.org/abs/2411.11065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Papers.arxiv_2411_11065.Basic
public import Papers.arxiv_2411_11065.TotientRatioDense
public import TauCeti.Data.Nat.ExactDivisor

import PaperLib.NumberTheory.ArithmeticFunction.UnitaryConvolution
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degenerate Totient Ratio Sets and Exact Cardinality

This module formalizes the finite/degenerate case $ad = bc$ of the totient ratio theorem from
Section 4 of Karin Halupczok and Marvin Ohst, *"Density Properties of Fractions with Euler's
Totient Function"* (arXiv:2411.11065), under standard Lean axioms:

* shift invariance of $\tau_{cn+d}(\gamma_c(a))$ and $\tau_{an+b}(\gamma_a(c))$ in the linear
  argument (`tauPart_gammaPart_linear_left`, `tauPart_gammaPart_linear_right`);
* injectivity of ratios of normalized totient values $\Phi(t)/\Phi(u)$ on coprime pairs with
  distinct radicals (`totient_div_ratio_ne_of_radical_ne`);
* the count $\#\{t \in \mathbb{N}_{>0} : t \parallel n\} = 2^{\omega(n)}$ of exact (unitary)
  divisors (`ncard_exactDivisors_eq_two_pow_omega`);
* simultaneous realization of every pair of exact divisors $t \parallel \tau_c(a)$ and
  $u \parallel \tau_a(c)$ by infinitely many admissible $n$ via the Chinese remainder theorem
  (`infinite_preimage_exactDivisors`);
* the exact closed-form description, finiteness, and cardinality
  $\#L = 2^{\omega(\tau_c(a)\tau_a(c))}$ of the totient ratio set when $ad = bc$
  (`phiRatioSet_eq_image_exactDivisors`, `phiRatioSet_finite_of_det_eq`,
  `ncard_phiRatioSet_of_det_eq`).

## Source correspondence

Corresponds to `PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`:
- Lemma `\label{Lemma fuer Zaehlen von phi Werten}`: `tauPart_gammaPart_linear_left`,
  `tauPart_gammaPart_linear_right`, `totient_div_ratio_ne_of_radical_ne`,
  `ncard_exactDivisors_eq_two_pow_omega`
- Theorem `\label{Thm4.2 not dense case}`: `infinite_preimage_exactDivisors`,
  `phiRatioSet_eq_image_exactDivisors`, `phiRatioSet_finite_of_det_eq`,
  `ncard_phiRatioSet_of_det_eq`
- Theorem `\label{Thm4.2}`: `phiRatioSet_dichotomy`
-/

@[expose] public section

namespace Papers.arxiv_2411_11065

open UniqueFactorizationMonoid

/-! ### Auxiliary Counting and Ratio Injectivity Lemmas -/

section Auxiliary

/-- Shifting the index of `tauPart` by a multiple of `c` does not change its value on
`gammaPart c a`. -/
theorem tauPart_gammaPart_linear_left {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (n : ℤ) (d : ℤ) :
    tauPart ((c : ℤ) * n + d) (gammaPart c a) = tauPart d (gammaPart c a) := by
  have hga_ne : gammaPart c a ≠ 0 := ne_zero_of_dvd_ne_zero ha.ne' (gammaPart_dvd_natAbs c a)
  have hrad : UniqueFactorizationMonoid.radical (gammaPart c a) ∣ c := by
    rw [gammaPart_natCast]
    exact (Nat.isRadicalSmooth_iff_radical_dvd hc.ne' hga_ne).mp
      (Nat.isRadicalSmooth_radicalPart c a)
  have hsub : (gammaPart c a).primeFactors ⊆ c.primeFactors :=
    (Nat.radical_dvd_iff hc.ne').mp hrad
  rw [tauPart_eq_prod, tauPart_eq_prod]
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext p
  simp only [Finset.mem_filter, Int.natAbs_natCast]
  refine and_congr_right fun hp ↦ not_congr ?_
  have hpc : (p : ℤ) ∣ (c : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors (hsub hp))
  exact dvd_add_right (dvd_mul_of_dvd_left hpc n)

/-- Shifting the index of `tauPart` by a multiple of `a` does not change its value on
`gammaPart a c`. -/
theorem tauPart_gammaPart_linear_right {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (n : ℤ) (b : ℤ) :
    tauPart ((a : ℤ) * n + b) (gammaPart a c) = tauPart b (gammaPart a c) :=
  tauPart_gammaPart_linear_left hc ha n b

private lemma totient_div_eq_radical {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) / (n : ℝ) =
      ((UniqueFactorizationMonoid.radical n).totient : ℝ) /
        ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) := by
  have hq :
      ((n.totient : ℚ) / (n : ℚ)) =
        ((UniqueFactorizationMonoid.radical n).totient : ℚ) /
          ((UniqueFactorizationMonoid.radical n : ℕ) : ℚ) := by
    have hrad_pos : 0 < UniqueFactorizationMonoid.radical n := Nat.radical_pos n
    rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, Nat.primeFactors_radical]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hr0 : ((UniqueFactorizationMonoid.radical n : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hrad_pos.ne'
    rw [mul_div_cancel_left₀ _ hn0, mul_div_cancel_left₀ _ hr0]
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

private lemma eq_one_of_mul_le_totient_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hle : a * b ≤ a.totient * b.totient) : a = 1 ∧ b = 1 := by
  have hta : a.totient ≤ a := Nat.totient_le a
  have htb : b.totient ≤ b := Nat.totient_le b
  constructor
  · by_contra ha1
    have hlt : a.totient < a := Nat.totient_lt a (by omega)
    have : a.totient * b.totient < a * b :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt (Nat.totient_pos.mpr hb))
        (Nat.mul_le_mul_left a htb)
    omega
  · by_contra hb1
    have hlt : b.totient < b := Nat.totient_lt b (by omega)
    have : a.totient * b.totient < a * b :=
      lt_of_le_of_lt (Nat.mul_le_mul_right b.totient hta)
        (Nat.mul_lt_mul_of_pos_left hlt ha)
    omega

/-- Ratios of normalized totient values `(φ t / t) / (φ u / u)` separate coprime pairs `(t₁, u₁)`
and `(t₂, u₂)` whenever `t₁, t₂` or `u₁, u₂` have distinct radicals. -/
theorem totient_div_ratio_ne_of_radical_ne {t₁ t₂ u₁ u₂ : ℕ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    (h11 : t₁.Coprime u₁) (h12 : t₁.Coprime u₂)
    (h21 : t₂.Coprime u₁) (h22 : t₂.Coprime u₂)
    (hne : UniqueFactorizationMonoid.radical t₁ ≠ UniqueFactorizationMonoid.radical t₂ ∨
      UniqueFactorizationMonoid.radical u₁ ≠ UniqueFactorizationMonoid.radical u₂) :
    ((t₁.totient : ℝ) / (t₁ : ℝ)) / ((u₁.totient : ℝ) / (u₁ : ℝ)) ≠
      ((t₂.totient : ℝ) / (t₂ : ℝ)) / ((u₂.totient : ℝ) / (u₂ : ℝ)) := by
  intro heq
  rw [totient_div_eq_radical ht₁, totient_div_eq_radical ht₂,
    totient_div_eq_radical hu₁, totient_div_eq_radical hu₂] at heq
  set T₁ := UniqueFactorizationMonoid.radical t₁
  set T₂ := UniqueFactorizationMonoid.radical t₂
  set U₁ := UniqueFactorizationMonoid.radical u₁
  set U₂ := UniqueFactorizationMonoid.radical u₂
  have hT₁_pos : 0 < T₁ := Nat.radical_pos t₁
  have hT₂_pos : 0 < T₂ := Nat.radical_pos t₂
  have hU₁_pos : 0 < U₁ := Nat.radical_pos u₁
  have hU₂_pos : 0 < U₂ := Nat.radical_pos u₂
  have hT₁_sq : Squarefree T₁ := UniqueFactorizationMonoid.squarefree_radical
  have hT₂_sq : Squarefree T₂ := UniqueFactorizationMonoid.squarefree_radical
  have hU₁_sq : Squarefree U₁ := UniqueFactorizationMonoid.squarefree_radical
  have hU₂_sq : Squarefree U₂ := UniqueFactorizationMonoid.squarefree_radical
  set dT := T₁.gcd T₂
  set dU := U₁.gcd U₂
  have hdT_pos : 0 < dT := Nat.gcd_pos_of_pos_left T₂ hT₁_pos
  have hdU_pos : 0 < dU := Nat.gcd_pos_of_pos_left U₂ hU₁_pos
  set t₁' := T₁ / dT
  set t₂' := T₂ / dT
  set u₁' := U₁ / dU
  set u₂' := U₂ / dU
  have hT₁_eq : T₁ = dT * t₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left T₁ T₂)).symm
  have hT₂_eq : T₂ = dT * t₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right T₁ T₂)).symm
  have hU₁_eq : U₁ = dU * u₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left U₁ U₂)).symm
  have hU₂_eq : U₂ = dU * u₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right U₁ U₂)).symm
  have ht₁'_pos : 0 < t₁' := Nat.div_pos (Nat.le_of_dvd hT₁_pos (Nat.gcd_dvd_left T₁ T₂)) hdT_pos
  have ht₂'_pos : 0 < t₂' := Nat.div_pos (Nat.le_of_dvd hT₂_pos (Nat.gcd_dvd_right T₁ T₂)) hdT_pos
  have hu₁'_pos : 0 < u₁' := Nat.div_pos (Nat.le_of_dvd hU₁_pos (Nat.gcd_dvd_left U₁ U₂)) hdU_pos
  have hu₂'_pos : 0 < u₂' := Nat.div_pos (Nat.le_of_dvd hU₂_pos (Nat.gcd_dvd_right U₁ U₂)) hdU_pos
  have hcop_dT1 : dT.Coprime t₁' :=
    ((Nat.coprime_div_gcd_of_squarefree (n := T₂) hT₁_sq).coprime_dvd_right
      (Nat.gcd_dvd_right T₁ T₂)).symm
  have hcop_dT2 : dT.Coprime t₂' := by
    have h := Nat.coprime_div_gcd_of_squarefree (n := T₁) hT₂_sq
    rw [Nat.gcd_comm] at h
    exact (h.coprime_dvd_right (Nat.gcd_dvd_left T₁ T₂)).symm
  have hcop_dU1 : dU.Coprime u₁' :=
    ((Nat.coprime_div_gcd_of_squarefree (n := U₂) hU₁_sq).coprime_dvd_right
      (Nat.gcd_dvd_right U₁ U₂)).symm
  have hcop_dU2 : dU.Coprime u₂' := by
    have h := Nat.coprime_div_gcd_of_squarefree (n := U₁) hU₂_sq
    rw [Nat.gcd_comm] at h
    exact (h.coprime_dvd_right (Nat.gcd_dvd_left U₁ U₂)).symm
  have hcop_t : t₁'.Coprime t₂' := Nat.coprime_div_gcd_div_gcd hdT_pos
  have hcop_u : u₁'.Coprime u₂' := Nat.coprime_div_gcd_div_gcd hdU_pos
  have hdvd_t1 : t₁' ∣ t₁ := dvd_trans ⟨dT, by rw [mul_comm]; exact hT₁_eq⟩ radical_dvd_self
  have hdvd_t2 : t₂' ∣ t₂ := dvd_trans ⟨dT, by rw [mul_comm]; exact hT₂_eq⟩ radical_dvd_self
  have hdvd_u1 : u₁' ∣ u₁ := dvd_trans ⟨dU, by rw [mul_comm]; exact hU₁_eq⟩ radical_dvd_self
  have hdvd_u2 : u₂' ∣ u₂ := dvd_trans ⟨dU, by rw [mul_comm]; exact hU₂_eq⟩ radical_dvd_self
  have h11' : t₁'.Coprime u₁' := (h11.coprime_dvd_left hdvd_t1).coprime_dvd_right hdvd_u1
  have h12' : t₁'.Coprime u₂' := (h12.coprime_dvd_left hdvd_t1).coprime_dvd_right hdvd_u2
  have h21' : t₂'.Coprime u₁' := (h21.coprime_dvd_left hdvd_t2).coprime_dvd_right hdvd_u1
  have h22' : t₂'.Coprime u₂' := (h22.coprime_dvd_left hdvd_t2).coprime_dvd_right hdvd_u2
  have hcancel :
      ((t₁'.totient : ℝ) / (t₁' : ℝ)) / ((u₁'.totient : ℝ) / (u₁' : ℝ)) =
        ((t₂'.totient : ℝ) / (t₂' : ℝ)) / ((u₂'.totient : ℝ) / (u₂' : ℝ)) := by
    have hdT_tot : 0 < dT.totient := Nat.totient_pos.mpr hdT_pos
    have hdU_tot : 0 < dU.totient := Nat.totient_pos.mpr hdU_pos
    have ht1_tot : 0 < t₁'.totient := Nat.totient_pos.mpr ht₁'_pos
    have ht2_tot : 0 < t₂'.totient := Nat.totient_pos.mpr ht₂'_pos
    have hu1_tot : 0 < u₁'.totient := Nat.totient_pos.mpr hu₁'_pos
    have hu2_tot : 0 < u₂'.totient := Nat.totient_pos.mpr hu₂'_pos
    rw [hT₁_eq, hT₂_eq, hU₁_eq, hU₂_eq, Nat.totient_mul hcop_dT1, Nat.totient_mul hcop_dT2,
      Nat.totient_mul hcop_dU1, Nat.totient_mul hcop_dU2] at heq
    push_cast at heq
    have hfactor :
        ((dT.totient : ℝ) / (dT : ℝ) / ((dU.totient : ℝ) / (dU : ℝ))) ≠ 0 := by positivity
    have hmul_eq :
        ((dT.totient : ℝ) / (dT : ℝ) / ((dU.totient : ℝ) / (dU : ℝ))) *
            (((t₁'.totient : ℝ) / (t₁' : ℝ)) / ((u₁'.totient : ℝ) / (u₁' : ℝ))) =
          ((dT.totient : ℝ) / (dT : ℝ) / ((dU.totient : ℝ) / (dU : ℝ))) *
            (((t₂'.totient : ℝ) / (t₂' : ℝ)) / ((u₂'.totient : ℝ) / (u₂' : ℝ))) := by
      have h1 :
          ((dT.totient : ℝ) * (t₁'.totient : ℝ) / ((dT : ℝ) * (t₁' : ℝ))) /
              ((dU.totient : ℝ) * (u₁'.totient : ℝ) / ((dU : ℝ) * (u₁' : ℝ))) =
            ((dT.totient : ℝ) / (dT : ℝ) / ((dU.totient : ℝ) / (dU : ℝ))) *
              (((t₁'.totient : ℝ) / (t₁' : ℝ)) / ((u₁'.totient : ℝ) / (u₁' : ℝ))) := by
        field_simp
      have h2 :
          ((dT.totient : ℝ) * (t₂'.totient : ℝ) / ((dT : ℝ) * (t₂' : ℝ))) /
              ((dU.totient : ℝ) * (u₂'.totient : ℝ) / ((dU : ℝ) * (u₂' : ℝ))) =
            ((dT.totient : ℝ) / (dT : ℝ) / ((dU.totient : ℝ) / (dU : ℝ))) *
              (((t₂'.totient : ℝ) / (t₂' : ℝ)) / ((u₂'.totient : ℝ) / (u₂' : ℝ))) := by
        field_simp
      linarith
    exact mul_left_cancel₀ hfactor hmul_eq
  have hnat_eq : t₂' * u₁' * (t₁'.totient * u₂'.totient) =
      t₁' * u₂' * (t₂'.totient * u₁'.totient) := by
    have ht1_tot : 0 < t₁'.totient := Nat.totient_pos.mpr ht₁'_pos
    have ht2_tot : 0 < t₂'.totient := Nat.totient_pos.mpr ht₂'_pos
    have hu1_tot : 0 < u₁'.totient := Nat.totient_pos.mpr hu₁'_pos
    have hu2_tot : 0 < u₂'.totient := Nat.totient_pos.mpr hu₂'_pos
    have hreal :
        ((t₂' * u₁' * (t₁'.totient * u₂'.totient) : ℕ) : ℝ) =
          ((t₁' * u₂' * (t₂'.totient * u₁'.totient) : ℕ) : ℝ) := by
      push_cast
      have hne1 : (t₁' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht₁'_pos.ne'
      have hne2 : (t₂' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht₂'_pos.ne'
      have hne3 : (u₁' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu₁'_pos.ne'
      have hne4 : (u₂' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu₂'_pos.ne'
      have hne5 : (u₁'.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu1_tot.ne'
      have hne6 : (u₂'.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu2_tot.ne'
      field_simp at heq hcancel
      linarith
    exact_mod_cast hreal
  have hcop_cross : (t₂' * u₁').Coprime (t₁' * u₂') :=
    (hcop_t.symm.mul_right h22').mul_left (h11'.symm.mul_right hcop_u)
  have hdvd1 : t₂' * u₁' ∣ t₂'.totient * u₁'.totient :=
    hcop_cross.dvd_of_dvd_mul_left ⟨t₁'.totient * u₂'.totient, hnat_eq.symm⟩
  have hdvd2 : t₁' * u₂' ∣ t₁'.totient * u₂'.totient :=
    hcop_cross.symm.dvd_of_dvd_mul_left ⟨t₂'.totient * u₁'.totient, hnat_eq⟩
  have h21_one : t₂' = 1 ∧ u₁' = 1 :=
    eq_one_of_mul_le_totient_mul ht₂'_pos hu₁'_pos
      (Nat.le_of_dvd (Nat.mul_pos (Nat.totient_pos.mpr ht₂'_pos) (Nat.totient_pos.mpr hu₁'_pos))
        hdvd1)
  have h12_one : t₁' = 1 ∧ u₂' = 1 :=
    eq_one_of_mul_le_totient_mul ht₁'_pos hu₂'_pos
      (Nat.le_of_dvd (Nat.mul_pos (Nat.totient_pos.mpr ht₁'_pos) (Nat.totient_pos.mpr hu₂'_pos))
        hdvd2)
  have hTeq : T₁ = T₂ := by rw [hT₁_eq, hT₂_eq, h12_one.1, h21_one.1]
  have hUeq : U₁ = U₂ := by rw [hU₁_eq, hU₂_eq, h21_one.2, h12_one.2]
  exact hne.elim (fun h ↦ h hTeq) (fun h ↦ h hUeq)

/-- The number of positive exact (unitary) divisors of a positive natural number `n` is
`2 ^ ω(n)`. -/
theorem ncard_exactDivisors_eq_two_pow_omega {n : ℕ} (hn : 0 < n) :
    Set.ncard {t : ℕ | 0 < t ∧ TauCeti.Nat.IsExactDivisor t n} =
      2 ^ ArithmeticFunction.cardDistinctFactors n := by
  have hset : {t : ℕ | 0 < t ∧ TauCeti.Nat.IsExactDivisor t n} = (n.unitaryDivisors : Set ℕ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_unitaryDivisors_iff_isExactDivisor hn.ne']
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.pos, h⟩⟩
  rw [hset, Set.ncard_coe_finset, Nat.card_unitaryDivisors hn.ne']

end Auxiliary

/-! ### Degenerate Totient Ratio Set ($ad = bc$) -/

section DegenerateCase

private lemma isExactDivisor_tauPart (m : ℤ) {N : ℕ} (hN : 0 < N) :
    TauCeti.Nat.IsExactDivisor (tauPart m N) N := by
  refine ⟨tauPart_dvd_natAbs m N, ?_⟩
  have hmul : gammaPart m N * tauPart m N = N := gammaPart_mul_tauPart_nat hN m
  have hdiv : N / tauPart m N = gammaPart m N :=
    Nat.div_eq_of_eq_mul_left (tauPart_pos m N) hmul.symm
  rw [hdiv]
  exact (coprime_gammaPart_tauPart N m).symm

private lemma exists_shift_residue_exactDivisor {a c : ℕ} (hc : 0 < c) (d : ℤ) (t : ℕ) :
    ∃ n₀ : ℤ, ∀ q ∈ (tauPart c a).primeFactors,
      (c : ℤ) * n₀ + d ≡ (if q ∈ t.primeFactors then (1 : ℤ) else 0) [ZMOD q] := by
  classical
  set P := (tauPart c a).primeFactors
  set Q := UniqueFactorizationMonoid.radical (tauPart c a)
  have hP_ne : ∀ q ∈ P, q ≠ 0 := fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hP_pair : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq₁)
      (Nat.prime_of_mem_primeFactors hq₂)).mpr hne
  let e : ℕ → ℕ := fun q ↦ if q ∈ t.primeFactors then 1 else 0
  obtain ⟨x₀, hx₀⟩ := Nat.chineseRemainderOfFinset e id P hP_ne hP_pair
  have hcop_cQ : c.Coprime Q :=
    ((coprime_tauPart a c).coprime_dvd_left radical_dvd_self).symm
  let d' : ℕ := (d % (c : ℤ)).toNat
  have hd'_eq : (d' : ℤ) = d % (c : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg d (Int.natCast_ne_zero.mpr hc.ne'))
  obtain ⟨x, hx_c, hx_Q⟩ := Nat.chineseRemainder hcop_cQ d' x₀
  have hxc_int : (x : ℤ) ≡ d [ZMOD c] := by
    have h1 : (x : ℤ) ≡ (d' : ℤ) [ZMOD c] := Int.natCast_modEq_iff.mpr hx_c
    rw [hd'_eq] at h1
    exact h1.trans (Int.mod_modEq d c)
  obtain ⟨n₀, hn₀⟩ := Int.modEq_iff_add_fac.mp hxc_int.symm
  refine ⟨n₀, fun q hq ↦ ?_⟩
  have hq_dvd_Q : q ∣ Q := by
    change q ∣ UniqueFactorizationMonoid.radical (tauPart c a)
    rw [Nat.radical_eq_prod_primeFactors]
    exact Finset.dvd_prod_of_mem id hq
  have hxq_nat : x ≡ e q [MOD q] := (hx_Q.of_dvd hq_dvd_Q).trans (hx₀ q hq)
  have hxq_int : (x : ℤ) ≡ (e q : ℤ) [ZMOD q] := Int.natCast_modEq_iff.mpr hxq_nat
  have hlin : (c : ℤ) * n₀ + d = (x : ℤ) := by linarith
  rw [hlin]
  simpa [e] using hxq_int

private lemma tauPart_eq_of_residue_exactDivisor {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (d : ℤ)
    {t : ℕ} (ht : TauCeti.Nat.IsExactDivisor t (tauPart c a)) {n : ℤ}
    (hres : ∀ q ∈ (tauPart c a).primeFactors,
      (c : ℤ) * n + d ≡ (if q ∈ t.primeFactors then (1 : ℤ) else 0) [ZMOD q]) :
    tauPart ((c : ℤ) * n + d) a = tauPart d (gammaPart c a) * t := by
  have ha_split : (a : ℤ) = (gammaPart c a : ℤ) * (tauPart c a : ℤ) := by
    exact_mod_cast (gammaPart_mul_tauPart_nat ha c).symm
  have htau_split :
      tauPart ((c : ℤ) * n + d) a =
        tauPart ((c : ℤ) * n + d) (gammaPart c a) * tauPart ((c : ℤ) * n + d) (tauPart c a) := by
    conv_lhs => rw [ha_split]
    exact tauPart_mul ((c : ℤ) * n + d) (Int.natCast_ne_zero.mpr (gammaPart_pos c a).ne')
      (Int.natCast_ne_zero.mpr (tauPart_pos c a).ne')
  rw [htau_split, tauPart_gammaPart_linear_left ha hc n d]
  congr 1
  have hfilter :
      (tauPart c a).primeFactors.filter (fun q : ℕ ↦ ¬ (q : ℤ) ∣ (c : ℤ) * n + d) =
        t.primeFactors := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hqP, hndvd⟩
      by_contra hqt
      have h0 := hres q hqP
      simp only [hqt, ↓reduceIte] at h0
      exact hndvd (Int.modEq_zero_iff_dvd.mp h0)
    · intro hqt
      have hqP : q ∈ (tauPart c a).primeFactors := ht.primeFactors_subset hqt
      refine ⟨hqP, fun hdvd ↦ ?_⟩
      have h1 := hres q hqP
      simp only [hqt, ↓reduceIte] at h1
      have h01 : (0 : ℤ) ≡ (1 : ℤ) [ZMOD q] := (Int.modEq_zero_iff_dvd.mpr hdvd).symm.trans h1
      have hqdvd1 : (q : ℤ) ∣ 1 := by
        simpa using Int.modEq_iff_dvd.mp h01
      have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hqdvd1
      exact (Nat.prime_of_mem_primeFactors hqP).not_dvd_one hq1
  rw [tauPart_eq_prod]
  simp only [Int.natAbs_natCast]
  rw [hfilter]
  have hfac_eq :
      ∏ q ∈ t.primeFactors, q ^ (tauPart c a).factorization q =
        ∏ q ∈ t.primeFactors, q ^ t.factorization q := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hcases :=
      ((TauCeti.Nat.isExactDivisor_iff_factorization (tauPart_pos c a).ne').mp ht).2 q
    have hq_ne : t.factorization q ≠ 0 := by
      have hqp := Nat.prime_of_mem_primeFactors hq
      exact (hqp.factorization_pos_of_dvd ht.ne_zero (Nat.dvd_of_mem_primeFactors hq)).ne'
    rcases hcases with h0 | heq
    · exact absurd h0 hq_ne
    · rw [heq]
  rw [hfac_eq]
  exact Nat.prod_factorization_pow_eq_self ht.ne_zero

/-- For every pair of exact divisors `t ∥ tauPart c a` and `u ∥ tauPart a c`, infinitely many
admissible positive integers `n > max (-b / a) (-d / c)` simultaneously realize
`tauPart (c * n + d) a = tauPart d (gammaPart c a) * t` and
`tauPart (a * n + b) c = tauPart b (gammaPart a c) * u`. -/
theorem infinite_preimage_exactDivisors {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (b d : ℤ)
    {t u : ℕ} (ht : TauCeti.Nat.IsExactDivisor t (tauPart c a))
    (hu : TauCeti.Nat.IsExactDivisor u (tauPart a c)) :
    Set.Infinite {n : ℕ | 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (n : ℝ) ∧
      tauPart ((c : ℤ) * n + d) a = tauPart d (gammaPart c a) * t ∧
      tauPart ((a : ℤ) * n + b) c = tauPart b (gammaPart a c) * u} := by
  obtain ⟨n₀, hn₀⟩ := exists_shift_residue_exactDivisor (a := a) hc d t
  obtain ⟨n₁, hn₁⟩ := exists_shift_residue_exactDivisor (a := c) ha b u
  set Q := UniqueFactorizationMonoid.radical (tauPart c a)
  set R := UniqueFactorizationMonoid.radical (tauPart a c)
  have hQ_pos : 0 < Q := Nat.radical_pos _
  have hR_pos : 0 < R := Nat.radical_pos _
  have hcop_QR : Q.Coprime R := by
    have hQa : Q ∣ a := dvd_trans radical_dvd_self (tauPart_dvd_natAbs c a)
    exact ((coprime_tauPart c a).coprime_dvd_left radical_dvd_self).coprime_dvd_right hQa |>.symm
  let n₀' : ℕ := (n₀ % (Q : ℤ)).toNat
  let n₁' : ℕ := (n₁ % (R : ℤ)).toNat
  have hn₀'_eq : (n₀' : ℤ) = n₀ % (Q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n₀ (Int.natCast_ne_zero.mpr hQ_pos.ne'))
  have hn₁'_eq : (n₁' : ℤ) = n₁ % (R : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg n₁ (Int.natCast_ne_zero.mpr hR_pos.ne'))
  obtain ⟨r₀, hr₀_Q, hr₀_R⟩ := Nat.chineseRemainder hcop_QR n₀' n₁'
  let K : ℕ := max 1 (⌊max 0 (max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)))⌋₊ + 1)
  let seq : ℕ → ℕ := fun k ↦ r₀ + (k + K) * (Q * R)
  have hQR_pos : 0 < Q * R := Nat.mul_pos hQ_pos hR_pos
  have hinj : Function.Injective seq := by
    intro k₁ k₂ hEq
    have h1 : (k₁ + K) * (Q * R) = (k₂ + K) * (Q * R) := Nat.add_left_cancel hEq
    have h2 : k₁ + K = k₂ + K := Nat.eq_of_mul_eq_mul_right hQR_pos h1
    omega
  refine (Set.infinite_univ.image hinj.injOn).mono ?_
  rintro _ ⟨k, -, rfl⟩
  have hseq_ge_K : K ≤ seq k := by
    have hmul : k + K ≤ (k + K) * (Q * R) := Nat.le_mul_of_pos_right _ hQR_pos
    dsimp only [seq]
    omega
  have hpos : 0 < seq k := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hseq_ge_K
  have hgt : max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (seq k : ℝ) := by
    have hK_ge : ⌊max 0 (max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)))⌋₊ + 1 ≤ seq k :=
      le_trans (le_max_right _ _) hseq_ge_K
    have hlt := Nat.lt_floor_add_one (max 0 (max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ))))
    have hcast :
        ((⌊max 0 (max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)))⌋₊ + 1 : ℕ) : ℝ) ≤ (seq k : ℝ) :=
      Nat.cast_le.mpr hK_ge
    push_cast at hcast
    exact lt_of_le_of_lt (le_max_right 0 _) (lt_of_lt_of_le hlt hcast)
  have hmod_Q : (seq k : ℤ) ≡ n₀ [ZMOD Q] := by
    have h1 : (seq k : ℤ) ≡ (r₀ : ℤ) [ZMOD Q] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((k + K : ℕ) * (R : ℤ)), ?_⟩
      dsimp only [seq]
      push_cast
      ring
    have h2 : (r₀ : ℤ) ≡ (n₀' : ℤ) [ZMOD Q] := Int.natCast_modEq_iff.mpr hr₀_Q
    rw [hn₀'_eq] at h2
    exact (h1.trans h2).trans (Int.mod_modEq n₀ Q)
  have hmod_R : (seq k : ℤ) ≡ n₁ [ZMOD R] := by
    have h1 : (seq k : ℤ) ≡ (r₀ : ℤ) [ZMOD R] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-((k + K : ℕ) * (Q : ℤ)), ?_⟩
      dsimp only [seq]
      push_cast
      ring
    have h2 : (r₀ : ℤ) ≡ (n₁' : ℤ) [ZMOD R] := Int.natCast_modEq_iff.mpr hr₀_R
    rw [hn₁'_eq] at h2
    exact (h1.trans h2).trans (Int.mod_modEq n₁ R)
  refine ⟨hpos, hgt, ?_, ?_⟩
  · refine tauPart_eq_of_residue_exactDivisor ha hc d ht fun q hq ↦ ?_
    have hq_dvd : (q : ℤ) ∣ (Q : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      change q ∣ UniqueFactorizationMonoid.radical (tauPart c a)
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem id hq
    have hnq : (seq k : ℤ) ≡ n₀ [ZMOD q] := hmod_Q.of_dvd hq_dvd
    exact ((hnq.mul_left c).add_right d).trans (hn₀ q hq)
  · refine tauPart_eq_of_residue_exactDivisor hc ha b hu fun r hr ↦ ?_
    have hr_dvd : (r : ℤ) ∣ (R : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      change r ∣ UniqueFactorizationMonoid.radical (tauPart a c)
      rw [Nat.radical_eq_prod_primeFactors]
      exact Finset.dvd_prod_of_mem id hr
    have hnr : (seq k : ℤ) ≡ n₁ [ZMOD r] := hmod_R.of_dvd hr_dvd
    exact ((hnr.mul_left a).add_right b).trans (hn₁ r hr)

private lemma phiRatio_eq_normalized_tauPart {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {b d : ℤ}
    (hdet : (a : ℤ) * d = b * (c : ℤ)) {n : ℕ}
    (hn : max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (n : ℝ)) :
    (((a * (n : ℤ) + b).toNat.totient : ℝ) / ((c * (n : ℤ) + d).toNat.totient : ℝ)) =
      ((a : ℝ) / (c : ℝ)) *
        (((tauPart ((c : ℤ) * n + d) a).totient : ℝ) / (tauPart ((c : ℤ) * n + d) a : ℝ)) /
        (((tauPart ((a : ℤ) * n + b) c).totient : ℝ) / (tauPart ((a : ℤ) * n + b) c : ℝ)) := by
  have hα_int : 0 < (a : ℤ) * (n : ℤ) + b :=
    int_mul_add_pos_of_gt_neg_div ha (lt_of_le_of_lt (le_max_left _ _) hn)
  have hβ_int : 0 < (c : ℤ) * (n : ℤ) + d :=
    int_mul_add_pos_of_gt_neg_div hc (lt_of_le_of_lt (le_max_right _ _) hn)
  set α : ℕ := ((a : ℤ) * (n : ℤ) + b).toNat
  set β : ℕ := ((c : ℤ) * (n : ℤ) + d).toNat
  have hα_pos : 0 < α := Int.lt_toNat.mpr hα_int
  have hβ_pos : 0 < β := Int.lt_toNat.mpr hβ_int
  have hα_coe : (α : ℤ) = (a : ℤ) * (n : ℤ) + b := Int.toNat_of_nonneg hα_int.le
  have hβ_coe : (β : ℤ) = (c : ℤ) * (n : ℤ) + d := Int.toNat_of_nonneg hβ_int.le
  have hprod_eq : β * a = α * c := by
    have hz : ((β * a : ℕ) : ℤ) = ((α * c : ℕ) : ℤ) := by
      push_cast
      rw [hα_coe, hβ_coe]
      linarith
    exact_mod_cast hz
  have htot_eq :
      gammaPart β a * (tauPart β a).totient * β.totient =
        gammaPart α c * (tauPart α c).totient * α.totient := by
    rw [← totient_mul_eq_gamma_tau hβ_pos ha, ← totient_mul_eq_gamma_tau hα_pos hc, hprod_eq]
  have ha_fac : gammaPart β a * tauPart β a = a := gammaPart_mul_tauPart_nat ha β
  have hc_fac : gammaPart α c * tauPart α c = c := gammaPart_mul_tauPart_nat hc α
  rw [← hα_coe, ← hβ_coe]
  have htot_real :
      (gammaPart β a : ℝ) * ((tauPart β a).totient : ℝ) * (β.totient : ℝ) =
        (gammaPart α c : ℝ) * ((tauPart α c).totient : ℝ) * (α.totient : ℝ) := by
    exact_mod_cast htot_eq
  have ha_real : (gammaPart β a : ℝ) * (tauPart β a : ℝ) = (a : ℝ) := by exact_mod_cast ha_fac
  have hc_real : (gammaPart α c : ℝ) * (tauPart α c : ℝ) = (c : ℝ) := by exact_mod_cast hc_fac
  have hβ_tot_ne : (β.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hβ_pos).ne'
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hta_ne : (tauPart β a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tauPart_pos β a).ne'
  have htc_ne : (tauPart α c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (tauPart_pos α c).ne'
  have htc_tot_ne : ((tauPart α c).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (tauPart_pos α c)).ne'
  field_simp
  calc
    (α.totient : ℝ) * (c : ℝ) * (tauPart β a : ℝ) * ((tauPart α c).totient : ℝ)
        = (α.totient : ℝ) * ((gammaPart α c : ℝ) * (tauPart α c : ℝ)) *
            (tauPart β a : ℝ) * ((tauPart α c).totient : ℝ) := by rw [hc_real]
    _ = ((gammaPart α c : ℝ) * ((tauPart α c).totient : ℝ) * (α.totient : ℝ)) *
            (tauPart α c : ℝ) * (tauPart β a : ℝ) := by ring
    _ = ((gammaPart β a : ℝ) * ((tauPart β a).totient : ℝ) * (β.totient : ℝ)) *
            (tauPart α c : ℝ) * (tauPart β a : ℝ) := by rw [← htot_real]
    _ = (β.totient : ℝ) * ((gammaPart β a : ℝ) * (tauPart β a : ℝ)) *
            ((tauPart β a).totient : ℝ) * (tauPart α c : ℝ) := by ring
    _ = (β.totient : ℝ) * (a : ℝ) * ((tauPart β a).totient : ℝ) * (tauPart α c : ℝ) := by
          rw [ha_real]

private lemma totient_div_mul_of_coprime {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : x.Coprime y) :
    (((x * y).totient : ℝ) / ((x * y : ℕ) : ℝ)) =
      ((x.totient : ℝ) / (x : ℝ)) * ((y.totient : ℝ) / (y : ℝ)) := by
  rw [Nat.totient_mul hcop]
  push_cast
  have hx0 : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  field_simp

/-- Closed-form description of `phiRatioSet a c b d` in the degenerate case `a * d = b * c` as
the image of pairs of exact divisors `(t, u)` of `(tauPart c a, tauPart a c)`. -/
theorem phiRatioSet_eq_image_exactDivisors {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {b d : ℤ}
    (hdet : (a : ℤ) * d = b * (c : ℤ)) :
    phiRatioSet a c b d =
      (fun p : ℕ × ℕ ↦
        ((a : ℝ) / (c : ℝ)) *
          (((tauPart d (gammaPart c a)).totient : ℝ) / (tauPart d (gammaPart c a) : ℝ)) /
          (((tauPart b (gammaPart a c)).totient : ℝ) / (tauPart b (gammaPart a c) : ℝ)) *
          ((((p.1.totient : ℝ) / (p.1 : ℝ)) / ((p.2.totient : ℝ) / (p.2 : ℝ))))) ''
        {p : ℕ × ℕ |
          TauCeti.Nat.IsExactDivisor p.1 (tauPart c a) ∧
            TauCeti.Nat.IsExactDivisor p.2 (tauPart a c)} := by
  have hcop_left : ∀ {t : ℕ}, TauCeti.Nat.IsExactDivisor t (tauPart c a) →
      (tauPart d (gammaPart c a)).Coprime t := fun ht ↦
    ((coprime_gammaPart_tauPart a c).coprime_dvd_left
      (by simpa [Int.natAbs_natCast] using tauPart_dvd_natAbs d (gammaPart c a))).coprime_dvd_right
      ht.dvd
  have hcop_right : ∀ {u : ℕ}, TauCeti.Nat.IsExactDivisor u (tauPart a c) →
      (tauPart b (gammaPart a c)).Coprime u := fun hu ↦
    ((coprime_gammaPart_tauPart c a).coprime_dvd_left
      (by simpa [Int.natAbs_natCast] using tauPart_dvd_natAbs b (gammaPart a c))).coprime_dvd_right
      hu.dvd
  have hcombine :
      ∀ {n : ℕ} {t u : ℕ},
        max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (n : ℝ) →
        TauCeti.Nat.IsExactDivisor t (tauPart c a) →
        TauCeti.Nat.IsExactDivisor u (tauPart a c) →
        tauPart ((c : ℤ) * n + d) a = tauPart d (gammaPart c a) * t →
        tauPart ((a : ℤ) * n + b) c = tauPart b (gammaPart a c) * u →
        ((a * (n : ℤ) + b).toNat.totient : ℝ) / ((c * (n : ℤ) + d).toNat.totient : ℝ) =
          ((a : ℝ) / (c : ℝ)) *
            (((tauPart d (gammaPart c a)).totient : ℝ) / (tauPart d (gammaPart c a) : ℝ)) /
            (((tauPart b (gammaPart a c)).totient : ℝ) / (tauPart b (gammaPart a c) : ℝ)) *
            (((t.totient : ℝ) / (t : ℝ)) / ((u.totient : ℝ) / (u : ℝ))) := by
    intro n t u hn ht hu hta htc
    rw [phiRatio_eq_normalized_tauPart ha hc hdet hn, hta, htc,
      totient_div_mul_of_coprime (tauPart_pos _ _) ht.pos (hcop_left ht),
      totient_div_mul_of_coprime (tauPart_pos _ _) hu.pos (hcop_right hu)]
    ring
  ext x
  simp only [mem_phiRatioSet_iff, Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨n, _, hn, rfl⟩
    let t := tauPart ((c : ℤ) * n + d) (tauPart c a)
    let u := tauPart ((a : ℤ) * n + b) (tauPart a c)
    have ht : TauCeti.Nat.IsExactDivisor t (tauPart c a) :=
      isExactDivisor_tauPart _ (tauPart_pos c a)
    have hu : TauCeti.Nat.IsExactDivisor u (tauPart a c) :=
      isExactDivisor_tauPart _ (tauPart_pos a c)
    have ha_split : (a : ℤ) = (gammaPart c a : ℤ) * (tauPart c a : ℤ) := by
      exact_mod_cast (gammaPart_mul_tauPart_nat ha c).symm
    have hc_split : (c : ℤ) = (gammaPart a c : ℤ) * (tauPart a c : ℤ) := by
      exact_mod_cast (gammaPart_mul_tauPart_nat hc a).symm
    have hta : tauPart ((c : ℤ) * n + d) a = tauPart d (gammaPart c a) * t := by
      conv_lhs => rw [ha_split]
      rw [tauPart_mul _ (Int.natCast_ne_zero.mpr (gammaPart_pos c a).ne')
        (Int.natCast_ne_zero.mpr (tauPart_pos c a).ne'), tauPart_gammaPart_linear_left ha hc n d]
    have htc : tauPart ((a : ℤ) * n + b) c = tauPart b (gammaPart a c) * u := by
      conv_lhs => rw [hc_split]
      rw [tauPart_mul _ (Int.natCast_ne_zero.mpr (gammaPart_pos a c).ne')
        (Int.natCast_ne_zero.mpr (tauPart_pos a c).ne'), tauPart_gammaPart_linear_right ha hc n b]
    exact ⟨t, u, ⟨ht, hu⟩, (hcombine hn ht hu hta htc).symm⟩
  · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
    obtain ⟨n, hnpos, hn, hta, htc⟩ := (infinite_preimage_exactDivisors ha hc b d ht hu).nonempty
    exact ⟨n, hnpos, hn, (hcombine hn ht hu hta htc).symm⟩

private lemma exactDivisor_prod_eq_unitaryDivisors (a c : ℕ) :
    {p : ℕ × ℕ |
      TauCeti.Nat.IsExactDivisor p.1 (tauPart c a) ∧
        TauCeti.Nat.IsExactDivisor p.2 (tauPart a c)} =
      ((tauPart c a).unitaryDivisors : Set ℕ) ×ˢ ((tauPart a c).unitaryDivisors : Set ℕ) := by
  ext ⟨t, u⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Finset.mem_coe,
    Nat.mem_unitaryDivisors_iff_isExactDivisor (tauPart_pos c a).ne',
    Nat.mem_unitaryDivisors_iff_isExactDivisor (tauPart_pos a c).ne']

/-- In the degenerate case `a * d = b * c`, the totient ratio set `phiRatioSet a c b d` is
finite. -/
theorem phiRatioSet_finite_of_det_eq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {b d : ℤ}
    (hdet : (a : ℤ) * d = b * (c : ℤ)) :
    (phiRatioSet a c b d).Finite := by
  rw [phiRatioSet_eq_image_exactDivisors ha hc hdet, exactDivisor_prod_eq_unitaryDivisors]
  exact ((tauPart c a).unitaryDivisors.finite_toSet.prod
    (tauPart a c).unitaryDivisors.finite_toSet).image _

/-- In the degenerate case `a * d = b * c`, the totient ratio set `phiRatioSet a c b d` has exact
cardinality `2 ^ ω(tauPart c a * tauPart a c)`. -/
theorem ncard_phiRatioSet_of_det_eq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {b d : ℤ}
    (hdet : (a : ℤ) * d = b * (c : ℤ)) :
    (phiRatioSet a c b d).ncard =
      2 ^ ArithmeticFunction.cardDistinctFactors (tauPart c a * tauPart a c) := by
  rw [phiRatioSet_eq_image_exactDivisors ha hc hdet]
  set S : Set (ℕ × ℕ) :=
    {p : ℕ × ℕ |
      TauCeti.Nat.IsExactDivisor p.1 (tauPart c a) ∧
        TauCeti.Nat.IsExactDivisor p.2 (tauPart a c)}
  let C : ℝ :=
    ((a : ℝ) / (c : ℝ)) *
      (((tauPart d (gammaPart c a)).totient : ℝ) / (tauPart d (gammaPart c a) : ℝ)) /
      (((tauPart b (gammaPart a c)).totient : ℝ) / (tauPart b (gammaPart a c) : ℝ))
  let f : ℕ × ℕ → ℝ :=
    fun p ↦ C * (((p.1.totient : ℝ) / (p.1 : ℝ)) / ((p.2.totient : ℝ) / (p.2 : ℝ)))
  have hC_pos : 0 < C := by
    have h1 : 0 < (tauPart d (gammaPart c a)).totient :=
      Nat.totient_pos.mpr (tauPart_pos d (gammaPart c a))
    have h2 : 0 < (tauPart b (gammaPart a c)).totient :=
      Nat.totient_pos.mpr (tauPart_pos b (gammaPart a c))
    have h3 : 0 < tauPart d (gammaPart c a) := tauPart_pos d (gammaPart c a)
    have h4 : 0 < tauPart b (gammaPart a c) := tauPart_pos b (gammaPart a c)
    positivity
  have hcop_tau : (tauPart c a).Coprime (tauPart a c) :=
    ((coprime_tauPart c a).coprime_dvd_right (tauPart_dvd_natAbs c a)).symm
  have hinj : Set.InjOn f S := by
    rintro ⟨t₁, u₁⟩ ⟨ht₁, hu₁⟩ ⟨t₂, u₂⟩ ⟨ht₂, hu₂⟩ hf
    dsimp only at ht₁ hu₁ ht₂ hu₂
    have hratio :
        ((t₁.totient : ℝ) / (t₁ : ℝ)) / ((u₁.totient : ℝ) / (u₁ : ℝ)) =
          ((t₂.totient : ℝ) / (t₂ : ℝ)) / ((u₂.totient : ℝ) / (u₂ : ℝ)) :=
      mul_left_cancel₀ hC_pos.ne' hf
    have hrad_eq :
        UniqueFactorizationMonoid.radical t₁ = UniqueFactorizationMonoid.radical t₂ ∧
          UniqueFactorizationMonoid.radical u₁ = UniqueFactorizationMonoid.radical u₂ := by
      by_contra hnot
      push Not at hnot
      have hne :
          UniqueFactorizationMonoid.radical t₁ ≠ UniqueFactorizationMonoid.radical t₂ ∨
            UniqueFactorizationMonoid.radical u₁ ≠ UniqueFactorizationMonoid.radical u₂ := by
        by_cases h1 :
            UniqueFactorizationMonoid.radical t₁ = UniqueFactorizationMonoid.radical t₂
        · exact Or.inr (hnot h1)
        · exact Or.inl h1
      exact totient_div_ratio_ne_of_radical_ne ht₁.pos ht₂.pos hu₁.pos hu₂.pos
        ((hcop_tau.coprime_dvd_left ht₁.dvd).coprime_dvd_right hu₁.dvd)
        ((hcop_tau.coprime_dvd_left ht₁.dvd).coprime_dvd_right hu₂.dvd)
        ((hcop_tau.coprime_dvd_left ht₂.dvd).coprime_dvd_right hu₁.dvd)
        ((hcop_tau.coprime_dvd_left ht₂.dvd).coprime_dvd_right hu₂.dvd) hne hratio
    have ht_eq : t₁ = t₂ := by
      have hpf : t₁.primeFactors = t₂.primeFactors := by
        rw [← Nat.primeFactors_radical t₁, ← Nat.primeFactors_radical t₂, hrad_eq.1]
      rw [← ht₁.prodPrimePow_primeFactors, ← ht₂.prodPrimePow_primeFactors, hpf]
    have hu_eq : u₁ = u₂ := by
      have hpf : u₁.primeFactors = u₂.primeFactors := by
        rw [← Nat.primeFactors_radical u₁, ← Nat.primeFactors_radical u₂, hrad_eq.2]
      rw [← hu₁.prodPrimePow_primeFactors, ← hu₂.prodPrimePow_primeFactors, hpf]
    exact Prod.ext ht_eq hu_eq
  change (f '' S).ncard = _
  rw [hinj.ncard_image]
  dsimp only [S]
  rw [exactDivisor_prod_eq_unitaryDivisors, Set.ncard_prod, Set.ncard_coe_finset,
    Set.ncard_coe_finset, Nat.card_unitaryDivisors (tauPart_pos c a).ne',
    Nat.card_unitaryDivisors (tauPart_pos a c).ne', ← pow_add,
    ← ArithmeticFunction.cardDistinctFactors_mul hcop_tau]

end DegenerateCase

/-! ### Combined Totient-Ratio Dichotomy -/

section CombinedDichotomy

/-- Combined dichotomy for the totient ratio set `phiRatioSet a c b d`: for positive integers
`a, c` and integers `b, d`, if `a * d ≠ b * c` then `phiRatioSet a c b d` is dense in `(0, ∞)`,
whereas if `a * d = b * c` then `phiRatioSet a c b d` is finite of cardinality
`2 ^ ω(τ_c(a) * τ_a(c))`. -/
theorem phiRatioSet_dichotomy {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (b d : ℤ) :
    ((a : ℤ) * d ≠ b * (c : ℤ) → Set.Ioi (0 : ℝ) ⊆ closure (phiRatioSet a c b d)) ∧
      ((a : ℤ) * d = b * (c : ℤ) →
        (phiRatioSet a c b d).Finite ∧
          (phiRatioSet a c b d).ncard =
            2 ^ ArithmeticFunction.cardDistinctFactors (tauPart c a * tauPart a c)) :=
  ⟨fun hne ↦ phiRatioSet_dense_Ioi_of_det_ne ha hc hne,
    fun heq ↦ ⟨phiRatioSet_finite_of_det_eq ha hc heq, ncard_phiRatioSet_of_det_eq ha hc heq⟩⟩

end CombinedDichotomy

end Papers.arxiv_2411_11065
