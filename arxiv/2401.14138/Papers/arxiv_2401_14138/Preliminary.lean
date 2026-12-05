module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Primes
public import Papers.arxiv_2401_14138.Valuations
import Mathlib.NumberTheory.Bertrand
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Preliminary Non-Squareness Results for Truncated Logarithmic Discriminants

This module formalizes Section 3 and the introductory theorems of `arXiv:2401.14138v1`.

## Main declarations

* `Papers.«arxiv-2401.14138».discr_truncLogPoly_four`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_four`: exact value `725 / 432` and
  non-squareness of `(truncLogPoly 4).discr`.
* `Papers.«arxiv-2401.14138».discr_truncLogPoly_neg_of_mod_four_eq_two_or_three`: negativity of
  `(truncLogPoly n).discr` when `n ≡ 2, 3 (mod 4)`.
* `Papers.«arxiv-2401.14138».exists_prime_in_open_half_sub_two`,
  `Papers.«arxiv-2401.14138».not_dvd_P_of_prime_in_interval`: Bertrand prime
  `ℓ ∈ (n / 2, n - 2)` for `4 ∣ n` with `8 ≤ n`, and `ℓ ∤ P n`.
* `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_of_mod_four_ne_one`: Proposition
  `\label{easyprop}`, non-squareness of `(truncLogPoly n).discr` whenever
  `n ≡ 0, 2, 3 (mod 4)` and `1 ≤ n`.
* `Papers.«arxiv-2401.14138».not_dvd_P_of_prime_pow`,
  `Papers.«arxiv-2401.14138».coprime_P_of_prime_pow_mod_four_eq_one`,
  `Papers.«arxiv-2401.14138».coprime_P_of_odd_prime_pow_even`: Theorems `\label{prime_power}`
  and `\label{sqthm}`, coprimality of `P (p ^ e)` with `p`.
* `Papers.«arxiv-2401.14138».not_isSquare_discr_of_prime_pow_odd`,
  `Papers.«arxiv-2401.14138».isSquare_discr_iff_of_prime_pow_even`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_iff_of_prime_pow_even`: Section 3 corollary for
  prime powers with `p ≡ 1 (mod 4)`.
* `Papers.«arxiv-2401.14138».not_isSquare_discr_mainthm1`: Theorem `\label{mainthm1}`,
  non-squareness when `n ≢ 1 (mod 4)` or `n ≡ 1 (mod 4)` is an odd prime power.

## Source correspondence

* `\label{easyprop}`:
  `Papers.«arxiv-2401.14138».not_isSquare_discr_truncLogPoly_of_mod_four_ne_one`.
* `\label{prime_power}`: `Papers.«arxiv-2401.14138».coprime_P_of_prime_pow_mod_four_eq_one`.
* `\label{sqthm}`: `Papers.«arxiv-2401.14138».coprime_P_of_odd_prime_pow_even`.
* Section 3 unnamed corollary: `Papers.«arxiv-2401.14138».not_isSquare_discr_of_prime_pow_odd`,
  `Papers.«arxiv-2401.14138».isSquare_discr_iff_of_prime_pow_even`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_iff_of_prime_pow_even`.
* `\label{mainthm1}`: `Papers.«arxiv-2401.14138».not_isSquare_discr_mainthm1`.
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Proposition `easyprop`: `n ≢ 1 (mod 4)` -/

/-- Exact value `(truncLogPoly 4).discr = 725 / 432`. -/
theorem discr_truncLogPoly_four : (truncLogPoly 4).discr = 725 / 432 := by
  have hP4 : P 4 = 725 := by
    have hred : reducedIntPoly 4 = 11 + 8 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
      rw [reducedIntPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [reducedCoeff_zero, reducedCoeff_of_ne_zero,
        show Nat.lcmUpto 4 = 12 by decide]
    have hderiv : truncLogDerivPoly 4 =
        1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
      rw [truncLogDerivPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    let f : ℤ[X] := 11 + 8 * Polynomial.X + 2 * Polynomial.X ^ 2
    let g : ℤ[X] := 1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3
    let lin : ℤ[X] := 7 + 3 * Polynomial.X
    have hf_deg : f.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_mul_le).trans (by simp))))
        ((natDegree_mul_le).trans (by simp)))
    have hlin_deg : lin.natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
    have hid1 : C 2 * g = C 5 * lin + f * (Polynomial.X - 3) := by
      dsimp only [f, g, lin]; simp only [C_ofNat]; ring
    have hid2 : C 9 * f = C 29 + lin * (6 * Polynomial.X + 10) := by
      dsimp only [f, lin]; simp only [C_ofNat]; ring
    have hres1 : (4 : ℤ) * P 4 = 100 * f.resultant lin 2 1 := by
      calc (4 : ℤ) * P 4
          = (2 : ℤ) ^ 2 * f.resultant g 2 3 := by
            rw [P_eq_resultant_reducedIntPoly (by decide), hred, hderiv]; rfl
        _ = f.resultant (C 2 * g) 2 3 := (resultant_C_mul_right f g 2 3 2).symm
        _ = f.resultant (C 5 * lin) 2 3 := by
            rw [hid1]
            exact resultant_add_mul_right f (C 5 * lin) (Polynomial.X - 3) 2 3 (by
              have : (Polynomial.X - 3 : ℤ[X]).natDegree ≤ 1 := by
                rw [← C_ofNat, natDegree_X_sub_C]
              omega) hf_deg
        _ = (f.coeff 2) ^ 2 * f.resultant (C 5 * lin) 2 1 := by
            rw [show (3 : ℕ) = 1 + 2 by decide, resultant_add_right_deg _ _ _ _ _
              ((natDegree_C_mul_le _ _).trans hlin_deg)]
        _ = 100 * f.resultant lin 2 1 := by
            have hfc : f.coeff 2 = 2 := by dsimp only [f]; simp [coeff_X]
            rw [hfc, resultant_C_mul_right]; ring
    have hres2 : (9 : ℤ) * f.resultant lin 2 1 = 9 * 29 := by
      calc (9 : ℤ) * f.resultant lin 2 1
          = (C 9 * f).resultant lin 2 1 := by simpa using (resultant_C_mul_left f lin 2 1 9).symm
        _ = (C 29).resultant lin 2 1 := by
            rw [hid2]
            exact resultant_add_mul_left (C 29) lin (6 * Polynomial.X + 10) 2 1 (by
              have : (6 * Polynomial.X + 10 : ℤ[X]).natDegree ≤ 1 :=
                (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
              omega) hlin_deg
        _ = (-1) ^ (2 * 1) * (lin.coeff 1) ^ 2 * (29 : ℤ) ^ 1 := resultant_C_left lin 2 1 29
        _ = 9 * 29 := by
            have hlc : lin.coeff 1 = 3 := by dsimp only [lin]; simp
            rw [hlc]; norm_num
    have hres_val : f.resultant lin 2 1 = 29 := by linarith
    rw [hres_val] at hres1
    linarith
  rw [discr_truncLogPoly (by decide : 1 ≤ 4), hP4, show Nat.lcmUpto 4 = 12 by decide]
  norm_num

/-- `(truncLogPoly 4).discr` is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_four : ¬ IsSquare (truncLogPoly 4).discr := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine not_isSquare_rat_of_odd_padicValRat Nat.prime_three ?_
  rw [discr_truncLogPoly_four, show (725 : ℚ) / 432 = ((725 : ℕ) : ℚ) / ((3 ^ 3 * 16 : ℕ) : ℚ)
    by norm_num]
  rw [padicValRat.div (by norm_num) (by norm_num), padicValRat.of_nat, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd (by decide),
    Nat.multiplicity_mul (by decide) (by decide),
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd (by decide)]
  exact ⟨-2, by norm_num⟩

private theorem odd_mul_pred_div_two_of_mod_four_eq_two_or_three {n : ℕ}
    (hmod : n % 4 = 2 ∨ n % 4 = 3) : Odd (n * (n - 1) / 2) := by
  rcases hmod with h2 | h3
  · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 2 := ⟨n / 4, by omega⟩
    rw [hk, show (4 * k + 2) * (4 * k + 2 - 1) = 2 * ((2 * k + 1) * (4 * k + 1)) by
      rw [show 4 * k + 2 - 1 = 4 * k + 1 by omega]; ring,
      Nat.mul_div_right _ (by decide)]
    exact ⟨4 * k * k + 3 * k, by ring⟩
  · obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    rw [hk, show (4 * k + 3) * (4 * k + 3 - 1) = 2 * ((4 * k + 3) * (2 * k + 1)) by
      rw [show 4 * k + 3 - 1 = 4 * k + 2 by omega]; ring,
      Nat.mul_div_right _ (by decide)]
    exact ⟨4 * k * k + 5 * k + 1, by ring⟩

/-- When `1 ≤ n` and `n ≡ 2, 3 (mod 4)`, `(truncLogPoly n).discr` is strictly negative. -/
theorem discr_truncLogPoly_neg_of_mod_four_eq_two_or_three {n : ℕ} (hn : 1 ≤ n)
    (hmod : n % 4 = 2 ∨ n % 4 = 3) : (truncLogPoly n).discr < 0 := by
  rw [discr_truncLogPoly hn,
    (odd_mul_pred_div_two_of_mod_four_eq_two_or_three hmod).neg_one_pow]
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hL_pos : (0 : ℚ) < (Nat.lcmUpto n : ℚ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Nat.lcmUpto_pos n)) _
  have hP_pos : (0 : ℚ) < (P n : ℚ) := Int.cast_pos.mpr (P_pos hn)
  have hpos : 0 < ((n : ℚ) / (Nat.lcmUpto n : ℚ) ^ (n - 1)) * (P n : ℚ) :=
    mul_pos (div_pos hn_pos hL_pos) hP_pos
  linarith

/-- For every multiple `n ≥ 8` of `4`, there exists a prime `ℓ` with `n / 2 < ℓ < n - 2`. -/
theorem exists_prime_in_open_half_sub_two {n : ℕ} (hn : 8 ≤ n) (h4 : 4 ∣ n) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ n / 2 < ℓ ∧ ℓ < n - 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn8
  · exact ⟨5, Nat.prime_five, by decide, by decide⟩
  · have hn12 : 12 ≤ n := by omega
    obtain ⟨ℓ, hℓ, hlt, hle⟩ := Nat.bertrand (n / 2 - 1) (by omega)
    have h2 : 2 ∣ n := dvd_trans (by decide) h4
    have hne1 : ℓ ≠ n / 2 := by
      rintro rfl
      have hd : 2 ∣ n / 2 := by omega
      have h2eq := (Nat.dvd_prime hℓ).mp hd
      rcases h2eq with h1 | h2' <;> omega
    have hne2 : ℓ ≠ n - 2 := by
      rintro rfl
      have hd : 2 ∣ n - 2 := by omega
      have h2eq := (Nat.dvd_prime hℓ).mp hd
      rcases h2eq with h1 | h2' <;> omega
    refine ⟨ℓ, hℓ, by omega, by omega⟩

private theorem dvd_lcmUpto_div_of_not_dvd {p n k : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) (hp_lcm : p ∣ Nat.lcmUpto n) (hndvd : ¬ p ∣ k) :
    p ∣ Nat.lcmUpto n / k := by
  have hmul : k * (Nat.lcmUpto n / k) = Nat.lcmUpto n :=
    Nat.mul_div_cancel' (Nat.dvd_lcmUpto hk1 hkn)
  exact (hp.dvd_mul.mp (hmul.symm ▸ hp_lcm)).resolve_left hndvd

private lemma cast_zmod_nat {p a : ℕ} :
    Int.castRingHom (ZMod p) (a : ℤ) = (a : ZMod p) := Int.cast_natCast a

private lemma cast_zmod_eq_zero_of_dvd {p a : ℕ} (h : p ∣ a) :
    Int.castRingHom (ZMod p) (a : ℤ) = 0 := by
  rw [cast_zmod_nat, ZMod.natCast_eq_zero_iff]
  exact h

/-- If `8 ≤ n`, `4 ∣ n`, and `ℓ` is a prime with `n / 2 < ℓ < n - 2`, then `ℓ ∤ P n`. -/
theorem not_dvd_P_of_prime_in_interval {n ℓ : ℕ} (hn : 8 ≤ n) (h4 : 4 ∣ n) (hℓ : ℓ.Prime)
    (hlt1 : n / 2 < ℓ) (hlt2 : ℓ < n - 2) : ¬ (ℓ : ℤ) ∣ P n := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hn_two_mul : n = 2 * (n / 2) := (Nat.mul_div_cancel' (dvd_trans (by decide) h4)).symm
  have hlt2l : n < 2 * ℓ := by omega
  have hℓ_lcm : ℓ ∣ Nat.lcmUpto n := Nat.dvd_lcmUpto hℓ.pos (by omega)
  have hℓ2_ndvd : ¬ ℓ ^ 2 ∣ Nat.lcmUpto n := by
    rw [hℓ.pow_dvd_lcmUpto_iff two_ne_zero, not_le]
    have h2le : 2 ≤ ℓ := hℓ.two_le
    nlinarith
  have hℓ_ndvd_div : ¬ ℓ ∣ Nat.lcmUpto n / ℓ := by
    intro hdiv
    have hmul : ℓ * (Nat.lcmUpto n / ℓ) = Nat.lcmUpto n :=
      Nat.mul_div_cancel' hℓ_lcm
    rw [pow_two] at hℓ2_ndvd
    exact hℓ2_ndvd (hmul ▸ Nat.mul_dvd_mul_left ℓ hdiv)
  have hndvd_other : ∀ m : ℕ, 1 ≤ m → m ≤ n → m ≠ ℓ → ℓ ∣ Nat.lcmUpto n / m := by
    intro m hm1 hmn hmne
    refine dvd_lcmUpto_div_of_not_dvd hℓ hm1 hmn hℓ_lcm fun ⟨t, ht⟩ ↦ ?_
    rcases t with _ | _ | t
    · omega
    · exact hmne (by omega)
    · nlinarith
  let φ : ℤ →+* ZMod ℓ := Int.castRingHom (ZMod ℓ)
  let c : ZMod ℓ := ((Nat.lcmUpto n / ℓ : ℕ) : ZMod ℓ)
  have hc0 : c ≠ 0 := by
    simpa [c, ZMod.natCast_eq_zero_iff] using hℓ_ndvd_div
  have hmap_red : (reducedIntPoly n).map φ = C c * Polynomial.X ^ ℓ := by
    ext k
    rw [coeff_map, coeff_reducedIntPoly, coeff_C_mul_X_pow]
    by_cases hk : k < n - 1
    · rw [ite_eq_left hk]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [ite_eq_right hℓ.ne_zero.symm, reducedCoeff_zero]
        have h1 : φ (Nat.lcmUpto n : ℤ) = 0 := cast_zmod_eq_zero_of_dvd hℓ_lcm
        have h2 : φ ((Nat.lcmUpto n / n : ℕ) : ℤ) = 0 :=
          cast_zmod_eq_zero_of_dvd (hndvd_other n (by omega) le_rfl (by omega))
        have h3 : φ ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ) = 0 :=
          cast_zmod_eq_zero_of_dvd (hndvd_other (n - 1) (by omega) (by omega) (by omega))
        rw [map_sub, map_add, h1, h2, h3, add_zero, sub_zero]
      · rw [reducedCoeff_of_ne_zero hk0]
        have h3 : φ ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ) = 0 :=
          cast_zmod_eq_zero_of_dvd (hndvd_other (n - 1) (by omega) (by omega) (by omega))
        by_cases hkℓ : k = ℓ
        · subst hkℓ
          rw [ite_eq_left rfl, map_sub, h3, sub_zero, cast_zmod_nat]
        · rw [ite_eq_right hkℓ]
          have h2 : φ ((Nat.lcmUpto n / k : ℕ) : ℤ) = 0 :=
            cast_zmod_eq_zero_of_dvd (hndvd_other k (by omega) (by omega) hkℓ)
          rw [map_sub, h2, h3, sub_self]
    · rw [ite_eq_right hk, ite_eq_right (by omega), map_zero]
  have hP_mod : φ (P n) = (C c * Polynomial.X ^ ℓ).resultant
      ((truncLogDerivPoly n).map φ) (n - 2) (n - 1) := by
    rw [P_eq_resultant_reducedIntPoly (by omega), ← resultant_map_map, hmap_red]
  have hdeg_split : n - 2 = ℓ + (n - 2 - ℓ) := by omega
  have hdeg_le : (C c * Polynomial.X ^ ℓ).natDegree ≤ ℓ := natDegree_C_mul_X_pow_le c ℓ
  have hderiv_le : ((truncLogDerivPoly n).map φ).natDegree ≤ n - 1 :=
    natDegree_map_le.trans (natDegree_truncLogDerivPoly n).le
  have hcoeff_top : ((truncLogDerivPoly n).map φ).coeff (n - 1) = 1 := by
    rw [coeff_map, coeff_truncLogDerivPoly, ite_eq_left (by omega), map_one]
  have hcoeff_zero : ((truncLogDerivPoly n).map φ).coeff 0 = 1 := by
    rw [coeff_map, coeff_truncLogDerivPoly, ite_eq_left (by omega), map_one]
  rw [hdeg_split, resultant_add_left_deg _ _ _ _ _ hdeg_le, resultant_C_mul_left,
    resultant_X_pow_left _ _ _ hderiv_le, hcoeff_top, hcoeff_zero, one_pow, one_pow,
    mul_one, mul_one] at hP_mod
  have hne : φ (P n) ≠ 0 := by
    rw [hP_mod]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hc0)
  intro hdvd
  exact hne ((ZMod.intCast_zmod_eq_zero_iff_dvd (P n) ℓ).mpr hdvd)

/-- **Proposition `easyprop`**: if `1 ≤ n` and `n ≡ 0, 2, 3 (mod 4)`, then `(truncLogPoly n).discr`
is not a rational square. -/
theorem not_isSquare_discr_truncLogPoly_of_mod_four_ne_one {n : ℕ} (hn : 1 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3) : ¬ IsSquare (truncLogPoly n).discr := by
  rcases hmod with h0 | h23
  · have h4 : 4 ∣ n := Nat.dvd_of_mod_eq_zero h0
    rcases (show n = 4 ∨ 8 ≤ n by omega) with rfl | hn8
    · exact not_isSquare_discr_truncLogPoly_four
    · obtain ⟨ℓ, hℓ, hlt1, hlt2⟩ := exists_prime_in_open_half_sub_two hn8 h4
      have : Fact ℓ.Prime := ⟨hℓ⟩
      have hn_two_mul : n = 2 * (n / 2) := (Nat.mul_div_cancel' (dvd_trans (by decide) h4)).symm
      have hlt2l : n < 2 * ℓ := by omega
      have hndvd_P := not_dvd_P_of_prime_in_interval hn8 h4 hℓ hlt1 hlt2
      have hndvd_n : ¬ ℓ ∣ n := fun ⟨t, ht⟩ ↦ by
        rcases t with _ | _ | t
        · omega
        · omega
        · nlinarith
      have hlog : Nat.log ℓ n = 1 := by
        have h2le : 2 ≤ ℓ := hℓ.two_le
        exact Nat.log_eq_one_iff.mpr ⟨by nlinarith, hℓ.one_lt, by omega⟩
      have hval : padicValRat ℓ (truncLogPoly n).discr = -((n - 1 : ℕ) : ℤ) := by
        rw [padicValRat_discr_truncLogPoly hℓ hn, padicValNat_lcmUpto hℓ, hlog,
          Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd_n,
          padicValInt.eq_zero_of_not_dvd hndvd_P]
        ring
      obtain ⟨k, rfl⟩ := h4
      have hodd_val : Odd (padicValRat ℓ (truncLogPoly (4 * k)).discr) := by
        rw [hval]
        have heq : -((4 * k - 1 : ℕ) : ℤ) = 2 * (-(2 * (k : ℤ)) + 0) + 1 := by
          have hk2 : 2 ≤ k := by omega
          rw [Int.ofNat_sub (by omega)]
          push_cast
          ring
        exact ⟨-(2 * (k : ℤ)), by rw [heq]; ring⟩
      exact not_isSquare_rat_of_odd_padicValRat hℓ hodd_val
  · intro hsq
    obtain ⟨r, hr⟩ := hsq
    have hnonneg : 0 ≤ (truncLogPoly n).discr := hr ▸ mul_self_nonneg r
    exact hnonneg.not_gt (discr_truncLogPoly_neg_of_mod_four_eq_two_or_three hn h23)

/-! ### Theorems `prime_power`, `sqthm`, Corollary, and `mainthm1` -/

private theorem not_dvd_P_of_prime_pow_of_three_le {p e : ℕ} (hp : p.Prime)
    (hn3 : 3 ≤ p ^ e) : ¬ (p : ℤ) ∣ P (p ^ e) := by
  have : Fact p.Prime := ⟨hp⟩
  set n := p ^ e
  have he : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    simp [n, he0] at hn3
  have hp_dvd_n : p ∣ n := dvd_pow_self p (by omega)
  have hp_lcm : p ∣ Nat.lcmUpto n :=
    hp_dvd_n.trans (Nat.dvd_lcmUpto (pow_pos hp.pos e) le_rfl)
  have hp_ndvd_pred : ¬ p ∣ n - 1 := fun hdvd ↦ by
    have h1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp (by rwa [Nat.sub_add_cancel (by omega)])
    exact hp.not_dvd_one h1
  have hp_dvd_div_pred : p ∣ Nat.lcmUpto n / (n - 1) :=
    dvd_lcmUpto_div_of_not_dvd hp (by omega) (by omega) hp_lcm hp_ndvd_pred
  have hp_dvd_div_other : ∀ k : ℕ, 1 ≤ k → k < n - 1 → p ∣ Nat.lcmUpto n / k := by
    intro k hk1 hklt
    by_contra hndvd
    have hcop : Nat.Coprime p (Nat.lcmUpto n / k) := hp.coprime_iff_not_dvd.mpr hndvd
    have hcop_pow : Nat.Coprime n (Nat.lcmUpto n / k) := hcop.pow_left e
    have hn_dvd_mul : n ∣ k * (Nat.lcmUpto n / k) := by
      rw [Nat.mul_div_cancel' (Nat.dvd_lcmUpto hk1 (by omega))]
      exact Nat.dvd_lcmUpto (pow_pos hp.pos e) le_rfl
    have hn_dvd_k : n ∣ k := hcop_pow.dvd_of_dvd_mul_right hn_dvd_mul
    exact absurd (Nat.le_of_dvd hk1 hn_dvd_k) (by omega)
  have hp_ndvd_div_n : ¬ p ∣ Nat.lcmUpto n / n := by
    intro hdiv
    have hmul : n * (Nat.lcmUpto n / n) = Nat.lcmUpto n :=
      Nat.mul_div_cancel' (Nat.dvd_lcmUpto (pow_pos hp.pos e) le_rfl)
    have hpow_dvd : p ^ (e + 1) ∣ Nat.lcmUpto n := by
      rw [← hmul, pow_succ]
      exact Nat.mul_dvd_mul_left n hdiv
    have hle : p ^ (e + 1) ≤ p ^ e :=
      (hp.pow_dvd_lcmUpto_iff (Nat.succ_ne_zero e)).mp hpow_dvd
    have hlt : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
    omega
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let c : ZMod p := ((Nat.lcmUpto n / n : ℕ) : ZMod p)
  have hc0 : c ≠ 0 := by
    simpa [c, ZMod.natCast_eq_zero_iff] using hp_ndvd_div_n
  have hmap_red : (reducedIntPoly n).map φ = C c := by
    ext k
    rw [coeff_map, coeff_reducedIntPoly, coeff_C]
    by_cases hk : k < n - 1
    · rw [ite_eq_left hk]
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [ite_eq_left rfl, reducedCoeff_zero]
        have h1 : φ (Nat.lcmUpto n : ℤ) = 0 := cast_zmod_eq_zero_of_dvd hp_lcm
        have h3 : φ ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ) = 0 :=
          cast_zmod_eq_zero_of_dvd hp_dvd_div_pred
        rw [map_sub, map_add, h1, h3, zero_add, sub_zero, cast_zmod_nat]
      · rw [ite_eq_right hk0, reducedCoeff_of_ne_zero hk0]
        have h2 : φ ((Nat.lcmUpto n / k : ℕ) : ℤ) = 0 :=
          cast_zmod_eq_zero_of_dvd (hp_dvd_div_other k (by omega) hk)
        have h3 : φ ((Nat.lcmUpto n / (n - 1) : ℕ) : ℤ) = 0 :=
          cast_zmod_eq_zero_of_dvd hp_dvd_div_pred
        rw [map_sub, h2, h3, sub_self]
    · rw [ite_eq_right hk, ite_eq_right (by omega), map_zero]
  have hP_mod : φ (P n) = (C c).resultant ((truncLogDerivPoly n).map φ) (n - 2) (n - 1) := by
    rw [P_eq_resultant_reducedIntPoly (by omega), ← resultant_map_map, hmap_red]
  have hcoeff_top : ((truncLogDerivPoly n).map φ).coeff (n - 1) = 1 := by
    rw [coeff_map, coeff_truncLogDerivPoly, ite_eq_left (by omega), map_one]
  rw [resultant_C_left, hcoeff_top, one_pow, mul_one] at hP_mod
  have hne : φ (P n) ≠ 0 := by
    rw [hP_mod]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ hc0)
  intro hdvd
  exact hne ((ZMod.intCast_zmod_eq_zero_iff_dvd (P n) p).mpr hdvd)

/-- For any prime `p` and `1 ≤ e`, `p` does not divide `P (p ^ e)`. -/
theorem not_dvd_P_of_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ¬ (p : ℤ) ∣ P (p ^ e) := by
  have hn2 : 2 ≤ p ^ e := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  rcases eq_or_lt_of_le hn2 with h2 | hn3
  · have hp_dvd : p ∣ 2 := h2 ▸ dvd_pow_self p (by omega)
    have hp2 : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hp_dvd).resolve_left hp.ne_one
    subst hp2
    have he1 : e = 1 := Nat.pow_right_injective le_rfl (by simpa using h2.symm)
    subst he1
    have hP2 : P 2 = 1 := by
      rw [P_eq_resultant_reducedIntPoly le_rfl, reducedIntPoly_def]
      simp [reducedCoeff_zero, Nat.lcmUpto_two]
    norm_num [hP2]
  · exact not_dvd_P_of_prime_pow_of_three_le hp hn3

private theorem isCoprime_int_of_prime_not_dvd {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hndvd : ¬ (p : ℤ) ∣ a) : IsCoprime a (p : ℤ) :=
  ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hndvd).symm

/-- **Theorem `prime_power`**: if `p` is a prime with `p ≡ 1 (mod 4)` and `1 ≤ e`, then
`P (p ^ e)` is coprime to `p`. -/
theorem coprime_P_of_prime_pow_mod_four_eq_one {p e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (he : 1 ≤ e) : IsCoprime (P (p ^ e)) (p : ℤ) := by
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  have hn3 : 3 ≤ p ^ e := (by omega : 3 ≤ p).trans (Nat.le_self_pow (by omega) p)
  exact isCoprime_int_of_prime_not_dvd hp (not_dvd_P_of_prime_pow_of_three_le hp hn3)

/-- **Theorem `sqthm`**: if `p ≠ 2` is an odd prime and `1 ≤ e`, then `P (p ^ (2 * e))` is
coprime to `p`. -/
theorem coprime_P_of_odd_prime_pow_even {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    IsCoprime (P (p ^ (2 * e))) (p : ℤ) := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hn3 : 3 ≤ p ^ (2 * e) := hp3.trans (Nat.le_self_pow (by omega) p)
  exact isCoprime_int_of_prime_not_dvd hp (not_dvd_P_of_prime_pow_of_three_le hp hn3)

/-- **Section 3 Corollary (odd exponent)**: if `p ≡ 1 (mod 4)` is prime, `1 ≤ e`, and `e` is odd,
then `(truncLogPoly (p ^ e)).discr` is not a rational square. -/
theorem not_isSquare_discr_of_prime_pow_odd {p e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (he : 1 ≤ e) (hodd : Odd e) : ¬ IsSquare (truncLogPoly (p ^ e)).discr := by
  have : Fact p.Prime := ⟨hp⟩
  have hn1 : 1 ≤ p ^ e := hp.one_lt.le.trans (Nat.le_self_pow (by omega) p)
  have hcop : IsCoprime (P (p ^ e)) (p : ℤ) := coprime_P_of_prime_pow_mod_four_eq_one hp hp4 he
  have hndvd_P : ¬ (p : ℤ) ∣ P (p ^ e) := by
    intro hdvd
    obtain ⟨a, b, hab⟩ := hcop
    have hp1 : (p : ℤ) ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hdvd a) (dvd_mul_left _ b)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
  have hval : padicValRat p (truncLogPoly (p ^ e)).discr =
      (e : ℤ) - ((p ^ e - 1 : ℕ) : ℤ) * (e : ℤ) := by
    rw [padicValRat_discr_truncLogPoly hp hn1, padicValNat_lcmUpto hp,
      Nat.log_pow hp.one_lt e, Nat.padicValNat_def, Nat.multiplicity_prime_pow,
      padicValInt.eq_zero_of_not_dvd hndvd_P, Nat.cast_zero, add_zero]
  have hmod1 : p ^ e % 4 = 1 := by
    rw [Nat.pow_mod, hp4, one_pow, Nat.one_mod]
  obtain ⟨k, rfl⟩ := hodd
  obtain ⟨m, hm⟩ : ∃ m, p ^ (2 * k + 1) - 1 = 2 * m := ⟨(p ^ (2 * k + 1) - 1) / 2, by omega⟩
  have hodd_val : Odd (padicValRat p (truncLogPoly (p ^ (2 * k + 1))).discr) := by
    rw [hval, hm]
    refine ⟨(k : ℤ) - (m : ℤ) * (2 * (k : ℤ) + 1), ?_⟩
    push_cast
    ring
  exact not_isSquare_rat_of_odd_padicValRat hp hodd_val

private theorem even_mul_pred_div_two_of_mod_four_eq_one {n : ℕ} (hn4 : n % 4 = 1) :
    Even (n * (n - 1) / 2) := by
  obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  rw [hk, show (4 * k + 1) * (4 * k + 1 - 1) = 2 * (2 * ((4 * k + 1) * k)) by
    rw [show 4 * k + 1 - 1 = 4 * k by omega]; ring,
    Nat.mul_div_right _ (by decide)]
  exact ⟨(4 * k + 1) * k, by ring⟩

/-- **Section 3 Corollary (even exponent, positive form)**: if `p ≡ 1 (mod 4)` is prime, `1 ≤ e`,
and `e` is even, then `(truncLogPoly (p ^ e)).discr` is a rational square if and only if
`(P (p ^ e) : ℚ)` is a rational square. -/
theorem isSquare_discr_iff_of_prime_pow_even {p e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (he : 1 ≤ e) (heven : Even e) :
    IsSquare (truncLogPoly (p ^ e)).discr ↔ IsSquare (P (p ^ e) : ℚ) := by
  have hn1 : 1 ≤ p ^ e := hp.one_lt.le.trans (Nat.le_self_pow (by omega) p)
  have hmod1 : p ^ e % 4 = 1 := by
    rw [Nat.pow_mod, hp4, one_pow, Nat.one_mod]
  obtain ⟨r, hr⟩ := heven
  obtain ⟨k, hk⟩ : ∃ k, p ^ e - 1 = 2 * k := ⟨(p ^ e - 1) / 2, by omega⟩
  let c : ℚ := ((p ^ r : ℕ) : ℚ) / (Nat.lcmUpto (p ^ e) : ℚ) ^ k
  have hdiscr : (truncLogPoly (p ^ e)).discr = c ^ 2 * (P (p ^ e) : ℚ) := by
    dsimp only [c]
    have hpe : ((p ^ e : ℕ) : ℚ) = ((p ^ r : ℕ) : ℚ) * ((p ^ r : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, ← pow_add, ← hr]
    rw [discr_truncLogPoly hn1, (even_mul_pred_div_two_of_mod_four_eq_one hmod1).neg_one_pow,
      one_mul, hk, hpe,
      show (Nat.lcmUpto (p ^ e) : ℚ) ^ (2 * k) =
        (Nat.lcmUpto (p ^ e) : ℚ) ^ k * (Nat.lcmUpto (p ^ e) : ℚ) ^ k by rw [← pow_add, two_mul]]
    ring
  have hc0 : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero r hp.ne_zero))
    (pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero (p ^ e))))
  rw [hdiscr]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y / c, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨c * y, ?_⟩⟩
  · rw [← sq] at hy
    rw [div_mul_div_comm, ← sq, ← sq, ← hy, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc0)]
  · rw [hy]
    ring

/-- **Section 3 Corollary (even exponent)**: if `p ≡ 1 (mod 4)` is prime, `1 ≤ e`, and `e` is
even, then `(truncLogPoly (p ^ e)).discr` is not a rational square if and only if `(P (p ^ e) : ℚ)`
is not a rational square. -/
theorem not_isSquare_discr_iff_of_prime_pow_even {p e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (he : 1 ≤ e) (heven : Even e) :
    ¬ IsSquare (truncLogPoly (p ^ e)).discr ↔ ¬ IsSquare (P (p ^ e) : ℚ) :=
  not_congr (isSquare_discr_iff_of_prime_pow_even hp hp4 he heven)

private theorem mod_four_eq_one_of_pow_mod_four_eq_one_of_odd {p e : ℕ} (hodd : Odd e)
    (hpow : p ^ e % 4 = 1) : p % 4 = 1 := by
  have he0 : e ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  rw [Nat.pow_mod] at hpow
  have hlt : p % 4 < 4 := Nat.mod_lt p (by decide)
  interval_cases h : p % 4
  · rw [zero_pow he0] at hpow; omega
  · rfl
  · obtain ⟨k, rfl⟩ := hodd
    rcases k with _ | k
    · simp at hpow
    · have : 4 ∣ 2 ^ (2 * (k + 1) + 1) := by
        rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by omega, pow_add]
        exact dvd_mul_right 4 _
      rw [Nat.dvd_iff_mod_eq_zero.mp this] at hpow
      omega
  · obtain ⟨k, rfl⟩ := hodd
    have h9 : 3 ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    rw [h9] at hpow
    omega

/-- **Theorem `mainthm1`**: if `1 ≤ n` and either `n ≡ 0, 2, 3 (mod 4)` or `n ≡ 1 (mod 4)` is an
odd power of a prime, then `(truncLogPoly n).discr` is not a rational square. -/
theorem not_isSquare_discr_mainthm1 {n : ℕ} (hn : 1 ≤ n)
    (h : (n % 4 = 0 ∨ n % 4 = 2 ∨ n % 4 = 3) ∨
      (n % 4 = 1 ∧ ∃ p e : ℕ, p.Prime ∧ Odd e ∧ n = p ^ e)) :
    ¬ IsSquare (truncLogPoly n).discr := by
  rcases h with hmod | ⟨hn4, p, e, hp, hodd, rfl⟩
  · exact not_isSquare_discr_truncLogPoly_of_mod_four_ne_one hn hmod
  · have he : 1 ≤ e := by rcases hodd with ⟨k, rfl⟩; omega
    have hp4 : p % 4 = 1 := mod_four_eq_one_of_pow_mod_four_eq_one_of_odd hodd hn4
    exact not_isSquare_discr_of_prime_pow_odd hp hp4 he hodd

end Papers.arxiv_2401_14138
