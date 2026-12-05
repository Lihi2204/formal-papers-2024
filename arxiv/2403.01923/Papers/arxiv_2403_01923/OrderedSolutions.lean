module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01923.BlockOrderedSolutions

import Papers.arxiv_2403_01923.DistinctSolutions
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Strictly Ordered Solutions, Subset Sums, and Equal-Coefficient Distinct Solutions

This module formalizes the strictly decreasing linear congruence counting theorem
(`N_n(k, a, b)`), its subset-sum and coprime specializations, and its equal-coefficient
distinct-solution corollary (`D_n(b; a, \dots, a)`), working under standard Lean axioms:

1. Connects `strictOrderedSolutionCount_eq_card_powersetCard`, `distinctRestrictedPartCount` /
   `neg_one_pow_mul_coeff_Icc_one_prod_one_sub`, and `prod_one_sub_expChar_X` via the discrete
   Fourier transform and polynomial coefficient extraction (`strictOrderedSolutionCount_of_dvd`,
   `strictOrderedSolutionCount_eq_zero_of_not_dvd`).
2. Supplies the counterexample (`n = 4, k = 2, a = 2, b = 2`) where the unedited $C_d(b)$ factor
   evaluates to $2 \ne 4$, and derives Ramanathan's $a = 1$ theorem, the $(a, n) = 1$ reduction
   to $a^{-1} b$, and the cyclic subset-sum formula (`subsetSumCount_zmod_univ`).
3. Proves $D_n(b; a, \dots, a) = k!\,N_n(k, a, b)$
   (`distinctSolutionCount_const_eq_factorial_mul`), deduces the repaired equal-coefficient formula
   (`distinctSolutionCount_const_of_dvd`) with its counterexample ($8$ vs $4$), and derives the
   $(a \cdot i, n) = 1$ ($1 \le i < k$) dichotomy (`gcd_const_eq_coprime_or_minFac`) recovering the
   equal-coefficient Bibak–Kapron–Srinivasan formula (`distinctSolutionCount_const_recover_bks`).

## Main declarations

* `Papers.«arxiv-2403.01923».strictOrderedSolutionCount_eq_zero_of_not_dvd`,
  `Papers.«arxiv-2403.01923».strictOrderedSolutionCount_of_dvd`: repaired formula for
  $N_n(k, a, b)$.
* `Papers.«arxiv-2403.01923».counterexample_strict_ord_thm_unedited_ramanujan`: erratum witness.
* `Papers.«arxiv-2403.01923».strictOrderedSolutionCount_one`,
  `Papers.«arxiv-2403.01923».strictOrderedSolutionCount_eq_one_mul_inv_of_coprime`,
  `Papers.«arxiv-2403.01923».subsetSumCount_zmod_univ`: Ramanathan, coprime, and subset-sum
  specializations.
* `Papers.«arxiv-2403.01923».distinctSolutionCount_const_eq_factorial_mul`,
  `Papers.«arxiv-2403.01923».distinctSolutionCount_const_of_dvd`,
  `Papers.«arxiv-2403.01923».gcd_const_eq_coprime_or_minFac`,
  `Papers.«arxiv-2403.01923».distinctSolutionCount_const_of_minFac`,
  `Papers.«arxiv-2403.01923».distinctSolutionCount_const_of_coprime`,
  `Papers.«arxiv-2403.01923».distinctSolutionCount_const_recover_bks`: equal-coefficient
  distinct-solution formulas and recovery of the general coprime-subset-sum theorem.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset
open scoped ArithmeticFunction.Moebius

/-! ### Partition, Polynomial, and Discrete Fourier Bridges for `strictOrderedSolutionCount` -/

private lemma card_powersetCard_filter_sum_eq_distinctRestrictedPartCount (n k b : ℕ) :
    #{S ∈ (Finset.Icc 1 n).powersetCard k | ∑ j ∈ S, j = b} =
      distinctRestrictedPartCount ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) k b := by
  classical
  rw [distinctRestrictedPartCount_def, ← Fintype.card_coe, Nat.card_eq_fintype_card]
  let e : ↥({S ∈ (Finset.Icc 1 n).powersetCard k | ∑ j ∈ S, j = b}) ≃
      {p : Nat.Partition b //
        p.parts.card = k ∧ p.parts.Nodup ∧
          ∀ v ∈ p.parts, v ∈ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ)} :=
    { toFun := fun S ↦
        let hS := Finset.mem_filter.mp S.2
        have hpc := Finset.mem_powersetCard.mp hS.1
        ⟨⟨S.1.val, fun {v} hv ↦ (Finset.mem_Icc.mp (hpc.1 hv)).1,
            by simpa [Finset.sum_val] using hS.2⟩,
          hpc.2, S.1.nodup, fun v hv ↦ Finset.mem_coe.mpr (hpc.1 hv)⟩
      invFun := fun p ↦
        ⟨p.1.parts.toFinset,
          have hp := p.2
          have hsub : p.1.parts.toFinset ⊆ Finset.Icc 1 n := fun v hv ↦
            Finset.mem_coe.mp (hp.2.2 v (Multiset.mem_toFinset.mp hv))
          have hcard : p.1.parts.toFinset.card = k := by
            rw [Multiset.toFinset_card_of_nodup hp.2.1, hp.1]
          have hsum : ∑ v ∈ p.1.parts.toFinset, v = b := by
            have h1 : p.1.parts.toFinset.val = p.1.parts := Multiset.dedup_eq_self.mpr hp.2.1
            calc ∑ v ∈ p.1.parts.toFinset, v = (p.1.parts.toFinset.val.map id).sum := rfl
              _ = b := by rw [h1, Multiset.map_id, p.1.parts_sum]
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hsum⟩⟩
      left_inv := fun S ↦ Subtype.ext <| Finset.val_injective <| by
        simp
      right_inv := fun p ↦ Subtype.ext <| Nat.Partition.ext <| by
        simpa using Multiset.dedup_eq_self.mpr p.2.2.1 }
  exact Fintype.card_congr e

private lemma coeff_bivar_prod_one_sub_eq_zero_of_lt {n k b : ℕ} (hb : k * n < b) :
    MvPowerSeries.coeff (bivarMonom k b)
      (∏ j ∈ Finset.Icc 1 n, (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ))) = 0 := by
  have hneg := neg_one_pow_mul_coeff_Icc_one_prod_one_sub n k b
  have hpart0 : distinctRestrictedPartCount ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) k b = 0 := by
    rw [distinctRestrictedPartCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun p ↦ ?_⟩
    have hsum : ∀ (m : Multiset ℕ), (∀ x ∈ m, x ∈ ((Finset.Icc 1 n : Finset ℕ) : Set ℕ)) →
        m.sum ≤ m.card * n := fun m hm ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons x m ih =>
        simp only [Multiset.sum_cons, Multiset.card_cons, add_mul, one_mul]
        have hx := (Finset.mem_Icc.mp (Finset.mem_coe.mp (hm x (Multiset.mem_cons_self _ _)))).2
        have hm' := ih fun y hy ↦ hm y (Multiset.mem_cons_of_mem hy)
        omega
    have hle := hsum p.1.parts p.2.2.2
    rw [p.1.parts_sum, p.2.1] at hle
    omega
  rw [hpart0, Nat.cast_zero] at hneg
  have hmul := congrArg ((-1 : ℤ) ^ k * ·) hneg
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_zero] at hmul
  exact hmul

private lemma coeff_prod_one_sub_C_pow_mul_X (n k : ℕ) (ζ : ℂ) :
    PowerSeries.coeff k (∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X)) =
      ∑ c ∈ Finset.range (k * n + 1),
        ((MvPowerSeries.coeff (bivarMonom k c)
          (∏ j ∈ Finset.Icc 1 n,
            (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ))) : ℤ) : ℂ) * ζ ^ c := by
  induction n generalizing k with
  | zero =>
    simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.prod_empty, PowerSeries.coeff_one,
      mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
    rw [MvPowerSeries.coeff_one]
    by_cases hk0 : k = 0
    · subst hk0; simp [bivarMonom_zero_zero]
    · have hne : bivarMonom k 0 ≠ 0 := fun h ↦
        hk0 (by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h)
      simp [hk0, hne]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    set P : PowerSeries ℂ := ∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X)
    set Q : MvPowerSeries (Fin 2) ℤ :=
      ∏ j ∈ Finset.Icc 1 n, (1 - MvPowerSeries.monomial (bivarMonom 1 j) (1 : ℤ))
    cases k with
    | zero =>
      have hlhs : PowerSeries.coeff 0 (P * (1 - PowerSeries.C (ζ ^ (n + 1)) * PowerSeries.X)) =
          PowerSeries.coeff 0 P := by
        rw [mul_sub, mul_one, map_sub,
          show P * (PowerSeries.C (ζ ^ (n + 1)) * PowerSeries.X) =
            PowerSeries.C (ζ ^ (n + 1)) * (PowerSeries.X ^ 1 * P) by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        simp
      have hrhs_coeff : ∀ c : ℕ,
          MvPowerSeries.coeff (bivarMonom 0 c)
            (Q * (1 - MvPowerSeries.monomial (bivarMonom 1 (n + 1)) (1 : ℤ))) =
          MvPowerSeries.coeff (bivarMonom 0 c) Q := fun c ↦ by
        rw [mul_sub, mul_one, map_sub, MvPowerSeries.coeff_mul_monomial]
        have hnle : ¬ bivarMonom 1 (n + 1) ≤ bivarMonom 0 c := fun h ↦ by
          have h0 := h 0
          simp at h0
        rw [ite_eq_right hnle, sub_zero]
      rw [hlhs, ih 0]
      simp_rw [zero_mul, hrhs_coeff]
    | succ k' =>
      have hlhs :
          PowerSeries.coeff (k' + 1) (P * (1 - PowerSeries.C (ζ ^ (n + 1)) * PowerSeries.X)) =
            PowerSeries.coeff (k' + 1) P - ζ ^ (n + 1) * PowerSeries.coeff k' P := by
        rw [mul_sub, mul_one, map_sub,
          show P * (PowerSeries.C (ζ ^ (n + 1)) * PowerSeries.X) =
            PowerSeries.C (ζ ^ (n + 1)) * (PowerSeries.X ^ 1 * P) by ring,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        simp
      have hle_iff : ∀ c : ℕ, bivarMonom 1 (n + 1) ≤ bivarMonom (k' + 1) c ↔ n + 1 ≤ c :=
        fun c ↦ by
        constructor
        · intro h; simpa using h 1
        · intro h i
          fin_cases i
          · simp
          · simpa using h
      have hsub_monom : ∀ {c : ℕ}, n + 1 ≤ c →
          bivarMonom (k' + 1) c - bivarMonom 1 (n + 1) = bivarMonom k' (c - (n + 1)) := by
        intro c _
        ext i; fin_cases i <;> simp
      have hcoeff_c : ∀ c : ℕ,
          ((MvPowerSeries.coeff (bivarMonom (k' + 1) c)
            (Q * (1 - MvPowerSeries.monomial (bivarMonom 1 (n + 1)) (1 : ℤ))) : ℤ) : ℂ) * ζ ^ c =
          ((MvPowerSeries.coeff (bivarMonom (k' + 1) c) Q : ℤ) : ℂ) * ζ ^ c -
            (if n + 1 ≤ c then
              ((MvPowerSeries.coeff (bivarMonom k' (c - (n + 1))) Q : ℤ) : ℂ) * ζ ^ c
            else 0) :=
        fun c ↦ by
        rw [mul_sub, mul_one, map_sub, MvPowerSeries.coeff_mul_monomial]
        by_cases hnc : n + 1 ≤ c
        · rw [ite_eq_left ((hle_iff c).mpr hnc), ite_eq_left hnc, hsub_monom hnc, mul_one,
            Int.cast_sub, sub_mul]
        · rw [ite_eq_right (mt (hle_iff c).mp hnc), ite_eq_right hnc, sub_zero, sub_zero]
      simp_rw [hcoeff_c]
      rw [Finset.sum_sub_distrib, hlhs, ih (k' + 1), ih k']
      have hsum1 :
          ∑ c ∈ Finset.range ((k' + 1) * (n + 1) + 1),
            ((MvPowerSeries.coeff (bivarMonom (k' + 1) c) Q : ℤ) : ℂ) * ζ ^ c =
          ∑ c ∈ Finset.range ((k' + 1) * n + 1),
            ((MvPowerSeries.coeff (bivarMonom (k' + 1) c) Q : ℤ) : ℂ) * ζ ^ c := by
        symm
        refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun c hc hnc ↦ ?_
        rw [Finset.mem_range] at hc hnc
        rw [coeff_bivar_prod_one_sub_eq_zero_of_lt (n := n) (k := k' + 1) (by omega),
          Int.cast_zero, zero_mul]
      have hsum2 :
          ∑ c ∈ Finset.range ((k' + 1) * (n + 1) + 1),
            (if n + 1 ≤ c then
              ((MvPowerSeries.coeff (bivarMonom k' (c - (n + 1))) Q : ℤ) : ℂ) * ζ ^ c
            else 0) =
          ζ ^ (n + 1) * ∑ d ∈ Finset.range (k' * n + 1),
            ((MvPowerSeries.coeff (bivarMonom k' d) Q : ℤ) : ℂ) * ζ ^ d := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hbij :
            ∑ c ∈ (Finset.range ((k' + 1) * (n + 1) + 1)).filter (n + 1 ≤ ·),
              ((MvPowerSeries.coeff (bivarMonom k' (c - (n + 1))) Q : ℤ) : ℂ) * ζ ^ c =
            ∑ d ∈ Finset.range (k' * n + k' + 1),
              ζ ^ (n + 1) * (((MvPowerSeries.coeff (bivarMonom k' d) Q : ℤ) : ℂ) * ζ ^ d) := by
          refine Finset.sum_nbij' (· - (n + 1)) (· + (n + 1)) ?_ ?_ ?_ ?_ ?_
          · intro c hc
            rw [Finset.mem_filter, Finset.mem_range] at hc
            rw [Finset.mem_range]
            have h1 : (k' + 1) * (n + 1) + 1 = k' * n + k' + (n + 1) + 1 := by ring
            omega
          · intro d hd
            rw [Finset.mem_range] at hd
            rw [Finset.mem_filter, Finset.mem_range]
            have h1 : (k' + 1) * (n + 1) + 1 = k' * n + k' + (n + 1) + 1 := by ring
            exact ⟨by omega, by omega⟩
          · intro c hc
            rw [Finset.mem_filter] at hc
            exact Nat.sub_add_cancel hc.2
          · intro d _
            exact Nat.add_sub_cancel d (n + 1)
          · intro c hc
            rw [Finset.mem_filter] at hc
            have hpow : ζ ^ c = ζ ^ (n + 1) * ζ ^ (c - (n + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le hc.2]
            rw [hpow]
            ring
        rw [hbij]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun d hd hnd ↦ ?_
        rw [Finset.mem_range] at hd hnd
        rw [coeff_bivar_prod_one_sub_eq_zero_of_lt (n := n) (k := k') (by omega),
          Int.cast_zero, zero_mul, mul_zero]
      rw [hsum1, hsum2]

private lemma coeff_one_sub_X_pow_pow {q d k : ℕ} (hq : 0 < q) :
    PowerSeries.coeff k ((1 - (PowerSeries.X : PowerSeries ℂ) ^ q) ^ d) =
      if q ∣ k then (-1 : ℂ) ^ (k / q) * (Nat.choose d (k / q) : ℂ) else 0 := by
  rw [sub_eq_neg_add, add_pow]
  have hterm : ∀ r ∈ Finset.range (d + 1),
      (-(PowerSeries.X : PowerSeries ℂ) ^ q) ^ r * 1 ^ (d - r) * (d.choose r : PowerSeries ℂ) =
        PowerSeries.C ((-1 : ℂ) ^ r * (d.choose r : ℂ)) * (PowerSeries.X ^ (q * r) * 1) :=
    fun r _ ↦ by
    rw [one_pow, mul_one, neg_pow, ← pow_mul]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [Finset.sum_congr rfl hterm, map_sum]
  have hcoeff_r : ∀ r ∈ Finset.range (d + 1),
      PowerSeries.coeff k
          (PowerSeries.C ((-1 : ℂ) ^ r * (d.choose r : ℂ)) * (PowerSeries.X ^ (q * r) * 1)) =
        if q * r = k then (-1 : ℂ) ^ r * (d.choose r : ℂ) else 0 := fun r _ ↦ by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
    by_cases hqr : q * r = k
    · subst hqr; simp
    · have h0 : (if q * r ≤ k then (if k - q * r = 0 then (1 : ℂ) else 0) else 0) = 0 := by
        split_ifs with h1 h2
        · exact absurd (by omega) hqr
        · rfl
        · rfl
      rw [h0, mul_zero, ite_eq_right hqr]
  rw [Finset.sum_congr rfl hcoeff_r]
  by_cases hqk : q ∣ k
  · rw [ite_eq_left hqk]
    set s := k / q
    have hqs : q * s = k := Nat.mul_div_cancel' hqk
    by_cases hs : s ∈ Finset.range (d + 1)
    · rw [Finset.sum_eq_single s]
      · rw [ite_eq_left hqs]
      · intro r _ hr
        refine ite_eq_right fun hqr ↦ hr ?_
        exact Nat.eq_of_mul_eq_mul_left hq (hqr.trans hqs.symm)
      · intro h; exact absurd hs h
    · have hd_lt : d < s := by rw [Finset.mem_range] at hs; omega
      rw [Nat.choose_eq_zero_of_lt hd_lt, Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      refine ite_eq_right fun hqr ↦ ?_
      have hlt : q * r < q * s := Nat.mul_lt_mul_of_pos_left (by omega) hq
      omega
  · rw [ite_eq_right hqk]
    refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun hqr ↦ hqk ⟨r, hqr.symm⟩

private lemma sum_strictOrderedSolutionCount_mul_stdAddChar {n k : ℕ} [NeZero n]
    (a : ℤ) (m : ℤ) :
    ∑ b : ZMod n,
        (strictOrderedSolutionCount n k a (b.val : ℤ) : ℂ) *
          ZMod.stdAddChar (b * (m : ZMod n)) =
      let d := Int.gcd (a * m) n
      if (n / d) ∣ k then
        (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k * d / n) * (Nat.choose d (k * d / n) : ℂ))
      else 0 := by
  classical
  have hn : 0 < n := NeZero.pos n
  set d := Int.gcd (a * m) n
  have hd_dvd_n : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  set q := n / d
  have hdq : d * q = n := Nat.mul_div_cancel' hd_dvd_n
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hdq ▸ hn.ne'))
  let ζ : ℂ := expChar ((a * m : ℝ) / n)
  have hfiber : ∀ b : ZMod n,
      (strictOrderedSolutionCount n k a (b.val : ℤ) : ℂ) =
        ∑ S ∈ (Finset.univ : Finset (ZMod n)).powersetCard k,
          if (∑ z ∈ S, (a : ZMod n) * z) = b then (1 : ℂ) else 0 := fun b ↦ by
    rw [strictOrderedSolutionCount_eq_card_powersetCard, Int.cast_natCast, ZMod.natCast_zmod_val,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp
  have hlhs_powerset :
      ∑ b : ZMod n,
          (strictOrderedSolutionCount n k a (b.val : ℤ) : ℂ) *
            ZMod.stdAddChar (b * (m : ZMod n)) =
        ∑ S ∈ (Finset.Icc 1 n).powersetCard k, ζ ^ ∑ j ∈ S, j := by
    simp_rw [hfiber, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsum_b :
        ∑ S ∈ (Finset.univ : Finset (ZMod n)).powersetCard k,
            ∑ b : ZMod n,
              (if (∑ z ∈ S, (a : ZMod n) * z) = b then (1 : ℂ) else 0) *
                ZMod.stdAddChar (b * (m : ZMod n)) =
          ∑ S ∈ (Finset.univ : Finset (ZMod n)).powersetCard k,
            ZMod.stdAddChar ((∑ z ∈ S, (a : ZMod n) * z) * (m : ZMod n)) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_eq_single (∑ z ∈ S, (a : ZMod n) * z)]
      · rw [ite_eq_left rfl, one_mul]
      · intro b _ hb; rw [ite_eq_right hb.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_b]
    let toIcc : ZMod n → ℕ := fun z ↦ if z.val = 0 then n else z.val
    have htoIcc_mem : ∀ z : ZMod n, toIcc z ∈ Finset.Icc 1 n := fun z ↦ by
      dsimp only [toIcc]
      split_ifs with hz
      · exact Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      · exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, (ZMod.val_lt z).le⟩
    have htoIcc_cast : ∀ z : ZMod n, (toIcc z : ZMod n) = z := fun z ↦ by
      dsimp only [toIcc]
      split_ifs with hz
      · rw [ZMod.natCast_self]
        exact ((ZMod.val_eq_zero z).mp hz).symm
      · exact ZMod.natCast_zmod_val z
    have htoIcc_inj : Function.Injective toIcc := fun z₁ z₂ h ↦ by
      have hc := congrArg (Nat.cast : ℕ → ZMod n) h
      rwa [htoIcc_cast, htoIcc_cast] at hc
    have hcast_inj : Set.InjOn (Nat.cast : ℕ → ZMod n) (Finset.Icc 1 n : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
      have hval := congrArg ZMod.val hxy
      by_cases hxn : x = n <;> by_cases hyn : y = n
      · rw [hxn, hyn]
      · subst hxn
        rw [ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      · subst hyn
        rw [ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hval
        omega
      · rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have htoIcc_of_mem : ∀ j ∈ Finset.Icc 1 n, toIcc (j : ZMod n) = j := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      dsimp only [toIcc]
      by_cases hjn : j = n
      · subst hjn; simp
      · have hjlt : j < n := by omega
        rw [ZMod.val_natCast_of_lt hjlt, ite_eq_right (by omega)]
    refine Finset.sum_nbij'
      (fun S ↦ S.image toIcc)
      (fun T ↦ T.image (Nat.cast : ℕ → ZMod n)) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powersetCard] at hS ⊢
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hj with ⟨z, _, rfl⟩
        exact htoIcc_mem z
      · rw [Finset.card_image_of_injective _ htoIcc_inj, hS.2]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injOn (hcast_inj.mono hT.1), hT.2]
    · intro S _
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨j, ⟨w, hw, rfl⟩, rfl⟩
        rwa [htoIcc_cast]
      · intro hz
        exact ⟨toIcc z, ⟨z, hz, rfl⟩, htoIcc_cast z⟩
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      ext j
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
        rwa [htoIcc_of_mem u (hT.1 hu)]
      · intro hj
        exact ⟨(j : ZMod n), ⟨j, hj, rfl⟩, htoIcc_of_mem j (hT.1 hj)⟩
    · intro S _
      have himg_sum : (∑ z ∈ S, (a : ZMod n) * z) * (m : ZMod n) =
          (((a * (∑ j ∈ S.image toIcc, (j : ℤ)) * m : ℤ)) : ZMod n) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ htoIcc_inj h), Finset.mul_sum, Finset.sum_mul]
        push_cast
        simp_rw [htoIcc_cast]
        rw [Finset.sum_mul]
      rw [himg_sum, ← expChar_div_natCast_eq_stdAddChar]
      dsimp only [ζ]
      rw [expChar_def, expChar_def, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
  have hlhs_part :
      ∑ S ∈ (Finset.Icc 1 n).powersetCard k, ζ ^ ∑ j ∈ S, j =
        ∑ c ∈ Finset.range (k * n + 1),
          (distinctRestrictedPartCount ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) k c : ℂ) * ζ ^ c := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun S : Finset ℕ ↦ ∑ j ∈ S, j)
      (t := Finset.range (k * n + 1)) (fun S hS ↦ Finset.mem_range.mpr <| by
        rw [Finset.mem_powersetCard] at hS
        have hle : ∑ j ∈ S, j ≤ ∑ _j ∈ S, n :=
          Finset.sum_le_sum fun j hj ↦ (Finset.mem_Icc.mp (hS.1 hj)).2
        rw [Finset.sum_const, hS.2, smul_eq_mul] at hle
        omega)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcongr : (∑ S ∈ ((Finset.Icc 1 n).powersetCard k).filter (fun S ↦ ∑ j ∈ S, j = c),
          ζ ^ ∑ j ∈ S, j) =
        ∑ _S ∈ ((Finset.Icc 1 n).powersetCard k).filter (fun S ↦ ∑ j ∈ S, j = c), ζ ^ c :=
      Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_filter_sum_eq_distinctRestrictedPartCount]
  have hrhs_part :
      (-1 : ℂ) ^ k *
          PowerSeries.coeff k
            (∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X)) =
        ∑ c ∈ Finset.range (k * n + 1),
          (distinctRestrictedPartCount ((Finset.Icc 1 n : Finset ℕ) : Set ℕ) k c : ℂ) * ζ ^ c := by
    rw [coeff_prod_one_sub_C_pow_mul_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcoeff := congrArg (Int.cast (R := ℂ)) (neg_one_pow_mul_coeff_Icc_one_prod_one_sub n k c)
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      mul_assoc] using congrArg (· * ζ ^ c) hcoeff
  have hpoly :
      (∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.C (ζ ^ j) * PowerSeries.X : PowerSeries ℂ)) =
        (1 - (PowerSeries.X : PowerSeries ℂ) ^ q) ^ d := by
    have h0 := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
      (prod_one_sub_expChar_X hn a m)
    have hbij : (∏ j ∈ Finset.Icc 1 n, (1 - Polynomial.C (ζ ^ j) * Polynomial.X : Polynomial ℂ)) =
        ∏ j ∈ Finset.Icc (1 : ℤ) n,
          (1 - Polynomial.C (expChar ((j * a * m : ℝ) / n)) * Polynomial.X) := by
      refine Finset.prod_nbij' (fun j : ℕ ↦ (j : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; exact ⟨by omega, by omega⟩
      · intro j _; exact Int.toNat_natCast j
      · intro j hj; rw [Finset.mem_Icc] at hj; exact Int.toNat_of_nonneg (by omega)
      · intro j _
        dsimp only [ζ]
        rw [expChar_def, expChar_def, ← Complex.exp_nat_mul]
        congr 4; push_cast; ring
    rw [← hbij] at h0
    simpa only [map_prod, map_pow, map_sub, map_one, map_mul,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using h0
  rw [hlhs_powerset, hlhs_part, ← hrhs_part, hpoly, coeff_one_sub_X_pow_pow hq_pos]
  dsimp only
  by_cases hqk : q ∣ k
  · have hdiv_eq : k / q = k * d / n := by
      obtain ⟨r, rfl⟩ := hqk
      have hmul : (q * r) * d = r * n := by
        calc (q * r) * d = r * (d * q) := by ring
          _ = r * n := by rw [hdq]
      rw [Nat.mul_div_cancel_left r hq_pos, hmul, Nat.mul_div_cancel r hn]
    rw [ite_eq_left hqk, ite_eq_left hqk, hdiv_eq]
  · rw [ite_eq_right hqk, ite_eq_right hqk, mul_zero]

/-! ### Strict Order-Restricted Congruence Formula, Counterexample, and Specializations -/

/-- **Strict order-restricted linear congruence formula (vanishing case)**: for $n > 0$,
$k \in \mathbb{N}$, and $a, b \in \mathbb{Z}$, if $\gcd(a, n) \nmid b$, then
$N_n(k, a, b) = 0$. -/
theorem strictOrderedSolutionCount_eq_zero_of_not_dvd {n : ℕ} (hn : 0 < n) (k : ℕ)
    {a b : ℤ} (hb : ¬ (Int.gcd a n : ℤ) ∣ b) :
    strictOrderedSolutionCount n k a b = 0 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [strictOrderedSolutionCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hf_dvd_n : (Int.gcd a n : ℤ) ∣ n := Int.gcd_dvd_right a n
  have hf_dvd_a : (Int.gcd a n : ℤ) ∣ a := Int.gcd_dvd_left a n
  have hdvd_n : (n : ℤ) ∣ (a * ∑ i : Fin k, ((x i).val : ℤ)) - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_mul,
      Int.cast_sum, Finset.mul_sum]
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hx.2
  have hf_sub : (Int.gcd a n : ℤ) ∣ (a * ∑ i : Fin k, ((x i).val : ℤ)) - b :=
    hf_dvd_n.trans hdvd_n
  have hf_term : (Int.gcd a n : ℤ) ∣ a * ∑ i : Fin k, ((x i).val : ℤ) :=
    dvd_mul_of_dvd_left hf_dvd_a _
  exact hb ((Int.dvd_iff_dvd_of_dvd_sub hf_sub).mp hf_term)

private lemma int_gcd_mul_eq_mul_gcd_self {n f : ℕ} (hn : 0 < n) {a : ℤ}
    (ha : Int.gcd a n = f) (m : ℤ) :
    Int.gcd (a * m) n = f * Int.gcd m ((n / f : ℕ) : ℤ) := by
  have hf_dvd : f ∣ n := ha ▸ Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a n)
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd hn
  set q₀ := n / f
  have hfq₀ : f * q₀ = n := Nat.mul_div_cancel' hf_dvd
  set a' := a / (f : ℤ)
  have ha' : (f : ℤ) * a' = a := Int.mul_ediv_cancel' (ha ▸ Int.gcd_dvd_left a n)
  have hcop : Nat.Coprime a'.natAbs q₀ := by
    have hmul : f * Int.gcd a' q₀ = f := by
      have hgm := Int.gcd_mul_left (f : ℤ) a' (q₀ : ℤ)
      rw [Int.natAbs_natCast] at hgm
      calc f * Int.gcd a' q₀ = Int.gcd ((f : ℤ) * a') ((f : ℤ) * (q₀ : ℤ)) := hgm.symm
        _ = f := by rw [ha', show (f : ℤ) * (q₀ : ℤ) = (n : ℤ) by exact_mod_cast hfq₀, ha]
    exact Nat.eq_of_mul_eq_mul_left hf_pos (hmul.trans (mul_one f).symm)
  have hgm := Int.gcd_mul_left (f : ℤ) (a' * m) (q₀ : ℤ)
  rw [Int.natAbs_natCast, show (f : ℤ) * (a' * m) = a * m by rw [← mul_assoc, ha'],
    show (f : ℤ) * (q₀ : ℤ) = (n : ℤ) by exact_mod_cast hfq₀] at hgm
  rw [hgm]
  congr 1
  change (a' * m).natAbs.gcd q₀ = m.natAbs.gcd q₀
  rw [Int.natAbs_mul]
  exact hcop.gcd_mul_left_cancel m.natAbs

private lemma isPeriodicArith_strictOrderedSolutionCount {n : ℕ} (hn : 0 < n) (k : ℕ) (a : ℤ) :
    IsPeriodicArith n (fun b ↦ (strictOrderedSolutionCount n k a b : ℂ)) := fun b ↦ by
  have : NeZero n := ⟨hn.ne'⟩
  simp only [strictOrderedSolutionCount_eq_card, Int.cast_add, Int.cast_natCast,
    ZMod.natCast_self, add_zero]

/-- **Strict order-restricted linear congruence formula (repaired)**: for $n > 0$,
$k \in \mathbb{N}$, $a, b \in \mathbb{Z}$, with $f = \gcd(a, n)$ and $f \mid b$,
$$N_n(k, a, b) = \frac{(-1)^k f}{n} \sum_{d \mid \gcd(n / f, k)}
(-1)^{k / d} \binom{n / d}{k / d} C_d\left(\frac{b}{f}\right).$$ -/
theorem strictOrderedSolutionCount_of_dvd {n : ℕ} (hn : 0 < n) (k : ℕ) {a b : ℤ}
    (hb : (Int.gcd a n : ℤ) ∣ b) :
    (strictOrderedSolutionCount n k a b : ℂ) =
      ((((-1 : ℤ) ^ k : ℤ) * (Int.gcd a n : ℤ) : ℂ) / n) *
        ∑ d ∈ (Nat.gcd (n / Int.gcd a n) k).divisors,
          ((-1 : ℂ) ^ (k / d) * (Nat.choose (n / d) (k / d) : ℂ)) *
            (ZMod.intRamanujanSum d (b / Int.gcd a n) : ℂ) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  set f := Int.gcd a n
  have hf_dvd : f ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a n)
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd hn
  set q₀ := n / f
  have hfq₀ : f * q₀ = n := Nat.mul_div_cancel' hf_dvd
  have hq₀_pos : 0 < q₀ := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hfq₀ ▸ hn.ne'))
  have hinv := arithFourierInv hn (isPeriodicArith_strictOrderedSolutionCount hn k a) b
  have hdft : ∀ m : ℤ,
      arithDFT n (fun c ↦ (strictOrderedSolutionCount n k a c : ℂ)) (-m) =
        let dm := Int.gcd (a * m) n
        if (n / dm) ∣ k then
          (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k * dm / n) * (Nat.choose dm (k * dm / n) : ℂ))
        else 0 := fun m ↦ by
    rw [arithDFT_def]
    have hcongr : ∑ j ∈ Finset.Icc (1 : ℤ) n,
          (strictOrderedSolutionCount n k a j : ℂ) * expChar (-(↑(-m) * (j : ℝ)) / n) =
        ∑ j ∈ Finset.Icc (1 : ℤ) n,
          (strictOrderedSolutionCount n k a ((j : ZMod n).val : ℤ) : ℂ) *
            ZMod.stdAddChar ((j : ZMod n) * (m : ZMod n)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg_eq : (strictOrderedSolutionCount n k a j : ℂ) =
          (strictOrderedSolutionCount n k a ((j : ZMod n).val : ℤ) : ℂ) := by
        simp only [strictOrderedSolutionCount_eq_card, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hexp_eq : expChar (-(↑(-m) * (j : ℝ)) / n) =
          ZMod.stdAddChar ((j : ZMod n) * (m : ZMod n)) := by
        have harg : -(↑(-m) * (j : ℝ)) / n = ((j * m : ℤ) : ℝ) / n := by push_cast; ring
        rw [harg, expChar_div_natCast_eq_stdAddChar, Int.cast_mul]
      rw [harg_eq, hexp_eq]
    rw [hcongr, sum_Icc_one_nat_eq_sum_zmod
      (fun x : ZMod n ↦ (strictOrderedSolutionCount n k a (x.val : ℤ) : ℂ) *
        ZMod.stdAddChar (x * (m : ZMod n))),
      sum_strictOrderedSolutionCount_mul_stdAddChar]
  have hsum_neg :
      ∑ j ∈ Finset.Icc (1 : ℤ) n,
        arithDFT n (fun c ↦ (strictOrderedSolutionCount n k a c : ℂ)) j *
          expChar ((b * j : ℝ) / n) =
      ∑ m ∈ Finset.Icc (1 : ℤ) n,
        arithDFT n (fun c ↦ (strictOrderedSolutionCount n k a c : ℂ)) (-m) *
          expChar (-(b * m : ℝ) / n) := by
    refine Finset.sum_nbij'
      (fun j : ℤ ↦ if j = n then (n : ℤ) else (n : ℤ) - j)
      (fun m : ℤ ↦ if m = n then (n : ℤ) else (n : ℤ) - m) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; split_ifs <;> omega
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; split_ifs <;> omega
    · intro j hj; rw [Finset.mem_Icc] at hj; split_ifs <;> omega
    · intro m hm; rw [Finset.mem_Icc] at hm; split_ifs <;> omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      set m : ℤ := if j = n then (n : ℤ) else (n : ℤ) - j
      have hm_eq : (m : ZMod n) = -(j : ZMod n) := by
        dsimp [m]; split_ifs with hjn
        · subst hjn; simp
        · simp
      have hdft_eq : arithDFT n (fun c ↦ (strictOrderedSolutionCount n k a c : ℂ)) j =
          arithDFT n (fun c ↦ (strictOrderedSolutionCount n k a c : ℂ)) (-m) := by
        rw [arithDFT_def, arithDFT_def]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        have hexp_j : expChar (-(j * c : ℝ) / n) =
            ZMod.stdAddChar ((j : ZMod n) * -(c : ZMod n)) := by
          have harg : -(j * c : ℝ) / n = ((j * (-c) : ℤ) : ℝ) / n := by push_cast; ring
          rw [harg, expChar_div_natCast_eq_stdAddChar, Int.cast_mul, Int.cast_neg]
        have hexp_m : expChar (-(↑(-m) * (c : ℝ)) / n) =
            ZMod.stdAddChar ((-m : ZMod n) * -(c : ZMod n)) := by
          have harg : -(↑(-m) * (c : ℝ)) / n = (((-m) * (-c) : ℤ) : ℝ) / n := by push_cast; ring
          rw [harg, expChar_div_natCast_eq_stdAddChar, Int.cast_mul, Int.cast_neg, Int.cast_neg]
        rw [hexp_j, hexp_m, hm_eq, neg_neg]
      have hexp_bm : expChar ((b * j : ℝ) / n) = expChar (-(b * m : ℝ) / n) := by
        have hdiff : ∃ q : ℤ, ((b * j : ℝ) / n) - (-(b * m : ℝ) / n) = (q : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          dsimp [m]
          split_ifs with hjn
          · subst hjn
            refine ⟨2 * b, ?_⟩
            push_cast; field_simp; ring
          · refine ⟨b, ?_⟩
            push_cast; field_simp; ring
        obtain ⟨q, hq⟩ := hdiff
        have hsum : (b * j : ℝ) / n = -(b * m : ℝ) / n + (q : ℝ) := by linarith
        rw [hsum, expChar_add, expChar_intCast, mul_one]
      rw [hdft_eq, hexp_bm]
  rw [hinv, hsum_neg]
  simp_rw [hdft]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun m : ℤ ↦ Int.gcd m (q₀ : ℤ))
    (t := q₀.divisors) (fun m _ ↦ Nat.mem_divisors.mpr
      ⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m q₀), hq₀_pos.ne'⟩)]
  have hfiber_g : ∀ g ∈ q₀.divisors,
      (∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ Int.gcd m (q₀ : ℤ) = g),
        (if (n / Int.gcd (a * m) n) ∣ k then
          (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k * Int.gcd (a * m) n / n) *
            (Nat.choose (Int.gcd (a * m) n) (k * Int.gcd (a * m) n / n) : ℂ))
        else 0) * expChar (-(b * m : ℝ) / n)) =
      if (q₀ / g) ∣ k then
        (-1 : ℂ) ^ k * (f : ℂ) *
          (((-1 : ℂ) ^ (k / (q₀ / g)) *
              (Nat.choose (n / (q₀ / g)) (k / (q₀ / g)) : ℂ)) *
            (ZMod.intRamanujanSum (q₀ / g) (b / f) : ℂ))
      else 0 := fun g hg ↦ by
    have hg_dvd_q₀ : g ∣ q₀ := (Nat.mem_divisors.mp hg).1
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_q₀ hq₀_pos
    set d := q₀ / g
    have hgd : g * d = q₀ := Nat.mul_div_cancel' hg_dvd_q₀
    have hd_dvd_q₀ : d ∣ q₀ := Nat.div_dvd_of_dvd hg_dvd_q₀
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_q₀ hq₀_pos
    have hd_dvd_n : d ∣ n := hd_dvd_q₀.trans (Nat.div_dvd_of_dvd hf_dvd)
    have hfg : f * g = n / d := by
      have h1 : (f * g) * d = n := by
        calc (f * g) * d = f * (g * d) := by ring
          _ = f * q₀ := by rw [hgd]
          _ = n := hfq₀
      exact (Nat.div_eq_of_eq_mul_left hd_pos h1.symm).symm
    have hnd_eq : n / (f * g) = d := by
      rw [hfg, Nat.div_div_self hd_dvd_n hn.ne']
    have hcongr_m : ∀ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ Int.gcd m (q₀ : ℤ) = g),
        (if (n / Int.gcd (a * m) n) ∣ k then
          (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k * Int.gcd (a * m) n / n) *
            (Nat.choose (Int.gcd (a * m) n) (k * Int.gcd (a * m) n / n) : ℂ))
        else 0) * expChar (-(b * m : ℝ) / n) =
        (if d ∣ k then
          (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (k / d) * (Nat.choose (n / d) (k / d) : ℂ))
        else 0) * expChar (-(b * m : ℝ) / n) := fun m hm ↦ by
      have hmg : Int.gcd m (q₀ : ℤ) = g := (Finset.mem_filter.mp hm).2
      have hdm : Int.gcd (a * m) n = f * g := by
        rw [int_gcd_mul_eq_mul_gcd_self hn (rfl : Int.gcd a n = f) m]
        change f * Int.gcd m (q₀ : ℤ) = f * g
        rw [hmg]
      rw [hdm, hnd_eq, hfg]
      by_cases hdk : d ∣ k
      · have hkmul : k * (n / d) / n = k / d := by
          obtain ⟨r, hr⟩ := hdk
          rw [hr, Nat.mul_div_cancel_left r hd_pos]
          have hnd : n / d * d = n := Nat.div_mul_cancel hd_dvd_n
          calc (d * r) * (n / d) / n = ((n / d * d) * r) / n := by ring_nf
            _ = (n * r) / n := by rw [hnd]
            _ = r := Nat.mul_div_cancel_left r hn
        rw [ite_eq_left hdk, ite_eq_left hdk, hkmul]
      · rw [ite_eq_right hdk, ite_eq_right hdk]
    rw [Finset.sum_congr rfl hcongr_m, ← Finset.mul_sum]
    have hsum_m :
        ∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ Int.gcd m (q₀ : ℤ) = g),
          expChar (-(b * m : ℝ) / n) =
        (f : ℂ) * (ZMod.intRamanujanSum (q₀ / g) (b / f) : ℂ) :=
      sum_Icc_filter_gcd_expChar hn hf_pos hf_dvd hg_dvd_q₀ hb
    rw [hsum_m]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hfiber_g, ← Finset.sum_filter]
  have hbij_D :
      ∑ g ∈ q₀.divisors.filter (fun g ↦ (q₀ / g) ∣ k),
          (-1 : ℂ) ^ k * (f : ℂ) *
            (((-1 : ℂ) ^ (k / (q₀ / g)) * (Nat.choose (n / (q₀ / g)) (k / (q₀ / g)) : ℂ)) *
              (ZMod.intRamanujanSum (q₀ / g) (b / f) : ℂ)) =
        ∑ d ∈ (Nat.gcd q₀ k).divisors,
          (-1 : ℂ) ^ k * (f : ℂ) *
            (((-1 : ℂ) ^ (k / d) * (Nat.choose (n / d) (k / d) : ℂ)) *
              (ZMod.intRamanujanSum d (b / f) : ℂ)) := by
    refine Finset.sum_nbij' (fun g ↦ q₀ / g) (fun d ↦ q₀ / d) ?_ ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter, Nat.mem_divisors] at hg
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_gcd (Nat.div_dvd_of_dvd hg.1.1) hg.2,
        (Nat.gcd_pos_of_pos_left k hq₀_pos).ne'⟩
    · intro d hd
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_filter, Nat.mem_divisors]
      have hd_q₀ : d ∣ q₀ := hd.1.trans (Nat.gcd_dvd_left _ _)
      refine ⟨⟨Nat.div_dvd_of_dvd hd_q₀, hq₀_pos.ne'⟩, ?_⟩
      rw [Nat.div_div_self hd_q₀ hq₀_pos.ne']
      exact hd.1.trans (Nat.gcd_dvd_right _ _)
    · intro g hg
      rw [Finset.mem_filter, Nat.mem_divisors] at hg
      exact Nat.div_div_self hg.1.1 hq₀_pos.ne'
    · intro d hd
      rw [Nat.mem_divisors] at hd
      exact Nat.div_div_self (hd.1.trans (Nat.gcd_dvd_left _ _)) hq₀_pos.ne'
    · intro _ _; rfl
  rw [hbij_D, ← Finset.mul_sum]
  push_cast
  ring

/-- **Erratum witness for the unedited Ramanujan-sum factor in $N_n(k, a, b)$**: at $n = 4$,
$k = 2$, $a = 2$, $b = 2$, we have $f = \gcd(2, 4) = 2 \mid 2$ and $N_4(2, 2, 2) = 4$, whereas the
unedited formula with $C_d(b)$ in place of $C_d(b / f)$ evaluates to $2 \ne 4$. -/
theorem counterexample_strict_ord_thm_unedited_ramanujan :
    strictOrderedSolutionCount 4 2 2 2 = 4 ∧
      ((((-1 : ℤ) ^ 2 : ℤ) * (Int.gcd (2 : ℤ) 4 : ℤ) : ℂ) / 4) *
        ∑ d ∈ (Nat.gcd (4 / Int.gcd (2 : ℤ) 4) 2).divisors,
          ((-1 : ℂ) ^ (2 / d) * (Nat.choose (4 / d) (2 / d) : ℂ)) *
            (ZMod.intRamanujanSum d 2 : ℂ) = 2 := by
  have hgcd : Int.gcd (2 : ℤ) 4 = 2 := by decide
  have hdiv : (Nat.gcd (4 / 2) 2).divisors = {1, 2} := by decide
  have hcount : strictOrderedSolutionCount 4 2 2 2 = 4 := by
    have hthm := strictOrderedSolutionCount_of_dvd (by decide : 0 < 4) 2 (a := 2) (b := 2)
      (by decide)
    simp only [Nat.cast_ofNat, hgcd] at hthm
    have hc1 : (ZMod.intRamanujanSum 1 (2 / (2 : ℤ)) : ℂ) = 1 := by
      simp
    have hc2 : (ZMod.intRamanujanSum 2 (2 / (2 : ℤ)) : ℂ) = -1 := by
      rw [show (2 : ℤ) / (2 : ℤ) = 1 by decide,
        ← sum_Icc_isCoprime_expChar_eq_intRamanujanSum 2 1]
      have hf : (Finset.Icc 1 2).filter (Nat.Coprime · 2) = {1} := by decide
      rw [hf, Finset.sum_singleton]
      have harg : (((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ)) / (2 : ℕ) = 1 / 2 := by norm_num
      rw [harg, expChar_def, show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    rw [hdiv, Finset.sum_pair (by decide), hc1, hc2] at hthm
    have hval : (strictOrderedSolutionCount 4 2 2 2 : ℂ) = ((4 : ℕ) : ℂ) := by
      rw [hthm]
      norm_num [Nat.choose]
    exact Nat.cast_injective hval
  have hbad :
      ((((-1 : ℤ) ^ 2 : ℤ) * (Int.gcd (2 : ℤ) 4 : ℤ) : ℂ) / 4) *
        ∑ d ∈ (Nat.gcd (4 / Int.gcd (2 : ℤ) 4) 2).divisors,
          ((-1 : ℂ) ^ (2 / d) * (Nat.choose (4 / d) (2 / d) : ℂ)) *
            (ZMod.intRamanujanSum d 2 : ℂ) = 2 := by
    have hc1 : (ZMod.intRamanujanSum 1 2 : ℂ) = 1 := by simp [ZMod.intRamanujanSum_one_left]
    have hc2 : (ZMod.intRamanujanSum 2 2 : ℂ) = 1 := by
      rw [← sum_Icc_isCoprime_expChar_eq_intRamanujanSum 2 2]
      have hf : (Finset.Icc 1 2).filter (Nat.Coprime · 2) = {1} := by decide
      rw [hf, Finset.sum_singleton]
      have harg : (((1 : ℕ) : ℝ) * ((2 : ℤ) : ℝ)) / (2 : ℕ) = ((1 : ℤ) : ℝ) := by norm_num
      rw [harg, expChar_intCast]
    rw [hgcd, hdiv, Finset.sum_pair (by decide), hc1, hc2]
    norm_num [Nat.choose]
  exact ⟨hcount, hbad⟩

/-- **Ramanathan's strict-order congruence formula** ($a = 1$): for $n > 0$, $k \in \mathbb{N}$,
and $b \in \mathbb{Z}$,
$$N_n(k, 1, b) = \frac{(-1)^k}{n} \sum_{d \mid \gcd(n, k)}
(-1)^{k / d} \binom{n / d}{k / d} C_d(b).$$ -/
theorem strictOrderedSolutionCount_one {n : ℕ} (hn : 0 < n) (k : ℕ) (b : ℤ) :
    (strictOrderedSolutionCount n k 1 b : ℂ) =
      ((-1 : ℂ) ^ k / n) *
        ∑ d ∈ (Nat.gcd n k).divisors,
          ((-1 : ℂ) ^ (k / d) * (Nat.choose (n / d) (k / d) : ℂ)) *
            (ZMod.intRamanujanSum d b : ℂ) := by
  have hthm := strictOrderedSolutionCount_of_dvd hn k (a := 1) (b := b) (by simp)
  simpa using hthm

/-- **Coprime coefficient reduction**: when $\gcd(a, n) = 1$, $a$ is invertible modulo $n$, so
$N_n(k, a, b) = N_n\bigl(k, 1, b \cdot (a^{-1} \bmod n)\bigr)$, and for every $d \mid n$,
$C_d\bigl(b \cdot (a^{-1} \bmod n)\bigr) = C_d(b)$. -/
theorem strictOrderedSolutionCount_eq_one_mul_inv_of_coprime {n : ℕ} (hn : 0 < n) (k : ℕ)
    {a : ℤ} (ha : Int.gcd a n = 1) (b : ℤ) :
    strictOrderedSolutionCount n k a b =
      strictOrderedSolutionCount n k 1 (b * ((a : ZMod n)⁻¹).val) ∧
        ∀ d : ℕ, d ∣ n →
          ZMod.intRamanujanSum d (b * ((a : ZMod n)⁻¹).val) = ZMod.intRamanujanSum d b := by
  have : NeZero n := ⟨hn.ne'⟩
  have hunit : IsUnit (a : ZMod n) :=
    (ZMod.isUnit_intCast_iff_isCoprime a n).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_comm]; exact ha))
  have hinv_mul : (a : ZMod n) * (a : ZMod n)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hunit
  have hinv_mul' : (a : ZMod n)⁻¹ * (a : ZMod n) = 1 := by rw [mul_comm]; exact hinv_mul
  refine ⟨?_, fun d hd ↦ ?_⟩
  · rw [strictOrderedSolutionCount_eq_card, strictOrderedSolutionCount_eq_card]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_one, one_mul, Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    refine and_congr_right fun _ ↦ ?_
    rw [← Finset.mul_sum]
    constructor
    · intro h
      have hmul := congrArg ((a : ZMod n)⁻¹ * ·) h
      rwa [← mul_assoc, hinv_mul', one_mul, mul_comm (a : ZMod n)⁻¹ (b : ZMod n)] at hmul
    · intro h
      calc (a : ZMod n) * ∑ i, x i = (a : ZMod n) * ((b : ZMod n) * (a : ZMod n)⁻¹) := by rw [h]
        _ = (b : ZMod n) * ((a : ZMod n) * (a : ZMod n)⁻¹) := by ring
        _ = (b : ZMod n) := by rw [hinv_mul, mul_one]
  · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    rw [intRamanujanSum_eq_gcd hd_pos (b * ((a : ZMod n)⁻¹).val), intRamanujanSum_eq_gcd hd_pos b]
    congr 2
    have hcop_ad : Nat.Coprime a.natAbs d := by
      have : Int.gcd a d ∣ Int.gcd a n :=
        Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hd)
      rw [ha, Nat.dvd_one] at this
      exact this
    have hdvd_n : (n : ℤ) ∣ a * ((a : ZMod n)⁻¹).val - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, hinv_mul]
    have hdvd_d : (d : ℤ) ∣ a * (b * ((a : ZMod n)⁻¹).val) - b := by
      have hdvd_d1 : (d : ℤ) ∣ a * ((a : ZMod n)⁻¹).val - 1 :=
        (Int.natCast_dvd_natCast.mpr hd).trans hdvd_n
      have heq : a * (b * ((a : ZMod n)⁻¹).val) - b =
          b * (a * ((a : ZMod n)⁻¹).val - 1) := by ring
      rw [heq]
      exact dvd_mul_of_dvd_right hdvd_d1 b
    have hgcd_eq : Int.gcd (a * (b * ((a : ZMod n)⁻¹).val)) d = Int.gcd b d := by
      apply Nat.dvd_antisymm
      · refine Int.dvd_gcd ?_ (Int.gcd_dvd_right _ _)
        have h1 : (Int.gcd (a * (b * ((a : ZMod n)⁻¹).val)) d : ℤ) ∣
            a * (b * ((a : ZMod n)⁻¹).val) := Int.gcd_dvd_left _ _
        have h2 : (Int.gcd (a * (b * ((a : ZMod n)⁻¹).val)) d : ℤ) ∣
            a * (b * ((a : ZMod n)⁻¹).val) - b :=
          (Int.gcd_dvd_right _ _).trans hdvd_d
        exact (Int.dvd_iff_dvd_of_dvd_sub h2).mp h1
      · refine Int.dvd_gcd ?_ (Int.gcd_dvd_right _ _)
        have h1 : (Int.gcd b d : ℤ) ∣ b := Int.gcd_dvd_left _ _
        have h2 : (Int.gcd b d : ℤ) ∣ a * (b * ((a : ZMod n)⁻¹).val) - b :=
          (Int.gcd_dvd_right _ _).trans hdvd_d
        exact (Int.dvd_iff_dvd_of_dvd_sub h2).mpr h1
    have hgcd_mul : Int.gcd (a * (b * ((a : ZMod n)⁻¹).val)) d =
        Int.gcd (b * ((a : ZMod n)⁻¹).val) d := by
      change (a * (b * ((a : ZMod n)⁻¹).val)).natAbs.gcd (d : ℤ).natAbs =
        (b * ((a : ZMod n)⁻¹).val).natAbs.gcd (d : ℤ).natAbs
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact hcop_ad.gcd_mul_left_cancel _
    exact hgcd_mul.symm.trans hgcd_eq

/-- **Coprime formula for `strictOrderedSolutionCount`**: when $n > 0$ and $\gcd(a, n) = 1$,
$$N_n(k, a, b) = \frac{(-1)^k}{n} \sum_{d \mid \gcd(n, k)}
(-1)^{k / d} \binom{n / d}{k / d} C_d(b).$$ -/
theorem strictOrderedSolutionCount_of_coprime {n : ℕ} (hn : 0 < n) (k : ℕ) {a : ℤ}
    (ha : Int.gcd a n = 1) (b : ℤ) :
    (strictOrderedSolutionCount n k a b : ℂ) =
      ((-1 : ℂ) ^ k / n) *
        ∑ d ∈ (Nat.gcd n k).divisors,
          ((-1 : ℂ) ^ (k / d) * (Nat.choose (n / d) (k / d) : ℂ)) *
            (ZMod.intRamanujanSum d b : ℂ) := by
  have hred := strictOrderedSolutionCount_eq_one_mul_inv_of_coprime hn k ha b
  rw [hred.1, strictOrderedSolutionCount_one hn]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left n k)
  rw [hred.2 d hd_dvd]

/-- **Subset-sum count over `ZMod n`**: for `[NeZero n]`, $k \in \mathbb{N}$, and
$b \in \mathbb{Z}$,
$$N_{\mathbb{Z}/n\mathbb{Z}}(k, b) = \frac{(-1)^k}{n} \sum_{d \mid \gcd(n, k)}
(-1)^{k / d} \binom{n / d}{k / d} C_d(b).$$ -/
theorem subsetSumCount_zmod_univ {n : ℕ} [NeZero n] (k : ℕ) (b : ℤ) :
    (subsetSumCount (Finset.univ : Finset (ZMod n)) k (b : ZMod n) : ℂ) =
      ((-1 : ℂ) ^ k / n) *
        ∑ d ∈ (Nat.gcd n k).divisors,
          ((-1 : ℂ) ^ (k / d) * (Nat.choose (n / d) (k / d) : ℂ)) *
            (ZMod.intRamanujanSum d b : ℂ) := by
  have hn : 0 < n := NeZero.pos n
  rw [← strictOrderedSolutionCount_one_eq_subsetSumCount]
  exact strictOrderedSolutionCount_one hn k b

/-! ### Equal-Coefficient Distinct-Solution Formula, Counterexample, and Recovery -/

/-- **Permutational correspondence**: for $n > 0$, $k \in \mathbb{N}$, and $a, b \in \mathbb{Z}$,
$$D_n(b; a, \dots, a) = k!\,N_n(k, a, b).$$ -/
theorem distinctSolutionCount_const_eq_factorial_mul {n : ℕ} (hn : 0 < n) (k : ℕ) (a b : ℤ) :
    distinctSolutionCount n b (fun _ : Fin k ↦ a) =
      k.factorial * strictOrderedSolutionCount n k a b := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [distinctSolutionCount_eq_card, strictOrderedSolutionCount_eq_card_powersetCard]
  let A := (Finset.univ : Finset (Fin k → ZMod n)).filter
    (fun x ↦ Function.Injective x ∧ IsLinearCongruenceSol (fun _ : Fin k ↦ a) b x)
  let B := ((Finset.univ : Finset (ZMod n)).powersetCard k).filter
    (fun S ↦ ∑ z ∈ S, (a : ZMod n) * z = (b : ZMod n))
  have hmaps : ∀ x ∈ A, Finset.univ.image x ∈ B := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hx.2.1, Finset.card_fin]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hx.2.1 h)]
      exact hx.2.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ B, #{x ∈ A | Finset.univ.image x = S} = k.factorial := fun S hS ↦ by
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hS_sum : ∑ z ∈ S, (a : ZMod n) * z = (b : ZMod n) := (Finset.mem_filter.mp hS).2
    have hcard_eq : #{x ∈ A | Finset.univ.image x = S} = Fintype.card (Fin k ≃ S) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦
            let hx := Finset.mem_filter.mp x.2
            let hxA := Finset.mem_filter.mp hx.1
            Equiv.ofBijective
              (fun i ↦ ⟨x.1 i, by
                have hmem := Finset.mem_image_of_mem x.1 (Finset.mem_univ i)
                rwa [hx.2] at hmem⟩)
              ⟨fun _ _ h ↦ hxA.2.1 (congrArg Subtype.val h), fun ⟨z, hz⟩ ↦ by
                rw [← hx.2, Finset.mem_image] at hz
                rcases hz with ⟨i, _, rfl⟩
                exact ⟨i, rfl⟩⟩
          invFun := fun e ↦
            ⟨fun i ↦ (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Subtype.coe_injective.comp e.injective, ?_⟩, ?_⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ Equiv.ext fun _ ↦ Subtype.ext rfl }
      · rw [isLinearCongruenceSol_def]
        have himg_sum : ∑ i : Fin k, (a : ZMod n) * (e i).1 = ∑ z ∈ S, (a : ZMod n) * z := by
          calc ∑ i : Fin k, (a : ZMod n) * (e i).1
              = ∑ u : S, (a : ZMod n) * u.1 := Equiv.sum_comp e (fun u : S ↦ (a : ZMod n) * u.1)
            _ = ∑ z ∈ S, (a : ZMod n) * z := Finset.sum_coe_sort S _
        exact himg_sum.trans hS_sum
      · ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩
    rw [hcard_eq]
    have hperm : (Fin k ≃ S) ≃ Equiv.Perm (Fin k) :=
      Equiv.equivCongr (Equiv.refl (Fin k)) (Fintype.equivFinOfCardEq (by simp [hS_card]))
    rw [Fintype.card_congr hperm, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Equal-coefficient distinct-solution formula (vanishing case, repaired)**: for $n > 0$,
if $\gcd(a, n) \nmid b$, then $D_n(b; a, \dots, a) = 0$. -/
theorem distinctSolutionCount_const_eq_zero_of_not_dvd {n : ℕ} (hn : 0 < n) (k : ℕ)
    {a b : ℤ} (hb : ¬ (Int.gcd a n : ℤ) ∣ b) :
    distinctSolutionCount n b (fun _ : Fin k ↦ a) = 0 := by
  rw [distinctSolutionCount_const_eq_factorial_mul hn,
    strictOrderedSolutionCount_eq_zero_of_not_dvd hn k hb, mul_zero]

/-- **Equal-coefficient distinct-solution formula (repaired)**: for $n > 0$, $k \in \mathbb{N}$,
$a, b \in \mathbb{Z}$, with $f = \gcd(a, n)$ and $f \mid b$,
$$D_n(b; a, \dots, a) = \frac{k!\,f\,(-1)^k}{n} \sum_{d \mid \gcd(n / f, k)}
(-1)^{k / d} \binom{n / d}{k / d} C_d\left(\frac{b}{f}\right).$$ -/
theorem distinctSolutionCount_const_of_dvd {n : ℕ} (hn : 0 < n) (k : ℕ) {a b : ℤ}
    (hb : (Int.gcd a n : ℤ) ∣ b) :
    (distinctSolutionCount n b (fun _ : Fin k ↦ a) : ℂ) =
      (((k.factorial : ℤ) * (Int.gcd a n : ℤ) * ((-1 : ℤ) ^ k : ℤ) : ℂ) / n) *
        ∑ d ∈ (Nat.gcd (n / Int.gcd a n) k).divisors,
          ((-1 : ℂ) ^ (k / d) * (Nat.choose (n / d) (k / d) : ℂ)) *
            (ZMod.intRamanujanSum d (b / Int.gcd a n) : ℂ) := by
  rw [distinctSolutionCount_const_eq_factorial_mul hn, Nat.cast_mul,
    strictOrderedSolutionCount_of_dvd hn k hb]
  push_cast
  ring

/-- **Erratum witness for the unedited equal-coefficient formula**: at $n = 4, k = 2, a = 2,
b = 2$, the actual count is $D_4(2; 2, 2) = 8$, whereas the unedited formula with $C_d(b)$
evaluates to $4 \ne 8$. -/
theorem counterexample_cor_const_unedited_ramanujan :
    distinctSolutionCount 4 2 (fun _ : Fin 2 ↦ 2) = 8 ∧
      (((Nat.factorial 2 : ℤ) * (Int.gcd (2 : ℤ) 4 : ℤ) * ((-1 : ℤ) ^ 2 : ℤ) : ℂ) / 4) *
        ∑ d ∈ (Nat.gcd (4 / Int.gcd (2 : ℤ) 4) 2).divisors,
          ((-1 : ℂ) ^ (2 / d) * (Nat.choose (4 / d) (2 / d) : ℂ)) *
            (ZMod.intRamanujanSum d 2 : ℂ) = 4 := by
  obtain ⟨hstrict, hbad_strict⟩ := counterexample_strict_ord_thm_unedited_ramanujan
  refine ⟨?_, ?_⟩
  · rw [distinctSolutionCount_const_eq_factorial_mul (by decide : 0 < 4), hstrict]
    decide
  · have heq :
        (((Nat.factorial 2 : ℤ) * (Int.gcd (2 : ℤ) 4 : ℤ) * ((-1 : ℤ) ^ 2 : ℤ) : ℂ) / 4) *
            ∑ d ∈ (Nat.gcd (4 / Int.gcd (2 : ℤ) 4) 2).divisors,
              ((-1 : ℂ) ^ (2 / d) * (Nat.choose (4 / d) (2 / d) : ℂ)) *
                (ZMod.intRamanujanSum d 2 : ℂ) =
          (Nat.factorial 2 : ℂ) *
            (((((-1 : ℤ) ^ 2 : ℤ) * (Int.gcd (2 : ℤ) 4 : ℤ) : ℂ) / 4) *
              ∑ d ∈ (Nat.gcd (4 / Int.gcd (2 : ℤ) 4) 2).divisors,
                ((-1 : ℂ) ^ (2 / d) * (Nat.choose (4 / d) (2 / d) : ℂ)) *
                  (ZMod.intRamanujanSum d 2 : ℂ)) := by
      push_cast; ring
    rw [heq, hbad_strict]
    norm_num [Nat.factorial]

/-- **Equal-coefficient gcd dichotomy**: for $n > 0$ and $k \ge 2$, if
$\gcd(a \cdot i, n) = 1$ for every $1 \le i < k$, then $\gcd(a, n) = 1$ and either
$\gcd(k, n) = 1$ or $n > 1$ with $k = n.\mathrm{minFac}$ (the smallest prime divisor of $n$). -/
theorem gcd_const_eq_coprime_or_minFac {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) (a : ℤ)
    (hcop : ∀ i ∈ Finset.Ico 1 k, Int.gcd (a * i) n = 1) :
    Int.gcd a n = 1 ∧ (k.Coprime n ∨ (1 < n ∧ k = n.minFac)) := by
  have ha1 : Int.gcd a n = 1 := by
    have h1 := hcop 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    simpa using h1
  refine ⟨ha1, ?_⟩
  by_cases hkn : k.Coprime n
  · exact Or.inl hkn
  · right
    have hn1 : 1 < n := by
      by_contra hle
      have hn_eq : n = 1 := by omega
      exact hkn (hn_eq ▸ Nat.coprime_one_right k)
    refine ⟨hn1, ?_⟩
    have hmin_p : n.minFac.Prime := Nat.minFac_prime hn1.ne'
    have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmin_ge : k ≤ n.minFac := by
      by_contra hlt
      have hmem : (n.minFac : ℕ) ∈ Finset.Ico 1 k :=
        Finset.mem_Ico.mpr ⟨hmin_p.one_lt.le, by omega⟩
      have h1 := hcop n.minFac hmem
      have hdvd_i : n.minFac ∣ Int.gcd (a * (n.minFac : ℤ)) n := by
        refine Nat.dvd_gcd ?_ hmin_dvd
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_left _ _
      rw [h1, Nat.dvd_one] at hdvd_i
      exact hmin_p.ne_one hdvd_i
    have hgcd_ne : Nat.gcd k n ≠ 1 := hkn
    set p := (Nat.gcd k n).minFac
    have hp_prime : p.Prime := Nat.minFac_prime hgcd_ne
    have hp_dvd_gcd : p ∣ Nat.gcd k n := Nat.minFac_dvd _
    have hp_dvd_k : p ∣ k := hp_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hp_dvd_n : p ∣ n := hp_dvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hmin_le_p : n.minFac ≤ p := Nat.minFac_le_of_dvd hp_prime.two_le hp_dvd_n
    have hp_le_k : p ≤ k := Nat.le_of_dvd (by omega) hp_dvd_k
    omega

private lemma factorial_div_nat_mul_choose {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    ((k.factorial : ℂ) / n) * (Nat.choose n k : ℂ) =
      (Nat.descFactorial (n - 1) (k - 1) : ℂ) := by
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  have hmul_eq : k.factorial * Nat.choose n k = n * Nat.descFactorial (n - 1) (k - 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    conv_lhs => rw [← hn_eq, ← hk_eq, Nat.succ_descFactorial_succ, hn_eq]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [div_mul_eq_mul_div, div_eq_iff hnC, mul_comm (Nat.descFactorial (n - 1) (k - 1) : ℂ)]
  exact_mod_cast hmul_eq

/-- **Smallest-prime-divisor specialization** for equal-coefficient distinct solutions: for
$n > 1$, $k = n.\mathrm{minFac}$, and $\gcd(a, n) = 1$,
$$D_n(b; a, \dots, a) = \begin{cases}
(-1)^k (k - 1)! + (n - 1)^{\underline{k - 1}}, & \text{if } k \nmid b,\\
(-1)^{k - 1} (k - 1)! (k - 1) + (n - 1)^{\underline{k - 1}}, & \text{if } k \mid b.
\end{cases}$$ -/
theorem distinctSolutionCount_const_of_minFac {n k : ℕ} (hn : 1 < n) (hk : k = n.minFac)
    {a : ℤ} (ha : Int.gcd a n = 1) (b : ℤ) :
    (distinctSolutionCount n b (fun _ : Fin k ↦ a) : ℤ) =
      if ¬ (k : ℤ) ∣ b then
        (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) + (Nat.descFactorial (n - 1) (k - 1) : ℤ)
      else
        (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) * ((k : ℤ) - 1) +
          (Nat.descFactorial (n - 1) (k - 1) : ℤ) := by
  have hn0 : 0 < n := by omega
  have hp : k.Prime := hk ▸ Nat.minFac_prime hn.ne'
  have _ : NeZero k := ⟨hp.ne_zero⟩
  have hdvd : k ∣ n := hk ▸ Nat.minFac_dvd n
  have hthm := distinctSolutionCount_const_of_dvd hn0 k (a := a) (b := b) (ha ▸ one_dvd b)
  rw [ha, Nat.div_one, Nat.gcd_eq_right hdvd, Nat.cast_one, Int.cast_one, Int.ediv_one] at hthm
  have hdiv : k.divisors = {1, k} := by
    ext d
    simp only [Nat.mem_divisors, hp.ne_zero, ne_eq, not_false_eq_true, and_true,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hp.eq_one_or_self_of_dvd d, fun h ↦ by
      rcases h with rfl | rfl
      · exact one_dvd _
      · exact dvd_rfl⟩
  rw [hdiv, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos,
    Nat.choose_one_right, ZMod.intRamanujanSum_one_left, Int.cast_one] at hthm
  simp only [Nat.div_one, mul_one] at hthm
  have hdesc := factorial_div_nat_mul_choose hn0 hp.pos
  have hk_term : ((k.factorial : ℂ) * ((-1 : ℂ) ^ k) / n) *
      ((-1 : ℂ) ^ 1 * ((n / k : ℕ) : ℂ)) =
      (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) := by
    have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hp.pos
    have hfact : k.factorial = k * (k - 1).factorial := by
      conv_lhs => rw [← hk_eq, Nat.factorial_succ, hk_eq]
    have hkn : ((k : ℂ) * ((n / k : ℕ) : ℂ)) = (n : ℂ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ 1 = (-1 : ℂ) ^ (k - 1) := by
      rw [← pow_add, show k + 1 = (k - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    rw [hfact, Nat.cast_mul]
    calc ((k : ℂ) * ((k - 1).factorial : ℂ) * (-1 : ℂ) ^ k / (n : ℂ)) *
          ((-1 : ℂ) ^ 1 * ((n / k : ℕ) : ℂ))
        = (((k : ℂ) * ((n / k : ℕ) : ℂ)) / (n : ℂ)) *
            (((-1 : ℂ) ^ k * (-1 : ℂ) ^ 1) * ((k - 1).factorial : ℂ)) := by ring
      _ = 1 * ((-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ)) := by
          rw [hkn, div_self hnC, hpow]
      _ = (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) := one_mul _
  have hram : (ZMod.intRamanujanSum k b : ℂ) =
      if ¬ (k : ℤ) ∣ b then (-1 : ℂ) else ((k : ℤ) - 1 : ℂ) := by
    rw [ZMod.intRamanujanSum_eq_holder]
    by_cases hkb : (k : ℤ) ∣ b
    · have hgcd : Int.gcd b k = k := by
        apply Nat.dvd_antisymm
        · exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
        · exact Int.dvd_gcd hkb (dvd_refl _)
      rw [ite_eq_right (not_not.mpr hkb), hgcd, Nat.div_self hp.pos,
        ArithmeticFunction.moebius_apply_one, Nat.totient_prime hp, Nat.totient_one, Nat.div_one]
      push_cast; simp [Nat.cast_sub hp.pos]
    · have hgcd : Int.gcd b k = 1 := by
        rcases hp.eq_one_or_self_of_dvd (Int.gcd b k)
          (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)) with h1 | hk'
        · exact h1
        · exact absurd (hk' ▸ Int.gcd_dvd_left b k) hkb
      have htot_pos : 0 < k.totient := Nat.totient_pos.mpr hp.pos
      rw [ite_eq_left hkb, hgcd, Nat.div_one, ArithmeticFunction.moebius_apply_prime hp,
        Nat.div_self htot_pos]
      norm_num
  have hvalC : (((distinctSolutionCount n b (fun _ : Fin k ↦ a) : ℤ)) : ℂ) =
      ((if ¬ (k : ℤ) ∣ b then
          (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) + (Nat.descFactorial (n - 1) (k - 1) : ℤ)
        else
          (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) * ((k : ℤ) - 1) +
            (Nat.descFactorial (n - 1) (k - 1) : ℤ) : ℤ) : ℂ) := by
    rw [Int.cast_natCast, hthm, hram]
    have hsplit : (((k.factorial : ℤ) * ((-1 : ℤ) ^ k : ℤ) : ℂ) / (n : ℂ)) *
          (((-1 : ℂ) ^ k * (Nat.choose n k : ℂ)) +
            ((-1 : ℂ) ^ 1 * ((n / k : ℕ) : ℂ)) *
              (if ¬ (k : ℤ) ∣ b then (-1 : ℂ) else ((k : ℤ) - 1 : ℂ))) =
        ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (((k.factorial : ℂ) / (n : ℂ)) * (Nat.choose n k : ℂ)) +
          (((k.factorial : ℂ) * (-1 : ℂ) ^ k / (n : ℂ)) * ((-1 : ℂ) ^ 1 * ((n / k : ℕ) : ℂ))) *
            (if ¬ (k : ℤ) ∣ b then (-1 : ℂ) else ((k : ℤ) - 1 : ℂ)) := by
      push_cast; ring
    have hpow2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsplit, hpow2, one_mul, hdesc, hk_term]
    by_cases hkb : ¬ (k : ℤ) ∣ b
    · rw [ite_eq_left hkb, ite_eq_left hkb]
      have hpow_succ : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) = (-1 : ℂ) ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hp.pos, pow_succ]
      push_cast
      calc (Nat.descFactorial (n - 1) (k - 1) : ℂ) +
            (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) * -1
          = ((-1 : ℂ) ^ (k - 1) * -1) * ((k - 1).factorial : ℂ) +
              (Nat.descFactorial (n - 1) (k - 1) : ℂ) := by ring
        _ = (-1 : ℂ) ^ k * ((k - 1).factorial : ℂ) +
              (Nat.descFactorial (n - 1) (k - 1) : ℂ) := by rw [hpow_succ]
    · rw [ite_eq_right hkb, ite_eq_right hkb]
      push_cast; ring
  exact Int.cast_injective hvalC

/-- **Coprime specialization** for equal-coefficient distinct solutions: for $n > 0$,
$k \ge 1$, $\gcd(k, n) = 1$, and $\gcd(a, n) = 1$,
$$D_n(b; a, \dots, a) = (n - 1)^{\underline{k - 1}}.$$ -/
theorem distinctSolutionCount_const_of_coprime {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hkn : k.Coprime n) {a : ℤ} (ha : Int.gcd a n = 1) (b : ℤ) :
    distinctSolutionCount n b (fun _ : Fin k ↦ a) = Nat.descFactorial (n - 1) (k - 1) := by
  have hthm := distinctSolutionCount_const_of_dvd hn k (a := a) (b := b) (ha ▸ one_dvd b)
  rw [ha, Nat.div_one, hkn.symm.gcd_eq_one, Nat.divisors_one, Finset.sum_singleton, Nat.div_one,
    Nat.cast_one, Int.cast_one, Int.ediv_one, ZMod.intRamanujanSum_one_left, Int.cast_one] at hthm
  simp only [Nat.div_one, mul_one] at hthm
  have hdesc := factorial_div_nat_mul_choose hn hk
  have hpow2 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hvalC : (distinctSolutionCount n b (fun _ : Fin k ↦ a) : ℂ) =
      (Nat.descFactorial (n - 1) (k - 1) : ℂ) := by
    rw [hthm]
    calc (((k.factorial : ℤ) * ((-1 : ℤ) ^ k : ℤ) : ℂ) / (n : ℂ)) *
          ((-1 : ℂ) ^ k * (Nat.choose n k : ℂ))
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) *
            (((k.factorial : ℂ) / (n : ℂ)) * (Nat.choose n k : ℂ)) := by
          push_cast; ring
      _ = (Nat.descFactorial (n - 1) (k - 1) : ℂ) := by rw [hpow2, one_mul, hdesc]
  exact Nat.cast_injective hvalC

/-- **Product form of the coprime specialization**: for $n > 0$, $k \ge 1$, $\gcd(k, n) = 1$,
and $\gcd(a, n) = 1$,
$$D_n(b; a, \dots, a) = \prod_{j = 1}^{k - 1} (n - j).$$ -/
theorem distinctSolutionCount_const_of_coprime_prod {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hkn : k.Coprime n) {a : ℤ} (ha : Int.gcd a n = 1) (b : ℤ) :
    (distinctSolutionCount n b (fun _ : Fin k ↦ a) : ℤ) =
      ∏ j ∈ Finset.Ico 1 k, ((n : ℤ) - j) := by
  rw [distinctSolutionCount_const_of_coprime hn hk hkn ha b,
    descFactorial_sub_one_eq_prod_Ico hn hk]

/-- **Equal-coefficient recovery of the coprime distinct-solution theorem**: for $n > 0$ and
$k \ge 2$, assuming $\gcd(a \cdot i, n) = 1$ for all $1 \le i < k$, the equal-coefficient
formula recovers the Bibak–Kapron–Srinivasan expression for $D_n(b; a, \dots, a)$. -/
theorem distinctSolutionCount_const_recover_bks {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (a b : ℤ) (hcop : ∀ i ∈ Finset.Ico 1 k, Int.gcd (a * i) n = 1) :
    (distinctSolutionCount n b (fun _ : Fin k ↦ a) : ℤ) =
      if ¬ (Int.gcd (∑ _ : Fin k, a) n : ℤ) ∣ b then
        (-1 : ℤ) ^ k * ((k - 1).factorial : ℤ) + (Nat.descFactorial (n - 1) (k - 1) : ℤ)
      else
        (-1 : ℤ) ^ (k - 1) * ((k - 1).factorial : ℤ) *
            ((Int.gcd (∑ _ : Fin k, a) n : ℤ) - 1) +
          (Nat.descFactorial (n - 1) (k - 1) : ℤ) := by
  obtain ⟨ha, hcase⟩ := gcd_const_eq_coprime_or_minFac hn hk a hcop
  have hsum_eq : (∑ _ : Fin k, a) = (k : ℤ) * a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgcd_sum : Int.gcd (∑ _ : Fin k, a) n = Nat.gcd k n := by
    rw [hsum_eq, mul_comm (k : ℤ) a]
    have hcop_a : Nat.Coprime a.natAbs n := ha
    change (a * (k : ℤ)).natAbs.gcd n = k.gcd n
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact hcop_a.gcd_mul_left_cancel k
  rw [hgcd_sum]
  rcases hcase with hkn | ⟨hn1, hk_min⟩
  · have h1 : Nat.gcd k n = 1 := hkn.gcd_eq_one
    rw [h1, Nat.cast_one, ite_eq_right (not_not.mpr (one_dvd b))]
    simp only [sub_self, mul_zero, zero_add]
    exact_mod_cast distinctSolutionCount_const_of_coprime hn (by omega) hkn ha b
  · have hgcd_k : Nat.gcd k n = k := Nat.gcd_eq_left (hk_min ▸ Nat.minFac_dvd n)
    rw [hgcd_k]
    exact distinctSolutionCount_const_of_minFac hn1 hk_min ha b

end Papers.arxiv_2403_01923
