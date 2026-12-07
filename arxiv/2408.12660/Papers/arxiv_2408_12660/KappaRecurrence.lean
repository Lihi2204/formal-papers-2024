module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Bruce Fang, Pico Gilman, Raul
   Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang, "A
   closed formula for linear recurrences with constant coefficients", arXiv:2408.12660v3,
   https://arxiv.org/abs/2408.12660v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12660.Defs
public import Papers.arxiv_2408_12660.GeneratingFunctions
public import Papers.arxiv_2408_12660.ZeroingLemma
public import Papers.arxiv_2408_12660.KappaCombinatorics

import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Polynomial Hasse-Derivative Proof of the `\kappa_{r,i}` Recurrence

This module formalizes Part A of the proof of `Theorem \ref{main_theorem}`
(`\eqref{kappa_recurrence}`, lines 406–444 of the source paper) purely algebraically using
polynomials, formal power series, and Hasse derivatives (`Polynomial.hasseDeriv`), without
analytic limits or megatheorems.

## Main declarations

* `Papers.«arxiv-2408.12660».rootCoeffS_eq_zero_of_lt_rootMultiplicity_zero`: vanishing of
  `rootCoeffS E r k h` for `k < E.charPoly.rootMultiplicity 0`.
* `Papers.«arxiv-2408.12660».denomPoly_eq_one_sub_C_mul_X_pow_mul`: factorization
  `E.denomPoly = (1 - C r * X) ^ m_r * G` with `G.eval r⁻¹ ≠ 0` for `r ≠ 0`.
* `Papers.«arxiv-2408.12660».hasseDeriv_mul_X_sub_C_pow_eval`: evaluation of
  `hasseDeriv k ((X - C a) ^ k * F)` at `a` equals `F.eval a`.
* `Papers.«arxiv-2408.12660».denomPoly_factor_eval_inv_eq_normFactorN_inv`: identification of
  `G.eval r⁻¹` with `N_r⁻¹`.
* `Papers.«arxiv-2408.12660».sum_choose_paperCoeff_ne_zero`,
  `Papers.«arxiv-2408.12660».normFactorN_mul_denomPoly_factor_eval_inv`: nonvanishing of the
  normalization denominator and `normFactorN E r * G.eval r⁻¹ = 1`.
* `Papers.«arxiv-2408.12660».coeff_eval_mul_pow_recurrence`: identification of the coefficients of
  the generalized Binet polynomials with `closedKappa E c r i` via `closedKappaRec`.

## Source correspondence

* Proof of `Theorem \ref{main_theorem}`, eqs. (406)–(444):
  `Papers.«arxiv-2408.12660».denomPoly_factor_eval_inv_eq_normFactorN_inv`,
  `Papers.«arxiv-2408.12660».coeff_eval_mul_pow_recurrence`.
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2408_12660

section ZeroRootVanishing

private lemma natDegree_charPoly {R : Type*} [CommRing R] [Nontrivial R]
    (E : LinearRecurrence R) : E.charPoly.natDegree = E.order :=
  natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order

private lemma rootMultiplicity_le_order {R : Type*} [CommRing R] [IsDomain R]
    (E : LinearRecurrence R) (a : R) :
    E.charPoly.rootMultiplicity a ≤ E.order := by
  have hdvd : (Polynomial.X - Polynomial.C a) ^ E.charPoly.rootMultiplicity a ∣ E.charPoly :=
    Polynomial.pow_rootMultiplicity_dvd E.charPoly a
  have hle := Polynomial.natDegree_le_of_dvd hdvd E.charPoly_monic.ne_zero
  have hdeg : ((Polynomial.X - Polynomial.C a) ^ E.charPoly.rootMultiplicity a).natDegree =
      E.charPoly.rootMultiplicity a := by
    rw [(Polynomial.monic_X_sub_C a).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rwa [hdeg, natDegree_charPoly] at hle

/-- If `k < E.charPoly.rootMultiplicity 0`, then `rootCoeffS E r k h = 0` over any field `K`,
because `X ^ (rootMultiplicity 0)` divides `E.charPoly` and hence `paperCoeff E ℓ = 0` for all
`ℓ > E.order - E.charPoly.rootMultiplicity 0`. -/
theorem rootCoeffS_eq_zero_of_lt_rootMultiplicity_zero {K : Type*} [Field K]
    (E : LinearRecurrence K) (r : K) (k h : ℕ)
    (hk : k < E.charPoly.rootMultiplicity 0) :
    rootCoeffS E r k h = 0 := by
  set m₀ := E.charPoly.rootMultiplicity 0
  have hm₀_le : m₀ ≤ E.order := rootMultiplicity_le_order E 0
  have hk_order : k < E.order := lt_of_lt_of_le hk hm₀_le
  have hdvd : Polynomial.X ^ m₀ ∣ E.charPoly := by
    simpa only [map_zero, sub_zero] using Polynomial.pow_rootMultiplicity_dvd E.charPoly 0
  rw [rootCoeffS_eq_sum_Icc r hk_order h]
  refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  have hℓ₁ : 1 ≤ ℓ := by omega
  have hd_lt_order : E.order - ℓ < E.order := by omega
  have hd_lt_m₀ : E.order - ℓ < m₀ := by omega
  obtain ⟨q, hq⟩ := hdvd
  have hcoeff_zero : E.charPoly.coeff (E.order - ℓ) = 0 := by
    rw [hq, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hd_lt_m₀)]
  have hpc : paperCoeff E ℓ = 0 := by
    rw [paperCoeff_of_pos_le hℓ₁ hℓ.2]
    have hchar := LinearRecurrence.charPoly_coeff_of_lt (E := E) hd_lt_order
    rw [hcoeff_zero] at hchar
    exact neg_eq_zero.mp hchar.symm
  rw [hpc, mul_zero, zero_mul]

end ZeroRootVanishing

section DenominatorFactorization

private lemma reflect_one_X_sub_C {R : Type*} [Ring R] (r : R) :
    Polynomial.reflect 1 (Polynomial.X - Polynomial.C r) =
      1 - Polynomial.C r * Polynomial.X := by
  rw [Polynomial.reflect_sub, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one]

private lemma reflect_X_sub_C_pow {R : Type*} [CommRing R] (r : R) (m : ℕ) :
    Polynomial.reflect m ((Polynomial.X - Polynomial.C r) ^ m) =
      (1 - Polynomial.C r * Polynomial.X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdeg1 : ((Polynomial.X - Polynomial.C r) ^ m).natDegree ≤ m :=
      Polynomial.natDegree_pow_le.trans <| by
        simpa [mul_one] using Nat.mul_le_mul_left m (Polynomial.natDegree_X_sub_C_le r)
    have hdeg2 : (Polynomial.X - Polynomial.C r).natDegree ≤ 1 :=
      Polynomial.natDegree_X_sub_C_le r
    rw [pow_succ, pow_succ, Polynomial.reflect_mul _ _ hdeg1 hdeg2, ih, reflect_one_X_sub_C]

/-- For any nonzero `r : K`, `E.denomPoly` factors as `(1 - C r * X) ^ m * G` where
`m = E.charPoly.rootMultiplicity r` and `G.eval r⁻¹ ≠ 0`. -/
theorem denomPoly_eq_one_sub_C_mul_X_pow_mul {K : Type*} [Field K]
    (E : LinearRecurrence K) {r : K} (hr : r ≠ 0) :
    ∃ G : K[X],
      E.denomPoly = (1 - Polynomial.C r * Polynomial.X) ^ E.charPoly.rootMultiplicity r * G ∧
      G.eval r⁻¹ ≠ 0 := by
  set m := E.charPoly.rootMultiplicity r
  obtain ⟨g, hchar, hndvd⟩ :=
    E.charPoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd E.charPoly_monic.ne_zero r
  have hg_eval : g.eval r ≠ 0 := fun hev ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr hev)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by simp [hg0] at hg_eval
  have hpow_monic : ((Polynomial.X - Polynomial.C r) ^ m).Monic :=
    (Polynomial.monic_X_sub_C r).pow m
  have hpow_deg : ((Polynomial.X - Polynomial.C r) ^ m).natDegree = m := by
    rw [(Polynomial.monic_X_sub_C r).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hchar_deg : E.order = m + g.natDegree := by
    rw [← natDegree_charPoly E, hchar,
      Polynomial.natDegree_mul hpow_monic.ne_zero hg_ne, hpow_deg]
  have hm_le : m ≤ E.order := by omega
  have hg_deg : g.natDegree = E.order - m := by omega
  let G : K[X] := Polynomial.reflect (E.order - m) g
  refine ⟨G, ?_, ?_⟩
  · rw [E.denomPoly_eq_reflect, show E.order = m + (E.order - m) from by omega, hchar,
      Polynomial.reflect_mul _ g (le_of_eq hpow_deg) (le_of_eq hg_deg), reflect_X_sub_C_pow]
  · let : Invertible r := invertibleOfNonzero hr
    have hev := Polynomial.eval₂_reflect_mul_pow
      (RingHom.id K) r (E.order - m) g (le_of_eq hg_deg)
    rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id] at hev
    intro hG0
    apply hg_eval
    rw [← hev, hG0, zero_mul]

/-- Evaluating the `k`-th Hasse derivative of `(X - C a) ^ k * F` at `a` recovers `F.eval a`. -/
theorem hasseDeriv_mul_X_sub_C_pow_eval {R : Type*} [CommRing R] (k : ℕ) (a : R) (F : R[X]) :
    (Polynomial.hasseDeriv k ((Polynomial.X - Polynomial.C a) ^ k * F)).eval a = F.eval a := by
  rw [← Polynomial.taylor_coeff, Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub,
    Polynomial.taylor_X, Polynomial.taylor_C, add_sub_cancel_right]
  have hc : (Polynomial.X ^ k * Polynomial.taylor a F).coeff (0 + k) =
      (Polynomial.taylor a F).coeff 0 :=
    Polynomial.coeff_X_pow_mul (Polynomial.taylor a F) k 0
  rw [zero_add] at hc
  rw [hc, Polynomial.taylor_coeff_zero]

end DenominatorFactorization

section NormalizationFactor

private lemma one_sub_C_mul_X_eq_C_neg_mul_X_sub_C_inv {K : Type*} [Field K] {r : K}
    (hr : r ≠ 0) :
    1 - Polynomial.C r * Polynomial.X =
      Polynomial.C (-r) * (Polynomial.X - Polynomial.C r⁻¹) := by
  rw [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hr]
  simp only [Polynomial.C_neg, map_one]
  ring

/-- If `r ≠ 0` is a characteristic root of multiplicity `m` and
`E.denomPoly = (1 - C r * X) ^ m * G`, then `G.eval r⁻¹ = N_r⁻¹`. -/
theorem denomPoly_factor_eval_inv_eq_normFactorN_inv {K : Type*} [Field K]
    (E : LinearRecurrence K) {r : K} (hr : r ≠ 0) (hroot : E.charPoly.IsRoot r) {G : K[X]}
    (hfac : E.denomPoly =
      (1 - Polynomial.C r * Polynomial.X) ^ E.charPoly.rootMultiplicity r * G) :
    G.eval r⁻¹ =
      (-1 : K) ^ (E.charPoly.rootMultiplicity r - 1) *
        ∑ ℓ ∈ Finset.Icc (E.charPoly.rootMultiplicity r) E.order,
          (Nat.choose ℓ (E.charPoly.rootMultiplicity r) : K) * paperCoeff E ℓ * (r⁻¹) ^ ℓ := by
  set m := E.charPoly.rootMultiplicity r
  have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos E.charPoly_monic.ne_zero).mpr hroot
  have h1m : 1 ≤ m := hm_pos
  have hlhs :
      (Polynomial.hasseDeriv m E.denomPoly).eval r⁻¹ =
        -∑ ℓ ∈ Finset.Icc m E.order,
          (Nat.choose ℓ m : K) * paperCoeff E ℓ * (r⁻¹) ^ (ℓ - m) := by
    rw [denomPoly_eq_one_sub_sum_paperCoeff, map_sub, Polynomial.hasseDeriv_apply_one m hm_pos,
      zero_sub, map_sum, Polynomial.eval_neg, Polynomial.eval_finsetSum, neg_inj]
    have hsub : Finset.Icc m E.order ⊆ Finset.Icc 1 E.order := by
      intro ℓ hℓ
      simp only [Finset.mem_Icc] at hℓ ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
    · intro ℓ hℓ hnot
      simp only [Finset.mem_Icc] at hℓ hnot
      have hlt : ℓ < m := by omega
      rw [Polynomial.hasseDeriv_monomial, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul,
        Polynomial.monomial_zero_right, Polynomial.eval_zero]
  have hrhs :
      (Polynomial.hasseDeriv m ((1 - Polynomial.C r * Polynomial.X) ^ m * G)).eval r⁻¹ =
        (-r) ^ m * G.eval r⁻¹ := by
    rw [one_sub_C_mul_X_eq_C_neg_mul_X_sub_C_inv hr, mul_pow, ← Polynomial.C_pow, mul_assoc,
      ← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, hasseDeriv_mul_X_sub_C_pow_eval]
  have heq : (-r) ^ m * G.eval r⁻¹ =
      -∑ ℓ ∈ Finset.Icc m E.order,
        (Nat.choose ℓ m : K) * paperCoeff E ℓ * (r⁻¹) ^ (ℓ - m) := by
    rw [← hrhs, ← hfac, hlhs]
  have hneg_r_inv : (-1 : K) ^ m * (r⁻¹) ^ m * (-r) ^ m = 1 := by
    rw [show (-r) ^ m = (-1 : K) ^ m * r ^ m by rw [← mul_pow, neg_one_mul]]
    calc (-1 : K) ^ m * (r⁻¹) ^ m * ((-1 : K) ^ m * r ^ m)
        = ((-1 : K) * (-1 : K)) ^ m * (r⁻¹ * r) ^ m := by rw [mul_pow, mul_pow]; ring
      _ = 1 := by rw [neg_mul_neg, one_mul, inv_mul_cancel₀ hr, one_pow, mul_one]
  have hmul := congrArg (((-1 : K) ^ m * (r⁻¹) ^ m) * ·) heq
  rw [← mul_assoc, hneg_r_inv, one_mul] at hmul
  rw [hmul, mul_neg, Finset.mul_sum]
  have hsign : -((-1 : K) ^ m) = (-1 : K) ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel h1m).symm, pow_succ]
    ring
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hℓm : m ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hpow : (r⁻¹) ^ m * (r⁻¹) ^ (ℓ - m) = (r⁻¹) ^ ℓ := by
    rw [← pow_add, Nat.add_sub_cancel' hℓm]
  calc -((-1 : K) ^ m * (r⁻¹) ^ m *
          ((Nat.choose ℓ m : K) * paperCoeff E ℓ * (r⁻¹) ^ (ℓ - m)))
      = (-((-1 : K) ^ m)) * ((Nat.choose ℓ m : K) * paperCoeff E ℓ *
          ((r⁻¹) ^ m * (r⁻¹) ^ (ℓ - m))) := by ring
    _ = (-1 : K) ^ (m - 1) * ((Nat.choose ℓ m : K) * paperCoeff E ℓ * (r⁻¹) ^ ℓ) := by
        rw [hsign, hpow]

/-- For every nonzero characteristic root `r` of `E`, the denominator sum in `normFactorN E r`
is nonzero. -/
theorem sum_choose_paperCoeff_ne_zero {K : Type*} [Field K]
    (E : LinearRecurrence K) {r : K} (hr : r ≠ 0) (hroot : E.charPoly.IsRoot r) :
    ∑ ℓ ∈ Finset.Icc (E.charPoly.rootMultiplicity r) E.order,
      (Nat.choose ℓ (E.charPoly.rootMultiplicity r) : K) * paperCoeff E ℓ * (r⁻¹) ^ ℓ ≠ 0 := by
  obtain ⟨G, hfac, hG⟩ := denomPoly_eq_one_sub_C_mul_X_pow_mul E hr
  rw [denomPoly_factor_eval_inv_eq_normFactorN_inv E hr hroot hfac] at hG
  exact right_ne_zero_of_mul hG

/-- `normFactorN E r * G.eval r⁻¹ = 1` whenever `r ≠ 0` is a characteristic root and
`E.denomPoly = (1 - C r * X) ^ m_r * G`. -/
theorem normFactorN_mul_denomPoly_factor_eval_inv {K : Type*} [Field K]
    (E : LinearRecurrence K) {r : K} (hr : r ≠ 0) (hroot : E.charPoly.IsRoot r) {G : K[X]}
    (hfac : E.denomPoly =
      (1 - Polynomial.C r * Polynomial.X) ^ E.charPoly.rootMultiplicity r * G) :
    normFactorN E r * G.eval r⁻¹ = 1 := by
  have hsum_ne := sum_choose_paperCoeff_ne_zero E hr hroot
  rw [normFactorN_def, denomPoly_factor_eval_inv_eq_normFactorN_inv E hr hroot hfac]
  set m := E.charPoly.rootMultiplicity r
  set S := ∑ ℓ ∈ Finset.Icc m E.order, (Nat.choose ℓ m : K) * paperCoeff E ℓ * (r⁻¹) ^ ℓ
  have hsign : (-1 : K) ^ (m - 1) * (-1 : K) ^ (m - 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc ((-1 : K) ^ (m - 1) * S⁻¹) * ((-1 : K) ^ (m - 1) * S)
      = ((-1 : K) ^ (m - 1) * (-1 : K) ^ (m - 1)) * (S⁻¹ * S) := by ring
    _ = 1 := by rw [hsign, inv_mul_cancel₀ hsum_ne, mul_one]

end NormalizationFactor

section GeneratingFunctionAndRecurrence

private lemma rescale_coe_poly {R : Type*} [CommRing R] (a : R) (P : R[X]) :
    PowerSeries.rescale a (P : R⟦X⟧) =
      ((P.comp (Polynomial.C a * Polynomial.X) : R[X]) : R⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.coe_add, map_add, Polynomial.add_comp, hp, hq]
  | monomial n c =>
    ext m
    simp only [Polynomial.coe_monomial, PowerSeries.coeff_rescale, PowerSeries.coeff_monomial,
      Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_coe, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      ring
    · simp

private lemma rescale_one_sub_X_pow {R : Type*} [CommRing R] (a : R) (d : ℕ) :
    PowerSeries.rescale a (((1 - Polynomial.X : R[X]) ^ d : R[X]) : R⟦X⟧) =
      (((1 - Polynomial.C a * Polynomial.X : R[X]) ^ d : R[X]) : R⟦X⟧) := by
  rw [rescale_coe_poly, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp,
    Polynomial.X_comp]

private lemma one_sub_C_mul_X_pow_mul_mk_pow_is_poly {K : Type*} [Field K] {r : K} (hr : r ≠ 0)
    (d : ℕ) :
    ∃ Q : K[X],
      ((1 - Polynomial.C r * Polynomial.X : K[X]) ^ (d + 1) : K⟦X⟧) *
        PowerSeries.mk (fun n : ℕ ↦ (n : K) ^ d * r ^ n) = (Q : K⟦X⟧) ∧
      Q.eval r⁻¹ = (d.factorial : K) := by
  obtain ⟨Q₀, _, hQ₀_eq, hQ₀_eval⟩ := one_sub_X_pow_mul_mk_pow_is_poly (R := K) d
  let Q : K[X] := Q₀.comp (Polynomial.C r * Polynomial.X)
  refine ⟨Q, ?_, ?_⟩
  · have hres := congrArg (PowerSeries.rescale r) hQ₀_eq
    have hmk : PowerSeries.rescale r (PowerSeries.mk (fun n : ℕ ↦ (n : K) ^ d)) =
        PowerSeries.mk (fun n : ℕ ↦ (n : K) ^ d * r ^ n) := by
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_comm]
    rw [map_mul, ← Polynomial.coe_pow, rescale_one_sub_X_pow, hmk, rescale_coe_poly] at hres
    simpa [Q, Polynomial.coe_pow] using hres
  · simp only [Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      mul_inv_cancel₀ hr, hQ₀_eval]

private noncomputable def paperGFNumFirst {R : Type*} [CommRing R]
    (E : LinearRecurrence R) (c : ℕ → R) : R[X] :=
  ∑ k ∈ Finset.range E.order, Polynomial.C (c k) *
    ∑ ℓ ∈ Finset.Icc (E.order - k) E.order, Polynomial.monomial (k + ℓ) (paperCoeff E ℓ)

private noncomputable def paperGFNumSecond {R : Type*} [CommRing R]
    (E : LinearRecurrence R) (c : ℕ → R) : R[X] :=
  ∑ k ∈ Finset.range E.order, Polynomial.monomial k (c k)

private lemma paperGFNum_eq_split {R : Type*} [CommRing R] (E : LinearRecurrence R) (c : ℕ → R) :
    paperGFNum E c = paperGFNumFirst E c + E.denomPoly * paperGFNumSecond E c := by
  rw [paperGFNum_def]
  rfl

private lemma hasseDeriv_paperGFNumFirst_eval_inv {K : Type*} [Field K]
    (E : LinearRecurrence K) (u : ℕ → K) {r : K} (hr : r ≠ 0) {h : ℕ} (hh : h ≤ E.order) :
    (Polynomial.hasseDeriv h (paperGFNumFirst E u)).eval r⁻¹ =
      r ^ h * ∑ k ∈ Finset.range E.order, u k * rootCoeffS E r k h := by
  rw [paperGFNumFirst, map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < E.order := Finset.mem_range.mp hk
  rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C, map_sum, Polynomial.eval_finsetSum, rootCoeffS_eq_sum_Icc r hk_lt h]
  have hinner :
      (∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
        (Polynomial.hasseDeriv h (Polynomial.monomial (k + ℓ) (paperCoeff E ℓ))).eval r⁻¹) =
      r ^ h * ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
        (Nat.choose (k + ℓ) h : K) * paperCoeff E ℓ * (r⁻¹) ^ (k + ℓ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_mem := Finset.mem_Icc.mp hℓ
    have hh_le : h ≤ k + ℓ := by omega
    rw [Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial]
    have hpow : r ^ h * (r⁻¹) ^ (k + ℓ) = (r⁻¹) ^ (k + ℓ - h) := by
      calc r ^ h * (r⁻¹) ^ (k + ℓ)
          = r ^ h * (r⁻¹) ^ (h + (k + ℓ - h)) := by rw [Nat.add_sub_cancel' hh_le]
        _ = (r * r⁻¹) ^ h * (r⁻¹) ^ (k + ℓ - h) := by rw [pow_add, mul_pow]; ring
        _ = (r⁻¹) ^ (k + ℓ - h) := by rw [mul_inv_cancel₀ hr, one_pow, one_mul]
    calc (Nat.choose (k + ℓ) h : K) * paperCoeff E ℓ * (r⁻¹) ^ (k + ℓ - h)
        = (Nat.choose (k + ℓ) h : K) * paperCoeff E ℓ * (r ^ h * (r⁻¹) ^ (k + ℓ)) := by rw [hpow]
      _ = r ^ h * ((Nat.choose (k + ℓ) h : K) * paperCoeff E ℓ * (r⁻¹) ^ (k + ℓ)) := by ring
  rw [hinner]
  ring

private lemma degree_lt_natDegree_of_degree_lt {K : Type*} [Field K] {p : K[X]} {m : ℕ}
    (hm : 0 < m) (hdeg : p.degree < m) : p.natDegree < m := by
  by_cases hp : p = 0
  · simp [hp, hm]
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hdeg

private lemma eval_eq_sum_Icc_coeff {K : Type*} [Field K] {p : K[X]} {m : ℕ} (hm : 0 < m)
    (hdeg : p.degree < m) (x : K) :
    p.eval x = ∑ v ∈ Finset.Icc 1 m, p.coeff (m - v) * x ^ (m - v) := by
  rw [p.eval_eq_sum_range' (degree_lt_natDegree_of_degree_lt hm hdeg)]
  refine Finset.sum_bij (fun d _ ↦ m - d) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    simp only [Finset.mem_Icc]
    omega
  · intro d₁ hd₁ d₂ hd₂ heq
    have h₁ := Finset.mem_range.mp hd₁
    have h₂ := Finset.mem_range.mp hd₂
    omega
  · intro v hv
    have hv' := Finset.mem_Icc.mp hv
    refine ⟨m - v, Finset.mem_range.mpr (by omega), by omega⟩
  · intro d hd
    have hd' := Finset.mem_range.mp hd
    rw [Nat.sub_sub_self hd'.le]

/-- For any sequence `c` over a characteristic-zero field `K` agreeing for
`n ≥ m₀ = E.charPoly.rootMultiplicity 0` with a generalized Binet expansion
`∑ R ∈ roots.erase 0, (P R).eval n * R ^ n` (`deg(P R) < m_R`), each polynomial coefficient
`(P r).coeff (m_r - i)` (`r ≠ 0` characteristic root, `1 ≤ i ≤ m_r`) equals
`closedKappa E c r i`. -/
theorem coeff_eval_mul_pow_recurrence {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : LinearRecurrence K) (c : ℕ → K) (P : K → K[X])
    (hPdeg : ∀ R ∈ E.charPoly.roots, R ≠ 0 → (P R).degree < E.charPoly.rootMultiplicity R)
    (hPeq : ∀ n, E.charPoly.rootMultiplicity 0 ≤ n →
      c n = ∑ R ∈ E.charPoly.roots.toFinset.erase 0, (P R).eval (n : K) * R ^ n)
    {r : K} (hr_mem : r ∈ E.charPoly.roots.toFinset.erase 0)
    {i : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ E.charPoly.rootMultiplicity r) :
    (P r).coeff (E.charPoly.rootMultiplicity r - i) = closedKappa E c r i := by
  set S₀ := E.charPoly.roots.toFinset.erase 0
  set m := E.charPoly.rootMultiplicity r
  have hr_ne0 : r ≠ 0 := (Finset.mem_erase.mp hr_mem).1
  have hr_roots : r ∈ E.charPoly.roots := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hr_mem).2
  have hr_root : E.charPoly.IsRoot r :=
    (Polynomial.mem_roots E.charPoly_monic.ne_zero).mp hr_roots
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (hi₁.trans hi₂)
  have hm_le_order : m ≤ E.order := rootMultiplicity_le_order E r
  obtain ⟨G, hG_fac, _⟩ := denomPoly_eq_one_sub_C_mul_X_pow_mul E hr_ne0
  have hNG : normFactorN E r * G.eval r⁻¹ = 1 :=
    normFactorN_mul_denomPoly_factor_eval_inv E hr_ne0 hr_root hG_fac
  change E.denomPoly = (1 - Polynomial.C r * Polynomial.X) ^ m * G at hG_fac
  let c_nz : ℕ → K := fun n ↦ ∑ R ∈ S₀, (P R).eval (n : K) * R ^ n
  have hcnz_mul (k h : ℕ) : c_nz k * rootCoeffS E r k h = c k * rootCoeffS E r k h := by
    by_cases hk : E.charPoly.rootMultiplicity 0 ≤ k
    · rw [hPeq k hk]
    · rw [rootCoeffS_eq_zero_of_lt_rootMultiplicity_zero E r k h (not_le.mp hk), mul_zero,
        mul_zero]
  let κ' : ℕ → K := fun v ↦ (P r).coeff (m - v)
  have hPr_eval (n : ℕ) :
      (P r).eval (n : K) = ∑ v ∈ Finset.Icc 1 m, κ' v * (n : K) ^ (m - v) :=
    eval_eq_sum_Icc_coeff hm_pos (hPdeg r hr_roots hr_ne0) (n : K)
  have hκ'_rec : ∀ j : ℕ, 1 ≤ j → j ≤ m → κ' j = closedKappaRec E c r j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj₁ hj₂
      let u' : ℕ → K := fun n ↦
        c_nz n - ∑ R ∈ S₀.erase r, (P R).eval (n : K) * R ^ n -
          ∑ v ∈ Finset.Ico 1 j, κ' v * (n : K) ^ (m - v) * r ^ n
      have hu'_eq (n : ℕ) :
          u' n = ∑ v ∈ Finset.Icc j m, κ' v * (n : K) ^ (m - v) * r ^ n := by
        have hcnz_split : c_nz n = (P r).eval (n : K) * r ^ n +
            ∑ R ∈ S₀.erase r, (P R).eval (n : K) * R ^ n := by
          simpa only [c_nz] using (Finset.add_sum_erase S₀
            (fun R ↦ (P R).eval (n : K) * R ^ n) hr_mem).symm
        have hPr_mul : (P r).eval (n : K) * r ^ n =
            ∑ v ∈ Finset.Icc 1 m, κ' v * (n : K) ^ (m - v) * r ^ n := by
          rw [hPr_eval n, Finset.sum_mul]
        have hIcc_split : Finset.Icc 1 m = Finset.Ico 1 j ∪ Finset.Icc j m := by
          ext v
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.Ico 1 j) (Finset.Icc j m) :=
          Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
            simp only [Finset.mem_Ico, Finset.mem_Icc] at hv1 hv2
            omega
        rw [show u' n = c_nz n - ∑ R ∈ S₀.erase r, (P R).eval (n : K) * R ^ n -
            ∑ v ∈ Finset.Ico 1 j, κ' v * (n : K) ^ (m - v) * r ^ n from rfl,
          hcnz_split, add_sub_cancel_right, hPr_mul, hIcc_split,
          Finset.sum_union hdisj, add_sub_cancel_left]
      have hu'_sol : E.IsSolution u' := by
        let P_tail : K[X] := ∑ v ∈ Finset.Icc j m, Polynomial.C (κ' v) * Polynomial.X ^ (m - v)
        have hP_tail_nat : P_tail.natDegree ≤ m - 1 := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun v hv ↦ ?_
          have hv' := Finset.mem_Icc.mp hv
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        have hP_tail_deg : P_tail.degree < m :=
          Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
        have hu'_tail : u' = fun n : ℕ ↦ P_tail.eval (n : K) * r ^ n := by
          ext n
          rw [hu'_eq n, Polynomial.eval_finsetSum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X]
        rw [hu'_tail]
        exact E.isSolution_eval_mul_pow hP_tail_deg
      have hpoly_d (d : ℕ) := one_sub_C_mul_X_pow_mul_mk_pow_is_poly hr_ne0 d
      choose Qd hQd_eq hQd_eval using hpoly_d
      let H : K[X] := ∑ v ∈ Finset.Icc j m,
        Polynomial.C (κ' v) * (1 - Polynomial.C r * Polynomial.X) ^ (v - j) * Qd (m - v)
      have hH_ps :
          ((1 - Polynomial.C r * Polynomial.X : K[X]) ^ (m - j + 1) : K⟦X⟧) *
            PowerSeries.mk u' = (H : K⟦X⟧) := by
        have hmk_u' : PowerSeries.mk u' = ∑ v ∈ Finset.Icc j m, PowerSeries.C (κ' v) *
            PowerSeries.mk (fun n : ℕ ↦ (n : K) ^ (m - v) * r ^ n) := by
          ext n
          rw [PowerSeries.coeff_mk, hu'_eq n, map_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_assoc]
        rw [hmk_u', Finset.mul_sum]
        simp only [H, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv' := Finset.mem_Icc.mp hv
        have hexp : m - j + 1 = (v - j) + ((m - v) + 1) := by omega
        simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul,
          Polynomial.coe_C, Polynomial.coe_pow]
        calc (((1 - Polynomial.C r * Polynomial.X : K[X]) : K⟦X⟧) ^ (m - j + 1)) *
              (PowerSeries.C (κ' v) *
                PowerSeries.mk (fun n : ℕ ↦ (n : K) ^ (m - v) * r ^ n))
            = PowerSeries.C (κ' v) *
                (((1 - Polynomial.C r * Polynomial.X : K[X]) : K⟦X⟧) ^ (v - j)) *
                (((1 - Polynomial.C r * Polynomial.X : K[X]) ^ (m - v + 1) : K⟦X⟧) *
                  PowerSeries.mk (fun n : ℕ ↦ (n : K) ^ (m - v) * r ^ n)) := by
              rw [hexp, pow_add, ← Polynomial.coe_pow]
              ring
          _ = PowerSeries.C (κ' v) *
                (((1 - Polynomial.C r * Polynomial.X : K[X]) : K⟦X⟧) ^ (v - j)) *
                (Qd (m - v) : K⟦X⟧) := by
              rw [hQd_eq (m - v)]
      have hH_eval : H.eval r⁻¹ = κ' j * ((m - j).factorial : K) := by
        simp only [H, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
          mul_inv_cancel₀ hr_ne0, sub_self, hQd_eval]
        rw [Finset.sum_eq_single j]
        · simp only [Nat.sub_self, pow_zero, mul_one]
        · intro v hv hvne
          have hv' := Finset.mem_Icc.mp hv
          have hpos' : v - j ≠ 0 := by omega
          rw [zero_pow hpos', mul_zero, zero_mul]
        · intro hnot
          exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hj₂⟩)).elim
      have hGF_ps := denomPoly_mul_mk_eq_paperGFNum E hu'_sol
      have hfactor_ps :
          ((paperGFNum E u' : K[X]) : K⟦X⟧) =
            (((1 - Polynomial.C r * Polynomial.X) ^ (j - 1) * (G * H) : K[X]) : K⟦X⟧) := by
        have hm_split : m = (j - 1) + (m - j + 1) := by omega
        rw [← hGF_ps, hG_fac]
        conv_lhs => rw [hm_split, pow_add]
        simp only [Polynomial.coe_mul, Polynomial.coe_pow]
        calc (((1 - Polynomial.C r * Polynomial.X : K[X]) : K⟦X⟧) ^ (j - 1)) *
              (((1 - Polynomial.C r * Polynomial.X : K[X]) : K⟦X⟧) ^ (m - j + 1)) *
              (G : K⟦X⟧) * PowerSeries.mk u'
            = (((1 - Polynomial.C r * Polynomial.X : K[X]) : K⟦X⟧) ^ (j - 1)) *
                ((G : K⟦X⟧) *
                  ((((1 - Polynomial.C r * Polynomial.X : K[X]) ^ (m - j + 1) : K⟦X⟧) *
                    PowerSeries.mk u'))) := by ring
          _ = (((1 - Polynomial.C r * Polynomial.X : K[X]) : K⟦X⟧) ^ (j - 1)) *
                ((G : K⟦X⟧) * (H : K⟦X⟧)) := by rw [hH_ps]
      have hpoly_eq : paperGFNumFirst E u' = (1 - Polynomial.C r * Polynomial.X) ^ (j - 1) *
          (G * H - (1 - Polynomial.C r * Polynomial.X) ^ (m - j + 1) * G *
            paperGFNumSecond E u') := by
        have h1 : paperGFNum E u' = (1 - Polynomial.C r * Polynomial.X) ^ (j - 1) * (G * H) :=
          Polynomial.coe_injective K hfactor_ps
        rw [paperGFNum_eq_split] at h1
        have hm_split : m = (j - 1) + (m - j + 1) := by omega
        have hE' : E.denomPoly = (1 - Polynomial.C r * Polynomial.X) ^ (j - 1) *
            ((1 - Polynomial.C r * Polynomial.X) ^ (m - j + 1) * G) := by
          conv_lhs => rw [hG_fac, hm_split, pow_add, mul_assoc]
        rw [hE'] at h1
        calc paperGFNumFirst E u'
            = (paperGFNumFirst E u' +
                (1 - Polynomial.C r * Polynomial.X) ^ (j - 1) *
                  ((1 - Polynomial.C r * Polynomial.X) ^ (m - j + 1) * G) *
                  paperGFNumSecond E u') -
                (1 - Polynomial.C r * Polynomial.X) ^ (j - 1) *
                  ((1 - Polynomial.C r * Polynomial.X) ^ (m - j + 1) * G *
                    paperGFNumSecond E u') := by ring
          _ = (1 - Polynomial.C r * Polynomial.X) ^ (j - 1) * (G * H) -
                (1 - Polynomial.C r * Polynomial.X) ^ (j - 1) *
                  ((1 - Polynomial.C r * Polynomial.X) ^ (m - j + 1) * G *
                    paperGFNumSecond E u') := by rw [h1]
          _ = _ := by rw [mul_sub]
      have hlhs_eval :
          (Polynomial.hasseDeriv (j - 1) (paperGFNumFirst E u')).eval r⁻¹ =
            r ^ (j - 1) * ∑ k ∈ Finset.range E.order, u' k * rootCoeffS E r k (j - 1) :=
        hasseDeriv_paperGFNumFirst_eval_inv E u' hr_ne0 (by omega)
      have hrhs_eval :
          (Polynomial.hasseDeriv (j - 1) ((1 - Polynomial.C r * Polynomial.X) ^ (j - 1) *
            (G * H - (1 - Polynomial.C r * Polynomial.X) ^ (m - j + 1) * G *
              paperGFNumSecond E u'))).eval r⁻¹ =
            (-r) ^ (j - 1) * (G.eval r⁻¹ * (κ' j * ((m - j).factorial : K))) := by
        rw [one_sub_C_mul_X_eq_C_neg_mul_X_sub_C_inv hr_ne0, mul_pow, ← Polynomial.C_pow,
          mul_assoc, ← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul,
          Polynomial.eval_mul, Polynomial.eval_C, hasseDeriv_mul_X_sub_C_pow_eval]
        congr 1
        have hm_j_ne0 : m - j + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, sub_self, mul_zero,
          zero_pow hm_j_ne0, zero_mul, sub_zero, hH_eval]
      have heval_eq :
          r ^ (j - 1) * ∑ k ∈ Finset.range E.order, u' k * rootCoeffS E r k (j - 1) =
            (-r) ^ (j - 1) * (G.eval r⁻¹ * (κ' j * ((m - j).factorial : K))) := by
        rw [← hlhs_eval, hpoly_eq, hrhs_eval]
      have hcancel :
          ∑ k ∈ Finset.range E.order, u' k * rootCoeffS E r k (j - 1) =
            (-1 : K) ^ (j - 1) * (G.eval r⁻¹ * (κ' j * ((m - j).factorial : K))) := by
        apply mul_left_cancel₀ (pow_ne_zero (j - 1) hr_ne0)
        rw [heval_eq, show (-r) ^ (j - 1) = (-1 : K) ^ (j - 1) * r ^ (j - 1) by
          rw [← mul_pow, neg_one_mul]]
        ring
      have hzero_cross :
          ∑ k ∈ Finset.range E.order,
            (∑ R ∈ S₀.erase r, (P R).eval (k : K) * R ^ k) * rootCoeffS E r k (j - 1) = 0 := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun R hR ↦ ?_
        have hRr : R ≠ r := (Finset.mem_erase.mp hR).1
        have hR_mem : R ∈ S₀ := (Finset.mem_erase.mp hR).2
        have hR0 : R ≠ 0 := (Finset.mem_erase.mp hR_mem).1
        have hR_roots : R ∈ E.charPoly.roots :=
          Multiset.mem_toFinset.mp (Finset.mem_erase.mp hR_mem).2
        have hR_root : E.charPoly.IsRoot R :=
          (Polynomial.mem_roots E.charPoly_monic.ne_zero).mp hR_roots
        have hmR_pos : 0 < E.charPoly.rootMultiplicity R :=
          (Polynomial.rootMultiplicity_pos E.charPoly_monic.ne_zero).mpr hR_root
        have hPR_natdeg : (P R).natDegree < E.charPoly.rootMultiplicity R :=
          degree_lt_natDegree_of_degree_lt hmR_pos (hPdeg R hR_roots hR0)
        have hexpand (k : ℕ) : (P R).eval (k : K) * R ^ k * rootCoeffS E r k (j - 1) =
            ∑ d ∈ Finset.range (E.charPoly.rootMultiplicity R),
              (P R).coeff d * ((k : K) ^ d * R ^ k * rootCoeffS E r k (j - 1)) := by
          rw [(P R).eval_eq_sum_range' hPR_natdeg, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ by ring
        simp_rw [hexpand]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd_lt : d < E.charPoly.rootMultiplicity R := Finset.mem_range.mp hd
        rw [← Finset.mul_sum, zeroing_lemma E hR0 hr_ne0 hRr hR_root hr_root
          (by omega) (by omega), mul_zero]
      have hsum_u' :
          ∑ k ∈ Finset.range E.order, u' k * rootCoeffS E r k (j - 1) =
            ∑ k ∈ Finset.range E.order,
              (c k - ∑ v ∈ Finset.Ico 1 j, closedKappaRec E c r v * (k : K) ^ (m - v) * r ^ k) *
                rootCoeffS E r k (j - 1) := by
        have h1 :
            ∑ k ∈ Finset.range E.order, u' k * rootCoeffS E r k (j - 1) =
              (∑ k ∈ Finset.range E.order, c_nz k * rootCoeffS E r k (j - 1)) -
                (∑ k ∈ Finset.range E.order,
                  (∑ R ∈ S₀.erase r, (P R).eval (k : K) * R ^ k) * rootCoeffS E r k (j - 1)) -
                (∑ k ∈ Finset.range E.order,
                  (∑ v ∈ Finset.Ico 1 j, κ' v * (k : K) ^ (m - v) * r ^ k) *
                    rootCoeffS E r k (j - 1)) := by
          simp_rw [u', sub_mul, Finset.sum_sub_distrib]
        rw [h1, hzero_cross, sub_zero, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [sub_mul]
        rw [hcnz_mul k (j - 1)]
        congr 2
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv' := Finset.mem_Ico.mp hv
        rw [ih v hv'.2 hv'.1 (by omega)]
      have hfac_ne : ((m - j).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
      have hj_succ : j = (j - 1) + 1 := (Nat.sub_add_cancel hj₁).symm
      have hrec_lhs :
          ((-1 : K) ^ (j - 1) * normFactorN E r / ((m - j).factorial : K)) *
            ∑ k ∈ Finset.range E.order, u' k * rootCoeffS E r k (j - 1) =
            closedKappaRec E c r j := by
        rw [hsum_u']
        conv_rhs => rw [hj_succ, closedKappaRec_succ]
        rw [show m - ((j - 1) + 1) = m - j from by rw [← hj_succ],
          show Finset.Ico 1 ((j - 1) + 1) = Finset.Ico 1 j from by rw [← hj_succ]]
      have hrec_rhs :
          ((-1 : K) ^ (j - 1) * normFactorN E r / ((m - j).factorial : K)) *
            ((-1 : K) ^ (j - 1) * (G.eval r⁻¹ * (κ' j * ((m - j).factorial : K)))) =
            κ' j := by
        have hsign2 : (-1 : K) ^ (j - 1) * (-1 : K) ^ (j - 1) = 1 := by
          rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
        calc ((-1 : K) ^ (j - 1) * normFactorN E r / ((m - j).factorial : K)) *
              ((-1 : K) ^ (j - 1) * (G.eval r⁻¹ * (κ' j * ((m - j).factorial : K))))
            = ((-1 : K) ^ (j - 1) * (-1 : K) ^ (j - 1)) * (normFactorN E r * G.eval r⁻¹) *
                (((m - j).factorial : K) / ((m - j).factorial : K)) * κ' j := by ring
          _ = 1 * 1 * 1 * κ' j := by rw [hsign2, hNG, div_self hfac_ne]
          _ = κ' j := by ring
      rw [← hrec_rhs, ← hcancel, hrec_lhs]
  exact (hκ'_rec i hi₁ hi₂).trans (closedKappa_eq_closedKappaRec E c r hi₁ hi₂).symm

end GeneratingFunctionAndRecurrence

end Papers.arxiv_2408_12660
