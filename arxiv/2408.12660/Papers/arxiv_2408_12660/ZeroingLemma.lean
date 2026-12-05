module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Bruce Fang, Pico Gilman, Raul
   Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang, "A
   closed formula for linear recurrences with constant coefficients", arXiv:2408.12660v2,
   https://arxiv.org/abs/2408.12660v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12660.Defs
public import Mathlib.Data.Complex.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# The Zeroing Lemma for Distinct Characteristic Roots

This module formalizes `Lemma \ref{zeroing_lemma}` from the paper over an arbitrary field `K`
under standard Lean axioms. For any linear recurrence `E : LinearRecurrence K` and distinct
nonzero roots `r₁ ≠ r₂` of `E.charPoly` with exponents `M₁ ≤ m_{r₁} - 1` and `M₂ ≤ m_{r₂} - 1`,
the cross-term sum `∑ k < E.order, k^{M₁} r₁^k s_{r₂, k, M₂}` vanishes.

Following the paper's generating-function argument, we establish polynomial-rationality lemmas in
`R⟦X⟧` for power sequences `n ↦ n ^ d`, polynomial evaluations `n ↦ P.eval n`, and shifted
binomial coefficients `k ↦ choose (j + k) M`, introduce the auxiliary sequence `zeroingAuxSeq`
(`b_ℓ`), show `((1 - C r₁⁻¹ * X)^(M₁ + 1) * (1 - C r₂⁻¹ * X)^(M₂ + 1)) * mk b` is a polynomial
of degree at most `M₁ + M₂ + 1`, divide it into `E.charPoly`, extract the `X ^ E.order`
coefficient, and reindex the finite double sum.

## Main declarations

* `Papers.«arxiv-2408.12660».one_sub_X_pow_mul_mk_pow_is_poly`: rationality of `∑ n^d X^n`.
* `Papers.«arxiv-2408.12660».one_sub_X_pow_mul_mk_poly_eval_is_poly`: rationality of `∑ P(n) X^n`.
* `Papers.«arxiv-2408.12660».one_sub_X_pow_mul_mk_choose_is_poly`: rationality of
  `∑ choose (j + k) M X^k`.
* `Papers.«arxiv-2408.12660».one_sub_inv_mul_X_pow_dvd_charPoly`: divisibility of `E.charPoly`
  by `(1 - C r⁻¹ * X) ^ M`.
* `Papers.«arxiv-2408.12660».zeroingAuxSeq`: the auxiliary sequence `b_ℓ`.
* `Papers.«arxiv-2408.12660».zeroing_lemma`: `Lemma \ref{zeroing_lemma}` over an arbitrary field.
* `Papers.«arxiv-2408.12660».zeroing_lemma_complex`: specialization over `ℂ`.

## Source correspondence

* `zeroing_lemma`: `Papers.«arxiv-2408.12660».zeroing_lemma`, `zeroing_lemma_complex`
-/

public section

open Finset Polynomial
open scoped PowerSeries

namespace Papers.arxiv_2408_12660

section PolynomialPowerSeries

private lemma natDegree_one_sub_C_mul_X_le {R : Type*} [Ring R] (a : R) :
    (1 - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)

private lemma natDegree_one_sub_C_mul_X_pow_le {R : Type*} [Ring R] (a : R) (k : ℕ) :
    ((1 - Polynomial.C a * Polynomial.X) ^ k).natDegree ≤ k :=
  natDegree_pow_le.trans <| by
    simpa [mul_one] using Nat.mul_le_mul_left k (natDegree_one_sub_C_mul_X_le a)

private lemma natDegree_one_sub_X_pow_le {R : Type*} [Ring R] (k : ℕ) :
    ((1 - Polynomial.X : R[X]) ^ k).natDegree ≤ k := by
  simpa using natDegree_one_sub_C_mul_X_pow_le (1 : R) k

private lemma coe_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    ((∑ i ∈ s, f i : R[X]) : R⟦X⟧) = ∑ i ∈ s, (f i : R⟦X⟧) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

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

/-- Over any commutative ring `R`, `(1 - X) ^ (d + 1) * ∑_{n ≥ 0} n ^ d X ^ n` is a polynomial
of natural degree at most `d` whose evaluation at `1` equals `d!`. -/
theorem one_sub_X_pow_mul_mk_pow_is_poly {R : Type*} [CommRing R] (d : ℕ) :
    ∃ Q : R[X], Q.natDegree ≤ d ∧
      ((1 - Polynomial.X : R[X]) ^ (d + 1) : R⟦X⟧) *
        PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ d) = (Q : R⟦X⟧) ∧
      Q.eval 1 = (d.factorial : R) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      refine ⟨1, by simp, ?_, by simp⟩
      have hmk : PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ 0) = PowerSeries.mk (1 : ℕ → R) := by
        ext n
        simp
      rw [pow_one, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, hmk, mul_comm,
        PowerSeries.mk_one_mul_one_sub_eq_one]
    | succ d =>
      have hstep (m : ℕ) (hm : m < d + 1) :
          ∃ Qm : R[X], Qm.natDegree ≤ m ∧
            ((1 - Polynomial.X : R[X]) ^ (m + 1) : R⟦X⟧) *
              PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m) = (Qm : R⟦X⟧) ∧
            Qm.eval 1 = (m.factorial : R) := ih m hm
      choose Qm hQm_deg hQm_eq hQm_eval using hstep
      have hdiff :
          ((1 - Polynomial.X : R[X]) : R⟦X⟧) *
              PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ (d + 1)) =
            PowerSeries.X *
              ∑ m ∈ Finset.range (d + 1),
                (Nat.choose (d + 1) m : R) • PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m) := by
        rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul]
        ext n
        cases n with
        | zero =>
          simp only [map_sub, PowerSeries.coeff_mk, Nat.cast_zero, zero_pow (Nat.succ_ne_zero d),
            PowerSeries.coeff_zero_X_mul, sub_self]
        | succ n =>
          rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, map_sum]
          have hbin : ((n + 1 : ℕ) : R) ^ (d + 1) =
              ∑ m ∈ Finset.range (d + 2), (Nat.choose (d + 1) m : R) * (n : R) ^ m := by
            rw [Nat.cast_add, Nat.cast_one, add_pow]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [one_pow, mul_one, mul_comm]
          rw [hbin, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
            add_sub_cancel_right]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]
      let Rterm : ℕ → R[X] := fun m ↦
        if hm : m < d + 1 then
          Polynomial.C (Nat.choose (d + 1) m : R) *
            ((1 - Polynomial.X : R[X]) ^ (d - m) * Qm m hm)
        else 0
      have hQ_eq (m : ℕ) (hm : m ∈ Finset.range (d + 1)) :
          ((1 - Polynomial.X : R[X]) ^ (d + 1) : R⟦X⟧) *
              ((Nat.choose (d + 1) m : R) • PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m)) =
            (Rterm m : R⟦X⟧) := by
        have hm' : m < d + 1 := Finset.mem_range.mp hm
        have hpow : d + 1 = (d - m) + (m + 1) := by omega
        simp only [Rterm, dite_eq_left hm', Polynomial.coe_mul, Polynomial.coe_C,
          Polynomial.coe_pow]
        calc ((1 - Polynomial.X : R[X]) : R⟦X⟧) ^ (d + 1) *
              ((Nat.choose (d + 1) m : R) • PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m))
            = PowerSeries.C (Nat.choose (d + 1) m : R) *
                ((((1 - Polynomial.X : R[X]) : R⟦X⟧) ^ (d - m)) *
                  (((1 - Polynomial.X : R[X]) ^ (m + 1) : R⟦X⟧) *
                    PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m))) := by
              rw [hpow, pow_add, PowerSeries.smul_eq_C_mul]
              ring
          _ = PowerSeries.C (Nat.choose (d + 1) m : R) *
                ((((1 - Polynomial.X : R[X]) : R⟦X⟧) ^ (d - m)) * (Qm m hm' : R⟦X⟧)) := by
              rw [hQm_eq m hm']
      let Q : R[X] := Polynomial.X * ∑ m ∈ Finset.range (d + 1), Rterm m
      refine ⟨Q, ?_, ?_, ?_⟩
      · have hsum_deg : (∑ m ∈ Finset.range (d + 1), Rterm m).natDegree ≤ d := by
          refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
          have hm' : m < d + 1 := Finset.mem_range.mp hm
          simp only [Rterm, dite_eq_left hm']
          refine natDegree_mul_le.trans ?_
          rw [natDegree_C, zero_add]
          have hpow_deg := natDegree_one_sub_X_pow_le (R := R) (d - m)
          have hqm_deg := hQm_deg m hm'
          exact natDegree_mul_le.trans (by omega)
        exact natDegree_mul_le.trans (by have hX := natDegree_X_le (R := R); omega)
      · calc ((1 - Polynomial.X : R[X]) ^ (d + 2) : R⟦X⟧) *
              PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ (d + 1))
            = ((1 - Polynomial.X : R[X]) ^ (d + 1) : R⟦X⟧) *
                (((1 - Polynomial.X : R[X]) : R⟦X⟧) *
                  PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ (d + 1))) := by
              rw [pow_succ, mul_assoc]
          _ = PowerSeries.X *
                ∑ m ∈ Finset.range (d + 1),
                  ((1 - Polynomial.X : R[X]) ^ (d + 1) : R⟦X⟧) *
                    ((Nat.choose (d + 1) m : R) • PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m)) := by
              rw [hdiff, mul_left_comm, Finset.mul_sum]
          _ = PowerSeries.X * ∑ m ∈ Finset.range (d + 1), (Rterm m : R⟦X⟧) := by
              congr 1
              exact Finset.sum_congr rfl fun m hm ↦ hQ_eq m hm
          _ = (Q : R⟦X⟧) := by
              simp only [Q, Polynomial.coe_mul, Polynomial.coe_X, coe_sum]
      · simp only [Q, eval_mul, eval_X, one_mul, Polynomial.eval_finsetSum]
        rw [Finset.sum_eq_single d]
        · have hd' : d < d + 1 := Nat.lt_succ_self d
          simp only [Rterm, dite_eq_left hd', eval_mul, eval_C, Nat.sub_self, pow_zero,
            one_mul, hQm_eval d hd', Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul]
        · intro m hm hmd
          have hm' : m < d + 1 := Finset.mem_range.mp hm
          have hpos : d - m ≠ 0 := by omega
          simp only [Rterm, dite_eq_left hm', eval_mul, eval_C, eval_pow, eval_sub, eval_one,
            eval_X, sub_self, zero_pow hpos, zero_mul, mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

/-- For any polynomial `P : R[X]` of natural degree at most `d`,
`(1 - X) ^ (d + 1) * ∑_{n ≥ 0} P(n) X ^ n` is a polynomial of natural degree at most `d`. -/
theorem one_sub_X_pow_mul_mk_poly_eval_is_poly {R : Type*} [CommRing R] {d : ℕ}
    (P : R[X]) (hP : P.natDegree ≤ d) :
    ∃ Q : R[X], Q.natDegree ≤ d ∧
      ((1 - Polynomial.X : R[X]) ^ (d + 1) : R⟦X⟧) *
        PowerSeries.mk (fun n : ℕ ↦ P.eval (n : R)) = (Q : R⟦X⟧) := by
  have hQ (m : ℕ) := one_sub_X_pow_mul_mk_pow_is_poly (R := R) m
  choose Qm hQm_deg hQm_eq _ using hQ
  let term : ℕ → R[X] := fun m ↦
    Polynomial.C (P.coeff m) * ((1 - Polynomial.X : R[X]) ^ (d - m) * Qm m)
  refine ⟨∑ m ∈ Finset.range (d + 1), term m, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    have hm' : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    have h1 := natDegree_one_sub_X_pow_le (R := R) (d - m)
    have h2 := hQm_deg m
    exact natDegree_mul_le.trans (by omega)
  · have hmk :
        PowerSeries.mk (fun n : ℕ ↦ P.eval (n : R)) =
          ∑ m ∈ Finset.range (d + 1),
            PowerSeries.C (P.coeff m) * PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m) := by
      ext n
      rw [PowerSeries.coeff_mk, P.eval_eq_sum_range' (Nat.lt_succ_of_le hP), map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rw [hmk, Finset.mul_sum, coe_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hpow : d + 1 = (d - m) + (m + 1) := by omega
    simp only [term, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow]
    calc ((1 - Polynomial.X : R[X]) ^ (d + 1) : R⟦X⟧) *
          (PowerSeries.C (P.coeff m) * PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m))
        = PowerSeries.C (P.coeff m) *
            (((1 - Polynomial.X : R[X]) : R⟦X⟧) ^ (d - m) *
              (((1 - Polynomial.X : R[X]) ^ (m + 1) : R⟦X⟧) *
                PowerSeries.mk (fun n : ℕ ↦ (n : R) ^ m))) := by
          rw [hpow, pow_add]
          ring
      _ = PowerSeries.C (P.coeff m) *
            (((1 - Polynomial.X : R[X]) : R⟦X⟧) ^ (d - m) * (Qm m : R⟦X⟧)) := by
          rw [hQm_eq m]

/-- For all `j, M : ℕ`, `(1 - X) ^ (M + 1) * ∑_{k ≥ 0} choose (j + k) M X ^ k` is a polynomial
of natural degree at most `M`. -/
theorem one_sub_X_pow_mul_mk_choose_is_poly {R : Type*} [CommRing R] (j M : ℕ) :
    ∃ Q : R[X], Q.natDegree ≤ M ∧
      ((1 - Polynomial.X : R[X]) ^ (M + 1) : R⟦X⟧) *
        PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) M : R)) = (Q : R⟦X⟧) := by
  induction M with
  | zero =>
    refine ⟨1, by simp, ?_⟩
    have hmk : PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) 0 : R)) =
        PowerSeries.mk (1 : ℕ → R) := by
      ext k
      simp
    rw [pow_one, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, hmk, mul_comm,
      PowerSeries.mk_one_mul_one_sub_eq_one]
  | succ M ih =>
    obtain ⟨Q', hQ'_deg, hQ'_eq⟩ := ih
    have hpascal :
        ((1 - Polynomial.X : R[X]) : R⟦X⟧) *
            PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) (M + 1) : R)) =
          PowerSeries.C (Nat.choose j (M + 1) : R) +
            PowerSeries.X * PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) M : R)) := by
      rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul]
      ext k
      cases k with
      | zero => simp
      | succ k =>
        rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
          map_add, PowerSeries.coeff_succ_C, zero_add, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mk]
        have hadd : j + (k + 1) = (j + k) + 1 := by omega
        rw [hadd, Nat.choose_succ_succ, Nat.cast_add, add_sub_cancel_right]
    let Q : R[X] :=
      (1 - Polynomial.X) ^ (M + 1) * Polynomial.C (Nat.choose j (M + 1) : R) +
        Polynomial.X * Q'
    refine ⟨Q, ?_, ?_⟩
    · have hterm1 : ((1 - Polynomial.X : R[X]) ^ (M + 1) *
          Polynomial.C (Nat.choose j (M + 1) : R)).natDegree ≤ M + 1 :=
        natDegree_mul_le.trans (by
          rw [natDegree_C, add_zero]
          exact natDegree_one_sub_X_pow_le (M + 1))
      have hterm2 : (Polynomial.X * Q').natDegree ≤ M + 1 :=
        natDegree_mul_le.trans (by have := natDegree_X_le (R := R); omega)
      exact (natDegree_add_le _ _).trans (max_le hterm1 hterm2)
    · calc ((1 - Polynomial.X : R[X]) ^ (M + 2) : R⟦X⟧) *
            PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) (M + 1) : R))
          = ((1 - Polynomial.X : R[X]) ^ (M + 1) : R⟦X⟧) *
              (((1 - Polynomial.X : R[X]) : R⟦X⟧) *
                PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) (M + 1) : R))) := by
            rw [pow_succ, mul_assoc]
        _ = ((1 - Polynomial.X : R[X]) ^ (M + 1) : R⟦X⟧) *
              PowerSeries.C (Nat.choose j (M + 1) : R) +
              PowerSeries.X *
                (((1 - Polynomial.X : R[X]) ^ (M + 1) : R⟦X⟧) *
                  PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) M : R))) := by
            rw [hpascal, mul_add]
            congr 1
            ring
        _ = (((1 - Polynomial.X) ^ (M + 1) *
                Polynomial.C (Nat.choose j (M + 1) : R) : R[X]) : R⟦X⟧) +
              ((Polynomial.X * Q' : R[X]) : R⟦X⟧) := by
            rw [hQ'_eq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
              Polynomial.coe_mul, Polynomial.coe_X]
        _ = (Q : R⟦X⟧) := (Polynomial.coe_add _ _).symm

/-- Over a field `K`, if `r ≠ 0` and `M ≤ E.charPoly.rootMultiplicity r`, then
`(1 - C r⁻¹ * X) ^ M` divides `E.charPoly`. -/
theorem one_sub_inv_mul_X_pow_dvd_charPoly {K : Type*} [Field K] (E : LinearRecurrence K)
    {r : K} (hr : r ≠ 0) {M : ℕ} (hM : M ≤ E.charPoly.rootMultiplicity r) :
    (1 - Polynomial.C r⁻¹ * Polynomial.X) ^ M ∣ E.charPoly := by
  have hfac : 1 - Polynomial.C r⁻¹ * Polynomial.X =
      Polynomial.C (-r⁻¹) * (Polynomial.X - Polynomial.C r) := by
    rw [mul_sub, ← Polynomial.C_mul, neg_mul, inv_mul_cancel₀ hr]
    simp only [Polynomial.C_neg, map_one]
    ring
  have hdvd : (Polynomial.X - Polynomial.C r) ^ M ∣ E.charPoly :=
    (pow_dvd_pow (Polynomial.X - Polynomial.C r) hM).trans
      (Polynomial.pow_rootMultiplicity_dvd _ _)
  rw [hfac, mul_pow, ← Polynomial.C_pow]
  have hunit : IsUnit (Polynomial.C ((-r⁻¹) ^ M)) :=
    (isUnit_iff_ne_zero.mpr (pow_ne_zero M (neg_ne_zero.mpr (inv_ne_zero hr)))).map Polynomial.C
  exact hunit.mul_left_dvd.mpr hdvd

private lemma isCoprime_one_sub_inv_mul_X {K : Type*} [Field K] {r₁ r₂ : K}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂) :
    IsCoprime (1 - Polynomial.C r₁⁻¹ * Polynomial.X) (1 - Polynomial.C r₂⁻¹ * Polynomial.X) := by
  have hdiff : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨Polynomial.C (r₁ * (r₁ - r₂)⁻¹), Polynomial.C (-r₂ * (r₁ - r₂)⁻¹), ?_⟩
  have h1 : Polynomial.C r₁ * (1 - Polynomial.C r₁⁻¹ * Polynomial.X) =
      Polynomial.C r₁ - Polynomial.X := by
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hr₁, map_one, one_mul]
  have h2 : Polynomial.C r₂ * (1 - Polynomial.C r₂⁻¹ * Polynomial.X) =
      Polynomial.C r₂ - Polynomial.X := by
    rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hr₂, map_one, one_mul]
  calc Polynomial.C (r₁ * (r₁ - r₂)⁻¹) * (1 - Polynomial.C r₁⁻¹ * Polynomial.X) +
        Polynomial.C (-r₂ * (r₁ - r₂)⁻¹) * (1 - Polynomial.C r₂⁻¹ * Polynomial.X)
      = Polynomial.C (r₁ - r₂)⁻¹ *
          (Polynomial.C r₁ * (1 - Polynomial.C r₁⁻¹ * Polynomial.X)) -
        Polynomial.C (r₁ - r₂)⁻¹ *
          (Polynomial.C r₂ * (1 - Polynomial.C r₂⁻¹ * Polynomial.X)) := by
        simp only [Polynomial.C_mul, Polynomial.C_neg]
        ring
    _ = Polynomial.C (r₁ - r₂)⁻¹ * Polynomial.C (r₁ - r₂) := by
        rw [h1, h2, ← mul_sub, Polynomial.C_sub]
        ring_nf
    _ = 1 := by
        rw [← Polynomial.C_mul, inv_mul_cancel₀ hdiff, map_one]

end PolynomialPowerSeries

section ZeroingLemma

/-- The auxiliary sequence `b_ℓ` used in the generating-function proof of `zeroing_lemma`. -/
noncomputable def zeroingAuxSeq {K : Type*} [Field K] (r₁ r₂ : K) (j M₁ M₂ ℓ : ℕ) : K :=
  (r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ *
    ∑ k ∈ Finset.range ℓ,
      (r₁ / r₂) ^ k * (Nat.choose (j + k) M₂ : K) * ((j : K) + (k : K) - (ℓ : K)) ^ M₁

/-- Defining formula for `zeroingAuxSeq`. -/
theorem zeroingAuxSeq_def {K : Type*} [Field K] (r₁ r₂ : K) (j M₁ M₂ ℓ : ℕ) :
    zeroingAuxSeq r₁ r₂ j M₁ M₂ ℓ =
      (r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ *
        ∑ k ∈ Finset.range ℓ,
          (r₁ / r₂) ^ k * (Nat.choose (j + k) M₂ : K) * ((j : K) + (k : K) - (ℓ : K)) ^ M₁ := by
  rfl

@[simp]
theorem zeroingAuxSeq_zero {K : Type*} [Field K] (r₁ r₂ : K) (j M₁ M₂ : ℕ) :
    zeroingAuxSeq r₁ r₂ j M₁ M₂ 0 = 0 := by
  simp [zeroingAuxSeq_def]

private lemma zeroingAuxSeq_eq_sub {K : Type*} [Field K] {r₁ r₂ : K} (hr₁ : r₁ ≠ 0)
    (j M₁ M₂ ℓ : ℕ) :
    zeroingAuxSeq r₁ r₂ j M₁ M₂ ℓ =
      (r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ *
        (∑ k ∈ Finset.range (ℓ + 1),
          (r₁ / r₂) ^ k * (Nat.choose (j + k) M₂ : K) * ((j : K) + (k : K) - (ℓ : K)) ^ M₁) -
        (r₂⁻¹) ^ j * (r₂⁻¹) ^ ℓ * (Nat.choose (j + ℓ) M₂ : K) * (j : K) ^ M₁ := by
  have hinv : (r₁⁻¹) ^ ℓ * (r₁ / r₂) ^ ℓ = (r₂⁻¹) ^ ℓ := by
    rw [← mul_pow, div_eq_mul_inv, inv_mul_cancel_left₀ hr₁]
  rw [zeroingAuxSeq_def, Finset.sum_range_succ, mul_add, add_sub_cancel_right]
  rw [← mul_assoc ((r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ)]
  calc (r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ *
        ∑ k ∈ Finset.range ℓ,
          (r₁ / r₂) ^ k * (Nat.choose (j + k) M₂ : K) * ((j : K) + (k : K) - (ℓ : K)) ^ M₁
      = (r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ *
          ∑ k ∈ Finset.range ℓ,
            (r₁ / r₂) ^ k * (Nat.choose (j + k) M₂ : K) * ((j : K) + (k : K) - (ℓ : K)) ^ M₁ +
          ((r₂⁻¹) ^ j * ((r₁⁻¹) ^ ℓ * (r₁ / r₂) ^ ℓ) *
            (Nat.choose (j + ℓ) M₂ : K) * (j : K) ^ M₁ -
          (r₂⁻¹) ^ j * (r₂⁻¹) ^ ℓ * (Nat.choose (j + ℓ) M₂ : K) * (j : K) ^ M₁) := by
        rw [hinv, sub_self, add_zero]
    _ = _ := by ring

private lemma zeroingAuxSeq_generating_poly {K : Type*} [Field K] {r₁ : K} (r₂ : K) (hr₁ : r₁ ≠ 0)
    (j M₁ M₂ : ℕ) :
    ∃ N : K[X], N.natDegree ≤ M₁ + M₂ + 1 ∧
      (((1 - Polynomial.C r₁⁻¹ * Polynomial.X) ^ (M₁ + 1) *
          (1 - Polynomial.C r₂⁻¹ * Polynomial.X) ^ (M₂ + 1) : K[X]) : K⟦X⟧) *
        PowerSeries.mk (zeroingAuxSeq r₁ r₂ j M₁ M₂) = (N : K⟦X⟧) := by
  obtain ⟨Q₂, hQ₂_deg, hQ₂_eq⟩ := one_sub_X_pow_mul_mk_choose_is_poly (R := K) j M₂
  let P₁ : K[X] := (Polynomial.C (j : K) - Polynomial.X) ^ M₁
  have hP₁_deg : P₁.natDegree ≤ M₁ := by
    have hlin : (Polynomial.C (j : K) - Polynomial.X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)
    exact natDegree_pow_le.trans <| by simpa [mul_one] using Nat.mul_le_mul_left M₁ hlin
  obtain ⟨Q₁, hQ₁_deg, hQ₁_eq⟩ := one_sub_X_pow_mul_mk_poly_eval_is_poly (R := K) P₁ hP₁_deg
  let Q₁' : K[X] := Q₁.comp (Polynomial.C r₁⁻¹ * Polynomial.X)
  let Q₂' : K[X] := Q₂.comp (Polynomial.C r₂⁻¹ * Polynomial.X)
  have hQ₁'_deg : Q₁'.natDegree ≤ M₁ := by
    have hCX : (Polynomial.C r₁⁻¹ * Polynomial.X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
    exact natDegree_comp_le.trans <| by simpa [mul_one] using Nat.mul_le_mul hQ₁_deg hCX
  have hQ₂'_deg : Q₂'.natDegree ≤ M₂ := by
    have hCX : (Polynomial.C r₂⁻¹ * Polynomial.X).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
    exact natDegree_comp_le.trans <| by simpa [mul_one] using Nat.mul_le_mul hQ₂_deg hCX
  let F₂ : K⟦X⟧ := PowerSeries.mk (fun k : ℕ ↦ (Nat.choose (j + k) M₂ : K))
  let G₁ : K⟦X⟧ := PowerSeries.mk (fun m : ℕ ↦ P₁.eval (m : K))
  let b₁ : ℕ → K := fun ℓ ↦ (r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ *
    ∑ k ∈ Finset.range (ℓ + 1),
      (r₁ / r₂) ^ k * (Nat.choose (j + k) M₂ : K) * ((j : K) + (k : K) - (ℓ : K)) ^ M₁
  let b₂ : ℕ → K := fun ℓ ↦ (r₂⁻¹) ^ j * (r₂⁻¹) ^ ℓ * (Nat.choose (j + ℓ) M₂ : K) * (j : K) ^ M₁
  have hmk_sub : PowerSeries.mk (zeroingAuxSeq r₁ r₂ j M₁ M₂) =
      PowerSeries.mk b₁ - PowerSeries.mk b₂ := by
    ext ℓ
    simp only [map_sub, PowerSeries.coeff_mk]
    exact zeroingAuxSeq_eq_sub hr₁ j M₁ M₂ ℓ
  have hb₂_eq : PowerSeries.mk b₂ =
      PowerSeries.C ((r₂⁻¹) ^ j * (j : K) ^ M₁) * PowerSeries.rescale r₂⁻¹ F₂ := by
    ext ℓ
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, b₂, F₂]
    ring
  have hb₁_eq : PowerSeries.mk b₁ =
      PowerSeries.C ((r₂⁻¹) ^ j) *
        (PowerSeries.rescale r₂⁻¹ F₂ * PowerSeries.rescale r₁⁻¹ G₁) := by
    let u : ℕ → K := fun k ↦ (r₁ / r₂) ^ k * (Nat.choose (j + k) M₂ : K)
    have hu_res : PowerSeries.rescale r₁⁻¹ (PowerSeries.mk u) = PowerSeries.rescale r₂⁻¹ F₂ := by
      ext k
      simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, u, F₂]
      rw [← mul_assoc, ← mul_pow, div_eq_mul_inv, inv_mul_cancel_left₀ hr₁]
    have hb₁_cauchy (ℓ : ℕ) : b₁ ℓ =
        (r₂⁻¹) ^ j * (r₁⁻¹) ^ ℓ * PowerSeries.coeff ℓ (PowerSeries.mk u * G₁) := by
      dsimp only [b₁]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i m ↦ PowerSeries.coeff i (PowerSeries.mk u) * PowerSeries.coeff m G₁) ℓ]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [PowerSeries.coeff_mk, u, G₁, P₁, eval_pow, eval_sub, eval_C, eval_X,
        Nat.cast_sub hkℓ]
      ring_nf
    ext ℓ
    rw [PowerSeries.coeff_mk, hb₁_cauchy ℓ, PowerSeries.coeff_C_mul, mul_assoc,
      ← PowerSeries.coeff_rescale, map_mul, hu_res]
  have hQ₁'_mul :
      (((1 - Polynomial.C r₁⁻¹ * Polynomial.X : K[X]) ^ (M₁ + 1) : K[X]) : K⟦X⟧) *
          PowerSeries.rescale r₁⁻¹ G₁ = (Q₁' : K⟦X⟧) := by
    have := congrArg (PowerSeries.rescale r₁⁻¹) hQ₁_eq
    rwa [map_mul, ← Polynomial.coe_pow, rescale_one_sub_X_pow, rescale_coe_poly] at this
  have hQ₂'_mul :
      (((1 - Polynomial.C r₂⁻¹ * Polynomial.X : K[X]) ^ (M₂ + 1) : K[X]) : K⟦X⟧) *
          PowerSeries.rescale r₂⁻¹ F₂ = (Q₂' : K⟦X⟧) := by
    have := congrArg (PowerSeries.rescale r₂⁻¹) hQ₂_eq
    rwa [map_mul, ← Polynomial.coe_pow, rescale_one_sub_X_pow, rescale_coe_poly] at this
  let N₁ : K[X] := Polynomial.C ((r₂⁻¹) ^ j) * (Q₂' * Q₁')
  let N₂ : K[X] :=
    (1 - Polynomial.C r₁⁻¹ * Polynomial.X) ^ (M₁ + 1) *
      Polynomial.C ((r₂⁻¹) ^ j * (j : K) ^ M₁) * Q₂'
  refine ⟨N₁ - N₂, ?_, ?_⟩
  · have hN₁_deg : N₁.natDegree ≤ M₁ + M₂ + 1 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, zero_add]
      exact natDegree_mul_le.trans (by omega)
    have hpow₁_deg := natDegree_one_sub_C_mul_X_pow_le r₁⁻¹ (M₁ + 1)
    have hN₂_deg : N₂.natDegree ≤ M₁ + M₂ + 1 := by
      calc N₂.natDegree
          ≤ ((1 - Polynomial.C r₁⁻¹ * Polynomial.X) ^ (M₁ + 1) *
              Polynomial.C ((r₂⁻¹) ^ j * (j : K) ^ M₁)).natDegree + Q₂'.natDegree :=
            natDegree_mul_le
        _ ≤ (((1 - Polynomial.C r₁⁻¹ * Polynomial.X) ^ (M₁ + 1)).natDegree +
              (Polynomial.C ((r₂⁻¹) ^ j * (j : K) ^ M₁)).natDegree) + Q₂'.natDegree :=
            Nat.add_le_add_right natDegree_mul_le _
        _ ≤ M₁ + M₂ + 1 := by
            rw [natDegree_C, add_zero]
            omega
    exact (natDegree_sub_le N₁ N₂).trans (max_le hN₁_deg hN₂_deg)
  · rw [hmk_sub, mul_sub, hb₁_eq, hb₂_eq, Polynomial.coe_sub]
    congr 1
    · simp only [N₁, Polynomial.coe_mul, Polynomial.coe_C]
      calc (((1 - Polynomial.C r₁⁻¹ * Polynomial.X : K[X]) ^ (M₁ + 1) : K[X]) : K⟦X⟧) *
              (((1 - Polynomial.C r₂⁻¹ * Polynomial.X : K[X]) ^ (M₂ + 1) : K[X]) : K⟦X⟧) *
              (PowerSeries.C ((r₂⁻¹) ^ j) *
                (PowerSeries.rescale r₂⁻¹ F₂ * PowerSeries.rescale r₁⁻¹ G₁))
          = PowerSeries.C ((r₂⁻¹) ^ j) *
              ((((1 - Polynomial.C r₂⁻¹ * Polynomial.X : K[X]) ^ (M₂ + 1) : K[X]) : K⟦X⟧) *
                PowerSeries.rescale r₂⁻¹ F₂ *
                ((((1 - Polynomial.C r₁⁻¹ * Polynomial.X : K[X]) ^ (M₁ + 1) : K[X]) : K⟦X⟧) *
                  PowerSeries.rescale r₁⁻¹ G₁)) := by ring
        _ = PowerSeries.C ((r₂⁻¹) ^ j) * ((Q₂' : K⟦X⟧) * (Q₁' : K⟦X⟧)) := by
            rw [hQ₁'_mul, hQ₂'_mul]
    · simp only [N₂, Polynomial.coe_mul, Polynomial.coe_C]
      calc (((1 - Polynomial.C r₁⁻¹ * Polynomial.X : K[X]) ^ (M₁ + 1) : K[X]) : K⟦X⟧) *
              (((1 - Polynomial.C r₂⁻¹ * Polynomial.X : K[X]) ^ (M₂ + 1) : K[X]) : K⟦X⟧) *
              (PowerSeries.C ((r₂⁻¹) ^ j * (j : K) ^ M₁) * PowerSeries.rescale r₂⁻¹ F₂)
          = (((1 - Polynomial.C r₁⁻¹ * Polynomial.X : K[X]) ^ (M₁ + 1) : K[X]) : K⟦X⟧) *
              PowerSeries.C ((r₂⁻¹) ^ j * (j : K) ^ M₁) *
              ((((1 - Polynomial.C r₂⁻¹ * Polynomial.X : K[X]) ^ (M₂ + 1) : K[X]) : K⟦X⟧) *
                PowerSeries.rescale r₂⁻¹ F₂) := by ring
        _ = (((1 - Polynomial.C r₁⁻¹ * Polynomial.X : K[X]) ^ (M₁ + 1) : K[X]) : K⟦X⟧) *
              PowerSeries.C ((r₂⁻¹) ^ j * (j : K) ^ M₁) * (Q₂' : K⟦X⟧) := by
            rw [hQ₂'_mul]

private lemma sum_paperCoeff_mul_zeroingAuxSeq {K : Type*} [Field K] (E : LinearRecurrence K)
    {r₁ r₂ : K} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂)
    (hroot₁ : E.charPoly.IsRoot r₁) (hroot₂ : E.charPoly.IsRoot r₂)
    {M₁ M₂ : ℕ} (hM₁ : M₁ ≤ E.charPoly.rootMultiplicity r₁ - 1)
    (hM₂ : M₂ ≤ E.charPoly.rootMultiplicity r₂ - 1) :
    ∑ ℓ ∈ Finset.Icc 1 E.order,
      paperCoeff E ℓ * zeroingAuxSeq r₁ r₂ E.order M₁ M₂ ℓ = 0 := by
  have hne0 : E.charPoly ≠ 0 := E.charPoly_monic.ne_zero
  have hm₁_pos : 0 < E.charPoly.rootMultiplicity r₁ :=
    (Polynomial.rootMultiplicity_pos hne0).mpr hroot₁
  have hm₂_pos : 0 < E.charPoly.rootMultiplicity r₂ :=
    (Polynomial.rootMultiplicity_pos hne0).mpr hroot₂
  have hdvd₁ : (1 - Polynomial.C r₁⁻¹ * Polynomial.X) ^ (M₁ + 1) ∣ E.charPoly :=
    one_sub_inv_mul_X_pow_dvd_charPoly E hr₁ (by omega)
  have hdvd₂ : (1 - Polynomial.C r₂⁻¹ * Polynomial.X) ^ (M₂ + 1) ∣ E.charPoly :=
    one_sub_inv_mul_X_pow_dvd_charPoly E hr₂ (by omega)
  have hcop : IsCoprime ((1 - Polynomial.C r₁⁻¹ * Polynomial.X) ^ (M₁ + 1))
      ((1 - Polynomial.C r₂⁻¹ * Polynomial.X) ^ (M₂ + 1)) :=
    (isCoprime_one_sub_inv_mul_X hr₁ hr₂ hne).pow
  obtain ⟨Q, hQ⟩ := hcop.mul_dvd hdvd₁ hdvd₂
  obtain ⟨N, hN_deg, hN_eq⟩ := zeroingAuxSeq_generating_poly r₂ hr₁ E.order M₁ M₂
  let L₁ : K[X] := 1 - Polynomial.C r₁⁻¹ * Polynomial.X
  let L₂ : K[X] := 1 - Polynomial.C r₂⁻¹ * Polynomial.X
  have hL_deg {r : K} (hr : r ≠ 0) : (1 - Polynomial.C r⁻¹ * Polynomial.X).natDegree = 1 := by
    have hcoeff1 : (1 - Polynomial.C r⁻¹ * Polynomial.X).coeff 1 = -r⁻¹ := by
      rw [coeff_sub, coeff_one, ite_eq_right (by omega), zero_sub, coeff_C_mul, coeff_X_one,
        mul_one]
    have hne1 : (1 - Polynomial.C r⁻¹ * Polynomial.X).coeff 1 ≠ 0 := by
      rw [hcoeff1]
      exact neg_ne_zero.mpr (inv_ne_zero hr)
    exact le_antisymm (natDegree_one_sub_C_mul_X_le r⁻¹) (le_natDegree_of_ne_zero hne1)
  have hL₁_ne : L₁ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : K[X] ↦ p.coeff 0) h0
    simp [L₁] at this
  have hL₂_ne : L₂ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : K[X] ↦ p.coeff 0) h0
    simp [L₂] at this
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by rw [hQ0, mul_zero] at hQ; exact hne0 hQ
  have hchar_deg : E.charPoly.natDegree = E.order :=
    natDegree_eq_of_degree_eq_some E.charPoly_degree_eq_order
  have hprod_deg : (L₁ ^ (M₁ + 1) * L₂ ^ (M₂ + 1)).natDegree = M₁ + M₂ + 2 := by
    rw [natDegree_mul (pow_ne_zero _ hL₁_ne) (pow_ne_zero _ hL₂_ne),
      natDegree_pow, natDegree_pow, hL_deg hr₁, hL_deg hr₂]
    ring
  have hQ_deg : E.order = (M₁ + M₂ + 2) + Q.natDegree := by
    rw [← hchar_deg, hQ,
      natDegree_mul (mul_ne_zero (pow_ne_zero _ hL₁_ne) (pow_ne_zero _ hL₂_ne)) hQ_ne, hprod_deg]
  have hQN_deg : (Q * N).natDegree < E.order := by
    have hmul : (Q * N).natDegree ≤ Q.natDegree + N.natDegree := natDegree_mul_le
    omega
  have hchar_mul :
      (E.charPoly : K⟦X⟧) * PowerSeries.mk (zeroingAuxSeq r₁ r₂ E.order M₁ M₂) =
        ((Q * N : K[X]) : K⟦X⟧) := by
    calc (E.charPoly : K⟦X⟧) * PowerSeries.mk (zeroingAuxSeq r₁ r₂ E.order M₁ M₂)
        = (Q : K⟦X⟧) *
            (((L₁ ^ (M₁ + 1) * L₂ ^ (M₂ + 1) : K[X]) : K⟦X⟧) *
              PowerSeries.mk (zeroingAuxSeq r₁ r₂ E.order M₁ M₂)) := by
          rw [hQ, Polynomial.coe_mul]
          ring
      _ = (Q : K⟦X⟧) * (N : K⟦X⟧) := by rw [hN_eq]
      _ = ((Q * N : K[X]) : K⟦X⟧) := by rw [Polynomial.coe_mul]
  have hcoeff_zero :
      PowerSeries.coeff E.order
        ((E.charPoly : K⟦X⟧) * PowerSeries.mk (zeroingAuxSeq r₁ r₂ E.order M₁ M₂)) = 0 := by
    rw [hchar_mul, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt hQN_deg]
  have hchar_coe : (E.charPoly : K⟦X⟧) =
      PowerSeries.X ^ E.order -
        ∑ ℓ ∈ Finset.Icc 1 E.order,
          PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (E.order - ℓ) := by
    rw [charPoly_eq_X_pow_sub_sum_paperCoeff, Polynomial.coe_sub, Polynomial.coe_pow,
      Polynomial.coe_X, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow]
  rw [hchar_coe, sub_mul, Finset.sum_mul, map_sub, map_sum] at hcoeff_zero
  have hlead :
      PowerSeries.coeff E.order
        (PowerSeries.X ^ E.order * PowerSeries.mk (zeroingAuxSeq r₁ r₂ E.order M₁ M₂)) = 0 := by
    have := PowerSeries.coeff_X_pow_mul (PowerSeries.mk (zeroingAuxSeq r₁ r₂ E.order M₁ M₂))
      E.order 0
    rw [zero_add, PowerSeries.coeff_mk, zeroingAuxSeq_zero] at this
    exact this
  have htail :
      ∑ ℓ ∈ Finset.Icc 1 E.order,
        PowerSeries.coeff E.order
          (PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (E.order - ℓ) *
            PowerSeries.mk (zeroingAuxSeq r₁ r₂ E.order M₁ M₂)) =
        ∑ ℓ ∈ Finset.Icc 1 E.order,
          paperCoeff E ℓ * zeroingAuxSeq r₁ r₂ E.order M₁ M₂ ℓ := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ E.order := (Finset.mem_Icc.mp hℓ).2
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_left (Nat.sub_le _ _), Nat.sub_sub_self hℓ_le, PowerSeries.coeff_mk]
  rw [hlead, htail, zero_sub, neg_eq_zero] at hcoeff_zero
  exact hcoeff_zero

/-- For any linear recurrence `E` over a field `K` and any two distinct nonzero roots `r₁ ≠ r₂` of
`E.charPoly`, if `M₁ ≤ E.charPoly.rootMultiplicity r₁ - 1` and
`M₂ ≤ E.charPoly.rootMultiplicity r₂ - 1`, then
`∑ k ∈ Finset.range E.order, (k : K) ^ M₁ * r₁ ^ k * rootCoeffS E r₂ k M₂ = 0`. -/
theorem zeroing_lemma {K : Type*} [Field K] (E : LinearRecurrence K) {r₁ r₂ : K}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂)
    (hroot₁ : E.charPoly.IsRoot r₁) (hroot₂ : E.charPoly.IsRoot r₂)
    {M₁ M₂ : ℕ} (hM₁ : M₁ ≤ E.charPoly.rootMultiplicity r₁ - 1)
    (hM₂ : M₂ ≤ E.charPoly.rootMultiplicity r₂ - 1) :
    ∑ k ∈ Finset.range E.order, (k : K) ^ M₁ * r₁ ^ k * rootCoeffS E r₂ k M₂ = 0 := by
  have hzero := sum_paperCoeff_mul_zeroingAuxSeq E hr₁ hr₂ hne hroot₁ hroot₂ hM₁ hM₂
  have hscaled : r₁ ^ E.order *
      ∑ ℓ ∈ Finset.Icc 1 E.order,
        paperCoeff E ℓ * zeroingAuxSeq r₁ r₂ E.order M₁ M₂ ℓ = 0 := by
    rw [hzero, mul_zero]
  rw [Finset.mul_sum] at hscaled
  have hlhs_rewrite :
      ∑ ℓ ∈ Finset.Icc 1 E.order,
        r₁ ^ E.order * (paperCoeff E ℓ * zeroingAuxSeq r₁ r₂ E.order M₁ M₂ ℓ) =
      ∑ ℓ ∈ Finset.Icc 1 E.order, ∑ k ∈ Finset.range ℓ,
        ((E.order + k - ℓ : ℕ) : K) ^ M₁ * r₁ ^ (E.order + k - ℓ) *
          ((Nat.choose (E.order + k) M₂ : K) * paperCoeff E ℓ * (r₂⁻¹) ^ (E.order + k)) := by
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ E.order := (Finset.mem_Icc.mp hℓ).2
    rw [zeroingAuxSeq_def]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle_sum : ℓ ≤ E.order + k := hℓ_le.trans (Nat.le_add_right E.order k)
    have hcast : ((E.order + k - ℓ : ℕ) : K) = (E.order : K) + (k : K) - (ℓ : K) := by
      rw [Nat.cast_sub hle_sum, Nat.cast_add]
    have hr₁_pow : r₁ ^ E.order * (r₁⁻¹) ^ ℓ * r₁ ^ k = r₁ ^ (E.order + k - ℓ) := by
      have hsum : E.order + k - ℓ + ℓ = E.order + k := Nat.sub_add_cancel hle_sum
      calc r₁ ^ E.order * (r₁⁻¹) ^ ℓ * r₁ ^ k
          = r₁ ^ (E.order + k) * (r₁⁻¹) ^ ℓ := by rw [pow_add]; ring
        _ = r₁ ^ (E.order + k - ℓ) * (r₁ ^ ℓ * (r₁⁻¹) ^ ℓ) := by
            conv_lhs => rw [← hsum, pow_add]
            ring
        _ = r₁ ^ (E.order + k - ℓ) := by
            rw [← mul_pow, mul_inv_cancel₀ hr₁, one_pow, mul_one]
    have hr₂_pow : (r₂⁻¹) ^ E.order * (r₂⁻¹) ^ k = (r₂⁻¹) ^ (E.order + k) :=
      (pow_add r₂⁻¹ E.order k).symm
    rw [← hcast]
    calc r₁ ^ E.order * (paperCoeff E ℓ * ((r₂⁻¹) ^ E.order * (r₁⁻¹) ^ ℓ *
            ((r₁ / r₂) ^ k * (Nat.choose (E.order + k) M₂ : K) *
              ((E.order + k - ℓ : ℕ) : K) ^ M₁)))
        = paperCoeff E ℓ * (r₁ ^ E.order * (r₁⁻¹) ^ ℓ * r₁ ^ k) *
            ((r₂⁻¹) ^ E.order * (r₂⁻¹) ^ k) * (Nat.choose (E.order + k) M₂ : K) *
            ((E.order + k - ℓ : ℕ) : K) ^ M₁ := by
          rw [div_eq_mul_inv, mul_pow]
          ring
      _ = ((E.order + k - ℓ : ℕ) : K) ^ M₁ * r₁ ^ (E.order + k - ℓ) *
            ((Nat.choose (E.order + k) M₂ : K) * paperCoeff E ℓ * (r₂⁻¹) ^ (E.order + k)) := by
          rw [hr₁_pow, hr₂_pow]
          ring
  have hrhs_expand :
      ∑ k ∈ Finset.range E.order, (k : K) ^ M₁ * r₁ ^ k * rootCoeffS E r₂ k M₂ =
        ∑ k ∈ Finset.range E.order, ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
          (k : K) ^ M₁ * r₁ ^ k *
            ((Nat.choose (k + ℓ) M₂ : K) * paperCoeff E ℓ * (r₂⁻¹) ^ (k + ℓ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [rootCoeffS_eq_sum_Icc r₂ (Finset.mem_range.mp hk) M₂, Finset.mul_sum]
  rw [hlhs_rewrite, Finset.sum_sigma'] at hscaled
  rw [hrhs_expand, Finset.sum_sigma', ← hscaled]
  refine Finset.sum_bij
    (fun (p : (k : ℕ) × ℕ) _ ↦ (⟨p.2, p.1 + p.2 - E.order⟩ : (ℓ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨k, ℓ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  · rintro ⟨k₁, ℓ₁⟩ hp₁ ⟨k₂, ℓ₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
    have hℓ : ℓ₁ = ℓ₂ := congrArg Sigma.fst heq
    subst hℓ
    have hk : k₁ + ℓ₁ - E.order = k₂ + ℓ₁ - E.order := by
      simpa using (Sigma.mk.inj_iff.mp heq).2
    have hk_eq : k₁ = k₂ := by omega
    subst hk_eq
    rfl
  · rintro ⟨ℓ, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    refine ⟨⟨E.order + k - ℓ, ℓ⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · have hback : E.order + k - ℓ + ℓ - E.order = k := by omega
      ext <;> simp [hback]
  · rintro ⟨k, ℓ⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
    have h1 : E.order + (k + ℓ - E.order) - ℓ = k := by omega
    have h2 : E.order + (k + ℓ - E.order) = k + ℓ := by omega
    rw [h1, h2]

/-- Specialization of `zeroing_lemma` over `ℂ`. -/
theorem zeroing_lemma_complex (E : LinearRecurrence ℂ) {r₁ r₂ : ℂ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hne : r₁ ≠ r₂)
    (hroot₁ : E.charPoly.IsRoot r₁) (hroot₂ : E.charPoly.IsRoot r₂)
    {M₁ M₂ : ℕ} (hM₁ : M₁ ≤ E.charPoly.rootMultiplicity r₁ - 1)
    (hM₂ : M₂ ≤ E.charPoly.rootMultiplicity r₂ - 1) :
    ∑ k ∈ Finset.range E.order, (k : ℂ) ^ M₁ * r₁ ^ k * rootCoeffS E r₂ k M₂ = 0 :=
  zeroing_lemma E hr₁ hr₂ hne hroot₁ hroot₂ hM₁ hM₂

end ZeroingLemma

section Witness

/-- Non-vacuity witness: for `E : LinearRecurrence ℚ` with characteristic polynomial
`X ^ 2 - 3 * X + 2 = (X - 1) * (X - 2)`, the distinct nonzero roots `r₁ = 1` and `r₂ = 2` satisfy
the hypotheses of `zeroing_lemma` with `M₁ = 0` and `M₂ = 0`. -/
example :
    let E : LinearRecurrence ℚ := ⟨2, ![-2, 3]⟩
    (1 : ℚ) ≠ 0 ∧ (2 : ℚ) ≠ 0 ∧ (1 : ℚ) ≠ 2 ∧
      E.charPoly.IsRoot 1 ∧ E.charPoly.IsRoot 2 ∧
      ∑ k ∈ Finset.range E.order, (k : ℚ) ^ 0 * (1 : ℚ) ^ k * rootCoeffS E 2 k 0 = 0 := by
  dsimp only
  let E : LinearRecurrence ℚ := ⟨2, ![-2, 3]⟩
  have h12 : (1 : ℚ) ≠ 2 := by norm_num
  have hr1 : E.charPoly.IsRoot 1 := by
    rw [IsRoot, charPoly_eq_X_pow_sub_sum_paperCoeff]
    simp [E, Finset.sum_Icc_succ_top]
    norm_num
  have hr2 : E.charPoly.IsRoot 2 := by
    rw [IsRoot, charPoly_eq_X_pow_sub_sum_paperCoeff]
    simp [E, Finset.sum_Icc_succ_top]
    norm_num
  exact ⟨one_ne_zero, two_ne_zero, h12, hr1, hr2,
    zeroing_lemma E one_ne_zero two_ne_zero h12 hr1 hr2 (Nat.zero_le _) (Nat.zero_le _)⟩

end Witness

end Papers.arxiv_2408_12660
