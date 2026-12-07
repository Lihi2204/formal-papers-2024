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
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Generating Functions for Linear Recurrences and Companion Matrix Powers

This module formalizes the generating-function identities from the paper over an arbitrary
commutative ring `R`, building on `LinearRecurrence.denomPoly`, `LinearRecurrence.numeratorPoly`,
`nacciSeq`, and `companionQ`.

## Main declarations

* `Papers.«arxiv-2408.12660».denomPoly_mul_mk_nacciSeq`,
  `Papers.«arxiv-2408.12660».mk_nacciSeq_eq_X_pow_mul_inv`: ordinary generating function of the
  `(a_1, ..., a_j)`-nacci sequence (`thm:lem1`).
* `Papers.«arxiv-2408.12660».companionQ_pow_generatingFunction`: Chen-Louck entrywise generating
  function formula for powers `(companionQ E ^ n) a b`.
* `Papers.«arxiv-2408.12660».companionQ_pow_apply_eq_sum_nacciSeq`: expression for
  `(companionQ E ^ n) a b` (`n ≥ E.order`) in terms of `nacciSeq E`.
* `Papers.«arxiv-2408.12660».sol_eq_sum_nacciSeq`: decomposition of any solution `c` at
  `n ≥ E.order` into initial values and shifted `nacciSeq E` terms (`thm:mtp`).
* `Papers.«arxiv-2408.12660».paperGFNum`,
  `Papers.«arxiv-2408.12660».denomPoly_mul_mk_eq_paperGFNum`,
  `Papers.«arxiv-2408.12660».mk_eq_paperGFNum_mul_inv`,
  `Papers.«arxiv-2408.12660».paperGFNum_eq_numeratorPoly`: the paper's explicit numerator
  polynomial and generating function formula (`generating_function_formula`), together with its
  identification with `E.numeratorPoly c`.

## Source correspondence

* `thm:lem1`: `denomPoly_mul_mk_nacciSeq`, `mk_nacciSeq_eq_X_pow_mul_inv`
* `thm:mtp`: `companionQ_pow_generatingFunction`, `companionQ_pow_apply_eq_sum_nacciSeq`,
  `sol_eq_sum_nacciSeq`
* `generating_function_formula`: `paperGFNum`, `denomPoly_mul_mk_eq_paperGFNum`,
  `mk_eq_paperGFNum_mul_inv`, `paperGFNum_eq_numeratorPoly`
-/

public section

namespace Papers.arxiv_2408_12660

open Finset Polynomial
open scoped PowerSeries

section NacciGeneratingFunction

variable {R : Type*} [CommRing R]

private lemma coe_denomPoly (E : LinearRecurrence R) :
    (E.denomPoly : R⟦X⟧) =
      1 - ∑ ℓ ∈ Finset.Icc 1 E.order, PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ ℓ := by
  rw [denomPoly_eq_one_sub_sum_paperCoeff, Polynomial.coe_sub, Polynomial.coe_one,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    PowerSeries.monomial_eq_C_mul_X_pow]

private lemma coe_sum_monomial (E : LinearRecurrence R) (s : Finset ℕ) (f : ℕ → ℕ) :
    ((∑ ℓ ∈ s, Polynomial.monomial (f ℓ) (paperCoeff E ℓ) : R[X]) : R⟦X⟧) =
      ∑ ℓ ∈ s, PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (f ℓ) := by
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    PowerSeries.monomial_eq_C_mul_X_pow]

private lemma coe_X_pow_eq (n : ℕ) : ((Polynomial.X ^ n : R[X]) : R⟦X⟧) = PowerSeries.X ^ n := by
  simp

private lemma coeff_X_mul_zero (f : R⟦X⟧) : PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [← pow_one (PowerSeries.X : R⟦X⟧), PowerSeries.coeff_X_pow_mul']; simp

private lemma coeff_succ_X_mul (k : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * f) = PowerSeries.coeff k f := by
  rw [← pow_one (PowerSeries.X : R⟦X⟧), PowerSeries.coeff_X_pow_mul]

/-- The numerator polynomial of `nacciSeq E` equals `Polynomial.X ^ (E.order - 1)` whenever
`0 < E.order`. -/
theorem numeratorPoly_nacciSeq (E : LinearRecurrence R) (h : 0 < E.order) :
    E.numeratorPoly (nacciSeq E) = Polynomial.X ^ (E.order - 1) := by
  ext m
  by_cases hm : m < E.order
  · rw [E.coeff_numeratorPoly_of_lt _ hm, coe_denomPoly, sub_mul, one_mul, Finset.sum_mul,
      map_sub, map_sum, PowerSeries.coeff_mk]
    have hsum : ∑ ℓ ∈ Finset.Icc 1 E.order, PowerSeries.coeff m (PowerSeries.C (paperCoeff E ℓ) *
        PowerSeries.X ^ ℓ * PowerSeries.mk (nacciSeq E)) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Icc] at hℓ
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
      split_ifs
      · rw [nacciSeq_lt (by omega), mul_zero]
      · rw [mul_zero]
    rw [hsum, sub_zero, Polynomial.coeff_X_pow]
    rcases eq_or_ne m (E.order - 1) with rfl | hne
    · rw [nacciSeq_pred_order h, ite_eq_left rfl]
    · rw [nacciSeq_lt (by omega), ite_eq_right hne]
  · rw [E.coeff_numeratorPoly_of_le _ (not_lt.mp hm), Polynomial.coeff_X_pow,
      ite_eq_right (by omega)]

/-- Clearing the denominator polynomial from the generating function of `nacciSeq E` yields
`PowerSeries.X ^ (E.order - 1)`. -/
theorem denomPoly_mul_mk_nacciSeq (E : LinearRecurrence R) (h : 0 < E.order) :
    (E.denomPoly : R⟦X⟧) * PowerSeries.mk (nacciSeq E) = PowerSeries.X ^ (E.order - 1) := by
  rw [(E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly (nacciSeq E)).mp
    (nacciSeq_isSolution E), numeratorPoly_nacciSeq E h, coe_X_pow_eq]

/-- Closed-form power series identity for the generating function of `nacciSeq E`. -/
theorem mk_nacciSeq_eq_X_pow_mul_inv (E : LinearRecurrence R) (h : 0 < E.order) :
    PowerSeries.mk (nacciSeq E) =
      (PowerSeries.X : R⟦X⟧) ^ (E.order - 1) * ↑(E.isUnit_coe_denomPoly.unit⁻¹) := by
  rw [E.mk_eq_coe_numeratorPoly_mul_inv (nacciSeq_isSolution E), numeratorPoly_nacciSeq E h,
    coe_X_pow_eq (R := R)]

end NacciGeneratingFunction

section CompanionGeneratingFunction

variable {R : Type*} [CommRing R]

private noncomputable def companionGF (E : LinearRecurrence R) (a b : Fin E.order) : R⟦X⟧ :=
  PowerSeries.mk (fun n ↦ (companionQ E ^ n) a b)

private lemma companionGF_recurrence (E : LinearRecurrence R) (a b : Fin E.order) :
    companionGF E a b = (if a = b then 1 else 0) +
      ∑ c : Fin E.order,
        PowerSeries.C (companionQ E a c) * PowerSeries.X * companionGF E c b := by
  ext m
  cases m with
  | zero =>
    simp only [companionGF, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply, map_add, map_sum,
      mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_zero, mul_zero, Finset.sum_const_zero,
      add_zero]
    split_ifs <;> simp
  | succ k =>
    simp only [companionGF, PowerSeries.coeff_mk, pow_succ', Matrix.mul_apply, map_add, map_sum,
      mul_assoc, PowerSeries.coeff_C_mul, coeff_succ_X_mul]
    have hconst : PowerSeries.coeff (k + 1) (if a = b then (1 : R⟦X⟧) else 0) = 0 := by
      split_ifs <;> simp
    rw [hconst, zero_add]

private lemma companionGF_zero_row (E : LinearRecurrence R) (h : 0 < E.order) (b : Fin E.order) :
    companionGF E ⟨0, h⟩ b = (if (b : ℕ) = 0 then 1 else 0) + ∑ c : Fin E.order,
      PowerSeries.C (paperCoeff E ((c : ℕ) + 1)) * PowerSeries.X * companionGF E c b := by
  rw [companionGF_recurrence]
  simp only [Fin.ext_iff, eq_comm (a := (0 : ℕ))]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦ by rw [companionQ_zero_row E rfl]

private lemma companionGF_succ_row (E : LinearRecurrence R) {i : ℕ} (hi : i < E.order)
    (hi' : i + 1 < E.order) (b : Fin E.order) :
    companionGF E ⟨i + 1, hi'⟩ b =
      (if i + 1 = (b : ℕ) then 1 else 0) + PowerSeries.X * companionGF E ⟨i, hi⟩ b := by
  rw [companionGF_recurrence]
  simp only [Fin.ext_iff]
  congr 1
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · rw [companionQ_succ_row E (by simp), ite_eq_left rfl, map_one, one_mul]
  · intro c _ hne
    rw [companionQ_succ_row E (by simp), ite_eq_right (fun hval ↦ hne (Fin.ext (by simp_all))),
      map_zero, zero_mul, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma companionGF_eq_X_pow_mul_zero_row_add (E : LinearRecurrence R) (h : 0 < E.order)
    (b : Fin E.order) :
    ∀ (i : ℕ) (hi : i < E.order), companionGF E ⟨i, hi⟩ b = PowerSeries.X ^ i *
      companionGF E ⟨0, h⟩ b +
        if (b : ℕ) ≠ 0 ∧ (b : ℕ) ≤ i then PowerSeries.X ^ (i - (b : ℕ)) else 0
  | 0, hi => by
    simp only [pow_zero, one_mul]
    rw [ite_eq_right (fun hb ↦ absurd hb.2 (by simp [hb.1])), add_zero]
  | i + 1, hi' => by
    have hi : i < E.order := by omega
    rw [companionGF_succ_row E hi hi' b, companionGF_eq_X_pow_mul_zero_row_add E h b i hi]
    have htail : (if i + 1 = (b : ℕ) then (1 : R⟦X⟧) else 0) + PowerSeries.X *
        (if (b : ℕ) ≠ 0 ∧ (b : ℕ) ≤ i then PowerSeries.X ^ (i - (b : ℕ)) else 0) =
        if (b : ℕ) ≠ 0 ∧ (b : ℕ) ≤ i + 1 then PowerSeries.X ^ (i + 1 - (b : ℕ)) else 0 := by
      rcases eq_or_ne (b : ℕ) 0 with hb0 | hbne
      · simp [hb0]
      · rcases lt_trichotomy (b : ℕ) (i + 1) with hlt | heq | hgt
        · rw [ite_eq_right (by omega), ite_eq_left ⟨hbne, by omega⟩, ite_eq_left ⟨hbne, by omega⟩,
            zero_add, ← pow_succ', Nat.sub_add_comm (by omega)]
        · rw [ite_eq_left heq.symm, ite_eq_right (by omega), ite_eq_left ⟨hbne, by omega⟩, heq,
            Nat.sub_self, pow_zero, mul_zero, add_zero]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            mul_zero, add_zero]
    rw [mul_add, ← mul_assoc, ← pow_succ', ← add_assoc,
      add_comm (if i + 1 = (b : ℕ) then (1 : R⟦X⟧) else 0), add_assoc, htail]

private lemma sum_fin_shift_eq_sum_Icc {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    (∑ c : Fin d, f ((c : ℕ) + 1)) = ∑ ℓ ∈ Finset.Icc 1 d, f ℓ := by
  rw [Fin.sum_univ_eq_sum_range (fun c ↦ f (c + 1))]
  refine Finset.sum_bij (fun c _ ↦ c + 1) ?_ ?_ ?_ ?_
  · intro c hc; rw [Finset.mem_range] at hc; rw [Finset.mem_Icc]; omega
  · intro _ _ _ _ heq; omega
  · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
    exact ⟨ℓ - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] {b d : ℕ} (hb : b ≤ d) (f : ℕ → M) :
    ∑ ℓ ∈ Finset.Icc 1 d, f ℓ =
      (∑ ℓ ∈ Finset.Icc 1 b, f ℓ) + ∑ ℓ ∈ Finset.Icc (b + 1) d, f ℓ := by
  rw [show Finset.Icc 1 d = Finset.Icc 1 b ∪ Finset.Icc (b + 1) d from by
    ext ℓ; simp only [Finset.mem_Icc, Finset.mem_union]; omega]
  refine Finset.sum_union (Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ ?_)
  simp only [Finset.mem_Icc] at h1 h2; omega

private lemma denomPoly_mul_companionGF_zero_row (E : LinearRecurrence R) (h : 0 < E.order)
    (b : Fin E.order) :
    (E.denomPoly : R⟦X⟧) * companionGF E ⟨0, h⟩ b =
      if (b : ℕ) = 0 then 1 else ∑ ℓ ∈ Finset.Icc ((b : ℕ) + 1) E.order,
        PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (ℓ - (b : ℕ)) := by
  have hzero := companionGF_zero_row E h b
  have hsub (c : Fin E.order) : companionGF E c b = PowerSeries.X ^ (c : ℕ) *
      companionGF E ⟨0, h⟩ b +
        if (b : ℕ) ≠ 0 ∧ (b : ℕ) ≤ (c : ℕ) then PowerSeries.X ^ ((c : ℕ) - (b : ℕ)) else 0 := by
    simpa only [Fin.eta] using companionGF_eq_X_pow_mul_zero_row_add E h b c.1 c.2
  have hadd : (∑ c : Fin E.order, PowerSeries.C (paperCoeff E ((c : ℕ) + 1)) * PowerSeries.X *
      companionGF E c b) = (∑ c : Fin E.order, PowerSeries.C (paperCoeff E ((c : ℕ) + 1)) *
        PowerSeries.X * (PowerSeries.X ^ (c : ℕ) * companionGF E ⟨0, h⟩ b)) +
      ∑ c : Fin E.order, PowerSeries.C (paperCoeff E ((c : ℕ) + 1)) * PowerSeries.X *
        if (b : ℕ) ≠ 0 ∧ (b : ℕ) ≤ (c : ℕ) then PowerSeries.X ^ ((c : ℕ) - (b : ℕ)) else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hsub c, mul_add]
  have hsum1 : (∑ c : Fin E.order, PowerSeries.C (paperCoeff E ((c : ℕ) + 1)) * PowerSeries.X *
      (PowerSeries.X ^ (c : ℕ) * companionGF E ⟨0, h⟩ b)) =
      (∑ ℓ ∈ Finset.Icc 1 E.order, PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ ℓ) *
        companionGF E ⟨0, h⟩ b := by
    rw [Finset.sum_mul, ← sum_fin_shift_eq_sum_Icc E.order
      (fun ℓ ↦ PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ ℓ * companionGF E ⟨0, h⟩ b)]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [pow_succ']; ring
  have hsum2 : (∑ c : Fin E.order, PowerSeries.C (paperCoeff E ((c : ℕ) + 1)) * PowerSeries.X *
      if (b : ℕ) ≠ 0 ∧ (b : ℕ) ≤ (c : ℕ) then PowerSeries.X ^ ((c : ℕ) - (b : ℕ)) else 0) =
      if (b : ℕ) = 0 then 0 else ∑ ℓ ∈ Finset.Icc ((b : ℕ) + 1) E.order,
        PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (ℓ - (b : ℕ)) := by
    split_ifs with hb0
    · simp [hb0]
    · rw [← Finset.sum_congr (show Finset.filter (fun ℓ ↦ (b : ℕ) + 1 ≤ ℓ)
          (Finset.Icc 1 E.order) = Finset.Icc ((b : ℕ) + 1) E.order from by
            ext ℓ; simp only [Finset.mem_filter, Finset.mem_Icc]; omega) fun _ _ ↦ rfl,
        Finset.sum_filter, ← sum_fin_shift_eq_sum_Icc E.order (fun ℓ ↦ if (b : ℕ) + 1 ≤ ℓ then
          PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (ℓ - (b : ℕ)) else 0)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hbc : (b : ℕ) ≤ (c : ℕ)
      · rw [ite_eq_left ⟨hb0, hbc⟩, ite_eq_left (by omega : (b : ℕ) + 1 ≤ (c : ℕ) + 1),
          mul_assoc, ← pow_succ', Nat.sub_add_comm hbc]
      · rw [ite_eq_right (by tauto),
          ite_eq_right (by omega : ¬((b : ℕ) + 1 ≤ (c : ℕ) + 1)), mul_zero]
  rw [hadd, hsum1, hsum2] at hzero
  rw [coe_denomPoly, sub_mul, one_mul, sub_eq_iff_eq_add]
  nth_rw 1 [hzero]; split_ifs <;> ring

/-- Chen-Louck generating function identity for powers of `companionQ E` in the lower-triangular
region `(b : ℕ) ≤ (a : ℕ)`. -/
theorem companionQ_pow_generatingFunction_of_le (E : LinearRecurrence R) (h : 0 < E.order)
    {a b : Fin E.order} (hab : (b : ℕ) ≤ (a : ℕ)) :
    (E.denomPoly : R⟦X⟧) * PowerSeries.mk (fun n ↦ (companionQ E ^ n) a b) =
      ((Polynomial.X ^ ((a : ℕ) - (b : ℕ)) *
        (1 - ∑ ℓ ∈ Finset.Icc 1 (b : ℕ), Polynomial.monomial ℓ (paperCoeff E ℓ)) : R[X]) :
        R⟦X⟧) := by
  change (E.denomPoly : R⟦X⟧) * companionGF E a b = _
  have ha := companionGF_eq_X_pow_mul_zero_row_add E h b a.1 a.2
  rw [Fin.eta] at ha
  rw [ha, mul_add, mul_left_comm, denomPoly_mul_companionGF_zero_row E h b]
  rcases eq_or_ne (b : ℕ) 0 with hb0 | hbne
  · simp [hb0, Polynomial.coe_pow, Polynomial.coe_X]
  · rw [ite_eq_right hbne, ite_eq_left ⟨hbne, hab⟩]
    have hX_mul : PowerSeries.X ^ (a : ℕ) * (∑ ℓ ∈ Finset.Icc ((b : ℕ) + 1) E.order,
        PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (ℓ - (b : ℕ))) =
        PowerSeries.X ^ ((a : ℕ) - (b : ℕ)) * ∑ ℓ ∈ Finset.Icc ((b : ℕ) + 1) E.order,
          PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ ℓ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Icc] at hℓ
      rw [mul_left_comm, ← pow_add, show (a : ℕ) + (ℓ - (b : ℕ)) = ((a : ℕ) - (b : ℕ)) + ℓ
        by omega, pow_add]; ring
    rw [hX_mul, coe_denomPoly, sum_Icc_split b.isLt.le, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_one, coe_sum_monomial]
    ring

/-- Chen-Louck generating function identity for powers of `companionQ E` in the strictly
upper-triangular region `(a : ℕ) < (b : ℕ)`. -/
theorem companionQ_pow_generatingFunction_of_lt (E : LinearRecurrence R) (h : 0 < E.order)
    {a b : Fin E.order} (hab : (a : ℕ) < (b : ℕ)) :
    (E.denomPoly : R⟦X⟧) * PowerSeries.mk (fun n ↦ (companionQ E ^ n) a b) =
      ((∑ ℓ ∈ Finset.Icc ((b : ℕ) + 1) E.order,
        Polynomial.monomial ((a : ℕ) + ℓ - (b : ℕ)) (paperCoeff E ℓ) : R[X]) : R⟦X⟧) := by
  change (E.denomPoly : R⟦X⟧) * companionGF E a b = _
  have ha := companionGF_eq_X_pow_mul_zero_row_add E h b a.1 a.2
  rw [Fin.eta] at ha
  rw [ha, ite_eq_right (by omega), add_zero, mul_left_comm,
    denomPoly_mul_companionGF_zero_row E h b, ite_eq_right (by omega), coe_sum_monomial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc] at hℓ
  rw [mul_left_comm, ← pow_add, show (a : ℕ) + (ℓ - (b : ℕ)) = (a : ℕ) + ℓ - (b : ℕ) by omega]

/-- Combined Chen-Louck entrywise generating function formula for powers of `companionQ E`. -/
theorem companionQ_pow_generatingFunction (E : LinearRecurrence R) (h : 0 < E.order)
    (a b : Fin E.order) :
    (E.denomPoly : R⟦X⟧) * PowerSeries.mk (fun n ↦ (companionQ E ^ n) a b) =
      if (b : ℕ) ≤ (a : ℕ) then
        ((Polynomial.X ^ ((a : ℕ) - (b : ℕ)) *
          (1 - ∑ ℓ ∈ Finset.Icc 1 (b : ℕ), Polynomial.monomial ℓ (paperCoeff E ℓ)) : R[X]) :
          R⟦X⟧)
      else
        ((∑ ℓ ∈ Finset.Icc ((b : ℕ) + 1) E.order,
          Polynomial.monomial ((a : ℕ) + ℓ - (b : ℕ)) (paperCoeff E ℓ) : R[X]) : R⟦X⟧) := by
  split_ifs with hab
  · exact companionQ_pow_generatingFunction_of_le E h hab
  · exact companionQ_pow_generatingFunction_of_lt E h (Nat.lt_of_not_le hab)

private lemma X_pow_mul_companionGF_eq (E : LinearRecurrence R) (h : 0 < E.order)
    (a b : Fin E.order) {P : R[X]}
    (hGF : (E.denomPoly : R⟦X⟧) * PowerSeries.mk (fun k ↦ (companionQ E ^ k) a b) =
      (P : R⟦X⟧)) :
    PowerSeries.X ^ (E.order - 1) * PowerSeries.mk (fun k ↦ (companionQ E ^ k) a b) =
      (P : R⟦X⟧) * PowerSeries.mk (nacciSeq E) := by
  rw [← E.isUnit_coe_denomPoly.mul_right_inj]
  calc (E.denomPoly : R⟦X⟧) * (PowerSeries.X ^ (E.order - 1) *
        PowerSeries.mk (fun k ↦ (companionQ E ^ k) a b))
      = PowerSeries.X ^ (E.order - 1) * ((E.denomPoly : R⟦X⟧) *
          PowerSeries.mk (fun k ↦ (companionQ E ^ k) a b)) := by ring
    _ = PowerSeries.X ^ (E.order - 1) * (P : R⟦X⟧) := by rw [hGF]
    _ = (E.denomPoly : R⟦X⟧) * ((P : R⟦X⟧) * PowerSeries.mk (nacciSeq E)) := by
          rw [← mul_left_comm, mul_comm (P : R⟦X⟧), denomPoly_mul_mk_nacciSeq E h]

/-- Explicit expression for the `(a, b)` entry of `companionQ E ^ n` (`n ≥ E.order`) in terms
of `nacciSeq E`. -/
theorem companionQ_pow_apply_eq_sum_nacciSeq (E : LinearRecurrence R) (h : 0 < E.order)
    (a b : Fin E.order) {n : ℕ} (hn : E.order ≤ n) :
    (companionQ E ^ n) a b =
      ∑ ℓ ∈ Finset.Icc ((b : ℕ) + 1) E.order,
        paperCoeff E ℓ * nacciSeq E (n + E.order - 1 + (b : ℕ) - (a : ℕ) - ℓ) := by
  have ha_lt := a.isLt; have hb_lt := b.isLt
  rcases le_or_gt (b : ℕ) (a : ℕ) with hab | hab
  · have hcoeff := congrArg (PowerSeries.coeff (n + (E.order - 1)))
      (X_pow_mul_companionGF_eq E h a b (companionQ_pow_generatingFunction_of_le E h hab))
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_one, coe_sum_monomial, mul_sub,
      mul_one, Finset.mul_sum, sub_mul, Finset.sum_mul, map_sub, map_sum] at hcoeff
    have hterm0 : PowerSeries.coeff (n + (E.order - 1))
        (PowerSeries.X ^ ((a : ℕ) - (b : ℕ)) * PowerSeries.mk (nacciSeq E)) =
        nacciSeq E (n + E.order - 1 + (b : ℕ) - (a : ℕ)) := by
      rw [show n + (E.order - 1) = (n + E.order - 1 + (b : ℕ) - (a : ℕ)) + ((a : ℕ) - (b : ℕ))
        by omega, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    have hterm1 : (∑ ℓ ∈ Finset.Icc 1 (b : ℕ), PowerSeries.coeff (n + (E.order - 1))
        (PowerSeries.X ^ ((a : ℕ) - (b : ℕ)) * (PowerSeries.C (paperCoeff E ℓ) *
          PowerSeries.X ^ ℓ) * PowerSeries.mk (nacciSeq E))) = ∑ ℓ ∈ Finset.Icc 1 (b : ℕ),
        paperCoeff E ℓ * nacciSeq E (n + E.order - 1 + (b : ℕ) - (a : ℕ) - ℓ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Icc] at hℓ
      rw [show PowerSeries.X ^ ((a : ℕ) - (b : ℕ)) * (PowerSeries.C (paperCoeff E ℓ) *
          PowerSeries.X ^ ℓ) * PowerSeries.mk (nacciSeq E) = PowerSeries.C (paperCoeff E ℓ) *
          (PowerSeries.X ^ ((a : ℕ) - (b : ℕ) + ℓ) * PowerSeries.mk (nacciSeq E)) by
            rw [pow_add]; ring,
        PowerSeries.coeff_C_mul, show n + (E.order - 1) =
          (n + E.order - 1 + (b : ℕ) - (a : ℕ) - ℓ) + ((a : ℕ) - (b : ℕ) + ℓ) by omega,
        PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    have hrec := nacciSeq_add_order E (n + E.order - 1 + (b : ℕ) - (a : ℕ) - E.order)
    rw [show (n + E.order - 1 + (b : ℕ) - (a : ℕ) - E.order) + E.order =
      n + E.order - 1 + (b : ℕ) - (a : ℕ) by omega] at hrec
    rwa [hterm0, hterm1, hrec, sum_Icc_split hb_lt.le, add_sub_cancel_left] at hcoeff
  · have hcoeff := congrArg (PowerSeries.coeff (n + (E.order - 1)))
      (X_pow_mul_companionGF_eq E h a b (companionQ_pow_generatingFunction_of_lt E h hab))
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk, coe_sum_monomial,
      Finset.sum_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Icc] at hℓ
    rw [mul_assoc, PowerSeries.coeff_C_mul, show n + (E.order - 1) =
        (n + E.order - 1 + (b : ℕ) - (a : ℕ) - ℓ) + ((a : ℕ) + ℓ - (b : ℕ)) by omega,
      PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]

end CompanionGeneratingFunction

section MainTermsAndGeneratingFormula

variable {R : Type*} [CommRing R]

private lemma companionQ_mulVec_revWindow (E : LinearRecurrence R) {u : ℕ → R}
    (hu : E.IsSolution u) (m : ℕ) :
    (companionQ E).mulVec (fun j : Fin E.order ↦ u (m + (Fin.rev j : ℕ))) =
      fun i : Fin E.order ↦ u (m + 1 + (Fin.rev i : ℕ)) := by
  ext i; rw [Matrix.mulVec, dotProduct]
  have hi_lt := i.isLt; have hrev_i : (Fin.rev i : ℕ) = E.order - ((i : ℕ) + 1) := Fin.val_rev i
  by_cases hi0 : (i : ℕ) = 0
  · have hsum : (∑ j : Fin E.order, companionQ E i j * u (m + (Fin.rev j : ℕ))) =
        ∑ ℓ ∈ Finset.Icc 1 E.order, paperCoeff E ℓ * u (m + E.order - ℓ) := by
      rw [← sum_fin_shift_eq_sum_Icc E.order (fun ℓ ↦ paperCoeff E ℓ * u (m + E.order - ℓ))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj_lt := j.isLt
      rw [companionQ_zero_row E hi0, Fin.val_rev j, Nat.add_sub_assoc (by omega)]
    rw [hsum, ← (isSolution_iff_sum_paperCoeff E u).mp hu m, hrev_i, hi0]; congr 1; omega
  · have hpred_lt : (i : ℕ) - 1 < E.order := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, hpred_lt⟩]
    · have hrev_pred : (Fin.rev ⟨(i : ℕ) - 1, hpred_lt⟩ : ℕ) = E.order - (i : ℕ) := by
        rw [Fin.val_rev]; dsimp only; omega
      rw [companionQ_succ_row E hi0, ite_eq_left (by dsimp only; omega), one_mul, hrev_pred,
        hrev_i]
      congr 1; omega
    · intro j _ hne
      rw [companionQ_succ_row E hi0,
        ite_eq_right (fun hval ↦ hne (Fin.ext (by dsimp only; omega))), zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma companionQ_pow_mulVec_revWindow (E : LinearRecurrence R) {u : ℕ → R}
    (hu : E.IsSolution u) (n : ℕ) :
    (companionQ E ^ n).mulVec (fun j : Fin E.order ↦ u (Fin.rev j : ℕ)) =
      fun i : Fin E.order ↦ u (n + (Fin.rev i : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, companionQ_mulVec_revWindow E hu n]

/-- Representation of any solution `c` of `E` at `n ≥ E.order` as a linear combination of the
initial values and shifted `nacciSeq E` terms. -/
theorem sol_eq_sum_nacciSeq (E : LinearRecurrence R) {c : ℕ → R}
    (hc : E.IsSolution c) {n : ℕ} (hn : E.order ≤ n) :
    c n =
      ∑ k ∈ Finset.range E.order, c k *
        ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
          paperCoeff E ℓ * nacciSeq E (n + E.order - 1 - k - ℓ) := by
  rcases Nat.eq_zero_or_pos E.order with h0 | h
  · have hcn := hc n
    rw [Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)] at hcn
    simp only [h0, add_zero, Finset.range_zero, Finset.sum_empty] at hcn ⊢
    exact hcn
  · let e : Fin E.order → ℕ → R := fun k ↦ E.mkSol (Pi.single k 1)
    have he_sol (k : Fin E.order) : E.IsSolution (e k) := E.is_sol_mkSol _
    have he_init (k j : Fin E.order) : e k j = if j = k then 1 else 0 := by
      change E.mkSol (Pi.single k 1) j = _; rw [E.mkSol_eq_init, Pi.single_apply]
    let v : ℕ → R := fun m ↦ ∑ k : Fin E.order, c k * e k m
    have hv_sol : E.IsSolution v := by
      have hvec : v = (∑ k : Fin E.order,
          c k • (⟨e k, (E.is_sol_iff_mem_solSpace _).mp (he_sol k)⟩ : E.solSpace)).1 := by
        ext m; simp [v, Finset.sum_apply]
      exact (E.is_sol_iff_mem_solSpace v).mpr (hvec ▸ Submodule.coe_mem _)
    have hcv : c = v := by
      rw [E.eq_iff_eqOn_range_order c v hc hv_sol]
      intro m hm; rw [Finset.mem_coe, Finset.mem_range] at hm
      change c m = ∑ k : Fin E.order, c k * e k (⟨m, hm⟩ : Fin E.order)
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · rw [he_init, ite_eq_left rfl, mul_one]
      · intro k _ hne; rw [he_init k ⟨m, hm⟩,
          ite_eq_right (fun heq ↦ hne (Fin.ext (congrArg Fin.val heq).symm)), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have he_entry (k : Fin E.order) :
        e k n = (companionQ E ^ n) ⟨E.order - 1, Nat.sub_lt h one_pos⟩ (Fin.rev k) := by
      have hmul := congrFun (companionQ_pow_mulVec_revWindow E (he_sol k) n)
        ⟨E.order - 1, Nat.sub_lt h one_pos⟩
      have hrev_last : (Fin.rev ⟨E.order - 1, Nat.sub_lt h one_pos⟩ : ℕ) = 0 := by
        rw [Fin.val_rev]; dsimp only; omega
      rw [hrev_last, add_zero] at hmul
      rw [← hmul, Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.rev k)]
      · rw [he_init k (Fin.rev (Fin.rev k)), Fin.rev_rev, ite_eq_left rfl, mul_one]
      · intro j _ hne; rw [he_init k (Fin.rev j),
          ite_eq_right (fun hrev ↦ hne (by rw [← hrev, Fin.rev_rev])), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have he_nacci (k : Fin E.order) :
        e k n = ∑ ℓ ∈ Finset.Icc (E.order - (k : ℕ)) E.order,
          paperCoeff E ℓ * nacciSeq E (n + E.order - 1 - (k : ℕ) - ℓ) := by
      rw [he_entry k, companionQ_pow_apply_eq_sum_nacciSeq E h _ _ hn]
      have hk_lt := k.isLt
      have hrev_k : (Fin.rev k : ℕ) = E.order - ((k : ℕ) + 1) := Fin.val_rev k
      rw [show (Fin.rev k : ℕ) + 1 = E.order - (k : ℕ) by omega]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by congr 2; rw [hrev_k]; dsimp only; omega
    rw [congrFun hcv n]
    simp only [v, he_nacci]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ c k * ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
      paperCoeff E ℓ * nacciSeq E (n + E.order - 1 - k - ℓ)) E.order

/-- Explicit numerator polynomial for the generating function of a linear recurrence solution. -/
noncomputable def paperGFNum (E : LinearRecurrence R) (c : ℕ → R) : R[X] :=
  (∑ k ∈ Finset.range E.order, Polynomial.C (c k) *
    ∑ ℓ ∈ Finset.Icc (E.order - k) E.order, Polynomial.monomial (k + ℓ) (paperCoeff E ℓ)) +
    E.denomPoly * ∑ k ∈ Finset.range E.order, Polynomial.monomial k (c k)

/-- Unfolding identity for `paperGFNum`. -/
theorem paperGFNum_def (E : LinearRecurrence R) (c : ℕ → R) :
    paperGFNum E c =
      (∑ k ∈ Finset.range E.order, Polynomial.C (c k) *
        ∑ ℓ ∈ Finset.Icc (E.order - k) E.order, Polynomial.monomial (k + ℓ) (paperCoeff E ℓ)) +
        E.denomPoly * ∑ k ∈ Finset.range E.order, Polynomial.monomial k (c k) := by
  rfl

/-- Generating function denominator-cleared identity expressed via `paperGFNum`. -/
theorem denomPoly_mul_mk_eq_paperGFNum (E : LinearRecurrence R) {c : ℕ → R}
    (hc : E.IsSolution c) :
    (E.denomPoly : R⟦X⟧) * PowerSeries.mk c = (paperGFNum E c : R⟦X⟧) := by
  rcases Nat.eq_zero_or_pos E.order with h0 | hpos
  · have hc0 : PowerSeries.mk c = 0 := by
      ext m; have hm := hc m
      rw [Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (h0 ▸ i)] at hm
      simp only [h0, add_zero] at hm; simp [hm]
    simp [paperGFNum_def, h0, hc0]
  · let tail : R⟦X⟧ := ∑ k ∈ Finset.range E.order, PowerSeries.C (c k) *
      ∑ ℓ ∈ Finset.Icc (E.order - k) E.order, PowerSeries.C (paperCoeff E ℓ) *
        PowerSeries.X ^ (k + ℓ - (E.order - 1)) * PowerSeries.mk (nacciSeq E)
    have hsplit : PowerSeries.mk c =
        ((∑ k ∈ Finset.range E.order, Polynomial.monomial k (c k) : R[X]) : R⟦X⟧) + tail := by
      ext m
      rw [map_add, PowerSeries.coeff_mk, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      simp_rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
        PowerSeries.monomial_eq_C_mul_X_pow]
      rw [map_sum]
      by_cases hm : m < E.order
      · have hhead : (∑ k ∈ Finset.range E.order,
            PowerSeries.coeff m (PowerSeries.C (c k) * PowerSeries.X ^ k)) = c m := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm; rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hkm.symm]
          · intro hmem; exact (hmem (Finset.mem_range.mpr hm)).elim
        have htail0 : PowerSeries.coeff m tail = 0 := by
          simp only [tail, map_sum, PowerSeries.coeff_C_mul]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          suffices ∑ ℓ ∈ Finset.Icc (E.order - k) E.order, PowerSeries.coeff m
              (PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (k + ℓ - (E.order - 1)) *
                PowerSeries.mk (nacciSeq E)) = 0 by rw [this, mul_zero]
          refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
          rw [Finset.mem_Icc] at hℓ
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
            PowerSeries.coeff_mk]
          split_ifs
          · rw [nacciSeq_lt (by omega), mul_zero]
          · rw [mul_zero]
        rw [hhead, htail0, add_zero]
      · have hle : E.order ≤ m := not_lt.mp hm
        have hhead0 : (∑ k ∈ Finset.range E.order,
            PowerSeries.coeff m (PowerSeries.C (c k) * PowerSeries.X ^ k)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega)]
        have htail_eq : PowerSeries.coeff m tail = ∑ k ∈ Finset.range E.order, c k *
            ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
              paperCoeff E ℓ * nacciSeq E (m + E.order - 1 - k - ℓ) := by
          simp only [tail, map_sum, PowerSeries.coeff_C_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk; congr 1
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [Finset.mem_Icc] at hℓ; rw [mul_assoc, PowerSeries.coeff_C_mul]
          nth_rw 1 [show m = (m + E.order - 1 - k - ℓ) + (k + ℓ - (E.order - 1)) by omega]
          rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
        rw [hhead0, zero_add, htail_eq, sol_eq_sum_nacciSeq E hc hle]
    have hmul_tail : (E.denomPoly : R⟦X⟧) * tail =
        ((∑ k ∈ Finset.range E.order, Polynomial.C (c k) *
          ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
            Polynomial.monomial (k + ℓ) (paperCoeff E ℓ) : R[X]) : R⟦X⟧) := by
      simp only [tail]; rw [Finset.mul_sum]
      conv_rhs => rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
        coe_sum_monomial, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [Finset.mem_Icc] at hℓ
      have hpow : (k + ℓ - (E.order - 1)) + (E.order - 1) = k + ℓ := by omega
      rw [show (E.denomPoly : R⟦X⟧) * (PowerSeries.C (c k) * (PowerSeries.C (paperCoeff E ℓ) *
          PowerSeries.X ^ (k + ℓ - (E.order - 1)) * PowerSeries.mk (nacciSeq E))) =
          PowerSeries.C (c k) * (PowerSeries.C (paperCoeff E ℓ) * PowerSeries.X ^ (k + ℓ -
            (E.order - 1)) * ((E.denomPoly : R⟦X⟧) * PowerSeries.mk (nacciSeq E))) by ring,
        denomPoly_mul_mk_nacciSeq E hpos, mul_assoc, ← pow_add, hpow]
    rw [hsplit, mul_add, hmul_tail, paperGFNum_def, Polynomial.coe_add, Polynomial.coe_mul,
      add_comm]

/-- Closed-form power series identity for a solution `c` of `E` via `paperGFNum`. -/
theorem mk_eq_paperGFNum_mul_inv (E : LinearRecurrence R) {c : ℕ → R} (hc : E.IsSolution c) :
    PowerSeries.mk c = (paperGFNum E c : R⟦X⟧) * ↑(E.isUnit_coe_denomPoly.unit⁻¹) := by
  have hinv : (E.denomPoly : R⟦X⟧) * ↑(E.isUnit_coe_denomPoly.unit⁻¹) = 1 := by
    have h := Units.mul_inv E.isUnit_coe_denomPoly.unit; rwa [IsUnit.unit_spec] at h
  rw [← denomPoly_mul_mk_eq_paperGFNum E hc, mul_right_comm, hinv, one_mul]

/-- The explicit numerator polynomial `paperGFNum E c` agrees identically with `E.numeratorPoly c`
for every sequence `c : ℕ → R`. -/
theorem paperGFNum_eq_numeratorPoly (E : LinearRecurrence R) (c : ℕ → R) :
    paperGFNum E c = E.numeratorPoly c := by
  ext m
  by_cases hm : m < E.order
  · rw [E.coeff_numeratorPoly_of_lt _ hm, paperGFNum_def, Polynomial.coeff_add]
    have hfirst : (∑ k ∈ Finset.range E.order, Polynomial.C (c k) *
        ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
          Polynomial.monomial (k + ℓ) (paperCoeff E ℓ)).coeff m = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_C_mul, finsetSum_coeff, Finset.sum_eq_zero, mul_zero]
      intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
    rw [hfirst, zero_add, ← Polynomial.coeff_coe, Polynomial.coe_mul,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have hx2 : x.2 < E.order := by omega
    congr 1
    rw [Polynomial.coeff_coe, finsetSum_coeff, PowerSeries.coeff_mk, Finset.sum_eq_single x.2]
    · simp
    · intro k _ hne; rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne.symm]
    · intro hmem; exact (hmem (Finset.mem_range.mpr hx2)).elim
  · have hle : E.order ≤ m := not_lt.mp hm
    rw [E.coeff_numeratorPoly_of_le _ hle, paperGFNum_def, Polynomial.coeff_add,
      denomPoly_eq_one_sub_sum_paperCoeff, sub_mul, one_mul, Polynomial.coeff_sub]
    have hzero : (∑ k ∈ Finset.range E.order, Polynomial.monomial k (c k)).coeff m = 0 := by
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
    rw [hzero, zero_sub, ← sub_eq_add_neg, sub_eq_zero, finsetSum_coeff, Finset.mul_sum,
      finsetSum_coeff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Polynomial.coeff_C_mul, finsetSum_coeff, Finset.mul_sum, Finset.sum_mul, finsetSum_coeff]
    have hsub : Finset.Icc (E.order - k) E.order ⊆ Finset.Icc 1 E.order := by
      intro ℓ hℓ; simp only [Finset.mem_Icc] at hℓ ⊢; omega
    have hcoeff_eq (ℓ : ℕ) : c k * (Polynomial.monomial (k + ℓ) (paperCoeff E ℓ)).coeff m =
        (Polynomial.monomial ℓ (paperCoeff E ℓ) * Polynomial.monomial k (c k)).coeff m := by
      rw [Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial,
        Finsupp.single_apply, Finsupp.single_apply, add_comm ℓ k, mul_comm (c k)]
      split_ifs <;> ring
    simp_rw [hcoeff_eq]
    refine Finset.sum_subset hsub fun ℓ hℓ hnot ↦ ?_
    simp only [Finset.mem_Icc] at hℓ hnot
    rw [Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial,
      Finsupp.single_eq_of_ne (by omega)]

end MainTermsAndGeneratingFormula

end Papers.arxiv_2408_12660
