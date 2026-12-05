module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Valuations

import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# The Product Case `n = m * q` for Truncated Logarithmic Polynomials

This module formalizes Section 4 and the main product-case theorem of `arXiv:2401.14138v1`:
for a fixed positive integer `m` and prime `q > m` with `m * q ≡ 1 (mod 4)` outside the finite
exceptional set `exceptionalPrimes m`, the integral resultant `P (m * q)` is coprime to `q` and
`(truncLogPoly (m * q)).discr` is not a rational square. Consequently, for any `m ≥ 1`, only
finitely many primes `q` with `m * q ≡ 1 (mod 4)` can make `(truncLogPoly (m * q)).discr` a square.

## Main declarations

* `Papers.«arxiv-2401.14138».discr_truncLogPoly_mul_of_mod_four_eq_one`: the positive-sign
  discriminant formula when `(m * q) % 4 = 1`.
* `Papers.«arxiv-2401.14138».intXPoly`, `Papers.«arxiv-2401.14138».eval_one_intXPoly`,
  `Papers.«arxiv-2401.14138».lcmUpto_pow_mul_X_eq_resultant`,
  `Papers.«arxiv-2401.14138».lcmUpto_mul_Y`: cleared-denominator integral expressions for `X m`
  and `Y m`.
* `Papers.«arxiv-2401.14138».not_dvd_den_X_of_lt`,
  `Papers.«arxiv-2401.14138».not_dvd_den_Y_of_lt`: `q`-integrality of `X m` and `Y m` for primes
  `q > m`.
* `Papers.«arxiv-2401.14138».P_mul_prime_zmod_eq`: the congruence modulo `q` for `P (m * q)` in
  terms of `Nat.lcmUpto (m * q) / q`, `X m`, and `Y m`.
* `Papers.«arxiv-2401.14138».not_dvd_P_mul_prime`: non-divisibility `¬ (q : ℤ) ∣ P (m * q)`
  outside `exceptionalPrimes m`.
* `Papers.«arxiv-2401.14138».not_isSquare_discr_mul_prime`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_mul_prime_of_lt`: repaired product-case
  non-squareness theorems for primes `q > m` outside `exceptionalPrimes m`.
* `Papers.«arxiv-2401.14138».finite_isSquare_discr_mul_prime`,
  `Papers.«arxiv-2401.14138».eventually_not_isSquare_discr_mul_prime`: finiteness of exceptional
  primes `q` for each `m ≥ 1`.

## Source correspondence

* `\eqref{discFmq}`: `Papers.«arxiv-2401.14138».discr_truncLogPoly_mul_of_mod_four_eq_one`.
* Section 4 integrality and congruence mod `q`: `Papers.«arxiv-2401.14138».intXPoly`,
  `Papers.«arxiv-2401.14138».lcmUpto_pow_mul_X_eq_resultant`,
  `Papers.«arxiv-2401.14138».lcmUpto_mul_Y`, `Papers.«arxiv-2401.14138».not_dvd_den_X_of_lt`,
  `Papers.«arxiv-2401.14138».not_dvd_den_Y_of_lt`,
  `Papers.«arxiv-2401.14138».P_mul_prime_zmod_eq`.
* `\label{mainthm2restated}` (repaired with `m < q`):
  `Papers.«arxiv-2401.14138».not_dvd_P_mul_prime`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_mul_prime`.
* `\label{mainthm2}`: `Papers.«arxiv-2401.14138».finite_isSquare_discr_mul_prime`,
  `Papers.«arxiv-2401.14138».eventually_not_isSquare_discr_mul_prime`.

## Formalization notes

* `\label{mainthm2restated}` in `main.tex` omits the hypothesis `m < q` (explicitly noted by the
  authors in Section 5, where `m = 7, q = 3` gives `v_3(P_{21}) = 5 > 0`), and the displayed
  definition of `E_m` writes `v_ℓ(X(m)) > 0, v_ℓ(Y(m)) > 0` rather than a disjunction `∨`; the
  formalization includes `m < q` and uses the union `exceptionalPrimes m` from `Defs.lean`.
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Discriminant formula for `m * q ≡ 1 (mod 4)` -/

/-- When `1 ≤ m`, `1 ≤ q`, and `(m * q) % 4 = 1`, the sign `(-1) ^ (n * (n - 1) / 2)` is `+1`,
yielding the simplified discriminant formula for `truncLogPoly (m * q)`. -/
theorem discr_truncLogPoly_mul_of_mod_four_eq_one {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hmod : (m * q) % 4 = 1) :
    (truncLogPoly (m * q)).discr =
      ((m * q : ℚ) / (Nat.lcmUpto (m * q) : ℚ) ^ (m * q - 1)) * (P (m * q) : ℚ) := by
  have heven : Even ((m * q) * (m * q - 1) / 2) := by
    refine ⟨(m * q) * ((m * q) / 4), ?_⟩
    have hpred : m * q - 1 = 4 * (m * q / 4) := by omega
    have hprod : (m * q) * (m * q - 1) = 2 * (2 * ((m * q) * (m * q / 4))) := by
      rw [hpred]; ring
    rw [hprod, Nat.mul_div_cancel_left _ (by decide)]
    ring
  rw [discr_truncLogPoly (Nat.mul_pos hm hq), heven.neg_one_pow, one_mul]
  push_cast
  rfl

/-! ### Integer scaling and `q`-integrality of `X m` and `Y m` -/

/-- Cleared-denominator integer polynomial `L_m * (1/m + ∑_{j=1}^{m-1} x^j / j)` in `ℤ[X]`. -/
noncomputable def intXPoly (m : ℕ) : ℤ[X] :=
  C ((Nat.lcmUpto m / m : ℕ) : ℤ) +
    ∑ j ∈ Finset.Ico 1 m, C ((Nat.lcmUpto m / j : ℕ) : ℤ) * Polynomial.X ^ j

theorem intXPoly_def (m : ℕ) :
    intXPoly m = C ((Nat.lcmUpto m / m : ℕ) : ℤ) +
      ∑ j ∈ Finset.Ico 1 m, C ((Nat.lcmUpto m / j : ℕ) : ℤ) * Polynomial.X ^ j := by
  unfold intXPoly; rfl

@[simp] theorem intXPoly_zero : intXPoly 0 = 0 := by simp [intXPoly_def]

@[simp] theorem intXPoly_one : intXPoly 1 = 1 := by simp [intXPoly_def]

/-- The `k`-th coefficient of `intXPoly m`. -/
theorem coeff_intXPoly (m k : ℕ) :
    (intXPoly m).coeff k = if k = 0 then ((Nat.lcmUpto m / m : ℕ) : ℤ)
      else if k < m then ((Nat.lcmUpto m / k : ℕ) : ℤ) else 0 := by
  simp only [intXPoly_def, coeff_add, coeff_C, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · by_cases hkm : k < m <;> simp [hk, hkm, show 1 ≤ k by omega]

/-- The degree of `intXPoly m` is at most `m - 1`. -/
theorem natDegree_intXPoly_le (m : ℕ) : (intXPoly m).natDegree ≤ m - 1 :=
  (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_Ico] at hj; omega)))

/-- Evaluating `intXPoly m` at `1` gives `∑ k ∈ Finset.Icc 1 m, (Nat.lcmUpto m / k : ℕ)` for
`1 ≤ m`. -/
@[simp] theorem eval_one_intXPoly {m : ℕ} (hm : 1 ≤ m) :
    (intXPoly m).eval 1 = ∑ k ∈ Finset.Icc 1 m, ((Nat.lcmUpto m / k : ℕ) : ℤ) := by
  rw [intXPoly_def, eval_add, eval_C, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hm]
  ring

private theorem map_intXPoly_rat (m : ℕ) :
    (intXPoly m).map (Int.castRingHom ℚ) =
      C (Nat.lcmUpto m : ℚ) *
        (C ((1 : ℚ) / m) + ∑ j ∈ Finset.Ico 1 m, C ((1 : ℚ) / j) * Polynomial.X ^ j) := by
  rw [intXPoly_def, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C, mul_add,
    Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj ↦ ?_)
  · rw [← C_mul]
    congr 1
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hdvd : m ∣ Nat.lcmUpto m := Nat.dvd_lcmUpto (Nat.pos_of_ne_zero hm) le_rfl
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_div hdvd hm0, mul_one_div]
  · rw [Finset.mem_Ico] at hj
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X, ← mul_assoc, ← C_mul]
    have hdvd : j ∣ Nat.lcmUpto m := Nat.dvd_lcmUpto hj.1 hj.2.le
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_div hdvd hj0, mul_one_div]

/-- Integer scaling relation for `X m`: multiplying by `(Nat.lcmUpto m) ^ (m - 1)` yields the
integral resultant of `truncLogDerivPoly m` and `intXPoly m`. -/
theorem lcmUpto_pow_mul_X_eq_resultant (m : ℕ) :
    (Nat.lcmUpto m : ℚ) ^ (m - 1) * X m =
      ((truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1) : ℚ) := by
  let g : ℚ[X] := C ((1 : ℚ) / m) + ∑ j ∈ Finset.Ico 1 m, C ((1 : ℚ) / j) * Polynomial.X ^ j
  have hX : X m = ((truncLogDerivPoly m).map (Int.castRingHom ℚ)).resultant g := X_def m
  change _ = (Int.castRingHom ℚ) ((truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1))
  rw [← resultant_map_map, map_intXPoly_rat, resultant_C_mul_right]
  rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
  · obtain rfl : m = 0 := by omega
    simp
  · simp
  · have hm1 : 1 ≤ m := by omega
    have hdeg_f : ((truncLogDerivPoly m).map (Int.castRingHom ℚ)).natDegree = m - 1 := by
      rw [(monic_truncLogDerivPoly hm1).natDegree_map, natDegree_truncLogDerivPoly]
    have hdeg_g : g.natDegree = m - 1 := by
      refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_add_le _ _).trans (max_le (by simp)
        (natDegree_sum_le_of_forall_le _ _ fun j hj ↦
          (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_Ico] at hj; omega)))) ?_
      simp only [g, coeff_add, coeff_C, show m - 1 ≠ 0 by omega, ↓reduceIte, zero_add,
        finsetSum_coeff, coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single (m - 1)
        (fun j _ hjne ↦ ite_eq_right (Ne.symm hjne))
        (fun hmem ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem)]
      simp [show m - 1 ≠ 0 by omega]
    have hX' : X m =
        ((truncLogDerivPoly m).map (Int.castRingHom ℚ)).resultant g (m - 1) (m - 1) := by
      nth_rw 1 [← hdeg_f]
      nth_rw 1 [← hdeg_g]
      exact hX
    rw [hX']

/-- Integer scaling relation for `Y m`: multiplying by `Nat.lcmUpto m` yields the integer sum
`∑ k ∈ Finset.Icc 1 m, Nat.lcmUpto m / k`. -/
theorem lcmUpto_mul_Y (m : ℕ) :
    (Nat.lcmUpto m : ℚ) * Y m =
      ((∑ k ∈ Finset.Icc 1 m, ((Nat.lcmUpto m / k : ℕ) : ℤ) : ℤ) : ℚ) := by
  rw [Y_def, harmonic_eq_sum_Icc, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Int.cast_natCast, Nat.cast_div (Nat.dvd_lcmUpto hk.1 hk.2)
    (Nat.cast_ne_zero.mpr (by omega)), ← div_eq_mul_inv]

private theorem padicValRat_nonneg_of_nat_mul_eq_int {q a : ℕ} {b : ℤ} {r : ℚ}
    (hq : q.Prime) (hr : r ≠ 0) (ha : ¬ q ∣ a) (heq : (a : ℚ) * r = (b : ℚ)) :
    0 ≤ padicValRat q r := by
  have : Fact q.Prime := ⟨hq⟩
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fun h ↦ ha (h ▸ dvd_zero q)
  have hb0 : (b : ℚ) ≠ 0 := by
    intro hb; rw [hb] at heq
    exact (mul_ne_zero ha0 hr) heq
  have hdiv : r = (b : ℚ) / (a : ℚ) := (eq_div_iff ha0).mpr (by rw [mul_comm, heq])
  rw [hdiv, padicValRat.div hb0 ha0, padicValRat.of_int, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd ha, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

private theorem not_dvd_den_of_padicValRat_nonneg {q : ℕ} {r : ℚ}
    (hq : q.Prime) (hnonneg : 0 ≤ padicValRat q r) : ¬ q ∣ r.den := by
  intro hqd
  have : Fact q.Prime := ⟨hq⟩
  have hpos : 0 < multiplicity q r.den := one_le_multiplicity_of_dvd r.den_nz hqd
  have hzero : padicValInt q r.num = 0 := by
    rw [padicValInt]
    exact (Rat.num_or_den_zero_padicVal r hq).resolve_right hpos.ne'
  rw [padicValRat_def, hzero, Nat.cast_zero, zero_sub] at hnonneg
  omega

/-- For `1 ≤ m` and a prime `q > m`, `q` does not divide the denominator of `X m`. -/
theorem not_dvd_den_X_of_lt {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q) :
    ¬ q ∣ (X m).den := by
  have hL : ¬ q ∣ Nat.lcmUpto m := by rwa [hq.dvd_lcmUpto_iff, not_le]
  have hLpow : ¬ q ∣ Nat.lcmUpto m ^ (m - 1) := fun hd ↦ hL (hq.dvd_of_dvd_pow hd)
  have heq : ((Nat.lcmUpto m ^ (m - 1) : ℕ) : ℚ) * X m =
      (((truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1) : ℤ) : ℚ) := by
    simpa [Nat.cast_pow] using lcmUpto_pow_mul_X_eq_resultant m
  exact not_dvd_den_of_padicValRat_nonneg hq
    (padicValRat_nonneg_of_nat_mul_eq_int hq (X_ne_zero hm) hLpow heq)

/-- For `1 ≤ m` and a prime `q > m`, `q` does not divide the denominator of `Y m`. -/
theorem not_dvd_den_Y_of_lt {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q) :
    ¬ q ∣ (Y m).den := by
  have hL : ¬ q ∣ Nat.lcmUpto m := by rwa [hq.dvd_lcmUpto_iff, not_le]
  exact not_dvd_den_of_padicValRat_nonneg hq
    (padicValRat_nonneg_of_nat_mul_eq_int hq (Y_pos hm).ne' hL (lcmUpto_mul_Y m))

/-! ### Section 4 congruence modulo `q` for `P (m * q)` -/

private theorem zmod_lcmUpto_div_mul {m q j : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ((Nat.lcmUpto (m * q) / (j * q) : ℕ) : ZMod q) =
      ((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q) * (Nat.lcmUpto m : ZMod q)⁻¹ *
        ((Nat.lcmUpto m / j : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hLmq_dvd : j * q ∣ Nat.lcmUpto (m * q) :=
    Nat.dvd_lcmUpto (Nat.mul_pos hj1 hq.pos) (Nat.mul_le_mul_right q hjm)
  have hq_dvd_Lmq : q ∣ Nat.lcmUpto (m * q) :=
    Nat.dvd_lcmUpto hq.pos (Nat.le_mul_of_pos_left q hm)
  have hj_dvd_Lmq_div_q : j ∣ Nat.lcmUpto (m * q) / q := by
    rw [Nat.dvd_div_iff_mul_dvd hq_dvd_Lmq, mul_comm q j]
    exact hLmq_dvd
  have hj_dvd_Lm : j ∣ Nat.lcmUpto m := Nat.dvd_lcmUpto hj1 hjm
  have hj_ndvd : ¬ q ∣ j := Nat.not_dvd_of_pos_of_lt hj1 (lt_of_le_of_lt hjm hmq)
  have hjz : (j : ZMod q) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hj_ndvd
  have hLm_ndvd : ¬ q ∣ Nat.lcmUpto m := by rwa [hq.dvd_lcmUpto_iff, not_le]
  have hLmz : (Nat.lcmUpto m : ZMod q) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hLm_ndvd
  have hrel1 : ((Nat.lcmUpto (m * q) / (j * q) : ℕ) : ZMod q) * (j : ZMod q) =
      ((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q) := by
    rw [mul_comm j q, ← Nat.div_div_eq_div_mul, ← Nat.cast_mul, Nat.div_mul_cancel hj_dvd_Lmq_div_q]
  have hrel2 : ((Nat.lcmUpto m / j : ℕ) : ZMod q) * (j : ZMod q) = (Nat.lcmUpto m : ZMod q) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hj_dvd_Lm]
  apply mul_right_cancel₀ hjz
  apply mul_right_cancel₀ hLmz
  calc
    ((Nat.lcmUpto (m * q) / (j * q) : ℕ) : ZMod q) * (j : ZMod q) * (Nat.lcmUpto m : ZMod q)
      = ((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q) * (Nat.lcmUpto m : ZMod q) := by rw [hrel1]
    _ = ((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q) * (Nat.lcmUpto m : ZMod q)⁻¹ *
          ((Nat.lcmUpto m / j : ℕ) : ZMod q) * (j : ZMod q) * (Nat.lcmUpto m : ZMod q) := by
        rw [mul_assoc _ _ (j : ZMod q), hrel2]
        field_simp [hLmz]

private theorem map_intTruncLogPoly_mul_eq {R : Type*} [CommRing R] {m q : ℕ}
    (ψ : ZMod q →+* R) (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q) :
    let ι : ℤ →+* R := ψ.comp (Int.castRingHom (ZMod q))
    let c : R := ψ (((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q) * (Nat.lcmUpto m : ZMod q)⁻¹)
    (intTruncLogPoly (m * q)).map ι =
      C c * ((intXPoly m).map ι).comp (Polynomial.X ^ q) +
        (truncLogDerivPoly (m * q)).map ι *
          (C (ψ ((Nat.lcmUpto (m * q) / (m * q) : ℕ) : ZMod q)) * (Polynomial.X - 1)) := by
  intro ι c
  have hq_dvd : q ∣ Nat.lcmUpto (m * q) :=
    Nat.dvd_lcmUpto hq.pos (Nat.le_mul_of_pos_left q hm)
  have hι_nat : ∀ n : ℕ, ι (n : ℤ) = ψ (n : ZMod q) := fun n ↦ by
    simp [ι]
  have hι_L : ι (Nat.lcmUpto (m * q) : ℤ) = 0 := by
    rw [hι_nat, (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd, map_zero]
  have hι_div : ∀ k ∈ Finset.Icc 1 (m * q), ¬ q ∣ k →
      ι ((Nat.lcmUpto (m * q) / k : ℕ) : ℤ) = 0 := fun k hk hnd ↦ by
    rw [Finset.mem_Icc] at hk
    have hkd : k ∣ Nat.lcmUpto (m * q) := Nat.dvd_lcmUpto hk.1 hk.2
    have hq_div : q ∣ Nat.lcmUpto (m * q) / k := by
      have : q ∣ k * (Nat.lcmUpto (m * q) / k) := by rw [Nat.mul_div_cancel' hkd]; exact hq_dvd
      exact (hq.dvd_mul.mp this).resolve_left hnd
    rw [hι_nat, (ZMod.natCast_eq_zero_iff _ q).mpr hq_div, map_zero]
  have hsplit : ∑ k ∈ Finset.Icc 1 (m * q),
      C (ι ((Nat.lcmUpto (m * q) / k : ℕ) : ℤ)) * Polynomial.X ^ k =
      ∑ j ∈ Finset.Icc 1 m, C (ι ((Nat.lcmUpto (m * q) / (j * q) : ℕ) : ℤ)) *
        Polynomial.X ^ (j * q) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (m * q)) (fun k ↦ q ∣ k)]
    have hzero : ∑ k ∈ (Finset.Icc 1 (m * q)).filter (fun k ↦ ¬ q ∣ k),
        C (ι ((Nat.lcmUpto (m * q) / k : ℕ) : ℤ)) * Polynomial.X ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_filter] at hk; rw [hι_div k hk.1 hk.2, C_0, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k / q)
      (fun k hk ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      refine ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hq.pos, ?_⟩
      exact Nat.div_le_of_le_mul (mul_comm q m ▸ hk.1.2)
    · rw [Finset.mem_filter] at ha hb
      rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
    · rw [Finset.mem_Icc] at hj
      refine ⟨j * q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hj.1 hq.pos, Nat.mul_le_mul_right q hj.2⟩, dvd_mul_left q j⟩, ?_⟩
      rw [Nat.mul_div_cancel _ hq.pos]
    · rw [Finset.mem_filter] at hk
      rw [Nat.div_mul_cancel hk.2]
  have hcomp : C c * ((intXPoly m).map ι).comp (Polynomial.X ^ q) =
      C (ι ((Nat.lcmUpto (m * q) / (m * q) : ℕ) : ℤ)) +
        ∑ j ∈ Finset.Ico 1 m, C (ι ((Nat.lcmUpto (m * q) / (j * q) : ℕ) : ℤ)) *
          Polynomial.X ^ (j * q) := by
    rw [intXPoly_def, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C,
      Polynomial.add_comp, Polynomial.C_comp, Polynomial.sum_comp, mul_add, ← C_mul,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j hj ↦ ?_)
    · congr 1
      rw [hι_nat, hι_nat, zmod_lcmUpto_div_mul hm hq hmq hm le_rfl, map_mul]
    · rw [Finset.mem_Ico] at hj
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
        ← mul_assoc, ← C_mul, ← pow_mul, mul_comm q j]
      congr 2
      rw [hι_nat, hι_nat, zmod_lcmUpto_div_mul hm hq hmq hj.1 hj.2.le, map_mul]
  have htel : (truncLogDerivPoly (m * q)).map ι * (Polynomial.X - 1) =
      Polynomial.X ^ (m * q) - 1 := by
    have hmap := congrArg (Polynomial.map ι) (X_sub_one_mul_truncLogDerivPoly (m * q))
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
      Polynomial.map_one] at hmap
    rw [mul_comm] at hmap
    exact hmap
  rw [intTruncLogPoly_def, Polynomial.map_add, Polynomial.map_C, hι_L, C_0, zero_add,
    Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, map_X]
  rw [hsplit, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hm, hcomp,
    show (truncLogDerivPoly (m * q)).map ι *
        (C (ψ ((Nat.lcmUpto (m * q) / (m * q) : ℕ) : ZMod q)) * (Polynomial.X - 1)) =
      C (ι ((Nat.lcmUpto (m * q) / (m * q) : ℕ) : ℤ)) * (Polynomial.X ^ (m * q) - 1) by
      rw [← mul_assoc, mul_right_comm ((truncLogDerivPoly (m * q)).map ι), htel, hι_nat]
      ring]
  ring

private theorem map_truncLogDerivPoly_mul {R : Type*} [CommRing R] [IsDomain R]
    (ι : ℤ →+* R) (m q : ℕ) :
    (truncLogDerivPoly (m * q)).map ι =
      (truncLogDerivPoly q).map ι * ((truncLogDerivPoly m).map ι).comp (Polynomial.X ^ q) := by
  have hne : (Polynomial.X - 1 : R[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  apply mul_left_cancel₀ hne
  have hmq : (Polynomial.X - 1) * (truncLogDerivPoly (m * q)).map ι =
      Polynomial.X ^ (m * q) - 1 := by
    have h := congrArg (Polynomial.map ι) (X_sub_one_mul_truncLogDerivPoly (m * q))
    simpa using h
  have hq : (Polynomial.X - 1) * (truncLogDerivPoly q).map ι = Polynomial.X ^ q - 1 := by
    have h := congrArg (Polynomial.map ι) (X_sub_one_mul_truncLogDerivPoly q)
    simpa using h
  have hm : (Polynomial.X - 1) * (truncLogDerivPoly m).map ι = Polynomial.X ^ m - 1 := by
    have h := congrArg (Polynomial.map ι) (X_sub_one_mul_truncLogDerivPoly m)
    simpa using h
  rw [hmq, ← mul_assoc, hq]
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (Polynomial.X ^ q)) hm
  simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.pow_comp] at hcomp
  rw [hcomp, ← pow_mul, mul_comm q m]

private theorem map_truncLogDerivPoly_prime {K : Type*} [Field K] {q : ℕ}
    (hq : q.Prime) [CharP K q] (ι : ℤ →+* K) :
    (truncLogDerivPoly q).map ι = (Polynomial.X - 1) ^ (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  have hne : (Polynomial.X - 1 : K[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  apply mul_left_cancel₀ hne
  have htel : (Polynomial.X - 1) * (truncLogDerivPoly q).map ι = Polynomial.X ^ q - 1 := by
    have h := congrArg (Polynomial.map ι) (X_sub_one_mul_truncLogDerivPoly q)
    simpa using h
  rw [htel, ← pow_succ', Nat.sub_add_cancel hq.one_lt.le, sub_pow_char, one_pow]

private theorem multiset_prod_X_sub_C_comp_X_pow {K : Type*} [CommRing K]
    (s : Multiset K) (q : ℕ) :
    (s.map fun ω ↦ Polynomial.X - C ω).prod.comp (Polynomial.X ^ q) =
      (s.map fun ω ↦ Polynomial.X ^ q - C ω).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Polynomial.mul_comp, ih]

private theorem resultant_multiset_prod_X_sub_C_pow {K : Type*} [Field K]
    (s : Multiset K) (q : ℕ) (g : K[X]) {n : ℕ} (hg : g.natDegree ≤ n) :
    (s.map fun r ↦ (Polynomial.X - C r) ^ q).prod.resultant g (s.card * q) n =
      (s.map fun r ↦ g.eval r ^ q).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hdeg1 : ((Polynomial.X - C a) ^ q).natDegree ≤ q :=
      (natDegree_pow_le).trans (by simp)
    have hdeg2 : (s.map fun r ↦ (Polynomial.X - C r) ^ q).prod.natDegree ≤ s.card * q := by
      refine (natDegree_multiset_prod_le _).trans ?_
      have hle : (s.map fun r ↦ ((Polynomial.X - C r) ^ q).natDegree).sum ≤
          (s.map fun _ ↦ q).sum := Multiset.sum_map_le_sum_map _ _ fun r _ ↦
        (natDegree_pow_le).trans (by simp)
      rw [Multiset.map_map]
      refine hle.trans_eq ?_
      simp
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_one_mul, add_comm,
      resultant_mul_left_of_natDegree_le hdeg1 hdeg2 hg,
      resultant_X_sub_C_pow_left a g q n hg, ih, Multiset.map_cons, Multiset.prod_cons]

private theorem algClosure_resultant_truncLogDerivPoly_mul {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m)
    (H : (AlgebraicClosure (ZMod q))[X]) (hdeg_H : H.natDegree ≤ m * q)
    (rootQ : AlgebraicClosure (ZMod q) → AlgebraicClosure (ZMod q))
    (hrootQ : ∀ ω, rootQ ω ^ q = ω) :
    ((truncLogDerivPoly (m * q)).map (Int.castRingHom (AlgebraicClosure (ZMod q)))).resultant
        H (m * q - 1) (m * q) =
      (H.eval 1) ^ (q - 1) *
        (((truncLogDerivPoly m).map (Int.castRingHom (AlgebraicClosure (ZMod q)))).roots.map
          fun ω ↦ (H.eval (rootQ ω)) ^ q).prod := by
  have hq : q.Prime := Fact.out
  let K := AlgebraicClosure (ZMod q)
  let ι : ℤ →+* K := Int.castRingHom K
  have hcharK : CharP K q := (Algebra.charP_iff (ZMod q) K q).mp inferInstance
  let fm : K[X] := (truncLogDerivPoly m).map ι
  have hfm_monic : fm.Monic := (monic_truncLogDerivPoly hm).map ι
  have hfm_splits : fm.Splits := IsAlgClosed.splits fm
  have hfm_card : fm.roots.card = m - 1 := by
    rw [← hfm_splits.natDegree_eq_card_roots]
    dsimp only [fm]
    rw [(monic_truncLogDerivPoly hm).natDegree_map, natDegree_truncLogDerivPoly]
  have hfm_comp : fm.comp (Polynomial.X ^ q) =
      (fm.roots.map fun ω ↦ (Polynomial.X - C (rootQ ω)) ^ q).prod := by
    conv_lhs => rw [hfm_splits.eq_prod_roots_of_monic hfm_monic]
    rw [multiset_prod_X_sub_C_comp_X_pow]
    congr 1
    refine Multiset.map_congr rfl fun ω _ ↦ ?_
    rw [sub_pow_char, ← C_pow, hrootQ ω]
  have hF_fac : (truncLogDerivPoly (m * q)).map ι =
      (Polynomial.X - 1) ^ (q - 1) *
        (fm.roots.map fun ω ↦ (Polynomial.X - C (rootQ ω)) ^ q).prod := by
    rw [map_truncLogDerivPoly_mul, map_truncLogDerivPoly_prime hq ι, hfm_comp]
  have hdeg_lin : ((Polynomial.X - 1 : K[X]) ^ (q - 1)).natDegree ≤ q - 1 :=
    (natDegree_pow_le).trans (by rw [← C_1, natDegree_X_sub_C, mul_one])
  have hdeg_prod : (fm.roots.map fun ω ↦ (Polynomial.X - C (rootQ ω)) ^ q).prod.natDegree ≤
      (m - 1) * q := by
    refine (natDegree_multiset_prod_le _).trans ?_
    have hle : (fm.roots.map fun ω ↦ ((Polynomial.X - C (rootQ ω)) ^ q).natDegree).sum ≤
        (fm.roots.map fun _ ↦ q).sum := Multiset.sum_map_le_sum_map _ _ fun ω _ ↦
      (natDegree_pow_le).trans (by simp)
    rw [Multiset.map_map]
    refine hle.trans_eq ?_
    simp [hfm_card]
  have hexp : (q - 1) + (m - 1) * q = m * q - 1 := by
    have : 1 * q ≤ m * q := Nat.mul_le_mul_right q hm
    have : (m - 1) * q = m * q - q := by rw [Nat.sub_mul, one_mul]
    have := hq.one_lt.le
    omega
  rw [hF_fac, ← hexp, resultant_mul_left_of_natDegree_le hdeg_lin hdeg_prod hdeg_H,
    show (Polynomial.X - 1 : K[X]) = Polynomial.X - C (1 : K) by simp,
    resultant_X_sub_C_pow_left 1 H (q - 1) (m * q) hdeg_H,
    show (fm.roots.map fun ω ↦ (Polynomial.X - C (rootQ ω)) ^ q) =
      ((fm.roots.map rootQ).map fun r ↦ (Polynomial.X - C r) ^ q) by
        rw [Multiset.map_map]; rfl,
    ← hfm_card, ← Multiset.card_map rootQ fm.roots,
    resultant_multiset_prod_X_sub_C_pow (fm.roots.map rootQ) q H hdeg_H, Multiset.map_map]
  rfl

private theorem algClosure_eval_one_intXPoly {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m)
    (hmq : m < q) :
    ((intXPoly m).map (Int.castRingHom (AlgebraicClosure (ZMod q)))).eval 1 =
      algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) (Nat.lcmUpto m : ZMod q) *
        (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) ((Y m).num : ZMod q) *
          (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) ((Y m).den : ZMod q))⁻¹) := by
  have hq : q.Prime := Fact.out
  let K := AlgebraicClosure (ZMod q)
  let ψ : ZMod q →+* K := algebraMap (ZMod q) K
  let ι : ℤ →+* K := Int.castRingHom K
  have hι : ι = ψ.comp (Int.castRingHom (ZMod q)) := by ext; simp [ι, ψ]
  have hι_int : ∀ z : ℤ, ι z = ψ (z : ZMod q) := fun z ↦ by
    rw [hι, RingHom.comp_apply, Int.coe_castRingHom]
  have hι_nat : ∀ n : ℕ, ι (n : ℤ) = ψ (n : ZMod q) := fun n ↦ by
    rw [hι_int, Int.cast_natCast]
  have hYden_ne : ψ ((Y m).den : ZMod q) ≠ 0 := by
    rw [map_ne_zero_iff ψ ψ.injective]
    simpa [ZMod.natCast_eq_zero_iff] using not_dvd_den_Y_of_lt hm hq hmq
  have hyq : ((Nat.lcmUpto m : ℤ) * (Y m).num : ℚ) =
      ((∑ k ∈ Finset.Icc 1 m, ((Nat.lcmUpto m / k : ℕ) : ℤ) : ℤ) : ℚ) * ((Y m).den : ℚ) := by
    have h1 := lcmUpto_mul_Y m
    have hden0 : ((Y m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Y m).den_nz
    calc
      ((Nat.lcmUpto m : ℤ) * (Y m).num : ℚ)
        = (Nat.lcmUpto m : ℚ) * (((Y m).num : ℚ) / ((Y m).den : ℚ)) * ((Y m).den : ℚ) := by
            push_cast; field_simp [hden0]
      _ = (Nat.lcmUpto m : ℚ) * Y m * ((Y m).den : ℚ) := by rw [Rat.num_div_den]
      _ = _ := by rw [h1]
  have hyz : (Nat.lcmUpto m : ℤ) * (Y m).num =
      (∑ k ∈ Finset.Icc 1 m, ((Nat.lcmUpto m / k : ℕ) : ℤ)) * ((Y m).den : ℤ) := by
    exact_mod_cast hyq
  have hyK := congrArg ι hyz
  have heval1 : ((intXPoly m).map ι).eval 1 =
      ι (∑ k ∈ Finset.Icc 1 m, ((Nat.lcmUpto m / k : ℕ) : ℤ)) := by
    rw [← eval_one_intXPoly hm, eval_map, ← eval₂_hom]
    simp
  rw [heval1]
  simp only [map_mul] at hyK
  have hyK' : ψ (Nat.lcmUpto m : ZMod q) * ψ ((Y m).num : ZMod q) =
      ι (∑ k ∈ Finset.Icc 1 m, ((Nat.lcmUpto m / k : ℕ) : ℤ)) * ψ ((Y m).den : ZMod q) := by
    simpa [hι_nat, hι_int] using hyK
  change _ = ψ (Nat.lcmUpto m : ZMod q) * (ψ ((Y m).num : ZMod q) * (ψ ((Y m).den : ZMod q))⁻¹)
  field_simp [hYden_ne]
  exact hyK'.symm

private theorem algClosure_prod_eval_intXPoly {m q : ℕ} [Fact q.Prime] (hm : 1 ≤ m)
    (hmq : m < q) :
    (((truncLogDerivPoly m).map (Int.castRingHom (AlgebraicClosure (ZMod q)))).roots.map
        fun ω ↦ ((intXPoly m).map (Int.castRingHom (AlgebraicClosure (ZMod q)))).eval ω).prod =
      algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) (Nat.lcmUpto m : ZMod q) ^ (m - 1) *
        (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) ((X m).num : ZMod q) *
          (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) ((X m).den : ZMod q))⁻¹) := by
  have hq : q.Prime := Fact.out
  let K := AlgebraicClosure (ZMod q)
  let ψ : ZMod q →+* K := algebraMap (ZMod q) K
  let ι : ℤ →+* K := Int.castRingHom K
  have hι : ι = ψ.comp (Int.castRingHom (ZMod q)) := by ext; simp [ι, ψ]
  have hι_int : ∀ z : ℤ, ι z = ψ (z : ZMod q) := fun z ↦ by
    rw [hι, RingHom.comp_apply, Int.coe_castRingHom]
  have hι_nat : ∀ n : ℕ, ι (n : ℤ) = ψ (n : ZMod q) := fun n ↦ by
    rw [hι_int, Int.cast_natCast]
  let fm : K[X] := (truncLogDerivPoly m).map ι
  have hfm_monic : fm.Monic := (monic_truncLogDerivPoly hm).map ι
  have hfm_splits : fm.Splits := IsAlgClosed.splits fm
  have hdeg_fm : fm.natDegree = m - 1 := by
    dsimp only [fm]
    rw [(monic_truncLogDerivPoly hm).natDegree_map, natDegree_truncLogDerivPoly]
  have hres_x : fm.resultant ((intXPoly m).map ι) (m - 1) (m - 1) =
      (fm.roots.map fun ω ↦ ((intXPoly m).map ι).eval ω).prod := by
    have hle : ((intXPoly m).map ι).natDegree ≤ m - 1 :=
      natDegree_map_le.trans (natDegree_intXPoly_le m)
    nth_rw 1 [← hdeg_fm]
    rw [resultant_eq_prod_eval fm ((intXPoly m).map ι) (m - 1) hle hfm_splits,
      hfm_monic.leadingCoeff, one_pow, one_mul]
  have hres_int : fm.resultant ((intXPoly m).map ι) (m - 1) (m - 1) =
      ι ((truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1)) := by
    dsimp only [fm]; rw [resultant_map_map]
  have hXden_ne : ψ ((X m).den : ZMod q) ≠ 0 := by
    rw [map_ne_zero_iff ψ ψ.injective]
    simpa [ZMod.natCast_eq_zero_iff] using not_dvd_den_X_of_lt hm hq hmq
  have hxq : ((Nat.lcmUpto m : ℤ) ^ (m - 1) * (X m).num : ℚ) =
      (((truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1) : ℤ) : ℚ) *
        ((X m).den : ℚ) := by
    have h1 := lcmUpto_pow_mul_X_eq_resultant m
    have hden0 : ((X m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (X m).den_nz
    calc
      ((Nat.lcmUpto m : ℤ) ^ (m - 1) * (X m).num : ℚ)
        = (Nat.lcmUpto m : ℚ) ^ (m - 1) * (((X m).num : ℚ) / ((X m).den : ℚ)) *
            ((X m).den : ℚ) := by push_cast; field_simp [hden0]
      _ = (Nat.lcmUpto m : ℚ) ^ (m - 1) * X m * ((X m).den : ℚ) := by rw [Rat.num_div_den]
      _ = _ := by rw [h1]
  have hxz : (Nat.lcmUpto m : ℤ) ^ (m - 1) * (X m).num =
      (truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1) * ((X m).den : ℤ) := by
    exact_mod_cast hxq
  have hxK := congrArg ι hxz
  simp only [map_mul, map_pow] at hxK
  have hxK' : ψ (Nat.lcmUpto m : ZMod q) ^ (m - 1) * ψ ((X m).num : ZMod q) =
      ι ((truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1)) *
        ψ ((X m).den : ZMod q) := by
    simpa [hι_nat, hι_int] using hxK
  change (fm.roots.map fun ω ↦ ((intXPoly m).map ι).eval ω).prod =
    ψ (Nat.lcmUpto m : ZMod q) ^ (m - 1) *
      (ψ ((X m).num : ZMod q) * (ψ ((X m).den : ZMod q))⁻¹)
  rw [← hres_x, hres_int]
  field_simp [hXden_ne]
  exact hxK'.symm

/-- Section 4 congruence modulo `q`: for `1 ≤ m` and a prime `q > m`, `P (m * q) mod q` equals
`(L_{mq} / q) ^ (m * q - 1) * X(m) ^ q * Y(m) ^ (q - 1)` in `ZMod q`. -/
theorem P_mul_prime_zmod_eq {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q) :
    ((P (m * q) : ℤ) : ZMod q) =
      ((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q) ^ (m * q - 1) *
        (((X m).num : ZMod q) * ((X m).den : ZMod q)⁻¹) ^ q *
        (((Y m).num : ZMod q) * ((Y m).den : ZMod q)⁻¹) ^ (q - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  let K := AlgebraicClosure (ZMod q)
  let ψ : ZMod q →+* K := algebraMap (ZMod q) K
  let ι : ℤ →+* K := Int.castRingHom K
  have hι : ι = ψ.comp (Int.castRingHom (ZMod q)) := by ext; simp [ι, ψ]
  apply ψ.injective
  have hP_comm : P (m * q) =
      (truncLogDerivPoly (m * q)).resultant (intTruncLogPoly (m * q)) (m * q - 1) (m * q) := by
    rw [P_def, resultant_comm, (Nat.even_mul_pred_self (m * q)).neg_one_pow, one_mul]
  let Lq : ZMod q := ((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q)
  let Lm : ZMod q := (Nat.lcmUpto m : ZMod q)
  let c : K := ψ (Lq * Lm⁻¹)
  let H : K[X] := C c * ((intXPoly m).map ι).comp (Polynomial.X ^ q)
  have hP_cast : ψ ((P (m * q) : ℤ) : ZMod q) =
      ((truncLogDerivPoly (m * q)).map ι).resultant ((intTruncLogPoly (m * q)).map ι)
        (m * q - 1) (m * q) := by
    change ψ (Int.castRingHom (ZMod q) (P (m * q))) = _
    rw [← RingHom.comp_apply, ← hι, hP_comm, resultant_map_map]
  have hcong := map_intTruncLogPoly_mul_eq ψ hm hq hmq
  rw [← hι] at hcong
  have hdeg_rem : (C (ψ ((Nat.lcmUpto (m * q) / (m * q) : ℕ) : ZMod q)) *
      (Polynomial.X - 1)).natDegree + (m * q - 1) ≤ m * q := by
    have hLmq_pos : 1 ≤ m * q := Nat.mul_pos hm hq.pos
    have h1 : (C (ψ ((Nat.lcmUpto (m * q) / (m * q) : ℕ) : ZMod q)) *
        (Polynomial.X - 1)).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by rw [← C_1, natDegree_X_sub_C])
    omega
  have hdeg_F : ((truncLogDerivPoly (m * q)).map ι).natDegree ≤ m * q - 1 :=
    natDegree_map_le.trans (natDegree_truncLogDerivPoly (m * q)).le
  have hres_H : ψ ((P (m * q) : ℤ) : ZMod q) =
      ((truncLogDerivPoly (m * q)).map ι).resultant H (m * q - 1) (m * q) := by
    rw [hP_cast, hcong]
    exact resultant_add_mul_right _ _ _ _ _ hdeg_rem hdeg_F
  have hdeg_H : H.natDegree ≤ m * q := by
    have h1 : ((intXPoly m).map ι).natDegree ≤ m - 1 :=
      natDegree_map_le.trans (natDegree_intXPoly_le m)
    have h2 : (((intXPoly m).map ι).comp (Polynomial.X ^ q)).natDegree ≤ (m - 1) * q :=
      natDegree_comp_le.trans (by rw [natDegree_X_pow]; exact Nat.mul_le_mul_right q h1)
    exact (natDegree_C_mul_le _ _).trans (h2.trans (Nat.mul_le_mul_right q (Nat.sub_le m 1)))
  let rootQ : K → K := fun ω ↦ Classical.choose (IsAlgClosed.exists_pow_nat_eq ω hq.pos)
  have hrootQ : ∀ ω : K, rootQ ω ^ q = ω :=
    fun ω ↦ Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ω hq.pos)
  have hres_split := algClosure_resultant_truncLogDerivPoly_mul hm H hdeg_H rootQ hrootQ
  have hLm_ndvd : ¬ q ∣ Nat.lcmUpto m := by rwa [hq.dvd_lcmUpto_iff, not_le]
  have hLm_ne : ψ Lm ≠ 0 := by
    rw [map_ne_zero_iff ψ ψ.injective]
    simpa [Lm, ZMod.natCast_eq_zero_iff] using hLm_ndvd
  have hH_one : H.eval 1 =
      ψ Lq * (ψ ((Y m).num : ZMod q) * (ψ ((Y m).den : ZMod q))⁻¹) := by
    simp only [H, eval_mul, eval_C, eval_comp, eval_pow, eval_X, one_pow]
    dsimp only [ι]
    rw [algClosure_eval_one_intXPoly hm hmq, show c = ψ Lq * (ψ Lm)⁻¹ by simp [c]]
    change (ψ Lq * (ψ Lm)⁻¹) * (ψ Lm * (ψ ((Y m).num : ZMod q) * (ψ ((Y m).den : ZMod q))⁻¹)) = _
    field_simp [hLm_ne]
  let fm : K[X] := (truncLogDerivPoly m).map ι
  have hfm_card : fm.roots.card = m - 1 := by
    have hfm_splits : fm.Splits := IsAlgClosed.splits fm
    rw [← hfm_splits.natDegree_eq_card_roots]
    dsimp only [fm]
    rw [(monic_truncLogDerivPoly hm).natDegree_map, natDegree_truncLogDerivPoly]
  have hH_prod : (fm.roots.map fun ω ↦ (H.eval (rootQ ω)) ^ q).prod =
      (ψ Lq) ^ ((m - 1) * q) * (ψ ((X m).num : ZMod q) * (ψ ((X m).den : ZMod q))⁻¹) ^ q := by
    have hterm : (fm.roots.map fun ω ↦ (H.eval (rootQ ω)) ^ q) =
        fm.roots.map fun ω ↦ c ^ q * (((intXPoly m).map ι).eval ω) ^ q := by
      refine Multiset.map_congr rfl fun ω _ ↦ ?_
      simp only [H, eval_mul, eval_C, eval_comp, eval_pow, eval_X, hrootQ ω, mul_pow]
    rw [hterm, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hfm_card,
      Multiset.prod_map_pow, algClosure_prod_eval_intXPoly hm hmq, mul_pow,
      show c = ψ Lq * (ψ Lm)⁻¹ by simp [c], mul_pow, mul_pow]
    have hcancel : ((ψ Lm)⁻¹ ^ q) ^ (m - 1) * (ψ Lm ^ (m - 1)) ^ q = 1 := by
      rw [← pow_mul, ← pow_mul, mul_comm q (m - 1), ← mul_pow, inv_mul_cancel₀ hLm_ne, one_pow]
    calc
      (ψ Lq ^ q) ^ (m - 1) * ((ψ Lm)⁻¹ ^ q) ^ (m - 1) *
          ((ψ Lm ^ (m - 1)) ^ q * (ψ ((X m).num : ZMod q) * (ψ ((X m).den : ZMod q))⁻¹) ^ q)
        = (ψ Lq ^ q) ^ (m - 1) *
            (((ψ Lm)⁻¹ ^ q) ^ (m - 1) * (ψ Lm ^ (m - 1)) ^ q) *
            (ψ ((X m).num : ZMod q) * (ψ ((X m).den : ZMod q))⁻¹) ^ q := by ring
      _ = ψ Lq ^ ((m - 1) * q) *
            (ψ ((X m).num : ZMod q) * (ψ ((X m).den : ZMod q))⁻¹) ^ q := by
            rw [hcancel, mul_one, ← pow_mul, mul_comm q (m - 1)]
  have hexp : (q - 1) + (m - 1) * q = m * q - 1 := by
    have : 1 * q ≤ m * q := Nat.mul_le_mul_right q hm
    have : (m - 1) * q = m * q - q := by rw [Nat.sub_mul, one_mul]
    have := hq.one_lt.le
    omega
  rw [hres_H, hres_split, hH_one, hH_prod, mul_pow]
  have hcomb : ψ Lq ^ (q - 1) * ψ Lq ^ ((m - 1) * q) = ψ Lq ^ (m * q - 1) := by
    rw [← pow_add, hexp]
  calc
    ψ Lq ^ (q - 1) * (ψ ((Y m).num : ZMod q) * (ψ ((Y m).den : ZMod q))⁻¹) ^ (q - 1) *
        (ψ Lq ^ ((m - 1) * q) * (ψ ((X m).num : ZMod q) * (ψ ((X m).den : ZMod q))⁻¹) ^ q)
      = (ψ Lq ^ (q - 1) * ψ Lq ^ ((m - 1) * q)) *
          (ψ ((X m).num : ZMod q) * (ψ ((X m).den : ZMod q))⁻¹) ^ q *
          (ψ ((Y m).num : ZMod q) * (ψ ((Y m).den : ZMod q))⁻¹) ^ (q - 1) := by ring
    _ = _ := by
      rw [hcomb]
      simp [Lq]

/-! ### Main product-case non-squareness and finiteness theorems -/

/-- For `1 ≤ m` and a prime `q > m` with `(m * q) % 4 = 1` outside `exceptionalPrimes m`, the
prime `q` does not divide the integral resultant `P (m * q)`. -/
theorem not_dvd_P_mul_prime {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q)
    (hqE : q ∉ exceptionalPrimes m) (hmod : (m * q) % 4 = 1) : ¬ (q : ℤ) ∣ P (m * q) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, P_mul_prime_zmod_eq hm hq hmq]
  have hnot_pos : ¬ (0 < padicValRat q (X m) ∨ 0 < padicValRat q (Y m)) := by
    intro h
    exact hqE ((mem_exceptionalPrimes_iff hm).mpr ⟨hq, h, hmod⟩)
  have hLmq_dvd : q ∣ Nat.lcmUpto (m * q) :=
    Nat.dvd_lcmUpto hq.pos (Nat.le_mul_of_pos_left q hm)
  have hLmq_not_sq : ¬ q ^ 2 ∣ Nat.lcmUpto (m * q) := by
    rw [hq.pow_dvd_lcmUpto_iff (by decide), not_le, sq]
    exact Nat.mul_lt_mul_of_pos_right hmq hq.pos
  have hLq_ndvd : ¬ q ∣ Nat.lcmUpto (m * q) / q := fun hd ↦ hLmq_not_sq <| by
    rw [sq]; exact Nat.mul_dvd_of_dvd_div hLmq_dvd hd
  have hLq_ne : ((Nat.lcmUpto (m * q) / q : ℕ) : ZMod q) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hLq_ndvd
  have hXden_ndvd : ¬ q ∣ (X m).den := not_dvd_den_X_of_lt hm hq hmq
  have hYden_ndvd : ¬ q ∣ (Y m).den := not_dvd_den_Y_of_lt hm hq hmq
  have hX_nonneg : 0 ≤ padicValRat q (X m) := by
    have hL : ¬ q ∣ Nat.lcmUpto m := by rwa [hq.dvd_lcmUpto_iff, not_le]
    have hLpow : ¬ q ∣ Nat.lcmUpto m ^ (m - 1) := fun hd ↦ hL (hq.dvd_of_dvd_pow hd)
    have heq : ((Nat.lcmUpto m ^ (m - 1) : ℕ) : ℚ) * X m =
        (((truncLogDerivPoly m).resultant (intXPoly m) (m - 1) (m - 1) : ℤ) : ℚ) := by
      simpa [Nat.cast_pow] using lcmUpto_pow_mul_X_eq_resultant m
    exact padicValRat_nonneg_of_nat_mul_eq_int hq (X_ne_zero hm) hLpow heq
  have hY_nonneg : 0 ≤ padicValRat q (Y m) := by
    have hL : ¬ q ∣ Nat.lcmUpto m := by rwa [hq.dvd_lcmUpto_iff, not_le]
    exact padicValRat_nonneg_of_nat_mul_eq_int hq (Y_pos hm).ne' hL (lcmUpto_mul_Y m)
  have hX_zero : padicValRat q (X m) = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hnot_pos (Or.inl h)) hX_nonneg
  have hY_zero : padicValRat q (Y m) = 0 :=
    le_antisymm (not_lt.mp fun h ↦ hnot_pos (Or.inr h)) hY_nonneg
  have hXnum_ndvd : ¬ q ∣ (X m).num.natAbs :=
    ((padicValRat.eq_zero_iff (X_ne_zero hm)).mp hX_zero).1
  have hYnum_ndvd : ¬ q ∣ (Y m).num.natAbs :=
    ((padicValRat.eq_zero_iff (Y_pos hm).ne').mp hY_zero).1
  have hXnum_ne : ((X m).num : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left]
    exact hXnum_ndvd
  have hYnum_ne : ((Y m).num : ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left]
    exact hYnum_ndvd
  have hXden_ne : ((X m).den : ZMod q) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hXden_ndvd
  have hYden_ne : ((Y m).den : ZMod q) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hYden_ndvd
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hLq_ne)
      (pow_ne_zero _ (mul_ne_zero hXnum_ne (inv_ne_zero hXden_ne))))
    (pow_ne_zero _ (mul_ne_zero hYnum_ne (inv_ne_zero hYden_ne)))

/-- Repaired product-case theorem: for `1 ≤ m` and a prime `q > m` with `q ∉ exceptionalPrimes m`,
`Nat.Coprime q m`, and `(m * q) % 4 = 1`, `(truncLogPoly (m * q)).discr` is not a rational
square. -/
theorem not_isSquare_discr_mul_prime {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q)
    (hqE : q ∉ exceptionalPrimes m) (hcop : Nat.Coprime q m) (hmod : (m * q) % 4 = 1) :
    ¬ IsSquare (truncLogPoly (m * q)).discr := by
  have : Fact q.Prime := ⟨hq⟩
  have hndvd_P : ¬ (q : ℤ) ∣ P (m * q) := not_dvd_P_mul_prime hm hq hmq hqE hmod
  have hvP : padicValInt q (P (m * q)) = 0 := padicValInt.eq_zero_of_not_dvd hndvd_P
  have hndvd_m : ¬ q ∣ m := fun hd ↦ hq.not_dvd_one (Nat.dvd_gcd hd dvd_rfl |>.trans
    (by rw [Nat.gcd_comm, hcop.gcd_eq_one]))
  have hvmq : padicValNat q (m * q) = 1 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hq,
      Nat.factorization_mul (by omega) hq.ne_zero, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_def _ hq, Nat.factorization_def _ hq,
      multiplicity_eq_zero_of_not_dvd hndvd_m, Nat.multiplicity_self hq.one_lt, zero_add]
  have heven_pred : Even (m * q - 1) := ⟨2 * ((m * q) / 4), by omega⟩
  have hodd : Odd (padicValRat q (truncLogPoly (m * q)).discr) := by
    rw [padicValRat_discr_truncLogPoly hq (Nat.mul_pos hm hq.pos), hvmq, hvP, Nat.cast_one,
      Nat.cast_zero, add_zero]
    obtain ⟨k, hk⟩ := heven_pred
    refine ⟨-(((k : ℤ) * (padicValNat q (Nat.lcmUpto (m * q)) : ℤ))), ?_⟩
    rw [hk, ← two_mul]; push_cast; ring
  exact not_isSquare_rat_of_odd_padicValRat hq hodd

/-- Product-case non-squareness deriving `Nat.Coprime q m` from `1 ≤ m < q` and `q.Prime`. -/
theorem not_isSquare_discr_mul_prime_of_lt {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime) (hmq : m < q)
    (hqE : q ∉ exceptionalPrimes m) (hmod : (m * q) % 4 = 1) :
    ¬ IsSquare (truncLogPoly (m * q)).discr :=
  not_isSquare_discr_mul_prime hm hq hmq hqE
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hmq)) hmod

/-- For every `1 ≤ m`, only finitely many primes `q` with `(m * q) % 4 = 1` make
`(truncLogPoly (m * q)).discr` a rational square. -/
theorem finite_isSquare_discr_mul_prime {m : ℕ} (hm : 1 ≤ m) :
    {q : ℕ | q.Prime ∧ (m * q) % 4 = 1 ∧ IsSquare (truncLogPoly (m * q)).discr}.Finite := by
  refine ((Finset.Iic m ∪ exceptionalPrimes m).finite_toSet).subset fun q hq ↦ ?_
  rcases hq with ⟨hqp, hmod, hsq⟩
  rw [Finset.mem_coe, Finset.mem_union, Finset.mem_Iic]
  by_contra! hnot
  exact not_isSquare_discr_mul_prime_of_lt hm hqp hnot.1 hnot.2 hmod hsq

/-- For every `1 ≤ m`, all sufficiently large primes `q` with `(m * q) % 4 = 1` have
non-square discriminant `(truncLogPoly (m * q)).discr`. -/
theorem eventually_not_isSquare_discr_mul_prime {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ q in Filter.atTop, q.Prime → (m * q) % 4 = 1 → ¬ IsSquare (truncLogPoly (m * q)).discr := by
  obtain ⟨N, hN⟩ := (finite_isSquare_discr_mul_prime hm).bddAbove
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun q hq hqp hmod hsq ↦ ?_⟩
  have hle : q ≤ N := hN ⟨hqp, hmod, hsq⟩
  omega

end Papers.arxiv_2401_14138
