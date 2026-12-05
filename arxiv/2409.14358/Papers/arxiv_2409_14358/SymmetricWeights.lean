module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Segun Olofin Akerele, Robert
   Frontczak, "Convolutions of second order sequences: A direct approach", arXiv:2409.14358
   (v1), https://arxiv.org/abs/2409.14358. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14358.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric-Weight Convolutions of Lucas Sequences and Chebyshev Polynomials

This module formalizes Section 4 of Adegoke, Akerele, and Frontczak (`arXiv:2409.14358v1`),
establishing Carlitz-type weighted convolution identities for two-sided Lucas sequences and
Chebyshev polynomials of the first and second kinds, together with all ten weight specializations:
constant weights, polynomial weights `k (n - k)` and `k^2 (n - k)^2`, quadratic Lucas and
Chebyshev weights, central and bisected/trisected binomial weights, and Bernoulli polynomial
convolution weights via Agoh's identity.

## Main declarations

* `Papers.arxiv_2409_14358.thm_carlitz_lucas`, `Papers.arxiv_2409_14358.thm_carlitz_cheb`:
  Carlitz-type symmetric-weight convolution identities (Theorem 14).
* `Papers.arxiv_2409_14358.carlitz_cheb_one`: constant-weight Chebyshev convolution.
* `Papers.arxiv_2409_14358.sum_mul_sub_self`, `Papers.arxiv_2409_14358.carlitz_lucas_poly1`,
  `Papers.arxiv_2409_14358.carlitz_cheb_poly1`: linear-symmetric polynomial weight convolutions.
* `Papers.arxiv_2409_14358.sum_sq_mul_sq_sub_self`,
  `Papers.arxiv_2409_14358.carlitz_lucas_poly2`,
  `Papers.arxiv_2409_14358.carlitz_cheb_poly2`: quadratic-symmetric polynomial weight
  convolutions.
* `Papers.arxiv_2409_14358.carlitz_lucas_UU`, `Papers.arxiv_2409_14358.carlitz_lucas_VV`:
  quadratic Lucas-sequence weight convolutions.
* `Papers.arxiv_2409_14358.carlitz_cheb_TT`, `Papers.arxiv_2409_14358.carlitz_cheb_UU`:
  quadratic Chebyshev polynomial weight convolutions.
* `Papers.arxiv_2409_14358.carlitz_lucas_choose`, `Papers.arxiv_2409_14358.carlitz_cheb_choose`,
  `Papers.arxiv_2409_14358.carlitz_lucas_choose_sq`,
  `Papers.arxiv_2409_14358.carlitz_cheb_choose_sq`,
  `Papers.arxiv_2409_14358.sum_choose_two_mul`,
  `Papers.arxiv_2409_14358.carlitz_lucas_choose_2n`,
  `Papers.arxiv_2409_14358.carlitz_cheb_choose_2n`,
  `Papers.arxiv_2409_14358.sum_choose_three_mul`,
  `Papers.arxiv_2409_14358.carlitz_lucas_choose_3n`,
  `Papers.arxiv_2409_14358.carlitz_cheb_choose_3n`: binomial weight convolutions.
* `Papers.arxiv_2409_14358.agoh_bernoulli_conv`,
  `Papers.arxiv_2409_14358.carlitz_lucas_bernoulli`,
  `Papers.arxiv_2409_14358.carlitz_cheb_bernoulli`: Agoh's Bernoulli polynomial convolution
  and its Lucas and Chebyshev specializations.

## Source correspondence

* `main.tex` (`arXiv:2409.14358v1`), Section 4 (`main.tex:605–773`):
  * Theorem 14 (`\label{thm_carlitz}`, `main.tex:610–620`): `thm_carlitz_lucas`, `thm_carlitz_cheb`.
  * Examples 1–10 (`main.tex:638–772`): all ten symmetric weight specializations.

## Formalization Notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2409_14358

open Finset LinearRecurrence Polynomial

/-! ### Carlitz-type symmetric-weight convolution theorem (Theorem 14) -/

section CarlitzTheorem

private theorem eq_of_twoSided_orderTwo {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0)
    (u v : ℤ → K)
    (hu : ∀ k : ℤ, u (k + 2) = p * u (k + 1) - q * u k)
    (hv : ∀ k : ℤ, v (k + 2) = p * v (k + 1) - q * v k)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : ∀ k : ℤ, u k = v k := by
  let d : ℤ → K := fun k ↦ u k - v k
  have hd (k : ℤ) : d (k + 2) = p * d (k + 1) - q * d k := by simp only [d, hu k, hv k]; ring
  have hfwd : ∀ n : ℕ, d n = 0 ∧ d ((n : ℤ) + 1) = 0 := by
    intro n; induction n with
    | zero => exact ⟨sub_eq_zero.mpr h0, by simpa [d] using sub_eq_zero.mpr h1⟩
    | succ n ih =>
      refine ⟨by simpa [Nat.cast_add] using ih.2, ?_⟩
      have hstep := hd n
      rw [show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring, hstep, ih.1, ih.2]; ring
  have hbwd : ∀ n : ℕ, d (-n) = 0 ∧ d (-(n : ℤ) + 1) = 0 := by
    intro n; induction n with
    | zero => exact ⟨by simpa using sub_eq_zero.mpr h0, by simpa [d] using sub_eq_zero.mpr h1⟩
    | succ n ih =>
      have hmid : d (-(n + 1 : ℕ) + 1) = 0 := by
        rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, ih.1]
      refine ⟨?_, hmid⟩
      have hstep := hd (-(n + 1 : ℕ))
      rw [show -((n + 1 : ℕ) : ℤ) + 2 = -(n : ℤ) + 1 by push_cast; ring, hmid, ih.2,
        mul_zero, zero_sub, zero_eq_neg, mul_eq_zero] at hstep
      exact hstep.resolve_left hq
  intro k; refine sub_eq_zero.mp ?_
  cases k with
  | ofNat n => exact (hfwd n).1
  | negSucc n => exact (hbwd (n + 1)).1

private lemma lucasUZ_mul_lucasVZ_add {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0)
    (a b : ℤ) :
    lucasUZ p q a * lucasVZ p q b + lucasUZ p q b * lucasVZ p q a =
      2 * lucasUZ p q (a + b) := by
  refine eq_of_twoSided_orderTwo p hq
    (fun j ↦ lucasUZ p q j * lucasVZ p q b + lucasUZ p q b * lucasVZ p q j)
    (fun j ↦ 2 * lucasUZ p q (j + b))
    (fun j ↦ ?_) (fun j ↦ ?_) ?_ ?_ a
  · have hU := lucasUZ_add_two (p := p) hq j
    have hV := lucasVZ_add_two (p := p) hq j
    linear_combination lucasVZ p q b * hU + lucasUZ p q b * hV
  · have hU := lucasUZ_add_two (p := p) hq (j + b)
    rw [show j + 2 + b = j + b + 2 by ring, show j + 1 + b = j + b + 1 by ring]
    linear_combination 2 * hU
  · simp only [lucasUZ_zero, zero_mul, lucasVZ_zero, zero_add]; ring
  · have h1 := two_mul_lucasUZ_add_one (p := p) hq b
    rw [show (1 : ℤ) + b = b + 1 by ring, lucasUZ_one, lucasVZ_one, h1]; ring

/-- **Theorem 14 (`\label{thm_carlitz}`, first identity).** For any field `K` with `2 ≠ 0`,
`q ≠ 0`, `r : ℤ`, and symmetric weight array `T n k = T n (n - k)` (`0 ≤ k ≤ n`),
`∑ k ∈ range (n + 1), T n k * U_{r k} * V_{r (n - k)} = U_{r n} * ∑ k ∈ range (n + 1), T n k`. -/
theorem thm_carlitz_lucas {K : Type*} [Field K] [NeZero (2 : K)]
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) (T : ℕ → ℕ → K)
    (hT : ∀ k ≤ n, T n k = T n (n - k)) :
    ∑ k ∈ range (n + 1), T n k * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      lucasUZ p q (r * n) * ∑ k ∈ range (n + 1), T n k := by
  have hrefl : ∑ k ∈ range (n + 1),
      T n (n - k) * lucasUZ p q (r * (n - k : ℕ)) * lucasVZ p q (r * k) =
      ∑ k ∈ range (n + 1),
        T n k * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) := by
    rw [← sum_range_reflect
      (fun k ↦ T n k * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ))) (n + 1)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hle]
  have h2 : (2 : K) * ∑ k ∈ range (n + 1),
      T n k * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (2 : K) * (lucasUZ p q (r * n) * ∑ k ∈ range (n + 1), T n k) := by
    calc
      (2 : K) * ∑ k ∈ range (n + 1),
          T n k * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ))
        = (∑ k ∈ range (n + 1),
            T n k * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ))) +
          ∑ k ∈ range (n + 1),
            T n (n - k) * lucasUZ p q (r * (n - k : ℕ)) * lucasVZ p q (r * k) := by
          rw [two_mul, hrefl]
      _ = ∑ k ∈ range (n + 1),
            T n k * (lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) +
              lucasUZ p q (r * (n - k : ℕ)) * lucasVZ p q (r * k)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [hT k (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring
      _ = ∑ k ∈ range (n + 1), T n k * ((2 : K) * lucasUZ p q (r * n)) := by
          refine sum_congr rfl fun k hk ↦ ?_
          have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hidx : r * (k : ℤ) + r * ((n - k : ℕ) : ℤ) = r * (n : ℤ) := by
            rw [Int.ofNat_sub hle]; ring
          rw [lucasUZ_mul_lucasVZ_add p hq, hidx]
      _ = (2 : K) * (lucasUZ p q (r * n) * ∑ k ∈ range (n + 1), T n k) := by
          rw [← sum_mul]; ring
  exact mul_left_cancel₀ two_ne_zero h2

/-- **Theorem 14 (`\label{thm_carlitz}`, second identity).** Chebyshev polynomial specialization of
Carlitz's symmetric-weight convolution:
`∑ k ∈ range (n + 1), T n k * u_{r k - 1}(x) * t_{r (n - k)}(x) =
  (u_{r n - 1}(x) / 2) * ∑ k ∈ range (n + 1), T n k`. -/
theorem thm_carlitz_cheb {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K) (r : ℤ) (n : ℕ) (T : ℕ → ℕ → K)
    (hT : ∀ k ≤ n, T n k = T n (n - k)) :
    ∑ k ∈ range (n + 1), T n k * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (chebU (r * n - 1) x / 2) * ∑ k ∈ range (n + 1), T n k := by
  have hL := thm_carlitz_lucas (2 * x) (one_ne_zero (α := K)) r n T hT
  have hsum : ∑ k ∈ range (n + 1),
      T n k * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (∑ k ∈ range (n + 1),
        T n k * lucasUZ (2 * x) 1 (r * k) * lucasVZ (2 * x) 1 (r * (n - k : ℕ))) / 2 := by
    rw [sum_div]
    refine sum_congr rfl fun k _ ↦ ?_
    have ht : chebT (r * (n - k : ℕ)) x = lucasVZ (2 * x) 1 (r * (n - k : ℕ)) / 2 := by
      rw [eq_div_iff (two_ne_zero (α := K)), mul_comm, two_mul_chebT_eq_lucasVZ]
    rw [chebU_eq_lucasUZ, sub_add_cancel, ht]; ring
  rw [hsum, hL, chebU_eq_lucasUZ, sub_add_cancel]; ring

end CarlitzTheorem

/-! ### Polynomial weight specializations (Examples 1–3) -/

section PolynomialWeights

/-- **Example 1 (`main.tex:641`).** Constant weight `T(n, k) = 1` in Theorem 14 for Chebyshev
polynomials. -/
theorem carlitz_cheb_one {K : Type*} [Field K] [NeZero (2 : K)] (x : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1), chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      ((n + 1 : K) / 2) * chebU (r * n - 1) x := by
  have h := thm_carlitz_cheb x r n (fun _ _ ↦ (1 : K)) (fun _ _ ↦ rfl)
  simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at h
  rw [h]; ring

private lemma two_mul_sum_range_cast {R : Type*} [CommRing R] (n : ℕ) :
    (2 : R) * ∑ k ∈ range (n + 1), (k : R) = (n : R) * ((n : R) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

private lemma six_mul_sum_sq_range_cast {R : Type*} [CommRing R] (n : ℕ) :
    (6 : R) * ∑ k ∈ range (n + 1), (k : R) ^ 2 = (n : R) * ((n : R) + 1) * (2 * (n : R) + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- **Example 2 helper (`main.tex:656`).** Evaluation of `6 * ∑_{k=0}^n k (n - k)`. -/
theorem sum_mul_sub_self {K : Type*} [Field K] (n : ℕ) :
    (6 : K) * ∑ k ∈ range (n + 1), (k : K) * (n - k : ℕ) = ((n : K) - 1) * n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ k ∈ range (n + 2), (k : K) * (n + 1 - k : ℕ) =
        (∑ k ∈ range (n + 1), (k : K) * (n - k : ℕ)) + ∑ k ∈ range (n + 1), (k : K) := by
      rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega]; push_cast; ring
    rw [hsplit, mul_add, ih,
      show (6 : K) * ∑ k ∈ range (n + 1), (k : K) =
        3 * ((2 : K) * ∑ k ∈ range (n + 1), (k : K)) by ring,
      two_mul_sum_range_cast]
    push_cast; ring

private lemma sum_mul_sub_self_div {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), (k : K) * (n - k : ℕ) = ((n : K) - 1) * n * (n + 1) / 6 := by
  have h6 : (6 : K) = 2 * 3 := by norm_num
  rw [eq_div_iff (by rw [h6]; exact mul_ne_zero two_ne_zero h3), mul_comm, sum_mul_sub_self]

/-- **Example 2 (`main.tex:648`).** Linear-symmetric weight `T(n, k) = k (n - k)` for Lucas
sequences. -/
theorem carlitz_lucas_poly1 {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0)
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (k : K) * (n - k : ℕ) * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (((n : K) - 1) * n * (n + 1) / 6) * lucasUZ p q (r * n) := by
  have hL := thm_carlitz_lucas p hq r n (fun _ k ↦ (k : K) * (n - k : ℕ))
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  rw [hL, sum_mul_sub_self_div h3, mul_comm]

/-- **Example 2 (`main.tex:652`).** Linear-symmetric weight `T(n, k) = k (n - k)` for Chebyshev
polynomials. -/
theorem carlitz_cheb_poly1 {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0)
    (x : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (k : K) * (n - k : ℕ) * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (((n : K) - 1) * n * (n + 1) / 12) * chebU (r * n - 1) x := by
  have hC := thm_carlitz_cheb x r n (fun _ k ↦ (k : K) * (n - k : ℕ))
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  have h12 : (12 : K) = 6 * 2 := by norm_num
  rw [hC, sum_mul_sub_self_div h3, h12]; field_simp [h3]

private lemma twelve_mul_sum_sq_mul_sub_self {K : Type*} [Field K] (n : ℕ) :
    (12 : K) * ∑ k ∈ range (n + 1), (k : K) ^ 2 * (n - k : ℕ) =
      ((n : K) - 1) * (n : K) ^ 2 * ((n : K) + 1) := by
  have hrefl : ∑ k ∈ range (n + 1), ((n - k : ℕ) : K) ^ 2 * (k : K) =
      ∑ k ∈ range (n + 1), (k : K) ^ 2 * (n - k : ℕ) := by
    rw [← sum_range_reflect (fun k ↦ (k : K) ^ 2 * (n - k : ℕ)) (n + 1)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hle]
  have h2 : (2 : K) * ∑ k ∈ range (n + 1), (k : K) ^ 2 * (n - k : ℕ) =
      (n : K) * ∑ k ∈ range (n + 1), (k : K) * (n - k : ℕ) := by
    rw [two_mul]
    conv_lhs => arg 1; rw [← hrefl]
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring
  calc
    (12 : K) * ∑ k ∈ range (n + 1), (k : K) ^ 2 * (n - k : ℕ)
      = 6 * ((2 : K) * ∑ k ∈ range (n + 1), (k : K) ^ 2 * (n - k : ℕ)) := by ring
    _ = (n : K) * ((6 : K) * ∑ k ∈ range (n + 1), (k : K) * (n - k : ℕ)) := by
        rw [h2]; ring
    _ = ((n : K) - 1) * (n : K) ^ 2 * ((n : K) + 1) := by
        rw [sum_mul_sub_self]; ring

/-- **Example 3 helper (`main.tex:671`).** Evaluation of `30 * ∑_{k=0}^n k^2 (n - k)^2`. -/
theorem sum_sq_mul_sq_sub_self {K : Type*} [Field K] (n : ℕ) :
    (30 : K) * ∑ k ∈ range (n + 1), ((k : K) * (n - k : ℕ)) ^ 2 =
      (n : K) * ((n : K) ^ 4 - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ k ∈ range (n + 2), ((k : K) * (n + 1 - k : ℕ)) ^ 2 =
        (∑ k ∈ range (n + 1), ((k : K) * (n - k : ℕ)) ^ 2) +
          2 * (∑ k ∈ range (n + 1), (k : K) ^ 2 * (n - k : ℕ)) +
          ∑ k ∈ range (n + 1), (k : K) ^ 2 := by
      rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, mul_zero, sq, zero_mul, add_zero,
        mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega]; push_cast; ring
    calc
      (30 : K) * ∑ k ∈ range (n + 2), ((k : K) * (n + 1 - k : ℕ)) ^ 2
        = (30 : K) * ∑ k ∈ range (n + 1), ((k : K) * (n - k : ℕ)) ^ 2 +
            5 * ((12 : K) * ∑ k ∈ range (n + 1), (k : K) ^ 2 * (n - k : ℕ)) +
            5 * ((6 : K) * ∑ k ∈ range (n + 1), (k : K) ^ 2) := by rw [hsplit]; ring
      _ = ((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) ^ 4 - 1) := by
          rw [ih, twelve_mul_sum_sq_mul_sub_self, six_mul_sum_sq_range_cast]; push_cast; ring

private lemma sum_sq_mul_sq_sub_self_div {K : Type*} [Field K] [NeZero (2 : K)]
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), ((k : K) * (n - k : ℕ)) ^ 2 = (n : K) * ((n : K) ^ 4 - 1) / 30 := by
  have h30 : (30 : K) = 2 * 3 * 5 := by norm_num
  rw [eq_div_iff (by rw [h30]; exact mul_ne_zero (mul_ne_zero two_ne_zero h3) h5), mul_comm,
    sum_sq_mul_sq_sub_self]

/-- **Example 3 (`main.tex:663`).** Quadratic-symmetric weight `T(n, k) = k^2 (n - k)^2` for
Lucas sequences. -/
theorem carlitz_lucas_poly2 {K : Type*} [Field K] [NeZero (2 : K)]
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        ((k : K) * (n - k : ℕ)) ^ 2 * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      ((n : K) * ((n : K) ^ 4 - 1) / 30) * lucasUZ p q (r * n) := by
  have hL := thm_carlitz_lucas p hq r n (fun _ k ↦ ((k : K) * (n - k : ℕ)) ^ 2)
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  rw [hL, sum_sq_mul_sq_sub_self_div h3 h5, mul_comm]

/-- **Example 3 (`main.tex:667`).** Quadratic-symmetric weight `T(n, k) = k^2 (n - k)^2` for
Chebyshev polynomials. -/
theorem carlitz_cheb_poly2 {K : Type*} [Field K] [NeZero (2 : K)]
    (h3 : (3 : K) ≠ 0) (h5 : (5 : K) ≠ 0)
    (x : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        ((k : K) * (n - k : ℕ)) ^ 2 * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      ((n : K) * ((n : K) ^ 4 - 1) / 60) * chebU (r * n - 1) x := by
  have hC := thm_carlitz_cheb x r n (fun _ k ↦ ((k : K) * (n - k : ℕ)) ^ 2)
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  have h60 : (60 : K) = 30 * 2 := by norm_num
  rw [hC, sum_sq_mul_sq_sub_self_div h3 h5, h60]; field_simp [h3, h5]

end PolynomialWeights

/-! ### Quadratic Lucas and Chebyshev weight specializations (Examples 4–5) -/

section QuadraticSequenceWeights

private lemma lucasUZ_decimate_step {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0)
    (r j : ℤ) :
    lucasUZ p q (r * (j + 2)) =
      lucasVZ p q r * lucasUZ p q (r * (j + 1)) - q ^ r * lucasUZ p q (r * j) := by
  have ha := lucasUZ_mul_eq (p := p) hq r (j + 2)
  have hb := lucasUZ_mul_eq (p := p) hq r (j + 1)
  have hc := lucasUZ_mul_eq (p := p) hq r j
  rw [← ha, ← hb, ← hc, lucasUZ_add_two (p := lucasVZ p q r) (zpow_ne_zero r hq) j]; ring

private lemma lucasVZ_decimate_step {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0)
    (r j : ℤ) :
    lucasVZ p q (r * (j + 2)) =
      lucasVZ p q r * lucasVZ p q (r * (j + 1)) - q ^ r * lucasVZ p q (r * j) := by
  have ha := lucasVZ_mul_eq (p := p) hq r (j + 2)
  have hb := lucasVZ_mul_eq (p := p) hq r (j + 1)
  have hc := lucasVZ_mul_eq (p := p) hq r j
  rw [← ha, ← hb, ← hc, lucasVZ_add_two (p := lucasVZ p q r) (zpow_ne_zero r hq) j]

private lemma lucasUZ_mul_lucasVZ_diff {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0)
    (r : ℤ) (n : ℕ) :
    lucasUZ p q r * (lucasVZ p q (r * (n + 2 : ℕ)) - q ^ r * lucasVZ p q (r * (n : ℕ))) =
      (p ^ 2 - 4 * q) * lucasUZ p q r ^ 2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
  have hV2 : lucasVZ p q (r * (n + 2 : ℕ)) =
      lucasVZ (lucasVZ p q r) (q ^ r) ((n + 1 : ℤ) + 1) := by
    rw [lucasVZ_mul_eq hq]; push_cast; ring_nf
  have hV0 : lucasVZ p q (r * (n : ℕ)) =
      lucasVZ (lucasVZ p q r) (q ^ r) ((n + 1 : ℤ) - 1) := by
    rw [lucasVZ_mul_eq hq]; ring_nf
  have hdisc := discriminant_mul_lucasUZ_eq_sub (p := lucasVZ p q r) (zpow_ne_zero r hq) (n + 1 : ℤ)
  have hU1 : lucasUZ p q r * lucasUZ (lucasVZ p q r) (q ^ r) (n + 1 : ℤ) =
      lucasUZ p q (r * (n + 1 : ℕ)) := by rw [lucasUZ_mul_eq hq]; rfl
  have hquad := lucasVZ_sq_sub_discriminant_mul_lucasUZ_sq (p := p) hq r
  rw [hV2, hV0, ← hdisc]
  calc
    lucasUZ p q r * ((lucasVZ p q r ^ 2 - 4 * q ^ r) *
        lucasUZ (lucasVZ p q r) (q ^ r) (n + 1 : ℤ))
      = (lucasVZ p q r ^ 2 - 4 * q ^ r) *
          (lucasUZ p q r * lucasUZ (lucasVZ p q r) (q ^ r) (n + 1 : ℤ)) := by ring
    _ = (p ^ 2 - 4 * q) * lucasUZ p q r ^ 2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
        rw [hU1]; linear_combination lucasUZ p q (r * (n + 1 : ℕ)) * hquad

private lemma decimate_conv_step {K : Type*} [Field K] (p q : K) (r : ℤ) (f : ℤ → K)
    (hf : ∀ j : ℤ, f (r * (j + 2)) = lucasVZ p q r * f (r * (j + 1)) - q ^ r * f (r * j))
    (m : ℕ) :
    (∑ k ∈ range (m + 3), f (r * k) * f (r * (m + 2 - k : ℕ))) =
      f 0 * f (r * (m + 2 : ℕ)) +
        lucasVZ p q r * (∑ k ∈ range (m + 2), f (r * k) * f (r * (m + 1 - k : ℕ))) -
        q ^ r * (f (-r) * f (r * (m + 1 : ℕ)) +
          ∑ k ∈ range (m + 1), f (r * k) * f (r * (m - k : ℕ))) := by
  rw [sum_range_succ' (fun k ↦ f (r * k) * f (r * (m + 2 - k : ℕ)))]
  have hterm (k : ℕ) :
      f (r * (k + 1 : ℕ)) * f (r * (m + 2 - (k + 1) : ℕ)) =
        lucasVZ p q r * (f (r * k) * f (r * (m + 1 - k : ℕ))) -
          q ^ r * (f (r * ((k : ℤ) - 1)) * f (r * (m + 1 - k : ℕ))) := by
    have hrec := hf ((k : ℤ) - 1)
    rw [show (k : ℤ) - 1 + 2 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      show (k : ℤ) - 1 + 1 = (k : ℤ) by ring] at hrec
    rw [show m + 2 - (k + 1) = m + 1 - k by omega, hrec]; ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  have hshift : ∑ k ∈ range (m + 2), f (r * ((k : ℤ) - 1)) * f (r * (m + 1 - k : ℕ)) =
      f (-r) * f (r * (m + 1 : ℕ)) +
        ∑ k ∈ range (m + 1), f (r * k) * f (r * (m - k : ℕ)) := by
    rw [sum_range_succ', add_comm]
    congr 1
    · rw [show r * ((0 : ℕ) - 1 : ℤ) = -r by push_cast; ring, Nat.sub_zero]
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring,
        show m + 1 - (k + 1) = m - k by omega]
  rw [hshift]; simp only [Nat.cast_zero, mul_zero, Nat.sub_zero]; ring

/-- Self-convolution of `lucasUZ` (`\eqref{UU_conf}`, `main.tex:348`). -/
private lemma self_conv_lucasUZ {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0)
    (r : ℤ) (n : ℕ) :
    lucasUZ p q r * (p ^ 2 - 4 * q) *
        ∑ k ∈ range (n + 1), lucasUZ p q (r * k) * lucasUZ p q (r * (n - k : ℕ)) =
      (n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) -
        2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
  have hqm : q ^ r ≠ 0 := zpow_ne_zero r hq
  let S : ℕ → K := fun m ↦
    ∑ k ∈ range (m + 1), lucasUZ p q (r * k) * lucasUZ p q (r * (m - k : ℕ))
  let R : ℕ → K := fun m ↦
    (m + 1 : K) * lucasUZ p q r * lucasVZ p q (r * m) - 2 * lucasUZ p q (r * (m + 1 : ℕ))
  have hSrec (m : ℕ) :
      S (m + 2) = lucasVZ p q r * S (m + 1) - q ^ r * S m +
        lucasUZ p q r * lucasUZ p q (r * (m + 1 : ℕ)) := by
    have h := decimate_conv_step p q r (lucasUZ p q) (lucasUZ_decimate_step p hq r) m
    rw [lucasUZ_zero, zero_mul, zero_add, lucasUZ_neg hq r] at h
    change S (m + 2) = lucasVZ p q r * S (m + 1) -
      q ^ r * ((-lucasUZ p q r / q ^ r) * lucasUZ p q (r * (m + 1 : ℕ)) + S m) at h
    rw [h]; field_simp [hqm]; ring
  have hRrec (m : ℕ) :
      R (m + 2) = lucasVZ p q r * R (m + 1) - q ^ r * R m +
        (p ^ 2 - 4 * q) * lucasUZ p q r ^ 2 * lucasUZ p q (r * (m + 1 : ℕ)) := by
    have hV := lucasVZ_decimate_step p hq r (m : ℤ)
    have hU := lucasUZ_decimate_step p hq r ((m + 1 : ℕ) : ℤ)
    rw [← lucasUZ_mul_lucasVZ_diff p hq r m]
    dsimp only [R]
    rw [show ((m + 2 : ℕ) : K) + 1 = (m : K) + 3 by push_cast; ring,
      show ((m + 1 : ℕ) : K) + 1 = (m : K) + 2 by push_cast; ring,
      show r * ((m + 2 : ℕ) : ℤ) = r * ((m : ℤ) + 2) by push_cast; ring,
      show r * ((m + 1 : ℕ) : ℤ) = r * ((m : ℤ) + 1) by push_cast; ring,
      show r * ((m + 3 : ℕ) : ℤ) = r * (((m + 1 : ℕ) : ℤ) + 2) by push_cast; ring]
    have hU' : lucasUZ p q (r * (((m + 1 : ℕ) : ℤ) + 2)) =
        lucasVZ p q r * lucasUZ p q (r * ((m : ℤ) + 2)) -
          q ^ r * lucasUZ p q (r * ((m : ℤ) + 1)) := by
      rw [show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring] at hU
      exact hU
    linear_combination ((m : K) + 2) * lucasUZ p q r * hV - 2 * hU'
  change lucasUZ p q r * (p ^ 2 - 4 * q) * S n = R n
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [S, R, Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, lucasUZ_zero,
      zero_mul, lucasVZ_zero, Nat.cast_one, mul_one]
    ring
  | one =>
    have hU2 : lucasUZ p q (r * (2 : ℕ)) = lucasVZ p q r * lucasUZ p q r := by
      have h := lucasUZ_decimate_step p hq r 0
      rw [show r * ((0 : ℤ) + 2) = r * (2 : ℕ) by push_cast; ring,
        show r * ((0 : ℤ) + 1) = r by ring, mul_zero, lucasUZ_zero, mul_zero, sub_zero] at h
      exact h
    simp only [S, R, sum_range_succ, Nat.cast_zero, mul_zero, lucasUZ_zero, zero_mul,
      Nat.sub_self, mul_zero, add_zero, Nat.cast_one, mul_one, hU2]
    ring
  | more m ih0 ih1 =>
    rw [hSrec, hRrec]; linear_combination lucasVZ p q r * ih1 - q ^ r * ih0

/-- Self-convolution of `lucasVZ` (`\eqref{VV_conf}`, `main.tex:351`). -/
private lemma self_conv_lucasVZ {K : Type*} [Field K] (p : K) {q : K} (hq : q ≠ 0)
    (r : ℤ) (n : ℕ) :
    lucasUZ p q r *
        ∑ k ∈ range (n + 1), lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) +
        2 * lucasUZ p q (r * (n + 1 : ℕ)) := by
  have hqm : q ^ r ≠ 0 := zpow_ne_zero r hq
  let T : ℕ → K := fun m ↦
    ∑ k ∈ range (m + 1), lucasVZ p q (r * k) * lucasVZ p q (r * (m - k : ℕ))
  let R : ℕ → K := fun m ↦
    (m + 1 : K) * lucasUZ p q r * lucasVZ p q (r * m) + 2 * lucasUZ p q (r * (m + 1 : ℕ))
  have hTrec (m : ℕ) :
      T (m + 2) = lucasVZ p q r * T (m + 1) - q ^ r * T m +
        (lucasVZ p q (r * (m + 2 : ℕ)) - q ^ r * lucasVZ p q (r * (m : ℕ))) := by
    have h := decimate_conv_step p q r (lucasVZ p q) (lucasVZ_decimate_step p hq r) m
    rw [lucasVZ_zero, lucasVZ_neg hq r] at h
    change T (m + 2) = 2 * lucasVZ p q (r * (m + 2 : ℕ)) +
      lucasVZ p q r * T (m + 1) -
      q ^ r * ((lucasVZ p q r / q ^ r) * lucasVZ p q (r * (m + 1 : ℕ)) + T m) at h
    have hV := lucasVZ_decimate_step p hq r (m : ℤ)
    rw [show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hV
    rw [h]; field_simp [hqm]; linear_combination hV
  have hRrec (m : ℕ) :
      R (m + 2) = lucasVZ p q r * R (m + 1) - q ^ r * R m +
        lucasUZ p q r * (lucasVZ p q (r * (m + 2 : ℕ)) - q ^ r * lucasVZ p q (r * (m : ℕ))) := by
    have hV := lucasVZ_decimate_step p hq r (m : ℤ)
    have hU := lucasUZ_decimate_step p hq r ((m + 1 : ℕ) : ℤ)
    dsimp only [R]
    rw [show ((m + 2 : ℕ) : K) + 1 = (m : K) + 3 by push_cast; ring,
      show ((m + 1 : ℕ) : K) + 1 = (m : K) + 2 by push_cast; ring,
      show r * ((m + 2 : ℕ) : ℤ) = r * ((m : ℤ) + 2) by push_cast; ring,
      show r * ((m + 1 : ℕ) : ℤ) = r * ((m : ℤ) + 1) by push_cast; ring,
      show r * ((m + 3 : ℕ) : ℤ) = r * (((m + 1 : ℕ) : ℤ) + 2) by push_cast; ring]
    have hU' : lucasUZ p q (r * (((m + 1 : ℕ) : ℤ) + 2)) =
        lucasVZ p q r * lucasUZ p q (r * ((m : ℤ) + 2)) -
          q ^ r * lucasUZ p q (r * ((m : ℤ) + 1)) := by
      rw [show ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 by push_cast; ring,
        show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring] at hU
      exact hU
    linear_combination ((m : K) + 2) * lucasUZ p q r * hV + 2 * hU'
  change lucasUZ p q r * T n = R n
  induction n using Nat.twoStepInduction with
  | zero =>
    dsimp only [T, R]
    simp only [Nat.zero_add, range_one, sum_singleton, Nat.cast_zero, mul_zero, lucasVZ_zero,
      Nat.sub_self, Nat.cast_one, mul_one]
    ring
  | one =>
    have hU2 : lucasUZ p q (r * (2 : ℕ)) = lucasVZ p q r * lucasUZ p q r := by
      have h := lucasUZ_decimate_step p hq r 0
      rw [show r * ((0 : ℤ) + 2) = r * (2 : ℕ) by push_cast; ring,
        show r * ((0 : ℤ) + 1) = r by ring, mul_zero, lucasUZ_zero, mul_zero, sub_zero] at h
      exact h
    simp only [T, R, sum_range_succ, range_one, sum_singleton, Nat.cast_zero, mul_zero,
      lucasVZ_zero, Nat.sub_self, Nat.sub_zero, Nat.cast_one, mul_one, hU2]
    norm_num; ring
  | more m ih0 ih1 =>
    rw [hTrec, hRrec]; linear_combination lucasVZ p q r * ih1 - q ^ r * ih0

/-- **Example 4 (`main.tex:678`).** Weight `T(n, k) = U_{r k} U_{r (n - k)}` in Theorem 14. -/
theorem carlitz_lucas_UU {K : Type*} [Field K] [NeZero (2 : K)]
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (hUr : lucasUZ p q r ≠ 0)
    (hdisc : p ^ 2 - 4 * q ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        lucasUZ p q (r * k) ^ 2 * lucasUZ p q (r * (n - k : ℕ)) * lucasVZ p q (r * (n - k : ℕ)) =
      (lucasUZ p q (r * n) / ((p ^ 2 - 4 * q) * lucasUZ p q r)) *
        ((n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) -
          2 * lucasUZ p q (r * (n + 1 : ℕ))) := by
  have hL := thm_carlitz_lucas p hq r n
    (fun _ k ↦ lucasUZ p q (r * k) * lucasUZ p q (r * (n - k : ℕ)))
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  have hcongr : ∑ k ∈ range (n + 1),
      lucasUZ p q (r * k) ^ 2 * lucasUZ p q (r * (n - k : ℕ)) * lucasVZ p q (r * (n - k : ℕ)) =
      ∑ k ∈ range (n + 1),
        (lucasUZ p q (r * k) * lucasUZ p q (r * (n - k : ℕ))) *
          lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) :=
    sum_congr rfl fun _ _ ↦ by ring
  have hself : ∑ k ∈ range (n + 1), lucasUZ p q (r * k) * lucasUZ p q (r * (n - k : ℕ)) =
      ((n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) -
        2 * lucasUZ p q (r * (n + 1 : ℕ))) / ((p ^ 2 - 4 * q) * lucasUZ p q r) := by
    rw [eq_div_iff (mul_ne_zero hdisc hUr), mul_comm]
    linear_combination self_conv_lucasUZ p hq r n
  rw [hcongr, hL, hself]; ring

/-- **Example 4 (`main.tex:682`).** Weight `T(n, k) = V_{r k} V_{r (n - k)}` in Theorem 14. -/
theorem carlitz_lucas_VV {K : Type*} [Field K] [NeZero (2 : K)]
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (hUr : lucasUZ p q r ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        lucasUZ p q (r * k) * lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) ^ 2 =
      (lucasUZ p q (r * n) / lucasUZ p q r) *
        ((n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) +
          2 * lucasUZ p q (r * (n + 1 : ℕ))) := by
  have hL := thm_carlitz_lucas p hq r n
    (fun _ k ↦ lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)))
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  have hcongr : ∑ k ∈ range (n + 1),
      lucasUZ p q (r * k) * lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) ^ 2 =
      ∑ k ∈ range (n + 1),
        (lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ))) *
          lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) :=
    sum_congr rfl fun _ _ ↦ by ring
  have hself : ∑ k ∈ range (n + 1), lucasVZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      ((n + 1 : K) * lucasUZ p q r * lucasVZ p q (r * n) +
        2 * lucasUZ p q (r * (n + 1 : ℕ))) / lucasUZ p q r := by
    rw [eq_div_iff hUr, mul_comm, self_conv_lucasVZ p hq r n]
  rw [hcongr, hL, hself]; ring

/-- Self-convolution of `chebT` (`\eqref{eq.qa5lyvu}`, `main.tex:358`). -/
private lemma self_conv_chebT {K : Type*} [Field K] [NeZero (2 : K)] (x : K) (r : ℤ) (n : ℕ) :
    2 * chebU (r - 1) x * ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x =
      (n + 1 : K) * chebU (r - 1) x * chebT (r * n) x + chebU (r * (n + 1 : ℕ) - 1) x := by
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  have hV := self_conv_lucasVZ (2 * x) (one_ne_zero (α := K)) r n
  have hsum : ∑ k ∈ range (n + 1),
      lucasVZ (2 * x) 1 (r * k) * lucasVZ (2 * x) 1 (r * (n - k : ℕ)) =
      4 * ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← two_mul_chebT_eq_lucasVZ, ← two_mul_chebT_eq_lucasVZ]; ring
  rw [← two_mul_chebT_eq_lucasVZ, hsum] at hV
  rw [chebU_eq_lucasUZ, sub_add_cancel, chebU_eq_lucasUZ, sub_add_cancel]
  linear_combination hV

/-- Self-convolution of `chebU` (`\eqref{eq.h4s17al}`, `main.tex:362`). -/
private lemma self_conv_chebU {K : Type*} [Field K] [NeZero (2 : K)] (x : K) (r : ℤ) (n : ℕ) :
    2 * (x ^ 2 - 1) * chebU (r - 1) x *
        ∑ k ∈ range (n + 1), chebU (r * k) x * chebU (r * (n - k : ℕ)) x =
      (n + 1 : K) * chebU (r - 1) x * chebT (r * n + 2) x - chebU (r * (n + 1 : ℕ) - 1) x := by
  have hU0 : 2 * (x ^ 2 - 1) * chebU (r - 1) x *
      ∑ k ∈ range (n + 1), lucasUZ (2 * x) 1 (r * k) * lucasUZ (2 * x) 1 (r * (n - k : ℕ)) =
      (n + 1 : K) * chebU (r - 1) x * chebT (r * n) x - chebU (r * (n + 1 : ℕ) - 1) x := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    have hU := self_conv_lucasUZ (2 * x) (one_ne_zero (α := K)) r n
    have hdisc : (2 * x) ^ 2 - 4 * (1 : K) = 4 * (x ^ 2 - 1) := by ring
    rw [hdisc, ← two_mul_chebT_eq_lucasVZ] at hU
    rw [chebU_eq_lucasUZ, sub_add_cancel, chebU_eq_lucasUZ, sub_add_cancel]
    linear_combination hU
  have hstep (m : ℤ) : chebU m x = x * lucasUZ (2 * x) 1 m + chebT m x := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    have h1 := two_mul_lucasUZ_add_one (p := 2 * x) (one_ne_zero (α := K)) m
    have h2 := two_mul_chebT_eq_lucasVZ m x
    rw [chebU_eq_lucasUZ]; linear_combination h1 - h2
  have hexp : ∑ k ∈ range (n + 1), chebU (r * k) x * chebU (r * (n - k : ℕ)) x =
      x ^ 2 * ∑ k ∈ range (n + 1),
          lucasUZ (2 * x) 1 (r * k) * lucasUZ (2 * x) 1 (r * (n - k : ℕ)) +
        ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x +
        x * ∑ k ∈ range (n + 1),
          (lucasUZ (2 * x) 1 (r * k) * chebT (r * (n - k : ℕ)) x +
            chebT (r * k) x * lucasUZ (2 * x) 1 (r * (n - k : ℕ))) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hstep (r * k), hstep (r * (n - k : ℕ))]; ring
  have hcross : ∑ k ∈ range (n + 1),
      (lucasUZ (2 * x) 1 (r * k) * chebT (r * (n - k : ℕ)) x +
        chebT (r * k) x * lucasUZ (2 * x) 1 (r * (n - k : ℕ))) =
      (n + 1 : K) * chebU (r * n - 1) x := by
    have hterm : ∀ k ∈ range (n + 1),
        lucasUZ (2 * x) 1 (r * k) * chebT (r * (n - k : ℕ)) x +
          chebT (r * k) x * lucasUZ (2 * x) 1 (r * (n - k : ℕ)) =
        chebU (r * n - 1) x := by
      intro k hk
      apply mul_left_cancel₀ (two_ne_zero (α := K))
      have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hadd := lucasUZ_mul_lucasVZ_add (2 * x) (one_ne_zero (α := K))
        (r * k) (r * (n - k : ℕ))
      have hidx : r * (k : ℤ) + r * ((n - k : ℕ) : ℤ) = r * (n : ℤ) := by
        rw [Int.ofNat_sub hle]; ring
      rw [hidx, ← two_mul_chebT_eq_lucasVZ, ← two_mul_chebT_eq_lucasVZ] at hadd
      rw [chebU_eq_lucasUZ, sub_add_cancel]; linear_combination hadd
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have ht2 : chebT (r * n + 2) x =
      (2 * x ^ 2 - 1) * chebT (r * n) x + 2 * x * (x ^ 2 - 1) * chebU (r * n - 1) x := by
    have hV1 := discriminant_mul_lucasUZ_eq_mul_sub (p := 2 * x) (one_ne_zero (α := K)) (r * n)
    rw [← two_mul_chebT_eq_lucasVZ, ← two_mul_chebT_eq_lucasVZ] at hV1
    have hT2 := chebT_add_two (r * n) x
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    calc
      2 * chebT (r * n + 2) x = 4 * x * chebT (r * n + 1) x - 2 * chebT (r * n) x := by
        rw [hT2]; ring
      _ = 2 * ((2 * x ^ 2 - 1) * chebT (r * n) x +
            2 * x * (x ^ 2 - 1) * chebU (r * n - 1) x) := by
        rw [chebU_eq_lucasUZ, sub_add_cancel]; linear_combination -x * hV1
  rw [hexp, hcross, mul_add, mul_add]
  have hT := self_conv_chebT x r n
  calc
    2 * (x ^ 2 - 1) * chebU (r - 1) x *
        (x ^ 2 * ∑ k ∈ range (n + 1),
          lucasUZ (2 * x) 1 (r * k) * lucasUZ (2 * x) 1 (r * (n - k : ℕ))) +
      2 * (x ^ 2 - 1) * chebU (r - 1) x *
        ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x +
      2 * (x ^ 2 - 1) * chebU (r - 1) x * (x * ((n + 1 : K) * chebU (r * n - 1) x))
      = x ^ 2 * (2 * (x ^ 2 - 1) * chebU (r - 1) x *
          ∑ k ∈ range (n + 1),
            lucasUZ (2 * x) 1 (r * k) * lucasUZ (2 * x) 1 (r * (n - k : ℕ))) +
        (x ^ 2 - 1) * (2 * chebU (r - 1) x *
          ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x) +
        2 * x * (x ^ 2 - 1) * (n + 1 : K) * chebU (r - 1) x * chebU (r * n - 1) x := by ring
    _ = (n + 1 : K) * chebU (r - 1) x * chebT (r * n + 2) x - chebU (r * (n + 1 : ℕ) - 1) x := by
        rw [hU0, hT, ht2]; ring

/-- **Example 5 (`main.tex:690`).** Weight `T(n, k) = t_{r k}(x) t_{r (n - k)}(x)` in Theorem 14. -/
theorem carlitz_cheb_TT {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K) (r : ℤ) (hur : chebU (r - 1) x ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        chebU (r * k - 1) x * chebT (r * k) x * chebT (r * (n - k : ℕ)) x ^ 2 =
      (chebU (r * n - 1) x / (4 * chebU (r - 1) x)) *
        ((n + 1 : K) * chebU (r - 1) x * chebT (r * n) x + chebU (r * (n + 1 : ℕ) - 1) x) := by
  have hC := thm_carlitz_cheb x r n
    (fun _ k ↦ chebT (r * k) x * chebT (r * (n - k : ℕ)) x)
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  have hcongr : ∑ k ∈ range (n + 1),
      chebU (r * k - 1) x * chebT (r * k) x * chebT (r * (n - k : ℕ)) x ^ 2 =
      ∑ k ∈ range (n + 1),
        (chebT (r * k) x * chebT (r * (n - k : ℕ)) x) *
          chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x :=
    sum_congr rfl fun _ _ ↦ by ring
  have hself : ∑ k ∈ range (n + 1), chebT (r * k) x * chebT (r * (n - k : ℕ)) x =
      ((n + 1 : K) * chebU (r - 1) x * chebT (r * n) x + chebU (r * (n + 1 : ℕ) - 1) x) /
        (2 * chebU (r - 1) x) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hur), mul_comm, self_conv_chebT x r n]
  have h4 : (4 : K) = 2 * 2 := by norm_num
  rw [hcongr, hC, hself, h4]; field_simp [hur]

/-- **Example 5 (`main.tex:695`).** Weight `T(n, k) = u_{r k}(x) u_{r (n - k)}(x)` in Theorem 14. -/
theorem carlitz_cheb_UU {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K) (hx : x ^ 2 - 1 ≠ 0) (r : ℤ) (hur : chebU (r - 1) x ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        chebU (r * k - 1) x * chebU (r * k) x * chebU (r * (n - k : ℕ)) x *
          chebT (r * (n - k : ℕ)) x =
      (chebU (r * n - 1) x / (4 * (x ^ 2 - 1) * chebU (r - 1) x)) *
        ((n + 1 : K) * chebU (r - 1) x * chebT (r * n + 2) x - chebU (r * (n + 1 : ℕ) - 1) x) := by
  have hC := thm_carlitz_cheb x r n
    (fun _ k ↦ chebU (r * k) x * chebU (r * (n - k : ℕ)) x)
    (fun k hle ↦ by rw [Nat.sub_sub_self hle, mul_comm])
  have hcongr : ∑ k ∈ range (n + 1),
      chebU (r * k - 1) x * chebU (r * k) x * chebU (r * (n - k : ℕ)) x *
        chebT (r * (n - k : ℕ)) x =
      ∑ k ∈ range (n + 1),
        (chebU (r * k) x * chebU (r * (n - k : ℕ)) x) *
          chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x :=
    sum_congr rfl fun _ _ ↦ by ring
  have hself : ∑ k ∈ range (n + 1), chebU (r * k) x * chebU (r * (n - k : ℕ)) x =
      ((n + 1 : K) * chebU (r - 1) x * chebT (r * n + 2) x - chebU (r * (n + 1 : ℕ) - 1) x) /
        (2 * (x ^ 2 - 1) * chebU (r - 1) x) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hx) hur), mul_comm, self_conv_chebU x r n]
  have h4 : (4 : K) = 2 * 2 := by norm_num
  rw [hcongr, hC, hself, h4]; field_simp [hx, hur]

end QuadraticSequenceWeights

/-! ### Binomial weight specializations (Examples 6–9) -/

section BinomialWeights

private lemma sum_range_choose_cast (R : Type*) [Semiring R] (n : ℕ) :
    ∑ k ∈ range (n + 1), (Nat.choose n k : R) = (2 : R) ^ n := by
  have h := congr_arg (Nat.cast (R := R)) (Nat.sum_range_choose n)
  push_cast at h; exact h

/-- **Example 6 (`main.tex:705`).** Binomial weight `T(n, k) = Nat.choose n k` for Lucas
sequences. -/
theorem carlitz_lucas_choose {K : Type*} [Field K] [NeZero (2 : K)]
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : K) * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (2 : K) ^ n * lucasUZ p q (r * n) := by
  have hL := thm_carlitz_lucas p hq r n (fun _ k ↦ (Nat.choose n k : K))
    (fun k hle ↦ by rw [Nat.choose_symm hle])
  rw [hL, sum_range_choose_cast, mul_comm]

/-- **Example 6 (`main.tex:709`).** Binomial weight `T(n, k) = Nat.choose n k` for Chebyshev
polynomials (`n ≥ 1`). -/
theorem carlitz_cheb_choose {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : K) * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (2 : K) ^ (n - 1) * chebU (r * n - 1) x := by
  have hC := thm_carlitz_cheb x r n (fun _ k ↦ (Nat.choose n k : K))
    (fun k hle ↦ by rw [Nat.choose_symm hle])
  have hpow : (2 : K) ^ n = 2 * (2 : K) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hC, sum_range_choose_cast, hpow]; field_simp [two_ne_zero (α := K)]

private lemma sum_range_choose_sq_cast (R : Type*) [Semiring R] (n : ℕ) :
    ∑ k ∈ range (n + 1), (Nat.choose n k : R) ^ 2 = (Nat.choose (2 * n) n : R) := by
  have h := congr_arg (Nat.cast (R := R)) (Nat.sum_range_choose_sq n)
  push_cast at h; exact h

/-- **Example 7 (`main.tex:716`).** Squared binomial weight `T(n, k) = (Nat.choose n k)^2` for
Lucas sequences. -/
theorem carlitz_lucas_choose_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        ((Nat.choose n k : K) ^ 2) * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (Nat.choose (2 * n) n : K) * lucasUZ p q (r * n) := by
  have hL := thm_carlitz_lucas p hq r n (fun _ k ↦ (Nat.choose n k : K) ^ 2)
    (fun k hle ↦ by rw [Nat.choose_symm hle])
  rw [hL, sum_range_choose_sq_cast, mul_comm]

/-- **Example 7 (`main.tex:720`).** Squared binomial weight `T(n, k) = (Nat.choose n k)^2` for
Chebyshev polynomials. -/
theorem carlitz_cheb_choose_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K) (r : ℤ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        ((Nat.choose n k : K) ^ 2) * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (Nat.choose (2 * n) n : K) * (chebU (r * n - 1) x / 2) := by
  have hC := thm_carlitz_cheb x r n (fun _ k ↦ (Nat.choose n k : K) ^ 2)
    (fun k hle ↦ by rw [Nat.choose_symm hle])
  rw [hC, sum_range_choose_sq_cast, mul_comm]

private lemma sum_range_two_mul_add_one (f : ℕ → ℤ) (n : ℕ) :
    ∑ m ∈ range (2 * n + 1), f m =
      (∑ k ∈ range (n + 1), f (2 * k)) + ∑ k ∈ range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun k ↦ f (2 * k)) (n + 1), sum_range_succ (fun k ↦ f (2 * k)),
      sum_range_succ (fun k ↦ f (2 * k + 1)),
      show (2 * n + 1) + 1 = 2 * (n + 1) by omega]
    ring

/-- **Example 8 helper (`main.tex:739`).** Sum of even-indexed binomial coefficients
`∑_{k=0}^n Nat.choose (2 * n) (2 * k) = 2 ^ (2 * n - 1)` for `1 ≤ n`. -/
theorem sum_choose_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), Nat.choose (2 * n) (2 * k) = 2 ^ (2 * n - 1) := by
  have hadd : ∑ m ∈ range (2 * n + 1), ((2 * n).choose m : ℤ) = (2 : ℤ) ^ (2 * n) :=
    sum_range_choose_cast ℤ (2 * n)
  have halt : ∑ m ∈ range (2 * n + 1), ((-1 : ℤ) ^ m * (2 * n).choose m) = 0 :=
    Int.alternating_sum_range_choose_of_ne (by omega)
  have heven_odd := sum_range_two_mul_add_one
    (fun m ↦ ((2 * n).choose m : ℤ) + (-1 : ℤ) ^ m * (2 * n).choose m) n
  have heven : ∑ k ∈ range (n + 1),
      (((2 * n).choose (2 * k) : ℤ) + (-1 : ℤ) ^ (2 * k) * (2 * n).choose (2 * k)) =
      2 * ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [pow_mul, neg_one_sq, one_pow, one_mul]; ring
  have hodd : ∑ k ∈ range n,
      (((2 * n).choose (2 * k + 1) : ℤ) + (-1 : ℤ) ^ (2 * k + 1) * (2 * n).choose (2 * k + 1)) =
      0 :=
    sum_eq_zero fun k _ ↦ by rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring
  rw [heven, hodd, add_zero] at heven_odd
  have hpow : (2 : ℤ) ^ (2 * n) = 2 * (2 : ℤ) ^ (2 * n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 2 * n by omega), pow_succ']
  have hz : (2 : ℤ) * ∑ k ∈ range (n + 1), ((2 * n).choose (2 * k) : ℤ) =
      2 * (2 : ℤ) ^ (2 * n - 1) := by
    rw [← heven_odd, sum_add_distrib, hadd, halt, add_zero, hpow]
  have hres := mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hz
  exact Nat.cast_inj (R := ℤ).mp (by push_cast; exact hres)

private lemma sum_choose_two_mul_cast (R : Type*) [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1), (Nat.choose (2 * n) (2 * k) : R) = (2 : R) ^ (2 * n - 1) := by
  have h := congr_arg (Nat.cast (R := R)) (sum_choose_two_mul hn)
  push_cast at h; exact h

/-- **Example 8 (`main.tex:731`).** Bisected binomial weight `T(n, k) = Nat.choose (2 * n) (2 * k)`
for Lucas sequences (`1 ≤ n`). -/
theorem carlitz_lucas_choose_2n {K : Type*} [Field K] [NeZero (2 : K)]
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose (2 * n) (2 * k) : K) * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (2 : K) ^ (2 * n - 1) * lucasUZ p q (r * n) := by
  have hL := thm_carlitz_lucas p hq r n (fun _ k ↦ (Nat.choose (2 * n) (2 * k) : K))
    (fun k hle ↦ by rw [show 2 * (n - k) = 2 * n - 2 * k by omega, Nat.choose_symm (by omega)])
  rw [hL, sum_choose_two_mul_cast K hn, mul_comm]

/-- **Example 8 (`main.tex:735`).** Bisected binomial weight `T(n, k) = Nat.choose (2 * n) (2 * k)`
for Chebyshev polynomials (`1 ≤ n`). -/
theorem carlitz_cheb_choose_2n {K : Type*} [Field K] [NeZero (2 : K)]
    (x : K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose (2 * n) (2 * k) : K) * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (4 : K) ^ (n - 1) * chebU (r * n - 1) x := by
  have hC := thm_carlitz_cheb x r n (fun _ k ↦ (Nat.choose (2 * n) (2 * k) : K))
    (fun k hle ↦ by rw [show 2 * (n - k) = 2 * n - 2 * k by omega, Nat.choose_symm (by omega)])
  have hpow : (2 : K) ^ (2 * n - 1) = (4 : K) ^ (n - 1) * 2 := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul,
      show (2 : K) ^ 2 = 4 by norm_num]
  rw [hC, sum_choose_two_mul_cast K hn, hpow]; field_simp [two_ne_zero (α := K)]

private def binomMod3 (m : ℕ) (r : Fin 3) : ℤ :=
  ∑ j ∈ range (m + 1), if j % 3 = r.1 then (m.choose j : ℤ) else 0

private lemma binomMod3_sum (m : ℕ) :
    binomMod3 m 0 + binomMod3 m 1 + binomMod3 m 2 = (2 : ℤ) ^ m := by
  have hpart (j : ℕ) :
      (if j % 3 = 0 then (m.choose j : ℤ) else 0) +
        (if j % 3 = 1 then (m.choose j : ℤ) else 0) +
        (if j % 3 = 2 then (m.choose j : ℤ) else 0) = (m.choose j : ℤ) := by
    have hm : j % 3 < 3 := Nat.mod_lt j (by decide)
    interval_cases h : j % 3 <;> simp
  dsimp only [binomMod3]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  rw [← sum_add_distrib, ← sum_add_distrib]
  simp_rw [hpart]
  exact sum_range_choose_cast ℤ m

private lemma binomMod3_succ (m : ℕ) :
    binomMod3 (m + 1) 0 = binomMod3 m 0 + binomMod3 m 2 ∧
      binomMod3 (m + 1) 1 = binomMod3 m 1 + binomMod3 m 0 ∧
      binomMod3 (m + 1) 2 = binomMod3 m 2 + binomMod3 m 1 := by
  have hstep (r : Fin 3) :
      binomMod3 (m + 1) r = binomMod3 m r +
        ∑ j ∈ range (m + 1), if (j + 1) % 3 = r.1 then (m.choose j : ℤ) else 0 := by
    dsimp only [binomMod3]
    rw [sum_range_succ' (fun j ↦ if j % 3 = r.1 then ((m + 1).choose j : ℤ) else 0),
      Nat.choose_zero_right, Nat.cast_one, Nat.zero_mod]
    have hsplit : ∑ k ∈ range (m + 1),
        (if (k + 1) % 3 = r.1 then ((m + 1).choose (k + 1) : ℤ) else 0) =
        (∑ k ∈ range (m + 1), if (k + 1) % 3 = r.1 then (m.choose (k + 1) : ℤ) else 0) +
          ∑ k ∈ range (m + 1), if (k + 1) % 3 = r.1 then (m.choose k : ℤ) else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; split_ifs <;> ring
    have hreasm :
        (∑ k ∈ range (m + 1), if (k + 1) % 3 = r.1 then (m.choose (k + 1) : ℤ) else 0) +
          (if 0 = r.1 then (1 : ℤ) else 0) =
        ∑ j ∈ range (m + 1), if j % 3 = r.1 then (m.choose j : ℤ) else 0 := by
      rw [sum_range_succ (fun k ↦ if (k + 1) % 3 = r.1 then (m.choose (k + 1) : ℤ) else 0),
        Nat.choose_succ_self, Nat.cast_zero, ite_self, add_zero,
        sum_range_succ' (fun j ↦ if j % 3 = r.1 then (m.choose j : ℤ) else 0),
        Nat.choose_zero_right, Nat.cast_one, Nat.zero_mod]
    rw [hsplit, add_assoc, add_left_comm, hreasm, add_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [hstep 0]
    simp [binomMod3, show ∀ j : ℕ, ((j + 1) % 3 = 0 ↔ j % 3 = 2) from fun j ↦ by omega]
  · rw [hstep 1]
    simp [binomMod3, show ∀ j : ℕ, ((j + 1) % 3 = 1 ↔ j % 3 = 0) from fun j ↦ by omega]
  · rw [hstep 2]
    simp [binomMod3, show ∀ j : ℕ, ((j + 1) % 3 = 2 ↔ j % 3 = 1) from fun j ↦ by omega]

private lemma binomMod3_character (n : ℕ) :
    2 * binomMod3 (3 * n) 0 - binomMod3 (3 * n) 1 - binomMod3 (3 * n) 2 =
      2 * (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [binomMod3]
  | succ n ih =>
    have hm1 := binomMod3_succ (3 * n)
    have hm2 := binomMod3_succ (3 * n + 1)
    have hm3 := binomMod3_succ (3 * n + 2)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by omega, hm3.1, hm3.2.1, hm3.2.2,
      hm2.1, hm2.2.1, hm2.2.2, hm1.1, hm1.2.1, hm1.2.2, pow_succ]
    linear_combination -ih

private lemma sum_range_three_mul_add_one (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ range (3 * n + 1), f j =
      (∑ k ∈ range (n + 1), f (3 * k)) + (∑ k ∈ range n, f (3 * k + 1)) +
        ∑ k ∈ range n, f (3 * k + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) + 1 = (3 * n + 1) + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ (fun k ↦ f (3 * k)) (n + 1),
      sum_range_succ (fun k ↦ f (3 * k)), sum_range_succ (fun k ↦ f (3 * k + 1)),
      sum_range_succ (fun k ↦ f (3 * k + 2)),
      show (3 * n + 1) + 1 + 1 = 3 * (n + 1) by omega]
    ring

private lemma binomMod3_three_mul_eq (n : ℕ) :
    binomMod3 (3 * n) 0 = ∑ k ∈ range (n + 1), ((3 * n).choose (3 * k) : ℤ) := by
  dsimp only [binomMod3]
  simp only [Fin.val_zero]
  rw [sum_range_three_mul_add_one]
  simp only [Nat.mul_mod_right, ↓reduceIte,
    show ∀ k, ¬ ((3 * k + 1) % 3 = 0) by intro k; omega,
    show ∀ k, ¬ ((3 * k + 2) % 3 = 0) by intro k; omega,
    sum_const_zero, add_zero]

/-- **Example 9 helper (`main.tex:754`).** Trisected binomial sum identity:
`3 * ∑_{k=0}^n Nat.choose (3 * n) (3 * k) = 2 * (2 ^ (3 * n - 1) + (-1) ^ n)` for `1 ≤ n`. -/
theorem sum_choose_three_mul {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (3 : K) * (∑ k ∈ range (n + 1), (Nat.choose (3 * n) (3 * k) : K)) =
      2 * ((2 : K) ^ (3 * n - 1) + (-1 : K) ^ n) := by
  have hz : (3 : ℤ) * ∑ k ∈ range (n + 1), ((3 * n).choose (3 * k) : ℤ) =
      (2 : ℤ) ^ (3 * n) + 2 * (-1 : ℤ) ^ n := by
    rw [← binomMod3_three_mul_eq n]
    linear_combination binomMod3_sum (3 * n) + binomMod3_character n
  have hcast : (3 : K) * ∑ k ∈ range (n + 1), ((3 * n).choose (3 * k) : K) =
      (2 : K) ^ (3 * n) + 2 * (-1 : K) ^ n := by
    have h := congr_arg (Int.cast (R := K)) hz
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast, Int.cast_add,
      Int.cast_pow, Int.cast_neg, Int.cast_one] using h
  have hpow : (2 : K) ^ (3 * n) = 2 * (2 : K) ^ (3 * n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ 3 * n by omega), pow_succ']
  rw [hcast, hpow]; ring

/-- **Example 9 (`main.tex:746`).** Trisected binomial weight `T(n, k) = Nat.choose (3 * n) (3 * k)`
for Lucas sequences (`1 ≤ n`, `3 ≠ 0`). -/
theorem carlitz_lucas_choose_3n {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0)
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose (3 * n) (3 * k) : K) * lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      (2 / 3 : K) * lucasUZ p q (r * n) * ((2 : K) ^ (3 * n - 1) + (-1 : K) ^ n) := by
  have hL := thm_carlitz_lucas p hq r n (fun _ k ↦ (Nat.choose (3 * n) (3 * k) : K))
    (fun k hle ↦ by rw [show 3 * (n - k) = 3 * n - 3 * k by omega, Nat.choose_symm (by omega)])
  have h := sum_choose_three_mul (K := K) hn
  rw [hL]; field_simp [h3]; linear_combination lucasUZ p q (r * n) * h

/-- **Example 9 (`main.tex:750`).** Trisected binomial weight `T(n, k) = Nat.choose (3 * n) (3 * k)`
for Chebyshev polynomials (`1 ≤ n`, `3 ≠ 0`). -/
theorem carlitz_cheb_choose_3n {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0)
    (x : K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose (3 * n) (3 * k) : K) * chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (1 / 3 : K) * chebU (r * n - 1) x * ((2 : K) ^ (3 * n - 1) + (-1 : K) ^ n) := by
  have hC := thm_carlitz_cheb x r n (fun _ k ↦ (Nat.choose (3 * n) (3 * k) : K))
    (fun k hle ↦ by rw [show 3 * (n - k) = 3 * n - 3 * k by omega, Nat.choose_symm (by omega)])
  have h := sum_choose_three_mul (K := K) hn
  rw [hC]; field_simp [h3]; linear_combination chebU (r * n - 1) x * h

end BinomialWeights

/-! ### Bernoulli polynomial convolution specialization (Example 10) -/

section BernoulliWeights

private lemma derivative_rescale_exp {A : Type*} [CommRing A] [Algebra ℚ A] (t : A) :
    PowerSeries.derivative (PowerSeries.rescale t (PowerSeries.exp A)) =
      PowerSeries.C t * PowerSeries.rescale t (PowerSeries.exp A) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    pow_succ' t n, Nat.factorial_succ, Nat.cast_mul, ← map_natCast (algebraMap ℚ A),
    Nat.cast_add, Nat.cast_one, mul_assoc (t * t ^ n), mul_assoc t (t ^ n),
    ← map_one (algebraMap ℚ A), ← map_add, ← map_mul]
  congr 2
  have hfac : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnp1 : ((n : ℚ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

private lemma rescale_add_exp {A : Type*} [CommRing A] [Algebra ℚ A] (s t : A) :
    PowerSeries.rescale (s + t) (PowerSeries.exp A) =
      PowerSeries.rescale s (PowerSeries.exp A) * PowerSeries.rescale t (PowerSeries.exp A) := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, Commute.add_pow (Commute.all s t) n,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  dsimp only
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hchoose : (n.choose k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
      (Nat.factorial n : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have h1 : (n.choose k : A) * algebraMap ℚ A (1 / (Nat.factorial n : ℚ)) =
      algebraMap ℚ A (1 / (Nat.factorial k : ℚ)) *
        algebraMap ℚ A (1 / (Nat.factorial (n - k) : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, ← map_mul]
    congr 1
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hch : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hle)
    rw [← hchoose]; field_simp
  calc
    s ^ k * t ^ (n - k) * (n.choose k : A) * algebraMap ℚ A (1 / (Nat.factorial n : ℚ))
      = s ^ k * t ^ (n - k) *
          ((n.choose k : A) * algebraMap ℚ A (1 / (Nat.factorial n : ℚ))) := by ring
    _ = s ^ k * algebraMap ℚ A (1 / (Nat.factorial k : ℚ)) *
          (t ^ (n - k) * algebraMap ℚ A (1 / (Nat.factorial (n - k) : ℚ))) := by rw [h1]; ring

private lemma exp_sub_one_ne_zero (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    PowerSeries.exp A - 1 ≠ 0 := by
  intro h
  have h1 := congr_arg (PowerSeries.coeff 1) h
  simp [PowerSeries.coeff_exp] at h1

private lemma bernoulli_egf_sq_eq {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A] (t : A) :
    (PowerSeries.mk fun n ↦
        Polynomial.aeval t ((1 / (Nat.factorial n : ℚ)) • Polynomial.bernoulli n)) ^ 2 =
      (PowerSeries.C (2 * t) - 1) * PowerSeries.X *
          (PowerSeries.mk fun n ↦
            Polynomial.aeval (2 * t) ((1 / (Nat.factorial n : ℚ)) • Polynomial.bernoulli n)) -
        (PowerSeries.X * PowerSeries.derivative (PowerSeries.mk fun n ↦
            Polynomial.aeval (2 * t) ((1 / (Nat.factorial n : ℚ)) • Polynomial.bernoulli n)) -
          PowerSeries.mk fun n ↦
            Polynomial.aeval (2 * t) ((1 / (Nat.factorial n : ℚ)) • Polynomial.bernoulli n)) := by
  let F := PowerSeries.mk fun n ↦
    Polynomial.aeval t ((1 / (Nat.factorial n : ℚ)) • Polynomial.bernoulli n)
  let G := PowerSeries.mk fun n ↦
    Polynomial.aeval (2 * t) ((1 / (Nat.factorial n : ℚ)) • Polynomial.bernoulli n)
  let E := PowerSeries.exp A - 1
  have hE2 : E ^ 2 ≠ 0 := pow_ne_zero 2 (exp_sub_one_ne_zero A)
  have hF : F * E = PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp A) :=
    Polynomial.bernoulli_generating_function t
  have hG : G * E = PowerSeries.X * PowerSeries.rescale (2 * t) (PowerSeries.exp A) :=
    Polynomial.bernoulli_generating_function (2 * t)
  have hFE2 : F ^ 2 * E ^ 2 = PowerSeries.X * (G * E) := by
    calc
      F ^ 2 * E ^ 2 = (F * E) ^ 2 := by ring
      _ = PowerSeries.X ^ 2 * PowerSeries.rescale (2 * t) (PowerSeries.exp A) := by
          rw [hF, two_mul, rescale_add_exp]; ring
      _ = PowerSeries.X * (G * E) := by rw [hG]; ring
  have hdG : PowerSeries.derivative G * E + G * PowerSeries.exp A =
      (1 + PowerSeries.C (2 * t) * PowerSeries.X) *
        PowerSeries.rescale (2 * t) (PowerSeries.exp A) := by
    have h1 := congr_arg PowerSeries.derivative hG
    have hdE : PowerSeries.derivative E = PowerSeries.exp A := by
      simp [E, PowerSeries.derivative_exp]
    rw [Derivation.leibniz, hdE, Derivation.leibniz, PowerSeries.derivative_X,
      derivative_rescale_exp] at h1
    simp only [smul_eq_mul] at h1
    linear_combination h1
  have hId : ((PowerSeries.C (2 * t) - 1) * PowerSeries.X * G -
      (PowerSeries.X * PowerSeries.derivative G - G)) * E ^ 2 = F ^ 2 * E ^ 2 := by
    have h1 : PowerSeries.X * PowerSeries.derivative G * E ^ 2 +
        PowerSeries.X * G * PowerSeries.exp A * E =
        (1 + PowerSeries.C (2 * t) * PowerSeries.X) * G * E ^ 2 := by
      calc
        PowerSeries.X * PowerSeries.derivative G * E ^ 2 +
            PowerSeries.X * G * PowerSeries.exp A * E
          = PowerSeries.X * E * (PowerSeries.derivative G * E + G * PowerSeries.exp A) := by ring
        _ = (1 + PowerSeries.C (2 * t) * PowerSeries.X) *
              (PowerSeries.X * PowerSeries.rescale (2 * t) (PowerSeries.exp A)) * E := by
            rw [hdG]; ring
        _ = (1 + PowerSeries.C (2 * t) * PowerSeries.X) * G * E ^ 2 := by rw [← hG]; ring
    have hexp : PowerSeries.exp A = E + 1 := by simp [E]
    rw [hexp] at h1
    rw [hFE2]
    linear_combination -h1
  exact mul_right_cancel₀ hE2 hId.symm

/-- **Example 10 helper (`main.tex:769`).** Agoh's convolution identity for Bernoulli polynomials
over any characteristic-zero field `K` (`1 ≤ n`). -/
theorem agoh_bernoulli_conv_aeval {K : Type*} [Field K] [CharZero K] (x : K) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : K) * Polynomial.aeval x (Polynomial.bernoulli k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) =
      (n : K) * (2 * x - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli (n - 1)) -
        ((n : K) - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hid := congr_arg (PowerSeries.coeff (m + 1)) (bernoulli_egf_sq_eq x)
  rw [sq, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    map_sub, map_sub, ← map_one PowerSeries.C, ← map_sub PowerSeries.C,
    mul_assoc (PowerSeries.C (2 * x - 1)), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hid
  simp only [PowerSeries.coeff_mk] at hid
  have hmul := congr_arg (fun z : K ↦ ((Nat.factorial (m + 1) : ℚ) : K) * z) hid
  have hlhs : ((Nat.factorial (m + 1) : ℚ) : K) * ∑ k ∈ range (m + 1 + 1),
      Polynomial.aeval x ((1 / (Nat.factorial k : ℚ)) • Polynomial.bernoulli k) *
        Polynomial.aeval x
          ((1 / (Nat.factorial (m + 1 - k) : ℚ)) • Polynomial.bernoulli (m + 1 - k)) =
      ∑ k ∈ range (m + 1 + 1),
        (Nat.choose (m + 1) k : K) * Polynomial.aeval x (Polynomial.bernoulli k) *
          Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]
    have hchoose : ((m + 1).choose k : ℚ) * (Nat.factorial k : ℚ) *
        (Nat.factorial (m + 1 - k) : ℚ) = (Nat.factorial (m + 1) : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have h1 : ((Nat.factorial (m + 1) : ℚ) : K) *
        (algebraMap ℚ K (1 / (Nat.factorial k : ℚ)) *
          algebraMap ℚ K (1 / (Nat.factorial (m + 1 - k) : ℚ))) =
        (Nat.choose (m + 1) k : K) := by
      rw [Rat.cast_natCast, ← map_natCast (algebraMap ℚ K), ← map_mul, ← map_mul]
      conv_rhs => rw [← map_natCast (algebraMap ℚ K)]
      congr 1
      rw [Nat.cast_choose ℚ hle]
      have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfnk : (Nat.factorial (m + 1 - k) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - k))
      rw [← hchoose]; field_simp
    calc
      ((Nat.factorial (m + 1) : ℚ) : K) *
          (algebraMap ℚ K (1 / (Nat.factorial k : ℚ)) *
              Polynomial.aeval x (Polynomial.bernoulli k) *
            (algebraMap ℚ K (1 / (Nat.factorial (m + 1 - k) : ℚ)) *
              Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k))))
        = (((Nat.factorial (m + 1) : ℚ) : K) *
            (algebraMap ℚ K (1 / (Nat.factorial k : ℚ)) *
              algebraMap ℚ K (1 / (Nat.factorial (m + 1 - k) : ℚ)))) *
          Polynomial.aeval x (Polynomial.bernoulli k) *
          Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k)) := by ring
      _ = (Nat.choose (m + 1) k : K) * Polynomial.aeval x (Polynomial.bernoulli k) *
            Polynomial.aeval x (Polynomial.bernoulli (m + 1 - k)) := by rw [h1]
  have hrhs1 : ((Nat.factorial (m + 1) : ℚ) : K) *
      ((2 * x - 1) *
        Polynomial.aeval (2 * x) ((1 / (Nat.factorial m : ℚ)) • Polynomial.bernoulli m)) =
      ((m + 1 : ℕ) : K) * (2 * x - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli m) := by
    rw [map_smul, Algebra.smul_def]
    have h1 : ((Nat.factorial (m + 1) : ℚ) : K) *
        algebraMap ℚ K (1 / (Nat.factorial m : ℚ)) = ((m + 1 : ℕ) : K) := by
      rw [Rat.cast_natCast, ← map_natCast (algebraMap ℚ K), ← map_mul, Nat.factorial_succ,
        Nat.cast_mul]
      have hfm : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hsimp : ((m + 1 : ℕ) : ℚ) * (Nat.factorial m : ℚ) *
          (1 / (Nat.factorial m : ℚ)) = ((m + 1 : ℕ) : ℚ) := by field_simp
      rw [hsimp, map_natCast]
    calc
      ((Nat.factorial (m + 1) : ℚ) : K) *
          ((2 * x - 1) *
            (algebraMap ℚ K (1 / (Nat.factorial m : ℚ)) *
              Polynomial.aeval (2 * x) (Polynomial.bernoulli m)))
        = (((Nat.factorial (m + 1) : ℚ) : K) *
            algebraMap ℚ K (1 / (Nat.factorial m : ℚ))) *
            (2 * x - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli m) := by ring
      _ = ((m + 1 : ℕ) : K) * (2 * x - 1) *
            Polynomial.aeval (2 * x) (Polynomial.bernoulli m) := by rw [h1]
  have hrhs2 : ((Nat.factorial (m + 1) : ℚ) : K) *
      (Polynomial.aeval (2 * x)
          ((1 / (Nat.factorial (m + 1) : ℚ)) • Polynomial.bernoulli (m + 1)) * ((m : K) + 1) -
        Polynomial.aeval (2 * x)
          ((1 / (Nat.factorial (m + 1) : ℚ)) • Polynomial.bernoulli (m + 1))) =
      (((m + 1 : ℕ) : K) - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli (m + 1)) := by
    rw [map_smul, Algebra.smul_def]
    have h1 : ((Nat.factorial (m + 1) : ℚ) : K) *
        algebraMap ℚ K (1 / (Nat.factorial (m + 1) : ℚ)) = 1 := by
      rw [Rat.cast_natCast, ← map_natCast (algebraMap ℚ K), ← map_mul]
      have hfn : (Nat.factorial (m + 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hsimp : (Nat.factorial (m + 1) : ℚ) * (1 / (Nat.factorial (m + 1) : ℚ)) = 1 := by
        field_simp
      rw [hsimp, map_one]
    calc
      ((Nat.factorial (m + 1) : ℚ) : K) *
          (algebraMap ℚ K (1 / (Nat.factorial (m + 1) : ℚ)) *
              Polynomial.aeval (2 * x) (Polynomial.bernoulli (m + 1)) * ((m : K) + 1) -
            algebraMap ℚ K (1 / (Nat.factorial (m + 1) : ℚ)) *
              Polynomial.aeval (2 * x) (Polynomial.bernoulli (m + 1)))
        = (((Nat.factorial (m + 1) : ℚ) : K) *
            algebraMap ℚ K (1 / (Nat.factorial (m + 1) : ℚ))) *
            (((m + 1 : ℕ) : K) - 1) *
            Polynomial.aeval (2 * x) (Polynomial.bernoulli (m + 1)) := by
          rw [Nat.cast_add, Nat.cast_one]; ring
      _ = (((m + 1 : ℕ) : K) - 1) *
            Polynomial.aeval (2 * x) (Polynomial.bernoulli (m + 1)) := by rw [h1, one_mul]
  rw [hlhs, mul_sub, hrhs1, hrhs2] at hmul
  exact hmul

/-- **Example 10 helper (`main.tex:769`).** Agoh's convolution identity for Bernoulli polynomials
over `ℚ` (`1 ≤ n`). -/
theorem agoh_bernoulli_conv (x : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : ℚ) * (Polynomial.bernoulli k).eval x *
          (Polynomial.bernoulli (n - k)).eval x =
      (n : ℚ) * (2 * x - 1) * (Polynomial.bernoulli (n - 1)).eval (2 * x) -
        ((n : ℚ) - 1) * (Polynomial.bernoulli n).eval (2 * x) :=
  agoh_bernoulli_conv_aeval x hn

/-- **Example 10 (`main.tex:761`).** Bernoulli polynomial weight
`T(n, k) = Nat.choose n k * B_k(x) B_{n - k}(x)` for Lucas sequences over any characteristic-zero
field `K` (`1 ≤ n`). -/
theorem carlitz_lucas_bernoulli {K : Type*} [Field K] [CharZero K]
    (p : K) {q : K} (hq : q ≠ 0) (r : ℤ) (x : K) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : K) * Polynomial.aeval x (Polynomial.bernoulli k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) *
          lucasUZ p q (r * k) * lucasVZ p q (r * (n - k : ℕ)) =
      lucasUZ p q (r * n) *
        ((n : K) * (2 * x - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli (n - 1)) -
          ((n : K) - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli n)) := by
  have hL := thm_carlitz_lucas p hq r n
    (fun _ k ↦ (Nat.choose n k : K) * Polynomial.aeval x (Polynomial.bernoulli k) *
      Polynomial.aeval x (Polynomial.bernoulli (n - k)))
    (fun k hle ↦ by rw [Nat.choose_symm hle, Nat.sub_sub_self hle]; ring)
  rw [hL, agoh_bernoulli_conv_aeval x hn]

/-- **Example 10 (`main.tex:765`).** Bernoulli polynomial weight
`T(n, k) = Nat.choose n k * B_k(x) B_{n - k}(x)` for Chebyshev polynomials over any
characteristic-zero field `K` (`1 ≤ n`). -/
theorem carlitz_cheb_bernoulli {K : Type*} [Field K] [CharZero K]
    (x : K) (r : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ range (n + 1),
        (Nat.choose n k : K) * Polynomial.aeval x (Polynomial.bernoulli k) *
          Polynomial.aeval x (Polynomial.bernoulli (n - k)) *
          chebU (r * k - 1) x * chebT (r * (n - k : ℕ)) x =
      (chebU (r * n - 1) x / 2) *
        ((n : K) * (2 * x - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli (n - 1)) -
          ((n : K) - 1) * Polynomial.aeval (2 * x) (Polynomial.bernoulli n)) := by
  have hC := thm_carlitz_cheb x r n
    (fun _ k ↦ (Nat.choose n k : K) * Polynomial.aeval x (Polynomial.bernoulli k) *
      Polynomial.aeval x (Polynomial.bernoulli (n - k)))
    (fun k hle ↦ by rw [Nat.choose_symm hle, Nat.sub_sub_self hle]; ring)
  rw [hC, agoh_bernoulli_conv_aeval x hn]

end BernoulliWeights

end Papers.arxiv_2409_14358
