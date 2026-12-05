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

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Algebra.LinearRecurrence.TwoSidedLucas
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Core Geometric Convolution Identities and Second-Order Sequence Bridges

This module formalizes the foundational geometric convolution theorems and corollaries of Sections 1
and 2 of Adegoke, Akerele, and Frontczak (`arXiv:2409.14358v1`), together with two-sided integer
Horadam sequences, standard special second-order integer sequences (Fibonacci, Lucas, Jacobsthal,
Jacobsthal--Lucas, Pell, Pell--Lucas, balancing, and Lucas--balancing), and Chebyshev polynomial
evaluation bridges onto `LinearRecurrence.lucasUZ` and `LinearRecurrence.lucasVZ`.

## Main declarations

* `Papers.arxiv_2409_14358.thm_n3pubdo`: four-term geometric convolution identity
  (Theorem 1).
* `Papers.arxiv_2409_14358.thm_qn6huxt`: two-term geometric convolution identity
  (Theorem 2).
* `Papers.arxiv_2409_14358.corr_y`, `Papers.arxiv_2409_14358.cor_ytalcuq`,
  `Papers.arxiv_2409_14358.cor_even_alt`, `Papers.arxiv_2409_14358.cor_even_sym`:
  specialized geometric convolution corollaries from Section 2.
* `Papers.arxiv_2409_14358.horadamZ`: two-sided integer-indexed Horadam sequence `w_k(a, b; p, q)`
  defined via `LinearRecurrence.lucasUZ`.
* `Papers.arxiv_2409_14358.fibZ`, `Papers.arxiv_2409_14358.lucasZ`,
  `Papers.arxiv_2409_14358.jacobsthalZ`, `Papers.arxiv_2409_14358.jacobsthalLucasZ`,
  `Papers.arxiv_2409_14358.pellZ`, `Papers.arxiv_2409_14358.pellLucasZ`,
  `Papers.arxiv_2409_14358.balancingZ`, `Papers.arxiv_2409_14358.lucasBalancingZ`:
  two-sided named Lucas and Horadam sequences.
* `Papers.arxiv_2409_14358.chebT`, `Papers.arxiv_2409_14358.chebU`: evaluation wrappers for
  `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` and their Lucas sequence bridges.

## Source correspondence

* `main.tex` (`arXiv:2409.14358v1`):
  * Section 1 (`main.tex:95–209`): Theorem 1 (`thm_n3pubdo`), Horadam definition
    (`horadamZ`), and Chebyshev definitions (`chebT`, `chebU`).
  * Section 2 (`main.tex:216–403`): Theorem 2 (`thm_qn6huxt`), Corollary 3
    (`corr_y`), Corollary 4 (`cor_ytalcuq`), and the even-exponent corollaries
    (`cor_even_alt`, `cor_even_sym`).
-/

public section

namespace Papers.arxiv_2409_14358

open Finset LinearRecurrence Polynomial

/-! ### Geometric progression convolutions -/

section GeometricSums

/-- Division-free geometric progression sum identity over any commutative ring `R`:
`(x - z) * ∑ k ∈ range (n + 1), x ^ k * z ^ (n - k) = x ^ (n + 1) - z ^ (n + 1)`. -/
theorem geom_sum_sub {R : Type*} [CommRing R] (x z : R) (n : ℕ) :
    (x - z) * ∑ k ∈ range (n + 1), x ^ k * z ^ (n - k) = x ^ (n + 1) - z ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hsum : ∑ k ∈ range (n + 1), x ^ k * z ^ (n + 1 - k) =
        z * ∑ k ∈ range (n + 1), x ^ k * z ^ (n - k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk ↦ ?_
      have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Nat.sub_add_comm hle, pow_succ']
      ring
    rw [hsum, ← mul_assoc, mul_comm (x - z) z, mul_assoc, ih]
    simp only [Nat.sub_self, pow_zero, mul_one]
    ring

/-- Finite geometric series quotient formula over any field `K` when `x ≠ z`. -/
private lemma sum_pow_mul_pow_eq_div {K : Type*} [Field K] {x z : K} (hxz : x ≠ z) (n : ℕ) :
    ∑ k ∈ range (n + 1), x ^ k * z ^ (n - k) = (x ^ (n + 1) - z ^ (n + 1)) / (x - z) := by
  rw [eq_div_iff (sub_ne_zero.mpr hxz), mul_comm, geom_sum_sub]

/-- **Theorem 1.** Four-term geometric convolution identity over any
field `K` for pairwise distinct ratios `x ≠ z`, `x ≠ w`, `y ≠ z`, `y ≠ w`. -/
theorem thm_n3pubdo {K : Type*} [Field K] {A₁ A₂ B₁ B₂ x y z w : K}
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (A₁ * x ^ k + B₁ * y ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k)) =
      A₁ * A₂ * ((x ^ (n + 1) - z ^ (n + 1)) / (x - z)) +
        A₁ * B₂ * ((x ^ (n + 1) - w ^ (n + 1)) / (x - w)) +
        A₂ * B₁ * ((y ^ (n + 1) - z ^ (n + 1)) / (y - z)) +
        B₁ * B₂ * ((y ^ (n + 1) - w ^ (n + 1)) / (y - w)) := by
  have hexp (k : ℕ) :
      (A₁ * x ^ k + B₁ * y ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k)) =
        A₁ * A₂ * (x ^ k * z ^ (n - k)) + A₁ * B₂ * (x ^ k * w ^ (n - k)) +
          A₂ * B₁ * (y ^ k * z ^ (n - k)) + B₁ * B₂ * (y ^ k * w ^ (n - k)) := by
    ring
  simp_rw [hexp, sum_add_distrib, ← mul_sum,
    sum_pow_mul_pow_eq_div hxz n, sum_pow_mul_pow_eq_div hxw n,
    sum_pow_mul_pow_eq_div hyz n, sum_pow_mul_pow_eq_div hyw n]

/-- Division-free ring version of Theorem 2 over any
commutative ring `R`. -/
theorem thm_qn6huxt_ring {R : Type*} [CommRing R] (A₁ A₂ B₁ B₂ z w : R) (n : ℕ) :
    (z - w) * ∑ k ∈ range (n + 1),
        (A₁ * z ^ k + B₁ * w ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k)) =
      (z - w) * ((n + 1 : R) * (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n)) +
        (A₁ * B₂ + A₂ * B₁) * (z ^ (n + 1) - w ^ (n + 1)) := by
  have hexp (k : ℕ) (hk : k ∈ range (n + 1)) :
      (A₁ * z ^ k + B₁ * w ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k)) =
        (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n) +
          (A₁ * B₂ * (z ^ k * w ^ (n - k)) + A₂ * B₁ * (w ^ k * z ^ (n - k))) := by
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hzn : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    have hwn : w ^ k * w ^ (n - k) = w ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    calc
      (A₁ * z ^ k + B₁ * w ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k))
        = A₁ * A₂ * (z ^ k * z ^ (n - k)) + B₁ * B₂ * (w ^ k * w ^ (n - k)) +
            (A₁ * B₂ * (z ^ k * w ^ (n - k)) + A₂ * B₁ * (w ^ k * z ^ (n - k))) := by ring
      _ = (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n) +
            (A₁ * B₂ * (z ^ k * w ^ (n - k)) + A₂ * B₁ * (w ^ k * z ^ (n - k))) := by
          rw [hzn, hwn]
  have hrev : ∑ k ∈ range (n + 1), w ^ k * z ^ (n - k) =
      ∑ k ∈ range (n + 1), z ^ k * w ^ (n - k) := by
    rw [← sum_range_reflect (fun k ↦ z ^ k * w ^ (n - k)) (n + 1)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hi1 : n + 1 - 1 - k = n - k := by omega
    have hi2 : n - (n - k) = k := Nat.sub_sub_self hle
    rw [hi1, hi2, mul_comm]
  have hsum : ∑ k ∈ range (n + 1),
      (A₁ * z ^ k + B₁ * w ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k)) =
      (n + 1 : R) * (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n) +
        (A₁ * B₂ + A₂ * B₁) * ∑ k ∈ range (n + 1), z ^ k * w ^ (n - k) := by
    rw [sum_congr rfl hexp, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
      sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum, hrev]
    push_cast
    ring
  rw [hsum, mul_add]
  have hmid : (z - w) * ((A₁ * B₂ + A₂ * B₁) * ∑ k ∈ range (n + 1), z ^ k * w ^ (n - k)) =
      (A₁ * B₂ + A₂ * B₁) * (z ^ (n + 1) - w ^ (n + 1)) := by
    rw [← mul_assoc, mul_comm (z - w) (A₁ * B₂ + A₂ * B₁), mul_assoc, geom_sum_sub]
  rw [hmid]

/-- **Theorem 2.** Two-parameter geometric convolution identity over any
field `K` when `z ≠ w`. -/
theorem thm_qn6huxt {K : Type*} [Field K] {A₁ A₂ B₁ B₂ z w : K} (hzw : z ≠ w) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (A₁ * z ^ k + B₁ * w ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k)) =
      (n + 1 : K) * (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n) +
        (A₁ * B₂ + A₂ * B₁) * ((z ^ (n + 1) - w ^ (n + 1)) / (z - w)) := by
  have hne : z - w ≠ 0 := sub_ne_zero.mpr hzw
  apply mul_left_cancel₀ hne
  calc
    (z - w) * ∑ k ∈ range (n + 1),
        (A₁ * z ^ k + B₁ * w ^ k) * (A₂ * z ^ (n - k) + B₂ * w ^ (n - k))
      = (z - w) * ((n + 1 : K) * (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n)) +
          (A₁ * B₂ + A₂ * B₁) * (z ^ (n + 1) - w ^ (n + 1)) :=
        thm_qn6huxt_ring A₁ A₂ B₁ B₂ z w n
    _ = (z - w) * ((n + 1 : K) * (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n)) +
          (z - w) * ((A₁ * B₂ + A₂ * B₁) * ((z ^ (n + 1) - w ^ (n + 1)) / (z - w))) := by
        congr 1
        rw [← mul_assoc, mul_comm (z - w) (A₁ * B₂ + A₂ * B₁), mul_assoc, mul_div_cancel₀ _ hne]
    _ = (z - w) * ((n + 1 : K) * (A₁ * A₂ * z ^ n + B₁ * B₂ * w ^ n) +
          (A₁ * B₂ + A₂ * B₁) * ((z ^ (n + 1) - w ^ (n + 1)) / (z - w))) := by
        ring

/-- **Corollary 3.** Alternating-sign geometric convolution over any
commutative ring `R`. -/
theorem corr_y {R : Type*} [CommRing R] (A B z w : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (A * z ^ k + B * w ^ k) * (A * z ^ (n - k) - B * w ^ (n - k)) =
      (n + 1 : R) * (A ^ 2 * z ^ n - B ^ 2 * w ^ n) := by
  have hexp (k : ℕ) (hk : k ∈ range (n + 1)) :
      (A * z ^ k + B * w ^ k) * (A * z ^ (n - k) - B * w ^ (n - k)) =
        (A ^ 2 * z ^ n - B ^ 2 * w ^ n) +
          A * B * (w ^ k * z ^ (n - k) - z ^ k * w ^ (n - k)) := by
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hzn : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    have hwn : w ^ k * w ^ (n - k) = w ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
    calc
      (A * z ^ k + B * w ^ k) * (A * z ^ (n - k) - B * w ^ (n - k))
        = A ^ 2 * (z ^ k * z ^ (n - k)) - B ^ 2 * (w ^ k * w ^ (n - k)) +
            A * B * (w ^ k * z ^ (n - k) - z ^ k * w ^ (n - k)) := by ring
      _ = (A ^ 2 * z ^ n - B ^ 2 * w ^ n) +
            A * B * (w ^ k * z ^ (n - k) - z ^ k * w ^ (n - k)) := by rw [hzn, hwn]
  have hrev : ∑ k ∈ range (n + 1), w ^ k * z ^ (n - k) =
      ∑ k ∈ range (n + 1), z ^ k * w ^ (n - k) := by
    rw [← sum_range_reflect (fun k ↦ z ^ k * w ^ (n - k)) (n + 1)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hi1 : n + 1 - 1 - k = n - k := by omega
    have hi2 : n - (n - k) = k := Nat.sub_sub_self hle
    rw [hi1, hi2, mul_comm]
  rw [sum_congr rfl hexp, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  simp only [sum_sub_distrib, hrev, sub_self, mul_zero, add_zero]
  push_cast
  rfl

/-- Division-free ring version of Corollary 4 over any
commutative ring `R`. -/
theorem cor_ytalcuq_ring {R : Type*} [CommRing R] (A B z w : R) (n : ℕ) :
    (z - w) * ∑ k ∈ range (n + 1),
        (A * z ^ k + B * w ^ k) * (A * z ^ (n - k) + B * w ^ (n - k)) =
      (z - w) * ((n + 1 : R) * (A ^ 2 * z ^ n + B ^ 2 * w ^ n)) +
        2 * A * B * (z ^ (n + 1) - w ^ (n + 1)) := by
  have h := thm_qn6huxt_ring A A B B z w n
  have h1 : A * A = A ^ 2 := (sq A).symm
  have h2 : B * B = B ^ 2 := (sq B).symm
  have h3 : A * B + A * B = 2 * A * B := by ring
  rwa [h1, h2, h3] at h

/-- **Corollary 4.** Symmetric self-convolution geometric identity over any
field `K` when `z ≠ w`. -/
theorem cor_ytalcuq {K : Type*} [Field K] {A B z w : K} (hzw : z ≠ w) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (A * z ^ k + B * w ^ k) * (A * z ^ (n - k) + B * w ^ (n - k)) =
      (n + 1 : K) * (A ^ 2 * z ^ n + B ^ 2 * w ^ n) +
        2 * A * B * ((z ^ (n + 1) - w ^ (n + 1)) / (z - w)) := by
  have h := thm_qn6huxt (A₁ := A) (A₂ := A) (B₁ := B) (B₂ := B) hzw n
  have h1 : A * A = A ^ 2 := (sq A).symm
  have h2 : B * B = B ^ 2 := (sq B).symm
  have h3 : A * B + A * B = 2 * A * B := by ring
  rwa [h1, h2, h3] at h

/-- **Corollary 5 (`main.tex:369–375`).** Even-exponent alternating geometric convolution over any
commutative ring `R`. -/
theorem cor_even_alt {R : Type*} [CommRing R] (A B z w : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (A * z ^ (2 * k) + B * w ^ (2 * k)) *
          (A * z ^ (2 * n - 2 * k) - B * w ^ (2 * n - 2 * k)) =
      (n + 1 : R) * (A * z ^ n + B * w ^ n) * (A * z ^ n - B * w ^ n) := by
  have h := corr_y A B (z ^ 2) (w ^ 2) n
  have hcongr : ∑ k ∈ range (n + 1),
      (A * (z ^ 2) ^ k + B * (w ^ 2) ^ k) *
        (A * (z ^ 2) ^ (n - k) - B * (w ^ 2) ^ (n - k)) =
      ∑ k ∈ range (n + 1),
      (A * z ^ (2 * k) + B * w ^ (2 * k)) *
        (A * z ^ (2 * n - 2 * k) - B * w ^ (2 * n - 2 * k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_sub]
  rw [← hcongr, h, ← pow_mul, ← pow_mul, mul_comm 2 n]
  ring

/-- Division-free ring version of Corollary 6 (`main.tex:394–400`) over any commutative ring `R`. -/
theorem cor_even_sym_ring {R : Type*} [CommRing R] (A B z w : R) (n : ℕ) :
    (z ^ 2 - w ^ 2) * ∑ k ∈ range (n + 1),
        (A * z ^ (2 * k) + B * w ^ (2 * k)) *
          (A * z ^ (2 * n - 2 * k) + B * w ^ (2 * n - 2 * k)) =
      (z ^ 2 - w ^ 2) *
        ((n + 1 : R) * (A * z ^ n + B * w ^ n) ^ 2 - 2 * (n + 1 : R) * A * B * (z * w) ^ n) +
        2 * A * B * (z ^ (2 * n + 2) - w ^ (2 * n + 2)) := by
  have h := cor_ytalcuq_ring A B (z ^ 2) (w ^ 2) n
  have hcongr : ∑ k ∈ range (n + 1),
      (A * (z ^ 2) ^ k + B * (w ^ 2) ^ k) *
        (A * (z ^ 2) ^ (n - k) + B * (w ^ 2) ^ (n - k)) =
      ∑ k ∈ range (n + 1),
      (A * z ^ (2 * k) + B * w ^ (2 * k)) *
        (A * z ^ (2 * n - 2 * k) + B * w ^ (2 * n - 2 * k)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_sub]
  rw [← hcongr, h]
  have hz : (z ^ 2) ^ n = z ^ (2 * n) := by rw [← pow_mul]
  have hw : (w ^ 2) ^ n = w ^ (2 * n) := by rw [← pow_mul]
  have hz1 : (z ^ 2) ^ (n + 1) = z ^ (2 * n + 2) := by rw [← pow_mul]; ring_nf
  have hw1 : (w ^ 2) ^ (n + 1) = w ^ (2 * n + 2) := by rw [← pow_mul]; ring_nf
  have hsq : A ^ 2 * z ^ (2 * n) + B ^ 2 * w ^ (2 * n) =
      (A * z ^ n + B * w ^ n) ^ 2 - 2 * A * B * (z * w) ^ n := by
    rw [mul_pow, ← hz, ← hw]
    ring
  rw [hz, hw, hz1, hw1, hsq]
  ring

/-- **Corollary 6 (`main.tex:394–400`).** Even-exponent symmetric geometric convolution over any
field `K` when `z ^ 2 ≠ w ^ 2`. -/
theorem cor_even_sym {K : Type*} [Field K] {A B z w : K} (hzw : z ^ 2 ≠ w ^ 2) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (A * z ^ (2 * k) + B * w ^ (2 * k)) *
          (A * z ^ (2 * n - 2 * k) + B * w ^ (2 * n - 2 * k)) =
      (n + 1 : K) * (A * z ^ n + B * w ^ n) ^ 2 - 2 * (n + 1 : K) * A * B * (z * w) ^ n +
        2 * A * B * ((z ^ (2 * n + 2) - w ^ (2 * n + 2)) / (z ^ 2 - w ^ 2)) := by
  have hne : z ^ 2 - w ^ 2 ≠ 0 := sub_ne_zero.mpr hzw
  apply mul_left_cancel₀ hne
  calc
    (z ^ 2 - w ^ 2) * ∑ k ∈ range (n + 1),
        (A * z ^ (2 * k) + B * w ^ (2 * k)) *
          (A * z ^ (2 * n - 2 * k) + B * w ^ (2 * n - 2 * k))
      = (z ^ 2 - w ^ 2) *
          ((n + 1 : K) * (A * z ^ n + B * w ^ n) ^ 2 - 2 * (n + 1 : K) * A * B * (z * w) ^ n) +
          2 * A * B * (z ^ (2 * n + 2) - w ^ (2 * n + 2)) :=
        cor_even_sym_ring A B z w n
    _ = (z ^ 2 - w ^ 2) *
          ((n + 1 : K) * (A * z ^ n + B * w ^ n) ^ 2 - 2 * (n + 1 : K) * A * B * (z * w) ^ n) +
          (z ^ 2 - w ^ 2) *
            (2 * A * B * ((z ^ (2 * n + 2) - w ^ (2 * n + 2)) / (z ^ 2 - w ^ 2))) := by
        congr 1
        field_simp [hne]
    _ = (z ^ 2 - w ^ 2) *
          ((n + 1 : K) * (A * z ^ n + B * w ^ n) ^ 2 - 2 * (n + 1 : K) * A * B * (z * w) ^ n +
            2 * A * B * ((z ^ (2 * n + 2) - w ^ (2 * n + 2)) / (z ^ 2 - w ^ 2))) := by
        ring

end GeometricSums

/-! ### Two-sided Horadam sequences and named second-order sequences -/

section HoradamAndLucas

variable {K : Type*} [Field K]

/-- Two-sided integer-indexed Horadam sequence `w_k(a, b; p, q)` over a field `K`, defined via
`LinearRecurrence.lucasUZ` so that `w_0 = a`, `w_1 = b`, and `w_{k + 2} = p * w_{k + 1} - q * w_k`
for all `k : ℤ` whenever `q ≠ 0`. -/
@[expose] def horadamZ (a b p q : K) (k : ℤ) : K :=
  b * lucasUZ p q k - q * a * lucasUZ p q (k - 1)

/-- Definitional unfolding of `horadamZ`. -/
theorem horadamZ_def (a b p q : K) (k : ℤ) :
    horadamZ a b p q k = b * lucasUZ p q k - q * a * lucasUZ p q (k - 1) :=
  rfl

@[simp]
theorem horadamZ_zero (a b p : K) {q : K} (hq : q ≠ 0) : horadamZ a b p q 0 = a := by
  have hm1 : (0 : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
  rw [horadamZ_def, lucasUZ_zero, hm1, lucasUZ_neg_natCast, lucasU_one, pow_one]
  field_simp [hq]
  ring

@[simp]
theorem horadamZ_one (a b p q : K) : horadamZ a b p q 1 = b := by
  rw [horadamZ_def, sub_self, lucasUZ_one, lucasUZ_zero]
  ring

/-- Two-sided recurrence `w_{k + 2} = p * w_{k + 1} - q * w_k` for `horadamZ` when `q ≠ 0`. -/
theorem horadamZ_add_two (a b p : K) {q : K} (hq : q ≠ 0) (k : ℤ) :
    horadamZ a b p q (k + 2) = p * horadamZ a b p q (k + 1) - q * horadamZ a b p q k := by
  have h1 := lucasUZ_add_two (p := p) hq k
  have h2 := lucasUZ_add_two (p := p) hq (k - 1)
  have hi1 : k - 1 + 2 = k + 1 := by ring
  have hi2 : k - 1 + 1 = k := by ring
  rw [hi1, hi2] at h2
  rw [horadamZ_def, horadamZ_def, horadamZ_def, show k + 2 - 1 = k + 1 by ring,
    add_sub_cancel_right]
  linear_combination b * h1 - q * a * h2

/-- Shifted two-sided recurrence `w_{k + 1} = p * w_k - q * w_{k - 1}` for `horadamZ`. -/
theorem horadamZ_add_one (a b p : K) {q : K} (hq : q ≠ 0) (k : ℤ) :
    horadamZ a b p q (k + 1) = p * horadamZ a b p q k - q * horadamZ a b p q (k - 1) := by
  simpa only [sub_add_cancel, show k - 1 + 2 = k + 1 by ring] using
    horadamZ_add_two a b p hq (k - 1)

/-- `horadamZ` with `(a, b) = (0, 1)` coincides with `lucasUZ p q`. -/
@[simp]
theorem horadamZ_zero_one (p q : K) (k : ℤ) : horadamZ 0 1 p q k = lucasUZ p q k := by
  rw [horadamZ_def]
  ring

/-- `horadamZ` with `(a, b) = (2, p)` coincides with `lucasVZ p q` when `q ≠ 0`. -/
@[simp]
theorem horadamZ_two_p (p : K) {q : K} (hq : q ≠ 0) (k : ℤ) :
    horadamZ 2 p p q k = lucasVZ p q k := by
  rw [horadamZ_def, lucasVZ_eq_mul_sub hq k]
  ring

/-- On nonnegative indices `n : ℕ`, `horadamZ a b p q n` agrees with `horadam a b p (-q) n`
whenever `q ≠ 0`. -/
theorem horadamZ_natCast (a b p : K) {q : K} (hq : q ≠ 0) (n : ℕ) :
    horadamZ a b p q n = horadam a b p (-q) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact horadamZ_zero a b p hq
  | one => exact horadamZ_one a b p q
  | more n ih0 ih1 =>
    have hidx2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hidx1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [hidx2, horadamZ_add_two a b p hq n, ← hidx1, ih1, ih0, horadam_add_two]
    ring

private lemma lucasUZ_decimate_add_two {p q : K} (hq : q ≠ 0) (r k : ℤ) :
    lucasUZ p q (r * (k + 2)) =
      lucasVZ p q r * lucasUZ p q (r * (k + 1)) - q ^ r * lucasUZ p q (r * k) := by
  have hqm : q ^ r ≠ 0 := zpow_ne_zero r hq
  have ha := lucasUZ_mul_eq (p := p) hq r (k + 2)
  have hb := lucasUZ_mul_eq (p := p) hq r (k + 1)
  have hc := lucasUZ_mul_eq (p := p) hq r k
  have hd := lucasUZ_add_two (p := lucasVZ p q r) hqm k
  calc
    lucasUZ p q (r * (k + 2))
      = lucasUZ p q r * lucasUZ (lucasVZ p q r) (q ^ r) (k + 2) := ha.symm
    _ = lucasUZ p q r * (lucasVZ p q r * lucasUZ (lucasVZ p q r) (q ^ r) (k + 1) -
          q ^ r * lucasUZ (lucasVZ p q r) (q ^ r) k) := by rw [hd]
    _ = lucasVZ p q r * (lucasUZ p q r * lucasUZ (lucasVZ p q r) (q ^ r) (k + 1)) -
          q ^ r * (lucasUZ p q r * lucasUZ (lucasVZ p q r) (q ^ r) k) := by ring
    _ = lucasVZ p q r * lucasUZ p q (r * (k + 1)) - q ^ r * lucasUZ p q (r * k) := by
          rw [hb, hc]

private lemma lucasVZ_decimate_add_two {p q : K} (hq : q ≠ 0) (r k : ℤ) :
    lucasVZ p q (r * (k + 2)) =
      lucasVZ p q r * lucasVZ p q (r * (k + 1)) - q ^ r * lucasVZ p q (r * k) := by
  have hqm : q ^ r ≠ 0 := zpow_ne_zero r hq
  have ha := lucasVZ_mul_eq (p := p) hq r (k + 2)
  have hb := lucasVZ_mul_eq (p := p) hq r (k + 1)
  have hc := lucasVZ_mul_eq (p := p) hq r k
  have hd := lucasVZ_add_two (p := lucasVZ p q r) hqm k
  rw [← ha, ← hb, ← hc, hd]

/-- **Decimation recurrence for `horadamZ`.** When `q ≠ 0` and `(2 : K) ≠ 0`,
`horadamZ a b p q (r * (k + 2)) =
  lucasVZ p q r * horadamZ a b p q (r * (k + 1)) - q ^ r * horadamZ a b p q (r * k)`. -/
theorem horadamZ_decimate_add_two (a b p : K) {q : K} (hq : q ≠ 0) [NeZero (2 : K)] (r k : ℤ) :
    horadamZ a b p q (r * (k + 2)) =
      lucasVZ p q r * horadamZ a b p q (r * (k + 1)) - q ^ r * horadamZ a b p q (r * k) := by
  have hrel (j : ℤ) : 2 * q * lucasUZ p q (j - 1) = p * lucasUZ p q j - lucasVZ p q j := by
    rw [lucasVZ_eq_mul_sub hq j]
    ring
  have hu3 := lucasUZ_decimate_add_two (p := p) hq r k
  have hv3 := lucasVZ_decimate_add_two (p := p) hq r k
  have hm3 : 2 * q * lucasUZ p q (r * (k + 2) - 1) =
      2 * q * (lucasVZ p q r * lucasUZ p q (r * (k + 1) - 1) -
        q ^ r * lucasUZ p q (r * k - 1)) := by
    rw [hrel (r * (k + 2)), mul_sub, mul_left_comm (2 * q) (lucasVZ p q r),
      mul_left_comm (2 * q) (q ^ r), hrel (r * (k + 1)), hrel (r * k)]
    linear_combination p * hu3 - hv3
  have h2q : 2 * q ≠ 0 := mul_ne_zero two_ne_zero hq
  have hsub : lucasUZ p q (r * (k + 2) - 1) =
      lucasVZ p q r * lucasUZ p q (r * (k + 1) - 1) - q ^ r * lucasUZ p q (r * k - 1) :=
    mul_left_cancel₀ h2q hm3
  rw [horadamZ_def, horadamZ_def, horadamZ_def]
  linear_combination b * hu3 - q * a * hsub

/-- Two-sided Fibonacci sequence `F_k = U_k(1, -1)` over a field `K`. -/
@[expose] def fibZ (k : ℤ) : K := lucasUZ 1 (-1) k

/-- Two-sided Lucas sequence `L_k = V_k(1, -1)` over a field `K`. -/
@[expose] def lucasZ (k : ℤ) : K := lucasVZ 1 (-1) k

/-- Two-sided Jacobsthal sequence `J_k = U_k(1, -2)` over a field `K`. -/
@[expose] def jacobsthalZ (k : ℤ) : K := lucasUZ 1 (-2) k

/-- Two-sided Jacobsthal--Lucas sequence `j_k = V_k(1, -2)` over a field `K`. -/
@[expose] def jacobsthalLucasZ (k : ℤ) : K := lucasVZ 1 (-2) k

/-- Two-sided Pell sequence `P_k = U_k(2, -1)` over a field `K`. -/
@[expose] def pellZ (k : ℤ) : K := lucasUZ 2 (-1) k

/-- Two-sided Pell--Lucas sequence `Q_k = V_k(2, -1)` over a field `K`. -/
@[expose] def pellLucasZ (k : ℤ) : K := lucasVZ 2 (-1) k

/-- Two-sided balancing sequence `B_k = U_k(6, 1)` over a field `K`. -/
@[expose] def balancingZ (k : ℤ) : K := lucasUZ 6 1 k

/-- Two-sided Lucas--balancing sequence `C_k = V_k(6, 1) / 2` over a field `K`. -/
@[expose] def lucasBalancingZ (k : ℤ) : K := lucasVZ 6 1 k / 2

theorem fibZ_def (k : ℤ) : (fibZ k : K) = lucasUZ 1 (-1) k := rfl
theorem lucasZ_def (k : ℤ) : (lucasZ k : K) = lucasVZ 1 (-1) k := rfl
theorem jacobsthalZ_def (k : ℤ) : (jacobsthalZ k : K) = lucasUZ 1 (-2) k := rfl
theorem jacobsthalLucasZ_def (k : ℤ) : (jacobsthalLucasZ k : K) = lucasVZ 1 (-2) k := rfl
theorem pellZ_def (k : ℤ) : (pellZ k : K) = lucasUZ 2 (-1) k := rfl
theorem pellLucasZ_def (k : ℤ) : (pellLucasZ k : K) = lucasVZ 2 (-1) k := rfl
theorem balancingZ_def (k : ℤ) : (balancingZ k : K) = lucasUZ 6 1 k := rfl
theorem lucasBalancingZ_def (k : ℤ) : (lucasBalancingZ k : K) = lucasVZ 6 1 k / 2 := rfl

/-- Closed-form Binet formula `J_k = (2 ^ k - (-1) ^ k) / 3` when `(2 : K) ≠ 0` and
`(3 : K) ≠ 0`. -/
theorem jacobsthalZ_eq_div [NeZero (2 : K)] (h3 : (3 : K) ≠ 0) (k : ℤ) :
    (jacobsthalZ k : K) = ((2 : K) ^ k - (-1 : K) ^ k) / 3 := by
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne : (2 : K) ≠ (-1 : K) := by
    intro heq
    apply h3
    linear_combination heq
  have hb := lucasUZ_eq_div_zpow (two_ne_zero (α := K)) hm1 hne k
  have hp : (2 : K) + (-1 : K) = 1 := by norm_num
  have hq : (2 : K) * (-1 : K) = -2 := by norm_num
  have hd : (2 : K) - (-1 : K) = 3 := by norm_num
  rw [hp, hq, hd] at hb
  exact hb

/-- Closed-form Binet formula `j_k = 2 ^ k + (-1) ^ k` when `(2 : K) ≠ 0`. -/
theorem jacobsthalLucasZ_eq_add [NeZero (2 : K)] (k : ℤ) :
    (jacobsthalLucasZ k : K) = (2 : K) ^ k + (-1 : K) ^ k := by
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hb := lucasVZ_eq_add_zpow (two_ne_zero (α := K)) hm1 k
  have hp : (2 : K) + (-1 : K) = 1 := by norm_num
  have hq : (2 : K) * (-1 : K) = -2 := by norm_num
  rw [hp, hq] at hb
  exact hb

end HoradamAndLucas

/-! ### Chebyshev polynomials of the first and second kinds -/

section ChebyshevBridge

/-- Evaluation of the `n`-th Chebyshev polynomial of the first kind `t_n(x)` over a commutative
ring `R`. -/
@[expose] noncomputable def chebT {R : Type*} [CommRing R] (n : ℤ) (x : R) : R :=
  (Polynomial.Chebyshev.T R n).eval x

/-- Evaluation of the `n`-th Chebyshev polynomial of the second kind `u_n(x)` over a commutative
ring `R`. -/
@[expose] noncomputable def chebU {R : Type*} [CommRing R] (n : ℤ) (x : R) : R :=
  (Polynomial.Chebyshev.U R n).eval x

theorem chebT_def {R : Type*} [CommRing R] (n : ℤ) (x : R) :
    chebT n x = (Polynomial.Chebyshev.T R n).eval x := rfl

theorem chebU_def {R : Type*} [CommRing R] (n : ℤ) (x : R) :
    chebU n x = (Polynomial.Chebyshev.U R n).eval x := rfl

@[simp]
theorem chebT_zero {R : Type*} [CommRing R] (x : R) : chebT 0 x = 1 := by
  simp [chebT]

@[simp]
theorem chebT_one {R : Type*} [CommRing R] (x : R) : chebT 1 x = x := by
  simp [chebT]

@[simp]
theorem chebT_neg {R : Type*} [CommRing R] (n : ℤ) (x : R) : chebT (-n) x = chebT n x := by
  simp [chebT, Polynomial.Chebyshev.T_neg]

theorem chebT_add_two {R : Type*} [CommRing R] (n : ℤ) (x : R) :
    chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := by
  simp [chebT, Polynomial.Chebyshev.T_add_two]

@[simp]
theorem chebU_zero {R : Type*} [CommRing R] (x : R) : chebU 0 x = 1 := by
  simp [chebU]

@[simp]
theorem chebU_one {R : Type*} [CommRing R] (x : R) : chebU 1 x = 2 * x := by
  simp [chebU]

@[simp]
theorem chebU_neg_one {R : Type*} [CommRing R] (x : R) : chebU (-1) x = 0 := by
  simp [chebU]

theorem chebU_add_two {R : Type*} [CommRing R] (n : ℤ) (x : R) :
    chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := by
  simp [chebU, Polynomial.Chebyshev.U_add_two]

/-- Relation `2 * t_n(x) = u_n(x) - u_{n - 2}(x)` (`main.tex:190`). -/
theorem two_mul_chebT_eq_chebU_sub {R : Type*} [CommRing R] (n : ℤ) (x : R) :
    2 * chebT n x = chebU n x - chebU (n - 2) x := by
  have h := congr_arg (fun p : R[X] ↦ p.eval x)
    (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U R (n - 2))
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_sub,
    sub_add_cancel] at h
  exact h

/-- Bridge between Chebyshev polynomials of the first kind and two-sided Lucas sequences:
`2 * t_n(x) = V_n(2 * x, 1)` over any field `K`. -/
theorem two_mul_chebT_eq_lucasVZ {K : Type*} [Field K] (n : ℤ) (x : K) :
    2 * chebT n x = lucasVZ (2 * x) 1 n := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one => simp
  | add_two n ih1 ih2 =>
    have hT := chebT_add_two (n : ℤ) x
    have hV := lucasVZ_add_two (p := 2 * x) (one_ne_zero (α := K)) (n : ℤ)
    linear_combination 2 * hT - hV + 2 * x * ih1 - ih2
  | neg_add_one n ih1 ih2 =>
    have hT := chebT_add_two (-(n : ℤ) - 1) x
    have hV := lucasVZ_add_two (p := 2 * x) (one_ne_zero (α := K)) (-(n : ℤ) - 1)
    have i1 : -(n : ℤ) - 1 + 2 = -(n : ℤ) + 1 := by ring
    have i2 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
    rw [i1, i2] at hT hV
    linear_combination 2 * hT - hV + 2 * x * ih1 - ih2

/-- Bridge between Chebyshev polynomials of the second kind and two-sided Lucas sequences:
`u_n(x) = U_{n + 1}(2 * x, 1)` over any field `K`. -/
theorem chebU_eq_lucasUZ {K : Type*} [Field K] (n : ℤ) (x : K) :
    chebU n x = lucasUZ (2 * x) 1 (n + 1) := by
  induction n using Polynomial.Chebyshev.induct with
  | zero => simp
  | one =>
    have h2 : (1 : ℤ) + 1 = 0 + 2 := by norm_num
    have hstep := lucasUZ_add_two (p := 2 * x) (one_ne_zero (α := K)) 0
    simp only [zero_add, lucasUZ_one, lucasUZ_zero, mul_zero, sub_zero, mul_one] at hstep
    rw [chebU_one, h2]
    exact hstep.symm
  | add_two n ih1 ih2 =>
    have hU := chebU_add_two (n : ℤ) x
    have hL := lucasUZ_add_two (p := 2 * x) (one_ne_zero (α := K)) ((n : ℤ) + 1)
    have i1 : (n : ℤ) + 2 + 1 = (n : ℤ) + 1 + 2 := by ring
    have i2 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    rw [i2] at hL ih1
    rw [i1]
    linear_combination hU - hL + 2 * x * ih1 - ih2
  | neg_add_one n ih1 ih2 =>
    have hU := chebU_add_two (-(n : ℤ) - 1) x
    have hL := lucasUZ_add_two (p := 2 * x) (one_ne_zero (α := K)) (-(n : ℤ))
    have i1 : -(n : ℤ) - 1 + 2 = -(n : ℤ) + 1 := by ring
    have i2 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
    have i3 : -(n : ℤ) + 2 = -(n : ℤ) + 1 + 1 := by ring
    have i4 : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by ring
    rw [i1, i2] at hU
    rw [i3] at hL
    rw [i4]
    linear_combination hU - hL + 2 * x * ih1 - ih2

end ChebyshevBridge

end Papers.arxiv_2409_14358
