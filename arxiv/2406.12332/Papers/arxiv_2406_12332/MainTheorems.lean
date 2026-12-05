module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tewodros Amdeberhan and Roberto Tauraso, "Congruences for sums of MacMahon's $q$-Catalan
polynomials", arXiv:2406.12332 (2024), https://arxiv.org/abs/2406.12332. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_12332/README.md. -/

public import PaperLib.RingTheory.HabiroRing.Cyclotomic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2406_12332.Defs

import Papers.arxiv_2406_12332.CyclotomicReduction
import Papers.arxiv_2406_12332.EvenCase
import Papers.arxiv_2406_12332.OddCase
import Papers.arxiv_2406_12332.PrepIdentities

/-!
# Main $\Phi_n(X)^2$ Congruences for Sums of MacMahon's $q$-Catalan Polynomials

This module assembles the preparatory reductions, even-order and odd-order root-of-unity sum
identities, and cyclotomic polynomial reductions of `arXiv:2406.12332v1` to prove the main results
of Section 1 (and Section 3): the rational sum identity at complex primitive $(3n)$-th and $n$-th
roots of unity (`3 ∣ n`) and the resulting $\Phi_n(X)^2$-congruence for
$\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X)$ over $\mathbb{Q}[X]$, over arbitrary commutative
$\mathbb{Q}$-algebras, over fields of characteristic not $3$, and in denominator-cleared form over
arbitrary commutative rings.

## Main declarations

- `Papers.arxiv_2406_12332.primitive_three_mul_root_sum_cpow_eq`,
  `Papers.arxiv_2406_12332.primitive_three_mul_root_sum_eq`: rational sum identity at a complex
  primitive
  $(3n)$-th root of unity $q$ ($n > 0$) in both complex fractional-power and exact natural-power
  forms.
- `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity`,
  `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_cpow_identity`: rational sum identity at a
  complex
  primitive $n$-th root of unity $q$ for $0 < n$ with $3 \mid n$, in both exact natural-power and
  complex fractional-power forms.
- `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat`: main $\Phi_n(X)^2$-congruence in
  $\mathbb{Q}[X]$ for
  $\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X)$ when $0 < n$ and $3 \mid n$.
- `Papers.arxiv_2406_12332.three_mul_qCatalan_sum_congruence`,
  `Papers.arxiv_2406_12332.three_mul_qCatalan_sum_eval_congruence`: denominator-cleared
  $\Phi_n(X)^2$-congruence
  in $R[X]$ and evaluated $\Phi_n(q)^2$-divisibility in $R$ over any commutative ring `R`.
- `Papers.arxiv_2406_12332.qCatalan_sum_congruence_field`: $\Phi_n(X)^2$-congruence in $K[X]$ over
  any field `K`
  with $(3 : K) \ne 0$.
- `Papers.arxiv_2406_12332.qCatalan_sum_congruence_of_algebra_rat`,
  `Papers.arxiv_2406_12332.qCatalan_sum_eval_congruence_of_algebra_rat`: $\Phi_n(X)^2$-congruence
  in $R[X]$ and
  evaluated $\Phi_n(q)^2$-divisibility in $R$ over any commutative $\mathbb{Q}$-algebra `R`.
- `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity_six`,
  `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity_nine`,
  `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat_three`,
  `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat_six`: concrete non-vacuity witnesses at $n
  = 6$ and
  $n = 9$ (even-case and odd-case primitive roots of unity) and at $n = 3$ and $n = 6$ in
  $\mathbb{Q}[X]$.

## Source correspondence

- `main.tex`:
  - Theorem 1.1, `\label{mainC}` (lines 107--112):
    `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat`,
    `Papers.arxiv_2406_12332.three_mul_qCatalan_sum_congruence`,
    `Papers.arxiv_2406_12332.three_mul_qCatalan_sum_eval_congruence`,
    `Papers.arxiv_2406_12332.qCatalan_sum_congruence_field`,
    `Papers.arxiv_2406_12332.qCatalan_sum_congruence_of_algebra_rat`,
    `Papers.arxiv_2406_12332.qCatalan_sum_eval_congruence_of_algebra_rat`,
    `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat_three`,
    `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat_six`.
  - Theorem 1.2, `\label{mainT}` and `\label{main}` (lines 116--123):
    `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity`,
    `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_cpow_identity`,
    `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity_six`,
    `Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity_nine`.
  - Equation `\label{main3n}` (lines 201--205):
    `Papers.arxiv_2406_12332.primitive_three_mul_root_sum_eq`,
    `Papers.arxiv_2406_12332.primitive_three_mul_root_sum_cpow_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

open QAnalogue

section PrimitiveRootIdentities

/-- For any positive integer $n$ and complex primitive $(3n)$-th root of unity $q$,
$\sum_{k=1}^n \frac{(-1)^k q^{k(3k-1)/2}}{1 - q^{3k-1}} +
\sum_{k=1}^{n-1} \frac{(-1)^k q^{k(3k+5)/2}}{1 - q^{3k}} =
\frac{1}{3} + \frac{3n + 1}{6} q^{2n}$, written with complex fractional exponents. -/
theorem primitive_three_mul_root_sum_cpow_eq {n : ℕ} (hn : 0 < n) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * n)) :
    ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k - 1) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k + 5) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k)) =
      1 / 3 + (3 * (n : ℂ) + 1) / 6 * q ^ (2 * n) := by
  rw [main3n_iff_main3n_new hn hq]
  rcases Nat.even_or_odd n with ⟨N, rfl⟩ | ⟨m, rfl⟩
  · have hN : 0 < N := by omega
    rw [← two_mul] at hq ⊢
    exact ((main3n_new_even_iff hN hq).1.trans (main3n_new_even_iff hN hq).2).mpr
      (even_case_lemma_complex hN hq)
  · have hN : 0 < m + 1 := Nat.succ_pos m
    have hodd : 2 * m + 1 = 2 * (m + 1) - 1 := by omega
    rw [hodd] at hq ⊢
    exact ((main3n_new_odd_iff hN hq).1.trans (main3n_new_odd_iff hN hq).2).mpr
      (odd_case_lemma_complex hN hq)

/-- For any positive integer $n$ and complex primitive $(3n)$-th root of unity $q$,
$\sum_{k=1}^n \frac{(-1)^k q^{k(3k-1)/2}}{1 - q^{3k-1}} +
\sum_{k=1}^{n-1} \frac{(-1)^k q^{k(3k+5)/2}}{1 - q^{3k}} =
\frac{1}{3} + \frac{3n + 1}{6} q^{2n}$. -/
theorem primitive_three_mul_root_sum_eq {n : ℕ} (hn : 0 < n) {q : ℂ}
    (hq : IsPrimitiveRoot q (3 * n)) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
      1 / 3 + (3 * (n : ℂ) + 1) / 6 * q ^ (2 * n) := by
  rw [main3n_lhs_natPow_eq_cpow]
  exact primitive_three_mul_root_sum_cpow_eq hn hq

/-- For any positive integer $n$ divisible by $3$ and any complex primitive $n$-th root of unity
$q$,
$\sum_{k=1}^{n/3} \frac{(-1)^k q^{k(3k-1)/2}}{1 - q^{3k-1}} +
\sum_{k=1}^{n/3 - 1} \frac{(-1)^k q^{k(3k+5)/2}}{1 - q^{3k}} =
\frac{1}{6}\left(2 + (n + 1) q^{2n/3}\right)$. -/
theorem qCatalan_primitive_root_sum_identity {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n) {q : ℂ}
    (hq : IsPrimitiveRoot q n) :
    ∑ k ∈ Finset.Icc 1 (n / 3),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
      (1 / 6 : ℂ) * (2 + ((n + 1 : ℕ) : ℂ) * q ^ (2 * n / 3)) := by
  obtain ⟨m, rfl⟩ := hn3
  have hm : 0 < m := by omega
  have hdiv1 : 3 * m / 3 = m := by omega
  have hdiv2 : 2 * (3 * m) / 3 = 2 * m := by omega
  rw [hdiv1, hdiv2, primitive_three_mul_root_sum_eq hm hq]
  push_cast
  ring

/-- Complex fractional-power form of
`Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity` for $0 < n$
with $3 \mid n$ and a complex primitive $n$-th root of unity $q$. -/
theorem qCatalan_primitive_root_sum_cpow_identity {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n) {q : ℂ}
    (hq : IsPrimitiveRoot q n) :
    ∑ k ∈ Finset.Icc 1 (n / 3),
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k - 1) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
          (-1 : ℂ) ^ k * q ^ (((k * (3 * k + 5) : ℕ) : ℂ) / 2) / (1 - q ^ (3 * k)) =
      (1 / 6 : ℂ) * (2 + ((n + 1 : ℕ) : ℂ) * q ^ (((2 * n : ℕ) : ℂ) / 3)) := by
  rw [← main3n_lhs_natPow_eq_cpow (n / 3) q, qCatalan_primitive_root_sum_identity hn0 hn3 hq]
  obtain ⟨m, rfl⟩ := hn3
  have hdiv : 2 * (3 * m) / 3 = 2 * m := by omega
  have hcast : (((2 * (3 * m) : ℕ) : ℂ) / 3) = ((2 * m : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hdiv, hcast, Complex.cpow_natCast]

end PrimitiveRootIdentities

section QCatalanCongruences
open scoped Polynomial

/-- For any positive integer $n$ divisible by $3$, the square of the $n$-th cyclotomic polynomial
$\Phi_n(X)^2$ divides
$\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X) - X^{n(2n + 1)/3} -
\frac{1}{3}(X^n - 1)(2 + (n + 1) X^{2n/3})$ in $\mathbb{Q}[X]$. -/
theorem qCatalan_sum_congruence_rat {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    (Polynomial.cyclotomic n ℚ) ^ 2 ∣
      ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℚ k -
        Polynomial.X ^ (n * (2 * n + 1) / 3) -
        (1 / 3 : ℚ[X]) * (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3)) :=
  polyQCatalan_sum_congruence_of_primitiveRoot_id hn0 hn3 fun _ hq ↦
    qCatalan_primitive_root_sum_identity hn0 hn3 hq

/-- Denominator-cleared $\Phi_n(X)^2$-congruence over any commutative ring `R`: for $0 < n$
divisible by $3$, $\Phi_n(X)^2$ divides
$3 \left(\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X) - X^{n(2n + 1)/3}\right) -
(X^n - 1)(2 + (n + 1) X^{2n/3})$ in $R[X]$. -/
theorem three_mul_qCatalan_sum_congruence {R : Type*} [CommRing R] {n : ℕ}
    (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    (Polynomial.cyclotomic n R) ^ 2 ∣
      3 * (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan R k -
          Polynomial.X ^ (n * (2 * n + 1) / 3)) -
        (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : R[X]) * Polynomial.X ^ (2 * n / 3)) :=
  cyclotomic_sq_dvd_three_mul_polyQCatalan_sum_of_primitiveRoot_id hn0 hn3 fun _ hq ↦
    qCatalan_primitive_root_sum_identity hn0 hn3 hq

/-- Evaluated denominator-cleared $\Phi_n(q)^2$-congruence over any commutative ring `R`: for
$q \in R$ and $0 < n$ divisible by $3$, $\Phi_n(q)^2$ divides
$3 \left(\sum_{k = 0}^{n - 1} q^k \mathcal{C}_k(q) - q^{n(2n + 1)/3}\right) -
(q^n - 1)(2 + (n + 1) q^{2n/3})$. -/
theorem three_mul_qCatalan_sum_eval_congruence {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    ((Polynomial.cyclotomic n R).eval q) ^ 2 ∣
      3 * (∑ k ∈ Finset.range n, q ^ k * qCatalan q k - q ^ (n * (2 * n + 1) / 3)) -
        (q ^ n - 1) * (2 + ((n + 1 : ℕ) : R) * q ^ (2 * n / 3)) := by
  obtain ⟨P, hP⟩ := three_mul_qCatalan_sum_congruence (R := R) hn0 hn3
  refine ⟨P.eval q, ?_⟩
  have heval := congr_arg (Polynomial.evalRingHom q) hP
  simpa [map_sub, map_mul, map_add, map_pow, map_sum, map_natCast] using heval

/-- Over any field `K` with $(3 : K) \ne 0$, for $0 < n$ divisible by $3$, $\Phi_n(X)^2$ divides
$\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X) - X^{n(2n + 1)/3} -
\frac{1}{3}(X^n - 1)(2 + (n + 1) X^{2n/3})$ in $K[X]$. -/
theorem qCatalan_sum_congruence_field {K : Type*} [Field K] {n : ℕ} (h3 : (3 : K) ≠ 0)
    (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    (Polynomial.cyclotomic n K) ^ 2 ∣
      ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan K k -
        Polynomial.X ^ (n * (2 * n + 1) / 3) -
        (1 / 3 : K[X]) * (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : K[X]) * Polynomial.X ^ (2 * n / 3)) := by
  have hdvd := dvd_mul_of_dvd_right (three_mul_qCatalan_sum_congruence (R := K) hn0 hn3)
    (1 / 3 : K[X])
  have h13 : (1 / 3 : K[X]) * 3 = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_ofNat, ← Polynomial.C_div, ← Polynomial.C_mul,
      one_div_mul_cancel h3, Polynomial.C_1]
  refine dvd_trans hdvd ⟨1, ?_⟩
  linear_combination
    -(∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan K k -
        Polynomial.X ^ (n * (2 * n + 1) / 3)) * h13

/-- Over any commutative $\mathbb{Q}$-algebra `R`, for $0 < n$ divisible by $3$, $\Phi_n(X)^2$
divides
$\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X) - X^{n(2n + 1)/3} -
\frac{1}{3}(X^n - 1)(2 + (n + 1) X^{2n/3})$ in $R[X]$. -/
theorem qCatalan_sum_congruence_of_algebra_rat {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    (Polynomial.cyclotomic n R) ^ 2 ∣
      ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan R k -
        Polynomial.X ^ (n * (2 * n + 1) / 3) -
        Polynomial.C (algebraMap ℚ R (1 / 3)) * (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : R[X]) * Polynomial.X ^ (2 * n / 3)) := by
  have hrat := qCatalan_sum_congruence_rat hn0 hn3
  have h13 : (1 / 3 : ℚ[X]) = Polynomial.C (1 / 3 : ℚ) := by
    rw [Polynomial.C_div, Polynomial.C_1, Polynomial.C_ofNat]
  rw [h13] at hrat
  have hmap := Polynomial.map_dvd (algebraMap ℚ R) hrat
  simp only [Polynomial.map_pow, Polynomial.map_cyclotomic, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_sum, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_ofNat, Polynomial.map_natCast, Polynomial.map_C, map_polyQCatalan] at hmap
  exact hmap

/-- Evaluated $\Phi_n(q)^2$-congruence over any commutative $\mathbb{Q}$-algebra `R`: for $q \in R$
and $0 < n$ divisible by $3$, $\Phi_n(q)^2$ divides
$\sum_{k = 0}^{n - 1} q^k \mathcal{C}_k(q) - q^{n(2n + 1)/3} -
\frac{1}{3}(q^n - 1)(2 + (n + 1) q^{2n/3})$. -/
theorem qCatalan_sum_eval_congruence_of_algebra_rat {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : R) {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    ((Polynomial.cyclotomic n R).eval q) ^ 2 ∣
      ∑ k ∈ Finset.range n, q ^ k * qCatalan q k -
        q ^ (n * (2 * n + 1) / 3) -
        algebraMap ℚ R (1 / 3) * (q ^ n - 1) *
          (2 + ((n + 1 : ℕ) : R) * q ^ (2 * n / 3)) := by
  obtain ⟨P, hP⟩ := qCatalan_sum_congruence_of_algebra_rat (R := R) hn0 hn3
  refine ⟨P.eval q, ?_⟩
  have heval := congr_arg (Polynomial.evalRingHom q) hP
  simp only [map_sub, map_add, map_mul, map_pow, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat,
    Polynomial.eval_natCast, eval_polyQCatalan] at heval
  exact heval

end QCatalanCongruences

section ConcreteWitnesses
open scoped Polynomial

/-- Concrete even-case non-vacuity witness at $n = 6$ for
`Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity`: $q = e^{2\pi i / 6}$ is a
primitive $6$-th root
of unity satisfying the two-sum identity with both sums non-empty. -/
theorem qCatalan_primitive_root_sum_identity_six :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
    IsPrimitiveRoot q 6 ∧
      ∑ k ∈ Finset.Icc 1 2,
            (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
          ∑ k ∈ Finset.Icc 1 1,
            (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
        (1 / 6 : ℂ) * (2 + 7 * q ^ 4) := by
  dsimp only
  have hq : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 6)) 6 := by
    simpa using Complex.isPrimitiveRoot_exp 6 (by norm_num)
  refine ⟨hq, ?_⟩
  simpa using qCatalan_primitive_root_sum_identity (n := 6) (by norm_num) ⟨2, rfl⟩ hq

/-- Concrete odd-case non-vacuity witness at $n = 9$ for
`Papers.arxiv_2406_12332.qCatalan_primitive_root_sum_identity`: $q = e^{2\pi i / 9}$ is a
primitive $9$-th root
of unity satisfying the two-sum identity with both sums non-empty. -/
theorem qCatalan_primitive_root_sum_identity_nine :
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)
    IsPrimitiveRoot q 9 ∧
      ∑ k ∈ Finset.Icc 1 3,
            (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
          ∑ k ∈ Finset.Icc 1 2,
            (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
        (1 / 6 : ℂ) * (2 + 10 * q ^ 6) := by
  dsimp only
  have hq : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 9)) 9 := by
    simpa using Complex.isPrimitiveRoot_exp 9 (by norm_num)
  refine ⟨hq, ?_⟩
  simpa using qCatalan_primitive_root_sum_identity (n := 9) (by norm_num) ⟨3, rfl⟩ hq

/-- Concrete $n = 3$ specialization of `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat` in
$\mathbb{Q}[X]$. -/
theorem qCatalan_sum_congruence_rat_three :
    (Polynomial.cyclotomic 3 ℚ) ^ 2 ∣
      ∑ k ∈ Finset.range 3, Polynomial.X ^ k * polyQCatalan ℚ k -
        Polynomial.X ^ 7 -
        (1 / 3 : ℚ[X]) * (Polynomial.X ^ 3 - 1) * (2 + 4 * Polynomial.X ^ 2) := by
  simpa using qCatalan_sum_congruence_rat (n := 3) (by norm_num) dvd_rfl

/-- Concrete $n = 6$ specialization of `Papers.arxiv_2406_12332.qCatalan_sum_congruence_rat` in
$\mathbb{Q}[X]$. -/
theorem qCatalan_sum_congruence_rat_six :
    (Polynomial.cyclotomic 6 ℚ) ^ 2 ∣
      ∑ k ∈ Finset.range 6, Polynomial.X ^ k * polyQCatalan ℚ k -
        Polynomial.X ^ 26 -
        (1 / 3 : ℚ[X]) * (Polynomial.X ^ 6 - 1) * (2 + 7 * Polynomial.X ^ 4) := by
  simpa using qCatalan_sum_congruence_rat (n := 6) (by norm_num) ⟨2, rfl⟩

end ConcreteWitnesses

end Papers.arxiv_2406_12332
