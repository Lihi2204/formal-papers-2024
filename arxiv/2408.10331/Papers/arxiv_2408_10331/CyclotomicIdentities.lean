module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2408_10331.Defs

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Cyclotomic Polynomial Identities for Dice Relabeling

This module establishes the cyclotomic polynomial identities used throughout Yikai Chao,
Josh Gabel, Carlye Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic
Polynomials* (`arXiv:2408.10331v2`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2408_10331.prod_cyclotomic_divisors`,
  `Papers.arxiv_2408_10331.genPoly_standardDie_eq_X_mul_prod_cyclotomic`,
  `Papers.arxiv_2408_10331.freqPoly_eq_X_pow_mul_prod_cyclotomic`: cyclotomic factorizations of
  standard die and frequency polynomials.
* `Papers.arxiv_2408_10331.cyclotomic_prime_pow_mul_of_coprime`,
  `Papers.arxiv_2408_10331.cyclotomic_mul_cyclotomic_prime_mul`,
  `Papers.arxiv_2408_10331.cyclotomic_prime_pow_mul_prime_denom`,
  `Papers.arxiv_2408_10331.cyclotomic_three_primes_denom`: index-reduction and
  cleared-denominator rational identities for `Φ_{p^k q}` and `Φ_{p q r}`.
* `Papers.arxiv_2408_10331.counterexample_prod_cyclotomic_prime_pow_mul_same_prime`,
  `Papers.arxiv_2408_10331.not_prod_cyclotomic_prime_pow_mul_literal`,
  `Papers.arxiv_2408_10331.counterexample_cyclotomic_prime_pow_mul_denom_same_prime`,
  `Papers.arxiv_2408_10331.prod_cyclotomic_prime_pow_mul`: counterexamples at `p = q = 2, k = 1`
  and the sharp `p ≠ q` product identity `∏_{i=0}^k Φ_{p^i q}(X) = Φ_q(X^{p^k})`.
* `Papers.arxiv_2408_10331.cyclotomic_mul_three_primes`: three-prime product identity
  `Φ_p(X) Φ_{p q}(X) Φ_{p r}(X) Φ_{p q r}(X) = Φ_p(X^{q r})`.

## Source correspondence

* Section 3, Equations (3.2)–(3.9): `prod_cyclotomic_divisors`, `cyclotomic_prime_eq_geom_sum`,
  `cyclotomic_prime_pow_mul_of_coprime`, `cyclotomic_mul_cyclotomic_prime_mul`,
  `eval_one_cyclotomic_prime_int`, `eval_one_cyclotomic_prime_pow_int`,
  `eval_one_cyclotomic_of_not_prime_pow`, `cyclotomic_prime_pow_mul_prime_denom`,
  `counterexample_cyclotomic_prime_pow_mul_denom_same_prime`, `cyclotomic_three_primes_denom`.
* Lemma 3.12: `counterexample_prod_cyclotomic_prime_pow_mul_same_prime`,
  `not_prod_cyclotomic_prime_pow_mul_literal`, and `prod_cyclotomic_prime_pow_mul`.
* Lemma 3.14: `cyclotomic_mul_three_primes`.

## Formalization notes

* Lemma 3.12 (Section 3, `arXiv:2408.10331v2`,
  `Revisiting_Dice_Cyclotomic.tex:245`) states `∏_{i=0}^k Φ_{p^i q}(x) = Φ_q(x^{p^k})` for
  primes `p` and `q` without requiring `p ≠ q`. When `p = q = 2` and `k = 1`, the left-hand side
  is `Φ_2(x) Φ_4(x) = (x + 1)(x^2 + 1)` whereas the right-hand side is `Φ_2(x^2) = x^2 + 1`
  (`counterexample_prod_cyclotomic_prime_pow_mul_same_prime`,
  `not_prod_cyclotomic_prime_pow_mul_literal`); the proof invokes Equations (3.5) and (3.6) with
  `m = q`, which require `p ∤ q`. Adding `p ≠ q` gives the sharp identity
  (`prod_cyclotomic_prime_pow_mul`).
* Equation (3.8) (the seventh displayed identity in Section 3, `Revisiting_Dice_Cyclotomic.tex:235`,
  immediately following Equation (3.7)) states
  `Φ_{p^k q}(x) = ((x^{p^{k-1}} - 1)(x^{p^k q} - 1)) / ((x^{p^k} - 1)(x^{p^{k-1} q} - 1))`
  under the standing assumption that `p` and `q` are primes, and similarly implicitly requires
  `p ≠ q` (and `k ≥ 1`). When `p = q = 2` and `k = 1`, the cleared-denominator equality fails
  (`counterexample_cyclotomic_prime_pow_mul_denom_same_prime`); adding `p ≠ q` and `k ≥ 1` gives
  `cyclotomic_prime_pow_mul_prime_denom`.
-/

public section

namespace Papers.arxiv_2408_10331

/-- Product of cyclotomic polynomials over all divisors of `n > 0` equals `X^n - 1` in `ℤ[X]`. -/
theorem prod_cyclotomic_divisors {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, Polynomial.cyclotomic d ℤ = Polynomial.X ^ n - 1 :=
  Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ

/-- Generating polynomial of the standard `m`-sided die (`m > 0`) factored into `X` and cyclotomic
polynomials over `m.divisors.erase 1`. -/
theorem genPoly_standardDie_eq_X_mul_prod_cyclotomic {m : ℕ} (hm : 0 < m) :
    (standardDie m).genPoly =
      Polynomial.X * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ := by
  rw [genPoly_standardDie_eq_X_mul_geom_sum, Polynomial.prod_cyclotomic_eq_geom_sum hm ℤ]

/-- Frequency polynomial for `n` standard `m`-sided dice (`m > 0`) factored into `X^n` and
`n`-th powers of cyclotomic polynomials. -/
theorem freqPoly_eq_X_pow_mul_prod_cyclotomic {n m : ℕ} (hm : 0 < m) :
    freqPoly n m =
      Polynomial.X ^ n * ∏ d ∈ m.divisors.erase 1, Polynomial.cyclotomic d ℤ ^ n := by
  rw [freqPoly_def, genPoly_standardDie_eq_X_mul_prod_cyclotomic hm, mul_pow, Finset.prod_pow]

/-- Cyclotomic polynomial at a prime `p` equals the geometric sum `∑_{i=0}^{p-1} X^i` in `ℤ[X]`. -/
theorem cyclotomic_prime_eq_geom_sum {p : ℕ} (hp : p.Prime) :
    Polynomial.cyclotomic p ℤ = ∑ i ∈ Finset.range p, (Polynomial.X : Polynomial ℤ) ^ i := by
  have : Fact p.Prime := ⟨hp⟩; exact Polynomial.cyclotomic_prime ℤ p

/-- Every prime-power cyclotomic polynomial `Φ_{p^k}` (`k ≥ 1`) has nonnegative coefficients. -/
theorem isNonnegPoly_cyclotomic_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsNonnegPoly (Polynomial.cyclotomic (p ^ k) ℤ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 j, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
  refine isNonnegPoly_sum _ fun i _ ↦ ?_; rw [← pow_mul]; exact isNonnegPoly_X_pow _

/-- Every prime-index cyclotomic polynomial `Φ_p` has nonnegative coefficients. -/
theorem isNonnegPoly_cyclotomic_prime {p : ℕ} (hp : p.Prime) :
    IsNonnegPoly (Polynomial.cyclotomic p ℤ) := by
  simpa using isNonnegPoly_cyclotomic_prime_pow hp (le_refl 1)

/-- For prime `p`, `k ≥ 1`, and `m` coprime to `p`, `Φ_{p^k m}(X) = Φ_{p m}(X^{p^{k-1}})` in
`ℤ[X]`. -/
theorem cyclotomic_prime_pow_mul_of_coprime {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hcop : m.Coprime p) :
    Polynomial.cyclotomic (p ^ k * m) ℤ =
      (Polynomial.cyclotomic (p * m) ℤ).expand ℤ (p ^ (k - 1)) := by
  have hndvd : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop.symm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk; simp only [add_tsub_cancel_left]
  induction j with
  | zero =>
    apply mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero m ℤ)
    simp
  | succ j ih =>
    have hdiv : p ∣ p ^ (1 + j) * m := ⟨p ^ j * m, by ring⟩
    have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic hp hdiv ℤ
    rw [show (p ^ (1 + j) * m) * p = p ^ (1 + (j + 1)) * m by ring] at hexp
    rw [← hexp, ih, Polynomial.expand_expand, pow_succ']

/-- For prime `p` not dividing `m`, `Φ_m(X) Φ_{p m}(X) = Φ_m(X^p)` in `ℤ[X]`. -/
theorem cyclotomic_mul_cyclotomic_prime_mul {p m : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) :
    Polynomial.cyclotomic m ℤ * Polynomial.cyclotomic (p * m) ℤ =
      (Polynomial.cyclotomic m ℤ).expand ℤ p := by
  rw [mul_comm p m, mul_comm, ← Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hndvd ℤ]

/-- Evaluating `Φ_p(1)` at a prime `p` gives `p` in `ℤ`. -/
theorem eval_one_cyclotomic_prime_int {p : ℕ} (hp : p.Prime) :
    (Polynomial.cyclotomic p ℤ).eval 1 = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩; exact Polynomial.eval_one_cyclotomic_prime

/-- Evaluating `Φ_{p^k}(1)` for prime `p` and `k ≥ 1` gives `p` in `ℤ`. -/
theorem eval_one_cyclotomic_prime_pow_int {p k : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    (Polynomial.cyclotomic (p ^ k) ℤ).eval 1 = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [add_comm 1 j]
  exact Polynomial.eval_one_cyclotomic_prime_pow j

/-- Evaluating `Φ_n(1)` at any `n > 1` that is not a prime power gives `1` in `ℤ`. -/
theorem eval_one_cyclotomic_of_not_prime_pow {n : ℕ} (hn : 1 < n)
    (h : ∀ p k : ℕ, p.Prime → 1 ≤ k → n ≠ p ^ k) :
    (Polynomial.cyclotomic n ℤ).eval 1 = 1 := by
  refine Polynomial.eval_one_cyclotomic_not_prime_pow fun {p} hp k hpk ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hn.ne' (hpk.symm.trans (pow_zero p))
  · exact h p k hp hk hpk.symm

private lemma prime_eq_of_dvd {r p : ℕ} (hr : r.Prime) (hp : p.Prime) (h : r ∣ p) : r = p :=
  (hp.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one

/-- For distinct primes `p ≠ q`, `(Φ_{p q}(1) : ℤ) = 1`. -/
theorem eval_one_cyclotomic_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (Polynomial.cyclotomic (p * q) ℤ).eval 1 = 1 := by
  refine eval_one_cyclotomic_of_not_prime_pow (by nlinarith [hp.two_le, hq.two_le])
    fun r k hr _ heq ↦ ?_
  have hp_dvd : p ∣ r ^ k := heq ▸ dvd_mul_right p q
  have hq_dvd : q ∣ r ^ k := heq ▸ dvd_mul_left q p
  exact hpq ((prime_eq_of_dvd hp hr (hp.dvd_of_dvd_pow hp_dvd)).trans
    (prime_eq_of_dvd hq hr (hq.dvd_of_dvd_pow hq_dvd)).symm)

/-- For distinct primes `p ≠ q`, `(Φ_{p^2 q}(1) : ℤ) = 1`. -/
theorem eval_one_cyclotomic_sq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (Polynomial.cyclotomic (p ^ 2 * q) ℤ).eval 1 = 1 := by
  refine eval_one_cyclotomic_of_not_prime_pow (by nlinarith [hp.two_le, hq.two_le])
    fun r k hr _ heq ↦ ?_
  have hp_dvd : p ∣ r ^ k := ⟨p * q, by linarith⟩ |> fun hd ↦ heq ▸ hd
  have hq_dvd : q ∣ r ^ k := heq ▸ dvd_mul_left q (p ^ 2)
  exact hpq ((prime_eq_of_dvd hp hr (hp.dvd_of_dvd_pow hp_dvd)).trans
    (prime_eq_of_dvd hq hr (hq.dvd_of_dvd_pow hq_dvd)).symm)

/-- For distinct primes `p ≠ q` and prime `r`, `(Φ_{p q r}(1) : ℤ) = 1`. -/
theorem eval_one_cyclotomic_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) :
    (Polynomial.cyclotomic (p * q * r) ℤ).eval 1 = 1 := by
  have hpqr : 1 < p * q * r := by
    have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le; nlinarith [hr.two_le]
  refine eval_one_cyclotomic_of_not_prime_pow hpqr fun s k hs _ heq ↦ ?_
  have hp_dvd : p ∣ s ^ k := by rw [← heq]; exact ⟨q * r, by ring⟩
  have hq_dvd : q ∣ s ^ k := by rw [← heq]; exact ⟨p * r, by ring⟩
  exact hpq ((prime_eq_of_dvd hp hs (hp.dvd_of_dvd_pow hp_dvd)).trans
    (prime_eq_of_dvd hq hs (hq.dvd_of_dvd_pow hq_dvd)).symm)

/-- Cleared-denominator polynomial identity for `Φ_{p^k q}` (`p ≠ q` primes, `k ≥ 1`). -/
theorem cyclotomic_prime_pow_mul_prime_denom {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 1 ≤ k) :
    Polynomial.cyclotomic (p ^ k * q) ℤ * (Polynomial.X ^ (p ^ k) - 1) *
        (Polynomial.X ^ (p ^ (k - 1) * q) - 1) =
      (Polynomial.X ^ (p ^ (k - 1)) - 1) * (Polynomial.X ^ (p ^ k * q) - 1) := by
  have hq_ndvd : ¬ p ∣ q := fun hd ↦ hpq (prime_eq_of_dvd hp hq hd)
  have hq_cop : q.Coprime p := (hp.coprime_iff_not_dvd.mpr hq_ndvd).symm
  have : Fact q.Prime := ⟨hq⟩
  have h1 : Polynomial.cyclotomic (p * q) ℤ * (Polynomial.X ^ p - 1) * (Polynomial.X ^ q - 1) =
      (Polynomial.X - 1) * (Polynomial.X ^ (p * q) - 1) := by
    have hmul := cyclotomic_mul_cyclotomic_prime_mul hp hq_ndvd
    have hexp : (Polynomial.cyclotomic q ℤ).expand ℤ p * (Polynomial.X ^ p - 1) =
        Polynomial.X ^ (p * q) - 1 := by
      have hsub := congrArg (Polynomial.expand ℤ p) (Polynomial.cyclotomic_prime_mul_X_sub_one ℤ q)
      simpa only [map_mul, map_sub, map_pow, map_one, Polynomial.expand_X, ← pow_mul] using hsub
    apply mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero q ℤ)
    calc
      Polynomial.cyclotomic q ℤ *
          (Polynomial.cyclotomic (p * q) ℤ * (Polynomial.X ^ p - 1) * (Polynomial.X ^ q - 1)) =
          ((Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ) *
            (Polynomial.X ^ p - 1)) * (Polynomial.X ^ q - 1) := by ring
      _ = (Polynomial.X ^ (p * q) - 1) * (Polynomial.X ^ q - 1) := by rw [hmul, hexp]
      _ = (Polynomial.cyclotomic q ℤ * (Polynomial.X - 1)) * (Polynomial.X ^ (p * q) - 1) := by
        rw [Polynomial.cyclotomic_prime_mul_X_sub_one ℤ q]; ring
      _ = Polynomial.cyclotomic q ℤ * ((Polynomial.X - 1) * (Polynomial.X ^ (p * q) - 1)) := by
        ring
  have hexp1 := congrArg (Polynomial.expand ℤ (p ^ (k - 1))) h1
  simp only [map_mul, map_sub, map_pow, map_one, Polynomial.expand_X, ← pow_mul] at hexp1
  have hk_pow : p ^ (k - 1) * p = p ^ k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; simp [pow_add, mul_comm]
  have hk_pq : p ^ (k - 1) * (p * q) = p ^ k * q := by rw [← mul_assoc, hk_pow]
  rw [cyclotomic_prime_pow_mul_of_coprime hp hk hq_cop]
  simpa only [hk_pow, hk_pq] using hexp1

/-- Variant of `cyclotomic_prime_pow_mul_prime_denom` written with `1 - X^d` factors. -/
theorem cyclotomic_prime_pow_mul_prime_one_sub {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hk : 1 ≤ k) :
    Polynomial.cyclotomic (p ^ k * q) ℤ * (1 - Polynomial.X ^ (p ^ k)) *
        (1 - Polynomial.X ^ (p ^ (k - 1) * q)) =
      (1 - Polynomial.X ^ (p ^ (k - 1))) * (1 - Polynomial.X ^ (p ^ k * q)) := by
  linear_combination cyclotomic_prime_pow_mul_prime_denom hp hq hpq hk

/-- Cleared-denominator polynomial identity for `Φ_{p q r}` (`p, q, r` pairwise distinct primes). -/
theorem cyclotomic_three_primes_denom {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Polynomial.cyclotomic (p * q * r) ℤ * (Polynomial.X - 1) *
        (Polynomial.X ^ (p * q) - 1) * (Polynomial.X ^ (p * r) - 1) *
        (Polynomial.X ^ (q * r) - 1) =
      (Polynomial.X ^ p - 1) * (Polynomial.X ^ q - 1) * (Polynomial.X ^ r - 1) *
        (Polynomial.X ^ (p * q * r) - 1) := by
  have hr_ndvd_pq : ¬ r ∣ p * q := fun hd ↦ by
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact hpr (prime_eq_of_dvd hr hp h1).symm
    · exact hqr (prime_eq_of_dvd hr hq h2).symm
  have hmul_pqr : Polynomial.cyclotomic (p * q) ℤ * Polynomial.cyclotomic (p * q * r) ℤ =
      (Polynomial.cyclotomic (p * q) ℤ).expand ℤ r := by
    rw [show p * q * r = r * (p * q) by ring]
    exact cyclotomic_mul_cyclotomic_prime_mul hr hr_ndvd_pq
  have hpq_id :
      Polynomial.cyclotomic (p * q) ℤ * (Polynomial.X ^ p - 1) * (Polynomial.X ^ q - 1) =
        (Polynomial.X - 1) * (Polynomial.X ^ (p * q) - 1) := by
    simpa using cyclotomic_prime_pow_mul_prime_denom hp hq hpq (le_refl 1)
  have hpq_exp := congrArg (Polynomial.expand ℤ r) hpq_id
  simp only [map_mul, map_sub, map_pow, map_one, Polynomial.expand_X, ← pow_mul] at hpq_exp
  rw [mul_comm r p, mul_comm r q, show r * (p * q) = p * q * r by ring] at hpq_exp
  apply mul_left_cancel₀ (Polynomial.cyclotomic_ne_zero (p * q) ℤ)
  calc
    Polynomial.cyclotomic (p * q) ℤ *
        (Polynomial.cyclotomic (p * q * r) ℤ * (Polynomial.X - 1) *
          (Polynomial.X ^ (p * q) - 1) * (Polynomial.X ^ (p * r) - 1) *
          (Polynomial.X ^ (q * r) - 1)) =
        ((Polynomial.cyclotomic (p * q) ℤ * Polynomial.cyclotomic (p * q * r) ℤ) *
          (Polynomial.X ^ (p * r) - 1) * (Polynomial.X ^ (q * r) - 1)) *
          ((Polynomial.X - 1) * (Polynomial.X ^ (p * q) - 1)) := by ring
    _ = ((Polynomial.X ^ r - 1) * (Polynomial.X ^ (p * q * r) - 1)) *
          (Polynomial.cyclotomic (p * q) ℤ * (Polynomial.X ^ p - 1) *
            (Polynomial.X ^ q - 1)) := by rw [hmul_pqr, hpq_exp, ← hpq_id]
    _ = Polynomial.cyclotomic (p * q) ℤ *
          ((Polynomial.X ^ p - 1) * (Polynomial.X ^ q - 1) * (Polynomial.X ^ r - 1) *
            (Polynomial.X ^ (p * q * r) - 1)) := by ring

/-- Variant of `cyclotomic_three_primes_denom` written with `1 - X^d` factors. -/
theorem cyclotomic_three_primes_one_sub {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Polynomial.cyclotomic (p * q * r) ℤ * (1 - Polynomial.X) *
        (1 - Polynomial.X ^ (p * q)) * (1 - Polynomial.X ^ (p * r)) *
        (1 - Polynomial.X ^ (q * r)) =
      (1 - Polynomial.X ^ p) * (1 - Polynomial.X ^ q) * (1 - Polynomial.X ^ r) *
        (1 - Polynomial.X ^ (p * q * r)) := by
  linear_combination cyclotomic_three_primes_denom hp hq hr hpq hpr hqr

/-- Counterexample showing that `∏_{i=0}^k Φ_{p^i q}(X) = Φ_q(X^{p^k})` fails when `p = q`: for
`p = q = 2` and `k = 1`, `Φ_2(X) Φ_4(X) = (X + 1)(X^2 + 1) ≠ X^2 + 1 = Φ_2(X^2)`. -/
theorem counterexample_prod_cyclotomic_prime_pow_mul_same_prime :
    Nat.Prime 2 ∧
      (∏ i ∈ Finset.range (1 + 1), Polynomial.cyclotomic (2 ^ i * 2) ℤ) ≠
        (Polynomial.cyclotomic 2 ℤ).expand ℤ (2 ^ 1) := by
  refine ⟨Nat.prime_two, fun h ↦ ?_⟩
  have heval := congrArg (Polynomial.eval 1) h
  have h4 : (Polynomial.cyclotomic 4 ℤ).eval 1 = 2 :=
    eval_one_cyclotomic_prime_pow_int (k := 2) (by decide) Nat.prime_two
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_zero, pow_one,
    Nat.reduceMul, Polynomial.cyclotomic_two, map_add, map_one, Polynomial.expand_X,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, h4] at heval
  lia

/-- Literal universal form of Lemma 3.12 without `p ≠ q` is false. -/
theorem not_prod_cyclotomic_prime_pow_mul_literal :
    ¬ (∀ p q : ℕ, p.Prime → q.Prime → ∀ k : ℕ,
      (∏ i ∈ Finset.range (k + 1), Polynomial.cyclotomic (p ^ i * q) ℤ) =
        (Polynomial.cyclotomic q ℤ).expand ℤ (p ^ k)) := by
  intro h
  exact counterexample_prod_cyclotomic_prime_pow_mul_same_prime.2
    (h 2 2 Nat.prime_two Nat.prime_two 1)

/-- Counterexample showing that the cleared-denominator form of the `Φ_{p^k q}` identity
(Section 3, Eq. (3.8), `Revisiting_Dice_Cyclotomic.tex:235`) fails when `p = q = 2` and `k = 1`:
at `X = 2`, the left-hand side evaluates to `45` while the right-hand side evaluates to `15`. -/
theorem counterexample_cyclotomic_prime_pow_mul_denom_same_prime :
    Nat.Prime 2 ∧
      Polynomial.cyclotomic (2 ^ 1 * 2) ℤ * (Polynomial.X ^ (2 ^ 1) - 1) *
          (Polynomial.X ^ (2 ^ (1 - 1) * 2) - 1) ≠
        (Polynomial.X ^ (2 ^ (1 - 1)) - 1) * (Polynomial.X ^ (2 ^ 1 * 2) - 1) := by
  refine ⟨Nat.prime_two, fun h ↦ ?_⟩
  have h4 : Polynomial.cyclotomic (2 ^ 1 * 2) ℤ = 1 + Polynomial.X ^ 2 := by
    have hgeom := Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    rw [show (2 ^ (1 + 1) : ℕ) = 2 ^ 1 * 2 from rfl] at hgeom
    simpa [Finset.sum_range_succ] using hgeom
  have hev := congrArg (Polynomial.eval (2 : ℤ)) h
  rw [h4] at hev
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul, Nat.reduceMul, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hev
  exact absurd hev (by decide)

/-- For distinct primes `p ≠ q` and every `k : ℕ`,
`∏_{i=0}^k Φ_{p^i q}(X) = Φ_q(X^{p^k})` in `ℤ[X]`. -/
theorem prod_cyclotomic_prime_pow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (k : ℕ) :
    (∏ i ∈ Finset.range (k + 1), Polynomial.cyclotomic (p ^ i * q) ℤ) =
      (Polynomial.cyclotomic q ℤ).expand ℤ (p ^ k) := by
  have hq_ndvd : ¬ p ∣ q := fun hd ↦ hpq (prime_eq_of_dvd hp hq hd)
  have hq_cop : q.Coprime p := (hp.coprime_iff_not_dvd.mpr hq_ndvd).symm
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih,
      cyclotomic_prime_pow_mul_of_coprime hp (Nat.succ_le_succ (Nat.zero_le k)) hq_cop]
    rw [show k.succ - 1 = k from rfl, ← map_mul, cyclotomic_mul_cyclotomic_prime_mul hp hq_ndvd,
      Polynomial.expand_expand, ← pow_succ]

/-- For distinct primes `p ≠ q` and `k : ℕ`, `∏_{i=0}^k Φ_{p^i q}(X)` has nonnegative
coefficients. -/
theorem isNonnegPoly_prod_cyclotomic_prime_pow_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (k : ℕ) :
    IsNonnegPoly (∏ i ∈ Finset.range (k + 1), Polynomial.cyclotomic (p ^ i * q) ℤ) := by
  rw [prod_cyclotomic_prime_pow_mul hp hq hpq k]
  exact (isNonnegPoly_cyclotomic_prime hq).expand (p ^ k)

/-- For three pairwise distinct primes `p, q, r`,
`Φ_p(X) Φ_{p q}(X) Φ_{p r}(X) Φ_{p q r}(X) = Φ_p(X^{q r})` in `ℤ[X]`. -/
theorem cyclotomic_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ *
        Polynomial.cyclotomic (p * r) ℤ * Polynomial.cyclotomic (p * q * r) ℤ =
      (Polynomial.cyclotomic p ℤ).expand ℤ (q * r) := by
  have : Fact p.Prime := ⟨hp⟩
  have hqp : ¬ q ∣ p := fun hd ↦ hpq (prime_eq_of_dvd hq hp hd).symm
  have hr_ndvd_pq : ¬ r ∣ p * q := fun hd ↦ by
    rcases hr.dvd_mul.mp hd with h1 | h2
    · exact hpr (prime_eq_of_dvd hr hp h1).symm
    · exact hqr (prime_eq_of_dvd hr hq h2).symm
  have hrp : ¬ r ∣ p := fun hd ↦ hpr (prime_eq_of_dvd hr hp hd).symm
  have hqr_ne : (q * r : ℕ) ≠ 0 := (mul_pos hq.pos hr.pos).ne'
  have hsub_ne : (Polynomial.X ^ (q * r) - 1 : Polynomial ℤ) ≠ 0 :=
    sub_ne_zero.mpr fun hEq ↦ by
      have hev := congrArg (Polynomial.eval 0) hEq
      simp [zero_pow hqr_ne] at hev
  apply mul_right_cancel₀ hsub_ne
  have hXr_sub : (Polynomial.cyclotomic p ℤ).expand ℤ (q * r) * (Polynomial.X ^ (q * r) - 1) =
      Polynomial.X ^ (p * (q * r)) - 1 := by
    have hsub := congrArg (Polynomial.expand ℤ (q * r))
      (Polynomial.cyclotomic_prime_mul_X_sub_one ℤ p)
    simpa only [map_mul, map_sub, map_pow, map_one, Polynomial.expand_X, ← pow_mul,
      mul_comm (q * r) p] using hsub
  rw [hXr_sub]
  calc
    (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ *
        Polynomial.cyclotomic (p * r) ℤ * Polynomial.cyclotomic (p * q * r) ℤ) *
        (Polynomial.X ^ (q * r) - 1) =
        ((Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (r * p) ℤ) *
          (Polynomial.cyclotomic (p * q) ℤ * Polynomial.cyclotomic (r * (p * q)) ℤ)) *
          (Polynomial.X ^ (q * r) - 1) := by
      rw [mul_comm p r, show p * q * r = r * (p * q) by ring]; ring
    _ = ((Polynomial.cyclotomic p ℤ).expand ℤ r *
          (Polynomial.cyclotomic (p * q) ℤ).expand ℤ r) * (Polynomial.X ^ (q * r) - 1) := by
      rw [cyclotomic_mul_cyclotomic_prime_mul hr hrp,
        cyclotomic_mul_cyclotomic_prime_mul hr hr_ndvd_pq]
    _ = (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (q * p) ℤ).expand ℤ r *
          (Polynomial.X ^ (q * r) - 1) := by rw [mul_comm q p, map_mul]
    _ = (Polynomial.cyclotomic p ℤ).expand ℤ (q * r) * (Polynomial.X ^ (q * r) - 1) := by
      rw [cyclotomic_mul_cyclotomic_prime_mul hq hqp, Polynomial.expand_expand, mul_comm r q]
    _ = Polynomial.X ^ (p * (q * r)) - 1 := hXr_sub

/-- For pairwise distinct primes `p, q, r`, `Φ_p Φ_{p q} Φ_{p r} Φ_{p q r}` has nonnegative
coefficients. -/
theorem isNonnegPoly_cyclotomic_mul_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    IsNonnegPoly (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ *
      Polynomial.cyclotomic (p * r) ℤ * Polynomial.cyclotomic (p * q * r) ℤ) := by
  rw [cyclotomic_mul_three_primes hp hq hr hpq hpr hqr]
  exact (isNonnegPoly_cyclotomic_prime hp).expand (q * r)

end Papers.arxiv_2408_10331
