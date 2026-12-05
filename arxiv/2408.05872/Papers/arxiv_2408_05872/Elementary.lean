module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Polynomials with factors
   of the form $(x^q-a)$ with roots modulo every integer", arXiv:2408.05872,
   https://arxiv.org/abs/2408.05872, DOI: https://doi.org/10.1080/00927872.2024.2362332.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Prime.PowerResidueDensity.PowerFree
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.Ring

import Mathlib.Algebra.Field.ZMod

/-!
# Elementary Divisibility Obstructions and Hensel Lifting for $X^q - a$

This module formalizes the elementary modular arithmetic lemmas of Bhawesh Mishra,
*"Polynomials with factors of the form $(x^q - a)$ with roots modulo every integer"*
(`main.tex`, Sections 2 and 3.2):

1. **Prime-power valuation obstruction (`lemma1_not_pow_mod_prime_pow_succ`,
   `lemma1_not_pow_mod_prime_pow_exp`)**: Lemma 1 of the paper — if $a$ is
   $q$-free and $p^\nu \parallel a$ with $1 \le \nu \le q - 1$, then $x^q \equiv a \pmod{p^{\nu+1}}$
   (and hence $x^q \equiv a \pmod{p^q}$) has no integer solution.
2. **Product non-solvability modulo $p^{kl}$ (`lemma2_prod_not_solvable_mod_prime_pow`)**: Lemma
2 of the paper — if $x^q - a_j \equiv 0 \pmod{p^k}$ has no solution for
   any $1 \le j \le l$ ($l \ge 1$), then $\prod_{j=1}^l (x^q - a_j) \equiv 0 \pmod{p^{kl}}$ has no
   solution.
3. **Hensel lifting for $X^q - a$ (`hensel_pow_sub_of_ne_prime`,
   `hensel_pow_sub_of_prime_pow_self`)**: lifting a simple root modulo $p$ ($p \neq q$, $p \nmid a$)
   and a ramified root modulo $q^q$ ($q$ odd prime, $a$ $q$-free) to roots modulo $p^b$ for every
   $b \ge 1$, used in Section 3.2 of the paper.

## Main declarations

* `Papers.arxiv_2408_05872.lemma1_not_pow_mod_prime_pow_succ`: Lemma 1.
* `Papers.arxiv_2408_05872.lemma1_not_pow_mod_prime_pow_exp`: corollary modulo $p^q$.
* `Papers.arxiv_2408_05872.lemma2_prod_not_solvable_mod_prime_pow`: Lemma 2.
* `Papers.arxiv_2408_05872.hensel_pow_sub_of_ne_prime`: Hensel lifting for $X^q - a$ at primes
  $p \neq q$ with $p \nmid a$.
* `Papers.arxiv_2408_05872.hensel_pow_sub_of_prime_pow_self`: ramified Hensel lifting for
  $X^q - a$ at $p = q$ starting from solvability modulo $q^q$.

## Source correspondence

* `main.tex`:
  - Lemma 1 (`\label{Elementary1}`, lines 112–118): `lemma1_not_pow_mod_prime_pow_succ`,
    `lemma1_not_pow_mod_prime_pow_exp`.
  - Lemma 2 (`\label{Elementary2}`, lines 120–128): `lemma2_prod_not_solvable_mod_prime_pow`.
  - Section 3.2 Hensel lifting (lines 143–162): `hensel_pow_sub_of_ne_prime`,
    `hensel_pow_sub_of_prime_pow_self`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2408_05872

/-- **Lemma 1**: Let $a \in \mathbb{Z}$ be a $q$-free integer and $p$ be an
odd prime such that $p^\nu \parallel a$ for some $1 \le \nu \le q - 1$. Then $a$ cannot be a
$q$-th power modulo $p^{\nu + 1}$. -/
theorem lemma1_not_pow_mod_prime_pow_succ {q ν p : ℕ} (hp : p.Prime) (_hp_odd : Odd p)
    {a : ℤ} (_ha : Int.IsPowerFree q a) (hν_pos : 1 ≤ ν) (hν_lt : ν ≤ q - 1)
    (hexact : Int.ExactPrimePowDvd p ν a) :
    ¬ ∃ x : ℤ, ((p : ℤ) ^ (ν + 1)) ∣ x ^ q - a :=
  Int.not_exists_pow_sub_dvd_of_exactPrimePowDvd hp hν_pos hν_lt hexact

/-- Corollary of Lemma 1: under the hypotheses of Lemma 1, $a$ cannot be
a $q$-th power modulo $p^q$. -/
theorem lemma1_not_pow_mod_prime_pow_exp {q ν p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {a : ℤ} (ha : Int.IsPowerFree q a) (hν_pos : 1 ≤ ν) (hν_lt : ν ≤ q - 1)
    (hexact : Int.ExactPrimePowDvd p ν a) :
    ¬ ∃ x : ℤ, ((p : ℤ) ^ q) ∣ x ^ q - a := by
  rintro ⟨x, hx⟩
  apply lemma1_not_pow_mod_prime_pow_succ hp hp_odd ha hν_pos hν_lt hexact
  refine ⟨x, dvd_trans ?_ hx⟩
  exact pow_dvd_pow (p : ℤ) (by omega)

/-- **Lemma 2**: Let $q$ and $p$ be prime numbers, $k, l \in \mathbb{N}$
with $l \ge 1$, and $f(x) = \prod_{j=1}^l (x^q - a_j)$ for integers $a_1, \dots, a_l$. If
$x^q - a_j \equiv 0 \pmod{p^k}$ is not solvable for any $1 \le j \le l$, then
$f(x) \equiv 0 \pmod{p^{kl}}$ is not solvable.

Note: in the source, "$a_1, a_2, \ldots, a_l$" implicitly carries $l \ge 1$
(for $l = 0$ the empty product $1$ is divisible by $p^{k \cdot 0} = 1$). -/
theorem lemma2_prod_not_solvable_mod_prime_pow {q p k l : ℕ} (_hq : q.Prime) (hp : p.Prime)
    (hl : 1 ≤ l) {a : Fin l → ℤ}
    (hnot : ∀ j : Fin l, ¬ ∃ x : ℤ, ((p : ℤ) ^ k) ∣ x ^ q - a j) :
    ¬ ∃ x : ℤ, ((p : ℤ) ^ (k * l)) ∣ ∏ j : Fin l, (x ^ q - a j) := by
  rintro ⟨x₀, hx₀⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · obtain ⟨j₀⟩ : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    exact hnot j₀ ⟨0, by simp⟩
  · have hterm_ne : ∀ j : Fin l, x₀ ^ q - a j ≠ 0 := by
      intro j h0
      apply hnot j
      refine ⟨x₀, ?_⟩
      rw [h0]
      exact dvd_zero _
    have hterm_lt : ∀ j : Fin l, (x₀ ^ q - a j).natAbs.factorization p < k := by
      intro j
      by_contra hge
      push Not at hge
      apply hnot j
      refine ⟨x₀, ?_⟩
      rw [← Int.natCast_pow, Int.natCast_dvd]
      exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (hterm_ne j))).mpr hge
    have hprod_ne : (∏ j : Fin l, (x₀ ^ q - a j)).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hterm_ne j
    have hdvd_nat : p ^ (k * l) ∣ (∏ j : Fin l, (x₀ ^ q - a j)).natAbs := by
      rw [← Int.natCast_dvd, Int.natCast_pow]
      exact hx₀
    have hle_fact : k * l ≤ (∏ j : Fin l, (x₀ ^ q - a j)).natAbs.factorization p :=
      (hp.pow_dvd_iff_le_factorization hprod_ne).mp hdvd_nat
    have hfact_sum :
        (∏ j : Fin l, (x₀ ^ q - a j)).natAbs.factorization p =
          ∑ j : Fin l, (x₀ ^ q - a j).natAbs.factorization p := by
      rw [Int.natAbs_prod, Nat.factorization_prod (fun j _ ↦ Int.natAbs_ne_zero.mpr (hterm_ne j))]
      simp only [Finset.sum_apply']
    have hsum_lt : (∑ j : Fin l, (x₀ ^ q - a j).natAbs.factorization p) < k * l := by
      calc
        (∑ j : Fin l, (x₀ ^ q - a j).natAbs.factorization p) <
            ∑ _ : Fin l, k :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hl⟩⟩)
            fun j _ ↦ hterm_lt j
        _ = l * k := by simp
        _ = k * l := mul_comm l k
    omega

private lemma exists_add_pow_eq_add_mul_add_sq {q : ℕ} (hq : 2 ≤ q) (x h : ℤ) :
    ∃ R : ℤ, (x + h) ^ q = x ^ q + (q : ℤ) * x ^ (q - 1) * h + h ^ 2 * R := by
  have hq2_eq : q = q - 2 + 1 + 1 := by omega
  have htop : x ^ q * h ^ (q - q) * ↑(q.choose q) = x ^ q := by
    rw [Nat.sub_self, pow_zero, Nat.choose_self]
    ring
  have hmid :
      x ^ (q - 1) * h ^ (q - (q - 1)) * ↑(q.choose (q - 1)) =
        (q : ℤ) * x ^ (q - 1) * h := by
    rw [show q - (q - 1) = 1 by omega, pow_one, Nat.choose_symm (by omega), Nat.choose_one_right]
    ring
  have h1 : q - 2 + 1 = q - 1 := by omega
  have hsum :
      (x + h) ^ q =
        (∑ m ∈ Finset.range (q - 2 + 1), x ^ m * h ^ (q - m) * ↑(q.choose m)) +
          (q : ℤ) * x ^ (q - 1) * h + x ^ q := by
    rw [add_pow]
    conv_lhs =>
      rw [hq2_eq, Finset.sum_range_succ, Finset.sum_range_succ, ← hq2_eq]
      arg 2; rw [htop]
    conv_lhs =>
      arg 1; arg 2; rw [h1, hmid]
  rw [hsum]
  have hdvd :
      h ^ 2 ∣ ∑ m ∈ Finset.range (q - 2 + 1), x ^ m * h ^ (q - m) * ↑(q.choose m) := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    exact pow_dvd_pow h (by omega)
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨R, ?_⟩
  rw [hR]
  ring

private lemma exists_mul_cong_neg_of_not_dvd {p : ℕ} (hp : p.Prime) {c t : ℤ}
    (hc : ¬ ((p : ℤ) ∣ c)) :
    ∃ u : ℤ, (p : ℤ) ∣ t + c * u := by
  have : Fact p.Prime := ⟨hp⟩
  have hc0 : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let u : ℤ := ((-(t : ZMod p)) * (c : ZMod p)⁻¹).val
  refine ⟨u, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hu : (u : ZMod p) = -(t : ZMod p) * (c : ZMod p)⁻¹ := by
    dsimp only [u]
    exact_mod_cast ZMod.natCast_zmod_val (-(t : ZMod p) * (c : ZMod p)⁻¹)
  have hinv : (↑c : ZMod p) * (↑c : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hc0
  rw [hu, neg_mul, mul_neg, ← mul_assoc, mul_comm (↑c : ZMod p) (↑t : ZMod p), mul_assoc,
    hinv, mul_one, add_neg_cancel]

/-- **Coprime Hensel lifting for $X^q - a$** (Section 3.2, Cases 1 and 2): if $p$ and $q$ are
distinct primes, $p \nmid a$, and $a$ is a $q$-th power modulo $p$, then $a$ is a $q$-th power
modulo $p^b$ for every $b \in \mathbb{N}$. -/
theorem hensel_pow_sub_of_ne_prime {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q)
    {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) (hsol1 : ∃ x₀ : ℤ, (p : ℤ) ∣ x₀ ^ q - a) (b : ℕ) :
    ∃ x : ℤ, ((p : ℤ) ^ b) ∣ x ^ q - a := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · exact ⟨0, by simp⟩
  · suffices h : ∀ m : ℕ, ∃ x : ℤ, ((p : ℤ) ^ (m + 1)) ∣ x ^ q - a by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb_pos.ne'
      exact h m
    intro m
    induction m with
    | zero =>
      simpa using hsol1
    | succ m ih =>
      obtain ⟨x, t, hxt⟩ := ih
      have hx_ndvd : ¬ ((p : ℤ) ∣ x) := by
        intro hpx
        have hpxq : (p : ℤ) ∣ x ^ q := dvd_pow hpx hq.ne_zero
        have hpxqa : (p : ℤ) ∣ x ^ q - a := ⟨(p : ℤ) ^ m * t, by
          calc
            x ^ q - a = (p : ℤ) ^ (m + 1) * t := hxt
            _ = (p : ℤ) * ((p : ℤ) ^ m * t) := by rw [pow_succ']; ring⟩
        have hpa : (p : ℤ) ∣ a := by
          have hsub := dvd_sub hpxq hpxqa
          simpa using hsub
        exact ha hpa
      have hderiv_ndvd : ¬ ((p : ℤ) ∣ (q : ℤ) * x ^ (q - 1)) := by
        have hp_int : Prime (p : ℤ) := (Int.prime_iff_natAbs_prime).mpr (by simpa using hp)
        intro hdvd
        rcases hp_int.dvd_or_dvd hdvd with hpq_dvd | hxp_dvd
        · rw [Int.natCast_dvd] at hpq_dvd
          exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd)
        · exact hx_ndvd (hp_int.dvd_of_dvd_pow hxp_dvd)
      obtain ⟨u, s, hus⟩ := exists_mul_cong_neg_of_not_dvd hp hderiv_ndvd
      let h : ℤ := (p : ℤ) ^ (m + 1) * u
      obtain ⟨R, hbin⟩ := exists_add_pow_eq_add_mul_add_sq hq.two_le x h
      refine ⟨x + h, ?_⟩
      have hsq_dvd : ((p : ℤ) ^ (m + 1 + 1)) ∣ h ^ 2 := by
        dsimp only [h]
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
      obtain ⟨W, hW⟩ := hsq_dvd
      refine ⟨s + W * R, ?_⟩
      calc
        (x + h) ^ q - a =
            (x ^ q - a) + (q : ℤ) * x ^ (q - 1) * h + h ^ 2 * R := by
          rw [hbin]
          ring
        _ = (p : ℤ) ^ (m + 1) * (t + (q : ℤ) * x ^ (q - 1) * u) + h ^ 2 * R := by
          rw [hxt]
          dsimp only [h]
          ring
        _ = (p : ℤ) ^ (m + 1) * ((p : ℤ) * s) + ((p : ℤ) ^ (m + 1 + 1) * W) * R := by
          rw [hus, hW]
        _ = (p : ℤ) ^ (m + 1 + 1) * (s + W * R) := by
          rw [pow_succ (p : ℤ) (m + 1)]
          ring

/-- **Ramified Hensel lifting for $X^q - a$ at $p = q$** (Section 3.2, Case 3): if $q$ is an odd
prime, $a \in \mathbb{Z}$ is $q$-free, and $x_0^q \equiv a \pmod{q^q}$ is solvable, then
$x^q \equiv a \pmod{q^b}$ is solvable for every $b \in \mathbb{N}$. -/
theorem hensel_pow_sub_of_prime_pow_self {q : ℕ} (hq : q.Prime) (hq_odd : Odd q) {a : ℤ}
    (ha_pf : Int.IsPowerFree q a) (hsolq : ∃ x₀ : ℤ, ((q : ℤ) ^ q) ∣ x₀ ^ q - a) (b : ℕ) :
    ∃ x : ℤ, ((q : ℤ) ^ b) ∣ x ^ q - a := by
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    obtain ⟨m, hm⟩ := hq_odd
    omega
  suffices h : ∀ m : ℕ, ∃ x : ℤ, ¬ ((q : ℤ) ∣ x) ∧ ((q : ℤ) ^ (q + m)) ∣ x ^ q - a by
    obtain ⟨x, _, hx⟩ := h b
    exact ⟨x, dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hx⟩
  intro m
  induction m with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hsolq
    have hx₀_ndvd : ¬ ((q : ℤ) ∣ x₀) := by
      intro hqx
      have hqxq : (q : ℤ) ^ q ∣ x₀ ^ q := pow_dvd_pow_of_dvd hqx q
      have hqa : (q : ℤ) ^ q ∣ a := by
        have hsub := dvd_sub hqxq hx₀
        simpa using hsub
      exact (Int.isPowerFree_def q a).mp ha_pf q hq hqa
    exact ⟨x₀, hx₀_ndvd, by simpa using hx₀⟩
  | succ m ih =>
    obtain ⟨x, hx_ndvd, t, hxt⟩ := ih
    have hxpow_ndvd : ¬ ((q : ℤ) ∣ x ^ (q - 1)) := by
      have hq_int : Prime (q : ℤ) := (Int.prime_iff_natAbs_prime).mpr (by simpa using hq)
      intro hdvd
      exact hx_ndvd (hq_int.dvd_of_dvd_pow hdvd)
    obtain ⟨u, s, hus⟩ := exists_mul_cong_neg_of_not_dvd hq hxpow_ndvd
    let h : ℤ := (q : ℤ) ^ (q - 1 + m) * u
    obtain ⟨R, hbin⟩ := exists_add_pow_eq_add_mul_add_sq hq.two_le x h
    have hx'_ndvd : ¬ ((q : ℤ) ∣ x + h) := by
      intro hdvd
      have hh_dvd : (q : ℤ) ∣ h := by
        dsimp only [h]
        exact dvd_mul_of_dvd_left (dvd_pow_self (q : ℤ) (by omega)) _
      have hsub := dvd_sub hdvd hh_dvd
      rw [add_sub_cancel_right] at hsub
      exact hx_ndvd hsub
    have hsq_dvd : ((q : ℤ) ^ (q + (m + 1))) ∣ h ^ 2 := by
      dsimp only [h]
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (q : ℤ) (by omega)) _
    obtain ⟨W, hW⟩ := hsq_dvd
    have hlin : (q : ℤ) * x ^ (q - 1) * h = (q : ℤ) ^ (q + m) * (x ^ (q - 1) * u) := by
      dsimp only [h]
      have hexp : q + m = (q - 1 + m) + 1 := by omega
      calc
        (q : ℤ) * x ^ (q - 1) * ((q : ℤ) ^ (q - 1 + m) * u) =
            ((q : ℤ) ^ (q - 1 + m) * (q : ℤ)) * (x ^ (q - 1) * u) := by ring
        _ = (q : ℤ) ^ ((q - 1 + m) + 1) * (x ^ (q - 1) * u) := by rw [← pow_succ]
        _ = (q : ℤ) ^ (q + m) * (x ^ (q - 1) * u) := by rw [← hexp]
    refine ⟨x + h, hx'_ndvd, s + W * R, ?_⟩
    calc
      (x + h) ^ q - a =
          (x ^ q - a) + (q : ℤ) * x ^ (q - 1) * h + h ^ 2 * R := by
        rw [hbin]
        ring
      _ = (q : ℤ) ^ (q + m) * (t + x ^ (q - 1) * u) + h ^ 2 * R := by
        rw [hxt, hlin]
        ring
      _ = (q : ℤ) ^ (q + m) * ((q : ℤ) * s) + ((q : ℤ) ^ (q + (m + 1)) * W) * R := by
        rw [hus, hW]
      _ = (q : ℤ) ^ (q + (m + 1)) * (s + W * R) := by
        have hexp : q + (m + 1) = (q + m) + 1 := by omega
        rw [hexp, pow_succ (q : ℤ) (q + m)]
        ring

end Papers.arxiv_2408_05872

end
