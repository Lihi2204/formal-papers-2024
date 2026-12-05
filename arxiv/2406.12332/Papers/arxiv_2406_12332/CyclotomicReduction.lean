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
public import Papers.arxiv_2406_12332.Defs
public import Papers.arxiv_2406_12332.TaurasoIdentities

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Congruences and Reduction for $q$-Catalan Polynomial Sums

This module formalizes Section 2 (`\label{reduce}`, lines 142--194) of `arXiv:2406.12332v1`,
establishing Sagan's $q$-Lucas congruence modulo $\Phi_n(X)$, the $\Phi_n(X)$-congruence for
$\binom{n - 1}{k - 1}_X$, the $\Phi_n(X)^2$-congruence for $\binom{2n}{n + k}_X$, the $3 \mid n$
case of the Liu--Petrov central $q$-binomial congruence modulo $\Phi_n(X)^2$, the
denominator-cleared $\Phi_n(X)^2$-reduction of the sub-central $q$-binomial sum, and the
equivalence between the $\Phi_n(X)^2$-congruence for $\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X)$
and the primitive $n$-th root-of-unity rational sum identity when $3 \mid n$.

## Main declarations

- `Papers.arxiv_2406_12332.coeff_prod_one_add_C_pow_mul_X`: Cauchy $q$-binomial polynomial
  identity
  $\left(\prod_{j = 0}^{m - 1} (1 + q^j X)\right).\mathrm{coeff}\, k =
  q^{\binom{k}{2}} \binom{m}{k}_q$.
- `Papers.arxiv_2406_12332.cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom`,
  `Papers.arxiv_2406_12332.eval_cyclotomic_dvd_qBinom_sub_choose_mul_qBinom`: Sagan's $q$-Lucas
  congruence
  $\Phi_n(X) \mid \binom{a n + b}{c n + d}_X - \binom{a}{c} \binom{b}{d}_X$ for $0 < n$, $b < n$,
  $d < n$ over any commutative ring, and its evaluated form.
- `Papers.arxiv_2406_12332.cyclotomic_dvd_X_pow_choose_two_mul_polyQBinom_sub_neg_one_pow`:
  congruence
  $\Phi_n(X) \mid X^{\binom{k}{2}} \binom{n - 1}{k - 1}_X - (-1)^{k - 1}$ for $1 \le k \le n$.
- `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_one_sub_X_pow_mul_polyQBinom_central_shift`:
  congruence
  $\Phi_n(X)^2 \mid (1 - X^k) X^{\binom{k}{2}} \binom{2n}{n + k}_X - 2 (-1)^k (X^n - 1)$ for
  $1 \le k < n$.
- `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_sum_pow_mul_polyQBinom_central`,
  `Papers.arxiv_2406_12332.eval_cyclotomic_sq_dvd_sum_pow_mul_qBinom_central`: congruence
  $\Phi_n(X)^2 \mid \sum_{k = 0}^{n - 1} X^k \binom{2k}{k}_X$ when $0 < n$ and $3 \mid n$, and its
  evaluated form.
- `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_polyQCatalan_sum_iff`,
  `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_polyQCatalan_sum_iff_of_isPrimitiveRoot`,
  `Papers.arxiv_2406_12332.polyQCatalan_sum_congruence_of_primitiveRoot_id`,
  `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_three_mul_polyQCatalan_sum_of_primitiveRoot_id`:
  equivalence and
  reduction between the MacMahon $q$-Catalan sum congruence modulo $\Phi_n(X)^2$ (over
  $\mathbb{Q}[X]$ and in denominator-cleared $3$-multiplied form over $R[X]$) and the primitive
  $n$-th root-of-unity sum identity when $0 < n$ and $3 \mid n$.
- `Papers.arxiv_2406_12332.not_cyclotomic_dvd_subcentral_sum_without_top_term`: witness at $n = 3$
  showing that
  omitting the $k = n$ summand $(\frac{n - 1}{3}) X^{\mathrm{tauExpTwo}(n)}$ in the intermediate
  sub-central congruence display breaks divisibility by $\Phi_n(X)$.

## Source correspondence

- `main.tex` (`\label{reduce}`, lines 153--194, and
  `\label{mainC}` / `\label{mainT}` / `\label{main}`, lines 107--123):
  - `\label{LP}` (lines 154--157, specialized to $3 \mid n$ as used in line 193):
    `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_sum_pow_mul_polyQBinom_central`,
    `Papers.arxiv_2406_12332.eval_cyclotomic_sq_dvd_sum_pow_mul_qBinom_central`.
  - Sagan (1992), $q$-Lucas congruence (line 165):
    `Papers.arxiv_2406_12332.coeff_prod_one_add_C_pow_mul_X`,
    `Papers.arxiv_2406_12332.cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom`,
    `Papers.arxiv_2406_12332.eval_cyclotomic_dvd_qBinom_sub_choose_mul_qBinom`.
  - Congruence for $\binom{n - 1}{k - 1}_q$ modulo $\Phi_n(q)$ (lines 167--172):
    `Papers.arxiv_2406_12332.cyclotomic_dvd_X_pow_choose_two_mul_polyQBinom_sub_neg_one_pow`.
  - Congruence for $\binom{2n}{n + k}_q$ modulo $\Phi_n(q)^2$ (lines 174--179):
    `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_one_sub_X_pow_mul_polyQBinom_central_shift`.
  - Equivalence and reduction between `\label{mainC}` and `\label{mainT}` / `\label{main}` via the
    sub-central sum congruence (lines 180--194):
    `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_polyQCatalan_sum_iff`,
    `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_polyQCatalan_sum_iff_of_isPrimitiveRoot`,
    `Papers.arxiv_2406_12332.polyQCatalan_sum_congruence_of_primitiveRoot_id`,
    `Papers.arxiv_2406_12332.cyclotomic_sq_dvd_three_mul_polyQCatalan_sum_of_primitiveRoot_id`.

## Formalization Notes

In `arXiv:2406.12332v1` (`main.tex`, Section 2, unnumbered display on
lines 182--191), the summation range of Tauraso's sub-central identity from line 161
($\sum_{k = 1}^n$) is written as $\sum_{k = 0}^{n - 1}$ on line 183 and $\sum_{k = 1}^{n - 1}$ on
line 185, omitting the $k = n$ summand $(\frac{n - 1}{3}) q^{\mathrm{tauExpTwo}(n)}$ (which equals
$-q^{n(2n + 1)/3}$ when $3 \mid n$). That $k = n$ summand is tacitly restored in line 193 when
combining with `\label{LP}` to obtain the $+q^{n(2n + 1)/3}$ term in `\label{mainC}` (line 110). We
retain the $k = n$ summand explicitly in the sub-central reduction and record the $n = 3$ witness
`Papers.arxiv_2406_12332.not_cyclotomic_dvd_subcentral_sum_without_top_term`.
-/

@[expose] public section

namespace Papers.arxiv_2406_12332

open QAnalogue

section CyclotomicDivisibilityHelpers
open scoped Polynomial

private lemma cyclotomic_rat_dvd_iff_aeval_eq_zero {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (P : ℚ[X]) :
    Polynomial.cyclotomic n ℚ ∣ P ↔ Polynomial.aeval ζ P = 0 := by
  rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hn, minpoly.dvd_iff]

private lemma aeval_map_intCast_rat (ζ : ℂ) (P : ℤ[X]) :
    Polynomial.aeval ζ (P.map (Int.castRingHom ℚ)) = Polynomial.aeval ζ P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

private lemma cyclotomic_int_dvd_of_aeval_eq_zero {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {P : ℤ[X]} (hP : Polynomial.aeval ζ P = 0) :
    Polynomial.cyclotomic n ℤ ∣ P := by
  refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ P
    (Polynomial.cyclotomic.isPrimitive n ℤ)).2 ?_
  rw [Polynomial.map_cyclotomic_int, cyclotomic_rat_dvd_iff_aeval_eq_zero hn hζ,
    aeval_map_intCast_rat]
  exact hP

private lemma cyclotomic_sq_int_dvd_of_map_rat_dvd (n : ℕ) {P : ℤ[X]}
    (hP : (Polynomial.cyclotomic n ℚ) ^ 2 ∣ P.map (Int.castRingHom ℚ)) :
    (Polynomial.cyclotomic n ℤ) ^ 2 ∣ P := by
  refine (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ P
    ((Polynomial.cyclotomic.monic n ℤ).pow 2).isPrimitive).2 ?_
  simpa [Polynomial.map_pow, Polynomial.map_cyclotomic_int] using hP

private lemma isCoprime_cyclotomic_rat_of_aeval_ne_zero {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) {D : ℚ[X]} (hD : Polynomial.aeval ζ D ≠ 0) :
    IsCoprime (Polynomial.cyclotomic n ℚ) D := by
  rw [(Polynomial.cyclotomic.irreducible_rat hn).coprime_iff_not_dvd,
    cyclotomic_rat_dvd_iff_aeval_eq_zero hn hζ]
  exact hD

private lemma cyclotomic_sq_rat_dvd_X_pow_sub_one_mul_iff {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (H : ℚ[X]) :
    (Polynomial.cyclotomic n ℚ) ^ 2 ∣ (Polynomial.X ^ n - 1) * H ↔
      Polynomial.aeval ζ H = 0 := by
  constructor
  · intro hdvd
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩
    have hfac : (Polynomial.X ^ n - 1 : ℚ[X]) =
        Polynomial.cyclotomic n ℚ *
          ∏ d ∈ n.divisors.erase n, Polynomial.cyclotomic d ℚ := by
      rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ,
        ← Finset.mul_prod_erase n.divisors (fun d ↦ Polynomial.cyclotomic d ℚ) hmem]
    rw [pow_two, hfac, mul_assoc] at hdvd
    have hdvd' : Polynomial.cyclotomic n ℚ ∣
        (∏ d ∈ n.divisors.erase n, Polynomial.cyclotomic d ℚ) * H :=
      (mul_dvd_mul_iff_left (Polynomial.cyclotomic_ne_zero n ℚ)).mp hdvd
    have hcop : IsCoprime (Polynomial.cyclotomic n ℚ)
        (∏ d ∈ n.divisors.erase n, Polynomial.cyclotomic d ℚ) :=
      IsCoprime.prod_right fun d hd ↦
        Polynomial.cyclotomic.isCoprime_rat (Finset.mem_erase.mp hd).1.symm
    exact (cyclotomic_rat_dvd_iff_aeval_eq_zero hn hζ H).mp (hcop.dvd_of_dvd_mul_left hdvd')
  · intro hH
    rw [pow_two]
    exact mul_dvd_mul (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
      ((cyclotomic_rat_dvd_iff_aeval_eq_zero hn hζ H).mpr hH)

end CyclotomicDivisibilityHelpers

section QLucasCongruence
open scoped Polynomial

/-- Cauchy's $q$-binomial coefficient identity in $A[X]$ over any commutative ring `A`: for every
$q \in A$ and $m, k \in \mathbb{N}$, the degree-$k$ coefficient of
$\prod_{j = 0}^{m - 1} (1 + q^j X)$ equals $q^{\binom{k}{2}} \binom{m}{k}_q$. -/
theorem coeff_prod_one_add_C_pow_mul_X {A : Type*} [CommRing A] (q : A) (m k : ℕ) :
    (∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ j) * Polynomial.X : A[X])).coeff k =
      q ^ (k.choose 2) * qBinom q m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ r => simp [Polynomial.coeff_one]
  | succ m ih =>
    rw [Finset.prod_range_succ]
    cases k with
    | zero =>
      rw [mul_add, mul_one, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_zero,
        add_zero, ih 0]
      simp
    | succ r =>
      have hcoeff :
          ((∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ j) * Polynomial.X)) *
              (1 + Polynomial.C (q ^ m) * Polynomial.X)).coeff (r + 1) =
            (∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ j) * Polynomial.X)).coeff (r + 1) +
              q ^ m *
                (∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ j) * Polynomial.X)).coeff r := by
        rw [mul_add, mul_one, Polynomial.coeff_add,
          show (∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ j) * Polynomial.X)) *
              (Polynomial.C (q ^ m) * Polynomial.X) =
            Polynomial.C (q ^ m) *
              ((∏ j ∈ Finset.range m, (1 + Polynomial.C (q ^ j) * Polynomial.X)) *
                Polynomial.X) by ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
      rw [hcoeff, ih (r + 1), ih r]
      rcases lt_or_ge m r with hlt | hge
      · rw [qBinom_eq_zero_of_lt q (by omega : m < r + 1),
          qBinom_eq_zero_of_lt q hlt,
          qBinom_eq_zero_of_lt q (by omega : m + 1 < r + 1)]
        ring
      · have hch : m + r.choose 2 = (r + 1).choose 2 + (m - r) := by
          rw [Nat.choose_succ_succ r 1, Nat.choose_one_right,
            show r.choose (Nat.succ 1) = r.choose 2 from rfl]
          omega
        rw [qBinom_succ_succ', mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, hch,
          add_comm ((r + 1).choose 2) (m - r)]

private lemma qInt_ne_zero_of_isPrimitiveRoot {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : qInt ζ k ≠ 0 := by
  intro h0
  have h1 : 1 - ζ ^ k = 0 := by
    rw [← one_sub_mul_qInt, h0, mul_zero]
  exact hζ.pow_ne_one_of_pos_of_lt hk0.ne' hkn (sub_eq_zero.mp h1).symm

private lemma qFactorial_ne_zero_of_isPrimitiveRoot {n k : ℕ} (hkn : k < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : qFactorial ζ k ≠ 0 := by
  rw [qFactorial_eq_prod_Icc]
  refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
  exact qInt_ne_zero_of_isPrimitiveRoot hi1 (lt_of_le_of_lt hik hkn) hζ

private lemma qBinom_eq_zero_of_isPrimitiveRoot {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : qBinom ζ n k = 0 := by
  have hmul := qBinom_mul_qFactorial ζ hkn.le
  have hfn : qFactorial ζ n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [qFactorial_succ]
    have h1ζ : 1 - ζ ≠ 0 := by
      intro h0
      exact hζ.pow_ne_one_of_pos_of_lt (by omega : 1 ≠ 0) (by omega : 1 < m + 1)
        (by simpa using (sub_eq_zero.mp h0).symm)
    have hqn : qInt ζ (m + 1) = 0 := by
      have hprod : (1 - ζ) * qInt ζ (m + 1) = 0 := by
        rw [one_sub_mul_qInt, hζ.pow_eq_one, sub_self]
      exact (mul_eq_zero.mp hprod).resolve_left h1ζ
    rw [hqn, mul_zero]
  rw [hfn] at hmul
  have hfk : qFactorial ζ k ≠ 0 := qFactorial_ne_zero_of_isPrimitiveRoot hkn hζ
  have hfnk : qFactorial ζ (n - k) ≠ 0 :=
    qFactorial_ne_zero_of_isPrimitiveRoot (by omega : n - k < n) hζ
  exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hfk hfnk)

private lemma pow_choose_two_mul_qBinom_pred_of_isPrimitiveRoot {n m : ℕ} (hmn : m < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ζ ^ ((m + 1).choose 2) * qBinom ζ (n - 1) m = (-1 : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_lt hmn
    have hrec := qBinom_succ_succ ζ (n - 1) m
    rw [show n - 1 + 1 = n by omega,
      qBinom_eq_zero_of_isPrimitiveRoot (Nat.succ_pos m) hmn hζ] at hrec
    have hstep : ζ ^ (m + 1) * qBinom ζ (n - 1) (m + 1) = -qBinom ζ (n - 1) m :=
      eq_neg_of_add_eq_zero_left hrec.symm
    have hch : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc
      ζ ^ ((m + 2).choose 2) * qBinom ζ (n - 1) (m + 1)
        = ζ ^ ((m + 1).choose 2) * (ζ ^ (m + 1) * qBinom ζ (n - 1) (m + 1)) := by
            rw [hch, pow_add, mul_assoc]
      _ = -(ζ ^ ((m + 1).choose 2) * qBinom ζ (n - 1) m) := by rw [hstep]; ring
      _ = (-1 : ℂ) ^ (m + 1) := by rw [ih hm_lt, pow_succ]; ring

private lemma pow_choose_two_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : ζ ^ (n.choose 2) = (-1 : ℂ) ^ (n + 1) := by
  have h := pow_choose_two_mul_qBinom_pred_of_isPrimitiveRoot (Nat.sub_lt hn Nat.one_pos) hζ
  rw [show n - 1 + 1 = n by omega, qBinom_self, mul_one] at h
  rw [h, show n + 1 = (n - 1) + 2 by omega, pow_add]
  ring

private lemma prod_one_add_C_pow_mul_X_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    ∏ j ∈ Finset.range n, (1 + Polynomial.C (ζ ^ j) * Polynomial.X : ℂ[X]) =
      1 - (-Polynomial.X) ^ n := by
  have hrhs : (1 - (-Polynomial.X : ℂ[X]) ^ n) =
      1 + Polynomial.C ((-1 : ℂ) ^ (n + 1)) * Polynomial.X ^ n := by
    have hc : (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) := by simp
    rw [neg_eq_neg_one_mul, mul_pow, hc, ← Polynomial.C_pow, pow_succ (-1 : ℂ) n, mul_neg, mul_one,
      Polynomial.C_neg]
    ring
  rw [hrhs]
  ext k
  rw [coeff_prod_one_add_C_pow_mul_X, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hn.ne]
  · rcases lt_trichotomy k n with hlt | rfl | hgt
    · simp [hk0, hlt.ne, qBinom_eq_zero_of_isPrimitiveRoot (Nat.pos_of_ne_zero hk0) hlt hζ]
    · simp [hk0, pow_choose_two_of_isPrimitiveRoot hn hζ]
    · simp [hk0, hgt.ne', qBinom_eq_zero_of_lt ζ hgt]

private lemma prod_range_mul_add_one_add_C_pow_mul_X {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a b : ℕ) :
    ∏ j ∈ Finset.range (a * n + b), (1 + Polynomial.C (ζ ^ j) * Polynomial.X : ℂ[X]) =
      (1 - (-Polynomial.X) ^ n) ^ a *
        ∏ j ∈ Finset.range b, (1 + Polynomial.C (ζ ^ j) * Polynomial.X : ℂ[X]) := by
  have hmul :
      ∏ j ∈ Finset.range (a * n), (1 + Polynomial.C (ζ ^ j) * Polynomial.X : ℂ[X]) =
        (1 - (-Polynomial.X) ^ n) ^ a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, Finset.prod_range_add, ih, pow_succ]
      congr 1
      calc
        ∏ x ∈ Finset.range n, (1 + Polynomial.C (ζ ^ (a * n + x)) * Polynomial.X : ℂ[X])
          = ∏ x ∈ Finset.range n, (1 + Polynomial.C (ζ ^ x) * Polynomial.X : ℂ[X]) := by
              refine Finset.prod_congr rfl fun x _ ↦ ?_
              rw [pow_add, mul_comm a n, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        _ = 1 - (-Polynomial.X) ^ n := prod_one_add_C_pow_mul_X_of_isPrimitiveRoot hn hζ
  rw [Finset.prod_range_add, hmul]
  congr 1
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [pow_add, mul_comm a n, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

private lemma choose_two_add (x y : ℕ) :
    (x + y).choose 2 = x.choose 2 + y.choose 2 + x * y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← add_assoc, Nat.choose_succ_succ (x + y) 1, Nat.choose_one_right, ih,
      Nat.choose_succ_succ y 1, Nat.choose_one_right]
    ring

private lemma choose_two_mul (c n : ℕ) :
    (c * n).choose 2 = c * n.choose 2 + c.choose 2 * n ^ 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, choose_two_add, ih, Nat.choose_succ_succ c 1, Nat.choose_one_right]
    ring

private lemma pow_choose_two_mul_add_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (c d : ℕ) :
    ζ ^ ((c * n + d).choose 2) = (-1 : ℂ) ^ (c * (n + 1)) * ζ ^ (d.choose 2) := by
  have hexp : (c * n + d).choose 2 =
      c * n.choose 2 + d.choose 2 + n * (c.choose 2 * n + c * d) := by
    rw [choose_two_add, choose_two_mul]
    ring
  rw [hexp, pow_add, pow_add, mul_comm c (n.choose 2), pow_mul,
    pow_choose_two_of_isPrimitiveRoot hn hζ, ← pow_mul, mul_comm (n + 1) c,
    pow_mul ζ n, hζ.pow_eq_one, one_pow, mul_one]

private lemma qBinom_eq_choose_mul_qBinom_of_isPrimitiveRoot {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (a : ℕ) {b : ℕ} (hb : b < n) (c : ℕ) {d : ℕ} (hd : d < n) :
    qBinom ζ (a * n + b) (c * n + d) = (a.choose c : ℂ) * qBinom ζ b d := by
  let Q : ℂ[X] := ∏ j ∈ Finset.range b, (1 + Polynomial.C (ζ ^ j) * Polynomial.X)
  set s : ℂ := (-1 : ℂ) ^ (n + 1)
  have h1 : (1 - (-Polynomial.X : ℂ[X]) ^ n) = Polynomial.C s * Polynomial.X ^ n + 1 := by
    have hc : (-1 : ℂ[X]) = Polynomial.C (-1 : ℂ) := by simp
    rw [neg_eq_neg_one_mul, mul_pow, hc, ← Polynomial.C_pow, show s = (-1 : ℂ) ^ n * (-1) by
      dsimp [s]; rw [pow_succ], mul_neg, mul_one, Polynomial.C_neg]
    ring
  have hpow : (1 - (-Polynomial.X : ℂ[X]) ^ n) ^ a =
      ∑ i ∈ Finset.range (a + 1),
        Polynomial.C ((a.choose i : ℂ) * s ^ i) * Polynomial.X ^ (i * n) := by
    rw [h1, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, ← Polynomial.C_pow, ← pow_mul Polynomial.X n i, mul_comm n i,
      ← Polynomial.C_eq_natCast, Polynomial.C_mul]
    ring
  have hprod := congr_arg (fun P : ℂ[X] ↦ P.coeff (c * n + d))
    (prod_range_mul_add_one_add_C_pow_mul_X hn hζ a b)
  rw [coeff_prod_one_add_C_pow_mul_X, hpow, Finset.sum_mul, Polynomial.finsetSum_coeff] at hprod
  have hsum :
      (∑ i ∈ Finset.range (a + 1),
          (Polynomial.C ((a.choose i : ℂ) * s ^ i) * Polynomial.X ^ (i * n) * Q).coeff
            (c * n + d)) =
        (a.choose c : ℂ) * s ^ c * Q.coeff d := by
    have hterm : ∀ i ∈ Finset.range (a + 1),
        (Polynomial.C ((a.choose i : ℂ) * s ^ i) * Polynomial.X ^ (i * n) * Q).coeff
            (c * n + d) =
          if i = c then (a.choose c : ℂ) * s ^ c * Q.coeff d else 0 := by
      intro i _
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      rcases lt_trichotomy i c with hlt | rfl | hgt
      · have hle : i * n ≤ c * n + d := by nlinarith
        have hgt_b : b < c * n + d - i * n := by
          have hdiff : (c - i) * n ≤ c * n - i * n := by rw [Nat.sub_mul]
          have h1n : 1 * n ≤ (c - i) * n := Nat.mul_le_mul_right n (by omega)
          omega
        simp only [hle, hlt.ne, ↓reduceIte]
        dsimp [Q]
        rw [coeff_prod_one_add_C_pow_mul_X, qBinom_eq_zero_of_lt ζ hgt_b, mul_zero, mul_zero]
      · have hle : i * n ≤ i * n + d := Nat.le_add_right _ _
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left]
      · have hnotle : ¬ i * n ≤ c * n + d := by
          have h1n : (c + 1) * n ≤ i * n := Nat.mul_le_mul_right n hgt
          nlinarith
        simp only [hnotle, hgt.ne', ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have hac : a < c := by simp only [Finset.mem_range, not_lt] at hmem; omega
      rw [Nat.choose_eq_zero_of_lt hac, Nat.cast_zero, zero_mul, zero_mul]
  rw [hsum] at hprod
  dsimp [Q, s] at hprod
  rw [coeff_prod_one_add_C_pow_mul_X, pow_choose_two_mul_add_of_isPrimitiveRoot hn hζ c d,
    ← pow_mul, mul_comm (n + 1) c] at hprod
  have hunit : (-1 : ℂ) ^ (c * (n + 1)) * ζ ^ (d.choose 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (hζ.ne_zero hn.ne'))
  refine mul_left_cancel₀ hunit ?_
  calc
    ((-1 : ℂ) ^ (c * (n + 1)) * ζ ^ (d.choose 2)) * qBinom ζ (a * n + b) (c * n + d)
      = (a.choose c : ℂ) * (-1 : ℂ) ^ (c * (n + 1)) * (ζ ^ (d.choose 2) * qBinom ζ b d) := hprod
    _ = ((-1 : ℂ) ^ (c * (n + 1)) * ζ ^ (d.choose 2)) * ((a.choose c : ℂ) * qBinom ζ b d) := by
        ring

/-- Sagan's $q$-Lucas congruence in $R[X]$ over any commutative ring `R`: for $0 < n$,
$a, b, c, d \in \mathbb{N}$ with $b < n$ and $d < n$, the $n$-th cyclotomic polynomial
$\Phi_n(X)$ divides $\binom{a n + b}{c n + d}_X - \binom{a}{c} \binom{b}{d}_X$. -/
theorem cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom {R : Type*} [CommRing R] {n : ℕ}
    (hn : 0 < n) (a : ℕ) {b : ℕ} (hb : b < n) (c : ℕ) {d : ℕ} (hd : d < n) :
    Polynomial.cyclotomic n R ∣
      polyQBinom R (a * n + b) (c * n + d) - (a.choose c : R[X]) * polyQBinom R b d := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hint : Polynomial.cyclotomic n ℤ ∣
      polyQBinom ℤ (a * n + b) (c * n + d) - (a.choose c : ℤ[X]) * polyQBinom ℤ b d := by
    refine cyclotomic_int_dvd_of_aeval_eq_zero hn hζ ?_
    simp [qBinom_eq_choose_mul_qBinom_of_isPrimitiveRoot hn hζ a hb c hd]
  have hmap := Polynomial.map_dvd (Int.castRingHom R) hint
  simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast,
    Polynomial.map_cyclotomic_int] using hmap

/-- Evaluated $q$-Lucas congruence over any commutative ring `R`: for $q \in R$, $0 < n$, and
$b, d < n$, $\Phi_n(q)$ divides $\binom{a n + b}{c n + d}_q - \binom{a}{c} \binom{b}{d}_q$. -/
theorem eval_cyclotomic_dvd_qBinom_sub_choose_mul_qBinom {R : Type*} [CommRing R] (q : R) {n : ℕ}
    (hn : 0 < n) (a : ℕ) {b : ℕ} (hb : b < n) (c : ℕ) {d : ℕ} (hd : d < n) :
    (Polynomial.cyclotomic n R).eval q ∣
      qBinom q (a * n + b) (c * n + d) - (a.choose c : R) * qBinom q b d := by
  obtain ⟨P, hP⟩ := cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom (R := R) hn a hb c hd
  refine ⟨P.eval q, ?_⟩
  have heval := congr_arg (Polynomial.eval q) hP
  simpa [Polynomial.eval_sub, Polynomial.eval_mul] using heval

end QLucasCongruence

section ShiftedCentralCongruences
open scoped Polynomial

/-- Over any commutative ring `R`, for $1 \le k \le n$, the $n$-th cyclotomic polynomial
$\Phi_n(X)$ divides $X^{\binom{k}{2}} \binom{n - 1}{k - 1}_X - (-1)^{k - 1}$ in $R[X]$. -/
theorem cyclotomic_dvd_X_pow_choose_two_mul_polyQBinom_sub_neg_one_pow {R : Type*} [CommRing R]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Polynomial.cyclotomic n R ∣
      Polynomial.X ^ (k.choose 2) * polyQBinom R (n - 1) (k - 1) - (-1 : R[X]) ^ (k - 1) := by
  have hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans hk1 hkn)
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have hint : Polynomial.cyclotomic n ℤ ∣
      Polynomial.X ^ (k.choose 2) * polyQBinom ℤ (n - 1) (k - 1) - (-1 : ℤ[X]) ^ (k - 1) := by
    refine cyclotomic_int_dvd_of_aeval_eq_zero hn hζ ?_
    have heval := pow_choose_two_mul_qBinom_pred_of_isPrimitiveRoot (m := k - 1)
      (by omega : k - 1 < n) hζ
    rw [show k - 1 + 1 = k by omega] at heval
    simp [heval]
  have hmap := Polynomial.map_dvd (Int.castRingHom R) hint
  simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_cyclotomic_int] using hmap

/-- Denominator-cleared $\Phi_n(X)^2$-congruence for shifted central $q$-binomials over any
commutative ring `R`: for $1 \le k < n$,
$\Phi_n(X)^2 \mid (1 - X^k) X^{\binom{k}{2}} \binom{2n}{n + k}_X - 2 (-1)^k (X^n - 1)$ in
$R[X]$. -/
theorem cyclotomic_sq_dvd_one_sub_X_pow_mul_polyQBinom_central_shift {R : Type*} [CommRing R]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (Polynomial.cyclotomic n R) ^ 2 ∣
      (1 - Polynomial.X ^ k) * Polynomial.X ^ (k.choose 2) * polyQBinom R (2 * n) (n + k) -
        2 * (-1 : R[X]) ^ k * (Polynomial.X ^ n - 1) := by
  have hn : 0 < n := by omega
  have habs : (1 - Polynomial.X ^ (n + k) : R[X]) * polyQBinom R (2 * n) (n + k) =
      (1 - Polynomial.X ^ (2 * n)) * polyQBinom R (2 * n - 1) (n + k - 1) := by
    have hq := qBinom_succ_mul_qInt (Polynomial.X : R[X]) (2 * n - 1) (n + k - 1)
    rw [show 2 * n - 1 + 1 = 2 * n by omega, show n + k - 1 + 1 = n + k by omega,
      ← polyQBinom_def, ← polyQBinom_def] at hq
    calc
      (1 - Polynomial.X ^ (n + k) : R[X]) * polyQBinom R (2 * n) (n + k)
        = (1 - Polynomial.X) * (polyQBinom R (2 * n) (n + k) *
            qInt (Polynomial.X : R[X]) (n + k)) := by
            rw [← one_sub_mul_qInt (Polynomial.X : R[X]) (n + k)]
            ring
      _ = (1 - Polynomial.X) * (qInt (Polynomial.X : R[X]) (2 * n) *
            polyQBinom R (2 * n - 1) (n + k - 1)) := by rw [hq]
      _ = (1 - Polynomial.X ^ (2 * n)) * polyQBinom R (2 * n - 1) (n + k - 1) := by
            rw [← mul_assoc, one_sub_mul_qInt]
  have hsplit :
      (1 - Polynomial.X ^ k) * Polynomial.X ^ (k.choose 2) * polyQBinom R (2 * n) (n + k) -
        2 * (-1 : R[X]) ^ k * (Polynomial.X ^ n - 1) =
      Polynomial.X ^ (k + k.choose 2) * (Polynomial.X ^ n - 1) * polyQBinom R (2 * n) (n + k) -
        (Polynomial.X ^ n - 1) *
          (Polynomial.X ^ (k.choose 2) * (Polynomial.X ^ n + 1) *
              polyQBinom R (2 * n - 1) (n + k - 1) -
            2 * (-1 : R[X]) ^ (k - 1)) := by
    have h1 : (1 - Polynomial.X ^ k : R[X]) =
        (1 - Polynomial.X ^ (n + k)) + Polynomial.X ^ k * (Polynomial.X ^ n - 1) := by
      rw [pow_add]
      ring
    have h2 : (1 - Polynomial.X ^ (2 * n) : R[X]) =
        -(Polynomial.X ^ n - 1) * (Polynomial.X ^ n + 1) := by
      rw [show 2 * n = n + n by omega, pow_add]
      ring
    have hsign : (-1 : R[X]) ^ k = -((-1 : R[X]) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    calc
      (1 - Polynomial.X ^ k) * Polynomial.X ^ (k.choose 2) * polyQBinom R (2 * n) (n + k) -
          2 * (-1 : R[X]) ^ k * (Polynomial.X ^ n - 1)
        = Polynomial.X ^ (k.choose 2) *
            ((1 - Polynomial.X ^ (n + k)) * polyQBinom R (2 * n) (n + k)) +
            Polynomial.X ^ k * Polynomial.X ^ (k.choose 2) * (Polynomial.X ^ n - 1) *
              polyQBinom R (2 * n) (n + k) -
            2 * (-1 : R[X]) ^ k * (Polynomial.X ^ n - 1) := by
            rw [h1]
            ring
      _ = Polynomial.X ^ (k + k.choose 2) * (Polynomial.X ^ n - 1) *
              polyQBinom R (2 * n) (n + k) -
            (Polynomial.X ^ n - 1) *
              (Polynomial.X ^ (k.choose 2) * (Polynomial.X ^ n + 1) *
                  polyQBinom R (2 * n - 1) (n + k - 1) -
                2 * (-1 : R[X]) ^ (k - 1)) := by
            rw [habs, h2, ← pow_add Polynomial.X k (k.choose 2), hsign]
            ring
  rw [hsplit]
  refine dvd_sub ?_ ?_
  · have hdvd1 : Polynomial.cyclotomic n R ∣ Polynomial.X ^ n - 1 :=
      Polynomial.cyclotomic.dvd_X_pow_sub_one n R
    have hdvd2 : Polynomial.cyclotomic n R ∣ polyQBinom R (2 * n) (n + k) := by
      have hsag := cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom (R := R) hn 2
        (b := 0) hn 1 (d := k) hkn
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simpa using hsag
    rw [pow_two]
    have hprod := mul_dvd_mul hdvd1 hdvd2
    exact dvd_trans hprod ⟨Polynomial.X ^ (k + k.choose 2), by ring⟩
  · rw [pow_two]
    refine mul_dvd_mul (Polynomial.cyclotomic.dvd_X_pow_sub_one n R) ?_
    have hsag := cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom (R := R) hn 1
      (b := n - 1) (by omega) 1 (d := k - 1) (by omega)
    rw [show 1 * n + (n - 1) = 2 * n - 1 by omega, show 1 * n + (k - 1) = n + k - 1 by omega,
      Nat.choose_self, Nat.cast_one, one_mul] at hsag
    have hpred := cyclotomic_dvd_X_pow_choose_two_mul_polyQBinom_sub_neg_one_pow (R := R)
      hk1 hkn.le
    have hdecomp :
        Polynomial.X ^ (k.choose 2) * (Polynomial.X ^ n + 1) *
            polyQBinom R (2 * n - 1) (n + k - 1) -
          2 * (-1 : R[X]) ^ (k - 1) =
        Polynomial.X ^ (k.choose 2) * polyQBinom R (2 * n - 1) (n + k - 1) *
            (Polynomial.X ^ n - 1) +
          2 * Polynomial.X ^ (k.choose 2) *
            (polyQBinom R (2 * n - 1) (n + k - 1) - polyQBinom R (n - 1) (k - 1)) +
          2 * (Polynomial.X ^ (k.choose 2) * polyQBinom R (n - 1) (k - 1) -
            (-1 : R[X]) ^ (k - 1)) := by
      ring
    rw [hdecomp]
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact dvd_mul_of_dvd_right (Polynomial.cyclotomic.dvd_X_pow_sub_one n R) _
    · exact dvd_mul_of_dvd_right hsag _
    · exact dvd_mul_of_dvd_right hpred 2

end ShiftedCentralCongruences

section CentralSumCongruence
open scoped Polynomial

private lemma two_mul_choose_two (x : ℕ) : 2 * x.choose 2 = x * (x - 1) := by
  induction x with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ (r + 1) 1, Nat.choose_one_right,
        show (r + 1).choose (Nat.succ 1) = (r + 1).choose 2 from rfl, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma two_mul_choose_two_int (x : ℕ) :
    2 * (x.choose 2 : ℤ) = (x : ℤ) * ((x : ℤ) - 1) := by
  cases x with
  | zero => simp
  | succ d =>
    have h := congr_arg (Nat.cast (R := ℤ)) (two_mul_choose_two (d + 1))
    push_cast at h
    simpa using h

private lemma choose_two_le_tauExpOne {k : ℕ} (h : legendreSym 3 (k : ℤ) ≠ 0) :
    k.choose 2 ≤ tauExpOne k := by
  have hmod : k % 3 = 1 ∨ k % 3 = 2 := by
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2
    · exfalso
      apply h
      obtain ⟨m, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
      push_cast
      exact legendreSym_three_three_mul m
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hmod with h1 | h2
  · have hk : k = 3 * (k / 3) + 1 := by omega
    set m := k / 3
    rw [hk, tauExpOne_three_mul_add_one]
    have hch := two_mul_choose_two (3 * m + 1)
    rw [Nat.add_sub_cancel] at hch
    have hle2 : 2 * (3 * m + 1).choose 2 ≤ 2 * (6 * m ^ 2 + 3 * m) := by nlinarith
    omega
  · have hk : k = 3 * (k / 3) + 2 := by omega
    set m := k / 3
    rw [hk, tauExpOne_three_mul_add_two]
    have hch := two_mul_choose_two (3 * m + 2)
    rw [show 3 * m + 2 - 1 = 3 * m + 1 by omega] at hch
    have hle2 : 2 * (3 * m + 2).choose 2 ≤ 2 * (6 * m ^ 2 + 9 * m + 3) := by nlinarith
    omega

private lemma tauExpOne_reflect_exponent {n k : ℕ} (hn3 : 3 ∣ n) (hk1 : 1 ≤ k) (hkn : k < n)
    (hleg : legendreSym 3 (k : ℤ) ≠ 0) :
    ∃ qm : ℕ,
      (tauExpOne (n - k) - (n - k).choose 2 + k) + n.choose 2 =
        (tauExpOne k - k.choose 2) + n * qm := by
  have hn_int : (3 : ℤ) ∣ (n : ℤ) := by exact_mod_cast hn3
  have hleg_nk_eq : legendreSym 3 ((n - k : ℕ) : ℤ) = -legendreSym 3 (k : ℤ) := by
    rw [Nat.cast_sub hkn.le]
    exact legendreSym_three_sub_of_dvd hn_int
  have hleg_nk : legendreSym 3 ((n - k : ℕ) : ℤ) ≠ 0 := by
    rw [hleg_nk_eq, neg_ne_zero]
    exact hleg
  have hle_k : k.choose 2 ≤ tauExpOne k := choose_two_le_tauExpOne hleg
  have hle_nk : (n - k).choose 2 ≤ tauExpOne (n - k) := choose_two_le_tauExpOne hleg_nk
  set ε : ℤ := legendreSym 3 (k : ℤ)
  have hε_cases : ε = 1 ∨ ε = -1 := by
    rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2
    · exfalso
      apply hleg
      obtain ⟨m, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
      dsimp [ε]
      simp
    · left
      have hk_eq : (k : ℤ) = 3 * ((k / 3 : ℕ) : ℤ) + 1 := by omega
      dsimp [ε]
      rw [hk_eq, legendreSym_three_three_mul_add_one]
    · right
      have hk_eq : (k : ℤ) = 3 * ((k / 3 : ℕ) : ℤ) + 2 := by omega
      dsimp [ε]
      rw [hk_eq, legendreSym_three_three_mul_add_two]
  have hdvd3 : (3 : ℤ) ∣ 2 * (n : ℤ) - (k : ℤ) + ε := by
    obtain ⟨m, rfl⟩ := hn3
    rcases hε_cases with hε1 | hε2
    · have hk1' : k % 3 = 1 := by
        by_contra hc
        rcases (show k % 3 = 0 ∨ k % 3 = 2 by omega) with h0 | h2
        · obtain ⟨r, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
          have : ε = 0 := by dsimp [ε]; simp
          omega
        · have hk_eq : (k : ℤ) = 3 * ((k / 3 : ℕ) : ℤ) + 2 := by omega
          have : ε = -1 := by dsimp [ε]; rw [hk_eq, legendreSym_three_three_mul_add_two]
          omega
      omega
    · have hk2' : k % 3 = 2 := by
        by_contra hc
        rcases (show k % 3 = 0 ∨ k % 3 = 1 by omega) with h0 | h1
        · obtain ⟨r, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
          have : ε = 0 := by dsimp [ε]; simp
          omega
        · have hk_eq : (k : ℤ) = 3 * ((k / 3 : ℕ) : ℤ) + 1 := by omega
          have : ε = 1 := by dsimp [ε]; rw [hk_eq, legendreSym_three_three_mul_add_one]
          omega
      omega
  obtain ⟨q_int, hq_int⟩ := hdvd3
  have hq_nonneg : 0 ≤ q_int := by
    rcases hε_cases with hε1 | hε2 <;> omega
  refine ⟨q_int.toNat, ?_⟩
  have hq_cast : (q_int.toNat : ℤ) = q_int := Int.toNat_of_nonneg hq_nonneg
  have htau_k : 3 * (tauExpOne k : ℤ) = 2 * (k : ℤ) ^ 2 - (k : ℤ) * ε - 1 :=
    three_mul_tauExpOne_eq hleg
  have htau_nk := three_mul_tauExpOne_eq hleg_nk
  rw [hleg_nk_eq, Nat.cast_sub hkn.le] at htau_nk
  have hck := two_mul_choose_two_int k
  have hcnk := two_mul_choose_two_int (n - k)
  rw [Nat.cast_sub hkn.le] at hcnk
  have hcn := two_mul_choose_two_int n
  suffices hint :
      (((tauExpOne (n - k) - (n - k).choose 2 + k) + n.choose 2 : ℕ) : ℤ) =
        (((tauExpOne k - k.choose 2) + n * q_int.toNat : ℕ) : ℤ) by
    exact_mod_cast hint
  push_cast [hle_k, hle_nk]
  rw [hq_cast]
  have h6 :
      6 * ((tauExpOne (n - k) : ℤ) - ((n - k).choose 2 : ℤ) + (k : ℤ) + (n.choose 2 : ℤ)) =
        6 * ((tauExpOne k : ℤ) - (k.choose 2 : ℤ) + (n : ℤ) * q_int) := by
    linear_combination 2 * htau_nk - 2 * htau_k - 3 * hcnk + 3 * hck + 3 * hcn +
      2 * (n : ℤ) * hq_int
  omega

private lemma sum_Icc_reflect_nat {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, f k = ∑ k ∈ Finset.Icc 1 m, f (m + 1 - k) := by
  refine Finset.sum_bij (fun k _ ↦ m + 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro a ha b hb hab
    rcases Finset.mem_Icc.mp ha with ⟨ha1, ham⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbm⟩
    omega
  · intro b hb
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbm⟩
    exact ⟨m + 1 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
    congr 1
    omega

private lemma prod_one_sub_X_pow_aeval_ne_zero {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    Polynomial.aeval ζ (∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j : ℚ[X])) ≠ 0 := by
  rw [map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  simp only [map_sub, map_one, map_pow, Polynomial.aeval_X]
  exact sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm

private lemma weighted_central_shift_sum_dvd {n : ℕ} (hn0 : 0 < n) (w : ℕ → ℤ) (e : ℕ → ℕ)
    (he : ∀ k ∈ Finset.Icc 1 (n - 1), w k ≠ 0 → k.choose 2 ≤ e k) :
    let D : ℚ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
    let Dhat : ℕ → ℚ[X] := fun k ↦
      ∏ j ∈ (Finset.Icc 1 (n - 1)).erase k, (1 - Polynomial.X ^ j)
    (Polynomial.cyclotomic n ℚ) ^ 2 ∣
      D * (∑ k ∈ Finset.Icc 1 (n - 1),
          (w k : ℚ[X]) * Polynomial.X ^ (e k) * polyQBinom ℚ (2 * n) (n + k)) -
        (Polynomial.X ^ n - 1) *
          (∑ k ∈ Finset.Icc 1 (n - 1),
            2 * (w k : ℚ[X]) * (-1 : ℚ[X]) ^ k * Polynomial.X ^ (e k - k.choose 2) * Dhat k) := by
  intro D Dhat
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k hk ↦ ?_
  rcases eq_or_ne (w k) 0 with hw0 | hwnz
  · simp [hw0]
  · rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hle : k.choose 2 ≤ e k := he k hk hwnz
    have hD : D = (1 - Polynomial.X ^ k) * Dhat k :=
      (Finset.mul_prod_erase (Finset.Icc 1 (n - 1)) (fun j ↦ (1 - Polynomial.X ^ j : ℚ[X]))
        hk).symm
    have hshift := cyclotomic_sq_dvd_one_sub_X_pow_mul_polyQBinom_central_shift (R := ℚ)
      hk1 (by omega : k < n)
    have hmul := dvd_mul_of_dvd_left hshift
      ((w k : ℚ[X]) * Polynomial.X ^ (e k - k.choose 2) * Dhat k)
    refine dvd_trans hmul ?_
    refine ⟨1, ?_⟩
    have hexp : Polynomial.X ^ (e k - k.choose 2) * (Polynomial.X : ℚ[X]) ^ (k.choose 2) =
        Polynomial.X ^ (e k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hD, mul_one]
    linear_combination
      (w k : ℚ[X]) * Dhat k * (1 - Polynomial.X ^ k) * polyQBinom ℚ (2 * n) (n + k) *
        hexp.symm

/-- For $0 < n$ divisible by $3$, the square of the $n$-th cyclotomic polynomial $\Phi_n(X)^2$
divides $\sum_{k = 0}^{n - 1} X^k \binom{2k}{k}_X$ in $R[X]$ over any commutative ring `R`. -/
theorem cyclotomic_sq_dvd_sum_pow_mul_polyQBinom_central {R : Type*} [CommRing R] {n : ℕ}
    (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    (Polynomial.cyclotomic n R) ^ 2 ∣
      ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQBinom R (2 * k) k := by
  suffices hrat :
      (Polynomial.cyclotomic n ℚ) ^ 2 ∣
        ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQBinom ℚ (2 * k) k by
    have hint :
        (Polynomial.cyclotomic n ℤ) ^ 2 ∣
          ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQBinom ℤ (2 * k) k := by
      apply cyclotomic_sq_int_dvd_of_map_rat_dvd
      simpa [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow] using hrat
    have hmap := Polynomial.map_dvd (Int.castRingHom R) hint
    simpa [Polynomial.map_pow, Polynomial.map_cyclotomic_int, Polynomial.map_sum,
      Polynomial.map_mul] using hmap
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0.ne'
  let D : ℚ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
  let Dhat : ℕ → ℚ[X] := fun k ↦
    ∏ j ∈ (Finset.Icc 1 (n - 1)).erase k, (1 - Polynomial.X ^ j)
  have hD_ne : Polynomial.aeval ζ D ≠ 0 := prod_one_sub_X_pow_aeval_ne_zero hζ
  have hcop : IsCoprime ((Polynomial.cyclotomic n ℚ) ^ 2) D :=
    (isCoprime_cyclotomic_rat_of_aeval_ne_zero hn0 hζ hD_ne).pow_left
  refine hcop.dvd_of_dvd_mul_left ?_
  have htau :
      (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQBinom ℚ (2 * k) k) =
        ∑ k ∈ Finset.Icc 1 (n - 1),
          (legendreSym 3 (k : ℤ) : ℚ[X]) * Polynomial.X ^ tauExpOne k *
            polyQBinom ℚ (2 * n) (n + k) := by
    have h1 := sum_pow_mul_qBinom_central (Polynomial.X : ℚ[X]) n
    simp only [← polyQBinom_def] at h1
    rw [h1, show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1),
      show n - 1 + 1 = n by omega]
    obtain ⟨m, hm⟩ := hn3
    have hlegn : legendreSym 3 (n : ℤ) = 0 := by
      rw [hm]
      push_cast
      exact legendreSym_three_three_mul m
    simp [hlegn]
  rw [htau]
  have hdvd_diff := weighted_central_shift_sum_dvd hn0 (fun k ↦ legendreSym 3 (k : ℤ)) tauExpOne
    (fun k _ hne ↦ choose_two_le_tauExpOne hne)
  set H : ℚ[X] := ∑ k ∈ Finset.Icc 1 (n - 1),
    2 * (legendreSym 3 (k : ℤ) : ℚ[X]) * (-1 : ℚ[X]) ^ k *
      Polynomial.X ^ (tauExpOne k - k.choose 2) * Dhat k
  suffices hH : (Polynomial.cyclotomic n ℚ) ^ 2 ∣ (Polynomial.X ^ n - 1) * H by
    have hadd := dvd_add hdvd_diff hH
    refine dvd_trans hadd ⟨1, ?_⟩
    dsimp [D, Dhat, H]
    ring
  rw [cyclotomic_sq_rat_dvd_X_pow_sub_one_mul_iff hn0 hζ]
  let g : ℕ → ℂ := fun k ↦
    2 * (legendreSym 3 (k : ℤ) : ℂ) * (-1 : ℂ) ^ k *
      ζ ^ (tauExpOne k - k.choose 2) / (1 - ζ ^ k)
  have haeval_H :
      Polynomial.aeval ζ H = Polynomial.aeval ζ D * ∑ k ∈ Finset.Icc 1 (n - 1), g k := by
    dsimp [H, g]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have h1zk : 1 - ζ ^ k ≠ 0 :=
      sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
    have hD_split : Polynomial.aeval ζ D = (1 - ζ ^ k) * Polynomial.aeval ζ (Dhat k) := by
      have := congr_arg (Polynomial.aeval ζ)
        (Finset.mul_prod_erase (Finset.Icc 1 (n - 1)) (fun j ↦ (1 - Polynomial.X ^ j : ℚ[X])) hk)
      simpa [D, Dhat] using this.symm
    simp only [map_mul, map_ofNat, map_intCast, map_pow, map_neg, map_one, Polynomial.aeval_X]
    rw [hD_split]
    field_simp [h1zk]
  rw [haeval_H]
  suffices hsum0 : ∑ k ∈ Finset.Icc 1 (n - 1), g k = 0 by
    rw [hsum0, mul_zero]
  have hpair : ∀ k ∈ Finset.Icc 1 (n - 1), g k + g (n - k) = 0 := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hkn' : k < n := by omega
    by_cases hleg : legendreSym 3 (k : ℤ) = 0
    · have hleg_nk : legendreSym 3 ((n - k : ℕ) : ℤ) = 0 := by
        rw [Nat.cast_sub hkn'.le, legendreSym_three_sub_of_dvd (by exact_mod_cast hn3), hleg,
          neg_zero]
      dsimp [g]
      simp [hleg, hleg_nk]
    · obtain ⟨qm, hqm⟩ := tauExpOne_reflect_exponent hn3 hk1 hkn' hleg
      have hleg_nk : (legendreSym 3 ((n - k : ℕ) : ℤ) : ℂ) = -(legendreSym 3 (k : ℤ) : ℂ) := by
        exact_mod_cast (by
          rw [Nat.cast_sub hkn'.le]
          exact legendreSym_three_sub_of_dvd (by exact_mod_cast hn3))
      have h1zk : 1 - ζ ^ k ≠ 0 :=
        sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) hkn').symm
      have h1znk : 1 - ζ ^ (n - k) ≠ 0 :=
        sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
      have hcompl : ζ ^ (n - k) * ζ ^ k = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hkn'.le, hζ.pow_eq_one]
      have hpow_rel :
          (-1 : ℂ) ^ (n - k) * ζ ^ (tauExpOne (n - k) - (n - k).choose 2 + k) =
            -((-1 : ℂ) ^ k * ζ ^ (tauExpOne k - k.choose 2)) := by
        have hch2 := pow_choose_two_of_isPrimitiveRoot hn0 hζ
        have hunit_ch : ζ ^ (n.choose 2) ≠ 0 := pow_ne_zero _ (hζ.ne_zero hn0.ne')
        refine mul_right_cancel₀ hunit_ch ?_
        calc
          (-1 : ℂ) ^ (n - k) * ζ ^ (tauExpOne (n - k) - (n - k).choose 2 + k) * ζ ^ (n.choose 2)
            = (-1 : ℂ) ^ (n - k) *
                ζ ^ ((tauExpOne (n - k) - (n - k).choose 2 + k) + n.choose 2) := by
                rw [mul_assoc, ← pow_add]
          _ = (-1 : ℂ) ^ (n - k) * ζ ^ (tauExpOne k - k.choose 2) := by
                rw [hqm, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
          _ = -((-1 : ℂ) ^ k * ζ ^ (tauExpOne k - k.choose 2)) * ζ ^ (n.choose 2) := by
                rw [hch2]
                have hsign : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ k * (-1 : ℂ) ^ n := by
                  have hn_split : n = (n - k) + k := (Nat.sub_add_cancel hkn'.le).symm
                  conv_rhs =>
                    rw [hn_split, pow_add, mul_comm ((-1 : ℂ) ^ k), mul_assoc, ← pow_add,
                      ← two_mul, Even.neg_one_pow ⟨k, two_mul k⟩, mul_one]
                rw [hsign, pow_succ (-1 : ℂ) n]
                ring
      dsimp [g]
      rw [hleg_nk]
      have hden_rel : (1 : ℂ) / (1 - ζ ^ (n - k)) = -ζ ^ k / (1 - ζ ^ k) := by
        rw [div_eq_div_iff h1znk h1zk]
        linear_combination -hcompl
      rw [div_eq_mul_one_div _ (1 - ζ ^ (n - k)), hden_rel]
      have hnum :
          2 * -(legendreSym 3 (k : ℤ) : ℂ) * (-1 : ℂ) ^ (n - k) *
              ζ ^ (tauExpOne (n - k) - (n - k).choose 2) * (-ζ ^ k / (1 - ζ ^ k)) =
            2 * (legendreSym 3 (k : ℤ) : ℂ) *
              ((-1 : ℂ) ^ (n - k) * ζ ^ (tauExpOne (n - k) - (n - k).choose 2 + k)) /
              (1 - ζ ^ k) := by
        rw [pow_add ζ _ k]
        ring
      rw [hnum, hpow_rel]
      ring
  have hrefl := sum_Icc_reflect_nat g (n - 1)
  have hsub : ∀ k ∈ Finset.Icc 1 (n - 1), g (n - 1 + 1 - k) = g (n - k) := by
    intro k _
    congr 1
    omega
  rw [Finset.sum_congr rfl hsub] at hrefl
  have hdouble : (2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n - 1), g k = 0 := by
    calc
      (2 : ℂ) * ∑ k ∈ Finset.Icc 1 (n - 1), g k
        = (∑ k ∈ Finset.Icc 1 (n - 1), g k) + ∑ k ∈ Finset.Icc 1 (n - 1), g (n - k) := by
            rw [← hrefl, two_mul]
      _ = ∑ k ∈ Finset.Icc 1 (n - 1), (g k + g (n - k)) := Finset.sum_add_distrib.symm
      _ = ∑ _k ∈ Finset.Icc 1 (n - 1), 0 := Finset.sum_congr rfl hpair
      _ = 0 := Finset.sum_const_zero
  exact (mul_eq_zero.mp hdouble).resolve_left two_ne_zero

/-- Evaluated central $q$-binomial sum congruence over any commutative ring `R`: for $q \in R$ and
$0 < n$ with $3 \mid n$, $\Phi_n(q)^2$ divides $\sum_{k = 0}^{n - 1} q^k \binom{2k}{k}_q$. -/
theorem eval_cyclotomic_sq_dvd_sum_pow_mul_qBinom_central {R : Type*} [CommRing R] (q : R)
    {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    ((Polynomial.cyclotomic n R).eval q) ^ 2 ∣
      ∑ k ∈ Finset.range n, q ^ k * qBinom q (2 * k) k := by
  obtain ⟨P, hP⟩ := cyclotomic_sq_dvd_sum_pow_mul_polyQBinom_central (R := R) hn0 hn3
  refine ⟨P.eval q, ?_⟩
  have heval := congr_arg (Polynomial.evalRingHom q) hP
  simpa [map_sum, map_mul, map_pow] using heval

end CentralSumCongruence

section MainReduction
open scoped Polynomial

private lemma choose_two_le_tauExpTwo {k : ℕ} (h : legendreSym 3 ((k : ℤ) - 1) ≠ 0) :
    k.choose 2 ≤ tauExpTwo k := by
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h0 | h1 | h2
  · obtain ⟨m, rfl⟩ : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
    rw [tauExpTwo_three_mul]
    have hch := two_mul_choose_two (3 * m)
    rcases m with _ | m
    · simp
    · rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega] at hch
      have hle2 : 2 * (3 * (m + 1)).choose 2 ≤ 2 * (6 * (m + 1) ^ 2 + (m + 1)) := by nlinarith
      omega
  · exfalso
    apply h
    have hk_eq : (k : ℤ) - 1 = 3 * ((k / 3 : ℕ) : ℤ) := by omega
    rw [hk_eq, legendreSym_three_three_mul]
  · have hk : k = 3 * (k / 3) + 2 := by omega
    set m := k / 3
    rw [hk, tauExpTwo_three_mul_add_two]
    have hch := two_mul_choose_two (3 * m + 2)
    rw [show 3 * m + 2 - 1 = 3 * m + 1 by omega] at hch
    have hle2 : 2 * (3 * m + 2).choose 2 ≤ 2 * (6 * m ^ 2 + 7 * m + 2) := by nlinarith
    omega

private lemma tauExpTwo_three_mul_sub_one_sub_choose_two {k : ℕ} (hk1 : 1 ≤ k) :
    tauExpTwo (3 * k - 1) - (3 * k - 1).choose 2 = k * (3 * k - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk1
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega, tauExpTwo_three_mul_add_two]
  have hch := two_mul_choose_two (3 * m + 2)
  rw [show 3 * m + 2 - 1 = 3 * m + 1 by omega] at hch
  have hev2 : Even ((m + 1) * (3 * m + 2)) := by
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(r + r + 1) * (3 * r + 1), by ring⟩
    · exact ⟨(r + 1) * (3 * (2 * r + 1) + 2), by ring⟩
  rcases hev2 with ⟨v, hv⟩
  have hv_div : (m + 1) * (3 * m + 2) / 2 = v := by omega
  rw [hv_div]
  have h2eq : 2 * (6 * m ^ 2 + 7 * m + 2) = 2 * (3 * m + 2).choose 2 + 2 * v := by nlinarith
  omega

private lemma tauExpTwo_three_mul_sub_choose_two (k : ℕ) :
    tauExpTwo (3 * k) - (3 * k).choose 2 = k * (3 * k + 5) / 2 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [tauExpTwo_three_mul]
    have hch := two_mul_choose_two (3 * (m + 1))
    rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega] at hch
    have hev2 : Even ((m + 1) * (3 * (m + 1) + 5)) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(r + r + 1) * (3 * r + 4), by ring⟩
      · exact ⟨(r + 1) * (3 * (2 * r + 2) + 5), by ring⟩
    rcases hev2 with ⟨v, hv⟩
    have hv_div : (m + 1) * (3 * (m + 1) + 5) / 2 = v := by omega
    rw [hv_div]
    have h2eq : 2 * (6 * (m + 1) ^ 2 + (m + 1)) = 2 * (3 * (m + 1)).choose 2 + 2 * v := by
      nlinarith
    omega

private lemma sum_Icc_mod_three_split {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf1 : ∀ m, f (3 * m + 1) = 0) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, f j =
      (∑ k ∈ Finset.Icc 1 ((N + 1) / 3), f (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (N / 3), f (3 * k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos N), ih]
    set r := N / 3
    rcases (show (N + 1) % 3 = 0 ∨ (N + 1) % 3 = 1 ∨ (N + 1) % 3 = 2 by omega) with h0 | h1 | h2
    · have hdiv_a : (N + 1 + 1) / 3 = r + 1 := by omega
      have hdiv_b : (N + 1) / 3 = r + 1 := by omega
      have hmul : 3 * (r + 1) = N + 1 := by omega
      rw [hdiv_a, hdiv_b,
        Finset.sum_Icc_succ_top (Nat.succ_pos r) (fun k ↦ f (3 * k)), hmul, add_assoc]
    · have hdiv_a : (N + 1 + 1) / 3 = r := by omega
      have hdiv_b : (N + 1) / 3 = r := by omega
      have hmul : N + 1 = 3 * r + 1 := by omega
      rw [hdiv_a, hdiv_b, hmul, hf1, add_zero]
    · have hdiv_a : (N + 1 + 1) / 3 = r + 1 := by omega
      have hdiv_b : (N + 1) / 3 = r := by omega
      have hmul : 3 * (r + 1) - 1 = N + 1 := by omega
      rw [hdiv_a, hdiv_b,
        Finset.sum_Icc_succ_top (Nat.succ_pos r) (fun k ↦ f (3 * k - 1)), hmul]
      abel

private lemma subcentral_sum_reduction_aux {n : ℕ} (hn0 : 0 < n) :
    let D : ℚ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
    let Dhat : ℕ → ℚ[X] := fun k ↦
      ∏ j ∈ (Finset.Icc 1 (n - 1)).erase k, (1 - Polynomial.X ^ j)
    let Psub : ℚ[X] := ∑ j ∈ Finset.Icc 1 (n - 1),
      2 * (legendreSym 3 ((j : ℤ) - 1) : ℚ[X]) * (-1 : ℚ[X]) ^ j *
        Polynomial.X ^ (tauExpTwo j - j.choose 2) * Dhat j
    ((Polynomial.cyclotomic n ℚ) ^ 2 ∣
      D * ((∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
          (legendreSym 3 ((n : ℤ) - 1) : ℚ[X]) * Polynomial.X ^ tauExpTwo n) -
        (Polynomial.X ^ n - 1) * Psub) ∧
    (∀ ⦃q : ℂ⦄, IsPrimitiveRoot q n →
      Polynomial.aeval q Psub =
        -2 * Polynomial.aeval q D *
          (∑ k ∈ Finset.Icc 1 (n / 3),
              (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
            ∑ k ∈ Finset.Icc 1 ((n - 1) / 3),
              (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)))) := by
  intro D Dhat Psub
  constructor
  · have htau :
        (∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
            (legendreSym 3 ((n : ℤ) - 1) : ℚ[X]) * Polynomial.X ^ tauExpTwo n =
          ∑ j ∈ Finset.Icc 1 (n - 1),
            (legendreSym 3 ((j : ℤ) - 1) : ℚ[X]) * Polynomial.X ^ tauExpTwo j *
              polyQBinom ℚ (2 * n) (n + j) := by
      have h2 := sum_pow_succ_mul_qBinom_succ (Polynomial.X : ℚ[X]) n
      simp only [← polyQBinom_def] at h2
      rw [h2, show n = (n - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1),
        show n - 1 + 1 = n by omega, show n + n = 2 * n by omega, polyQBinom_def, qBinom_self,
        mul_one, add_sub_cancel_right]
    rw [htau]
    exact weighted_central_shift_sum_dvd hn0 (fun j ↦ legendreSym 3 ((j : ℤ) - 1)) tauExpTwo
      (fun j _ hne ↦ choose_two_le_tauExpTwo hne)
  · intro q hq
    let f : ℕ → ℂ := fun j ↦
      (legendreSym 3 ((j : ℤ) - 1) : ℂ) * (-1 : ℂ) ^ j *
        q ^ (tauExpTwo j - j.choose 2) / (1 - q ^ j)
    have haeval : Polynomial.aeval q Psub =
        2 * Polynomial.aeval q D * ∑ j ∈ Finset.Icc 1 (n - 1), f j := by
      dsimp [Psub, f]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      have h1qj : 1 - q ^ j ≠ 0 :=
        sub_ne_zero.mpr (hq.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
      have hD_split : Polynomial.aeval q D = (1 - q ^ j) * Polynomial.aeval q (Dhat j) := by
        have := congr_arg (Polynomial.aeval q)
          (Finset.mul_prod_erase (Finset.Icc 1 (n - 1)) (fun i ↦ (1 - Polynomial.X ^ i : ℚ[X])) hj)
        simpa [D, Dhat] using this.symm
      simp only [map_mul, map_ofNat, map_intCast, map_pow, map_neg, map_one, Polynomial.aeval_X]
      rw [hD_split]
      field_simp [h1qj]
    have hf1 : ∀ m, f (3 * m + 1) = 0 := by
      intro m
      dsimp [f]
      simp
    have hsplit := sum_Icc_mod_three_split f hf1 (n - 1)
    rw [show n - 1 + 1 = n by omega] at hsplit
    have hsum1 :
        ∑ k ∈ Finset.Icc 1 (n / 3), f (3 * k - 1) =
          -(∑ k ∈ Finset.Icc 1 (n / 3),
              (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp [f]
      have hleg : legendreSym 3 (((3 * k - 1 : ℕ) : ℤ) - 1) = 1 := by
        rw [show ((3 * k - 1 : ℕ) : ℤ) - 1 = 3 * ((k - 1 : ℕ) : ℤ) + 1 by omega]
        exact legendreSym_three_three_mul_add_one _
      have hsign : (-1 : ℂ) ^ (3 * k - 1) = -((-1 : ℂ) ^ k) := by
        rw [show 3 * k - 1 = 2 * (k - 1) + k + 1 by omega, pow_add, pow_add,
          Even.neg_one_pow ⟨k - 1, by ring⟩, one_mul, pow_one]
        ring
      rw [hleg, hsign, tauExpTwo_three_mul_sub_one_sub_choose_two hk1]
      push_cast
      ring
    have hsum2 :
        ∑ k ∈ Finset.Icc 1 ((n - 1) / 3), f (3 * k) =
          -(∑ k ∈ Finset.Icc 1 ((n - 1) / 3),
              (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hleg : legendreSym 3 (((3 * k : ℕ) : ℤ) - 1) = -1 := by
        have hmod : (((3 * k : ℕ) : ℤ) - 1) % 3 = 2 := by omega
        rw [legendreSym_three_mod, hmod, legendreSym_three_two]
      have hsign : (-1 : ℂ) ^ (3 * k) = (-1 : ℂ) ^ k := by
        rw [show 3 * k = 2 * k + k by ring, pow_add, Even.neg_one_pow ⟨k, by ring⟩, one_mul]
      change (legendreSym 3 (((3 * k : ℕ) : ℤ) - 1) : ℂ) * (-1 : ℂ) ^ (3 * k) *
          q ^ (tauExpTwo (3 * k) - (3 * k).choose 2) / (1 - q ^ (3 * k)) = _
      rw [hleg, hsign, tauExpTwo_three_mul_sub_choose_two]
      push_cast
      ring
    rw [haeval, hsplit, hsum1, hsum2]
    ring

/-- Equivalence at a single complex primitive $n$-th root of unity $q$ when $0 < n$ and $3 \mid n$:
the cyclotomic square $\Phi_n(X)^2$ divides
$\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X) - X^{n(2n + 1)/3} -
\frac{1}{3}(X^n - 1)(2 + (n + 1) X^{2n/3})$ in $\mathbb{Q}[X]$ if and only if
$\sum_{k = 1}^{n / 3} \frac{(-1)^k q^{k(3k - 1)/2}}{1 - q^{3k - 1}} +
\sum_{k = 1}^{n / 3 - 1} \frac{(-1)^k q^{k(3k + 5)/2}}{1 - q^{3k}} =
\frac{1}{6}(2 + (n + 1) q^{2n/3})$. -/
theorem cyclotomic_sq_dvd_polyQCatalan_sum_iff_of_isPrimitiveRoot {n : ℕ} (hn0 : 0 < n)
    (hn3 : 3 ∣ n) {q : ℂ} (hq : IsPrimitiveRoot q n) :
    ((Polynomial.cyclotomic n ℚ) ^ 2 ∣
        ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℚ k -
          Polynomial.X ^ (n * (2 * n + 1) / 3) -
          (1 / 3 : ℚ[X]) * (Polynomial.X ^ n - 1) *
            (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3))) ↔
      (∑ k ∈ Finset.Icc 1 (n / 3),
            (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
          ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
            (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
        (1 / 6 : ℂ) * (2 + ((n + 1 : ℕ) : ℂ) * q ^ (2 * n / 3))) := by
  let D : ℚ[X] := ∏ j ∈ Finset.Icc 1 (n - 1), (1 - Polynomial.X ^ j)
  let Dhat : ℕ → ℚ[X] := fun k ↦
    ∏ j ∈ (Finset.Icc 1 (n - 1)).erase k, (1 - Polynomial.X ^ j)
  let Psub : ℚ[X] := ∑ j ∈ Finset.Icc 1 (n - 1),
    2 * (legendreSym 3 ((j : ℤ) - 1) : ℚ[X]) * (-1 : ℚ[X]) ^ j *
      Polynomial.X ^ (tauExpTwo j - j.choose 2) * Dhat j
  obtain ⟨hsub_dvd, hsub_eval⟩ := subcentral_sum_reduction_aux hn0
  have hD_ne : Polynomial.aeval q D ≠ 0 := prod_one_sub_X_pow_aeval_ne_zero hq
  have hcop : IsCoprime ((Polynomial.cyclotomic n ℚ) ^ 2) D :=
    (isCoprime_cyclotomic_rat_of_aeval_ne_zero hn0 hq hD_ne).pow_left
  have hcat_split :
      (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℚ k) =
        (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQBinom ℚ (2 * k) k) -
          (∑ k ∈ Finset.range n, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [polyQCatalan_def, qCatalan_def, ← polyQBinom_def, ← polyQBinom_def, pow_succ]
    ring
  have htop_leg : legendreSym 3 ((n : ℤ) - 1) = -1 := by
    have hmod : ((n : ℤ) - 1) % 3 = 2 := by
      obtain ⟨m, rfl⟩ := hn3
      omega
    rw [legendreSym_three_mod, hmod, legendreSym_three_two]
  have htop_exp : tauExpTwo n = n * (2 * n + 1) / 3 := by
    obtain ⟨m, rfl⟩ := hn3
    rw [tauExpTwo_three_mul]
    have hmul : 3 * m * (2 * (3 * m) + 1) = 3 * (6 * m ^ 2 + m) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]
  have hdiv_upper : (n - 1) / 3 = n / 3 - 1 := by
    obtain ⟨m, rfl⟩ := hn3
    omega
  have hLP := cyclotomic_sq_dvd_sum_pow_mul_polyQBinom_central (R := ℚ) hn0 hn3
  set Target : ℚ[X] :=
    ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℚ k -
      Polynomial.X ^ (n * (2 * n + 1) / 3) -
      (1 / 3 : ℚ[X]) * (Polynomial.X ^ n - 1) *
        (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3))
  set H : ℚ[X] :=
    -Psub - (1 / 3 : ℚ[X]) * D * (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3))
  have hbridge : (Polynomial.cyclotomic n ℚ) ^ 2 ∣ D * Target - (Polynomial.X ^ n - 1) * H := by
    have h1 : (Polynomial.cyclotomic n ℚ) ^ 2 ∣
        D * (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQBinom ℚ (2 * k) k) :=
      dvd_mul_of_dvd_right hLP D
    have h2 := dvd_sub h1 hsub_dvd
    refine dvd_trans h2 ⟨1, ?_⟩
    dsimp [Target, H]
    rw [hcat_split, htop_leg, htop_exp]
    push_cast
    ring
  have hdvd_iff : (Polynomial.cyclotomic n ℚ) ^ 2 ∣ Target ↔
      (Polynomial.cyclotomic n ℚ) ^ 2 ∣ (Polynomial.X ^ n - 1) * H := by
    constructor
    · intro hT
      have hDT : (Polynomial.cyclotomic n ℚ) ^ 2 ∣ D * Target := dvd_mul_of_dvd_right hT D
      have hsub := dvd_sub hDT hbridge
      simpa using hsub
    · intro hXH
      have hDT : (Polynomial.cyclotomic n ℚ) ^ 2 ∣ D * Target := by
        have hadd := dvd_add hbridge hXH
        simpa [sub_add_cancel] using hadd
      exact hcop.dvd_of_dvd_mul_left hDT
  rw [hdvd_iff, cyclotomic_sq_rat_dvd_X_pow_sub_one_mul_iff hn0 hq]
  set S : ℂ :=
    ∑ k ∈ Finset.Icc 1 (n / 3),
        (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
      ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
        (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k))
  have h13 : (1 / 3 : ℚ[X]) = Polynomial.C (1 / 3 : ℚ) := by
    rw [Polynomial.C_div, Polynomial.C_1, Polynomial.C_ofNat]
  have haeval_H :
      Polynomial.aeval q H =
        (2 * Polynomial.aeval q D) *
          (S - (1 / 6 : ℂ) * (2 + ((n + 1 : ℕ) : ℂ) * q ^ (2 * n / 3))) := by
    have hPsub_q : Polynomial.aeval q Psub = -2 * Polynomial.aeval q D * S := by
      rw [hsub_eval hq, hdiv_upper]
    have haeval13 : Polynomial.aeval q (1 / 3 : ℚ[X]) = (1 / 3 : ℂ) := by
      rw [h13, Polynomial.aeval_C]
      norm_num
    rw [show H = -Psub - (1 / 3 : ℚ[X]) * D *
        (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3)) from rfl,
      map_sub, map_neg, hPsub_q, map_mul, map_mul, haeval13, map_add, map_ofNat, map_mul,
      map_natCast, map_pow, Polynomial.aeval_X]
    ring
  rw [haeval_H, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hD_ne), sub_eq_zero]

/-- Full equivalence between the $\Phi_n(X)^2$-congruence for sums of MacMahon's $q$-Catalan
polynomials in $\mathbb{Q}[X]$ and the universal primitive $n$-th root-of-unity sum identity when
$0 < n$ and $3 \mid n$. -/
theorem cyclotomic_sq_dvd_polyQCatalan_sum_iff {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n) :
    ((Polynomial.cyclotomic n ℚ) ^ 2 ∣
        ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℚ k -
          Polynomial.X ^ (n * (2 * n + 1) / 3) -
          (1 / 3 : ℚ[X]) * (Polynomial.X ^ n - 1) *
            (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3))) ↔
      (∀ ⦃q : ℂ⦄, IsPrimitiveRoot q n →
        ∑ k ∈ Finset.Icc 1 (n / 3),
            (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
          ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
            (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
          (1 / 6 : ℂ) * (2 + ((n + 1 : ℕ) : ℂ) * q ^ (2 * n / 3))) := by
  constructor
  · intro hdvd q hq
    exact (cyclotomic_sq_dvd_polyQCatalan_sum_iff_of_isPrimitiveRoot hn0 hn3 hq).mp hdvd
  · intro hall
    have hζ := Complex.isPrimitiveRoot_exp n hn0.ne'
    exact (cyclotomic_sq_dvd_polyQCatalan_sum_iff_of_isPrimitiveRoot hn0 hn3 hζ).mpr (hall hζ)

/-- Reduction from the complex primitive $n$-th root-of-unity sum identity to the
$\Phi_n(X)^2$-congruence for $\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X)$ in $\mathbb{Q}[X]$ when
$0 < n$ and $3 \mid n$. -/
theorem polyQCatalan_sum_congruence_of_primitiveRoot_id {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n)
    (hid : ∀ ⦃q : ℂ⦄, IsPrimitiveRoot q n →
      ∑ k ∈ Finset.Icc 1 (n / 3),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
        (1 / 6 : ℂ) * (2 + ((n + 1 : ℕ) : ℂ) * q ^ (2 * n / 3))) :
    (Polynomial.cyclotomic n ℚ) ^ 2 ∣
      ∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℚ k -
        Polynomial.X ^ (n * (2 * n + 1) / 3) -
        (1 / 3 : ℚ[X]) * (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3)) :=
  (cyclotomic_sq_dvd_polyQCatalan_sum_iff hn0 hn3).mpr hid

/-- Denominator-cleared $R[X]$ reduction: over any commutative ring `R`, for $0 < n$ with
$3 \mid n$, the complex primitive $n$-th root-of-unity sum identity implies that $\Phi_n(X)^2$
divides
$3 \left(\sum_{k = 0}^{n - 1} X^k \mathcal{C}_k(X) - X^{n(2n + 1)/3}\right) -
(X^n - 1)(2 + (n + 1) X^{2n/3})$ in $R[X]$. -/
theorem cyclotomic_sq_dvd_three_mul_polyQCatalan_sum_of_primitiveRoot_id {R : Type*} [CommRing R]
    {n : ℕ} (hn0 : 0 < n) (hn3 : 3 ∣ n)
    (hid : ∀ ⦃q : ℂ⦄, IsPrimitiveRoot q n →
      ∑ k ∈ Finset.Icc 1 (n / 3),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ (3 * k - 1)) +
        ∑ k ∈ Finset.Icc 1 (n / 3 - 1),
          (-1 : ℂ) ^ k * q ^ (k * (3 * k + 5) / 2) / (1 - q ^ (3 * k)) =
        (1 / 6 : ℂ) * (2 + ((n + 1 : ℕ) : ℂ) * q ^ (2 * n / 3))) :
    (Polynomial.cyclotomic n R) ^ 2 ∣
      3 * (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan R k -
          Polynomial.X ^ (n * (2 * n + 1) / 3)) -
        (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : R[X]) * Polynomial.X ^ (2 * n / 3)) := by
  have hrat := polyQCatalan_sum_congruence_of_primitiveRoot_id hn0 hn3 hid
  have hrat3 : (Polynomial.cyclotomic n ℚ) ^ 2 ∣
      3 * (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℚ k -
          Polynomial.X ^ (n * (2 * n + 1) / 3)) -
        (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3)) := by
    have hmul := dvd_mul_of_dvd_right hrat (3 : ℚ[X])
    have h3inv : (3 : ℚ[X]) * (1 / 3 : ℚ[X]) = 1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_1, ← Polynomial.C_div, ← Polynomial.C_mul]
      norm_num
    refine dvd_trans hmul ⟨1, ?_⟩
    linear_combination
      (Polynomial.X ^ n - 1 : ℚ[X]) *
        (2 + ((n + 1 : ℕ) : ℚ[X]) * Polynomial.X ^ (2 * n / 3)) * h3inv
  have hint : (Polynomial.cyclotomic n ℤ) ^ 2 ∣
      3 * (∑ k ∈ Finset.range n, Polynomial.X ^ k * polyQCatalan ℤ k -
          Polynomial.X ^ (n * (2 * n + 1) / 3)) -
        (Polynomial.X ^ n - 1) *
          (2 + ((n + 1 : ℕ) : ℤ[X]) * Polynomial.X ^ (2 * n / 3)) := by
    apply cyclotomic_sq_int_dvd_of_map_rat_dvd
    simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_sum, Polynomial.map_natCast] using hrat3
  have hmap := Polynomial.map_dvd (Int.castRingHom R) hint
  simpa [Polynomial.map_pow, Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_sum, Polynomial.map_natCast] using hmap

/-- Counterexample at $n = 3$ showing that omitting the $k = n$ summand
$(\frac{n - 1}{3}) X^{\mathrm{tauExpTwo}(n)}$ in the intermediate sub-central congruence fails
divisibility even by $\Phi_3(X)$ (and hence by $\Phi_3(X)^2$): in $\mathbb{Q}[X]$, $\Phi_3(X)$
does not divide
$(1 - X^2) \sum_{k = 0}^2 X^{k + 1} \binom{2k}{k + 1}_X - 2 X (X^3 - 1)$. -/
theorem not_cyclotomic_dvd_subcentral_sum_without_top_term :
    ¬ Polynomial.cyclotomic 3 ℚ ∣
      (1 - Polynomial.X ^ 2) *
          (∑ k ∈ Finset.range 3, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
        2 * Polynomial.X * (Polynomial.X ^ 3 - 1) := by
  intro hdvd
  have hsub :
      (1 - Polynomial.X ^ 2 : ℚ[X]) *
          (∑ k ∈ Finset.range 3, Polynomial.X ^ (k + 1) * polyQBinom ℚ (2 * k) (k + 1)) -
        2 * Polynomial.X * (Polynomial.X ^ 3 - 1) =
      Polynomial.cyclotomic 3 ℚ *
          (-Polynomial.X ^ 6 + Polynomial.X ^ 4 - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 +
            4 * Polynomial.X - 1) +
        (1 - Polynomial.X) := by
    rw [Polynomial.cyclotomic_three]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, polyQBinom_def,
      show 2 * 0 = 0 from rfl, show 2 * 1 = 2 from rfl, show 2 * 2 = 4 from rfl,
      qBinom_zero_left_succ, qBinom_self, qBinom_succ_succ, qBinom_zero_right]
    ring
  rw [hsub] at hdvd
  have hrem : Polynomial.cyclotomic 3 ℚ ∣ (1 - Polynomial.X : ℚ[X]) :=
    (dvd_add_right (dvd_mul_right (Polynomial.cyclotomic 3 ℚ) _)).mp hdvd
  have hne : (1 - Polynomial.X : ℚ[X]) ≠ 0 := by
    intro h0
    have := congr_arg (fun P : ℚ[X] ↦ P.coeff 1) h0
    simp [Polynomial.coeff_one] at this
  have hdeg := Polynomial.natDegree_le_of_dvd hrem hne
  rw [Polynomial.cyclotomic_three] at hdeg
  have hdeg1 : (Polynomial.X ^ 2 + Polynomial.X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hdeg2 : (1 - Polynomial.X : ℚ[X]).natDegree = 1 := by compute_degree!
  omega

end MainReduction

end Papers.arxiv_2406_12332
