module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Preliminaries, General Linear Group Orders, and Average Exponent Asymptotics

This module formalizes the number-theoretic, analytic, and group-theoretic preliminaries from
Section 2 together with the average maximal prime-exponent theorem and logarithmic radical sum
bounds from Section 4 of Anay Aggarwal and Manu Isaacs, *An Elementary Method For Fast Modular
Exponentiation With Factored Modulus* (`arXiv:2401.10497`).

## Main declarations

* **Radical quotients and maximal prime-exponent ratios**: `Nat.radical_prime_pow`,
  `Nat.prime_pow_div_radical`, `Nat.radical_mul_of_coprime`, `Nat.div_radical_mul_of_coprime`,
  `Nat.div_radical_pos`, `Nat.log_div_radical`, `Nat.log_sub_log_radical`, `Nat.maxExpRatio`,
  `Nat.maxPrimeFacExp`, `Nat.cast_maxPrimeFacExp_eq_maxExpRatio_one`, `Nat.one_le_maxExpRatio`,
  `Nat.maxPrimeFacExp_lt_iff`, `Nat.le_maxPrimeFacExp_iff`, `Nat.maxPrimeFacExp_twelve`,
  `Nat.maxPrimeFacExp_seventy_two`.
* **Number-theoretic, analytic, and finite-group preliminaries**: `Nat.euler_pow_totient_modEq`,
  `Nat.eulerProduct_dirichlet`, `Nat.riemannZeta_eulerProduct`, `Nat.stirling_log_factorial_isBigO`,
  `Chebyshev.theta_isBigO_id`, `Nat.partialSumNat`, `Nat.natIocFinset`, `Nat.abel_summation`,
  `Group.pow_order_eq_one`.
* **Orders of general linear groups over `ZMod`**: `Matrix.card_GL_zmod_prime_pow_eq_mul_card`,
  `Matrix.card_GL_zmod_prime_pow`, `Matrix.card_GL_zmod_prime_pow_zero_counterexample`,
  `Matrix.card_GL_zmod`, `Matrix.card_GL_zmod_of_prod_prime_pow`.
* **Niven's constant and average maximal prime-exponent asymptotics**: `Nat.nivenConstant`,
  `Nat.summable_nivenConstant_term`, `Nat.one_lt_nivenConstant`,
  `Nat.tendsto_avg_maxPrimeFacExp_nivenConstant`.
* **Logarithmic radical difference and ratio sums**: `Nat.sum_log_sub_log_radical_isBigO`,
  `Nat.isBigO_sum_log_sub_log_radical`, `Nat.sum_log_sub_log_radical_isTheta`,
  `Nat.sum_log_div_log_radical_isBigO`, `Nat.isBigO_sum_log_div_log_radical`,
  `Nat.sum_log_div_log_radical_isTheta`.

## Source correspondence

* Section 2, Definitions 2.1–2.2 (`main.tex` lines 237–243): `UniqueFactorizationMonoid.radical`,
  `Nat.radical_eq_prod_primeFactors`, `Nat.maxExpRatio`, `Nat.maxPrimeFacExp`.
* Section 2, Theorems 2.3–2.8 (`main.tex` lines 245–271):
  `Nat.euler_pow_totient_modEq`, `Nat.eulerProduct_dirichlet`, `Nat.riemannZeta_eulerProduct`,
  `Nat.stirling_log_factorial_isBigO`, `Chebyshev.theta_isBigO_id`, `Nat.abel_summation`,
  `Group.pow_order_eq_one`.
* Section 2, Lemmas 2.9–2.10 (`main.tex` lines 273–290):
  `Matrix.card_GL_zmod_prime_pow_eq_mul_card`, `Matrix.card_GL_zmod_prime_pow`,
  `Matrix.card_GL_zmod`, `Matrix.card_GL_zmod_of_prod_prime_pow`.
* Section 4, Theorem 4.1 (`main.tex` lines 471–474): `Nat.nivenConstant`,
  `Nat.tendsto_avg_maxPrimeFacExp_nivenConstant`.
* Section 4, Theorem 4.2 (`main.tex` lines 478–500):
  `Nat.sum_log_sub_log_radical_isBigO`, `Nat.isBigO_sum_log_sub_log_radical`,
  `Nat.sum_log_div_log_radical_isBigO`, `Nat.isBigO_sum_log_div_log_radical`.

## Formalization Notes

* In `main.tex` lines 273–275, the formula
  $|\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})| = p^{(k-1)n^2}\prod_{i=0}^{n-1}(p^n - p^i)$ is stated
  for $k \ge 0$, whereas the proof on line 277 inducts on $k$ from $k = 1$. At $k = 0$ and $n = 1$,
  $|\mathrm{GL}_1(\mathbb{Z}/p^0\mathbb{Z})| = 1$ while the formula gives $(p - 1)/p \neq 1$ in
  $\mathbb{Q}$ (and $2 \neq 1$ in $\mathbb{N}$ at $p = 3$); see `Matrix.card_GL_zmod_prime_pow`
  ($1 \le k$) and `Matrix.card_GL_zmod_prime_pow_zero_counterexample`.
-/

@[expose] public section

open scoped BigOperators Nat Topology
open Asymptotics Filter Finset MeasureTheory UniqueFactorizationMonoid

namespace Papers.arxiv_2401_10497


/-! ### 1. Radical Quotients and Maximal Prime-Exponent Ratios -/


/-- The radical of a positive prime power $p^k$ ($k \ge 1$) is $p$. -/
theorem Nat.radical_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    radical (p ^ k) = p := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_pow p (by omega), hp.primeFactors,
    prod_singleton]

/-- Dividing a prime power $p^k$ ($k \ge 1$) by its radical yields $p^{k - 1}$. -/
theorem Nat.prime_pow_div_radical {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k / radical (p ^ k) = p ^ (k - 1) := by
  rw [radical_prime_pow hp hk]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [pow_succ', hp.pos]

/-- The radical is multiplicative on coprime natural numbers. -/
theorem Nat.radical_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    radical (m * n) = radical m * radical n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [(Nat.coprime_zero_left _).mp h]
  rcases eq_or_ne n 0 with rfl | hn; · simp [(Nat.coprime_zero_right _).mp h]
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors, h.primeFactors_mul, prod_union h.disjoint_primeFactors]

/-- The quotient $n / \mathrm{rad}(n)$ is multiplicative on coprime natural numbers. -/
theorem Nat.div_radical_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    (m * n) / radical (m * n) = (m / radical m) * (n / radical n) := by
  rw [radical_mul_of_coprime h]
  obtain ⟨a, ha⟩ := (radical_dvd_self : radical m ∣ m)
  obtain ⟨b, hb⟩ := (radical_dvd_self : radical n ∣ n)
  have hrm : 0 < radical m := Nat.radical_pos m
  have hrn : 0 < radical n := Nat.radical_pos n
  have hdm : m / radical m = a := by
    have h1 := Nat.mul_div_right a hrm
    rwa [← ha] at h1
  have hdn : n / radical n = b := by
    have h1 := Nat.mul_div_right b hrn
    rwa [← hb] at h1
  calc (m * n) / (radical m * radical n)
      = (a * b * (radical m * radical n)) / (radical m * radical n) := by
        congr 1; conv_lhs => rw [ha, hb]
        ring
    _ = a * b := Nat.mul_div_left (a * b) (Nat.mul_pos hrm hrn)
    _ = (m / radical m) * (n / radical n) := by rw [hdm, hdn]

/-- For every positive natural number $n$, the quotient $n / \mathrm{rad}(n)$ is positive. -/
theorem Nat.div_radical_pos {n : ℕ} (hn : 0 < n) : 0 < n / radical n :=
  Nat.div_pos (Nat.radical_le_self_iff.mpr hn.ne') (Nat.radical_pos n)

/-- For $n > 0$, $\log(n / \mathrm{rad}(n)) = \log n - \log(\mathrm{rad}(n))$. -/
theorem Nat.log_div_radical {n : ℕ} (hn : 0 < n) :
    Real.log ((n / radical n : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log ((radical n : ℕ) : ℝ) := by
  have hdvd : radical n ∣ n := radical_dvd_self
  have hr : ((radical n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.radical_pos n).ne'
  rw [Nat.cast_div hdvd hr, Real.log_div (Nat.cast_ne_zero.mpr hn.ne') hr]

/-- For $n > 0$, $\log n - \log(\mathrm{rad}(n)) = \sum_{p \in \mathrm{primeFactors}(n)}
(\nu_p(n) - 1) \log p$. -/
theorem Nat.log_sub_log_radical {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) - Real.log ((radical n : ℕ) : ℝ) =
      ∑ p ∈ n.primeFactors, ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
  have hrad : Real.log ((radical n : ℕ) : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
    exact fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  have hn_log : Real.log (n : ℝ) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Real.log_prod]
    · exact sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    · exact fun p hp ↦ Nat.cast_ne_zero.mpr
        (pow_ne_zero (n.factorization p) (Nat.pos_of_mem_primeFactors hp).ne')
  rw [hn_log, hrad, ← sum_sub_distrib]
  exact sum_congr rfl fun p hp ↦ by
    have hfp := (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.cast_sub hfp, Nat.cast_one]; ring

/-- Weighted maximal prime-exponent ratio $H_S(n) = \max_{p \mid n} (\nu_p(n) / x(p))$ for a
parameter assignment $x : \mathbb{N} \to \mathbb{R}$, returning $0$ when $n$ has no prime
factors ($n \in \{0, 1\}$). -/
noncomputable def maxExpRatio (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : n.primeFactors.Nonempty then
    n.primeFactors.sup' hn (fun p ↦ (n.factorization p : ℝ) / x p)
  else 0

/-- Definitional unfolding of `Nat.maxExpRatio`. -/
theorem Nat.maxExpRatio_def (x : ℕ → ℝ) (n : ℕ) : maxExpRatio x n =
    if hn : n.primeFactors.Nonempty then
      n.primeFactors.sup' hn (fun p ↦ (n.factorization p : ℝ) / x p) else 0 := rfl

@[simp, grind =]
theorem Nat.maxExpRatio_zero (x : ℕ → ℝ) : maxExpRatio x 0 = 0 := by simp [maxExpRatio_def]

@[simp, grind =]
theorem Nat.maxExpRatio_one (x : ℕ → ℝ) : maxExpRatio x 1 = 0 := by simp [maxExpRatio_def]

/-- Maximal prime-factorization exponent $H(n) = \max_{p \mid n} \nu_p(n)$, returning $0$ for
$n \in \{0, 1\}$. -/
noncomputable def maxPrimeFacExp (n : ℕ) : ℕ := n.primeFactors.sup n.factorization

/-- Definitional unfolding of `Nat.maxPrimeFacExp`. -/
theorem Nat.maxPrimeFacExp_def (n : ℕ) :
    maxPrimeFacExp n = n.primeFactors.sup n.factorization := rfl

@[simp, grind =]
theorem maxPrimeFacExp_zero : maxPrimeFacExp 0 = 0 := by simp [Nat.maxPrimeFacExp_def]
@[simp, grind =]
theorem maxPrimeFacExp_one : maxPrimeFacExp 1 = 0 := by simp [Nat.maxPrimeFacExp_def]

/-- On a prime power $p^k$ with $p$ prime and $k \ge 1$, `maxExpRatio x (p ^ k)` evaluates to
$k / x(p)$. -/
theorem Nat.maxExpRatio_prime_pow (x : ℕ → ℝ) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    maxExpRatio x (p ^ k) = (k : ℝ) / x p := by
  have hpf : (p ^ k).primeFactors = {p} := by
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors]
  rw [maxExpRatio_def]; simp [hpf, hp.factorization_self]

/-- On any prime power $p^k$ with $p$ prime, `maxPrimeFacExp (p ^ k) = k`. -/
@[simp, grind =]
theorem Nat.maxPrimeFacExp_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    maxPrimeFacExp (p ^ k) = k := by
  rcases eq_or_ne k 0 with rfl | hk; · simp
  rw [maxPrimeFacExp_def, Nat.primeFactors_pow p hk, hp.primeFactors]
  simp [hp.factorization_self]

theorem Nat.le_maxExpRatio_of_mem_primeFactors (x : ℕ → ℝ) {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (n.factorization p : ℝ) / x p ≤ maxExpRatio x n := by
  have hne : n.primeFactors.Nonempty := ⟨p, hp⟩
  rw [maxExpRatio_def]; simp only [hne, ↓reduceDIte]
  exact le_sup' (fun q ↦ (n.factorization q : ℝ) / x q) hp

theorem Nat.maxExpRatio_le_iff {x : ℕ → ℝ} {n : ℕ} {B : ℝ} (hn : 2 ≤ n) :
    maxExpRatio x n ≤ B ↔ ∀ p ∈ n.primeFactors, (n.factorization p : ℝ) / x p ≤ B := by
  rw [maxExpRatio_def]; simp only [Nat.nonempty_primeFactors.mpr (by omega : 1 < n), ↓reduceDIte,
    sup'_le_iff]

theorem Nat.le_maxPrimeFacExp_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.factorization p ≤ maxPrimeFacExp n := by rw [maxPrimeFacExp_def]; exact le_sup hp

theorem Nat.factorization_le_maxPrimeFacExp (n p : ℕ) :
    n.factorization p ≤ maxPrimeFacExp n := by
  by_cases hp : p ∈ n.primeFactors
  · exact le_maxPrimeFacExp_of_mem_primeFactors hp
  · rw [Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hp)]; exact Nat.zero_le _

@[simp, grind =]
theorem Nat.one_le_maxPrimeFacExp_iff {n : ℕ} : 1 ≤ maxPrimeFacExp n ↔ 2 ≤ n := by
  refine ⟨fun h ↦ by rcases n with _ | _ | n <;> [simp at h; simp at h; omega], fun hn ↦ ?_⟩
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
  have hfp : 1 ≤ n.factorization p :=
    (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
  exact hfp.trans (le_maxPrimeFacExp_of_mem_primeFactors hp)

/-- For every $n \in \mathbb{N}$, $H(n) = H_{\{1,\dots,1\}}(n)$. -/
theorem Nat.cast_maxPrimeFacExp_eq_maxExpRatio_one (n : ℕ) :
    (maxPrimeFacExp n : ℝ) = maxExpRatio (fun _ ↦ 1) n := by
  by_cases hne : n.primeFactors.Nonempty
  · rw [maxExpRatio_def]; simp only [hne, ↓reduceDIte, maxPrimeFacExp_def]
    apply le_antisymm
    · obtain ⟨p, hp, hsup⟩ := exists_mem_eq_sup n.primeFactors hne n.factorization
      rw [hsup]
      have hle : (n.factorization p : ℝ) / 1 ≤
          n.primeFactors.sup' hne (fun q ↦ (n.factorization q : ℝ) / 1) :=
        le_sup' (fun q ↦ (n.factorization q : ℝ) / 1) hp
      simpa only [div_one] using hle
    · rw [sup'_le_iff]; intro p hp; rw [div_one]; exact_mod_cast le_sup hp
  · rw [not_nonempty_iff_eq_empty] at hne; simp [maxExpRatio_def, maxPrimeFacExp_def, hne]

/-- If $n \ge 2$ and $0 < x(p) \le \nu_p(n)$ for every prime divisor $p$ of $n$, then
$1 \le H_S(n)$. -/
theorem Nat.one_le_maxExpRatio {x : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hx : ∀ p ∈ n.primeFactors, 0 < x p ∧ x p ≤ n.factorization p) :
    1 ≤ maxExpRatio x n := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
  exact ((one_le_div (hx p hp).1).mpr (hx p hp).2).trans (le_maxExpRatio_of_mem_primeFactors x hp)

/-- For $n \ge 1$ and $k \ge 1$, $H(n) < k$ if and only if $n$ is $k$-free (no $k$-th power of a
prime divides $n$). -/
theorem Nat.maxPrimeFacExp_lt_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    maxPrimeFacExp n < k ↔ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ n := by
  rw [maxPrimeFacExp_def, Finset.sup_lt_iff (by omega : 0 < k)]
  refine ⟨fun h p hp hdvd ↦ (h p (Nat.mem_primeFactors.mpr
      ⟨hp, dvd_trans (dvd_pow_self p (by omega)) hdvd, by omega⟩)).not_ge
    ((hp.pow_dvd_iff_le_factorization (by omega)).mp hdvd), fun h p hp ↦ ?_⟩
  by_contra! hge
  exact h p (Nat.prime_of_mem_primeFactors hp)
    (((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (by omega)).mpr hge)

/-- For $n \ge 1$ and $k \ge 1$, $k \le H(n)$ if and only if $p^k \mid n$ for some prime $p$. -/
theorem Nat.le_maxPrimeFacExp_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    k ≤ maxPrimeFacExp n ↔ ∃ p : ℕ, p.Prime ∧ p ^ k ∣ n := by
  simpa only [not_lt, not_forall, not_not, exists_prop] using (maxPrimeFacExp_lt_iff hn hk).not

/-- Concrete benchmark: $H(12) = H(2^2 \cdot 3) = 2$. -/
theorem Nat.maxPrimeFacExp_twelve : maxPrimeFacExp 12 = 2 := by
  refine le_antisymm ?_ ((le_maxPrimeFacExp_iff (by omega) (by omega)).mpr
    ⟨2, Nat.prime_two, by norm_num⟩)
  rw [← Nat.lt_succ_iff, maxPrimeFacExp_lt_iff (by omega) (by omega)]
  intro p hp hdvd
  have hle : p ^ 3 ≤ 12 := Nat.le_of_dvd (by omega) hdvd
  have hp2 := hp.two_le
  have hp3 : p < 3 := by by_contra! h3; have : 27 ≤ p ^ 3 := Nat.pow_le_pow_left h3 3; omega
  have hp_eq : p = 2 := by omega
  subst hp_eq; norm_num at hdvd

/-- Concrete benchmark: $H(72) = H(2^3 \cdot 3^2) = 3$. -/
theorem Nat.maxPrimeFacExp_seventy_two : maxPrimeFacExp 72 = 3 := by
  refine le_antisymm ?_ ((le_maxPrimeFacExp_iff (by omega) (by omega)).mpr
    ⟨2, Nat.prime_two, by norm_num⟩)
  rw [← Nat.lt_succ_iff, maxPrimeFacExp_lt_iff (by omega) (by omega)]
  intro p hp hdvd
  have hle : p ^ 4 ≤ 72 := Nat.le_of_dvd (by omega) hdvd
  have hp2 := hp.two_le
  have hp3 : p < 3 := by by_contra! h3; have : 81 ≤ p ^ 4 := Nat.pow_le_pow_left h3 4; omega
  have hp_eq : p = 2 := by omega
  subst hp_eq; norm_num at hdvd


/-! ### 2. Preliminary Number-Theoretic, Analytic, and Group-Theoretic Results -/

/-- **Lagrange's theorem** on element powers: in any finite group $G$ of cardinality $n$,
$a^n = 1$ for every $a \in G$. -/
theorem Group.pow_order_eq_one {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : Nat.card G = n) (a : G) : a ^ n = 1 := by
  cases nonempty_fintype G; rw [← hn, Nat.card_eq_fintype_card]; exact pow_card_eq_one


/-- **Euler's totient theorem**: for coprime positive integers $a$ and $n$,
$a^{\varphi(n)} \equiv 1 \pmod{n}$. -/
theorem Nat.euler_pow_totient_modEq {a n : ℕ} (ha : 0 < a) (hn : 0 < n) (hcop : a.Coprime n) :
    a ^ n.totient ≡ 1 [MOD n] := by
  have : NeZero n := ⟨hn.ne'⟩
  have ha_pow : 1 ≤ a ^ n.totient := Nat.one_le_pow n.totient a ha
  have hu : (ZMod.unitOfCoprime a hcop) ^ n.totient = 1 :=
    Group.pow_order_eq_one (by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]) _
  have hz : ((a ^ n.totient - 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub ha_pow, Nat.cast_pow, Nat.cast_one, ← ZMod.coe_unitOfCoprime a hcop,
      ← Units.val_pow_eq_pow_val, hu, Units.val_one, sub_self]
  exact ((Nat.modEq_iff_dvd' ha_pow).mpr ((ZMod.natCast_eq_zero_iff _ _).mp hz)).symm

private lemma Nat.natCast_pow_cpow (p k : ℕ) (s : ℂ) :
    (((p ^ k : ℕ) : ℂ) ^ s) = ((p : ℂ) ^ s) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) s,
      Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]

/-- **Euler product formula for Dirichlet series**: for a multiplicative arithmetic function
$a : \mathrm{ArithmeticFunction}\,\mathbb{C}$ and $s \in \mathbb{C}$ such that
$\sum_{n \ge 0} \|a(n) / n^s\| < \infty$,
$$\sum_{n=0}^{\infty} \frac{a(n)}{n^s} = \prod_{p\text{ prime}} \sum_{k=0}^{\infty}
\frac{a(p^k)}{p^{k s}}.$$ -/
theorem Nat.eulerProduct_dirichlet {a : ArithmeticFunction ℂ} (ha : a.IsMultiplicative) {s : ℂ}
    (hsum : Summable (fun n : ℕ ↦ ‖a n / (n : ℂ) ^ s‖)) :
    ∑' n : ℕ, a n / (n : ℂ) ^ s =
      ∏' p : Nat.Primes, ∑' k : ℕ, a ((p : ℕ) ^ k) / ((p : ℕ) : ℂ) ^ ((k : ℂ) * s) := by
  let f : ℕ → ℂ := fun n ↦ a n / (n : ℂ) ^ s
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := fun {m n} hmn ↦ by
    dsimp [f]
    rw [ha.2 hmn, Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact (_root_.div_mul_div_comm (a m) ((m : ℂ) ^ s) (a n) ((n : ℂ) ^ s)).symm
  rw [← EulerProduct.eulerProduct_tprod (by simp [f, ha.1]) hfmul hsum (by simp [f])]
  congr 1 with p; congr 1 with k; dsimp [f]
  rw [natCast_pow_cpow (p : ℕ) k s, Complex.cpow_nat_mul ((p : ℕ) : ℂ) k s]

/-- **Euler product for the Riemann zeta function**: for $\mathrm{Re}(s) > 1$,
$\zeta(s) = \prod_{p\text{ prime}} (1 - p^{-s})^{-1}$. -/
theorem Nat.riemannZeta_eulerProduct {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∏' p : Nat.Primes, (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹ :=
  (riemannZeta_eulerProduct_tprod hs).symm

/-- **Stirling's logarithmic approximation**:
$\log(x!) - (x \log x - x) = O(\log x)$ as $x \to \infty$. -/
theorem Nat.stirling_log_factorial_isBigO :
    (fun x : ℕ ↦ Real.log (x ! : ℝ) - ((x : ℝ) * Real.log (x : ℝ) - (x : ℝ)))
      =O[Filter.atTop] (fun x : ℕ ↦ Real.log (x : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 1 + |Real.log (Stirling.stirlingSeq 1)| / Real.log 2
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
  have hx_pos : (0 : ℝ) < x := by positivity
  have hlogx : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log zero_lt_two (by exact_mod_cast hx)
  have hlogx_pos : 0 < Real.log (x : ℝ) := hlog2.trans_le hlogx
  have hform := Stirling.log_stirlingSeq_formula x
  rw [Real.log_mul two_ne_zero hx_pos.ne', Real.log_div hx_pos.ne' (Real.exp_pos 1).ne',
    Real.log_exp] at hform
  have hrew : Real.log (x ! : ℝ) - ((x : ℝ) * Real.log (x : ℝ) - (x : ℝ)) =
      (1 / 2) * Real.log (x : ℝ) + (1 / 2) * Real.log 2 + Real.log (Stirling.stirlingSeq x) := by
    linarith
  have hpi : 1 ≤ √Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hseq_hi : Stirling.stirlingSeq x ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hlog_seq_nonneg : 0 ≤ Real.log (Stirling.stirlingSeq x) :=
    Real.log_nonneg (hpi.trans (Stirling.sqrt_pi_le_stirlingSeq (by omega)))
  have hlog_seq_le : Real.log (Stirling.stirlingSeq x) ≤ |Real.log (Stirling.stirlingSeq 1)| :=
    (Real.log_le_log (Stirling.stirlingSeq'_pos (x - 1) |> fun h ↦ by
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h) hseq_hi).trans (le_abs_self _)
  have hnonneg : 0 ≤ Real.log (x ! : ℝ) - ((x : ℝ) * Real.log (x : ℝ) - (x : ℝ)) := by
    rw [hrew]; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_pos hlogx_pos, hrew]
  have hterm3 : |Real.log (Stirling.stirlingSeq 1)| ≤
      (|Real.log (Stirling.stirlingSeq 1)| / Real.log 2) * Real.log (x : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; exact mul_le_mul_of_nonneg_left hlogx (abs_nonneg _)
  dsimp [C]; linarith


/-- **Chebyshev's bound** for the first Chebyshev function: $\vartheta(x) = O(x)$ as
$x \to \infty$. -/
theorem Chebyshev.theta_isBigO_id : Chebyshev.theta =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  refine IsBigO.of_bound (Real.log 4) (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg x),
    abs_of_nonneg hx]
  exact Chebyshev.theta_le_log4_mul_x hx


/-- Partial sum $A(t) = \sum_{0 \le n \le t} a_n$ of a sequence $a : \mathbb{N} \to \mathbb{C}$,
vanishing for $t < 0$. -/
noncomputable def partialSumNat (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  if t < 0 then 0 else ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n

/-- Definitional unfolding of `Nat.partialSumNat`. -/
theorem Nat.partialSumNat_def (a : ℕ → ℂ) (t : ℝ) :
    partialSumNat a t = if t < 0 then 0 else ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n := rfl

@[simp, grind =]
theorem Nat.partialSumNat_of_neg (a : ℕ → ℂ) {t : ℝ} (ht : t < 0) :
    partialSumNat a t = 0 := by simp [partialSumNat_def, ht]

@[simp, grind =]
theorem Nat.partialSumNat_of_nonneg (a : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    partialSumNat a t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, a n := by
  simp [partialSumNat_def, not_lt.mpr ht]

/-- Finite set of natural numbers $n$ satisfying $x < n \le y$ for real endpoints $x, y$. -/
noncomputable def natIocFinset (x y : ℝ) : Finset ℕ :=
  if y < 0 then ∅ else (Finset.Icc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))

/-- Definitional unfolding of `Nat.natIocFinset`. -/
theorem Nat.natIocFinset_def (x y : ℝ) :
    natIocFinset x y =
      if y < 0 then ∅ else (Finset.Icc 0 ⌊y⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)) := rfl

@[simp, grind =]
theorem Nat.mem_natIocFinset {x y : ℝ} {n : ℕ} :
    n ∈ natIocFinset x y ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ y := by
  rw [natIocFinset_def]; split_ifs with hy
  · simp only [notMem_empty, false_iff, not_and]; intro _ hny
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · push Not at hy; rw [mem_filter, mem_Icc, Nat.le_floor_iff hy]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨Nat.zero_le n, h.2⟩, h.1⟩⟩

/-- **Abel's summation formula** (partial summation): for any sequence $a : \mathbb{N} \to
\mathbb{C}$, any real numbers $x < y$, and any continuously differentiable function
$\varphi : \mathbb{R} \to \mathbb{C}$ on $[x, y]$,
$$\sum_{x < n \le y} a_n \varphi(n) = A(y)\varphi(y) - A(x)\varphi(x)
  - \int_x^y A(u)\varphi'(u)\,du.$$ -/
theorem Nat.abel_summation (a : ℕ → ℂ) {x y : ℝ} (hxy : x < y) (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc x y)) :
    ∑ n ∈ natIocFinset x y, a n * f n =
      partialSumNat a y * f y - partialSumNat a x * f x -
        ∫ u in x..y, partialSumNat a u * deriv f u := by
  have hd_cont : ContinuousOn (derivWithin f (Set.Icc x y)) (Set.Icc x y) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hxy) le_rfl
  let h : ℝ → ℂ := fun u ↦ derivWithin f (Set.Icc x y) (Set.projIcc x y hxy.le u)
  have hh_cont : Continuous h :=
    hd_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun u ↦ (Set.projIcc x y hxy.le u).2
  let g : ℝ → ℂ := fun t ↦ f x + ∫ u in x..t, h u
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (h t) t := fun t ↦ by
    simpa [g] using (intervalIntegral.integral_hasStrictDerivAt_right
      (hh_cont.intervalIntegrable x t) (hh_cont.stronglyMeasurableAtFilter _ _)
      hh_cont.continuousAt).hasDerivAt.const_add (f x)
  have hg_diff : ∀ t : ℝ, DifferentiableAt ℝ g t := fun t ↦ (hg_hasDeriv t).differentiableAt
  have hg_deriv : deriv g = h := funext fun t ↦ (hg_hasDeriv t).deriv
  have hderiv_eq_ioo : ∀ u ∈ Set.Ioo x y, h u = deriv f u := fun u hu ↦ by
    dsimp [h]
    rw [Set.projIcc_of_mem hxy.le ⟨hu.1.le, hu.2.le⟩,
      derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
  have hg_eq : ∀ t ∈ Set.Icc x y, g t = f t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hxt; · simp [g]
    have hftc : ∫ u in x..t, h u = f t - f x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxt.le
        (hf.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)) (fun u hu ↦ ?_)
        (hh_cont.intervalIntegrable x t)
      have hu_mem : u ∈ Set.Ioo x y := ⟨hu.1, hu.2.trans_le ht.2⟩
      rw [hderiv_eq_ioo u hu_mem]
      exact ((hf.contDiffAt (Icc_mem_nhds hu_mem.1 hu_mem.2)).differentiableAt
        one_ne_zero).hasDerivAt
    dsimp [g]; rw [hftc, add_sub_cancel]
  have hint_neg_zero : ∀ {p q : ℝ}, p ≤ q → q ≤ 0 →
      ∫ u in p..q, partialSumNat a u * deriv f u = 0 ∧
        IntervalIntegrable (fun u ↦ partialSumNat a u * deriv f u) volume p q :=
    fun {p q} hpq hq0 ↦ by
      have hae : (fun u ↦ partialSumNat a u * deriv f u) =ᵐ[volume.restrict (Set.uIoc p q)] 0 := by
        rw [Set.uIoc_of_le hpq]
        refine MeasureTheory.ae_iff.mpr ?_
        have hsub : {u : ℝ | ¬ (partialSumNat a u * deriv f u = 0)} ∩ Set.Ioc p q ⊆ {q} := by
          intro u ⟨hnu, hu⟩
          rcases eq_or_lt_of_le (Set.mem_Ioc.mp hu).2 with rfl | huq
          · exact Set.mem_singleton _
          · exact (hnu (by simp [partialSumNat_of_neg a (huq.trans_le hq0)])).elim
        have hzero : volume ({u : ℝ | ¬ (partialSumNat a u * deriv f u = 0)} ∩ Set.Ioc p q) = 0 :=
          measure_mono_null hsub (measure_singleton q)
        simpa [Measure.restrict_apply₀] using hzero
      exact ⟨by simpa using intervalIntegral.integral_congr_ae_restrict hae,
        IntervalIntegrable.zero.congr_ae hae.symm⟩
  rcases lt_or_ge y 0 with hy | hy
  · have hempty : natIocFinset x y = ∅ := by simp [natIocFinset_def, hy]
    simp [hempty, partialSumNat_of_neg a hy, partialSumNat_of_neg a (hxy.trans hy),
      (hint_neg_zero hxy.le hy.le).1]
  · rcases le_or_gt 0 x with hx | hx
    · have hfin : natIocFinset x y = Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
        ext n; rw [mem_natIocFinset, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff hy]
      have hg_int : IntegrableOn (deriv g) (Set.Icc x y) := hg_deriv ▸ hh_cont.integrableOn_Icc
      have habel := sum_mul_eq_sub_sub_integral_mul a hx hxy.le (fun t _ ↦ hg_diff t) hg_int
      have hsum : ∑ n ∈ natIocFinset x y, a n * f n = ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, g k * a k := by
        rw [hfin]; refine sum_congr rfl fun n hn ↦ ?_
        have hn' : x < (n : ℝ) ∧ (n : ℝ) ≤ y := by rwa [← hfin, mem_natIocFinset] at hn
        rw [hg_eq n ⟨hn'.1.le, hn'.2⟩, mul_comm]
      have hint : ∫ u in x..y, partialSumNat a u * deriv f u =
          ∫ t in Set.Ioc x y, deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k := by
        rw [intervalIntegral.integral_of_le hxy.le]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [Ioo_ae_eq_Ioc] with u hu hmem
        have hu' : u ∈ Set.Ioo x y := hu.mpr hmem
        rw [partialSumNat_of_nonneg a (hx.trans hu'.1.le), hg_deriv, hderiv_eq_ioo u hu', mul_comm]
      rw [hsum, habel, hint, partialSumNat_of_nonneg a hy, partialSumNat_of_nonneg a hx,
        hg_eq y ⟨hxy.le, le_rfl⟩, hg_eq x ⟨le_rfl, hxy.le⟩]; ring
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · have hfin : natIocFinset x 0 = {0} := by
          ext n; rw [mem_natIocFinset, mem_singleton]
          exact ⟨fun ⟨_, hn0⟩ ↦ Nat.eq_zero_of_le_zero (by exact_mod_cast hn0),
            fun h ↦ h ▸ ⟨by simpa using hx, by simp⟩⟩
        simp [hfin, partialSumNat_of_neg a hx, (hint_neg_zero hx.le le_rfl).1]
      · have hfin : natIocFinset x y = Finset.Icc 0 ⌊y⌋₊ := by
          ext n; rw [mem_natIocFinset, mem_Icc, Nat.le_floor_iff hy]
          exact ⟨fun h ↦ ⟨Nat.zero_le n, h.2⟩, fun h ↦ ⟨hx.trans_le (Nat.cast_nonneg n), h.2⟩⟩
        have hg_int0 : IntegrableOn (deriv g) (Set.Icc 0 y) := hg_deriv ▸ hh_cont.integrableOn_Icc
        have habel0 := sum_mul_eq_sub_integral_mul a hy (fun t _ ↦ hg_diff t) hg_int0
        have hsum : ∑ n ∈ natIocFinset x y, a n * f n = ∑ k ∈ Finset.Icc 0 ⌊y⌋₊, g k * a k := by
          rw [hfin]; refine sum_congr rfl fun n hn ↦ ?_
          rw [hg_eq n ⟨hx.le.trans (Nat.cast_nonneg n),
            (Nat.le_floor_iff hy).mp (mem_Icc.mp hn).2⟩, mul_comm]
        have hae_pos : ∀ᵐ u ∂volume.restrict (Set.uIoc 0 y),
            deriv g u * (∑ k ∈ Finset.Icc 0 ⌊u⌋₊, a k) = partialSumNat a u * deriv f u := by
          rw [Set.uIoc_of_le hy]
          refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
          filter_upwards [Ioo_ae_eq_Ioc] with u hu hmem
          have hu' : u ∈ Set.Ioo 0 y := hu.mpr hmem
          rw [partialSumNat_of_nonneg a hu'.1.le, hg_deriv,
            hderiv_eq_ioo u ⟨hx.trans hu'.1, hu'.2⟩, mul_comm]
        have hii_pos : IntervalIntegrable (fun u ↦ partialSumNat a u * deriv f u) volume 0 y :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr
            (integrableOn_mul_sum_Icc a le_rfl hg_int0)).congr_ae hae_pos
        have hint_pos : ∫ u in 0..y, partialSumNat a u * deriv f u =
            ∫ t in Set.Ioc 0 y, deriv g t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k := by
          rw [← intervalIntegral.integral_congr_ae_restrict hae_pos,
            intervalIntegral.integral_of_le hy]
        have hneg := hint_neg_zero hx.le le_rfl
        have hint_split := (intervalIntegral.integral_add_adjacent_intervals hneg.2 hii_pos).symm
        rw [hsum, habel0, hint_split, hneg.1, zero_add, hint_pos, partialSumNat_of_nonneg a hy,
          partialSumNat_of_neg a hx, hg_eq y ⟨hxy.le, le_rfl⟩]; ring


/-! ### 3. Orders of General Linear Groups over Residue Rings -/


private lemma Matrix.isUnit_zmod_prime_pow_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (x : ZMod (p ^ k)) :
    IsUnit x ↔ IsUnit (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) x) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega : 0 < k)]

private lemma Matrix.card_ker_castHom_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Nat.card (RingHom.ker (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p))) =
      p ^ (k - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let π := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  have hmul := AddSubgroup.card_mul_index π.toAddMonoidHom.ker
  have hind : π.toAddMonoidHom.ker.index = p := by
    rw [AddSubgroup.index, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      π.toAddMonoidHom (ZMod.castHom_surjective (dvd_pow_self p (Nat.ne_zero_of_lt hk)))).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card]
  have hcard : Nat.card (ZMod (p ^ k)) = p ^ (k - 1) * p := by
    rw [Nat.card_eq_fintype_card, ZMod.card]; conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
  change Nat.card π.toAddMonoidHom.ker = p ^ (k - 1)
  rw [hind, hcard] at hmul; exact Nat.eq_of_mul_eq_mul_right hp.pos hmul

/-- Reduction modulo $p$ relates the order of $\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ ($p$ prime,
$k \ge 1$) to that of $\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ by the kernel factor
$p^{(k - 1) n^2}$. -/
theorem Matrix.card_GL_zmod_prime_pow_eq_mul_card {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k))) =
      p ^ ((k - 1) * n ^ 2) * Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hk)) (ZMod p)
  let ψ : GL (Fin n) (ZMod (p ^ k)) →* GL (Fin n) (ZMod p) := Matrix.GeneralLinearGroup.map π
  have hsurj : Function.Surjective ψ := fun B ↦ by
    let A : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) := fun i j ↦ ((B i j).val : ZMod (p ^ k))
    have hmap : RingHom.mapMatrix π A = B.val := by
      ext i j; change π ((B i j).val : ZMod (p ^ k)) = B i j
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hdet : π A.det = (B : Matrix (Fin n) (Fin n) (ZMod p)).det := hmap ▸ RingHom.map_det π A
    exact ⟨Matrix.GeneralLinearGroup.mk'' A
      ((isUnit_zmod_prime_pow_iff hp hk A.det).mpr (hdet.symm ▸ B.det.isUnit)),
      by ext i j; exact congr_fun (congr_fun hmap i) j⟩
  have hker_equiv : ψ.ker ≃ (Fin n → Fin n → RingHom.ker π) :=
    { toFun := fun g i j ↦ ⟨g.1.1 i j - (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j, by
        rw [RingHom.mem_ker, map_sub]
        have hmat : (ψ g.1 : Matrix (Fin n) (Fin n) (ZMod p)) = 1 :=
          congrArg Units.val (g.2 : ψ g.1 = 1)
        have hij : π (g.1.1 i j) = (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j :=
          congr_fun (congr_fun hmat i) j
        have hone : π ((1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j) =
            (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j := by simp [Matrix.one_apply]
        rw [hij, hone, sub_self]⟩
      invFun := fun E ↦
        let M : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) :=
          fun i j ↦ (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j + (E i j).1
        have hM_map : RingHom.mapMatrix π M = 1 := by
          ext i j; change π ((1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j + (E i j).1) =
            (1 : Matrix (Fin n) (Fin n) (ZMod p)) i j
          rw [map_add, (E i j).2, add_zero]; simp [Matrix.one_apply]
        have hM_unit : IsUnit M.det := by
          rw [isUnit_zmod_prime_pow_iff hp hk, RingHom.map_det π M, hM_map, Matrix.det_one]
          exact isUnit_one
        ⟨Matrix.GeneralLinearGroup.mk'' M hM_unit, by
          ext i j; exact congr_fun (congr_fun hM_map i) j⟩
      left_inv := fun g ↦ by
        ext i j; change (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j +
            (g.1.1 i j - (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j) = g.1.1 i j; ring
      right_inv := fun E ↦ by
        ext i j; change ((1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j + (E i j).1) -
            (1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j = (E i j).1; ring }
  have hcard_ker : Nat.card ψ.ker = p ^ ((k - 1) * n ^ 2) := by
    rw [Nat.card_congr hker_equiv, Nat.card_fun, Nat.card_fun, Nat.card_fin,
      card_ker_castHom_prime_pow hp hk, ← pow_mul, ← pow_mul, sq]
  rw [← Subgroup.card_mul_index ψ.ker, hcard_ker, Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv]

/-- For any prime $p$, integer $k \ge 1$, and dimension $n \in \mathbb{N}$,
$$|\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})| = p^{(k - 1) n^2} \prod_{i=0}^{n-1} (p^n - p^i).$$ -/
theorem Matrix.card_GL_zmod_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k))) =
      p ^ ((k - 1) * n ^ 2) * ∏ i : Fin n, (p ^ n - p ^ i.val) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [card_GL_zmod_prime_pow_eq_mul_card hp hk n, Matrix.card_GL_field (𝔽 := ZMod p) n, ZMod.card]

/-- At $k = 0$ and $n = 1$,
$\mathrm{GL}_1(\mathbb{Z}/p^0\mathbb{Z}) = \mathrm{GL}_1(\mathbb{Z}/1\mathbb{Z})$
has cardinality $1$, whereas $p^{(0 - 1) \cdot 1^2} (p^1 - p^0) = (p - 1) / p \neq 1$ in
$\mathbb{Q}$ (shown for $p = 2$) and even under truncated subtraction on $\mathbb{N}$ evaluates to
$2 \neq 1$ at $p = 3$. -/
theorem Matrix.card_GL_zmod_prime_pow_zero_counterexample :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧
      Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod (2 ^ 0))) = 1 ∧
      ((2 : ℚ) ^ (((0 : ℤ) - 1) * (1 : ℤ) ^ 2) * ((2 : ℚ) ^ 1 - (2 : ℚ) ^ 0) = 1 / 2) ∧
      ((Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod (2 ^ 0))) : ℚ) ≠
        (2 : ℚ) ^ (((0 : ℤ) - 1) * (1 : ℤ) ^ 2) * ((2 : ℚ) ^ 1 - (2 : ℚ) ^ 0)) ∧
      Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod (3 ^ 0))) = 1 ∧
      3 ^ ((0 - 1) * 1 ^ 2) * (∏ i : Fin 1, (3 ^ 1 - 3 ^ i.val)) ≠
        Nat.card (Matrix.GeneralLinearGroup (Fin 1) (ZMod (3 ^ 0))) := by
  have h1 : Nat.card (GL (Fin 1) (ZMod 1)) = 1 := Nat.card_unique
  refine ⟨Nat.prime_two, Nat.prime_three, by simp, by norm_num,
    by rw [pow_zero, h1]; norm_num, by simp, by rw [pow_zero, h1, Fin.prod_univ_one]; norm_num⟩

/-- Order of $\mathrm{GL}_n(\mathbb{Z}/T\mathbb{Z})$ for any positive modulus $T > 0$ via the
Chinese remainder theorem over the prime factors of $T$. -/
theorem Matrix.card_GL_zmod {T : ℕ} (hT : 0 < T) (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod T)) =
      ∏ p ∈ T.primeFactors,
        (p ^ ((T.factorization p - 1) * n ^ 2) * ∏ i : Fin n, (p ^ n - p ^ i.val)) := by
  let e : GL (Fin n) (ZMod T) ≃*
      ∀ p : T.primeFactors, GL (Fin n) (ZMod (p.1 ^ T.factorization p.1)) :=
    (Matrix.GeneralLinearGroup.mapEquiv (Fin n) (ZMod.equivPi (n := T) hT.ne')).trans
      (Matrix.GeneralLinearGroup.piEquiv fun p : T.primeFactors ↦ ZMod (p.1 ^ T.factorization p.1))
  rw [Nat.card_congr e.toEquiv, Nat.card_pi, Finset.prod_coe_sort T.primeFactors
    (fun p ↦ Nat.card (GL (Fin n) (ZMod (p ^ T.factorization p))))]
  exact Finset.prod_congr rfl fun p hp ↦ card_GL_zmod_prime_pow
    (Nat.prime_of_mem_primeFactors hp) ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hT.ne' (Nat.dvd_of_mem_primeFactors hp)) n

/-- Explicit canonical-factorization form of $|\mathrm{GL}_n(\mathbb{Z}/T\mathbb{Z})|$ when
$T = \prod_{j=0}^{k-1} p_j^{t_j}$ for pairwise distinct primes $p_j$ and exponents $t_j \ge 1$. -/
theorem Matrix.card_GL_zmod_of_prod_prime_pow {k : ℕ} {p t : Fin k → ℕ} {T : ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (ht : ∀ j, 1 ≤ t j)
    (hT : T = ∏ j : Fin k, p j ^ t j) (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod T)) =
      ∏ j : Fin k, (p j ^ ((t j - 1) * n ^ 2) * ∏ i : Fin n, (p j ^ n - p j ^ i.val)) := by
  subst hT
  have hcop : Pairwise (Function.onFun Nat.Coprime fun j : Fin k ↦ p j ^ t j) := fun i j hij ↦
    ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)).pow (t i) (t j)
  let e : GL (Fin n) (ZMod (∏ j : Fin k, p j ^ t j)) ≃*
      ∀ j : Fin k, GL (Fin n) (ZMod (p j ^ t j)) :=
    (Matrix.GeneralLinearGroup.mapEquiv (Fin n) (ZMod.prodEquivPi _ hcop)).trans
      (Matrix.GeneralLinearGroup.piEquiv fun j : Fin k ↦ ZMod (p j ^ t j))
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  exact Finset.prod_congr rfl fun j _ ↦ card_GL_zmod_prime_pow (hp j) (ht j) n


/-! ### 4. Niven's Constant and Average Maximal Prime-Exponent Asymptotics -/


open scoped ArithmeticFunction.Moebius

private lemma Nat.card_filter_dvd_Icc {a x : ℕ} (ha : 0 < a) :
    ((Finset.Icc 1 x).filter (fun m ↦ a ∣ m)).card = x / a := by
  have hflt : (Finset.Icc 1 x).filter (fun m ↦ a ∣ m) =
      (Finset.Icc 1 (x / a)).image (fun j ↦ a * j) := by
    ext m; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
    · rintro ⟨⟨hm1, hmx⟩, ⟨j, rfl⟩⟩
      have hj1 : 1 ≤ j := by rcases eq_or_ne j 0 with rfl | hj0 <;> [simp at hm1; omega]
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, (Nat.le_div_iff_mul_le ha).mpr (mul_comm a j ▸ hmx)⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩; rw [Finset.mem_Icc] at hj
      exact ⟨⟨Nat.mul_pos ha hj.1, mul_comm a j ▸ (Nat.le_div_iff_mul_le ha).mp hj.2⟩,
        dvd_mul_right a j⟩
  rw [hflt, Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne'),
    Nat.card_Icc, Nat.add_sub_cancel]

private lemma Nat.sum_Icc_two_eq_sum_range (x : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 2 x, f d = ∑ n ∈ Finset.range (x - 1), f (n + 2) := by
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hempty : Finset.Icc 2 x = ∅ := by
      ext y; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hempty, show x - 1 = 0 by omega]
  · refine Finset.sum_nbij (fun d ↦ d - 2)
      (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
      (fun d₁ hd₁ d₂ hd₂ (h : d₁ - 2 = d₂ - 2) ↦ by
        have := Finset.mem_Icc.mp hd₁; have := Finset.mem_Icc.mp hd₂; omega)
      (fun n hn ↦ ⟨n + 2, Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hn; omega⟩, Nat.add_sub_cancel n 2⟩)
      (fun d hd ↦ congrArg f (by have := Finset.mem_Icc.mp hd; omega))

private lemma Nat.summable_one_div_nat_add_two_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ ↦ 1 / ((n + 2 : ℝ) ^ k)) :=
  ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < k)).comp_injective
    (fun a b (h : a + 2 = b + 2) ↦ by omega)).congr fun n ↦ by
      simp [Function.comp_apply, Nat.cast_add]

private lemma Nat.tsum_one_div_nat_add_two_sq_le_one :
    ∑' n : ℕ, (1 / ((n + 2 : ℝ) ^ 2)) ≤ 1 := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  have htele : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) = 1 - 1 / (M + 1 : ℝ) := fun M ↦ by
    induction M with | zero => simp | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  calc ∑ n ∈ Finset.range N, (1 / ((n + 2 : ℝ) ^ 2))
      ≤ ∑ n ∈ Finset.range N, (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := Finset.sum_le_sum fun n _ ↦ by
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    _ = 1 - 1 / (N + 1 : ℝ) := htele N
    _ ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (N + 1 : ℝ) by positivity]

private lemma Nat.tsum_one_div_nat_add_two_pow_le {k : ℕ} (hk : 2 ≤ k) :
    ∑' n : ℕ, 1 / ((n + 2 : ℝ) ^ k) ≤ (1 / 2 : ℝ) ^ (k - 2) := by
  have hs_pow := summable_one_div_nat_add_two_pow hk
  have hs_sq := (summable_one_div_nat_add_two_pow le_rfl).mul_left ((1 / 2 : ℝ) ^ (k - 2))
  have hterm_le : ∀ n : ℕ,
      1 / ((n + 2 : ℝ) ^ k) ≤ (1 / 2 : ℝ) ^ (k - 2) * (1 / ((n + 2 : ℝ) ^ 2)) := fun n ↦ by
    rw [show 1 / ((n + 2 : ℝ) ^ k) = (1 / (n + 2 : ℝ)) ^ (k - 2) * (1 / (n + 2 : ℝ) ^ 2) by
      rw [one_div_pow, one_div_mul_one_div, ← pow_add, show (k - 2) + 2 = k by omega]]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith [show (0 : ℝ) ≤ n by positivity]))
      (k - 2)) (by positivity)
  calc ∑' n : ℕ, 1 / ((n + 2 : ℝ) ^ k)
      ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (k - 2) * (1 / ((n + 2 : ℝ) ^ 2)) :=
        hs_pow.tsum_le_tsum hterm_le hs_sq
    _ = (1 / 2 : ℝ) ^ (k - 2) * ∑' n : ℕ, (1 / ((n + 2 : ℝ) ^ 2)) := tsum_mul_left
    _ ≤ (1 / 2 : ℝ) ^ (k - 2) := (mul_le_mul_of_nonneg_left
        tsum_one_div_nat_add_two_sq_le_one (by positivity)).trans_eq (mul_one _)

private lemma Nat.one_lt_riemannZeta_re_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    1 < (riemannZeta (k : ℂ)).re := by
  have hk_c : 1 < (k : ℂ).re := by
    simpa using (show (1 : ℝ) < k by exact_mod_cast (by omega : 1 < k))
  have hs1_c : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (k : ℂ)) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hk_c).comp_injective Nat.succ_injective
    exact h.congr fun n ↦ by simp [Function.comp_apply, Nat.cast_add]
  have hz_eq : riemannZeta (k : ℂ) = 1 + ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ (k : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hk_c, hs1_c.tsum_eq_zero_add]
    have hshift : ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + 1) ^ (k : ℂ) =
        ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ (k : ℂ) :=
      tsum_congr fun n ↦ by push_cast; ring_nf
    rw [← hshift]; simp
  have hs_re : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 2) ^ (k : ℂ)) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hk_c).comp_injective
      (fun a b (hab : a + 2 = b + 2) ↦ by omega)
    exact h.congr fun n ↦ by simp [Function.comp_apply, Nat.cast_add]
  have hz_re : (riemannZeta (k : ℂ)).re = 1 + ∑' n : ℕ, 1 / ((n + 2 : ℝ) ^ k) := by
    rw [hz_eq, Complex.add_re, Complex.one_re, ← Complex.reCLM_apply,
      Complex.reCLM.map_tsum hs_re]
    congr 1; refine tsum_congr fun n ↦ ?_
    have hc : ((n : ℂ) + 2) ^ (k : ℂ) = (((n + 2 : ℝ) ^ k : ℝ) : ℂ) := by
      rw [Complex.cpow_natCast]; push_cast; ring
    rw [Complex.reCLM_apply, hc, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hz_re]
  have h0_pos : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 2) ^ k := by positivity
  have hpos := lt_of_lt_of_le h0_pos
    ((summable_one_div_nat_add_two_pow hk).le_tsum 0 fun _ _ ↦ by positivity)
  linarith

private lemma Nat.one_sub_inv_riemannZeta_re_eq {k : ℕ} (hk : 2 ≤ k) :
    1 - 1 / (riemannZeta (k : ℂ)).re =
      - ∑' n : ℕ, (μ (n + 2) : ℝ) / ((n + 2 : ℝ) ^ k) := by
  have hk_r : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hk_c : 1 < (k : ℂ).re := by simpa using hk_r
  have hz_im : (riemannZeta (k : ℂ)).im = 0 := by
    simpa using riemannZeta_im_eq_zero_of_one_lt hk_r
  have hz_real : riemannZeta (k : ℂ) = ((riemannZeta (k : ℂ)).re : ℂ) := Complex.ext rfl hz_im
  have hinv_re : (1 / riemannZeta (k : ℂ)).re = 1 / (riemannZeta (k : ℂ)).re := by
    conv_lhs => rw [hz_real, ← Complex.ofReal_one, ← Complex.ofReal_div]
    exact Complex.ofReal_re _
  have hm : riemannZeta (k : ℂ) * LSeries (fun n ↦ (μ n : ℂ)) (k : ℂ) = 1 :=
    (LSeries_one_eq_riemannZeta hk_c) ▸ LSeries_one_mul_Lseries_moebius hk_c
  have hLmu : LSeries (fun n ↦ (μ n : ℂ)) (k : ℂ) = 1 / riemannZeta (k : ℂ) :=
    eq_one_div_of_mul_eq_one_right hm
  have hmu_summ : Summable (fun n : ℕ ↦ LSeries.term (fun m ↦ (μ m : ℂ)) (k : ℂ) n) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hk_c
  have hLmu_re : (LSeries (fun n ↦ (μ n : ℂ)) (k : ℂ)).re =
      ∑' n : ℕ, if n = 0 then 0 else (μ n : ℝ) / (n : ℝ) ^ k := by
    rw [LSeries, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hmu_summ]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn <;> [simp [LSeries.term]; skip]
    simp [LSeries.term, hn, Complex.cpow_natCast]; norm_cast
  have hs_real : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (μ n : ℝ) / (n : ℝ) ^ k) := by
    refine Summable.of_norm_bounded
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k)) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn; · simp
    simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ k)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) (by positivity)
  have hs1 : Summable (fun n : ℕ ↦
      if n + 1 = 0 then (0 : ℝ) else (μ (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k) :=
    hs_real.comp_injective Nat.succ_injective
  rw [← hinv_re, ← hLmu, hLmu_re, hs_real.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, one_pow, div_one, zero_add]
  have hshift : (∑' n : ℕ, (μ (n + 1 + 1) : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ^ k) =
      ∑' n : ℕ, (μ (n + 2) : ℝ) / ((n + 2 : ℝ) ^ k) :=
    tsum_congr fun n ↦ by push_cast; ring_nf
  rw [← hshift]; ring

private lemma Nat.summable_geom_sub_two :
    Summable (fun k : {k : ℕ // 2 ≤ k} ↦ (1 / 2 : ℝ) ^ (k.1 - 2)) := by
  have hsub : Summable (fun k : {k : ℕ // 2 ≤ k} ↦ (1 / 2 : ℝ) ^ k.1) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).subtype _
  refine (hsub.mul_left 4).congr fun k ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' k.2
  rw [hm, show m + 2 - 2 = m by omega, pow_add]; ring

/-- Summability of the terms $1 - 1 / \zeta(k)$ for $k \ge 2$ defining Niven's constant. -/
theorem Nat.summable_nivenConstant_term :
    Summable (fun k : {k : ℕ // 2 ≤ k} ↦ 1 - 1 / (riemannZeta (k.1 : ℂ)).re) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) summable_geom_sub_two
  · have hz := one_lt_riemannZeta_re_of_two_le k.2
    linarith [(div_le_one (by linarith)).mpr hz.le]
  · rw [one_sub_inv_riemannZeta_re_eq k.2]
    have hs_pow := summable_one_div_nat_add_two_pow k.2
    have hle_term : ∀ n : ℕ, ‖(μ (n + 2) : ℝ) / ((n + 2 : ℝ) ^ k.1)‖ ≤
        1 / ((n + 2 : ℝ) ^ k.1) := fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n + 2 : ℝ) ^ k.1)]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 2)) (by positivity)
    have hs_tail := Summable.of_norm_bounded hs_pow hle_term
    exact ((neg_le_abs _).trans (norm_tsum_le_tsum_norm hs_tail.norm)).trans
      ((hs_tail.norm.tsum_le_tsum hle_term hs_pow).trans (tsum_one_div_nat_add_two_pow_le k.2))

/-- **Niven's constant** $C = 1 + \sum_{k=2}^{\infty} \bigl(1 - \frac{1}{\zeta(k)}\bigr)
\approx 1.705211\dots$, the average order of `Nat.maxPrimeFacExp`. -/
noncomputable def nivenConstant : ℝ :=
  1 + ∑' k : {k : ℕ // 2 ≤ k}, (1 - 1 / (riemannZeta (k.1 : ℂ)).re)

/-- Definitional unfolding of `Nat.nivenConstant`. -/
theorem Nat.nivenConstant_def :
    nivenConstant = 1 + ∑' k : {k : ℕ // 2 ≤ k}, (1 - 1 / (riemannZeta (k.1 : ℂ)).re) := rfl

/-- Niven's constant is strictly greater than $1$. -/
theorem Nat.one_lt_nivenConstant : 1 < nivenConstant := by
  rw [nivenConstant_def]
  have hz2 := one_lt_riemannZeta_re_of_two_le (k := 2) le_rfl
  have h2 : 0 < 1 - 1 / (riemannZeta ((⟨2, le_rfl⟩ : {k : ℕ // 2 ≤ k}).1 : ℂ)).re := by
    change 0 < 1 - 1 / (riemannZeta ((2 : ℕ) : ℂ)).re
    linarith [(div_lt_one (by linarith)).mpr hz2]
  have hle := summable_nivenConstant_term.le_tsum ⟨2, le_rfl⟩ fun k _ ↦ by
    have hz := one_lt_riemannZeta_re_of_two_le k.2
    linarith [(div_le_one (by linarith)).mpr hz.le]
  linarith

private lemma Nat.isKFree_indicator_eq_sum_moebius {k m : ℕ}
    [Decidable (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m)] (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (if ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m then (1 : ℝ) else 0) =
      ∑ d ∈ m.divisors, if d ^ k ∣ m then (μ d : ℝ) else 0 := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d ↦ if d = 0 then 0 else if d ^ k ∣ m then (1 : ℝ) else 0, by simp⟩
  have hf_mul : f.IsMultiplicative := ⟨by simp [f], fun {a b} hab ↦ by
    rcases eq_or_ne a 0 with rfl | ha; · simp [f]
    rcases eq_or_ne b 0 with rfl | hb; · simp [f]
    simp only [f, ArithmeticFunction.coe_mk, mul_eq_zero, ha, hb, or_self, ↓reduceIte]
    have hdvd : (a * b) ^ k ∣ m ↔ a ^ k ∣ m ∧ b ^ k ∣ m := by
      rw [mul_pow]
      exact ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ (hab.pow k k).mul_dvd_of_dvd_of_dvd h1 h2⟩
    by_cases h1 : a ^ k ∣ m <;> by_cases h2 : b ^ k ∣ m <;> simp [hdvd, h1, h2]⟩
  have hsum1 : (∑ d ∈ m.divisors, if d ^ k ∣ m then (μ d : ℝ) else 0) =
      ∑ d ∈ m.divisors, (μ d : ℝ) * f d := Finset.sum_congr rfl fun d hd ↦ by
    simp only [f, ArithmeticFunction.coe_mk, (Nat.pos_of_mem_divisors hd).ne', ↓reduceIte]
    split_ifs <;> simp
  have hprod : ∑ d ∈ m.divisors, (μ d : ℝ) * f d =
      ∏ p ∈ m.primeFactors, (if p ^ k ∣ m then (0 : ℝ) else 1) := by
    rw [← hf_mul.prodPrimeFactors_one_sub f (by omega)]
    exact Finset.prod_congr rfl fun p hp ↦ by
      simp only [f, ArithmeticFunction.coe_mk, (Nat.pos_of_mem_primeFactors hp).ne', ↓reduceIte]
      by_cases hp' : p ^ k ∣ m <;> simp [hp']
  rw [hsum1, hprod]
  by_cases hfree : ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hfree).elim]
    exact (Finset.prod_eq_one fun p hp ↦ ite_eq_right_iff.mpr fun hdvd ↦
      (hfree p (Nat.prime_of_mem_primeFactors hp) hdvd).elim).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ (hfree h).elim]
    push Not at hfree; obtain ⟨p, hp, hpk⟩ := hfree
    exact (Finset.prod_eq_zero
      (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by omega)) hpk, by omega⟩)
      (by simp [hpk])).symm

private lemma Nat.sum_Icc_kFree_count_eq_sum_moebius_floor (n k : ℕ) (hk : 2 ≤ k) :
    (#((Finset.Icc 1 n).filter (fun m ↦ k ≤ maxPrimeFacExp m)) : ℝ) =
      (n : ℝ) - ∑ d ∈ Finset.Icc 1 n, (μ d : ℝ) * ((n / d ^ k : ℕ) : ℝ) := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 n)
    (fun m ↦ k ≤ maxPrimeFacExp m)
  have hsum_ind : ∑ m ∈ Finset.Icc 1 n,
      (if ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m then (1 : ℝ) else 0) =
      (#((Finset.Icc 1 n).filter (fun m ↦ ¬ k ≤ maxPrimeFacExp m)) : ℝ) := by
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hiff : (¬ k ≤ maxPrimeFacExp m) ↔ (∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m) := by
      rw [not_le, maxPrimeFacExp_lt_iff (Finset.mem_Icc.mp hm).1 (by omega)]
    rw [ite_congr (propext hiff.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hcompl : (#((Finset.Icc 1 n).filter (fun m ↦ k ≤ maxPrimeFacExp m)) : ℝ) =
      (n : ℝ) - ∑ m ∈ Finset.Icc 1 n,
        (if ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m then (1 : ℝ) else 0) := by
    rw [hsum_ind]
    have hreal : ((#((Finset.Icc 1 n).filter (fun m ↦ k ≤ maxPrimeFacExp m)) +
        #((Finset.Icc 1 n).filter (fun m ↦ ¬ k ≤ maxPrimeFacExp m)) : ℕ) : ℝ) = n := by
      exact_mod_cast hpart.trans (by simp : (Finset.Icc 1 n).card = n)
    push_cast at hreal; linarith
  rw [hcompl]; congr 1
  have h1 : ∀ m ∈ Finset.Icc 1 n,
      (if ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m then (1 : ℝ) else 0) =
        ∑ d ∈ Finset.Icc 1 n, (if d ^ k ∣ m then (μ d : ℝ) else 0) := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hm_n⟩
    rw [isKFree_indicator_eq_sum_moebius hk hm1, ← Finset.sum_filter, ← Finset.sum_filter]
    exact Finset.sum_subset (fun d hd ↦ by
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.pos_of_dvd_of_pos hd.1.1 (by omega), (Nat.le_of_dvd (by omega) hd.1.1).trans hm_n⟩,
          hd.2⟩) (fun d hd hnot ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hd
        exact (hnot (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_trans (dvd_pow_self d (by omega)) hd.2, by omega⟩, hd.2⟩)).elim)
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [← Finset.sum_filter, Finset.sum_const,
      card_filter_dvd_Icc (Nat.pow_pos (Finset.mem_Icc.mp hd).1), nsmul_eq_mul, mul_comm]

private lemma Nat.sum_Icc_maxPrimeFacExp_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (maxPrimeFacExp m : ℝ) =
      (n : ℝ) - 1 + ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 1),
        (#((Finset.Icc 1 n).filter (fun m ↦ k ≤ maxPrimeFacExp m)) : ℝ) := by
  have hlog : ∀ m ∈ Finset.Icc 1 n, maxPrimeFacExp m ≤ Nat.log 2 n + 1 := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
    rw [← Nat.lt_succ_iff, maxPrimeFacExp_lt_iff hm1 (by omega)]
    intro p hp hdvd
    exact ((Nat.lt_pow_succ_log_self one_lt_two n).trans_le ((Nat.pow_le_pow_right (by omega)
      (by omega : Nat.log 2 n + 1 ≤ Nat.log 2 n + 2)).trans ((Nat.pow_le_pow_left hp.two_le
        (Nat.log 2 n + 2)).trans ((Nat.le_of_dvd hm1 hdvd).trans hmn)))).false.elim
  have hnat_m : ∀ m ∈ Finset.Icc 1 n,
      maxPrimeFacExp m = (if 2 ≤ m then 1 else 0) +
        ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 1), if k ≤ maxPrimeFacExp m then 1 else 0 :=
    fun m hm ↦ by
      by_cases hm2 : 2 ≤ m
      · have h1 : 1 ≤ maxPrimeFacExp m := one_le_maxPrimeFacExp_iff.mpr hm2
        have hflt : (Finset.Icc 2 (Nat.log 2 n + 1)).filter (fun k ↦ k ≤ maxPrimeFacExp m) =
            Finset.Icc 2 (maxPrimeFacExp m) := by
          ext k; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans (hlog m hm)⟩, h.2⟩⟩
        simp only [hm2, ↓reduceIte, ← Finset.sum_filter, hflt, Finset.sum_const, Nat.card_Icc,
          smul_eq_mul, mul_one]; omega
      · obtain rfl : m = 1 := by have := (Finset.mem_Icc.mp hm).1; omega
        simp [maxPrimeFacExp_one]
  have hsum_real : ∑ m ∈ Finset.Icc 1 n, (maxPrimeFacExp m : ℝ) =
      (∑ m ∈ Finset.Icc 1 n, (if 2 ≤ m then (1 : ℝ) else 0)) +
        ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 2 (Nat.log 2 n + 1),
          (if k ≤ maxPrimeFacExp m then (1 : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ by
      have h_eq := congrArg (Nat.cast (R := ℝ)) (hnat_m m hm); push_cast at h_eq; exact h_eq
  have hfirst : (∑ m ∈ Finset.Icc 1 n, (if 2 ≤ m then (1 : ℝ) else 0)) = (n : ℝ) - 1 := by
    have hflt : (Finset.Icc 1 n).filter (fun m ↦ 2 ≤ m) = Finset.Icc 2 n := by
      ext m; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hflt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show n + 1 - 2 = n - 1 by omega, Nat.cast_sub hn, Nat.cast_one]
  rw [hsum_real, hfirst, Finset.sum_comm]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.card_filter]; push_cast; rfl

private lemma Nat.tendsto_avg_kFree_excess {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦
      (#((Finset.Icc 1 n).filter (fun m ↦ k ≤ maxPrimeFacExp m)) : ℝ) / (n : ℝ))
      atTop (𝓝 (1 - 1 / (riemannZeta (k : ℂ)).re)) := by
  let g : ℕ → ℕ → ℝ := fun n d ↦
    if d ∈ Finset.Icc 1 n then (μ d : ℝ) * (((n / d ^ k : ℕ) : ℝ) / (n : ℝ)) else 0
  let glim : ℕ → ℝ := fun d ↦
    if 2 ≤ d then (μ d : ℝ) / (d : ℝ) ^ k else if d = 1 then 1 else 0
  have hrew : ∀ n : ℕ, 1 ≤ n →
      (#((Finset.Icc 1 n).filter (fun m ↦ k ≤ maxPrimeFacExp m)) : ℝ) / (n : ℝ) =
        1 - ∑' d : ℕ, g n d := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [sum_Icc_kFree_count_eq_sum_moebius_floor n k hk, sub_div, div_self hn_pos.ne']; congr 1
    rw [tsum_eq_sum (s := Finset.Icc 1 n) (fun d hd ↦ by
      dsimp [g]; rw [ite_eq_right_iff]; exact fun h ↦ (hd h).elim), Finset.sum_div]
    exact Finset.sum_congr rfl fun d hd ↦ by dsimp [g]; simp only [hd, ↓reduceIte, mul_div_assoc]
  have hbound_sum : Summable (fun d : ℕ ↦ if d = 0 then (0 : ℝ) else 1 / (d : ℝ) ^ k) :=
    Summable.of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity)
      (fun d ↦ by split_ifs with hd <;> [simp [hd]; exact le_rfl])
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k))
  have h_pt : ∀ d : ℕ, Tendsto (fun n ↦ g n d) atTop (𝓝 (glim d)) := fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [show (fun n ↦ g n 0) = fun _ ↦ 0 from funext fun n ↦ by simp [g],
        show glim 0 = 0 from by simp [glim]]; exact tendsto_const_nhds
    have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := by positivity
    have hev : ∀ᶠ n : ℕ in atTop, g n d = (μ d : ℝ) * (((n / d ^ k : ℕ) : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (max 1 d)] with n hn
      have hmem : d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero hd0, (le_max_right 1 d).trans hn⟩
      dsimp [g]; simp only [hmem, ↓reduceIte]
    have hdiv : Tendsto (fun n : ℕ ↦ ((n / d ^ k : ℕ) : ℝ) / (n : ℝ))
        atTop (𝓝 (1 / (d : ℝ) ^ k)) := by
      have hlo : ∀ᶠ n : ℕ in atTop, (1 / (d : ℝ) ^ k) - 1 / (n : ℝ) ≤
          ((n / d ^ k : ℕ) : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hmod : (n : ℝ) = (d : ℝ) ^ k * ((n / d ^ k : ℕ) : ℝ) + ((n % d ^ k : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod n (d ^ k)).symm
        have hlt : ((n % d ^ k : ℕ) : ℝ) < (d : ℝ) ^ k := by
          exact_mod_cast Nat.mod_lt n (Nat.pow_pos (Nat.pos_of_ne_zero hd0))
        have h1 : (n : ℝ) / (d : ℝ) ^ k - 1 ≤ ((n / d ^ k : ℕ) : ℝ) := by
          rw [sub_le_iff_le_add, div_le_iff₀ hdk_pos]; linarith
        exact (by field_simp : 1 / (d : ℝ) ^ k - 1 / (n : ℝ) =
          ((n : ℝ) / (d : ℝ) ^ k - 1) / (n : ℝ)).trans_le (div_le_div_of_nonneg_right h1 hn_pos.le)
      have hhi : ∀ᶠ n : ℕ in atTop, ((n / d ^ k : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (d : ℝ) ^ k := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) hdk_pos, one_mul]
        exact_mod_cast Nat.div_mul_le_self n (d ^ k)
      have hsub0 : Tendsto (fun n : ℕ ↦ 1 / (d : ℝ) ^ k - 1 / (n : ℝ))
          atTop (𝓝 (1 / (d : ℝ) ^ k)) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := 1 / (d : ℝ) ^ k)).sub tendsto_one_div_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub0 tendsto_const_nhds hlo hhi
    have hlim_eq : glim d = (μ d : ℝ) * (1 / (d : ℝ) ^ k) := by
      rcases eq_or_ne d 1 with rfl | hd1 <;> [simp [glim]; simp [glim, show 2 ≤ d by omega,
        div_eq_mul_inv]]
    rw [hlim_eq]; exact (tendsto_const_nhds.mul hdiv).congr' (hev.mono fun _ hn ↦ hn.symm)
  have h_dom : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      ‖g n d‖ ≤ if d = 0 then (0 : ℝ) else 1 / (d : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn d
    by_cases hd0 : d = 0; · subst hd0; simp [g]
    simp only [hd0, ↓reduceIte, g]; split_ifs with hmem
    · have hfrac_nn : 0 ≤ ((n / d ^ k : ℕ) : ℝ) / (n : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfrac_nn]
      have hmu1 : |(μ d : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hfrac : ((n / d ^ k : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (d : ℝ) ^ k := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) (by positivity), one_mul]
        exact_mod_cast Nat.div_mul_le_self n (d ^ k)
      exact (mul_le_mul_of_nonneg_right hmu1 hfrac_nn).trans (by linarith)
    · simp only [norm_zero]; positivity
  have htsum_tend := tendsto_tsum_of_dominated_convergence hbound_sum h_pt h_dom
  have hglim_sum : Summable glim := Summable.of_norm_bounded hbound_sum fun d ↦ by
    rcases eq_or_ne d 0 with rfl | hd0; · simp [glim]
    rcases eq_or_ne d 1 with rfl | hd1; · simp [glim]
    simp only [hd0, glim, show 2 ≤ d by omega, ↓reduceIte, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ k)]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)) (by positivity)
  have hglim_eq : 1 - ∑' d : ℕ, glim d = 1 - 1 / (riemannZeta (k : ℂ)).re := by
    rw [one_sub_inv_riemannZeta_re_eq hk]
    have hs1 : Summable (fun d : ℕ ↦ glim (d + 1)) := hglim_sum.comp_injective Nat.succ_injective
    have h0 : ∑' d : ℕ, glim d = 1 + ∑' d : ℕ, (μ (d + 2) : ℝ) / ((d + 2 : ℝ) ^ k) := by
      rw [hglim_sum.tsum_eq_zero_add, hs1.tsum_eq_zero_add, show glim 0 = 0 from by simp [glim],
        zero_add, show glim 1 = 1 from by simp [glim]]
      congr 1; exact tsum_congr fun d ↦ by simp [glim, show 2 ≤ d + 1 + 1 by omega]; ring_nf
    rw [h0]; ring
  rw [← hglim_eq]
  refine (tendsto_const_nhds.sub htsum_tend).congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn; exact (hrew n hn).symm

/-- **Average maximal prime-exponent theorem**:
$$\lim_{n \to \infty} \frac{1}{n} \sum_{k=1}^{n} H(k) = C,$$
where $C = \mathrm{nivenConstant} = 1 + \sum_{k=2}^{\infty}(1 - 1/\zeta(k))$. -/
theorem Nat.tendsto_avg_maxPrimeFacExp_nivenConstant :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (maxPrimeFacExp k : ℝ))
      atTop (𝓝 nivenConstant) := by
  let f : ℕ → {k : ℕ // 2 ≤ k} → ℝ := fun n k ↦ if k.1 ≤ Nat.log 2 n + 1 then
    (#((Finset.Icc 1 n).filter (fun m ↦ k.1 ≤ maxPrimeFacExp m)) : ℝ) / (n : ℝ) else 0
  let g : {k : ℕ // 2 ≤ k} → ℝ := fun k ↦ 1 - 1 / (riemannZeta (k.1 : ℂ)).re
  let bound : {k : ℕ // 2 ≤ k} → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k.1 - 2)
  have hpt : ∀ k : {k : ℕ // 2 ≤ k}, Tendsto (fun n ↦ f n k) atTop (𝓝 (g k)) := fun k ↦ by
    have hev : ∀ᶠ n : ℕ in atTop, f n k =
        (#((Finset.Icc 1 n).filter (fun m ↦ k.1 ≤ maxPrimeFacExp m)) : ℝ) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (2 ^ k.1)] with n hn
      simp [f, show k.1 ≤ Nat.log 2 n + 1 by have := Nat.le_log_of_pow_le one_lt_two hn; omega]
    exact (tendsto_avg_kFree_excess k.2).congr' (hev.mono fun _ h ↦ h.symm)
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ k : {k : ℕ // 2 ≤ k}, ‖f n k‖ ≤ bound k := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn k
    by_cases hle : k.1 ≤ Nat.log 2 n + 1
    · rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [f, hle, ↓reduceIte]; positivity)]
      simp only [f, hle, ↓reduceIte]; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]
      have hsub : (Finset.Icc 1 n).filter (fun m ↦ k.1 ≤ maxPrimeFacExp m) ⊆
          (Finset.Icc 2 n).biUnion fun d ↦ (Finset.Icc 1 n).filter (fun m ↦ d ^ k.1 ∣ m) := by
        intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨p, hp, hpk⟩ := (le_maxPrimeFacExp_iff hm.1.1 (by omega)).mp hm.2
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le,
            (Nat.le_of_dvd hm.1.1 (dvd_trans (dvd_pow_self p (by omega)) hpk)).trans hm.1.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm.1, hpk⟩⟩
      have hcard_le : ((Finset.Icc 1 n).filter (fun m ↦ k.1 ≤ maxPrimeFacExp m)).card ≤
          ∑ d ∈ Finset.Icc 2 n, n / d ^ k.1 :=
        (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d hd ↦
          (card_filter_dvd_Icc (Nat.pow_pos (by have := (Finset.mem_Icc.mp hd).1; omega))).le))
      have hsum_real : (#((Finset.Icc 1 n).filter (fun m ↦ k.1 ≤ maxPrimeFacExp m)) : ℝ) ≤
          (n : ℝ) * ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d : ℝ) ^ k.1 := by
        calc (#((Finset.Icc 1 n).filter (fun m ↦ k.1 ≤ maxPrimeFacExp m)) : ℝ)
            ≤ ∑ d ∈ Finset.Icc 2 n, ((n / d ^ k.1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          _ ≤ ∑ d ∈ Finset.Icc 2 n, (n : ℝ) / (d : ℝ) ^ k.1 := Finset.sum_le_sum fun d hd ↦ by
              rw [le_div_iff₀ (by have := (Finset.mem_Icc.mp hd).1; positivity)]
              exact_mod_cast Nat.div_mul_le_self n (d ^ k.1)
          _ = (n : ℝ) * ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d : ℝ) ^ k.1 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have htail_le : ∑ d ∈ Finset.Icc 2 n, (1 : ℝ) / (d : ℝ) ^ k.1 ≤ bound k := by
        rw [sum_Icc_two_eq_sum_range n (fun d ↦ (1 : ℝ) / (d : ℝ) ^ k.1)]
        simp_rw [show ∀ m : ℕ, (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ k.1 = 1 / ((m + 2 : ℝ) ^ k.1) from
          fun m ↦ by push_cast; rfl]
        exact ((summable_one_div_nat_add_two_pow k.2).sum_le_tsum _ fun _ _ ↦ by positivity).trans
          (tsum_one_div_nat_add_two_pow_le k.2)
      exact hsum_real.trans ((mul_le_mul_of_nonneg_left htail_le hn_pos.le).trans_eq (mul_comm _ _))
    · simp only [f, hle, ↓reduceIte, norm_zero, bound]; positivity
  have htsum_tend := tendsto_tsum_of_dominated_convergence summable_geom_sub_two hpt hdom
  have hrew : ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n, (maxPrimeFacExp m : ℝ) =
        (1 - 1 / (n : ℝ)) + ∑' k : {k : ℕ // 2 ≤ k}, f n k := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [sum_Icc_maxPrimeFacExp_eq n hn, mul_add, mul_sub, one_div_mul_cancel hn_pos.ne',
      mul_one, Finset.mul_sum]; congr 1
    let S : Finset {k : ℕ // 2 ≤ k} := (Finset.Icc 2 (Nat.log 2 n + 1)).attach.map
      ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by
      have hk_not : ¬ k.1 ≤ Nat.log 2 n + 1 := fun hle ↦ hk (by
        simp only [S, Finset.mem_map, Finset.mem_attach, Subtype.exists, true_and]
        exact ⟨k.1, Finset.mem_Icc.mpr ⟨k.2, hle⟩, rfl⟩)
      simp [f, hk_not]), Finset.sum_map]
    refine (Finset.sum_attach (Finset.Icc 2 (Nat.log 2 n + 1)) (fun k ↦
      (1 / (n : ℝ)) * (#((Finset.Icc 1 n).filter (fun m ↦ k ≤ maxPrimeFacExp m)) : ℝ))).symm.trans
      (Finset.sum_congr rfl fun x _ ↦ ?_)
    have hle : x.1 ≤ Nat.log 2 n + 1 := (Finset.mem_Icc.mp x.2).2
    change (1 / (n : ℝ)) * (#((Finset.Icc 1 n).filter (fun m ↦ x.1 ≤ maxPrimeFacExp m)) : ℝ) =
      f n ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩
    simp only [f, hle, ↓reduceIte]
    ring
  rw [nivenConstant_def]
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  exact (h1.add htsum_tend).congr' (hrew.mono fun _ h ↦ h.symm)


/-! ### 5. Logarithmic Radical Difference and Ratio Sum Bounds -/


private lemma Nat.summable_log_nat_add_two_div_mul_sub_one :
    Summable (fun n : ℕ ↦ Real.log ((n + 2 : ℝ)) / (((n + 2 : ℝ)) * ((n + 1 : ℝ)))) := by
  have hs_rpow : Summable (fun n : ℕ ↦ 4 * ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ)))) := by
    have hs1 := (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
      (fun a b (h : a + 2 = b + 2) ↦ by omega)
    exact (hs1.congr fun n ↦ by simp [Function.comp_apply, Nat.cast_add]).mul_left 4
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hs_rpow
  · exact div_nonneg
      (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n by positivity])) (by positivity)
  · have hlog_le : Real.log (n + 2 : ℝ) ≤ 2 * (n + 2 : ℝ) ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ n + 2)
        (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hn1 : (n + 2 : ℝ) / 2 ≤ n + 1 := by linarith [show (0 : ℝ) ≤ n by positivity]
    have hpow_eq : (n + 2 : ℝ) ^ (1 / 2 : ℝ) / (n + 2 : ℝ) ^ (2 : ℕ) =
        (n + 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (n + 2 : ℝ) 2, ← Real.rpow_sub (by positivity)]; norm_num
    calc Real.log (n + 2 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ))
        ≤ (2 * (n + 2 : ℝ) ^ (1 / 2 : ℝ)) / ((n + 2 : ℝ) * ((n + 2 : ℝ) / 2)) :=
          div_le_div₀ (by positivity) hlog_le (by positivity)
            (mul_le_mul_of_nonneg_left hn1 (by positivity))
      _ = 4 * ((n + 2 : ℝ) ^ (1 / 2 : ℝ) / (n + 2 : ℝ) ^ (2 : ℕ)) := by
          field_simp; ring
      _ = 4 * (n + 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow_eq]

private lemma Nat.sum_Icc_log_sub_log_radical_le (x : ℕ) :
    ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) ≤
      (x : ℝ) * ∑' n : ℕ, Real.log (n + 2 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ)) := by
  have hterm : ∀ m ∈ Finset.Icc 1 x,
      Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ) =
        ∑ p ∈ Finset.Icc 2 x, ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1),
          if p.Prime ∧ p ^ k ∣ m then Real.log (p : ℝ) else 0 := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmx⟩
    rw [log_sub_log_radical hm1]
    have hlog_bound : ∀ p ∈ m.primeFactors, m.factorization p ≤ Nat.log 2 x + 1 := fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      by_contra! hgt
      exact ((Nat.lt_pow_succ_log_self one_lt_two x).trans_le ((Nat.pow_le_pow_right (by omega)
        (by omega : Nat.log 2 x + 1 ≤ m.factorization p)).trans ((Nat.pow_le_pow_left
          hp_pr.two_le _).trans ((Nat.le_of_dvd hm1 (Nat.ordProj_dvd m p)).trans hmx)))).false.elim
    have hinner : ∀ p ∈ Finset.Icc 2 x,
        (∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1),
          if p.Prime ∧ p ^ k ∣ m then Real.log (p : ℝ) else 0) =
          if p ∈ m.primeFactors then ((m.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)
          else 0 := fun p _ ↦ by
      by_cases hmem : p ∈ m.primeFactors
      · have hp_pr := Nat.prime_of_mem_primeFactors hmem
        have hfp_pos := hp_pr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hmem)
        have hflt : (Finset.Icc 2 (Nat.log 2 x + 1)).filter (fun k ↦ p.Prime ∧ p ^ k ∣ m) =
            Finset.Icc 2 (m.factorization p) := by
          ext k; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
          exact ⟨fun ⟨⟨hk2, _⟩, _, hpk⟩ ↦
              ⟨hk2, (hp_pr.pow_dvd_iff_le_factorization (by omega)).mp hpk⟩,
            fun ⟨hk2, hkf⟩ ↦ ⟨⟨hk2, hkf.trans (hlog_bound p hmem)⟩,
              hp_pr, (hp_pr.pow_dvd_iff_le_factorization (by omega)).mpr hkf⟩⟩
        simp only [hmem, ↓reduceIte, ← Finset.sum_filter, hflt, Finset.sum_const, Nat.card_Icc,
          nsmul_eq_mul, show m.factorization p + 1 - 2 = m.factorization p - 1 by omega]
      · simp only [hmem, ↓reduceIte]
        exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun ⟨hp_pr, hpk⟩ ↦ (hmem
          (Nat.mem_primeFactors.mpr ⟨hp_pr,
            dvd_trans (dvd_pow_self p (by have := (Finset.mem_Icc.mp hk).1; omega)) hpk,
            by omega⟩)).elim
    have hpf_eq : (Finset.Icc 2 x).filter (· ∈ m.primeFactors) = m.primeFactors := by
      ext p; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(Nat.prime_of_mem_primeFactors h).two_le,
        (Nat.le_of_dvd hm1 (Nat.dvd_of_mem_primeFactors h)).trans hmx⟩, h⟩⟩
    rw [← hpf_eq, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p hp ↦ (hinner p hp).symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hswap : ∀ p ∈ Finset.Icc 2 x,
      ∑ m ∈ Finset.Icc 1 x, ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1),
        (if p.Prime ∧ p ^ k ∣ m then Real.log (p : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1),
        if p.Prime then ((x / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ) else 0 := fun p _ ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hp : p.Prime
    · simp only [hp, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_dvd_Icc (Nat.pow_pos hp.pos),
        nsmul_eq_mul]
    · simp [hp]
  rw [Finset.sum_congr rfl hswap]
  have hbound_p : ∑ p ∈ Finset.Icc 2 x, ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1),
      (if p.Prime then ((x / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ) else 0) ≤
      (x : ℝ) * ∑ p ∈ Finset.Icc 2 x, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
    have hlog_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    by_cases hpr : p.Prime
    · simp only [hpr, ↓reduceIte]
      have hgeo_shift : ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1), (1 / (p : ℝ)) ^ k =
          (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (Nat.log 2 x), (1 / (p : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun k ↦ k - 2)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ (h : k₁ - 2 = k₂ - 2) ↦ by
            have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
          (fun j hj ↦ ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega,
            by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel j 2⟩)
          (fun k hk ↦ by
            rw [← pow_add, show 2 + (k - 2) = k by have := Finset.mem_Icc.mp hk; omega])
      have hr_lt : (1 / (p : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hsum_range : ∑ j ∈ Finset.range (Nat.log 2 x), (1 / (p : ℝ)) ^ j ≤
          (1 - (1 / (p : ℝ)))⁻¹ := by
        rw [← tsum_geometric_of_lt_one (by positivity) hr_lt]
        exact (summable_geometric_of_lt_one (by positivity) hr_lt).sum_le_tsum _
          fun _ _ ↦ by positivity
      have hfac : (1 / (p : ℝ)) ^ 2 * (1 - (1 / (p : ℝ)))⁻¹ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have : (p : ℝ) ≠ 0 := by linarith
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
      calc ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1), ((x / p ^ k : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1),
              ((x : ℝ) * Real.log (p : ℝ)) * (1 / (p : ℝ)) ^ k := Finset.sum_le_sum fun k _ ↦ by
              have hdiv : ((x / p ^ k : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) ^ k := by
                rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self x (p ^ k)
              exact (mul_le_mul_of_nonneg_right hdiv hlog_nonneg).trans_eq
                (by rw [one_div_pow]; ring)
        _ = ((x : ℝ) * Real.log (p : ℝ)) *
              ∑ k ∈ Finset.Icc 2 (Nat.log 2 x + 1), (1 / (p : ℝ)) ^ k := by rw [← Finset.mul_sum]
        _ ≤ ((x : ℝ) * Real.log (p : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
              rw [hgeo_shift, ← hfac]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_range (by positivity)) (by positivity)
        _ = (x : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    · simp only [hpr, ↓reduceIte, Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg x)
        (div_nonneg hlog_nonneg (mul_nonneg (by positivity) (by linarith)))
  refine hbound_p.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [sum_Icc_two_eq_sum_range x (fun p ↦ Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
  simp_rw [show ∀ n : ℕ,
      Real.log ((n + 2 : ℕ) : ℝ) / (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
        Real.log (n + 2 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ)) from fun n ↦ by push_cast; ring]
  exact summable_log_nat_add_two_div_mul_sub_one.sum_le_tsum _ fun n _ ↦
    div_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) ≤ n by positivity])) (by positivity)

private lemma Nat.log_sub_log_radical_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ) :=
  sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos m))
    (by exact_mod_cast Nat.radical_le_self_iff.mpr (by omega)))

private lemma Nat.sum_Icc_log_sub_log_radical_nonneg (x : ℕ) :
    0 ≤ ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) :=
  Finset.sum_nonneg fun _ hm ↦ log_sub_log_radical_nonneg (Finset.mem_Icc.mp hm).1

private lemma Nat.mul_four_le_sum_Icc_log_sub_log_radical (x : ℕ) :
    ((x / 4 : ℕ) : ℝ) * Real.log 2 ≤
      ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) := by
  have hterm : ∀ m ∈ Finset.Icc 1 x,
      (if 4 ∣ m then Real.log 2 else 0) ≤ Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ) :=
    fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      by_cases h4 : 4 ∣ m
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h4).elim, log_sub_log_radical hm1]
        have hfp : 2 ≤ m.factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h4)
        have h1_le : (1 : ℝ) ≤ ((m.factorization 2 - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 1 ≤ m.factorization 2 - 1)
        have hsingle : Real.log 2 ≤ ((m.factorization 2 - 1 : ℕ) : ℝ) * Real.log (2 : ℝ) := by
          simpa using mul_le_mul_of_nonneg_right h1_le (Real.log_nonneg one_le_two)
        have hmem2 : 2 ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h4, by omega⟩
        have hsum_ge := Finset.single_le_sum (f := fun p ↦ ((m.factorization p - 1 : ℕ) : ℝ) *
            Real.log (p : ℝ)) (fun p hp ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
              (by exact_mod_cast (Nat.pos_of_mem_primeFactors hp : 1 ≤ p)))) hmem2
        exact hsingle.trans hsum_ge
      · rw [ite_eq_right_iff.mpr fun h ↦ (h4 h).elim]; exact log_sub_log_radical_nonneg hm1
  have hsum_le := Finset.sum_le_sum hterm
  have hcard4 : (∑ m ∈ Finset.Icc 1 x, if 4 ∣ m then Real.log 2 else 0) =
      ((x / 4 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, card_filter_dvd_Icc (by omega : 0 < 4), nsmul_eq_mul]
  exact hcard4 ▸ hsum_le

/-- Upper bound: $\sum_{m=1}^{x} (\log m - \log \mathrm{rad}(m)) = O(x)$ as $x \to \infty$. -/
theorem Nat.sum_log_sub_log_radical_isBigO :
    (fun x : ℕ ↦ ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)))
      =O[Filter.atTop] (fun x : ℕ ↦ (x : ℝ)) := by
  refine IsBigO.of_bound (∑' n : ℕ, Real.log (n + 2 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ)))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sum_Icc_log_sub_log_radical_nonneg x),
    abs_of_nonneg (Nat.cast_nonneg x), mul_comm]
  exact sum_Icc_log_sub_log_radical_le x

/-- Lower bound (Knuth's $\Omega(x)$):
$x = O\bigl(\sum_{m=1}^{x} (\log m - \log \mathrm{rad}(m))\bigr)$ as $x \to \infty$. -/
theorem Nat.isBigO_sum_log_sub_log_radical :
    (fun x : ℕ ↦ (x : ℝ)) =O[Filter.atTop]
      (fun x : ℕ ↦ ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound (8 / Real.log 2) (eventually_ge_atTop (4 : ℕ) |>.mono fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg x),
    abs_of_nonneg (sum_Icc_log_sub_log_radical_nonneg x)]
  calc (x : ℝ) ≤ 8 * ((x / 4 : ℕ) : ℝ) := by exact_mod_cast (show x ≤ 8 * (x / 4) by omega)
    _ = (8 / Real.log 2) * (((x / 4 : ℕ) : ℝ) * Real.log 2) := by field_simp
    _ ≤ (8 / Real.log 2) *
          ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_four_le_sum_Icc_log_sub_log_radical x) (by positivity)

/-- Combined two-sided bound:
$\sum_{m=1}^{x} (\log m - \log \mathrm{rad}(m)) = \Theta(x)$ as $x \to \infty$. -/
theorem Nat.sum_log_sub_log_radical_isTheta :
    (fun x : ℕ ↦ ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)))
      =Θ[Filter.atTop] (fun x : ℕ ↦ (x : ℝ)) :=
  ⟨sum_log_sub_log_radical_isBigO, isBigO_sum_log_sub_log_radical⟩

private lemma Nat.sum_Icc_two_log_div_log_radical_nonneg (x : ℕ) :
    0 ≤ ∑ m ∈ Finset.Icc 2 x, Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ) :=
  Finset.sum_nonneg fun m hm ↦ div_nonneg
    (Real.log_nonneg (by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : 1 ≤ m)))
    (Real.log_nonneg (by
      exact_mod_cast Nat.two_le_radical_iff.mpr (Finset.mem_Icc.mp hm).1 |>.trans' one_le_two))

/-- Upper bound: $\sum_{m=2}^{x} \frac{\log m}{\log \mathrm{rad}(m)} = O(x)$ as $x \to \infty$. -/
theorem Nat.sum_log_div_log_radical_isBigO :
    (fun x : ℕ ↦ ∑ m ∈ Finset.Icc 2 x, Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ))
      =O[Filter.atTop] (fun x : ℕ ↦ (x : ℝ)) := by
  let C : ℝ := 1 + (∑' n : ℕ, Real.log (n + 2 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ))) / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine IsBigO.of_bound C (Eventually.of_forall fun x ↦ ?_)
  have hterm : ∀ m ∈ Finset.Icc 2 x,
      Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ) ≤
        1 + (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) / Real.log 2 := fun m hm ↦ by
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hr2 : (2 : ℝ) ≤ (radical m : ℕ) := by exact_mod_cast Nat.two_le_radical_iff.mpr hm2
    have hlogr_pos : 0 < Real.log ((radical m : ℕ) : ℝ) :=
      hlog2_pos.trans_le (Real.log_le_log zero_lt_two hr2)
    have hdiff_nonneg := log_sub_log_radical_nonneg (by omega : 1 ≤ m)
    calc Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ)
        = 1 + (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) /
            Real.log ((radical m : ℕ) : ℝ) := by field_simp; ring
      _ ≤ 1 + (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) / Real.log 2 := by gcongr
  have hcard2 : ((Finset.Icc 2 x).card : ℝ) ≤ x := by
    exact_mod_cast (show (Finset.Icc 2 x).card ≤ x by rw [Nat.card_Icc]; omega)
  have hsub_sum :
      ∑ m ∈ Finset.Icc 2 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
        (Finset.mem_Icc.mp hm).2⟩)
      (fun m hm _ ↦ log_sub_log_radical_nonneg (Finset.mem_Icc.mp hm).1)
  have hsum_le : ∑ m ∈ Finset.Icc 2 x, Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ) ≤
      C * (x : ℝ) := by
    have h1 : ∑ m ∈ Finset.Icc 2 x, Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ) ≤
        ((Finset.Icc 2 x).card : ℝ) +
          (∑ m ∈ Finset.Icc 2 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ))) /
            Real.log 2 := by
      have hs := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div] at hs
      exact hs
    have h2 : (∑ m ∈ Finset.Icc 2 x, (Real.log (m : ℝ) - Real.log ((radical m : ℕ) : ℝ))) /
        Real.log 2 ≤ ((x : ℝ) * ∑' n : ℕ, Real.log (n + 2 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ))) /
          Real.log 2 :=
      div_le_div_of_nonneg_right (hsub_sum.trans (sum_Icc_log_sub_log_radical_le x)) hlog2_pos.le
    have hC : C * (x : ℝ) = (x : ℝ) +
        ((x : ℝ) * ∑' n : ℕ, Real.log (n + 2 : ℝ) / ((n + 2 : ℝ) * (n + 1 : ℝ))) /
          Real.log 2 := by dsimp [C]; ring
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sum_Icc_two_log_div_log_radical_nonneg x), abs_of_nonneg (Nat.cast_nonneg x)]
  exact hsum_le

/-- Lower bound (Knuth's $\Omega(x)$):
$x = O\bigl(\sum_{m=2}^{x} \frac{\log m}{\log \mathrm{rad}(m)}\bigr)$ as $x \to \infty$. -/
theorem Nat.isBigO_sum_log_div_log_radical :
    (fun x : ℕ ↦ (x : ℝ)) =O[Filter.atTop]
      (fun x : ℕ ↦ ∑ m ∈ Finset.Icc 2 x, Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ)) := by
  refine IsBigO.of_bound 2 (eventually_ge_atTop (2 : ℕ) |>.mono fun x hx ↦ ?_)
  have hterm : ∀ m ∈ Finset.Icc 2 x,
      (1 : ℝ) ≤ Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ) := fun m hm ↦ by
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hr2 : (2 : ℝ) ≤ (radical m : ℕ) := by exact_mod_cast Nat.two_le_radical_iff.mpr hm2
    exact (one_le_div ((Real.log_pos one_lt_two).trans_le (Real.log_le_log zero_lt_two hr2))).mpr
      (Real.log_le_log (by linarith)
        (by exact_mod_cast Nat.radical_le_self_iff.mpr (by omega)))
  have h1 := Finset.sum_le_sum hterm
  have hcard_eq : (∑ _ ∈ Finset.Icc 2 x, (1 : ℝ)) = (x : ℝ) - 1 := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show x + 1 - 2 = x - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcard_eq] at h1
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg x),
    abs_of_nonneg (sum_Icc_two_log_div_log_radical_nonneg x)]
  linarith

/-- Combined two-sided bound:
$\sum_{m=2}^{x} \frac{\log m}{\log \mathrm{rad}(m)} = \Theta(x)$ as $x \to \infty$. -/
theorem Nat.sum_log_div_log_radical_isTheta :
    (fun x : ℕ ↦ ∑ m ∈ Finset.Icc 2 x, Real.log (m : ℝ) / Real.log ((radical m : ℕ) : ℝ))
      =Θ[Filter.atTop] (fun x : ℕ ↦ (x : ℝ)) :=
  ⟨sum_log_div_log_radical_isBigO, isBigO_sum_log_div_log_radical⟩




end Papers.arxiv_2401_10497

end
