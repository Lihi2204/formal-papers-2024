module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Wang, Yuankui Ma, Taekyun Kim, Dae
   San Kim, "Probabilistic degenerate Bernstein polynomials", arXiv:2410.04464,
   https://arxiv.org/abs/2410.04464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Log

/-!
# Degenerate Falling Factorials, Exponentials, Stirling Numbers, and Bernstein Polynomials

This module formalizes the deterministic degenerate special numbers, polynomials, and formal
exponential generating series from Section 1 of Wang, Ma, Kim, and Kim,
*Probabilistic degenerate Bernstein polynomials* (`arXiv:2410.04464`):

- Degenerate falling factorials $(x)_{n,\lambda}$ and degenerate binomial coefficients
  $\binom{x}{k}_\lambda = (x)_{k,\lambda}/k!$.
- Formal degenerate logarithm series $\log_\lambda(1 + X)$ and formal degenerate exponential
  series $e_\lambda^x(X) = \sum_{n=0}^{\infty} (x)_{n,\lambda} \frac{X^n}{n!}$.
- Degenerate Stirling numbers of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$, their
  falling-factorial expansion $(x)_{n,\lambda} = \sum_{k=0}^n \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda
  (x)_k$, and their generating series $\frac{1}{k!}(e_\lambda(X) - 1)^k$.
- Degenerate Bell polynomials $\phi_{n,\lambda}(x)$ and degenerate Bernstein polynomials
  $B_{k,n}(x \mid \lambda)$.

## Main declarations

- `Papers.arxiv_2410_04464.degFallingFactorial`: degenerate falling factorial $(x)_{n,\lambda}$.
- `Papers.arxiv_2410_04464.degBinomial`: degenerate binomial coefficient $\binom{x}{k}_\lambda$.
- `Papers.arxiv_2410_04464.degExpSeries`: formal degenerate exponential series $e_\lambda^x(X)$.
- `Papers.arxiv_2410_04464.degLogSeries`: formal degenerate logarithm series.
- `Papers.arxiv_2410_04464.degStirlingSecond`: degenerate Stirling numbers of the second kind
  $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$.
- `Papers.arxiv_2410_04464.degBellPoly`: degenerate Bell polynomials $\phi_{n,\lambda}(x)$.
- `Papers.arxiv_2410_04464.degBernsteinPoly`: degenerate Bernstein polynomials
  $B_{k,n}(x \mid \lambda)$.
- `Papers.arxiv_2410_04464.hasSubst_of_constantCoeff_zero`: substitutability of formal power
  series with zero constant coefficient.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04464`, Section 1):

- Equation `\eqref{1}`: `degFallingFactorial`, `degExpSeries`, `degExpSeries_mul_add`,
  `degExpSeries_eq_subst`.
- Equations `\eqref{3-1}` and `\eqref{4}`: `degStirlingSecond`,
  `degFallingFactorial_eq_sum_degStirlingSecond`,
  `degStirlingSecondSeries_eq_inv_factorial_smul_pow`.
- Equation `\eqref{5}`: `degBellPoly`, `degBellSeries_eq_subst_exp`.
- Equations `\eqref{6}` and `\eqref{7}`: `degBernsteinPoly`, `degBernsteinSeries_eq`.
- Equation `\eqref{24}` (degenerate binomial coefficient): `degBinomial`.
-/

@[expose] public section

open Finset
open scoped PowerSeries

namespace Papers.arxiv_2410_04464

/-! ### Degenerate falling factorials and degenerate binomial coefficients -/

section DegenerateFactorial

variable {R : Type*} [Ring R]

/-- The degenerate falling factorial $(x)_{n,\lambda} = \prod_{j=0}^{n-1} (x - j\lambda)$,
defined recursively by $(x)_{0,\lambda} = 1$ and
$(x)_{n+1,\lambda} = (x)_{n,\lambda}(x - n\lambda)$. -/
def degFallingFactorial (x lam : R) : ℕ → R
  | 0 => 1
  | n + 1 => degFallingFactorial x lam n * (x - (n : R) * lam)

/-- Base value $(x)_{0,\lambda} = 1$. -/
@[simp]
theorem degFallingFactorial_zero (x lam : R) : degFallingFactorial x lam 0 = 1 := rfl

/-- Step recurrence $(x)_{n+1,\lambda} = (x)_{n,\lambda}(x - n\lambda)$. -/
theorem degFallingFactorial_succ (x lam : R) (n : ℕ) :
    degFallingFactorial x lam (n + 1) = degFallingFactorial x lam n * (x - (n : R) * lam) := rfl

/-- Definitional pattern-matching unfolding of `degFallingFactorial`. -/
theorem degFallingFactorial_def (x lam : R) (n : ℕ) :
    degFallingFactorial x lam n =
      match n with
      | 0 => 1
      | m + 1 => degFallingFactorial x lam m * (x - (m : R) * lam) := by
  cases n <;> rfl

/-- First-order value $(x)_{1,\lambda} = x$. -/
@[simp]
theorem degFallingFactorial_one (x lam : R) : degFallingFactorial x lam 1 = x := by
  simp [degFallingFactorial_succ]

/-- Classical specialization at $\lambda = 0$: $(x)_{n,0} = x^n$. -/
@[simp]
theorem degFallingFactorial_zero_lam (x : R) (n : ℕ) :
    degFallingFactorial x 0 n = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [degFallingFactorial_succ, ih, pow_succ]

/-- Evaluation at $x = 0$: $(0)_{n,\lambda} = 1$ if $n = 0$ and $0$ otherwise. -/
@[simp]
theorem degFallingFactorial_zero_left (lam : R) (n : ℕ) :
    degFallingFactorial 0 lam n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [degFallingFactorial_succ, ih]
      simp

/-- Ring homomorphisms preserve `degFallingFactorial`. -/
@[simp]
theorem map_degFallingFactorial {S : Type*} [Ring S] (f : R →+* S) (x lam : R) (n : ℕ) :
    f (degFallingFactorial x lam n) = degFallingFactorial (f x) (f lam) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [degFallingFactorial_succ, ih]

end DegenerateFactorial

section CommDegenerateFactorial

variable {R : Type*} [CommRing R]

/-- Specialization at $\lambda = 1$: $(x)_{n,1}$ equals the descending Pochhammer polynomial
evaluated at $x$. -/
@[simp]
theorem degFallingFactorial_one_lam (x : R) (n : ℕ) :
    degFallingFactorial x 1 n = (descPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [degFallingFactorial_succ, descPochhammer_succ_right, ih]

/-- Product representation $(x)_{n,\lambda} = \prod_{j=0}^{n-1} (x - j\lambda)$. -/
theorem degFallingFactorial_eq_prod_range (x lam : R) (n : ℕ) :
    degFallingFactorial x lam n = ∏ j ∈ Finset.range n, (x - (j : R) * lam) := by
  induction n with
  | zero => simp
  | succ n ih => rw [degFallingFactorial_succ, Finset.prod_range_succ, ih]

/-- Scaling homogeneity $(c x)_{n, c \lambda} = c^n (x)_{n,\lambda}$. -/
theorem degFallingFactorial_mul_left (c x lam : R) (n : ℕ) :
    degFallingFactorial (c * x) (c * lam) n = c ^ n * degFallingFactorial x lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ, ih, degFallingFactorial_succ, pow_succ]
    ring

/-- Binomial addition theorem
$(x + y)_{n,\lambda} = \sum_{k=0}^{n} \binom{n}{k} (x)_{k,\lambda} (y)_{n-k,\lambda}$. -/
theorem degFallingFactorial_add (x y lam : R) (n : ℕ) :
    degFallingFactorial (x + y) lam n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degFallingFactorial x lam k * degFallingFactorial y lam (n - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ, ih, Finset.sum_mul, Finset.sum_range_succ',
      Finset.sum_range_succ, Finset.sum_range_succ']
    have hsplit :
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) : R) * degFallingFactorial x lam (k + 1) *
            degFallingFactorial y lam (n - (k + 1)) * (x + y - (n : R) * lam) =
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) : R) * degFallingFactorial x lam (k + 1) *
            degFallingFactorial y lam (n - k) +
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) : R) * degFallingFactorial x lam (k + 2) *
            degFallingFactorial y lam (n - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hsub : n - (k + 1) + 1 = n - k := by omega
      have hnat : n - (k + 1) + (k + 1) = n := Nat.sub_add_cancel hkn
      have hcast : ((n - (k + 1) : ℕ) : R) + ((k : R) + 1) = (n : R) := by
        have h1 : ((n - (k + 1) + (k + 1) : ℕ) : R) = (n : R) := congrArg Nat.cast hnat
        push_cast at h1
        exact h1
      rw [degFallingFactorial_succ x lam (k + 1), ← hsub,
        degFallingFactorial_succ y lam (n - (k + 1))]
      push_cast
      linear_combination
        (n.choose (k + 1) : R) * degFallingFactorial x lam (k + 1) *
          degFallingFactorial y lam (n - (k + 1)) * lam * hcast
    rw [hsplit]
    have hpascal :
        ∑ k ∈ Finset.range n,
          (n.choose k : R) * degFallingFactorial x lam (k + 1) *
            degFallingFactorial y lam (n - k) +
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) : R) * degFallingFactorial x lam (k + 1) *
            degFallingFactorial y lam (n - k) =
        ∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1) : R) * degFallingFactorial x lam (k + 1) *
            degFallingFactorial y lam (n + 1 - (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
      push_cast
      ring
    have h0 :
        (n.choose 0 : R) * degFallingFactorial x lam 0 * degFallingFactorial y lam (n - 0) *
          (x + y - (n : R) * lam) =
        ((n + 1).choose 0 : R) * degFallingFactorial x lam 0 *
          degFallingFactorial y lam (n + 1 - 0) +
        (n.choose 0 : R) * degFallingFactorial x lam 1 * degFallingFactorial y lam (n - 0) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, degFallingFactorial_zero,
        Nat.sub_zero, degFallingFactorial_succ]
      ring
    have hn :
        (n.choose n : R) * degFallingFactorial x lam (n + 1) *
          degFallingFactorial y lam (n - n) =
        ((n + 1).choose (n + 1) : R) * degFallingFactorial x lam (n + 1) *
          degFallingFactorial y lam (n + 1 - (n + 1)) := by
      simp
    have hshift :
        ∑ k ∈ Finset.range n,
          (n.choose (k + 1) : R) * degFallingFactorial x lam (k + 2) *
            degFallingFactorial y lam (n - (k + 1)) +
        (n.choose 0 : R) * degFallingFactorial x lam 1 * degFallingFactorial y lam (n - 0) =
        ∑ k ∈ Finset.range n,
          (n.choose k : R) * degFallingFactorial x lam (k + 1) *
            degFallingFactorial y lam (n - k) +
        (n.choose n : R) * degFallingFactorial x lam (n + 1) *
          degFallingFactorial y lam (n - n) := by
      rw [← Finset.sum_range_succ'
        (fun k ↦ (n.choose k : R) * degFallingFactorial x lam (k + 1) *
          degFallingFactorial y lam (n - k)) n,
        Finset.sum_range_succ]
    linear_combination h0 + hpascal + hn + hshift

end CommDegenerateFactorial

section DegenerateBinomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The degenerate binomial coefficient $\binom{x}{k}_\lambda = \frac{(x)_{k,\lambda}}{k!}$
over a commutative $\mathbb{Q}$-algebra $R$. -/
def degBinomial (x lam : R) (k : ℕ) : R :=
  algebraMap ℚ R (1 / (k.factorial : ℚ)) * degFallingFactorial x lam k

/-- Definitional unfolding of `degBinomial`. -/
theorem degBinomial_def (x lam : R) (k : ℕ) :
    degBinomial x lam k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) * degFallingFactorial x lam k := rfl

/-- Zero-th degenerate binomial coefficient $\binom{x}{0}_\lambda = 1$. -/
@[simp]
theorem degBinomial_zero (x lam : R) : degBinomial x lam 0 = 1 := by
  simp [degBinomial]

/-- Factorial-cleared identity $k!\, \binom{x}{k}_\lambda = (x)_{k,\lambda}$. -/
theorem factorial_mul_degBinomial (x lam : R) (k : ℕ) :
    (k.factorial : R) * degBinomial x lam k = degFallingFactorial x lam k := by
  rw [degBinomial, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]

/-- Classical specialization at $\lambda = 1$: $\binom{x}{k}_1 = \binom{x}{k}$. -/
@[simp]
theorem degBinomial_one_lam [BinomialRing R] (x : R) (k : ℕ) :
    degBinomial x 1 k = Ring.choose x k := by
  have : HasUniqueDiv R := .of_module_rat R
  apply nsmul_right_injective (Nat.factorial_ne_zero k)
  dsimp only
  rw [← Nat.cast_smul_eq_nsmul R, smul_eq_mul, factorial_mul_degBinomial,
    degFallingFactorial_one_lam, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih]
    ring

end DegenerateBinomial

/-! ### Formal degenerate exponential and logarithm power series -/

section SubstHelper

variable {R : Type*} [CommRing R]

/-- Any univariate power series with zero constant term satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_of_constantCoeff_zero {f : R⟦X⟧} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.HasSubst f :=
  PowerSeries.hasSubst_iff.mpr (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ hf)

/-- If `f` has zero constant term, then `[X^n] (f ^ k) = 0` whenever `n < k`. -/
theorem coeff_pow_eq_zero_of_constantCoeff_zero {f : R⟦X⟧} (hf : PowerSeries.constantCoeff f = 0)
    {n k : ℕ} (hnk : n < k) : PowerSeries.coeff n (f ^ k) = 0 := by
  induction k generalizing n with
  | zero => exact absurd hnk (Nat.not_lt_zero _)
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases eq_or_ne p.2 0 with h0 | hne
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]
    · have hp1 : p.1 < k := by omega
      rw [ih hp1, zero_mul]

end SubstHelper

section DegenerateExpLog

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal degenerate exponential series
$e_\lambda^x(X) = \sum_{n=0}^{\infty} (x)_{n,\lambda} \frac{X^n}{n!} \in R\llbracket X \rrbracket$.
-/
def degExpSeries (x lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degFallingFactorial x lam n

/-- Definitional unfolding of `degExpSeries`. -/
theorem degExpSeries_def (x lam : R) :
    degExpSeries x lam =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degFallingFactorial x lam n := rfl

/-- Coefficient of $X^n$ in `degExpSeries x lam`. -/
@[simp, grind =]
theorem coeff_degExpSeries (x lam : R) (n : ℕ) :
    PowerSeries.coeff n (degExpSeries x lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degFallingFactorial x lam n :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `degExpSeries x lam` is $1$. -/
@[simp]
theorem constantCoeff_degExpSeries (x lam : R) :
    PowerSeries.constantCoeff (degExpSeries x lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degExpSeries]
  simp

/-- Zero-exponent evaluation $e_\lambda^0(X) = 1$. -/
@[simp]
theorem degExpSeries_zero_left (lam : R) : degExpSeries 0 lam = 1 := by
  ext n
  cases n <;> simp

/-- Classical specialization at $\lambda = 0$: $e_0^x(X) = e^{x X}$. -/
@[simp]
theorem degExpSeries_zero_lam (x : R) :
    degExpSeries x 0 = PowerSeries.rescale x (PowerSeries.exp R) := by
  ext n
  simp [PowerSeries.coeff_exp, mul_comm]

/-- Exponential addition law $e_\lambda^x(X) e_\lambda^y(X) = e_\lambda^{x+y}(X)$. -/
theorem degExpSeries_mul_add (x y lam : R) :
    degExpSeries x lam * degExpSeries y lam = degExpSeries (x + y) lam := by
  ext n
  rw [PowerSeries.coeff_mul, coeff_degExpSeries, degFallingFactorial_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [coeff_degExpSeries]
  have hch :
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose k : R) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
    congr 1
    have hfac := Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hfacq : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast hfac
    field_simp [hk0, hnk0, hn0]
    linarith
  calc
    (algebraMap ℚ R (1 / (k.factorial : ℚ)) * degFallingFactorial x lam k) *
        (algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) * degFallingFactorial y lam (n - k))
      = (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          algebraMap ℚ R (1 / ((n - k).factorial : ℚ))) *
        degFallingFactorial x lam k * degFallingFactorial y lam (n - k) := by ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((n.choose k : R) * degFallingFactorial x lam k *
            degFallingFactorial y lam (n - k)) := by rw [← hch]; ring

/-- Natural power identity $(e_\lambda^1(X))^m = e_\lambda^m(X)$. -/
theorem degExpSeries_pow_nat (lam : R) (m : ℕ) :
    (degExpSeries 1 lam) ^ m = degExpSeries (m : R) lam := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, degExpSeries_mul_add, Nat.cast_succ]

/-- Specialization at $\lambda = 1$: $e_1^x(X) = (1 + X)^x$. -/
theorem degExpSeries_one_lam [BinomialRing R] (x : R) :
    degExpSeries x 1 = PowerSeries.binomialSeries R x := by
  ext n
  rw [coeff_degExpSeries, degFallingFactorial_one_lam,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer]

/-- Formal degenerate logarithm series
$\log_\lambda(1 + X) = \sum_{n=1}^{\infty} \frac{(-1)^{n-1} \lambda^{n-1}}{n} X^n \in
R\llbracket X \rrbracket$, reducing to $X$ when $\lambda = 0$ and to
$\lambda^{-1} \log(1 + \lambda X)$ when $\lambda$ is invertible. -/
def degLogSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * lam ^ (n - 1)

/-- Definitional unfolding of `degLogSeries`. -/
theorem degLogSeries_def (lam : R) :
    degLogSeries lam =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * lam ^ (n - 1) :=
  rfl

/-- Coefficient of $X^n$ in `degLogSeries lam`. -/
@[simp, grind =]
theorem coeff_degLogSeries (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degLogSeries lam) =
      if n = 0 then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n - 1) / (n : ℚ)) * lam ^ (n - 1) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `degLogSeries lam` is $0$. -/
@[simp]
theorem constantCoeff_degLogSeries (lam : R) :
    PowerSeries.constantCoeff (degLogSeries lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degLogSeries]
  simp

/-- `degLogSeries lam` is eligible for formal power series substitution. -/
theorem hasSubst_degLogSeries (lam : R) : PowerSeries.HasSubst (degLogSeries lam) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_degLogSeries lam)

/-- Classical specialization at $\lambda = 0$: $\log_0(1 + X) = X$. -/
@[simp]
theorem degLogSeries_zero : degLogSeries (0 : R) = PowerSeries.X := by
  ext n
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

/-- Rescaling identity relating `degLogSeries` to `PowerSeries.log`. -/
theorem C_mul_degLogSeries_eq_rescale_log (lam : R) :
    PowerSeries.C lam * degLogSeries lam = PowerSeries.rescale lam (PowerSeries.log R) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_C_mul, coeff_degLogSeries, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_rescale, PowerSeries.coeff_log]
    have hpow : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
      rw [add_assoc, pow_add]
      norm_num
    rw [hpow, pow_succ']
    ring

/-- Rescaling identity relating `degExpSeries` to `PowerSeries.binomialSeries` over a binomial
ring. -/
theorem degExpSeries_eq_rescale_binomialSeries [BinomialRing R] (x lam : R) :
    degExpSeries (x * lam) lam = PowerSeries.rescale lam (PowerSeries.binomialSeries R x) := by
  ext n
  simp only [coeff_degExpSeries, PowerSeries.coeff_rescale,
    PowerSeries.coeff_binomialSeries_eq_descPochhammer, ← degFallingFactorial_one_lam]
  have hmul := degFallingFactorial_mul_left lam x 1 n
  rw [mul_one] at hmul
  rw [mul_comm x lam, hmul]
  ring

/-- Compositional representation $e^{x X}(\log_\lambda(1 + X)) = e_\lambda^x(X)$ over a binomial
$\mathbb{Q}$-algebra where $\lambda$ divides scalars when $\lambda \ne 0$. -/
theorem subst_rescale_exp_degLogSeries [BinomialRing R] [IsDomain R] (x lam : R)
    (hdiv : ∀ a : R, lam ≠ 0 → ∃ b : R, lam * b = a) :
    (PowerSeries.rescale x (PowerSeries.exp R)).subst (degLogSeries lam) = degExpSeries x lam := by
  by_cases hlam : lam = 0
  · subst hlam
    simp
  · obtain ⟨y, hy⟩ := hdiv x hlam
    have hlog : degLogSeries lam = PowerSeries.rescale lam (PowerSeries.log R) *
        PowerSeries.C (Classical.choose (hdiv 1 hlam)) := by
      have h1 := Classical.choose_spec (hdiv 1 hlam)
      calc
        degLogSeries lam
            = PowerSeries.C (lam * Classical.choose (hdiv 1 hlam)) * degLogSeries lam := by
              rw [h1, map_one, one_mul]
        _ = (PowerSeries.C lam * degLogSeries lam) *
              PowerSeries.C (Classical.choose (hdiv 1 hlam)) := by
              rw [map_mul]
              ring
        _ = PowerSeries.rescale lam (PowerSeries.log R) *
              PowerSeries.C (Classical.choose (hdiv 1 hlam)) := by
              rw [C_mul_degLogSeries_eq_rescale_log]
    have hxy : x * Classical.choose (hdiv 1 hlam) = y := by
      have h1 := Classical.choose_spec (hdiv 1 hlam)
      apply mul_left_cancel₀ hlam
      calc
        lam * (x * Classical.choose (hdiv 1 hlam))
            = x * (lam * Classical.choose (hdiv 1 hlam)) := by ring
        _ = x * 1 := by rw [h1]
        _ = lam * y := by rw [mul_one, hy]
    have hsub_log : PowerSeries.HasSubst (PowerSeries.C y * PowerSeries.log R) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hsub_xc : PowerSeries.HasSubst (x • (PowerSeries.X : R⟦X⟧)) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hsub_lam : PowerSeries.HasSubst (lam • (PowerSeries.X : R⟦X⟧)) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hsub_deg : PowerSeries.HasSubst (degLogSeries lam) := hasSubst_degLogSeries lam
    have hres_x :
        (PowerSeries.rescale x (PowerSeries.exp R)).subst (degLogSeries lam) =
          (PowerSeries.exp R).subst (x • degLogSeries lam) := by
      rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hsub_xc hsub_deg]
      congr 1
      rw [PowerSeries.subst_smul hsub_deg, PowerSeries.subst_X]
      exact hsub_deg
    have harg :
        x • (PowerSeries.rescale lam (PowerSeries.log R) *
            PowerSeries.C (Classical.choose (hdiv 1 hlam))) =
          PowerSeries.rescale lam (PowerSeries.C y * PowerSeries.log R) := by
      ext m
      simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mul_C, PowerSeries.coeff_rescale,
        PowerSeries.coeff_C_mul, smul_eq_mul]
      rw [← hxy]
      ring
    have hres :
        (PowerSeries.rescale x (PowerSeries.exp R)).subst (degLogSeries lam) =
          PowerSeries.rescale lam
            ((PowerSeries.exp R).subst (PowerSeries.C y * PowerSeries.log R)) := by
      rw [hres_x, hlog, harg, PowerSeries.rescale_eq_subst, PowerSeries.rescale_eq_subst,
        PowerSeries.subst_comp_subst_apply hsub_log hsub_lam]
    rw [hres, PowerSeries.subst_exp_C_mul_log y, ← degExpSeries_eq_rescale_binomialSeries,
      mul_comm y lam, hy]

end DegenerateExpLog

/-! ### Degenerate Stirling numbers of the second kind, Bell, and Bernstein polynomials -/

section DegenerateStirlingBellBernstein

variable {R : Type*} [Ring R]

/-- The degenerate Stirling number of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$,
defined recursively by $\genfrac{\{}{\}}{0pt}{}{0}{0}_\lambda = 1$,
$\genfrac{\{}{\}}{0pt}{}{n+1}{0}_\lambda = \genfrac{\{}{\}}{0pt}{}{0}{k+1}_\lambda = 0$, and
$\genfrac{\{}{\}}{0pt}{}{n+1}{k+1}_\lambda =
(k + 1 - n\lambda)\genfrac{\{}{\}}{0pt}{}{n}{k+1}_\lambda +
\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$. -/
def degStirlingSecond : ℕ → ℕ → R → R
  | 0, 0, _ => 1
  | _ + 1, 0, _ => 0
  | 0, _ + 1, _ => 0
  | n + 1, k + 1, lam =>
      ((k + 1 : R) - (n : R) * lam) * degStirlingSecond n (k + 1) lam + degStirlingSecond n k lam

/-- Base value $\genfrac{\{}{\}}{0pt}{}{0}{0}_\lambda = 1$. -/
@[simp]
theorem degStirlingSecond_zero_zero (lam : R) : degStirlingSecond 0 0 lam = 1 := rfl

/-- Left boundary vanishing $\genfrac{\{}{\}}{0pt}{}{n+1}{0}_\lambda = 0$. -/
@[simp]
theorem degStirlingSecond_succ_zero (n : ℕ) (lam : R) : degStirlingSecond (n + 1) 0 lam = 0 := rfl

/-- Right boundary vanishing $\genfrac{\{}{\}}{0pt}{}{0}{k+1}_\lambda = 0$. -/
@[simp]
theorem degStirlingSecond_zero_succ (k : ℕ) (lam : R) : degStirlingSecond 0 (k + 1) lam = 0 := rfl

/-- Step recurrence for $\genfrac{\{}{\}}{0pt}{}{n+1}{k+1}_\lambda$. -/
theorem degStirlingSecond_succ_succ (n k : ℕ) (lam : R) :
    degStirlingSecond (n + 1) (k + 1) lam =
      ((k + 1 : R) - (n : R) * lam) * degStirlingSecond n (k + 1) lam +
        degStirlingSecond n k lam := rfl

/-- Vanishing above the diagonal: $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda = 0$ for $n < k$. -/
theorem degStirlingSecond_eq_zero_of_lt {n k : ℕ} (h : n < k) (lam : R) :
    degStirlingSecond n k lam = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd h (Nat.lt_irrefl 0)
    | succ k => exact degStirlingSecond_zero_succ k lam
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      have h1 : n < k := Nat.lt_of_succ_lt_succ h
      rw [degStirlingSecond_succ_succ, ih (Nat.lt_succ_of_lt h1), ih h1]
      simp

/-- Diagonal value $\genfrac{\{}{\}}{0pt}{}{n}{n}_\lambda = 1$. -/
@[simp]
theorem degStirlingSecond_self (n : ℕ) (lam : R) : degStirlingSecond n n lam = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degStirlingSecond_succ_succ, degStirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), ih]
    simp

/-- Classical specialization at $\lambda = 0$:
$\genfrac{\{}{\}}{0pt}{}{n}{k}_0 = \genfrac{\{}{\}}{0pt}{}{n}{k}$. -/
@[simp]
theorem degStirlingSecond_zero_lam (n k : ℕ) :
    degStirlingSecond n k (0 : R) = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingSecond_succ_succ, ih (k + 1), ih k, Nat.stirlingSecond_succ_succ]
      push_cast
      simp

/-- The degenerate Bell polynomial
$\phi_{n,\lambda}(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda x^k$. -/
def degBellPoly (n : ℕ) (lam x : R) : R :=
  ∑ k ∈ Finset.range (n + 1), degStirlingSecond n k lam * x ^ k

/-- Definitional unfolding of `degBellPoly`. -/
theorem degBellPoly_def (n : ℕ) (lam x : R) :
    degBellPoly n lam x = ∑ k ∈ Finset.range (n + 1), degStirlingSecond n k lam * x ^ k := rfl

/-- Base value $\phi_{0,\lambda}(x) = 1$. -/
@[simp]
theorem degBellPoly_zero (lam x : R) : degBellPoly 0 lam x = 1 := by
  simp [degBellPoly]

/-- The degenerate Bernstein polynomial
$B_{k,n}(x \mid \lambda) = \binom{n}{k} (x)_{k,\lambda} (1 - x)_{n-k,\lambda}$. -/
def degBernsteinPoly (k n : ℕ) (x lam : R) : R :=
  (n.choose k : R) * degFallingFactorial x lam k * degFallingFactorial (1 - x) lam (n - k)

/-- Definitional unfolding of `degBernsteinPoly`. -/
theorem degBernsteinPoly_def (k n : ℕ) (x lam : R) :
    degBernsteinPoly k n x lam =
      (n.choose k : R) * degFallingFactorial x lam k * degFallingFactorial (1 - x) lam (n - k) :=
  rfl

end DegenerateStirlingBellBernstein

section CommDegenerateStirling

variable {R : Type*} [CommRing R]

/-- Falling-factorial connection identity
$(x)_{n,\lambda} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda (x)_k$. -/
theorem degFallingFactorial_eq_sum_degStirlingSecond (x lam : R) (n : ℕ) :
    degFallingFactorial x lam n =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond n k lam * (descPochhammer R k).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degFallingFactorial_succ, ih, Finset.sum_mul, Finset.sum_range_succ']
    have hsplit :
        ∑ k ∈ Finset.range n,
          degStirlingSecond n (k + 1) lam * (descPochhammer R (k + 1)).eval x *
            (x - (n : R) * lam) =
        ∑ k ∈ Finset.range n,
          degStirlingSecond n (k + 1) lam * (descPochhammer R (k + 2)).eval x +
        ∑ k ∈ Finset.range n,
          ((k + 1 : R) - (n : R) * lam) * degStirlingSecond n (k + 1) lam *
            (descPochhammer R (k + 1)).eval x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [descPochhammer_succ_eval (k + 1) x, Nat.cast_add, Nat.cast_one]
      ring
    have h1 := Finset.sum_range_succ'
      (fun k ↦ degStirlingSecond n k lam * (descPochhammer R (k + 1)).eval x) n
    have h2 := Finset.sum_range_succ
      (fun k ↦ degStirlingSecond n k lam * (descPochhammer R (k + 1)).eval x) n
    have hshift :
        ∑ k ∈ Finset.range n,
          degStirlingSecond n (k + 1) lam * (descPochhammer R (k + 2)).eval x +
        degStirlingSecond n 0 lam * (descPochhammer R 1).eval x =
        ∑ k ∈ Finset.range n,
          degStirlingSecond n k lam * (descPochhammer R (k + 1)).eval x +
        degStirlingSecond n n lam * (descPochhammer R (n + 1)).eval x := by
      rw [← h1, h2]
    have h0x :
        degStirlingSecond n 0 lam * (descPochhammer R 0).eval x * (x - (n : R) * lam) =
        degStirlingSecond n 0 lam * (descPochhammer R 1).eval x -
          (n : R) * lam * (degStirlingSecond n 0 lam * (descPochhammer R 0).eval x) := by
      simp only [descPochhammer_zero, Polynomial.eval_one, descPochhammer_one, Polynomial.eval_X]
      ring
    have hzero :
        (n : R) * lam * (degStirlingSecond n 0 lam * (descPochhammer R 0).eval x) = 0 := by
      cases n <;> simp
    have hcomb :
        ∑ k ∈ Finset.range n,
          degStirlingSecond n k lam * (descPochhammer R (k + 1)).eval x +
        ∑ k ∈ Finset.range n,
          ((k + 1 : R) - (n : R) * lam) * degStirlingSecond n (k + 1) lam *
            (descPochhammer R (k + 1)).eval x =
        ∑ k ∈ Finset.range n,
          degStirlingSecond (n + 1) (k + 1) lam * (descPochhammer R (k + 1)).eval x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [degStirlingSecond_succ_succ]
      ring
    rw [hsplit, h0x, hzero, sub_zero, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [degStirlingSecond_succ_zero, zero_mul, add_zero, degStirlingSecond_self, one_mul]
      at hshift ⊢
    linear_combination hshift + hcomb

end CommDegenerateStirling

section DegenerateGeneratingComm

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Exponential generating series of the degenerate Stirling numbers of the second kind
for a fixed column $k$:
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda \frac{X^n}{n!}$. -/
def degStirlingSecondSeries (k : ℕ) (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond n k lam

/-- Coefficient of $X^n$ in `degStirlingSecondSeries k lam`. -/
@[simp, grind =]
theorem coeff_degStirlingSecondSeries (k : ℕ) (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degStirlingSecondSeries k lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond n k lam :=
  PowerSeries.coeff_mk _ _

/-- Exponential generating function of degenerate Stirling numbers of the second kind:
$(e_\lambda(X) - 1)^k =
k!\, \sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda \frac{X^n}{n!}$. -/
theorem degExpSeries_sub_one_pow_eq_factorial_smul (k : ℕ) (lam : R) :
    (degExpSeries 1 lam - 1) ^ k = (k.factorial : R) • degStirlingSecondSeries k lam := by
  have : HasUniqueDiv R := .of_module_rat R
  induction k with
  | zero =>
    ext n
    cases n <;> simp
  | succ k ih =>
    have hderiv_exp :
        (1 + PowerSeries.C lam * PowerSeries.X) *
          PowerSeries.derivative (degExpSeries 1 lam - 1) =
        (degExpSeries 1 lam - 1) + 1 := by
      ext m
      rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, map_sub,
        PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul]
      cases m with
      | zero =>
        simp [PowerSeries.coeff_zero_X_mul, degFallingFactorial_succ]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        simp only [coeff_degExpSeries, map_sub, PowerSeries.coeff_one, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, sub_zero, degFallingFactorial_succ]
        have hq : ((m + 1 : ℕ) : R) + 1 = algebraMap ℚ R ((m + 1 + 1 : ℕ) : ℚ) := by simp
        rw [hq]
        have hdiv1 :
            algebraMap ℚ R (1 / ((m + 1 + 1).factorial : ℚ)) *
              algebraMap ℚ R ((m + 1 + 1 : ℕ) : ℚ) =
            algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) := by
          rw [← map_mul, Nat.factorial_succ (m + 1)]
          congr 1
          push_cast
          have hf : ((m + 1).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hf]
        calc
          algebraMap ℚ R (1 / ((m + 1 + 1).factorial : ℚ)) *
              (degFallingFactorial 1 lam (m + 1) * (1 - ((m + 1 : ℕ) : R) * lam)) *
              algebraMap ℚ R ((m + 1 + 1 : ℕ) : ℚ) +
            lam *
              (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                degFallingFactorial 1 lam (m + 1) * ((m : R) + 1))
            = (algebraMap ℚ R (1 / ((m + 1 + 1).factorial : ℚ)) *
                  algebraMap ℚ R ((m + 1 + 1 : ℕ) : ℚ)) *
                (degFallingFactorial 1 lam (m + 1) * (1 - ((m + 1 : ℕ) : R) * lam)) +
              lam *
                (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                  degFallingFactorial 1 lam (m + 1) * ((m + 1 : ℕ) : R)) := by
              push_cast
              ring
          _ = algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                (degFallingFactorial 1 lam (m + 1) * (1 - ((m + 1 : ℕ) : R) * lam)) +
              lam *
                (algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                  degFallingFactorial 1 lam (m + 1) * ((m + 1 : ℕ) : R)) := by rw [hdiv1]
          _ = algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) *
                degFallingFactorial 1 lam (m + 1) := by ring
          _ = PowerSeries.coeff (m + 1) (degExpSeries 1 lam - 1 + 1) := by simp
    have hode :
        (1 + PowerSeries.C lam * PowerSeries.X) *
          PowerSeries.derivative ((degExpSeries 1 lam - 1) ^ (k + 1)) =
        (k + 1 : R) • (degExpSeries 1 lam - 1) ^ (k + 1) +
          (k + 1 : R) • (degExpSeries 1 lam - 1) ^ k := by
      have hstep :
          PowerSeries.derivative ((degExpSeries 1 lam - 1) ^ (k + 1)) =
            ((k + 1 : ℕ) : R⟦X⟧) * (degExpSeries 1 lam - 1) ^ k *
              PowerSeries.derivative (degExpSeries 1 lam - 1) := by
        rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]
      rw [hstep]
      calc
        (1 + PowerSeries.C lam * PowerSeries.X) *
            (((k + 1 : ℕ) : R⟦X⟧) * (degExpSeries 1 lam - 1) ^ k *
              PowerSeries.derivative (degExpSeries 1 lam - 1))
          = ((k + 1 : ℕ) : R⟦X⟧) * (degExpSeries 1 lam - 1) ^ k *
              ((1 + PowerSeries.C lam * PowerSeries.X) *
                PowerSeries.derivative (degExpSeries 1 lam - 1)) := by ring
        _ = ((k + 1 : ℕ) : R⟦X⟧) * (degExpSeries 1 lam - 1) ^ k *
              ((degExpSeries 1 lam - 1) + 1) := by rw [hderiv_exp]
        _ = (k + 1 : R) • (degExpSeries 1 lam - 1) ^ (k + 1) +
              (k + 1 : R) • (degExpSeries 1 lam - 1) ^ k := by
            rw [PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
              ← map_natCast (PowerSeries.C (R := R)), pow_succ, Nat.cast_add, Nat.cast_one]
            ring
    ext n
    induction n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n ihn =>
      have hcoeff := congrArg (PowerSeries.coeff n) hode
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_derivative,
        PowerSeries.coeff_smul, smul_eq_mul, ih] at hcoeff
      cases n with
      | zero =>
        rw [mul_assoc (PowerSeries.C lam), PowerSeries.coeff_C_mul,
          PowerSeries.coeff_zero_X_mul] at hcoeff
        simp only [mul_zero, add_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_sub,
          constantCoeff_degExpSeries, map_one, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, not_false_eq_true, zero_pow, mul_zero, PowerSeries.coeff_smul, smul_eq_mul,
          coeff_degStirlingSecondSeries] at hcoeff ⊢
        cases k with
        | zero =>
          simp at hcoeff ⊢
        | succ k =>
          simp only [degStirlingSecond_zero_succ, mul_zero, add_zero] at hcoeff ⊢
          rw [degStirlingSecond_succ_succ, degStirlingSecond_zero_succ, degStirlingSecond_zero_succ]
          simpa [Nat.factorial_succ] using hcoeff
      | succ n =>
        rw [mul_assoc (PowerSeries.C lam), PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul] at hcoeff
        rw [PowerSeries.coeff_derivative] at hcoeff
        simp only [PowerSeries.coeff_smul, smul_eq_mul, coeff_degStirlingSecondSeries]
          at hcoeff ihn ⊢
        rw [ihn] at hcoeff
        have hfac_n :
            algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) * ((n : R) + 1 + 1) =
              algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) := by
          have hq : ((n : R) + 1 + 1) = algebraMap ℚ R ((n + 1 + 1 : ℕ) : ℚ) := by simp
          rw [hq, ← map_mul, Nat.factorial_succ (n + 1)]
          congr 1
          push_cast
          have hf : ((n + 1).factorial : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hf]
        apply nsmul_right_injective (Nat.succ_ne_zero (n + 1))
        dsimp only
        simp only [← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ] at hcoeff ⊢
        have hrhs :
            ((n : R) + 1 + 1) *
              (((k + 1).factorial : R) *
                (algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) *
                  degStirlingSecond (n + 1 + 1) (k + 1) lam)) =
            ((k + 1).factorial : R) *
              (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
                degStirlingSecond (n + 1 + 1) (k + 1) lam) := by
          calc
            ((n : R) + 1 + 1) *
                (((k + 1).factorial : R) *
                  (algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) *
                    degStirlingSecond (n + 1 + 1) (k + 1) lam))
                = ((k + 1).factorial : R) *
                    ((algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) *
                        ((n : R) + 1 + 1)) *
                      degStirlingSecond (n + 1 + 1) (k + 1) lam) := by ring
            _ = ((k + 1).factorial : R) *
                  (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
                    degStirlingSecond (n + 1 + 1) (k + 1) lam) := by rw [hfac_n]
        calc
          ((n : R) + 1 + 1) * PowerSeries.coeff (n + 1 + 1) ((degExpSeries 1 lam - 1) ^ (k + 1))
              = PowerSeries.coeff (n + 1 + 1) ((degExpSeries 1 lam - 1) ^ (k + 1)) *
                  ((n : R) + 1 + 1) := by ring
          _ = (k : R) *
                  ((k + 1).factorial : R) *
                  (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
                    degStirlingSecond (n + 1) (k + 1) lam) +
                ((k + 1).factorial : R) *
                  (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
                    degStirlingSecond (n + 1) (k + 1) lam) +
                ((k : R) *
                    ((k.factorial : R) *
                      (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
                        degStirlingSecond (n + 1) k lam)) +
                  (k.factorial : R) *
                    (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
                      degStirlingSecond (n + 1) k lam)) -
                lam *
                  (((k + 1).factorial : R) *
                    (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
                      degStirlingSecond (n + 1) (k + 1) lam) *
                    ((n : R) + 1)) := by
              linear_combination hcoeff
          _ = ((n : R) + 1 + 1) *
                (((k + 1).factorial : R) *
                  (algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) *
                    degStirlingSecond (n + 1 + 1) (k + 1) lam)) := by
              rw [hrhs, degStirlingSecond_succ_succ (n + 1) k lam, Nat.factorial_succ k]
              push_cast
              ring

/-- Divided generating function identity
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda \frac{X^n}{n!} =
\frac{1}{k!} (e_\lambda(X) - 1)^k$. -/
theorem degStirlingSecondSeries_eq_inv_factorial_smul_pow (k : ℕ) (lam : R) :
    degStirlingSecondSeries k lam =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (degExpSeries 1 lam - 1) ^ k := by
  rw [degExpSeries_sub_one_pow_eq_factorial_smul, smul_smul, ← map_natCast (algebraMap ℚ R),
    ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one,
    one_smul]

/-- Exponential generating function of degenerate Bell polynomials:
$\sum_{n=0}^{\infty} \phi_{n,\lambda}(x) \frac{X^n}{n!} = e^{x(e_\lambda(X) - 1)}$. -/
theorem degBellSeries_eq_subst_exp (lam x : R) :
    (PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degBellPoly n lam x) =
      (PowerSeries.exp R).subst (PowerSeries.C x * (degExpSeries 1 lam - 1)) := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C x * (degExpSeries 1 lam - 1)) = 0 := by
    simp
  have hsub : PowerSeries.HasSubst (PowerSeries.C x * (degExpSeries 1 lam - 1)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' h0
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_subst' hsub, degBellPoly_def, Finset.mul_sum]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoeff_k :
        PowerSeries.coeff n ((degExpSeries 1 lam - 1) ^ k) *
          algebraMap ℚ R (1 / (k.factorial : ℚ)) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond n k lam := by
      rw [mul_comm, ← smul_eq_mul, ← PowerSeries.coeff_smul,
        ← degStirlingSecondSeries_eq_inv_factorial_smul_pow, coeff_degStirlingSecondSeries]
    rw [PowerSeries.coeff_exp, mul_pow, ← map_pow, PowerSeries.coeff_C_mul, smul_eq_mul]
    linear_combination -x ^ k * hcoeff_k
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    apply hk
    rw [coeff_pow_eq_zero_of_constantCoeff_zero h0 hlt, smul_zero]

/-- Generating function of degenerate Bernstein polynomials:
$\frac{1}{k!} (x)_{k,\lambda} X^k e_\lambda^{1-x}(X) =
\sum_{n=k}^{\infty} B_{k,n}(x \mid \lambda) \frac{X^n}{n!}$. -/
theorem degBernsteinSeries_eq (k : ℕ) (x lam : R) :
    (PowerSeries.mk fun n ↦
      if k ≤ n then algebraMap ℚ R (1 / (n.factorial : ℚ)) * degBernsteinPoly k n x lam else 0) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        (degFallingFactorial x lam k • (PowerSeries.X ^ k * degExpSeries (1 - x) lam)) := by
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul,
    PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · simp only [coeff_degExpSeries, degBernsteinPoly_def]
    have hch :
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose k : R) =
        algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul]
      congr 1
      have hfac := Nat.choose_mul_factorial_mul_factorial hkn
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hnk0 : ((n - k).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfacq : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by
        exact_mod_cast hfac
      field_simp [hk0, hnk0, hn0]
      linarith
    calc
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((n.choose k : R) * degFallingFactorial x lam k *
            degFallingFactorial (1 - x) lam (n - k))
        = (algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose k : R)) *
            degFallingFactorial x lam k * degFallingFactorial (1 - x) lam (n - k) := by ring
      _ = algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            (degFallingFactorial x lam k *
              (algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) *
                degFallingFactorial (1 - x) lam (n - k))) := by rw [hch]; ring
  · simp

end DegenerateGeneratingComm

end Papers.arxiv_2410_04464
