module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selime Beyza Özçevik, Abdullah Dertli,
   Savaş Karaahmetoğlu, "Fibonacci-Lucas Spinors Obtained from Hybrid Numbers", arXiv:2406.15393
   (v1), https://arxiv.org/abs/2406.15393v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2406_15393.FibLucasSpinor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Fibonacci and Lucas Polynomial Spinors

This module formalizes Section 5 of Selime Beyza Özçevik, Abdullah Dertli, and
Savaş Karaahmetoğlu, *"Fibonacci-Lucas Spinors Obtained from Hybrid Numbers"*
(`arXiv:2406.15393v1`), building on `Polynomial.fibonacciPoly` and `Polynomial.lucasPoly` from
`PaperLib.NumberTheory.FibonacciPolynomial.Lucas` together with `QuaternionAlgebra.HybridNumber`
and `HybridSpinor`.

## Main declarations

* `Papers.arxiv_2406_15393.hybridFibPoly`, `Papers.arxiv_2406_15393.fibPolySpinor`,
  `Papers.arxiv_2406_15393.fibPolySpinor_add_two`: the $n$-th hybrid Fibonacci polynomial
  $HF_n(X)$, hybrid Fibonacci polynomial spinor $FSH_n(X) = \chi(HF_n(X))$, and recurrence
  $FSH_{n+2}(X) = X \cdot FSH_{n+1}(X) + FSH_n(X)$.
* `Papers.arxiv_2406_15393.hybridLucasPoly`, `Papers.arxiv_2406_15393.lucasPolySpinor`,
  `Papers.arxiv_2406_15393.lucasPolySpinor_add_two`: the $n$-th hybrid Lucas polynomial
  $HL_n(X)$, hybrid Lucas polynomial spinor $LSH_n(X) = \chi(HL_n(X))$, and recurrence.
* `Papers.arxiv_2406_15393.evalFibPolySpinor_binet`: Theorem 5.1 (Binet formula for $FSH_n(x)$).
* `Papers.arxiv_2406_15393.fibPolySpinorSeries_mul_denom`,
  `Papers.arxiv_2406_15393.hasSum_evalFibPolySpinor`: Theorem 5.2 (formal power series and
  analytic generating functions for $FSH_n(X)$).
* `Papers.arxiv_2406_15393.evalLucasPolySpinor_binet`: Theorem 5.3 (Binet formula for
  $LSH_n(x)$).
* `Papers.arxiv_2406_15393.lucasPolySpinorSeries_mul_denom`,
  `Papers.arxiv_2406_15393.hasSum_evalLucasPolySpinor`: Theorem 5.4 (formal power series and
  analytic generating functions for $LSH_n(X)$).
* `Papers.arxiv_2406_15393.lucasPolySpinor_eq_fibPolySpinor_add`,
  `Papers.arxiv_2406_15393.lucasPolySpinor_eq_two_smul_sub_X_smul`,
  `Papers.arxiv_2406_15393.X_sq_add_four_smul_fibPolySpinor`: Theorem 5.5 (companion polynomial
  spinor identities for $n \ge 1$).

## Source correspondence

* `Manuscript.tex` Section 5 (lines 505–633):
  - Fibonacci and Lucas polynomials (lines 508–530): `Polynomial.fibonacciPoly`,
    `Polynomial.lucasPoly`.
  - Hybrid Fibonacci polynomial spinor $FSH_n(x)$ and recurrence (lines 532–550):
    `hybridFibPoly`, `fibPolySpinor`, `fibPolySpinor_add_two`.
  - Theorem (lines 551–567): `evalFibPolySpinor_binet`.
  - Theorem (lines 569–577): `fibPolySpinorSeries_mul_denom`, `hasSum_evalFibPolySpinor`.
  - Hybrid Lucas polynomial spinor $LSH_n(x)$ and recurrence (lines 579–594):
    `hybridLucasPoly`, `lucasPolySpinor`, `lucasPolySpinor_add_two`.
  - Theorem (lines 595–610): `evalLucasPolySpinor_binet`.
  - Theorem (lines 612–623): `lucasPolySpinorSeries_mul_denom`, `hasSum_evalLucasPolySpinor`.
  - Theorem (lines 625–632): `lucasPolySpinor_eq_fibPolySpinor_add`,
    `lucasPolySpinor_eq_two_smul_sub_X_smul`, `X_sq_add_four_smul_fibPolySpinor`.

## Formalization Notes

* Line 526 writes $L_1(x) = 1$, whereas line 529 lists $2, x, x^2+2, \ldots$ ($L_1(x) = x$).
* Lines 548 and 592 omit the factor $x$ on $FSH_{n+1}(x)$ and $LSH_{n+1}(x)$ in the three-term
  recurrences $FSH_{n+2}(x) = x FSH_{n+1}(x) + FSH_n(x)$ and
  $LSH_{n+2}(x) = x LSH_{n+1}(x) + LSH_n(x)$.
* Lines 585–586 contain a self-referential typo writing $LSH_n(x) + h LSH_{n+2}(x)$ instead of
  $L_n(x) + h L_{n+2}(x)$ and $(L_{n+2}(x) - L_{n+1}(x)) + h L_{n+3}(x)$.
* Lines 559–565 and 599–609 contain transcription slips in the expanded Binet coefficients of
  $FSH_n(x)$ and $LSH_n(x)$ (such as $2 h x^2$ instead of $h x^2$ in $B(x)$ and
  $p(x) = h x^3 - 2 h x + b x$ instead of $h x^3 + 4 h x = h x (x^2 + 4)$).
* Lines 572–575 and 615–621 omit the factor $t$ on the $n=1$ shift in the generating functions,
  giving $FSH_1(x) + t FSH_0(x)$ and $LSH_1(x) + LSH_0(x) - x t LSH_0(x)$ instead of
  $FSH_0(x) + t (FSH_1(x) - x FSH_0(x))$ and $LSH_0(x) + t (LSH_1(x) - x LSH_0(x))$.
* Line 630 writes $(a - b)^2 FSH_n(x) = LSH_{n+1}(x) + (-1)^{n+1} LSH_{n-1}(x)$; since
  $\alpha(x)\beta(x) = -1$ and $(\alpha(x) - \beta(x))^2 = x^2 + 4$, the exact identity is
  $(x^2 + 4) FSH_n(x) = LSH_{n+1}(x) + LSH_{n-1}(x)$ (`X_sq_add_four_smul_fibPolySpinor`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15393

open QuaternionAlgebra HybridNumber Polynomial
open scoped Matrix

/-! ### 1. Hybrid Fibonacci and Lucas polynomial spinors over `R[X]` -/

section CommRing

variable (R : Type*) [CommRing R]

/-- The $n$-th hybrid Fibonacci polynomial
$HF_n(X) = F_n(X) + F_{n+1}(X) i + F_{n+2}(X) \varepsilon + F_{n+3}(X) h \in \mathbb{K}(R[X])$. -/
noncomputable def hybridFibPoly (n : ℕ) : HybridNumber R[X] where
  re := fibonacciPoly R n
  imI := fibonacciPoly R (n + 1)
  imEps := fibonacciPoly R (n + 2)
  imH := fibonacciPoly R (n + 3)

/-- The $n$-th hybrid Fibonacci polynomial spinor $FSH_n(X) = \chi(HF_n(X))$. -/
noncomputable def fibPolySpinor (n : ℕ) : HybridSpinor R[X] :=
  chi R[X] (hybridFibPoly R n)

@[simp] theorem fibPolySpinor_zero_apply (n : ℕ) :
    fibPolySpinor R n 0 =
      algebraMap R[X] (SplitComplex R[X]) (fibonacciPoly R n) +
        hUnit * algebraMap R[X] (SplitComplex R[X]) (fibonacciPoly R (n + 2)) := by
  simp [fibPolySpinor, hybridFibPoly]

@[simp] theorem fibPolySpinor_one_apply (n : ℕ) :
    fibPolySpinor R n 1 =
      algebraMap R[X] (SplitComplex R[X]) (fibonacciPoly R (n + 2) - fibonacciPoly R (n + 1)) +
        hUnit * algebraMap R[X] (SplitComplex R[X]) (fibonacciPoly R (n + 3)) := by
  simp [fibPolySpinor, hybridFibPoly]

/-- Three-term recurrence $FSH_{n+2}(X) = X \cdot FSH_{n+1}(X) + FSH_n(X)$ for hybrid Fibonacci
polynomial spinors. -/
theorem fibPolySpinor_add_two (n : ℕ) :
    fibPolySpinor R (n + 2) =
      (Polynomial.X : R[X]) • fibPolySpinor R (n + 1) + fibPolySpinor R n := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      fibPolySpinor_zero_apply, fibPolySpinor_one_apply, fibonacciPoly_add_two,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, smul_eq_mul, QuadraticAlgebra.im_add,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im,
      one_mul] <;> ring

/-- The $n$-th hybrid Lucas polynomial
$HL_n(X) = L_n(X) + L_{n+1}(X) i + L_{n+2}(X) \varepsilon + L_{n+3}(X) h \in \mathbb{K}(R[X])$. -/
noncomputable def hybridLucasPoly (n : ℕ) : HybridNumber R[X] where
  re := lucasPoly R n
  imI := lucasPoly R (n + 1)
  imEps := lucasPoly R (n + 2)
  imH := lucasPoly R (n + 3)

/-- The $n$-th hybrid Lucas polynomial spinor $LSH_n(X) = \chi(HL_n(X))$. -/
noncomputable def lucasPolySpinor (n : ℕ) : HybridSpinor R[X] :=
  chi R[X] (hybridLucasPoly R n)

@[simp] theorem lucasPolySpinor_zero_apply (n : ℕ) :
    lucasPolySpinor R n 0 =
      algebraMap R[X] (SplitComplex R[X]) (lucasPoly R n) +
        hUnit * algebraMap R[X] (SplitComplex R[X]) (lucasPoly R (n + 2)) := by
  simp [lucasPolySpinor, hybridLucasPoly]

@[simp] theorem lucasPolySpinor_one_apply (n : ℕ) :
    lucasPolySpinor R n 1 =
      algebraMap R[X] (SplitComplex R[X]) (lucasPoly R (n + 2) - lucasPoly R (n + 1)) +
        hUnit * algebraMap R[X] (SplitComplex R[X]) (lucasPoly R (n + 3)) := by
  simp [lucasPolySpinor, hybridLucasPoly]

/-- Three-term recurrence $LSH_{n+2}(X) = X \cdot LSH_{n+1}(X) + LSH_n(X)$ for hybrid Lucas
polynomial spinors. -/
theorem lucasPolySpinor_add_two (n : ℕ) :
    lucasPolySpinor R (n + 2) =
      (Polynomial.X : R[X]) • lucasPolySpinor R (n + 1) + lucasPolySpinor R n := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      lucasPolySpinor_zero_apply, lucasPolySpinor_one_apply, lucasPoly_add_two,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, smul_eq_mul, QuadraticAlgebra.im_add,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im,
      one_mul] <;> ring

/-- Theorem 5.5(i): $LSH_n(X) = FSH_{n+1}(X) + FSH_{n-1}(X)$ for all $n \ge 1$. -/
theorem lucasPolySpinor_eq_fibPolySpinor_add {n : ℕ} (hn : 1 ≤ n) :
    lucasPolySpinor R n = fibPolySpinor R (n + 1) + fibPolySpinor R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + m - 1 = m by omega, show 1 + m + 1 = m + 2 by omega, show 1 + m = m + 1 by omega]
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, lucasPolySpinor_zero_apply,
      lucasPolySpinor_one_apply, fibPolySpinor_zero_apply, fibPolySpinor_one_apply, lucasPoly_succ,
      show m + 1 + 2 = (m + 2) + 1 by omega, show m + 1 + 1 = m + 2 by omega,
      show m + 1 + 3 = (m + 3) + 1 by omega, QuadraticAlgebra.re_add,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero,
      QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_mul, hUnit_im, one_mul] <;> ring

/-- Theorem 5.5(ii): $LSH_n(X) = 2 FSH_{n+1}(X) - X \cdot FSH_n(X)$ for all $n \ge 1$. -/
theorem lucasPolySpinor_eq_two_smul_sub_X_smul {n : ℕ} (hn : 1 ≤ n) :
    lucasPolySpinor R n =
      (2 : R[X]) • fibPolySpinor R (n + 1) - (Polynomial.X : R[X]) • fibPolySpinor R n := by
  rw [lucasPolySpinor_eq_fibPolySpinor_add R hn]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + m - 1 = m by omega, show 1 + m + 1 = m + 2 by omega, show 1 + m = m + 1 by omega,
    fibPolySpinor_add_two]
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_smul, smul_eq_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_smul] <;> ring

/-- Theorem 5.5(iii): $(X^2 + 4) FSH_n(X) = LSH_{n+1}(X) + LSH_{n-1}(X)$ for all $n \ge 1$. -/
theorem X_sq_add_four_smul_fibPolySpinor {n : ℕ} (hn : 1 ≤ n) :
    ((Polynomial.X : R[X]) ^ 2 + 4) • fibPolySpinor R n =
      lucasPolySpinor R (n + 1) + lucasPolySpinor R (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + m - 1 = m by omega, show 1 + m + 1 = m + 2 by omega, show 1 + m = m + 1 by omega]
  have hc (k : ℕ) :
      ((Polynomial.X : R[X]) ^ 2 + 4) * fibonacciPoly R (k + 1) =
        lucasPoly R (k + 2) + lucasPoly R k := by
    rw [X_sq_add_four_mul_fibonacciPoly_succ, add_comm]
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      fibPolySpinor_zero_apply, fibPolySpinor_one_apply, lucasPolySpinor_zero_apply,
      lucasPolySpinor_one_apply, show m + 1 + 2 = (m + 2) + 1 by omega,
      show m + 1 + 1 = m + 2 by omega, show m + 1 + 3 = (m + 3) + 1 by omega,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, zero_add, smul_eq_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_mul, hUnit_im, one_mul]
  · exact hc m
  · rw [show m + 3 + 1 = (m + 2) + 2 by omega]
    exact hc (m + 2)
  · rw [show m + 3 + 1 = (m + 2) + 2 by omega, show m + 2 + 1 = (m + 1) + 2 by omega, mul_sub,
      hc (m + 2), hc (m + 1)]
    ring
  · rw [show m + 2 + 3 = (m + 3) + 2 by omega, show m + 2 + 1 = m + 3 by omega]
    exact hc (m + 3)

/-! ### 2. Formal generating series (Theorems 5.2 and 5.4) -/

/-- Formal generating power series $\sum_{n=0}^{\infty} FSH_n(X) T^n$ in
`PowerSeries (HybridSpinor R[X])`. -/
noncomputable def fibPolySpinorSeries : PowerSeries (HybridSpinor R[X]) :=
  PowerSeries.mk (fibPolySpinor R)

/-- Theorem 5.2 (formal generating function):
$(1 - X T - T^2) \sum_{n=0}^{\infty} FSH_n(X) T^n = FSH_0(X) + (FSH_1(X) - X \cdot FSH_0(X)) T$.
-/
theorem fibPolySpinorSeries_mul_denom (n : ℕ) :
    PowerSeries.coeff n (fibPolySpinorSeries R) -
      (if 1 ≤ n then (Polynomial.X : R[X]) • PowerSeries.coeff (n - 1) (fibPolySpinorSeries R)
        else 0) -
      (if 2 ≤ n then PowerSeries.coeff (n - 2) (fibPolySpinorSeries R) else 0) =
      if n = 0 then fibPolySpinor R 0
      else if n = 1 then fibPolySpinor R 1 - (Polynomial.X : R[X]) • fibPolySpinor R 0 else 0 := by
  simp only [fibPolySpinorSeries, PowerSeries.coeff_mk]
  rcases n with _ | _ | k
  · simp
  · simp
  · have hk0 : k + 2 ≠ 0 := by omega
    have hk1 : k + 2 ≠ 1 := by omega
    rw [show k + 1 + 1 = k + 2 by omega]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.add_sub_cancel, hk0, hk1]
    rw [show k + 2 - 1 = k + 1 by omega, fibPolySpinor_add_two]
    abel

/-- Formal generating power series $\sum_{n=0}^{\infty} LSH_n(X) T^n$ in
`PowerSeries (HybridSpinor R[X])`. -/
noncomputable def lucasPolySpinorSeries : PowerSeries (HybridSpinor R[X]) :=
  PowerSeries.mk (lucasPolySpinor R)

/-- Theorem 5.4 (formal generating function):
$(1 - X T - T^2) \sum_{n=0}^{\infty} LSH_n(X) T^n = LSH_0(X) + (LSH_1(X) - X \cdot LSH_0(X)) T$.
-/
theorem lucasPolySpinorSeries_mul_denom (n : ℕ) :
    PowerSeries.coeff n (lucasPolySpinorSeries R) -
      (if 1 ≤ n then (Polynomial.X : R[X]) • PowerSeries.coeff (n - 1) (lucasPolySpinorSeries R)
        else 0) -
      (if 2 ≤ n then PowerSeries.coeff (n - 2) (lucasPolySpinorSeries R) else 0) =
      if n = 0 then lucasPolySpinor R 0
      else if n = 1 then lucasPolySpinor R 1 - (Polynomial.X : R[X]) • lucasPolySpinor R 0
      else 0 := by
  simp only [lucasPolySpinorSeries, PowerSeries.coeff_mk]
  rcases n with _ | _ | k
  · simp
  · simp
  · have hk0 : k + 2 ≠ 0 := by omega
    have hk1 : k + 2 ≠ 1 := by omega
    rw [show k + 1 + 1 = k + 2 by omega]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.add_sub_cancel, hk0, hk1]
    rw [show k + 2 - 1 = k + 1 by omega, lucasPolySpinor_add_two]
    abel

end CommRing

/-! ### 3. Evaluation at `x : ℝ`, Binet formulas, and analytic generating functions -/

section RealPolyBinet

/-- Discriminant root $c(x) = \sqrt{x^2 + 4}$. -/
noncomputable def polyDiscSqrt (x : ℝ) : ℝ := Real.sqrt (x ^ 2 + 4)

/-- Characteristic root $\alpha(x) = \frac{x + \sqrt{x^2 + 4}}{2}$ of $t^2 - x t - 1 = 0$. -/
noncomputable def polyAlpha (x : ℝ) : ℝ := (x + polyDiscSqrt x) / 2

/-- Characteristic root $\beta(x) = \frac{x - \sqrt{x^2 + 4}}{2}$ of $t^2 - x t - 1 = 0$. -/
noncomputable def polyBeta (x : ℝ) : ℝ := (x - polyDiscSqrt x) / 2

private lemma polyDiscSqrt_sq (x : ℝ) : polyDiscSqrt x ^ 2 = x ^ 2 + 4 :=
  Real.sq_sqrt (by positivity)

private lemma polyDiscSqrt_ne_zero (x : ℝ) : polyDiscSqrt x ≠ 0 := by
  unfold polyDiscSqrt
  positivity

/-- $(\alpha(x) - \beta(x))^2 = x^2 + 4$. -/
theorem polyAlpha_sub_polyBeta_sq (x : ℝ) : (polyAlpha x - polyBeta x) ^ 2 = x ^ 2 + 4 := by
  have hdiff : polyAlpha x - polyBeta x = polyDiscSqrt x := by unfold polyAlpha polyBeta; ring
  rw [hdiff, polyDiscSqrt_sq]

private lemma polyAlpha_sq (x : ℝ) : polyAlpha x ^ 2 = x * polyAlpha x + 1 := by
  unfold polyAlpha
  nlinarith [polyDiscSqrt_sq x]

private lemma polyBeta_sq (x : ℝ) : polyBeta x ^ 2 = x * polyBeta x + 1 := by
  unfold polyBeta
  nlinarith [polyDiscSqrt_sq x]

private lemma eval_fibonacciPoly_binet (x : ℝ) (n : ℕ) :
    (fibonacciPoly ℝ n).eval x = (polyAlpha x ^ n - polyBeta x ^ n) / polyDiscSqrt x := by
  have hmul : (fibonacciPoly ℝ n).eval x * polyDiscSqrt x = polyAlpha x ^ n - polyBeta x ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp only [fibonacciPoly_one, eval_one, one_mul, pow_one, polyAlpha, polyBeta]
      ring
    | more n ih0 ih1 =>
      rw [fibonacciPoly_add_two, eval_add, eval_mul, eval_X, add_mul, mul_assoc, ih1, ih0,
        pow_add (polyAlpha x) n 2, pow_add (polyBeta x) n 2, polyAlpha_sq, polyBeta_sq]
      ring
  exact eq_div_of_mul_eq (polyDiscSqrt_ne_zero x) hmul

private lemma eval_lucasPoly_binet (x : ℝ) (n : ℕ) :
    (lucasPoly ℝ n).eval x = polyAlpha x ^ n + polyBeta x ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [lucasPoly_zero, eval_ofNat, pow_zero]
    norm_num
  | one =>
    simp only [lucasPoly_one, eval_X, pow_one, polyAlpha, polyBeta]
    ring
  | more n ih0 ih1 =>
    rw [lucasPoly_add_two, eval_add, eval_mul, eval_X, ih1, ih0,
      pow_add (polyAlpha x) n 2, pow_add (polyBeta x) n 2, polyAlpha_sq, polyBeta_sq]
    ring

/-- Evaluation of the hybrid Fibonacci polynomial spinor $FSH_n(X)$ at $x \in \mathbb{R}$. -/
noncomputable def evalFibPolySpinor (x : ℝ) (n : ℕ) : HybridSpinor ℝ :=
  fun i ↦
    ⟨((fibPolySpinor ℝ n i).re).eval x, ((fibPolySpinor ℝ n i).im).eval x⟩

/-- Evaluation of the hybrid Lucas polynomial spinor $LSH_n(X)$ at $x \in \mathbb{R}$. -/
noncomputable def evalLucasPolySpinor (x : ℝ) (n : ℕ) : HybridSpinor ℝ :=
  fun i ↦
    ⟨((lucasPolySpinor ℝ n i).re).eval x, ((lucasPolySpinor ℝ n i).im).eval x⟩

/-- Theorem 5.1 (Binet formula for hybrid Fibonacci polynomial spinors $FSH_n(x)$):
$$FSH_n(x) = \frac{1}{\sqrt{x^2 + 4}}\left(
\begin{bmatrix} 1 + h \alpha(x)^2 \\ (\alpha(x)^2 - \alpha(x)) + h \alpha(x)^3 \end{bmatrix}
\alpha(x)^n -
\begin{bmatrix} 1 + h \beta(x)^2 \\ (\beta(x)^2 - \beta(x)) + h \beta(x)^3 \end{bmatrix}
\beta(x)^n\right).$$ -/
theorem evalFibPolySpinor_binet (x : ℝ) (n : ℕ) :
    evalFibPolySpinor x n =
      (polyDiscSqrt x)⁻¹ •
        ((polyAlpha x ^ n) •
          ![1 + hUnit * algebraMap ℝ (SplitComplex ℝ) (polyAlpha x ^ 2),
            algebraMap ℝ (SplitComplex ℝ) (polyAlpha x ^ 2 - polyAlpha x) +
              hUnit * algebraMap ℝ (SplitComplex ℝ) (polyAlpha x ^ 3)] -
        (polyBeta x ^ n) •
          ![1 + hUnit * algebraMap ℝ (SplitComplex ℝ) (polyBeta x ^ 2),
            algebraMap ℝ (SplitComplex ℝ) (polyBeta x ^ 2 - polyBeta x) +
              hUnit * algebraMap ℝ (SplitComplex ℝ) (polyBeta x ^ 3)]) := by
  have hc : polyDiscSqrt x ≠ 0 := polyDiscSqrt_ne_zero x
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, evalFibPolySpinor,
      fibPolySpinor_zero_apply, fibPolySpinor_one_apply, Pi.smul_apply, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, zero_add, smul_eq_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.im_one, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im,
      one_mul, eval_sub]
  · rw [eval_fibonacciPoly_binet]; field_simp [hc]
  · rw [eval_fibonacciPoly_binet, pow_add (polyAlpha x) n 2, pow_add (polyBeta x) n 2]
    field_simp [hc]
  · rw [eval_fibonacciPoly_binet (n := n + 2), eval_fibonacciPoly_binet (n := n + 1),
      pow_add (polyAlpha x) n 2, pow_add (polyBeta x) n 2, pow_succ (polyAlpha x) n,
      pow_succ (polyBeta x) n]
    field_simp [hc]; ring
  · rw [eval_fibonacciPoly_binet, pow_add (polyAlpha x) n 3, pow_add (polyBeta x) n 3]
    field_simp [hc]

/-- Theorem 5.3 (Binet formula for hybrid Lucas polynomial spinors $LSH_n(x)$):
$$LSH_n(x) =
\begin{bmatrix} 1 + h \alpha(x)^2 \\ (\alpha(x)^2 - \alpha(x)) + h \alpha(x)^3 \end{bmatrix}
\alpha(x)^n +
\begin{bmatrix} 1 + h \beta(x)^2 \\ (\beta(x)^2 - \beta(x)) + h \beta(x)^3 \end{bmatrix}
\beta(x)^n.$$ -/
theorem evalLucasPolySpinor_binet (x : ℝ) (n : ℕ) :
    evalLucasPolySpinor x n =
      (polyAlpha x ^ n) •
        ![1 + hUnit * algebraMap ℝ (SplitComplex ℝ) (polyAlpha x ^ 2),
          algebraMap ℝ (SplitComplex ℝ) (polyAlpha x ^ 2 - polyAlpha x) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (polyAlpha x ^ 3)] +
      (polyBeta x ^ n) •
        ![1 + hUnit * algebraMap ℝ (SplitComplex ℝ) (polyBeta x ^ 2),
          algebraMap ℝ (SplitComplex ℝ) (polyBeta x ^ 2 - polyBeta x) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (polyBeta x ^ 3)] := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, evalLucasPolySpinor,
      lucasPolySpinor_zero_apply, lucasPolySpinor_one_apply, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.re_one, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, zero_add, smul_eq_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.im_one, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im,
      one_mul, eval_sub]
  · rw [eval_lucasPoly_binet]; ring
  · rw [eval_lucasPoly_binet, pow_add (polyAlpha x) n 2, pow_add (polyBeta x) n 2]
  · rw [eval_lucasPoly_binet (n := n + 2), eval_lucasPoly_binet (n := n + 1),
      pow_add (polyAlpha x) n 2, pow_add (polyBeta x) n 2, pow_succ (polyAlpha x) n,
      pow_succ (polyBeta x) n]
    ring
  · rw [eval_lucasPoly_binet, pow_add (polyAlpha x) n 3, pow_add (polyBeta x) n 3]

private lemma one_sub_x_mul_t_sub_t_sq_eq (x t : ℝ) :
    1 - x * t - t ^ 2 = (1 - t * polyAlpha x) * (1 - t * polyBeta x) := by
  unfold polyAlpha polyBeta
  nlinarith [polyDiscSqrt_sq x]

private lemma hasSum_eval_fib_shift {x t : ℝ} (ha : |t * polyAlpha x| < 1)
    (hb : |t * polyBeta x| < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (fibonacciPoly ℝ (n + k)).eval x * t ^ n)
      (((fibonacciPoly ℝ k).eval x +
        ((fibonacciPoly ℝ (k + 1)).eval x - x * (fibonacciPoly ℝ k).eval x) * t) /
        (1 - x * t - t ^ 2)) := by
  have hsa := hasSum_geometric_of_abs_lt_one ha
  have hsb := hasSum_geometric_of_abs_lt_one hb
  have hsub := ((hsa.mul_left (polyAlpha x ^ k)).sub (hsb.mul_left (polyBeta x ^ k))).div_const
    (polyDiscSqrt x)
  have hfun : (fun n : ℕ ↦
      (polyAlpha x ^ k * (t * polyAlpha x) ^ n - polyBeta x ^ k * (t * polyBeta x) ^ n) /
        polyDiscSqrt x) =
      fun n : ℕ ↦ (fibonacciPoly ℝ (n + k)).eval x * t ^ n := by
    ext n
    rw [eval_fibonacciPoly_binet, mul_pow, mul_pow, pow_add (polyAlpha x) n k,
      pow_add (polyBeta x) n k]
    ring
  rw [hfun] at hsub
  have ha_ne : 1 - t * polyAlpha x ≠ 0 := by rw [abs_lt] at ha; linarith
  have hb_ne : 1 - t * polyBeta x ≠ 0 := by rw [abs_lt] at hb; linarith
  have hval : (polyAlpha x ^ k * (1 - t * polyAlpha x)⁻¹ -
      polyBeta x ^ k * (1 - t * polyBeta x)⁻¹) / polyDiscSqrt x =
      ((fibonacciPoly ℝ k).eval x +
        ((fibonacciPoly ℝ (k + 1)).eval x - x * (fibonacciPoly ℝ k).eval x) * t) /
        (1 - x * t - t ^ 2) := by
    rw [one_sub_x_mul_t_sub_t_sq_eq, eval_fibonacciPoly_binet x k,
      eval_fibonacciPoly_binet x (k + 1)]
    field_simp [ha_ne, hb_ne, polyDiscSqrt_ne_zero x]
    have hprod : polyAlpha x * polyBeta x + 1 = 0 := by
      unfold polyAlpha polyBeta; nlinarith [polyDiscSqrt_sq x]
    cases k with
    | zero =>
      simp only [pow_zero]
      unfold polyAlpha polyBeta; ring
    | succ m =>
      rw [pow_add (polyAlpha x) m 2, pow_add (polyBeta x) m 2, polyAlpha_sq, polyBeta_sq,
        pow_succ (polyAlpha x) m, pow_succ (polyBeta x) m]
      linear_combination -t * (polyAlpha x ^ m - polyBeta x ^ m) * hprod
  rwa [hval] at hsub

private lemma hasSum_eval_lucas_shift {x t : ℝ} (ha : |t * polyAlpha x| < 1)
    (hb : |t * polyBeta x| < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (lucasPoly ℝ (n + k)).eval x * t ^ n)
      (((lucasPoly ℝ k).eval x +
        ((lucasPoly ℝ (k + 1)).eval x - x * (lucasPoly ℝ k).eval x) * t) /
        (1 - x * t - t ^ 2)) := by
  have hsa := hasSum_geometric_of_abs_lt_one ha
  have hsb := hasSum_geometric_of_abs_lt_one hb
  have hadd := (hsa.mul_left (polyAlpha x ^ k)).add (hsb.mul_left (polyBeta x ^ k))
  have hfun : (fun n : ℕ ↦
      polyAlpha x ^ k * (t * polyAlpha x) ^ n + polyBeta x ^ k * (t * polyBeta x) ^ n) =
      fun n : ℕ ↦ (lucasPoly ℝ (n + k)).eval x * t ^ n := by
    ext n
    rw [eval_lucasPoly_binet, mul_pow, mul_pow, pow_add (polyAlpha x) n k,
      pow_add (polyBeta x) n k]
    ring
  rw [hfun] at hadd
  have ha_ne : 1 - t * polyAlpha x ≠ 0 := by rw [abs_lt] at ha; linarith
  have hb_ne : 1 - t * polyBeta x ≠ 0 := by rw [abs_lt] at hb; linarith
  have hval : polyAlpha x ^ k * (1 - t * polyAlpha x)⁻¹ +
      polyBeta x ^ k * (1 - t * polyBeta x)⁻¹ =
      ((lucasPoly ℝ k).eval x +
        ((lucasPoly ℝ (k + 1)).eval x - x * (lucasPoly ℝ k).eval x) * t) /
        (1 - x * t - t ^ 2) := by
    rw [one_sub_x_mul_t_sub_t_sq_eq, eval_lucasPoly_binet x k,
      eval_lucasPoly_binet x (k + 1)]
    field_simp [ha_ne, hb_ne]
    have hprod : polyAlpha x * polyBeta x + 1 = 0 := by
      unfold polyAlpha polyBeta; nlinarith [polyDiscSqrt_sq x]
    cases k with
    | zero =>
      simp only [pow_zero]
      unfold polyAlpha polyBeta; ring
    | succ m =>
      rw [pow_add (polyAlpha x) m 2, pow_add (polyBeta x) m 2, polyAlpha_sq, polyBeta_sq,
        pow_succ (polyAlpha x) m, pow_succ (polyBeta x) m]
      linear_combination -t * (polyAlpha x ^ m + polyBeta x ^ m) * hprod
  rwa [hval] at hadd

/-- Theorem 5.2 (analytic generating function over `ℝ` for $|t \alpha(x)| < 1$ and
$|t \beta(x)| < 1$):
$$\sum_{n=0}^{\infty} t^n FSH_n(x) = \frac{1}{1 - x t - t^2}
\begin{bmatrix} t + h(x + t) \\ (x - 1 + t) + h(x^2 + 1 + x t) \end{bmatrix}.$$ -/
theorem hasSum_evalFibPolySpinor {x t : ℝ} (ha : |t * polyAlpha x| < 1)
    (hb : |t * polyBeta x| < 1) :
    SpinorHasSum (fun n : ℕ ↦ t ^ n • evalFibPolySpinor x n)
      ((1 - x * t - t ^ 2)⁻¹ •
        ![algebraMap ℝ (SplitComplex ℝ) t + hUnit * algebraMap ℝ (SplitComplex ℝ) (x + t),
          algebraMap ℝ (SplitComplex ℝ) (x - 1 + t) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (x ^ 2 + 1 + x * t)]) := by
  have hf0 := hasSum_eval_fib_shift ha hb 0
  have hf1 := hasSum_eval_fib_shift ha hb 1
  have hf2 := hasSum_eval_fib_shift ha hb 2
  have hf3 := hasSum_eval_fib_shift ha hb 3
  have hf2_val : (fibonacciPoly ℝ 2).eval x = x := by simp
  have hf3_val : (fibonacciPoly ℝ 3).eval x = x ^ 2 + 1 := by simp; ring
  have hf4_val : (fibonacciPoly ℝ 4).eval x = x ^ 3 + 2 * x := by simp; ring
  intro i
  fin_cases i
  · refine ⟨?_, ?_⟩
    · convert hf0 using 1
      · ext n; simp [evalFibPolySpinor, mul_comm]
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul, hUnit_re, zero_mul, mul_zero,
          add_zero, smul_eq_mul, fibonacciPoly_zero, eval_zero, zero_add, fibonacciPoly_one,
          eval_one, sub_zero, one_mul, div_eq_inv_mul]
    · convert hf2 using 1
      · ext n; simp [evalFibPolySpinor, mul_comm]
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im,
          QuadraticAlgebra.im_mul, hUnit_im, one_mul, hUnit_re, zero_mul,
          QuadraticAlgebra.algebraMap_re, add_zero, zero_add, smul_eq_mul, Nat.reduceAdd,
          hf2_val, hf3_val, div_eq_inv_mul]
        ring
  · refine ⟨?_, ?_⟩
    · convert hf2.sub hf1 using 1
      · ext n; simp [evalFibPolySpinor]; ring
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul,
          hUnit_re, zero_mul, mul_zero, add_zero, smul_eq_mul, Nat.reduceAdd, fibonacciPoly_one,
          eval_one, hf2_val, hf3_val, div_eq_inv_mul]
        ring
    · convert hf3 using 1
      · ext n; simp [evalFibPolySpinor, mul_comm]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im, one_mul, hUnit_re,
          zero_mul, QuadraticAlgebra.algebraMap_re, add_zero, zero_add, smul_eq_mul,
          Nat.reduceAdd, hf3_val, hf4_val, div_eq_inv_mul]
        ring

/-- Theorem 5.4 (analytic generating function over `ℝ` for $|t \alpha(x)| < 1$ and
$|t \beta(x)| < 1$):
$$\sum_{n=0}^{\infty} t^n LSH_n(x) = \frac{1}{1 - x t - t^2}
\begin{bmatrix} 2 - x t + h(x^2 + 2 + x t) \\
(x^2 - x + 2 + (x - 2)t) + h(x^3 + 3x + (x^2 + 2)t) \end{bmatrix}.$$ -/
theorem hasSum_evalLucasPolySpinor {x t : ℝ} (ha : |t * polyAlpha x| < 1)
    (hb : |t * polyBeta x| < 1) :
    SpinorHasSum (fun n : ℕ ↦ t ^ n • evalLucasPolySpinor x n)
      ((1 - x * t - t ^ 2)⁻¹ •
        ![algebraMap ℝ (SplitComplex ℝ) (2 - x * t) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (x ^ 2 + 2 + x * t),
          algebraMap ℝ (SplitComplex ℝ) (x ^ 2 - x + 2 + (x - 2) * t) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (x ^ 3 + 3 * x + (x ^ 2 + 2) * t)]) := by
  have hl0 := hasSum_eval_lucas_shift ha hb 0
  have hl1 := hasSum_eval_lucas_shift ha hb 1
  have hl2 := hasSum_eval_lucas_shift ha hb 2
  have hl3 := hasSum_eval_lucas_shift ha hb 3
  have hl2_val : (lucasPoly ℝ 2).eval x = x ^ 2 + 2 := by simp; ring
  have hl3_val : (lucasPoly ℝ 3).eval x = x ^ 3 + 3 * x := by simp; ring
  have hl4_val : (lucasPoly ℝ 4).eval x = x ^ 4 + 4 * x ^ 2 + 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, lucasPoly_add_two, eval_add, eval_mul, eval_X,
      lucasPoly_three, lucasPoly_two]
    simp; ring
  intro i
  fin_cases i
  · refine ⟨?_, ?_⟩
    · convert hl0 using 1
      · ext n; simp [evalLucasPolySpinor, mul_comm]
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul, hUnit_re, zero_mul, mul_zero,
          add_zero, smul_eq_mul, lucasPoly_zero, eval_ofNat, zero_add,
          lucasPoly_one, eval_X, div_eq_inv_mul]
        ring
    · convert hl2 using 1
      · ext n; simp [evalLucasPolySpinor, mul_comm]
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im,
          QuadraticAlgebra.im_mul, hUnit_im, one_mul, hUnit_re, zero_mul,
          QuadraticAlgebra.algebraMap_re, add_zero, zero_add, smul_eq_mul, Nat.reduceAdd,
          hl2_val, hl3_val, div_eq_inv_mul]
        ring
  · refine ⟨?_, ?_⟩
    · convert hl2.sub hl1 using 1
      · ext n; simp [evalLucasPolySpinor]; ring
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul,
          hUnit_re, zero_mul, mul_zero, add_zero, smul_eq_mul, Nat.reduceAdd, lucasPoly_one,
          eval_X, hl2_val, hl3_val, div_eq_inv_mul]
        ring
    · convert hl3 using 1
      · ext n; simp [evalLucasPolySpinor, mul_comm]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im, one_mul, hUnit_re,
          zero_mul, QuadraticAlgebra.algebraMap_re, add_zero, zero_add, smul_eq_mul,
          Nat.reduceAdd, hl3_val, hl4_val, div_eq_inv_mul]
        ring

end RealPolyBinet

end Papers.arxiv_2406_15393
