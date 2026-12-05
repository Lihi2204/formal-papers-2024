module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Functions by Modified Goodman-Sharma Operators",
   arXiv:2410.06908v1, https://arxiv.org/abs/2410.06908v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06908.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminary Identities for Bernstein Basis Polynomials and Auxiliary Functions

Formalization of foundational identities for Bernstein basis polynomials $P_{n, k}(x)$,
low-order Bernstein central moments $\mu_{n, i}(x)$, the auxiliary polynomial $T_{n, k}(x)$,
the quadratic moment sum $\Phi(\alpha)$, and the tail series $\lambda(n)$ and $\theta(n)$.

## Main declarations

- `Papers.arxiv_2410_06908.sum_mul_bernsteinBasis`,
  `Papers.arxiv_2410_06908.sum_sub_mul_bernsteinBasis`,
  `Papers.arxiv_2410_06908.sum_mul_pred_bernsteinBasis`,
  `Papers.arxiv_2410_06908.sum_sub_mul_pred_bernsteinBasis`,
  `Papers.arxiv_2410_06908.deriv_bernsteinBasis`,
  `Papers.arxiv_2410_06908.iteratedDeriv_two_bernsteinBasis`,
  `Papers.arxiv_2410_06908.proposition_2_1_a`: combinatorial and differential identities for
  Bernstein basis polynomials.
- `Papers.arxiv_2410_06908.bernsteinCentralMoment_zero`,
  `Papers.arxiv_2410_06908.bernsteinCentralMoment_one`,
  `Papers.arxiv_2410_06908.bernsteinCentralMoment_two`,
  `Papers.arxiv_2410_06908.bernsteinCentralMoment_three`,
  `Papers.arxiv_2410_06908.bernsteinCentralMoment_four`,
  `Papers.arxiv_2410_06908.proposition_2_1_b`: closed forms for the low-order Bernstein
  central moments $\mu_{n, i}(x)$ for $0 \le i \le 4$.
- `Papers.arxiv_2410_06908.auxiliaryT_eq_moment_form`,
  `Papers.arxiv_2410_06908.hasDerivAt_auxiliaryT`,
  `Papers.arxiv_2410_06908.deriv_auxiliaryT`,
  `Papers.arxiv_2410_06908.iteratedDeriv_two_auxiliaryT`,
  `Papers.arxiv_2410_06908.iteratedDeriv_two_auxiliaryT_nonneg`,
  `Papers.arxiv_2410_06908.proposition_2_3_a_Ioo`,
  `Papers.arxiv_2410_06908.proposition_2_3_a`,
  `Papers.arxiv_2410_06908.proposition_2_3_b`: differential and moment identities for
  $T_{n, k}(x)$ and $\Phi(\alpha)$.
- `Papers.arxiv_2410_06908.summable_tailLambda`,
  `Papers.arxiv_2410_06908.summable_tailTheta`,
  `Papers.arxiv_2410_06908.proposition_2_4`: summability and sharp two-sided/upper bounds
  for $\lambda(n)$ and $\theta(n)$.

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  Proposition 2.1 (`pr:2.1`, `\eqref{eq:2.1}`--`\eqref{eq:2.5}`), `\eqref{eq:2.7}`,
  `\eqref{eq:2.8}`, `\eqref{eq:2.9}`, Proposition 2.3 (`pr:2.3`, `\eqref{eq:2.10}`),
  Proposition 2.4 (`pr:2.4`, `\eqref{eq:2.11}`--`\eqref{eq:2.12}`).
-/

public section

namespace Papers.arxiv_2410_06908

open Filter Polynomial Set
open scoped Topology unitInterval

/-! ### Bernstein Basis Identities (Proposition 2.1(a)) -/

/-- First factorial moment identity $\sum_{k=0}^n k P_{n, k}(x) = n x$. -/
theorem sum_mul_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernsteinBasis n (k : ℤ) x = (n : ℝ) * x := by
  have h := congrArg (Polynomial.eval x) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [Polynomial.eval_finsetSum, nsmul_eq_mul, Polynomial.eval_mul,
    Polynomial.eval_natCast, Polynomial.eval_X] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [bernsteinBasis_def]

/-- Complementary first moment identity $\sum_{k=0}^n (n - k) P_{n, k}(x) = n(1 - x)$. -/
theorem sum_sub_mul_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((n : ℝ) - (k : ℝ)) * bernsteinBasis n (k : ℤ) x =
      (n : ℝ) * (1 - x) := by
  have hsub : ∀ k ∈ Finset.range (n + 1),
      ((n : ℝ) - (k : ℝ)) * bernsteinBasis n (k : ℤ) x =
        (n : ℝ) * bernsteinBasis n (k : ℤ) x - (k : ℝ) * bernsteinBasis n (k : ℤ) x := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bernsteinBasis_sum, sum_mul_bernsteinBasis]
  ring

private lemma choose_sub_two_nat (m j : ℕ) :
    (m + 2) * (m + 1) * m.choose j = (j + 2) * (j + 1) * (m + 2).choose (j + 2) := by
  have hc1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
  have hc2 := Nat.add_one_mul_choose_eq m j
  calc
    (m + 2) * (m + 1) * m.choose j = (m + 2) * ((m + 1) * m.choose j) := by ring
    _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by rw [hc2]
    _ = ((m + 2) * (m + 1).choose (j + 1)) * (j + 1) := by ring
    _ = ((m + 2).choose (j + 2) * (j + 2)) * (j + 1) := by rw [hc1]
    _ = (j + 2) * (j + 1) * (m + 2).choose (j + 2) := by ring

/-- Second falling factorial moment $\sum_{k=0}^n k(k - 1) P_{n, k}(x) = n(n - 1) x^2$. -/
theorem sum_mul_pred_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bernsteinBasis n (k : ℤ) x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right, mul_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) *
          bernsteinBasis (m + 1 + 1) ((j + 1 + 1 : ℕ) : ℤ) x =
            ((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) - 1) * x ^ 2 *
              bernsteinBasis m (j : ℤ) x := by
      intro j _
      simp only [bernsteinBasis_ofNat]
      have hc : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
          ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((m + 2).choose (j + 2) : ℝ) := by
        exact_mod_cast choose_sub_two_nat m j
      have hexp1 : x ^ (j + 1 + 1) = x ^ 2 * x ^ j := by ring
      have hexp2 : (m + 1 + 1) - (j + 1 + 1) = m - j := by omega
      rw [hexp1, hexp2]
      push_cast at hc ⊢
      have hlhs : ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 1 - 1) *
          (((m + 2).choose (j + 2) : ℝ) * (x ^ 2 * x ^ j) * (1 - x) ^ (m - j)) =
            (((j : ℝ) + 2) * ((j : ℝ) + 1) * ((m + 2).choose (j + 2) : ℝ)) *
              (x ^ 2 * x ^ j * (1 - x) ^ (m - j)) := by ring
      rw [hlhs, ← hc]
      ring
    calc
      (∑ j ∈ Finset.range (m + 1),
        ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1) *
          bernsteinBasis (m + 1 + 1) ((j : ℤ) + 1 + 1) x) =
        ∑ j ∈ Finset.range (m + 1),
          ((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) - 1) * x ^ 2 *
            bernsteinBasis m (j : ℤ) x := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have h := hterm j hj
          push_cast at h ⊢
          convert h using 2; ring
      _ = ((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) - 1) * x ^ 2 := by
          rw [← Finset.mul_sum, bernsteinBasis_sum]
          push_cast
          ring
    push_cast
    ring

/-- Complementary second falling factorial moment
$\sum_{k=0}^n (n - k)(n - k - 1) P_{n, k}(x) = n(n - 1)(1 - x)^2$. -/
theorem sum_sub_mul_pred_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * bernsteinBasis n (k : ℤ) x =
        (n : ℝ) * ((n : ℝ) - 1) * (1 - x) ^ 2 := by
  have hdecomp : ∀ k ∈ Finset.range (n + 1),
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * bernsteinBasis n (k : ℤ) x =
        (k : ℝ) * ((k : ℝ) - 1) * bernsteinBasis n (k : ℤ) x -
          2 * ((n : ℝ) - 1) * ((k : ℝ) * bernsteinBasis n (k : ℤ) x) +
          (n : ℝ) * ((n : ℝ) - 1) * bernsteinBasis n (k : ℤ) x := by
    intro k _
    ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_mul_pred_bernsteinBasis, sum_mul_bernsteinBasis,
    bernsteinBasis_sum]
  ring

/-- First derivative formula
$P_{n, k}'(x) = n (P_{n - 1, k - 1}(x) - P_{n - 1, k}(x))$ for $n \ge 1$. -/
theorem deriv_bernsteinBasis {n : ℕ} (hn : 1 ≤ n) (k : ℤ) (x : ℝ) :
    deriv (bernsteinBasis n k) x =
      (n : ℝ) * (bernsteinBasis (n - 1) (k - 1) x - bernsteinBasis (n - 1) k x) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hsub_n : d + 1 - 1 = d := Nat.add_sub_cancel d 1
  rw [hsub_n]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hfn : bernsteinBasis (d + 1) k = fun _ ↦ (0 : ℝ) := by
      ext y
      exact bernsteinBasis_of_neg (d + 1) hk y
    have hk1 : k - 1 < 0 := by omega
    rw [hfn, bernsteinBasis_of_neg d hk1, bernsteinBasis_of_neg d hk]
    simp
  · have hfn : bernsteinBasis (d + 1) 0 = fun y ↦ (bernsteinPolynomial ℝ (d + 1) 0).eval y := by
      ext y
      simp [bernsteinBasis_def]
    rw [hfn, ((bernsteinPolynomial ℝ (d + 1) 0).hasDerivAt x).deriv,
      bernsteinPolynomial.derivative_zero, hsub_n]
    simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_natCast]
    have h0 : bernsteinBasis d 0 x = (bernsteinPolynomial ℝ d 0).eval x := by
      simp [bernsteinBasis_def]
    have hm1 : (0 : ℤ) - 1 < 0 := by norm_num
    rw [bernsteinBasis_of_neg d hm1, h0]
    ring
  · lift k to ℕ using hk.le
    have hk_ne : k ≠ 0 := by exact_mod_cast hk.ne'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    have h0 : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) := Int.natCast_nonneg (m + 1)
    have hfn : bernsteinBasis (d + 1) ((m + 1 : ℕ) : ℤ) =
        fun y ↦ (bernsteinPolynomial ℝ (d + 1) (m + 1)).eval y := by
      ext y
      rw [bernsteinBasis_def, ite_eq_left_iff.mpr (fun h ↦ (h h0).elim), Int.toNat_natCast]
    rw [hfn, ((bernsteinPolynomial ℝ (d + 1) (m + 1)).hasDerivAt x).deriv,
      bernsteinPolynomial.derivative_succ, hsub_n]
    simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_sub]
    have hm : bernsteinBasis d (m : ℤ) x = (bernsteinPolynomial ℝ d m).eval x := by
      simp [bernsteinBasis_def]
    have hm1 : bernsteinBasis d ((m + 1 : ℕ) : ℤ) x =
        (bernsteinPolynomial ℝ d (m + 1)).eval x := by
      rw [bernsteinBasis_def, ite_eq_left_iff.mpr (fun h ↦ (h h0).elim), Int.toNat_natCast]
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
    rw [hsub, hm, hm1]

/-- Second derivative formula
$P_{n, k}''(x) = n(n - 1)(P_{n - 2, k - 2}(x) - 2 P_{n - 2, k - 1}(x) + P_{n - 2, k}(x))$
for $n \ge 2$. -/
theorem iteratedDeriv_two_bernsteinBasis {n : ℕ} (hn : 2 ≤ n) (k : ℤ) (x : ℝ) :
    iteratedDeriv 2 (bernsteinBasis n k) x =
      (n : ℝ) * ((n : ℝ) - 1) *
        (bernsteinBasis (n - 2) (k - 2) x - 2 * bernsteinBasis (n - 2) (k - 1) x +
          bernsteinBasis (n - 2) k x) := by
  have h1 : deriv (bernsteinBasis n k) =
      fun y ↦ (n : ℝ) * (bernsteinBasis (n - 1) (k - 1) y - bernsteinBasis (n - 1) k y) := by
    ext y
    exact deriv_bernsteinBasis (by omega) k y
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, deriv_const_mul]
  · change (n : ℝ) * deriv (bernsteinBasis (n - 1) (k - 1) - bernsteinBasis (n - 1) k) x = _
    rw [deriv_sub (differentiable_bernsteinBasis (n - 1) (k - 1)).differentiableAt
      (differentiable_bernsteinBasis (n - 1) k).differentiableAt,
      deriv_bernsteinBasis (by omega) (k - 1) x, deriv_bernsteinBasis (by omega) k x]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hn2 : n - 1 - 1 = n - 2 := by omega
    have hk2 : k - 1 - 1 = k - 2 := by ring
    rw [hn1, hn2, hk2]
    ring
  · exact ((differentiable_bernsteinBasis (n - 1) (k - 1)).sub
      (differentiable_bernsteinBasis (n - 1) k)).differentiableAt

/-- Proposition 2.1(a): summary of the fundamental combinatorial and derivative identities for
Bernstein basis polynomials. -/
theorem proposition_2_1_a {n : ℕ} (hn : 2 ≤ n) (k : ℤ) (x : ℝ) :
    (∑ j ∈ Finset.range (n + 1), (j : ℝ) * bernsteinBasis n (j : ℤ) x = (n : ℝ) * x) ∧
    (∑ j ∈ Finset.range (n + 1), ((n : ℝ) - (j : ℝ)) * bernsteinBasis n (j : ℤ) x =
      (n : ℝ) * (1 - x)) ∧
    (∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * bernsteinBasis n (j : ℤ) x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2) ∧
    (∑ j ∈ Finset.range (n + 1),
      ((n : ℝ) - (j : ℝ)) * ((n : ℝ) - (j : ℝ) - 1) * bernsteinBasis n (j : ℤ) x =
        (n : ℝ) * ((n : ℝ) - 1) * (1 - x) ^ 2) ∧
    (deriv (bernsteinBasis n k) x =
      (n : ℝ) * (bernsteinBasis (n - 1) (k - 1) x - bernsteinBasis (n - 1) k x)) ∧
    (iteratedDeriv 2 (bernsteinBasis n k) x =
      (n : ℝ) * ((n : ℝ) - 1) *
        (bernsteinBasis (n - 2) (k - 2) x - 2 * bernsteinBasis (n - 2) (k - 1) x +
          bernsteinBasis (n - 2) k x)) :=
  ⟨sum_mul_bernsteinBasis n x, sum_sub_mul_bernsteinBasis n x, sum_mul_pred_bernsteinBasis n x,
    sum_sub_mul_pred_bernsteinBasis n x, deriv_bernsteinBasis (by omega) k x,
    iteratedDeriv_two_bernsteinBasis hn k x⟩

/-! ### Low-Order Bernstein Central Moments (Proposition 2.1(b)) -/

private noncomputable def lorentzPoly (n r : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    ((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n k

private lemma lorentzPoly_zero (n : ℕ) : lorentzPoly n 0 = 1 := by
  simp [lorentzPoly, bernsteinPolynomial.sum]

private lemma lorentzPoly_one (n : ℕ) : lorentzPoly n 1 = 0 := by
  simp only [lorentzPoly, pow_one, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    bernsteinPolynomial.sum, mul_one]
  have h1 := bernsteinPolynomial.sum_smul ℝ n
  simp only [nsmul_eq_mul] at h1
  rw [h1, sub_self]

private lemma mul_one_sub_X_derivative_bernsteinPolynomial (n k : ℕ) :
    Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (bernsteinPolynomial ℝ n k) =
      ((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) * bernsteinPolynomial ℝ n k := by
  by_cases hkn : k ≤ n
  · rw [bernsteinPolynomial]
    rcases k with _ | k
    · rcases n with _ | n
      · simp
      · simp [Polynomial.derivative_pow]
        ring
    · rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
      · simp [Polynomial.derivative_pow]
        ring
      · obtain ⟨m, hm⟩ : ∃ m, n - (k + 1) = m + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
        have hnm : (n : ℝ[X]) = (k : ℝ[X]) + 1 + (m : ℝ[X]) + 1 := by
          rw [show n = k + 1 + (m + 1) by omega]
          push_cast
          ring
        rw [hm, Polynomial.derivative_mul, Polynomial.derivative_mul,
          Polynomial.derivative_natCast, zero_mul, zero_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
          Polynomial.derivative_X, hnm]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
          Polynomial.C_1, Polynomial.C_eq_natCast]
        ring
  · simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hkn)]

private lemma lorentzPoly_succ_succ (n r : ℕ) :
    lorentzPoly n (r + 2) = Polynomial.X * (1 - Polynomial.X) *
      (Polynomial.derivative (lorentzPoly n (r + 1)) +
        ((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X]) * lorentzPoly n r) := by
  have hderiv : Polynomial.derivative (lorentzPoly n (r + 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (-(((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X])) *
            ((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n k +
          ((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ (r + 1) *
            Polynomial.derivative (bernsteinPolynomial ℝ n k)) := by
    rw [lorentzPoly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_natCast, Polynomial.derivative_mul, Polynomial.derivative_natCast,
      Polynomial.derivative_X]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Polynomial.C_add,
      Polynomial.C_1, Polynomial.C_eq_natCast, zero_mul, zero_add, mul_one, zero_sub]
    ring
  rw [hderiv, lorentzPoly, lorentzPoly, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (-(((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X])) *
        ((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n k +
      ((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ (r + 1) *
        Polynomial.derivative (bernsteinPolynomial ℝ n k)) +
      ((r + 1 : ℕ) : ℝ[X]) * (n : ℝ[X]) *
        (((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r * bernsteinPolynomial ℝ n k) =
      ((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ (r + 1) *
        Polynomial.derivative (bernsteinPolynomial ℝ n k) by ring,
    pow_succ, mul_assoc, ← mul_one_sub_X_derivative_bernsteinPolynomial]
  ring

private lemma lorentzPoly_two (n : ℕ) :
    lorentzPoly n 2 = (n : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) := by
  rw [lorentzPoly_succ_succ n 0, lorentzPoly_one, lorentzPoly_zero]
  simp
  ring

private lemma lorentzPoly_three (n : ℕ) :
    lorentzPoly n 3 =
      (n : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) * (1 - 2 * Polynomial.X) := by
  rw [lorentzPoly_succ_succ n 1, lorentzPoly_two, lorentzPoly_one]
  simp only [mul_zero, add_zero, Polynomial.derivative_mul, Polynomial.derivative_natCast,
    zero_mul, zero_add, Polynomial.derivative_X, Polynomial.derivative_sub,
    Polynomial.derivative_one]
  ring

private lemma lorentzPoly_four (n : ℕ) :
    lorentzPoly n 4 = 3 * (n : ℝ[X]) ^ 2 * Polynomial.X ^ 2 * (1 - Polynomial.X) ^ 2 +
      (n : ℝ[X]) * Polynomial.X * (1 - Polynomial.X) *
        (1 - 6 * Polynomial.X * (1 - Polynomial.X)) := by
  rw [lorentzPoly_succ_succ n 2, lorentzPoly_three, lorentzPoly_two]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
    Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_ofNat]
  push_cast
  ring

private lemma bernsteinCentralMoment_eq_eval_lorentzPoly {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : ℝ) :
    bernsteinCentralMoment n r x = (lorentzPoly n r).eval x / (n : ℝ) ^ r := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [bernsteinCentralMoment_def, lorentzPoly, Polynomial.eval_finsetSum, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have heval : (((k : ℝ[X]) - (n : ℝ[X]) * Polynomial.X) ^ r *
      bernsteinPolynomial ℝ n k).eval x =
        ((k : ℝ) - (n : ℝ) * x) ^ r * bernsteinBasis n (k : ℤ) x := by
    simp [bernsteinBasis_def]
  rw [heval]
  have hdiv : ((k : ℝ) / (n : ℝ) - x) ^ r = ((k : ℝ) - (n : ℝ) * x) ^ r * ((n : ℝ) ^ r)⁻¹ := by
    have h1 : (k : ℝ) / (n : ℝ) - x = ((k : ℝ) - (n : ℝ) * x) * (n : ℝ)⁻¹ := by
      field_simp
    rw [h1, mul_pow, inv_pow]
  rw [hdiv]
  ring

/-- Zeroth Bernstein central moment $\mu_{n, 0}(x) = 1$. -/
theorem bernsteinCentralMoment_zero (n : ℕ) (x : ℝ) : bernsteinCentralMoment n 0 x = 1 := by
  simp only [bernsteinCentralMoment_def, pow_zero, one_mul]
  exact bernsteinBasis_sum n x

/-- First Bernstein central moment $\mu_{n, 1}(x) = 0$ for $n \ge 1$. -/
theorem bernsteinCentralMoment_one {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinCentralMoment n 1 x = 0 := by
  rw [bernsteinCentralMoment_eq_eval_lorentzPoly hn 1 x, lorentzPoly_one]
  simp

/-- Second Bernstein central moment $\mu_{n, 2}(x) = \varphi(x) / n$ for $n \ge 1$. -/
theorem bernsteinCentralMoment_two {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinCentralMoment n 2 x = jacobiWeight x / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [bernsteinCentralMoment_eq_eval_lorentzPoly hn 2 x, lorentzPoly_two, jacobiWeight_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one]
  field_simp

/-- Third Bernstein central moment $\mu_{n, 3}(x) = (1 - 2x)\varphi(x) / n^2$ for $n \ge 1$. -/
theorem bernsteinCentralMoment_three {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinCentralMoment n 3 x = (1 - 2 * x) * jacobiWeight x / (n : ℝ) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [bernsteinCentralMoment_eq_eval_lorentzPoly hn 3 x, lorentzPoly_three, jacobiWeight_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  field_simp

/-- Fourth Bernstein central moment
$\mu_{n, 4}(x) = \frac{3(n - 2)\varphi^2(x)}{n^3} + \frac{\varphi(x)}{n^3}$ for $n \ge 1$. -/
theorem bernsteinCentralMoment_four {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinCentralMoment n 4 x =
      3 * ((n : ℝ) - 2) * jacobiWeight x ^ 2 / (n : ℝ) ^ 3 + jacobiWeight x / (n : ℝ) ^ 3 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [bernsteinCentralMoment_eq_eval_lorentzPoly hn 4 x, lorentzPoly_four, jacobiWeight_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_ofNat]
  field_simp
  ring

/-- Proposition 2.1(b): closed-form identities for the low-order Bernstein central moments
$\mu_{n, i}(x)$ for $0 \le i \le 4$. -/
theorem proposition_2_1_b {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinCentralMoment n 0 x = 1 ∧
    bernsteinCentralMoment n 1 x = 0 ∧
    bernsteinCentralMoment n 2 x = jacobiWeight x / (n : ℝ) ∧
    bernsteinCentralMoment n 3 x = (1 - 2 * x) * jacobiWeight x / (n : ℝ) ^ 2 ∧
    bernsteinCentralMoment n 4 x =
      3 * ((n : ℝ) - 2) * jacobiWeight x ^ 2 / (n : ℝ) ^ 3 + jacobiWeight x / (n : ℝ) ^ 3 :=
  ⟨bernsteinCentralMoment_zero n x, bernsteinCentralMoment_one hn x,
    bernsteinCentralMoment_two hn x, bernsteinCentralMoment_three hn x,
    bernsteinCentralMoment_four hn x⟩

/-! ### Auxiliary Function $T_{n, k}(x)$ and Proposition 2.3 -/

/-- Centered moment representation \eqref{eq:2.7} of $T_{n, k}(x)$ on $(0, 1)$. -/
theorem auxiliaryT_eq_moment_form {n : ℕ} (hn : 1 ≤ n) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryT n k x =
      (n : ℝ) * (-1 - (1 - 2 * x) / jacobiWeight x * ((k : ℝ) / (n : ℝ) - x) +
        (n : ℝ) / jacobiWeight x * ((k : ℝ) / (n : ℝ) - x) ^ 2) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  rw [auxiliaryT_def, jacobiWeight_def]
  field_simp
  ring

/-- Derivative `HasDerivAt` for $T_{n, k}(x)$ on $(0, 1)$. -/
theorem hasDerivAt_auxiliaryT (n : ℕ) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (auxiliaryT n k)
      (-((k : ℝ) * ((k : ℝ) - 1) / x ^ 2) +
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - x) ^ 2) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 - y) / y) ((-1 * x - (1 - x) * 1) / x ^ 2) x :=
    ((hasDerivAt_id x).const_sub 1).div (hasDerivAt_id x) hx0
  have h2 : HasDerivAt (fun y : ℝ ↦ y / (1 - y)) ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x :=
    (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) hx1
  have hcomb := ((h1.const_mul ((k : ℝ) * ((k : ℝ) - 1))).sub
    (hasDerivAt_const x (2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))))).add
      (h2.const_mul (((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1)))
  have hfn :
      (((fun y : ℝ ↦ (k : ℝ) * ((k : ℝ) - 1) * ((1 - y) / y)) -
        fun _ : ℝ ↦ 2 * (k : ℝ) * ((n : ℝ) - (k : ℝ))) +
        fun y : ℝ ↦ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * (y / (1 - y))) =
      auxiliaryT n k := by
    ext y
    exact (auxiliaryT_def n k y).symm
  rw [hfn] at hcomb
  convert hcomb using 1
  field_simp
  ring

/-- First derivative formula \eqref{eq:2.8} for $T_{n, k}(x)$ on $(0, 1)$. -/
theorem deriv_auxiliaryT (n : ℕ) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (auxiliaryT n k) x =
      -((k : ℝ) * ((k : ℝ) - 1) / x ^ 2) +
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - x) ^ 2 :=
  (hasDerivAt_auxiliaryT n k hx).deriv

/-- Second derivative formula \eqref{eq:2.9} for $T_{n, k}(x)$ on $(0, 1)$. -/
theorem iteratedDeriv_two_auxiliaryT (n : ℕ) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (auxiliaryT n k) x =
      2 * (k : ℝ) * ((k : ℝ) - 1) / x ^ 3 +
        2 * ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - x) ^ 3 := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  set g : ℝ → ℝ := fun y ↦
    -((k : ℝ) * ((k : ℝ) - 1) / y ^ 2) +
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - y) ^ 2
  have heq : deriv (auxiliaryT n k) =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_auxiliaryT n k hy
  have hp1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ 1) x := by
    simpa using hasDerivAt_pow 2 x
  have hp2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hmul : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-1 * (1 - x) + (1 - x) * (-1)) x := by
      convert hsub.mul hsub using 1
      ext y
      exact sq (1 - y)
    convert hmul using 1
    ring
  have hd1 : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * ((k : ℝ) - 1) / y ^ 2)
      ((0 * x ^ 2 - (k : ℝ) * ((k : ℝ) - 1) * (2 * x ^ 1)) / (x ^ 2) ^ 2) x :=
    (hasDerivAt_const x _).div hp1 (pow_ne_zero 2 hx0)
  have hd2 : HasDerivAt
      (fun y : ℝ ↦ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) / (1 - y) ^ 2)
      ((0 * (1 - x) ^ 2 -
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * (2 * (1 - x) ^ 1 * (-1))) /
        ((1 - x) ^ 2) ^ 2) x :=
    (hasDerivAt_const x _).div hp2 (pow_ne_zero 2 hx1)
  have hdg : HasDerivAt g
      (-((0 * x ^ 2 - (k : ℝ) * ((k : ℝ) - 1) * (2 * x ^ 1)) / (x ^ 2) ^ 2) +
        (0 * (1 - x) ^ 2 -
          ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) * (2 * (1 - x) ^ 1 * (-1))) /
          ((1 - x) ^ 2) ^ 2) x :=
    hd1.neg.add hd2
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq, hdg.deriv]
  field_simp
  ring

/-- Convexity inequality $T_{n, k}''(x) \ge 0$ on $(0, 1)$ for $0 \le k \le n$. -/
theorem iteratedDeriv_two_auxiliaryT_nonneg {n : ℕ} (k : ℤ) (hk0 : 0 ≤ k) (hkn : k ≤ n)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ iteratedDeriv 2 (auxiliaryT n k) x := by
  rw [iteratedDeriv_two_auxiliaryT n k hx]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hc1 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rcases hk0.eq_or_lt with rfl | hkpos
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkpos
      nlinarith
  have hc2 : 0 ≤ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) := by
    rcases hkn.eq_or_lt with rfl | hklt
    · simp
    · have hnk1 : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
        have h' : k + 1 ≤ (n : ℤ) := Int.add_one_le_iff.mpr hklt
        have h'' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h'
        linarith
      nlinarith
  have hnum1 : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hnum2 : 0 ≤ 2 * ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) := by nlinarith
  exact add_nonneg (div_nonneg hnum1 (by positivity)) (div_nonneg hnum2 (by positivity))

private lemma choose_sub_one_nat (m j : ℕ) :
    (m + 2) * (m + 1) * m.choose j = (j + 1) * (m + 1 - j) * (m + 2).choose (j + 1) := by
  have hc1 := Nat.add_one_mul_choose_eq (m + 1) j
  have hc2 := Nat.choose_succ_right_eq (m + 1) j
  have hc3 := Nat.add_one_mul_choose_eq m j
  calc
    (m + 2) * (m + 1) * m.choose j = (m + 2) * ((m + 1) * m.choose j) := by ring
    _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by rw [hc3]
    _ = (m + 2) * ((m + 1).choose j * (m + 1 - j)) := by rw [hc2]
    _ = ((m + 2) * (m + 1).choose j) * (m + 1 - j) := by ring
    _ = ((m + 2).choose (j + 1) * (j + 1)) * (m + 1 - j) := by rw [hc1]
    _ = (j + 1) * (m + 1 - j) * (m + 2).choose (j + 1) := by ring

private lemma choose_self_nat (m k : ℕ) :
    (m + 2) * (m + 1) * m.choose k = (m + 2 - k) * (m + 1 - k) * (m + 2).choose k := by
  have hc1 := Nat.choose_succ_right_eq (m + 2) k
  have hc2 := Nat.add_one_mul_choose_eq (m + 1) k
  have hc3 := Nat.choose_succ_right_eq (m + 1) k
  have hc4 := Nat.add_one_mul_choose_eq m k
  calc
    (m + 2) * (m + 1) * m.choose k = (m + 2) * ((m + 1) * m.choose k) := by ring
    _ = (m + 2) * ((m + 1).choose (k + 1) * (k + 1)) := by rw [hc4]
    _ = (m + 2) * ((m + 1).choose k * (m + 1 - k)) := by rw [hc3]
    _ = ((m + 2) * (m + 1).choose k) * (m + 1 - k) := by ring
    _ = ((m + 2).choose (k + 1) * (k + 1)) * (m + 1 - k) := by rw [hc2]
    _ = ((m + 2).choose k * (m + 2 - k)) * (m + 1 - k) := by rw [hc1]
    _ = (m + 2 - k) * (m + 1 - k) * (m + 2).choose k := by ring

private lemma jacobiWeight_mul_bernsteinBasis_sub_two {m : ℕ} (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    jacobiWeight x * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) *
        bernsteinBasis m (k - 2) x =
      (k : ℝ) * ((k : ℝ) - 1) * ((1 - x) / x) * bernsteinBasis (m + 2) k x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  by_cases hk0 : k < 0
  · have hk2 : k - 2 < 0 := by omega
    rw [bernsteinBasis_of_neg m hk2, bernsteinBasis_of_neg (m + 2) hk0]
    ring
  lift k to ℕ using not_lt.mp hk0
  rcases k with _ | _ | j
  · have hm2 : ((0 : ℕ) : ℤ) - 2 < 0 := by norm_num
    rw [bernsteinBasis_of_neg m hm2]
    simp
  · have hm1 : ((1 : ℕ) : ℤ) - 2 < 0 := by norm_num
    rw [bernsteinBasis_of_neg m hm1]
    simp
  · have hsub : ((j + 1 + 1 : ℕ) : ℤ) - 2 = (j : ℤ) := by push_cast; ring
    rw [hsub]
    by_cases hjm : j ≤ m
    · simp only [bernsteinBasis_ofNat, jacobiWeight_def]
      have hc : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
          ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((m + 2).choose (j + 2) : ℝ) := by
        exact_mod_cast choose_sub_two_nat m j
      have hexp : (m + 2) - (j + 1 + 1) = m - j := by omega
      rw [hexp]
      push_cast at hc ⊢
      field_simp
      have hfactor :
          x ^ 2 * (1 - x) * ((m : ℝ) + 2) * ((m : ℝ) + 2 - 1) *
            (m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j) =
          x ^ 2 * (1 - x) * x ^ j * (1 - x) ^ (m - j) *
            (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose j : ℝ)) := by ring
      rw [hfactor, hc]
      ring
    · have hgt1 : (m : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr (not_le.mp hjm)
      have hgt2 : ((m + 2 : ℕ) : ℤ) < ((j + 1 + 1 : ℕ) : ℤ) := by omega
      rw [bernsteinBasis_of_gt hgt1, bernsteinBasis_of_gt hgt2]
      ring

private lemma jacobiWeight_mul_bernsteinBasis_sub_one {m : ℕ} (k : ℤ) (x : ℝ) :
    jacobiWeight x * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) *
        bernsteinBasis m (k - 1) x =
      (k : ℝ) * (((m + 2 : ℕ) : ℝ) - (k : ℝ)) * bernsteinBasis (m + 2) k x := by
  by_cases hk0 : k < 0
  · have hk1 : k - 1 < 0 := by omega
    rw [bernsteinBasis_of_neg m hk1, bernsteinBasis_of_neg (m + 2) hk0]
    ring
  lift k to ℕ using not_lt.mp hk0
  rcases k with _ | j
  · have hm1 : ((0 : ℕ) : ℤ) - 1 < 0 := by norm_num
    rw [bernsteinBasis_of_neg m hm1]
    simp
  · have hsub : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by push_cast; ring
    rw [hsub]
    by_cases hjm : j ≤ m
    · simp only [bernsteinBasis_ofNat, jacobiWeight_def]
      have hc : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
          ((j + 1 : ℕ) : ℝ) * ((m + 1 - j : ℕ) : ℝ) * ((m + 2).choose (j + 1) : ℝ) := by
        exact_mod_cast choose_sub_one_nat m j
      have hcast : ((m + 1 - j : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast] at hc
      have hexp : (m + 2) - (j + 1) = m - j + 1 := by omega
      rw [hexp]
      push_cast at hc ⊢
      have hfactor :
          x * (1 - x) * (((m : ℝ) + 2) * ((m : ℝ) + 2 - 1)) *
            ((m.choose j : ℝ) * x ^ j * (1 - x) ^ (m - j)) =
          x * (1 - x) * x ^ j * (1 - x) ^ (m - j) *
            (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose j : ℝ)) := by ring
      rw [hfactor, hc]
      ring
    · have hgt1 : (m : ℤ) < (j : ℤ) := Int.ofNat_lt.mpr (not_le.mp hjm)
      rw [bernsteinBasis_of_gt hgt1]
      rcases Nat.eq_or_lt_of_le (show m + 1 ≤ j by omega) with rfl | hgt
      · push_cast
        ring
      · have hgt2 : ((m + 2 : ℕ) : ℤ) < ((j + 1 : ℕ) : ℤ) := by omega
        rw [bernsteinBasis_of_gt hgt2]
        ring

private lemma jacobiWeight_mul_bernsteinBasis_self {m : ℕ} (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    jacobiWeight x * (((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1)) *
        bernsteinBasis m k x =
      (((m + 2 : ℕ) : ℝ) - (k : ℝ)) * (((m + 2 : ℕ) : ℝ) - (k : ℝ) - 1) *
        (x / (1 - x)) * bernsteinBasis (m + 2) k x := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  by_cases hk0 : k < 0
  · rw [bernsteinBasis_of_neg m hk0, bernsteinBasis_of_neg (m + 2) hk0]
    ring
  lift k to ℕ using not_lt.mp hk0
  by_cases hkm : k ≤ m
  · simp only [bernsteinBasis_ofNat, jacobiWeight_def]
    have hc : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
        ((m + 2 - k : ℕ) : ℝ) * ((m + 1 - k : ℕ) : ℝ) * ((m + 2).choose k : ℝ) := by
      exact_mod_cast choose_self_nat m k
    have hcast1 : ((m + 2 - k : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((m + 1 - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hcast1, hcast2] at hc
    have hexp : m + 2 - k = m - k + 2 := by omega
    rw [hexp]
    push_cast at hc ⊢
    field_simp
    have hfactor :
        x * (1 - x) ^ 2 * ((m : ℝ) + 2) * ((m : ℝ) + 2 - 1) *
          (m.choose k : ℝ) * x ^ k * (1 - x) ^ (m - k) =
        x * (1 - x) ^ 2 * x ^ k * (1 - x) ^ (m - k) *
          (((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.choose k : ℝ)) := by ring
    rw [hfactor, hc]
    ring
  · have hgt1 : (m : ℤ) < (k : ℤ) := Int.ofNat_lt.mpr (not_le.mp hkm)
    rw [bernsteinBasis_of_gt hgt1]
    rcases Nat.eq_or_lt_of_le (show m + 1 ≤ k by omega) with rfl | hgt
    · push_cast
      ring
    · rcases Nat.eq_or_lt_of_le (show m + 2 ≤ k by omega) with rfl | hgt2
      · push_cast
        ring
      · rw [bernsteinBasis_of_gt (Int.ofNat_lt.mpr hgt2)]
        ring

/-- Proposition 2.3(a) on $(0, 1)$: $\widetilde{D} P_{n, k}(x) = T_{n, k}(x) P_{n, k}(x)$
for $n \ge 2$ and $x \in (0, 1)$. -/
theorem proposition_2_3_a_Ioo {n : ℕ} (hn : 2 ≤ n) (k : ℤ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weightedSecondDerivFun (bernsteinBasis n k) x =
      auxiliaryT n k x * bernsteinBasis n k x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [weightedSecondDerivFun_of_mem_Ioo _ hx, iteratedDeriv_two_bernsteinBasis hn k x,
    auxiliaryT_def]
  have hsub : m + 2 - 2 = m := by omega
  rw [hsub]
  have h1 := jacobiWeight_mul_bernsteinBasis_sub_two (m := m) k hx
  have h2 := jacobiWeight_mul_bernsteinBasis_sub_one (m := m) k x
  have h3 := jacobiWeight_mul_bernsteinBasis_self (m := m) k hx
  linear_combination h1 - 2 * h2 + h3

/-- Proposition 2.3(a) on $[0, 1]$: $\widetilde{D} P_{n, k}(x) = T_{n, k}(x) P_{n, k}(x)$
for $n \ge 2$ and $x \in [0, 1]$. -/
theorem proposition_2_3_a {n : ℕ} (hn : 2 ≤ n) (k : ℤ) {x : ℝ} (hx : x ∈ unitInterval) :
    weightedSecondDerivFun (bernsteinBasis n k) x =
      auxiliaryT n k x * bernsteinBasis n k x := by
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [weightedSecondDerivFun_zero, bernsteinBasis_zero_eval]
    split_ifs with hk0
    · subst hk0
      simp [auxiliaryT_def]
    · ring
  rcases hx.2.eq_or_lt with rfl | hx1
  · rw [weightedSecondDerivFun_one, bernsteinBasis_one_eval]
    split_ifs with hkn
    · subst hkn
      simp [auxiliaryT_def]
    · ring
  exact proposition_2_3_a_Ioo hn k ⟨hx0, hx1⟩

/-- Proposition 2.3(b): $\Phi(\alpha) = \alpha^2 + 2 - \frac{2}{n}$ for $n \ge 1$ and
$x \in (0, 1)$. -/
theorem proposition_2_3_b {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (α : ℝ) :
    auxiliaryPhi n x α = α ^ 2 + 2 - 2 / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hphi : jacobiWeight x ≠ 0 := (jacobiWeight_pos hx).ne'
  set A : ℝ := α + 1
  set B : ℝ := (1 - 2 * x) / jacobiWeight x
  set C : ℝ := (n : ℝ) / jacobiWeight x
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (α - (1 / (n : ℝ)) * auxiliaryT n (k : ℤ) x) ^ 2 * bernsteinBasis n (k : ℤ) x =
        A ^ 2 * (((k : ℝ) / (n : ℝ) - x) ^ 0 * bernsteinBasis n (k : ℤ) x) +
          (2 * A * B) * (((k : ℝ) / (n : ℝ) - x) ^ 1 * bernsteinBasis n (k : ℤ) x) +
          (B ^ 2 - 2 * A * C) * (((k : ℝ) / (n : ℝ) - x) ^ 2 * bernsteinBasis n (k : ℤ) x) +
          (-2 * B * C) * (((k : ℝ) / (n : ℝ) - x) ^ 3 * bernsteinBasis n (k : ℤ) x) +
          C ^ 2 * (((k : ℝ) / (n : ℝ) - x) ^ 4 * bernsteinBasis n (k : ℤ) x) := by
    intro k _
    rw [auxiliaryT_eq_moment_form hn (k : ℤ) hx]
    simp only [Int.cast_natCast]
    have hlin : α - (1 / (n : ℝ)) *
        ((n : ℝ) * (-1 - (1 - 2 * x) / jacobiWeight x * ((k : ℝ) / (n : ℝ) - x) +
          (n : ℝ) / jacobiWeight x * ((k : ℝ) / (n : ℝ) - x) ^ 2)) =
        A + B * ((k : ℝ) / (n : ℝ) - x) - C * ((k : ℝ) / (n : ℝ) - x) ^ 2 := by
      simp only [A, B, C]
      field_simp
      ring
    rw [hlin]
    ring
  rw [auxiliaryPhi_def, Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← bernsteinCentralMoment_def]
  rw [bernsteinCentralMoment_zero n x, bernsteinCentralMoment_one hn x,
    bernsteinCentralMoment_two hn x, bernsteinCentralMoment_three hn x,
    bernsteinCentralMoment_four hn x]
  simp only [A, B, C, jacobiWeight_def]
  field_simp [hx0, hx1, hn']
  ring

/-! ### Tail Series Bounds (Proposition 2.4) -/

private noncomputable def tele2 (n k : ℕ) : ℝ :=
  if n ≤ k then
    1 / (2 * ((k : ℝ) - 1) * (k : ℝ)) - 1 / (2 * (k : ℝ) * ((k : ℝ) + 1))
  else 0

private noncomputable def tele3 (n k : ℕ) : ℝ :=
  if n ≤ k then
    1 / (3 * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1)) -
      1 / (3 * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))
  else 0

private lemma tele2_of_le {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    tele2 n k = 1 / (((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1)) := by
  have hk2 : 2 ≤ k := le_trans hn hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [tele2, hk, ↓reduceIte]
  field_simp
  ring

private lemma tele3_of_le {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    tele3 n k = 1 / (((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hk2 : 2 ≤ k := le_trans hn hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk4 : (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [tele3, hk, ↓reduceIte]
  field_simp
  ring

private lemma tele2_nonneg {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 ≤ tele2 n k := by
  by_cases hk : n ≤ k
  · rw [tele2_of_le hn hk]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hn hk
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    positivity
  · simp [tele2, hk]

private lemma tele3_nonneg {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 ≤ tele3 n k := by
  by_cases hk : n ≤ k
  · rw [tele3_of_le hn hk]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans hn hk
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    positivity
  · simp [tele3, hk]

private lemma hasSum_tele2 {n : ℕ} (hn : 2 ≤ n) :
    HasSum (tele2 n) (1 / (2 * ((n : ℝ) - 1) * (n : ℝ))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (tele2_nonneg hn)]
  let a : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) - 1) * (k : ℝ))
  have hsum : ∀ᶠ N in atTop,
      ∑ k ∈ Finset.range N, tele2 n k = 1 / (2 * ((n : ℝ) - 1) * (n : ℝ)) - a N := by
    filter_upwards [eventually_ge_atTop n] with N hN
    have hsplit : ∑ k ∈ Finset.range N, tele2 n k =
        ∑ k ∈ Finset.range n, tele2 n k + ∑ k ∈ Finset.Ico n N, tele2 n k := by
      rw [← Finset.sum_range_add_sum_Ico _ hN]
    have hzero : ∑ k ∈ Finset.range n, tele2 n k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : ¬ n ≤ k := not_le.mpr (Finset.mem_range.mp hk)
      simp [tele2, hlt]
    have hico : ∑ k ∈ Finset.Ico n N, tele2 n k =
        ∑ k ∈ Finset.Ico n N, (a k - a (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
      simp only [tele2, hnk, ↓reduceIte, a, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, hzero, zero_add, hico, Finset.sum_Ico_eq_sub _ hN,
      Finset.sum_range_sub' a N, Finset.sum_range_sub' a n]
    simp only [a]
    ring
  have hlim_a : Tendsto a atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hinv
    intro N
    rcases N with _ | _ | m
    · simp [a]
    · simp [a]
    · have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hpos : 0 < 2 * (((m + 2 : ℕ) : ℝ) - 1) * ((m + 2 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith
  refine Tendsto.congr' (EventuallyEq.symm hsum) ?_
  simpa using tendsto_const_nhds.sub hlim_a

private lemma hasSum_tele3 {n : ℕ} (hn : 2 ≤ n) :
    HasSum (tele3 n) (1 / (3 * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1))) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (tele3_nonneg hn)]
  let a : ℕ → ℝ := fun k ↦ 1 / (3 * ((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))
  have hsum : ∀ᶠ N in atTop,
      ∑ k ∈ Finset.range N, tele3 n k =
        1 / (3 * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) - a N := by
    filter_upwards [eventually_ge_atTop n] with N hN
    have hsplit : ∑ k ∈ Finset.range N, tele3 n k =
        ∑ k ∈ Finset.range n, tele3 n k + ∑ k ∈ Finset.Ico n N, tele3 n k := by
      rw [← Finset.sum_range_add_sum_Ico _ hN]
    have hzero : ∑ k ∈ Finset.range n, tele3 n k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : ¬ n ≤ k := not_le.mpr (Finset.mem_range.mp hk)
      simp [tele3, hlt]
    have hico : ∑ k ∈ Finset.Ico n N, tele3 n k =
        ∑ k ∈ Finset.Ico n N, (a k - a (k + 1)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnk : n ≤ k := (Finset.mem_Ico.mp hk).1
      simp only [tele3, hnk, ↓reduceIte, a, Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, hzero, zero_add, hico, Finset.sum_Ico_eq_sub _ hN,
      Finset.sum_range_sub' a N, Finset.sum_range_sub' a n]
    simp only [a]
    ring
  have hlim_a : Tendsto a atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hinv
    intro N
    rcases N with _ | _ | m
    · simp [a]
    · simp [a]
    · have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : 0 < (((m + 2 : ℕ) : ℝ) - 1) := by push_cast; linarith
      have hpos : 0 < 3 * (((m + 2 : ℕ) : ℝ) - 1) * ((m + 2 : ℕ) : ℝ) *
          (((m + 2 : ℕ) : ℝ) + 1) := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith [sq_nonneg (m : ℝ)]
  refine Tendsto.congr' (EventuallyEq.symm hsum) ?_
  simpa using tendsto_const_nhds.sub hlim_a

/-- Summability of the tail series defining $\lambda(n)$ for every $n \in \mathbb{N}$. -/
theorem summable_tailLambda (n : ℕ) :
    Summable (fun k : ℕ ↦ if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0) := by
  have hdom : Summable (fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) + tele2 2 k) :=
    (hasSum_single 1 (fun _ h ↦ by simp [h])).summable.add (hasSum_tele2 (le_refl 2)).summable
  refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hdom
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    rcases k with _ | _ | m
    · simp [tele2_nonneg (le_refl 2) 0]
    · norm_num [tele2]
    · rw [tele2_of_le (le_refl 2) (by omega)]
      have hle : (if m + 2 = 1 then (1 : ℝ) else 0) = 0 := by simp
      rw [hle, zero_add]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : 0 < (((m + 2 : ℕ) : ℝ) - 1) := by push_cast; linarith
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith
  · simp only [hnk, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ if k = 1 then 1 else 0 := by split_ifs <;> norm_num
    linarith [tele2_nonneg (le_refl 2) k]

/-- Summability of the tail series defining $\theta(n)$ for every $n \in \mathbb{N}$. -/
theorem summable_tailTheta (n : ℕ) :
    Summable (fun k : ℕ ↦ if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) else 0) := by
  have hdom : Summable (fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) + tele3 2 k) :=
    (hasSum_single 1 (fun _ h ↦ by simp [h])).summable.add (hasSum_tele3 (le_refl 2)).summable
  refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) hdom
  by_cases hnk : n ≤ k
  · simp only [hnk, ↓reduceIte]
    rcases k with _ | _ | m
    · simp [tele3_nonneg (le_refl 2) 0]
    · norm_num [tele3]
    · rw [tele3_of_le (le_refl 2) (by omega)]
      have hle : (if m + 2 = 1 then (1 : ℝ) else 0) = 0 := by simp
      rw [hle, zero_add]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : 0 < (((m + 2 : ℕ) : ℝ) - 1) := by push_cast; linarith
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith [sq_nonneg (m : ℝ)]
  · simp only [hnk, ↓reduceIte]
    have h1 : (0 : ℝ) ≤ if k = 1 then 1 else 0 := by split_ifs <;> norm_num
    linarith [tele3_nonneg (le_refl 2) k]

/-- Proposition 2.4: bounds $\frac{1}{2 n^2} \le \lambda(n) \le \frac{1}{n^2}$ and
$\theta(n) \le \frac{4}{9 n^3}$ for $n \ge 2$. -/
theorem proposition_2_4 {n : ℕ} (hn : 2 ≤ n) :
    1 / (2 * (n : ℝ) ^ 2) ≤ tailLambda n ∧
      tailLambda n ≤ 1 / (n : ℝ) ^ 2 ∧
      tailTheta n ≤ 4 / (9 * (n : ℝ) ^ 3) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hsum2 : Summable (tele2 n) := (hasSum_tele2 hn).summable
  have htsum2 : ∑' k : ℕ, tele2 n k = 1 / (2 * ((n : ℝ) - 1) * (n : ℝ)) :=
    (hasSum_tele2 hn).tsum_eq
  have hsum3 : Summable (tele3 n) := (hasSum_tele3 hn).summable
  have htsum3 : ∑' k : ℕ, tele3 n k =
      1 / (3 * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) :=
    (hasSum_tele3 hn).tsum_eq
  refine ⟨?_, ?_, ?_⟩
  · have hlow_pt : ∀ k : ℕ,
        (((n : ℝ) - 1) / (n : ℝ)) * tele2 n k ≤
          if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0 := by
      intro k
      by_cases hk : n ≤ k
      · rw [tele2_of_le hn hk]
        simp only [hk, ↓reduceIte]
        have hk_real : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk1 : 0 < (k : ℝ) - 1 := by linarith
        have hk0 : 0 < (k : ℝ) := by linarith
        calc
          (((n : ℝ) - 1) / (n : ℝ)) * (1 / (((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))) =
              ((n : ℝ) - 1) / ((n : ℝ) * (((k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) + 1))) := by
              rw [div_mul_div_comm, mul_one]
          _ ≤ 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      · simp [tele2, hk]
    have hlow := (hsum2.mul_left (((n : ℝ) - 1) / (n : ℝ))).tsum_le_tsum hlow_pt
      (summable_tailLambda n)
    rw [tsum_mul_left, htsum2, ← tailLambda_def] at hlow
    have hsimp : 1 / (2 * (n : ℝ) ^ 2) =
        (((n : ℝ) - 1) / (n : ℝ)) * (1 / (2 * ((n : ℝ) - 1) * (n : ℝ))) := by
      have hn1' : (n : ℝ) - 1 ≠ 0 := hn1.ne'
      have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
      field_simp [hn0', hn1']
    exact hsimp.trans_le hlow
  · have hupp_pt : ∀ k : ℕ,
        (if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) else 0) ≤ tele2 n k := by
      intro k
      by_cases hk : n ≤ k
      · rw [tele2_of_le hn hk]
        simp only [hk, ↓reduceIte]
        have hk_real : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk1 : 0 < (k : ℝ) - 1 := by linarith
        have hk0 : 0 < (k : ℝ) := by linarith
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      · simp [tele2, hk]
    have hupp := (summable_tailLambda n).tsum_le_tsum hupp_pt hsum2
    rw [← tailLambda_def, htsum2] at hupp
    have hbound : 1 / (2 * ((n : ℝ) - 1) * (n : ℝ)) ≤ 1 / (n : ℝ) ^ 2 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    exact hupp.trans hbound
  · have hth_pt : ∀ k : ℕ,
        (if n ≤ k then 1 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) else 0) ≤ tele3 n k := by
      intro k
      by_cases hk : n ≤ k
      · rw [tele3_of_le hn hk]
        simp only [hk, ↓reduceIte]
        have hk_real : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hk1 : 0 < (k : ℝ) - 1 := by linarith
        have hk0 : 0 < (k : ℝ) := by linarith
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith
      · simp [tele3, hk]
    have hth := (summable_tailTheta n).tsum_le_tsum hth_pt hsum3
    rw [← tailTheta_def, htsum3] at hth
    have hbound : 1 / (3 * ((n : ℝ) - 1) * (n : ℝ) * ((n : ℝ) + 1)) ≤ 4 / (9 * (n : ℝ) ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]
    exact hth.trans hbound

end Papers.arxiv_2410_06908
