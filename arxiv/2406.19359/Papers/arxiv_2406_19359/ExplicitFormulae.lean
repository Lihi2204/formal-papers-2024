module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Lommel functions, Pad\'e
   approximants and hypergeometric functions", arXiv:2406.19359v1,
   https://arxiv.org/abs/2406.19359v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Papers.arxiv_2406_19359.AlgebraicKernels
public import Papers.arxiv_2406_19359.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Topology.Algebra.Polynomial

/-!
# Explicit Formulae for Lommel Padé Polynomials and Legendre Kernels (Sections 3 and 4)
Formalizes the Legendre and associated-Legendre kernel identifications, explicit closed-form
coefficient formulas, positivity/root-free properties, small-$(m, n)$ rational Padé approximants,
and concrete counterexamples / sharp repairs for Sections 3 and 4
of Federico Zullo, *Lommel functions, Padé approximants and hypergeometric functions*
(`arXiv:2406.19359v1`).
-/

public section
noncomputable section
open scoped Nat Real Topology Polynomial Filter
open Polynomial Finset

namespace Papers.arxiv_2406_19359
@[local simp] private lemma nat_factorial_ne_zero (n : ℕ) : n ! ≠ 0 := n.factorial_ne_zero
@[local simp] private lemma neg_one_pow_ne_zero (n : ℕ) : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n
  (by norm_num)
@[local simp] private lemma two_pow_ne_zero (n : ℕ) : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
private lemma cast_fac_succ (m : ℕ) : ((m + 1)! : ℝ) = ((m : ℝ) + 1) * (m ! : ℝ) := by
  rw [Nat.factorial_succ]; push_cast; ring
private lemma cast_fac_add_two (m : ℕ) : ((m + 2)! : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m ! : ℝ)
    := by rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
/-! ## Section 3 & 4: Identification of `hypergeomKernelPoly 0 n` with `Polynomial.legendre n` -/
private lemma choose_mul_add_choose_eq_div_factorial {n k : ℕ} (hkn : k ≤ n) : ((n.choose k : ℝ) *
  ((n + k).choose n : ℝ)) = ((n + k)! : ℝ) / (((k ! : ℝ) ^ 2) * ((n - k)! : ℝ)) := by
  have h1 : ((n.choose k * k ! * (n - k)! : ℕ) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have h2 : (((n + k).choose n * n ! * k ! : ℕ) : ℝ) = ((n + k)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n k)
    rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
  push_cast at h1 h2; rw [eq_div_iff (by positivity)]
  linear_combination ((n + k).choose n : ℝ) * (k ! : ℝ) * h1 + h2
/-- **Section 4, Eq. (46)**: Expansion of $P_n(t)$ around $t = 1$. -/
theorem legendre_eval_eq_sum_one_sub_div_two (n : ℕ) (t : ℝ) : (legendre n).eval t = ∑ k ∈ range (n
  + 1), (-1 : ℝ) ^ k * ((n + k)! : ℝ) / (((k ! : ℝ) ^ 2) * ((n - k)! : ℝ)) * ((1 - t) / 2) ^ k := by
  rw [legendre_eval, aeval_eq_sum_range, natDegree_shiftedLegendre]
  refine sum_congr rfl fun k hk => ?_
  rw [coeff_shiftedLegendre, Algebra.smul_def, map_mul, map_mul, map_pow, map_neg, map_one,
    map_natCast, map_natCast, mul_assoc ((-1 : ℝ) ^ k), choose_mul_add_choose_eq_div_factorial
    (Nat.lt_succ_iff.mp (mem_range.mp hk))]; ring
/-- **Section 4, Eq. (46)**: Expansion of $P_{2n}(t)$ around $t = 1$. -/
theorem legendre_two_mul_eval_eq_sum_one_sub_div_two (n : ℕ) (t : ℝ) : (legendre (2 * n)).eval t = ∑
  k ∈ range (2 * n + 1), (-1 : ℝ) ^ k * ((2 * n + k)! : ℝ) / (((k ! : ℝ) ^ 2) * ((2 * n - k)! : ℝ))
  * ((1 - t) / 2) ^ k := legendre_eval_eq_sum_one_sub_div_two (2 * n) t
@[local simp] private lemma eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) : (∑ i
  ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, sum_cons, eval_add, ih]
private lemma factorial_sub_eq_mul {n k : ℕ} (hkn : k + 1 ≤ n) : ((n - k)! : ℝ) = ((n : ℝ) - k) *
  ((n - (k + 1))! : ℝ) := by
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  have hcast : (((n - (k + 1)) + 1 : ℕ) : ℝ) = (n : ℝ) - k := by
    rw [← hsub, Nat.cast_sub (Nat.le_of_succ_le hkn)]
  rw [hsub, Nat.factorial_succ, Nat.cast_mul, hcast]
private lemma ascPochhammer_eval_add_one_nat (m k : ℕ) : (ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (m
  ! : ℝ) = ((m + k)! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, ← Nat.add_assoc, cast_fac_succ]
    push_cast; ring
private lemma ascPochhammer_eval_neg_nat {n k : ℕ} (hkn : k ≤ n) : (ascPochhammer ℝ k).eval (-(n :
  ℝ)) * ((n - k)! : ℝ) = (-1 : ℝ) ^ k * (n ! : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (ascPochhammer ℝ (k + 1)).eval (-(n : ℝ)) * ((n - (k + 1))! : ℝ)
      _ = (ascPochhammer ℝ k).eval (-(n : ℝ)) *
            (((n : ℝ) - k) * ((n - (k + 1))! : ℝ)) * (-1) := by rw [ascPochhammer_succ_eval]; ring
      _ = (-1 : ℝ) ^ (k + 1) * (n ! : ℝ) := by
          rw [← factorial_sub_eq_mul hkn, ih (Nat.le_of_succ_le hkn), pow_succ]; ring
private lemma hypergeomKernelPoly_eq_sum_factorial (m n : ℕ) : hypergeomKernelPoly m n = ∑ k ∈ range
  (n + 1), C ((-1 : ℝ) ^ k * (m ! : ℝ) * ((n + k)! : ℝ) / (((m + k)! : ℝ) * (k ! : ℝ) * ((n - k)! :
  ℝ) * (2 : ℝ) ^ k)) * (1 - X) ^ (m + k) := by
  rw [hypergeomKernelPoly_def]; refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  congr 2
  have h1' : (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ) := by
    rw [← ascPochhammer_eval_neg_nat hkn, mul_div_cancel_right₀ _ (by simp)]
  have h2' : (ascPochhammer ℝ k).eval ((n : ℝ) + 1) = ((n + k)! : ℝ) / (n ! : ℝ) := by
    rw [← ascPochhammer_eval_add_one_nat n k, mul_div_cancel_right₀ _ (by simp)]
  have h3' : (ascPochhammer ℝ k).eval ((m : ℝ) + 1) = ((m + k)! : ℝ) / (m ! : ℝ) := by
    rw [← ascPochhammer_eval_add_one_nat m k, mul_div_cancel_right₀ _ (by simp)]
  rw [h1', h2', h3']; field_simp
/-- Polynomial expansion of `Polynomial.legendre n` in powers of `1 - X`. -/
theorem legendre_eq_sum_one_sub (n : ℕ) : legendre n = ∑ k ∈ range (n + 1), C ((-1 : ℝ) ^ k * ((n +
  k)! : ℝ) / (((k ! : ℝ) ^ 2) * ((n - k)! : ℝ) * (2 : ℝ) ^ k)) * (1 - X) ^ k := by
  apply Polynomial.funext; intro t
  rw [legendre_eval_eq_sum_one_sub_div_two, eval_sum_finset]; refine sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, div_pow]; ring
/-- For $m = 0$, `hypergeomKernelPoly 0 n` is the Legendre polynomial $P_n$ (Section 3, L327). -/
theorem hypergeomKernelPoly_zero_eq_legendre (n : ℕ) : hypergeomKernelPoly 0 n = legendre n := by
  rw [hypergeomKernelPoly_eq_sum_factorial, legendre_eq_sum_one_sub]
  exact sum_congr rfl fun k _ => by
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, sq]
/-- **Section 3, Eq. (25) (L329)**: `normKernelPoly 0 (2 * n) = normEvenLegendre n`. -/
theorem normKernelPoly_zero_two_mul_eq_normEvenLegendre (n : ℕ) : normKernelPoly 0 (2 * n) =
  normEvenLegendre n := by
  rw [normKernelPoly_def, normEvenLegendre_def, hypergeomKernelPoly_zero_eq_legendre]
/-- Identification of $A_{0,2n}$ from `polyA` with `polyA0Even` (Section 3, Eq. (27a)). -/
theorem polyA_zero_two_mul_eq_polyA0Even (n : ℕ) : polyA 0 (2 * n) = polyA0Even n := by
  rw [polyA_def, polyA0Even_def, zero_add, normKernelPoly_zero_two_mul_eq_normEvenLegendre]
/-- Identification of $B_{0,2n}$ from `polyB` with `polyB0Even` (Section 3, Eq. (27b)). -/
theorem polyB_zero_two_mul_eq_polyB0Even (n : ℕ) : polyB 0 (2 * n) = polyB0Even n := by
  rw [polyB_def, polyB0Even_def, zero_add, normKernelPoly_zero_two_mul_eq_normEvenLegendre]
/-- Identification of $C_{0,2n}$ from `polyC` with `polyC0Even` (Section 3, Eq. (27c)). -/
theorem polyC_zero_two_mul_eq_polyC0Even (n : ℕ) : polyC 0 (2 * n) = polyC0Even n := by
  rw [polyC_def, polyC0Even_def, zero_add, normKernelPoly_zero_two_mul_eq_normEvenLegendre]
/-! ## Iterated Derivatives of Legendre Polynomials at $t = 1$ and $t = 0$ -/
/-- Closed form for the $k$-th derivative of $P_m$ at $t = 1$: $P_m^{(k)}(1) = (m+k)! / (2^k k!
(m-k)!)$ ($k \le m$). -/
theorem iterate_derivative_legendre_eval_one (m k : ℕ) (hkm : k ≤ m) : (derivative^[k] (legendre
  m)).eval 1 = ((m + k)! : ℝ) / ((2 : ℝ) ^ k * (k ! : ℝ) * ((m - k)! : ℝ)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, legendre_eval_one, add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
    exact (div_self (by simp)).symm
  | succ k ih =>
    have hode := iterate_derivative_legendre_eval_ode m k 1
    simp only [one_pow, sub_self, zero_mul, mul_one, zero_sub] at hode
    have hstep : 2 * ((k : ℝ) + 1) * (derivative^[k + 1] (legendre m)).eval 1 =
        ((m : ℝ) - k) * ((m : ℝ) + k + 1) * (derivative^[k] (legendre m)).eval 1 := by linarith
    have hfac_add : ((m + (k + 1))! : ℝ) = ((m : ℝ) + k + 1) * ((m + k)! : ℝ) := by
      rw [← Nat.add_assoc, cast_fac_succ]; push_cast; ring
    have hsub_ne : ((m : ℝ) - k) ≠ 0 := by linarith [show (k : ℝ) < m from Nat.cast_lt.mpr hkm]
    rw [ih (Nat.le_of_succ_le hkm), factorial_sub_eq_mul hkm] at hstep
    rw [eq_div_iff (by positivity), hfac_add, cast_fac_succ k, pow_succ]
    have hstep' : 2 * ((k : ℝ) + 1) * (derivative^[k + 1] (legendre m)).eval 1 * ((2 : ℝ) ^ k * (k !
      : ℝ) * ((m - (k + 1))! : ℝ)) = ((m : ℝ) + k + 1) * ((m + k)! : ℝ) := by
      rw [hstep]; field_simp [hsub_ne]
    linear_combination hstep'
private lemma iterate_derivative_legendre_eval_zero_of_odd {m k s : ℕ} (hs : m + k = 2 * s + 1) :
  (derivative^[k] (legendre m)).eval 0 = 0 := by
  have h := congr_arg (eval 0) (iterate_derivative_legendre_comp_neg m k)
  simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_mul, eval_C] at h
  have hodd : (-1 : ℝ) ^ (m + k) = -1 := by rw [hs, pow_add, pow_mul]; norm_num
  rw [hodd] at h; linarith
/-- Odd-order derivatives of $P_{2n}$ vanish at $t = 0$. -/
theorem iterate_derivative_legendre_two_mul_odd_eval_zero (n k : ℕ) : (derivative^[2 * k + 1]
  (legendre (2 * n))).eval 0 = 0 := iterate_derivative_legendre_eval_zero_of_odd (s := n + k)
  (by ring)
/-- Even-order derivatives of $P_{2n+1}$ vanish at $t = 0$. -/
theorem iterate_derivative_legendre_two_mul_add_one_even_eval_zero (n k : ℕ) : (derivative^[2 * k]
  (legendre (2 * n + 1))).eval 0 = 0 := iterate_derivative_legendre_eval_zero_of_odd (s := n + k)
  (by ring)
private lemma iterate_derivative_legendre_sub_two_mul_eval_zero (m r : ℕ) (hr : 2 * r ≤ m) :
  (derivative^[m - 2 * r] (legendre m)).eval 0 = (-1 : ℝ) ^ r * ((2 * m - 2 * r)! : ℝ) / ((2 : ℝ) ^
  m * (r ! : ℝ) * ((m - r)! : ℝ)) := by
  induction r with
  | zero =>
    simp only [mul_zero, Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    have hdeg : (derivative^[m] (legendre m)).natDegree = 0 := by
      have hle := natDegree_iterate_derivative (legendre m) m
      rw [natDegree_legendre, Nat.sub_self] at hle; exact Nat.eq_zero_of_le_zero hle
    have heq_one : (derivative^[m] (legendre m)).eval 0 = (derivative^[m] (legendre m)).eval 1 := by
      rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, eval_C]
    rw [heq_one, iterate_derivative_legendre_eval_one m m (le_refl _)]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, ← two_mul]
  | succ r ih =>
    have ih' := ih (by omega)
    set k := m - 2 * (r + 1)
    have hk2 : m - 2 * r = k + 2 := by omega
    have hode := iterate_derivative_legendre_eval_ode m k 0
    simp only [sq, mul_zero, sub_zero, one_mul, zero_mul, ← hk2] at hode
    have hfac1 : ((2 * m - 2 * r)! : ℝ) = 2 * ((m : ℝ) - r) * (2 * (m : ℝ) - 2 * r - 1) * ((2 * m -
      2 * (r + 1))! : ℝ) := by
      have hsub : 2 * (r + 1) ≤ 2 * m := by omega
      have h1 : 2 * m - 2 * r = (2 * m - 2 * (r + 1)) + 1 + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]; push_cast [Nat.cast_sub hsub]; ring
    have hfac2 : ((m - r)! : ℝ) = ((m : ℝ) - r) * ((m - (r + 1))! : ℝ) := factorial_sub_eq_mul
      (by omega)
    have hmr_ne : (m : ℝ) - r ≠ 0 := by
      linarith [show (r : ℝ) < m from Nat.cast_lt.mpr (by omega)]
    have hcast : (k : ℝ) + 2 * ((r : ℝ) + 1) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hr
    have hmk : (m : ℝ) - k = 2 * ((r : ℝ) + 1) := by linarith
    have hmk1 : (m : ℝ) + k + 1 = 2 * (m : ℝ) - 2 * r - 1 := by linarith
    have h2mr1_ne : 2 * (m : ℝ) - 2 * r - 1 ≠ 0 := by linarith [show (0 : ℝ) ≤ k by positivity]
    rw [ih', hfac1, hfac2, hmk, hmk1] at hode
    have hode' : (2 * ((r : ℝ) + 1) * (2 * (m : ℝ) - 2 * r - 1)) *
        (derivative^[k] (legendre m)).eval 0 =
        -((-1 : ℝ) ^ r * (2 * ((m : ℝ) - r) * (2 * (m : ℝ) - 2 * r - 1) *
          ((2 * m - 2 * (r + 1))! : ℝ)) /
          ((2 : ℝ) ^ m * (r ! : ℝ) * (((m : ℝ) - r) * ((m - (r + 1))! : ℝ)))) := by linarith
    apply mul_left_cancel₀ (by positivity : 2 * ((r : ℝ) + 1) * (2 * (m : ℝ) - 2 * r - 1) ≠ 0)
    rw [hode', cast_fac_succ r, pow_succ]; field_simp [hmr_ne, h2mr1_ne]
/-- Closed form for the even-order derivatives of $P_{2n}$ at $t = 0$: $$P_{2n}^{(2j)}(0) =
\frac{(-1)^{n-j} (2n+2j)!}{2^{2n} (n-j)! (n+j)!} \quad (j \le n).$$ -/
theorem iterate_derivative_legendre_two_mul_even_eval_zero (n j : ℕ) (hjn : j ≤ n) : (derivative^[2
  * j] (legendre (2 * n))).eval 0 = (-1 : ℝ) ^ (n - j) * ((2 * n + 2 * j)! : ℝ) / ((2 : ℝ) ^ (2 * n)
  * ((n - j)! : ℝ) * ((n + j)! : ℝ)) := by
  have h := iterate_derivative_legendre_sub_two_mul_eval_zero (2 * n) (n - j) (by omega)
  rwa [show 2 * n - 2 * (n - j) = 2 * j by omega,
    show 2 * (2 * n) - 2 * (n - j) = 2 * n + 2 * j by omega, show 2 * n - (n - j) = n + j by omega]
    at h
/-- Evaluation of $P_{2n}(0) = (-1)^n (2n)! / (2^{2n} (n!)^2)$. -/
theorem legendre_two_mul_eval_zero (n : ℕ) : (legendre (2 * n)).eval 0 = (-1 : ℝ) ^ n * ((2 * n)! :
  ℝ) / ((2 : ℝ) ^ (2 * n) * ((n ! : ℝ) ^ 2)) := by
  have h := iterate_derivative_legendre_two_mul_even_eval_zero n 0 (Nat.zero_le n)
  simpa only [mul_zero, Function.iterate_zero, id_eq, Nat.sub_zero, add_zero, sq, mul_assoc] using h
/-- The constant term $P_{2n}(0)$ of an even-degree Legendre polynomial is nonzero. -/
theorem legendre_two_mul_eval_zero_ne_zero (n : ℕ) : (legendre (2 * n)).eval 0 ≠ 0 := by
  rw [legendre_two_mul_eval_zero]; exact div_ne_zero (mul_ne_zero (by simp) (by simp)) (by simp)
/-- Closed form for $(-1)^k p_{2n}^{(2k)}(0)$ where $p_{2n}(t) = P_{2n}(t) / P_{2n}(0)$. -/
theorem iterate_derivative_normEvenLegendre_even_eval_zero (n k : ℕ) (hkn : k ≤ n) : (-1 : ℝ) ^ k *
  (derivative^[2 * k] (normEvenLegendre n)).eval 0 = ((n ! : ℝ) ^ 2) / ((2 * n)! : ℝ) * (((2 * n + 2
  * k)! : ℝ) / (((n + k)! : ℝ) * ((n - k)! : ℝ))) := by
  rw [normEvenLegendre_def, iterate_derivative_C_mul, eval_mul, eval_C,
    iterate_derivative_legendre_two_mul_even_eval_zero n k hkn, legendre_two_mul_eval_zero]
  field_simp; rw [← pow_add, Nat.add_sub_of_le hkn]
private lemma iterate_derivative_eval_zero_eq (p : ℝ[X]) (m : ℕ) : (derivative^[m] p).eval 0 = (m !
  : ℝ) * p.coeff m := by
  induction m generalizing p with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (derivative p), coeff_derivative, cast_fac_succ]; ring
private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (hodd : ∀
  k < n, f (2 * k + 1) = 0) : ∑ i ∈ range (2 * n + 1), f i = ∑ j ∈ range (n + 1), f (2 * j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih (fun
      k hk => hodd k (Nat.lt_succ_of_lt hk)), hodd m (Nat.lt_succ_self m), add_zero,
      show 2 * m + 1 + 1 = 2 * (m + 1) by omega, sum_range_succ (fun j => f (2 * j)) (m + 1)]
/-- **Section 4, Eq. (44) (L435)**: Explicit monomial expansion of $P_{2n}(t)$. -/
theorem legendre_two_mul_eq_sum (n : ℕ) : legendre (2 * n) = C (1 / (2 : ℝ) ^ (2 * n)) * ∑ k ∈ range
  (n + 1), C ((-1 : ℝ) ^ k * ((4 * n - 2 * k)! : ℝ) / ((k ! : ℝ) * ((2 * n - k)! : ℝ) * ((2 * n - 2
  * k)! : ℝ))) * X ^ (2 * n - 2 * k) := by
  have hcoeff : ∀ m : ℕ, (legendre (2 * n)).coeff m =
      (derivative^[m] (legendre (2 * n))).eval 0 / (m ! : ℝ) :=
    fun m => by rw [iterate_derivative_eval_zero_eq, mul_div_cancel_left₀ _ (by simp)]
  conv_lhs => rw [(legendre (2 * n)).as_sum_range_C_mul_X_pow, natDegree_legendre (2 * n)]
  rw [sum_range_two_mul_add_one _ n (fun k _ => by rw [hcoeff,
    iterate_derivative_legendre_two_mul_odd_eval_zero, zero_div, C_0, zero_mul]), ←
    sum_range_reflect (fun j => C ((legendre (2 * n)).coeff (2 * j)) * X ^ (2 * j)) (n + 1)]
  simp only [Nat.add_succ_sub_one, add_zero]; rw [mul_sum]; refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [hcoeff (2 * (n - k)), iterate_derivative_legendre_two_mul_even_eval_zero n (n - k) (Nat.sub_le
    n k), Nat.sub_sub_self hkn, show n + (n - k) = 2 * n - k by omega,
    show 2 * (n - k) = 2 * n - 2 * k by omega,
    show 2 * n + (2 * n - 2 * k) = 4 * n - 2 * k by omega, ← mul_assoc, ← C_mul]; congr 2; ring
/-! ## Section 4 Explicit Formulas for $A_{0,2n}, B_{0,2n}, C_{0,2n}$ (Eqs. 45, 47, 48, 33) -/
/-- **Section 4, Eq. (45) (`\label{a02n}`, L439)**: Closed-form expansion of $A_{0,2n}(z)$. -/
theorem polyA0Even_eq_sum (n : ℕ) : polyA0Even n = C (((n ! : ℝ) ^ 2) / ((2 * n)! : ℝ)) * ∑ k ∈
  range (n + 1), C (((2 * n + 2 * k)! : ℝ) / (((n + k)! : ℝ) * ((n - k)! : ℝ))) * X ^ (2 * n - 2 *
  k) := by
  rw [polyA0Even_def, sinIntPolyA_def, Nat.mul_div_right n (by omega : 0 < 2), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [iterate_derivative_normEvenLegendre_even_eval_zero n k (Nat.lt_succ_iff.mp (mem_range.mp hk)),
    ← mul_assoc, ← C_mul]
/-- The polynomial $A_{0,2n}(z)$ is an even function of $z$ (Section 4, L440). -/
theorem polyA0Even_eval_neg (n : ℕ) (z : ℝ) : (polyA0Even n).eval (-z) = (polyA0Even n).eval z := by
  rw [polyA0Even_eq_sum, eval_mul, eval_C, eval_sum_finset, eval_mul, eval_C, eval_sum_finset]
  congr 1; refine sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [show 2 * n - 2 * k = 2 * (n - k) by omega, pow_mul, neg_sq, ← pow_mul]
/-- Every polynomial $A_{0,2n}(z)$ is strictly positive for all $z \in \mathbb{R}$ (L440–441). -/
theorem polyA0Even_eval_pos (n : ℕ) (z : ℝ) : 0 < (polyA0Even n).eval z := by
  rw [polyA0Even_eq_sum, eval_mul, eval_C, eval_sum_finset]
  refine mul_pos (by positivity) (sum_pos' (fun k _ => ?_)
    ⟨n, mem_range.mpr (Nat.lt_succ_self n), ?_⟩)
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [show 2 * n - 2 * k = 2 * (n - k) by omega, pow_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (sq_nonneg z) (n - k))
  · simp only [Nat.sub_self, pow_zero, mul_one, eval_C]; positivity
/-- The denominator polynomial $A_{0,2n}(z)$ has no real roots (`(polyA0Even n).eval z ≠ 0`). -/
theorem polyA0Even_eval_ne_zero (n : ℕ) (z : ℝ) : (polyA0Even n).eval z ≠ 0 := (polyA0Even_eval_pos
  n z).ne'
/-- Closed form for the $m$-th derivative of $p_{2n}(t) = P_{2n}(t) / P_{2n}(0)$ at $t = 1$. -/
theorem iterate_derivative_normEvenLegendre_eval_one (n m : ℕ) (hm : m ≤ 2 * n) : (derivative^[m]
  (normEvenLegendre n)).eval 1 = ((n ! : ℝ) ^ 2) * (-1 : ℝ) ^ n / ((2 * n)! : ℝ) * (((2 * n + m)! :
  ℝ) / ((m ! : ℝ) * ((2 * n - m)! : ℝ))) * (2 : ℝ) ^ (2 * n - m) := by
  rw [normEvenLegendre_def, iterate_derivative_C_mul, eval_mul, eval_C,
    iterate_derivative_legendre_eval_one (2 * n) m hm, legendre_two_mul_eval_zero]
  have hpow : (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (2 * n - m) * (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  field_simp; rw [hpow, ← pow_mul, pow_mul', neg_one_sq, one_pow]; ring
/-- **Section 4, Eq. (47) (`\label{b02n}`, L447)**: Closed-form expansion of $B_{0,2n}(z)$. -/
theorem polyB0Even_eq_sum (n : ℕ) : polyB0Even n = C (((n ! : ℝ) ^ 2) * (-1 : ℝ) ^ n / ((2 * n)! :
  ℝ)) * ∑ k ∈ range (n + 1), C ((-1 : ℝ) ^ k * ((2 * n + 2 * k)! : ℝ) / (((2 * k)! : ℝ) * ((2 * n -
  2 * k)! : ℝ))) * (C 2 * X) ^ (2 * n - 2 * k) := by
  rw [polyB0Even_def, sinIntPolyB_def, Nat.mul_div_right n (by omega : 0 < 2), mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [iterate_derivative_normEvenLegendre_eval_one n (2 * k) (by omega), mul_pow, ← C_pow]
  simp only [← mul_assoc, ← C_mul]; congr 2; ring
/-- **Section 4, Eq. (48) (`\label{c02n}`, L451)**: Closed-form expansion of $C_{0,2n}(z)$. -/
theorem polyC0Even_eq_sum (n : ℕ) : polyC0Even n = C (((n ! : ℝ) ^ 2) * (-1 : ℝ) ^ n / ((2 * n)! :
  ℝ)) * ∑ k ∈ range n, C ((-1 : ℝ) ^ (k + 1) * ((2 * n + 2 * k + 1)! : ℝ) / (((2 * k + 1)! : ℝ) *
  ((2 * n - 2 * k - 1)! : ℝ))) * (C 2 * X) ^ (2 * n - 2 * k - 1) := by
  rw [polyC0Even_def, sinIntPolyC_def, show (2 * n + 1) / 2 = n by omega, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  rw [iterate_derivative_normEvenLegendre_eval_one n (2 * k + 1) (by omega),
    show 2 * n - (2 * k + 1) = 2 * n - 2 * k - 1 by omega, mul_pow, ← C_pow]
  simp only [← mul_assoc, ← C_mul]; congr 2; ring_nf
/-! ## Section 3, Eq. (33): Explicit Rational Padé Approximants for $m = 0$, $n = 1, 2, 3$ -/
private lemma eval_div_polyA0Even_eq (n : ℕ) (P : ℝ[X]) (z a b : ℝ) (hb : 0 < b)
    (h : P.eval z * b - a * (polyA0Even n).eval z = 0) :
    P.eval z / (polyA0Even n).eval z = a / b := by
  rw [div_eq_div_iff (polyA0Even_eval_ne_zero n z) hb.ne', sub_eq_zero.mp h]
/-- **Section 3, Eq. (33a) (L365)**: $B_{0,2}(z)/A_{0,2}(z) = (6 - 2z^2)/(6 + z^2)$. -/
theorem polyB0Even_one_div_polyA0Even_one (z : ℝ) : (polyB0Even 1).eval z / (polyA0Even 1).eval z =
    (6 - 2 * z ^ 2) / (6 + z ^ 2) := eval_div_polyA0Even_eq 1 _ z _ _ (by positivity)
    (by simp [polyB0Even_eq_sum, polyA0Even_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (33b) (L365)**: $C_{0,2}(z)/A_{0,2}(z) = 6z/(6 + z^2)$. -/
theorem polyC0Even_one_div_polyA0Even_one (z : ℝ) : (polyC0Even 1).eval z / (polyA0Even 1).eval z =
    6 * z / (6 + z ^ 2) := eval_div_polyA0Even_eq 1 _ z _ _ (by positivity)
    (by simp [polyC0Even_eq_sum, polyA0Even_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (33c) (L366)**: $B_{0,4}(z)/A_{0,4}(z)$ closed rational form. -/
theorem polyB0Even_two_div_polyA0Even_two (z : ℝ) : (polyB0Even 2).eval z / (polyA0Even 2).eval z =
    (840 - 360 * z ^ 2 + 8 * z ^ 4) / (840 + 60 * z ^ 2 + 3 * z ^ 4) :=
  eval_div_polyA0Even_eq 2 _ z _ _ (by positivity)
    (by simp [polyB0Even_eq_sum, polyA0Even_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (33d) (L366)**: $C_{0,4}(z)/A_{0,4}(z)$ closed rational form. -/
theorem polyC0Even_two_div_polyA0Even_two (z : ℝ) : (polyC0Even 2).eval z / (polyA0Even 2).eval z =
    (840 * z - 80 * z ^ 3) / (840 + 60 * z ^ 2 + 3 * z ^ 4) :=
  eval_div_polyA0Even_eq 2 _ z _ _ (by positivity)
    (by simp [polyC0Even_eq_sum, polyA0Even_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (33e) (L367)**: $B_{0,6}(z)/A_{0,6}(z)$ closed rational form. -/
theorem polyB0Even_three_div_polyA0Even_three (z : ℝ) :
    (polyB0Even 3).eval z / (polyA0Even 3).eval z = (166320 - 75600 * z ^ 2 + 3360 * z ^ 4 -
      16 * z ^ 6) / (166320 + 7560 * z ^ 2 + 210 * z ^ 4 + 5 * z ^ 6) :=
  eval_div_polyA0Even_eq 3 _ z _ _ (by positivity)
    (by simp [polyB0Even_eq_sum, polyA0Even_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (33f) (L367)**: $C_{0,6}(z)/A_{0,6}(z)$ closed rational form. -/
theorem polyC0Even_three_div_polyA0Even_three (z : ℝ) :
    (polyC0Even 3).eval z / (polyA0Even 3).eval z = (166320 * z - 20160 * z ^ 3 + 336 * z ^ 5) /
      (166320 + 7560 * z ^ 2 + 210 * z ^ 4 + 5 * z ^ 6) :=
  eval_div_polyA0Even_eq 3 _ z _ _ (by positivity)
    (by simp [polyC0Even_eq_sum, polyA0Even_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-! ## Section 3 & 4: Associated Legendre Kernel $q_{2n+1}(t)$ and Odd-Case Explicit Formulas -/
private lemma derivative_one_sub_X_pow (k : ℕ) : derivative ((1 - X : ℝ[X]) ^ (k + 1)) = -C ((k + 1
  : ℕ) : ℝ) * (1 - X) ^ k := by
  rw [derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X, zero_sub]
  simp [C_add]; ring
/-- The derivative of `hypergeomKernelPoly 1 m` is `-Polynomial.legendre m`. -/
theorem derivative_hypergeomKernelPoly_one (m : ℕ) : derivative (hypergeomKernelPoly 1 m) =
  -legendre m := by
  rw [hypergeomKernelPoly_eq_sum_factorial, legendre_eq_sum_one_sub, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [derivative_C_mul, show 1 + k = k + 1 by omega, derivative_one_sub_X_pow, ← mul_assoc, ← C_neg,
    ← C_mul, ← neg_mul, ← C_neg]; congr 2
  have hfac : ((k + 1)! : ℝ) = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one, hfac, sq]; field_simp
private lemma eq_of_derivative_eq_of_eval_one_eq {P Q : ℝ[X]} (hd : derivative P = derivative Q) (h1
  : P.eval 1 = Q.eval 1) : P = Q := by
  have hd0 : derivative (P - Q) = 0 := by rw [derivative_sub, hd, sub_self]
  have hC := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd0)
  have hev : (P - Q).eval 1 = 0 := by rw [eval_sub, h1, sub_self]
  rw [hC, eval_C] at hev; exact sub_eq_zero.mp (hC.trans (by rw [hev, C_0]))
/-- Fundamental polynomial identity: $m(m + 1) (1 - X) \, {}_2F_1(-m, m+1; 2; (1-X)/2) = (1 - X^2)
P_m'(X)$. -/
theorem mul_hypergeomKernelPoly_one_eq_one_sub_sq_mul_derivative_legendre (m : ℕ) : C ((m : ℝ) * ((m
  : ℝ) + 1)) * hypergeomKernelPoly 1 m = (1 - X ^ 2) * derivative (legendre m) := by
  apply eq_of_derivative_eq_of_eval_one_eq
  · rw [derivative_C_mul, derivative_hypergeomKernelPoly_one, derivative_mul, derivative_sub,
      derivative_one, derivative_X_sq, zero_sub]
    have hode := legendre_ode m
    rw [Function.iterate_succ_apply', Function.iterate_one] at hode; linear_combination -hode
  · rw [eval_mul, eval_C, hypergeomKernelPoly_def, eval_sum_finset]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, sub_self, one_pow, zero_mul]
    rw [sum_eq_zero (fun k _ => by rw [zero_pow (by omega), mul_zero]), mul_zero]
/-- Specialization of `mul_hypergeomKernelPoly_one_eq_one_sub_sq_mul_derivative_legendre` to odd
degree $2n + 1$. -/
theorem hypergeomKernelPoly_one_odd_eq_mul_derivative_legendre (n : ℕ) : hypergeomKernelPoly 1 (2 *
  n + 1) = C (1 / (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1))) * (1 - X ^ 2) * derivative (legendre (2 *
  n + 1)) := by
  have h := mul_hypergeomKernelPoly_one_eq_one_sub_sq_mul_derivative_legendre (2 * n + 1)
  have hpos : ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 1 : ℕ) : ℝ) + 1) =
      2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by push_cast; ring
  rw [hpos] at h
  rw [mul_assoc, ← h, ← mul_assoc, ← C_mul, one_div_mul_cancel (by positivity), C_1, one_mul]
/-- Pointwise evaluation of `hypergeomKernelPoly m n` as $(1 - t)^m \, {}_2F_1(-n, n+1; m+1;
(1-t)/2)$. -/
theorem hypergeomKernelPoly_eval_eq_ordinaryHypergeometric (m n : ℕ) (t : ℝ) : (hypergeomKernelPoly
  m n).eval t = (1 - t) ^ m * ₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) ((m : ℝ) + 1) ((1 - t) / 2) := by
  rw [hypergeomKernelPoly_def, eval_sum_finset,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X, pow_add, div_pow]; ring
/-- **Section 3, Eq. (36) (L382, repaired denominator $2(n+1)(2n+1)$)**: Relation between
${}_2F_1(-2n-1, 2n+2; 2; (1-t)/2)$ and $P_{2n+1}^1(t)$ on $t \in (-1, 1)$. -/
theorem ordinaryHypergeometric_odd_two_eq_assocLegendre (n : ℕ) {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1)
  : ₂F₁ (-(2 * (n : ℝ) + 1)) (2 * (n : ℝ) + 2) 2 ((1 - t) / 2) = -1 / (2 * ((n : ℝ) + 1) * (2 * (n :
  ℝ) + 1)) * ((1 + t) / (1 - t)) ^ (1 / 2 : ℝ) * Real.assocLegendre (2 * n + 1) 1 t := by
  have h1t : 0 < 1 - t := by linarith
  have h1t_add : 0 < 1 + t := by linarith
  have h1t_sq : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hrpow : ((1 + t) / (1 - t)) ^ (1 / 2 : ℝ) * (1 - t ^ 2) ^ (1 / 2 : ℝ) = 1 + t := by
    rw [← Real.mul_rpow (div_nonneg h1t_add.le h1t.le) h1t_sq,
      show (1 + t) / (1 - t) * (1 - t ^ 2) = (1 + t) ^ 2 by field_simp [h1t.ne']; ring, ←
      Real.rpow_natCast (1 + t) 2, ← Real.rpow_mul h1t_add.le,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hev := hypergeomKernelPoly_eval_eq_ordinaryHypergeometric 1 (2 * n + 1) t
  simp only [pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hev
  rw [show (2 * (n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 2 by ring, show (1 : ℝ) + 1 = 2 by norm_num] at hev
  have hpoly := congr_arg (eval t) (hypergeomKernelPoly_one_odd_eq_mul_derivative_legendre n)
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X] at hpoly
  have hassoc := Real.assocLegendre_natCast (2 * n + 1) 1 t
  simp only [pow_one, Nat.cast_one, Function.iterate_one] at hassoc
  apply mul_left_cancel₀ h1t.ne'; rw [← hev, hpoly, hassoc]
  calc 1 / (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) * (1 - t ^ 2) *
        (derivative (legendre (2 * n + 1))).eval t
    _ = 1 / (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) * (1 - t) *
          (((1 + t) / (1 - t)) ^ (1 / 2 : ℝ) * (1 - t ^ 2) ^ (1 / 2 : ℝ)) *
          (derivative (legendre (2 * n + 1))).eval t := by rw [hrpow]; ring
    _ = (1 - t) * (-1 / (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) *
          ((1 + t) / (1 - t)) ^ (1 / 2 : ℝ) * (-1 * (1 - t ^ 2) ^ (1 / 2 : ℝ) *
            (derivative (legendre (2 * n + 1))).eval t)) := by ring
/-- **Counterexample to Section 3, Eq. (36) (L382) as printed**: with the paper's un-repaired
denominator $2(n+1)(2n+2)$, at $n = 0$ and $t = 0$ the LHS is $1/2$ while the RHS is $1/4$. -/
theorem ordinaryHypergeometric_odd_two_paper_denom_counterexample : ₂F₁ (-(2 * (0 : ℝ) + 1)) (2 * (0
  : ℝ) + 2) 2 ((1 - (0 : ℝ)) / 2) ≠ -1 / (2 * ((0 : ℝ) + 1) * (2 * (0 : ℝ) + 2)) * ((1 + (0 : ℝ)) /
  (1 - (0 : ℝ))) ^ (1 / 2 : ℝ) * Real.assocLegendre (2 * 0 + 1) 1 0 := by
  have h := ordinaryHypergeometric_odd_two_eq_assocLegendre 0 (t := 0) (by norm_num) (by norm_num)
  simp only [Nat.cast_zero] at h
  rw [h, show 2 * 0 + 1 = 1 by rfl, Real.assocLegendre_one_one]; norm_num
/-- Closed form for the odd-order derivatives of $P_{2n+1}$ at $t = 0$: $$P_{2n+1}^{(2j+1)}(0) =
\frac{(-1)^{n-j} (2n+2j+2)!}{2^{2n+1} (n-j)! (n+j+1)!} \quad (j \le n).$$ -/
theorem iterate_derivative_legendre_two_mul_add_one_odd_eval_zero (n j : ℕ) (hjn : j ≤ n) :
  (derivative^[2 * j + 1] (legendre (2 * n + 1))).eval 0 = (-1 : ℝ) ^ (n - j) * ((2 * n + 2 * j +
  2)! : ℝ) / ((2 : ℝ) ^ (2 * n + 1) * ((n - j)! : ℝ) * ((n + j + 1)! : ℝ)) := by
  have h := iterate_derivative_legendre_sub_two_mul_eval_zero (2 * n + 1) (n - j) (by omega)
  rwa [show 2 * n + 1 - 2 * (n - j) = 2 * j + 1 by omega,
    show 2 * (2 * n + 1) - 2 * (n - j) = 2 * n + 2 * j + 2 by omega,
    show 2 * n + 1 - (n - j) = n + j + 1 by omega] at h
/-- Evaluation of $P_{2n+1}'(0) = (-1)^n (2n+2)! / (2^{2n+1} n! (n+1)!)$. -/
theorem derivative_legendre_two_mul_add_one_eval_zero (n : ℕ) : (derivative (legendre (2 * n +
  1))).eval 0 = (-1 : ℝ) ^ n * ((2 * n + 2)! : ℝ) / ((2 : ℝ) ^ (2 * n + 1) * (n ! : ℝ) * ((n + 1)! :
  ℝ)) := by
  have h := iterate_derivative_legendre_two_mul_add_one_odd_eval_zero n 0 (Nat.zero_le n)
  simpa only [mul_zero, zero_add, Function.iterate_one, Nat.sub_zero, add_zero] using h
/-- Nonvanishing of $P_{2n+1}'(0)$. -/
theorem derivative_legendre_two_mul_add_one_eval_zero_ne_zero (n : ℕ) : (derivative (legendre (2 * n
  + 1))).eval 0 ≠ 0 := by
  rw [derivative_legendre_two_mul_add_one_eval_zero]
  exact div_ne_zero (mul_ne_zero (by simp) (by simp)) (by positivity)
/-- Evaluation of `(hypergeomKernelPoly 1 (2 * n + 1)).eval 0` in terms of $P_{2n+1}'(0)$. -/
theorem hypergeomKernelPoly_one_odd_eval_zero (n : ℕ) : (hypergeomKernelPoly 1 (2 * n + 1)).eval 0 =
  (derivative (legendre (2 * n + 1))).eval 0 / (2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) := by
  have h := congr_arg (eval 0) (hypergeomKernelPoly_one_odd_eq_mul_derivative_legendre n)
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, sq, mul_zero, sub_zero, mul_one] at h
  rw [h, one_div_mul_eq_div]
/-- Nonvanishing of `(hypergeomKernelPoly 1 (2 * n + 1)).eval 0`. -/
theorem hypergeomKernelPoly_one_odd_eval_zero_ne_zero (n : ℕ) : (hypergeomKernelPoly 1 (2 * n +
  1)).eval 0 ≠ 0 := by
  rw [hypergeomKernelPoly_one_odd_eval_zero]
  exact div_ne_zero (derivative_legendre_two_mul_add_one_eval_zero_ne_zero n) (by positivity)
/-- **Section 3, Eq. (38) (`\label{qn}`, L390)**: Polynomial representation of the normalized odd
kernel $q_{2n+1}(t) = (1 - t^2) P_{2n+1}'(t) / P_{2n+1}'(0)$. -/
theorem normOddKernelPoly_eq_one_sub_sq_mul_derivative_legendre (n : ℕ) : normOddKernelPoly n = C
  ((derivative (legendre (2 * n + 1))).eval 0)⁻¹ * ((1 - X ^ 2) * derivative (legendre (2 * n + 1)))
  := by
  rw [normOddKernelPoly_def, normKernelPoly_def, hypergeomKernelPoly_one_odd_eval_zero,
    hypergeomKernelPoly_one_odd_eq_mul_derivative_legendre, mul_assoc (C (1 / _)), ← mul_assoc, ←
    C_mul]; congr 1; congr 1
  have hd0 := derivative_legendre_two_mul_add_one_eval_zero_ne_zero n
  field_simp [hd0]
/-- **Section 3, Eq. (38) (`\label{qn}`, L390, associated Legendre form)**: For $t \in [-1, 1]$,
$q_{2n+1}(t) = (1 - t^2)^{1/2} P_{2n+1}^1(t) / P_{2n+1}^1(0)$. -/
theorem normOddKernelPoly_eval_eq_assocLegendre (n : ℕ) {t : ℝ} (ht0 : -1 ≤ t) (ht1 : t ≤ 1) :
  (normOddKernelPoly n).eval t = (1 - t ^ 2) ^ (1 / 2 : ℝ) * (Real.assocLegendre (2 * n + 1) 1 t /
  Real.assocLegendre (2 * n + 1) 1 0) := by
  have h1t_sq : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hrpow : (1 - t ^ 2) ^ (1 / 2 : ℝ) * (1 - t ^ 2) ^ (1 / 2 : ℝ) = 1 - t ^ 2 := by
    rw [← Real.rpow_add' h1t_sq (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Real.rpow_one]
  have hassoc_t := Real.assocLegendre_natCast (2 * n + 1) 1 t
  have hassoc_0 := Real.assocLegendre_natCast (2 * n + 1) 1 0
  simp only [pow_one, Nat.cast_one, Function.iterate_one, sq, mul_zero, sub_zero, Real.one_rpow,
    mul_one] at hassoc_t hassoc_0
  have hd0 := derivative_legendre_two_mul_add_one_eval_zero_ne_zero n
  rw [normOddKernelPoly_eq_one_sub_sq_mul_derivative_legendre, eval_mul, eval_C, eval_mul, eval_sub,
    eval_one, eval_pow, eval_X, hassoc_t, hassoc_0, ← sq]
  calc ((derivative (legendre (2 * n + 1))).eval 0)⁻¹ *
        ((1 - t ^ 2) * (derivative (legendre (2 * n + 1))).eval t)
    _ = ((1 - t ^ 2) ^ (1 / 2 : ℝ) * (1 - t ^ 2) ^ (1 / 2 : ℝ)) *
          ((derivative (legendre (2 * n + 1))).eval t /
            (derivative (legendre (2 * n + 1))).eval 0) := by rw [hrpow]; ring
    _ = (1 - t ^ 2) ^ (1 / 2 : ℝ) * (-1 * (1 - t ^ 2) ^ (1 / 2 : ℝ) *
          (derivative (legendre (2 * n + 1))).eval t /
          (-1 * (derivative (legendre (2 * n + 1))).eval 0)) := by field_simp [hd0]
/-- **Section 3, Eq. (38) (`\label{qn}`, L390, hypergeometric form)** of $q_{2n+1}(t)$. -/
theorem normOddKernelPoly_eval_eq_ordinaryHypergeometric_div (n : ℕ) (t : ℝ) : (normOddKernelPoly
  n).eval t = (1 - t) * ₂F₁ (-(2 * (n : ℝ) + 1)) (2 * (n : ℝ) + 2) 2 ((1 - t) / 2) / ₂F₁ (-(2 * (n :
  ℝ) + 1)) (2 * (n : ℝ) + 2) 2 (1 / 2 : ℝ) := by
  have ht := hypergeomKernelPoly_eval_eq_ordinaryHypergeometric 1 (2 * n + 1) t
  have h0 := hypergeomKernelPoly_eval_eq_ordinaryHypergeometric 1 (2 * n + 1) 0
  simp only [pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, sub_zero, one_mul]
    at ht h0
  rw [normOddKernelPoly_eval, ht, h0, show (2 * (n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 2 by ring,
    show (1 : ℝ) + 1 = 2 by norm_num]
/-- Identification of $A_{1,2n+1}$ from `polyA` with `polyA1Odd` (Section 3, Eq. (42a)). -/
theorem polyA_one_odd_eq_polyA1Odd (n : ℕ) : polyA 1 (2 * n + 1) = polyA1Odd n := by
  rw [polyA_def, polyA1Odd_def, normOddKernelPoly_def, show 1 + (2 * n + 1) = 2 * n + 2 by omega]
/-- Identification of $B_{1,2n+1}$ from `polyB` with `polyB1Odd` (Section 3, Eq. (42b)). -/
theorem polyB_one_odd_eq_polyB1Odd (n : ℕ) : polyB 1 (2 * n + 1) = polyB1Odd n := by
  rw [polyB_def, polyB1Odd_def, normOddKernelPoly_def, show 1 + (2 * n + 1) = 2 * n + 2 by omega]
/-- Identification of $C_{1,2n+1}$ from `polyC` with `polyC1Odd` (Section 3, Eq. (42c)). -/
theorem polyC_one_odd_eq_polyC1Odd (n : ℕ) : polyC 1 (2 * n + 1) = polyC1Odd n := by
  rw [polyC_def, polyC1Odd_def, normOddKernelPoly_def, show 1 + (2 * n + 1) = 2 * n + 2 by omega]
/-! ## Section 4 Explicit Formulas for $A_{1,2n+1}, B_{1,2n+1}, C_{1,2n+1}$ (Eqs. 49–52) -/
private lemma iterate_derivative_succ_normOddKernelPoly (n m : ℕ) : derivative^[m + 1]
  (normOddKernelPoly n) = -C ((hypergeomKernelPoly 1 (2 * n + 1)).eval 0)⁻¹ * derivative^[m]
  (legendre (2 * n + 1)) := by
  rw [normOddKernelPoly_def, normKernelPoly_def, Function.iterate_succ_apply, derivative_C_mul,
    derivative_hypergeomKernelPoly_one, mul_neg, iterate_derivative_neg, iterate_derivative_C_mul,
    neg_mul]
private lemma hypergeomKernelPoly_one_odd_eval_zero_eq_factorial (n : ℕ) : (hypergeomKernelPoly 1 (2
  * n + 1)).eval 0 = (-1 : ℝ) ^ n * ((2 * n + 2)! : ℝ) / ((2 : ℝ) ^ (2 * n + 1) * (2 * (2 * (n : ℝ)
  + 1)) * (((n + 1)! : ℝ) ^ 2)) := by
  rw [hypergeomKernelPoly_one_odd_eval_zero, derivative_legendre_two_mul_add_one_eval_zero]
  rw [cast_fac_succ n]; field_simp
/-- Closed form for $(-1)^k q_{2n+1}^{(2k)}(0)$ ($0 \le k \le n + 1$). -/
theorem iterate_derivative_normOddKernelPoly_even_eval_zero (n k : ℕ) (hkn : k ≤ n + 1) : (-1 : ℝ) ^
  k * (derivative^[2 * k] (normOddKernelPoly n)).eval 0 = 2 * (2 * (n : ℝ) + 1) * (((n + 1)! : ℝ) ^
  2) / ((2 * n + 2)! : ℝ) * (((2 * n + 2 * k)! : ℝ) / (((n + k)! : ℝ) * ((n + 1 - k)! : ℝ))) := by
  rcases k with _ | j
  · simp only [pow_zero, mul_zero, Function.iterate_zero, id_eq, one_mul, normOddKernelPoly_eval,
      div_self (hypergeomKernelPoly_one_odd_eval_zero_ne_zero n), add_zero, Nat.sub_zero]
    have hfac2 : ((2 * n + 2)! : ℝ) = 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) := by
      rw [cast_fac_add_two (2 * n)]; push_cast; ring
    rw [cast_fac_succ n, hfac2]; field_simp
  · have hjn : j ≤ n := Nat.le_of_succ_le_succ hkn
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, iterate_derivative_succ_normOddKernelPoly,
      eval_mul, eval_neg, eval_C, iterate_derivative_legendre_two_mul_add_one_odd_eval_zero n j hjn,
      hypergeomKernelPoly_one_odd_eval_zero_eq_factorial, show n + (j + 1) = n + j + 1 by omega,
      show n + 1 - (j + 1) = n - j by omega, pow_succ (-1 : ℝ) j]
    have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hjn]
    field_simp; rw [hsign, show 2 * n + (2 * j + 1 + 1) = 2 * n + 2 * j + 2 by omega]
/-- **Section 4, Eq. (50) (L459, sharp repair)**: Closed-form expansion of $A_{1,2n+1}(z)$. -/
theorem polyA1Odd_eq_sum (n : ℕ) : polyA1Odd n = C (2 * (2 * (n : ℝ) + 1) * (((n + 1)! : ℝ) ^ 2) /
  ((2 * n + 2)! : ℝ)) * ∑ k ∈ range (n + 2), C (((2 * n + 2 * k)! : ℝ) / (((n + k)! : ℝ) * ((n + 1 -
  k)! : ℝ))) * X ^ (2 * n + 2 - 2 * k) := by
  rw [polyA1Odd_def, sinIntPolyA_def, show (2 * n + 2) / 2 + 1 = n + 2 by omega, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [iterate_derivative_normOddKernelPoly_even_eval_zero n k (Nat.lt_succ_iff.mp (mem_range.mp
    hk)), ← mul_assoc, ← C_mul]
/-- The polynomial $A_{1,2n+1}(z)$ is an even function of $z$. -/
theorem polyA1Odd_eval_neg (n : ℕ) (z : ℝ) : (polyA1Odd n).eval (-z) = (polyA1Odd n).eval z := by
  rw [polyA1Odd_eq_sum, eval_mul, eval_C, eval_sum_finset, eval_mul, eval_C, eval_sum_finset]
  congr 1; refine sum_congr rfl fun k _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  rw [show 2 * n + 2 - 2 * k = 2 * (n + 1 - k) by omega, pow_mul, neg_sq, ← pow_mul]
/-- Every polynomial $A_{1,2n+1}(z)$ is strictly positive for all $z \in \mathbb{R}$ (L433–434). -/
theorem polyA1Odd_eval_pos (n : ℕ) (z : ℝ) : 0 < (polyA1Odd n).eval z := by
  rw [polyA1Odd_eq_sum, eval_mul, eval_C, eval_sum_finset]
  refine mul_pos (by positivity) (sum_pos' (fun k _ => ?_)
    ⟨n + 1, mem_range.mpr (Nat.lt_succ_self (n + 1)), ?_⟩)
  · simp only [eval_mul, eval_C, eval_pow, eval_X]
    rw [show 2 * n + 2 - 2 * k = 2 * (n + 1 - k) by omega, pow_mul]
    exact mul_nonneg (by positivity) (pow_nonneg (sq_nonneg z) (n + 1 - k))
  · simp only [show 2 * n + 2 - 2 * (n + 1) = 0 by omega, pow_zero, mul_one, eval_C]; positivity
/-- The denominator polynomial $A_{1,2n+1}(z)$ has no real roots (`(polyA1Odd n).eval z ≠ 0`). -/
theorem polyA1Odd_eval_ne_zero (n : ℕ) (z : ℝ) : (polyA1Odd n).eval z ≠ 0 := (polyA1Odd_eval_pos n
  z).ne'
/-- Closed form for $-q_{2n+1}^{(m+1)}(1)$ ($0 \le m \le 2n + 1$). -/
theorem iterate_derivative_normOddKernelPoly_succ_eval_one (n m : ℕ) (hm : m ≤ 2 * n + 1) :
  -(derivative^[m + 1] (normOddKernelPoly n)).eval 1 = 2 * (2 * (n : ℝ) + 1) * (((n + 1)! : ℝ) ^ 2)
  * (-1 : ℝ) ^ n / ((2 * n + 2)! : ℝ) * (((2 * n + 1 + m)! : ℝ) / ((m ! : ℝ) * ((2 * n + 1 - m)! :
  ℝ))) * (2 : ℝ) ^ (2 * n + 1 - m) := by
  rw [iterate_derivative_succ_normOddKernelPoly, eval_mul, eval_neg, eval_C, neg_mul, neg_neg,
    iterate_derivative_legendre_eval_one (2 * n + 1) m hm,
    hypergeomKernelPoly_one_odd_eval_zero_eq_factorial]
  have hpow : (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (2 * n + 1 - m) * (2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  field_simp; rw [hpow, ← pow_mul, pow_mul', neg_one_sq, one_pow]; ring
/-- Boundary vanishing $q_{2n+1}(1) = 0$. -/
theorem normOddKernelPoly_eval_one (n : ℕ) : (normOddKernelPoly n).eval 1 = 0 := by
  rw [normOddKernelPoly_eq_one_sub_sq_mul_derivative_legendre, eval_mul, eval_mul, eval_sub,
    eval_one, eval_pow, eval_X, one_pow, sub_self, zero_mul, mul_zero]
/-- **Section 4, Eq. (51) (L462)**: Closed-form expansion of $B_{1,2n+1}(z)$. -/
theorem polyB1Odd_eq_sum (n : ℕ) : polyB1Odd n = C (2 * (2 * (n : ℝ) + 1) * (((n + 1)! : ℝ) ^ 2) *
  (-1 : ℝ) ^ n / ((2 * n + 2)! : ℝ)) * ∑ k ∈ range (n + 1), C ((-1 : ℝ) ^ k * ((2 * n + 2 * k + 2)!
  : ℝ) / (((2 * k + 1)! : ℝ) * ((2 * n - 2 * k)! : ℝ))) * (C 2 * X) ^ (2 * n - 2 * k) := by
  rw [polyB1Odd_def, sinIntPolyB_def, show (2 * n + 2) / 2 + 1 = (n + 1) + 1 by omega,
    sum_range_succ', mul_zero, Function.iterate_zero, id_eq, normOddKernelPoly_eval_one, mul_zero,
    C_0, zero_mul, add_zero, mul_sum]; refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : (-1 : ℝ) ^ (k + 1) * (derivative^[2 * (k + 1)] (normOddKernelPoly n)).eval 1 = (-1 : ℝ)
    ^ k * (-(derivative^[(2 * k + 1) + 1] (normOddKernelPoly n)).eval 1) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
  rw [h1, iterate_derivative_normOddKernelPoly_succ_eval_one n (2 * k + 1) (by omega),
    show 2 * n + 1 + (2 * k + 1) = 2 * n + 2 * k + 2 by omega,
    show 2 * n + 1 - (2 * k + 1) = 2 * n - 2 * k by omega,
    show 2 * n + 2 - 2 * (k + 1) = 2 * n - 2 * k by omega, mul_pow, ← C_pow]
  simp only [← mul_assoc, ← C_mul]; congr 2; ring
/-- **Section 4, Eq. (52) (L465)**: Closed-form expansion of $C_{1,2n+1}(z)$. -/
theorem polyC1Odd_eq_sum (n : ℕ) : polyC1Odd n = C (2 * (2 * (n : ℝ) + 1) * (((n + 1)! : ℝ) ^ 2) *
  (-1 : ℝ) ^ n / ((2 * n + 2)! : ℝ)) * ∑ k ∈ range (n + 1), C ((-1 : ℝ) ^ k * ((2 * n + 2 * k + 1)!
  : ℝ) / (((2 * k)! : ℝ) * ((2 * n - 2 * k + 1)! : ℝ))) * (C 2 * X) ^ (2 * n - 2 * k + 1) := by
  rw [polyC1Odd_def, sinIntPolyC_def, show (2 * n + 2 + 1) / 2 = n + 1 by omega, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : (-1 : ℝ) ^ (k + 1) * (derivative^[2 * k + 1] (normOddKernelPoly n)).eval 1 = (-1 : ℝ) ^
      k * (-(derivative^[2 * k + 1] (normOddKernelPoly n)).eval 1) := by rw [pow_succ]; ring
  rw [h1, iterate_derivative_normOddKernelPoly_succ_eval_one n (2 * k) (by omega),
    show 2 * n + 1 + 2 * k = 2 * n + 2 * k + 1 by omega,
    show 2 * n + 1 - 2 * k = 2 * n - 2 * k + 1 by omega,
    show 2 * n + 2 - 2 * k - 1 = 2 * n - 2 * k + 1 by omega, mul_pow, ← C_pow]
  simp only [← mul_assoc, ← C_mul]; congr 2; ring
/-! ## Section 4, Eq. (49): Linear Recurrence Relating Odd-$m$ and Even-$m$ Padé Polynomials -/
private lemma iterate_derivative_add_eq (P Q : ℝ[X]) (m : ℕ) : derivative^[m] (P + Q) =
  derivative^[m] P + derivative^[m] Q := by
  induction m generalizing P Q with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      derivative_add, ih]
private lemma natDegree_normEvenLegendre (n : ℕ) : (normEvenLegendre n).natDegree = 2 * n := by
  rw [normEvenLegendre_def, natDegree_C_mul (inv_ne_zero (legendre_two_mul_eval_zero_ne_zero n)),
    natDegree_legendre]
private lemma natDegree_normOddKernelPoly_le (n : ℕ) : (normOddKernelPoly n).natDegree ≤ 2 * n + 2
  := by
  rw [normOddKernelPoly_eq_one_sub_sq_mul_derivative_legendre]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans ?_)
  have h1 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by
    rw [sub_eq_add_neg]; refine (natDegree_add_le _ _).trans ?_; simp [natDegree_neg]
  have h2 : (derivative (legendre (2 * n + 1))).natDegree ≤ 2 * n := by
    have h := natDegree_derivative_le (legendre (2 * n + 1))
    rwa [natDegree_legendre, Nat.add_sub_cancel] at h
  omega
private lemma iterate_derivative_normOddKernelPoly_even_eval_zero_linear_comb (n k : ℕ) : (4 * (n :
  ℝ) + 3) * (derivative^[2 * k] (normOddKernelPoly n)).eval 0 = 2 * ((n : ℝ) + 1) * (derivative^[2 *
  k] (normEvenLegendre n)).eval 0 + (2 * (n : ℝ) + 1) * (derivative^[2 * k] (normEvenLegendre (n +
  1))).eval 0 := by
  apply mul_left_cancel₀ (neg_one_pow_ne_zero k)
  rw [mul_add, mul_left_comm ((-1 : ℝ) ^ k), mul_left_comm ((-1 : ℝ) ^ k) (2 * ((n : ℝ) + 1)),
    mul_left_comm ((-1 : ℝ) ^ k) (2 * (n : ℝ) + 1)]
  rcases le_or_gt k n with hkn | hnk
  · rw [iterate_derivative_normOddKernelPoly_even_eval_zero n k (by omega),
      iterate_derivative_normEvenLegendre_even_eval_zero n k hkn,
      iterate_derivative_normEvenLegendre_even_eval_zero (n + 1) k (by omega)]
    have hf2 : ((2 * (n + 1))! : ℝ) = 2 * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, cast_fac_add_two (2 * n)]; push_cast; ring
    have hf3 : ((2 * (n + 1) + 2 * k)! : ℝ) = 2 * ((n : ℝ) + k + 1) * (2 * (n : ℝ) + 2 * k + 1) *
      ((2 * n + 2 * k)! : ℝ) := by
      rw [show 2 * (n + 1) + 2 * k = (2 * n + 2 * k) + 2 by omega, cast_fac_add_two (2 * n + 2 *
        k)]; push_cast; ring
    have hf4 : ((n + 1 + k)! : ℝ) = ((n : ℝ) + k + 1) * ((n + k)! : ℝ) := by
      rw [show n + 1 + k = (n + k) + 1 by omega, cast_fac_succ]; push_cast; ring
    have hf5 : ((n + 1 - k)! : ℝ) = ((n : ℝ) + 1 - k) * ((n - k)! : ℝ) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, cast_fac_succ, Nat.cast_sub hkn]; ring
    have hnk4 : ((n : ℝ) + 1 - k) ≠ 0 := by linarith [show (k : ℝ) ≤ n from Nat.cast_le.mpr hkn]
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, cast_fac_succ n, hf2, hf3, hf4, hf5]
    field_simp [hnk4]; ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnk) with rfl | hgt
    · have h0 : (derivative^[2 * (n + 1)] (normEvenLegendre n)).eval 0 = 0 := by
        rw [iterate_derivative_eq_zero (by rw [natDegree_normEvenLegendre]; omega), eval_zero]
      rw [h0, mul_zero, mul_zero, zero_add, iterate_derivative_normOddKernelPoly_even_eval_zero n (n
        + 1) (le_refl _), iterate_derivative_normEvenLegendre_even_eval_zero (n + 1) (n + 1)
        (le_refl _), Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
        show 2 * n + 2 * (n + 1) = 4 * n + 2 by omega, show n + (n + 1) = 2 * n + 1 by omega,
        show 2 * (n + 1) + 2 * (n + 1) = 4 * n + 4 by omega,
        show (n + 1) + (n + 1) = 2 * n + 2 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
      have hf1 : ((4 * n + 4)! : ℝ) = (4 * (n : ℝ) + 4) * (4 * (n : ℝ) + 3) * ((4 * n + 2)! : ℝ)
        := by rw [show 4 * n + 4 = (4 * n + 2) + 2 by omega, cast_fac_add_two]; push_cast; ring
      have hf2 : ((2 * n + 2)! : ℝ) = (2 * (n : ℝ) + 2) * ((2 * n + 1)! : ℝ) := by
        rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, cast_fac_succ]; push_cast; ring
      rw [hf1, hf2]; field_simp; ring
    · rw [iterate_derivative_eq_zero
          (lt_of_le_of_lt (natDegree_normOddKernelPoly_le n) (by omega)),
        iterate_derivative_eq_zero (by rw [natDegree_normEvenLegendre]; omega),
        iterate_derivative_eq_zero (by rw [natDegree_normEvenLegendre]; omega),
        eval_zero]; ring
/-- Exact three-term polynomial kernel identity: $(4n + 3) q_{2n+1}(t) = 2(n + 1) p_{2n}(t) + (2n +
1) p_{2n+2}(t)$. -/
theorem normOddKernelPoly_eq_linear_combination (n : ℕ) : C (4 * (n : ℝ) + 3) * normOddKernelPoly n
  = C (2 * ((n : ℝ) + 1)) * normEvenLegendre n + C (2 * (n : ℝ) + 1) * normEvenLegendre (n + 1)
  := by
  ext m
  have hcoeff : ∀ P : ℝ[X], P.coeff m = (derivative^[m] P).eval 0 / (m ! : ℝ) := fun P => by
    rw [iterate_derivative_eval_zero_eq, mul_div_cancel_left₀ _ (by simp)]
  rw [hcoeff, hcoeff, iterate_derivative_C_mul, iterate_derivative_add_eq, iterate_derivative_C_mul,
    iterate_derivative_C_mul, eval_mul, eval_C, eval_add, eval_mul, eval_C, eval_mul, eval_C]
  congr 1
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact iterate_derivative_normOddKernelPoly_even_eval_zero_linear_comb n k
  · simp only [iterate_derivative_succ_normOddKernelPoly, normEvenLegendre_def,
      iterate_derivative_C_mul, eval_mul, eval_neg, eval_C,
      iterate_derivative_legendre_two_mul_add_one_even_eval_zero,
      iterate_derivative_legendre_two_mul_odd_eval_zero, mul_zero, add_zero]
private lemma iter_deriv_linear_term (a b s x : ℝ) (P Q S : ℝ[X]) (m : ℕ) : C (s * (derivative^[m]
  (C a * P + C b * Q)).eval x) * S = C a * (C (s * (derivative^[m] P).eval x) * S) + C b * (C (s *
  (derivative^[m] Q).eval x) * S) := by
  rw [iterate_derivative_add_eq, iterate_derivative_C_mul, iterate_derivative_C_mul, eval_add,
    eval_mul, eval_C, eval_mul, eval_C]
  simp only [← mul_assoc, ← C_mul, ← add_mul, ← C_add]; congr 2; ring
private lemma sinIntPolyA_linear (a b : ℝ) (P Q : ℝ[X]) (d : ℕ) : sinIntPolyA (C a * P + C b * Q) d
  = C a * sinIntPolyA P d + C b * sinIntPolyA Q d := by
  simp only [sinIntPolyA_def, mul_sum, ← sum_add_distrib, iter_deriv_linear_term]
private lemma sinIntPolyB_linear (a b : ℝ) (P Q : ℝ[X]) (d : ℕ) : sinIntPolyB (C a * P + C b * Q) d
  = C a * sinIntPolyB P d + C b * sinIntPolyB Q d := by
  simp only [sinIntPolyB_def, mul_sum, ← sum_add_distrib, iter_deriv_linear_term]
private lemma sinIntPolyC_linear (a b : ℝ) (P Q : ℝ[X]) (d : ℕ) : sinIntPolyC (C a * P + C b * Q) d
  = C a * sinIntPolyC P d + C b * sinIntPolyC Q d := by
  simp only [sinIntPolyC_def, mul_sum, ← sum_add_distrib, iter_deriv_linear_term]
private lemma sinIntPolyA_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) : sinIntPolyA (C a * P) d = C a *
    sinIntPolyA P d := by simpa using sinIntPolyA_linear a 0 P 0 d
private lemma sinIntPolyB_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) : sinIntPolyB (C a * P) d = C a *
    sinIntPolyB P d := by simpa using sinIntPolyB_linear a 0 P 0 d
private lemma sinIntPolyC_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) : sinIntPolyC (C a * P) d = C a *
    sinIntPolyC P d := by simpa using sinIntPolyC_linear a 0 P 0 d
private lemma sinIntPolyA_add_two_of_natDegree_le {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ 2 * n) :
  sinIntPolyA P (2 * n + 2) = X ^ 2 * sinIntPolyA P (2 * n) := by
  rw [sinIntPolyA_def, sinIntPolyA_def, show (2 * n + 2) / 2 + 1 = (n + 1) + 1 by omega,
    show (2 * n) / 2 + 1 = n + 1 by omega, sum_range_succ, iterate_derivative_eq_zero
    (lt_of_le_of_lt hdeg (by omega)), eval_zero, mul_zero, C_0, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show 2 * n + 2 - 2 * j = 2 + (2 * n - 2 * j) by omega, pow_add]; ring
private lemma sinIntPolyB_add_two_of_natDegree_le {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ 2 * n) :
  sinIntPolyB P (2 * n + 2) = X ^ 2 * sinIntPolyB P (2 * n) := by
  rw [sinIntPolyB_def, sinIntPolyB_def, show (2 * n + 2) / 2 + 1 = (n + 1) + 1 by omega,
    show (2 * n) / 2 + 1 = n + 1 by omega, sum_range_succ, iterate_derivative_eq_zero
    (lt_of_le_of_lt hdeg (by omega)), eval_zero, mul_zero, C_0, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show 2 * n + 2 - 2 * j = 2 + (2 * n - 2 * j) by omega, pow_add]; ring
private lemma sinIntPolyC_add_two_of_natDegree_le {P : ℝ[X]} {n : ℕ} (hdeg : P.natDegree ≤ 2 * n) :
  sinIntPolyC P (2 * n + 2) = X ^ 2 * sinIntPolyC P (2 * n) := by
  rw [sinIntPolyC_def, sinIntPolyC_def, show (2 * n + 2 + 1) / 2 = n + 1 by omega,
    show (2 * n + 1) / 2 = n by omega, sum_range_succ, iterate_derivative_eq_zero (lt_of_le_of_lt
    hdeg (by omega)), eval_zero, mul_zero, C_0, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show 2 * n + 2 - 2 * j - 1 = 2 + (2 * n - 2 * j - 1) by omega, pow_add]; ring
/-- **Section 4, Eq. (49a) (L455, sharp repair)**: $(4n + 3) A_{1,2n+1}(z) = 2(n + 1) z^2
A_{0,2n}(z) + (2n + 1) A_{0,2n+2}(z)$. -/
theorem polyA1Odd_eq_linear_combination (n : ℕ) : (4 * (n : ℝ) + 3) • polyA1Odd n = C (2 * ((n : ℝ)
  + 1)) * X ^ 2 * polyA0Even n + C (2 * (n : ℝ) + 1) * polyA0Even (n + 1) := by
  rw [smul_eq_C_mul, polyA1Odd_def, ← sinIntPolyA_C_mul, normOddKernelPoly_eq_linear_combination,
    sinIntPolyA_linear, sinIntPolyA_add_two_of_natDegree_le (natDegree_normEvenLegendre n).le, ←
    mul_assoc, polyA0Even_def, polyA0Even_def, show 2 * (n + 1) = 2 * n + 2 by omega]
/-- **Section 4, Eq. (49b) (L457, sharp repair)**: $(4n + 3) B_{1,2n+1}(z) = 2(n + 1) z^2
B_{0,2n}(z) + (2n + 1) B_{0,2n+2}(z)$. -/
theorem polyB1Odd_eq_linear_combination (n : ℕ) : (4 * (n : ℝ) + 3) • polyB1Odd n = C (2 * ((n : ℝ)
  + 1)) * X ^ 2 * polyB0Even n + C (2 * (n : ℝ) + 1) * polyB0Even (n + 1) := by
  rw [smul_eq_C_mul, polyB1Odd_def, ← sinIntPolyB_C_mul, normOddKernelPoly_eq_linear_combination,
    sinIntPolyB_linear, sinIntPolyB_add_two_of_natDegree_le (natDegree_normEvenLegendre n).le, ←
    mul_assoc, polyB0Even_def, polyB0Even_def, show 2 * (n + 1) = 2 * n + 2 by omega]
/-- **Section 4, Eq. (49c) (L457, sharp repair)**: $(4n + 3) C_{1,2n+1}(z) = 2(n + 1) z^2
C_{0,2n}(z) + (2n + 1) C_{0,2n+2}(z)$. -/
theorem polyC1Odd_eq_linear_combination (n : ℕ) : (4 * (n : ℝ) + 3) • polyC1Odd n = C (2 * ((n : ℝ)
  + 1)) * X ^ 2 * polyC0Even n + C (2 * (n : ℝ) + 1) * polyC0Even (n + 1) := by
  rw [smul_eq_C_mul, polyC1Odd_def, ← sinIntPolyC_C_mul, normOddKernelPoly_eq_linear_combination,
    sinIntPolyC_linear, sinIntPolyC_add_two_of_natDegree_le (natDegree_normEvenLegendre n).le, ←
    mul_assoc, polyC0Even_def, polyC0Even_def, show 2 * (n + 1) = 2 * n + 2 by omega]
/-- **Counterexample to Section 4, Eq. (49) (L455) as printed**: at $n = 0$ and $z = 0$, $A_{1,1}(0)
= 2 \neq 1/3$. -/
theorem polyA1Odd_paper_recurrence_counterexample : (polyA1Odd 0).eval 0 ≠ ((2 * (0 : ℝ) + 1) *
  (polyA0Even 0).eval 0 + 2 * (0 : ℝ) ^ 2 * ((0 : ℝ) + 1) * (polyA0Even 1).eval 0) / (4 * (0 : ℝ) +
  3) := by
  rw [polyA1Odd_eq_sum, polyA0Even_eq_sum 0, polyA0Even_eq_sum 1]
  simp only [sum_range_succ, sum_range_zero, zero_add, eval_mul, eval_C, eval_add, eval_pow, eval_X,
    Nat.factorial]; norm_num
/-! ## Section 3, Eqs. (41) and (42): Odd-$m$ Rational Padé Approximants and Order at $n = 0$ -/
private lemma eval_div_polyA1Odd_eq (n : ℕ) (P : ℝ[X]) (z a b : ℝ) (hb : 0 < b)
    (h : P.eval z * b - a * (polyA1Odd n).eval z = 0) :
    P.eval z / (polyA1Odd n).eval z = a / b := by
  rw [div_eq_div_iff (polyA1Odd_eval_ne_zero n z) hb.ne', sub_eq_zero.mp h]
/-- **Section 3, Eq. (42a) (L410)**: $B_{1,1}(z)/A_{1,1}(z) = 2/(2 + z^2)$. -/
theorem polyB1Odd_zero_div_polyA1Odd_zero (z : ℝ) : (polyB1Odd 0).eval z / (polyA1Odd 0).eval z =
    2 / (2 + z ^ 2) := eval_div_polyA1Odd_eq 0 _ z _ _ (by positivity)
    (by simp [polyB1Odd_eq_sum, polyA1Odd_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (42b) (L410)**: $C_{1,1}(z)/A_{1,1}(z) = 2z/(2 + z^2)$. -/
theorem polyC1Odd_zero_div_polyA1Odd_zero (z : ℝ) : (polyC1Odd 0).eval z / (polyA1Odd 0).eval z =
    2 * z / (2 + z ^ 2) := eval_div_polyA1Odd_eq 0 _ z (2 * z) (2 + z ^ 2) (by positivity)
    (by simp [polyC1Odd_eq_sum, polyA1Odd_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (42c) (L411)**: $B_{1,3}(z)/A_{1,3}(z) = (120 - 48z^2)/(120 + 12z^2 + z^4)$. -/
theorem polyB1Odd_one_div_polyA1Odd_one (z : ℝ) : (polyB1Odd 1).eval z / (polyA1Odd 1).eval z =
    (120 - 48 * z ^ 2) / (120 + 12 * z ^ 2 + z ^ 4) :=
  eval_div_polyA1Odd_eq 1 _ z _ _ (by positivity)
    (by simp [polyB1Odd_eq_sum, polyA1Odd_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (42d) (L411)**: $C_{1,3}(z)/A_{1,3}(z) = (120z - 8z^3)/(120 + 12z^2 + z^4)$. -/
theorem polyC1Odd_one_div_polyA1Odd_one (z : ℝ) : (polyC1Odd 1).eval z / (polyA1Odd 1).eval z =
    (120 * z - 8 * z ^ 3) / (120 + 12 * z ^ 2 + z ^ 4) :=
  eval_div_polyA1Odd_eq 1 _ z _ _ (by positivity)
    (by simp [polyC1Odd_eq_sum, polyA1Odd_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (42e) (L412)**: $B_{1,5}(z)/A_{1,5}(z)$ closed rational form. -/
theorem polyB1Odd_two_div_polyA1Odd_two (z : ℝ) : (polyB1Odd 2).eval z / (polyA1Odd 2).eval z =
    (15120 - 6720 * z ^ 2 + 240 * z ^ 4) / (15120 + 840 * z ^ 2 + 30 * z ^ 4 + z ^ 6) :=
  eval_div_polyA1Odd_eq 2 _ z _ _ (by positivity)
    (by simp [polyB1Odd_eq_sum, polyA1Odd_eq_sum, sum_range_succ, Nat.factorial]; ring)
/-- **Section 3, Eq. (42f) (L412)**: $C_{1,5}(z)/A_{1,5}(z)$ closed rational form. -/
theorem polyC1Odd_two_div_polyA1Odd_two (z : ℝ) : (polyC1Odd 2).eval z / (polyA1Odd 2).eval z =
    (15120 * z - 1680 * z ^ 3 + 16 * z ^ 5) / (15120 + 840 * z ^ 2 + 30 * z ^ 4 + z ^ 6) :=
  eval_div_polyA1Odd_eq 2 _ z _ _ (by positivity)
    (by simp [polyC1Odd_eq_sum, polyA1Odd_eq_sum, sum_range_succ, Nat.factorial]; ring)
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hpos : ∀ t ≥ 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t).deriv]; exact hpos t (interior_subset ht))
  simpa [hf0] using hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos
    t) (by simp) (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)) (fun t _ => sub_nonneg.mpr
    (Real.cos_le_one t)) hx
  linarith
private lemma one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
    (f' := fun t => -Real.sin t + t) (by norm_num) (fun t => ((Real.hasDerivAt_cos t).sub
      ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
      (by push_cast; ring)) (fun t ht => by linarith [sin_le_self_of_nonneg ht]) (abs_nonneg z)
  rw [Real.cos_abs, sq_abs] at h; linarith
private lemma self_sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => Real.sin t - (t - t ^ 3 / 6))
    (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) (by norm_num) (fun t => ((Real.hasDerivAt_sin
      t).sub ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
      (by push_cast; ring)) (fun t _ => by linarith [one_sub_sq_div_two_le_cos t]) hx
  linarith
private lemma cos_le_one_sub_sq_div_two_add_fourth_div_24 (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (f' := fun t => -t + t ^ 3 / 6 + Real.sin t) (by norm_num) (fun t => ((((hasDerivAt_const t
      1).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
      (Real.hasDerivAt_cos t)).congr_deriv (by push_cast; ring))
    (fun t ht => by linarith [self_sub_cube_div_six_le_sin ht]) (abs_nonneg z)
  have h4 : |z| ^ 4 = z ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [Real.cos_abs, sq_abs, h4] at h; linarith
private lemma sin_le_self_sub_cube_div_six_add_fifth_div_120 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg (f := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (by norm_num)
    (fun t => ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5
      t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by push_cast; ring))
    (fun t _ => by linarith [cos_le_one_sub_sq_div_two_add_fourth_div_24 t]) hx
  linarith
private lemma abs_sin_sub_taylor_three_le (z : ℝ) :
    |Real.sin z - (z - z ^ 3 / 6)| ≤ |z| ^ 5 / 120 := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, abs_le]
    exact ⟨by linarith [self_sub_cube_div_six_le_sin hz, show (0 : ℝ) ≤ z ^ 5 / 120 by positivity],
      by linarith [sin_le_self_sub_cube_div_six_add_fifth_div_120 hz]⟩
  · have hnz : 0 ≤ -z := by linarith
    rw [abs_of_nonpos hz, abs_le]
    have h1 := self_sub_cube_div_six_le_sin hnz
    have h2 := sin_le_self_sub_cube_div_six_add_fifth_div_120 hnz
    rw [Real.sin_neg] at h1 h2
    have h3 : (-z) ^ 3 = -z ^ 3 := by ring
    have h5 : (-z) ^ 5 = -z ^ 5 := by ring
    have h6 : 0 ≤ (-z) ^ 5 / 120 := by positivity
    exact ⟨by linarith, by linarith⟩
/-- **Section 3, Eq. (41a) (`\label{sc1}`, L406) at $n = 0$**: The rational Padé approximant
$B_{1,1}(z) / A_{1,1}(z) = 2 / (2 + z^2)$ approximates $\cos(z)$ to order $O(z^4)$ at $z = 0$. -/
theorem polyB1Odd_zero_div_polyA1Odd_zero_sub_cos_isBigO : (fun z : ℝ => (polyB1Odd 0).eval z /
  (polyA1Odd 0).eval z - Real.cos z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * 0 + 4)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z => ?_)
  rw [polyB1Odd_zero_div_polyA1Odd_zero, show 2 * 0 + 4 = 4 by rfl, Real.norm_eq_abs,
    Real.norm_eq_abs, one_mul]
  have hpos : 0 < 2 + z ^ 2 := by positivity
  have hz4 : 0 ≤ z ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg (z ^ 2)
  have hrat : 2 / (2 + z ^ 2) - (1 - z ^ 2 / 2) = z ^ 4 / (2 * (2 + z ^ 2)) := by
    field_simp [hpos.ne']; ring
  have hrat_nonneg : 0 ≤ z ^ 4 / (2 * (2 + z ^ 2)) := by positivity
  have hrat_le : z ^ 4 / (2 * (2 + z ^ 2)) ≤ z ^ 4 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg z]
  rw [abs_of_nonneg hz4, abs_le]
  constructor <;> linarith [one_sub_sq_div_two_le_cos z,
    cos_le_one_sub_sq_div_two_add_fourth_div_24 z]
/-- **Section 3, Eq. (41b) (`\label{sc1}`, L406) at $n = 0$ (sharp repair)**: $C_{1,1}(z) /
A_{1,1}(z) - \sin(z) = O(z^3)$ at $z = 0$. -/
theorem polyC1Odd_zero_div_polyA1Odd_zero_sub_sin_isBigO_three : (fun z : ℝ => (polyC1Odd 0).eval z
  / (polyA1Odd 0).eval z - Real.sin z) =O[𝓝 0] (fun z : ℝ => z ^ 3) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with z hz
  rw [polyC1Odd_zero_div_polyA1Odd_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
  have hz3_nonneg : 0 ≤ |z| ^ 3 := by positivity
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hpos : 0 < 2 + z ^ 2 := by positivity
  have hrat : 2 * z / (2 + z ^ 2) - (z - z ^ 3 / 6) =
      -z ^ 3 * (4 - z ^ 2) / (6 * (2 + z ^ 2)) := by field_simp [hpos.ne']; ring
  have hrat_abs : |2 * z / (2 + z ^ 2) - (z - z ^ 3 / 6)| ≤ |z| ^ 3 / 3 := by
    rw [hrat, abs_div, abs_mul, abs_neg, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 4 - z ^ 2),
      abs_of_pos (by positivity : 0 < 6 * (2 + z ^ 2)), div_le_div_iff₀ (by positivity)
      (by norm_num)]
    have h4 := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg z] : 4 - z ^ 2 ≤ 4) hz3_nonneg
    have h6 := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg z] : (12 : ℝ) ≤ 6 * (2 + z ^ 2))
      hz3_nonneg
    linarith
  have h53 : |z| ^ 5 ≤ |z| ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left (by rwa [sq_abs] : |z| ^ 2 ≤ 1) hz3_nonneg]
  have htri := abs_sub_le (2 * z / (2 + z ^ 2)) (z - z ^ 3 / 6) (Real.sin z)
  rw [abs_sub_comm (z - z ^ 3 / 6)] at htri; linarith [abs_sin_sub_taylor_three_le z]
/-- **Counterexample to Section 3, Eq. (41b) (`\label{sc1}`, L406) at $n = 0$**: The claimed error
estimate $C_{1,2n+1}(z)/A_{1,2n+1}(z) - \sin(z) = O(z^{2n+5})$ fails at $n = 0$. -/
theorem polyC1Odd_zero_div_polyA1Odd_zero_sub_sin_not_isBigO_five : ¬ ((fun z : ℝ => (polyC1Odd
  0).eval z / (polyA1Odd 0).eval z - Real.sin z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * 0 + 5))) := by
  intro h; obtain ⟨c, hc_pos, hc⟩ := h.exists_pos
  rw [Asymptotics.isBigOWith_iff, Metric.eventually_nhds_iff] at hc; obtain ⟨ε, hε_pos, hε⟩ := hc
  set z : ℝ := min (min (ε / 2) (1 / 2)) (1 / (5 * c + 1))
  have hz_pos : 0 < z := by
    simp only [z, lt_min_iff]; exact ⟨⟨by positivity, by norm_num⟩, by positivity⟩
  have hz_lt_ε : dist z 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    have : z ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith
  have hz_le_half : z ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hz_le_c : z ≤ 1 / (5 * c + 1) := min_le_right _ _
  have hbound := hε hz_lt_ε
  rw [polyC1Odd_zero_div_polyA1Odd_zero, show 2 * 0 + 5 = 5 by rfl, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (pow_pos hz_pos 5)] at hbound
  have hpos : 0 < 2 + z ^ 2 := by positivity
  have hsin : z - z ^ 3 / 6 ≤ Real.sin z := self_sub_cube_div_six_le_sin hz_pos.le
  have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith
  have hrat : 2 * z / (2 + z ^ 2) ≤ z - z ^ 3 / 6 - z ^ 3 / 5 := by
    rw [← sub_nonneg]
    have heq : z - z ^ 3 / 6 - z ^ 3 / 5 - 2 * z / (2 + z ^ 2) =
        z ^ 3 * (8 - 11 * z ^ 2) / (30 * (2 + z ^ 2)) := by field_simp [hpos.ne']; ring
    rw [heq]; exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
  have hlow : z ^ 3 / 5 ≤ |2 * z / (2 + z ^ 2) - Real.sin z| := by
    rw [abs_of_nonpos (by linarith [pow_pos hz_pos 3])]; linarith
  have h54 : z ^ 5 ≤ z ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hz_le_half (pow_pos hz_pos 4).le]
  have hcz5 : z ^ 3 / 5 ≤ (c * z) * z ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left h54 hc_pos.le]
  have hcz : 1 / 5 ≤ c * z := le_of_mul_le_mul_right (by linarith : (1 / 5 : ℝ) * z ^ 3 ≤ (c * z) *
    z ^ 3) (pow_pos hz_pos 3)
  have hcz_lt : z * (5 * c + 1) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hz_le_c
  linarith

/-! ## Section 3, Eq. (37) (Rodrigues), Eq. (41) general $n$, & Eq. (50) counterexample -/

private lemma iterate_derivative_comp_linear (p : ℝ[X]) (a b : ℝ) (k : ℕ) :
    derivative^[k] (p.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] p).comp (C a * X + C b) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply' derivative k, Function.iterate_succ_apply' derivative k,
      ih, derivative_C_mul, derivative_comp, derivative_add, derivative_C_mul, derivative_X,
      derivative_C, mul_one, add_zero, ← mul_assoc, ← C_mul, pow_succ]

/-- Classical Rodrigues formula for Legendre polynomials:
$$2^m m! \, P_m(X) = \frac{d^m}{dX^m} (X^2 - 1)^m.$$ -/
theorem legendre_rodrigues (m : ℕ) :
    C ((2 : ℝ) ^ m * (m ! : ℝ)) * legendre m = derivative^[m] ((X ^ 2 - 1 : ℝ[X]) ^ m) := by
  have hsh := congr_arg (Polynomial.map (algebraMap ℤ ℝ)) (factorial_mul_shiftedLegendre_eq m)
  rw [Polynomial.map_mul, Polynomial.map_natCast, ← iterate_derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, map_X] at hsh
  have hcomp := congr_arg (fun q : ℝ[X] => q.comp (C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ))) hsh
  have hq : C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) = C (1 / 2 : ℝ) * (1 - X) := by
    apply Polynomial.funext; intro t
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one]; ring
  rw [mul_comp, natCast_comp, hq, ← legendre_def, ← hq] at hcomp
  have hbase : (X ^ m * (1 - X : ℝ[X]) ^ m).comp (C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ)) =
      C ((-1 / 4 : ℝ) ^ m) * (X ^ 2 - 1 : ℝ[X]) ^ m := by
    apply Polynomial.funext; intro t
    simp only [eval_comp, eval_mul, eval_pow, eval_sub, eval_one, eval_add, eval_C, eval_X]
    rw [← mul_pow, ← mul_pow]
    congr 1; ring
  have hiter := iterate_derivative_comp_linear (X ^ m * (1 - X : ℝ[X]) ^ m) (-1 / 2 : ℝ) (1 / 2) m
  rw [hbase, iterate_derivative_C_mul] at hiter
  have hcoeff : C ((-1 / 2 : ℝ) ^ m) * (C ((m ! : ℝ)) * legendre m) =
      C ((-1 / 4 : ℝ) ^ m) * derivative^[m] ((X ^ 2 - 1 : ℝ[X]) ^ m) := by
    rw [hiter, ← hcomp, map_natCast]
  have hscale : (-1 / 4 : ℝ) ^ m = (-1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
    rw [← mul_pow]; congr 1; ring
  have hne : (-1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  rw [hscale, C_mul, mul_assoc, ← mul_assoc (C ((-1 / 2 : ℝ) ^ m))] at hcoeff
  have hcancel : C ((m ! : ℝ)) * legendre m =
      C ((1 / 2 : ℝ) ^ m) * derivative^[m] ((X ^ 2 - 1 : ℝ[X]) ^ m) := by
    have h0 : C ((-1 / 2 : ℝ) ^ m) *
        (C (m ! : ℝ) * legendre m - C ((1 / 2 : ℝ) ^ m) * derivative^[m] ((X ^ 2 - 1) ^ m)) = 0 :=
      by linear_combination hcoeff
    rcases mul_eq_zero.mp h0 with hc | hd
    · exact absurd (C_eq_zero.mp hc) hne
    · exact sub_eq_zero.mp hd
  have h2pow : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  calc C ((2 : ℝ) ^ m * (m ! : ℝ)) * legendre m
      = C ((2 : ℝ) ^ m) * (C (m ! : ℝ) * legendre m) := by rw [C_mul, mul_assoc]
    _ = C ((2 : ℝ) ^ m) * (C ((1 / 2 : ℝ) ^ m) * derivative^[m] ((X ^ 2 - 1) ^ m)) := by
        rw [hcancel]
    _ = derivative^[m] ((X ^ 2 - 1) ^ m) := by rw [← mul_assoc, ← C_mul, h2pow, C_1, one_mul]

/-- **Section 3, Eq. (37) (L386, Rodrigues derivative form)**:
$${}_2F_1\left(-2n - 1, 2n + 2; 2; \frac{1 - t}{2}\right)
  = \frac{1 + t}{2^{2n+2} (n + 1) (2n + 1) (2n + 1)!}
    \frac{d^{2n+2}}{dt^{2n+2}} (t^2 - 1)^{2n+1}$$
(the printed denominator `dt^{2n+1}` in L386 is a typo for `dt^{2n+2}`). -/
theorem ordinaryHypergeometric_odd_two_eq_rodrigues (n : ℕ) (t : ℝ) :
    ₂F₁ (-(2 * (n : ℝ) + 1)) (2 * (n : ℝ) + 2) 2 ((1 - t) / 2) =
      (1 + t) / ((2 : ℝ) ^ (2 * n + 2) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) * ((2 * n + 1)! : ℝ)) *
        (derivative^[2 * n + 2] ((X ^ 2 - 1 : ℝ[X]) ^ (2 * n + 1))).eval t := by
  have hne1 : ∀ s : ℝ, s ≠ 1 →
      ₂F₁ (-(2 * (n : ℝ) + 1)) (2 * (n : ℝ) + 2) 2 ((1 - s) / 2) =
        (1 + s) / ((2 : ℝ) ^ (2 * n + 2) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
          ((2 * n + 1)! : ℝ)) *
          (derivative^[2 * n + 2] ((X ^ 2 - 1 : ℝ[X]) ^ (2 * n + 1))).eval s := by
    intro s hs
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
    have hrod := congr_arg derivative (legendre_rodrigues (2 * n + 1))
    rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative (2 * n + 1)] at hrod
    have hrod_eval := congr_arg (eval s) hrod
    rw [eval_mul, eval_C] at hrod_eval
    have hev := hypergeomKernelPoly_eval_eq_ordinaryHypergeometric 1 (2 * n + 1) s
    simp only [pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hev
    rw [show (2 * (n : ℝ) + 1) + 1 = 2 * (n : ℝ) + 2 by ring,
      show (1 : ℝ) + 1 = 2 by norm_num] at hev
    have hpoly := congr_arg (eval s) (hypergeomKernelPoly_one_odd_eq_mul_derivative_legendre n)
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X] at hpoly
    have h2pow : (2 : ℝ) ^ (2 * n + 2) = 2 * (2 : ℝ) ^ (2 * n + 1) := by rw [pow_succ']
    apply mul_left_cancel₀ h1s
    rw [← hev, hpoly, ← hrod_eval, h2pow]
    have hden : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfac : ((2 * n + 1)! : ℝ) ≠ 0 := by simp
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden, hfac, hn1, h2n1]; ring
  by_cases ht : t = 1
  · subst ht
    have hcontL : Continuous (fun s : ℝ =>
        ₂F₁ (-(2 * (n : ℝ) + 1)) (2 * (n : ℝ) + 2) 2 ((1 - s) / 2)) := by
      have hsum : (fun s : ℝ =>
          ₂F₁ (-(2 * (n : ℝ) + 1)) (2 * (n : ℝ) + 2) 2 ((1 - s) / 2)) =
          fun s : ℝ => ∑ k ∈ range (2 * n + 1 + 1),
            ordinaryHypergeometricCoefficient (-((2 * n + 1 : ℕ) : ℝ))
              (2 * (n : ℝ) + 2) 2 k * ((1 - s) / 2) ^ k := by
        ext s
        rw [show -(2 * (n : ℝ) + 1) = -((2 * n + 1 : ℕ) : ℝ) by push_cast; ring,
          Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
      rw [hsum]; fun_prop
    have hcontR : Continuous (fun s : ℝ =>
        (1 + s) / ((2 : ℝ) ^ (2 * n + 2) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) *
          ((2 * n + 1)! : ℝ)) *
          (derivative^[2 * n + 2] ((X ^ 2 - 1 : ℝ[X]) ^ (2 * n + 1))).eval s) := by
      have hp := (derivative^[2 * n + 2] ((X ^ 2 - 1 : ℝ[X]) ^ (2 * n + 1))).continuous
      fun_prop
    have hseq : Filter.Tendsto (fun k : ℕ => (1 : ℝ) + 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    exact tendsto_nhds_unique (hcontL.continuousAt.tendsto.comp hseq)
      ((hcontR.continuousAt.tendsto.comp hseq).congr fun k =>
        (hne1 _ (by
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith)).symm)
  · exact hne1 t ht

/-- **Counterexample to Section 4, Eq. (50) (L459) as printed**: the printed formula for
$A_{1,2n+1}(z)$ has prefactor $4(2n+1)((n+1)!)^2/(2n+2)!$ (twice the true value) and shifted
index $(2n+2k-1)!/((n+k-1)!(n-k-1)!)$. For $n = 1$ at $k = 0$ (where all three factorial arguments
$2n+2k-1 = 1$, $n+k-1 = 0$, $n-k-1 = 0$ are nonnegative), the printed formula gives $z^4$-coeff
$4 \cdot 3 \cdot 4 / 24 \cdot 1! / (0! \cdot 0!) = 2 \neq 1 = (polyA1Odd 1).coeff 4$. -/
theorem polyA1Odd_paper_formula_counterexample :
    (polyA1Odd 1).coeff 4 ≠
      (4 * (2 * (1 : ℝ) + 1) * (((1 + 1)! : ℝ) ^ 2) / ((2 * 1 + 2)! : ℝ)) *
        (((2 * 1 + 2 * 0 - 1 : ℕ)! : ℝ) /
          (((1 + 0 - 1 : ℕ)! : ℝ) * ((1 - 0 - 1 : ℕ)! : ℝ))) := by
  rw [polyA1Odd_eq_sum 1]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.factorial, coeff_C_mul, coeff_add,
    coeff_X_pow]
  norm_num

/-! ### General-$n$ Padé approximation order for $B_{1,2n+1}/A_{1,2n+1}$ and $C_{1,2n+1}/A_{1,2n+1}$
(Section 3, Eq. (41), L406) -/

private lemma polyB1Odd_div_polyA1Odd_cos_rem_isBigO (n : ℕ) :
    (fun z : ℝ => (polyB1Odd n).eval z * Real.sin z - (polyC1Odd n).eval z * Real.cos z) =O[𝓝 0]
      (fun z : ℝ => z ^ (2 * n + 3)) := by
  have hodd : ∀ j : ℕ, (derivative^[2 * j + 1] (normOddKernelPoly n)).eval 0 = 0 := by
    intro j
    rw [iterate_derivative_succ_normOddKernelPoly, eval_mul, eval_neg, eval_C,
      iterate_derivative_legendre_two_mul_add_one_even_eval_zero, mul_zero]
  have hcos : ∀ z : ℝ,
      z ^ (2 * n + 3) * (∫ t in (0 : ℝ)..1, Real.cos (z * t) * (normOddKernelPoly n).eval t) =
        (polyB1Odd n).eval z * Real.sin z - (polyC1Odd n).eval z * Real.cos z := by
    intro z
    rw [polyB1Odd_def, polyC1Odd_def]
    exact pow_mul_integral_cos_mul_even_poly (normOddKernelPoly n) (2 * n + 2)
      (natDegree_normOddKernelPoly_le n) hodd z
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun t : ℝ => (normOddKernelPoly n).eval t) (normOddKernelPoly n).continuous.continuousOn
  refine Asymptotics.IsBigO.of_bound |M| (Filter.Eventually.of_forall fun z => ?_)
  rw [← hcos z, norm_mul, mul_comm |M|]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖Real.cos (z * t) * (normOddKernelPoly n).eval t‖ ≤ |M| := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t ht
    rw [norm_mul, Real.norm_eq_abs]
    calc |Real.cos (z * t)| * ‖(normOddKernelPoly n).eval t‖
        ≤ 1 * |M| := mul_le_mul (Real.abs_cos_le_one _)
          ((hM t ⟨ht.1.le, ht.2⟩).trans (le_abs_self M)) (norm_nonneg _) zero_le_one
      _ = |M| := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

private lemma isBigO_div_polyA1Odd (n k : ℕ) (f g : ℝ → ℝ)
    (hf : f =O[𝓝 0] (fun z : ℝ => z ^ k))
    (heq : ∀ z, (polyA1Odd n).eval z ≠ 0 → g z = ((polyA1Odd n).eval z)⁻¹ * f z) :
    g =O[𝓝 0] (fun z : ℝ => z ^ k) := by
  have hinv : (fun z : ℝ => ((polyA1Odd n).eval z)⁻¹) =O[𝓝 0] (fun _ : ℝ => (1 : ℝ)) :=
    (((polyA1Odd n).continuous.continuousAt).inv₀
      (polyA1Odd_eval_ne_zero n 0)).norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have h1 : (fun z : ℝ => ((polyA1Odd n).eval z)⁻¹ * f z) =O[𝓝 0] (fun z : ℝ => z ^ k) := by
    simpa only [one_mul] using hinv.mul hf
  exact h1.congr' (Filter.Eventually.of_forall fun z => (heq z (polyA1Odd_eval_ne_zero n z)).symm)
    Filter.EventuallyEq.rfl

private lemma isBigO_sin_mul_odd {g : ℝ → ℝ} {k : ℕ} (hg : g =O[𝓝 0] (fun z : ℝ => z ^ k)) :
    (fun z : ℝ => Real.sin z * g z) =O[𝓝 0] (fun z : ℝ => z ^ (k + 1)) := by
  have hsin : Real.sin =O[𝓝 0] (fun z : ℝ => z) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using (Real.abs_sin_le_abs (x := z)))
  exact (hsin.mul hg).congr' Filter.EventuallyEq.rfl
    (Filter.Eventually.of_forall fun _ => (pow_succ' _ _).symm)

private lemma isBigO_cont_mul_odd {f g : ℝ → ℝ} {k : ℕ} (hf : Continuous f)
    (hg : g =O[𝓝 0] (fun z : ℝ => z ^ k)) :
    (fun z : ℝ => f z * g z) =O[𝓝 0] (fun z : ℝ => z ^ k) := by
  simpa only [one_mul] using
    (hf.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero).mul hg

/-- **Section 3, Eq. (41a) (`\label{sc1}`, L406) for all $n \in \mathbb{N}$**:
$$\frac{B_{1,2n+1}(z)}{A_{1,2n+1}(z)} = \cos(z) + O(z^{2n+4}).$$ -/
theorem isBigO_polyB1Odd_div_sub_cos (n : ℕ) :
    (fun z : ℝ => (polyB1Odd n).eval z / (polyA1Odd n).eval z - Real.cos z) =O[𝓝 0]
      (fun z : ℝ => z ^ (2 * n + 4)) := by
  have h1 := isBigO_sin_mul_odd (polyB1Odd_div_polyA1Odd_cos_rem_isBigO n)
  have h2 := isBigO_cont_mul_odd Real.continuous_cos (isBigO_polyABC1Odd_remainder n)
  exact isBigO_div_polyA1Odd n (2 * n + 4) _ _ (h1.sub h2) fun z hz => by
    field_simp [hz]
    linear_combination -(polyB1Odd n).eval z * Real.cos_sq_add_sin_sq z

private lemma integral_normOddKernelPoly_zero {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, (normOddKernelPoly n).eval t) = 0 := by
  have hlin := normOddKernelPoly_eq_linear_combination n
  have heval : ∀ t : ℝ, (4 * (n : ℝ) + 3) * (normOddKernelPoly n).eval t =
      2 * ((n : ℝ) + 1) * (normEvenLegendre n).eval t +
        (2 * (n : ℝ) + 1) * (normEvenLegendre (n + 1)).eval t := fun t => by
    have h := congr_arg (eval t) hlin
    simpa only [eval_mul, eval_C, eval_add] using h
  have hint_even : ∀ m : ℕ, 1 ≤ m → (∫ t in (0 : ℝ)..1, (normEvenLegendre m).eval t) = 0 := by
    intro m hm
    have hode : ∀ t : ℝ, ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1) * (legendre (2 * m)).eval t =
        (derivative ((X ^ 2 - 1) * derivative (legendre (2 * m)))).eval t := fun t => by
      have h0 := iterate_derivative_legendre_eval_ode (2 * m) 0 t
      rw [zero_add, Function.iterate_zero_apply, Function.iterate_one, Nat.cast_zero, sub_zero,
        add_zero, Function.iterate_succ_apply' derivative 1, Function.iterate_one] at h0
      rw [derivative_mul, derivative_sub, derivative_X_sq, derivative_one, sub_zero]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C, eval_X]
      linarith
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun t : ℝ => ((X ^ 2 - 1) * derivative (legendre (2 * m))).eval t)
      (fun t _ => ((X ^ 2 - 1) * derivative (legendre (2 * m))).hasDerivAt t)
      ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
    have h1 : (derivative (legendre (2 * m))).eval 0 = 0 :=
      iterate_derivative_legendre_two_mul_odd_eval_zero m 0
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, one_pow, sub_self, zero_mul, h1,
      mul_zero] at hftc
    have hL : (∫ t in (0 : ℝ)..1, (legendre (2 * m)).eval t) = 0 := by
      have hmul : ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) + 1) *
          (∫ t in (0 : ℝ)..1, (legendre (2 * m)).eval t) = 0 := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_congr fun t _ => hode t, hftc]
      exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
    simp only [normEvenLegendre_eval, div_eq_inv_mul, intervalIntegral.integral_const_mul, hL,
      mul_zero]
  have hmul : (4 * (n : ℝ) + 3) * (∫ t in (0 : ℝ)..1, (normOddKernelPoly n).eval t) = 0 := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun t _ => heval t,
      intervalIntegral.integral_add
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)
        ((Continuous.continuousOn (by fun_prop)).intervalIntegrable),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_even n hn, hint_even (n + 1) (by omega), mul_zero, mul_zero, add_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (by positivity)

/-- **Section 3, Eq. (41b) (`\label{sc1}`, L406) for $n \ge 1$**:
$$\frac{C_{1,2n+1}(z)}{A_{1,2n+1}(z)} = \sin(z) + O(z^{2n+5}).$$
(For $n = 0$, the sharp order is $O(z^3)$, as proved by
`polyC1Odd_zero_div_polyA1Odd_zero_sub_sin_not_isBigO_five` and
`polyC1Odd_zero_div_polyA1Odd_zero_sub_sin_isBigO_three`.) -/
theorem isBigO_polyC1Odd_div_sub_sin {n : ℕ} (hn : 1 ≤ n) :
    (fun z : ℝ => (polyC1Odd n).eval z / (polyA1Odd n).eval z - Real.sin z) =O[𝓝 0]
      (fun z : ℝ => z ^ (2 * n + 5)) := by
  have hodd : ∀ j : ℕ, (derivative^[2 * j + 1] (normOddKernelPoly n)).eval 0 = 0 := by
    intro j
    rw [iterate_derivative_succ_normOddKernelPoly, eval_mul, eval_neg, eval_C,
      iterate_derivative_legendre_two_mul_add_one_even_eval_zero, mul_zero]
  have hcos : ∀ z : ℝ,
      (polyB1Odd n).eval z * Real.sin z - (polyC1Odd n).eval z * Real.cos z =
        z ^ (2 * n + 3) *
          ∫ t in (0 : ℝ)..1, (Real.cos (z * t) - 1) * (normOddKernelPoly n).eval t := by
    intro z
    have h1 : IntervalIntegrable (fun t => Real.cos (z * t) * (normOddKernelPoly n).eval t)
        MeasureTheory.volume 0 1 := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have h2 : IntervalIntegrable (fun t => (normOddKernelPoly n).eval t)
        MeasureTheory.volume 0 1 := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hsub : (∫ t in (0 : ℝ)..1, (Real.cos (z * t) - 1) * (normOddKernelPoly n).eval t) =
        ∫ t in (0 : ℝ)..1, Real.cos (z * t) * (normOddKernelPoly n).eval t := by
      rw [intervalIntegral.integral_congr (fun t _ => by ring : ∀ t ∈ _,
        (Real.cos (z * t) - 1) * (normOddKernelPoly n).eval t =
          Real.cos (z * t) * (normOddKernelPoly n).eval t - (normOddKernelPoly n).eval t),
        intervalIntegral.integral_sub h1 h2, integral_normOddKernelPoly_zero hn, sub_zero]
    rw [hsub, polyB1Odd_def, polyC1Odd_def]
    exact (pow_mul_integral_cos_mul_even_poly (normOddKernelPoly n) (2 * n + 2)
      (natDegree_normOddKernelPoly_le n) hodd z).symm
  have hcosO : (fun z : ℝ => (polyB1Odd n).eval z * Real.sin z -
      (polyC1Odd n).eval z * Real.cos z) =O[𝓝 0] (fun z : ℝ => z ^ (2 * n + 5)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun t : ℝ => (normOddKernelPoly n).eval t) (normOddKernelPoly n).continuous.continuousOn
    refine Asymptotics.IsBigO.of_bound |M| (Filter.Eventually.of_forall fun z => ?_)
    rw [hcos z, show 2 * n + 5 = (2 * n + 3) + 2 by omega, pow_add z (2 * n + 3) 2, norm_mul,
      norm_mul, ← mul_assoc |M|, mul_comm |M| ‖z ^ (2 * n + 3)‖, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖(Real.cos (z * t) - 1) * (normOddKernelPoly n).eval t‖ ≤ |M| * ‖z ^ 2‖ := by
      rw [Set.uIoc_of_le zero_le_one]
      intro t ht
      rw [norm_mul, mul_comm |M|, Real.norm_eq_abs (Real.cos (z * t) - 1),
        Real.norm_eq_abs (z ^ 2), abs_sq]
      have hcos_le : |Real.cos (z * t) - 1| ≤ z ^ 2 := by
        have h1 := one_sub_sq_div_two_le_cos (z * t)
        have h2 := Real.cos_le_one (z * t)
        rw [abs_of_nonpos (by linarith)]
        have ht2 : (z * t) ^ 2 ≤ z ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg z) (by nlinarith [ht.1, ht.2])
        linarith [sq_nonneg (z * t)]
      exact mul_le_mul hcos_le ((hM t ⟨ht.1.le, ht.2⟩).trans (le_abs_self M))
        (norm_nonneg _) (sq_nonneg z)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h1 := (isBigO_cont_mul_odd Real.continuous_cos hcosO).neg_left
  have h2 := isBigO_sin_mul_odd (isBigO_polyABC1Odd_remainder n)
  exact isBigO_div_polyA1Odd n (2 * n + 5) _ _ (h1.sub h2) fun z hz => by
    field_simp [hz]
    linear_combination -(polyC1Odd n).eval z * Real.cos_sq_add_sin_sq z

/-- **Section 3, Eq. (17) & Eq. (28) specialization ($m = 0$, $n \mapsto 2n$)**:
$$s_{1/2, 2n+1/2}(z)
  = \frac{A_{0,2n}(z) - B_{0,2n}(z)\cos(z) - C_{0,2n}(z)\sin(z)}{z^{2n+1/2}}.$$ -/
theorem lommelS_half_even_eq_polyABC0Even (n : ℕ) {z : ℝ} (hz : 0 < z) :
    lommelS (1 / 2) (2 * (n : ℝ) + 1 / 2) z =
      ((polyA0Even n).eval z - (polyB0Even n).eval z * Real.cos z -
        (polyC0Even n).eval z * Real.sin z) / z ^ (2 * (n : ℝ) + 1 / 2) := by
  have h := lommelS_half_int_eq_polyABC 0 (2 * n) (fun j => by omega) hz
  rw [polyA_zero_two_mul_eq_polyA0Even, polyB_zero_two_mul_eq_polyB0Even,
    polyC_zero_two_mul_eq_polyC0Even,
    show (2 * ((0 : ℕ) : ℝ) + 1) / 2 = 1 / 2 by norm_num,
    show (2 * ((2 * n : ℕ) : ℝ) + 1) / 2 = 2 * (n : ℝ) + 1 / 2 by push_cast; ring,
    show ((2 * n : ℕ) : ℝ) + 1 / 2 = 2 * (n : ℝ) + 1 / 2 by push_cast; ring] at h
  exact h

/-- **Section 3, Eq. (17) specialization ($m = 1$, $n \mapsto 2n + 1$)**:
$$s_{3/2, 2n+3/2}(z)
  = \frac{A_{1,2n+1}(z) - B_{1,2n+1}(z)\cos(z) - C_{1,2n+1}(z)\sin(z)}{z^{2n+3/2}}.$$ -/
theorem lommelS_three_halves_odd_eq_polyABC1Odd (n : ℕ) {z : ℝ} (hz : 0 < z) :
    lommelS (3 / 2) (2 * (n : ℝ) + 3 / 2) z =
      ((polyA1Odd n).eval z - (polyB1Odd n).eval z * Real.cos z -
        (polyC1Odd n).eval z * Real.sin z) / z ^ (2 * (n : ℝ) + 3 / 2) := by
  have h := lommelS_half_int_eq_polyABC 1 (2 * n + 1) (fun j => by omega) hz
  rw [polyA_one_odd_eq_polyA1Odd, polyB_one_odd_eq_polyB1Odd,
    polyC_one_odd_eq_polyC1Odd,
    show (2 * ((1 : ℕ) : ℝ) + 1) / 2 = 3 / 2 by norm_num,
    show (2 * ((2 * n + 1 : ℕ) : ℝ) + 1) / 2 = 2 * (n : ℝ) + 3 / 2 by push_cast; ring,
    show ((2 * n + 1 : ℕ) : ℝ) + 1 / 2 = 2 * (n : ℝ) + 3 / 2 by push_cast; ring] at h
  exact h

end Papers.arxiv_2406_19359
end
end
