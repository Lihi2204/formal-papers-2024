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

public import Papers.arxiv_2406_19359.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-! # Polynomial-Trigonometric Antiderivatives and Kernel Degree Bounds (Section 3.2)
Helper module for `AlgebraicKernels`, formalizing Eq. (18) and degree bounds from Federico
Zullo, *Lommel functions, Padé approximants
and hypergeometric functions* (`arXiv:2406.19359v1`). -/

public section
noncomputable section
open scoped Nat Real Topology Interval
open MeasureTheory Finset Polynomial Real
namespace Papers.arxiv_2406_19359

/-! ## Section 3.2: Trigonometric integration by parts for polynomials (Eqs. (17)–(18)) -/
private lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) : (∑ i ∈ s, f i).eval x = ∑
    i ∈ s, (f i).eval x := by rw [← coe_evalRingHom, map_sum]
/-- Polynomial-trigonometric antiderivative numerator of Section 3, Eq. (18). -/
def sinIntAntideriv (R : ℝ[X]) (d : ℕ) (z t : ℝ) : ℝ :=
  ∑ j ∈ range (d / 2 + 1), ((-1 : ℝ) ^ (j + 1) * z ^ (d - 2 * j) * cos (z * t) * (derivative^[2 * j]
    R).eval t + (-1 : ℝ) ^ j * z ^ (d - 2 * j - 1) * sin (z * t) * (derivative^[2 * j + 1] R).eval
    t)
/-- The cosine companion antiderivative numerator for $\int \cos(zt) R(t)\,dt$. -/
def cosIntAntideriv (R : ℝ[X]) (d : ℕ) (z t : ℝ) : ℝ :=
  ∑ j ∈ range (d / 2 + 1), ((-1 : ℝ) ^ j * z ^ (d - 2 * j) * sin (z * t) * (derivative^[2 * j]
    R).eval t + (-1 : ℝ) ^ j * z ^ (d - 2 * j - 1) * cos (z * t) * (derivative^[2 * j + 1] R).eval
    t)
private lemma hasDeriv_iter (R : ℝ[X]) (k : ℕ) (t : ℝ) : HasDerivAt (fun s : ℝ => (derivative^[k]
    R).eval s) ((derivative^[k + 1] R).eval t) t := by
  rw [Function.iterate_succ_apply' derivative k R]; exact (derivative^[k] R).hasDerivAt t
private lemma hasDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ) (h : ∀ j
    ∈ s, HasDerivAt (f j) (f' j) t) : HasDerivAt (fun x => ∑ j ∈ s, f j x) (∑ j ∈ s, f' j) t := by
  simpa [sum_fn] using HasDerivAt.sum h
private lemma pow_step (R : ℝ[X]) (d j : ℕ) (hd : R.natDegree ≤ d) (hj : j ∈ range (d / 2 + 1)) (z t
    : ℝ) : z ^ (d + 1 - 2 * j) = z ^ (d - 2 * j) * z ∧ z ^ (d - 2 * j) * (derivative^[2 * j + 1]
    R).eval t = z ^ (d - 2 * j - 1) * z * (derivative^[2 * j + 1] R).eval t ∧ z ^ (d - 2 * j - 1) *
    (derivative^[(2 * j + 1) + 1] R).eval t = z ^ (d + 1 - 2 * (j + 1)) * (derivative^[2 * (j + 1)]
    R).eval t := by
  have hjd : 2 * j ≤ d := (by have := mem_range.mp hj; omega); refine ⟨by rw [show d + 1 - 2 * j =
    (d - 2 * j) + 1 by omega, pow_succ], ?_⟩; rcases lt_or_eq_of_le hjd with hlt | heq
  · refine ⟨by rw [← pow_succ, show d - 2 * j - 1 + 1 = d - 2 * j by omega], ?_⟩; rw [show (2 * j +
      1) + 1 = 2 * (j + 1) by omega, show d - 2 * j - 1 = d + 1 - 2 * (j + 1) by omega]
  · have h1 : derivative^[2 * j + 1] R = 0 := iterate_derivative_eq_zero (by omega); have h2 :
      derivative^[2 * (j + 1)] R = 0 := iterate_derivative_eq_zero (by omega); rw [show (2 * j + 1)
      + 1 = 2 * (j + 1) by omega, h1, h2, eval_zero]; simp
/-- **Section 3, Eq. (18)**: Derivative of `sinIntAntideriv R d z`. -/
theorem hasDerivAt_sinIntAntideriv (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (z t : ℝ) : HasDerivAt
    (sinIntAntideriv R d z) (z ^ (d + 1) * sin (z * t) * R.eval t) t := by
  let Phi : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * z ^ (d + 1 - 2 * j) * sin (z * t) * (derivative^[2 * j]
    R).eval t; have hsum := hasDeriv_sum (range (d / 2 + 1)) _ (fun j => Phi j - Phi (j + 1)) t fun
    j hj =>
    (by have hzt : HasDerivAt (fun s : ℝ => z * s) z t :=
          (by simpa using (hasDerivAt_id t).const_mul z); have hd1 := (((hasDerivAt_cos (z *
          t)).comp t hzt).const_mul ((-1 : ℝ) ^ (j + 1) * z ^ (d - 2 * j))).mul (hasDeriv_iter R (2
          * j) t); have hd2 := (((hasDerivAt_sin (z * t)).comp t hzt).const_mul ((-1 : ℝ) ^ j * z ^
          (d - 2 * j - 1))).mul (hasDeriv_iter R (2 * j + 1) t); obtain ⟨hp0, hp1, hp2⟩ := pow_step
          R d j hd hj z t; refine (hd1.add hd2).congr_deriv ?_; dsimp only [Phi,
          Function.comp_apply]; rw [hp0, pow_succ (-1 : ℝ) j]; linear_combination (-1 : ℝ) ^ (j + 1)
          * cos (z * t) * hp1 + (-1 : ℝ) ^ j * sin (z * t) * hp2); rw [sum_range_sub' Phi (d / 2 +
    1)] at hsum; have htop : derivative^[2 * (d / 2 + 1)] R = 0 := iterate_derivative_eq_zero
    (by omega); exact hsum.congr_deriv (by simp [Phi, htop])
private lemma hasDeriv_cosInt (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (z t : ℝ) : HasDerivAt
    (cosIntAntideriv R d z) (z ^ (d + 1) * cos (z * t) * R.eval t) t := by
  let Psi : ℕ → ℝ := fun j => (-1 : ℝ) ^ j * z ^ (d + 1 - 2 * j) * cos (z * t) * (derivative^[2 * j]
    R).eval t; have hsum := hasDeriv_sum (range (d / 2 + 1)) _ (fun j => Psi j - Psi (j + 1)) t fun
    j hj =>
    (by have hzt : HasDerivAt (fun s : ℝ => z * s) z t :=
          (by simpa using (hasDerivAt_id t).const_mul z); have hd1 := (((hasDerivAt_sin (z *
          t)).comp t hzt).const_mul ((-1 : ℝ) ^ j * z ^ (d - 2 * j))).mul (hasDeriv_iter R (2 * j)
          t); have hd2 := (((hasDerivAt_cos (z * t)).comp t hzt).const_mul ((-1 : ℝ) ^ j * z ^ (d -
          2 * j - 1))).mul (hasDeriv_iter R (2 * j + 1) t); obtain ⟨hp0, hp1, hp2⟩ := pow_step R d j
          hd hj z t; refine (hd1.add hd2).congr_deriv ?_; dsimp only [Psi, Function.comp_apply]; rw
          [hp0, pow_succ (-1 : ℝ) j]; linear_combination (-1 : ℝ) ^ j * sin (z * t) * hp1 + (-1 : ℝ)
          ^ j * cos (z * t) * hp2); rw [sum_range_sub' Psi (d / 2 + 1)] at hsum; have htop :
    derivative^[2 * (d / 2 + 1)] R = 0 := iterate_derivative_eq_zero (by omega); exact
    hsum.congr_deriv (by simp [Psi, htop])
private lemma sum_polyC_eval (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (z : ℝ) : (∑ j ∈ range (d / 2
    + 1), (-1 : ℝ) ^ (j + 1) * z ^ (d - 2 * j - 1) * (derivative^[2 * j + 1] R).eval 1) =
    (sinIntPolyC R d).eval z := by
  rw [sinIntPolyC_def, eval_sum]; have hterm : ∀ j, ((-1 : ℝ) ^ (j + 1) * z ^ (d - 2 * j - 1) *
    (derivative^[2 * j + 1] R).eval 1) = (C ((-1 : ℝ) ^ (j + 1) * (derivative^[2 * j + 1] R).eval 1)
    * X ^ (d - 2 * j - 1)).eval z := fun j =>
    (by simp only [eval_mul, eval_C, eval_pow, eval_X]; ring); simp_rw [hterm]; rcases
    Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have h0 : derivative^[2 * k + 1] R = 0 := iterate_derivative_eq_zero (by omega); rw [show 2 * k
      / 2 + 1 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, sum_range_succ _ k, h0,
      eval_zero]; simp
  · rw [show (2 * k + 1) / 2 + 1 = k + 1 by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
/-- **Section 3, Eq. (18)**: Definite integral of $\sin(zt) R(t)$. -/
theorem pow_mul_integral_sin_mul_poly (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (z : ℝ) : z ^ (d +
    1) * (∫ t in (0 : ℝ)..1, sin (z * t) * R.eval t) = (sinIntPolyA R d).eval z - (sinIntPolyB R
    d).eval z * cos z - (sinIntPolyC R d).eval z * sin z := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t _
    => hasDerivAt_sinIntAntideriv R d hd z t) ((Continuous.continuousOn
    (by fun_prop)).intervalIntegrable); simp only [mul_assoc, intervalIntegral.integral_const_mul]
    at hftc; have h0 : sinIntAntideriv R d z 0 = -(sinIntPolyA R d).eval z :=
    (by rw [sinIntAntideriv, sinIntPolyA_def, eval_sum, ← sum_neg_distrib]; refine sum_congr rfl fun
          j _ => ?_; simp only [mul_zero, cos_zero, sin_zero, eval_mul, eval_C, eval_pow, eval_X,
          pow_succ (-1 : ℝ)]; ring); have h1 : sinIntAntideriv R d z 1 = -(sinIntPolyB R d).eval z *
    cos z - (sinIntPolyC R d).eval z * sin z :=
    (by rw [sinIntAntideriv, sinIntPolyB_def, eval_sum, ← sum_polyC_eval R d hd z, neg_mul, sum_mul,
          sum_mul, ← sum_neg_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_; simp
          only [mul_one, eval_mul, eval_C, eval_pow, eval_X, pow_succ (-1 : ℝ)]; ring); rw [hftc,
    h1, h0]; ring
/-- Cosine integral companion for polynomials $R$ whose odd derivatives vanish at $0$. -/
theorem pow_mul_integral_cos_mul_even_poly (R : ℝ[X]) (d : ℕ) (hd : R.natDegree ≤ d) (hodd : ∀ j,
    (derivative^[2 * j + 1] R).eval 0 = 0) (z : ℝ) : z ^ (d + 1) * (∫ t in (0 : ℝ)..1, cos (z * t) *
    R.eval t) = (sinIntPolyB R d).eval z * sin z - (sinIntPolyC R d).eval z * cos z := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t _
    => hasDeriv_cosInt R d hd z t) ((Continuous.continuousOn (by fun_prop)).intervalIntegrable);
    simp only [mul_assoc, intervalIntegral.integral_const_mul] at hftc; have h0 : cosIntAntideriv R
    d z 0 = 0 := (by rw [cosIntAntideriv]; refine sum_eq_zero fun j _ => ?_; rw [hodd j]; simp);
    have h1 : cosIntAntideriv R d z 1 = (sinIntPolyB R d).eval z * sin z - (sinIntPolyC R d).eval z
    * cos z :=
    (by rw [cosIntAntideriv, sinIntPolyB_def, eval_sum, ← sum_polyC_eval R d hd z, sum_mul, sum_mul,
          ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_; simp only [mul_one, eval_mul,
          eval_C, eval_pow, eval_X, pow_succ (-1 : ℝ)]; ring); rw [hftc, h1, h0, sub_zero]
/-- Degree bound `(hypergeomKernelPoly m n).natDegree ≤ m + n`. -/
theorem natDegree_hypergeomKernelPoly_le (m n : ℕ) : (hypergeomKernelPoly m n).natDegree ≤ m + n :=
    by
  rw [hypergeomKernelPoly_def]; refine (natDegree_sum_le _ _).trans ?_; rw [fold_max_le]; refine
    ⟨Nat.zero_le _, fun k hk => ?_⟩; have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk); have
    h1X : (1 - X : ℝ[X]).natDegree ≤ 1 :=
    (by rw [sub_eq_add_neg]; refine (natDegree_add_le 1 (-X)).trans ?_; simp); exact
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ((Nat.mul_le_mul_left (m + k) h1X).trans
    (by omega)))
/-- Degree bound `(normKernelPoly m n).natDegree ≤ m + n`. -/
theorem natDegree_normKernelPoly_le (m n : ℕ) : (normKernelPoly m n).natDegree ≤ m + n := by
  rw [normKernelPoly_def]; exact (natDegree_C_mul_le _ _).trans (natDegree_hypergeomKernelPoly_le m
    n)

end Papers.arxiv_2406_19359
end
