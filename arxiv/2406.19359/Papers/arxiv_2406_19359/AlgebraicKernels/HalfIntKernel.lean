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
public import Papers.arxiv_2406_19359.Defs

import Papers.arxiv_2406_19359.AlgebraicKernels.HalfIntProd
import Papers.arxiv_2406_19359.AlgebraicKernels.TrigHelpers
import Papers.arxiv_2406_19359.IntegralZeros
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-! # Half-Integer Algebraic Kernel Reduction (Section 3.2)
Helper module for `Papers.arxiv_2406_19359.AlgebraicKernels`, formalizing Eq. (17)
from Federico Zullo, *Lommel functions, Padé approximants and hypergeometric functions*
(`arXiv:2406.19359v1`). -/

public section
noncomputable section
open scoped Nat Real Topology Interval
open MeasureTheory Finset Polynomial Hypergeometric Real
namespace Papers.arxiv_2406_19359

private lemma eval_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) : (∑ i ∈ s, f i).eval x = ∑
    i ∈ s, (f i).eval x := by rw [← coe_evalRingHom, map_sum]
/-- Evaluation of `hypergeomKernelPoly m n` as $(1 - t)^m {}_2F_1(-n, n+1; m+1; (1-t)/2)$. -/
theorem hypergeomKernelPoly_eval (m n : ℕ) (t : ℝ) : (hypergeomKernelPoly m n).eval t = (1 - t) ^ m
    * ₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) ((m : ℝ) + 1) ((1 - t) / 2) := by
  rw [hypergeomKernelPoly_def, eval_sum, ordinaryHypergeometric_neg_natCast_eq_sum_ascPochhammer,
    mul_sum]; refine sum_congr rfl fun k _ => ?_; simp only [eval_mul, eval_C, eval_pow, eval_sub,
    eval_one, eval_X, pow_add, div_pow]; ring
/-- Non-vanishing of `(hypergeomKernelPoly m n).eval 0` whenever $n \ne m + 2j + 1$ for all
$j \in \mathbb{N}$. -/
theorem hypergeomKernelPoly_eval_zero_ne_zero (m n : ℕ)
    (hmn : ∀ j : ℕ, m + 2 * j + 1 ≠ n) :
    (hypergeomKernelPoly m n).eval 0 ≠ 0 := by
  rw [hypergeomKernelPoly_eval, sub_zero, one_pow, one_mul,
    show -(n : ℝ) = 1 / 2 - ((n : ℝ) + 1 / 2) by ring,
    show (n : ℝ) + 1 = 1 / 2 + ((n : ℝ) + 1 / 2) by ring,
    ordinaryHypergeometric_symm,
    show (m : ℝ) + 1 = ((m : ℝ) + 1 / 2) + 1 / 2 by ring]
  refine ordinaryHypergeometric_eval_half_ne_zero
    (fun k => by linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k])
    (fun j hsq => ?_)
  have hpos1 : 0 < (m : ℝ) + 1 / 2 + 2 * (j : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
  have hpos2 : 0 < (n : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq : (m : ℝ) + 1 / 2 + 2 * (j : ℝ) + 1 = (n : ℝ) + 1 / 2 := by nlinarith
  have hnat : ((m + 2 * j + 1 : ℕ) : ℝ) = (n : ℝ) := by push_cast; linarith
  exact hmn j (Nat.cast_injective hnat)
/-- `(normKernelPoly m n).eval t = lommelKernel (m + 1 / 2) (n + 1 / 2) t` for non-resonant
$n \ne m + 2j + 1$. -/
theorem normKernelPoly_eval_eq_lommelKernel (m n : ℕ) (hmn : ∀ j : ℕ, m + 2 * j + 1 ≠ n)
    (t : ℝ) :
    (normKernelPoly m n).eval t = lommelKernel ((m : ℝ) + 1 / 2) ((n : ℝ) + 1 / 2) t := by
  have h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0 := hypergeomKernelPoly_eval_zero_ne_zero m n hmn
  have hF0 : ₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) ((m : ℝ) + 1) (1 / 2 : ℝ) ≠ 0 := by
    simpa [hypergeomKernelPoly_eval] using h0
  apply mul_right_cancel₀ h0
  rw [normKernelPoly_eval, div_mul_cancel₀ _ h0, hypergeomKernelPoly_eval,
    lommelKernel_add_half_right, show (m : ℝ) + 1 / 2 - 1 / 2 = (m : ℝ) by ring,
    show (m : ℝ) + 1 / 2 + 1 / 2 = (m : ℝ) + 1 by ring, rpow_natCast, mul_assoc]
  congr 1
  rw [hypergeomKernelPoly_eval, sub_zero, one_pow, one_mul, div_mul_cancel₀ _ hF0]
private lemma sinIntPolyA_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) :
    sinIntPolyA (C a * P) d = C a * sinIntPolyA P d := by
  simp only [sinIntPolyA_def, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  simp only [← mul_assoc, ← C_mul]
  congr 2; ring
private lemma sinIntPolyB_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) :
    sinIntPolyB (C a * P) d = C a * sinIntPolyB P d := by
  simp only [sinIntPolyB_def, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  simp only [← mul_assoc, ← C_mul]
  congr 2; ring
private lemma sinIntPolyC_C_mul (a : ℝ) (P : ℝ[X]) (d : ℕ) :
    sinIntPolyC (C a * P) d = C a * sinIntPolyC P d := by
  simp only [sinIntPolyC_def, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  simp only [← mul_assoc, ← C_mul]
  congr 2; ring
/-- **Section 3, Eq. (17)**: Half-integer algebraic kernel integral formula for
non-resonant $n \ne m + 2j + 1$ and $z > 0$. -/
theorem integral_sin_normKernelPoly_eq_polyABC (m n : ℕ) (hmn : ∀ j : ℕ, m + 2 * j + 1 ≠ n)
    {z : ℝ} (hz : 0 < z) :
    z ^ ((m : ℝ) + 1 / 2) * (∫ t in (0 : ℝ)..1, sin (z * t) * (normKernelPoly m n).eval t) =
      ((polyA m n).eval z - (polyB m n).eval z * cos z - (polyC m n).eval z * sin z) /
        z ^ ((n : ℝ) + 1 / 2) := by
  set c : ℝ := (hypergeomKernelPoly m n).eval 0
  have hc : c ≠ 0 := hypergeomKernelPoly_eval_zero_ne_zero m n hmn
  have hscale : C c * normKernelPoly m n = hypergeomKernelPoly m n := by
    rw [normKernelPoly_def, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
  have hpow : z ^ (m + n + 1) = z ^ ((m : ℝ) + 1 / 2) * z ^ ((n : ℝ) + 1 / 2) := by
    rw [← rpow_add hz, ← rpow_natCast z (m + n + 1)]; congr 1; push_cast; ring
  have hzn : z ^ ((n : ℝ) + 1 / 2) ≠ 0 := (rpow_pos_of_pos hz _).ne'
  rw [eq_div_iff hzn, mul_right_comm, ← hpow]
  apply mul_left_cancel₀ hc
  have hLHS :
      c * (z ^ (m + n + 1) * ∫ t in (0 : ℝ)..1, sin (z * t) * (normKernelPoly m n).eval t) =
        z ^ (m + n + 1) * ∫ t in (0 : ℝ)..1, sin (z * t) * (hypergeomKernelPoly m n).eval t := by
    rw [mul_left_comm, ← intervalIntegral.integral_const_mul (r := c)
      (f := fun t : ℝ => sin (z * t) * (normKernelPoly m n).eval t)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hceval : c * (normKernelPoly m n).eval t = (hypergeomKernelPoly m n).eval t := by
      rw [← hscale, eval_mul, eval_C]
    rw [mul_left_comm, hceval]
  have hRHS :
      c * ((polyA m n).eval z - (polyB m n).eval z * cos z - (polyC m n).eval z * sin z) =
        (sinIntPolyA (hypergeomKernelPoly m n) (m + n)).eval z -
          (sinIntPolyB (hypergeomKernelPoly m n) (m + n)).eval z * cos z -
          (sinIntPolyC (hypergeomKernelPoly m n) (m + n)).eval z * sin z := by
    rw [polyA_def, polyB_def, polyC_def, ← hscale, sinIntPolyA_C_mul, sinIntPolyB_C_mul,
      sinIntPolyC_C_mul]
    simp only [eval_mul, eval_C]
    ring
  rw [hLHS, hRHS]
  exact pow_mul_integral_sin_mul_poly (hypergeomKernelPoly m n) (m + n)
    (natDegree_hypergeomKernelPoly_le m n) z
/-- **Section 3, Eq. (17)**: Half-integer Lommel function identity in terms of the
polynomials $A_{m,n}(z)$, $B_{m,n}(z)$, and $C_{m,n}(z)$ for $n \ne m + 2j + 1$ and $z > 0$. -/
theorem lommelS_half_int_eq_polyABC (m n : ℕ) (hmn : ∀ j : ℕ, m + 2 * j + 1 ≠ n)
    {z : ℝ} (hz : 0 < z) :
    lommelS ((2 * (m : ℝ) + 1) / 2) ((2 * (n : ℝ) + 1) / 2) z =
      ((polyA m n).eval z - (polyB m n).eval z * cos z - (polyC m n).eval z * sin z) /
        z ^ ((n : ℝ) + 1 / 2) := by
  rw [show (2 * (m : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by ring,
    show (2 * (n : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 by ring]
  have hμ : -1 / 2 < (m : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hμν : ∀ j : ℕ, ((m : ℝ) + 1 / 2 + 2 * (j : ℝ) + 1) ^ 2 ≠ ((n : ℝ) + 1 / 2) ^ 2 := by
    intro j hsq
    have hpos1 : 0 < (m : ℝ) + 1 / 2 + 2 * (j : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
    have hpos2 : 0 < (n : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have heq : (m : ℝ) + 1 / 2 + 2 * (j : ℝ) + 1 = (n : ℝ) + 1 / 2 := by nlinarith
    have hnat : ((m + 2 * j + 1 : ℕ) : ℝ) = (n : ℝ) := by push_cast; linarith
    exact hmn j (Nat.cast_injective hnat)
  rw [lommelS_eq_integral_lommelKernel hμ hμν hz,
    ← integral_sin_normKernelPoly_eq_polyABC m n hmn hz]
  congr 1; refine intervalIntegral.integral_congr fun t _ => ?_
  rw [normKernelPoly_eval_eq_lommelKernel m n hmn]

end Papers.arxiv_2406_19359
end
