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
import Papers.arxiv_2406_19359.AlgebraicKernels.HalfIntKernel
import Papers.arxiv_2406_19359.AlgebraicKernels.TrigHelpers
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-! # Two-Step Difference Equations in $m$ (Section 3.3)
Helper module for `Papers.arxiv_2406_19359.AlgebraicKernels`, formalizing Section 3.3
(Eqs. (19)–(23) and (34)) of Federico Zullo, *Lommel functions, Padé approximants and
hypergeometric functions* (`arXiv:2406.19359v1`). -/

public section
noncomputable section
open scoped Nat Real Topology Interval
open Finset Polynomial Hypergeometric Real
namespace Papers.arxiv_2406_19359

private lemma poch_succ_left (n : ℕ) (a : ℝ) : (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer
    ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := (by simp); rw
    [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
private lemma poch_add_one (k : ℕ) {a : ℝ} (ha : a ≠ 0) : (ascPochhammer ℝ k).eval (a + 1) = (a +
    ↑k) / a * (ascPochhammer ℝ k).eval a := by
  rw [div_mul_eq_mul_div, eq_div_iff ha, mul_comm, ← poch_succ_left, ascPochhammer_succ_eval,
    mul_comm]
/-! ## Section 3.3: Two-step difference equations in $m$ (Eqs. (19)–(23) & (34)) -/
private lemma deriv_sub_X_pow (k : ℕ) : derivative ((1 - X : ℝ[X]) ^ (k + 1)) = -C ((k + 1 : ℕ) : ℝ)
    * (1 - X) ^ k := by
  rw [derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X, zero_sub];
    ring
/-- First derivative shift on `hypergeomKernelPoly`. -/
theorem derivative_hypergeomKernelPoly_succ (m n : ℕ) : derivative (hypergeomKernelPoly (m + 1) n) =
    -C ((m : ℝ) + 1) * hypergeomKernelPoly m n := by
  rw [hypergeomKernelPoly_def, hypergeomKernelPoly_def, derivative_sum, mul_sum]; refine sum_congr
    rfl fun k _ => ?_; rw [derivative_C_mul, show m + 1 + k = (m + k) + 1 by omega, deriv_sub_X_pow
    (m + k), ← mul_assoc, ← C_neg, ← C_mul, ← mul_assoc, ← C_neg, ← C_mul]; congr 2; have hm1 : (m :
    ℝ) + 1 ≠ 0 := (by positivity); have hmk : (m : ℝ) + 1 + (k : ℝ) ≠ 0 := (by positivity); rw [show
    ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring, poch_add_one k hm1]; push_cast;
    field_simp; ring
/-- Second derivative shift on `hypergeomKernelPoly`. -/
theorem derivative_two_hypergeomKernelPoly (m n : ℕ) : derivative^[2] (hypergeomKernelPoly (m + 2)
    n) = C (((m : ℝ) + 2) * ((m : ℝ) + 1)) * hypergeomKernelPoly m n := by
  rw [Function.iterate_succ_apply', Function.iterate_one, show m + 2 = (m + 1) + 1 by omega,
    derivative_hypergeomKernelPoly_succ (m + 1) n, ← C_neg, derivative_C_mul,
    derivative_hypergeomKernelPoly_succ m n, ← mul_assoc, ← C_neg, ← C_mul]; congr 2; push_cast;
    ring
private lemma hyp_half_add_two (n : ℕ) {c : ℝ} (hc : ∀ k ≤ n + 2, c + (k : ℝ) ≠ 0) : ((c + 1 + (n :
    ℝ)) * (c - (n : ℝ))) * ₂F₁ (-(n : ℝ)) ((n : ℝ) + 1) (c + 2) (1 / 2 : ℝ) = (c + 1) * c * ₂F₁ (-(n
    : ℝ)) ((n : ℝ) + 1) c (1 / 2 : ℝ) := by
  induction n generalizing c with
  | zero =>
    rw [ordinaryHypergeometric_neg_natCast_eq_sum 0, ordinaryHypergeometric_neg_natCast_eq_sum 0];
      simp [ordinaryHypergeometricCoefficient]
  | succ n ih =>
    have hc_base : ∀ k ≤ n + 1, c + (k : ℝ) ≠ 0 := fun k hk => hc k (by omega); have hc_shift2 : ∀ k
      ≤ n + 1, (c + 2) + (k : ℝ) ≠ 0 := fun k hk =>
      (by have h := hc (k + 2) (by omega); intro h0; apply h; push_cast; linarith); have hc_shift1 :
      ∀ k ≤ n + 2, (c + 1) + (k : ℝ) ≠ 0 := fun k hk =>
      (by have h := hc (k + 1) (by omega); intro h0; apply h; push_cast; linarith); have h1 :=
      ordinaryHypergeometric_neg_natCast_half_step n hc_shift2; have h2 :=
      ordinaryHypergeometric_neg_natCast_half_step n hc_base; have h3 := ih hc_shift1; rw [show c +
      2 + 1 = c + 1 + 2 by ring] at h1; have hc2 : c + 2 ≠ 0 :=
      (by have h := hc 2 (by omega); push_cast at h; exact h); apply mul_left_cancel₀ hc2; push_cast
      at h1 h2 h3 ⊢; linear_combination ((c + 2 + (n : ℝ)) * (c - (n : ℝ) - 1)) * h1 + (c - (n : ℝ)
      - 1) * h3 - ((c + 2) * (c + 1)) * h2
private lemma hypPoly_zero_add_two (m n : ℕ) : (((m : ℝ) + (n : ℝ) + 2) * ((m : ℝ) + 1 - (n : ℝ))) *
    (hypergeomKernelPoly (m + 2) n).eval 0 = (((m : ℝ) + 2) * ((m : ℝ) + 1)) * (hypergeomKernelPoly
    m n).eval 0 := by
  rw [hypergeomKernelPoly_eval, hypergeomKernelPoly_eval, sub_zero, one_pow, one_pow, one_mul,
    one_mul, show ((m + 2 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 2 by push_cast; ring, show (m : ℝ) + (n :
    ℝ) + 2 = ((m : ℝ) + 1) + 1 + (n : ℝ) by ring, hyp_half_add_two n (c := (m : ℝ) + 1) (fun k _ =>
    by positivity), show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
/-- Second derivative identity for the normalized polynomial kernel `normKernelPoly`. -/
theorem derivative_two_normKernelPoly (m n : ℕ) (h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0) (h2 :
    (hypergeomKernelPoly (m + 2) n).eval 0 ≠ 0) : derivative^[2] (normKernelPoly (m + 2) n) = C (((m
    : ℝ) + (n : ℝ) + 2) * ((m : ℝ) + 1 - (n : ℝ))) * normKernelPoly m n := by
  have hd2 := derivative_two_hypergeomKernelPoly m n; rw [Function.iterate_succ_apply' derivative 1,
    Function.iterate_one] at hd2; rw [normKernelPoly_def, normKernelPoly_def,
    Function.iterate_succ_apply' derivative 1, Function.iterate_one, derivative_C_mul,
    derivative_C_mul, hd2, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; congr 2; have hrel :=
    hypPoly_zero_add_two m n; rw [← div_eq_inv_mul, ← div_eq_mul_inv, div_eq_div_iff h2 h0];
    linear_combination -hrel
private lemma normPoly_zero (m n : ℕ) (h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0) : (normKernelPoly
    m n).eval 0 = 1 := by rw [normKernelPoly_eval, div_self h0]
private lemma hypPoly_one (m n : ℕ) : (hypergeomKernelPoly (m + 1) n).eval 1 = 0 := by
  rw [hypergeomKernelPoly_eval, sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul]
private lemma normPoly_one (m n : ℕ) : (normKernelPoly (m + 1) n).eval 1 = 0 := by
  rw [normKernelPoly_eval, hypPoly_one, zero_div]
private lemma deriv_normPoly_one (m n : ℕ) : (derivative (normKernelPoly (m + 2) n)).eval 1 = 0 :=
    by
  rw [normKernelPoly_def, derivative_C_mul, show m + 2 = (m + 1) + 1 by omega,
    derivative_hypergeomKernelPoly_succ (m + 1) n, eval_mul, eval_mul, hypPoly_one, mul_zero,
    mul_zero]
private lemma iter_deriv_C_mul (d : ℕ) (c : ℝ) (P : ℝ[X]) : derivative^[d] (C c * P) = C c *
    derivative^[d] P := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
    derivative_C_mul]
private lemma iter_deriv_add_two (m n d : ℕ) (h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0) (h2 :
    (hypergeomKernelPoly (m + 2) n).eval 0 ≠ 0) : derivative^[d + 2] (normKernelPoly (m + 2) n) = C
    (((m : ℝ) + (n : ℝ) + 2) * ((m : ℝ) + 1 - (n : ℝ))) * derivative^[d] (normKernelPoly m n) := by
  rw [Function.iterate_add_apply, derivative_two_normKernelPoly m n h0 h2, iter_deriv_C_mul]
private lemma add_two_term (m n d e r : ℕ) (x : ℝ) (h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0) (h2 :
    (hypergeomKernelPoly (m + 2) n).eval 0 ≠ 0) : C ((-1 : ℝ) ^ (r + 1) * (derivative^[d + 2]
    (normKernelPoly (m + 2) n)).eval x) * X ^ e + C (((m : ℝ) + (n : ℝ) + 2) * ((m : ℝ) + 1 - (n :
    ℝ))) * (C ((-1 : ℝ) ^ r * (derivative^[d] (normKernelPoly m n)).eval x) * X ^ e) = 0 := by
  rw [iter_deriv_add_two m n d h0 h2, eval_mul, eval_C, pow_succ (-1 : ℝ) r, ← mul_assoc (C _), ←
    C_mul, ← add_mul, ← C_add]; convert zero_mul (X ^ e) using 2; rw [← C_0]; congr 1; ring
/-- **Section 3, Eq. (19a)**: Two-step difference equation in $m$ for $A_{m,n}(z)$. -/
theorem polyA_add_two (m n : ℕ) (h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0) (h2 :
    (hypergeomKernelPoly (m + 2) n).eval 0 ≠ 0) : polyA (m + 2) n + C (((m : ℝ) + (n : ℝ) + 2) * ((m
    : ℝ) + 1 - (n : ℝ))) * polyA m n = X ^ (m + n + 2) := by
  rw [polyA_def, polyA_def, sinIntPolyA_def, sinIntPolyA_def, show m + 2 + n = m + n + 2 by omega,
    show (m + n + 2) / 2 + 1 = ((m + n) / 2 + 1) + 1 by omega, sum_range_succ', mul_sum]; have htop
    : C ((-1 : ℝ) ^ 0 * (derivative^[2 * 0] (normKernelPoly (m + 2) n)).eval 0) * X ^ (m + n + 2 - 2
    * 0) = X ^ (m + n + 2) := (by simp [normPoly_zero (m + 2) n h2]); rw [htop, add_comm _ (X ^ (m +
    n + 2)), add_assoc, add_eq_left, ← sum_add_distrib]; refine sum_eq_zero fun k _ => ?_; rw [show
    2 * (k + 1) = 2 * k + 2 by omega, show m + n + 2 - (2 * k + 2) = m + n - 2 * k by omega]; exact
    add_two_term m n (2 * k) (m + n - 2 * k) k 0 h0 h2
/-- **Section 3, Eq. (19b)**: Two-step difference equation in $m$ for $B_{m,n}(z)$. -/
theorem polyB_add_two (m n : ℕ) (h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0) (h2 :
    (hypergeomKernelPoly (m + 2) n).eval 0 ≠ 0) : polyB (m + 2) n + C (((m : ℝ) + (n : ℝ) + 2) * ((m
    : ℝ) + 1 - (n : ℝ))) * polyB m n = 0 := by
  rw [polyB_def, polyB_def, sinIntPolyB_def, sinIntPolyB_def, show m + 2 + n = m + n + 2 by omega,
    show (m + n + 2) / 2 + 1 = ((m + n) / 2 + 1) + 1 by omega, sum_range_succ', mul_sum]; have htop
    : C ((-1 : ℝ) ^ 0 * (derivative^[2 * 0] (normKernelPoly (m + 2) n)).eval 1) * X ^ (m + n + 2 - 2
    * 0) = 0 :=
    (by rw [mul_zero, Function.iterate_zero_apply, show m + 2 = (m + 1) + 1 by omega, normPoly_one];
          simp); rw [htop, add_zero, ← sum_add_distrib]; refine sum_eq_zero fun k _ => ?_; rw [show
    2 * (k + 1) = 2 * k + 2 by omega, show m + n + 2 - (2 * k + 2) = m + n - 2 * k by omega]; exact
    add_two_term m n (2 * k) (m + n - 2 * k) k 1 h0 h2
/-- **Section 3, Eq. (19c)**: Two-step difference equation in $m$ for $C_{m,n}(z)$. -/
theorem polyC_add_two (m n : ℕ) (h0 : (hypergeomKernelPoly m n).eval 0 ≠ 0) (h2 :
    (hypergeomKernelPoly (m + 2) n).eval 0 ≠ 0) : polyC (m + 2) n + C (((m : ℝ) + (n : ℝ) + 2) * ((m
    : ℝ) + 1 - (n : ℝ))) * polyC m n = 0 := by
  rw [polyC_def, polyC_def, sinIntPolyC_def, sinIntPolyC_def, show m + 2 + n = m + n + 2 by omega,
    show (m + n + 2 + 1) / 2 = (m + n + 1) / 2 + 1 by omega, sum_range_succ', mul_sum]; have htop :
    C ((-1 : ℝ) ^ (0 + 1) * (derivative^[2 * 0 + 1] (normKernelPoly (m + 2) n)).eval 1) * X ^ (m + n
    + 2 - 2 * 0 - 1) = 0 := (by simp [deriv_normPoly_one]); rw [htop, add_zero, ← sum_add_distrib];
    refine sum_eq_zero fun k _ => ?_; rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, show m +
    n + 2 - 2 * (k + 1) - 1 = m + n - 2 * k - 1 by omega]; exact add_two_term m n (2 * k + 1) (m + n
    - 2 * k - 1) (k + 1) 1 h0 h2
private lemma gamma_step (a b : ℝ) (j : ℕ) (ha : a + (j : ℝ) ≠ 0) (hb : b + (j : ℝ) ≠ 0) : (-1 : ℝ)
    ^ (j + 1) * (4 : ℝ) ^ (j + 1) * Gamma (a + ((j + 1 : ℕ) : ℝ)) * Gamma (b + ((j + 1 : ℕ) : ℝ)) /
    (Gamma a * Gamma b) = (-4 * (a + (j : ℝ)) * (b + (j : ℝ))) * ((-1 : ℝ) ^ j * (4 : ℝ) ^ j * Gamma
    (a + (j : ℝ)) * Gamma (b + (j : ℝ)) / (Gamma a * Gamma b)) := by
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc a, ← add_assoc b, Gamma_add_one ha, Gamma_add_one hb,
    pow_succ (-1 : ℝ), pow_succ (4 : ℝ)]; ring
private lemma hom_rec (P : ℕ → ℝ[X]) (a b : ℝ) (m : ℕ) (hG : Gamma a * Gamma b ≠ 0) (hab : ∀ j < m,
    a + (j : ℝ) ≠ 0 ∧ b + (j : ℝ) ≠ 0) (hrec : ∀ j < m, P (j + 1) + C (4 * (a + (j : ℝ)) * (b + (j :
    ℝ))) * P j = 0) : P m = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma (a + (m : ℝ)) * Gamma (b + (m :
    ℝ)) / (Gamma a * Gamma b)) * P 0 := by
  induction m with
  | zero => simp [div_self hG]
  | succ m ih =>
    have hstep := eq_neg_of_add_eq_zero_left (hrec m (Nat.lt_succ_self m)); obtain ⟨ham, hbm⟩ := hab
      m (Nat.lt_succ_self m); rw [hstep, ih (fun j hj => hab j (Nat.lt_succ_of_lt hj)) (fun j hj =>
      hrec j (Nat.lt_succ_of_lt hj)), gamma_step a b m ham hbm, ← mul_assoc, ← C_mul, ← neg_mul, ←
      C_neg]; congr 2; ring
private lemma half_add (a b : ℝ) (m : ℕ) : (a + b) / 2 + (m : ℝ) = (2 * (m : ℝ) + a + b) / 2 := by
    ring
private lemma half_sub (a b : ℝ) (m : ℕ) : (a - b) / 2 + (m : ℝ) = (2 * (m : ℝ) - b + a) / 2 := by
    ring
/-- **Section 3, Eq. (20a)**: Closed form for $B_{2m,n}(z)$ in terms of $B_{0,n}(z)$. -/
theorem polyB_two_mul (m n : ℕ) (h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j) n).eval 0 ≠ 0) (hG :
    Gamma (((n : ℝ) + 2) / 2) * Gamma ((1 - (n : ℝ)) / 2) ≠ 0) (hbn : ∀ j < m, (1 - (n : ℝ)) / 2 +
    (j : ℝ) ≠ 0) : polyB (2 * m) n = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + (n : ℝ) +
    2) / 2) * Gamma ((2 * (m : ℝ) - (n : ℝ) + 1) / 2) / (Gamma (((n : ℝ) + 2) / 2) * Gamma ((1 - (n
    : ℝ)) / 2))) * polyB 0 n := by
  have h := hom_rec (fun j => polyB (2 * j) n) (((n : ℝ) + 2) / 2) ((1 - (n : ℝ)) / 2) m hG (fun j
    hj => ⟨by positivity, hbn j hj⟩) fun j hj =>
    (by have hrec := polyB_add_two (2 * j) n (h0 j hj.le) (h0 (j + 1) hj); rw [show 2 * (j + 1) = 2
          * j + 2 by omega]; convert hrec using 3; push_cast; ring_nf); simpa only [half_add,
    half_sub] using h
/-- **Section 3, Eq. (20b)**: Closed form for $B_{2m+1,n}(z)$ in terms of $B_{1,n}(z)$. -/
theorem polyB_two_mul_add_one (m n : ℕ) (h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j + 1) n).eval 0 ≠
    0) (hG : Gamma (((n : ℝ) + 3) / 2) * Gamma ((2 - (n : ℝ)) / 2) ≠ 0) (hbn : ∀ j < m, (2 - (n :
    ℝ)) / 2 + (j : ℝ) ≠ 0) : polyB (2 * m + 1) n = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m :
    ℝ) + (n : ℝ) + 3) / 2) * Gamma ((2 * (m : ℝ) - (n : ℝ) + 2) / 2) / (Gamma (((n : ℝ) + 3) / 2) *
    Gamma ((2 - (n : ℝ)) / 2))) * polyB 1 n := by
  have h := hom_rec (fun j => polyB (2 * j + 1) n) (((n : ℝ) + 3) / 2) ((2 - (n : ℝ)) / 2) m hG (fun
    j hj => ⟨by positivity, hbn j hj⟩) fun j hj =>
    (by have hrec := polyB_add_two (2 * j + 1) n (h0 j hj.le)
          (by simpa [Nat.mul_add] using h0 (j + 1) hj); rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2
          by omega]; convert hrec using 3; push_cast; ring_nf); simpa only [half_add, half_sub]
    using h
/-- **Section 3, Eq. (20c)**: Closed form for $C_{2m,n}(z)$ in terms of $C_{0,n}(z)$. -/
theorem polyC_two_mul (m n : ℕ) (h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j) n).eval 0 ≠ 0) (hG :
    Gamma (((n : ℝ) + 2) / 2) * Gamma ((1 - (n : ℝ)) / 2) ≠ 0) (hbn : ∀ j < m, (1 - (n : ℝ)) / 2 +
    (j : ℝ) ≠ 0) : polyC (2 * m) n = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + (n : ℝ) +
    2) / 2) * Gamma ((2 * (m : ℝ) - (n : ℝ) + 1) / 2) / (Gamma (((n : ℝ) + 2) / 2) * Gamma ((1 - (n
    : ℝ)) / 2))) * polyC 0 n := by
  have h := hom_rec (fun j => polyC (2 * j) n) (((n : ℝ) + 2) / 2) ((1 - (n : ℝ)) / 2) m hG (fun j
    hj => ⟨by positivity, hbn j hj⟩) fun j hj =>
    (by have hrec := polyC_add_two (2 * j) n (h0 j hj.le) (h0 (j + 1) hj); rw [show 2 * (j + 1) = 2
          * j + 2 by omega]; convert hrec using 3; push_cast; ring_nf); simpa only [half_add,
    half_sub] using h
/-- **Section 3, Eq. (20d)**: Closed form for $C_{2m+1,n}(z)$ in terms of $C_{1,n}(z)$. -/
theorem polyC_two_mul_add_one (m n : ℕ) (h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j + 1) n).eval 0 ≠
    0) (hG : Gamma (((n : ℝ) + 3) / 2) * Gamma ((2 - (n : ℝ)) / 2) ≠ 0) (hbn : ∀ j < m, (2 - (n :
    ℝ)) / 2 + (j : ℝ) ≠ 0) : polyC (2 * m + 1) n = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m :
    ℝ) + (n : ℝ) + 3) / 2) * Gamma ((2 * (m : ℝ) - (n : ℝ) + 2) / 2) / (Gamma (((n : ℝ) + 3) / 2) *
    Gamma ((2 - (n : ℝ)) / 2))) * polyC 1 n := by
  have h := hom_rec (fun j => polyC (2 * j + 1) n) (((n : ℝ) + 3) / 2) ((2 - (n : ℝ)) / 2) m hG (fun
    j hj => ⟨by positivity, hbn j hj⟩) fun j hj =>
    (by have hrec := polyC_add_two (2 * j + 1) n (h0 j hj.le)
          (by simpa [Nat.mul_add] using h0 (j + 1) hj); rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2
          by omega]; convert hrec using 3; push_cast; ring_nf); simpa only [half_add, half_sub]
    using h
private lemma inhom_rec (P : ℕ → ℝ[X]) (a b : ℝ) (d m : ℕ) (hG : Gamma a * Gamma b ≠ 0) (hab : ∀ j <
    m, a + (j : ℝ) ≠ 0 ∧ b + (j : ℝ) ≠ 0 ∧ Gamma (a + ((j + 1 : ℕ) : ℝ)) * Gamma (b + ((j + 1 : ℕ) :
    ℝ)) ≠ 0) (hrec : ∀ j < m, P (j + 1) + C (4 * (a + (j : ℝ)) * (b + (j : ℝ))) * P j = X ^ (2 * j +
    d)) : P m = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma (a + (m : ℝ)) * Gamma (b + (m : ℝ)) / (Gamma a
    * Gamma b)) * P 0 + C ((-1 : ℝ) ^ (m + 1) * (4 : ℝ) ^ m * Gamma (a + (m : ℝ)) * Gamma (b + (m :
    ℝ)) / 4) * (X ^ d * ∑ j ∈ range m, C ((-1 : ℝ) ^ j / ((4 : ℝ) ^ j * Gamma (a + ((j + 1 : ℕ) :
    ℝ)) * Gamma (b + ((j + 1 : ℕ) : ℝ)))) * X ^ (2 * j)) := by
  induction m with
  | zero => simp [div_self hG]
  | succ m ih =>
    have hstep := eq_sub_of_add_eq (hrec m (Nat.lt_succ_self m)); obtain ⟨ham, hbm, hGm⟩ := hab m
      (Nat.lt_succ_self m); rw [hstep, ih (fun j hj => hab j (Nat.lt_succ_of_lt hj)) (fun j hj =>
      hrec j (Nat.lt_succ_of_lt hj)), sum_range_succ _ m, gamma_step a b m ham hbm]; have h4 : (4 :
      ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num); set Ga1 := Gamma (a + ((m + 1 : ℕ) : ℝ)); set Gb1
      := Gamma (b + ((m + 1 : ℕ) : ℝ)); set Ga := Gamma (a + (m : ℝ)); set Gb := Gamma (b + (m :
      ℝ)); set G0 := Gamma a * Gamma b; set S := ∑ x ∈ range m, C ((-1 : ℝ) ^ x / ((4 : ℝ) ^ x *
      Gamma (a + ((x + 1 : ℕ) : ℝ)) * Gamma (b + ((x + 1 : ℕ) : ℝ)))) * X ^ (2 * x); have h1 : ((-1
      : ℝ) ^ (m + 1 + 1) * (4 : ℝ) ^ (m + 1) * Ga1 * Gb1 / 4) * ((-1 : ℝ) ^ m / ((4 : ℝ) ^ m * Ga1 *
      Gb1)) = 1 :=
      (by have hGa1 : Ga1 ≠ 0 := left_ne_zero_of_mul hGm; have hGb1 : Gb1 ≠ 0 :=
            right_ne_zero_of_mul hGm; have hsign : (-1 : ℝ) ^ (m * 2) = 1 :=
            (by rw [pow_mul']; norm_num); rw [pow_succ (4 : ℝ) m, pow_succ (-1 : ℝ) (m + 1),
            pow_succ (-1 : ℝ) m]; field_simp [h4, hGa1, hGb1]; ring_nf; rw [hsign]); have htop : C
      ((-1 : ℝ) ^ (m + 1 + 1) * (4 : ℝ) ^ (m + 1) * Ga1 * Gb1 / 4) * (X ^ d * (C ((-1 : ℝ) ^ m / ((4
      : ℝ) ^ m * Ga1 * Gb1)) * X ^ (2 * m))) = X ^ (2 * m + d) :=
      (by rw [mul_left_comm (X ^ d), ← mul_assoc, ← C_mul, h1, C_1, one_mul, ← pow_add, add_comm]);
      have hmid : C ((-1 : ℝ) ^ (m + 1 + 1) * (4 : ℝ) ^ (m + 1) * Ga1 * Gb1 / 4) = -C (4 * (a + (m :
      ℝ)) * (b + (m : ℝ))) * C ((-1 : ℝ) ^ (m + 1) * (4 : ℝ) ^ m * Ga * Gb / 4) :=
      (by dsimp only [Ga1, Gb1, Ga, Gb]; rw [← C_neg, ← C_mul]; congr 1; rw [Nat.cast_add,
            Nat.cast_one, ← add_assoc a, ← add_assoc b, Gamma_add_one ham, Gamma_add_one hbm,
            pow_succ (-1 : ℝ) (m + 1), pow_succ (4 : ℝ) m]; ring); have hleft : C (-4 * (a + (m :
      ℝ)) * (b + (m : ℝ)) * ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Ga * Gb / G0)) = -C (4 * (a + (m : ℝ)) *
      (b + (m : ℝ))) * C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Ga * Gb / G0) :=
      (by rw [← C_neg, ← C_mul]; congr 1; ring); linear_combination -htop - (X ^ d * S) * hmid - P 0
      * hleft
/-- **Section 3, Eq. (21)**: Closed form for $A_{2m,n}(z)$ in terms of $A_{0,n}(z)$. -/
theorem polyA_two_mul (m n : ℕ) (h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j) n).eval 0 ≠ 0) (hG :
    Gamma (((n : ℝ) + 2) / 2) * Gamma ((1 - (n : ℝ)) / 2) ≠ 0) (hbn : ∀ j ≤ m, (1 - (n : ℝ)) / 2 +
    (j : ℝ) ≠ 0 ∧ Gamma (((n : ℝ) + 2) / 2 + (j : ℝ)) * Gamma ((1 - (n : ℝ)) / 2 + (j : ℝ)) ≠ 0) :
    polyA (2 * m) n = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + (n : ℝ) + 2) / 2) *
    Gamma ((2 * (m : ℝ) - (n : ℝ) + 1) / 2) / (Gamma (((n : ℝ) + 2) / 2) * Gamma ((1 - (n : ℝ)) /
    2))) * polyA 0 n + C ((-1 : ℝ) ^ (m + 1) * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + (n : ℝ) + 2) / 2)
    * Gamma ((2 * (m : ℝ) - (n : ℝ) + 1) / 2) / 4) * (X ^ (n + 2) * ∑ j ∈ range m, C ((-1 : ℝ) ^ j /
    ((4 : ℝ) ^ j * Gamma ((2 * (j : ℝ) + (n : ℝ) + 4) / 2) * Gamma ((2 * (j : ℝ) + 3 - (n : ℝ)) /
    2))) * X ^ (2 * j)) := by
  have h := inhom_rec (fun j => polyA (2 * j) n) (((n : ℝ) + 2) / 2) ((1 - (n : ℝ)) / 2) (n + 2) m
    hG (fun j hj => ⟨by positivity, (hbn j hj.le).1, (hbn (j + 1) hj).2⟩) fun j hj =>
    (by have hrec := polyA_add_two (2 * j) n (h0 j hj.le) (h0 (j + 1) hj); rw [show 2 * (j + 1) = 2
          * j + 2 by omega, show 2 * j + (n + 2) = 2 * j + n + 2 by omega]; convert hrec using 2;
          congr 2; push_cast; ring_nf); rw [h, half_add, half_sub]; congr 3; refine sum_congr rfl
    fun j _ => ?_; rw [half_add, half_sub]; congr 4 <;> { push_cast; ring_nf }
/-- **Section 3, Eq. (22)**: Closed form for $A_{2m+1,n}(z)$ in terms of $A_{1,n}(z)$. -/
theorem polyA_two_mul_add_one (m n : ℕ) (h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j + 1) n).eval 0 ≠
    0) (hG : Gamma (((n : ℝ) + 3) / 2) * Gamma ((2 - (n : ℝ)) / 2) ≠ 0) (hbn : ∀ j ≤ m, (2 - (n :
    ℝ)) / 2 + (j : ℝ) ≠ 0 ∧ Gamma (((n : ℝ) + 3) / 2 + (j : ℝ)) * Gamma ((2 - (n : ℝ)) / 2 + (j :
    ℝ)) ≠ 0) : polyA (2 * m + 1) n = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + (n : ℝ) +
    3) / 2) * Gamma ((2 * (m : ℝ) - (n : ℝ) + 2) / 2) / (Gamma (((n : ℝ) + 3) / 2) * Gamma ((2 - (n
    : ℝ)) / 2))) * polyA 1 n + C ((-1 : ℝ) ^ (m + 1) * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + (n : ℝ) +
    3) / 2) * Gamma ((2 * (m : ℝ) - (n : ℝ) + 2) / 2) / 4) * (X ^ (n + 3) * ∑ j ∈ range m, C ((-1 :
    ℝ) ^ j / ((4 : ℝ) ^ j * Gamma ((2 * (j : ℝ) + (n : ℝ) + 5) / 2) * Gamma ((2 * (j : ℝ) + 4 - (n :
    ℝ)) / 2))) * X ^ (2 * j)) := by
  have h := inhom_rec (fun j => polyA (2 * j + 1) n) (((n : ℝ) + 3) / 2) ((2 - (n : ℝ)) / 2) (n + 3)
    m hG (fun j hj => ⟨by positivity, (hbn j hj.le).1, (hbn (j + 1) hj).2⟩) fun j hj =>
    (by have hrec := polyA_add_two (2 * j + 1) n (h0 j hj.le)
          (by simpa [Nat.mul_add] using h0 (j + 1) hj); rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2
          by omega, show 2 * j + (n + 3) = 2 * j + 1 + n + 2 by omega]; convert hrec using 2; congr
          2; push_cast; ring_nf); rw [h, half_add, half_sub]; congr 3; refine sum_congr rfl fun j _
    => ?_; rw [half_add, half_sub]; congr 4 <;> { push_cast; ring_nf }
private lemma gamma_half_ne (n : ℕ) : Gamma (1 / 2 - (n : ℝ)) ≠ 0 := by
  induction n with
  | zero => rw [Nat.cast_zero, sub_zero]; exact (Gamma_pos_of_pos (by norm_num)).ne'
  | succ n ih =>
    have hne : 1 / 2 - ((n + 1 : ℕ) : ℝ) ≠ 0 :=
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]); have hstep := Gamma_add_one hne; rw
      [show 1 / 2 - ((n + 1 : ℕ) : ℝ) + 1 = 1 / 2 - (n : ℝ) by push_cast; ring] at hstep; intro h0;
      rw [h0, mul_zero] at hstep; exact ih hstep
private lemma half_odd_ne (n j : ℕ) : 1 / 2 - (n : ℝ) + (j : ℝ) ≠ 0 := fun h => by
  have h2 : ((2 * (j : ℤ) - 2 * (n : ℤ) + 1 : ℤ) : ℝ) = 0 := (by push_cast; linarith); have :=
    Int.cast_eq_zero.mp h2; omega
private lemma even_gamma_ne {m : ℕ} (n : ℕ) : Gamma (((2 * n : ℕ) + 2 : ℝ) / 2) * Gamma ((1 - (2 * n
    : ℕ) : ℝ) / 2) ≠ 0 ∧ ∀ j < m, (1 - ((2 * n : ℕ) : ℝ)) / 2 + (j : ℝ) ≠ 0 := by
  refine ⟨?_, fun j _ => ?_⟩
  · rw [show ((2 * n : ℕ) + 2 : ℝ) / 2 = (n : ℝ) + 1 by push_cast; ring, show (1 - (2 * n : ℕ) : ℝ)
      / 2 = 1 / 2 - (n : ℝ) by push_cast; ring, Gamma_nat_eq_factorial n]; exact mul_ne_zero
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero) (gamma_half_ne n)
  · rw [show (1 - ((2 * n : ℕ) : ℝ)) / 2 = 1 / 2 - (n : ℝ) by push_cast; ring]; exact half_odd_ne n
      j
private lemma odd_gamma_ne {m : ℕ} (n : ℕ) : Gamma (((2 * n + 1 : ℕ) + 3 : ℝ) / 2) * Gamma ((2 - (2
    * n + 1 : ℕ) : ℝ) / 2) ≠ 0 ∧ ∀ j < m, (2 - ((2 * n + 1 : ℕ) : ℝ)) / 2 + (j : ℝ) ≠ 0 := by
  refine ⟨?_, fun j _ => ?_⟩
  · rw [show ((2 * n + 1 : ℕ) + 3 : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, show (2 - (2
      * n + 1 : ℕ) : ℝ) / 2 = 1 / 2 - (n : ℝ) by push_cast; ring, Gamma_nat_eq_factorial (n + 1)];
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero) (gamma_half_ne n)
  · rw [show (2 - ((2 * n + 1 : ℕ) : ℝ)) / 2 = 1 / 2 - (n : ℝ) by push_cast; ring]; exact
      half_odd_ne n j
private lemma even_gamma_eq (m n : ℕ) : (-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + ((2 * n :
    ℕ) : ℝ) + 2) / 2) * Gamma ((2 * (m : ℝ) - ((2 * n : ℕ) : ℝ) + 1) / 2) / (Gamma ((((2 * n : ℕ) :
    ℝ) + 2) / 2) * Gamma ((1 - ((2 * n : ℕ) : ℝ)) / 2)) = (-1 : ℝ) ^ m * (4 : ℝ) ^ m * ((m + n)! :
    ℝ) * Gamma ((m : ℝ) - (n : ℝ) + 1 / 2) / ((n ! : ℝ) * Gamma (1 / 2 - (n : ℝ))) := by
  rw [show (2 * (m : ℝ) + ((2 * n : ℕ) : ℝ) + 2) / 2 = ((m + n : ℕ) : ℝ) + 1 by push_cast; ring,
    show (2 * (m : ℝ) - ((2 * n : ℕ) : ℝ) + 1) / 2 = (m : ℝ) - (n : ℝ) + 1 / 2 by push_cast; ring,
    show (((2 * n : ℕ) : ℝ) + 2) / 2 = (n : ℝ) + 1 by push_cast; ring, show (1 - ((2 * n : ℕ) : ℝ))
    / 2 = 1 / 2 - (n : ℝ) by push_cast; ring, Gamma_nat_eq_factorial (m + n), Gamma_nat_eq_factorial
    n]
private lemma odd_gamma_eq (m n : ℕ) : (-1 : ℝ) ^ m * (4 : ℝ) ^ m * Gamma ((2 * (m : ℝ) + ((2 * n +
    1 : ℕ) : ℝ) + 3) / 2) * Gamma ((2 * (m : ℝ) - ((2 * n + 1 : ℕ) : ℝ) + 2) / 2) / (Gamma ((((2 * n
    + 1 : ℕ) : ℝ) + 3) / 2) * Gamma ((2 - ((2 * n + 1 : ℕ) : ℝ)) / 2)) = (-1 : ℝ) ^ m * (4 : ℝ) ^ m
    * ((m + n + 1)! : ℝ) * Gamma ((m : ℝ) - (n : ℝ) + 1 / 2) / (((n + 1)! : ℝ) * Gamma (1 / 2 - (n :
    ℝ))) := by
  rw [show (2 * (m : ℝ) + ((2 * n + 1 : ℕ) : ℝ) + 3) / 2 = ((m + n + 1 : ℕ) : ℝ) + 1
    by push_cast; ring, show (2 * (m : ℝ) - ((2 * n + 1 : ℕ) : ℝ) + 2) / 2 = (m : ℝ) - (n : ℝ) + 1 /
    2 by push_cast; ring, show (((2 * n + 1 : ℕ) : ℝ) + 3) / 2 = ((n + 1 : ℕ) : ℝ) + 1
    by push_cast; ring, show (2 - ((2 * n + 1 : ℕ) : ℝ)) / 2 = 1 / 2 - (n : ℝ) by push_cast; ring,
    Gamma_nat_eq_factorial (m + n + 1), Gamma_nat_eq_factorial (n + 1)]
/-- **Section 3, Eq. (23a)**: Even-index relation for $B_{2m,2n}(z)$ in terms of $B_{0,2n}(z)$. -/
theorem polyB_two_mul_even (m n : ℕ) :
    polyB (2 * m) (2 * n) = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * ((m + n)! : ℝ) * Gamma ((m : ℝ) -
    (n : ℝ) + 1 / 2) / ((n ! : ℝ) * Gamma (1 / 2 - (n : ℝ)))) * polyB 0 (2 * n) := by
  have h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j) (2 * n)).eval 0 ≠ 0 := fun j _ =>
    hypergeomKernelPoly_eval_zero_ne_zero (2 * j) (2 * n) fun k => by omega
  obtain ⟨hG, hbn⟩ := even_gamma_ne (m := m) n; rw [polyB_two_mul m (2 * n) h0 hG hbn,
    even_gamma_eq]
/-- **Section 3, Eq. (23b)**: Even-index relation for $C_{2m,2n}(z)$ in terms of $C_{0,2n}(z)$. -/
theorem polyC_two_mul_even (m n : ℕ) :
    polyC (2 * m) (2 * n) = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * ((m + n)! : ℝ) * Gamma ((m : ℝ) -
    (n : ℝ) + 1 / 2) / ((n ! : ℝ) * Gamma (1 / 2 - (n : ℝ)))) * polyC 0 (2 * n) := by
  have h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j) (2 * n)).eval 0 ≠ 0 := fun j _ =>
    hypergeomKernelPoly_eval_zero_ne_zero (2 * j) (2 * n) fun k => by omega
  obtain ⟨hG, hbn⟩ := even_gamma_ne (m := m) n; rw [polyC_two_mul m (2 * n) h0 hG hbn,
    even_gamma_eq]
/-- **Section 3, Eq. (34a)**: Odd-index relation for $B_{2m+1,2n+1}(z)$ via $B_{1,2n+1}(z)$. -/
theorem polyB_two_mul_add_one_odd (m n : ℕ) :
    polyB (2 * m + 1) (2 * n + 1) = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * ((m + n + 1)!
    : ℝ) * Gamma ((m : ℝ) - (n : ℝ) + 1 / 2) / (((n + 1)! : ℝ) * Gamma (1 / 2 - (n : ℝ)))) * polyB 1
    (2 * n + 1) := by
  have h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j + 1) (2 * n + 1)).eval 0 ≠ 0 := fun j _ =>
    hypergeomKernelPoly_eval_zero_ne_zero (2 * j + 1) (2 * n + 1) fun k => by omega
  obtain ⟨hG, hbn⟩ := odd_gamma_ne (m := m) n; rw [polyB_two_mul_add_one m (2 * n + 1) h0 hG hbn,
    odd_gamma_eq]
/-- **Section 3, Eq. (34b)**: Odd-index relation for $C_{2m+1,2n+1}(z)$ via $C_{1,2n+1}(z)$. -/
theorem polyC_two_mul_add_one_odd (m n : ℕ) :
    polyC (2 * m + 1) (2 * n + 1) = C ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * ((m + n + 1)!
    : ℝ) * Gamma ((m : ℝ) - (n : ℝ) + 1 / 2) / (((n + 1)! : ℝ) * Gamma (1 / 2 - (n : ℝ)))) * polyC 1
    (2 * n + 1) := by
  have h0 : ∀ j ≤ m, (hypergeomKernelPoly (2 * j + 1) (2 * n + 1)).eval 0 ≠ 0 := fun j _ =>
    hypergeomKernelPoly_eval_zero_ne_zero (2 * j + 1) (2 * n + 1) fun k => by omega
  obtain ⟨hG, hbn⟩ := odd_gamma_ne (m := m) n; rw [polyC_two_mul_add_one m (2 * n + 1) h0 hG hbn,
    odd_gamma_eq]

end Papers.arxiv_2406_19359
end
