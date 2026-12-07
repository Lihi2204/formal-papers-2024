module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Curcio, G. Dattoli, E. Di Palma, P.
   Natalini, P. E. Ricci, "Nearly cosine series and generalized trigonometric functions",
   arXiv:2410.22850 (v2), https://arxiv.org/abs/2410.22850. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22850.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.TwoVariableHermite
public import PaperLib.Analysis.SpecialFunctions.Lommel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Section 4: Elementary Forms, Bessel ODEs, Gaussian Convolution, and Lommel Bridge

Formalization of Section 4 ("Euler NTF and Bessel functions", `main.tex:406-582`) of Curcio,
Dattoli, Di Palma, Natalini, and Ricci (`arXiv:2410.22850v2`):

1. Elementary closed forms for `nearlyCos 1`, `nearlyCos 2`, `nearlyCos 3`, `nearlySin 1`,
   `nearlySin 2`, recurrence identities, and derivative relations (`nearlyCos_one_eq_sinc`,
   `nearlyCos_two_eq_sq_nearlyCos_one`, `deriv_nearlySin_two`, `deriv_nearlyCos_two`).
2. Second-order ODEs for `nearlyCos 2` and `nearlyCos 3` (`nearlyCos_two_ode`,
   `nearlyCos_three_ode`), together with a disproof of the literal `m = 3` equation missing `x`
   on `z'` (`eq27_line2_literal_disproof`).
3. Gaussian convolution of `nearlyCos m` for `m > 0` (`integrable_nearlyCos_mul_gaussian`,
   `integral_nearlyCos_mul_gaussian`) via `Polynomial.twoVarHermite`, shifted Gaussian moments,
   and `Real.iteratedDeriv_exp_sq_div`.
4. Complex exponential representation, higher derivatives of `nearlyCos m`, disproofs of the
   omitted `Re` and misindexed `(k)_r` factor (`eq33_middle_disproof`, `eq33_literal_disproof`),
   and the repaired derivative series (`iteratedDeriv_nearlyCos_eq_re_complexNearlyExp`).
5. Pochhammer duplication, `₁F₂` hypergeometric series expansion, the Lommel bridge
   (`nearlyCos_eq_lommelS`), and the generalized Bessel-type ODE (`nearlyCos_ode`, proved both
   via `Real.lommelS_ode` on `(0, ∞)` for `1 < m` and globally on `ℝ`).

## Main declarations

* `nearlyCos_one_eq_sinc`, `nearlyCos_one_of_ne_zero`, `nearlyCos_two_of_ne_zero`,
  `nearlyCos_three_of_ne_zero`, `nearlySin_one_of_ne_zero`, `nearlySin_two_of_ne_zero`,
  `nearlyCos_two_eq_sq_nearlyCos_one`, `nearlyCos_three_eq_nearlySin_two`,
  `nearlyCos_two_eq_nearlySin_one`, `deriv_nearlySin_two`, `deriv_nearlyCos_two`.
* `two_sub_sq_mul_nearlyCos_two_div_two`, `iteratedDeriv_two_sub_sq_mul_nearlyCos_two`,
  `nearlyCos_two_ode`, `nearlyCos_three_ode_inner`, `nearlyCos_three_ode`,
  `eq27_line2_literal_disproof`.
* `integrable_nearlyCos_mul_gaussian`, `integral_nearlyCos_mul_gaussian_eq_exp_mul_tsum`,
  `exp_neg_mul_sq_mul_integral_pow_mul_exp_eq_iteratedDeriv`,
  `integral_nearlyCos_mul_gaussian_eq_tsum_iteratedDeriv`, `integral_nearlyCos_mul_gaussian`.
* `hasSum_complexNearlyExp_I_mul`, `nearlyCos_eq_avg_complexNearlyExp`,
  `nearlySin_eq_avg_complexNearlyExp`, `eq33_middle_disproof`, `eq33LiteralRHS`,
  `eq33_literal_disproof`, `iteratedDeriv_nearlyCos_eq_re_complexNearlyExp`,
  `iteratedDeriv_nearlyCos_eq_re_tsum`, `iteratedDeriv_nearlyCos_eq_re_tsum_neg_I`.
* `hasSum_complexNearlyCos_hypergeometric`, `hasSum_nearlyCos_hypergeometric`,
  `nearlyCos_eq_tsum_hypergeometric`, `nearlyCos_eq_lommelS`, `nearlyCos_ode_of_one_lt_of_pos`,
  `nearlyCos_ode`, `nearlyCos_two_ode_of_ode`, `nearlyCos_three_ode_of_ode`,
  `deriv_deriv_nearlyCos_zero_add`.

## Source correspondence

* `main.tex` (`arXiv:2410.22850v2`):
  `\label{GrindEQ__24a_}` (`nearlyCos_one_eq_sinc`, `nearlyCos_two_of_ne_zero`,
  `nearlyCos_three_of_ne_zero`), `\label{GrindEQ__24b_}` (`nearlySin_one_of_ne_zero`,
  `nearlySin_two_of_ne_zero`), `\label{GrindEQ__25_}` (`nearlyCos_two_eq_sq_nearlyCos_one`,
  `nearlyCos_three_eq_nearlySin_two`, `nearlyCos_two_eq_nearlySin_one`),
  `\label{GrindEQ__26_}` (`deriv_nearlySin_two`, `deriv_nearlyCos_two`),
  `\label{GrindEQ__27_}` (`nearlyCos_two_ode`, `nearlyCos_three_ode`,
  `eq27_line2_literal_disproof`), `\label{GrindEQ__28a_}` & `\label{GrindEQ__29_}`
  (`two_sub_sq_mul_nearlyCos_two_div_two`, `iteratedDeriv_two_sub_sq_mul_nearlyCos_two`),
  `\label{GrindEQ__28_}` & `\label{GrindEQ__30_}` (`integrable_nearlyCos_mul_gaussian`,
  `integral_nearlyCos_mul_gaussian`), `\label{GrindEQ__31_}` & `\label{GrindEQ__32_}`
  (`hasSum_complexNearlyExp_I_mul`, `nearlyCos_eq_avg_complexNearlyExp`,
  `nearlySin_eq_avg_complexNearlyExp`), `\label{GrindEQ__33_}` (`eq33_middle_disproof`,
  `eq33_literal_disproof`, `iteratedDeriv_nearlyCos_eq_re_complexNearlyExp`),
  `main.tex:536-546` (`hasSum_complexNearlyCos_hypergeometric`,
  `nearlyCos_eq_tsum_hypergeometric`), `\label{GrindEQ__38_}` (`nearlyCos_eq_lommelS`), and
  `\label{GrindEQ__40_}` (`nearlyCos_ode_of_one_lt_of_pos`, `nearlyCos_ode`).

## Formalization Notes

* `\label{GrindEQ__27_}` line 2 (`main.tex:454`) omits the factor `x` on `6 z'`; refuted by
  `eq27_line2_literal_disproof` and repaired in `nearlyCos_three_ode`.
* `\label{GrindEQ__33_}` (`main.tex:530`) omits `Re` on the middle equality and writes `(k)_r`
  instead of `(1 + r)_k` in the right-hand sum; refuted by `eq33_middle_disproof` and
  `eq33_literal_disproof` and repaired in `iteratedDeriv_nearlyCos_eq_re_complexNearlyExp` and
  `iteratedDeriv_nearlyCos_eq_re_tsum_neg_I`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22850

open Filter Finset MeasureTheory Polynomial Topology
open scoped ContDiff Nat

/-! ### 1. Private Helpers -/

private lemma add_one_add_natCast_ne_zero_of_nonneg {m : ℝ} (hm : 0 ≤ m) (k : ℕ) :
    m + 1 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma differentiableAt_deriv_nearlyCos {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (x : ℝ) : DifferentiableAt ℝ (deriv (nearlyCos m)) x := by
  have hc2 : ContDiff ℝ ((1 : ℕ∞) + 1) (nearlyCos m) := (contDiff_nearlyCos hm).of_le (by simp)
  exact (contDiff_succ_iff_deriv.mp hc2).2.2.differentiable (by simp) x

private lemma ascPochhammer_eval_two (n : ℕ) :
    (ascPochhammer ℝ n).eval 2 = ((n + 1)! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, show (2 : ℝ) + (k : ℝ) = ((k + 2 : ℕ) : ℝ) by
      push_cast; ring, show k + 1 + 1 = k + 2 by ring, Nat.factorial_succ (k + 1)]
    push_cast; ring

private lemma two_mul_ascPochhammer_eval_three (n : ℕ) :
    2 * (ascPochhammer ℝ n).eval 3 = ((n + 2)! : ℝ) := by
  induction n with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, show (3 : ℝ) + (k : ℝ) = ((k + 3 : ℕ) : ℝ) by
      push_cast; ring, show k + 1 + 2 = k + 3 by ring, Nat.factorial_succ (k + 2)]
    push_cast; ring

private lemma six_mul_ascPochhammer_eval_four (n : ℕ) :
    6 * (ascPochhammer ℝ n).eval 4 = ((n + 3)! : ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ← mul_assoc, ih, show (4 : ℝ) + (k : ℝ) = ((k + 4 : ℕ) : ℝ) by
      push_cast; ring, show k + 1 + 3 = k + 4 by ring, Nat.factorial_succ (k + 3)]
    push_cast; ring

private lemma hasSum_real_cos (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / ((2 * r)! : ℝ) * x ^ (2 * r)) (Real.cos x) := by
  have h := hasSum_nearlyCos (add_one_add_natCast_ne_zero_of_nonneg le_rfl) x
  rw [nearlyCos_zero_param] at h
  refine h.congr_fun fun r ↦ ?_
  rw [zero_add, ascPochhammer_eval_one]

private lemma hasSum_real_sin (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / ((2 * r + 1)! : ℝ) * x ^ (2 * r + 1)) (Real.sin x) := by
  have h := hasSum_nearlySin (add_one_add_natCast_ne_zero_of_nonneg le_rfl) x
  rw [nearlySin_zero_param] at h
  refine h.congr_fun fun r ↦ ?_
  rw [zero_add, ascPochhammer_eval_one]

private lemma hasSum_one_sub_cos (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / ((2 * r + 2)! : ℝ) * x ^ (2 * r + 2))
      (1 - Real.cos x) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (hasSum_real_cos x)).neg
  simp only [range_one, sum_singleton, pow_zero, mul_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, mul_one, neg_sub] at h
  refine h.congr_fun fun r ↦ ?_
  rw [pow_succ, show 2 * (r + 1) = 2 * r + 2 by ring]; ring

private lemma hasSum_sub_sin (x : ℝ) :
    HasSum (fun r : ℕ ↦ (-1 : ℝ) ^ r / ((2 * r + 3)! : ℝ) * x ^ (2 * r + 3))
      (x - Real.sin x) := by
  have h := ((hasSum_nat_add_iff' 1).mpr (hasSum_real_sin x)).neg
  simp only [range_one, sum_singleton, pow_zero, mul_zero, zero_add, Nat.factorial_one,
    Nat.cast_one, div_one, pow_one, one_mul, neg_sub] at h
  refine h.congr_fun fun r ↦ ?_
  rw [pow_succ, show 2 * (r + 1) + 1 = 2 * r + 3 by ring]; ring

private lemma ascPochhammer_eval_one_add_ge_factorial {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    ((n ! : ℝ) ≤ (ascPochhammer ℝ n).eval (1 + m)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    rw [mul_comm ((k : ℝ) + 1) _]
    have hm' : 0 < (ascPochhammer ℝ k).eval (1 + m) := by
      rw [add_comm 1 m]
      exact ascPochhammer_eval_pos_of_gt_neg_one (by linarith) k
    exact mul_le_mul ih (by linarith) (by positivity) hm'.le

private lemma integrable_exp_mul_gaussian {α : ℝ} (hα : 0 < α) (c x : ℝ) :
    Integrable (fun ξ : ℝ ↦ Real.exp (c * ξ) * Real.exp (-α * (x - ξ) ^ 2)) := by
  have heq : (fun ξ : ℝ ↦ Real.exp (c * ξ) * Real.exp (-α * (x - ξ) ^ 2)) =
      fun ξ : ℝ ↦ Real.exp (c * x + c ^ 2 / (4 * α)) *
        (ξ ^ 0 * Real.exp (-α * (ξ - (x + c / (2 * α))) ^ 2)) := by
    ext ξ
    rw [pow_zero, one_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hα.ne']
    ring
  rw [heq]
  exact (Real.integrable_pow_mul_exp_neg_sub_sq hα 0 (x + c / (2 * α))).const_mul _

private lemma integrable_exp_abs_mul_gaussian {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Integrable (fun ξ : ℝ ↦ Real.exp |ξ| * Real.exp (-α * (x - ξ) ^ 2)) := by
  have hmaj : Integrable (fun ξ : ℝ ↦
      (Real.exp (1 * ξ) + Real.exp ((-1 : ℝ) * ξ)) * Real.exp (-α * (x - ξ) ^ 2)) := by
    simp_rw [add_mul]
    exact (integrable_exp_mul_gaussian hα 1 x).add (integrable_exp_mul_gaussian hα (-1) x)
  refine hmaj.mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases abs_cases ξ with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1, one_mul]; exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [h1, neg_one_mul]; exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma nearlyCos_gaussian_term_eq (m α x : ℝ) (r : ℕ) :
    (fun ξ : ℝ ↦ (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) *
      ξ ^ (2 * r) * Real.exp (-α * (x - ξ) ^ 2)) =
      fun ξ : ℝ ↦ (Real.exp (-α * x ^ 2) *
        ((-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m))) *
        (ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) := by
  ext ξ
  have hexp : Real.exp (-α * x ^ 2) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ) =
      Real.exp (-α * (x - ξ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [add_comm 1 m]
  calc (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) * ξ ^ (2 * r) *
        Real.exp (-α * (x - ξ) ^ 2)
      = (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) * ξ ^ (2 * r) *
          (Real.exp (-α * x ^ 2) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) := by rw [hexp]
    _ = _ := by ring

private lemma iteratedDeriv_re_of_chain {F : ℕ → ℝ → ℂ}
    (hF : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (F 0 t).re) x = (iteratedDeriv k (F 0) x).re := by
  have hre : ∀ n t, iteratedDeriv n (fun s : ℝ ↦ (F 0 s).re) t = (F n t).re := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [iteratedDeriv_succ, funext ih]
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hF n t)).deriv
  have hC : ∀ n t, iteratedDeriv n (F 0) t = F n t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [iteratedDeriv_succ, funext ih]
      exact (hF n t).deriv
  rw [hre k x, hC k x]

/-! ### 2. Elementary Closed Forms, Recurrence Identities, and Derivatives -/

/-- Global product relation `x * nearlyCos 1 x = Real.sin x`. -/
theorem mul_nearlyCos_one (x : ℝ) : x * nearlyCos 1 x = Real.sin x := by
  have h := (hasSum_nearlyCos (add_one_add_natCast_ne_zero_of_nonneg zero_le_one) x).mul_left x
  refine h.unique ((hasSum_real_sin x).congr_fun fun r ↦ ?_)
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ascPochhammer_eval_two, pow_succ']
  ring

/-- Identification of `nearlyCos 1` with `Real.sinc` everywhere on `ℝ`. -/
theorem nearlyCos_one_eq_sinc (x : ℝ) : nearlyCos 1 x = Real.sinc x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx]
    exact eq_div_of_mul_eq hx (by rw [mul_comm, mul_nearlyCos_one])

/-- Closed form `nearlyCos 1 x = Real.sin x / x` for `x ≠ 0`. -/
theorem nearlyCos_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    nearlyCos 1 x = Real.sin x / x := by
  rw [nearlyCos_one_eq_sinc, Real.sinc_of_ne_zero hx]

/-- Global product relation `x ^ 2 * nearlyCos 2 x = 2 * (1 - Real.cos x)`. -/
theorem sq_mul_nearlyCos_two (x : ℝ) : x ^ 2 * nearlyCos 2 x = 2 * (1 - Real.cos x) := by
  have h := (hasSum_nearlyCos (add_one_add_natCast_ne_zero_of_nonneg (m := 2) (by norm_num))
    x).mul_left (x ^ 2)
  refine h.unique (((hasSum_one_sub_cos x).mul_left 2).congr_fun fun r ↦ ?_)
  have h2 := two_mul_ascPochhammer_eval_three (2 * r)
  have hp : (ascPochhammer ℝ (2 * r)).eval 3 ≠ 0 := by
    have hpos := ascPochhammer_eval_pos_of_gt_neg_one (m := 2) (by norm_num) (2 * r)
    norm_num at hpos
    exact hpos.ne'
  rw [show (2 : ℝ) + 1 = 3 by norm_num, pow_add x (2 * r) 2]
  field_simp [hp, Nat.cast_ne_zero.mpr (2 * r + 2).factorial_ne_zero]
  rw [← h2]
  ring

/-- Closed form `nearlyCos 2 x = 2 * (1 - Real.cos x) / x ^ 2` for `x ≠ 0`. -/
theorem nearlyCos_two_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    nearlyCos 2 x = 2 * (1 - Real.cos x) / x ^ 2 :=
  eq_div_of_mul_eq (pow_ne_zero 2 hx) (by rw [mul_comm, sq_mul_nearlyCos_two])

/-- Global product relation `x ^ 3 * nearlyCos 3 x = 6 * (x - Real.sin x)`. -/
theorem pow_three_mul_nearlyCos_three (x : ℝ) :
    x ^ 3 * nearlyCos 3 x = 6 * (x - Real.sin x) := by
  have h := (hasSum_nearlyCos (add_one_add_natCast_ne_zero_of_nonneg (m := 3) (by norm_num))
    x).mul_left (x ^ 3)
  refine h.unique (((hasSum_sub_sin x).mul_left 6).congr_fun fun r ↦ ?_)
  have h6 := six_mul_ascPochhammer_eval_four (2 * r)
  have hp : (ascPochhammer ℝ (2 * r)).eval 4 ≠ 0 := by
    have hpos := ascPochhammer_eval_pos_of_gt_neg_one (m := 3) (by norm_num) (2 * r)
    norm_num at hpos
    exact hpos.ne'
  rw [show (3 : ℝ) + 1 = 4 by norm_num, pow_add x (2 * r) 3]
  field_simp [hp, Nat.cast_ne_zero.mpr (2 * r + 3).factorial_ne_zero]
  rw [← h6]
  ring

/-- Closed form `nearlyCos 3 x = 6 * (x - Real.sin x) / x ^ 3` for `x ≠ 0`. -/
theorem nearlyCos_three_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    nearlyCos 3 x = 6 * (x - Real.sin x) / x ^ 3 :=
  eq_div_of_mul_eq (pow_ne_zero 3 hx) (by rw [mul_comm, pow_three_mul_nearlyCos_three])

/-- Global product relation `x * nearlySin 1 x = 1 - Real.cos x`. -/
theorem mul_nearlySin_one (x : ℝ) : x * nearlySin 1 x = 1 - Real.cos x := by
  rw [nearlySin_eq_mul_nearlyCos, show (1 : ℝ) + 1 = 2 by norm_num]
  linarith [sq_mul_nearlyCos_two x]

/-- Closed form `nearlySin 1 x = (1 - Real.cos x) / x` for `x ≠ 0`. -/
theorem nearlySin_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    nearlySin 1 x = (1 - Real.cos x) / x :=
  eq_div_of_mul_eq hx (by rw [mul_comm, mul_nearlySin_one])

/-- Global product relation `x ^ 2 * nearlySin 2 x = 2 * (x - Real.sin x)`. -/
theorem sq_mul_nearlySin_two (x : ℝ) : x ^ 2 * nearlySin 2 x = 2 * (x - Real.sin x) := by
  rw [nearlySin_eq_mul_nearlyCos, show (2 : ℝ) + 1 = 3 by norm_num]
  linarith [pow_three_mul_nearlyCos_three x]

/-- Closed form `nearlySin 2 x = 2 * (x - Real.sin x) / x ^ 2` for `x ≠ 0`. -/
theorem nearlySin_two_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    nearlySin 2 x = 2 * (x - Real.sin x) / x ^ 2 :=
  eq_div_of_mul_eq (pow_ne_zero 2 hx) (by rw [mul_comm, sq_mul_nearlySin_two])

/-- Half-angle identity `nearlyCos 2 x = (nearlyCos 1 (x / 2)) ^ 2`, valid everywhere on `ℝ`. -/
theorem nearlyCos_two_eq_sq_nearlyCos_one (x : ℝ) :
    nearlyCos 2 x = (nearlyCos 1 (x / 2)) ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
    rw [nearlyCos_two_of_ne_zero hx, nearlyCos_one_of_ne_zero hx2]
    have hcos : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    rw [hcos]; field_simp [hx]

/-- Global product identity `x * nearlyCos 3 x = 3 * nearlySin 2 x`. -/
theorem mul_nearlyCos_three_eq_three_mul_nearlySin_two (x : ℝ) :
    x * nearlyCos 3 x = 3 * nearlySin 2 x := by
  rw [nearlySin_eq_mul_nearlyCos, show (2 : ℝ) + 1 = 3 by norm_num]; ring

/-- Recurrence identity `nearlyCos 3 x = 3 * nearlySin 2 x / x` for `x ≠ 0`. -/
theorem nearlyCos_three_eq_nearlySin_two {x : ℝ} (hx : x ≠ 0) :
    nearlyCos 3 x = 3 * nearlySin 2 x / x :=
  eq_div_of_mul_eq hx (by rw [mul_comm, mul_nearlyCos_three_eq_three_mul_nearlySin_two])

/-- Global product identity `x * nearlyCos 2 x = 2 * nearlySin 1 x`. -/
theorem mul_nearlyCos_two_eq_two_mul_nearlySin_one (x : ℝ) :
    x * nearlyCos 2 x = 2 * nearlySin 1 x := by
  rw [nearlySin_eq_mul_nearlyCos, show (1 : ℝ) + 1 = 2 by norm_num]; ring

/-- Recurrence identity `nearlyCos 2 x = 2 * nearlySin 1 x / x` for `x ≠ 0`. -/
theorem nearlyCos_two_eq_nearlySin_one {x : ℝ} (hx : x ≠ 0) :
    nearlyCos 2 x = 2 * nearlySin 1 x / x :=
  eq_div_of_mul_eq hx (by rw [mul_comm, mul_nearlyCos_two_eq_two_mul_nearlySin_one])

/-- Global derivative identity
`deriv (nearlySin 2) x = (nearlyCos 3 x + x * deriv (nearlyCos 3) x) / 3`. -/
theorem deriv_nearlySin_two (x : ℝ) :
    deriv (nearlySin 2) x = (nearlyCos 3 x + x * deriv (nearlyCos 3) x) / 3 := by
  have hd :=
    (hasDerivAt_nearlySin (add_one_add_natCast_ne_zero_of_nonneg (m := 2) (by norm_num)) x).deriv
  rw [hd, show (2 : ℝ) + 1 = 3 by norm_num]
  ring

/-- Global derivative identity
`deriv (nearlyCos 2) x = nearlyCos 1 (x / 2) * deriv (nearlyCos 1) (x / 2)`. -/
theorem deriv_nearlyCos_two (x : ℝ) :
    deriv (nearlyCos 2) x = nearlyCos 1 (x / 2) * deriv (nearlyCos 1) (x / 2) := by
  have h1 : DifferentiableAt ℝ (nearlyCos 1) (x / 2) :=
    (contDiff_nearlyCos (add_one_add_natCast_ne_zero_of_nonneg zero_le_one)).differentiable
      (by simp) (x / 2)
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have hcomp : HasDerivAt (fun t : ℝ ↦ nearlyCos 1 (t / 2))
      (deriv (nearlyCos 1) (x / 2) * (1 / 2)) x := h1.hasDerivAt.comp x hhalf
  have hsq : HasDerivAt (fun t : ℝ ↦ (nearlyCos 1 (t / 2)) ^ 2)
      (2 * nearlyCos 1 (x / 2) ^ (2 - 1) * (deriv (nearlyCos 1) (x / 2) * (1 / 2))) x :=
    hcomp.pow 2
  rw [← funext nearlyCos_two_eq_sq_nearlyCos_one] at hsq
  rw [hsq.deriv]
  ring

/-! ### 3. Specific Bessel-Type ODEs and Eq (27) Erratum -/

/-- Auxiliary cosine identity `(2 - x ^ 2 * nearlyCos 2 x) / 2 = Real.cos x`. -/
theorem two_sub_sq_mul_nearlyCos_two_div_two (x : ℝ) :
    (2 - x ^ 2 * nearlyCos 2 x) / 2 = Real.cos x := by
  rw [sq_mul_nearlyCos_two]; ring

/-- Second-derivative eigenfunction identity for `(2 - t ^ 2 * nearlyCos 2 t) / 2`. -/
theorem iteratedDeriv_two_sub_sq_mul_nearlyCos_two (x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ (2 - t ^ 2 * nearlyCos 2 t) / 2) x =
      -((2 - x ^ 2 * nearlyCos 2 x) / 2) := by
  have hd : deriv Real.cos = fun t : ℝ ↦ -Real.sin t := funext fun _ ↦ Real.deriv_cos
  have hns : deriv (fun t : ℝ ↦ -Real.sin t) x = -Real.cos x :=
    (Real.hasDerivAt_sin x).neg.deriv
  rw [funext two_sub_sq_mul_nearlyCos_two_div_two, iteratedDeriv_succ, iteratedDeriv_one, hd, hns,
    two_sub_sq_mul_nearlyCos_two_div_two]

/-- Second-order ODE satisfied everywhere by `nearlyCos 2`:
`x ^ 2 * z'' + 4 * x * z' + (2 + x ^ 2) * z - 2 = 0`. -/
theorem nearlyCos_two_ode (x : ℝ) :
    x ^ 2 * deriv (deriv (nearlyCos 2)) x + 4 * x * deriv (nearlyCos 2) x +
      (2 + x ^ 2) * nearlyCos 2 x - 2 = 0 := by
  have hm2 : ∀ k : ℕ, (2 : ℝ) + 1 + (k : ℝ) ≠ 0 :=
    add_one_add_natCast_ne_zero_of_nonneg (m := 2) (by norm_num)
  have h0 : ∀ t : ℝ, DifferentiableAt ℝ (nearlyCos 2) t := fun t ↦
    (contDiff_nearlyCos hm2).differentiable (by simp) t
  have h1 : DifferentiableAt ℝ (deriv (nearlyCos 2)) x := differentiableAt_deriv_nearlyCos hm2 x
  let g : ℝ → ℝ := fun t ↦ (2 - t ^ 2 * nearlyCos 2 t) / 2
  have hg1 : ∀ t : ℝ, deriv g t = -(t * nearlyCos 2 t + t ^ 2 / 2 * deriv (nearlyCos 2) t) := by
    intro t
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have ht : HasDerivAt (fun s : ℝ ↦ s ^ 2 * nearlyCos 2 s)
        (2 * t * nearlyCos 2 t + t ^ 2 * deriv (nearlyCos 2) t) t :=
      hpow.mul (h0 t).hasDerivAt
    exact (((ht.const_sub 2).div_const 2).congr_deriv (by ring)).deriv
  have hg2 : deriv (deriv g) x =
      -(x ^ 2 / 2 * deriv (deriv (nearlyCos 2)) x + 2 * x * deriv (nearlyCos 2) x +
        nearlyCos 2 x) := by
    have hA : HasDerivAt (fun t : ℝ ↦ t * nearlyCos 2 t)
        (1 * nearlyCos 2 x + x * deriv (nearlyCos 2) x) x :=
      (hasDerivAt_id x).mul (h0 x).hasDerivAt
    have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * x / 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    have hB : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 * deriv (nearlyCos 2) t)
        (2 * x / 2 * deriv (nearlyCos 2) x + x ^ 2 / 2 * deriv (deriv (nearlyCos 2)) x) x :=
      hpow2.mul h1.hasDerivAt
    rw [funext hg1]
    exact (((hA.add hB).neg).congr_deriv (by ring)).deriv
  have h2 := iteratedDeriv_two_sub_sq_mul_nearlyCos_two x
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
  change deriv (deriv g) x = -g x at h2
  rw [hg2] at h2
  dsimp only [g] at h2
  linarith

/-- Inner Bessel-type ODE satisfied everywhere by `nearlyCos 3`:
`x ^ 2 * z'' + 6 * x * z' + (6 + x ^ 2) * z - 6 = 0`. -/
theorem nearlyCos_three_ode_inner (x : ℝ) :
    x ^ 2 * deriv (deriv (nearlyCos 3)) x + 6 * x * deriv (nearlyCos 3) x +
      (6 + x ^ 2) * nearlyCos 3 x - 6 = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hm3 : ∀ k : ℕ, (3 : ℝ) + 1 + (k : ℝ) ≠ 0 :=
      add_one_add_natCast_ne_zero_of_nonneg (m := 3) (by norm_num)
    have h0 : ∀ t : ℝ, DifferentiableAt ℝ (nearlyCos 3) t := fun t ↦
      (contDiff_nearlyCos hm3).differentiable (by simp) t
    have h1 : DifferentiableAt ℝ (deriv (nearlyCos 3)) x := differentiableAt_deriv_nearlyCos hm3 x
    have hf : (fun t : ℝ ↦ t ^ 3 * nearlyCos 3 t) = fun t : ℝ ↦ 6 * (t - Real.sin t) :=
      funext pow_three_mul_nearlyCos_three
    have hd1 : ∀ t : ℝ,
        3 * t ^ 2 * nearlyCos 3 t + t ^ 3 * deriv (nearlyCos 3) t = 6 * (1 - Real.cos t) := by
      intro t
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      have hL : HasDerivAt (fun s : ℝ ↦ s ^ 3 * nearlyCos 3 s)
          (3 * t ^ 2 * nearlyCos 3 t + t ^ 3 * deriv (nearlyCos 3) t) t :=
        hpow.mul (h0 t).hasDerivAt
      have hR : HasDerivAt (fun s : ℝ ↦ 6 * (s - Real.sin s)) (6 * (1 - Real.cos t)) t :=
        ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).const_mul 6
      rw [hf] at hL
      exact hL.unique hR
    have hL2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 * nearlyCos 3 t + t ^ 3 * deriv (nearlyCos 3) t)
        (6 * x * nearlyCos 3 x + 6 * x ^ 2 * deriv (nearlyCos 3) x +
          x ^ 3 * deriv (deriv (nearlyCos 3)) x) x := by
      have hp2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (3 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul 3
      have ha : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 * nearlyCos 3 t)
          (3 * (2 * x) * nearlyCos 3 x + 3 * x ^ 2 * deriv (nearlyCos 3) x) x :=
        hp2.mul (h0 x).hasDerivAt
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hb : HasDerivAt (fun t : ℝ ↦ t ^ 3 * deriv (nearlyCos 3) t)
          (3 * x ^ 2 * deriv (nearlyCos 3) x + x ^ 3 * deriv (deriv (nearlyCos 3)) x) x :=
        hpow.mul h1.hasDerivAt
      exact (ha.add hb).congr_deriv (by ring)
    have hR2 : HasDerivAt (fun t : ℝ ↦ 6 * (1 - Real.cos t)) (6 * Real.sin x) x := by
      simpa using (((Real.hasDerivAt_cos x).const_sub 1).const_mul 6).congr_deriv (by ring)
    rw [funext hd1] at hL2
    have hsin : 6 * Real.sin x = 6 * x - x ^ 3 * nearlyCos 3 x := by
      linarith [pow_three_mul_nearlyCos_three x]
    have heq := hL2.unique hR2
    rw [hsin] at heq
    exact mul_left_cancel₀ hx (by linear_combination heq)

/-- Repaired `m = 3` factored ODE:
`x * (x ^ 2 * z'' + 6 * x * z' + (6 + x ^ 2) * z - 6) = 0`. -/
theorem nearlyCos_three_ode (x : ℝ) :
    x * (x ^ 2 * deriv (deriv (nearlyCos 3)) x + 6 * x * deriv (nearlyCos 3) x +
      (6 + x ^ 2) * nearlyCos 3 x - 6) = 0 := by
  rw [nearlyCos_three_ode_inner, mul_zero]

/-- Disproof of the literal `m = 3` equation missing the factor `x` on `6 * z'`, evaluated at
`x = Real.pi / 2`. -/
theorem eq27_line2_literal_disproof :
    let x := Real.pi / 2
    x * (x ^ 2 * deriv (deriv (nearlyCos 3)) x + 6 * deriv (nearlyCos 3) x +
      (6 + x ^ 2) * nearlyCos 3 x - 6) ≠ 0 := by
  intro x
  have hx_pos : 0 < x := by dsimp only [x]; positivity
  have hx_gt : 1 < x := by dsimp only [x]; linarith [Real.pi_gt_three]
  have hm3 : ∀ k : ℕ, (3 : ℝ) + 1 + (k : ℝ) ≠ 0 :=
    add_one_add_natCast_ne_zero_of_nonneg (m := 3) (by norm_num)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hL : HasDerivAt (fun t : ℝ ↦ t ^ 3 * nearlyCos 3 t)
      (3 * x ^ 2 * nearlyCos 3 x + x ^ 3 * deriv (nearlyCos 3) x) x :=
    hpow.mul ((contDiff_nearlyCos hm3).differentiable (by simp) x).hasDerivAt
  have hR : HasDerivAt (fun t : ℝ ↦ 6 * (t - Real.sin t)) (6 * (1 - Real.cos x)) x :=
    ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).const_mul 6
  rw [funext pow_three_mul_nearlyCos_three] at hL
  have hd_eq : 3 * x ^ 2 * nearlyCos 3 x + x ^ 3 * deriv (nearlyCos 3) x = 6 * (1 - Real.cos x) :=
    hL.unique hR
  have hsin : Real.sin x = 1 := Real.sin_pi_div_two
  have hcos : Real.cos x = 0 := Real.cos_pi_div_two
  have hc3 : x ^ 3 * nearlyCos 3 x = 6 * (x - 1) := by
    rw [pow_three_mul_nearlyCos_three, hsin]
  have hx4d : x ^ 4 * deriv (nearlyCos 3) x = 6 * (3 - Real.pi) := by
    have hmul : x * (3 * x ^ 2 * nearlyCos 3 x + x ^ 3 * deriv (nearlyCos 3) x) =
        x * (6 * (1 - Real.cos x)) := congrArg (x * ·) hd_eq
    rw [hcos] at hmul
    have hstep : 3 * (x ^ 3 * nearlyCos 3 x) + x ^ 4 * deriv (nearlyCos 3) x = 6 * x := by
      linear_combination hmul
    rw [hc3] at hstep
    have hpi : 2 * x = Real.pi := by dsimp only [x]; ring
    linarith
  have hd_ne : deriv (nearlyCos 3) x ≠ 0 := by
    intro hd0
    rw [hd0, mul_zero] at hx4d
    linarith [Real.pi_gt_three]
  have hdiff : x ^ 2 * deriv (deriv (nearlyCos 3)) x + 6 * deriv (nearlyCos 3) x +
      (6 + x ^ 2) * nearlyCos 3 x - 6 = 6 * (1 - x) * deriv (nearlyCos 3) x := by
    linarith [nearlyCos_three_ode_inner x]
  rw [hdiff]
  exact mul_ne_zero hx_pos.ne' (mul_ne_zero (by linarith) hd_ne)

/-! ### 4. Gaussian Convolution via `TwoVariableHermite` -/

/-- Integrability of `ξ ↦ nearlyCos m ξ * Real.exp (-α * (x - ξ) ^ 2)` for `0 < m` and
`0 < α`. -/
theorem integrable_nearlyCos_mul_gaussian {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (x : ℝ) :
    Integrable (fun ξ : ℝ ↦ nearlyCos m ξ * Real.exp (-α * (x - ξ) ^ 2)) := by
  have hbase : Integrable (fun ξ : ℝ ↦ Real.exp (-α * (x - ξ) ^ 2)) := by
    have heq : (fun ξ : ℝ ↦ Real.exp (-α * (x - ξ) ^ 2)) =
        fun ξ : ℝ ↦ ξ ^ 0 * Real.exp (-α * (ξ - x) ^ 2) := by
      ext ξ; rw [pow_zero, one_mul, show (x - ξ) ^ 2 = (ξ - x) ^ 2 by ring]
    rw [heq]
    exact Real.integrable_pow_mul_exp_neg_sub_sq hα 0 x
  have hcont : Continuous (fun ξ : ℝ ↦ nearlyCos m ξ * Real.exp (-α * (x - ξ) ^ 2)) :=
    (continuous_nearlyCos (add_one_add_natCast_ne_zero_of_nonneg hm.le)).mul (by fun_prop)
  refine hbase.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_nearlyCos_le_one hm ξ)

private lemma summable_norm_integral_nearlyCos_term {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (x : ℝ) :
    Summable (fun r : ℕ ↦
      ∫ ξ : ℝ, ‖(-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) *
        ξ ^ (2 * r) * Real.exp (-α * (x - ξ) ^ 2)‖) := by
  let F : ℕ → ℝ → ℝ := fun r ξ ↦
    (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) *
      ξ ^ (2 * r) * Real.exp (-α * (x - ξ) ^ 2)
  have hF_int : ∀ r : ℕ, Integrable (F r) := fun r ↦ by
    have heq : F r = fun ξ : ℝ ↦
        ((-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1)) *
          (ξ ^ (2 * r) * Real.exp (-α * (ξ - x) ^ 2)) := by
      ext ξ; simp only [F, show (x - ξ) ^ 2 = (ξ - x) ^ 2 by ring]; ring
    rw [heq]
    exact (Real.integrable_pow_mul_exp_neg_sub_sq hα (2 * r) x).const_mul _
  refine summable_of_sum_range_le
    (c := ∫ ξ : ℝ, Real.exp |ξ| * Real.exp (-α * (x - ξ) ^ 2))
    (fun r ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun N ↦ ?_
  rw [← MeasureTheory.integral_finsetSum (Finset.range N) fun r _ ↦ (hF_int r).norm]
  refine MeasureTheory.integral_mono
    (integrable_finsetSum (Finset.range N) fun r _ ↦ (hF_int r).norm)
    (integrable_exp_abs_mul_gaussian hα x) fun ξ ↦ ?_
  have hle_sum : ∑ r ∈ Finset.range N, ‖F r ξ‖ ≤
      (∑ r ∈ Finset.range N, |ξ| ^ (2 * r) / ((2 * r)! : ℝ)) * Real.exp (-α * (x - ξ) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hpoch : ((2 * r)! : ℝ) ≤ (ascPochhammer ℝ (2 * r)).eval (m + 1) := by
      rw [add_comm m 1]
      exact ascPochhammer_eval_one_add_ge_factorial hm.le (2 * r)
    have hpoch_pos : 0 < (ascPochhammer ℝ (2 * r)).eval (m + 1) :=
      ascPochhammer_eval_pos_of_gt_neg_one (by linarith) (2 * r)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_pow, abs_of_pos hpoch_pos, abs_of_pos (Real.exp_pos _), one_div, inv_mul_eq_div]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpoch
  have hexp_hasSum : HasSum (fun k : ℕ ↦ |ξ| ^ k / (k ! : ℝ)) (Real.exp |ξ|) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial |ξ|).hasSum
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r) := fun a b hab ↦ by dsimp only at hab; omega
  have hsum_le : ∑ r ∈ Finset.range N, |ξ| ^ (2 * r) / ((2 * r)! : ℝ) ≤ Real.exp |ξ| := by
    rw [← Finset.sum_image (f := fun k : ℕ ↦ |ξ| ^ k / (k ! : ℝ)) (by
      intro a _ b _ hab; exact hinj hab)]
    exact sum_le_hasSum ((Finset.range N).image (2 * ·)) (fun k _ ↦ by positivity) hexp_hasSum
  exact hle_sum.trans (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le)

/-- Completed-square series representation of the Gaussian convolution of `nearlyCos m` for
`0 < m` and `0 < α`. -/
theorem integral_nearlyCos_mul_gaussian_eq_exp_mul_tsum {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (x : ℝ) :
    ∫ ξ : ℝ, nearlyCos m ξ * Real.exp (-α * (x - ξ) ^ 2) =
      Real.exp (-α * x ^ 2) * ∑' r : ℕ,
        (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m) *
          ∫ ξ : ℝ, ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ) := by
  let F : ℕ → ℝ → ℝ := fun r ξ ↦
    (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1) *
      ξ ^ (2 * r) * Real.exp (-α * (x - ξ) ^ 2)
  have hF_int : ∀ r : ℕ, Integrable (F r) := fun r ↦ by
    have heq : F r = fun ξ : ℝ ↦
        ((-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (m + 1)) *
          (ξ ^ (2 * r) * Real.exp (-α * (ξ - x) ^ 2)) := by
      ext ξ; simp only [F, show (x - ξ) ^ 2 = (ξ - x) ^ 2 by ring]; ring
    rw [heq]
    exact (Real.integrable_pow_mul_exp_neg_sub_sq hα (2 * r) x).const_mul _
  have hF_sum : Summable (fun r : ℕ ↦ ∫ ξ : ℝ, ‖F r ξ‖) :=
    summable_norm_integral_nearlyCos_term hm hα x
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpt : (fun ξ : ℝ ↦ ∑' r : ℕ, F r ξ) =
      fun ξ : ℝ ↦ nearlyCos m ξ * Real.exp (-α * (x - ξ) ^ 2) := by
    ext ξ
    exact ((hasSum_nearlyCos (add_one_add_natCast_ne_zero_of_nonneg hm.le) ξ).mul_right
      (Real.exp (-α * (x - ξ) ^ 2))).tsum_eq
  rw [← hpt, ← htsum]
  have hterm : ∀ r : ℕ, ∫ ξ : ℝ, F r ξ =
      Real.exp (-α * x ^ 2) * ((-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m) *
        ∫ ξ : ℝ, ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) := fun r ↦ by
    rw [show F r = _ from nearlyCos_gaussian_term_eq m α x r, MeasureTheory.integral_const_mul,
      mul_assoc]
  have hsumm_int : Summable (fun r : ℕ ↦ ∫ ξ : ℝ, F r ξ) :=
    Summable.of_norm_bounded hF_sum fun r ↦ norm_integral_le_integral_norm _
  simp_rw [hterm] at hsumm_int ⊢
  have hsumm_rhs : Summable (fun r : ℕ ↦
      (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m) *
        ∫ ξ : ℝ, ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) := by
    have h := hsumm_int.mul_left (Real.exp (α * x ^ 2))
    refine h.congr fun r ↦ ?_
    rw [← mul_assoc, ← Real.exp_add, show α * x ^ 2 + -α * x ^ 2 = 0 by ring, Real.exp_zero,
      one_mul]
  rw [hsumm_rhs.tsum_mul_left]

/-- Operational derivative identity for the completed-square Gaussian moments:
`e^{-α x^2} ∫ ξ^n e^{-α ξ^2 + 2 α x ξ} = e^{-α x^2} √(π/α) ∂_β^n(e^{β^2 / (4α)})|_{β = 2 α x}`. -/
theorem exp_neg_mul_sq_mul_integral_pow_mul_exp_eq_iteratedDeriv {α : ℝ} (hα : 0 < α) (n : ℕ)
    (x : ℝ) :
    Real.exp (-α * x ^ 2) * ∫ ξ : ℝ, ξ ^ n * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ) =
      Real.exp (-α * x ^ 2) * Real.sqrt (Real.pi / α) *
        iteratedDeriv n (fun β : ℝ ↦ Real.exp (β ^ 2 / (4 * α))) (2 * α * x) := by
  rw [Real.exp_neg_mul_sq_mul_integral_pow_mul_exp hα n x,
    ← Real.iteratedDeriv_exp_sq_div hα.ne' n x]
  ring

/-- Operational derivative series for the Gaussian convolution of `nearlyCos m` when `0 < m` and
`0 < α`. -/
theorem integral_nearlyCos_mul_gaussian_eq_tsum_iteratedDeriv {m α : ℝ} (hm : 0 < m) (hα : 0 < α)
    (x : ℝ) :
    ∫ ξ : ℝ, nearlyCos m ξ * Real.exp (-α * (x - ξ) ^ 2) =
      Real.sqrt (Real.pi / α) * ∑' r : ℕ, (-1 : ℝ) ^ r *
        (Real.exp (-α * x ^ 2) *
          iteratedDeriv (2 * r) (fun β : ℝ ↦ Real.exp (β ^ 2 / (4 * α))) (2 * α * x)) /
          (ascPochhammer ℝ (2 * r)).eval (1 + m) := by
  rw [integral_nearlyCos_mul_gaussian_eq_exp_mul_tsum hm hα x]
  let G : ℕ → ℝ := fun r ↦
    (-1 : ℝ) ^ r * (Real.exp (-α * x ^ 2) *
      iteratedDeriv (2 * r) (fun β : ℝ ↦ Real.exp (β ^ 2 / (4 * α))) (2 * α * x)) /
      (ascPochhammer ℝ (2 * r)).eval (1 + m)
  have hF_sum := summable_norm_integral_nearlyCos_term hm hα x
  have hterm : ∀ r : ℕ, Real.exp (-α * x ^ 2) *
      ((-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m) *
        ∫ ξ : ℝ, ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) =
      Real.sqrt (Real.pi / α) * G r := fun r ↦ by
    have hA := exp_neg_mul_sq_mul_integral_pow_mul_exp_eq_iteratedDeriv hα (2 * r) x
    dsimp only [G]
    calc Real.exp (-α * x ^ 2) * ((-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m) *
          ∫ ξ : ℝ, ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ))
        = (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m) *
            (Real.exp (-α * x ^ 2) *
              ∫ ξ : ℝ, ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) := by ring
      _ = _ := by rw [hA]; ring
  have hsumm_int : Summable (fun r : ℕ ↦ Real.sqrt (Real.pi / α) * G r) := by
    refine (Summable.of_norm_bounded hF_sum fun r ↦ norm_integral_le_integral_norm _).congr
      fun r ↦ ?_
    rw [← hterm r, nearlyCos_gaussian_term_eq m α x r, MeasureTheory.integral_const_mul,
      mul_assoc]
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / α) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hα)
  have hsumm_G : Summable G := by
    have h := hsumm_int.mul_left (Real.sqrt (Real.pi / α))⁻¹
    refine h.congr fun r ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hsumm_lhs : Summable (fun r : ℕ ↦ (-1 : ℝ) ^ r / (ascPochhammer ℝ (2 * r)).eval (1 + m) *
      ∫ ξ : ℝ, ξ ^ (2 * r) * Real.exp (-α * ξ ^ 2 + 2 * α * x * ξ)) := by
    have h := hsumm_int.mul_left (Real.exp (α * x ^ 2))
    refine h.congr fun r ↦ ?_
    rw [← hterm r, ← mul_assoc, ← Real.exp_add, show α * x ^ 2 + -α * x ^ 2 = 0 by ring,
      Real.exp_zero, one_mul]
  rw [← hsumm_lhs.tsum_mul_left, ← hsumm_G.tsum_mul_left]
  exact tsum_congr hterm

/-- Gaussian convolution of `nearlyCos m` in terms of two-variable Hermite polynomials
`Polynomial.twoVarHermite` for `0 < m` and `0 < α`:
`∫ ξ, nearlyCos m ξ * exp (-α * (x - ξ)^2) =`
`√(π / α) * ∑' r, (-1)^r * H_{2r}(x, 1 / (4 α)) / (1 + m)_{2r}`. -/
theorem integral_nearlyCos_mul_gaussian {m α : ℝ} (hm : 0 < m) (hα : 0 < α) (x : ℝ) :
    ∫ ξ : ℝ, nearlyCos m ξ * Real.exp (-α * (x - ξ) ^ 2) =
      Real.sqrt (Real.pi / α) * ∑' r : ℕ,
        (-1 : ℝ) ^ r * Polynomial.twoVarHermite (2 * r) x (1 / (4 * α)) /
          (ascPochhammer ℝ (2 * r)).eval (1 + m) := by
  rw [integral_nearlyCos_mul_gaussian_eq_tsum_iteratedDeriv hm hα x]
  congr 1
  exact tsum_congr fun r ↦ by rw [Real.iteratedDeriv_exp_sq_div hα.ne' (2 * r) x]

/-! ### 5. Nearly Exponential Derivatives and Eq (33) Erratum -/

/-- Series representation of `complexNearlyExp (m : ℂ) (Complex.I * (x : ℂ))` with Pochhammer
parameter `1 + (m : ℂ)`. -/
theorem hasSum_complexNearlyExp_I_mul {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    HasSum
      (fun r : ℕ ↦ (Complex.I * (x : ℂ)) ^ r / (ascPochhammer ℂ r).eval (1 + (m : ℂ)))
      (complexNearlyExp (m : ℂ) (Complex.I * (x : ℂ))) := by
  have hmC : ∀ k : ℕ, (m : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k ↦ by exact_mod_cast hm k
  rw [add_comm 1 (m : ℂ)]
  exact hasSum_complexNearlyExp hmC (Complex.I * (x : ℂ))

/-- Real-argument Euler cosine formula via `complexNearlyExp`:
`(nearlyCos m x : ℂ) = (exp_m(i x) + exp_m(-i x)) / 2`. -/
theorem nearlyCos_eq_avg_complexNearlyExp {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (nearlyCos m x : ℂ) =
      (complexNearlyExp (m : ℂ) (Complex.I * (x : ℂ)) +
        complexNearlyExp (m : ℂ) (-Complex.I * (x : ℂ))) / 2 := by
  have hmC : ∀ k : ℕ, (m : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k ↦ by exact_mod_cast hm k
  rw [← complexNearlyCos_ofReal, complexNearlyCos_eq_avg_exp hmC]

/-- Real-argument Euler sine formula via `complexNearlyExp`:
`(nearlySin m x : ℂ) = (exp_m(i x) - exp_m(-i x)) / (2 * i)`. -/
theorem nearlySin_eq_avg_complexNearlyExp {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    (nearlySin m x : ℂ) =
      (complexNearlyExp (m : ℂ) (Complex.I * (x : ℂ)) -
        complexNearlyExp (m : ℂ) (-Complex.I * (x : ℂ))) / (2 * Complex.I) := by
  have hmC : ∀ k : ℕ, (m : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k ↦ by exact_mod_cast hm k
  rw [← complexNearlySin_ofReal, complexNearlySin_eq_avg_exp hmC]

/-- Disproof of the middle equality omitting `Re`: at `m = 0`, `k = 1`, `x = 0`,
`deriv (fun t ↦ exp_0(i t)) 0 = i ≠ 0 = cos_0'(0)`. -/
theorem eq33_middle_disproof :
    iteratedDeriv 1 (fun t : ℝ ↦ complexNearlyExp 0 (Complex.I * (t : ℂ))) 0 ≠
      ((iteratedDeriv 1 (nearlyCos 0) 0 : ℝ) : ℂ) := by
  have h1 : (fun t : ℝ ↦ complexNearlyExp 0 (Complex.I * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) := by
    ext t; exact complexNearlyExp_zero_param _
  have h2 : nearlyCos 0 = Real.cos := funext nearlyCos_zero_param
  have hd1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) Complex.I 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I
    exact hlin.cexp.congr_deriv (by simp)
  rw [h1, h2, iteratedDeriv_one, iteratedDeriv_one, hd1.deriv, Real.deriv_cos]
  simp [Complex.I_ne_zero]

/-- Literal right-hand side written with `(k)_r` instead of `(1 + r)_k`. -/
def eq33LiteralRHS (m : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Complex.re (∑' r : ℕ, (-Complex.I) ^ (k + r) *
    (((ascPochhammer ℝ r).eval (k : ℝ) * x ^ r /
      (ascPochhammer ℝ (r + k)).eval (1 + m) : ℝ) : ℂ))

/-- Defining formula for `eq33LiteralRHS`. -/
theorem eq33LiteralRHS_def (m : ℝ) (k : ℕ) (x : ℝ) :
    eq33LiteralRHS m k x = Complex.re (∑' r : ℕ, (-Complex.I) ^ (k + r) *
      (((ascPochhammer ℝ r).eval (k : ℝ) * x ^ r /
        (ascPochhammer ℝ (r + k)).eval (1 + m) : ℝ) : ℂ)) := by rfl

/-- Disproof of the literal series written with `(k)_r` instead of `(1 + r)_k`:
at `m = 0`, `k = 2`, `x = 0`, `iteratedDeriv 2 (nearlyCos 0) 0 = -1 ≠ -1 / 2`. -/
theorem eq33_literal_disproof :
    iteratedDeriv 2 (nearlyCos 0) 0 ≠ eq33LiteralRHS 0 2 0 := by
  have hd : deriv Real.cos = fun t : ℝ ↦ -Real.sin t := funext fun _ ↦ Real.deriv_cos
  have hns : deriv (fun t : ℝ ↦ -Real.sin t) 0 = -Real.cos 0 :=
    (Real.hasDerivAt_sin 0).neg.deriv
  have hlhs : iteratedDeriv 2 (nearlyCos 0) 0 = -1 := by
    rw [funext nearlyCos_zero_param, iteratedDeriv_succ, iteratedDeriv_one, hd, hns,
      Real.cos_zero]
  have hrhs : eq33LiteralRHS 0 2 0 = -1 / 2 := by
    rw [eq33LiteralRHS_def, tsum_eq_single 0]
    · norm_num [ascPochhammer_eval_one, Nat.factorial]
    · intro r hr; simp [zero_pow hr]
  rw [hlhs, hrhs]; norm_num

private def nearlyExpDerivCore (m : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (k ! : ℂ) * Complex.Gamma (m + 1) *
    Complex.regularizedHGFun {(k : ℂ) + 1} {m + 1 + (k : ℂ)} z

private lemma hasDerivAt_nearlyExpDerivCore (m : ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (nearlyExpDerivCore m k) (nearlyExpDerivCore m (k + 1) z) z := by
  have hdiff : HasDerivAt (Complex.regularizedHGFun {(k : ℂ) + 1} {m + 1 + (k : ℂ)})
      (deriv (Complex.regularizedHGFun {(k : ℂ) + 1} {m + 1 + (k : ℂ)}) z) z :=
    ((Complex.analyticOnNhd_regularizedHGFun_of_card_le
      (a := {(k : ℂ) + 1}) (b := {m + 1 + (k : ℂ)}) (by simp) z (Set.mem_univ z))
      |>.differentiableAt).hasDerivAt
  have hd_sum := Complex.hasSum_deriv_regularizedHGFun
    (a := {(k : ℂ) + 1}) (b := {m + 1 + (k : ℂ)}) (by simp) z
  have hrhs_sum := (Complex.hasSum_regularizedHGFun
    (a := {((k + 1 : ℕ) : ℂ) + 1}) (b := {m + 1 + ((k + 1 : ℕ) : ℂ)})
    (by simp) z).mul_left ((k : ℂ) + 1)
  have hd_eq : deriv (Complex.regularizedHGFun {(k : ℂ) + 1} {m + 1 + (k : ℂ)}) z =
      ((k : ℂ) + 1) * Complex.regularizedHGFun
        {((k + 1 : ℕ) : ℂ) + 1} {m + 1 + ((k + 1 : ℕ) : ℂ)} z := by
    refine hd_sum.unique (hrhs_sum.congr_fun fun r ↦ ?_)
    simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
      Nat.cast_add, Nat.cast_one]
    have hpoch : (ascPochhammer ℂ (r + 1)).eval ((k : ℂ) + 1) =
        ((k : ℂ) + 1) * (ascPochhammer ℂ r).eval ((k : ℂ) + 1 + 1) := by
      have h1 : (X + 1 : ℂ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℂ) := by simp
      rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp
    have hfac : ((r + 1)! : ℂ) = ((r : ℂ) + 1) * (r ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hr1 : ((r : ℂ) + 1) ≠ 0 := by norm_cast
    have hgam : m + 1 + (k : ℂ) + ((r : ℂ) + 1) = m + 1 + ((k : ℂ) + 1) + (r : ℂ) := by ring
    rw [hpoch, hfac, hgam]
    field_simp [hr1]
  refine (hdiff.const_mul ((k ! : ℂ) * Complex.Gamma (m + 1))).congr_deriv ?_
  change (k ! : ℂ) * Complex.Gamma (m + 1) *
      deriv (Complex.regularizedHGFun {(k : ℂ) + 1} {m + 1 + (k : ℂ)}) z =
    nearlyExpDerivCore m (k + 1) z
  rw [hd_eq]
  dsimp only [nearlyExpDerivCore]
  rw [Nat.factorial_succ]; push_cast; ring

private lemma nearlyExpDerivCore_zero {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (z : ℂ) :
    nearlyExpDerivCore m 0 z = complexNearlyExp m z := by
  dsimp only [nearlyExpDerivCore]
  rw [Nat.factorial_zero, Nat.cast_zero, zero_add, add_zero, Nat.cast_one, one_mul]
  have hsum := (Complex.hasSum_regularizedHGFun (a := {1}) (b := {m + 1}) (by simp) z).mul_left
    (Complex.Gamma (m + 1))
  refine hsum.unique ((hasSum_complexNearlyExp hm z).congr_fun fun r ↦ ?_)
  have hm' : ∀ k : ℕ, m + 1 ≠ -(k : ℂ) := fun k hk ↦ hm k (by linear_combination hk)
  have hG : Complex.Gamma (m + 1) ≠ 0 := Complex.Gamma_ne_zero hm'
  have hGr : Complex.Gamma (m + 1 + (r : ℂ)) =
      (ascPochhammer ℂ r).eval (m + 1) * Complex.Gamma (m + 1) :=
    (div_eq_iff hG).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := r) (m + 1) hm')
  rw [Complex.regularizedHGFunCoeff_one_singleton, hGr]
  field_simp [hG]

private lemma hasSum_nearlyExpDerivCore {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0)
    (k : ℕ) (z : ℂ) :
    HasSum
      (fun r : ℕ ↦ (ascPochhammer ℂ k).eval (1 + (r : ℂ)) /
        (ascPochhammer ℂ (r + k)).eval (m + 1) * z ^ r)
      (nearlyExpDerivCore m k z) := by
  dsimp only [nearlyExpDerivCore]
  have hreg := (Complex.hasSum_regularizedHGFun
    (a := {(k : ℂ) + 1}) (b := {m + 1 + (k : ℂ)}) (by simp) z).mul_left
    ((k ! : ℂ) * Complex.Gamma (m + 1))
  refine hreg.congr_fun fun r ↦ ?_
  have hm' : ∀ j : ℕ, m + 1 ≠ -(j : ℂ) := fun j hj ↦ hm j (by linear_combination hj)
  have hG : Complex.Gamma (m + 1) ≠ 0 := Complex.Gamma_ne_zero hm'
  have hG_rk : Complex.Gamma (m + 1 + (k : ℂ) + (r : ℂ)) =
      (ascPochhammer ℂ (r + k)).eval (m + 1) * Complex.Gamma (m + 1) := by
    rw [show m + 1 + (k : ℂ) + (r : ℂ) = m + 1 + ((r + k : ℕ) : ℂ) by push_cast; ring]
    exact (div_eq_iff hG).mp (Complex.Gamma_add_nat_div_Gamma_eq (n := r + k) (m + 1) hm')
  have hfac : (k ! : ℂ) * (ascPochhammer ℂ r).eval ((k : ℂ) + 1) =
      (r ! : ℂ) * (ascPochhammer ℂ k).eval (1 + (r : ℂ)) := by
    have h1 : (((k + r)! : ℕ) : ℂ) = (k ! : ℂ) * (ascPochhammer ℂ r).eval ((k : ℂ) + 1) := by
      exact_mod_cast (factorial_mul_ascPochhammer ℝ k r).symm
    have h2 : (((r + k)! : ℕ) : ℂ) = (r ! : ℂ) * (ascPochhammer ℂ k).eval (1 + (r : ℂ)) := by
      rw [add_comm 1 (r : ℂ)]
      exact_mod_cast (factorial_mul_ascPochhammer ℝ r k).symm
    rw [← h1, add_comm k r, h2]
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
  rw [hG_rk]
  have hr_ne : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hmul : (k ! : ℂ) * Complex.Gamma (m + 1) *
      ((ascPochhammer ℂ r).eval ((k : ℂ) + 1) /
        ((r ! : ℂ) * ((ascPochhammer ℂ (r + k)).eval (m + 1) * Complex.Gamma (m + 1))) *
        z ^ r) =
      ((k ! : ℂ) * (ascPochhammer ℂ r).eval ((k : ℂ) + 1)) /
        ((r ! : ℂ) * (ascPochhammer ℂ (r + k)).eval (m + 1)) * z ^ r := by
    field_simp [hG, hr_ne]
  rw [hmul, hfac]
  field_simp [hr_ne]

private lemma hasDerivAt_complexNearlyExp_I_mul_chain (m : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Complex.I ^ n * nearlyExpDerivCore m n (Complex.I * (s : ℂ)))
      (Complex.I ^ (n + 1) * nearlyExpDerivCore m (n + 1) (Complex.I * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have hcore := (hasDerivAt_nearlyExpDerivCore m n (Complex.I * (t : ℂ))).comp t hlin
  exact (hcore.const_mul (Complex.I ^ n)).congr_deriv (by rw [pow_succ]; ring)

/-- Repaired higher-derivative identity linking `iteratedDeriv k (nearlyCos m) x` to the real
part of `iteratedDeriv k (fun t ↦ complexNearlyExp (m : ℂ) (Complex.I * (t : ℂ))) x`. -/
theorem iteratedDeriv_nearlyCos_eq_re_complexNearlyExp {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (nearlyCos m) x =
      Complex.re (iteratedDeriv k (fun t : ℝ ↦ complexNearlyExp (m : ℂ) (Complex.I * (t : ℂ)))
        x) := by
  have hmC : ∀ j : ℕ, (m : ℂ) + 1 + (j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast hm j
  let F : ℕ → ℝ → ℂ := fun n t ↦
    Complex.I ^ n * nearlyExpDerivCore (m : ℂ) n (Complex.I * (t : ℂ))
  have hF : ∀ n t, HasDerivAt (F n) (F (n + 1) t) t :=
    hasDerivAt_complexNearlyExp_I_mul_chain (m : ℂ)
  have h0_pt : ∀ t : ℝ, F 0 t = complexNearlyExp (m : ℂ) (Complex.I * (t : ℂ)) := fun t ↦ by
    dsimp only [F]; rw [pow_zero, one_mul, nearlyExpDerivCore_zero hmC]
  have h0_fun : F 0 = fun t : ℝ ↦ complexNearlyExp (m : ℂ) (Complex.I * (t : ℂ)) := funext h0_pt
  have hre_eq : (fun t : ℝ ↦ (F 0 t).re) = nearlyCos m := by
    ext t
    rw [h0_pt t, complexNearlyExp_I_mul hmC (t : ℂ), complexNearlyCos_ofReal,
      complexNearlySin_ofReal]
    simp
  have hid := iteratedDeriv_re_of_chain hF k x
  rw [hre_eq, h0_fun] at hid
  exact hid

private lemma hasSum_complexNearlyExp_I_mul_iteratedDeriv {m : ℝ}
    (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (k : ℕ) (x : ℝ) :
    HasSum
      (fun r : ℕ ↦ Complex.I ^ (k + r) *
        (((ascPochhammer ℝ k).eval (1 + (r : ℝ)) /
          (ascPochhammer ℝ (r + k)).eval (1 + m) * x ^ r : ℝ) : ℂ))
      (Complex.I ^ k * nearlyExpDerivCore (m : ℂ) k (Complex.I * (x : ℂ))) := by
  have hmC : ∀ j : ℕ, (m : ℂ) + 1 + (j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast hm j
  refine ((hasSum_nearlyExpDerivCore hmC k (Complex.I * (x : ℂ))).mul_left
    (Complex.I ^ k)).congr_fun fun r ↦ ?_
  push_cast [ofReal_ascPochhammer_eval]
  rw [add_comm 1 (m : ℂ), mul_pow, pow_add Complex.I k r]
  ring

/-- Repaired higher-derivative series for `nearlyCos m` in terms of `Complex.I ^ (k + r)` and the
rising Pochhammer factor `(1 + r)_k`. -/
theorem iteratedDeriv_nearlyCos_eq_re_tsum {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (nearlyCos m) x =
      Complex.re (∑' r : ℕ, Complex.I ^ (k + r) *
        (((ascPochhammer ℝ k).eval (1 + (r : ℝ)) /
          (ascPochhammer ℝ (r + k)).eval (1 + m) * x ^ r : ℝ) : ℂ)) := by
  have hmC : ∀ j : ℕ, (m : ℂ) + 1 + (j : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast hm j
  let F : ℕ → ℝ → ℂ := fun n t ↦
    Complex.I ^ n * nearlyExpDerivCore (m : ℂ) n (Complex.I * (t : ℂ))
  have hC : ∀ n t, iteratedDeriv n (F 0) t = F n t := fun n ↦ by
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [iteratedDeriv_succ, funext ih]
      exact (hasDerivAt_complexNearlyExp_I_mul_chain (m : ℂ) n t).deriv
  have h0_fun : F 0 = fun t : ℝ ↦ complexNearlyExp (m : ℂ) (Complex.I * (t : ℂ)) :=
    funext fun t ↦ by dsimp only [F]; rw [pow_zero, one_mul, nearlyExpDerivCore_zero hmC]
  rw [iteratedDeriv_nearlyCos_eq_re_complexNearlyExp hm k x, ← h0_fun, hC k x,
    (hasSum_complexNearlyExp_I_mul_iteratedDeriv hm k x).tsum_eq]

/-- Repaired higher-derivative series matching the conjugate sign convention
`(-Complex.I) ^ (k + r)` with the corrected numerator `(1 + r)_k`. -/
theorem iteratedDeriv_nearlyCos_eq_re_tsum_neg_I {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (k : ℕ) (x : ℝ) :
    iteratedDeriv k (nearlyCos m) x =
      Complex.re (∑' r : ℕ, (-Complex.I) ^ (k + r) *
        (((ascPochhammer ℝ k).eval (1 + (r : ℝ)) /
          (ascPochhammer ℝ (r + k)).eval (1 + m) * x ^ r : ℝ) : ℂ)) := by
  have hsum := hasSum_complexNearlyExp_I_mul_iteratedDeriv hm k x
  have hconj : HasSum (fun r : ℕ ↦ (-Complex.I) ^ (k + r) *
      (((ascPochhammer ℝ k).eval (1 + (r : ℝ)) /
        (ascPochhammer ℝ (r + k)).eval (1 + m) * x ^ r : ℝ) : ℂ))
      (Complex.conjCLE (∑' r : ℕ, Complex.I ^ (k + r) *
        (((ascPochhammer ℝ k).eval (1 + (r : ℝ)) /
          (ascPochhammer ℝ (r + k)).eval (1 + m) * x ^ r : ℝ) : ℂ))) := by
    refine (hsum.summable.hasSum.map Complex.conjCLE Complex.conjCLE.continuous).congr_fun
      fun r ↦ ?_
    simp only [Function.comp_apply, Complex.conjCLE_apply, map_mul, map_pow, Complex.conj_I,
      Complex.conj_ofReal]
  rw [iteratedDeriv_nearlyCos_eq_re_tsum hm k x, hconj.tsum_eq]
  simp

/-! ### 6. Hypergeometric `₁F₂` Series, Lommel Bridge, and Generalized Bessel ODE -/

private lemma half_add_one_ne_zero_C {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (n : ℕ) :
    (m + 1) / 2 + (n : ℂ) ≠ 0 := fun h ↦ hm (2 * n) (by push_cast; linear_combination 2 * h)

private lemma half_add_two_ne_zero_C {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0) (n : ℕ) :
    (m + 2) / 2 + (n : ℂ) ≠ 0 := fun h ↦ hm (2 * n + 1) (by push_cast; linear_combination 2 * h)

/-- Convergent `₁F₂`-style series expansion of `complexNearlyCos m z`. -/
theorem hasSum_complexNearlyCos_hypergeometric {m : ℂ} (hm : ∀ k : ℕ, m + 1 + (k : ℂ) ≠ 0)
    (z : ℂ) :
    HasSum
      (fun n : ℕ ↦ (ascPochhammer ℂ n).eval 1 /
        ((ascPochhammer ℂ n).eval ((m + 1) / 2) * (ascPochhammer ℂ n).eval ((m + 2) / 2)) *
        ((-z ^ 2 / 4) ^ n / (n ! : ℂ)))
      (complexNearlyCos m z) := by
  rw [complexNearlyCos_eq_hypergeometric1F2]
  have h := Complex.hasSum_hypergeometric1F2 1
    (half_add_one_ne_zero_C hm) (half_add_two_ne_zero_C hm) (-z ^ 2 / 4)
  refine h.congr_fun fun n ↦ ?_
  ring

/-- Convergent `₁F₂`-style real series expansion of `nearlyCos m x`. -/
theorem hasSum_nearlyCos_hypergeometric {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ (ascPochhammer ℝ n).eval 1 /
        ((ascPochhammer ℝ n).eval ((m + 1) / 2) * (ascPochhammer ℝ n).eval ((m + 2) / 2)) *
        ((-x ^ 2 / 4) ^ n / (n ! : ℝ)))
      (nearlyCos m x) := by
  have hmC : ∀ k : ℕ, (m : ℂ) + 1 + (k : ℂ) ≠ 0 := fun k ↦ by exact_mod_cast hm k
  have hC := hasSum_complexNearlyCos_hypergeometric hmC (x : ℂ)
  rw [complexNearlyCos_ofReal] at hC
  refine (Complex.hasSum_re hC).congr_fun fun n ↦ ?_
  have heq : (ascPochhammer ℂ n).eval 1 /
      ((ascPochhammer ℂ n).eval (((m : ℂ) + 1) / 2) *
        (ascPochhammer ℂ n).eval (((m : ℂ) + 2) / 2)) *
      ((-(x : ℂ) ^ 2 / 4) ^ n / (n ! : ℂ)) =
      (((ascPochhammer ℝ n).eval 1 /
        ((ascPochhammer ℝ n).eval ((m + 1) / 2) *
          (ascPochhammer ℝ n).eval ((m + 2) / 2)) *
        ((-x ^ 2 / 4) ^ n / (n ! : ℝ)) : ℝ) : ℂ) := by
    push_cast [ofReal_ascPochhammer_eval]; rfl
  rw [heq, Complex.ofReal_re]

/-- Real `₁F₂`-style series expansion of `nearlyCos m x`. -/
theorem nearlyCos_eq_tsum_hypergeometric {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0)
    (x : ℝ) :
    nearlyCos m x = ∑' n : ℕ, (ascPochhammer ℝ n).eval 1 /
      ((ascPochhammer ℝ n).eval ((m + 1) / 2) * (ascPochhammer ℝ n).eval ((m + 2) / 2)) *
      ((-x ^ 2 / 4) ^ n / (n ! : ℝ)) :=
  (hasSum_nearlyCos_hypergeometric hm x).tsum_eq.symm

/-- Lommel bridge for `1 < m` and `0 < x`:
`nearlyCos m x = m * (m - 1) * x ^ ((1 - 2 * m) / 2) * Real.lommelS (m - 3 / 2) (1 / 2) x`. -/
theorem nearlyCos_eq_lommelS {m : ℝ} (hm : 1 < m) {x : ℝ} (hx : 0 < x) :
    nearlyCos m x =
      m * (m - 1) * x ^ ((1 - 2 * m) / 2) * Real.lommelS (m - 3 / 2) (1 / 2) x := by
  rw [Real.lommelS_def, nearlyCos_eq_hypergeometric1F2]
  have hp : x ^ ((1 - 2 * m) / 2) * x ^ (m - 3 / 2 + 1) = 1 := by
    rw [← Real.rpow_add hx, show (1 - 2 * m) / 2 + (m - 3 / 2 + 1) = 0 by ring, Real.rpow_zero]
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  rw [show (m - 3 / 2 - 1 / 2 + 1) = m - 1 by ring,
    show (m - 3 / 2 + 1 / 2 + 1) = m by ring,
    show (m - 3 / 2 - 1 / 2 + 3) / 2 = (m + 1) / 2 by ring,
    show (m - 3 / 2 + 1 / 2 + 3) / 2 = (m + 2) / 2 by ring,
    show -(x ^ 2 / 4) = -x ^ 2 / 4 by ring]
  calc Real.hypergeometric1F2 1 ((m + 1) / 2) ((m + 2) / 2) (-x ^ 2 / 4)
      = (m * (m - 1) / ((m - 1) * m)) * (x ^ ((1 - 2 * m) / 2) * x ^ (m - 3 / 2 + 1)) *
          Real.hypergeometric1F2 1 ((m + 1) / 2) ((m + 2) / 2) (-x ^ 2 / 4) := by
        rw [hp, show m * (m - 1) / ((m - 1) * m) = 1 by field_simp [hm0, hm1], one_mul, one_mul]
    _ = _ := by ring

/-- Generalized Bessel-type ODE on `(0, ∞)` for `1 < m`, derived directly from `Real.lommelS_ode`
via `nearlyCos_eq_lommelS`. -/
theorem nearlyCos_ode_of_one_lt_of_pos {m : ℝ} (hm : 1 < m) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (nearlyCos m)) x + 2 * m * x * deriv (nearlyCos m) x +
      (m ^ 2 - m + x ^ 2) * nearlyCos m x = m * (m - 1) := by
  have h₁ : ∀ n : ℕ, ((m - 3 / 2) - 1 / 2 + 1) + 2 * (n : ℝ) ≠ 0 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂ : ∀ n : ℕ, ((m - 3 / 2) + 1 / 2 + 1) + 2 * (n : ℝ) ≠ 0 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₁' : ∀ n : ℕ, ((m - 3 / 2) - 1 / 2 + 3) / 2 + (n : ℝ) ≠ 0 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂' : ∀ n : ℕ, ((m - 3 / 2) + 1 / 2 + 3) / 2 + (n : ℝ) ≠ 0 := fun n ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let s : ℝ → ℝ := Real.lommelS (m - 3 / 2) (1 / 2)
  let c : ℝ → ℝ := nearlyCos m
  let α : ℝ := (1 - 2 * m) / 2
  let C : ℝ := m * (m - 1)
  have hs0 : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ s t := fun t ht ↦
    (Real.hasDerivAt_lommelS ht h₁' h₂').differentiableAt
  have hs1 : DifferentiableAt ℝ (deriv s) x :=
    (Real.hasDerivAt_deriv_lommelS hx h₁ h₂).differentiableAt
  have hc1_eq : deriv c =ᶠ[𝓝 x]
      fun t : ℝ ↦ C * (α * t ^ (α - 1) * s t + t ^ α * deriv s t) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have hsub : c =ᶠ[𝓝 t] fun u : ℝ ↦ C * u ^ α * s u := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      exact nearlyCos_eq_lommelS hm hu
    have hp : HasDerivAt (fun u : ℝ ↦ C * u ^ α) (C * (α * t ^ (α - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul C
    have hprod := (hp.mul (hs0 t ht).hasDerivAt).congr_of_eventuallyEq hsub
    exact (hprod.congr_deriv (by ring)).deriv
  have hc1_val : deriv c x = C * (α * x ^ (α - 1) * s x + x ^ α * deriv s x) :=
    hc1_eq.eq_of_nhds
  have hc2_val : deriv (deriv c) x =
      C * (α * (α - 1) * x ^ (α - 2) * s x + 2 * α * x ^ (α - 1) * deriv s x +
        x ^ α * deriv (deriv s) x) := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ α * t ^ (α - 1)) (α * ((α - 1) * x ^ (α - 2))) x := by
      simpa [show α - 1 - 1 = α - 2 by ring] using
        (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hx.ne')).const_mul α
    have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * x ^ (α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hd := ((hp1.mul (hs0 x hx).hasDerivAt).add (hp2.mul hs1.hasDerivAt)).const_mul C
    exact ((hd.congr_of_eventuallyEq hc1_eq).congr_deriv (by ring)).deriv
  have hc0_val : c x = C * x ^ α * s x := nearlyCos_eq_lommelS hm hx
  have hlom := Real.lommelS_ode (μ := m - 3 / 2) (ν := 1 / 2) hx h₁ h₂
  change x ^ 2 * deriv (deriv s) x + x * deriv s x + (x ^ 2 - (1 / 2) ^ 2) * s x =
    x ^ (m - 3 / 2 + 1) at hlom
  have hx1 : x * x ^ (α - 1) = x ^ α := by
    calc x * x ^ (α - 1) = x ^ (1 : ℝ) * x ^ (α - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (α - 1)) := (Real.rpow_add hx _ _).symm
      _ = x ^ α := by ring_nf
  have hx2 : x ^ 2 * x ^ (α - 2) = x ^ α := by
    calc x ^ 2 * x ^ (α - 2) = x ^ (2 : ℝ) * x ^ (α - 2) := by rw [Real.rpow_two]
      _ = x ^ (2 + (α - 2)) := (Real.rpow_add hx _ _).symm
      _ = x ^ α := by ring_nf
  have hxpow : C * x ^ α * x ^ (m - 3 / 2 + 1) = C := by
    rw [mul_assoc, ← Real.rpow_add hx, show α + (m - 3 / 2 + 1) = 0 by dsimp only [α]; ring,
      Real.rpow_zero, mul_one]
  have hcoef_s : C * (x ^ α * ((α * (α - 1) + 2 * m * α + (m ^ 2 - m + x ^ 2)) * s x)) =
      C * x ^ α * ((x ^ 2 - (1 / 2 : ℝ) ^ 2) * s x) := by
    dsimp only [α]; ring
  have hcoef_ds : C * (x ^ α * ((2 * α + 2 * m) * x * deriv s x)) =
      C * x ^ α * (x * deriv s x) := by
    dsimp only [α]; ring
  calc x ^ 2 * deriv (deriv c) x + 2 * m * x * deriv c x + (m ^ 2 - m + x ^ 2) * c x
      = C * ((α * (α - 1) * (x ^ 2 * x ^ (α - 2)) * s x +
          2 * α * x * (x * x ^ (α - 1)) * deriv s x + x ^ α * (x ^ 2 * deriv (deriv s) x)) +
          2 * m * (α * (x * x ^ (α - 1)) * s x + x ^ α * (x * deriv s x)) +
          (m ^ 2 - m + x ^ 2) * x ^ α * s x) := by
        rw [hc2_val, hc1_val, hc0_val]; ring
    _ = C * (x ^ α * (x ^ 2 * deriv (deriv s) x)) +
          C * (x ^ α * ((2 * α + 2 * m) * x * deriv s x)) +
          C * (x ^ α * ((α * (α - 1) + 2 * m * α + (m ^ 2 - m + x ^ 2)) * s x)) := by
        rw [hx1, hx2]; ring
    _ = C * x ^ α * (x ^ 2 * deriv (deriv s) x + x * deriv s x +
          (x ^ 2 - (1 / 2 : ℝ) ^ 2) * s x) := by
        rw [hcoef_s, hcoef_ds]; ring
    _ = C := by rw [hlom, hxpow]

/-- Generalized Bessel-type ODE satisfied globally for all `x : ℝ` and all parameters
`m : ℝ` avoiding nonpositive integers `m + 1 + k ≠ 0`:
`x ^ 2 * z'' + 2 * m * x * z' + (m ^ 2 - m + x ^ 2) * z = m * (m - 1)`. -/
theorem nearlyCos_ode {m : ℝ} (hm : ∀ k : ℕ, m + 1 + (k : ℝ) ≠ 0) (x : ℝ) :
    x ^ 2 * deriv (deriv (nearlyCos m)) x + 2 * m * x * deriv (nearlyCos m) x +
      (m ^ 2 - m + x ^ 2) * nearlyCos m x = m * (m - 1) := by
  have hc0 : DifferentiableAt ℝ (nearlyCos m) x :=
    (contDiff_nearlyCos hm).differentiable (by simp) x
  have hc1 : DifferentiableAt ℝ (deriv (nearlyCos m)) x := differentiableAt_deriv_nearlyCos hm x
  have hs0 : DifferentiableAt ℝ (nearlySin m) x :=
    (contDiff_nearlySin hm).differentiable (by simp) x
  have hL : HasDerivAt (fun t : ℝ ↦ t * deriv (nearlyCos m) t)
      (1 * deriv (nearlyCos m) x + x * deriv (deriv (nearlyCos m)) x) x :=
    (hasDerivAt_id x).mul hc1.hasDerivAt
  have hR : HasDerivAt (fun t : ℝ ↦ -t * nearlySin m t - m * (nearlyCos m t - 1))
      ((-1) * nearlySin m x + (-x) * deriv (nearlySin m) x - m * deriv (nearlyCos m) x) x := by
    have hA : HasDerivAt (fun t : ℝ ↦ -t * nearlySin m t)
        ((-1) * nearlySin m x + (-x) * deriv (nearlySin m) x) x :=
      ((hasDerivAt_id x).neg).mul hs0.hasDerivAt
    have hB : HasDerivAt (fun t : ℝ ↦ m * (nearlyCos m t - 1)) (m * deriv (nearlyCos m) x) x :=
      (hc0.hasDerivAt.sub_const 1).const_mul m
    exact hA.sub hB
  rw [funext (mul_deriv_nearlyCos hm)] at hL
  linear_combination x * hL.unique hR - x * mul_deriv_nearlySin hm x +
    (m - 1) * mul_deriv_nearlyCos hm x

/-- Specialization of `nearlyCos_ode` at `m = 2`, recovering Eq (27) line 1. -/
theorem nearlyCos_two_ode_of_ode (x : ℝ) :
    x ^ 2 * deriv (deriv (nearlyCos 2)) x + 4 * x * deriv (nearlyCos 2) x +
      (2 + x ^ 2) * nearlyCos 2 x - 2 = 0 := by
  have h := nearlyCos_ode (add_one_add_natCast_ne_zero_of_nonneg (m := 2) (by norm_num)) x
  linarith

/-- Specialization of `nearlyCos_ode` at `m = 3`, recovering Eq (27) line 2. -/
theorem nearlyCos_three_ode_of_ode (x : ℝ) :
    x * (x ^ 2 * deriv (deriv (nearlyCos 3)) x + 6 * x * deriv (nearlyCos 3) x +
      (6 + x ^ 2) * nearlyCos 3 x - 6) = 0 := by
  have h := nearlyCos_ode (add_one_add_natCast_ne_zero_of_nonneg (m := 3) (by norm_num)) x
  have h' : x ^ 2 * deriv (deriv (nearlyCos 3)) x + 6 * x * deriv (nearlyCos 3) x +
      (6 + x ^ 2) * nearlyCos 3 x - 6 = 0 := by linarith
  rw [h', mul_zero]

/-- At `m = 0`, `nearlyCos 0 = Real.cos` satisfies the classical harmonic oscillator ODE
everywhere on `ℝ`. -/
theorem deriv_deriv_nearlyCos_zero_add (x : ℝ) :
    deriv (deriv (nearlyCos 0)) x + nearlyCos 0 x = 0 := by
  have hd : deriv Real.cos = fun t : ℝ ↦ -Real.sin t := funext fun _ ↦ Real.deriv_cos
  have hns : deriv (fun t : ℝ ↦ -Real.sin t) x = -Real.cos x :=
    (Real.hasDerivAt_sin x).neg.deriv
  rw [funext nearlyCos_zero_param, hd, hns]
  ring

end Papers.arxiv_2410_22850

end
