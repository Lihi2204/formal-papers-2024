module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Special Sequence for Asymptotic Bounds on Bell Numbers

This module formalizes the auxiliary rational-exponential function
$$Q(x) = 1 - e^{-x} \frac{1 - \frac{3}{2x} - \frac{10}{x^2} - \frac{9}{x^3} + \frac{1}{x^4}}
  {12 \left(1 + \frac{1}{x}\right)^3}$$
and the sequence $q_n = Q(W_0(n + 1))$ evaluated at the principal branch $W_0$ of the Lambert $W$
function from Section 2.3 of `arXiv:2408.14182`, establishing the exact integer threshold
$W_0(n + 1) \ge 5 \iff n \ge 742$, two-sided and quadratic-exponential bounds on $Q(x)$ and $q_n$,
the derivative bound $|Q'(x)| \le e^{-x} / 10$ for $x \ge 5$, and the first-difference estimate
$|q_{n+1} - q_n| \le \frac{e^{-W_0(n+1)}}{10(n+1)}$.

## Main declarations

* `bellAuxQ`, `bellAuxQ_def`: the auxiliary rational-exponential function $Q(x)$.
* `bellSeqQ`, `bellSeqQ_def`: the special sequence $q_n = Q(W_0(n + 1))$.
* `five_le_lambertW_nat_add_one_iff`, `five_le_lambertW_743`: exact threshold
  equivalence $5 \le W_0(n + 1) \iff 742 \le n$ and concrete witness $5 \le W_0(743)$.
* `bellAuxQ_le_one`, `one_sub_exp_neg_div_twelve_le_bellAuxQ`,
  `bellAuxQ_add_mul_exp_le_one`: pointwise upper and lower bounds on $Q(x)$ for $x \ge 5$.
* `differentiableAt_bellAuxQ`, `abs_deriv_bellAuxQ_le`: differentiability of $Q$ on
  $(0, \infty)$ and derivative bound $|Q'(x)| \le e^{-x} / 10$ for $x \ge 5$.
* `bellSeqQ_le_one`, `one_sub_exp_neg_div_twelve_le_bellSeqQ`,
  `bellSeqQ_add_mul_exp_le_one`, `abs_bellSeqQ_succ_sub_le`: corresponding bounds and
  successive-difference estimate for $q_n$ whenever $5 \le W_0(n + 1)$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`,
  Section 2.3, lines 326–370):
  - Line 328: `bellAuxQ`, `bellAuxQ_def`, `bellSeqQ`, `bellSeqQ_def`.
  - Line 331: `five_le_lambertW_nat_add_one_iff`, `five_le_lambertW_743`.
  - `\label{eq:q0}` (lines 332–333, 338–340): `bellAuxQ_le_one`,
    `one_sub_exp_neg_div_twelve_le_bellAuxQ`, `bellSeqQ_le_one`,
    `one_sub_exp_neg_div_twelve_le_bellSeqQ`.
  - `\label{eq:q1}` (lines 334, 342–347): `bellAuxQ_add_mul_exp_le_one`,
    `bellSeqQ_add_mul_exp_le_one`.
  - `\label{eq:q2}` (lines 335, 349–368): `differentiableAt_bellAuxQ`,
    `abs_deriv_bellAuxQ_le`, `abs_bellSeqQ_succ_sub_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_14182

open Filter Real Set
open scoped Topology

/-! ### Definitions -/

/-- Auxiliary rational-exponential function
$Q(x) = 1 - e^{-x} \frac{1 - \frac{3}{2x} - \frac{10}{x^2} - \frac{9}{x^3} + \frac{1}{x^4}}
{12 (1 + \frac{1}{x})^3}$ governing the second-order saddle-point approximation to the Bell
numbers. -/
def bellAuxQ (x : ℝ) : ℝ :=
  1 - Real.exp (-x) *
    ((1 - 3 / (2 * x) - 10 / x ^ 2 - 9 / x ^ 3 + 1 / x ^ 4) / (12 * (1 + 1 / x) ^ 3))

/-- Definitional unfolding of `bellAuxQ`. -/
theorem bellAuxQ_def (x : ℝ) :
    bellAuxQ x = 1 - Real.exp (-x) *
      ((1 - 3 / (2 * x) - 10 / x ^ 2 - 9 / x ^ 3 + 1 / x ^ 4) / (12 * (1 + 1 / x) ^ 3)) := by
  rfl

/-- Special sequence $q_n = Q(W_0(n + 1))$ approximating the normalized Bell numbers via the
principal branch $W_0$ of the Lambert $W$ function. -/
def bellSeqQ (n : ℕ) : ℝ :=
  bellAuxQ (Real.lambertW ((n : ℝ) + 1))

/-- Definitional unfolding of `bellSeqQ`. -/
theorem bellSeqQ_def (n : ℕ) :
    bellSeqQ n = bellAuxQ (Real.lambertW ((n : ℝ) + 1)) := by
  rfl

/-! ### Threshold characterization -/

private lemma exp_five_bounds : 148.412 < Real.exp 5 ∧ Real.exp 5 < 148.416 := by
  have he_gt : 2.71828 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 2.71829 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_nat_mul 1 5]
  have hpow_gt : (2.71828 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
    pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have hpow_lt : Real.exp 1 ^ 5 < (2.71829 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
  rw [hexp5]
  exact ⟨lt_trans (by norm_num) hpow_gt, lt_trans hpow_lt (by norm_num)⟩

/-- Exact natural-number threshold for $W_0(n + 1) \ge 5$: for every $n \in \mathbb{N}$,
$5 \le W_0(n + 1)$ if and only if $742 \le n$. -/
theorem five_le_lambertW_nat_add_one_iff (n : ℕ) :
    5 ≤ Real.lambertW ((n : ℝ) + 1) ↔ 742 ≤ n := by
  have hx : -Real.exp (-1) ≤ (n : ℝ) + 1 := by
    linarith [Real.exp_pos (-1), Nat.cast_nonneg (α := ℝ) n]
  rw [Real.le_lambertW_iff hx (by norm_num)]
  obtain ⟨hgt, hlt⟩ := exp_five_bounds
  constructor
  · intro h
    have hreal : (741 : ℝ) < (n : ℝ) := by linarith
    have hnat : 741 < n := by exact_mod_cast hreal
    omega
  · intro hn
    have hcast : (742 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith

/-- Concrete non-vacuity witness at the sharp threshold $n = 742$: $5 \le W_0(743)$. -/
theorem five_le_lambertW_743 : 5 ≤ Real.lambertW 743 := by
  have h := (five_le_lambertW_nat_add_one_iff 742).mpr le_rfl
  norm_num at h
  exact h

/-! ### Rational form and real-argument bounds on `bellAuxQ` -/

private def bellAuxNum (x : ℝ) : ℝ :=
  2 * x ^ 4 - 3 * x ^ 3 - 20 * x ^ 2 - 18 * x + 2

private def bellAuxDen (x : ℝ) : ℝ :=
  24 * x * (x + 1) ^ 3

private lemma bellAuxQ_eq_rat {x : ℝ} (hx : 0 < x) :
    bellAuxQ x = 1 - Real.exp (-x) * (bellAuxNum x / bellAuxDen x) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : x + 1 ≠ 0 := by linarith
  have h1x : 1 + 1 / x ≠ 0 := by
    have hsum : 1 + 1 / x = (x + 1) / x := by field_simp [hx0]
    rw [hsum]
    exact div_ne_zero hx1 hx0
  rw [bellAuxQ_def, bellAuxNum, bellAuxDen]
  congr 2
  field_simp [hx0, hx1, h1x]
  ring

/-- Upper bound $Q(x) \le 1$ for all $x \ge 5$. -/
theorem bellAuxQ_le_one {x : ℝ} (hx : 5 ≤ x) : bellAuxQ x ≤ 1 := by
  have hx0 : 0 < x := by linarith
  rw [bellAuxQ_eq_rat hx0]
  set y : ℝ := x - 5
  have hy : 0 ≤ y := by linarith
  have hnum : 0 ≤ bellAuxNum x := by
    have hid : bellAuxNum x = 2 * y ^ 4 + 37 * y ^ 3 + 235 * y ^ 2 + 557 * y + 287 := by
      simp only [bellAuxNum, y]
      ring
    rw [hid]
    positivity
  have hden : 0 < bellAuxDen x := by
    simp only [bellAuxDen]
    positivity
  have hterm : 0 ≤ Real.exp (-x) * (bellAuxNum x / bellAuxDen x) :=
    mul_nonneg (Real.exp_pos (-x)).le (div_nonneg hnum hden.le)
  linarith

/-- Lower bound $1 - e^{-x} / 12 \le Q(x)$ for all $x \ge 5$. -/
theorem one_sub_exp_neg_div_twelve_le_bellAuxQ {x : ℝ} (hx : 5 ≤ x) :
    1 - Real.exp (-x) / 12 ≤ bellAuxQ x := by
  have hx0 : 0 < x := by linarith
  rw [bellAuxQ_eq_rat hx0]
  set y : ℝ := x - 5
  have hy : 0 ≤ y := by linarith
  have hden : 0 < bellAuxDen x := by
    simp only [bellAuxDen]
    positivity
  have hdiff_num : bellAuxNum x ≤ bellAuxDen x / 12 := by
    have hid : bellAuxDen x / 12 - bellAuxNum x =
        9 * y ^ 3 + 161 * y ^ 2 + 955 * y + 1873 := by
      simp only [bellAuxNum, bellAuxDen, y]
      ring
    have hnonneg : 0 ≤ 9 * y ^ 3 + 161 * y ^ 2 + 955 * y + 1873 := by positivity
    linarith
  have hdiv : bellAuxNum x / bellAuxDen x ≤ 1 / 12 := by
    rw [div_le_iff₀ hden]
    linarith
  have hexp : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
  have hmul : Real.exp (-x) * (bellAuxNum x / bellAuxDen x) ≤ Real.exp (-x) * (1 / 12) :=
    mul_le_mul_of_nonneg_left hdiv hexp
  linarith

/-- Quadratic-exponential upper bound $Q(x) + 1.6 e^{-2x} \le 1$ for all $x \ge 5$. -/
theorem bellAuxQ_add_mul_exp_le_one {x : ℝ} (hx : 5 ≤ x) :
    bellAuxQ x + 1.6 * Real.exp (-2 * x) ≤ 1 := by
  have hx0 : 0 < x := by linarith
  rw [bellAuxQ_eq_rat hx0]
  set y : ℝ := x - 5
  have hy : 0 ≤ y := by linarith
  have hden : 0 < bellAuxDen x := by
    simp only [bellAuxDen]
    positivity
  have hx1_le : x + 1 ≤ (6 / 5 : ℝ) * x := by linarith
  have hcube : (x + 1) ^ 3 ≤ ((6 / 5 : ℝ) * x) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hx1_le 3
  have hexp_le : Real.exp (-x) ≤ (148.412 : ℝ)⁻¹ := by
    have h1 : Real.exp (-x) ≤ Real.exp (-(5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg 5] at h1
    exact h1.trans (inv_anti₀ (by norm_num) exp_five_bounds.1.le)
  have hlhs_le : 1.6 * bellAuxDen x * Real.exp (-x) ≤ (9 / 20 : ℝ) * x ^ 4 := by
    calc 1.6 * bellAuxDen x * Real.exp (-x)
        = (38.4 * x) * (x + 1) ^ 3 * Real.exp (-x) := by
          simp only [bellAuxDen]
          ring
      _ ≤ (38.4 * x) * ((6 / 5 : ℝ) * x) ^ 3 * (148.412 : ℝ)⁻¹ := by
          refine mul_le_mul ?_ hexp_le (Real.exp_pos (-x)).le (by positivity)
          exact mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = (38.4 * (6 / 5 : ℝ) ^ 3 * (148.412 : ℝ)⁻¹) * x ^ 4 := by ring
      _ ≤ (9 / 20 : ℝ) * x ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          norm_num
  have hrhs_ge : (9 / 20 : ℝ) * x ^ 4 ≤ bellAuxNum x := by
    have hid : bellAuxNum x - (9 / 20 : ℝ) * x ^ 4 =
        (31 / 20 : ℝ) * y ^ 4 + 28 * y ^ 3 + (335 / 2 : ℝ) * y ^ 2 + 332 * y + 23 / 4 := by
      simp only [bellAuxNum, y]
      ring
    have hnonneg :
        0 ≤ (31 / 20 : ℝ) * y ^ 4 + 28 * y ^ 3 + (335 / 2 : ℝ) * y ^ 2 + 332 * y + 23 / 4 := by
      positivity
    linarith
  have hfrac : 1.6 * Real.exp (-x) ≤ bellAuxNum x / bellAuxDen x := by
    rw [le_div_iff₀ hden]
    linarith
  have hexp2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    ring_nf
  have hmul :
      Real.exp (-x) * (1.6 * Real.exp (-x)) ≤
        Real.exp (-x) * (bellAuxNum x / bellAuxDen x) :=
    mul_le_mul_of_nonneg_left hfrac (Real.exp_pos (-x)).le
  linarith

/-! ### Derivative of `bellAuxQ` -/

private lemma hasDerivAt_bellAuxQ {x : ℝ} (hx : 0 < x) :
    HasDerivAt bellAuxQ
      (Real.exp (-x) * (2 * x ^ 6 - x ^ 5 - 32 * x ^ 4 - 72 * x ^ 3 - 50 * x ^ 2 + 10 * x + 2) /
        (24 * x ^ 2 * (x + 1) ^ 4)) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : x + 1 ≠ 0 := by linarith
  have hden0 : bellAuxDen x ≠ 0 := by
    simp only [bellAuxDen]
    positivity
  have hev : bellAuxQ =ᶠ[𝓝 x] fun t ↦ 1 - Real.exp (-t) * (bellAuxNum t / bellAuxDen t) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ bellAuxQ_eq_rat ht
  rw [hev.hasDerivAt_iff]
  have hd_num : HasDerivAt bellAuxNum (8 * x ^ 3 - 9 * x ^ 2 - 40 * x - 18) x := by
    unfold bellAuxNum
    have h4 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 4) (2 * (4 * x ^ 3)) x := by
      simpa using (hasDerivAt_pow 4 x).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 3) (3 * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 20 * t ^ 2) (20 * (2 * x ^ 1)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (20 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ ↦ 18 * t) (18 * 1) x := (hasDerivAt_id x).const_mul (18 : ℝ)
    convert (((h4.sub h3).sub h2).sub h1).add (hasDerivAt_const x (2 : ℝ)) using 1
    ring
  have hd_den : HasDerivAt bellAuxDen (24 * (x + 1) ^ 3 + 72 * x * (x + 1) ^ 2) x := by
    unfold bellAuxDen
    have hlin : HasDerivAt (fun t : ℝ ↦ 24 * t) (24 * 1) x := (hasDerivAt_id' x).const_mul 24
    have hcub : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 3) (3 * (x + 1) ^ (3 - 1) * 1) x :=
      ((hasDerivAt_id' x).add_const (1 : ℝ)).pow 3
    convert hlin.mul hcub using 1
    ring
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  have hd_div := hd_num.div hd_den hden0
  have hd_full := (hasDerivAt_const x (1 : ℝ)).sub (hd_exp.mul hd_div)
  convert hd_full using 1
  simp only [Pi.div_apply, bellAuxNum, bellAuxDen]
  field_simp [hx0, hx1]
  ring

/-- The auxiliary function `bellAuxQ` is differentiable at every $x > 0$. -/
theorem differentiableAt_bellAuxQ {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ bellAuxQ x :=
  (hasDerivAt_bellAuxQ hx).differentiableAt

/-- Derivative bound $|Q'(x)| \le e^{-x} / 10$ for all $x \ge 5$. -/
theorem abs_deriv_bellAuxQ_le {x : ℝ} (hx : 5 ≤ x) :
    |deriv bellAuxQ x| ≤ Real.exp (-x) / 10 := by
  have hx0 : 0 < x := by linarith
  rw [(hasDerivAt_bellAuxQ hx0).deriv]
  set y : ℝ := x - 5
  have hy : 0 ≤ y := by linarith
  set R : ℝ := 2 * x ^ 6 - x ^ 5 - 32 * x ^ 4 - 72 * x ^ 3 - 50 * x ^ 2 + 10 * x + 2
  set D : ℝ := 24 * x ^ 2 * (x + 1) ^ 4
  have hD : 0 < D := by
    simp only [D]
    positivity
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have habs_R : |R| ≤ (12 / 5 : ℝ) * x ^ 2 * (x + 1) ^ 4 := by
    rw [abs_le]
    constructor
    · have hid : 12 * x ^ 2 * (x + 1) ^ 4 + 5 * R =
          22 * y ^ 6 + 703 * y ^ 5 + 9237 * y ^ 4 + 63678 * y ^ 3 +
            241882 * y ^ 2 + 477145 * y + 378435 := by
        simp only [R, y]
        ring
      have hpos : 0 ≤ 22 * y ^ 6 + 703 * y ^ 5 + 9237 * y ^ 4 + 63678 * y ^ 3 +
          241882 * y ^ 2 + 477145 * y + 378435 := by positivity
      linarith
    · have hid : 12 * x ^ 2 * (x + 1) ^ 4 - 5 * R =
          2 * y ^ 6 + 113 * y ^ 5 + 2307 * y ^ 4 + 23298 * y ^ 3 +
            126182 * y ^ 2 + 352295 * y + 399165 := by
        simp only [R, y]
        ring
      have hpos : 0 ≤ 2 * y ^ 6 + 113 * y ^ 5 + 2307 * y ^ 4 + 23298 * y ^ 3 +
          126182 * y ^ 2 + 352295 * y + 399165 := by positivity
      linarith
  rw [abs_div, abs_mul, abs_of_pos hexp, abs_of_pos hD, div_le_iff₀ hD]
  have hrhs : (Real.exp (-x) / 10) * D = Real.exp (-x) * ((12 / 5 : ℝ) * x ^ 2 * (x + 1) ^ 4) := by
    simp only [D]
    ring
  rw [hrhs]
  exact mul_le_mul_of_nonneg_left habs_R hexp.le

/-! ### Sequence inequalities for `bellSeqQ` -/

/-- Upper bound $q_n \le 1$ whenever $5 \le W_0(n + 1)$. -/
theorem bellSeqQ_le_one {n : ℕ} (h : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    bellSeqQ n ≤ 1 := by
  rw [bellSeqQ_def]
  exact bellAuxQ_le_one h

/-- Lower bound $1 - e^{-W_0(n + 1)} / 12 \le q_n$ whenever $5 \le W_0(n + 1)$. -/
theorem one_sub_exp_neg_div_twelve_le_bellSeqQ {n : ℕ}
    (h : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    1 - Real.exp (-Real.lambertW ((n : ℝ) + 1)) / 12 ≤ bellSeqQ n := by
  rw [bellSeqQ_def]
  exact one_sub_exp_neg_div_twelve_le_bellAuxQ h

/-- Quadratic-exponential upper bound $q_n + 1.6 e^{-2 W_0(n + 1)} \le 1$ whenever
$5 \le W_0(n + 1)$. -/
theorem bellSeqQ_add_mul_exp_le_one {n : ℕ} (h : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    bellSeqQ n + 1.6 * Real.exp (-2 * Real.lambertW ((n : ℝ) + 1)) ≤ 1 := by
  rw [bellSeqQ_def]
  exact bellAuxQ_add_mul_exp_le_one h

private lemma lambertW_add_one_sub_le {x : ℝ} (hx : 0 < x) :
    Real.lambertW (x + 1) - Real.lambertW x ≤ 1 / x := by
  set a : ℝ := Real.lambertW x
  have ha_nonneg : 0 ≤ a := Real.lambertW_nonneg hx.le
  have hx_ge : -Real.exp (-1) ≤ x := by linarith [Real.exp_pos (-1)]
  have hx1_ge : -Real.exp (-1) ≤ x + 1 := by linarith
  have hw_ge : -1 ≤ a + 1 / x := by
    have hinv : 0 ≤ 1 / x := by positivity
    linarith
  suffices hle : Real.lambertW (x + 1) ≤ a + 1 / x by linarith
  rw [Real.lambertW_le_iff hx1_ge hw_ge]
  have hmul : a * Real.exp a = x := Real.lambertW_mul_exp hx_ge
  calc x + 1
      = x * (1 / x + 1) := by
        field_simp [hx.ne']
        ring
    _ ≤ x * Real.exp (1 / x) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / x)) hx.le
    _ = (a * Real.exp a) * Real.exp (1 / x) := by rw [hmul]
    _ = a * Real.exp (a + 1 / x) := by
        rw [Real.exp_add]
        ring
    _ ≤ (a + 1 / x) * Real.exp (a + 1 / x) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have hinv : 0 ≤ 1 / x := by positivity
        linarith

/-- First-difference bound $|q_{n + 1} - q_n| \le \frac{e^{-W_0(n + 1)}}{10 (n + 1)}$ whenever
$5 \le W_0(n + 1)$. -/
theorem abs_bellSeqQ_succ_sub_le {n : ℕ} (h : 5 ≤ Real.lambertW ((n : ℝ) + 1)) :
    |bellSeqQ (n + 1) - bellSeqQ n| ≤
      Real.exp (-Real.lambertW ((n : ℝ) + 1)) / (10 * ((n : ℝ) + 1)) := by
  rw [bellSeqQ_def, bellSeqQ_def]
  set x : ℝ := (n : ℝ) + 1
  have hx_pos : 0 < x := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = x + 1 := by
    simp only [x]
    push_cast
    ring
  rw [hcast]
  set a : ℝ := Real.lambertW x
  set b : ℝ := Real.lambertW (x + 1)
  have hx_ge : -Real.exp (-1) ≤ x := by linarith [Real.exp_pos (-1)]
  have hx1_ge : -Real.exp (-1) ≤ x + 1 := by linarith
  have hab : a ≤ b := Real.lambertW_monoOn hx_ge hx1_ge (by linarith)
  have hdiff_on : ∀ t ∈ Ici a, DifferentiableAt ℝ bellAuxQ t := fun t ht ↦
    differentiableAt_bellAuxQ (by linarith [mem_Ici.mp ht])
  have hbound : ∀ t ∈ Ici a, ‖deriv bellAuxQ t‖ ≤ Real.exp (-a) / 10 := by
    intro t ht
    have ht5 : 5 ≤ t := h.trans (mem_Ici.mp ht)
    rw [Real.norm_eq_abs]
    refine (abs_deriv_bellAuxQ_le ht5).trans ?_
    have hexp_le : Real.exp (-t) ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (neg_le_neg (mem_Ici.mp ht))
    linarith
  have hmvt :=
    (convex_Ici a).norm_image_sub_le_of_norm_deriv_le hdiff_on hbound self_mem_Ici hab
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  have hstep : b - a ≤ 1 / x := lambertW_add_one_sub_le hx_pos
  calc |bellAuxQ b - bellAuxQ a|
      ≤ (Real.exp (-a) / 10) * (b - a) := hmvt
    _ ≤ (Real.exp (-a) / 10) * (1 / x) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = Real.exp (-a) / (10 * x) := by
        rw [div_mul_div_comm, mul_one]

end Papers.arxiv_2408_14182
end
