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

public import Papers.arxiv_2410_06908.BernsteinDerivBounds
public import Papers.arxiv_2410_06908.GoodmanSharmaOp

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bernstein-Type Inequality for Modified Goodman--Sharma Operators

Formalization of $\|\widetilde{D} \widetilde{U}_n f\|_{L^\infty} \le (6.5 + \sqrt{6})\,n\,\|f\|$
for $n \ge 2$ and $f \in C([0, 1])$, proved using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06908.bernsteinBasis_le_at_ratio`,
  `Papers.arxiv_2410_06908.bernsteinBasis_le_half`,
  `Papers.arxiv_2410_06908.bernsteinBasis_three_le`,
  `Papers.arxiv_2410_06908.bernsteinBasis_two_le`: Bernstein basis peak bounds on $[0, 1]$.
- `Papers.arxiv_2410_06908.neg_termB_one_le`,
  `Papers.arxiv_2410_06908.two_mul_neg_termB_le_half`,
  `Papers.arxiv_2410_06908.termA_two_ge`, `Papers.arxiv_2410_06908.termB_two_ge`:
  negative-part bounds for $B_{n, k}(x)$ and $(0, 1/n)$ cancellation at $k = 2$.
- `Papers.arxiv_2410_06908.erratum_eq_4_10_counterexample`,
  `Papers.arxiv_2410_06908.auxiliaryB_le`, `Papers.arxiv_2410_06908.auxiliaryD_le`:
  refutation of $b_n(x) \le 4.5\,n$, sharp bound $b_n(x) \le 5\,n$, and $d_n(x) \le 6.5\,n$.
- `Papers.arxiv_2410_06908.sum_abs_weightedSecondDerivFun_modifiedBernsteinBasis_le`,
  `Papers.arxiv_2410_06908.lemma_4_2_pointwise`, `Papers.arxiv_2410_06908.lemma_4_2`:
  Lemma 4.2 (`\label{le:4.2}`, `\eqref{bieq:4.1}`).

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  Section 4, Lemma 4.2 (`\label{le:4.2}`, `\eqref{bieq:4.1}`). In `main.tex` (line 860,
  `\eqref{eq:4.10}`), the proof of Lemma 4.2 claims $b_n(x) \le 4.5\,n$ on $[0, 1]$ by bounding
  $h_1 \le n/2$, overlooking the factor of $2$ in $b_n(x) = 4(n-1) + 2 \sum \max(-B_{n,k}, 0)$.
  For $n = 200$ and $x = 1/500$, $b_{200}(1/500) > 4.5 \cdot 200$
  (`erratum_eq_4_10_counterexample`). The sharp bound is $b_n(x) \le 5n$ (`auxiliaryB_le`),
  and the main claim $\widetilde{C} = 6.5 + \sqrt{6}$ (`lemma_4_2`) holds via cancellation
  between $-A_{n, 2}(x)$ and $B_{n, 2}(x)$ on $(0, 1/n)$ (`auxiliaryD_le`).
-/

public section

namespace Papers.arxiv_2410_06908

open Filter MeasureTheory Set
open scoped Topology unitInterval

/-! ### Bernstein Basis Peak Bounds -/

/-- Each Bernstein basis polynomial $P_{n, k}(x)$ attains its maximum on $[0, 1]$ at
$x = k / n$. -/
theorem bernsteinBasis_le_at_ratio {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) {x : ℝ}
    (hx : x ∈ unitInterval) :
    bernsteinBasis n (k : ℤ) x ≤ bernsteinBasis n (k : ℤ) ((k : ℝ) / (n : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hy : (k : ℝ) / (n : ℝ) ∈ unitInterval :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : k ≤ n))⟩
  have hP_nonneg := bernsteinBasis_nonneg hy n (k : ℤ)
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [bernsteinBasis_ofNat, zero_pow (by omega), mul_zero, zero_mul]; exact hP_nonneg
  rcases hx.2.eq_or_lt with rfl | hx1
  · rw [bernsteinBasis_ofNat, sub_self, zero_pow (by omega), mul_zero]; exact hP_nonneg
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) :=
    sub_pos.mpr (by exact_mod_cast (show k < n by omega))
  let a : ℝ := (n : ℝ) * x / (k : ℝ)
  let b : ℝ := (n : ℝ) * (1 - x) / ((n : ℝ) - (k : ℝ))
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hlog : (k : ℝ) * Real.log a + ((n : ℝ) - (k : ℝ)) * Real.log b ≤ 0 := by
    have hlin : (k : ℝ) * a + ((n : ℝ) - (k : ℝ)) * b = (n : ℝ) := by
      simp only [a, b]; field_simp; ring
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) hk_pos.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) hnk_pos.le]
  have hprod_le : a ^ k * b ^ (n - k) ≤ 1 := by
    refine (Real.log_le_log_iff (by positivity) one_pos).mp ?_
    rwa [Real.log_mul (pow_ne_zero k ha.ne') (pow_ne_zero (n - k) hb.ne'),
      Real.log_pow, Real.log_pow, Real.log_one, Nat.cast_sub (by omega)]
  have hfactor : bernsteinBasis n (k : ℤ) x =
      bernsteinBasis n (k : ℤ) ((k : ℝ) / (n : ℝ)) * (a ^ k * b ^ (n - k)) := by
    rw [bernsteinBasis_ofNat, bernsteinBasis_ofNat,
      show 1 - x = (1 - (k : ℝ) / (n : ℝ)) * b by simp only [b]; field_simp,
      show x = ((k : ℝ) / (n : ℝ)) * a by simp only [a]; field_simp, mul_pow, mul_pow]
    ring
  rw [hfactor]; exact mul_le_of_le_one_right hP_nonneg hprod_le

private lemma bernsteinBasis_ratio_succ {n k j : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (hj : j + 1 ≤ n) :
    (((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) *
        bernsteinBasis n ((j + 1 : ℕ) : ℤ) ((k : ℝ) / (n : ℝ)) =
      (((n : ℝ) - (j : ℝ)) * (k : ℝ)) * bernsteinBasis n (j : ℤ) ((k : ℝ) / (n : ℝ)) := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc : (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) = (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) := by
    have hreal : (n.choose j : ℝ) * ((n - j : ℕ) : ℝ) =
        (n.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_succ_right_eq n j).symm
    rwa [Nat.cast_sub (by omega : j ≤ n), Nat.cast_add, Nat.cast_one] at hreal
  rw [bernsteinBasis_ofNat, bernsteinBasis_ofNat,
    show 1 - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) by field_simp, pow_succ,
    show n - j = (n - (j + 1)) + 1 by omega, pow_succ,
    show (((j : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) *
        ((n.choose (j + 1) : ℝ) * (((k : ℝ) / (n : ℝ)) ^ j * ((k : ℝ) / (n : ℝ))) *
          (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (j + 1))) =
      ((n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * ((k : ℝ) / (n : ℝ)) * ((n : ℝ) - (k : ℝ)) *
        ((k : ℝ) / (n : ℝ)) ^ j * (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (j + 1)) by ring, ← hc]
  field_simp

/-- Uniform bound $P_{n, k}(x) \le 1/2$ for $n \ge 2$, $1 \le k \le n - 1$, and $x \in [0, 1]$. -/
theorem bernsteinBasis_le_half {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {x : ℝ} (hx : x ∈ unitInterval) :
    bernsteinBasis n (k : ℤ) x ≤ 1 / 2 := by
  refine (bernsteinBasis_le_at_ratio hk1 hkn hx).trans ?_
  let y : ℝ := (k : ℝ) / (n : ℝ)
  have hy : y ∈ unitInterval :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : k ≤ n))⟩
  have hP := bernsteinBasis_nonneg hy n (k : ℤ)
  have hnk1 : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show k + 1 ≤ n by omega)
    linarith
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hpred : (1 / 2 : ℝ) * bernsteinBasis n (k : ℤ) y ≤
      bernsteinBasis n ((k - 1 : ℕ) : ℤ) y := by
    have hr := bernsteinBasis_ratio_succ (n := n) (k := k) (j := k - 1) hk1 hkn (by omega)
    rw [Nat.sub_add_cancel hk1, Nat.cast_sub hk1, Nat.cast_one,
      show (k : ℝ) - 1 + 1 = (k : ℝ) by ring,
      show (n : ℝ) - ((k : ℝ) - 1) = (n : ℝ) - (k : ℝ) + 1 by ring,
      show (k : ℝ) / (n : ℝ) = y from rfl] at hr
    have h1 := mul_le_mul_of_nonneg_right (by nlinarith :
      (1 / 2 : ℝ) * ((k : ℝ) * ((n : ℝ) - (k : ℝ) + 1)) ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ))) hP
    exact le_of_mul_le_mul_left (by linarith) (by nlinarith : 0 < ((n : ℝ) - (k : ℝ) + 1) * k)
  have hsucc : (1 / 2 : ℝ) * bernsteinBasis n (k : ℤ) y ≤
      bernsteinBasis n ((k + 1 : ℕ) : ℤ) y := by
    have hr := bernsteinBasis_ratio_succ (n := n) (k := k) (j := k) hk1 hkn (by omega)
    rw [show (k : ℝ) / (n : ℝ) = y from rfl] at hr
    have h1 := mul_le_mul_of_nonneg_right (by nlinarith :
      (1 / 2 : ℝ) * (((k : ℝ) + 1) * ((n : ℝ) - (k : ℝ))) ≤ ((n : ℝ) - (k : ℝ)) * (k : ℝ)) hP
    exact le_of_mul_le_mul_left (by linarith) (by nlinarith : 0 < ((k : ℝ) + 1) * ((n : ℝ) - k))
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (s := {k - 1, k, k + 1})
    (t := Finset.range (n + 1))
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rw [Finset.mem_range]; omega)
    (fun j _ _ ↦ bernsteinBasis_nonneg hy n (j : ℤ))
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_singleton, bernsteinBasis_sum n y] at hsum_le
  linarith

private lemma sum_four_bernsteinBasis_le_one {n a : ℕ} (ha : a + 3 ≤ n) {y : ℝ}
    (hy : y ∈ unitInterval) :
    bernsteinBasis n (a : ℤ) y + bernsteinBasis n ((a + 1 : ℕ) : ℤ) y +
        bernsteinBasis n ((a + 2 : ℕ) : ℤ) y + bernsteinBasis n ((a + 3 : ℕ) : ℤ) y ≤ 1 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {a, a + 1, a + 2, a + 3})
    (t := Finset.range (n + 1))
    (fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj; rw [Finset.mem_range]; omega)
    (fun j _ _ ↦ bernsteinBasis_nonneg hy n (j : ℤ))
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton, bernsteinBasis_sum n y] at h
  linarith

/-- Peak bound $P_{n, 3}(x) \le 3/8$ for $n \ge 7$ and $x \in [0, 1]$. -/
theorem bernsteinBasis_three_le {n : ℕ} (hn : 7 ≤ n) {x : ℝ} (hx : x ∈ unitInterval) :
    bernsteinBasis n 3 x ≤ 3 / 8 := by
  refine (bernsteinBasis_le_at_ratio (n := n) (k := 3) (by omega) (by omega) hx).trans ?_
  let y : ℝ := (3 : ℝ) / (n : ℝ)
  have hy : y ∈ unitInterval :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 3 ≤ n))⟩
  have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hP3 := bernsteinBasis_nonneg hy n 3
  have hr2 := bernsteinBasis_ratio_succ (n := n) (k := 3) (j := 2) (by omega) (by omega) (by omega)
  have hr1 := bernsteinBasis_ratio_succ (n := n) (k := 3) (j := 1) (by omega) (by omega) (by omega)
  have hr4 := bernsteinBasis_ratio_succ (n := n) (k := 3) (j := 3) (by omega) (by omega) (by omega)
  norm_num [y] at hr2 hr1 hr4
  have h2 : (4 / 5 : ℝ) * bernsteinBasis n 3 y ≤ bernsteinBasis n 2 y := by
    have := bernsteinBasis_nonneg hy n 2; nlinarith
  have h1 : (16 / 45 : ℝ) * bernsteinBasis n 3 y ≤ bernsteinBasis n 1 y := by
    have := bernsteinBasis_nonneg hy n 1
    have hcomb : 2 * ((n : ℝ) - 3) ^ 2 * bernsteinBasis n 3 y =
        3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * bernsteinBasis n 1 y := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right
      (by nlinarith : 16 * 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ 45 * (2 * ((n : ℝ) - 3) ^ 2)) hP3]
  have h4 : (3 / 4 : ℝ) * bernsteinBasis n 3 y ≤ bernsteinBasis n 4 y := by nlinarith
  have hsum := sum_four_bernsteinBasis_le_one (n := n) (a := 1) (by omega) hy
  norm_num at hsum; simpa [y] using (show bernsteinBasis n 3 y ≤ 3 / 8 by nlinarith)

/-- Peak bound $P_{n, 2}(x) \le 2/5$ for $n \ge 5$ and $x \in [0, 1]$. -/
theorem bernsteinBasis_two_le {n : ℕ} (hn : 5 ≤ n) {x : ℝ} (hx : x ∈ unitInterval) :
    bernsteinBasis n 2 x ≤ 2 / 5 := by
  refine (bernsteinBasis_le_at_ratio (n := n) (k := 2) (by omega) (by omega) hx).trans ?_
  let y : ℝ := (2 : ℝ) / (n : ℝ)
  have hy : y ∈ unitInterval :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 2 ≤ n))⟩
  have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hP2 := bernsteinBasis_nonneg hy n 2
  have hr1 := bernsteinBasis_ratio_succ (n := n) (k := 2) (j := 1) (by omega) (by omega) (by omega)
  have hr0 := bernsteinBasis_ratio_succ (n := n) (k := 2) (j := 0) (by omega) (by omega) (by omega)
  have hr3 := bernsteinBasis_ratio_succ (n := n) (k := 2) (j := 2) (by omega) (by omega) (by omega)
  norm_num [y] at hr1 hr0 hr3
  have h1 : (3 / 4 : ℝ) * bernsteinBasis n 2 y ≤ bernsteinBasis n 1 y := by
    have := bernsteinBasis_nonneg hy n 1; nlinarith
  have h0 : (9 / 40 : ℝ) * bernsteinBasis n 2 y ≤ bernsteinBasis n 0 y := by
    have := bernsteinBasis_nonneg hy n 0
    have hcomb : ((n : ℝ) - 2) ^ 2 * bernsteinBasis n 2 y =
        2 * (n : ℝ) * ((n : ℝ) - 1) * bernsteinBasis n 0 y := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right
      (by nlinarith : 9 * (2 * (n : ℝ) * ((n : ℝ) - 1)) ≤ 40 * ((n : ℝ) - 2) ^ 2) hP2]
  have h3 : (2 / 3 : ℝ) * bernsteinBasis n 2 y ≤ bernsteinBasis n 3 y := by nlinarith
  have hsum := sum_four_bernsteinBasis_le_one (n := n) (a := 0) (by omega) hy
  norm_num at hsum; simpa [y] using (show bernsteinBasis n 2 y ≤ 2 / 5 by nlinarith)

/-! ### Negative-Part Bounds for `termB` -/

private lemma neg_termB_one_eq {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    -termB n (1 : ℤ) x =
      2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * x * (1 / (n : ℝ) - x) * (1 - x) ^ (n - 3) := by
  have hx1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hT' : deriv (auxiliaryT n (1 : ℤ)) x = ((n : ℝ) - 1) * ((n : ℝ) - 2) / (1 - x) ^ 2 := by
    rw [deriv_auxiliaryT n 1 hx]; norm_num; ring
  have hP' : deriv (bernsteinBasis n (1 : ℤ)) x =
      (n : ℝ) * (1 - x) ^ (n - 2) * (1 - (n : ℝ) * x) := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      deriv_bernsteinBasis_interior le_rfl (by omega) x, show n - 1 - 1 = n - 2 by omega]
    simp [Nat.choose_one_right]
  rw [termB_def, hT', hP', show (1 - x) ^ (n - 2) = (1 - x) * (1 - x) ^ (n - 3) by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ'], jacobiWeight_def]
  field_simp

private lemma neg_termB_one_sharp_le {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1 / (n : ℝ)) :
    -termB n (1 : ℤ) x ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * (n : ℝ)) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hx0, hx1.trans_le ((div_le_one (by positivity)).mpr (by linarith))⟩
  have hquad : x * (1 / (n : ℝ) - x) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    linarith [sq_nonneg (x - 1 / (2 * (n : ℝ))),
      show x * (1 / (n : ℝ) - x) = 1 / (4 * (n : ℝ) ^ 2) - (x - 1 / (2 * (n : ℝ))) ^ 2 by
        field_simp; ring]
  have hpow : (1 - x) ^ (n - 3) ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith)
  have hcoeff : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
  have hprod : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (x * (1 / (n : ℝ) - x)) :=
    mul_nonneg hcoeff (mul_nonneg hx0.le (sub_pos.mpr hx1).le)
  have hb1 := mul_le_mul_of_nonneg_left hpow hprod
  have hb2 := mul_le_mul_of_nonneg_left hquad hcoeff
  have heq : 2 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * (1 / (4 * (n : ℝ) ^ 2)) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / (2 * (n : ℝ)) := by field_simp; ring
  rw [neg_termB_one_eq hn hx]; nlinarith

/-- Bound $-B_{n, 1}(x) \le n / 2$ for $n \ge 3$ and $0 < x < 1/n$. -/
theorem neg_termB_one_le {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1 / (n : ℝ)) :
    -termB n (1 : ℤ) x ≤ (n : ℝ) / 2 := by
  refine (neg_termB_one_sharp_le hn hx0 hx1).trans ?_
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

private lemma deriv_auxiliaryT_mono_Ioo {n k : ℕ} (hk2 : 2 ≤ k) (hnk : 2 * k < n)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Set.Ioo (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) 1) (hy : y₁ ≤ y₂) :
    deriv (auxiliaryT n (k : ℤ)) y₁ ≤ deriv (auxiliaryT n (k : ℤ)) y₂ := by
  rw [deriv_auxiliaryT n (k : ℤ) hy₁, deriv_auxiliaryT n (k : ℤ) hy₂]; simp only [Int.cast_natCast]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hn_real : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hnk
  have hp1 := div_le_div_of_nonneg_left (by nlinarith : 0 ≤ (k : ℝ) * ((k : ℝ) - 1))
    (sq_pos_of_pos hy₁.1) (by nlinarith [hy₁.1, hy₂.1] : y₁ ^ 2 ≤ y₂ ^ 2)
  have hp2 := div_le_div_of_nonneg_left
    (by nlinarith : 0 ≤ ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1))
    (sq_pos_of_pos (sub_pos.mpr hy₂.2))
    (by nlinarith [hy₁.2, hy₂.2] : (1 - y₂) ^ 2 ≤ (1 - y₁) ^ 2)
  linarith

private lemma deriv_auxiliaryT_le_sq_div {n k : ℕ} (hk2 : 2 ≤ k) (hnk : 2 * k < n)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hx_high : x ≤ (k : ℝ) / (n : ℝ)) :
    deriv (auxiliaryT n (k : ℤ)) x ≤ (n : ℝ) ^ 2 / (k : ℝ) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hnk_real : 2 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hnk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let y₁ : ℝ := (k : ℝ) / (n : ℝ)
  have hy₁ : y₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hn_pos, (div_lt_one hn_pos).mpr (by linarith)⟩
  have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hk0' : (k : ℝ) ≠ 0 := by linarith
  have hnk0' : (n : ℝ) - (k : ℝ) ≠ 0 := by linarith
  have hy1_ne : y₁ ≠ 0 := hy₁.1.ne'
  have h1y1_ne : 1 - y₁ ≠ 0 := (sub_pos.mpr hy₁.2).ne'
  have hy1_eq : deriv (auxiliaryT n (k : ℤ)) y₁ =
      (n : ℝ) ^ 2 * (1 / (k : ℝ) - 1 / ((n : ℝ) - (k : ℝ))) := by
    rw [deriv_auxiliaryT n (k : ℤ) hy₁]; simp only [Int.cast_natCast, y₁] at *; field_simp; ring
  have hsub := sub_le_self (1 / (k : ℝ)) (div_nonneg zero_le_one (by linarith : 0 ≤ (n : ℝ) - k))
  exact (deriv_auxiliaryT_mono_Ioo hk2 hnk hx hy₁ hx_high).trans
    ((hy1_eq ▸ mul_le_mul_of_nonneg_left hsub (sq_nonneg _)).trans_eq (by ring))

/-- Sharp negative-part bound $2(-B_{n, k}(x)) \le n / 2$ for $n \ge 5$, $2 \le k < n / 2$,
and $x \in (0, 1/2]$ when $B_{n, k}(x) < 0$. -/
theorem two_mul_neg_termB_le_half {n k : ℕ} (hn : 5 ≤ n) (hk2 : 2 ≤ k) (hnk : 2 * k < n)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    termB n (k : ℤ) x < 0 → 2 * (-termB n (k : ℤ) x) ≤ (n : ℝ) / 2 := by
  intro ht
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1.trans_lt (by norm_num)⟩
  obtain ⟨_, _, hx_low, hx_high, hT'_fn⟩ := termB_neg_imp (by omega) (by omega) hx0 hx1 ht
  have hT'_pos : 0 < deriv (auxiliaryT n (k : ℤ)) x := hT'_fn hk2
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hterm : 2 * (-termB n (k : ℤ) x) =
      4 * deriv (auxiliaryT n (k : ℤ)) x * bernsteinBasis n (k : ℤ) x *
        ((k : ℝ) / (n : ℝ) - x) := by
    have hj := jacobiWeight_mul_deriv_bernsteinBasis (by omega : 1 ≤ n) (by omega : k ≤ n) x
    rw [termB_def, show 2 * -(-(2 * jacobiWeight x / (n : ℝ)) * deriv (auxiliaryT n (k : ℤ)) x *
        deriv (bernsteinBasis n (k : ℤ)) x) = (4 / (n : ℝ)) * deriv (auxiliaryT n (k : ℤ)) x *
          (jacobiWeight x * deriv (bernsteinBasis n (k : ℤ)) x) by ring, hj]
    field_simp
  have hP := bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n (k : ℤ)
  have hdiff_pos : 0 ≤ (k : ℝ) / (n : ℝ) - x := by linarith
  have hdiff_le : (k : ℝ) / (n : ℝ) - x ≤ 1 / (n : ℝ) := by
    rw [show ((k : ℝ) - 1) / (n : ℝ) = (k : ℝ) / (n : ℝ) - 1 / (n : ℝ) by ring] at hx_low; linarith
  have hstep : 2 * (-termB n (k : ℤ) x) ≤
      4 * ((n : ℝ) ^ 2 / (k : ℝ)) * bernsteinBasis n (k : ℤ) x * ((k : ℝ) / (n : ℝ) - x) := by
    rw [hterm]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (deriv_auxiliaryT_le_sq_div hk2 hnk hx hx_high.le) (by norm_num))
      hP) hdiff_pos
  rcases eq_or_lt_of_le hk2 with hkeq | hk3
  · subst hkeq; let z : ℝ := 7 / (5 * (n : ℝ))
    have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hz : z ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
    have hT'_z : deriv (auxiliaryT n (2 : ℤ)) z < 0 := by
      rw [deriv_auxiliaryT n (2 : ℤ) hz]; simp only [Int.cast_ofNat, z]
      have h5n : 5 * (n : ℝ) - 7 ≠ 0 := by linarith
      rw [show 1 - 7 / (5 * (n : ℝ)) = (5 * (n : ℝ) - 7) / (5 * (n : ℝ)) by field_simp,
        show -((2 : ℝ) * ((2 : ℝ) - 1) / (7 / (5 * (n : ℝ))) ^ 2) +
            ((n : ℝ) - 2) * ((n : ℝ) - 2 - 1) / ((5 * (n : ℝ) - 7) / (5 * (n : ℝ))) ^ 2 =
          (n : ℝ) ^ 2 * (-50 / 49 + 25 * ((n : ℝ) - 2) * ((n : ℝ) - 3) /
            (5 * (n : ℝ) - 7) ^ 2) by field_simp; ring]
      have hfrac : 25 * ((n : ℝ) - 2) * ((n : ℝ) - 3) / (5 * (n : ℝ) - 7) ^ 2 < 50 / 49 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hz_lt_x : z < x := by
      by_contra hle; push Not at hle
      linarith [(deriv_auxiliaryT_mono_Ioo le_rfl hnk hx hz hle).trans_lt hT'_z]
    have hdiff2 : (2 : ℝ) / (n : ℝ) - x ≤ 3 / (5 * (n : ℝ)) := by
      rw [show (2 : ℝ) / (n : ℝ) - z = 3 / (5 * (n : ℝ)) by simp only [z]; ring |>.symm]; linarith
    have hfac : 4 * ((n : ℝ) ^ 2 / ((2 : ℕ) : ℝ)) * bernsteinBasis n ((2 : ℕ) : ℤ) x ≤
        4 * ((n : ℝ) ^ 2 / 2) * (2 / 5) := by
      norm_num; exact mul_le_mul_of_nonneg_left
        (bernsteinBasis_two_le hn (Ioo_subset_Icc_self hx)) (by positivity)
    have hbound := mul_le_mul hfac hdiff2 (by simpa using hdiff_pos) (by positivity)
    refine hstep.trans (hbound.trans ?_)
    rw [show (4 * ((n : ℝ) ^ 2 / 2) * (2 / 5)) * (3 / (5 * (n : ℝ))) = (12 / 25) * (n : ℝ) by
      field_simp; ring]; linarith
  · rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
    · have hfac : 4 * ((n : ℝ) ^ 2 / ((3 : ℕ) : ℝ)) * bernsteinBasis n ((3 : ℕ) : ℤ) x ≤
          4 * ((n : ℝ) ^ 2 / 3) * (3 / 8) := by
        norm_num; exact mul_le_mul_of_nonneg_left
          (bernsteinBasis_three_le (by omega) (Ioo_subset_Icc_self hx)) (by positivity)
      exact hstep.trans ((mul_le_mul hfac hdiff_le hdiff_pos (by positivity)).trans_eq
        (by field_simp; ring))
    · have hPk := bernsteinBasis_le_half (n := n) (k := k) (by omega) (by omega) (by omega)
        (Ioo_subset_Icc_self hx)
      have hbound := mul_le_mul (mul_le_mul_of_nonneg_left hPk
        (by positivity : 0 ≤ 4 * ((n : ℝ) ^ 2 / (k : ℝ)))) hdiff_le hdiff_pos (by positivity)
      refine hstep.trans (hbound.trans ?_)
      have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      rw [show (4 * ((n : ℝ) ^ 2 / (k : ℝ)) * (1 / 2)) * (1 / (n : ℝ)) = 2 * (n : ℝ) / (k : ℝ) by
        field_simp; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-! ### Bounds on $(0, 1/n)$ at $k = 2$ for $n \ge 4$ -/

private lemma choose_succ_mul_two_pow_le (m j : ℕ) : m.choose (j + 1) * 2 ^ j ≤ m ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc m.choose (j + 2) * 2 ^ (j + 1) = (m.choose (j + 2) * 2) * 2 ^ j := by ring
      _ ≤ (m.choose (j + 2) * (j + 2)) * 2 ^ j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = (m.choose (j + 1) * 2 ^ j) * (m - (j + 1)) := by
          rw [Nat.choose_succ_right_eq m (j + 1)]; ring
      _ ≤ m ^ (j + 1) * m := Nat.mul_le_mul ih (Nat.sub_le m (j + 1))
      _ = m ^ (j + 2) := by ring

private lemma geom_two_inv_sum_le (m : ℕ) : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have hid : ∀ r : ℕ, ∑ j ∈ Finset.range r, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ r := by
    intro r; induction r with | zero => norm_num | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hid]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

private lemma one_sub_pow_ge_third {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx1 : x < 1 / (n : ℝ)) :
    (1 / 3 : ℝ) ≤ (1 - x) ^ (n - 1) := by
  let m : ℕ := n - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpow3 : (1 + 1 / (m : ℝ)) ^ m ≤ 3 := by
    rw [add_comm, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, tsub_zero,
      one_div, inv_pow]
    have hterm : ∀ j ∈ Finset.range m,
        ((m : ℝ) ^ (j + 1))⁻¹ * (m.choose (j + 1) : ℝ) ≤ (1 / 2 : ℝ) ^ j := fun j _ ↦ by
      have hnat : (m.choose (j + 1) : ℝ) * 2 ^ j ≤ (m : ℝ) ^ (j + 1) := by
        exact_mod_cast choose_succ_mul_two_pow_le m j
      rw [← div_eq_inv_mul, one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [(Finset.sum_le_sum hterm).trans (geom_two_inv_sum_le m)]
  have hmul1 : (1 + 1 / (m : ℝ)) * (1 - 1 / (n : ℝ)) = 1 := by
    rw [show (m : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]]
    have hn' : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hm' : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp; ring
  have hpow1 : (1 + 1 / (m : ℝ)) ^ m * (1 - 1 / (n : ℝ)) ^ m = 1 := by
    rw [← mul_pow, hmul1, one_pow]
  have h1n : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n)))
  have h3_le : (1 / 3 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ m := by
    nlinarith [mul_le_mul_of_nonneg_right hpow3 (pow_nonneg h1n m)]
  exact h3_le.trans (pow_le_pow_left₀ h1n (by linarith) m)

private lemma choose_two_cast {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat := (Nat.choose_succ_right_eq n 1).symm
  simp only [Nat.choose_one_right] at hnat
  have hreal : (n : ℝ) * ((n - 1 : ℕ) : ℝ) = (n.choose 2 : ℝ) * 2 := by exact_mod_cast hnat
  rw [Nat.cast_sub hn, Nat.cast_one] at hreal; linarith

/-- Lower bound $n / 2 \le A_{n, 2}(x)$ for $n \ge 4$ and $0 < x < 1/n$. -/
theorem termA_two_ge {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / (n : ℝ)) :
    (n : ℝ) / 2 ≤ termA n (2 : ℤ) x := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_lt_one : x < 1 := hx1.trans_le ((div_le_one (by positivity)).mpr (by linarith))
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx_lt_one⟩
  have hT2 : 4 / x ^ 3 ≤ iteratedDeriv 2 (auxiliaryT n (2 : ℤ)) x := by
    rw [iteratedDeriv_two_auxiliaryT n 2 hx]
    linarith [div_nonneg (by nlinarith : 0 ≤ 2 * ((n : ℝ) - 2) * ((n : ℝ) - 2 - 1))
      (pow_nonneg (sub_pos.mpr hx_lt_one).le 3)]
  have hterm_ge : 2 * ((n : ℝ) - 1) * (1 - x) ^ (n - 1) ≤ termA n (2 : ℤ) x := by
    have hfac : 0 ≤ (jacobiWeight x / (n : ℝ)) * bernsteinBasis n (2 : ℤ) x :=
      mul_nonneg (div_nonneg (jacobiWeight_pos hx).le (by positivity))
        (bernsteinBasis_nonneg (Ioo_subset_Icc_self hx) n 2)
    have hA := mul_le_mul_of_nonneg_left hT2 hfac
    have heq2 : (jacobiWeight x / (n : ℝ)) * bernsteinBasis n (2 : ℤ) x * (4 / x ^ 3) =
        2 * ((n : ℝ) - 1) * (1 - x) ^ (n - 1) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, bernsteinBasis_ofNat, choose_two_cast (by omega),
        jacobiWeight_def, show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have hx' : x ≠ 0 := hx0.ne'
      have hn' : (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [termA_def]; linarith
  linarith [mul_le_mul_of_nonneg_left (one_sub_pow_ge_third (by omega) hx1)
    (by linarith : 0 ≤ 2 * ((n : ℝ) - 1))]

/-- Lower bound $n / 4 \le B_{n, 2}(x)$ for $n \ge 4$ and $0 < x < 1/n$. -/
theorem termB_two_ge {n : ℕ} (hn : 4 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / (n : ℝ)) :
    (n : ℝ) / 4 ≤ termB n (2 : ℤ) x := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hx_lt_one : x < 1 := hx1.trans_le ((div_le_one (by positivity)).mpr (by linarith))
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx_lt_one⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx_lt_one
  have heq : termB n (2 : ℤ) x = ((n : ℝ) - 1) * (1 - x) ^ (n - 2) * (2 - (n : ℝ) * x) *
      (2 - ((n : ℝ) - 2) * ((n : ℝ) - 3) * (x / (1 - x)) ^ 2) := by
    have hj := jacobiWeight_mul_deriv_bernsteinBasis (by omega : 1 ≤ n) (by omega : 2 ≤ n) x
    rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) by rfl, Nat.cast_ofNat] at hj
    rw [termB_def, show -(2 * jacobiWeight x / (n : ℝ)) * deriv (auxiliaryT n (2 : ℤ)) x *
        deriv (bernsteinBasis n (2 : ℤ)) x = -(2 / (n : ℝ)) * deriv (auxiliaryT n (2 : ℤ)) x *
          (jacobiWeight x * deriv (bernsteinBasis n (2 : ℤ)) x) by ring,
      hj, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, bernsteinBasis_ofNat,
      choose_two_cast (by omega), deriv_auxiliaryT n ((2 : ℕ) : ℤ) hx]
    have hx' : x ≠ 0 := hx0.ne'
    have h1x' : 1 - x ≠ 0 := h1x.ne'
    have hn' : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; ring
  have hpow : (1 / 3 : ℝ) ≤ (1 - x) ^ (n - 2) := by
    have h1 := one_sub_pow_ge_third (by omega) hx1
    have h2 : (1 - x) ^ (n - 1) ≤ (1 - x) ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg h1x.le _) (by linarith)
    linarith
  have hnx_lt : (n : ℝ) * x < 1 :=
    (lt_div_iff₀' (by positivity : (0 : ℝ) < n)).mp (by simpa [div_eq_mul_inv] using hx1)
  have hquad_le : ((n : ℝ) - 2) * ((n : ℝ) - 3) * (x / (1 - x)) ^ 2 ≤ 1 := by
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith
    have hsq : (x / (1 - x)) ^ 2 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by
      rw [← one_div_pow]; refine pow_le_pow_left₀ (div_nonneg hx0.le h1x.le) ?_ 2
      rw [div_le_div_iff₀ h1x hn1_pos]; linarith
    refine (mul_le_mul_of_nonneg_left hsq (by nlinarith)).trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; nlinarith
  have hfac1 : ((n : ℝ) - 1) * (1 / 3) ≤ ((n : ℝ) - 1) * (1 - x) ^ (n - 2) :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  have hfac2 : ((n : ℝ) - 1) * (1 / 3) * 1 ≤
      ((n : ℝ) - 1) * (1 - x) ^ (n - 2) * (2 - (n : ℝ) * x) :=
    mul_le_mul hfac1 (by linarith) zero_le_one (by linarith)
  have hfac3 := mul_le_mul hfac2
    (by linarith : 1 ≤ 2 - ((n : ℝ) - 2) * ((n : ℝ) - 3) * (x / (1 - x)) ^ 2)
    zero_le_one (by linarith)
  rw [heq]; exact (by linarith : (n : ℝ) / 4 ≤ ((n : ℝ) - 1) * (1 / 3) * 1 * 1).trans hfac3

/-! ### Erratum Counterexample, Sharp Repair, and Lemma 4.2 -/

/-- Counterexample refuting the paper's intermediate claim $b_n(x) \le 4.5\,n$:
at $n = 200$ and $x = 1/500$, $b_{200}(1/500) > 4.5 \cdot 200$. -/
theorem erratum_eq_4_10_counterexample :
    ∃ (n : ℕ) (x : ℝ), 2 ≤ n ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧ (4.5 : ℝ) * (n : ℝ) < auxiliaryB n x := by
  refine ⟨200, (1 / 500 : ℝ), by omega, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hx : (1 / 500 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb := auxiliaryB_eq_four_pred_add_two_max (by omega : 2 ≤ 200) hx
  have hsingle : -termB 200 (1 : ℤ) (1 / 500 : ℝ) ≤
      ∑ k ∈ Finset.range (200 + 1), max (-termB 200 (k : ℤ) (1 / 500 : ℝ)) 0 :=
    (le_max_left _ 0).trans (Finset.single_le_sum
      (f := fun k : ℕ ↦ max (-termB 200 (k : ℤ) (1 / 500 : ℝ)) 0)
      (fun k _ ↦ le_max_right _ 0) (by simp))
  have hbern : (303 / 500 : ℝ) ≤ (1 - (1 / 500 : ℝ)) ^ 197 := by
    rw [show (303 / 500 : ℝ) = 1 + ((197 : ℕ) : ℝ) * (-1 / 500 : ℝ) by norm_num,
      show (1 - (1 / 500 : ℝ)) = 1 + (-1 / 500 : ℝ) by ring]
    exact one_add_mul_le_pow (by norm_num) 197
  have hterm_ge : (945648 / 10000 : ℝ) * (303 / 500) ≤ -termB 200 (1 : ℤ) (1 / 500 : ℝ) := by
    rw [neg_termB_one_eq (by omega : 3 ≤ 200) hx, show (200 - 3 : ℕ) = 197 by rfl,
      show 2 * ((200 : ℕ) : ℝ) * (((200 : ℕ) : ℝ) - 1) * (((200 : ℕ) : ℝ) - 2) *
        (1 / 500 : ℝ) * (1 / ((200 : ℕ) : ℝ) - 1 / 500) = (945648 / 10000 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left hbern (by norm_num)
  norm_num at hb hterm_ge ⊢; linarith

private lemma sum_max_neg_termB_le_half_of_not_lt {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) (hcase : ¬(4 ≤ n ∧ x < 1 / (n : ℝ))) :
    2 * ∑ k ∈ Finset.range (n + 1), max (-termB n (k : ℤ) x) 0 ≤ (n : ℝ) / 2 := by
  by_cases hpos : ∀ k ∈ Finset.range (n + 1), 0 ≤ termB n (k : ℤ) x
  · rw [Finset.sum_eq_zero fun k hk ↦ max_eq_right (neg_nonpos.mpr (hpos k hk)), mul_zero]
    positivity
  push Not at hpos; obtain ⟨k₀, hk₀_mem, hk₀_lt⟩ := hpos
  obtain ⟨hk₀1, hk₀_half, hk₀_low, hk₀_high, _⟩ :=
    termB_neg_imp hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk₀_mem)) hx0 hx1 hk₀_lt
  have hunique : ∀ k ∈ Finset.range (n + 1), k ≠ k₀ → max (-termB n (k : ℤ) x) 0 = 0 := by
    intro k hk hne; rw [max_eq_right_iff, neg_nonpos]; by_contra hlt; push Not at hlt
    obtain ⟨_, _, hk_low, hk_high, _⟩ :=
      termB_neg_imp hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hx0 hx1 hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 := (div_lt_div_iff_of_pos_right hn_pos).mp (hk₀_low.trans hk_high)
    have h2 := (div_lt_div_iff_of_pos_right hn_pos).mp (hk_low.trans hk₀_high)
    have : k₀ < k + 1 := by exact_mod_cast (by linarith : (k₀ : ℝ) < (k : ℝ) + 1)
    have : k < k₀ + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (k₀ : ℝ) + 1)
    omega
  rw [Finset.sum_eq_single k₀ hunique (fun h ↦ absurd hk₀_mem h), max_eq_left (by linarith)]
  rcases eq_or_lt_of_le hk₀1 with rfl | hk₀2
  · have hn3 : n = 3 := by by_contra hne; exact hcase ⟨by omega, by simpa using hk₀_high⟩
    subst hn3; have h3 := neg_termB_one_sharp_le le_rfl hx0 (by simpa using hk₀_high)
    norm_num at h3; linarith
  · exact two_mul_neg_termB_le_half (by omega) hk₀2 hk₀_half hx0 hx1 hk₀_lt

private lemma sum_max_neg_termB_le_of_lt {n : ℕ} (hn : 4 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x < 1 / (n : ℝ)) :
    2 * ∑ k ∈ Finset.range (n + 1), max (-termB n (k : ℤ) x) 0 ≤ (n : ℝ) := by
  have hx_half : x ≤ 1 / 2 := hx1.le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num; exact_mod_cast (by omega : 2 ≤ n))
  have hzero : ∀ k ∈ Finset.range (n + 1), k ≠ 1 → max (-termB n (k : ℤ) x) 0 = 0 := by
    intro k hk hne; rw [max_eq_right_iff, neg_nonpos]; by_contra hlt; push Not at hlt
    obtain ⟨hk1, _, hk_low, _, _⟩ :=
      termB_neg_imp (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hx0 hx_half hlt
    have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
    linarith [div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ (k : ℝ) - 1)
      (by positivity : (0 : ℝ) ≤ n)]
  rw [Finset.sum_eq_single 1 hzero (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
  simp only [Nat.cast_one]
  rcases le_total (termB n (1 : ℤ) x) 0 with ht | ht
  · rw [max_eq_left (neg_nonneg.mpr ht)]; linarith [neg_termB_one_le (by omega) hx0 hx1]
  · rw [max_eq_right (neg_nonpos.mpr ht), mul_zero]; positivity

/-- Sharp upper bound $b_n(x) \le 5\,n$ on $(0, 1)$ for $n \ge 2$. -/
theorem auxiliaryB_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryB n x ≤ 5 * (n : ℝ) := by
  wlog hx_half : x ≤ 1 / 2 generalizing x
  · have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
    rw [← auxiliaryB_symm hx]; exact this hx' (by linarith)
  rw [auxiliaryB_eq_four_pred_add_two_max hn hx]
  by_cases hcase : 4 ≤ n ∧ x < 1 / (n : ℝ)
  · linarith [sum_max_neg_termB_le_of_lt hcase.1 hx.1 hcase.2]
  · linarith [sum_max_neg_termB_le_half_of_not_lt hn hx.1 hx_half hcase]

/-- Combined bound $d_n(x) \le 6.5\,n$ on $(0, 1)$ for $n \ge 2$. -/
theorem auxiliaryD_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    auxiliaryD n x ≤ (13 / 2 : ℝ) * (n : ℝ) := by
  wlog hx_half : x ≤ 1 / 2 generalizing x
  · have hx' : 1 - x ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
    rw [← auxiliaryD_symm hx]; exact this hx' (by linarith)
  have hA := auxiliaryA_eq hn hx
  by_cases hcase : 4 ≤ n ∧ x < 1 / (n : ℝ)
  · have hB_le : auxiliaryB n x ≤ 4 * ((n : ℝ) - 1) + (n : ℝ) := by
      rw [auxiliaryB_eq_four_pred_add_two_max hn hx]
      linarith [sum_max_neg_termB_le_of_lt hcase.1 hx.1 hcase.2]
    have hA2 := termA_two_ge hcase.1 hx.1 hcase.2
    have hB2 := termB_two_ge hcase.1 hx.1 hcase.2
    have h2_mem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hdiff2 : |-termA n (2 : ℤ) x + termB n (2 : ℤ) x| ≤
        |termA n (2 : ℤ) x| + |termB n (2 : ℤ) x| - (n : ℝ) / 2 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [abs_of_nonneg (by linarith : 0 ≤ termA n (2 : ℤ) x),
        abs_of_nonneg (by linarith : 0 ≤ termB n (2 : ℤ) x)]
      rcases abs_cases (-termA n (2 : ℤ) x + termB n (2 : ℤ) x) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hD_le : auxiliaryD n x ≤ auxiliaryA n x + auxiliaryB n x - (n : ℝ) / 2 := by
      rw [auxiliaryD_def, auxiliaryA_def, auxiliaryB_def, ← Finset.sum_add_distrib,
        ← Finset.add_sum_erase _ _ h2_mem,
        ← Finset.add_sum_erase _ (fun k : ℕ ↦ |termA n (k : ℤ) x| + |termB n (k : ℤ) x|) h2_mem]
      have hother := Finset.sum_le_sum (s := (Finset.range (n + 1)).erase 2)
        fun k _ ↦ by simpa [abs_neg] using abs_add_le (-termA n (k : ℤ) x) (termB n (k : ℤ) x)
      norm_num at hdiff2 ⊢; linarith
    linarith
  · have hB_le : auxiliaryB n x ≤ 4 * ((n : ℝ) - 1) + (n : ℝ) / 2 := by
      rw [auxiliaryB_eq_four_pred_add_two_max hn hx]
      linarith [sum_max_neg_termB_le_half_of_not_lt hn hx.1 hx_half hcase]
    have hD_le : auxiliaryD n x ≤ auxiliaryA n x + auxiliaryB n x := by
      rw [auxiliaryD_def, auxiliaryA_def, auxiliaryB_def, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by
        simpa [abs_neg] using abs_add_le (-termA n (k : ℤ) x) (termB n (k : ℤ) x)
    linarith

/-- Total basis estimate
$\sum_{k=0}^n |\widetilde{D} \widetilde{P}_{n, k}(x)| \le \widetilde{C}\,n$
on $(0, 1)$ for $n \ge 2$. -/
theorem sum_abs_weightedSecondDerivFun_modifiedBernsteinBasis_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (n + 1),
        |weightedSecondDerivFun (modifiedBernsteinBasis n (k : ℤ)) x| ≤
      bernsteinTypeConst * (n : ℝ) := by
  have hsum : ∑ k ∈ Finset.range (n + 1),
        |weightedSecondDerivFun (modifiedBernsteinBasis n (k : ℤ)) x| ≤
      auxiliaryD n x + auxiliaryC n x := by
    rw [auxiliaryD_def, auxiliaryC_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [weightedSecondDerivFun_modifiedBernsteinBasis_eq hn (k : ℤ) hx]; exact abs_add_le _ _
  have hD := auxiliaryD_le hn hx; have hC := auxiliaryC_le hn hx
  rw [bernsteinTypeConst_def]; linarith

private lemma abs_goodmanSharmaCoeff_le {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (f : C(unitInterval, ℝ)) :
    |goodmanSharmaCoeff n k f| ≤ ‖f‖ := by
  by_cases hk0 : k = 0
  · subst hk0; rw [goodmanSharmaCoeff_zero]; exact ContinuousMap.norm_coe_le_norm f 0
  by_cases hkn : k = n
  · subst hkn; rw [goodmanSharmaCoeff_self (by omega)]; exact ContinuousMap.norm_coe_le_norm f 1
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [goodmanSharmaCoeff_of_lt hk0 (lt_of_le_of_ne hk hkn), abs_mul, abs_of_nonneg hn1]
  have hint : |∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t| ≤
      ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * ‖f‖ := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (((contDiff_bernsteinBasis (n - 2) ((k : ℤ) - 1)).continuous.mul
        continuous_const).intervalIntegrable 0 1)
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hP := bernsteinBasis_nonneg (Ioc_subset_Icc_self ht) (n - 2) ((k : ℤ) - 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left (abs_evalUnit_le_norm f (Ioc_subset_Icc_self ht)) hP
  have hbeta := integral_bernsteinBasis_mul_pow hn (Nat.one_le_iff_ne_zero.mpr hk0) (by omega) 0
  simp only [Finset.range_zero, Finset.prod_empty, div_one, pow_zero, mul_one] at hbeta
  refine (mul_le_mul_of_nonneg_left hint hn1).trans_eq ?_
  rw [intervalIntegral.integral_mul_const, ← mul_assoc, hbeta, one_mul]

/-- Pointwise Bernstein-type inequality
$|\widetilde{D} \widetilde{U}_n f(x)| \le \widetilde{C}\,n\,\|f\|$
for $n \ge 2$, $f \in C([0, 1])$, and $x \in [0, 1]$. -/
theorem lemma_4_2_pointwise {n : ℕ} (hn : 2 ≤ n) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    |weightedSecondDeriv (modifiedGoodmanSharmaOp n f) (x : ℝ)| ≤
      bernsteinTypeConst * (n : ℝ) * ‖f‖ := by
  have hnonneg : 0 ≤ bernsteinTypeConst * (n : ℝ) * ‖f‖ :=
    mul_nonneg (mul_nonneg bernsteinTypeConst_pos.le (Nat.cast_nonneg n)) (norm_nonneg f)
  rcases x.2.1.eq_or_lt with hx0 | hx0
  · rw [← hx0, weightedSecondDeriv_zero, abs_zero]; exact hnonneg
  rcases x.2.2.eq_or_lt with hx1 | hx1
  · rw [hx1, weightedSecondDeriv_one, abs_zero]; exact hnonneg
  have hxIoo : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  let p : ℕ → ℝ → ℝ := fun k t ↦ bernsteinBasis n (k : ℤ) t -
    (1 / (n : ℝ)) * (jacobiWeight t * iteratedDeriv 2 (bernsteinBasis n (k : ℤ)) t)
  have hp_smooth : ∀ k ∈ Finset.range (n + 1), ContDiff ℝ (⊤ : ℕ∞) (p k) := fun k _ ↦ by
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 (bernsteinBasis n (k : ℤ))) := by
      rw [show iteratedDeriv 2 (bernsteinBasis n (k : ℤ)) = fun t ↦ (n : ℝ) * ((n : ℝ) - 1) *
          (bernsteinBasis (n - 2) ((k : ℤ) - 2) t - 2 * bernsteinBasis (n - 2) ((k : ℤ) - 1) t +
            bernsteinBasis (n - 2) (k : ℤ) t) from
        funext (iteratedDeriv_two_bernsteinBasis hn (k : ℤ))]
      exact contDiff_const.mul (((contDiff_bernsteinBasis _ _).sub
        (contDiff_const.mul (contDiff_bernsteinBasis _ _))).add (contDiff_bernsteinBasis _ _))
    have hphi : ContDiff ℝ (⊤ : ℕ∞) jacobiWeight := by
      rw [show jacobiWeight = fun t : ℝ ↦ t * (1 - t) from funext jacobiWeight_def]
      exact contDiff_id.mul (contDiff_const.sub contDiff_id)
    exact (contDiff_bernsteinBasis n (k : ℤ)).sub (contDiff_const.mul (hphi.mul h2))
  have hp_eq : ∀ k (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
      p k t = modifiedBernsteinBasis n (k : ℤ) t := fun k t ht ↦ by
    simp only [p, modifiedBernsteinBasis_def, weightedSecondDerivFun_of_mem_Ioo _ ht]
  have heq_op : evalUnit (modifiedGoodmanSharmaOp n f) =ᶠ[𝓝 (x : ℝ)]
      fun t ↦ ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * p k t := by
    filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with t ht
    rw [evalUnit_of_mem _ (Ioo_subset_Icc_self ht), modifiedGoodmanSharmaOp_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hp_eq k t ht]
  have hderiv_op : weightedSecondDeriv (modifiedGoodmanSharmaOp n f) (x : ℝ) =
      ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f *
        weightedSecondDerivFun (modifiedBernsteinBasis n (k : ℤ)) (x : ℝ) := by
    rw [weightedSecondDeriv_of_mem_Ioo _ hxIoo, heq_op.iteratedDeriv_eq 2,
      iteratedDeriv_two_sum (Finset.range (n + 1)) (goodmanSharmaCoeff n · f) p hp_smooth (x : ℝ),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq : p k =ᶠ[𝓝 (x : ℝ)] modifiedBernsteinBasis n (k : ℤ) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) (fun t ht ↦ hp_eq k t ht)
    rw [hk_eq.iteratedDeriv_eq 2, weightedSecondDerivFun_of_mem_Ioo _ hxIoo]; ring
  rw [hderiv_op]
  have hterm : ∑ k ∈ Finset.range (n + 1),
        |goodmanSharmaCoeff n k f *
          weightedSecondDerivFun (modifiedBernsteinBasis n (k : ℤ)) (x : ℝ)| ≤
      ∑ k ∈ Finset.range (n + 1),
        ‖f‖ * |weightedSecondDerivFun (modifiedBernsteinBasis n (k : ℤ)) (x : ℝ)| :=
    Finset.sum_le_sum fun k hk ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_goodmanSharmaCoeff_le hn
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) f) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hterm.trans ?_)
  rw [← Finset.mul_sum, mul_comm (bernsteinTypeConst * (n : ℝ)) ‖f‖]
  exact mul_le_mul_of_nonneg_left
    (sum_abs_weightedSecondDerivFun_modifiedBernsteinBasis_le hn hxIoo) (norm_nonneg f)

/-- Bernstein-type inequality
$\|\widetilde{D} \widetilde{U}_n f\|_{L^\infty} \le \widetilde{C}\,n\,\|f\|$
for $n \ge 2$ and $f \in C([0, 1])$. -/
theorem lemma_4_2 {n : ℕ} (hn : 2 ≤ n) (f : C(unitInterval, ℝ)) :
    linftyUnitNorm (weightedSecondDeriv (modifiedGoodmanSharmaOp n f)) ≤
      bernsteinTypeConst * (n : ℝ) * ‖f‖ :=
  linftyUnitNorm_le_of_bound
    (mul_nonneg (mul_nonneg bernsteinTypeConst_pos.le (Nat.cast_nonneg n)) (norm_nonneg f))
    fun x hx ↦ lemma_4_2_pointwise hn f ⟨x, Ioo_subset_Icc_self hx⟩

end Papers.arxiv_2410_06908
