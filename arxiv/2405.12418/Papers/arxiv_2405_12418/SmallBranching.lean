module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder and Anish Sarkar,
   "Learning models on rooted regular trees with majority update policy: convergence and phase
   transition", arXiv:2405.12418 (v1), https://arxiv.org/abs/2405.12418v1. Original paper copyright
   (c) 2024 Moumanti Podder and Anish Sarkar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_12418.MajorityPoly

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small Branching Thresholds ($m = 3$ and $m = 4$)

Explicit evaluation of the symmetric majority kernel $f_m(k)$, update polynomial $g_m(x)$, first
derivative $g'_m(x)$, midpoint slope $g'_m(1 / 2)$, and analytical threshold-root
characterization for equal child retention probabilities $p_B = p_R = p$ at branching factors
$m = 3$ and $m = 4$ (`arXiv:2405.12418v1`).

## Main declarations

- Ternary symmetric case ($m = 3$):
  `majorityKernel_three_equal_zero`, `majorityKernel_three_equal_one`,
  `majorityKernel_three_equal_two`, `majorityKernel_three_equal_three`,
  `majorityPoly_three_equal_bernstein`, `majorityPoly_three_equal_eq`,
  `deriv_majorityPoly_three_equal`, `deriv_majorityPoly_three_equal_half`,
  `equalThresholdThreeVal`, `equalThresholdThreeVal_def`,
  `strictMono_three_equal_cubic`, `three_equal_cubic_eval_threshold`,
  `three_equal_cubic_eq_zero_iff`, `three_equal_cubic_le_zero_iff`,
  `three_equal_cubic_pos_iff`, `deriv_majorityPoly_three_equal_half_le_one_iff`,
  `one_lt_deriv_majorityPoly_three_equal_half_iff`, `equalThresholdThreeVal_mem_Ioo`.
- Quaternary symmetric case ($m = 4$):
  `majorityKernel_four_equal_zero`, `majorityKernel_four_equal_one`,
  `majorityKernel_four_equal_two`, `majorityKernel_four_equal_three`,
  `majorityKernel_four_equal_four`, `majorityPoly_four_equal_bernstein`,
  `majorityPoly_four_equal_eq`, `deriv_majorityPoly_four_equal`,
  `deriv_majorityPoly_four_equal_half`, `fourEqualQuartic`, `fourEqualQuartic_def`,
  `fourEqualQuartic_apply`, `strictConcaveOn_fourEqualQuartic`,
  `strictMonoOn_fourEqualQuartic_Iic`, `strictAntiOn_fourEqualQuartic_Ici`,
  `existsUnique_root_fourEqualQuartic_Iic`, `existsUnique_root_fourEqualQuartic_Ici`,
  `fourEqualQuartic_roots`, `deriv_majorityPoly_four_equal_threshold`.

## Source correspondence

- `Fourth_draft.tex` (`arXiv:2405.12418v1`):
  - `\label{subsec:small_m}` (lines 719–770): `majorityKernel_three_equal_zero`,
    `majorityKernel_three_equal_one`, `majorityKernel_three_equal_two`,
    `majorityKernel_three_equal_three`, `majorityPoly_three_equal_bernstein`,
    `majorityPoly_three_equal_eq`, `deriv_majorityPoly_three_equal`,
    `deriv_majorityPoly_three_equal_half`, `equalThresholdThreeVal`,
    `strictMono_three_equal_cubic`, `three_equal_cubic_eval_threshold`,
    `three_equal_cubic_eq_zero_iff`, `three_equal_cubic_le_zero_iff`,
    `three_equal_cubic_pos_iff`, `deriv_majorityPoly_three_equal_half_le_one_iff`,
    `one_lt_deriv_majorityPoly_three_equal_half_iff`, `equalThresholdThreeVal_mem_Ioo`,
    `majorityKernel_four_equal_zero`, `majorityKernel_four_equal_one`,
    `majorityKernel_four_equal_two`, `majorityKernel_four_equal_three`,
    `majorityKernel_four_equal_four`, `majorityPoly_four_equal_bernstein`,
    `majorityPoly_four_equal_eq`, `deriv_majorityPoly_four_equal`,
    `deriv_majorityPoly_four_equal_half`, `fourEqualQuartic`,
    `strictConcaveOn_fourEqualQuartic`, `strictMonoOn_fourEqualQuartic_Iic`,
    `strictAntiOn_fourEqualQuartic_Ici`, `existsUnique_root_fourEqualQuartic_Iic`,
    `existsUnique_root_fourEqualQuartic_Ici`, `fourEqualQuartic_roots`,
    `deriv_majorityPoly_four_equal_threshold`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12418

open Set
open scoped Topology unitInterval

/-! ### 1. Symmetric Ternary Branching ($m = 3$) -/

/-- Explicit value of the $m = 3$ symmetric majority kernel at $k = 0$:
$f_3(0) = \frac{1}{2}(1 - p)^3$. -/
theorem majorityKernel_three_equal_zero (p : unitInterval) :
    majorityKernel 3 p p 0 = (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 3 :=
  majorityKernel_zero 3 p p

/-- Explicit value of the $m = 3$ symmetric majority kernel at $k = 1$:
$f_3(1) = p(1 - p)^2 + p^2(1 - p) + \frac{1}{2}(1 - p)^3$. -/
theorem majorityKernel_three_equal_one (p : unitInterval) :
    majorityKernel 3 p p 1 =
      (p : ℝ) * (1 - (p : ℝ)) ^ 2 + (p : ℝ) ^ 2 * (1 - (p : ℝ)) +
        (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 3 := by
  rw [majorityKernel_eq_sum]
  simp only [Nat.reduceAdd, Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, pow_zero, pow_one, one_mul, mul_one]
  rw [majorityTieWeight_self, majorityTieWeight_of_gt (by decide),
    majorityTieWeight_of_gt (by decide), majorityTieWeight_of_lt (by decide),
    majorityTieWeight_self, majorityTieWeight_of_gt (by decide)]
  ring

/-- Explicit value of the $m = 3$ symmetric majority kernel at $k = 2$ via reflection symmetry:
$f_3(2) = 1 - f_3(1)$. -/
theorem majorityKernel_three_equal_two (p : unitInterval) :
    majorityKernel 3 p p 2 =
      1 - ((p : ℝ) * (1 - (p : ℝ)) ^ 2 + (p : ℝ) ^ 2 * (1 - (p : ℝ)) +
        (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 3) := by
  have h := majorityKernel_symm (m := 3) (k := 1) p (by decide)
  rw [majorityKernel_three_equal_one] at h
  exact h

/-- Explicit value of the $m = 3$ symmetric majority kernel at $k = 3$ via reflection symmetry:
$f_3(3) = 1 - \frac{1}{2}(1 - p)^3$. -/
theorem majorityKernel_three_equal_three (p : unitInterval) :
    majorityKernel 3 p p 3 = 1 - (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 3 := by
  have h := majorityKernel_symm (m := 3) (k := 0) p (by decide)
  rw [majorityKernel_three_equal_zero] at h
  exact h

/-- Bernstein expansion of $g_3(x)$ when $p_B = p_R = p$ in terms of $f_3(0)$ and $f_3(1)$. -/
theorem majorityPoly_three_equal_bernstein (p : unitInterval) (x : ℝ) :
    majorityPoly 3 p p x =
      majorityKernel 3 p p 0 * (1 - x) ^ 3 +
        3 * majorityKernel 3 p p 1 * x * (1 - x) ^ 2 +
        3 * (1 - majorityKernel 3 p p 1) * x ^ 2 * (1 - x) +
        (1 - majorityKernel 3 p p 0) * x ^ 3 := by
  rw [majorityPoly_def]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero,
    Nat.sub_self, mul_one]
  have hc1 : ((3 : ℕ).choose 1 : ℝ) = 3 := by norm_num
  have hc2 : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
  have hs1 : (3 - 1 : ℕ) = 2 := rfl
  have hs2 : (3 - 2 : ℕ) = 1 := rfl
  have hk2 := majorityKernel_symm (m := 3) (k := 1) p (by decide)
  have hk3 := majorityKernel_symm (m := 3) (k := 0) p (by decide)
  change majorityKernel 3 p p 0 * (1 - x) ^ 3 +
      majorityKernel 3 p p 1 * ((3 : ℕ).choose 1 : ℝ) * x * (1 - x) ^ (3 - 1) +
      majorityKernel 3 p p 2 * ((3 : ℕ).choose 2 : ℝ) * x ^ 2 * (1 - x) ^ (3 - 2) +
      majorityKernel 3 p p 3 * x ^ 3 = _
  rw [hc1, hc2, hs1, hs2, pow_one, hk2, hk3]
  ring

/-- Explicit cubic formula for $g_3(x)$ when $p_B = p_R = p$. -/
theorem majorityPoly_three_equal_eq (p : unitInterval) (x : ℝ) :
    majorityPoly 3 p p x =
      (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 3 * (1 - 2 * x) * (1 - x + x ^ 2) +
        3 * ((p : ℝ) * (1 - (p : ℝ)) ^ 2 + (p : ℝ) ^ 2 * (1 - (p : ℝ)) +
          (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 3) * x * (1 - x) * (1 - 2 * x) +
        3 * x ^ 2 - 2 * x ^ 3 := by
  rw [majorityPoly_three_equal_bernstein, majorityKernel_three_equal_zero,
    majorityKernel_three_equal_one]
  ring

/-- Pointwise first derivative $g'_3(x)$ when $p_B = p_R = p$. -/
theorem deriv_majorityPoly_three_equal (p : unitInterval) (x : ℝ) :
    deriv (majorityPoly 3 p p) x =
      -(3 / 2 : ℝ) * (1 - (p : ℝ)) ^ 3 * (1 - 2 * x + 2 * x ^ 2) +
        (3 / 2 : ℝ) * (1 - (p : ℝ)) * (1 + (p : ℝ) ^ 2) * (1 - 6 * x + 6 * x ^ 2) +
        6 * x - 6 * x ^ 2 := by
  rw [deriv_majorityPoly]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, mul_one]
  rw [majorityKernel_three_equal_zero, majorityKernel_three_equal_one,
    majorityKernel_three_equal_two, majorityKernel_three_equal_three]
  ring

/-- Midpoint slope $g'_3(1 / 2) = \frac{3}{2} p^3 - 3 p^2 + 3 p$ when $p_B = p_R = p$. -/
theorem deriv_majorityPoly_three_equal_half (p : unitInterval) :
    deriv (majorityPoly 3 p p) (1 / 2) =
      (3 / 2 : ℝ) * (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + 3 * (p : ℝ) := by
  rw [deriv_majorityPoly_three_equal]
  ring

/-- Closed-form radical value $p(3) = \frac{1}{3}(2 + 2^{1 / 3} - 2^{2 / 3})$ of the critical
retention probability for symmetric ternary trees ($m = 3$). -/
noncomputable def equalThresholdThreeVal : ℝ :=
  (1 / 3 : ℝ) * (2 + (2 : ℝ) ^ ((1 : ℝ) / 3) - (2 : ℝ) ^ ((2 : ℝ) / 3))

/-- Definitional expansion of `equalThresholdThreeVal`. -/
theorem equalThresholdThreeVal_def :
    equalThresholdThreeVal =
      (1 / 3 : ℝ) * (2 + (2 : ℝ) ^ ((1 : ℝ) / 3) - (2 : ℝ) ^ ((2 : ℝ) / 3)) := by rfl

private lemma hasDerivAt_three_equal_cubic (p : ℝ) :
    HasDerivAt (fun q : ℝ ↦ (3 / 2 : ℝ) * q ^ 3 - 3 * q ^ 2 + 3 * q - 1)
      ((9 / 2 : ℝ) * p ^ 2 - 6 * p + 3) p := by
  have h3 : HasDerivAt (fun q : ℝ ↦ (3 / 2 : ℝ) * q ^ 3) ((3 / 2 : ℝ) * (3 * p ^ 2)) p := by
    simpa using (hasDerivAt_pow 3 p).const_mul (3 / 2 : ℝ)
  have h2 : HasDerivAt (fun q : ℝ ↦ 3 * q ^ 2) (3 * (2 * p)) p := by
    simpa using (hasDerivAt_pow 2 p).const_mul (3 : ℝ)
  have h1 : HasDerivAt (fun q : ℝ ↦ 3 * q) 3 p := by
    simpa using (hasDerivAt_id p).const_mul (3 : ℝ)
  refine (((h3.sub h2).add h1).sub_const 1).congr_deriv ?_
  ring

/-- The shifted midpoint-slope cubic $p \mapsto \frac{3}{2} p^3 - 3 p^2 + 3 p - 1$ is strictly
increasing on all of $\mathbb{R}$. -/
theorem strictMono_three_equal_cubic :
    StrictMono (fun p : ℝ ↦ (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p - 1) := by
  refine strictMono_of_deriv_pos fun p ↦ ?_
  rw [(hasDerivAt_three_equal_cubic p).deriv]
  have hsq : (9 / 2 : ℝ) * p ^ 2 - 6 * p + 3 = (9 / 2 : ℝ) * (p - 2 / 3) ^ 2 + 1 := by ring
  rw [hsq]
  positivity

/-- `equalThresholdThreeVal` is an exact root of $\frac{3}{2} p^3 - 3 p^2 + 3 p - 1$. -/
theorem three_equal_cubic_eval_threshold :
    (3 / 2 : ℝ) * equalThresholdThreeVal ^ 3 - 3 * equalThresholdThreeVal ^ 2 +
      3 * equalThresholdThreeVal - 1 = 0 := by
  set c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hc2 : (2 : ℝ) ^ ((2 : ℝ) / 3) = c ^ 2 := by
    have hexp : ((2 : ℝ) / 3) = ((1 : ℝ) / 3) * (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_mul_natCast zero_le_two]
  have hc3 : c ^ 3 = 2 := by
    calc
      c ^ 3 = (2 : ℝ) ^ (((1 : ℝ) / 3) * (3 : ℕ)) :=
        (Real.rpow_mul_natCast zero_le_two ((1 : ℝ) / 3) 3).symm
      _ = (2 : ℝ) ^ (1 : ℝ) := by norm_num
      _ = 2 := Real.rpow_one 2
  rw [equalThresholdThreeVal_def, hc2]
  change (3 / 2 : ℝ) * ((1 / 3 : ℝ) * (2 + c - c ^ 2)) ^ 3 -
      3 * ((1 / 3 : ℝ) * (2 + c - c ^ 2)) ^ 2 +
      3 * ((1 / 3 : ℝ) * (2 + c - c ^ 2)) - 1 = 0
  linear_combination ((1 / 18 : ℝ) * (-c ^ 3 + 3 * c ^ 2 - 3 * c - 1)) * hc3

/-- `equalThresholdThreeVal` is the unique real root of
$\frac{3}{2} p^3 - 3 p^2 + 3 p - 1 = 0$ on $\mathbb{R}$. -/
theorem three_equal_cubic_eq_zero_iff (p : ℝ) :
    (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p - 1 = 0 ↔ p = equalThresholdThreeVal := by
  rw [← three_equal_cubic_eval_threshold]
  exact strictMono_three_equal_cubic.injective.eq_iff

/-- On $\mathbb{R}$, $\frac{3}{2} p^3 - 3 p^2 + 3 p \le 1$ holds if and only if
$p \le \mathrm{equalThresholdThreeVal}$. -/
theorem three_equal_cubic_le_zero_iff (p : ℝ) :
    (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p ≤ 1 ↔ p ≤ equalThresholdThreeVal := by
  have hiff :
      (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p ≤ 1 ↔
        (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p - 1 ≤
          (3 / 2 : ℝ) * equalThresholdThreeVal ^ 3 - 3 * equalThresholdThreeVal ^ 2 +
            3 * equalThresholdThreeVal - 1 := by
    rw [three_equal_cubic_eval_threshold]
    constructor <;> intro h <;> linarith
  exact hiff.trans strictMono_three_equal_cubic.le_iff_le

/-- On $\mathbb{R}$, $1 < \frac{3}{2} p^3 - 3 p^2 + 3 p$ holds if and only if
$\mathrm{equalThresholdThreeVal} < p$. -/
theorem three_equal_cubic_pos_iff (p : ℝ) :
    1 < (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p ↔ equalThresholdThreeVal < p := by
  have hiff :
      1 < (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p ↔
        (3 / 2 : ℝ) * equalThresholdThreeVal ^ 3 - 3 * equalThresholdThreeVal ^ 2 +
            3 * equalThresholdThreeVal - 1 <
          (3 / 2 : ℝ) * p ^ 3 - 3 * p ^ 2 + 3 * p - 1 := by
    rw [three_equal_cubic_eval_threshold]
    constructor <;> intro h <;> linarith
  exact hiff.trans strictMono_three_equal_cubic.lt_iff_lt

/-- For $p \in [0, 1]$, the midpoint derivative $g'_3(1 / 2)$ satisfies $g'_3(1 / 2) \le 1$ if
and only if $p \le \mathrm{equalThresholdThreeVal}$. -/
theorem deriv_majorityPoly_three_equal_half_le_one_iff (p : unitInterval) :
    deriv (majorityPoly 3 p p) (1 / 2) ≤ 1 ↔ (p : ℝ) ≤ equalThresholdThreeVal := by
  rw [deriv_majorityPoly_three_equal_half, three_equal_cubic_le_zero_iff]

/-- For $p \in [0, 1]$, the midpoint derivative $g'_3(1 / 2)$ satisfies $1 < g'_3(1 / 2)$ if and
only if $\mathrm{equalThresholdThreeVal} < p$. -/
theorem one_lt_deriv_majorityPoly_three_equal_half_iff (p : unitInterval) :
    1 < deriv (majorityPoly 3 p p) (1 / 2) ↔ equalThresholdThreeVal < (p : ℝ) := by
  rw [deriv_majorityPoly_three_equal_half, three_equal_cubic_pos_iff]

/-- Tight rational enclosure $0.557506 < \mathrm{equalThresholdThreeVal} < 0.557507$. -/
theorem equalThresholdThreeVal_mem_Ioo :
    equalThresholdThreeVal ∈ Set.Ioo (557506 / 1000000 : ℝ) (557507 / 1000000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← strictMono_three_equal_cubic.lt_iff_lt, three_equal_cubic_eval_threshold]
    norm_num
  · rw [← strictMono_three_equal_cubic.lt_iff_lt, three_equal_cubic_eval_threshold]
    norm_num

/-! ### 2. Symmetric Quaternary Branching ($m = 4$) -/

/-- Explicit value of the $m = 4$ symmetric majority kernel at $k = 0$:
$f_4(0) = \frac{1}{2}(1 - p)^4$. -/
theorem majorityKernel_four_equal_zero (p : unitInterval) :
    majorityKernel 4 p p 0 = (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 4 :=
  majorityKernel_zero 4 p p

/-- Explicit value of the $m = 4$ symmetric majority kernel at $k = 1$:
$f_4(1) = p(1 - p)^3 + \frac{3}{2} p^2 (1 - p)^2 + \frac{1}{2}(1 - p)^4$. -/
theorem majorityKernel_four_equal_one (p : unitInterval) :
    majorityKernel 4 p p 1 =
      (p : ℝ) * (1 - (p : ℝ)) ^ 3 + (3 / 2 : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 +
        (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 4 := by
  rw [majorityKernel_eq_sum]
  simp only [Nat.reduceAdd, Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, one_mul, mul_one]
  have hc32 : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
  rw [hc32, majorityTieWeight_self, majorityTieWeight_of_gt (by decide),
    majorityTieWeight_of_gt (by decide), majorityTieWeight_of_gt (by decide),
    majorityTieWeight_of_lt (by decide), majorityTieWeight_self,
    majorityTieWeight_of_gt (by decide), majorityTieWeight_of_gt (by decide)]
  ring

/-- Midpoint value of the $m = 4$ symmetric majority kernel at $k = 2$:
$f_4(2) = 1 / 2$. -/
theorem majorityKernel_four_equal_two (p : unitInterval) :
    majorityKernel 4 p p 2 = 1 / 2 :=
  majorityKernel_two_mul_half 2 p

/-- Explicit value of the $m = 4$ symmetric majority kernel at $k = 3$ via reflection symmetry:
$f_4(3) = 1 - f_4(1)$. -/
theorem majorityKernel_four_equal_three (p : unitInterval) :
    majorityKernel 4 p p 3 =
      1 - ((p : ℝ) * (1 - (p : ℝ)) ^ 3 + (3 / 2 : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 +
        (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 4) := by
  have h := majorityKernel_symm (m := 4) (k := 1) p (by decide)
  rw [majorityKernel_four_equal_one] at h
  exact h

/-- Explicit value of the $m = 4$ symmetric majority kernel at $k = 4$ via reflection symmetry:
$f_4(4) = 1 - \frac{1}{2}(1 - p)^4$. -/
theorem majorityKernel_four_equal_four (p : unitInterval) :
    majorityKernel 4 p p 4 = 1 - (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 4 := by
  have h := majorityKernel_symm (m := 4) (k := 0) p (by decide)
  rw [majorityKernel_four_equal_zero] at h
  exact h

/-- Bernstein expansion of $g_4(x)$ when $p_B = p_R = p$ in terms of $f_4(0)$ and $f_4(1)$. -/
theorem majorityPoly_four_equal_bernstein (p : unitInterval) (x : ℝ) :
    majorityPoly 4 p p x =
      majorityKernel 4 p p 0 * (1 - x) ^ 4 +
        4 * majorityKernel 4 p p 1 * x * (1 - x) ^ 3 +
        6 * (1 / 2 : ℝ) * x ^ 2 * (1 - x) ^ 2 +
        4 * (1 - majorityKernel 4 p p 1) * x ^ 3 * (1 - x) +
        (1 - majorityKernel 4 p p 0) * x ^ 4 := by
  rw [majorityPoly_def]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, Nat.sub_zero,
    Nat.sub_self, mul_one]
  have hc1 : ((4 : ℕ).choose 1 : ℝ) = 4 := by exact_mod_cast (rfl : (4 : ℕ).choose 1 = 4)
  have hc2 : ((4 : ℕ).choose 2 : ℝ) = 6 := by exact_mod_cast (rfl : (4 : ℕ).choose 2 = 6)
  have hc3 : ((4 : ℕ).choose 3 : ℝ) = 4 := by exact_mod_cast (rfl : (4 : ℕ).choose 3 = 4)
  have hs1 : (4 - 1 : ℕ) = 3 := rfl
  have hs2 : (4 - 2 : ℕ) = 2 := rfl
  have hs3 : (4 - 3 : ℕ) = 1 := rfl
  have hk2 := majorityKernel_four_equal_two p
  have hk3 := majorityKernel_symm (m := 4) (k := 1) p (by decide)
  have hk4 := majorityKernel_symm (m := 4) (k := 0) p (by decide)
  change majorityKernel 4 p p 0 * (1 - x) ^ 4 +
      majorityKernel 4 p p 1 * ((4 : ℕ).choose 1 : ℝ) * x * (1 - x) ^ (4 - 1) +
      majorityKernel 4 p p 2 * ((4 : ℕ).choose 2 : ℝ) * x ^ 2 * (1 - x) ^ (4 - 2) +
      majorityKernel 4 p p 3 * ((4 : ℕ).choose 3 : ℝ) * x ^ 3 * (1 - x) ^ (4 - 3) +
      majorityKernel 4 p p 4 * x ^ 4 = _
  rw [hc1, hc2, hc3, hs1, hs2, hs3, pow_one, hk2, hk3, hk4]
  ring

/-- Explicit cubic reduction of $g_4(x)$ when $p_B = p_R = p$ (the degree-$4$ terms cancel by
reflection symmetry). -/
theorem majorityPoly_four_equal_eq (p : unitInterval) (x : ℝ) :
    majorityPoly 4 p p x =
      (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 4 * (1 - 2 * x) * (1 - 2 * x + 2 * x ^ 2) +
        4 * ((p : ℝ) * (1 - (p : ℝ)) ^ 3 +
          (3 / 2 : ℝ) * (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 +
          (1 / 2 : ℝ) * (1 - (p : ℝ)) ^ 4) * x * (1 - x) * (1 - 2 * x) +
        3 * x ^ 2 - 2 * x ^ 3 := by
  rw [majorityPoly_four_equal_bernstein, majorityKernel_four_equal_zero,
    majorityKernel_four_equal_one]
  ring

/-- Pointwise first derivative $g'_4(x)$ when $p_B = p_R = p$. -/
theorem deriv_majorityPoly_four_equal (p : unitInterval) (x : ℝ) :
    deriv (majorityPoly 4 p p) x =
      -2 * (1 - (p : ℝ)) ^ 4 * (1 - 3 * x + 3 * x ^ 2) +
        2 * (1 - (p : ℝ)) ^ 2 * (1 + 2 * (p : ℝ) ^ 2) * (1 - 6 * x + 6 * x ^ 2) +
        6 * x - 6 * x ^ 2 := by
  rw [deriv_majorityPoly]
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, mul_one]
  have hc32 : ((3 : ℕ).choose 2 : ℝ) = 3 := by norm_num
  rw [hc32, majorityKernel_four_equal_zero, majorityKernel_four_equal_one,
    majorityKernel_four_equal_two, majorityKernel_four_equal_three,
    majorityKernel_four_equal_four]
  ring

/-- Midpoint slope $g'_4(1 / 2) = 4 p - 6 p^2 + 6 p^3 - \frac{5}{2} p^4$ when
$p_B = p_R = p$. -/
theorem deriv_majorityPoly_four_equal_half (p : unitInterval) :
    deriv (majorityPoly 4 p p) (1 / 2) =
      4 * (p : ℝ) - 6 * (p : ℝ) ^ 2 + 6 * (p : ℝ) ^ 3 - (5 / 2 : ℝ) * (p : ℝ) ^ 4 := by
  rw [deriv_majorityPoly_four_equal]
  ring

/-- Shifted midpoint-slope quartic polynomial
$q_4(p) = 4 p - 6 p^2 + 6 p^3 - \frac{5}{2} p^4 - 1$ governing the critical probability $p(4)$
for symmetric quaternary trees. -/
noncomputable def fourEqualQuartic (p : ℝ) : ℝ :=
  4 * p - 6 * p ^ 2 + 6 * p ^ 3 - (5 / 2 : ℝ) * p ^ 4 - 1

/-- Unapplied definitional expansion of `fourEqualQuartic`. -/
theorem fourEqualQuartic_def :
    fourEqualQuartic =
      fun p : ℝ ↦ 4 * p - 6 * p ^ 2 + 6 * p ^ 3 - (5 / 2 : ℝ) * p ^ 4 - 1 := by rfl

/-- Pointwise evaluation of `fourEqualQuartic`. -/
@[simp, grind =]
theorem fourEqualQuartic_apply (p : ℝ) :
    fourEqualQuartic p = 4 * p - 6 * p ^ 2 + 6 * p ^ 3 - (5 / 2 : ℝ) * p ^ 4 - 1 := by rfl

private lemma hasDerivAt_fourEqualQuartic (p : ℝ) :
    HasDerivAt fourEqualQuartic (4 - 12 * p + 18 * p ^ 2 - 10 * p ^ 3) p := by
  rw [fourEqualQuartic_def]
  have h1 : HasDerivAt (fun q : ℝ ↦ 4 * q) 4 p := by
    simpa using (hasDerivAt_id p).const_mul (4 : ℝ)
  have h2 : HasDerivAt (fun q : ℝ ↦ 6 * q ^ 2) (6 * (2 * p)) p := by
    simpa using (hasDerivAt_pow 2 p).const_mul (6 : ℝ)
  have h3 : HasDerivAt (fun q : ℝ ↦ 6 * q ^ 3) (6 * (3 * p ^ 2)) p := by
    simpa using (hasDerivAt_pow 3 p).const_mul (6 : ℝ)
  have h4 : HasDerivAt (fun q : ℝ ↦ (5 / 2 : ℝ) * q ^ 4) ((5 / 2 : ℝ) * (4 * p ^ 3)) p := by
    simpa using (hasDerivAt_pow 4 p).const_mul (5 / 2 : ℝ)
  refine ((((h1.sub h2).add h3).sub h4).sub_const 1).congr_deriv ?_
  ring

private lemma deriv_fourEqualQuartic (p : ℝ) :
    deriv fourEqualQuartic p = 4 - 12 * p + 18 * p ^ 2 - 10 * p ^ 3 :=
  (hasDerivAt_fourEqualQuartic p).deriv

private lemma differentiable_fourEqualQuartic : Differentiable ℝ fourEqualQuartic :=
  fun p ↦ (hasDerivAt_fourEqualQuartic p).differentiableAt

private lemma continuous_fourEqualQuartic : Continuous fourEqualQuartic :=
  differentiable_fourEqualQuartic.continuous

private lemma hasDerivAt_deriv_fourEqualQuartic (p : ℝ) :
    HasDerivAt (deriv fourEqualQuartic) (-12 + 36 * p - 30 * p ^ 2) p := by
  have hfun : deriv fourEqualQuartic = fun q : ℝ ↦ 4 - 12 * q + 18 * q ^ 2 - 10 * q ^ 3 :=
    funext deriv_fourEqualQuartic
  rw [hfun]
  have h1 : HasDerivAt (fun q : ℝ ↦ 4 - 12 * q) (-12) p := by
    simpa using ((hasDerivAt_id p).const_mul (12 : ℝ)).const_sub 4
  have h2 : HasDerivAt (fun q : ℝ ↦ 18 * q ^ 2) (18 * (2 * p)) p := by
    simpa using (hasDerivAt_pow 2 p).const_mul (18 : ℝ)
  have h3 : HasDerivAt (fun q : ℝ ↦ 10 * q ^ 3) (10 * (3 * p ^ 2)) p := by
    simpa using (hasDerivAt_pow 3 p).const_mul (10 : ℝ)
  refine ((h1.add h2).sub h3).congr_deriv ?_
  ring

private lemma deriv_fourEqualQuartic_factored (p : ℝ) :
    deriv fourEqualQuartic p = (1 - p) * ((2 / 5 : ℝ) * (5 * p - 2) ^ 2 + 12 / 5) := by
  rw [deriv_fourEqualQuartic]
  ring

/-- `fourEqualQuartic` is strictly concave on all of $\mathbb{R}$. -/
theorem strictConcaveOn_fourEqualQuartic :
    StrictConcaveOn ℝ Set.univ fourEqualQuartic := by
  refine strictConcaveOn_of_deriv2_neg' convex_univ continuous_fourEqualQuartic.continuousOn ?_
  intro p _
  change deriv (deriv fourEqualQuartic) p < 0
  rw [(hasDerivAt_deriv_fourEqualQuartic p).deriv]
  have hsq : -12 + 36 * p - 30 * p ^ 2 = -(6 / 5 : ℝ) * ((5 * p - 3) ^ 2 + 1) := by ring
  rw [hsq]
  have hpos : 0 < (5 * p - 3) ^ 2 + 1 := by positivity
  linarith

/-- `fourEqualQuartic` is strictly increasing on $(-\infty, 1]$. -/
theorem strictMonoOn_fourEqualQuartic_Iic :
    StrictMonoOn fourEqualQuartic (Set.Iic 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic 1) continuous_fourEqualQuartic.continuousOn ?_
  intro p hp
  rw [interior_Iic, Set.mem_Iio] at hp
  rw [deriv_fourEqualQuartic_factored]
  have h1 : 0 < 1 - p := sub_pos.mpr hp
  have h2 : 0 < (2 / 5 : ℝ) * (5 * p - 2) ^ 2 + 12 / 5 := by positivity
  exact mul_pos h1 h2

/-- `fourEqualQuartic` is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_fourEqualQuartic_Ici :
    StrictAntiOn fourEqualQuartic (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) continuous_fourEqualQuartic.continuousOn ?_
  intro p hp
  rw [interior_Ici, Set.mem_Ioi] at hp
  rw [deriv_fourEqualQuartic_factored]
  have h1 : 1 - p < 0 := sub_neg.mpr hp
  have h2 : 0 < (2 / 5 : ℝ) * (5 * p - 2) ^ 2 + 12 / 5 := by positivity
  exact mul_neg_of_neg_of_pos h1 h2

private lemma exists_root_fourEqualQuartic_Ioo_left :
    ∃ r₁ ∈ Set.Ioo (428420 / 1000000 : ℝ) (428421 / 1000000 : ℝ),
      fourEqualQuartic r₁ = 0 := by
  set a : ℝ := 428420 / 1000000
  set b : ℝ := 428421 / 1000000
  have hab : a ≤ b := by norm_num [a, b]
  have ha : fourEqualQuartic a < 0 := by norm_num [a, fourEqualQuartic_apply]
  have hb : 0 < fourEqualQuartic b := by norm_num [b, fourEqualQuartic_apply]
  have hmem : (0 : ℝ) ∈ Set.Icc (fourEqualQuartic a) (fourEqualQuartic b) := ⟨ha.le, hb.le⟩
  obtain ⟨r₁, hr₁Icc, hr₁0⟩ :=
    intermediate_value_Icc hab continuous_fourEqualQuartic.continuousOn hmem
  refine ⟨r₁, ⟨lt_of_le_of_ne hr₁Icc.1 ?_, lt_of_le_of_ne hr₁Icc.2 ?_⟩, hr₁0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

private lemma exists_root_fourEqualQuartic_Ioo_right :
    ∃ r₂ ∈ Set.Ioo (13299 / 10000 : ℝ) (13300 / 10000 : ℝ),
      fourEqualQuartic r₂ = 0 := by
  set a : ℝ := 13299 / 10000
  set b : ℝ := 13300 / 10000
  have hab : a ≤ b := by norm_num [a, b]
  have ha : 0 < fourEqualQuartic a := by norm_num [a, fourEqualQuartic_apply]
  have hb : fourEqualQuartic b < 0 := by norm_num [b, fourEqualQuartic_apply]
  have hmem : (0 : ℝ) ∈ Set.Icc (fourEqualQuartic b) (fourEqualQuartic a) := ⟨hb.le, ha.le⟩
  obtain ⟨r₂, hr₂Icc, hr₂0⟩ :=
    intermediate_value_Icc' hab continuous_fourEqualQuartic.continuousOn hmem
  refine ⟨r₂, ⟨lt_of_le_of_ne hr₂Icc.1 ?_, lt_of_le_of_ne hr₂Icc.2 ?_⟩, hr₂0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- `fourEqualQuartic` has a unique real root on $(-\infty, 1]$. -/
theorem existsUnique_root_fourEqualQuartic_Iic :
    ∃! r₁ : ℝ, r₁ ≤ 1 ∧ fourEqualQuartic r₁ = 0 := by
  obtain ⟨r₁, hr₁Ioo, hr₁0⟩ := exists_root_fourEqualQuartic_Ioo_left
  have hr₁le : r₁ ≤ 1 := by linarith [hr₁Ioo.2]
  refine ⟨r₁, ⟨hr₁le, hr₁0⟩, fun p ⟨hple, hp0⟩ ↦ ?_⟩
  exact strictMonoOn_fourEqualQuartic_Iic.injOn hple hr₁le (hp0.trans hr₁0.symm)

/-- `fourEqualQuartic` has a unique real root on $[1, \infty)$. -/
theorem existsUnique_root_fourEqualQuartic_Ici :
    ∃! r₂ : ℝ, 1 ≤ r₂ ∧ fourEqualQuartic r₂ = 0 := by
  obtain ⟨r₂, hr₂Ioo, hr₂0⟩ := exists_root_fourEqualQuartic_Ioo_right
  have hr₂ge : 1 ≤ r₂ := by linarith [hr₂Ioo.1]
  refine ⟨r₂, ⟨hr₂ge, hr₂0⟩, fun p ⟨hpge, hp0⟩ ↦ ?_⟩
  exact strictAntiOn_fourEqualQuartic_Ici.injOn hpge hr₂ge (hp0.trans hr₂0.symm)

/-- Complete real-root and $[0, 1]$ sign characterization of `fourEqualQuartic`: its set of real
roots consists of a unique root $r_1 \in (0.428420, 0.428421)$ in $(-\infty, 1]$ and a unique
root $r_2 \in (1.3299, 1.3300)$ in $[1, \infty)$, with $q_4(p) \le 0 \iff p \le r_1$ and
$0 < q_4(p) \iff r_1 < p$ for all $p \in [0, 1]$. -/
theorem fourEqualQuartic_roots :
    ∃ r₁ r₂ : ℝ,
      r₁ ∈ Set.Ioo (428420 / 1000000 : ℝ) (428421 / 1000000 : ℝ) ∧
      r₂ ∈ Set.Ioo (13299 / 10000 : ℝ) (13300 / 10000 : ℝ) ∧
      {p : ℝ | fourEqualQuartic p = 0} = {r₁, r₂} ∧
      ∀ p ∈ Set.Icc (0 : ℝ) 1,
        (fourEqualQuartic p ≤ 0 ↔ p ≤ r₁) ∧ (0 < fourEqualQuartic p ↔ r₁ < p) := by
  obtain ⟨r₁, hr₁Ioo, hr₁0⟩ := exists_root_fourEqualQuartic_Ioo_left
  obtain ⟨r₂, hr₂Ioo, hr₂0⟩ := exists_root_fourEqualQuartic_Ioo_right
  have hr₁le : r₁ ≤ 1 := by linarith [hr₁Ioo.2]
  have hr₂ge : 1 ≤ r₂ := by linarith [hr₂Ioo.1]
  refine ⟨r₁, r₂, hr₁Ioo, hr₂Ioo, ?_, ?_⟩
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hp0
      rcases le_total p 1 with hple | hpge
      · left
        exact strictMonoOn_fourEqualQuartic_Iic.injOn hple hr₁le (hp0.trans hr₁0.symm)
      · right
        exact strictAntiOn_fourEqualQuartic_Ici.injOn hpge hr₂ge (hp0.trans hr₂0.symm)
    · rintro (rfl | rfl) <;> assumption
  · intro p hp
    have hpIic : p ∈ Set.Iic (1 : ℝ) := hp.2
    have hr₁Iic : r₁ ∈ Set.Iic (1 : ℝ) := hr₁le
    constructor
    · rw [← hr₁0]
      exact strictMonoOn_fourEqualQuartic_Iic.le_iff_le hpIic hr₁Iic
    · rw [← hr₁0]
      exact strictMonoOn_fourEqualQuartic_Iic.lt_iff_lt hr₁Iic hpIic

/-- Midpoint-slope threshold characterization for symmetric quaternary trees ($m = 4$): there is
a root $r_1 \in (0.428420, 0.428421)$ of `fourEqualQuartic` such that for every $p \in [0, 1]$,
$g'_4(1 / 2) \le 1 \iff p \le r_1$ and $1 < g'_4(1 / 2) \iff r_1 < p$. -/
theorem deriv_majorityPoly_four_equal_threshold :
    ∃ r₁ ∈ Set.Ioo (428420 / 1000000 : ℝ) (428421 / 1000000 : ℝ),
      fourEqualQuartic r₁ = 0 ∧
      ∀ p : unitInterval,
        (deriv (majorityPoly 4 p p) (1 / 2) ≤ 1 ↔ (p : ℝ) ≤ r₁) ∧
        (1 < deriv (majorityPoly 4 p p) (1 / 2) ↔ r₁ < (p : ℝ)) := by
  obtain ⟨r₁, r₂, hr₁Ioo, _, hroots, hsign⟩ := fourEqualQuartic_roots
  have hr₁0 : fourEqualQuartic r₁ = 0 := by
    have hmem : r₁ ∈ ({r₁, r₂} : Set ℝ) := Set.mem_insert r₁ {r₂}
    rwa [← hroots] at hmem
  refine ⟨r₁, hr₁Ioo, hr₁0, fun p ↦ ?_⟩
  obtain ⟨hle, hlt⟩ := hsign (p : ℝ) p.2
  have hsub : fourEqualQuartic (p : ℝ) = deriv (majorityPoly 4 p p) (1 / 2) - 1 := by
    rw [deriv_majorityPoly_four_equal_half, fourEqualQuartic_apply]
  refine ⟨?_, ?_⟩
  · exact (Iff.intro (fun h ↦ by linarith [hsub]) (fun h ↦ by linarith [hsub])).trans hle
  · exact (Iff.intro (fun h ↦ by linarith [hsub]) (fun h ↦ by linarith [hsub])).trans hlt

end Papers.arxiv_2405_12418
